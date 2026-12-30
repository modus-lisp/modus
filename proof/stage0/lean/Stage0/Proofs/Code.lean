import Stage0.Proofs.Outcome
import Stage0.Compiled
import Snpfw.Linked
import Snpfw.Fwl.Cut

/-!
# The outcome of the compiled code

`entry_outcome`: the outcome of the source (`Outcome.lean`) is that of the code compiled from it, from its entry on, in snpfw's model of the
instructions its compiler emits (`Fwl/X64.lean`), a run ending at the hand-over.  As snpfw's `Proofs/RomCode.lean`.
-/

namespace Stage0.Proofs
open Snpfw Snpfw.Fwl Snpfw.Linked

set_option autoImplicit false

/-- The compiled code, the program and its entry; sealed, so that Lean does not compute with it on the way. -/
@[irreducible] def code : List Instr := Program.romCode program "fw_stage0"
abbrev main : Nat := addrOf (layout rom 0) "fw_stage0"

theorem code_eq : code = Program.code rom ++ entryCode main := by unfold code; rfl

/-! ## What holds at every moment of a run -/

/-- What has been touched may be, and each page has been asked for once, in the blob's place. -/
structure Sound (s : St) : Prop where
  seen : ∀ a ∈ s.seen, AOK a
  nodup : (s.trace.filter isPv).Nodup
  pages : ∀ e ∈ s.trace, isPv e = true → ∃ i < 0x6000, e = pv i

theorem pv_inj {i j : Nat} (hi : i < 0x6000) (hj : j < 0x6000) (h : pv i = pv j) : i = j := by
  unfold pv at h
  injection h with h
  have := congrArg UInt64.toNat h
  rw [pageAt_toNat hi, pageAt_toNat hj] at this; omega

theorem Good.sound {s : St} (g : Good s) : Sound s := by
  obtain ⟨j, hj, e⟩ := g.pages
  refine ⟨g.seen, ?_, fun x hx hp => ?_⟩
  · rw [e, List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab h => ?_) (List.nodup_range (n := j))
    have ha := List.mem_range.mp ha; have hb := List.mem_range.mp hb
    exact hab (pv_inj (by omega) (by omega) h)
  · have : x ∈ s.trace.filter isPv := List.mem_filter.mpr ⟨hx, hp⟩
    rw [e] at this
    obtain ⟨i, hi, e⟩ := List.mem_map.mp this
    have := List.mem_range.mp hi
    exact ⟨i, by omega, e.symm⟩

/-- What holds at the end held before. -/
theorem Sound.before {s s' : St} (g : Sound s') (h : Ext s s') : Sound s := by
  obtain ⟨⟨t, e, -⟩, p⟩ := h
  refine ⟨fun a ha => g.seen a (p.subset ha), ?_, fun x hx => g.pages x (by rw [e]; exact List.mem_append_left _ hx)⟩
  have := g.nodup
  rw [e, List.filter_append] at this
  exact (List.nodup_append.mp this).1

/-! ## The entry -/

theorem Reaches.append [AddrMap] {c d : List Instr} {P : X → Prop} {x : X} (h : Reaches c.toArray P x) :
    Reaches (c ++ d).toArray P x := by
  induction h with
  | done hp => exact .done hp
  | @step x hex _ ih =>
    obtain ⟨y0, i, hc, h0⟩ := hex
    have hlt : x.pc < c.length := by
      have := (Array.getElem?_eq_some_iff.mp hc).1; simpa using this
    have e : (c ++ d).toArray[x.pc]? = c.toArray[x.pc]? := by
      simp only [List.getElem?_toArray]; exact List.getElem?_append_left hlt
    refine .step ⟨y0, i, by rw [e]; exact hc, h0⟩ fun y ⟨i', hc', hy⟩ => ih y ⟨i', by rw [← e]; exact hc', hy⟩

theorem entry_at (k : Nat) : code.toArray[(Program.code rom).length + k]? = (entryCode main)[k]? := by
  rw [code_eq]
  simp only [List.getElem?_toArray]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- How the model's run ends: at the call of the stop, having handed over or not. -/
def Ended (s0 s : St) : Prop :=
  Good s ∧ (NoHandover s.trace ∨ ((∃ t, s.trace = t ++ [theHandover] ∧ NoHandover t) ∧ ∃ size, Handed s0 s size))

theorem entry_ends [AddrMap] (ham : AddrMap.Ok code.length) (x0 : X) (b : Begin x0.st) (hpc : x0.pc = (Program.code rom).length) :
    Reaches code.toArray (fun z => code.toArray[z.pc]? = some .callFail ∧ InStk (z.reg .rsp - 8) ∧ Ended x0.st z.st) x0 := by
  have hlen : code.length = (Program.code rom).length + 4 := by
    rw [code_eq, List.length_append]; simp only [entryCode, List.length_cons, List.length_nil]
  have ham' : AddrMap.Ok (Program.code rom).length := fun t ht => ham t (by omega)
  refine r_movImm (d := .rsp) (n := 0x810000) (by rw [hpc, ← Nat.add_zero (List.length _), entry_at]; rfl) ?_
  refine r_callProc (t := main) (by rw [hpc, entry_at]; rfl) (by simp only [upd, ↓reduceIte]; decide) ?_
  have hk : 2 + frameSize Deep.Stage0.stage0.params Deep.Stage0.stage0.body + Deep.Stage0.stage0.body.need ≤ 4000 := by decide +kernel
  have h := Stage0_stage0_code ham'
    { x0 with pc := main,
              reg := upd (upd x0.reg .rsp 0x810000) .rsp (upd x0.reg .rsp 0x810000 .rsp - 8),
              stk := updS x0.stk (upd x0.reg .rsp 0x810000 .rsp - 8) (AddrMap.ra (x0.pc + 1 + 1)) }
    rfl (by
      have : (upd (upd x0.reg .rsp 0x810000) .rsp (upd x0.reg .rsp 0x810000 .rsp - 8)) .rsp = 0x80FFF8 := by simp only [upd, ↓reduceIte]; decide
      simp only [this]; unfold Room
      rw [show (0x80FFF8 : UInt64).toNat = 0x80FFF8 from rfl]; omega)
    (by simp only [upd, ↓reduceIte]; decide) (fun t ht => absurd ht (by simp [Deep.Stage0.stage0])) (fun t ht => absurd ht (by simp [Deep.Stage0.stage0]))
  have h := Reaches.append (d := entryCode main) h
  rw [← code_eq] at h
  refine h.trans fun z hz => ?_
  have o := outcome b
  unfold Spec at o
  change Returns _ (EStateM.bind Gen.Stage0.stage0 _ x0.st) _ z at hz
  unfold EStateM.bind at hz
  cases hr : Gen.Stage0.stage0 x0.st with
  | ok v s' =>
    rw [hr] at o hz
    obtain ⟨hzpc, hs, -, -, hzsp, -⟩ := hz
    replace hs : z.st = s' := hs
    obtain ⟨g, hd, hh⟩ := o
    simp only [upd, updS, ↓reduceIte, hpc] at hzpc
    rw [ham _ (by omega)] at hzpc
    refine r_mov (d := .rdi) (s := .rax) ?_ (.done ⟨?_, ?_, ?_⟩)
    · rw [hzpc]; exact entry_at 2
    · show code.toArray[z.pc + 1]? = _
      rw [hzpc]; exact entry_at 3
    · simp only [upd, reduceCtorEq, ↓reduceIte] at hzsp ⊢; rw [hzsp]; decide
    · show Ended x0.st z.st
      rw [hs]; exact ⟨g, .inr ⟨hd, hh⟩⟩
  | error e s' =>
    rw [hr] at o hz
    obtain ⟨hc, -, hst, hsp⟩ := hz
    have hlt : z.pc < (Program.code rom).length := by
      have := (Array.getElem?_eq_some_iff.mp hc).1; simpa using this
    refine .done ⟨?_, hsp, by rw [hst]; exact ⟨o.1, .inl o.2⟩⟩
    rw [code_eq]
    simp only [List.getElem?_toArray] at hc ⊢
    rw [List.getElem?_append_left hlt]; exact hc

/-- Where a run of the CPU leaves the model: about to stop, or to hand over the blob. -/
def Leaves (s0 : St) (z : X) : Prop :=
  InStk (z.reg .rsp - 8) ∧ Sound z.st ∧
    (code.toArray[z.pc]? = some .callFail ∨
      (AtHand code.toArray z ∧ Room 1 (z.reg .rsp) ∧ z.reg .rdi = 0x806000 ∧ z.reg .rsi = 0x1000000 ∧ ∃ size, Handed s0 z.st size))

/-- **The outcome of the compiled code**, whatever the host does. -/
theorem entry_outcome [AddrMap] (ham : AddrMap.Ok code.length) (x0 : X) (b : Begin x0.st) (hpc : x0.pc = (Program.code rom).length) :
    ReachesH code.toArray (Leaves x0.st) x0 := by
  refine ((entry_ends ham x0 b hpc).cut x0.st (Ext.refl _) ⟨[], by simp, fun _ h => nomatch h⟩).mono fun z ⟨he, hq, hz⟩ => ?_
  obtain ⟨t1, ht1, hn1⟩ := hq
  rcases hz with ⟨hc, hsp, g, -⟩ | ⟨ha, hr⟩
  · exact ⟨hsp, g.sound, .inl hc⟩
  · cases hr with
    | done hp => rw [AtHand] at ha; rw [ha] at hp; cases hp.1
    | step hex hall =>
      obtain ⟨y, i, hc, hy⟩ := hex
      rw [AtHand] at ha
      rw [ha] at hc; cases hc
      have hall' := hall y ⟨_, ha, hy⟩
      cases hy with
      | callPrim h8 hrun _ _ _ =>
        simp only [PrimOp.run, Prim.handover, argRegs, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, bind, EStateM.bind, pure, EStateM.pure] at hrun
        cases hrun
        obtain ⟨f, ⟨-, -, g, hf⟩, hext⟩ := hall'.ext.exists
        obtain ⟨⟨t2, ht2, hm2⟩, hs2⟩ := id hext
        simp only at ht2 hm2 hs2
        have hr8 : InStk (z.reg .rsp - 8) := by
          unfold Room at h8
          have e : (z.reg .rsp - 8).toNat = (z.reg .rsp).toNat - 8 :=
            UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; show 8 ≤ _; omega)
          unfold InStk; rw [e]; omega
        refine ⟨hr8, g.sound.before (Ext.trans (s2 := { z.st with trace := z.st.trace ++ [.handover (z.reg .rdi) (z.reg .rsi)] }) ⟨⟨[_], rfl, fun h => nomatch h⟩, List.prefix_rfl⟩ hext), .inr ⟨ha, h8, ?_⟩⟩
        rcases hf with hn | ⟨⟨t, ht, hn⟩, size, hh⟩
        · exact (hn (z.reg .rdi) (z.reg .rsi) (by rw [ht2]; simp)).elim
        · rcases List.eq_nil_or_concat t2 with h0 | ⟨t3, l, rfl⟩
          · subst h0
            rw [List.append_nil] at ht2
            have e := (List.append_inj' (ht2.symm.trans ht) rfl).2
            injection e with e
            injection e with e1 e2
            obtain ⟨m, r⟩ := hm2 rfl
            have et := (List.append_inj' (ht2.symm.trans ht) rfl).1
            refine ⟨e1, e2, size, ⟨hh.fits, m ▸ hh.hash, m ▸ hh.digest, r ▸ hh.pages, m ▸ hh.words, ?_⟩⟩
            rw [et, show t.filter isPv = (t ++ [theHandover]).filter isPv by simp [theHandover, isPv], ← ht]
            exact hh.asked
          · exfalso
            have e : t ++ [theHandover] = (z.st.trace ++ Ev.handover (z.reg .rdi) (z.reg .rsi) :: t3) ++ [l] := by
              rw [← ht, ht2]; simp
            have h' := (List.append_inj' e rfl).1
            exact hn (z.reg .rdi) (z.reg .rsi) (by rw [h']; simp)

end Stage0.Proofs
