import Mvmproof.Release
import Mvmproof.Proofs.Stw
import Mvmproof.Proofs.ThrOn

/-!
# Giving the flag back, and the handshake's model

`Rl.At p m`: the thread is where the model's is at `front`, `clear` or `run`.  `Rl.start`, `Rl.did`, `Rl.At.oth`, `Rl.At.goes`, `Rl.next_ok` as for the other routines; `Rl.At.pub`: what it has written before it clears the flag; `Rl.At.done`: how things are at the end.
-/
namespace Mvmproof.Thr
open Mvmproof

set_option maxRecDepth 100000 in
theorem rel_chk : relChk = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rel_nr : (relL.all fun k => !k.atRet relE) = true := by decide +kernel

/-- A collector that is done, with region 0's flag: where the code is, the segment bases and the vector registers; the thread table's page, what the flag has, the count of collections; the registers. -/
structure Rl where
  code : List UInt8
  base : Nat
  A : Nat
  fs : UInt64
  gs : UInt64
  xm : Nat → XV
  da : UInt64
  tok : UInt64
  cnt : UInt64
  R0 : Nat → UInt64

namespace Rl
def v (C : Rl) : Vl := ⟨fun i => if i < 16 then C.R0 i else if i = 20 then C.da else if i = 22 then C.tok else if i = 24 then C.cnt else if i = 41 then C.fs else 0, fun _ _ => 0, (C.gs, C.xm, fun p => C.R0 (p + 15))⟩
/-- The words' addresses (`relW`). -/
def w (C : Rl) (i : Nat) : UInt64 := relE.w C.v i
/-- Which place of the model it is. -/
def pl : Nat → Stw.Pc | 0 => .front | 1 => .clear | _ => .run

variable [Gca]
structure Ok (C : Rl) : Prop where
  at_ : RtAt C.code C.base C.A swD
  ln : ∀ i, i < relW.length → (C.w i).toNat + 8 ≤ 2 ^ 64
  ap : ∀ i, i < relW.length → ∀ j, j < relW.length → i ≠ j → Ap (C.w i) (C.w j)

/-- At 0xd5 of `swD`. -/
structure Start (C : Rl) (m : X) : Prop where
  rip : m.rip = C.A + 0xd5
  sg : (m.fs, m.gs, m.xmm) = (C.fs, C.gs, C.xm)
  reg : ∀ i, i < 16 → m.reg i = C.R0 i
  cnt : read64 m.mem 0x10000060 = C.cnt
  flag : read64 m.mem 0x10000FC8 = C.tok
  tab : read64 m.mem 0x10000DA8 = C.da

/-- **The thread is at the model's place `p`.** -/
def At (C : Rl) (p : Stw.Pc) (m : X) : Prop := ∃ t, pl t = p ∧ On relE C.v C.A relL t m

/-- `FUTEX_WAKE` of all, on the flag. -/
def Wake (c : KCall) : Prop := c.nr = 202 ∧ c.a1 = 0x10000FC8 ∧ c.a2 = 129 ∧ c.a3 = 0x7FFFFFFF

/-- Before the flag is clear: region 0's block has the frontier (R12) and the limit (R14), and the thread has noted the count. -/
structure Pub (C : Rl) (m : X) : Prop where
  front : read64 m.mem 0x10000070 = C.R0 12
  limit : read64 m.mem 0x10000078 = C.R0 14
  count : read64 m.mem 0x10000060 = C.cnt
  noted : read64 m.mem (C.fs + 0x10005010) = C.cnt

/-- The end, 0x13c. -/
structure Done (C : Rl) (m : X) : Prop where
  noted : read64 m.mem (C.fs + 0x10005010) = C.cnt
  sg : (m.fs, m.gs, m.xmm) = (C.fs, C.gs, C.xm)
  kept : ∀ i ∈ [3, 4, 5, 8, 9, 12, 13, 14, 15], m.reg i = C.R0 i

/-- The model's steps. -/
inductive Mv : Stw.Pc → Stw.Pc → Prop
  | front : Mv .front .clear
  | clear : Mv .clear .run

section
variable {C : Rl} {p : Stw.Pc} {m m' : X} {M' : Nat → UInt8} {l l' : List KEv} {κ : Nat → Ans} {k : Nd} {t : Nat}

theorem Ok.env (ok : C.Ok) : relE.Ok C.v C.code C.base C.A where
  at_ := at1 ok.at_
  a40 h := absurd rfl h
  fa := nofun
  ln := ok.ln
  ap := ok.ap
theorem chk : relE.chk relOwn relMv relEn relL = true := (Bool.and_eq_true_iff.mp rel_chk).1

/-- **At 0xd5** the thread is where the model's is when it is to write region 0's block. -/
theorem start (h : C.Start m) : C.At .front m := by
  obtain ⟨k, hk, q⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp rel_chk).2
  obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.mp q
  refine ⟨0, rfl, k, hk, beq_iff_eq.mp q2, Nd.le_ok q1 (fun i hi => ((chk_nd chk hk).1 i hi).1) ⟨h.rip, h.sg, rfl, fun i hi => ?_, nofun, nofun, fun p hp => ?_⟩⟩
  · have e : ∀ i, i < 16 → relS.g i = .e (.x i) := by decide
    rw [e i hi, h.reg i hi]; show _ = if i < 16 then C.R0 i else _; rw [ite_eq_left hi]
  · simp only [relS, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by decide, h.cnt⟩
    · exact ⟨by decide, h.flag⟩
    · exact ⟨by decide, h.tab⟩

/-- **Others write**, but not to the words that are the thread's own there. -/
theorem At.oth (ok : C.Ok) (h : C.At p m) (a : ∀ t, pl t = p → ∀ i ∈ relOwn t, i < relW.length → ∀ y, Bw (C.w i) y → M' y = m.mem y) : C.At p { m with mem := M' } := by
  obtain ⟨t, e, h⟩ := h
  exact ⟨t, e, h.oth ok.env (fun k hk => (chk_nd chk hk).1) (a t e)⟩

/-- **It is never stuck** until the end. -/
theorem At.goes (ok : C.Ok) (h : C.At p m) (ne : m.rip ≠ C.A + 0x13c) : ∃ m' l', StepK κ C.code C.base m l m' l' := by
  obtain ⟨_, -, h⟩ := h
  exact h.goes ok.env chk fun s hs => by cases List.mem_singleton.mp hs; exact ne

theorem en (hk : k ∈ relL) : (k.tag ≠ 0 → (look 3 k.kn == some (.e (.x 24))) = true) ∧
    (k.tag = 1 → (look 0 k.kn == some (.e (.x 12))) = true ∧ (look 1 k.kn == some (.e (.x 14))) = true ∧ (look 2 k.kn == some (.e (.x 24))) = true) ∧
    (k.atSys relE = true → k.tag = 2 ∧ relWake k = true) ∧
    (k.pc = 0x13c → k.tag = 2 ∧ ([3, 4, 5, 8, 9, 12, 13, 14, 15].all fun i => k.g i == .e (.x i)) = true) := by
  have H := (chk_nd chk hk).2.1
  unfold relEn at H
  obtain ⟨H, h5⟩ := Bool.and_eq_true_iff.mp H
  obtain ⟨H, -⟩ := Bool.and_eq_true_iff.mp H
  obtain ⟨H, h3⟩ := Bool.and_eq_true_iff.mp H
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp H
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · exact (Bool.or_eq_true_iff.mp h1).resolve_left fun q => x (beq_iff_eq.mp q)
  · have h2 := (Bool.or_eq_true_iff.mp h2).resolve_left (by rw [x]; decide)
    obtain ⟨h2, c⟩ := Bool.and_eq_true_iff.mp h2
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h2
    exact ⟨a, b, c⟩
  · have h3 := (Bool.or_eq_true_iff.mp h3).resolve_left (by rw [x]; decide)
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h3
    exact ⟨beq_iff_eq.mp a, b⟩
  · have h5 := (Bool.or_eq_true_iff.mp h5).resolve_left (by rw [x]; decide)
    obtain ⟨h5, c⟩ := Bool.and_eq_true_iff.mp h5
    obtain ⟨a, -⟩ := Bool.and_eq_true_iff.mp h5
    exact ⟨beq_iff_eq.mp a, c⟩

theorem pl1 : ∀ t, pl t = .clear → t = 1 | 1, _ => rfl | 0, h | _ + 2, h => by cases h
/-- **Before it clears the flag** all is written. -/
theorem At.pub (h : C.At p m) (hp : p = .clear) : C.Pub m := by
  obtain ⟨t, e, k, hk, rfl, H⟩ := h
  have t1 := pl1 _ (e.trans hp)
  obtain ⟨a, b, c⟩ := (en hk).2.1 t1
  have a0 := Sat.lk H a
  have a1 := Sat.lk H b
  have a2 := Sat.lk H c
  have a3 := Sat.lk H ((en hk).1 (by omega))
  exact ⟨a0, a1, a2, a3⟩
/-- **At the end** the flag has been cleared. -/
theorem At.done (h : C.At p m) (r : m.rip = C.A + 0x13c) : p = .run ∧ C.Done m := by
  obtain ⟨_, e, k, hk, rfl, H⟩ := h
  have pc : k.pc = 0x13c := by have := H.rip; omega
  obtain ⟨t2, er⟩ := (en hk).2.2.2 pc
  have a3 := Sat.lk H ((en hk).1 (by omega))
  refine ⟨by rw [← e, t2]; rfl, a3, H.sg, fun i hi => ?_⟩
  have q : ∀ i ∈ [3, 4, 5, 8, 9, 12, 13, 14, 15], i < 16 := by decide
  exact (Sat.rgE H (List.all_eq_true.mp er i hi) (q i hi)).trans (ite_eq_left (q i hi))

/-- What one step does. -/
structure Did (C : Rl) (p : Stw.Pc) (m : X) (l : List KEv) (m' : X) (l' : List KEv) : Prop where
  kept : ∃ t, pl t = p ∧ Keeps relE C.v (relMay t) m.mem m'.mem
  log : l' = l ∨ (l' = .sys m.kcall m.mem :: l ∧ p = .run ∧ Wake m.kcall)
  to : (C.At p m' ∧ read64 m'.mem (C.w 4) = read64 m.mem (C.w 4)) ∨ (∃ p', Mv p p' ∧ C.At p' m' ∧ (if p' = .run then read64 m'.mem (C.w 4) = 0 else read64 m'.mem (C.w 4) = read64 m.mem (C.w 4)))

theorem pl2 : ∀ t, pl t = .run → 2 ≤ t | 0, h | 1, h => by cases h | _ + 2, _ => by omega
/-- The kernel is asked for one thing, and only when the flag has been cleared. -/
theorem asked (hk : k ∈ relL) (hs : k.atSys relE = true) (H : Sat relE C.v C.A k m) (h0 : m.reg 0 = 202) : pl k.tag = .run ∧ Wake m.kcall := by
  obtain ⟨t, e⟩ := (en hk).2.2.1 hs
  simp only [relWake, Bool.and_eq_true] at e
  have a1 := Sat.rgE H e.1.1 (by decide)
  have a2 := Sat.rgE H e.1.2 (by decide)
  have a3 := Sat.rgE H e.2 (by decide)
  exact ⟨by rw [t]; rfl, h0, a1, a2, a3⟩

set_option maxRecDepth 100000 in
theorem puts0 : Puts relE relL 4 (.k 0) = true := by decide +kernel

/-- **Whatever the thread does next**, in any state of the kernel's: nothing that the model sees, or a step of the model.  (`hκ`: the kernel writes nothing for this call.) -/
theorem did (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) (h : C.At p m) (ne : m.rip ≠ C.A + 0x13c) (o : StepK κ C.code C.base m l m' l') : C.Did p m l m' l' := by
  obtain ⟨t, rfl, h⟩ := h
  obtain ⟨u, ev, mv, a, -, kp, as, z⟩ := h.didP ok.env hκ chk rel_nr puts0 (fun s hs => by cases List.mem_singleton.mp hs; exact ne) o
  obtain ⟨may, mv⟩ := Bool.and_eq_true_iff.mp mv
  have may : ∀ i, .wr i ∈ ev → i ∈ relMay t := fun i hi => List.contains_iff_mem.mp (List.all_eq_true.mp may _ hi)
  have K : Keeps relE C.v (relMay t) m.mem m'.mem := fun y hy => kp y fun i hi => hy i (may i hi)
  -- the flag changes only when it is cleared
  have fl : .wr 4 ∉ ev → read64 m'.mem (C.w 4) = read64 m.mem (C.w 4) := fun q => by
    refine Keeps.rd ok.env (l := (relMay t).filter (· != 4)) (fun y hy => kp y fun i hi => hy i ?_) (by decide) ?_
    · exact List.mem_filter.mpr ⟨may i hi, bne_iff_ne.mpr fun c => q (c ▸ hi)⟩
    · match t with
      | 0 | 1 => decide
      | _ + 2 => rfl
  refine ⟨⟨t, rfl, K⟩, ?_, ?_⟩
  · rcases as with as | ⟨g, h0, k, hk, e, hs, H⟩
    · exact .inl as
    have := asked hk hs H h0; rw [e] at this; exact .inr ⟨g, this⟩
  · split at mv
    · cases beq_iff_eq.mp mv
      exact .inr ⟨_, .front, ⟨_, rfl, a⟩, by rw [ite_eq_right nofun]; exact fl (by decide)⟩
    · cases beq_iff_eq.mp mv
      exact .inr ⟨_, .clear, ⟨_, rfl, a⟩, by rw [ite_eq_left rfl]; exact z (by decide)⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at mv
      obtain ⟨⟨e, -⟩, q⟩ := mv
      cases beq_iff_eq.mp e
      exact .inl ⟨⟨_, rfl, a⟩, fl fun c => by rw [List.contains_iff_mem.mpr c] at q; cases q⟩

/-! ## And the model -/

/-- Thread `i` of the model is at `p`, and the flag is set there if it is here. -/
def Lk (C : Rl) (i : Nat) (p : Stw.Pc) (s : Stw.S) (m : X) : Prop := (s.th i).pc = p ∧ (s.flag = none ↔ read64 m.mem 0x10000FC8 = 0)

/-- **The code's step is the model's**: `next now … .go`, which is there to be taken; or the model stays as it is.  When the model writes region 0's frontier the code has written it and the limit, and has noted the count. -/
theorem next_ok (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) {n i : Nat} {s : Stw.S} (hi : i < n) (h : C.At p m) (k : C.Lk i p s m) (ne : m.rip ≠ C.A + 0x13c) (o : StepK κ C.code C.base m l m' l') :
    (C.At p m' ∧ C.Lk i p s m') ∨ ∃ p' s', Mv p p' ∧ Stw.next Stw.now n s i .go = some s' ∧ C.At p' m' ∧ C.Lk i p' s' m' ∧ (p' = .clear → C.Pub m') := by
  have hn : ¬ n ≤ i := by omega
  have e := k.1
  rcases (did ok hκ h ne o).to with ⟨a, f⟩ | ⟨p', mv, a, q⟩
  · exact .inl ⟨a, e, (show read64 m'.mem 0x10000FC8 = read64 m.mem 0x10000FC8 from f) ▸ k.2⟩
  · refine .inr ⟨p', ?_⟩
    cases mv with
    | front =>
      have q : read64 m'.mem 0x10000FC8 = read64 m.mem 0x10000FC8 := by rw [ite_eq_right nofun] at q; exact q
      exact ⟨_, .front, by simp only [Stw.next, e, hn, ↓reduceIte]; rfl, a, ⟨by simp [Stw.S.put, Stw.upd], by rw [q]; exact k.2⟩, a.pub⟩
    | clear =>
      have q : read64 m'.mem 0x10000FC8 = 0 := by rw [ite_eq_left rfl] at q; exact q
      exact ⟨_, .clear, by simp only [Stw.next, e, hn, ↓reduceIte]; rfl, a, ⟨by simp [Stw.S.put, Stw.upd], by rw [q]; simp⟩, nofun⟩
end
end Rl
end Mvmproof.Thr
