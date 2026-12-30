import Shim.Proof.Store
import Shim.Proof.A1b
import Shim.Proof.A2Lib

/-!
# A2: the routines

The closure lemmas of `Closure.lean` for the points of TAKE (with PVALIDATE and its REP STOSQ), SHARE, PAGE-STATE, GHCB-MSR, the
message (PUTS, PUTC, IO-INFO, the GHCB exit) and TERMINATE.  Each instruction is one explicit step lemma, `Inv` at its point to
`Inv` at the next (for a conditional jump, or a host's answer, at one of two), so part C can reuse them.

The library first (on A1's: `SF`, `fetch_at`, `known_exec`, `inv_reg`, `rstep`): the invariant carried across a step that stores,
loads, asks or validates (`inv_gen`), memory after stores, the page tables in force kept, the requests by index.
-/

namespace Shim.Proof.A2
open Shim Snpfw Shim.Proof

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

/-! ## The invariant across any step -/

/-- What a step may add to the record. -/
def LogOK (l : List Rec) : Prop :=
  ∀ r ∈ l, (r.write = true → r.shared = true → GhcbPage r.addr ∨ r.val = 0) ∧ (r.write = false → ¬ Secret0 r.addr.toNat) ∧
    (r.write = false → CopyPage r.addr.toNat → r.rip = .ofNat takeRead0 ∨ r.rip = .ofNat takeRead1)

theorem inv_gen {H : Hw} {s0 s s' : S} {p p' : Pt} (hs : SF H s0) (hI : Inv H s0 p s) (hp2 : posOf p' ≤ 0x1DA)
    (hmem : ∀ x, ¬ GhcbPage x → s'.st.mem x = memAt H.cpos p' s0.st.mem x)
    (hrmp : s'.st.rmp = rmpAt p' s0.st.rmp)
    (hsh : s'.st.shared = s.st.shared)
    (htr : s'.st.trace = s0.st.trace ++ requests.take (kOf p') ++ extraAt p')
    (hhost : s'.st.host = s.st.host ∧ s'.st.hostMem = s.st.hostMem)
    (hctl : s'.cr0 = s.cr0 ∧ s'.cr4 = s.cr4 ∧ s'.cr3 = s.cr3 ∧ s'.gdtr = s.gdtr ∧ s'.tr = s.tr ∧ s'.idtr = s.idtr ∧
      s'.intr = s.intr ∧ s'.df = s.df ∧ s'.cs = s.cs ∧ s'.efer = s.efer ∧ s'.tf = s.tf ∧ s'.cr2 = s.cr2 ∧ s'.xmm = s.xmm)
    (hlog : ∃ l, s'.log = s.log ++ l ∧ LogOK l)
    (hv : p'.valid = true) (hrip : s'.rip = .ofNat (addrOf p'))
    (hrsp : p' ≠ .main 0 → s'.reg 4 = .ofNat (rspOf p'))
    (hr15 : 0x7 < posOf p' → posOf p' ≤ 0x1DA → s'.reg 15 = cbit H.cpos)
    (hregs : RegsAt H s0 p' s')
    (hshp : sharedAt p' s0.st.shared = sharedAt p s0.st.shared) (hsec : secAt p' = secAt p)
    (hpos : ∀ b ∈ [0x5, 0x6, 0x14, 0x1F, 0x15D, 0x160, 0x16D, 0x170], b < posOf p' ↔ b < posOf p) : Inv H s0 p' s' := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hctl
  have t : ∀ b ∈ [0x5, 0x6, 0x14, 0x1F, 0x15D, 0x160, 0x16D, 0x170], ∀ {α : Type} (u v : α),
      (if b < posOf p' then u else v) = (if b < posOf p then u else v) := fun b hb _ u v => by
    by_cases h1 : b < posOf p <;> simp [h1, (hpos b hb)]
  obtain ⟨l, e, hl⟩ := hlog
  have hf : l.filter (fun r => !r.write && decide (Secret0 r.addr.toNat)) = [] :=
    List.filter_eq_nil_iff.mpr (fun r h => by
      cases hw : r.write
      · simp [(hl r h).2.1 hw]
      · simp)
  have hmap : Mapped H s' := mapped_of hs hv hp2 hmem (by rw [hsh, hshp]; exact hI.shared) (by rw [c3, t _ (by simp)]; exact hI.cr3)
  refine ⟨hv, hrip, hrsp, hr15, hregs, hmem, hrmp, by rw [hsh, hshp]; exact hI.shared, htr, by rw [hhost.1, hhost.2]; exact hI.host,
    hmap, by rw [c1, t _ (by simp)]; exact hI.cr0, by rw [c2, t _ (by simp)]; exact hI.cr4, by rw [c3, t _ (by simp)]; exact hI.cr3,
    by rw [c4, t _ (by simp)]; exact hI.gdtr, by rw [c5, t _ (by simp)]; exact hI.tr, by rw [c6, t _ (by simp)]; exact hI.idtr,
    by rw [c7, t _ (by simp)]; exact hI.intr, by rw [c8, t _ (by simp)]; exact hI.df,
    by rw [c9, c10, c11, c12, c13]; exact hI.same, ?_, ?_, ?_⟩
  · intro r hr hw
    rw [e] at hr
    rcases List.mem_append.mp hr with h | h
    · exact hI.shStores r h hw
    · exact (hl r h).1 hw
  · obtain ⟨g1, g2, g3⟩ := hI.secrets
    refine ⟨fun r hr hw hs => ?_, fun r hr hw hs => ?_, ?_⟩
    · rw [e] at hr
      rcases List.mem_append.mp hr with h | h
      · exact g1 r h hw hs
      · exact absurd hs ((hl r h).2.1 hw)
    · rw [e] at hr
      rcases List.mem_append.mp hr with h | h
      · exact g2 r h hw hs
      · exact (hl r h).2.2 hw hs
    · rw [e, List.filter_append, hf, List.append_nil]; exact g3
  · unfold secLoaded
    rw [e, List.filter_append, hf, List.append_nil, hsec]
    exact hI.secLoads

/-! ## The stack's words -/

theorem stkOv_eval (w : Nat × Nat × Nat) (m : UInt64 → UInt8) (x : UInt64) :
    stkOv w m x =
      if stkTop - 24 ≤ x.toNat ∧ x.toNat < stkTop - 16 then wb w.2.2 (x.toNat - (stkTop - 24))
      else if stkTop - 16 ≤ x.toNat ∧ x.toNat < stkTop - 8 then wb w.2.1 (x.toNat - (stkTop - 16))
      else if stkTop - 8 ≤ x.toNat ∧ x.toNat < stkTop then wb w.1 (x.toNat - (stkTop - 8))
      else m x := by
  simp only [stkOv, ovl, stkTop, Nat.reduceSub, Nat.reduceAdd]
  rfl

/-! ## Stepping -/

/-- What a point's validity says, as arithmetic. -/
macro "vsimp " h:ident : tactic => `(tactic| (simp only [Pt.valid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
  beq_iff_eq] at $h:ident <;> simp [TakeC.pages, ShareC.pages, PscC.pages, PscC.hi, PscC.lo, msgLen] at $h:ident))

/-- A point's validity, from the point before. -/
syntax "vgoal" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| vgoal) => `(tactic| (
      have hv0 := hI.valid
      simp only [Pt.valid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv0 ⊢
      simp [TakeC.pages, ShareC.pages, PscC.pages, PscC.hi, PscC.lo, msgLen, RefuseFrom, termOffs, ioOffs, exitOffs] at hv0 ⊢
      try omega))

theorem rmpAt_congr {p q : Pt} {r : UInt64 → Bool} (h : ∀ u, vAt p u = vAt q u) : rmpAt p r = rmpAt q r := by
  unfold rmpAt; simp only [h]

/-- Two points that agree on memory, pages, requests and the rest. -/
syntax "peq" : tactic
macro_rules
  | `(tactic| peq) => `(tactic| first
      | rfl
      | (simp [memAt, stkAt, phaseMem, takeMem, rmpAt, vAt, sharedAt, posOf, kOf, extraAt, secAt, depthOf, Nat.mul_add,
          Nat.add_assoc]; done)
      | (funext; simp [memAt, stkAt, phaseMem, takeMem, rmpAt, vAt, Nat.mul_add, Nat.add_assoc]; done)
      | (refine rmpAt_congr (fun u => ?_); simp [vAt, Nat.mul_add, Nat.add_assoc]; done))

theorem at_le_t (t : TakeC) : t.at ≤ 0x1B7 := by cases t <;> decide
theorem at_le_c (c : ShareC) : c.at ≤ 0x5E := by cases c <;> decide

/-- Where a point of A2 is in steps 0 to 5. -/
theorem pos_le {p : Pt} (hv : p.valid = true) (ha : p.isA2 = true) : posOf p ≤ 0x1C3 := by
  cases p with
  | take t => have := at_le_t t; simp [posOf]; omega
  | pv t => have := at_le_t t; simp [posOf]; omega
  | zpage t => have := at_le_t t; simp [posOf]; omega
  | share c => have := at_le_c c; simp [posOf]; omega
  | psc c =>
    cases c with
    | take t => have := at_le_t t; simp [posOf]; omega
    | share c => have := at_le_c c; simp [posOf]; omega
  | msr c =>
    rcases c with (⟨t⟩ | ⟨c⟩) | _
    · have := at_le_t t; simp [posOf]; omega
    · have := at_le_c c; simp [posOf]; omega
    · simp [posOf]
  | puts | putc | io | exit => simp [posOf]
  | refuse q c o =>
    simp only [Pt.valid, Bool.and_eq_true] at hv
    obtain ⟨⟨hq, hr⟩, -⟩ := hv
    cases q <;> simp [RefuseFrom] at hr
    · simp [posOf]; omega
    · rename_i t _ _ _; have := at_le_t t; simp [posOf]; omega
    · rename_i c _ _
      cases c with
      | take t => have := at_le_t t; simp [posOf]; omega
      | share c => have := at_le_c c; simp [posOf]; omega
    · simp [posOf]
  | _ => simp [Pt.isA2] at ha

theorem ofNat_mod64 (x : Nat) : UInt64.ofNat (x % 18446744073709551616) = UInt64.ofNat x := UInt64.ofNat_mod_size

theorem bl_or (x v : UInt64) (hv : v.toNat < 256) : (x &&& 18446744073709551360 ||| v).toNat % 256 = v.toNat := by
  rw [UInt64.toNat_or, UInt64.toNat_and, show (256 : Nat) = 2 ^ 8 from rfl, Nat.or_mod_two_pow, Nat.and_mod_two_pow,
    show (18446744073709551360 : UInt64).toNat % 2 ^ 8 = 0 from rfl, Nat.and_zero, Nat.zero_or, Nat.mod_eq_of_lt hv]

theorem bl_nat (x v : Nat) (hv : v < 256) : (x &&& 18446744073709551360 ||| v) % 256 = v := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.or_mod_two_pow, Nat.and_mod_two_pow,
    show (18446744073709551360 : Nat) % 2 ^ 8 = 0 from rfl, Nat.and_zero, Nat.zero_or, Nat.mod_eq_of_lt hv]

theorem cond_2 (f : Keyproof.Flags) : Keyproof.cond f 2 = f.cf := by simp [Keyproof.cond]
theorem cond_3 (f : Keyproof.Flags) : Keyproof.cond f 3 = !f.cf := by simp [Keyproof.cond]
theorem cond_4 (f : Keyproof.Flags) : Keyproof.cond f 4 = f.zf := by simp [Keyproof.cond]
theorem cond_5 (f : Keyproof.Flags) : Keyproof.cond f 5 = !f.zf := by simp [Keyproof.cond]

/-- What `aclose` leaves: the registers, from the point before. -/
syntax "aregs" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| aregs) => `(tactic| (
      have hR := hI.regs
      have h4 : _ := hI.rsp
      have h15 : _ := hI.r15
      simp only [RegsAt, mainRegs, posOf, depthOf, stkTop, bl, rspOf] at hR h4 h15 ⊢
      simp at hR h4 h15 ⊢
      try simp [*, bl, bl_or, bl_nat, ofNat_mod64, UInt64.mul_add, UInt64.add_assoc, ghcb]))

/-- The decoding and `exec` at a point in the blob: `aexec h`, `h` the decoding lemma.  Leaves the goal for the state after. -/
syntax "aexec " term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| aexec $hdec) => `(tactic| (
      have hp := pos_le hI.valid rfl
      have hd := decode_main hs hI (by omega) hI.rip (by decide) $hdec
      have he := known_exec hd (by intro q; simp) hk
      exec_simp at he
      first | subst he | (obtain ⟨hcond, he⟩ := he; subst he)))

/-- `inv_reg`, and its goals closed. -/
syntax "aclose" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| aclose) => `(tactic| (
      refine inv_reg hI (by simp [S.after]) (by simp [S.after]) ⟨[], by simp [S.after], by simp⟩ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_
        (intr_goal hs (by first | rfl | (simp [S.after]; done) | (simp [S.after]; exact hI.intr_false hs)))
        (df_goal hs (by first | rfl | (simp [S.after]; done) | (simp [S.after]; exact hI.df_false hs))) (by simp [posOf])
      all_goals try peq
      try vgoal
      all_goals try first | (rw [hI.rip]; simp only [addrOf]; decide) | (dsimp only; decide) | (dsimp only; rw [hI.rip]; decide)
      all_goals try (intro h7 h8; exact hI.r15 h7 h8)
      all_goals try (intro _)
      all_goals try (simp only [posOf, depthOf, rspOf] at *; omega)
      all_goals try (simp [depthOf, posOf, S.after, rspOf]; done)
      all_goals aregs))

/-- A step that changes only registers and flags, from `p` (in the blob) to the point of the goal. -/
macro "astep " h:term : tactic => `(tactic| (aexec $h; aclose))

/-- A conditional jump with condition `cc`: to the left point of the goal if taken, the right one if not. -/
syntax "bstep " term "," term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| bstep $h, $cc) => `(tactic| (
      aexec $h
      by_cases hc : Keyproof.cond s.fl $cc = true
      all_goals first
        | (have hc' : Keyproof.cond s.fl $cc = true := hc; simp only [hc', ↓reduceIte]; left; aclose)
        | (have hc' : ¬ Keyproof.cond s.fl $cc = true := hc; simp only [hc', ↓reduceIte, Bool.false_eq_true]; right; aclose)))

/-! ## TAKE -/

section take
variable {H : Hw} {s0 s s' : S} {t : TakeC} {k : Nat} (hs : SF H s0)
include hs

theorem take_1DC (hI : Inv H s0 (.take t k 0x1DC) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.take t k 0x1E1) s' := by
  astep (by intro f; rw [code_01DC]; exact dec_b_01DC f)
theorem take_1E6 (hI : Inv H s0 (.take t k 0x1E6) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.take t k 0x1E9) s' := by
  astep (by intro f; rw [code_01E6]; exact dec_b_01E6 f)
theorem take_1E9 (hI : Inv H s0 (.take t k 0x1E9) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.take t k 0x1EB) s' := by
  astep (by intro f; rw [code_01E9]; exact dec_b_01E9 f)
theorem take_1EB (hI : Inv H s0 (.take t k 0x1EB) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.take t k 0x1F0) s' := by
  astep (by intro f; rw [code_01EB]; exact dec_b_01EB f)
theorem take_1F0 (hI : Inv H s0 (.take t k 0x1F0) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.take t k 0x1F2) s' := by
  astep (by intro f; rw [code_01F0]; exact dec_b_01F0 f)
theorem take_212 (hI : Inv H s0 (.take t k 0x212) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.take t k 0x215) s' := by
  astep (by intro f; rw [code_0212]; exact dec_b_0212 f)
theorem take_215 (hI : Inv H s0 (.take t k 0x215) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.take t k 0x217) s' := by
  astep (by intro f; rw [code_0215]; exact dec_b_0215 f)
theorem take_217 (hI : Inv H s0 (.take t k 0x217) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.zpage t k 0) s' := by
  astep (by intro f; rw [code_0217]; exact dec_b_0217 f)
theorem take_21F (hI : Inv H s0 (.take t k 0x21F) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.take t (k + 1) 0x226) s' := by
  astep (by intro f; rw [code_021F]; exact dec_b_021F f)
/-- What TAKE's ranges are, as numbers. -/
syntax "tnum" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tnum) => `(tactic| (simp only [Keyproof.szp]; rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]; cases t <;> simp [ TakeC.lo, TakeC.hi, TakeC.pages, kernelAt, blobAt,
      validEnd_eq] at hv ⊢ <;> omega))

theorem take_226 (hI : Inv H s0 (.take t k 0x226) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.take t k 0x229) s' := by
  have hv := hI.valid; vsimp hv
  astep (by intro f; rw [code_0226]; exact dec_b_0226 f)
  tnum
theorem take_229 (hI : Inv H s0 (.take t k 0x229) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.take t k 0x1DC) s' ∨ Inv H s0 (.take t k 0x22F) s' := by
  have hv := hI.valid; vsimp hv
  bstep (by intro f; rw [code_0229]; exact dec_b_0229 f), 2
  all_goals have hR := hI.regs
  all_goals simp only [RegsAt, cond_2] at hR hc
  all_goals simp [hR.2.2] at hc
  all_goals simp only [TakeC.pages] at hc
  · omega
  · simp [memAt, stkAt, phaseMem, takeMem, show k ≠ 0 by omega]
  · omega

end take

theorem and32_toNat (x : UInt64) : (x &&& 4294967295).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and, show (4294967295 : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem u8_and255 (b : UInt8) : b.toUInt64 &&& 255 = b.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, UInt8.toNat_toUInt64,
    Nat.mod_eq_of_lt b.toNat_lt]

theorem or_add {a b n : Nat} (ha : a % 2 ^ n = 0) (hb : b < 2 ^ n) : a ||| b = a + b := by
  have e : a = 2 ^ n * (a / 2 ^ n) := by have := Nat.div_add_mod a (2 ^ n); omega
  rw [e, ← Nat.two_pow_add_eq_or_of_lt hb]

theorem msr_word2 (op lo k : Nat) (h : lo + 4096 * k + 20 < 2 ^ 32) (hop : op ≤ 2) :
    (UInt64.ofNat op * 1048576) <<< 32 ||| UInt64.ofNat lo + (4096 * UInt64.ofNat k + 20) &&& 4294967295 =
      UInt64.ofNat lo + (4096 * UInt64.ofNat k + (20 + 4503599627370496 * UInt64.ofNat op)) := by
  have e1 : UInt64.ofNat lo + (4096 * UInt64.ofNat k + 20) = UInt64.ofNat (lo + 4096 * k + 20) := by
    simp [UInt64.add_assoc]
  have e2 : UInt64.ofNat lo + (4096 * UInt64.ofNat k + (20 + 4503599627370496 * UInt64.ofNat op)) =
      UInt64.ofNat (lo + 4096 * k + 20 + 4503599627370496 * op) := by simp [UInt64.add_assoc]
  have e3 : UInt64.ofNat op * 1048576 = UInt64.ofNat (op * 1048576) := by simp
  rw [e1, e2, e3]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    show (4294967295 : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, show (32 : UInt64).toNat % 64 = 32 from rfl,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : op * 1048576 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : lo + 4096 * k + 20 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : lo + 4096 * k + 20 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : op * 1048576 * 2 ^ 32 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : lo + 4096 * k + 20 + 4503599627370496 * op < 2 ^ 64),
    or_add (by omega) (by omega : lo + 4096 * k + 20 < 2 ^ 32)]
  omega

theorem psc_bound {c : PscC} {k : Nat} (hk : k < c.pages) :
    c.lo + 0x1000 * k + 0x1000 ≤ c.hi ∧ c.hi ≤ 0xAF000000 ∧ c.lo % 4096 = 0 ∧ c.op ≤ 2 := by
  rcases c with t | c
  · cases t <;> simp [PscC.pages, PscC.lo, PscC.hi, PscC.op, TakeC.lo, TakeC.hi, kernelAt, blobAt, validEnd_eq] at hk ⊢ <;> omega
  · cases c <;> simp [PscC.pages, PscC.lo, PscC.hi, PscC.op, ShareC.lo, ShareC.hi, ramEnd] at hk ⊢ <;> omega

theorem psc_k {c : PscC} {k o : Nat} (h : (Pt.psc c k o).valid = true) : k < c.pages := by
  simp only [Pt.valid, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

theorem msr_k {c : PscC} {k o : Nat} (h : (Pt.msr (.psc c) k o).valid = true) : k < c.pages := by
  simp only [Pt.valid, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

/-- Step 5's message: 42 characters, then a zero. -/
theorem msg_zero : ∀ n, n ≤ msgLen → (Bytes.byte (msgAt + n) = 0 ↔ n = msgLen) := by decide +kernel

theorem refuse_cd {q : Pt} {cd o : Nat} (h : (Pt.refuse q cd o).valid = true) : cd < 16 := by
  simp only [Pt.valid, Bool.and_eq_true] at h
  have h2 := h.1.2
  cases q <;> simp [RefuseFrom] at h2 <;> omega

/-! ## PVALIDATE's answer -/

section pv
variable {H : Hw} {s0 s s' : S} {t : TakeC} {k : Nat} {ok : Bool} (hs : SF H s0)
include hs

theorem pv_1F6 (hI : Inv H s0 (.pv t k 0x1F6 ok) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.refuse (.pv t k 0x1F6 ok) 8 0x283C) s' ∨ Inv H s0 (.pv t k 0x1FC ok) s' := by
  have hv := hI.valid; vsimp hv
  bstep (by intro f; rw [code_01F6]; exact dec_b_01F6 f), 2
  all_goals simp_all

theorem pv_1FC (hI : Inv H s0 (.pv t k 0x1FC ok) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.pv t k 0x1FE ok) s' := by
  astep (by intro f; rw [code_01FC]; exact dec_b_01FC f)
  refine ⟨hR.2.2.2.1, hR.2.2.2.2, ?_⟩
  show decide ((s.reg 0).toNat % 4294967296 = 0) = ok
  cases ok
  · have h := hR.2.2.2.2 rfl
    simp only [decide_eq_false_iff_not]; intro h0; apply h; apply UInt64.toNat_inj.mp; rw [and32_toNat]; exact h0
  · rw [hR.2.2.2.1 rfl]; rfl

theorem pv_1FE (hI : Inv H s0 (.pv t k 0x1FE ok) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.refuse (.pv t k 0x1FE ok) 8 0x283C) s' ∨ Inv H s0 (.take t k 0x204) s' := by
  have hv := hI.valid; vsimp hv
  bstep (by intro f; rw [code_01FE]; exact dec_b_01FE f), 5
  all_goals have hR := hI.regs
  all_goals simp only [RegsAt, cond_5] at hR hc
  all_goals (cases ok <;> first | (simp_all; done) | (refine rmpAt_congr (fun u => ?_); simp [vAt]; done))

end pv

/-! ## SHARE -/

section share
variable {H : Hw} {s0 s s' : S} {c : ShareC} {k : Nat} (hs : SF H s0)
include hs

theorem share_230 (hI : Inv H s0 (.share c k 0x230) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.share c k 0x235) s' := by
  astep (by intro f; rw [code_0230]; exact dec_b_0230 f)

theorem share_23A (hI : Inv H s0 (.share c k 0x23A) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.share c k 0x241) s' := by
  have hv := hI.valid; vsimp hv
  astep (by intro f; rw [code_023A]; exact dec_b_023A f)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp [UInt64.mul_add]

theorem share_241 (hI : Inv H s0 (.share c k 0x241) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.share c k 0x244) s' := by
  have hv := hI.valid; vsimp hv
  astep (by intro f; rw [code_0241]; exact dec_b_0241 f)
  simp only [Keyproof.szp]; rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  cases c <;> simp [ShareC.lo, ShareC.hi, ShareC.pages, ramEnd] at hv ⊢ <;> omega

theorem share_244 (hI : Inv H s0 (.share c k 0x244) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.share c k 0x230) s' ∨ Inv H s0 (.share c k 0x24A) s' := by
  have hv := hI.valid; vsimp hv
  bstep (by intro f; rw [code_0244]; exact dec_b_0244 f), 2
  all_goals have hR := hI.regs
  all_goals simp only [RegsAt, cond_2] at hR hc
  all_goals simp [hR.2.2] at hc
  all_goals simp only [ShareC.pages] at hc
  · omega
  · simp [memAt, stkAt, phaseMem, show k ≠ 0 by omega]
  · omega

end share

/-! ## PAGE-STATE -/

section psc
variable {H : Hw} {s0 s s' : S} {c : PscC} {k : Nat} (hs : SF H s0)
include hs

theorem psc_24B (hI : Inv H s0 (.psc c k 0x24B) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.psc c k 0x24E) s' := by
  have hb := psc_bound (psc_k hI.valid)
  cases c
  all_goals astep (by intro f; rw [code_024B]; exact dec_b_024B f)
  all_goals rw [Nat.mod_eq_of_lt (by omega)]; simp

theorem psc_24E (hI : Inv H s0 (.psc c k 0x24E) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.psc c k 0x251) s' := by
  have hb := psc_bound (psc_k hI.valid)
  cases c
  all_goals astep (by intro f; rw [code_024E]; exact dec_b_024E f)
  all_goals rw [Nat.mod_eq_of_lt (a := _ + 4096 * k) (by omega), or_add (n := 12) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
  all_goals simp [UInt64.add_assoc]

theorem psc_256 (hI : Inv H s0 (.psc c k 0x256) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.psc c k 0x258) s' := by
  cases c
  all_goals astep (by intro f; rw [code_0256]; exact dec_b_0256 f)

theorem psc_258 (hI : Inv H s0 (.psc c k 0x258) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.psc c k 0x25D) s' := by
  cases c
  all_goals astep (by intro f; rw [code_0258]; exact dec_b_0258 f)

theorem psc_25D (hI : Inv H s0 (.psc c k 0x25D) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.psc c k 0x260) s' := by
  cases c
  all_goals astep (by intro f; rw [code_025D]; exact dec_b_025D f)

theorem psc_266 (hI : Inv H s0 (.psc c k 0x266) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.psc c k 0x268) s' := by
  cases c
  all_goals astep (by intro f; rw [code_0266]; exact dec_b_0266 f)

theorem psc_260 (hI : Inv H s0 (.psc c k 0x260) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.refuse (.psc c k 0x260) 7 0x283C) s' ∨ Inv H s0 (.psc c k 0x266) s' := by
  cases c
  all_goals (have hv := hI.valid; vsimp hv)
  all_goals bstep (by intro f; rw [code_0260]; exact dec_b_0260 f), 5

theorem psc_268 (hI : Inv H s0 (.psc c k 0x268) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.refuse (.psc c k 0x268) 7 0x283C) s' ∨ Inv H s0 (.psc c k 0x26E) s' := by
  cases c
  all_goals (have hv := hI.valid; vsimp hv)
  all_goals bstep (by intro f; rw [code_0268]; exact dec_b_0268 f), 5

end psc

/-! ## GHCB-MSR -/

section msr
variable {H : Hw} {s0 s s' : S} {c : MsrC} {k : Nat} (hs : SF H s0)
include hs

theorem msr_26F (hI : Inv H s0 (.msr c k 0x26F) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.msr c k 0x274) s' := by
  rcases c with (_ | _) | _
  all_goals astep (by intro f; rw [code_026F]; exact dec_b_026F f)

theorem msr_274 (hI : Inv H s0 (.msr c k 0x274) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.msr c k 0x276) s' := by
  rcases c with (_ | _) | _
  all_goals try have hb := psc_bound (msr_k hI.valid)
  all_goals astep (by intro f; rw [code_0274]; exact dec_b_0274 f)
  all_goals exact msr_word2 _ _ _ (by omega) (by omega)

theorem msr_27A (hI : Inv H s0 (.msr c k 0x27A) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.msr c k 0x27C) s' := by
  rcases c with (_ | _) | _
  all_goals astep (by intro f; rw [code_027A]; exact dec_b_027A f)

end msr

/-! ## The message -/

section msg
variable {H : Hw} {s0 s s' : S} {n : Nat} (hs : SF H s0)
include hs

theorem puts_29BF (hI : Inv H s0 (.puts n 0x29BF) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.puts n 0x29C1) s' := by
  have hv := hI.valid; vsimp hv
  astep (by intro f; rw [code_29BF]; exact dec_b_29BF f)
  show decide ((Bytes.byte (msgAt + n)).toNat = 0) = decide (n = msgLen)
  have h := msg_zero n (by unfold msgLen; omega)
  have h2 : (Bytes.byte (msgAt + n)).toNat = 0 ↔ Bytes.byte (msgAt + n) = 0 := by
    constructor
    · intro e; exact UInt8.toNat_inj.mp e
    · intro e; rw [e]; rfl
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, h2, h]

theorem puts_29C1 (hI : Inv H s0 (.puts n 0x29C1) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.puts n 0x29D4) s' ∨ Inv H s0 (.puts n 0x29C7) s' := by
  have hv := hI.valid; vsimp hv
  bstep (by intro f; rw [code_29C1]; exact dec_b_29C1 f), 4
  all_goals have hR := hI.regs
  all_goals simp only [RegsAt, cond_4] at hR hc
  all_goals simp only [hR.2.2] at hc
  · exact of_decide_eq_true hc
  · have := of_decide_eq_true hc; simp [msgLen] at this; simp [memAt, stkAt, phaseMem, this]
  · have := of_decide_eq_false (by simpa using hc); simp [msgLen] at this hv; omega

theorem puts_29CC (hI : Inv H s0 (.puts n 0x29CC) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.puts n 0x29CF) s' := by
  have hv := hI.valid; vsimp hv
  astep (by intro f; rw [code_29CC]; exact dec_b_29CC f)
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  simp [UInt64.add_assoc]

theorem puts_29CF (hI : Inv H s0 (.puts n 0x29CF) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.puts n 0x29BC) s' := by
  have hv := hI.valid; vsimp hv
  astep (by intro f; rw [code_29CF]; exact dec_b_29CF f)
  simp [memAt, stkAt, phaseMem, show n ≠ 0 by omega]

theorem putc_29AF (hI : Inv H s0 (.putc n 0x29AF) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.putc n 0x29B2) s' := by
  astep (by intro f; rw [code_29AF]; exact dec_b_29AF f)
  all_goals simp [u8_and255]

theorem putc_29B2 (hI : Inv H s0 (.putc n 0x29B2) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.putc n 0x29B7) s' := by
  astep (by intro f; rw [code_29B2]; exact dec_b_29B2 f)
  all_goals simp [u8_and255]

theorem putc_29B7 (hI : Inv H s0 (.putc n 0x29B7) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.io n 0x285B) s' := by
  astep (by intro f; rw [code_29B7]; exact dec_b_29B7 f)

theorem io_28CD (hI : Inv H s0 (.io n 0x28CD) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.io n 0x28CF) s' := by
  astep (by intro f; rw [code_28CD]; exact dec_b_28CD f)

theorem io_28CF (hI : Inv H s0 (.io n 0x28CF) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.io n 0x28D1) s' := by
  astep (by intro f; rw [code_28CF]; exact dec_b_28CF f)

theorem io_28D1 (hI : Inv H s0 (.io n 0x28D1) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.refuse (.io n 0x28D1) 9 0x283C) s' ∨ Inv H s0 (.io n 0x28D7) s' := by
  have hv := hI.valid; vsimp hv
  bstep (by intro f; rw [code_28D1]; exact dec_b_28D1 f), 5

theorem exit_28E0 (hI : Inv H s0 (.exit n 0x28E0) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.exit n 0x28E5) s' := by
  astep (by intro f; rw [code_28E0]; exact dec_b_28E0 f)

theorem exit_28E5 (hI : Inv H s0 (.exit n 0x28E5) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.exit n 0x28E7) s' := by
  astep (by intro f; rw [code_28E5]; exact dec_b_28E5 f)

theorem exit_28E7 (hI : Inv H s0 (.exit n 0x28E7) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.exit n 0x28EC) s' := by
  astep (by intro f; rw [code_28E7]; exact dec_b_28E7 f)

theorem exit_28EC (hI : Inv H s0 (.exit n 0x28EC) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.exit n 0x28EE) s' := by
  astep (by intro f; rw [code_28EC]; exact dec_b_28EC f)

end msg

/-! ## TERMINATE -/

section term
variable {H : Hw} {s0 s s' : S} {q : Pt} {cd : Nat} (hs : SF H s0)
include hs

theorem term_283C (hI : Inv H s0 (.refuse q cd 0x283C) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.refuse q cd 0x283F) s' := by
  have hc := refuse_cd hI.valid
  astep (by intro f; rw [code_283C]; exact dec_b_283C f)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : cd < 2 ^ 64)]
  exact hR

theorem term_283F (hI : Inv H s0 (.refuse q cd 0x283F) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.refuse q cd 0x2842) s' := by
  have hc := refuse_cd hI.valid
  astep (by intro f; rw [code_283F]; exact dec_b_283F f)
  rw [Nat.mod_eq_of_lt (by omega : cd < 18446744073709551616), Nat.mod_eq_of_lt (by omega : cd * 65536 < 4294967296)]
  simp

theorem term_2842 (hI : Inv H s0 (.refuse q cd 0x2842) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.refuse q cd 0x2847) s' := by
  have hc := refuse_cd hI.valid
  astep (by intro f; rw [code_2842]; exact dec_b_2842 f)
  rw [Nat.mod_eq_of_lt (by omega : cd * 65536 < 4294967296)]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', show (45312 : UInt64).toNat = 45312 from rfl,
    show (65536 : UInt64).toNat = 65536 from rfl, or_add (n := 16) (by omega) (by omega)]
  simp only [UInt64.toNat_ofNat']
  omega

theorem term_2847 (hI : Inv H s0 (.refuse q cd 0x2847) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.refuse q cd 0x2849) s' := by
  astep (by intro f; rw [code_2847]; exact dec_b_2847 f)

theorem term_2849 (hI : Inv H s0 (.refuse q cd 0x2849) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.refuse q cd 0x284E) s' := by
  astep (by intro f; rw [code_2849]; exact dec_b_2849 f)

theorem term_284E (hI : Inv H s0 (.refuse q cd 0x284E) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.refuse q cd 0x2850) s' := by
  have hc := refuse_cd hI.valid
  astep (by intro f; rw [code_284E]; exact dec_b_284E f)
  apply UInt64.toNat_inj.mp
  rw [and32_toNat, UInt64.toNat_or, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat',
    show (45312 : UInt64).toNat = 45312 from rfl, show (65536 : UInt64).toNat = 65536 from rfl,
    show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : cd < 2 ^ 64), Nat.or_comm,
    Nat.mod_eq_of_lt (by omega : cd * 2 ^ 16 < 2 ^ 64), or_add (n := 16) (by omega) (by omega)]
  omega

theorem term_2854 (hI : Inv H s0 (.refuse q cd 0x2854) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.refuse q cd 0x2855) s' := by
  astep (by intro f; rw [code_2854]; exact dec_b_2854 f)

theorem term_2855 (hI : Inv H s0 (.refuse q cd 0x2855) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.refuse q cd 0x2856) s' := by
  astep (by intro f; rw [code_2855]; exact dec_b_2855 f)

theorem term_2856 (hI : Inv H s0 (.refuse q cd 0x2856) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.refuse q cd 0x2854) s' := by
  astep (by intro f; rw [code_2856]; exact dec_b_2856 f)

end term

/-! ## The stack: calls and returns -/

def slot (w : Nat × Nat × Nat) : Nat → Nat | 1 => w.1 | 2 => w.2.1 | _ => w.2.2

theorem stk_bytes {H : Hw} {s0 s : S} {p : Pt} (hI : Inv H s0 p s) (hp : posOf p ≤ 0x1DA) {j : Nat} (hj : 1 ≤ j ∧ j ≤ 3) :
    ∀ i < 8, s.st.mem (UInt64.ofNat (stkTop - 8 * j + i)) = wb (slot (stkAt p) j) i := by
  intro i hi
  have hx : (UInt64.ofNat (stkTop - 8 * j + i)).toNat = stkTop - 8 * j + i := by
    rw [UInt64.toNat_ofNat']; unfold stkTop; omega
  rw [hI.mem _ (ghcb_out (by rw [hx]; unfold stkTop ghcb; omega)), memAt_of hp, stkOv_eval, hx]
  have hT : stkTop = 0x1010000 := rfl
  simp only [slot]
  obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show stkTop - 8 * 1 + i - (stkTop - 8) = i by omega]; rfl
  · rw [if_neg (by omega), if_pos (by omega), show stkTop - 8 * 2 + i - (stkTop - 16) = i by omega]; rfl
  · rw [if_pos (by omega), show stkTop - 8 * 3 + i - (stkTop - 24) = i by omega]; rfl

theorem wb_mod (v i : Nat) (hi : i < 8) : wb v i = wb (v % 2 ^ 64) i := by
  unfold wb; apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

theorem stk_word {H : Hw} {s0 s : S} {p : Pt} (hI : Inv H s0 p s) (hp : posOf p ≤ 0x1DA) {j : Nat} (hj : 1 ≤ j ∧ j ≤ 3) :
    (List.range 8).foldr (fun i acc => (s.st.mem (UInt64.ofNat (stkTop - 8 * j) + .ofNat i)).toNat + 256 * acc) 0 =
      slot (stkAt p) j % 2 ^ 64 := by
  rw [fold_word]; exact word_wb (Nat.mod_lt _ (by decide)) (fun i hi => by rw [stk_bytes hI hp hj i hi, wb_mod _ _ hi])

theorem stk_priv {H : Hw} {s0 s : S} {p : Pt} (hs : SF H s0) (hI : Inv H s0 p s) {j : Nat} (hj : 1 ≤ j ∧ j ≤ 3) :
    ∀ i < 8, s.priv (UInt64.ofNat (stkTop - 8 * j) + .ofNat i) = true := by
  intro i hi
  have hx : (UInt64.ofNat (stkTop - 8 * j) + UInt64.ofNat i).toNat = stkTop - 8 * j + i := by
    rw [u64_ofNat_add, UInt64.toNat_ofNat']; unfold stkTop; omega
  exact priv_blob hs hI (by rw [hx]; unfold stkTop blobAt; omega) (by rw [hx]; unfold stkTop blobAt; omega)

theorem mem_after_loads (s : S) (l : List Nat) (f : Nat → UInt64) :
    (s.after (l.map fun i => (⟨f i, false, 0⟩ : Keyproof.Acc))).st.mem = s.st.mem := by
  funext x; refine S.after_mem_off (fun a ha hw => ?_); simp at ha; obtain ⟨i, _, rfl⟩ := ha; cases hw

section ret
variable {H : Hw} {s0 s s' : S} (hs : SF H s0)
include hs

/-- A RET at depth `j` in the blob: `retstep h, j`.  Leaves `inv_reg`'s goals about the points. -/
syntax "retstep " term "," num : tactic
set_option hygiene false in
macro_rules
  | `(tactic| retstep $hdec, $j) => `(tactic| (
      have hp := pos_le hI.valid rfl
      have hd := decode_main hs hI (by omega) hI.rip (by decide) $hdec
      have he := known_exec hd (by intro q; simp) hk
      have h4 : s.reg 4 = .ofNat (stkTop - 8 * $j) := by have := hI.rsp (by simp); simpa [depthOf, rspOf] using this
      exec_simp at he
      rw [h4, ld_priv rfl rfl (stk_priv hs hI ⟨by decide, by decide⟩), stk_word hI (by omega) ⟨by decide, by decide⟩] at he
      simp [ofNat_mod64] at he
      subst he
      have hT : stkTop = 0x1010000 := rfl
      refine inv_reg hI ⟨(by dsimp only; exact mem_after_loads _ _ _), rfl, rfl, rfl, rfl, rfl⟩ (by simp [S.after]) ⟨_, rfl, fun r hr => ?_⟩
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (intr_keep hs hI rfl) (df_keep hs hI rfl) ?_
      · simp only [List.mem_map, List.mem_range] at hr
        obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hr
        have hx : (UInt64.ofNat (stkTop - 8 * $j) + UInt64.ofNat i).toNat = stkTop - 8 * $j + i := by
          rw [u64_ofNat_add, UInt64.toNat_ofNat']; omega
        refine ⟨rfl, ?_, ?_⟩ <;> simp only [Secret0, CopyPage, hx] <;> omega))

/-- The goals `retstep` and `cstep` leave, for points that are numbers. -/
syntax "pclose" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| pclose) => `(tactic| first
    | (simp [Pt.valid, mainOffs, TakeC.ret, TakeC.at, ShareC.ret, ShareC.at]; done)
    | (simp [slot, stkAt, addrOf, TakeC.ret, TakeC.at, ShareC.ret, ShareC.at]; done)
    | (intro _; simp [depthOf, rspOf]; rfl)
    | (intro h1 h2; simp; exact hI.r15 (by simp [posOf, TakeC.at, ShareC.at]) (by simp [posOf, TakeC.at, ShareC.at]))
    | (simp [RegsAt, mainRegs, TakeC.ret, TakeC.at, ShareC.ret, ShareC.at]; done)
    | (simp [memAt, stkAt, phaseMem, mainMem, takeMem, mT5, m1, m5, TakeC.ret, TakeC.at, TakeC.prior, TakeC.lo, TakeC.hi,
        kernelAt, blobAt, validEnd_eq]; done)
    | (simp [kOf, mainK, TakeC.ret, TakeC.at, TakeC.base, nPuts, nGhcb, nShareA, nLow, TakeC.pages, ShareC.pages]; done)
    | (simp [extraAt]; done)
    | (simp [secAt, posOf, TakeC.ret, TakeC.at]; done)
    | (simp [sharedAt, posOf, TakeC.ret, TakeC.at]; done)
    | (simp [posOf, TakeC.ret, TakeC.at]; done)
    | (simp [memAt, stkAt, phaseMem, mainMem, ShareC.ret, ShareC.at, ShareC.prior]; done)
    | (simp [kOf, mainK, ShareC.base, ShareC.ret, ShareC.at, nShareA, nLow, nGhcb, ShareC.pages, ShareC.lo, ShareC.hi, ramEnd,
        msgLen]; done)
    | (simp [secAt, sharedAt, posOf, ShareC.ret, ShareC.at]; done)
    | (refine rmpAt_congr (fun u => ?_); cases u <;> decide)
    | (dsimp only; exact congrArg UInt64.ofNat (by decide)))

theorem take_22F {t : TakeC} {k : Nat} (hI : Inv H s0 (.take t k 0x22F) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.main t.ret) s' := by
  have hv := hI.valid; vsimp hv
  retstep (by intro f; rw [code_022F]; exact dec_b_022F f), 1
  all_goals subst hv
  all_goals cases t
  all_goals pclose

theorem share_24A {c : ShareC} {k : Nat} (hI : Inv H s0 (.share c k 0x24A) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.main c.ret) s' := by
  have hv := hI.valid; vsimp hv
  retstep (by intro f; rw [code_024A]; exact dec_b_024A f), 1
  all_goals subst hv
  all_goals cases c
  all_goals pclose

theorem puts_29D4 {n : Nat} (hI : Inv H s0 (.puts n 0x29D4) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.main 0x1C8) s' := by
  have hv := hI.valid; vsimp hv
  retstep (by intro f; rw [code_29D4]; exact dec_b_29D4 f), 1
  all_goals subst hv
  all_goals pclose

theorem msr_27C_g {k : Nat} (hI : Inv H s0 (.msr .ghcb k 0x27C) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.main 0x6F) s' := by
  have hv := hI.valid; vsimp hv
  retstep (by intro f; rw [code_027C]; exact dec_b_027C f), 1
  all_goals subst hv
  all_goals pclose

/-- What `retstep` leaves, for points with variables. -/
syntax "pvar" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| pvar) => `(tactic| (
      all_goals try peq
      all_goals try vgoal
      all_goals try (dsimp only; simp [slot, stkAt, addrOf, rTake, rShare, rMsr, rPutc, rExit]; done)
      all_goals try (intro _; dsimp only; simp [depthOf, rspOf]; rfl)
      all_goals try (intro h7 h8; exact hI.r15 h7 h8)
      all_goals try aregs))

theorem psc_26E_t {t : TakeC} {k : Nat} (hI : Inv H s0 (.psc (.take t) k 0x26E) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.take t k 0x1E6) s' := by
  retstep (by intro f; rw [code_026E]; exact dec_b_026E f), 2
  pvar
  all_goals simp [PscC.lo, PscC.hi]

theorem psc_26E_s {c : ShareC} {k : Nat} (hI : Inv H s0 (.psc (.share c) k 0x26E) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.share c (k + 1) 0x23A) s' := by
  retstep (by intro f; rw [code_026E]; exact dec_b_026E f), 2
  pvar
  all_goals simp [PscC.lo, PscC.hi]

theorem msr_27C_p {c : PscC} {k : Nat} (hI : Inv H s0 (.msr (.psc c) k 0x27C) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.psc c k 0x256) s' := by
  cases c
  all_goals retstep (by intro f; rw [code_027C]; exact dec_b_027C f), 3
  all_goals pvar

theorem exit_28F2 {n : Nat} (hI : Inv H s0 (.exit n 0x28F2) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.io n 0x28C5) s' := by
  retstep (by intro f; rw [code_28F2]; exact dec_b_28F2 f), 3
  pvar

theorem io_28DF {n : Nat} (hI : Inv H s0 (.io n 0x28DF) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.puts (n + 1) 0x29CC) s' := by
  retstep (by intro f; rw [code_28DF]; exact dec_b_28DF f), 2
  pvar

end ret

/-! ## TAKE's REP STOSQ -/

theorem take_range (t : TakeC) : t.lo % 4096 = 0 ∧ t.lo + 0x1000 * t.pages = t.hi ∧ t.hi ≤ 0xA8000000 ∧
    (t = .low → t.hi ≤ 0xA0000) ∧ (t ≠ .low → kernelAt ≤ t.lo) := by
  cases t <;> simp [TakeC.lo, TakeC.hi, TakeC.pages, kernelAt, blobAt, validEnd_eq]

/-- A byte of the page TAKE is at, once validated, is the guest's alone. -/
theorem take_priv {H : Hw} {s0 s : S} {p : Pt} {t : TakeC} {k : Nat} (hs : SF H s0) (hI : Inv H s0 p s)
    (hpos : posOf p = t.at) (hk : k < t.pages) (hv : vAt p t = 0x1000 * k + 0x1000) {x : UInt64}
    (h1 : t.lo + 0x1000 * k ≤ x.toNat) (h2 : x.toNat < t.lo + 0x1000 * k + 0x1000) : s.priv x = true := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := take_range t
  have hlt : x.toNat < 2 ^ 32 := by omega
  have hsh : s.st.shared x = false := by
    rw [hI.shared]; unfold sharedAt
    split
    · rename_i hc
      have : t ≠ .low := by rintro rfl; simp [hpos, TakeC.at] at hc
      simp only [decide_eq_false_iff_not]; unfold SharedRegion ramEnd
      have := r5 this; unfold kernelAt at this
      cases t <;> simp [TakeC.lo, TakeC.hi, TakeC.pages, blobAt, validEnd_eq] at * <;> omega
    · rename_i hc
      have ht : t = .low := by cases t <;> simp_all [TakeC.at]
      cases h : s0.st.shared x
      · rfl
      · have := (hs.shared x hlt).mp h; have := r4 ht; omega
  have hrmp : s.st.rmp (pageOf x) = true := by
    rw [hI.rmp]; unfold rmpAt
    have hp : (pageOf x).toNat = t.lo + 0x1000 * k := by rw [pageOf_toNat]; omega
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq]
    right
    refine ⟨by rw [hp]; omega, t, by cases t <;> simp [takes], ?_⟩
    rw [hp, hv]; omega
  simp [S.priv, hlt, hsh, hrmp]

/-- `memAt_q8`, for eight bytes below the stack or above it. -/
theorem memAt_q8g {c : Nat} {m0 : UInt64 → UInt8} {p p' : Pt} (h1 : posOf p ≤ 0x1DA) (h2 : posOf p' ≤ 0x1DA)
    (hw : stkAt p' = stkAt p) (a : UInt64) (ha : a.toNat + 8 ≤ stkTop - 24 ∨ stkTop ≤ a.toNat) (ha2 : a.toNat + 8 ≤ 2 ^ 32)
    (g : Nat → UInt8)
    (hph : ∀ x : UInt64, phaseMem c m0 p' x = if (x - a).toNat < 8 then g (x - a).toNat else phaseMem c m0 p x) (x : UInt64) :
    memAt c p' m0 x = if (x - a).toNat < 8 then g (x - a).toNat else memAt c p m0 x := by
  rw [memAt_of h2, memAt_of h1, hw]
  by_cases gx : x.toNat < stkTop - 24 ∨ stkTop ≤ x.toNat
  · rw [stkOv_out _ _ gx, stkOv_out _ _ gx]; exact hph x
  · have hn : ¬ (x - a).toNat < 8 := fun h => by
      have := (sub_toNat_lt (by omega)).mp h; unfold stkTop at *; omega
    rw [if_neg hn]; exact stkOv_in _ _ _ (by omega)

section zpage
variable {H : Hw} {s0 s s' : S} {t : TakeC} {k : Nat} (hs : SF H s0)
include hs

theorem zpage_step {i : Nat} (hi : i < 512) (hI : Inv H s0 (.zpage t k i) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.zpage t k (i + 1)) s' := by
  have hv := hI.valid; simp only [Pt.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨r1, r2, r3, r4, r5⟩ := take_range t
  have hpl := pos_le hI.valid rfl
  have hd := decode_main hs hI (by omega) hI.rip (by decide) (fun f => by rw [code_021C]; exact dec_b_021C f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h12, h13, h7, h0, h1⟩ := hR
  have e7 : ∀ j < 8, s.reg 7 + UInt64.ofNat j = .ofNat (t.lo + 0x1000 * k + 8 * i + j) := fun j hj => by rw [h7, u64_ofNat_add]
  have hst : ∀ j < Str.stosq.size, s.priv (s.reg 7 + .ofNat j) = true := fun j hj => by
    simp [Str.size] at hj; rw [e7 j hj]
    exact take_priv hs hI rfl hv.1 (by simp [vAt]) (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat']; omega)
  rw [exec_rep _ (hI.df_false hs) (by rw [h1]; intro e; have := congrArg UInt64.toNat e; simp at this; omega)
    (fun h => by simp [Str.moves] at h) hst] at he
  cases he
  have ha : s.reg 7 = UInt64.ofNat (t.lo + 0x1000 * k + 8 * i) := h7
  refine inv_store hs hI (fun x hx => ?_) (by simp only [posOf] at hpl ⊢; omega) ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨_, rfl, fun r hr => ?_⟩ (by simp [Pt.valid]; omega) ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl)
    (by simp [posOf])
  · simp only [repNext, repVal, Str.moves, Str.size, Bool.false_eq_true, if_false, S.set_st, List.nil_append, h0]
    rw [show stAcc (s.reg 7) 8 ((0 : UInt64).toNat % 256 ^ 8) =
      (List.range 8).map fun j => (⟨s.reg 7 + .ofNat j, true, (fun _ => (0 : UInt8)) j⟩ : Keyproof.Acc) from rfl,
      after_store8, ha,
      memAt_q8g (p := .zpage t k i) (p' := .zpage t k (i + 1)) (by omega) (by simp only [posOf] at hpl ⊢; omega) rfl
        (UInt64.ofNat (t.lo + 0x1000 * k + 8 * i))
        (by rw [UInt64.toNat_ofNat']; unfold stkTop; cases t <;> simp [TakeC.lo, TakeC.hi, TakeC.pages, kernelAt, blobAt,
          validEnd_eq] at hv ⊢ <;> omega) (by rw [UInt64.toNat_ofNat']; omega) (fun _ => 0) (fun y => by
          simp only [phaseMem, takeMem]
          rw [show 0x1000 * k + 8 * (i + 1) = 0x1000 * k + 8 * i + 8 by omega]
          cases t <;> simp only [mT5, mT0, mR1, mR2, mR3, mR4, zr] <;>
            (rw [ovl_succ8 _ _ _ _ (by simp [TakeC.lo, TakeC.hi, TakeC.pages, kernelAt, blobAt, validEnd_eq] at *; omega)];
             simp only [TakeC.lo, Nat.add_assoc]; try rfl))]
    split
    · rfl
    · exact hI.mem x hx
  · obtain ⟨acc, hacc, rfl⟩ := List.mem_map.mp hr
    simp only [List.nil_append] at hacc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hacc
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    have := hst j (List.mem_range.mp hj); unfold S.priv at this; simp at this; exact this.1.2
  · simp only [repNext, S.set_rip, S.after_rip]; exact hI.rip
  · intro _; simp [repNext, depthOf, rspOf]; exact hI.rsp (by simp)
  · intro h7' h8'; simp [repNext]; exact hI.r15 h7' h8'
  · simp only [RegsAt, repNext, S.set, Str.size, Str.moves, S.after_reg]
    simp only [h12, h13, h7, h0, h1]
    simp (config := { decide := true }) only [if_false, if_true, Bool.false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · trivial
    · trivial
    · rw [u64_ofNat_add]; congr 1
    · trivial
    · apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat']; simp; omega)]
      simp only [UInt64.toNat_ofNat', UInt64.toNat_one]; omega
  · exact rmpAt_congr (fun u => by simp [vAt])

theorem zpage_done (hI : Inv H s0 (.zpage t k 512) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.take t k 0x21F) s' := by
  have hpl := pos_le hI.valid rfl
  have hd := decode_main hs hI (by omega) hI.rip (by decide) (fun f => by rw [code_021C]; exact dec_b_021C f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  have h1 : s.reg 1 = 0 := hR.2.2.2.2
  rw [exec_rep_done _ (hI.df_false hs) h1] at he
  cases he
  refine inv_reg hI ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨[], by simp, by simp⟩
    (by vgoal) ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
  · show s.rip + _ = _; rw [hI.rip]; simp only [addrOf]; decide
  · intro _; exact hI.rsp (by simp)
  · intro h7 h8; exact hI.r15 h7 h8
  · simp only [RegsAt]; exact ⟨hR.1, hR.2.1, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  · funext x; simp [memAt, stkAt, phaseMem, takeMem]
  · exact rmpAt_congr (fun u => by simp [vAt])

end zpage

/-! ## Calls -/

theorem stkOv_set {w w' : Nat × Nat × Nat} {j : Nat} (hj : j = 2 ∨ j = 3) (h1 : w'.1 = w.1)
    (h2 : j = 3 → w'.2.1 = w.2.1) (h3 : j = 2 → w'.2.2 = w.2.2) (m : UInt64 → UInt8) (x : UInt64) :
    stkOv w' m x = if (x - .ofNat (stkTop - 8 * j)).toNat < 8 then wb (slot w' j) (x - .ofNat (stkTop - 8 * j)).toNat
      else stkOv w m x := by
  have hT : stkTop = 0x1010000 := rfl
  have ha : (UInt64.ofNat (stkTop - 8 * j)).toNat = stkTop - 8 * j := by rw [UInt64.toNat_ofNat']; omega
  have hiff : (x - UInt64.ofNat (stkTop - 8 * j)).toNat < 8 ↔ stkTop - 8 * j ≤ x.toNat ∧ x.toNat < stkTop - 8 * j + 8 := by
    rw [sub_toNat_lt (by rw [ha]; omega), ha]
  rw [stkOv_eval, stkOv_eval]
  by_cases g : stkTop - 8 * j ≤ x.toNat ∧ x.toNat < stkTop - 8 * j + 8
  · rw [if_pos (hiff.mpr g), sub_toNat_eq (by rw [ha]; omega), ha]
    rcases hj with rfl | rfl
    · rw [if_neg (by omega), if_pos (by omega)]; rfl
    · rw [if_pos (by omega)]; rfl
  · rw [if_neg (fun h => g (hiff.mp h))]
    rcases hj with rfl | rfl
    · rw [h1, h3 rfl]
      by_cases g1 : stkTop - 24 ≤ x.toNat ∧ x.toNat < stkTop - 16
      · rw [if_pos g1, if_pos g1]
      · rw [if_neg g1, if_neg g1, if_neg (show ¬ (stkTop - 16 ≤ x.toNat ∧ x.toNat < stkTop - 8) by omega),
          if_neg (show ¬ (stkTop - 16 ≤ x.toNat ∧ x.toNat < stkTop - 8) by omega)]
    · rw [h1, h2 rfl, if_neg (show ¬ (stkTop - 24 ≤ x.toNat ∧ x.toNat < stkTop - 16) by omega),
        if_neg (show ¬ (stkTop - 24 ≤ x.toNat ∧ x.toNat < stkTop - 16) by omega)]

theorem mem_call {H : Hw} {s0 s : S} {p p' : Pt} {j : Nat} (hI : Inv H s0 p s) (hp : posOf p ≤ 0x1DA) (hp' : posOf p' ≤ 0x1DA)
    (hj : j = 2 ∨ j = 3) (h1 : (stkAt p').1 = (stkAt p).1) (h2 : j = 3 → (stkAt p').2.1 = (stkAt p).2.1)
    (h3 : j = 2 → (stkAt p').2.2 = (stkAt p).2.2) (hph : phaseMem H.cpos s0.st.mem p' = phaseMem H.cpos s0.st.mem p)
    {v : Nat} (hv : slot (stkAt p') j = v) {x : UInt64} (hx : ¬ GhcbPage x) :
    (if (x - UInt64.ofNat (stkTop - 8 * j)).toNat < 8 then UInt8.ofNat (v / 256 ^ (x - UInt64.ofNat (stkTop - 8 * j)).toNat)
      else s.st.mem x) = memAt H.cpos p' s0.st.mem x := by
  rw [memAt_of hp', stkOv_set hj h1 h2 h3, hph, hv]
  split
  · rfl
  · rw [hI.mem x hx, memAt_of hp]

/-- A CALL from depth `j - 1`: `cstep h, j`.  Leaves `inv_store`'s goals about the points. -/
syntax "cstep " term "," num : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cstep $hdec, $j) => `(tactic| (
      have hp := pos_le hI.valid rfl
      have hd := decode_main hs hI (by omega) hI.rip (by decide) $hdec
      have he := known_exec hd (by intro q; simp) hk
      have h4 : s.reg 4 = .ofNat (stkTop - 8 * ($j - 1)) := by have := hI.rsp (by simp); simpa [depthOf, rspOf] using this
      have ha : s.reg 4 - 8 = UInt64.ofNat (stkTop - 8 * $j) := by rw [h4]; decide
      have hT : stkTop = 0x1010000 := rfl
      have ea : ∀ i < 8, (s.reg 4 - 8 + UInt64.ofNat i).toNat = stkTop - 8 * $j + i := fun i hi => by
        rw [ha, u64_ofNat_add, UInt64.toNat_ofNat']; omega
      have hpv : ∀ i < 8, s.priv (s.reg 4 - 8 + .ofNat i) = true := fun i hi =>
        priv_blob hs hI (by rw [ea i hi]; unfold blobAt; omega) (by rw [ea i hi]; unfold blobAt; omega)
      exec_simp at he
      rw [st_some (fun i hi => ⟨ok_priv (hpv i hi), by rw [ea i hi]; unfold Keyproof.codePage; omega⟩)] at he
      simp at he
      subst he
      have hr := congrArg UInt64.toNat hI.rip
      rw [UInt64.toNat_ofNat'] at hr
      simp only [addrOf] at hr
      rw [Nat.mod_eq_of_lt (by unfold blobAt; omega)] at hr
      refine inv_store hs hI (fun x hx => ?_) (by simp only [posOf] at hp ⊢; omega) ⟨rfl, rfl, rfl, rfl, rfl⟩
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, fun r hr => ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
      rotate_left
      · simp at hr; obtain ⟨i, hi, rfl⟩ := hr
        refine ⟨fun _ => ?_, fun h => by cases h⟩
        have := hpv i hi; unfold S.priv at this; simp at this; exact this.1.2
      all_goals try (rw [after_store8, ha]; refine mem_call hI (by omega) (by simp only [posOf] at hp ⊢; omega) (by decide) ?_ ?_ ?_ ?_ ?_ hx)))

/-- What `cstep` leaves. -/
syntax "ccl" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| ccl) => `(tactic| (
      all_goals try (simp [stkAt]; done)
      all_goals try (intro _; simp [stkAt]; done)
      all_goals try (simp [phaseMem]; done)
      all_goals try peq
      all_goals try vgoal
      all_goals try (rw [ha]; simp [depthOf, rspOf]; done)
      all_goals try (intro h7 h8; exact hI.r15 h7 h8)
      all_goals try (show slot _ _ = _; simp only [hr, slot, stkAt]; decide)
      all_goals try aregs))

section calls
variable {H : Hw} {s0 s s' : S} (hs : SF H s0)
include hs

theorem take_1E1 {t : TakeC} {k : Nat} (hI : Inv H s0 (.take t k 0x1E1) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.psc (.take t) k 0x24B) s' := by
  cstep (by intro f; rw [code_01E1]; exact dec_b_01E1 f), 2
  ccl
  all_goals try simp [PscC.lo, PscC.hi, PscC.op, u8_and255]

theorem share_235 {c : ShareC} {k : Nat} (hI : Inv H s0 (.share c k 0x235) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.psc (.share c) k 0x24B) s' := by
  cstep (by intro f; rw [code_0235]; exact dec_b_0235 f), 2
  ccl
  all_goals try (cases c <;> simp [stkAt, ShareC.prior, PscC.lo, PscC.hi, PscC.op])

theorem psc_251 {c : PscC} {k : Nat} (hI : Inv H s0 (.psc c k 0x251) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.msr (.psc c) k 0x26F) s' := by
  cases c
  all_goals cstep (by intro f; rw [code_0251]; exact dec_b_0251 f), 3
  all_goals ccl

theorem puts_29C7 {n : Nat} (hI : Inv H s0 (.puts n 0x29C7) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.putc n 0x29AF) s' := by
  cstep (by intro f; rw [code_29C7]; exact dec_b_29C7 f), 2
  ccl
  all_goals try simp [PscC.lo, PscC.hi, PscC.op, u8_and255]

theorem io_28C0 {n : Nat} (hI : Inv H s0 (.io n 0x28C0) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.exit n 0x28E0) s' := by
  cstep (by intro f; rw [code_28C0]; exact dec_b_28C0 f), 3
  ccl
  all_goals try simp [PscC.lo, PscC.hi, PscC.op, u8_and255]

end calls

/-! ## Loads -/

/-- A 64-bit load to a register from an absolute address: what `exec` does, whatever the bytes. -/
theorem ld_acc {c : Keyproof.C} {a : UInt64} {n v : Nat} {e : List Keyproof.Acc} (h : c.ld a n = some (v, e)) :
    e = ldAcc a n := by
  unfold Keyproof.C.ld at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; rfl
  · cases h

theorem exec_mov_ld {H : Hw} {next : UInt64} {s s' : S} {d : Nat} {disp : UInt64}
    (he : exec H next s (.k (.mov .q (.reg d) (.mem ⟨none, none, disp, false⟩))) = some s') :
    ∃ v, s' = { (s.after (ldAcc disp 8)).set d (.ofNat v) with rip := next } := by
  unfold exec at he
  simp only [isSse, Bool.false_and, Bool.false_eq_true, if_false, Option.map_eq_some_iff] at he
  obtain ⟨⟨c, e⟩, h1, rfl⟩ := he
  simp only [Keyproof.exec, Keyproof.C.get, Keyproof.C.put, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at h1
  obtain ⟨⟨v, e1⟩, hl, ⟨c2, e2⟩, hp, h3⟩ := h1
  simp only [Option.some.injEq, Prod.mk.injEq] at hp h3
  obtain ⟨rfl, rfl⟩ := hp
  obtain ⟨rfl, rfl⟩ := h3
  have he1 := ld_acc hl
  simp only [Keyproof.C.ea] at he1
  refine ⟨v % 2 ^ 64, ?_⟩
  subst he1
  simp [S.set, Keyproof.C.set, Keyproof.mask, Keyproof.W.bits]
  exact ⟨rfl, rfl, rfl⟩

theorem exec_movzx_ld {H : Hw} {next : UInt64} {s s' : S} {d : Nat} {a : Keyproof.Addr}
    (he : exec H next s (.movzx d (.mem a)) = some s') :
    ∃ v, s.ld (s.kc.ea next a) 1 = some (v, ldAcc (s.kc.ea next a) 1) ∧
      s' = { (s.after (ldAcc (s.kc.ea next a) 1)).set d (.ofNat v) with rip := next } := by
  unfold exec at he
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨⟨v, e⟩, h1, rfl⟩ := he
  have he1 := ld_acc h1
  subst he1
  exact ⟨v, h1, rfl⟩

theorem take_mem {H : Hw} {s0 s : S} {t : TakeC} {k o : Nat} (hs : SF H s0) (hI : Inv H s0 (.take t k o) s)
    (ho : 0x204 ≤ o ∧ o ≤ 0x21F) {x : UInt64} (h1 : t.lo + 0x1000 * k ≤ x.toNat) (h2 : x.toNat < t.lo + 0x1000 * k + 0x1000) :
    s.priv x = true := by
  have hv := hI.valid
  simp only [Pt.valid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  have hk : k < t.pages := by
    rcases hv with (⟨hk, _⟩ | ⟨⟨_, _⟩, h⟩) | ⟨_, h⟩
    · exact hk
    · omega
    · omega
  exact take_priv hs hI rfl hk (by simp [vAt]; omega) h1 h2

section loads
variable {H : Hw} {s0 s s' : S} (hs : SF H s0)
include hs

/-- A 64-bit load from the GHCB at `disp` (`lstep h`).  Leaves `inv_reg`'s goals about the points. -/
syntax "lstep " term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| lstep $hdec) => `(tactic| (
      have hp := pos_le hI.valid rfl
      have hd := decode_main hs hI (by omega) hI.rip (by decide) $hdec
      have he := known_exec hd (by intro q; simp) hk
      obtain ⟨v, rfl⟩ := exec_mov_ld he
      refine inv_reg hI ⟨(by dsimp only [ldAcc, S.set]; exact mem_after_loads _ _ _), rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        ⟨_, rfl, fun r hr => ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (intr_keep hs hI rfl) (df_keep hs hI rfl) ?_
      · simp only [ldAcc, List.mem_map, List.mem_range] at hr
        obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hr
        refine ⟨rfl, ?_, ?_⟩ <;> simp [Secret0, CopyPage, UInt64.toNat_add, UInt64.toNat_ofNat'] <;> omega
      all_goals try peq
      all_goals try vgoal
      all_goals try (show _ + _ = _; rw [hI.rip]; simp only [addrOf]; decide)
      all_goals try (intro _; exact hI.rsp (by simp))
      all_goals try (intro h7 h8; exact hI.r15 h7 h8)
      all_goals try (simp [posOf])
      all_goals try aregs))

theorem io_28C5 {n : Nat} (hI : Inv H s0 (.io n 0x28C5) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.io n 0x28CD) s' := by
  lstep (by intro f; rw [code_28C5]; exact dec_b_28C5 f)

theorem io_28D7 {n : Nat} (hI : Inv H s0 (.io n 0x28D7) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.io n 0x28DF) s' := by
  lstep (by intro f; rw [code_28D7]; exact dec_b_28D7 f)

theorem take_204 {t : TakeC} {k : Nat} (hI : Inv H s0 (.take t k 0x204) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.take t k 0x209) s' := by
  have hp := pos_le hI.valid rfl
  have hd := decode_main hs hI (by omega) hI.rip (by decide) (by intro f; rw [code_0204]; exact dec_b_0204 f)
  have he := known_exec hd (by intro q; simp) hk
  obtain ⟨v, -, rfl⟩ := exec_movzx_ld he
  have hR := hI.regs
  simp only [RegsAt] at hR
  have hea : s.kc.ea (s.rip + UInt64.ofNat 5) ⟨some 12, none, 0, false⟩ = .ofNat (t.lo + 0x1000 * k) := by
    simp [Keyproof.C.ea, S.kc, hR.1]
  obtain ⟨r1, r2, r3, r4, r5⟩ := take_range t
  have hv := hI.valid; vsimp hv
  have hx : (UInt64.ofNat (t.lo + 0x1000 * k)).toNat = t.lo + 0x1000 * k := by rw [UInt64.toNat_ofNat']; omega
  refine inv_gen hs hI (by simp only [posOf] at hp ⊢; omega) (fun x hx => ?_) (hI.rmp.trans (by peq)) rfl
    (hI.trace.trans (by peq)) ⟨rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, ?_⟩ (by vgoal) ?_ ?_ ?_ ?_ rfl rfl ?_
  · dsimp only; simp only [S.set_st, ldAcc]; rw [mem_after_loads, hI.mem x hx]; peq
  · intro r hr
    simp only [ldAcc, List.map_map, List.mem_map, List.mem_range] at hr
    obtain ⟨i, hi, rfl⟩ := hr
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨?_, ?_, ?_⟩
    · intro h; simp at h
    · intro _
      simp only [Function.comp, hea, Secret0, UInt64.add_zero, hx]
      cases t <;> simp [TakeC.lo, TakeC.hi, TakeC.pages, kernelAt, blobAt, validEnd_eq] at hv ⊢ <;> omega
    · intro _ _; left; exact hI.rip
  all_goals try (show _ + _ = _; rw [hI.rip]; simp only [addrOf]; decide)
  all_goals try (intro _; exact hI.rsp (by simp))
  all_goals try (intro h7 h8; exact hI.r15 h7 h8)
  all_goals try (simp [posOf])
  all_goals try aregs

theorem take_209 {t : TakeC} {k : Nat} (hI : Inv H s0 (.take t k 0x209) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.take t k 0x212) s' := by
  have hp := pos_le hI.valid rfl
  have hd := decode_main hs hI (by omega) hI.rip (by decide) (by intro f; rw [code_0209]; exact dec_b_0209 f)
  have he := known_exec hd (by intro q; simp) hk
  obtain ⟨v, -, rfl⟩ := exec_movzx_ld he
  have hR := hI.regs
  simp only [RegsAt] at hR
  have hea : s.kc.ea (s.rip + UInt64.ofNat 9) ⟨some 12, none, 4095, false⟩ = .ofNat (t.lo + 0x1000 * k + 4095) := by
    simp [Keyproof.C.ea, S.kc, hR.1]
  obtain ⟨r1, r2, r3, r4, r5⟩ := take_range t
  have hv := hI.valid; vsimp hv
  have hx : (UInt64.ofNat (t.lo + 0x1000 * k + 4095)).toNat = t.lo + 0x1000 * k + 4095 := by rw [UInt64.toNat_ofNat']; omega
  refine inv_gen hs hI (by simp only [posOf] at hp ⊢; omega) (fun x hx => ?_) (hI.rmp.trans (by peq)) rfl
    (hI.trace.trans (by peq)) ⟨rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, ?_⟩ (by vgoal) ?_ ?_ ?_ ?_ rfl rfl ?_
  · dsimp only; simp only [S.set_st, ldAcc]; rw [mem_after_loads, hI.mem x hx]; peq
  · intro r hr
    simp only [ldAcc, List.map_map, List.mem_map, List.mem_range] at hr
    obtain ⟨i, hi, rfl⟩ := hr
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨?_, ?_, ?_⟩
    · intro h; simp at h
    · intro _
      simp only [Function.comp, hea, Secret0, UInt64.add_zero, hx]
      cases t <;> simp [TakeC.lo, TakeC.hi, TakeC.pages, kernelAt, blobAt, validEnd_eq] at hv ⊢ <;> omega
    · intro _ _; right; exact hI.rip
  all_goals try (show _ + _ = _; rw [hI.rip]; simp only [addrOf]; decide)
  all_goals try (intro _; exact hI.rsp (by simp))
  all_goals try (intro h7 h8; exact hI.r15 h7 h8)
  all_goals try (simp [posOf])
  all_goals try aregs

theorem puts_29BC {n : Nat} (hI : Inv H s0 (.puts n 0x29BC) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.puts n 0x29BF) s' := by
  have hp := pos_le hI.valid rfl
  have hd := decode_main hs hI (by omega) hI.rip (by decide) (by intro f; rw [code_29BC]; exact dec_b_29BC f)
  have he := known_exec hd (by intro q; simp) hk
  obtain ⟨v, hl, rfl⟩ := exec_movzx_ld he
  have hR := hI.regs
  simp only [RegsAt] at hR
  have hv := hI.valid; vsimp hv
  have hea : s.kc.ea (s.rip + UInt64.ofNat 3) ⟨some 6, none, 0, false⟩ = .ofNat (blobAt + msgAt + n) := by
    simp [Keyproof.C.ea, S.kc, hR.1]
  have hx : (UInt64.ofNat (blobAt + msgAt + n)).toNat = blobAt + msgAt + n := by
    rw [UInt64.toNat_ofNat']; unfold blobAt msgAt; omega
  have h0 : (UInt64.ofNat 0 : UInt64) = 0 := rfl
  have hpv : ∀ i < 1, s.priv (UInt64.ofNat (blobAt + msgAt + n) + .ofNat i) = true := fun i hi => by
    have : i = 0 := by omega
    subst this
    exact priv_blob hs hI (by rw [h0, UInt64.add_zero, hx]; omega) (by rw [h0, UInt64.add_zero, hx]; unfold blobAt msgAt; omega)
  rw [hea] at hl
  unfold S.ld at hl
  rw [ld_priv rfl rfl hpv] at hl
  simp only [Option.some.injEq, Prod.mk.injEq] at hl
  have hb : s.st.mem (UInt64.ofNat (blobAt + msgAt + n) + .ofNat 0) = Bytes.byte (msgAt + n) := by
    rw [h0, UInt64.add_zero, hI.mem _ (ghcb_out (by rw [hx]; unfold ghcb blobAt msgAt; omega)),
      memAt_q (by unfold Quiet; rw [hx]; unfold stkTop blobAt msgAt; omega) hI.valid (by omega), Nat.add_assoc,
      hs.blob _ (by unfold msgAt; omega)]
  have hv' : v = (Bytes.byte (msgAt + n)).toNat := by
    rw [← hl.1]; simp only [List.range, List.range.loop, List.foldr, hb]; omega
  rw [hea]
  refine inv_reg hI ⟨(by dsimp only; simp only [S.set_st, ldAcc]; exact mem_after_loads _ _ _), rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, fun r hr => ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (intr_keep hs hI rfl) (df_keep hs hI rfl) ?_
  · simp only [ldAcc, List.mem_map, List.mem_range] at hr
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hr
    have : i = 0 := by omega
    subst this
    refine ⟨rfl, ?_, ?_⟩ <;> simp only [Secret0, CopyPage, h0, UInt64.add_zero, hx] <;> unfold blobAt msgAt <;> omega
  all_goals try peq
  all_goals try vgoal
  all_goals try (show _ + _ = _; rw [hI.rip]; simp only [addrOf]; decide)
  all_goals try (intro _; exact hI.rsp (by simp))
  all_goals try (intro h7 h8; exact hI.r15 h7 h8)
  all_goals try (simp [posOf])
  all_goals try (exact hI.rsp (by simp))
  all_goals try (simp only [RegsAt]; refine ⟨hR.1, fun _ => ?_, fun _ => ?_⟩)
  · rw [S.set_reg_same, hv']; apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (by have := (Bytes.byte (msgAt + n)).toNat_lt; omega)]
  · omega

end loads

/-! ## IO-INFO's stores to the GHCB -/

/-- The records of a store at `a`: `n` bytes from `a`. -/
def StAt (a : UInt64) (n : Nat) (e : List Keyproof.Acc) : Prop :=
  ∀ r ∈ e, r.write = true ∧ ∃ i < n, r.addr = a + .ofNat i

theorem st_at {c c' : Keyproof.C} {a : UInt64} {n v : Nat} {e : List Keyproof.Acc} (h : c.st a n v = some (c', e)) :
    c'.reg = c.reg ∧ c'.rip = c.rip ∧ c'.xmm = c.xmm ∧ c'.fl = c.fl ∧ StAt a n e := by
  unfold Keyproof.C.st at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, rfl, rfl, rfl, fun r hr => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact ⟨rfl, i, List.mem_range.mp hi, rfl⟩
  · cases h

/-- A MOV of a register or an immediate to an absolute address. -/
theorem exec_mov_st {H : Hw} {next : UInt64} {s s' : S} {w : Keyproof.W} {disp : UInt64} {src : Keyproof.Opd}
    (hsrc : ∀ a, src ≠ .mem a)
    (he : exec H next s (.k (.mov w (.mem ⟨none, none, disp, false⟩) src)) = some s') :
    ∃ e, StAt disp (w.bits / 8) e ∧ s' = { s.after e with rip := next } := by
  unfold exec at he
  simp only [isSse, Bool.false_and, Bool.false_eq_true, if_false, Option.map_eq_some_iff] at he
  obtain ⟨⟨c, e⟩, h1, rfl⟩ := he
  simp only [Keyproof.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h1
  obtain ⟨⟨v, e1⟩, hg, ⟨c2, e2⟩, hp, h3⟩ := h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  have he1 : e1 = [] := by
    cases src with
    | reg r => simp only [Keyproof.C.get, Option.some.injEq, Prod.mk.injEq] at hg; exact hg.2.symm
    | imm v => simp only [Keyproof.C.get, Option.some.injEq, Prod.mk.injEq] at hg; exact hg.2.symm
    | mem a => exact absurd rfl (hsrc a)
  subst he1
  simp only [Keyproof.C.put, Keyproof.C.ea] at hp
  obtain ⟨g1, g2, g3, g4, g5⟩ := st_at hp
  refine ⟨e2, by simpa using g5, ?_⟩
  simp only [List.nil_append, g1, g2, g3, g4]
  rfl

/-- MOV m8, imm8 / MOV m16, imm16 at an absolute address. -/
theorem exec_storeImm {H : Hw} {next : UInt64} {s s' : S} {n : Nat} {disp v : UInt64}
    (he : exec H next s (.storeImm n ⟨none, none, disp, false⟩ v) = some s') :
    ∃ e, StAt disp n e ∧ s' = { s.after e with rip := next } := by
  unfold exec at he
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨e, h1, rfl⟩ := he
  unfold S.wr at h1
  split at h1
  · simp only [Option.some.injEq] at h1
    subst h1
    refine ⟨(List.range n).map fun i => ⟨s.kc.ea next ⟨none, none, disp, false⟩ + .ofNat i, true,
      UInt8.ofNat (v.toNat / 256 ^ i)⟩, fun r hr => ?_, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact ⟨rfl, i, List.mem_range.mp hi, by simp [Keyproof.C.ea]⟩
  · cases h1

/-- After stores to the GHCB, the invariant at the next point (all but RIP and the registers the same). -/
theorem inv_ghcb {H : Hw} {s0 s : S} {p p' : Pt} {e : List Keyproof.Acc} {next disp : UInt64} {n : Nat}
    (hs : SF H s0) (hI : Inv H s0 p s) (he : StAt disp n e)
    (hg : ∀ i < n, GhcbPage (disp + .ofNat i))
    (hv : p'.valid = true) (hrip : next = .ofNat (addrOf p')) (hrsp : rspOf p' = rspOf p) (hpos : posOf p' = posOf p)
    (hp2 : posOf p ≤ 0x1DA) (hregs : RegsAt H s0 p' { s.after e with rip := next })
    (hm : memAt H.cpos p' s0.st.mem = memAt H.cpos p s0.st.mem) (hr : rmpAt p' s0.st.rmp = rmpAt p s0.st.rmp)
    (hk : kOf p' = kOf p) (hx : extraAt p' = extraAt p) (hns : ∀ i, p ≠ .sec i) (hns' : ∀ i, p' ≠ .sec i)
    (hp0 : p ≠ .main 0) :
    Inv H s0 p' { s.after e with rip := next } := by
  have hsec : secAt p' = secAt p := by
    cases p' <;> cases p <;> simp_all [secAt]
  refine inv_gen hs hI (by rw [hpos]; exact hp2) (fun x hx => ?_) (by rw [hr]; exact hI.rmp) rfl
    (by rw [hk, hx]; exact hI.trace) ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨_, rfl, fun r hr => ?_⟩ hv hrip (fun _ => by rw [hrsp]; exact hI.rsp hp0)
    (fun h1 h2 => hI.r15 (hpos ▸ h1) (hpos ▸ h2)) hregs (by unfold sharedAt; rw [hpos]) hsec
    (fun b _ => by rw [hpos])
  · show (s.after e).st.mem x = _
    rw [S.after_mem_off (fun a ha hw => ?_), hm]
    · exact hI.mem x hx
    · obtain ⟨-, i, hi, hia⟩ := he a ha
      intro h; exact hx (h ▸ hia ▸ hg i hi)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hw, i, hi, hia⟩ := he a ha
    refine ⟨fun _ _ => .inl (hia ▸ hg i hi), fun h => by simp [hw] at h, fun h => by simp [hw] at h⟩

/-- A store to the GHCB (`gst h, x` with `x` the shape lemma: `exec_mov_st (by intro _ h; cases h)` or `exec_storeImm`). -/
syntax "gst " term "," term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| gst $hdec, $ex) => `(tactic| (
      have hp := pos_le hI.valid rfl
      have hd := decode_main hs hI (by omega) hI.rip (by decide) $hdec
      have he := known_exec hd (by intro q; simp) hk
      obtain ⟨e, hst, rfl⟩ := $ex he
      refine inv_ghcb hs hI hst (fun i hi => ?_) (by vgoal) ?_ rfl rfl (by simp only [posOf] at hp ⊢; omega) ?_
        (by peq) (by peq) (by peq) (by peq) (by simp) (by simp) (by simp)
      · try simp only [Keyproof.W.bits] at hi
        simp [GhcbPage, ghcb, UInt64.toNat_add]; omega
      · rw [hI.rip]; simp only [addrOf]; decide
      · aregs))

section ghcb
variable {H : Hw} {s0 s s' : S} {n : Nat} (hs : SF H s0)
include hs

theorem io_285B (hI : Inv H s0 (.io n 0x285B) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.io n 0x2867) s' := by
  gst (by intro f; rw [code_285B]; exact dec_b_285B f), exec_mov_st (by intro _ h; cases h)
theorem io_2867 (hI : Inv H s0 (.io n 0x2867) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.io n 0x2873) s' := by
  gst (by intro f; rw [code_2867]; exact dec_b_2867 f), exec_mov_st (by intro _ h; cases h)
theorem io_2873 (hI : Inv H s0 (.io n 0x2873) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.io n 0x287B) s' := by
  gst (by intro f; rw [code_2873]; exact dec_b_2873 f), exec_mov_st (by intro _ h; cases h)
theorem io_287B (hI : Inv H s0 (.io n 0x287B) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.io n 0x2887) s' := by
  gst (by intro f; rw [code_287B]; exact dec_b_287B f), exec_mov_st (by intro _ h; cases h)
theorem io_2887 (hI : Inv H s0 (.io n 0x2887) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.io n 0x288F) s' := by
  gst (by intro f; rw [code_2887]; exact dec_b_2887 f), exec_mov_st (by intro _ h; cases h)
theorem io_288F (hI : Inv H s0 (.io n 0x288F) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.io n 0x289B) s' := by
  gst (by intro f; rw [code_288F]; exact dec_b_288F f), exec_mov_st (by intro _ h; cases h)
theorem io_289B (hI : Inv H s0 (.io n 0x289B) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.io n 0x28A3) s' := by
  gst (by intro f; rw [code_289B]; exact dec_b_289B f), exec_storeImm
theorem io_28A3 (hI : Inv H s0 (.io n 0x28A3) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.io n 0x28AB) s' := by
  gst (by intro f; rw [code_28A3]; exact dec_b_28A3 f), exec_storeImm
theorem io_28AB (hI : Inv H s0 (.io n 0x28AB) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.io n 0x28B5) s' := by
  gst (by intro f; rw [code_28AB]; exact dec_b_28AB f), exec_storeImm
theorem io_28B5 (hI : Inv H s0 (.io n 0x28B5) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.io n 0x28C0) s' := by
  gst (by intro f; rw [code_28B5]; exact dec_b_28B5 f), exec_mov_st (by intro _ h; cases h)

end ghcb

/-! ## The requests, by the points' counts -/

theorem bases : TakeC.low.base = 0 ∧ TakeC.r1.base = 29505 ∧ TakeC.r2.base = 33089 ∧ TakeC.r3.base = 37149 ∧
    TakeC.r4.base = 107261 ∧ ShareC.c.base = 320 ∧ ShareC.a.base = 832 ∧ nGhcb = 29504 ∧ nPuts = 1384189 := by
  simp [TakeC.base, ShareC.base, nPuts, nGhcb, nShareA, nLow, TakeC.pages, ShareC.pages, TakeC.lo, TakeC.hi, ShareC.lo,
    ShareC.hi, kernelAt, blobAt, validEnd_eq, ramEnd]

theorem req_take (t : TakeC) {k : Nat} (hk : k < t.pages) :
    requests[t.base + 2 * k]? = some (.msr (.ofNat (t.lo + 0x1000 * k) ||| (0x14 : UInt64) ||| ((1 : UInt64) <<< 52))) ∧
    requests[t.base + 2 * k + 1]? = some (.pvalidate (.ofNat (t.lo + 0x1000 * k)) 0 1) := by
  obtain ⟨b0, b1, b2, b3, b4, -⟩ := bases
  cases t <;> simp only [TakeC.pages, TakeC.lo, TakeC.hi] at hk ⊢ <;> rw [req_seg, req_seg] <;> (try simp only [kernelAt, blobAt] at hk)
  · rw [b0, if_pos (by omega), if_pos (by omega)]
    have := takeReqs_get 0 0xA0000 k (by omega); simpa using this
  · rw [b1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have := takeReqs_get kernelAt 0x800000 k (by simp [kernelAt] at hk ⊢; omega)
    rw [show 29505 + 2 * k - 29505 = 2 * k by omega, show 29505 + 2 * k + 1 - 29505 = 2 * k + 1 by omega]; exact this
  · rw [b2, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have := takeReqs_get 0x812000 blobAt k (by simp [blobAt] at hk ⊢; omega)
    rw [show 33089 + 2 * k - 33089 = 2 * k by omega, show 33089 + 2 * k + 1 - 33089 = 2 * k + 1 by omega]; exact this
  · rw [b3, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by simp [validEnd_eq] at hk; omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by simp [validEnd_eq] at hk; omega)]
    have := takeReqs_get validEnd 0xC000000 k (by simp [validEnd_eq] at hk ⊢; omega)
    rw [show 37149 + 2 * k - 37149 = 2 * k by omega, show 37149 + 2 * k + 1 - 37149 = 2 * k + 1 by omega]; exact this
  · rw [b4, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have := takeReqs_get 0xC200000 0xA8000000 k (by omega)
    rw [show 107261 + 2 * k - 107261 = 2 * k by omega, show 107261 + 2 * k + 1 - 107261 = 2 * k + 1 by omega]; exact this

theorem req_share (c : ShareC) {k : Nat} (hk : k < c.pages) :
    requests[c.base + k]? = some (.msr (.ofNat (c.lo + 0x1000 * k) ||| (0x14 : UInt64) ||| ((2 : UInt64) <<< 52))) := by
  obtain ⟨-, -, -, -, -, b5, b6, -⟩ := bases
  cases c <;> simp only [ShareC.pages, ShareC.lo, ShareC.hi, ramEnd] at hk ⊢ <;> rw [req_seg]
  · rw [b5, if_neg (by omega), if_pos (by omega)]
    have := shareReqs_get 0xC000000 0xC200000 k (by omega)
    rw [show 320 + k - 320 = k by omega]; exact this
  · rw [b6, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have := shareReqs_get 0xA8000000 ramEnd k (by simp [ramEnd]; omega)
    rw [show 832 + k - 832 = k by omega]; exact this

theorem req_ghcb : requests[nGhcb]? = some (.msr (.ofNat (ghcb + 0x12))) := by
  obtain ⟨-, -, -, -, -, -, -, b7, -⟩ := bases
  rw [req_seg, b7]; rfl

theorem req_io {n : Nat} (hn : n < 42) : requests[nPuts + n]? = some ioReq := by
  obtain ⟨-, -, -, -, -, -, -, -, b8⟩ := bases
  rw [req_seg, b8, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), show 1384189 + n - 1384189 = n by omega, List.getElem?_replicate]
  simp [hn]

/-- The trace after one more request, the next of `requests`. -/
theorem trace_succ {l : List Ev} {k : Nat} {e : Ev} (h : requests[k]? = some e) :
    l ++ requests.take k ++ [e] = l ++ requests.take (k + 1) := by
  rw [List.take_succ, h]; simp

/-! ## The requests: VMGEXIT -/

theorem exec_vmgexit {H : Hw} {next : UInt64} {s s' : S} (he : exec H next s .vmgexit = some s') :
    s' = { s with rip := next, msr := s.st.host s.st.nexit, st := { s.st with nexit := s.st.nexit + 1, trace := s.st.trace ++ [.msr s.msr] } } := by
  simp only [exec, Prim.vmgexitMsr, Option.some.injEq] at he
  exact he.symm

/-- A VMGEXIT from `p` to `p'`, making the request `e`. -/
theorem inv_vmgexit {H : Hw} {s0 s : S} {p p' : Pt} {next : UInt64} (hs : SF H s0) (hI : Inv H s0 p s)
    (htr : s0.st.trace ++ requests.take (kOf p) ++ extraAt p ++ [.msr s.msr] = s0.st.trace ++ requests.take (kOf p') ++ extraAt p')
    (hv : p'.valid = true) (hrip : next = .ofNat (addrOf p')) (hrsp : rspOf p' = rspOf p) (hpos : posOf p' = posOf p)
    (hp2 : posOf p ≤ 0x1DA) (hregs : RegsAt H s0 p' { s with rip := next, msr := s.st.host s.st.nexit, st := { s.st with nexit := s.st.nexit + 1, trace := s.st.trace ++ [.msr s.msr] } })
    (hm : memAt H.cpos p' s0.st.mem = memAt H.cpos p s0.st.mem) (hr : rmpAt p' s0.st.rmp = rmpAt p s0.st.rmp)
    (hns : ∀ i, p ≠ .sec i) (hns' : ∀ i, p' ≠ .sec i) (hp0 : p ≠ .main 0) :
    Inv H s0 p' { s with rip := next, msr := s.st.host s.st.nexit, st := { s.st with nexit := s.st.nexit + 1, trace := s.st.trace ++ [.msr s.msr] } } := by
  have hsec : secAt p' = secAt p := by
    cases p' <;> cases p <;> simp_all [secAt]
  refine inv_gen hs hI (by rw [hpos]; exact hp2) (fun x hx => ?_) (by rw [hr]; exact hI.rmp) rfl
    (by rw [← htr, ← hI.trace]) ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨[], by simp, fun r hr => by simp at hr⟩ hv hrip (fun _ => by rw [hrsp]; exact hI.rsp hp0)
    (fun h1 h2 => hI.r15 (hpos ▸ h1) (hpos ▸ h2)) hregs (by unfold sharedAt; rw [hpos]) hsec
    (fun b _ => by rw [hpos])
  show s.st.mem x = _
  rw [hm]; exact hI.mem x hx

/-- The request PAGE-STATE makes: page `k` of its range, its operation. -/
theorem psc_word (c : PscC) {k : Nat} (hk : k < c.pages) :
    (UInt64.ofNat (c.lo + 0x1000 * k + 0x14 + 2 ^ 52 * c.op) : UInt64) =
      UInt64.ofNat (c.lo + 0x1000 * k) ||| (0x14 : UInt64) ||| (UInt64.ofNat c.op <<< 52) := by
  obtain ⟨b1, b2, b3, b4⟩ := psc_bound hk
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    show (0x14 : UInt64).toNat = 0x14 from rfl, show (52 : UInt64).toNat % 64 = 52 from rfl, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : c.op < 2 ^ 64), Nat.mod_eq_of_lt (by omega : c.op * 2 ^ 52 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : c.lo + 0x1000 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : c.lo + 0x1000 * k + 0x14 + 2 ^ 52 * c.op < 2 ^ 64)]
  have e12 : (2 : Nat) ^ 12 = 4096 := rfl
  have e52 : (2 : Nat) ^ 52 = 4503599627370496 := rfl
  rw [or_add (a := c.lo + 4096 * k) (b := 20) (n := 12) (by rw [e12]; omega) (by rw [e12]; omega),
    Nat.or_comm (c.lo + 4096 * k + 20), or_add (n := 52) (Nat.mul_mod_left _ _) (by rw [e52]; omega)]
  omega

/-- A VMGEXIT in the blob: `vstep h`.  Leaves `inv_vmgexit`'s request goal and the registers. -/
syntax "vstep " term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| vstep $hdec) => `(tactic| (
      have hp := pos_le hI.valid rfl
      have hd := decode_main hs hI (by omega) hI.rip (by decide) $hdec
      have he := known_exec hd (by intro q; simp) hk
      have he' := exec_vmgexit he
      subst he'
      have hR := hI.regs
      refine inv_vmgexit hs hI ?_ (by vgoal) (by rw [hI.rip]; simp only [addrOf]; decide) rfl rfl
        (by simp only [posOf] at hp ⊢; omega) ?_ (by peq) (by peq) (by simp) (by simp) (by simp)))

/-- One of a conjunction's parts. -/
macro "pick " h:ident : tactic => `(tactic| first | exact $h | exact $h.1 | exact $h.2 | exact $h.2.1 | exact $h.2.2 | exact $h.2.2.1 | exact $h.2.2.2 | exact $h.2.2.2.1 | exact $h.2.2.2.2 | exact $h.2.2.2.2.1 | exact $h.2.2.2.2.2 | exact $h.2.2.2.2.2.1 | exact $h.2.2.2.2.2.2 | exact $h.2.2.2.2.2.2.1 | exact $h.2.2.2.2.2.2.2)

section vmgexit
variable {H : Hw} {s0 s s' : S} (hs : SF H s0)
include hs

theorem msr_276_p {c : PscC} {k : Nat} (hI : Inv H s0 (.msr (.psc c) k 0x276) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.msr (.psc c) k 0x27A) s' := by
  have hkk := msr_k hI.valid
  have hm : s.msr = .ofNat (c.lo + 0x1000 * k + 0x14 + 2 ^ 52 * c.op) := by
    have hR := hI.regs; simp (config := { decide := true }) only [RegsAt, false_implies, true_implies, true_and, and_true, imp_self] at hR; pick hR
  have hr12 : s.reg 12 = .ofNat (c.lo + 0x1000 * k) ∧ s.reg 13 = .ofNat c.hi := by
    have hR := hI.regs; simp only [RegsAt] at hR; exact ⟨hR.1, hR.2.1⟩
  have hr1 : s.reg 1 &&& 0xFFFFFFFF = 0xC0010130 := by
    have hR := hI.regs; simp (config := { decide := true }) only [RegsAt, false_implies, true_implies, true_and, and_true, imp_self] at hR; pick hR
  rcases c with t | c
  · vstep (by intro f; rw [code_0276]; exact dec_b_0276 f)
    · obtain ⟨r1, r2⟩ := req_take t hkk
      rw [hm]
      simp only [kOf, extraAt, List.append_nil, show (0x27A ≤ 0x276) = False by decide, show (0x27A ≤ 0x27A) = True by decide,
        if_false, if_true, Nat.add_zero]
      rw [trace_succ (by rw [r1, psc_word (.take t) hkk]; rfl)]
    · simp only [RegsAt]; exact ⟨hr12.1, hr12.2, by simp, fun _ => hr1, by simp⟩
  · vstep (by intro f; rw [code_0276]; exact dec_b_0276 f)
    · have r1 := req_share c hkk
      rw [hm]
      simp only [kOf, extraAt, List.append_nil, show (0x27A ≤ 0x276) = False by decide, show (0x27A ≤ 0x27A) = True by decide,
        if_false, if_true, Nat.add_zero]
      rw [trace_succ (by rw [r1, psc_word (.share c) hkk]; rfl)]
    · simp only [RegsAt]; exact ⟨hr12.1, hr12.2, by simp, fun _ => hr1, by simp⟩

theorem msr_276_g {k : Nat} (hI : Inv H s0 (.msr .ghcb k 0x276) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.msr .ghcb k 0x27A) s' := by
  have hm : s.msr = .ofNat (ghcb + 0x12) := by
    have hR := hI.regs; simp (config := { decide := true }) only [RegsAt, false_implies, true_implies, true_and, and_true, imp_self] at hR; pick hR
  have hr1 : s.reg 1 &&& 0xFFFFFFFF = 0xC0010130 := by
    have hR := hI.regs; simp (config := { decide := true }) only [RegsAt, false_implies, true_implies, true_and, and_true, imp_self] at hR; pick hR
  vstep (by intro f; rw [code_0276]; exact dec_b_0276 f)
  · rw [hm]
    simp only [kOf, extraAt, List.append_nil, show (0x27A ≤ 0x276) = False by decide, show (0x27A ≤ 0x27A) = True by decide,
      if_false, if_true, Nat.add_zero]
    rw [trace_succ req_ghcb]
  · simp [RegsAt, hr1]

theorem exit_28EE {n : Nat} (hI : Inv H s0 (.exit n 0x28EE) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.exit n 0x28F2) s' := by
  have hv := hI.valid; vsimp hv
  have hm : s.msr = .ofNat ghcb := by
    have hR := hI.regs; simp (config := { decide := true }) only [RegsAt, false_implies, true_implies, true_and, and_true, imp_self] at hR; pick hR
  have h6 : s.reg 6 = .ofNat (blobAt + msgAt + n) := by
    have hR := hI.regs; simp only [RegsAt] at hR; exact hR.1
  vstep (by intro f; rw [code_28EE]; exact dec_b_28EE f)
  · rw [hm]
    simp only [kOf, extraAt, List.append_nil, show (0x28F2 ≤ 0x28EE) = False by decide, show (0x28F2 ≤ 0x28F2) = True by decide,
      if_false, if_true, Nat.add_zero]
    exact trace_succ (req_io (by have := hv.1; omega))
  · simp only [RegsAt]; exact ⟨h6, by simp, by simp, by simp, by simp⟩

theorem term_2850 {q : Pt} {cd : Nat} (hI : Inv H s0 (.refuse q cd 0x2850) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.refuse q cd 0x2854) s' := by
  have hm : s.msr = (0xB100 : UInt64) ||| (UInt64.ofNat cd <<< 16) := by
    have hR := hI.regs; simp (config := { decide := true }) only [RegsAt, false_implies, true_implies, true_and, and_true, imp_self] at hR; pick hR
  have hb : bl s = cd := by
    have hR := hI.regs; simp only [RegsAt] at hR; exact hR.1
  vstep (by intro f; rw [code_2850]; exact dec_b_2850 f)
  · rw [hm]
    simp [kOf, extraAt, termReq]
  · simp only [RegsAt]; exact ⟨hb, by simp, by simp, by simp, by simp, by simp, by simp⟩

end vmgexit

/-! ## PVALIDATE -/

theorem rmp_pv (t : TakeC) {k : Nat} (hk : k < t.pages) (o : Nat) (r0 : UInt64 → Bool) :
    rmpAt (.pv t k o true) r0 = fun g => g == .ofNat (t.lo + 0x1000 * k) || rmpAt (.take t k 0x1F2) r0 g := by
  obtain ⟨r1, r2, r3, -, -⟩ := take_range t
  funext g
  have hg : g = UInt64.ofNat (t.lo + 0x1000 * k) ↔ g.toNat = t.lo + 0x1000 * k := by
    rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  apply Bool.eq_iff_iff.mpr
  simp only [rmpAt, vAt, takes, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, hg]
  cases t <;> simp [TakeC.rank, TakeC.lo, TakeC.hi, TakeC.pages, kernelAt, blobAt, validEnd_eq] at hk r1 ⊢ <;>
    cases r0 g <;> simp <;> omega

section pvalidate
variable {H : Hw} {s0 s s' : S} (hs : SF H s0)
include hs

theorem take_1F2 {t : TakeC} {k : Nat} (hI : Inv H s0 (.take t k 0x1F2) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.pv t k 0x1F6 false) s' ∨ Inv H s0 (.pv t k 0x1F6 true) s' := by
  have hp := pos_le hI.valid rfl
  have hd := decode_main hs hI (by omega) hI.rip (by decide) (by intro f; rw [code_01F2]; exact dec_b_01F2 f)
  have he := known_exec hd (by intro q; simp) hk
  have hv := hI.valid; vsimp hv
  have hR := hI.regs
  simp (config := { decide := true }) only [RegsAt, false_implies, true_implies, true_and, and_true, imp_self] at hR
  obtain ⟨h12, h13, h0, h1, h2, hb⟩ := hR
  obtain ⟨r1, r2⟩ := req_take t hv
  unfold exec at he
  simp only [S.set] at he
  split at he
  · rename_i hc
    split at he
    · rename_i hcode
      left
      simp only [Option.some.injEq] at he
      subst he
      refine inv_gen hs hI (by simp only [posOf] at hp ⊢; omega) (fun x hx => ?_) ?_ rfl ?_ ⟨rfl, rfl⟩
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨[], by simp, fun r hr => by simp at hr⟩ (by vgoal)
        ?_ ?_ ?_ ?_ rfl rfl (by simp [posOf])
      · show s.st.mem x = _; rw [hI.mem x hx]; peq
      · show s.st.rmp = _; rw [hI.rmp]; peq
      · show s.st.trace ++ _ = _
        rw [hI.trace, h0, show kOf (.take t k 0x1F2) = t.base + 2 * k + 1 by simp [kOf],
          show extraAt (.take t k 0x1F2) = [] from rfl, List.append_nil, trace_succ r2]
        simp [kOf, extraAt]
      · show s.rip + _ = _; rw [hI.rip]; simp only [addrOf]; decide
      · intro _; exact hI.rsp (by simp)
      · intro h7 h8; exact hI.r15 h7 h8
      · simp only [RegsAt]
        refine ⟨h12, h13, hb, ?_, ?_, ?_⟩
        · intro h; cases h
        · intro _ hz; apply hcode; rw [← hz]
          simp only [↓reduceIte]
          apply UInt64.toNat_inj.mp; simp only [and32_toNat, Nat.mod_mod]
        · intro h; simp at h
    · rename_i hcode
      right
      simp only [Option.some.injEq] at he
      subst he
      refine inv_gen hs hI (by simp only [posOf] at hp ⊢; omega) (fun x hx => ?_) ?_ rfl ?_ ⟨rfl, rfl⟩
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨[], by simp, fun r hr => by simp at hr⟩ (by vgoal)
        ?_ ?_ ?_ ?_ rfl rfl (by simp [posOf])
      · show s.st.mem x = _; rw [hI.mem x hx]; peq
      · show (fun g => g == s.reg 0 || s.st.rmp g) = _
        rw [rmp_pv t hv, hI.rmp, h0]
      · show s.st.trace ++ _ = _
        rw [hI.trace, h0, show kOf (.take t k 0x1F2) = t.base + 2 * k + 1 by simp [kOf],
          show extraAt (.take t k 0x1F2) = [] from rfl, List.append_nil, trace_succ r2]
        simp [kOf, extraAt]
      · show s.rip + _ = _; rw [hI.rip]; simp only [addrOf]; decide
      · intro _; exact hI.rsp (by simp)
      · intro h7 h8; exact hI.r15 h7 h8
      · simp only [RegsAt]
        refine ⟨h12, h13, hb, ?_, ?_, ?_⟩
        · intro _; exact ⟨by simp, fun _ => rfl⟩
        · intro h; cases h
        · intro h; simp at h
  · cases he

end pvalidate

/-! ## The closure lemmas of A2 (`Closure.lean`'s, stated as there) -/

theorem ex_of {H : Hw} {s0 s' : S} {p : Pt} (h : Inv H s0 p s') : ∃ p', Inv H s0 p' s' := ⟨p, h⟩
theorem ex_or {H : Hw} {s0 s' : S} {p q : Pt} (h : Inv H s0 p s' ∨ Inv H s0 q s') : ∃ p', Inv H s0 p' s' :=
  h.elim (fun h => ⟨p, h⟩) (fun h => ⟨q, h⟩)

theorem take_next' {H : Hw} {s0 s s' : S} {t : TakeC} {k o : Nat} (hS : Start H s0) (hI : Inv H s0 (.take t k o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := by
  have hs := sf_of_start hS
  have hv := hI.valid; vsimp hv
  have : o = 0x1DC ∨ o = 0x1E1 ∨ o = 0x1E6 ∨ o = 0x1E9 ∨ o = 0x1EB ∨ o = 0x1F0 ∨ o = 0x1F2 ∨ o = 0x204 ∨ o = 0x209 ∨
      o = 0x212 ∨ o = 0x215 ∨ o = 0x217 ∨ o = 0x21F ∨ o = 0x226 ∨ o = 0x229 ∨ o = 0x22F := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ex_of (take_1DC hs hI hk)
  · exact ex_of (take_1E1 hs hI hk)
  · exact ex_of (take_1E6 hs hI hk)
  · exact ex_of (take_1E9 hs hI hk)
  · exact ex_of (take_1EB hs hI hk)
  · exact ex_of (take_1F0 hs hI hk)
  · exact ex_or (take_1F2 hs hI hk)
  · exact ex_of (take_204 hs hI hk)
  · exact ex_of (take_209 hs hI hk)
  · exact ex_of (take_212 hs hI hk)
  · exact ex_of (take_215 hs hI hk)
  · exact ex_of (take_217 hs hI hk)
  · exact ex_of (take_21F hs hI hk)
  · exact ex_of (take_226 hs hI hk)
  · exact ex_or (take_229 hs hI hk)
  · exact ex_of (take_22F hs hI hk)

theorem pv_next' {H : Hw} {s0 s s' : S} {t : TakeC} {k o : Nat} {ok : Bool} (hS : Start H s0) (hI : Inv H s0 (.pv t k o ok) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := by
  have hs := sf_of_start hS
  have hv := hI.valid; vsimp hv
  have : o = 0x1F6 ∨ o = 0x1FC ∨ o = 0x1FE := by omega
  rcases this with rfl | rfl | rfl
  · exact ex_or (pv_1F6 hs hI hk)
  · exact ex_of (pv_1FC hs hI hk)
  · exact ex_or (pv_1FE hs hI hk)

theorem zpage_next' {H : Hw} {s0 s s' : S} {t : TakeC} {k i : Nat} (hS : Start H s0) (hI : Inv H s0 (.zpage t k i) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := by
  have hs := sf_of_start hS
  have hv := hI.valid; vsimp hv
  by_cases hi : i < 512
  · exact ex_of (zpage_step hs hi hI hk)
  · obtain rfl : i = 512 := by omega
    exact ex_of (zpage_done hs hI hk)

theorem share_next' {H : Hw} {s0 s s' : S} {c : ShareC} {k o : Nat} (hS : Start H s0) (hI : Inv H s0 (.share c k o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := by
  have hs := sf_of_start hS
  have hv := hI.valid; vsimp hv
  have : o = 0x230 ∨ o = 0x235 ∨ o = 0x23A ∨ o = 0x241 ∨ o = 0x244 ∨ o = 0x24A := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ex_of (share_230 hs hI hk)
  · exact ex_of (share_235 hs hI hk)
  · exact ex_of (share_23A hs hI hk)
  · exact ex_of (share_241 hs hI hk)
  · exact ex_or (share_244 hs hI hk)
  · exact ex_of (share_24A hs hI hk)

theorem psc_next' {H : Hw} {s0 s s' : S} {c : PscC} {k o : Nat} (hS : Start H s0) (hI : Inv H s0 (.psc c k o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := by
  have hs := sf_of_start hS
  have hv := hI.valid; vsimp hv
  have : o = 0x24B ∨ o = 0x24E ∨ o = 0x251 ∨ o = 0x256 ∨ o = 0x258 ∨ o = 0x25D ∨ o = 0x260 ∨ o = 0x266 ∨ o = 0x268 ∨
      o = 0x26E := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ex_of (psc_24B hs hI hk)
  · exact ex_of (psc_24E hs hI hk)
  · exact ex_of (psc_251 hs hI hk)
  · exact ex_of (psc_256 hs hI hk)
  · exact ex_of (psc_258 hs hI hk)
  · exact ex_of (psc_25D hs hI hk)
  · exact ex_or (psc_260 hs hI hk)
  · exact ex_of (psc_266 hs hI hk)
  · exact ex_or (psc_268 hs hI hk)
  · rcases c with t | c
    · exact ex_of (psc_26E_t hs hI hk)
    · exact ex_of (psc_26E_s hs hI hk)

theorem msr_next' {H : Hw} {s0 s s' : S} {c : MsrC} {k o : Nat} (hS : Start H s0) (hI : Inv H s0 (.msr c k o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := by
  have hs := sf_of_start hS
  have hv := hI.valid
  have : o = 0x26F ∨ o = 0x274 ∨ o = 0x276 ∨ o = 0x27A ∨ o = 0x27C := by
    rcases c with c | _ <;> vsimp hv <;> omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact ex_of (msr_26F hs hI hk)
  · exact ex_of (msr_274 hs hI hk)
  · rcases c with c | _
    · exact ex_of (msr_276_p hs hI hk)
    · exact ex_of (msr_276_g hs hI hk)
  · exact ex_of (msr_27A hs hI hk)
  · rcases c with c | _
    · exact ex_of (msr_27C_p hs hI hk)
    · exact ex_of (msr_27C_g hs hI hk)

theorem puts_next' {H : Hw} {s0 s s' : S} {n o : Nat} (hS : Start H s0) (hI : Inv H s0 (.puts n o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := by
  have hs := sf_of_start hS
  have hv := hI.valid; vsimp hv
  have : o = 0x29BC ∨ o = 0x29BF ∨ o = 0x29C1 ∨ o = 0x29C7 ∨ o = 0x29CC ∨ o = 0x29CF ∨ o = 0x29D4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ex_of (puts_29BC hs hI hk)
  · exact ex_of (puts_29BF hs hI hk)
  · exact ex_or (puts_29C1 hs hI hk)
  · exact ex_of (puts_29C7 hs hI hk)
  · exact ex_of (puts_29CC hs hI hk)
  · exact ex_of (puts_29CF hs hI hk)
  · exact ex_of (puts_29D4 hs hI hk)

theorem putc_next' {H : Hw} {s0 s s' : S} {n o : Nat} (hS : Start H s0) (hI : Inv H s0 (.putc n o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := by
  have hs := sf_of_start hS
  have hv := hI.valid; vsimp hv
  have : o = 0x29AF ∨ o = 0x29B2 ∨ o = 0x29B7 := by omega
  rcases this with rfl | rfl | rfl
  · exact ex_of (putc_29AF hs hI hk)
  · exact ex_of (putc_29B2 hs hI hk)
  · exact ex_of (putc_29B7 hs hI hk)

theorem io_next' {H : Hw} {s0 s s' : S} {n o : Nat} (hS : Start H s0) (hI : Inv H s0 (.io n o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := by
  have hs := sf_of_start hS
  have hv := hI.valid; vsimp hv
  simp only [ioOffs, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ex_of (io_285B hs hI hk)
  · exact ex_of (io_2867 hs hI hk)
  · exact ex_of (io_2873 hs hI hk)
  · exact ex_of (io_287B hs hI hk)
  · exact ex_of (io_2887 hs hI hk)
  · exact ex_of (io_288F hs hI hk)
  · exact ex_of (io_289B hs hI hk)
  · exact ex_of (io_28A3 hs hI hk)
  · exact ex_of (io_28AB hs hI hk)
  · exact ex_of (io_28B5 hs hI hk)
  · exact ex_of (io_28C0 hs hI hk)
  · exact ex_of (io_28C5 hs hI hk)
  · exact ex_of (io_28CD hs hI hk)
  · exact ex_of (io_28CF hs hI hk)
  · exact ex_or (io_28D1 hs hI hk)
  · exact ex_of (io_28D7 hs hI hk)
  · exact ex_of (io_28DF hs hI hk)

theorem exit_next' {H : Hw} {s0 s s' : S} {n o : Nat} (hS : Start H s0) (hI : Inv H s0 (.exit n o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := by
  have hs := sf_of_start hS
  have hv := hI.valid; vsimp hv
  simp only [exitOffs, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv.2 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ex_of (exit_28E0 hs hI hk)
  · exact ex_of (exit_28E5 hs hI hk)
  · exact ex_of (exit_28E7 hs hI hk)
  · exact ex_of (exit_28EC hs hI hk)
  · exact ex_of (exit_28EE hs hI hk)
  · exact ex_of (exit_28F2 hs hI hk)

theorem refuse_next' {H : Hw} {s0 s s' : S} {q : Pt} {c o : Nat} (hS : Start H s0) (hI : Inv H s0 (.refuse q c o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := by
  have hs := sf_of_start hS
  have hv := hI.valid
  simp only [Pt.valid, Bool.and_eq_true] at hv
  have ho : o = 0x283C ∨ o = 0x283F ∨ o = 0x2842 ∨ o = 0x2847 ∨ o = 0x2849 ∨ o = 0x284E ∨ o = 0x2850 ∨ o = 0x2854 ∨
      o = 0x2855 ∨ o = 0x2856 := by
    have h := hv.2
    simp [termOffs] at h
    omega
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ex_of (term_283C hs hI hk)
  · exact ex_of (term_283F hs hI hk)
  · exact ex_of (term_2842 hs hI hk)
  · exact ex_of (term_2847 hs hI hk)
  · exact ex_of (term_2849 hs hI hk)
  · exact ex_of (term_284E hs hI hk)
  · exact ex_of (term_2850 hs hI hk)
  · exact ex_of (term_2854 hs hI hk)
  · exact ex_of (term_2855 hs hI hk)
  · exact ex_of (term_2856 hs hI hk)

end Shim.Proof.A2
