import Shim.Proof.Step
import Shim.Proof.RWalk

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

/-! ## The invariant across any step -/

/-- What a step may add to the record. -/
def LogOK (l : List Rec) : Prop :=
  ∀ r ∈ l, (r.write = true → r.shared = true → GhcbPage r.addr ∨ r.val = 0) ∧ (r.write = false → ¬ Secret0 r.addr.toNat) ∧
    (r.write = false → CopyPage r.addr.toNat → r.rip = .ofNat takeRead0 ∨ r.rip = .ofNat takeRead1)

theorem inv_gen {H : Hw} {s0 s s' : S} {p p' : Pt} (hI : Inv H s0 p s)
    (hmem : ∀ x, ¬ GhcbPage x → s'.st.mem x = memAt H.cpos p' s0.st.mem x)
    (hrmp : s'.st.rmp = rmpAt p' s0.st.rmp)
    (hsh : s'.st.shared = s.st.shared)
    (htr : s'.st.trace = s0.st.trace ++ requests.take (kOf p') ++ extraAt p')
    (hhost : s'.st.host = s.st.host ∧ s'.st.hostMem = s.st.hostMem)
    (hmap : Mapped H s')
    (hctl : s'.cr0 = s.cr0 ∧ s'.cr4 = s.cr4 ∧ s'.cr3 = s.cr3 ∧ s'.gdtr = s.gdtr ∧ s'.tr = s.tr ∧ s'.idtr = s.idtr ∧
      s'.intr = s.intr ∧ s'.df = s.df ∧ s'.cs = s.cs ∧ s'.efer = s.efer ∧ s'.tf = s.tf ∧ s'.cr2 = s.cr2 ∧ s'.xmm = s.xmm)
    (hlog : ∃ l, s'.log = s.log ++ l ∧ LogOK l)
    (hv : p'.valid = true) (hrip : s'.rip = .ofNat (addrOf p'))
    (hrsp : p' ≠ .main 0 → s'.reg 4 = .ofNat (stkTop - 8 * depthOf p'))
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

/-! ## The shim's tables in memory, after step 4 -/

theorem tbWord_l4 (c : Nat) : tbWord c tbDone 0x10000 = 0x11023 + 2 ^ c := by simp [tbWord, tbDone]

theorem tbWord_l3 (c : Nat) {i : Nat} (hi : i < 4) : tbWord c tbDone (0x11000 + 8 * i) = 0x12023 + 0x1000 * i + 2 ^ c := by
  unfold tbWord tbDone
  rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), show (0x11000 + 8 * i - 0x11000) / 8 = i by omega]

theorem tbWord_l2 (c : Nat) {k : Nat} (hk : k < 2048) :
    tbWord c tbDone (0x12000 + 8 * k) = 0xE3 + 0x200000 * k + if SharedRegion (0x200000 * k) then 0 else 2 ^ c := by
  unfold tbWord tbDone
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [show (0x12000 + 8 * k - 0x12000) / 8 = k by omega]
  rw [if_pos (by omega)]
  congr 1
  have : tbPatched 2110 k = true ↔ SharedRegion (0x200000 * k) := by
    unfold tbPatched SharedRegion ramEnd
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  by_cases h : SharedRegion (0x200000 * k)
  · rw [if_pos h, if_pos (this.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mp h'))]

theorem mTb_byte (c : Nat) (m0 : UInt64 → UInt8) (t : Nat) {a i : Nat} (ha : a % 8 = 0) (h1 : 0x10000 ≤ a) (h2 : a + 8 ≤ 0x16000)
    (hi : i < 8) : mTb c m0 t (.ofNat (a + i)) = .ofNat (tbWord c t a / 256 ^ i) := by
  have hx : (UInt64.ofNat (a + i)).toNat = a + i := by rw [UInt64.toNat_ofNat']; omega
  unfold mTb
  rw [hx, if_pos (by omega), show (a + i) / 8 * 8 = a by omega, show (a + i) % 8 = i by omega]
  rfl

theorem shimTab_mTb {c : Nat} (m0 : UInt64 → UInt8) (hc : c < 52) : ShimTab c (mTb c m0 tbDone) := by
  have hp : 2 ^ c < 2 ^ 52 := Nat.pow_lt_pow_right (by decide) hc
  refine ⟨?_, fun i hi => ?_, fun k hk => ?_⟩
  · rw [← tbWord_l4 c]; exact word_of (by rw [tbWord_l4]; omega) fun i hi => mTb_byte c m0 _ (by decide) (by decide) (by decide) hi
  · rw [← tbWord_l3 c hi]
    exact word_of (by rw [tbWord_l3 c hi]; omega) fun j hj => mTb_byte c m0 _ (by omega) (by omega) (by omega) hj
  · rw [← tbWord_l2 c hk]
    exact word_of (by rw [tbWord_l2 c hk]; split <;> omega) fun j hj => mTb_byte c m0 _ (by omega) (by omega) (by omega) hj

/-! ## The tables in force, kept -/

/-- Below 0xC000000 and outside stage 0's shared 2 MB, nothing is shared at any point but the last step's. -/
theorem unshared {H : Hw} {s0 s : S} {p : Pt} (hs : SF H s0) (hI : Inv H s0 p s) {x : UInt64}
    (h1 : x.toNat < 0xC000000) (h2 : x.toNat < 0x600000 ∨ 0x800000 ≤ x.toNat) : s.st.shared x = false := by
  rw [hI.shared]; unfold sharedAt
  split
  · simp only [decide_eq_false_iff_not]; unfold SharedRegion ramEnd; omega
  · cases h : s0.st.shared x
    · rfl
    · have := (hs.shared x (by omega)).mp h; omega

/-- Before the shim's MOV CR3: a store outside stage 0's tables keeps them in force. -/
theorem mapped_pre {H : Hw} {s0 s s' : S} {p : Pt} (hs : SF H s0) (hI : Inv H s0 p s) (hp : posOf p ≤ 0x15D)
    (hcr : s'.cr3 = s.cr3) (hsh : s'.st.shared = s.st.shared)
    (hm : ∀ x : UInt64, 0x800000 ≤ x.toNat → x.toNat < 0x806000 → s'.st.mem x = s.st.mem x) : Mapped H s' := by
  have t0 : Stage0.Tables H.cpos s.st.mem := tables_congr hs.tables fun x h1 h2 => by
    rw [hI.mem x (ghcb_out (by unfold ghcb; omega)), memAt_q (by unfold Quiet; omega) hI.valid (by omega)]
  have t1 := tables_congr t0 hm
  have e3 : s'.cr3 = 0x800000 := by rw [hcr, hI.cr3, if_neg (by omega), hs.cr3]
  have ec : (UInt32.ofNat (s'.cr3.toNat % 2 ^ H.cpos)) = 0x800000 := by
    rw [e3]
    have : 2 ^ 32 ≤ 2 ^ H.cpos := Nat.pow_le_pow_right (by decide) hs.cpos.1
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat', show (0x800000 : UInt64).toNat = 0x800000 from rfl, Nat.mod_eq_of_lt (by omega : 0x800000 < 2 ^ H.cpos)]
    rfl
  intro x hx
  rw [ec, walk0 hs.cpos.1 t1 hx, hsh, hI.shared]
  unfold sharedAt
  rw [if_neg (by omega)]
  congr 2
  cases h : s0.st.shared x
  · have : ¬(0x600000 ≤ x.toNat ∧ x.toNat < 0x800000) := fun hh => by have := (hs.shared x hx).mpr hh; simp [h] at this
    simp [this]
  · have := (hs.shared x hx).mp h; simp [this]

theorem cr3_post (c : Nat) (hc : 32 ≤ c ∧ c < 52) : ((0x10000 : UInt64) ||| cbit c).toNat % 2 ^ c = 0x10000 := by
  have hp : 2 ^ 32 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hc.1
  have hp' : 2 ^ c < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  unfold cbit
  rw [UInt64.toNat_or, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hp', show (0x10000 : UInt64).toNat = 0x10000 from rfl,
    Nat.or_two_pow_eq_add_of_lt (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- After it: a store outside the shim's tables keeps them in force, given what they hold. -/
theorem mapped_post {H : Hw} {s0 s s' : S} {p : Pt} (hs : SF H s0) (hI : Inv H s0 p s) (hp : 0x15D < posOf p)
    (htab : ∀ x : UInt64, 0x10000 ≤ x.toNat → x.toNat < 0x16000 → s.st.mem x = mTb H.cpos s0.st.mem tbDone x)
    (hcr : s'.cr3 = s.cr3) (hsh : s'.st.shared = s.st.shared)
    (hm : ∀ x : UInt64, 0x10000 ≤ x.toNat → x.toNat < 0x16000 → s'.st.mem x = s.st.mem x) : Mapped H s' := by
  have t0 : ShimTab H.cpos s.st.mem := shimTab_congr (shimTab_mTb _ hs.cpos.2) htab
  have t1 := shimTab_congr t0 hm
  have ec : (UInt32.ofNat (s'.cr3.toNat % 2 ^ H.cpos)) = 0x10000 := by
    rw [hcr, hI.cr3, if_pos hp, cr3_post _ hs.cpos]; rfl
  intro x hx
  rw [ec, walkS hs.cpos.1 t1 hx, hsh, hI.shared]
  unfold sharedAt
  rw [if_pos hp]

/-! ## Stepping -/

/-- A point's validity, from the point before. -/
syntax "vgoal" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| vgoal) => `(tactic| (
      have hv0 := hI.valid
      simp only [Pt.valid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv0 ⊢
      simp [TakeC.pages, ShareC.pages, PscC.pages, PscC.hi, PscC.lo, msgLen] at hv0 ⊢
      try omega))

/-- Two points that agree on memory, pages, requests and the rest. -/
syntax "peq" : tactic
macro_rules
  | `(tactic| peq) => `(tactic| first
      | rfl
      | (simp [memAt, stkAt, phaseMem, takeMem, rmpAt, vAt, sharedAt, posOf, kOf, extraAt, secAt, depthOf, Nat.mul_add,
          Nat.add_assoc]; done)
      | (funext; simp [memAt, stkAt, phaseMem, takeMem, rmpAt, vAt, Nat.mul_add, Nat.add_assoc]; done))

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

/-- What `aclose` leaves: the registers, from the point before. -/
syntax "aregs" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| aregs) => `(tactic| (
      have hR := hI.regs
      have h4 : _ := hI.rsp
      have h15 : _ := hI.r15
      simp only [RegsAt, mainRegs, posOf, depthOf, stkTop] at hR h4 h15 ⊢
      simp at hR h4 h15 ⊢
      try simp [*, bl, bl_or, bl_nat, ofNat_mod64, UInt64.mul_add, UInt64.add_assoc]))

/-- The decoding and `exec` at a point in the blob: `aexec h`, `h` the decoding lemma.  Leaves the goal for the state after. -/
syntax "aexec " term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| aexec $hdec) => `(tactic| (
      have hp := pos_le hI.valid rfl
      have hd := decode_main hs hI (by omega) hI.rip (by decide) $hdec
      have he := known_exec hd (by intro q; simp) hk
      exec_simp at he
      subst he))

/-- `inv_reg`, and its goals closed. -/
syntax "aclose" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| aclose) => `(tactic| (
      refine inv_reg hI (by simp [S.after]) (by simp [S.after]) ⟨[], by simp [S.after], by simp⟩ ?_ ?_ ?_ ?_ ?_
        (by peq) (by peq) (by peq) (by peq) (by peq) (by peq)
        (intr_goal hs (by first | rfl | (simp [S.after]; done) | (simp [S.after]; exact hI.intr_false hs)))
        (df_goal hs (by first | rfl | (simp [S.after]; done) | (simp [S.after]; exact hI.df_false hs))) (by simp [posOf])
      try vgoal
      all_goals try first | (rw [hI.rip]; simp only [addrOf]; decide) | (dsimp only; decide) | (dsimp only; rw [hI.rip]; decide)
      all_goals try (intro h7 h8; exact hI.r15 h7 h8)
      all_goals try (intro _)
      all_goals try (simp only [posOf, depthOf] at *; omega)
      all_goals try (simp [depthOf, posOf, S.after]; done)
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
      · simp only [hc, ↓reduceIte]; left; aclose
      · simp only [hc, ↓reduceIte, Bool.false_eq_true]; right; aclose))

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
theorem take_226 (hI : Inv H s0 (.take t k 0x226) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.take t k 0x229) s' := by
  astep (by intro f; rw [code_0226]; exact dec_b_0226 f)
theorem take_229 (hI : Inv H s0 (.take t k 0x229) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.take t k 0x1DC) s' ∨ Inv H s0 (.take t k 0x22F) s' := by
  bstep (by intro f; rw [code_0229]; exact dec_b_0229 f), 2

end take

end Shim.Proof.A2
