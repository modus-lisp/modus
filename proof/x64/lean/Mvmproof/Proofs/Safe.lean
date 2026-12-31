import Mvmproof.Safe
import Mvmproof.Proofs.Stw
import Mvmproof.Proofs.ThrStep

/-!
# Going into a safe region and out of it, and the handshake's model

`Sf.At p m`: thread and memory are where the model's thread is at `p` (`Stw.lean`).
* `Sf.start`: at the first byte of the way in it is at `sPub`, of the way out at `l3`.
* `Sf.did`: whatever the thread does next, it is still at `p`, or has made a step of the model from there; and what it has written and asked the kernel for.
* `Sf.At.oth`: it stays at `p` when others write, if they leave the thread's own words (`own`) alone.
* `Sf.At.goes`: it is never stuck.
* `Sf.At.done`: what the registers are at the end.
* `Sf.next_ok`: the steps are those of `Stw.next now`.
-/
namespace Mvmproof.Thr
open Mvmproof

set_option maxRecDepth 100000 in
theorem safe_chk : ∀ lv r0, safeChk lv r0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem safeT_ok : ∀ lv, safeT lv = (safeRt lv).bytes ∧ (safeT lv).length = safeN lv := by decide +kernel
theorem safeRt_ok (lv : Bool) : Rt.Ok (safeRt lv) 0 := by
  cases lv
  · exact enterT_ok
  · exact leaveT_ok
theorem safeN_lt (lv : Bool) : safeN lv ≤ 500 := by cases lv <;> decide
/-- The template's bytes at `A` are all that is asked of the code. -/
theorem safe_at [Gca] {lv : Bool} {code rest : List UInt8} {base A : Nat} (h1 : base ≤ A) (h2 : code.drop (A - base) = safeT lv ++ rest) (h3 : A + 500 < 2 ^ 64) (h4 : ∀ u, u ≠ 0 → A + u ≠ gcA) : RtAt code base A (safeRt lv) :=
  ⟨h1, ⟨rest, by rw [h2, (safeT_ok lv).1]⟩, safeRt_ok lv, by rw [← (safeT_ok lv).1, (safeT_ok lv).2]; have := safeN_lt lv; omega, h4⟩

/-- One of the two traps, in (`lv` false) or out: where the code is, the segment bases and the vector registers; the thread table's page, the CPU's number, the block of the active region, the word that says whether there are regions; the registers. -/
structure Sf where
  lv : Bool
  code : List UInt8
  base : Nat
  P : Nat
  fs : UInt64
  gs : UInt64
  xm : Nat → XV
  da : UInt64
  cpu : UInt64
  rb : UInt64
  gate : UInt64
  R0 : Nat → UInt64

namespace Sf
/-- The thread's region is region 0. -/
def r0 (C : Sf) : Bool := C.rb == 0x10000040
def v (C : Sf) : Vl := ⟨fun i => if i < 16 then C.R0 i else if i = 20 then C.da else if i = 21 then C.cpu else if i = 22 then C.rb else if i = 23 then C.gate else if i = 41 then C.fs else 0, fun _ _ => 0, (C.gs, C.xm, fun p => C.R0 (p + 15))⟩
abbrev E (C : Sf) : Env := safeE C.lv C.r0
/-- The words' addresses (`safeW`). -/
def w (C : Sf) (i : Nat) : UInt64 := C.E.w C.v i
/-- How many they are. -/
abbrev n (C : Sf) : Nat := (safeW C.r0).length
/-- Where it is over. -/
def fin (C : Sf) : Nat := C.P + safeN C.lv

/-- Which place of the model it is. -/
def pl : Nat → Stw.Pc | 0 => .sPub | 1 => .sSnap | 2 => .sSt | 3 => .asleep | 4 => .l3 | 5 => .lFlag | 6 => .l2 | 7 => .lWait | 8 => .rCnt false | 9 => .rFr false | _ => .run
/-- The words that others leave alone while the thread is there. -/
def own (p : Stw.Pc) : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] ++ match p with | .sPub | .sSnap | .sSt => [20, 26] | .asleep | .l3 | .lFlag | .l2 => [] | .lWait => [0, 1] | _ => [20, 26, 27]
/-- The words that it may write there. -/
def may : Stw.Pc → List Nat
  | .sPub => [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 26] | .sSnap => [19] | .sSt => [2] | .asleep => [22] | .l3 => [2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 23] | .l2 => [2] | .lWait => [0, 1, 22, 23, 24, 25] | .rFr _ => [19] | _ => []

variable [Gca]
structure Ok (C : Sf) : Prop where
  at_ : RtAt C.code C.base C.P (safeRt C.lv)
  ln : ∀ i, i < C.n → (C.w i).toNat + 8 ≤ 2 ^ 64
  ap : ∀ i, i < C.n → ∀ j, j < C.n → i ≠ j → Ap (C.w i) (C.w j)
  da0 : C.da ≠ 0
  rb0 : C.rb ≠ 0
  gate : C.gate &&& 0xFFFFFFFF ≠ 0

/-- At the first byte.  The thread says RUNNING, or SAFE if it is to come out. -/
structure Start (C : Sf) (m : X) : Prop where
  rip : m.rip = C.P
  sg : (m.fs, m.gs, m.xmm) = (C.fs, C.gs, C.xm)
  reg : ∀ i, i < 16 → m.reg i = C.R0 i
  st : read64 m.mem (C.w 2) = if C.lv then 2 else 3
  tab : read64 m.mem (C.w 4) = C.da
  gate : read64 m.mem (C.w 15) = C.gate
  num : read64 m.mem (C.w 16) = C.cpu
  blk : Rg C.rb (read64 m.mem (C.w 17))
  arm : read64 m.mem (C.w 18) ≠ 0

/-- **The thread is at the model's place `p`.** -/
def At (C : Sf) (p : Stw.Pc) (m : X) : Prop := ∃ k ∈ safeL C.lv C.r0, pl k.tag = p ∧ Sat C.E C.v C.P k m

/-- At the end: RSI is R15 (NIL), the others are as they were; but if the count was not the one that the thread had noted, R12 and R14 are the frontier and the limit in region 0's block now, and the count is noted. -/
structure Done (C : Sf) (p : Stw.Pc) (m : X) : Prop where
  pc : p = if C.lv then .run else .asleep
  rsi : m.reg 6 = C.R0 15
  kept : ∀ i ∈ [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 15], m.reg i = C.R0 i
  fr : (m.reg 12 = C.R0 12 ∧ m.reg 14 = C.R0 14) ∨
    (C.lv = true ∧ C.rb = 0x10000040 ∧ m.reg 12 = read64 m.mem 0x10000070 ∧ m.reg 14 = read64 m.mem 0x10000078 ∧ read64 m.mem (C.fs + 0x10005010) = read64 m.mem 0x10000060)

/-- Published before it says SAFE: its frame's top, the frontier, and region 0's count, noted. -/
structure Pub (C : Sf) (M : Nat → UInt8) : Prop where
  sp : read64 M (C.w 3) = C.R0 5 - 8
  fr : read64 M (C.rb + 0x30) = C.R0 12
  ct : read64 M (C.fs + 0x10005010) = read64 M 0x10000060

/-- `FUTEX_WAKE` of one, on the word on which the collector sleeps. -/
def Wake (C : Sf) (c : KCall) : Prop := c.nr = 202 ∧ c.a1 = C.w 22 ∧ c.a2 = 129 ∧ c.a3 = 1
/-- `FUTEX_WAIT` on the flag, which was not 0, for 20 ms. -/
def Wait (C : Sf) (c : KCall) (M : Nat → UInt8) : Prop := c.nr = 202 ∧ c.a1 = 0x10000FC8 ∧ c.a2 = 128 ∧ c.a3 ≠ 0 ∧ c.a4 = C.w 0 ∧ read64 M (C.w 0) = 0 ∧ read64 M (C.w 1) = 20000000

/-- The model's steps, and what memory had to be. -/
inductive Mv (C : Sf) (M : Nat → UInt8) : Stw.Pc → Stw.Pc → Prop
  | pub : Mv C M .sPub .sSnap
  | snap : Mv C M .sSnap .sSt
  | safe : Mv C M .sSt .asleep
  | run : Mv C M .l3 .lFlag
  | back : read64 M (C.w 21) ≠ 0 → Mv C M .lFlag .l2
  | out : read64 M (C.w 21) = 0 → Mv C M .lFlag (.rCnt false)
  | again : Mv C M .l2 .lWait
  | free : read64 M (C.w 21) = 0 → Mv C M .lWait .l3
  | same : (C.r0 = true → read64 M (C.w 19) = read64 M (C.w 20)) → Mv C M (.rCnt false) .run
  | newer : C.r0 = true → read64 M (C.w 19) ≠ read64 M (C.w 20) → Mv C M (.rCnt false) (.rFr false)
  | took : C.r0 = true → Mv C M (.rFr false) .run

/-- Only these words have changed. -/
def Kept (C : Sf) (l : List Nat) (M M' : Nat → UInt8) : Prop := ∀ y, (∀ i ∈ l, ¬ Bw (C.w i) y) → M' y = M y

/-- What one step does. -/
structure Did (C : Sf) (p : Stw.Pc) (m : X) (l : List KEv) (m' : X) (l' : List KEv) : Prop where
  kept : C.Kept (may p) m.mem m'.mem
  log : l' = l ∨ (l' = .sys m.kcall m.mem :: l ∧ ((p = .asleep ∧ C.Wake m.kcall) ∨ (p = .lWait ∧ (C.Wake m.kcall ∨ C.Wait m.kcall m.mem))))
  to : C.At p m' ∨ ∃ p', Mv C m.mem p p' ∧ C.At p' m' ∧ (p = .sSt → C.Pub m.mem) ∧ (p = .rFr false → read64 m'.mem (C.w 19) = read64 m'.mem (C.w 20))

section
variable {C : Sf} {p : Stw.Pc} {m m' : X} {M' : Nat → UInt8} {l l' : List KEv} {κ : Nat → Ans} {k : Nd}

theorem Ok.env (ok : C.Ok) : C.E.Ok C.v C.code C.base C.P where
  at_ := at1 ok.at_
  a40 h := absurd rfl h
  fa q hq := by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact beq_eq_false_iff_ne.mpr ok.da0
    rcases List.mem_cons.mp hq with rfl | hq
    · exact beq_eq_false_iff_ne.mpr ok.gate
    cases r : C.r0 with
    | true => rw [r] at hq; cases hq
    | false =>
      rw [r] at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact beq_eq_false_iff_ne.mpr ok.rb0
      · cases List.mem_singleton.mp hq; exact r
  ln := ok.ln
  ap := ok.ap

theorem chk (C : Sf) : C.E.chk safeOwn (safeMv C.r0) (safeEn C.lv C.r0) (safeL C.lv C.r0) = true := (Bool.and_eq_true_iff.mp (safe_chk C.lv C.r0)).1

/-- The words that all threads have, and most of its own, are the same whichever region it is. -/
theorem wE (C : Sf) {i : Nat} (h : i < 26) : C.w i = ((safeW true).getD i (.k 0)).w C.v := by
  show ((safeW C.r0).getD i (.k 0)).w C.v = _
  cases C.r0
  · refine congrArg (Ex.w C.v) ?_
    have : ∀ i, i < 26 → (safeW false).getD i (.k 0) = (safeW true).getD i (.k 0) := by decide
    exact this i h
  · rfl
theorem bl (C : Sf) : (safeBl C.r0).w C.v = C.rb := by
  cases r : C.r0
  · rfl
  · exact (beq_iff_eq.mp r).symm
/-- The frontier in its region's block. -/
theorem wF (C : Sf) : C.w 26 = C.rb + 0x30 := by
  have : ∀ r, (safeW r).getD 26 (.k 0) = (safeBl r).add' (.k 0x30) := by decide
  show ((safeW C.r0).getD 26 (.k 0)).w C.v = _
  rw [this, Ex.w_add', bl]; rfl
theorem n27 (C : Sf) {i : Nat} (h : i < 27) : i < C.n := by show i < (safeW C.r0).length; cases C.r0 <;> exact Nat.lt_of_lt_of_le h (by decide)

theorem Sat.lk (H : Sat C.E C.v C.P k m) {i : Nat} {x : Ex} (h : (look i k.kn == some (.e x)) = true) : read64 m.mem (C.w i) = x.w C.v := (H.kn _ (look_mem (beq_iff_eq.mp h))).2
theorem Sat.lkW (H : Sat C.E C.v C.P k m) {i j : Nat} (h : (look i k.kn == some (.wd j)) = true) : read64 m.mem (C.w i) = read64 m.mem (C.w j) := (H.kn _ (look_mem (beq_iff_eq.mp h))).2.2
theorem Sat.rgE (H : Sat C.E C.v C.P k m) {i : Nat} {x : Ex} (h : (k.g i == .e x) = true) (hi : i < 16) : m.reg i = x.w C.v := by
  have := H.reg i hi; rw [beq_iff_eq.mp h] at this; exact this
theorem Sat.rgW (H : Sat C.E C.v C.P k m) {i j : Nat} (h : (k.g i == .wd j) = true) (hi : i < 16) : j < C.n ∧ m.reg i = read64 m.mem (C.w j) := by
  have := H.reg i hi; rw [beq_iff_eq.mp h] at this; exact this

/-- **At the first byte** the thread is where the model's is when it is to publish, or when it is to say RUNNING. -/
theorem start (ok : C.Ok) (h : C.Start m) : C.At (if C.lv then .l3 else .sPub) m := by
  obtain ⟨z, hz⟩ := Rg.x h.blk C.v rfl
  obtain ⟨k, hk, q⟩ := List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (safe_chk C.lv C.r0)).2 z (by cases z <;> decide))
  obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.mp q
  refine ⟨k, hk, by rw [beq_iff_eq.mp q2]; cases C.lv <;> rfl, Nd.le_ok q1 (fun i hi => ((chk_nd C.chk hk).1 i hi).1) ⟨h.rip, h.sg, rfl, fun i hi => ?_, nofun, nofun, fun p hp => ?_⟩⟩
  · have e : ∀ i, i < 16 → ((List.range 16).map fun i => Av.e (.x i)).getD i .any = .e (.x i) := by decide
    show (((List.range 16).map fun i => Av.e (.x i)).getD i .any).is _ _ _ _
    rw [e i hi]; show m.reg i = if i < 16 then C.R0 i else _; rw [ite_eq_left hi]; exact h.reg i hi
  · simp only [safeS, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨n27 C (i := 2) (by decide), h.st.trans ?_⟩; cases C.lv <;> rfl
    · exact ⟨n27 C (by decide), h.tab⟩
    · exact ⟨n27 C (by decide), h.gate⟩
    · exact ⟨n27 C (by decide), h.num⟩
    · exact ⟨n27 C (i := 17) (by decide), hz⟩
    · exact ⟨n27 C (by decide), h.arm⟩

/-- What `safeEn` says, one by one. -/
theorem en (hk : k ∈ safeL C.lv C.r0) : (((((look 2 k.kn == some (.e (.k (safeSt k.tag)))) = true ∧ (k.tag = 1 ∨ k.tag = 2 ∨ k.tag = 3 → (look 3 k.kn == some (.e (.add (.x 5) (.k (0 - 8))))) = true)) ∧ (k.tag = 1 ∨ k.tag = 2 → (look 26 k.kn == some (.e (.x 12))) = true)) ∧
    (k.tag = 2 ∨ k.tag = 11 → (look 19 k.kn == some (.wd 20)) = true)) ∧ (k.atSys C.E = true → (k.tag = 3 ∧ safeWake k = true) ∨ (k.tag = 7 ∧ (safeWake k = true ∨ safeWait k = true)))) ∧
    (k.pc = safeN C.lv → (((if C.lv then k.tag = 10 ∨ k.tag = 11 else k.tag = 3) ∧ (k.g 6 == .e (.x 15)) = true) ∧ (∀ i ∈ [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 15], (k.g i == .e (.x i)) = true)) ∧
      if k.tag = 11 then (k.g 12 == .wd 26) = true ∧ (k.g 14 == .wd 27) = true else (k.g 12 == .e (.x 12)) = true ∧ (k.g 14 == .e (.x 14)) = true) := by
  have e := (chk_nd C.chk hk).2.1
  simp only [safeEn, Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ := e
  refine ⟨⟨⟨⟨⟨e1, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
  · rcases h with h | h | h <;> (rw [h] at e2; exact e2)
  · rcases h with h | h <;> (rw [h] at e3; exact e3)
  · rcases h with h | h <;> (rw [h] at e4; exact e4)
  · rw [show k.atSys (safeE C.lv C.r0) = true from h] at e5
    simpa [Bool.or_eq_true, Bool.and_eq_true] using e5
  · rw [h] at e6
    have e6 := (Bool.or_eq_true_iff.mp e6).resolve_left (by rw [bne_self_eq_false]; decide)
    simp only [Bool.and_eq_true] at e6
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := e6
    refine ⟨⟨⟨?_, b⟩, List.all_eq_true.mp c⟩, ?_⟩
    · split at a
      · rename_i q; rw [ite_eq_left q]; exact (Bool.or_eq_true_iff.mp a).imp beq_iff_eq.mp beq_iff_eq.mp
      · rename_i q; rw [ite_eq_right q]; exact beq_iff_eq.mp a
    · by_cases t : k.tag = 11
      · rw [ite_eq_left t]; rw [ite_eq_left (beq_iff_eq.mpr t)] at d; exact Bool.and_eq_true_iff.mp d
      · rw [ite_eq_right t]; rw [ite_eq_right (fun q => t (beq_iff_eq.mp q))] at d; exact Bool.and_eq_true_iff.mp d

theorem st_pl : ∀ t, safeSt t = UInt64.ofNat (pl t).st | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 10 => rfl
/-- **Its record says so.** -/
theorem At.st (h : C.At p m) : read64 m.mem (C.w 2) = UInt64.ofNat p.st := by
  obtain ⟨k, hk, rfl, H⟩ := h
  rw [Sat.lk H (en hk).1.1.1.1.1, ← st_pl]; rfl

theorem pl_inv : ∀ t, (pl t = .sSnap → t = 1) ∧ (pl t = .sSt → t = 2) ∧ (pl t = .asleep → t = 3) ∧ (pl t = .rFr false → t = 9)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 10 => by simp [pl]
/-- **And has its frame's top**, all through a safe region. -/
theorem At.sp (h : C.At p m) (hp : p = .sSnap ∨ p = .sSt ∨ p = .asleep) : read64 m.mem (C.w 3) = C.R0 5 - 8 := by
  obtain ⟨k, hk, rfl, H⟩ := h
  have t := pl_inv k.tag
  rw [Sat.lk H ((en hk).1.1.1.1.2 (hp.imp t.1 (Or.imp t.2.1 t.2.2.1)))]
  show C.R0 5 + (0 - 8) = _; rw [UInt64.zero_sub, UInt64.sub_eq_add_neg]
/-- On the way in it is at one of these. -/
theorem At.way_in (h : C.At p m) (e : C.lv = false) : p = .sPub ∨ p = .sSnap ∨ p = .sSt ∨ p = .asleep := by
  obtain ⟨k, hk, rfl, -⟩ := h
  have c : ∀ r, ((safeL false r).all fun k => decide (k.tag ≤ 3)) = true := by decide +kernel
  rw [e] at hk
  have := of_decide_eq_true (List.all_eq_true.mp (c _) k hk)
  revert this; generalize k.tag = t
  match t with
  | 0 | 1 | 2 | 3 => simp [pl]
  | _ + 4 => omega
theorem At.noted (h : C.At p m) (hp : p = .sSt) : read64 m.mem (C.w 19) = read64 m.mem (C.w 20) := by
  obtain ⟨k, hk, rfl, H⟩ := h
  exact Sat.lkW H ((en hk).1.1.2 (.inl ((pl_inv k.tag).2.1 hp)))

theorem own_pl : ∀ t, safeOwn t = own (pl t) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 10 => rfl
theorem may_pl : ∀ t, safeMay t = may (pl t) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 10 => rfl
/-- **Others write**, but not to the words that are the thread's own there. -/
theorem At.oth (ok : C.Ok) (h : C.At p m) (a : ∀ i ∈ own p, i < C.n → ∀ y, Bw (C.w i) y → M' y = m.mem y) : C.At p { m with mem := M' } := by
  obtain ⟨k, hk, rfl, H⟩ := h
  refine ⟨k, hk, rfl, H.oth fun i hi => ?_⟩
  obtain ⟨q1, q2⟩ := (chk_nd C.chk hk).1 i hi
  rw [own_pl] at q2
  exact read64_agree fun j hj => a i q2 q1 _ (Bw.of (ok.ln i q1) hj)

set_option maxRecDepth 100000 in
/-- There is no return in it. -/
theorem no_ret : ∀ lv r0, ((safeL lv r0).all fun k => !k.atRet (safeE lv r0)) = true := by decide +kernel

theorem ne_stop (H : Sat C.E C.v C.P k m) (h : m.rip ≠ C.fin) : k.pc ∉ C.E.stop := fun q => by
  have q : k.pc = safeN C.lv := List.mem_singleton.mp q
  exact h (by rw [H.rip, q]; rfl)
/-- **It is never stuck** before the end. -/
theorem At.goes (ok : C.Ok) (h : C.At p m) (ne : m.rip ≠ C.fin) : ∃ m' l', StepK κ C.code C.base m l m' l' := by
  obtain ⟨k, hk, -, H⟩ := h
  exact goes_ok ok.env H ((chk_nd C.chk hk).2.2 (ne_stop H ne))

/-- **At the end.** -/
theorem At.done (h : C.At p m) (e : m.rip = C.fin) : C.Done p m := by
  obtain ⟨k, hk, rfl, H⟩ := h
  have e : k.pc = safeN C.lv := by have := H.rip; rw [e] at this; unfold fin at this; omega
  obtain ⟨q, n⟩ := en hk
  obtain ⟨⟨⟨t1, e6⟩, ek⟩, ef⟩ := n e
  refine ⟨?_, Sat.rgE H e6 (by decide), fun i hi => ?_, ?_⟩
  · cases h : C.lv with
    | false => rw [h] at t1; rw [show k.tag = 3 from t1]; rfl
    | true =>
      rw [h] at t1
      rcases (show k.tag = 10 ∨ k.tag = 11 from t1) with t | t <;> (rw [t]; rfl)
  · have q : ∀ i ∈ [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 15], i < 16 := by decide
    rw [Sat.rgE H (ek i hi) (q i hi)]
    show (if i < 16 then _ else _) = _; exact ite_eq_left (q i hi)
  · split at ef
    · rename_i t
      obtain ⟨-, a⟩ := Sat.rgW H ef.1 (by decide)
      obtain ⟨b, c⟩ := Sat.rgW H ef.2 (by decide)
      have r : C.r0 = true := by
        cases r : C.r0 with
        | true => rfl
        | false => unfold Sf.n at b; rw [r] at b; exact absurd b (by decide)
      have rb : C.rb = 0x10000040 := beq_iff_eq.mp r
      have w27 : C.w 27 = 0x10000078 := by unfold w Env.w E; rw [r]; rfl
      refine .inr ⟨?_, rb, ?_, by rw [c, w27], ?_⟩
      · cases h : C.lv with
        | true => rfl
        | false => rw [h] at t1; have t1 : k.tag = 3 := t1; rw [t] at t1; cases t1
      · rw [a, wF, rb]; rfl
      · have := Sat.lkW H (q.1.2 (.inr t))
        rw [wE C (by decide), wE C (by decide)] at this; exact this
    · exact .inl ⟨Sat.rgE H ef.1 (by decide), Sat.rgE H ef.2 (by decide)⟩

/-- What it has published when it says SAFE. -/
theorem pub (hk : k ∈ safeL C.lv C.r0) (ht : k.tag = 2) (H : Sat C.E C.v C.P k m) : C.Pub m.mem := by
  obtain ⟨⟨⟨⟨⟨-, a⟩, b⟩, c⟩, -⟩, -⟩ := en hk
  refine ⟨?_, ?_, ?_⟩
  · rw [Sat.lk H (a (.inr (.inl ht)))]; show C.R0 5 + (0 - 8) = _; rw [UInt64.zero_sub, UInt64.sub_eq_add_neg]
  · rw [← wF]; exact Sat.lk H (b (.inr ht))
  · have := Sat.lkW H (c (.inl ht)); rw [wE C (by decide), wE C (by decide)] at this; exact this

/-- The kernel is asked for one of two things; for the second only where it waits. -/
theorem asked (hk : k ∈ safeL C.lv C.r0) (hs : k.atSys C.E = true) (H : Sat C.E C.v C.P k m) (h0 : m.reg 0 = 202) :
    (k.tag = 3 ∧ C.Wake m.kcall) ∨ (k.tag = 7 ∧ (C.Wake m.kcall ∨ C.Wait m.kcall m.mem)) := by
  have wk : safeWake k = true → C.Wake m.kcall := fun e => by
    simp only [safeWake, Bool.and_eq_true] at e
    exact ⟨h0, (Sat.rgE H e.1.1 (by decide)).trans (wE C (i := 22) (by decide)).symm, Sat.rgE H e.1.2 (by decide), Sat.rgE H e.2 (by decide)⟩
  refine ((en hk).1.2 hs).imp (.imp_right wk) (.imp_right (.imp wk fun e => ?_))
  simp only [safeWait, Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨⟨e7, e6⟩, e2⟩, e10⟩, k0⟩, k1⟩ := e
  refine ⟨h0, Sat.rgE H e7 (by decide), Sat.rgE H e6 (by decide), ?_, (Sat.rgE H e10 (by decide)).trans (wE C (i := 0) (by decide)).symm, Sat.lk H k0, Sat.lk H k1⟩
  have := H.reg 2 (by decide); rw [beq_iff_eq.mp e2] at this; exact this

/-- The table's steps are the model's. -/
theorem mv_ok {M : Nat → UInt8} {t u : Nat} {ev : List Ev} (h : safeMv C.r0 t u ev = true) (hf : ∀ e ∈ ev, e.So C.E C.v M) : pl u = pl t ∨ Mv C M (pl t) (pl u) := by
  have h := (Bool.and_eq_true_iff.mp h).2
  have so : ∀ e, (ev == [e]) = true → e.So C.E C.v M := fun e q => hf e (by rw [beq_iff_eq.mp q]; exact List.mem_cons_self)
  split at h
  · exact .inr .pub
  · exact .inr .snap
  · exact .inr .safe
  · exact .inr .run
  · exact .inr .again
  · exact .inr (.back (beq_eq_false_iff_ne.mp (so _ h)))
  · exact .inr (.out (beq_iff_eq.mp (so _ h)))
  · exact .inr (.free (beq_iff_eq.mp (so _ h)))
  · refine .inr (.same fun r => ?_)
    rw [ite_eq_left r] at h; exact beq_iff_eq.mp (so _ h)
  · obtain ⟨r, h⟩ := Bool.and_eq_true_iff.mp h
    exact .inr (.newer r (beq_eq_false_iff_ne.mp (so _ h)))
  · exact .inr (.took h)
  · rw [beq_iff_eq.mp h]; exact .inl rfl

theorem mv9 {r : Bool} {ev : List Ev} : ∀ {u : Nat}, safeMv r 9 u ev = true → u = 11 ∨ u = 9
  | 11, _ => .inl rfl
  | 9, _ => .inr rfl
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 10, h | _ + 12, h => by
    have := (Bool.and_eq_true_iff.mp h).2
    first | cases this | exact absurd (beq_iff_eq.mp this) (by omega)

/-- **Whatever the thread does next**, in any state of the kernel's: nothing that the model sees, or a step of the model.  (`hκ`: the kernel writes nothing for these calls.) -/
theorem did (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) (h : C.At p m) (ne : m.rip ≠ C.fin) (o : StepK κ C.code C.base m l m' l') : C.Did p m l m' l' := by
  obtain ⟨k, hk, rfl, H⟩ := h
  have ns := ne_stop H ne
  rcases chk_ok ok.env hκ C.chk hk ns H o with ⟨r, -⟩ | ⟨k', hk', ev, mv, d, g⟩
  · have c : ((safeL C.lv C.r0).all fun k => !k.atRet C.E) = true := no_ret C.lv C.r0
    have := List.all_eq_true.mp c k hk; rw [r] at this; cases this
  · refine ⟨fun y hy => d.kept y fun i hi => hy i ?_, ?_, ?_⟩
    · have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp mv).1 _ hi
      rw [← may_pl]; exact List.contains_iff_mem.mp this
    · rcases g with ⟨g, -⟩ | ⟨g, -, hs⟩
      · exact .inl g
      · have h0 := sys_ftx hs ((chk_nd C.chk hk).2.2 ns) H
        exact .inr ⟨g, (asked hk hs H h0).imp (fun ⟨t, q⟩ => ⟨by rw [t]; rfl, q⟩) fun ⟨t, q⟩ => ⟨by rw [t]; rfl, q⟩⟩
    · rcases mv_ok mv d.so with e | e
      · exact .inl ⟨k', hk', e, d.sat⟩
      · refine .inr ⟨_, e, ⟨k', hk', rfl, d.sat⟩, fun q => pub hk ((pl_inv _).2.1 q) H, fun q => ?_⟩
        have t := (pl_inv _).2.2.2 q
        have u : k'.tag = 11 := by
          rw [t] at mv e
          rcases mv9 mv with u | u
          · exact u
          · rw [u] at e; cases e
        exact Sat.lkW d.sat ((en hk').1.1.2 (.inr u))

/-! ## And the model -/

/-- What the model's count and the words say of each other: whether the count is the one that the thread noted. -/
def Ct (C : Sf) (i : Nat) (s : Stw.S) (M : Nat → UInt8) : Stw.Pc → Prop
  | .sPub | .sSnap => True
  | .rFr _ => s.count = (s.th i).snap
  | _ => s.count = (s.th i).snap ↔ read64 M (C.w 19) = read64 M (C.w 20)
/-- Thread `i` of the model is at `p`; the flag is set there if it is here; the first thread is the one whose region is region 0; and for it the count is another there if it is here. -/
structure Lk (C : Sf) (i : Nat) (p : Stw.Pc) (s : Stw.S) (m : X) : Prop where
  pc : (s.th i).pc = p
  fl : s.flag = none ↔ read64 m.mem (C.w 21) = 0
  i0 : C.r0 = true ↔ i = 0
  ct : C.r0 = true → C.Ct i s m.mem p

/-- What a step does not write. -/
theorem word_kept (ok : C.Ok) (h : C.Kept (may p) m.mem m'.mem) {j : Nat} (lj : j < 27) (hj : j ∉ may p) : read64 m'.mem (C.w j) = read64 m.mem (C.w j) := by
  refine read64_agree fun b hb => h _ fun i hi hw => ?_
  have li : i < 27 := by
    have : ∀ i ∈ may p, i < 27 := by cases p <;> simp [may]
    exact this i hi
  have a := ok.ap i (n27 C li) j (n27 C lj) fun q => hj (q ▸ hi)
  have b1 := Bw.of (ok.ln j (n27 C lj)) hb
  unfold Ap at a; unfold Bw at hw b1; omega

/-- **The code's step is the model's**: `next now … .go`, which is there to be taken; or the model stays as it is.  (That the first thread's frontier is in the block when it looks there is so in every state that the model can come to.) -/
theorem next_ok (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) {n i : Nat} {s : Stw.S} (hi : i < n) (rs : Stw.Reach Stw.now n s) (h : C.At p m) (k : C.Lk i p s m) (ne : m.rip ≠ C.fin) (o : StepK κ C.code C.base m l m' l') :
    (C.At p m' ∧ C.Lk i p s m') ∨ ∃ p' s', Mv C m.mem p p' ∧ Stw.next Stw.now n s i .go = some s' ∧ C.At p' m' ∧ C.Lk i p' s' m' := by
  have d := did ok hκ h ne o
  have fl : read64 m'.mem (C.w 21) = read64 m.mem (C.w 21) := word_kept ok d.kept (by decide) (by cases p <;> simp [may])
  have w20 : read64 m'.mem (C.w 20) = read64 m.mem (C.w 20) := word_kept ok d.kept (by decide) (by cases p <;> simp [may])
  have w19 : 19 ∉ may p → read64 m'.mem (C.w 19) = read64 m.mem (C.w 19) := word_kept ok d.kept (by decide)
  have k2 : s.flag = none ↔ read64 m'.mem (C.w 21) = 0 := by rw [fl]; exact k.fl
  have hn : ¬ n ≤ i := by omega
  rcases d.to with a | ⟨p', mv, a, -, t⟩
  · refine .inl ⟨a, k.pc, k2, k.i0, fun r => ?_⟩
    have c := k.ct r
    cases p <;> first | exact c | (simp only [Ct] at c ⊢; rw [w19 (by simp [may]), w20]; exact c)
  · have e := k.pc
    have ⟨s', h1, h2, h3, h4⟩ : ∃ s', Stw.next Stw.now n s i .go = some s' ∧ (s'.th i).pc = p' ∧ s'.flag = s.flag ∧ (C.r0 = true → C.Ct i s' m'.mem p') := by
      have ct := k.ct
      cases mv with
      | pub => simp [Stw.next, e, hn, Stw.S.put, Stw.upd, Ct]
      | snap => simp [Stw.next, e, hn, Stw.S.put, Stw.upd, Ct, a.noted rfl]
      | safe | run | again => simpa [Stw.next, e, hn, Stw.S.put, Stw.upd, Ct, w20, w19 (by simp [may])] using ct
      | back z =>
        have z : s.flag ≠ none := fun q => z (k.fl.mp q)
        simpa [Stw.next, e, hn, Stw.S.put, Stw.upd, Ct, z, w20, w19 (by simp [may])] using ct
      | out z | free z =>
        have z := k.fl.mpr z
        simpa [Stw.next, e, hn, Stw.S.put, Stw.upd, Ct, z, Stw.now, w20, w19 (by simp [may])] using ct
      | same z =>
        have q : i ≠ 0 ∨ s.count = (s.th i).snap := by
          cases r : C.r0 with
          | true => exact .inr ((ct r).mpr (z r))
          | false => exact .inl fun q => by rw [k.i0.mpr q] at r; cases r
        simpa [Stw.next, e, hn, Stw.S.put, Stw.upd, Ct, q, Stw.Th.looked, Stw.Th.runs, w20, w19 (by simp [may])] using ct
      | newer r z =>
        have q : ¬ (i ≠ 0 ∨ s.count = (s.th i).snap) := fun q => q.elim (fun q => q (k.i0.mp r)) fun q => z ((ct r).mp q)
        simp only [Stw.next, e, hn, q, ↓reduceIte, Stw.S.put, Option.some.injEq, exists_eq_left', Stw.upd, Ct, implies_true, and_self]
      | took r =>
        have c := ct r
        cases f : s.front with
        | none =>
          have := (Stw.now_good (rs.step i .go (by simp only [Stw.next, e, hn, f, ↓reduceIte]; rfl))).flt
          cases this
        | some g =>
          have t := t rfl
          have c : s.count = (s.th i).snap := c
          simp [Stw.next, e, hn, f, Stw.S.put, Stw.upd, Ct, Stw.Th.looked, Stw.Th.runs, c, t]
    exact .inr ⟨p', s', mv, h1, a, h2, by rw [h3]; exact k2, k.i0, h4⟩
end
end Sf
end Mvmproof.Thr
