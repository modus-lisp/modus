import A64proof.Proofs.Park
import A64proof.Proofs.CollStopFin

/-!
# `park` and the handshake's model

`Pk.At b p m`: thread and memory are where the model's thread is at `p` (`Stw.lean`), `b` saying which way it came.
* `Pk.start`: at the first word it is at `pPub`.
* `Pk.own`: whatever the thread does next, it is still at `p`, or has made a step of the model from there, or has returned; and what it has written and asked the kernel for.
* `Pk.At.oth`: it stays at `p` when others write, if they leave the thread's own words (`own`) alone.
* `Pk.At.goes`: it is never stuck.
* `Pk.next_ok`: the steps are those of `Stw.next old`.
-/
namespace A64proof
open Mvmproof
section
variable {κ : Nat → Ans} {code : List UInt32} {base : Nat} {m : A} {l : List KEv} {y : A × List KEv} {i : I}

/-- At an instruction of `A64.lean`'s. -/
theorem Own.ins (o : Own κ code base (m, l) y) (h : insAt code base m = some i) : y = (exec i m, l) ∨ ∃ s t r, i = .stlxr s t r ∧ y = (m.stfail s, l) := by
  cases o with
  | step e => rw [stepK_m (mstep_ins h)] at e; cases e; exact .inl rfl
  | fail e => rw [h] at e; cases e; exact .inr ⟨_, _, _, rfl, rfl⟩
  | clrex e => unfold insAt at h; rw [e, Option.bind_some, dec_clrex] at h; cases h
/-- At a system call. -/
theorem step_svc (h : fetch code base m.pc.toNat = some wSvc) (hn : nrOkA (m.reg 8) = true) : stepK κ code base (m, l) = some (m.sysret (κ l.length), ⟨m.kcall, m.mem⟩ :: l) := by
  have hs : mstep code base m = none := mstep_none h dec_svc (.inl (by decide))
  simp only [stepK, hs]; rw [ite_eq_left ⟨h, .inl hn⟩]
theorem Own.svc (o : Own κ code base (m, l) y) (h : fetch code base m.pc.toNat = some wSvc) (hn : nrOkA (m.reg 8) = true) : y = (m.sysret (κ l.length), ⟨m.kcall, m.mem⟩ :: l) := by
  cases o with
  | step e => rw [step_svc h hn] at e; exact (Option.some.inj e).symm
  | fail e => unfold insAt at e; rw [h, Option.bind_some, dec_svc] at e; cases e
  | clrex e => rw [h] at e; exact absurd (Option.some.inj e) (by decide)
end

namespace Gcr
attribute [local instance] anyLoc
namespace Pk

/-- The two system calls are where they should be. -/
def Svc (C : Pk) : Prop := ∀ j ∈ [54, 85], fetch C.code C.base (C.P + 4 * j) = some wSvc

/-- The call of `park`. -/
structure Start (C : Pk) (m : A64proof.A) : Prop where
  at_ : Pt C.P C.z 0 m.mem C.R0 m
  /-- There is a thread table; there are regions; this CPU's block, its number, and the block of its region. -/
  tab : read64 m.mem (C.w 4) = C.da
  gate : readZ m.mem (C.w 10) 4 ≠ 0
  tls : read64 m.mem (C.w 11) = C.cb
  num : read64 m.mem (C.w 12) = C.cpu
  blk : read64 m.mem (C.w 13) = C.rb

/-- Back at the caller: x1-x4 are what is in the pushed words now, which the collector may have changed. -/
structure Out (C : Pk) (m : A64proof.A) : Prop where
  pc : m.pc = C.R0 30
  sp : m.sp = C.R0 31
  kept : ∀ i ∈ krL, m.reg i = C.R0 i
  x1 : m.reg 1 = read64 m.mem (C.w 7)
  x2 : m.reg 2 = read64 m.mem (C.w 8)
  x3 : m.reg 3 = read64 m.mem (C.w 5)
  x4 : m.reg 4 = read64 m.mem (C.w 6)
  fx : (m.tp, m.q) = C.z

/-- Published before it says PARKED: its SP, the frontier (x24 is half of it), x1-x4. -/
def Pub (C : Pk) (M : Nat → UInt8) : Prop := C.MA (fun i => read64 M (C.w i)) ∧ read64 M (C.w 9) = C.R0 24 <<< (1 : Nat).toUInt64

/-- Which place of the model a cut point is. -/
def pl (b : Bool) : Nat → Stw.Pc | 28 => .pPub b | 31 => .p1 b | 109 | 111 | 115 => .p3 b | 119 => .pOut b | _ => .pWait b
/-- The words that others leave alone while the thread is there: the first 14, or the first 5. -/
def own : Stw.Pc → Nat | .pPub _ | .p1 _ | .pOut _ => 14 | _ => 5
/-- The words that it may write there. -/
def may : Stw.Pc → List Nat | .pPub _ => [3, 5, 6, 7, 8, 9] | .p1 _ => [2] | .pWait _ => [0, 1, 15, 16, 17, 18] | .p3 _ => [2, 16] | _ => []
/-- Only these words have changed. -/
def Kept (C : Pk) (l : List Nat) (M M' : Nat → UInt8) : Prop := ∀ y, (∀ i ∈ l, ¬ Bw (C.w i) y) → M' y = M y

/-- **The thread is at the model's place `p`**, and its record says so. -/
def At (C : Pk) (b : Bool) (p : Stw.Pc) (m : A64proof.A) : Prop :=
  ∃ c, pl b c = p ∧ C.To c m ∧ read64 m.mem (C.w 2) = UInt64.ofNat p.st ∧ (c = 28 ∨ read64 m.mem (C.w 3) = C.w 5)

/-- `FUTEX_WAKE` of one, on the word on which the collector sleeps. -/
def Wake (C : Pk) (c : KCall) : Prop := c.nr = 98 ∧ c.a1 = C.w 15 ∧ c.a2 = 129 ∧ c.a3 = 1
/-- `FUTEX_WAIT` on the flag, which was not 0, for 20 ms. -/
def Wait (C : Pk) (c : KCall) (M : Nat → UInt8) : Prop := c.nr = 98 ∧ c.a1 = C.w 14 ∧ c.a2 = 128 ∧ c.a3 ≠ 0 ∧ c.a4 = C.w 0 ∧ read64 M (C.w 0) = 0 ∧ read64 M (C.w 1) = 20000000

/-- The model's steps. -/
inductive Mv (b : Bool) : Stw.Pc → Stw.Pc → Prop
  | pub : Mv b (.pPub b) (.p1 b)
  | park : Mv b (.p1 b) (.pWait b)
  | free : Mv b (.pWait b) (.p3 b)
  | run : Mv b (.p3 b) (.pOut b)

/-- What one step does. -/
structure Did (C : Pk) (b : Bool) (p : Stw.Pc) (m : A64proof.A) (l : List KEv) (y : A64proof.A × List KEv) : Prop where
  kept : C.Kept (may p) m.mem y.1.mem
  log : y.2 = l ∨ (p = .pWait b ∧ ∃ c, y.2 = ⟨c, m.mem⟩ :: l ∧ (C.Wake c ∨ C.Wait c m.mem))
  to : C.At b p y.1 ∨
    (∃ p', Mv b p p' ∧ C.At b p' y.1 ∧ (p = .pWait b → read64 m.mem (C.w 14) = 0) ∧ (p = .p1 b → C.Pub m.mem)) ∨
    (p = .pOut b ∧ C.Out y.1)

section
variable {C : Pk} {b : Bool} {c c' : Nat} {p : Stw.Pc} {R : Nat → UInt64} {M M' : Nat → UInt8} {m m1 : A64proof.A} {l : List KEv} {y : A64proof.A × List KEv} {κ : Nat → Ans}

/-! ## The words -/

theorem Ok.lw (ok : C.Ok) : Lw C.w 14 19 := ⟨by decide, fun i h => by have := ok.ln i h; omega, fun i hi j hj hn => ok.ap i hi j (by omega) hn⟩
theorem Kept.rd (ok : C.Ok) {ls : List Nat} (h : C.Kept ls M M') {i : Nat} (hi : i < 19) (hl : (ls.all fun j => decide (j < 19) && i != j) = true) : read64 M' (C.w i) = read64 M (C.w i) := by
  refine read64_agree fun k hk => h _ fun j hj hb => ?_
  have q := List.all_eq_true.mp hl j hj
  rw [Bool.and_eq_true_iff] at q
  have hj' := of_decide_eq_true q.1
  have hn : i ≠ j := by simpa using q.2
  have a := ok.ap i hi j hj' hn; have b1 := Bw.of (ok.ln i hi) hk
  unfold Ap at a; unfold Bw at hb b1; omega
theorem Kept.mono {l1 l2 : List Nat} (h : C.Kept l1 M M') (e : ∀ i ∈ l1, i ∈ l2) : C.Kept l2 M M' := fun y hy => h y fun i hi => hy i (e i hi)
theorem Kept.wr {j : Nat} (ok : C.Ok) (hj : j < 19) (v : UInt64) : C.Kept [j] M (write64 M (C.w j) v) := fun _ hy => wr_out (by have := ok.ln j hj; omega) (hy j List.mem_cons_self)
theorem Kept.rfl' {ls : List Nat} : C.Kept ls M M := fun _ _ => rfl

theorem F.cut (h : C.F c m) : c ∈ cuts := by
  obtain ⟨R, -, -, h⟩ := h
  unfold Fc at h; split at h
  all_goals first | exact h.elim | decide
theorem To.cut (h : C.To c m) : c ∈ cuts := by
  obtain ⟨k, m', -, h⟩ := h; exact (h m.mem).cut
theorem F.w3 (h : C.F c m) : read64 m.mem (C.w 3) = C.w 5 := by
  obtain ⟨R, -, -, h⟩ := h
  unfold Fc at h; split at h
  all_goals first | exact h.elim | exact h.1.1 | exact h.1

/-! ## The way in, and out -/

/-- **From the first word to the first cut point.** -/
theorem entry (ok : C.Ok) (h : C.Start m) : C.To 28 m := by
  have hl := ok.lw
  let ρ := Vl.at C.P C.z m.mem C.R0
  have n4 : ((Ex.k 268500968).add (.x 41)).w ρ = C.w 11 := rfl
  have q4 : (Ex.ld (.mem 0) ((Ex.k 268500968).add (.x 41)) 8).w ρ = C.cb := by rw [Ex.w_ld, n4, readZ_8]; exact h.tls
  have n5 : ((Ex.ld (.mem 0) ((Ex.k 268500968).add (.x 41)) 8).add (.k 16)).w ρ = C.w 12 := congrArg (· + (16 : UInt64)) q4
  have q5 : (Ex.ld (.mem 0) ((Ex.ld (.mem 0) ((Ex.k 268500968).add (.x 41)) 8).add (.k 16)) 8).w ρ = C.cpu := by rw [Ex.w_ld, n5, readZ_8]; exact h.num
  have n6 : ((Ex.k 268439304).add ((Ex.ld (.mem 0) ((Ex.ld (.mem 0) ((Ex.k 268500968).add (.x 41)) 8).add (.k 16)) 8).shl 2)).w ρ = C.w 13 := congrArg (fun v : UInt64 => 0x10000F08 + v <<< (2 : Nat).toUInt64) q5
  have q6 : (Ex.ld (.mem 0) ((Ex.k 268439304).add ((Ex.ld (.mem 0) ((Ex.ld (.mem 0) ((Ex.k 268500968).add (.x 41)) 8).add (.k 16)) 8).shl 2)) 8).w ρ = C.rb := by rw [Ex.w_ld, n6, readZ_8]; exact h.blk
  have g : (Ex.ld (.mem 0) (.k 268439544) 4).w ρ = readZ m.mem (C.w 10) 4 := rfl
  have o : ∀ {i n : Nat}, i < 14 → i ≠ 2 → n ≤ 8 → ∀ {e : Ex} {l : List (Ex × Nat)}, e.w ρ = C.w i → OffE (C.D (ph 28)) ρ l → OffE (C.D (ph 28)) ρ ((e, n) :: l) := fun h1 h2 h3 _ _ h4 h5 =>
    off_w h4 (fun k hk => ok.nD (by decide) h1 h2 k (by omega)) h5
  have kk : ∀ {i : Nat}, i ∈ ws 28 → i < 19 → ∀ {e : Ex} {l : List (Ex × Nat)}, e.w ρ = C.w i → OffE (C.K 28) ρ l → OffE (C.K 28) ρ ((e, 8) :: l) := fun h1 h2 _ _ h4 h5 =>
    off_w h4 (fun _ hj d => d _ h1 (Bw.of (ok.ln _ h2) hj)) h5
  have E := ((((Ew.start (a := C.w) (w := 14) (n := 19) m.mem).wr hl (i := 7) (by decide) rfl (C.R0 1)).wr hl (i := 8) (by decide) rfl (C.R0 2)).wr hl (i := 5) (by decide) rfl (C.R0 3)).wr hl (i := 6) (by decide) rfl (C.R0 4) |>.wr hl (i := 3) (by decide) rfl (C.w 5)
  refine ok.way' k0ft k0ftT h.at_ (fun _ _ => rfl) rfl rfl (csw_ok (ρ := ρ) hl
    [((Ex.x 31).add (.k 18446744073709551600), 7), ((Ex.x 31).add (.k 18446744073709551608), 8), ((Ex.x 31).add (.k 18446744073709551584), 5), ((Ex.x 31).add (.k 18446744073709551592), 6), ((Ex.x 14).add (.k 112), 3),
      (.k 268439544, 10), ((Ex.k 268500968).add (.x 41), 11), ((Ex.ld (.mem 0) ((Ex.k 268500968).add (.x 41)) 8).add (.k 16), 12),
      ((Ex.k 268439304).add ((Ex.ld (.mem 0) ((Ex.ld (.mem 0) ((Ex.k 268500968).add (.x 41)) 8).add (.k 16)) 8).shl 2), 13)]
    [.q (.eq (.ld (.mem 0) (.k 268439544) 4) (.k 0)) false, .q (.eq (.ld (.mem 0) ((Ex.k 268439304).add ((Ex.ld (.mem 0) ((Ex.ld (.mem 0) ((Ex.k 268500968).add (.x 41)) 8).add (.k 16)) 8).shl 2)) 8) (.k 0)) false]
    (by decide)
    (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, n4⟩ (al1 ⟨by decide, n5⟩ (al1 ⟨by decide, n6⟩ nofun)))))))))
    (al_mem (q_e (v := 0) false g rfl (dF h.gate)) (al_mem (q_e (v := 0) false q6 rfl (dF ok.rb0)) nofun)))
    (o (i := 7) (by decide) (by decide) (by decide) rfl (o (i := 8) (by decide) (by decide) (by decide) rfl (o (i := 5) (by decide) (by decide) (by decide) rfl (o (i := 6) (by decide) (by decide) (by decide) rfl
      (o (i := 3) (by decide) (by decide) (by decide) rfl (o (i := 10) (by decide) (by decide) (by decide) rfl (o (i := 11) (by decide) (by decide) (by decide) n4 (o (i := 12) (by decide) (by decide) (by decide) n5
      (o (i := 13) (by decide) (by decide) (by decide) n6 off_nil)))))))))
    (by rw [k0ftW]; exact kk (i := 7) (by decide) (by decide) rfl (kk (i := 8) (by decide) (by decide) rfl (kk (i := 5) (by decide) (by decide) rfl (kk (i := 6) (by decide) (by decide) rfl (kk (i := 3) (by decide) (by decide) rfl off_nil)))))
    (M' := write64 (write64 (write64 (write64 (write64 m.mem (C.w 7) (C.R0 1)) (C.w 8) (C.R0 2)) (C.w 5) (C.R0 3)) (C.w 6) (C.R0 4)) (C.w 3) (C.w 5))
    (by show writeN (writeN (writeN (writeN (writeN _ _ _ 8) _ _ 8) _ _ 8) _ _ 8) _ _ 8 = _; rw [writeN_8, writeN_8, writeN_8, writeN_8, writeN_8]; rfl)
    ⟨⟨E.v 3 (by decide), (E.v 4 (by decide)).trans h.tab, E.v 5 (by decide), E.v 6 (by decide), E.v 7 (by decide), E.v 8 (by decide)⟩, rfl, q6, rfl⟩

theorem Kr.rs {c : Nat} (H : Pt C.P C.z c M R m) (k : C.Kr R) : ∀ i ∈ krL, m.reg i = C.R0 i := fun i hi => by
  have l : ∀ i ∈ krL, i < 31 := by decide
  have := l i hi
  rw [← k i hi, ← H.reg i (by omega)]; unfold A64proof.A.rs; rw [ite_eq_right (by omega)]
theorem Pt.rg {c : Nat} (H : Pt C.P C.z c M R m) {i : Nat} (hi : i < 31) : m.reg i = R i := by
  rw [← H.reg i (by omega)]; unfold A64proof.A.rs; rw [ite_eq_right (by omega)]
theorem insF {c : Nat} (ok : C.Ok) (H : Pt C.P C.z c M R m) {i : I} (hi : parkT[c]? = some i) (hn : i ≠ hole) : insAt C.code C.base m = some i := ok.lies.ins hi hn H.pc

/-- **The return.** -/
theorem c119 (ok : C.Ok) (h : C.F 119 m) : insAt C.code C.base m = some (.ret 30) ∧ C.Out (exec (.ret 30) m) := by
  obtain ⟨R, H, k, -, b31, b1, b2, b3, b4⟩ := h
  exact ⟨insF ok H rfl nofun, ⟨Kr.rs H k 30 (by decide), (H.reg 31 (by decide)).trans b31, fun i hi => Kr.rs (m := m) H k i hi, (Pt.rg H (by decide)).trans b1, (Pt.rg H (by decide)).trans b2, (Pt.rg H (by decide)).trans b3, (Pt.rg H (by decide)).trans b4, H.fx⟩⟩

/-- What a STR, or a STLXR that stores, does to memory. -/
theorem memS {t n o : Nat} (h : m.rs n + UInt64.ofNat o = C.w c) : (exec (.str t n o) m).mem = write64 m.mem (C.w c) (m.rz t) := by rw [← h]; rfl
theorem memX {s t n : Nat} (h : m.rs n = C.w c) : (exec (.stlxr s t n) m).mem = write64 m.mem (C.w c) (m.rz t) := by
  rw [← h]; simp only [exec, A64proof.A.wz]; split <;> rfl
theorem memF (s : Nat) : (m.stfail s).mem = m.mem := by unfold A64proof.A.stfail A64proof.A.wz; split <;> rfl

/-! ## The state and the published SP along the way -/

theorem At.to (hc : C.To c m) (s : read64 m.mem (C.w 2) = UInt64.ofNat (pl b c).st) (w : c = 28 ∨ read64 m.mem (C.w 3) = C.w 5) : C.At b (pl b c) m := ⟨c, rfl, hc, s, w⟩

/-- A step to a cut point of the same place that writes the words `ls`. -/
theorem still (ok : C.Ok) {ls : List Nat} (hp : pl b c' = pl b c) (h : C.F c m) (s : read64 m.mem (C.w 2) = UInt64.ofNat (pl b c).st) (T : C.To c' m1) (hk : C.Kept ls m.mem m1.mem) (hl : (ls.all fun j => decide (j < 19) && 2 != j && 3 != j) = true) :
    C.At b (pl b c) m1 := by
  have h2 : (ls.all fun j => decide (j < 19) && 2 != j) = true := List.all_eq_true.mpr fun j hj => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hl j hj)).1
  have h3 : (ls.all fun j => decide (j < 19) && 3 != j) = true := List.all_eq_true.mpr fun j hj => by
    have := List.all_eq_true.mp hl j hj; simp only [Bool.and_eq_true] at this ⊢; exact ⟨this.1.1, this.2⟩
  exact ⟨c', hp, T, (hk.rd ok (by decide) h2).trans s, .inr ((hk.rd ok (by decide) h3).trans h.w3)⟩

theorem did (b : Bool) (c : Nat) {p : Stw.Pc} (_ : pl b c = p) {ls : List Nat} (hk : C.Kept ls m.mem y.1.mem) (hs : ∀ i ∈ ls, i ∈ may p) (hl : y.2 = l) (t : C.At b p y.1) : C.Did b p m l y := ⟨hk.mono hs, .inl hl, .inl t⟩

/-- A cut point's instruction that writes nothing, or a STLXR that fails or that writes the word `j`: the thread is at the same place. -/
theorem load (ok : C.Ok) (h : C.F c m) (s : read64 m.mem (C.w 2) = UInt64.ofNat (pl b c).st) {i : I} (hi : insAt C.code C.base m = some i) (ns : isSto i = false) (o : Own κ C.code C.base (m, l) y)
    (T : ∃ c', pl b c' = pl b c ∧ C.To c' (exec i m)) : C.Did b (pl b c) m l y := by
  obtain ⟨c', e, T⟩ := T
  rcases o.ins hi with rfl | ⟨_, _, _, rfl, -⟩
  · have k : C.Kept [] m.mem (exec i m).mem := by rw [exec_mem ns]; exact Kept.rfl'
    exact did b c rfl k nofun rfl (still ok e h s T k rfl)
  · cases ns
theorem stx (ok : C.Ok) (h : C.F c m) (s : read64 m.mem (C.w 2) = UInt64.ofNat (pl b c).st) {ws t n j : Nat} (hi : insAt C.code C.base m = some (.stlxr ws t n)) (o : Own κ C.code C.base (m, l) y)
    (hn : m.rs n = C.w j) (hj : (decide (j < 19) && 2 != j && 3 != j) = true) (hm : j ∈ may (pl b c))
    (T : ∃ c', pl b c' = pl b c ∧ C.To c' (exec (.stlxr ws t n) m)) (T' : ∃ c', pl b c' = pl b c ∧ C.To c' (m.stfail ws)) : C.Did b (pl b c) m l y := by
  have hj' : ([j].all fun j => decide (j < 19) && 2 != j && 3 != j) = true := by rw [List.all_cons, hj]; rfl
  have j19 : j < 19 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hj; exact hj.1.1
  rcases o.ins hi with rfl | ⟨_, _, _, e, rfl⟩
  · obtain ⟨c', e, T⟩ := T
    have k : C.Kept [j] m.mem (exec (.stlxr ws t n) m).mem := by rw [memX hn]; exact Kept.wr ok j19 _
    exact did b c rfl k (al1 hm nofun) rfl (still ok e h s T k hj')
  · cases e
    obtain ⟨c', e, T⟩ := T'
    have k : C.Kept [] m.mem (m.stfail ws).mem := by rw [memF]; exact Kept.rfl'
    exact did b c rfl k nofun rfl (still ok e h s T k rfl)

/-- A cut point's STR to the state's word, or the frontier's, or the load of a flag that is 0: the model steps. -/
theorem moved (ok : C.Ok) {ls : List Nat} {p' : Stw.Pc} (hp : pl b c' = p') (hv : Mv b (pl b c) p') (h : C.F c m) (T : C.To c' m1) (hk : C.Kept ls m.mem m1.mem) (hm : ∀ i ∈ ls, i ∈ may (pl b c))
    (h3 : (ls.all fun j => decide (j < 19) && 3 != j) = true) (s : read64 m1.mem (C.w 2) = UInt64.ofNat p'.st) (f : pl b c = .pWait b → read64 m.mem (C.w 14) = 0) (q : pl b c = .p1 b → C.Pub m.mem) : C.Did b (pl b c) m l (m1, l) :=
  ⟨hk.mono hm, .inl rfl, .inr (.inl ⟨p', hv, ⟨c', hp, T, s, .inr ((hk.rd ok (by decide) h3).trans h.w3)⟩, f, q⟩)⟩

/-- **One step from a cut point.** -/
theorem cut_did (ok : C.Ok) (sv : C.Svc) (hκ : ∀ j M, (κ j).put M = M) (h : C.F c m) (s : read64 m.mem (C.w 2) = UInt64.ofNat (pl b c).st) (o : Own κ C.code C.base (m, l) y) : C.Did b (pl b c) m l y := by
  have hc := h.cut
  simp only [cuts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 28: the frontier
    obtain ⟨hi, T⟩ := c28 ok h
    obtain ⟨R, H, k, -, -, b15, b16⟩ := id h
    rcases o.ins hi with rfl | ⟨_, _, _, e, -⟩
    · have k9 : C.Kept [9] m.mem (exec (.str 16 15 48) m).mem := by rw [memS (c := 9) (congrArg (· + (48 : UInt64)) ((H.reg 15 (by decide)).trans b15))]; exact Kept.wr ok (by decide) _
      exact moved ok (c' := 31) rfl .pub h T k9 (al1 (by simp [may, pl]) nofun) rfl ((k9.rd ok (by decide) rfl).trans s) nofun nofun
    · cases e
  · -- 31: PARKED
    obtain ⟨hi, T⟩ := c31 ok h
    obtain ⟨R, H, k, ma, b9, -, b16⟩ := id h
    rcases o.ins hi with rfl | ⟨_, _, _, e, -⟩
    · have e : (exec (.str 16 14 104) m).mem = write64 m.mem (C.w 2) (m.rz 16) := memS (c := 2) (congrArg (· + (104 : UInt64)) ((H.reg 14 (by decide)).trans (k 14 (by decide))))
      have k2 : C.Kept [2] m.mem (exec (.str 16 14 104) m).mem := by rw [e]; exact Kept.wr ok (by decide) _
      exact moved ok (c' := 35) rfl .park h T k2 (al1 (by simp [may, pl]) nofun) rfl (by rw [e, read64_write64]; exact (H.reg 16 (by decide)).trans b16) nofun fun _ => ⟨ma, b9⟩
    · cases e
  · obtain ⟨hi, T⟩ := c35 ok h
    exact load ok h s hi rfl o (T.elim (fun T => ⟨60, rfl, T⟩) fun T => ⟨43, rfl, T⟩)
  · obtain ⟨hi, T⟩ := c43 ok h
    exact load ok h s hi rfl o ⟨44, rfl, T⟩
  · obtain ⟨hi, T, T'⟩ := c44 ok h
    obtain ⟨R, H, k, -, -, b11⟩ := id h
    exact stx ok h s hi o (j := 15) ((H.reg 11 (by decide)).trans b11) rfl (by simp [may, pl]) (T.elim (fun T => ⟨60, rfl, T⟩) fun T => ⟨54, rfl, T⟩) ⟨43, rfl, T'⟩
  · -- 54: the collector is woken
    obtain ⟨R, H, k, -, b31, b0, b1, b2, b3, b8⟩ := id h
    have hf : fetch C.code C.base m.pc.toNat = some wSvc := by
      rw [ok.lies.pcN (T := parkT) (pc := 54) (i := hole) rfl H.pc]; exact sv 54 (by decide)
    have r8 : m.reg 8 = 98 := (Pt.rg H (by decide)).trans b8
    cases o.svc hf (by rw [r8]; rfl)
    have k0 : C.Kept [] m.mem (m.sysret (κ l.length)).mem := by rw [show (m.sysret (κ l.length)).mem = m.mem from hκ _ _]; exact Kept.rfl'
    exact ⟨k0.mono nofun, .inr ⟨rfl, _, rfl, .inl ⟨r8, (Pt.rg H (by decide)).trans b0, (Pt.rg H (by decide)).trans b1, (Pt.rg H (by decide)).trans b2⟩⟩, .inl (still ok (c' := 60) rfl h s (c54 ok h (hκ _ _)) k0 rfl)⟩
  · obtain ⟨hi, T⟩ := c60 ok h
    exact load ok h s hi rfl o ⟨62, rfl, T⟩
  · obtain ⟨hi, T, T'⟩ := c62 ok h
    obtain ⟨R, H, k, -, -, b0, -⟩ := id h
    exact stx ok h s hi o (j := 16) ((H.reg 0 (by decide)).trans b0) rfl (by simp [may, pl]) ⟨68, rfl, T⟩ ⟨60, rfl, T'⟩
  · -- 68: the flag
    obtain ⟨hi, T⟩ := c68 ok h
    rcases T with ⟨z, T⟩ | ⟨-, T⟩
    · rcases o.ins hi with rfl | ⟨_, _, _, e, -⟩
      · have k0 : C.Kept [] m.mem (exec (.ldr 12 11 0) m).mem := by rw [exec_mem rfl]; exact Kept.rfl'
        exact moved ok (c' := 109) rfl .free h T k0 nofun rfl ((k0.rd ok (by decide) rfl).trans s) (fun _ => z) nofun
      · cases e
    · exact load ok h s hi rfl o ⟨72, rfl, T⟩
  · obtain ⟨hi, T⟩ := c72 ok h
    exact load ok h s hi rfl o ⟨74, rfl, T⟩
  · obtain ⟨hi, T, T'⟩ := c74 ok h
    obtain ⟨R, H, k, -, -, b0, -⟩ := id h
    exact stx ok h s hi o (j := 17) ((H.reg 0 (by decide)).trans b0) rfl (by simp [may, pl]) ⟨85, rfl, T⟩ ⟨72, rfl, T'⟩
  · -- 85: the sleep
    obtain ⟨R, H, k, -, r0, r1, b31, -, -, b0, b1, b2, b3, b8⟩ := id h
    have hf : fetch C.code C.base m.pc.toNat = some wSvc := by
      rw [ok.lies.pcN (T := parkT) (pc := 85) (i := hole) rfl H.pc]; exact sv 85 (by decide)
    have r8 : m.reg 8 = 98 := (Pt.rg H (by decide)).trans b8
    cases o.svc hf (by rw [r8]; rfl)
    have k0 : C.Kept [] m.mem (m.sysret (κ l.length)).mem := by rw [show (m.sysret (κ l.length)).mem = m.mem from hκ _ _]; exact Kept.rfl'
    exact ⟨k0.mono nofun, .inr ⟨rfl, _, rfl, .inr ⟨r8, (Pt.rg H (by decide)).trans b0, (Pt.rg H (by decide)).trans b1, fun e => b2 ((Pt.rg H (by decide)).symm.trans e), (Pt.rg H (by decide)).trans b3, r0, r1⟩⟩,
      .inl ((c85 ok h (hκ l.length m.mem)).elim (fun T => still ok (c' := 68) rfl h s T k0 rfl) fun T => still ok (c' := 90) rfl h s T k0 rfl)⟩
  · obtain ⟨hi, T⟩ := c90 ok h
    exact load ok h s hi rfl o (T.elim (fun T => ⟨98, rfl, T⟩) fun T => ⟨68, rfl, T⟩)
  · obtain ⟨hi, T⟩ := c98 ok h
    exact load ok h s hi rfl o ⟨100, rfl, T⟩
  · obtain ⟨hi, T, T'⟩ := c100 ok h
    obtain ⟨R, H, k, -, -, b0, -⟩ := id h
    exact stx ok h s hi o (j := 18) ((H.reg 0 (by decide)).trans b0) rfl (by simp [may, pl]) ⟨68, rfl, T⟩ ⟨98, rfl, T'⟩
  · obtain ⟨hi, T⟩ := c109 ok h
    exact load ok h s hi rfl o ⟨111, rfl, T⟩
  · obtain ⟨hi, T, T'⟩ := c111 ok h
    obtain ⟨R, H, k, -, -, b0⟩ := id h
    exact stx ok h s hi o (j := 16) ((H.reg 0 (by decide)).trans b0) rfl (by simp [may, pl]) ⟨115, rfl, T⟩ ⟨109, rfl, T'⟩
  · -- 115: RUNNING
    obtain ⟨hi, T⟩ := c115 ok h
    obtain ⟨R, H, k, -, -, b16⟩ := id h
    rcases o.ins hi with rfl | ⟨_, _, _, e, -⟩
    · have e : (exec (.str 16 14 104) m).mem = write64 m.mem (C.w 2) (m.rz 16) := memS (c := 2) (congrArg (· + (104 : UInt64)) ((H.reg 14 (by decide)).trans (k 14 (by decide))))
      have k2 : C.Kept [2] m.mem (exec (.str 16 14 104) m).mem := by rw [e]; exact Kept.wr ok (by decide) _
      exact moved ok (c' := 119) rfl .run h T k2 (al1 (by simp [may, pl]) nofun) rfl (by rw [e, read64_write64]; exact (H.reg 16 (by decide)).trans b16) nofun nofun
    · cases e
  · -- 119
    obtain ⟨hi, T⟩ := c119 ok h
    rcases o.ins hi with rfl | ⟨_, _, _, e, -⟩
    · exact ⟨Kept.rfl', .inl rfl, .inr (.inr ⟨rfl, T⟩)⟩
    · cases e

/-! ## The whole of it -/

/-- **The call**: the thread is where the model's is when it is to publish. -/
theorem start (ok : C.Ok) (h : C.Start m) (s : read64 m.mem (C.w 2) = 3) (b : Bool) : C.At b (.pPub b) m := ⟨28, rfl, entry ok h, s, .inl rfl⟩

/-- **Whatever the thread does next**, in any state of the kernel's: nothing that the model sees, or a step of the model, or it returns.  (`hκ`: the kernel writes nothing for these calls.) -/
theorem did_own (ok : C.Ok) (sv : C.Svc) (hκ : ∀ j M, (κ j).put M = M) (h : C.At b p m) (o : Own κ C.code C.base (m, l) y) : C.Did b p m l y := by
  obtain ⟨c, rfl, T, s, w⟩ := h
  have hc := T.cut
  rcases T.own o with F | ⟨e, T', k⟩
  · exact cut_did ok sv hκ F s o
  · have kk : C.Kept (ws c) m.mem y.1.mem := k
    have q : ∀ c ∈ cuts, (∀ i ∈ ws c, i ∈ may (pl b c)) ∧ ((ws c).all fun j => decide (j < 19) && 2 != j) = true ∧ (c = 28 ∨ ((ws c).all fun j => decide (j < 19) && 3 != j) = true) := by cases b <;> decide
    obtain ⟨q1, q2, q3⟩ := q c hc
    refine ⟨kk.mono q1, .inl e, .inl ⟨c, rfl, T', (kk.rd ok (by decide) q2).trans s, ?_⟩⟩
    rcases q3 with q3 | q3
    · exact .inl q3
    · exact w.imp id (kk.rd ok (by decide) q3).trans

/-- **Others write**, but not to the words that are the thread's own there. -/
theorem At.oth (ok : C.Ok) (h : C.At b p m) (a : ∀ i, i < own p → ∀ y, Bw (C.w i) y → M' y = m.mem y) : C.At b p { m with mem := M' } := by
  obtain ⟨c, rfl, T, s, w⟩ := h
  have hc := T.cut
  have q : ∀ c ∈ cuts, ph c = own (pl b c) ∧ 3 < ph c := by cases b <;> decide
  obtain ⟨q1, q2⟩ := q c hc
  have r : ∀ {i}, i < ph c → read64 M' (C.w i) = read64 m.mem (C.w i) := fun h => read64_agree fun k hk => a _ (q1 ▸ h) _ (Bw.of (ok.ln _ (by have := ph_le c; omega)) hk)
  refine ⟨c, rfl, T.oth fun y hy => ?_, (r (by omega)).trans s, w.imp id (r q2).trans⟩
  obtain ⟨i, h1, -, h3⟩ := Classical.not_not.mp hy
  exact a i (q1 ▸ h1) y h3

/-- **It is never stuck.** -/
theorem At.goes (ok : C.Ok) (sv : C.Svc) (h : C.At b p m) : ∃ y, Own κ C.code C.base (m, l) y := by
  obtain ⟨c, rfl, T, s, w⟩ := h
  rcases T.goes with F | ⟨m1, e⟩
  · have hc := F.cut
    obtain ⟨R, H, k, f⟩ := id F
    have q : ∀ c ∈ cuts, (parkT[c]?.any fun i => i != hole) = true ∨ c ∈ [54, 85] := by decide
    rcases q c hc with q | q
    · cases hi : parkT[c]? with
      | none => rw [hi] at q; cases q
      | some i => rw [hi] at q; exact ⟨_, .step (stepK_m (mstep_ins (insF ok H hi (by simpa using q))))⟩
    · have hf : fetch C.code C.base m.pc.toNat = some wSvc := by
        have h2 : ∀ c ∈ [54, 85], parkT[c]? = some hole := by decide
        rw [ok.lies.pcN (h2 c q) H.pc]; exact sv c q
      have r8 : m.reg 8 = 98 := by
        rw [Pt.rg H (by decide)]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at q
        rcases q with rfl | rfl
        · exact f.2.2.2.2.2.2
        · exact f.2.2.2.2.2.2.2.2.2.2
      exact ⟨_, .step (step_svc hf (by rw [r8]; rfl))⟩
  · exact ⟨_, .step (stepK_m e)⟩

/-! ## And the model -/

/-- Thread `i` of the model is at `p`, and the flag is set there if it is here. -/
def Lk (C : Pk) (i : Nat) (p : Stw.Pc) (s : Stw.S) (m : A64proof.A) : Prop := (s.th i).pc = p ∧ (s.flag = none ↔ read64 m.mem (C.w 14) = 0)

theorem nx {n i : Nat} {s : Stw.S} {p' : Stw.Pc} (hi : i < n) (e : (s.th i).pc = p) (v : Mv b p p') (f : p = .pWait b → s.flag = none) : ∃ s', Stw.next Stw.old n s i .go = some s' ∧ (s'.th i).pc = p' ∧ s'.flag = s.flag := by
  have hn : ¬ n ≤ i := by omega
  cases v
  · simp [Stw.next, e, hn, Stw.S.put, Stw.upd]
  · simp [Stw.next, e, hn, Stw.S.put, Stw.upd]
  · simp [Stw.next, e, hn, Stw.S.put, Stw.upd, f rfl]
  · simp [Stw.next, e, hn, Stw.S.put, Stw.upd, Stw.old]
theorem nx_out {n i : Nat} {s : Stw.S} (hi : i < n) (e : (s.th i).pc = .pOut b) : ∃ s', Stw.next Stw.old n s i .go = some s' ∧ (s'.th i).pc = (if b then .cas else .rCnt false) ∧ s'.flag = s.flag := by
  have hn : ¬ n ≤ i := by omega
  cases b <;> simp [Stw.next, e, hn, Stw.S.put, Stw.upd]

/-- **The code's step is the model's**, of the version a3a12c59: `next old … .go`, which is there to be taken; or the model stays as it is.  When `park` returns, the model goes on to where its caller does. -/
theorem next_ok (ok : C.Ok) (sv : C.Svc) (hκ : ∀ j M, (κ j).put M = M) {n i : Nat} {s : Stw.S} (hi : i < n) (h : C.At b p m) (k : C.Lk i p s m) (o : Own κ C.code C.base (m, l) y) :
    (C.At b p y.1 ∧ C.Lk i p s y.1) ∨ ∃ s', Stw.next Stw.old n s i .go = some s' ∧
      ((∃ p', Mv b p p' ∧ C.At b p' y.1 ∧ C.Lk i p' s' y.1) ∨ (p = .pOut b ∧ C.Out y.1 ∧ C.Lk i (if b then .cas else .rCnt false) s' y.1)) := by
  have d := did_own ok sv hκ h o
  obtain ⟨c, hc, T, -⟩ := id h
  have fl : read64 y.1.mem (C.w 14) = read64 m.mem (C.w 14) := by
    have q : ∀ c ∈ cuts, ((may (pl b c)).all fun j => decide (j < 19) && 14 != j) = true := by cases b <;> decide
    exact d.kept.rd ok (by decide) (hc ▸ q c T.cut)
  have k2 : s.flag = none ↔ read64 y.1.mem (C.w 14) = 0 := by rw [fl]; exact k.2
  rcases d.to with a | ⟨p', mv, a, f, -⟩ | ⟨rfl, a⟩
  · exact .inl ⟨a, k.1, k2⟩
  · obtain ⟨s', h1, h2, h3⟩ := nx (n := n) hi k.1 mv fun e => k.2.mpr (f e)
    exact .inr ⟨s', h1, .inl ⟨p', mv, a, h2, by rw [h3]; exact k2⟩⟩
  · obtain ⟨s', h1, h2, h3⟩ := nx_out (n := n) hi k.1
    exact .inr ⟨s', h1, .inr ⟨rfl, a, h2, by rw [h3]; exact k2⟩⟩

/-! ## Where the code lies, and an example -/

/-- The 120 words at `C.P` are all that `lies` and `Svc` ask. -/
theorem lies_of (top : C.P + 480 < 2 ^ 64) (h : ∀ j, j < 120 → fetch C.code C.base (C.P + 4 * j) = parkW[j]?) : Lies C.code C.base C.P parkT ∧ C.Svc := by
  refine ⟨⟨top, fun j i hi hn => ?_⟩, fun j hj => ?_⟩
  · have hl : j < 120 := (List.getElem?_eq_some_iff.mp hi).1
    rw [h j hl]
    rw [← park_dec, decH, List.getElem?_map] at hi
    cases w : parkW[j]? with
    | none => rw [w] at hi; cases hi
    | some w' =>
      rw [w] at hi
      have hi : (decode w'.toNat).getD (.brr 0) = i := Option.some.inj hi
      show decode w'.toNat = some i
      cases d : decode w'.toNat with
      | none => rw [d] at hi; exact absurd hi.symm hn
      | some _ => rw [d] at hi; exact congrArg some hi
  · have q : ∀ j ∈ [54, 85], j < 120 ∧ parkW[j]? = some wSvc := by decide
    rw [h j (q j hj).1]; exact (q j hj).2
end

/-- A call: the words of `park` alone, at 0x100000. -/
def exC : Pk := ⟨parkW, 0x100000, 0x100000, (0, fun _ => ⟨0, 0⟩), 0x50000000, 0x40000000, 0x30000000, 0, fun i => if i = 31 then 0x70000000 else if i = 14 then 0x60000000 else UInt64.ofNat i⟩
def exM : Nat → UInt8 := write64 (write64 (write64 (write64 (write64 (write64 (fun _ => 0) (exC.w 4) exC.da) (exC.w 10) 1) (exC.w 11) exC.cb) (exC.w 12) exC.cpu) (exC.w 13) exC.rb) (exC.w 2) 3
def exA : A64proof.A := { pc := 0x100000, reg := exC.R0, sp := 0x70000000, n := false, z := false, c := false, v := false, mem := exM, tp := 0, q := fun _ => ⟨0, 0⟩ }
theorem ex_lies : Lies exC.code exC.base exC.P parkT ∧ exC.Svc := lies_of (by decide) (by decide +kernel)
theorem ex_ok : exC.Ok where
  lies := ex_lies.1
  ln := by decide +kernel
  ap := by unfold Ap; decide +kernel
  rb0 := by decide
/-- **What is asked of a call can be had.** -/
theorem ex_start : exC.Start exA where
  at_ := ⟨rfl, by decide +kernel, rfl, rfl⟩
  tab := by decide +kernel
  gate := by decide +kernel
  tls := by decide +kernel
  num := by decide +kernel
  blk := by decide +kernel
/-- So the example is where the model's thread is. -/
example : exC.At false (.pPub false) exA := start ex_ok ex_start (by decide +kernel) false
end Pk
end Gcr
end A64proof
