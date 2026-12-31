import A64proof.Safs
import A64proof.Proofs.TakeAll

/-!
# Safe regions, and the flag given back: from one shared word to the next

As `Proofs/Take.lean`, for the four pieces of `Safs.lean`.  `Sf.F g c`: how the machine is at cut point `c`.  `g` has what the thread has of region 0: the count that it noted, its frontier (x24) and its limit (x25).
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- Which piece (0 the way in, 1 the way out, 2 the flag, 3 from the collector's entry); where the code is, less the number of its first word (times 4); TPIDR_EL0 and the vector registers, the thread table's page, the block of the thread's region, the CPU's block, SP; the thread's number; the registers that stay. -/
structure Sf where
  u : Nat
  code : List UInt32
  base : Nat
  P : Nat
  z : Fx
  da : UInt64
  rb : UInt64
  cb : UInt64
  sp : UInt64
  me : Nat
  K0 : Nat → UInt64
/-- The count of region 0's collections that the thread has noted; x24; x25. -/
structure Gh where
  n : UInt64
  a : UInt64
  b : UInt64

def tabs : Nat → List I | 0 => sfiH | 1 => sfoT | 2 => givT | _ => cmT
def knd (c : Nat) : Nat := if c < 100 then 0 else if c < 310 then 1 else if c < 500 then 2 else 3

namespace Sf
def cpu (C : Sf) : UInt64 := UInt64.ofNat (2 * C.me)
def tb (C : Sf) : UInt64 := C.da + 0x13000
/-- The thread's record. -/
def rc (C : Sf) : UInt64 := C.da + 0x13100 + UInt64.ofNat (128 * C.me)
/-- The words.  0 to 7 the thread's stack below SP: the time of the wait, and x8, x9, x2, x3, x0, x1 pushed (on the way in x3, x8, x1, x2).
8 to 13, which no one writes: where the table is, the CPU's block, its number, its region, whether there are regions, whether there are threads.  14 the count it has noted, 15 the SP it publishes, 16 the word at SP (for the collector, the table).
17 the frontier in its region's block, 18 region 0's count and 19 region 0's limit.  20 the flag; 21 whether the collector sleeps; 22 how many wait; 23, 24 how often they have slept and in vain.  25 its state. -/
def w (C : Sf) : Nat → UInt64
  | 0 => C.sp + 18446744073709551552 | 1 => C.sp + 18446744073709551560 | 2 => C.sp + 18446744073709551568 | 3 => C.sp + 18446744073709551576
  | 4 => C.sp + 18446744073709551584 | 5 => C.sp + 18446744073709551592 | 6 => C.sp + 18446744073709551600 | 7 => C.sp + 18446744073709551608
  | 8 => 0x10000DA8 | 9 => 0x1000FFE8 + C.z.1 | 10 => C.cb + 16 | 11 => 0x10000F08 + C.cpu <<< (2 : Nat).toUInt64 | 12 => 0x10000FF8 | 13 => C.da + 0x13050
  | 14 => 0x10005010 + C.z.1 | 15 => C.rc + 112 | 16 => C.sp | 17 => C.rb + 48 | 18 => 0x10000060 | 19 => 0x10000078
  | 20 => 0x10000FC8 | 21 => C.da + 0x130C0 | 22 => C.da + 0x130C8 | 23 => C.da + 0x130E0 | 24 => C.da + 0x130E8 | _ => C.rc + 104

structure Ok (C : Sf) : Prop where
  lies : Lies C.code C.base C.P (tabs C.u)
  svc : ∀ j ∈ [81, 155, 186, 343], knd j = C.u → fetch C.code C.base (C.P + 4 * j) = some wSvc
  me : C.me < 16
  ln : ∀ i, i < 26 → (C.w i).toNat + 8 ≤ 2 ^ 64
  ap : ∀ i, i < 26 → ∀ j, j < 26 → i ≠ j → Ap (C.w i) (C.w j)
  rb0 : C.rb ≠ 0
  da0 : C.da ≠ 0
theorem Ok.lw {C : Sf} (ok : C.Ok) : Lw C.w 26 26 := ⟨by decide, ok.ln, fun i hi j hj hn => ok.ap i hi j hj hn⟩

/-- What no one writes: there are threads, and regions. -/
structure Fix (C : Sf) (M : Nat → UInt8) : Prop where
  tab : read64 M (C.w 8) = C.da
  tls : read64 M (C.w 9) = C.cb
  num : read64 M (C.w 10) = C.cpu
  blk : read64 M (C.w 11) = C.rb
  gate : readZ M (C.w 12) 4 ≠ 0
  arm : read64 M (C.w 13) ≠ 0

/-- How many of the words others leave alone at a cut point; and the state. -/
def ph (c : Nat) : Nat := if c = 56 then 18 else if c < 310 then 16 else if c = 327 then 20 else if c < 500 then 17 else 16
def D (C : Sf) (n : Nat) (y : Nat) : Prop := ¬ ∃ i, i < n ∧ Bw (C.w i) y
/-- The words written on the way to `c`. -/
def ws : Nat → List Nat | 53 => [14, 15] | 62 => [4, 5, 6, 7] | 136 | 334 => [2, 3, 4, 5, 6, 7] | 186 => [0, 1] | 254 | 296 | 500 | 711 => [14] | 327 => [14, 19] | _ => []
def K (C : Sf) (c : Nat) (y : Nat) : Prop := ∀ i ∈ ws c, ¬ Bw (C.w i) y

/-- The registers that stay. -/
def krL : List Nat := [4, 5, 6, 7, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30]
/-- From the collector's entry, where all are in the frame, fewer do. -/
def krs (u : Nat) : List Nat := if u = 3 then [5, 6, 7, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29] else krL
def Kr (C : Sf) (R : Nat → UInt64) : Prop := ∀ i ∈ krs C.u, R i = C.K0 i
/-- And those that are pushed and popped: x1, x2, x3, x8; x0 and x9 too when the flag is given back. -/
def Rk (C : Sf) (R : Nat → UInt64) : Prop := R 1 = C.K0 1 ∧ R 2 = C.K0 2 ∧ R 3 = C.K0 3 ∧ R 8 = C.K0 8
def Ro (C : Sf) (R : Nat → UInt64) : Prop := R 0 = C.K0 0 ∧ R 9 = C.K0 9
def Pi (C : Sf) (r : Nat → UInt64) : Prop := r 6 = C.K0 1 ∧ r 7 = C.K0 2 ∧ r 4 = C.K0 3 ∧ r 5 = C.K0 8
def Po (C : Sf) (r : Nat → UInt64) : Prop := r 7 = C.K0 1 ∧ r 4 = C.K0 2 ∧ r 5 = C.K0 3 ∧ r 2 = C.K0 8
def Pr (C : Sf) (r : Nat → UInt64) : Prop := r 6 = C.K0 0 ∧ r 3 = C.K0 9
/-- `futex(a, op, n, t)`. -/
def Fx' (R : Nat → UInt64) (a op n t : UInt64) : Prop := R 0 = a ∧ R 1 = op ∧ R 2 = n ∧ R 3 = t ∧ R 8 = 98

def Fc (C : Sf) (g : Gh) : Nat → (Nat → UInt64) → (Nat → UInt64) → Prop
  -- the way in
  | 21, R, _ => R 31 = C.sp ∧ R 14 = C.rc ∧ C.Rk R ∧ R 10 = 0x10000040
  | 53, R, r => r 14 = g.n ∧ r 15 = C.sp ∧ R 31 = C.sp ∧ R 14 = C.rc ∧ C.Rk R ∧ R 15 = C.rb ∧ R 16 = g.a <<< (1 : Nat).toUInt64
  | 56, R, r => r 14 = g.n ∧ r 15 = C.sp ∧ r 17 = g.a <<< (1 : Nat).toUInt64 ∧ R 31 = C.sp ∧ R 14 = C.rc ∧ C.Rk R ∧ R 16 = 2
  | 62, R, r => r 14 = g.n ∧ C.Pi r ∧ R 31 = C.w 4 ∧ R 11 = C.w 20
  | 70, R, r | 71, R, r => r 14 = g.n ∧ C.Pi r ∧ R 31 = C.w 4 ∧ R 11 = C.w 21
  | 81, R, r => r 14 = g.n ∧ C.Pi r ∧ R 31 = C.w 4 ∧ Fx' R (C.w 21) 129 1 0
  | 85, R, r | 302, R, r => r 14 = g.n ∧ R 31 = C.sp ∧ C.Rk R ∧ R 0 = C.K0 26
  -- the way out
  | 122, R, r => r 14 = g.n ∧ R 31 = C.sp ∧ R 14 = C.rc ∧ C.Rk R ∧ R 11 = C.w 20 ∧ R 10 = 3
  | 124, R, r => r 14 = g.n ∧ R 31 = C.sp ∧ R 14 = C.rc ∧ C.Rk R ∧ R 11 = C.w 20
  | 129, R, r => r 14 = g.n ∧ R 31 = C.sp ∧ R 14 = C.rc ∧ C.Rk R ∧ R 10 = 2
  | 136, R, r => r 14 = g.n ∧ C.Po r ∧ R 14 = C.rc ∧ R 31 = C.w 2 ∧ R 11 = C.w 20
  | 144, R, r | 145, R, r => r 14 = g.n ∧ C.Po r ∧ R 14 = C.rc ∧ R 31 = C.w 2 ∧ R 11 = C.w 21
  | 155, R, r => r 14 = g.n ∧ C.Po r ∧ R 14 = C.rc ∧ R 31 = C.w 2 ∧ Fx' R (C.w 21) 129 1 0
  | 161, R, r | 163, R, r => r 14 = g.n ∧ C.Po r ∧ R 14 = C.rc ∧ R 31 = C.w 2 ∧ R 0 = C.w 22 ∧ R 15 = C.tb
  | 169, R, r | 191, R, r => r 14 = g.n ∧ C.Po r ∧ R 14 = C.rc ∧ R 31 = C.w 2 ∧ R 11 = C.w 20 ∧ R 15 = C.tb
  | 173, R, r | 175, R, r => r 14 = g.n ∧ C.Po r ∧ R 14 = C.rc ∧ R 31 = C.w 2 ∧ R 0 = C.w 23 ∧ R 11 = C.w 20 ∧ R 15 = C.tb ∧ R 12 ≠ 0
  | 186, R, r => r 14 = g.n ∧ C.Po r ∧ r 0 = 0 ∧ r 1 = 20000000 ∧ R 14 = C.rc ∧ R 31 = C.w 0 ∧ R 11 = C.w 20 ∧ R 15 = C.tb ∧ R 2 ≠ 0 ∧ Fx' R (C.w 20) 128 (R 2) (C.w 0)
  | 199, R, r | 201, R, r => r 14 = g.n ∧ C.Po r ∧ R 14 = C.rc ∧ R 31 = C.w 2 ∧ R 0 = C.w 24 ∧ R 15 = C.tb
  | 210, R, r | 212, R, r => r 14 = g.n ∧ C.Po r ∧ R 14 = C.rc ∧ R 31 = C.w 2 ∧ R 0 = C.w 22
  | 243, R, r | 285, R, r => r 14 = g.n ∧ R 31 = C.sp ∧ R 14 = C.rc ∧ C.Rk R ∧ R 15 = C.rb ∧ R 10 = 0x10000040
  | 245, R, r | 254, R, r | 256, R, r | 287, R, r | 296, R, r | 298, R, r => r 14 = g.n ∧ R 31 = C.sp ∧ R 14 = C.rc ∧ C.Rk R ∧ R 15 = 0x10000040 ∧ C.rb = 0x10000040
  -- the flag
  | 313, R, r => r 16 = C.tb ∧ C.rb = 0x10000040 ∧ R 31 = C.sp ∧ C.Rk R ∧ C.Ro R ∧ R 11 = 0x10000040 ∧ R 12 = g.a <<< (1 : Nat).toUInt64
  | 327, R, r => (r 14 = g.n ∧ r 18 = g.n) ∧ r 16 = C.tb ∧ (r 17 = g.a <<< (1 : Nat).toUInt64 ∧ r 19 = g.b <<< (1 : Nat).toUInt64) ∧ R 31 = C.sp ∧ C.Rk R ∧ C.Ro R ∧ R 11 = C.w 20
  | 334, R, r => r 14 = g.n ∧ C.Po r ∧ C.Pr r ∧ R 31 = C.w 2 ∧ R 12 = C.w 22 ∧ R 11 = C.w 20
  | 343, R, r => r 14 = g.n ∧ C.Po r ∧ C.Pr r ∧ R 31 = C.w 2 ∧ Fx' R (C.w 20) 129 0x7FFFFFFF 0
  | 347, R, r => r 14 = g.n ∧ R 31 = C.sp ∧ C.Rk R ∧ C.Ro R
  -- from the collector's entry; x13 is x24 as it was
  | 660, R, _ => R 31 = C.sp ∧ R 14 = C.rc ∧ R 11 = C.w 20 ∧ R 13 = C.cpu + 2 ∧ g.a = C.K0 13
  | 668, R, _ => R 31 = C.sp ∧ R 14 = C.rc ∧ R 13 = C.K0 13 ∧ R 15 = 0x10000040
  | 500, R, r => r 14 = g.n ∧ R 31 = C.sp ∧ R 14 = C.rc ∧ R 13 = C.K0 13 ∧ R 30 = UInt64.ofNat (C.P + 4 * 675)
  | 700, R, r => r 14 = g.n ∧ R 31 = C.sp ∧ R 13 = C.K0 13 ∧ R 15 = C.rb ∧ R 10 = 0x10000040
  | 702, R, r | 711, R, r | 713, R, r => r 14 = g.n ∧ R 31 = C.sp ∧ R 13 = C.K0 13 ∧ R 15 = 0x10000040 ∧ C.rb = 0x10000040
  | 716, R, _ => R 31 = C.sp
  | 744, R, r => r 14 = g.n ∧ R 31 = C.sp ∧ R 13 = C.K0 13
  | _, _, _ => False
/-- **The machine at cut point `c`.** -/
def F (C : Sf) (g : Gh) (c : Nat) (m : A64proof.A) : Prop := ∃ R, Pt C.P C.z c m.mem R m ∧ knd c = C.u ∧ C.Kr R ∧ (R 24 = g.a ∧ R 25 = g.b) ∧ C.Fc g c R (fun i => read64 m.mem (C.w i))
abbrev To (C : Sf) (g : Gh) (c : Nat) : A64proof.A → Prop := Way (C.D (ph c)) (C.K c) C.code C.base (C.F g c)

/-! ## A piece, checked -/

/-- Each place is one of the first `n` words, or one of the words `is`. -/
def okT (nm : Nms) (n : Nat) (L : List (Ex × Nat)) : Bool := L.all fun p => decide (p.2 ≤ 8) && match nm.ix p.1 with | some i => decide (i < n) | none => false
def okW (nm : Nms) (is : List Nat) (L : List (Ex × Nat)) : Bool := L.all fun p => decide (p.2 ≤ 8) && match nm.ix p.1 with | some i => is.contains i | none => false
def ks (u : Nat) (s : Cs) : Bool := (krs u).all fun i => s.gs i == .x i
/-- `nm` names the places, `l` are the stores in it, the last one first; `qs` are the questions left. -/
def chk (c c' : Nat) (s' : Cs) (cs : List Cn) (L W : List (Ex × Nat)) (nm : Nms) (l : List (Nat × Ex × Ex)) (qs : List Cn) : Bool :=
  (knd c' == knd c && ks (knd c) s' && s'.m == nest l) && (cs.all (fun x => Cn.easyW 26 nm x || qs.contains x) && okT nm (ph c') L && okW nm (ws c') W) && l.all fun q => decide (q.1 < 26) && nm.ix q.2.1 == some q.1

section
variable {C : Sf} {g g' : Gh} {c c' j : Nat} {R R' : Nat → UInt64} {r r' : Nat → UInt64} {M : Nat → UInt8} {m m1 : A64proof.A}

theorem ph_le (c : Nat) : ph c ≤ 20 := by unfold ph; repeat' split
                                          all_goals decide
theorem Fc.same (h : C.Fc g c R r) (e : ∀ i, i < ph c → r' i = r i) : C.Fc g c R r' := by
  unfold Fc at h ⊢
  split at h
  all_goals try simp only [ph] at e
  all_goals first
    | exact h.elim
    | exact h
    | (simp only [Pi, Po, Pr, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide), e 14 (by decide), e 15 (by decide)] at h ⊢; exact h)
    | (simp only [Pi, Po, Pr, e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide), e 14 (by decide), e 15 (by decide), e 16 (by decide)] at h ⊢; exact h)
    | (simp only [e 14 (by decide), e 15 (by decide), e 17 (by decide)] at h ⊢; exact h)
    | (simp only [e 14 (by decide), e 16 (by decide), e 17 (by decide), e 18 (by decide), e 19 (by decide)] at h ⊢; exact h)
theorem Ok.nD (ok : C.Ok) {n i : Nat} (hn : n ≤ 26) (h : i < n) : ∀ j : Nat, j < 8 → ¬ C.D n (C.w i + j.toUInt64).toNat := fun _ hj d => d ⟨i, h, Bw.of (ok.ln i (by omega)) hj⟩
theorem F.lay (ok : C.Ok) (h : C.F g c m) (f : Nat → UInt8) : C.F g c (m.lay (C.D (ph c)) f) := by
  obtain ⟨R, a, u, b, x, d⟩ := h
  exact ⟨R, ⟨a.pc, a.reg, rfl, a.fx⟩, u, b, x, d.same fun i h1 => read64_lay (ok.nD (Nat.le_trans (ph_le c) (by decide)) h1)⟩
theorem stops : ∀ u j i, (tabs u)[j]? = some i → isEx i = true → sfCuts.contains j = true := by
  have h : ∀ T ∈ [sfiH, sfoT, givT, cmT], ∀ j, j < T.length → (T[j]?.elim true fun i => !isEx i || sfCuts.contains j) = true := by decide +kernel
  intro u j i hi hx
  have ht : tabs u ∈ [sfiH, sfoT, givT, cmT] := by unfold tabs; split <;> simp
  have := h _ ht j (List.getElem?_eq_some_iff.mp hi).1
  rw [hi] at this; simpa [hx] using this
theorem krs_sub (u : Nat) : ∀ i ∈ krs u, i ∈ krL := by unfold krs; split <;> decide
theorem Kr.r26 (k : C.Kr R) : R 26 = C.K0 26 := k 26 (by unfold krs; split <;> decide)
theorem ks_ok {s' : Cs} (h : ks C.u s' = true) (k : C.Kr R) : C.Kr fun i => (s'.gs i).w (Vl.at C.P C.z M R) := fun i hi => by
  have e : s'.gs i = .x i := beq_iff_eq.mp (List.all_eq_true.mp h i hi)
  have l : ∀ i ∈ krL, i < 32 := by decide
  show (s'.gs i).w _ = _
  rw [e]; show (if i < 32 then R i else _) = _
  rw [ite_eq_left (l i (krs_sub _ i hi))]; exact k i hi

/-- `nm` names words. -/
def Nmd (C : Sf) (ρ : Vl) (nm : Nms) : Prop := ∀ p ∈ nm, p.2 < 26 ∧ p.1.w ρ = C.w p.2
theorem Nmd.app {ρ : Vl} {a b : Nms} (h : C.Nmd ρ a) (h' : C.Nmd ρ b) : C.Nmd ρ (a ++ b) := List.forall_mem_append.mpr ⟨h, h'⟩
theorem Nmd.one {ρ : Vl} {e : Ex} {i : Nat} {b : Nms} (h : e.w ρ = C.w i) (h' : C.Nmd ρ b) (hi : i < 26 := by decide) : C.Nmd ρ ((e, i) :: b) := al1 ⟨hi, h⟩ h'
theorem Nmd.nil {ρ : Vl} : C.Nmd ρ [] := nofun
theorem okT_ok (ok : C.Ok) {ρ : Vl} {nm : Nms} (hn : C.Nmd ρ nm) {n : Nat} (h26 : n ≤ 26) {L : List (Ex × Nat)} (h : okT nm n L = true) : OffE (C.D n) ρ L := fun p hp i hi => by
  have q := List.all_eq_true.mp h p hp
  obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.mp q
  have q1 := of_decide_eq_true q1
  cases e : nm.ix p.1 with
  | none => rw [e] at q2; cases q2
  | some j => rw [e] at q2; rw [(hn _ (Nms.ix_ok e)).2]; exact ok.nD h26 (of_decide_eq_true q2) i (by omega)
theorem okW_ok (ok : C.Ok) {ρ : Vl} {nm : Nms} (hn : C.Nmd ρ nm) {L : List (Ex × Nat)} (h : okW nm (ws c) L = true) : OffE (C.K c) ρ L := fun p hp i hi d => by
  have q := List.all_eq_true.mp h p hp
  obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.mp q
  have q1 := of_decide_eq_true q1
  cases e : nm.ix p.1 with
  | none => rw [e] at q2; cases q2
  | some j =>
    rw [e] at q2; have a := hn _ (Nms.ix_ok e)
    rw [a.2] at d; exact d j (List.contains_iff_mem.mp q2) (Bw.of (ok.ln j a.1) (by omega))

variable {or : List Bool} {s' : Cs} {cs : List Cn} {L W : List (Ex × Nat)} {i : I} {T : List I}
theorem arr (ok : C.Ok) (hu : knd c = C.u) (k : C.Kr R) {nm : Nms} {l : List (Nat × Ex × Ex)} {qs : List Cn} (hb : chk c c' s' cs L W nm l qs = true) (hn : C.Nmd (Vl.at C.P C.z M R) nm)
    (hX : (s'.gs 24).w (Vl.at C.P C.z M R) = g'.a ∧ (s'.gs 25).w (Vl.at C.P C.z M R) = g'.b) (hF : C.Fc g' c' (fun i => (s'.gs i).w (Vl.at C.P C.z M R)) (sets (Vl.at C.P C.z M R) (fun i => read64 M (C.w i)) l))
    (H : Pt C.P C.z c' (s'.m.mm (Vl.at C.P C.z M R)) (fun i => (s'.gs i).w (Vl.at C.P C.z M R)) m1) : C.F g' c' m1 := by
  simp only [chk, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h4⟩ := hb
  have E := (Ew.start (a := C.w) (w := 26) (n := 26) M).nest ok.lw (ρ := Vl.at C.P C.z M R) rfl l fun q hq => by
    have := List.all_eq_true.mp h4 q hq
    obtain ⟨a1, a2⟩ := Bool.and_eq_true_iff.mp this
    exact ⟨of_decide_eq_true a1, (hn _ (Nms.ix_ok (eq_of_beq a2))).2⟩
  refine ⟨_, H.me, (eq_of_beq h1).trans hu, ks_ok (hu ▸ h2) k, hX, hF.same fun i hi => ?_⟩
  rw [H.mem, eq_of_beq h3]; exact E.v i (by have := ph_le c'; omega)
theorem chk_of {nm : Nms} {l : List (Nat × Ex × Ex)} {qs : List Cn} (hb : chk c c' s' cs L W nm l qs = true) : cs.all (fun x => Cn.easyW 26 nm x || qs.contains x) = true ∧ okT nm (ph c') L = true ∧ okW nm (ws c') W = true := by
  simp only [chk, Bool.and_eq_true] at hb
  exact ⟨hb.1.2.1.1, hb.1.2.1.2, hb.1.2.2⟩

/-- **From a cut point**: one step, then the way to the next. -/
theorem Ok.cut (ok : C.Ok) (hg : sfG T c or = (c', s', cs)) (hl : sfT T c or = L) (hw : sfW T c or = W) (hi : T[c]? = some i) (h1 : (Cs.step T c Cs.init or).isSome = true) (H : Pt C.P C.z c M R m) (hu : knd c = C.u) (k : C.Kr R)
    (nm : Nms) (l : List (Nat × Ex × Ex)) (qs : List Cn) (hb : chk c c' s' cs (L.drop (Cs.init.touch i).length) (W.drop (Cs.init.touchW i).length) nm l qs = true) (hn : C.Nmd (Vl.at C.P C.z M R) nm) (hq : ∀ x ∈ qs, x.holds (Vl.at C.P C.z M R))
    (hX : (s'.gs 24).w (Vl.at C.P C.z M R) = g'.a ∧ (s'.gs 25).w (Vl.at C.P C.z M R) = g'.b) (hF : C.Fc g' c' (fun i => (s'.gs i).w (Vl.at C.P C.z M R)) (sets (Vl.at C.P C.z M R) (fun i => read64 M (C.w i)) l)) (hT : tabs (knd c) = T := by rfl) :
    insAt C.code C.base m = some i ∧ C.To g' c' (exec i m) := by
  subst hT; subst hw
  obtain ⟨q1, q2, q3⟩ := chk_of hb
  obtain ⟨a, q, m', h2, h3⟩ := seg1 (D := C.D (ph c')) (K := C.K c') hg hl (by rw [hu]; exact ok.lies) (stops _) hi h1 rfl rfl H (csw_ok ok.lw nm qs q1 hn hq) (okT_ok ok hn (Nat.le_trans (ph_le c') (by decide)) q2) (okW_ok ok hn q3)
  exact ⟨a, q, m', h2, fun f => F.lay ok (arr ok hu k hb hn hX hF h3) f⟩
/-- **From elsewhere**: all of it is the way. -/
theorem Ok.way (ok : C.Ok) (hg : sfG T c or = (c', s', cs)) (hl : sfT T c or = L) (hw : sfW T c or = W) (hx : (T[c]?.elim true fun i => !isEx i) = true) (H : Pt C.P C.z c M R m) (hu : knd c = C.u) (k : C.Kr R)
    (nm : Nms) (l : List (Nat × Ex × Ex)) (qs : List Cn) (hb : chk c c' s' cs L W nm l qs = true) (hn : C.Nmd (Vl.at C.P C.z M R) nm) (hq : ∀ x ∈ qs, x.holds (Vl.at C.P C.z M R))
    (hX : (s'.gs 24).w (Vl.at C.P C.z M R) = g'.a ∧ (s'.gs 25).w (Vl.at C.P C.z M R) = g'.b) (hF : C.Fc g' c' (fun i => (s'.gs i).w (Vl.at C.P C.z M R)) (sets (Vl.at C.P C.z M R) (fun i => read64 M (C.w i)) l)) (hT : tabs (knd c) = T := by rfl) : C.To g' c' m := by
  subst hT; subst hw
  obtain ⟨q1, q2, q3⟩ := chk_of hb
  obtain ⟨q, m', h2, h3⟩ := segN (D := C.D (ph c')) (K := C.K c') hg hl (by rw [hu]; exact ok.lies) (stops _) (fun i q => by rw [q] at hx; simpa using hx) H (csw_ok ok.lw nm qs q1 hn hq) (okT_ok ok hn (Nat.le_trans (ph_le c') (by decide)) q2) (okW_ok ok hn q3)
  exact ⟨q, m', h2, fun f => F.lay ok (arr ok hu k hb hn hX hF h3) f⟩

/-! ## Names -/

theorem ld {a : Ex} {v : UInt64} (e : a.w (Vl.at C.P C.z M R) = C.w j) (h : read64 M (C.w j) = v) : (Ex.ld (.mem 0) a 8).w (Vl.at C.P C.z M R) = v := by rw [Ex.w_ld, readZ_8, e]; exact h
theorem q0 {e : Ex} {ρ : Vl} {u : UInt64} (t : Bool) (h : e.w ρ = u) (d : decide (u = 0) = t) : ∀ x ∈ [Cn.q (.eq e (.k 0)) t], x.holds ρ := Pk.q0 t h d
abbrev eC : Ex := .add (.ld (.mem 0) (.add (.k 0x1000FFE8) (.x 41)) 8) (.k 16)
abbrev eB : Ex := .add (.k 0x10000F08) (.shl (.ld (.mem 0) eC 8) 2)
abbrev eS : Ex := .add (.k 0x10005010) (.x 41)
/-- What no one writes, and the count noted. -/
abbrev nA : Nms := [(.k 0x10000DA8, 8), (.add (.k 0x1000FFE8) (.x 41), 9), (eC, 10), (eB, 11), (.k 0x10000FF8, 12), (.add (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0x13050), 13), (eS, 14)]
/-- Below SP; SP being 32 less, or 48. -/
abbrev nS : Nms := [(.x 31, 16), (.add (.x 31) (.k 18446744073709551608), 7), (.add (.x 31) (.k 18446744073709551600), 6), (.add (.x 31) (.k 18446744073709551592), 5), (.add (.x 31) (.k 18446744073709551584), 4), (.add (.x 31) (.k 18446744073709551576), 3), (.add (.x 31) (.k 18446744073709551568), 2)]
abbrev nI : Nms := [(.x 31, 4), (.add (.x 31) (.k 8), 5), (.add (.x 31) (.k 16), 6), (.add (.x 31) (.k 24), 7)]
abbrev nO : Nms := [(.x 31, 2), (.add (.x 31) (.k 8), 3), (.add (.x 31) (.k 16), 4), (.add (.x 31) (.k 24), 5), (.add (.x 31) (.k 32), 6), (.add (.x 31) (.k 40), 7), (.add (.x 31) (.k 18446744073709551600), 0), (.add (.x 31) (.k 18446744073709551608), 1)]
theorem Fix.vC (f : C.Fix M) : (Ex.ld (.mem 0) eC 8).w (Vl.at C.P C.z M R) = C.cpu := ld (j := 10) (congrArg (· + (16 : UInt64)) (ld (j := 9) rfl f.tls)) f.num
theorem Fix.vB (f : C.Fix M) : (Ex.ld (.mem 0) eB 8).w (Vl.at C.P C.z M R) = C.rb := ld (j := 11) (congrArg (fun v : UInt64 => 0x10000F08 + v <<< (2 : Nat).toUInt64) f.vC) f.blk
theorem Fix.vT (f : C.Fix M) : (Ex.ld (.mem 0) (.k 0x10000DA8) 8).w (Vl.at C.P C.z M R) = C.da := ld (j := 8) rfl f.tab
set_option maxRecDepth 4000 in
theorem Fix.nA (f : C.Fix M) : C.Nmd (Vl.at C.P C.z M R) nA :=
  .one rfl (.one rfl (.one (congrArg (· + (16 : UInt64)) (ld (j := 9) rfl f.tls)) (.one (congrArg (fun v : UInt64 => 0x10000F08 + v <<< (2 : Nat).toUInt64) f.vC) (.one rfl (.one (congrArg (· + (0x13050 : UInt64)) f.vT) (.one rfl .nil))))))
theorem nS_ok (h : R 31 = C.sp) : C.Nmd (Vl.at C.P C.z M R) nS :=
  have n : ∀ a : UInt64, R 31 + a = C.sp + a := fun a => congrArg (· + a) h
  .one h (.one (n _) (.one (n _) (.one (n _) (.one (n _) (.one (n _) (.one (n _) .nil))))))
theorem nI_ok (h : R 31 = C.w 4) : C.Nmd (Vl.at C.P C.z M R) nI :=
  have n : ∀ a : UInt64, R 31 + a = C.sp + (18446744073709551584 + a) := fun a => (congrArg (· + a) h).trans (UInt64.add_assoc _ _ _)
  .one h (.one (n _) (.one (n _) (.one (n _) .nil)))
theorem nO_ok (h : R 31 = C.w 2) : C.Nmd (Vl.at C.P C.z M R) nO :=
  have n : ∀ a b : UInt64, 18446744073709551568 + a = b → R 31 + a = C.sp + b := fun a b e => ((congrArg (· + a) h).trans (UInt64.add_assoc _ _ _)).trans (congrArg (C.sp + ·) e)
  .one h (.one (n 8 _ (by decide)) (.one (n 16 _ (by decide)) (.one (n 24 _ (by decide)) (.one (n 32 _ (by decide)) (.one (n 40 _ (by decide)) (.one (n 18446744073709551600 _ (by decide)) (.one (n 18446744073709551608 _ (by decide)) .nil)))))))
/-- There are regions, and the thread has one. -/
abbrev qB : List Cn := [.q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) false, .q (.eq (.ld (.mem 0) eB 8) (.k 0)) false]
theorem Fix.qB (ok : C.Ok) (f : C.Fix M) : ∀ x ∈ qB, x.holds (Vl.at C.P C.z M R) := al_mem (q_e (v := 0) false rfl rfl (dF f.gate)) (al_mem (q_e (v := 0) false f.vB rfl (dF ok.rb0)) nofun)
theorem tbk (k : UInt64) : C.tb + k = C.da + (0x13000 + k) := UInt64.add_assoc _ _ _
theorem s4 : C.w 4 + 32 = C.sp := (UInt64.add_assoc _ _ _).trans (UInt64.add_zero _)
theorem s2 : C.w 2 + 48 = C.sp := (UInt64.add_assoc _ _ _).trans (UInt64.add_zero _)
theorem s0 : C.w 0 + 16 = C.w 2 := UInt64.add_assoc _ _ _
theorem s02 : C.w 2 + 18446744073709551600 = C.w 0 := UInt64.add_assoc _ _ _
theorem recE (h : C.me < 16) : C.cpu <<< (6 : Nat).toUInt64 + (C.da + 0x13000) + 256 = C.rc := by
  have := (Tk.n64 C.me (by omega)).2.2.1
  show UInt64.ofNat (2 * C.me) <<< _ + _ + _ = _
  rw [this]
  show UInt64.ofNat (128 * C.me) + (C.da + 0x13000) + 256 = C.da + 0x13100 + UInt64.ofNat (128 * C.me)
  rw [UInt64.add_comm (UInt64.ofNat _), UInt64.add_assoc, UInt64.add_comm (UInt64.ofNat _), ← UInt64.add_assoc, UInt64.add_assoc C.da]; rfl

/-! ## The ways in -/

/-- x24 and x25 are `g`'s. -/
def Xk (R : Nat → UInt64) (g : Gh) : Prop := R 24 = g.a ∧ R 25 = g.b
theorem Fix.qA (ok : C.Ok) (f : C.Fix M) : ∀ x ∈ [Cn.q (.eq (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (.add (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0x13050)) 8) (.k 0)) false], x.holds (Vl.at C.P C.z M R) :=
  al_mem (q_e (v := 0) false f.vT rfl (dF ok.da0)) (al_mem (q_e (v := 0) false (ld (j := 13) (congrArg (· + (0x13050 : UInt64)) f.vT) rfl) rfl (dF f.arm)) nofun)
theorem Fix.v14 (ok : C.Ok) (f : C.Fix M) : (Ex.add (.add (.shl (.ld (.mem 0) eC 8) 6) (.add (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0x13000))) (.k 0x100)).w (Vl.at C.P C.z M R) = C.rc := by
  show (Ex.ld (.mem 0) eC 8).w _ <<< _ + ((Ex.ld (.mem 0) (.k 0x10000DA8) 8).w _ + _) + _ = _
  rw [f.vC, f.vT]; exact recE ok.me
theorem t0 (ok : C.Ok) (f : C.Fix m.mem) (H : Pt C.P C.z 0 m.mem R m) (hu : 0 = C.u) (k : C.Kr R) (x : Xk R g) (h31 : R 31 = C.sp) (rk : C.Rk R) : C.To g 21 m :=
  ok.way u0ff u0ffT u0ffW y0 H hu k nA [] _ (by decide +kernel) f.nA (f.qA ok) x ⟨h31, f.v14 ok, rk, rfl⟩
theorem t100 (ok : C.Ok) (f : C.Fix m.mem) (H : Pt C.P C.z 100 m.mem R m) (hu : 1 = C.u) (k : C.Kr R) (x : Xk R g) (h31 : R 31 = C.sp) (rk : C.Rk R) (hs : read64 m.mem (C.w 14) = g.n) : C.To g 122 m :=
  ok.way u100ff u100ffT u100ffW y100 H hu k nA [] _ (by decide +kernel) f.nA (f.qA ok) x ⟨hs, h31, f.v14 ok, rk, rfl, rfl⟩
theorem t310 (ok : C.Ok) (H : Pt C.P C.z 310 m.mem R m) (hu : 2 = C.u) (k : C.Kr R) (x : Xk R g) (h31 : R 31 = C.sp) (rk : C.Rk R) (ro : C.Ro R) (ht : read64 m.mem (C.w 16) = C.tb) (h0 : C.rb = 0x10000040) : C.To g 313 m :=
  ok.way u310 u310T u310W y310 H hu k [] [] [] (by decide +kernel) .nil nofun x ⟨ht, h0, h31, rk, ro, rfl, congrArg (· <<< (1 : Nat).toUInt64) x.1⟩

/-! ## The way in -/

theorem c21 (ok : C.Ok) (f : C.Fix m.mem) (h : C.F g 21 m) : insAt C.code C.base m = some (.ldr 10 10 32) ∧ C.To { g with n := read64 m.mem (C.w 18) } 53 (exec (.ldr 10 10 32) m) := by
  obtain ⟨R, H, hu, k, x, b31, b14, rk, b10⟩ := h
  have n18 : (Ex.add (.x 10) (.k 32)).w (Vl.at C.P C.z m.mem R) = C.w 18 := congrArg (· + (32 : UInt64)) b10
  have n15 : (Ex.add (.x 14) (.k 112)).w (Vl.at C.P C.z m.mem R) = C.w 15 := congrArg (· + (112 : UInt64)) b14
  exact ok.cut u21ft u21ftT u21ftW j21 s21ft' H hu k ((.add (.x 10) (.k 32), 18) :: (.add (.x 14) (.k 112), 15) :: nA) [(15, .add (.x 14) (.k 112), .x 31), (14, eS, .ld (.mem 0) (.add (.x 10) (.k 32)) 8)] qB (by decide +kernel)
    (.one n18 (.one n15 f.nA)) (f.qB ok) x ⟨ld (j := 18) n18 rfl, b31, b31, b14, rk, f.vB, congrArg (· <<< (1 : Nat).toUInt64) x.1⟩
/-- The frontier is published. -/
theorem c53 (ok : C.Ok) (h : C.F g 53 m) : insAt C.code C.base m = some (.str 16 15 48) ∧ m.rs 15 + UInt64.ofNat 48 = C.w 17 ∧ C.To g 56 (exec (.str 16 15 48) m) := by
  obtain ⟨R, H, hu, k, x, r14, r15, b31, b14, rk, b15, b16⟩ := h
  have n : (Ex.add (.x 15) (.k 48)).w (Vl.at C.P C.z m.mem R) = C.w 17 := congrArg (· + (48 : UInt64)) b15
  have q := ok.cut (g' := g) u53 u53T u53W j53 s53' H hu k [(.add (.x 15) (.k 48), 17)] [(17, .add (.x 15) (.k 48), .x 16)] [] (by decide +kernel) (.one n .nil) nofun x ⟨r14, r15, b16, b31, b14, rk, rfl⟩
  exact ⟨q.1, by rw [H.reg 15 (by decide)]; exact n, q.2⟩
/-- It says SAFE. -/
theorem c56 (ok : C.Ok) (h : C.F g 56 m) : insAt C.code C.base m = some (.str 16 14 104) ∧ (m.rs 14 + UInt64.ofNat 104 = C.w 25 ∧ m.rz 16 = 2) ∧ C.To g 62 (exec (.str 16 14 104) m) := by
  obtain ⟨R, H, hu, k, x, r14, r15, r17, b31, b14, rk, b16⟩ := h
  have n : (Ex.add (.x 14) (.k 104)).w (Vl.at C.P C.z m.mem R) = C.w 25 := congrArg (· + (104 : UInt64)) b14
  have q := ok.cut (g' := g) u56 u56T u56W j56 s56' H hu k ((.add (.x 14) (.k 104), 25) :: nS)
    [(5, .add (.x 31) (.k 18446744073709551592), .x 8), (4, .add (.x 31) (.k 18446744073709551584), .x 3), (7, .add (.x 31) (.k 18446744073709551608), .x 2), (6, .add (.x 31) (.k 18446744073709551600), .x 1), (25, .add (.x 14) (.k 104), .x 16)] [] (by decide +kernel)
    (.one n (nS_ok b31)) nofun x ⟨r14, ⟨rk.1, rk.2.1, rk.2.2.1, rk.2.2.2⟩, congrArg (· + (18446744073709551584 : UInt64)) b31, rfl⟩
  exact ⟨q.1, ⟨by rw [H.reg 14 (by decide)]; exact n, (H.reg 16 (by decide)).trans b16⟩, q.2⟩
/-- What is popped at the end of the way in. -/
theorem popI (h31 : R 31 = C.w 4) (p : C.Pi fun i => read64 M (C.w i)) : (Ex.ld (.mem 0) (.add (.x 31) (.k 16)) 8).w (Vl.at C.P C.z M R) = C.K0 1 ∧ (Ex.ld (.mem 0) (.add (.x 31) (.k 24)) 8).w (Vl.at C.P C.z M R) = C.K0 2 ∧
    (Ex.ld (.mem 0) (.x 31) 8).w (Vl.at C.P C.z M R) = C.K0 3 ∧ (Ex.ld (.mem 0) (.add (.x 31) (.k 8)) 8).w (Vl.at C.P C.z M R) = C.K0 8 :=
  have n := nI_ok (M := M) h31
  ⟨ld (n _ (by decide : (Ex.add (.x 31) (.k 16), 6) ∈ nI)).2 p.1, ld (n _ (by decide : (Ex.add (.x 31) (.k 24), 7) ∈ nI)).2 p.2.1, ld (n _ (by decide : (Ex.x 31, 4) ∈ nI)).2 p.2.2.1, ld (n _ (by decide : (Ex.add (.x 31) (.k 8), 5) ∈ nI)).2 p.2.2.2⟩
theorem c62 (ok : C.Ok) (f : C.Fix m.mem) (h : C.F g 62 m) : insAt C.code C.base m = some (.ldr 12 11 0) ∧ (C.To g 85 (exec (.ldr 12 11 0) m) ∨ C.To g 70 (exec (.ldr 12 11 0) m)) := by
  obtain ⟨R, H, hu, k, x, r14, p, b31, b11⟩ := h
  by_cases z : (Ex.ld (.mem 0) (.x 11) 8).w (Vl.at C.P C.z m.mem R) = 0
  · have q := ok.cut (g' := g) u62t u62tT u62tW j62 s62t' H hu k nI [] _ (by decide +kernel) (nI_ok b31) (q0 true rfl (dT z)) x ⟨r14, (congrArg (· + (32 : UInt64)) b31).trans s4, popI b31 p, k.r26⟩
    exact ⟨q.1, .inl q.2⟩
  · have q := ok.cut (g' := g) u62f u62fT u62fW j62 s62f' H hu k nA [] _ (by decide +kernel) f.nA (q0 false rfl (dF z)) x ⟨r14, p, b31, congrArg (· + (0x130C0 : UInt64)) f.vT⟩
    exact ⟨q.1, .inr q.2⟩
theorem c70 (ok : C.Ok) (h : C.F g 70 m) : insAt C.code C.base m = some (.ldaxr 12 11) ∧ C.To g 71 (exec (.ldaxr 12 11) m) := by
  obtain ⟨R, H, hu, k, x, r14, p, b31, b11⟩ := h
  exact ok.cut u70 u70T u70W j70 s70' H hu k [] [] [] (by decide +kernel) .nil nofun x ⟨r14, p, b31, b11⟩
theorem failed (H : Pt C.P C.z c M R m) {q : Nat} (hq : q < 31) : Pt C.P C.z (c + 1) M (fun i => if i = q then 1 else R i) (m.stfail q) :=
  Pk.failed (C := ⟨C.code, C.base, C.P, C.z, 0, 0, 0, 0, R⟩) H hq
theorem called (H : Pt C.P C.z c M R m) {a : Ans} (ha : a.put m.mem = m.mem) : Pt C.P C.z (c + 1) M (fun i => if i = 0 then a.ret else R i) (m.sysret a) :=
  Pk.called (C := ⟨C.code, C.base, C.P, C.z, 0, 0, 0, 0, R⟩) H ha
theorem Kr.set (k : C.Kr R) {q : Nat} (hq : krL.contains q = false) (v : UInt64) : C.Kr fun i => if i = q then v else R i := fun i hi => by
  show (if i = q then v else R i) = _
  rw [ite_eq_right fun e => by subst e; rw [List.contains_iff_mem.mpr (krs_sub _ _ hi)] at hq; cases hq]; exact k i hi
theorem c71 (ok : C.Ok) (h : C.F g 71 m) : insAt C.code C.base m = some (.stlxr 0 31 11) ∧ m.rs 11 = C.w 21 ∧ (C.To g 85 (exec (.stlxr 0 31 11) m) ∨ C.To g 81 (exec (.stlxr 0 31 11) m)) ∧ C.To g 70 (m.stfail 0) := by
  obtain ⟨R, H, hu, k, x, r14, p, b31, b11⟩ := h
  have t : C.To g 70 (m.stfail 0) := ok.way u72t u72tT u72tW y72 (failed H (by decide)) hu (k.set (by decide) 1) [] [] [.q (.eq (.x 0) (.k 0)) false] (by decide +kernel) .nil (q0 (u := 1) false rfl (by decide)) x ⟨r14, p, b31, b11⟩
  have e11 := (H.reg 11 (by decide)).trans b11
  by_cases z : R 12 = 0
  · have q := ok.cut (g' := g) u71t u71tT u71tW j71 s71t' H hu k ((.x 11, 21) :: nI) [(21, .x 11, .k 0)] [.q (.eq (.x 12) (.k 0)) true] (by decide +kernel) (.one b11 (nI_ok b31)) (q0 true rfl (dT z)) x ⟨r14, (congrArg (· + (32 : UInt64)) b31).trans s4, popI b31 p, k.r26⟩
    exact ⟨q.1, e11, .inl q.2, t⟩
  · have q := ok.cut (g' := g) u71f u71fT u71fW j71 s71f' H hu k [(.x 11, 21)] [(21, .x 11, .k 0)] [.q (.eq (.x 12) (.k 0)) false] (by decide +kernel) (.one b11 .nil) (q0 false rfl (dF z)) x ⟨r14, p, b31, b11, rfl, rfl, rfl, rfl⟩
    exact ⟨q.1, e11, .inr q.2, t⟩
theorem c81 (ok : C.Ok) (h : C.F g 81 m) {a : Ans} (ha : a.put m.mem = m.mem) : C.To g 85 (m.sysret a) := by
  obtain ⟨R, H, hu, k, x, r14, p, b31, -⟩ := h
  exact ok.way u82 u82T u82W y82 (called H ha) hu (k.set (by decide) _) nI [] [] (by decide +kernel) (nI_ok b31) nofun x ⟨r14, (congrArg (· + (32 : UInt64)) b31).trans s4, popI (R := fun i => if i = 0 then a.ret else R i) b31 p, k.r26⟩

/-! ## The way out -/

/-- It says RUNNING. -/
theorem c122 (ok : C.Ok) (h : C.F g 122 m) : insAt C.code C.base m = some (.str 10 14 104) ∧ (m.rs 14 + UInt64.ofNat 104 = C.w 25 ∧ m.rz 10 = 3) ∧ C.To g 124 (exec (.str 10 14 104) m) := by
  obtain ⟨R, H, hu, k, x, r14, b31, b14, rk, b11, b10⟩ := h
  have n : (Ex.add (.x 14) (.k 104)).w (Vl.at C.P C.z m.mem R) = C.w 25 := congrArg (· + (104 : UInt64)) b14
  have q := ok.cut (g' := g) u122 u122T u122W j122 s122' H hu k [(.add (.x 14) (.k 104), 25)] [(25, .add (.x 14) (.k 104), .x 10)] [] (by decide +kernel) (.one n .nil) nofun x ⟨r14, b31, b14, rk, b11⟩
  exact ⟨q.1, ⟨by rw [H.reg 14 (by decide)]; exact n, (H.reg 10 (by decide)).trans b10⟩, q.2⟩
/-- The flag: free, or not. -/
theorem c124 (ok : C.Ok) (f : C.Fix m.mem) (h : C.F g 124 m) : insAt C.code C.base m = some (.ldr 12 11 0) ∧ ((read64 m.mem (C.w 20) = 0 ∧ C.To g 285 (exec (.ldr 12 11 0) m)) ∨ (read64 m.mem (C.w 20) ≠ 0 ∧ C.To g 129 (exec (.ldr 12 11 0) m))) := by
  obtain ⟨R, H, hu, k, x, r14, b31, b14, rk, b11⟩ := h
  have e := ld (M := m.mem) (R := R) (a := .x 11) (j := 20) b11 rfl
  by_cases z : read64 m.mem (C.w 20) = 0
  · have q := ok.cut (g' := g) u124tft u124tftT u124tftW j124 s124tft' H hu k nA [] (.q (.eq (.ld (.mem 0) (.x 11) 8) (.k 0)) true :: qB) (by decide +kernel) f.nA (al_mem (q_e (v := 0) true e rfl (dT z)) (f.qB ok)) x ⟨r14, b31, b14, rk, f.vB, rfl⟩
    exact ⟨q.1, .inl ⟨z, q.2⟩⟩
  · have q := ok.cut (g' := g) u124f u124fT u124fW j124 s124f' H hu k [] [] _ (by decide +kernel) .nil (q0 false e (dF z)) x ⟨r14, b31, b14, rk, rfl⟩
    exact ⟨q.1, .inr ⟨z, q.2⟩⟩
/-- It says SAFE again. -/
theorem c129 (ok : C.Ok) (h : C.F g 129 m) : insAt C.code C.base m = some (.str 10 14 104) ∧ (m.rs 14 + UInt64.ofNat 104 = C.w 25 ∧ m.rz 10 = 2) ∧ C.To g 136 (exec (.str 10 14 104) m) := by
  obtain ⟨R, H, hu, k, x, r14, b31, b14, rk, b10⟩ := h
  have n : (Ex.add (.x 14) (.k 104)).w (Vl.at C.P C.z m.mem R) = C.w 25 := congrArg (· + (104 : UInt64)) b14
  have q := ok.cut (g' := g) u129 u129T u129W j129 s129' H hu k ((.add (.x 14) (.k 104), 25) :: nS)
    [(3, .add (.x 31) (.k 18446744073709551576), .x 9), (2, .add (.x 31) (.k 18446744073709551568), .x 8), (5, .add (.x 31) (.k 18446744073709551592), .x 3), (4, .add (.x 31) (.k 18446744073709551584), .x 2), (7, .add (.x 31) (.k 18446744073709551608), .x 1), (6, .add (.x 31) (.k 18446744073709551600), .x 0), (25, .add (.x 14) (.k 104), .x 10)] [] (by decide +kernel)
    (.one n (nS_ok b31)) nofun x ⟨r14, ⟨rk.1, rk.2.1, rk.2.2.1, rk.2.2.2⟩, b14, congrArg (· + (18446744073709551568 : UInt64)) b31, rfl⟩
  exact ⟨q.1, ⟨by rw [H.reg 14 (by decide)]; exact n, (H.reg 10 (by decide)).trans b10⟩, q.2⟩
theorem c136 (ok : C.Ok) (f : C.Fix m.mem) (h : C.F g 136 m) : insAt C.code C.base m = some (.ldr 12 11 0) ∧ (C.To g 161 (exec (.ldr 12 11 0) m) ∨ C.To g 144 (exec (.ldr 12 11 0) m)) := by
  obtain ⟨R, H, hu, k, x, r14, p, b14, b31, b11⟩ := h
  by_cases z : (Ex.ld (.mem 0) (.x 11) 8).w (Vl.at C.P C.z m.mem R) = 0
  · have q := ok.cut (g' := g) u136t u136tT u136tW j136 s136t' H hu k nA [] _ (by decide +kernel) f.nA (q0 true rfl (dT z)) x ⟨r14, p, b14, b31, congrArg (· + (0x130C8 : UInt64)) f.vT, congrArg (· + (0x13000 : UInt64)) f.vT⟩
    exact ⟨q.1, .inl q.2⟩
  · have q := ok.cut (g' := g) u136f u136fT u136fW j136 s136f' H hu k nA [] _ (by decide +kernel) f.nA (q0 false rfl (dF z)) x ⟨r14, p, b14, b31, congrArg (· + (0x130C0 : UInt64)) f.vT⟩
    exact ⟨q.1, .inr q.2⟩
theorem c144 (ok : C.Ok) (h : C.F g 144 m) : insAt C.code C.base m = some (.ldaxr 12 11) ∧ C.To g 145 (exec (.ldaxr 12 11) m) := by
  obtain ⟨R, H, hu, k, x, r14, p, b14, b31, b11⟩ := h
  exact ok.cut u144 u144T u144W j144 s144' H hu k [] [] [] (by decide +kernel) .nil nofun x ⟨r14, p, b14, b31, b11⟩
theorem c145 (ok : C.Ok) (f : C.Fix m.mem) (h : C.F g 145 m) : insAt C.code C.base m = some (.stlxr 0 31 11) ∧ m.rs 11 = C.w 21 ∧ (C.To g 161 (exec (.stlxr 0 31 11) m) ∨ C.To g 155 (exec (.stlxr 0 31 11) m)) ∧ C.To g 144 (m.stfail 0) := by
  obtain ⟨R, H, hu, k, x, r14, p, b14, b31, b11⟩ := h
  have t : C.To g 144 (m.stfail 0) := ok.way u146t u146tT u146tW y146 (failed H (by decide)) hu (k.set (by decide) 1) [] [] [.q (.eq (.x 0) (.k 0)) false] (by decide +kernel) .nil (q0 (u := 1) false rfl (by decide)) x ⟨r14, p, b14, b31, b11⟩
  have e11 := (H.reg 11 (by decide)).trans b11
  by_cases z : R 12 = 0
  · have q := ok.cut (g' := g) u145t u145tT u145tW j145 s145t' H hu k ((.x 11, 21) :: nA) [(21, .x 11, .k 0)] [.q (.eq (.x 12) (.k 0)) true] (by decide +kernel) (.one b11 f.nA) (q0 true rfl (dT z)) x ⟨r14, p, b14, b31, congrArg (· + (0x130C8 : UInt64)) f.vT, congrArg (· + (0x13000 : UInt64)) f.vT⟩
    exact ⟨q.1, e11, .inl q.2, t⟩
  · have q := ok.cut (g' := g) u145f u145fT u145fW j145 s145f' H hu k [(.x 11, 21)] [(21, .x 11, .k 0)] [.q (.eq (.x 12) (.k 0)) false] (by decide +kernel) (.one b11 .nil) (q0 false rfl (dF z)) x ⟨r14, p, b14, b31, b11, rfl, rfl, rfl, rfl⟩
    exact ⟨q.1, e11, .inr q.2, t⟩
theorem c155 (ok : C.Ok) (f : C.Fix m.mem) (h : C.F g 155 m) {a : Ans} (ha : a.put m.mem = m.mem) : C.To g 161 (m.sysret a) := by
  obtain ⟨R, H, hu, k, x, r14, p, b14, b31, -⟩ := h
  exact ok.way u156 u156T u156W y156 (called H ha) hu (k.set (by decide) _) nA [] [] (by decide +kernel) f.nA nofun x ⟨r14, p, b14, b31, congrArg (· + (0x130C8 : UInt64)) f.vT, congrArg (· + (0x13000 : UInt64)) f.vT⟩
/-- One more waits. -/
theorem c161 (ok : C.Ok) (h : C.F g 161 m) : insAt C.code C.base m = some (.ldaxr 1 0) ∧ C.To g 163 (exec (.ldaxr 1 0) m) := by
  obtain ⟨R, H, hu, k, x, r14, p, b14, b31, b0, b15⟩ := h
  exact ok.cut u161 u161T u161W j161 s161' H hu k [] [] [] (by decide +kernel) .nil nofun x ⟨r14, p, b14, b31, b0, b15⟩
theorem c163 (ok : C.Ok) (h : C.F g 163 m) : insAt C.code C.base m = some (.stlxr 3 1 0) ∧ m.rs 0 = C.w 22 ∧ C.To g 169 (exec (.stlxr 3 1 0) m) ∧ C.To g 161 (m.stfail 3) := by
  obtain ⟨R, H, hu, k, x, r14, p, b14, b31, b0, b15⟩ := h
  have q := ok.cut (g' := g) u163 u163T u163W j163 s163' H hu k [(.x 0, 22)] [(22, .x 0, .x 1)] [] (by decide +kernel) (.one b0 .nil) nofun x ⟨r14, p, b14, b31, rfl, b15⟩
  exact ⟨q.1, (H.reg 0 (by decide)).trans b0, q.2, ok.way u164t u164tT u164tW y164 (failed H (by decide)) hu (k.set (by decide) 1) [] [] [.q (.eq (.x 3) (.k 0)) false] (by decide +kernel) .nil (q0 (u := 1) false rfl (by decide)) x ⟨r14, p, b14, b31, b0, b15⟩⟩
/-- **The flag, in the wait.**  Out only if it is 0. -/
theorem c169 (ok : C.Ok) (f : C.Fix m.mem) (h : C.F g 169 m) : insAt C.code C.base m = some (.ldr 12 11 0) ∧ ((read64 m.mem (C.w 20) = 0 ∧ C.To g 210 (exec (.ldr 12 11 0) m)) ∨ C.To g 173 (exec (.ldr 12 11 0) m)) := by
  obtain ⟨R, H, hu, k, x, r14, p, b14, b31, b11, b15⟩ := h
  have e := ld (M := m.mem) (R := R) (a := .x 11) (j := 20) b11 rfl
  by_cases z : read64 m.mem (C.w 20) = 0
  · have q := ok.cut (g' := g) u169t u169tT u169tW j169 s169t' H hu k nA [] _ (by decide +kernel) f.nA (q0 true e (dT z)) x ⟨r14, p, b14, b31, congrArg (· + (0x130C8 : UInt64)) f.vT⟩
    exact ⟨q.1, .inl ⟨z, q.2⟩⟩
  · have q := ok.cut (g' := g) u169f u169fT u169fW j169 s169f' H hu k [] [] _ (by decide +kernel) .nil (q0 false e (dF z)) x ⟨r14, p, b14, b31, (congrArg (· + (224 : UInt64)) b15).trans (tbk _), b11, b15, fun x => z (e.symm.trans x)⟩
    exact ⟨q.1, .inr q.2⟩
theorem c173 (ok : C.Ok) (h : C.F g 173 m) : insAt C.code C.base m = some (.ldaxr 1 0) ∧ C.To g 175 (exec (.ldaxr 1 0) m) := by
  obtain ⟨R, H, hu, k, x, r14, p, b14, b31, b0, b11, b15, b12⟩ := h
  exact ok.cut u173 u173T u173W j173 s173' H hu k [] [] [] (by decide +kernel) .nil nofun x ⟨r14, p, b14, b31, b0, b11, b15, b12⟩
theorem c175 (ok : C.Ok) (h : C.F g 175 m) : insAt C.code C.base m = some (.stlxr 3 1 0) ∧ m.rs 0 = C.w 23 ∧ C.To g 186 (exec (.stlxr 3 1 0) m) ∧ C.To g 173 (m.stfail 3) := by
  obtain ⟨R, H, hu, k, x, r14, p, b14, b31, b0, b11, b15, b12⟩ := h
  have n0 : R 31 + 18446744073709551600 = C.w 0 := (congrArg (· + (18446744073709551600 : UInt64)) b31).trans s02
  have q := ok.cut (g' := g) u175 u175T u175W j175 s175' H hu k ((.x 0, 23) :: nO) [(1, .add (.x 31) (.k 18446744073709551608), .k 0x1312D00), (0, .add (.x 31) (.k 18446744073709551600), .k 0), (23, .x 0, .x 1)] [] (by decide +kernel) (.one b0 (nO_ok b31)) nofun x
    ⟨r14, p, rfl, rfl, b14, n0, b11, b15, b12, b11, rfl, rfl, n0, rfl⟩
  exact ⟨q.1, (H.reg 0 (by decide)).trans b0, q.2, ok.way u176t u176tT u176tW y176 (failed H (by decide)) hu (k.set (by decide) 1) [] [] [.q (.eq (.x 3) (.k 0)) false] (by decide +kernel) .nil (q0 (u := 1) false rfl (by decide)) x ⟨r14, p, b14, b31, b0, b11, b15, b12⟩⟩
/-- Back from the sleep: the time was up, or not. -/
theorem c186 (ok : C.Ok) (h : C.F g 186 m) {a : Ans} (ha : a.put m.mem = m.mem) : C.To g 169 (m.sysret a) ∨ C.To g 191 (m.sysret a) := by
  obtain ⟨R, H, hu, k, x, r14, p, -, -, b14, b31, b11, b15, -⟩ := h
  have s : R 31 + 16 = C.w 2 := (congrArg (· + (16 : UInt64)) b31).trans s0
  by_cases z : a.ret + 110 = 0
  · exact .inr (ok.way u187f u187fT u187fW y187 (called H ha) hu (k.set (by decide) _) [] [] [.q (.eq (.add (.x 0) (.k 0x6E)) (.k 0)) true] (by decide +kernel) .nil (q0 true rfl (dT z)) x ⟨r14, p, b14, s, b11, b15⟩)
  · exact .inl (ok.way u187t u187tT u187tW y187 (called H ha) hu (k.set (by decide) _) [] [] [.q (.eq (.add (.x 0) (.k 0x6E)) (.k 0)) false] (by decide +kernel) .nil (q0 false rfl (dF z)) x ⟨r14, p, b14, s, rfl, b15⟩)
theorem c191 (ok : C.Ok) (f : C.Fix m.mem) (h : C.F g 191 m) : insAt C.code C.base m = some (.ldr 12 11 0) ∧ (C.To g 199 (exec (.ldr 12 11 0) m) ∨ C.To g 169 (exec (.ldr 12 11 0) m)) := by
  obtain ⟨R, H, hu, k, x, r14, p, b14, b31, b11, b15⟩ := h
  by_cases z : (Ex.ld (.mem 0) (.x 11) 8).w (Vl.at C.P C.z m.mem R) = 0
  · have q := ok.cut (g' := g) u191f u191fT u191fW j191 s191f' H hu k nA [] _ (by decide +kernel) f.nA (q0 true rfl (dT z)) x ⟨r14, p, b14, b31, congrArg (· + (0x130E8 : UInt64)) f.vT, congrArg (· + (0x13000 : UInt64)) f.vT⟩
    exact ⟨q.1, .inl q.2⟩
  · have q := ok.cut (g' := g) u191t u191tT u191tW j191 s191t' H hu k [] [] _ (by decide +kernel) .nil (q0 false rfl (dF z)) x ⟨r14, p, b14, b31, rfl, b15⟩
    exact ⟨q.1, .inr q.2⟩
theorem c199 (ok : C.Ok) (h : C.F g 199 m) : insAt C.code C.base m = some (.ldaxr 1 0) ∧ C.To g 201 (exec (.ldaxr 1 0) m) := by
  obtain ⟨R, H, hu, k, x, r14, p, b14, b31, b0, b15⟩ := h
  exact ok.cut u199 u199T u199W j199 s199' H hu k [] [] [] (by decide +kernel) .nil nofun x ⟨r14, p, b14, b31, b0, b15⟩
theorem c201 (ok : C.Ok) (h : C.F g 201 m) : insAt C.code C.base m = some (.stlxr 3 1 0) ∧ m.rs 0 = C.w 24 ∧ C.To g 169 (exec (.stlxr 3 1 0) m) ∧ C.To g 199 (m.stfail 3) := by
  obtain ⟨R, H, hu, k, x, r14, p, b14, b31, b0, b15⟩ := h
  have q := ok.cut (g' := g) u201 u201T u201W j201 s201' H hu k [(.x 0, 24)] [(24, .x 0, .x 1)] [] (by decide +kernel) (.one b0 .nil) nofun x ⟨r14, p, b14, b31, rfl, b15⟩
  exact ⟨q.1, (H.reg 0 (by decide)).trans b0, q.2, ok.way u202t u202tT u202tW y202 (failed H (by decide)) hu (k.set (by decide) 1) [] [] [.q (.eq (.x 3) (.k 0)) false] (by decide +kernel) .nil (q0 (u := 1) false rfl (by decide)) x ⟨r14, p, b14, b31, b0, b15⟩⟩
/-- One less waits. -/
theorem c210 (ok : C.Ok) (h : C.F g 210 m) : insAt C.code C.base m = some (.ldaxr 1 0) ∧ C.To g 212 (exec (.ldaxr 1 0) m) := by
  obtain ⟨R, H, hu, k, x, r14, p, b14, b31, b0⟩ := h
  exact ok.cut u210 u210T u210W j210 s210' H hu k [] [] [] (by decide +kernel) .nil nofun x ⟨r14, p, b14, b31, b0⟩
/-- What is popped where six are. -/
theorem popO (h31 : R 31 = C.w 2) (p : C.Po fun i => read64 M (C.w i)) : (Ex.ld (.mem 0) (.add (.x 31) (.k 40)) 8).w (Vl.at C.P C.z M R) = C.K0 1 ∧ (Ex.ld (.mem 0) (.add (.x 31) (.k 16)) 8).w (Vl.at C.P C.z M R) = C.K0 2 ∧
    (Ex.ld (.mem 0) (.add (.x 31) (.k 24)) 8).w (Vl.at C.P C.z M R) = C.K0 3 ∧ (Ex.ld (.mem 0) (.x 31) 8).w (Vl.at C.P C.z M R) = C.K0 8 :=
  have n := nO_ok (M := M) h31
  ⟨ld (n _ (by decide : (Ex.add (.x 31) (.k 40), 7) ∈ nO)).2 p.1, ld (n _ (by decide : (Ex.add (.x 31) (.k 16), 4) ∈ nO)).2 p.2.1, ld (n _ (by decide : (Ex.add (.x 31) (.k 24), 5) ∈ nO)).2 p.2.2.1, ld (n _ (by decide : (Ex.x 31, 2) ∈ nO)).2 p.2.2.2⟩
theorem popR (h31 : R 31 = C.w 2) (p : C.Pr fun i => read64 M (C.w i)) : (Ex.ld (.mem 0) (.add (.x 31) (.k 32)) 8).w (Vl.at C.P C.z M R) = C.K0 0 ∧ (Ex.ld (.mem 0) (.add (.x 31) (.k 8)) 8).w (Vl.at C.P C.z M R) = C.K0 9 :=
  have n := nO_ok (M := M) h31
  ⟨ld (n _ (by decide : (Ex.add (.x 31) (.k 32), 6) ∈ nO)).2 p.1, ld (n _ (by decide : (Ex.add (.x 31) (.k 8), 3) ∈ nO)).2 p.2⟩
theorem c212 (ok : C.Ok) (f : C.Fix m.mem) (h : C.F g 212 m) : insAt C.code C.base m = some (.stlxr 3 1 0) ∧ m.rs 0 = C.w 22 ∧ C.To g 243 (exec (.stlxr 3 1 0) m) ∧ C.To g 210 (m.stfail 3) := by
  obtain ⟨R, H, hu, k, x, r14, p, b14, b31, b0⟩ := h
  have q := ok.cut (g' := g) u212ft u212ftT u212ftW j212 s212ft' H hu k ((.x 0, 22) :: (nO ++ nA)) [(22, .x 0, .x 1)] qB (by decide +kernel) (.one b0 ((nO_ok b31).app f.nA)) (f.qB ok) x
    ⟨r14, (congrArg (· + (48 : UInt64)) b31).trans s2, b14, popO b31 p, f.vB, rfl⟩
  exact ⟨q.1, (H.reg 0 (by decide)).trans b0, q.2, ok.way u213t u213tT u213tW y213 (failed H (by decide)) hu (k.set (by decide) 1) [] [] [.q (.eq (.x 3) (.k 0)) false] (by decide +kernel) .nil (q0 (u := 1) false rfl (by decide)) x ⟨r14, p, b14, b31, b0⟩⟩

/-! ### The look at region 0's block -/

/-- **Is the thread's region region 0?** -/
theorem c243 (ok : C.Ok) (h : C.F g 243 m) : insAt C.code C.base m = some (.addsub true true 31 15 (.reg 10)) ∧ ((C.rb ≠ 0x10000040 ∧ C.To g 122 (exec (.addsub true true 31 15 (.reg 10)) m)) ∨ (C.rb = 0x10000040 ∧ C.To g 245 (exec (.addsub true true 31 15 (.reg 10)) m))) := by
  obtain ⟨R, H, hu, k, x, r14, b31, b14, rk, b15, b10⟩ := h
  by_cases z : C.rb = 0x10000040
  · have q := ok.cut (g' := g) u243f u243fT u243fW j243 s243f' H hu k [] [] [.q (.eq (.x 15) (.x 10)) true] (by decide +kernel) .nil (al_mem (q_e true b15 b10 (dT z)) nofun) x ⟨r14, b31, b14, rk, b15.trans z, z⟩
    exact ⟨q.1, .inr ⟨z, q.2⟩⟩
  · have q := ok.cut (g' := g) u243t u243tT u243tW j243 s243t' H hu k [] [] [.q (.eq (.x 15) (.x 10)) false] (by decide +kernel) .nil (al_mem (q_e false b15 b10 (dF z)) nofun) x ⟨r14, b31, b14, rk, rfl, rfl⟩
    exact ⟨q.1, .inl ⟨z, q.2⟩⟩
theorem c285 (ok : C.Ok) (h : C.F g 285 m) : insAt C.code C.base m = some (.addsub true true 31 15 (.reg 10)) ∧ ((C.rb ≠ 0x10000040 ∧ C.To g 302 (exec (.addsub true true 31 15 (.reg 10)) m)) ∨ (C.rb = 0x10000040 ∧ C.To g 287 (exec (.addsub true true 31 15 (.reg 10)) m))) := by
  obtain ⟨R, H, hu, k, x, r14, b31, b14, rk, b15, b10⟩ := h
  by_cases z : C.rb = 0x10000040
  · have q := ok.cut (g' := g) u285f u285fT u285fW j285 s285f' H hu k [] [] [.q (.eq (.x 15) (.x 10)) true] (by decide +kernel) .nil (al_mem (q_e true b15 b10 (dT z)) nofun) x ⟨r14, b31, b14, rk, b15.trans z, z⟩
    exact ⟨q.1, .inr ⟨z, q.2⟩⟩
  · have q := ok.cut (g' := g) u285t u285tT u285tW j285 s285t' H hu k [] [] [.q (.eq (.x 15) (.x 10)) false] (by decide +kernel) .nil (al_mem (q_e false b15 b10 (dF z)) nofun) x ⟨r14, b31, rk, k.r26⟩
    exact ⟨q.1, .inl ⟨z, q.2⟩⟩
/-- **Has region 0 been collected since?** -/
theorem c245 (ok : C.Ok) (h : C.F g 245 m) : insAt C.code C.base m = some (.ldr 11 15 32) ∧ C.rb = 0x10000040 ∧ ((read64 m.mem (C.w 18) = g.n ∧ C.To g 122 (exec (.ldr 11 15 32) m)) ∨ (read64 m.mem (C.w 18) ≠ g.n ∧ C.To { g with n := read64 m.mem (C.w 18) } 254 (exec (.ldr 11 15 32) m))) := by
  obtain ⟨R, H, hu, k, x, r14, b31, b14, rk, b15, z⟩ := h
  have n18 : (Ex.add (.x 15) (.k 32)).w (Vl.at C.P C.z m.mem R) = C.w 18 := congrArg (· + (32 : UInt64)) b15
  have e := ld (j := 18) n18 rfl
  have e' : (Ex.ld (.mem 0) eS 8).w (Vl.at C.P C.z m.mem R) = g.n := ld (j := 14) rfl r14
  by_cases y : read64 m.mem (C.w 18) = g.n
  · have q := ok.cut (g' := g) u245t u245tT u245tW j245 s245t' H hu k [(.add (.x 15) (.k 32), 18), (eS, 14)] [] [.q (.eq (.ld (.mem 0) (.add (.x 15) (.k 32)) 8) (.ld (.mem 0) eS 8)) true] (by decide +kernel) (.one n18 (.one rfl .nil)) (al_mem (q_e true e e' (dT y)) nofun) x ⟨r14, b31, b14, rk, rfl, rfl⟩
    exact ⟨q.1, z, .inl ⟨y, q.2⟩⟩
  · have q := ok.cut (g' := { g with n := read64 m.mem (C.w 18) }) u245f u245fT u245fW j245 s245f' H hu k [(.add (.x 15) (.k 32), 18), (eS, 14)] [(14, eS, .ld (.mem 0) (.add (.x 15) (.k 32)) 8)] [.q (.eq (.ld (.mem 0) (.add (.x 15) (.k 32)) 8) (.ld (.mem 0) eS 8)) false] (by decide +kernel) (.one n18 (.one rfl .nil)) (al_mem (q_e false e e' (dF y)) nofun) x ⟨e, b31, b14, rk, b15, z⟩
    exact ⟨q.1, z, .inr ⟨y, q.2⟩⟩
theorem c287 (ok : C.Ok) (h : C.F g 287 m) : insAt C.code C.base m = some (.ldr 11 15 32) ∧ C.rb = 0x10000040 ∧ ((read64 m.mem (C.w 18) = g.n ∧ C.To g 302 (exec (.ldr 11 15 32) m)) ∨ (read64 m.mem (C.w 18) ≠ g.n ∧ C.To { g with n := read64 m.mem (C.w 18) } 296 (exec (.ldr 11 15 32) m))) := by
  obtain ⟨R, H, hu, k, x, r14, b31, b14, rk, b15, z⟩ := h
  have n18 : (Ex.add (.x 15) (.k 32)).w (Vl.at C.P C.z m.mem R) = C.w 18 := congrArg (· + (32 : UInt64)) b15
  have e := ld (j := 18) n18 rfl
  have e' : (Ex.ld (.mem 0) eS 8).w (Vl.at C.P C.z m.mem R) = g.n := ld (j := 14) rfl r14
  by_cases y : read64 m.mem (C.w 18) = g.n
  · have q := ok.cut (g' := g) u287t u287tT u287tW j287 s287t' H hu k [(.add (.x 15) (.k 32), 18), (eS, 14)] [] [.q (.eq (.ld (.mem 0) (.add (.x 15) (.k 32)) 8) (.ld (.mem 0) eS 8)) true] (by decide +kernel) (.one n18 (.one rfl .nil)) (al_mem (q_e true e e' (dT y)) nofun) x ⟨r14, b31, rk, k.r26⟩
    exact ⟨q.1, z, .inl ⟨y, q.2⟩⟩
  · have q := ok.cut (g' := { g with n := read64 m.mem (C.w 18) }) u287f u287fT u287fW j287 s287f' H hu k [(.add (.x 15) (.k 32), 18), (eS, 14)] [(14, eS, .ld (.mem 0) (.add (.x 15) (.k 32)) 8)] [.q (.eq (.ld (.mem 0) (.add (.x 15) (.k 32)) 8) (.ld (.mem 0) eS 8)) false] (by decide +kernel) (.one n18 (.one rfl .nil)) (al_mem (q_e false e e' (dF y)) nofun) x ⟨e, b31, b14, rk, b15, z⟩
    exact ⟨q.1, z, .inr ⟨y, q.2⟩⟩
theorem n17 (b15 : R 15 = 0x10000040) (z : C.rb = 0x10000040) : (Ex.add (.x 15) (.k 48)).w (Vl.at C.P C.z M R) = C.w 17 := congrArg (· + (48 : UInt64)) (b15.trans z.symm)
theorem n19 (b15 : R 15 = 0x10000040) : (Ex.add (.x 15) (.k 56)).w (Vl.at C.P C.z M R) = C.w 19 := congrArg (· + (56 : UInt64)) b15
/-- The new frontier; and the new limit. -/
theorem c254 (ok : C.Ok) (h : C.F g 254 m) : insAt C.code C.base m = some (.ldr 24 15 48) ∧ C.rb = 0x10000040 ∧ C.To { g with a := sarW (read64 m.mem (C.w 17)) 1 } 256 (exec (.ldr 24 15 48) m) := by
  obtain ⟨R, H, hu, k, x, r14, b31, b14, rk, b15, z⟩ := h
  have q := ok.cut (g' := { g with a := sarW (read64 m.mem (C.w 17)) 1 }) u254 u254T u254W j254 s254' H hu k [] [] [] (by decide +kernel) .nil nofun ⟨congrArg (sarW · 1) (ld (j := 17) (n17 b15 z) rfl), x.2⟩ ⟨r14, b31, b14, rk, b15, z⟩
  exact ⟨q.1, z, q.2⟩
theorem c256 (ok : C.Ok) (h : C.F g 256 m) : insAt C.code C.base m = some (.ldr 25 15 56) ∧ C.To { g with b := sarW (read64 m.mem (C.w 19)) 1 } 122 (exec (.ldr 25 15 56) m) := by
  obtain ⟨R, H, hu, k, x, r14, b31, b14, rk, b15, z⟩ := h
  exact ok.cut (g' := { g with b := sarW (read64 m.mem (C.w 19)) 1 }) u256 u256T u256W j256 s256' H hu k [] [] [] (by decide +kernel) .nil nofun ⟨x.1, congrArg (sarW · 1) (ld (j := 19) (n19 b15) rfl)⟩ ⟨r14, b31, b14, rk, rfl, rfl⟩
theorem c296 (ok : C.Ok) (h : C.F g 296 m) : insAt C.code C.base m = some (.ldr 24 15 48) ∧ C.rb = 0x10000040 ∧ C.To { g with a := sarW (read64 m.mem (C.w 17)) 1 } 298 (exec (.ldr 24 15 48) m) := by
  obtain ⟨R, H, hu, k, x, r14, b31, b14, rk, b15, z⟩ := h
  have q := ok.cut (g' := { g with a := sarW (read64 m.mem (C.w 17)) 1 }) u296 u296T u296W j296 s296' H hu k [] [] [] (by decide +kernel) .nil nofun ⟨congrArg (sarW · 1) (ld (j := 17) (n17 b15 z) rfl), x.2⟩ ⟨r14, b31, b14, rk, b15, z⟩
  exact ⟨q.1, z, q.2⟩
theorem c298 (ok : C.Ok) (h : C.F g 298 m) : insAt C.code C.base m = some (.ldr 25 15 56) ∧ C.To { g with b := sarW (read64 m.mem (C.w 19)) 1 } 302 (exec (.ldr 25 15 56) m) := by
  obtain ⟨R, H, hu, k, x, r14, b31, b14, rk, b15, z⟩ := h
  exact ok.cut (g' := { g with b := sarW (read64 m.mem (C.w 19)) 1 }) u298 u298T u298W j298 s298' H hu k [] [] [] (by decide +kernel) .nil nofun ⟨x.1, congrArg (sarW · 1) (ld (j := 19) (n19 b15) rfl)⟩ ⟨r14, b31, rk, k.r26⟩

/-! ## The flag is given back -/

/-- Region 0's block is written. -/
theorem c313 (ok : C.Ok) (h : C.F g 313 m) : insAt C.code C.base m = some (.str 12 11 48) ∧ C.rb = 0x10000040 ∧ m.rs 11 + UInt64.ofNat 48 = C.w 17 ∧ C.To { g with n := read64 m.mem (C.w 18) } 327 (exec (.str 12 11 48) m) := by
  obtain ⟨R, H, hu, k, x, r16, z, b31, rk, ro, b11, b12⟩ := h
  have a : (Ex.add (.x 11) (.k 48)).w (Vl.at C.P C.z m.mem R) = C.w 17 := congrArg (· + (48 : UInt64)) (b11.trans z.symm)
  have b : (Ex.add (.x 11) (.k 56)).w (Vl.at C.P C.z m.mem R) = C.w 19 := congrArg (· + (56 : UInt64)) b11
  have q := ok.cut (g' := { g with n := read64 m.mem (C.w 18) }) u313 u313T u313W j313 s313' H hu k [(.add (.x 11) (.k 48), 17), (.add (.x 11) (.k 56), 19), (.k 0x10000060, 18), (eS, 14)]
    [(14, eS, .ld (.mem 0) (.k 0x10000060) 8), (19, .add (.x 11) (.k 56), .shl (.x 25) 1), (17, .add (.x 11) (.k 48), .x 12)] [] (by decide +kernel) (.one a (.one b (.one rfl (.one rfl .nil)))) nofun x
    ⟨⟨ld (j := 18) rfl rfl, rfl⟩, r16, ⟨b12, congrArg (· <<< (1 : Nat).toUInt64) x.2⟩, b31, rk, ro, rfl⟩
  exact ⟨q.1, z, by rw [H.reg 11 (by decide)]; exact a, q.2⟩
/-- **The flag is cleared.** -/
theorem c327 (ok : C.Ok) (h : C.F g 327 m) : insAt C.code C.base m = some (.str 31 11 0) ∧ m.rs 11 + UInt64.ofNat 0 = C.w 20 ∧ (read64 m.mem (C.w 17) = g.a <<< (1 : Nat).toUInt64 ∧ read64 m.mem (C.w 19) = g.b <<< (1 : Nat).toUInt64 ∧ read64 m.mem (C.w 18) = g.n) ∧ C.To g 334 (exec (.str 31 11 0) m) := by
  obtain ⟨R, H, hu, k, x, ⟨r14, r18⟩, r16, ⟨r17, r19⟩, b31, rk, ro, b11⟩ := h
  have q := ok.cut (g' := g) u327 u327T u327W j327 s327' H hu k ((.x 11, 20) :: nS)
    [(3, .add (.x 31) (.k 18446744073709551576), .x 9), (2, .add (.x 31) (.k 18446744073709551568), .x 8), (5, .add (.x 31) (.k 18446744073709551592), .x 3), (4, .add (.x 31) (.k 18446744073709551584), .x 2), (7, .add (.x 31) (.k 18446744073709551608), .x 1), (6, .add (.x 31) (.k 18446744073709551600), .x 0), (20, .x 11, .k 0)] [] (by decide +kernel)
    (.one b11 (nS_ok b31)) nofun x ⟨r14, ⟨rk.1, rk.2.1, rk.2.2.1, rk.2.2.2⟩, ro, congrArg (· + (18446744073709551568 : UInt64)) b31, (congrArg (· + (0xC8 : UInt64)) (ld (M := m.mem) (R := R) (a := .x 31) (j := 16) b31 r16)).trans (tbk _), b11⟩
  exact ⟨q.1, by rw [H.reg 11 (by decide)]; exact (UInt64.add_zero _).trans b11, ⟨r17, r19, r18⟩, q.2⟩
/-- Does anyone wait? -/
theorem c334 (ok : C.Ok) (h : C.F g 334 m) : insAt C.code C.base m = some (.ldr 10 12 0) ∧ (C.To g 347 (exec (.ldr 10 12 0) m) ∨ C.To g 343 (exec (.ldr 10 12 0) m)) := by
  obtain ⟨R, H, hu, k, x, r14, p, p', b31, b12, b11⟩ := h
  by_cases z : (Ex.ld (.mem 0) (.x 12) 8).w (Vl.at C.P C.z m.mem R) = 0
  · have q := ok.cut (g' := g) u334t u334tT u334tW j334 s334t' H hu k nO [] _ (by decide +kernel) (nO_ok b31) (q0 true rfl (dT z)) x ⟨r14, (congrArg (· + (48 : UInt64)) b31).trans s2, popO b31 p, popR b31 p'⟩
    exact ⟨q.1, .inl q.2⟩
  · have q := ok.cut (g' := g) u334f u334fT u334fW j334 s334f' H hu k [] [] _ (by decide +kernel) .nil (q0 false rfl (dF z)) x ⟨r14, p, p', b31, b11, rfl, rfl, rfl, rfl⟩
    exact ⟨q.1, .inr q.2⟩
theorem c343 (ok : C.Ok) (h : C.F g 343 m) {a : Ans} (ha : a.put m.mem = m.mem) : C.To g 347 (m.sysret a) := by
  obtain ⟨R, H, hu, k, x, r14, p, p', b31, -⟩ := h
  exact ok.way u344 u344T u344W y344 (called H ha) hu (k.set (by decide) _) nO [] [] (by decide +kernel) (nO_ok b31) nofun x
    ⟨r14, (congrArg (· + (48 : UInt64)) b31).trans s2, popO (R := fun i => if i = 0 then a.ret else R i) b31 p, popR (R := fun i => if i = 0 then a.ret else R i) b31 p'⟩

/-! ## From the collector's entry -/

theorem t648 (ok : C.Ok) (f : C.Fix m.mem) (H : Pt C.P C.z 648 m.mem R m) (hu : 3 = C.u) (k : C.Kr R) (x : Xk R g) (h31 : R 31 = C.sp) (h9 : R 9 = C.tb) (ha : g.a = C.K0 13) : C.To g 660 m :=
  ok.way u648 u648T u648W y648 H hu k nA [] [] (by decide +kernel) f.nA nofun x ⟨h31, by
    show (Ex.ld (.mem 0) eC 8).w _ <<< _ + R 9 + _ = _
    rw [f.vC, h9]; exact recE ok.me, rfl, congrArg (· + (2 : UInt64)) f.vC, ha⟩
/-- **The flag**: it is free, or the thread's own; or another has it. -/
theorem c660 (ok : C.Ok) (h : C.F g 660 m) : insAt C.code C.base m = some (.ldr 12 11 0) ∧ (C.To g 716 (exec (.ldr 12 11 0) m) ∨ (read64 m.mem (C.w 20) ≠ 0 ∧ C.To g 668 (exec (.ldr 12 11 0) m))) := by
  obtain ⟨R, H, hu, k, x, b31, b14, b11, b13, a13⟩ := h
  have e := ld (M := m.mem) (R := R) (a := .x 11) (j := 20) b11 rfl
  by_cases z : read64 m.mem (C.w 20) = 0
  · have q := ok.cut (g' := g) u660t u660tT u660tW j660 s660t' H hu k [] [] _ (by decide +kernel) .nil (q0 true e (dT z)) x b31
    exact ⟨q.1, .inl q.2⟩
  · by_cases t : read64 m.mem (C.w 20) = C.cpu + 2
    · have q := ok.cut (g' := g) u660ft u660ftT u660ftW j660 s660ft' H hu k [] [] [.q (.eq (.ld (.mem 0) (.x 11) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (.x 11) 8) (.x 13)) true] (by decide +kernel) .nil (al_mem (q_e (v := 0) false e rfl (dF z)) (al_mem (q_e true e b13 (dT t)) nofun)) x b31
      exact ⟨q.1, .inl q.2⟩
    · have q := ok.cut (g' := g) u660ff u660ffT u660ffW j660 s660ff' H hu k [] [] [.q (.eq (.ld (.mem 0) (.x 11) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (.x 11) 8) (.x 13)) false] (by decide +kernel) .nil (al_mem (q_e (v := 0) false e rfl (dF z)) (al_mem (q_e false e b13 (dF t)) nofun)) x ⟨b31, b14, x.1.trans a13, rfl⟩
      exact ⟨q.1, .inr ⟨z, q.2⟩⟩
/-- The count is noted, and `park` is called. -/
theorem c668 (ok : C.Ok) (h : C.F g 668 m) : insAt C.code C.base m = some (.ldr 15 15 32) ∧ C.To { g with n := read64 m.mem (C.w 18) } 500 (exec (.ldr 15 15 32) m) := by
  obtain ⟨R, H, hu, k, x, b31, b14, b13, b15⟩ := h
  have n18 : (Ex.add (.x 15) (.k 32)).w (Vl.at C.P C.z m.mem R) = C.w 18 := congrArg (· + (32 : UInt64)) b15
  exact ok.cut (g' := { g with n := read64 m.mem (C.w 18) }) u668 u668T u668W j668 s668' H hu k [(.add (.x 15) (.k 32), 18), (eS, 14)] [(14, eS, .ld (.mem 0) (.add (.x 15) (.k 32)) 8)] [] (by decide +kernel) (.one n18 (.one rfl .nil)) nofun x
    ⟨ld (j := 18) n18 rfl, b31, b14, b13, (UInt64.ofNat_add _ _).symm⟩
/-- Back from it. -/
theorem r675 (ok : C.Ok) (f : C.Fix m.mem) (H : Pt C.P C.z 675 m.mem R m) (hu : 3 = C.u) (k : C.Kr R) (x : Xk R g) (h31 : R 31 = C.sp) (h13 : R 13 = C.K0 13) (hs : read64 m.mem (C.w 14) = g.n) : C.To g 700 m :=
  ok.way u675ft u675ftT u675ftW y675 H hu k nA [] qB (by decide +kernel) f.nA (f.qB ok) x ⟨hs, h31, h13, f.vB, rfl⟩
theorem c700 (ok : C.Ok) (h : C.F g 700 m) : insAt C.code C.base m = some (.addsub true true 31 15 (.reg 10)) ∧ ((C.rb ≠ 0x10000040 ∧ C.To g 716 (exec (.addsub true true 31 15 (.reg 10)) m)) ∨ (C.rb = 0x10000040 ∧ C.To g 702 (exec (.addsub true true 31 15 (.reg 10)) m))) := by
  obtain ⟨R, H, hu, k, x, r14, b31, b13, b15, b10⟩ := h
  by_cases z : C.rb = 0x10000040
  · have q := ok.cut (g' := g) u700f u700fT u700fW j700 s700f' H hu k [] [] [.q (.eq (.x 15) (.x 10)) true] (by decide +kernel) .nil (al_mem (q_e true b15 b10 (dT z)) nofun) x ⟨r14, b31, b13, b15.trans z, z⟩
    exact ⟨q.1, .inr ⟨z, q.2⟩⟩
  · have q := ok.cut (g' := g) u700t u700tT u700tW j700 s700t' H hu k [] [] [.q (.eq (.x 15) (.x 10)) false] (by decide +kernel) .nil (al_mem (q_e false b15 b10 (dF z)) nofun) x b31
    exact ⟨q.1, .inl ⟨z, q.2⟩⟩
theorem c702 (ok : C.Ok) (h : C.F g 702 m) : insAt C.code C.base m = some (.ldr 11 15 32) ∧ C.rb = 0x10000040 ∧ ((read64 m.mem (C.w 18) = g.n ∧ C.To g 716 (exec (.ldr 11 15 32) m)) ∨ (read64 m.mem (C.w 18) ≠ g.n ∧ C.To { g with n := read64 m.mem (C.w 18) } 711 (exec (.ldr 11 15 32) m))) := by
  obtain ⟨R, H, hu, k, x, r14, b31, b13, b15, z⟩ := h
  have n18 : (Ex.add (.x 15) (.k 32)).w (Vl.at C.P C.z m.mem R) = C.w 18 := congrArg (· + (32 : UInt64)) b15
  have e := ld (j := 18) n18 rfl
  have e' : (Ex.ld (.mem 0) eS 8).w (Vl.at C.P C.z m.mem R) = g.n := ld (j := 14) rfl r14
  by_cases y : read64 m.mem (C.w 18) = g.n
  · have q := ok.cut (g' := g) u702t u702tT u702tW j702 s702t' H hu k [(.add (.x 15) (.k 32), 18), (eS, 14)] [] [.q (.eq (.ld (.mem 0) (.add (.x 15) (.k 32)) 8) (.ld (.mem 0) eS 8)) true] (by decide +kernel) (.one n18 (.one rfl .nil)) (al_mem (q_e true e e' (dT y)) nofun) x b31
    exact ⟨q.1, z, .inl ⟨y, q.2⟩⟩
  · have q := ok.cut (g' := { g with n := read64 m.mem (C.w 18) }) u702f u702fT u702fW j702 s702f' H hu k [(.add (.x 15) (.k 32), 18), (eS, 14)] [(14, eS, .ld (.mem 0) (.add (.x 15) (.k 32)) 8)] [.q (.eq (.ld (.mem 0) (.add (.x 15) (.k 32)) 8) (.ld (.mem 0) eS 8)) false] (by decide +kernel) (.one n18 (.one rfl .nil)) (al_mem (q_e false e e' (dF y)) nofun) x ⟨e, b31, b13, b15, z⟩
    exact ⟨q.1, z, .inr ⟨y, q.2⟩⟩
theorem c711 (ok : C.Ok) (h : C.F g 711 m) : insAt C.code C.base m = some (.ldr 24 15 48) ∧ C.rb = 0x10000040 ∧ C.To { g with a := sarW (read64 m.mem (C.w 17)) 1 } 713 (exec (.ldr 24 15 48) m) := by
  obtain ⟨R, H, hu, k, x, r14, b31, b13, b15, z⟩ := h
  have q := ok.cut (g' := { g with a := sarW (read64 m.mem (C.w 17)) 1 }) u711 u711T u711W j711 s711' H hu k [] [] [] (by decide +kernel) .nil nofun ⟨congrArg (sarW · 1) (ld (j := 17) (n17 b15 z) rfl), x.2⟩ ⟨r14, b31, b13, b15, z⟩
  exact ⟨q.1, z, q.2⟩
theorem c713 (ok : C.Ok) (h : C.F g 713 m) : insAt C.code C.base m = some (.ldr 25 15 56) ∧ C.To { g with b := sarW (read64 m.mem (C.w 19)) 1 } 744 (exec (.ldr 25 15 56) m) := by
  obtain ⟨R, H, hu, k, x, r14, b31, b13, b15, z⟩ := h
  exact ok.cut (g' := { g with b := sarW (read64 m.mem (C.w 19)) 1 }) u713 u713T u713W j713 s713' H hu k [] [] [] (by decide +kernel) .nil nofun ⟨x.1, congrArg (sarW · 1) (ld (j := 19) (n19 b15) rfl)⟩ ⟨r14, b31, b13⟩
end
end Sf
end A64proof.Gcr
