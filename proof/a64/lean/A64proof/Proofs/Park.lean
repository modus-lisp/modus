import A64proof.Park
import A64proof.Stw
import A64proof.Proofs.Own
import A64proof.Proofs.CollStop

/-!
# `park` does the handshake's steps

The thread runs `park` while others write.  What they leave alone is named (`Pk.D`): 13 words while the thread says RUNNING, 4 while it says PARKED, and always its state.  `Pk.F c`: how the machine is at cut point `c`.
Each `c…` theorem below says what one step from a cut point comes to: the way to the next one.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- A call of `park`: where the code is, TPIDR_EL0 and the vector registers, the thread table's page, the block of the active region, the CPU's block and number, the registers. -/
structure Pk where
  code : List UInt32
  base : Nat
  P : Nat
  z : Fx
  da : UInt64
  rb : UInt64
  cb : UInt64
  cpu : UInt64
  R0 : Nat → UInt64

namespace Pk
/-- The words: 0 and 1, the time that the wait is given; the record's state and SP; the word that says where the thread table is; x3, x4, x1, x2 pushed; the frontier in the region's block; what says which block that is.
From 14 on they are for all threads: the flag, and how many wait and have waited. -/
def w (C : Pk) : Nat → UInt64
  | 0 => C.R0 31 + 18446744073709551568 | 1 => C.R0 31 + 18446744073709551576 | 2 => C.R0 14 + 104 | 3 => C.R0 14 + 112 | 4 => 0x10000DA8
  | 5 => C.R0 31 + 18446744073709551584 | 6 => C.R0 31 + 18446744073709551592 | 7 => C.R0 31 + 18446744073709551600 | 8 => C.R0 31 + 18446744073709551608
  | 9 => C.rb + 48 | 10 => 0x10000FF8 | 11 => 0x1000FFE8 + C.z.1 | 12 => C.cb + 16 | 13 => 0x10000F08 + C.cpu <<< (2 : Nat).toUInt64
  | 14 => 0x10000FC8 | 15 => C.da + 0x130C0 | 16 => C.da + 0x130C8 | 17 => C.da + 0x130E0 | 18 => C.da + 0x130E8 | _ => 0
abbrev st : Nat := 2
abbrev flg : Nat := 14

structure Ok (C : Pk) : Prop where
  lies : Lies C.code C.base C.P parkT
  ln : ∀ i, i < 19 → (C.w i).toNat + 8 ≤ 2 ^ 64
  ap : ∀ i, i < 19 → ∀ j, j < 19 → i ≠ j → Ap (C.w i) (C.w j)
  rb0 : C.rb ≠ 0

/-- How many of the words are the thread's own at cut point `c`: 31 is where it says PARKED, 115 where it says RUNNING. -/
def ph : Nat → Nat | 28 | 31 | 119 => 14 | _ => 5
/-- What others may write if the first `n` words are not theirs; and the state, which they do not write either: no step between the cut points touches it. -/
def D (C : Pk) (n : Nat) (y : Nat) : Prop := ¬ ∃ i, i < n ∧ i ≠ st ∧ Bw (C.w i) y

/-- The words that are written on the way to cut point `c`, by steps that are no cut point's. -/
def ws : Nat → List Nat | 28 => [3, 5, 6, 7, 8] | 85 => [0, 1] | _ => []
def K (C : Pk) (c : Nat) (y : Nat) : Prop := ∀ i ∈ ws c, ¬ Bw (C.w i) y

/-- The registers that stay; x4 does until it is popped. -/
def krL : List Nat := [5, 6, 7, 9, 10, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]
def Kr (C : Pk) (R : Nat → UInt64) : Prop := ∀ i ∈ krL, R i = C.R0 i

/-- In memory before it says PARKED: the SP that it publishes, and x1-x4. -/
def MA (C : Pk) (r : Nat → UInt64) : Prop := r 3 = C.w 5 ∧ r 4 = C.da ∧ r 5 = C.R0 3 ∧ r 6 = C.R0 4 ∧ r 7 = C.R0 1 ∧ r 8 = C.R0 2
/-- And from then on. -/
def MB (C : Pk) (r : Nat → UInt64) : Prop := r 3 = C.w 5 ∧ r 4 = C.da
/-- The table: the page and 0x13000. -/
def tb (C : Pk) : UInt64 := C.da + 0x13000
/-- What holds at a cut point, `R` being the registers and `r` the words. -/
def Fc (C : Pk) : Nat → (Nat → UInt64) → (Nat → UInt64) → Prop
  | 28, R, r => C.MA r ∧ R 31 = C.w 5 ∧ R 15 = C.rb ∧ R 16 = C.R0 24 <<< (1 : Nat).toUInt64
  | 31, R, r => C.MA r ∧ r 9 = C.R0 24 <<< (1 : Nat).toUInt64 ∧ R 31 = C.w 5 ∧ R 16 = 1
  | 35, R, r => C.MB r ∧ R 31 = C.w 5 ∧ R 11 = C.w 14
  | 43, R, r | 44, R, r => C.MB r ∧ R 31 = C.w 5 ∧ R 11 = C.w 15
  | 54, R, r => C.MB r ∧ R 31 = C.w 5 ∧ R 0 = C.w 15 ∧ R 1 = 129 ∧ R 2 = 1 ∧ R 3 = 0 ∧ R 8 = 98
  | 60, R, r | 62, R, r => C.MB r ∧ R 31 = C.w 5 ∧ R 0 = C.w 16 ∧ R 15 = C.tb
  | 68, R, r | 90, R, r => C.MB r ∧ R 31 = C.w 5 ∧ R 11 = C.w 14 ∧ R 15 = C.tb
  | 72, R, r | 74, R, r => C.MB r ∧ R 31 = C.w 5 ∧ R 0 = C.w 17 ∧ R 11 = C.w 14 ∧ R 15 = C.tb ∧ R 12 ≠ 0
  | 85, R, r => C.MB r ∧ r 0 = 0 ∧ r 1 = 20000000 ∧ R 31 = C.w 0 ∧ R 11 = C.w 14 ∧ R 15 = C.tb ∧ R 0 = C.w 14 ∧ R 1 = 128 ∧ R 2 ≠ 0 ∧ R 3 = C.w 0 ∧ R 8 = 98
  | 98, R, r | 100, R, r => C.MB r ∧ R 31 = C.w 5 ∧ R 0 = C.w 18 ∧ R 15 = C.tb
  | 109, R, r | 111, R, r => C.MB r ∧ R 31 = C.w 5 ∧ R 0 = C.w 16
  | 115, R, r => C.MB r ∧ R 31 = C.w 5 ∧ R 16 = 3
  | 119, R, r => r 3 = C.w 5 ∧ R 31 = C.R0 31 ∧ R 1 = r 7 ∧ R 2 = r 8 ∧ R 3 = r 5 ∧ R 4 = r 6
  | _, _, _ => False
/-- **The machine at cut point `c`.** -/
def F (C : Pk) (c : Nat) (m : A64proof.A) : Prop := ∃ R, Pt C.P C.z c m.mem R m ∧ C.Kr R ∧ C.Fc c R (fun i => read64 m.mem (C.w i))
abbrev To (C : Pk) (c : Nat) : A64proof.A → Prop := Way (C.D (ph c)) (C.K c) C.code C.base (C.F c)

section
variable {C : Pk} {c c' : Nat} {R R' : Nat → UInt64} {r r' : Nat → UInt64} {M : Nat → UInt8} {m m1 : A64proof.A}

theorem Fc.same (h : C.Fc c R r) (e : ∀ i, i < ph c → i ≠ st → r' i = r i) : C.Fc c R r' := by
  unfold Fc at h ⊢
  split at h
  all_goals try simp only [ph] at e
  all_goals try simp only [MA, MB] at h ⊢
  all_goals first
    | exact h.elim
    | (simp only [e 3 (by decide) (by decide), e 4 (by decide) (by decide), e 5 (by decide) (by decide), e 6 (by decide) (by decide), e 7 (by decide) (by decide), e 8 (by decide) (by decide), e 9 (by decide) (by decide)]; exact h)
    | (simp only [e 3 (by decide) (by decide), e 4 (by decide) (by decide), e 0 (by decide) (by decide), e 1 (by decide) (by decide)]; exact h)

theorem Ok.nD (ok : C.Ok) {n i : Nat} (hn : n ≤ 19) (h : i < n) (hs : i ≠ st) : ∀ j : Nat, j < 8 → ¬ C.D n (C.w i + j.toUInt64).toNat := fun _ hj d => d ⟨i, h, hs, Bw.of (ok.ln i (by omega)) hj⟩
theorem ph_le (c : Nat) : ph c ≤ 14 := by unfold ph; split <;> decide
theorem Ok.lay (ok : C.Ok) {n i : Nat} (hn : n ≤ 19) (h : i < n) (hs : i ≠ st) (g : Nat → UInt8) : read64 (A64proof.lay (C.D n) g M) (C.w i) = read64 M (C.w i) :=
  read64_lay (ok.nD hn h hs)
/-- A word that is not the one stored to. -/
theorem Ok.rd (ok : C.Ok) {i j : Nat} (hi : i < 19) (hj : j < 19) (hn : i ≠ j) (v : UInt64) : read64 (write64 M (C.w j) v) (C.w i) = read64 M (C.w i) := rd_apart (ok.ln j hj) (ok.ln i hi) (ok.ap i hi j hj hn)

theorem F.lay (ok : C.Ok) (h : C.F c m) (g : Nat → UInt8) : C.F c (m.lay (C.D (ph c)) g) := by
  obtain ⟨R, a, b, d⟩ := h
  exact ⟨R, ⟨a.pc, a.reg, rfl, a.fx⟩, b, d.same fun i h1 h2 => ok.lay (Nat.le_trans (ph_le c) (by decide)) h1 h2 g⟩
theorem to_of (ok : C.Ok) (h : C.F c m) : C.To c m := ⟨0, m, .refl m, fun g => h.lay ok g⟩

theorem stops : ∀ j i, parkT[j]? = some i → isStx i = true → cuts.contains j = true := by
  have h : ∀ j, j < parkT.length → (parkT[j]?.elim true fun i => !isStx i || cuts.contains j) = true := by decide
  intro j i hi hx
  have := h j (List.getElem?_eq_some_iff.mp hi).1
  rw [hi] at this; simpa [hx] using this

/-- The registers that stay, on symbols. -/
def ks (s : Cs) : Bool := krL.all fun i => s.gs i == .x i
theorem ks_ok {s' : Cs} (h : ks s' = true) (k : C.Kr R) : C.Kr fun i => (s'.gs i).w (Vl.at C.P C.z M R) := fun i hi => by
  have e : s'.gs i = .x i := beq_iff_eq.mp (List.all_eq_true.mp h i hi)
  have l : ∀ i ∈ krL, i < 32 := by decide
  show (s'.gs i).w _ = _
  rw [e]; show (if i < 32 then R i else _) = _
  rw [ite_eq_left (l i hi)]; exact k i hi

variable {or : List Bool} {s' : Cs} {cs : List Cn} {L : List (Ex × Nat)} {i : I} {n : Nat}
/-- From a cut point: one step, then the way to the next. -/
theorem Ok.cut' (ok : C.Ok) (hg : pkG c or = (c', s', cs)) (hl : pkT c or = L) (H : Pt C.P C.z c M R m) (k : C.Kr R) (hi : parkT[c]? = some i) (h1 : (Cs.step parkT c Cs.init or).isSome = true) (hn : (Cs.init.touch i).length = n)
    (hk : ks s' = true) (hcs : ∀ x ∈ cs, x.holds (Vl.at C.P C.z M R)) (ho : OffE (C.D (ph c')) (Vl.at C.P C.z M R) (L.drop n)) (hw : OffE (C.K c') (Vl.at C.P C.z M R) ((pkW c or).drop (Cs.init.touchW i).length))
    {M' : Nat → UInt8} (hM : s'.m.mm (Vl.at C.P C.z M R) = M') (hF : C.Fc c' (fun i => (s'.gs i).w (Vl.at C.P C.z M R)) (fun i => read64 M' (C.w i))) : insAt C.code C.base m = some i ∧ C.To c' (exec i m) := by
  obtain ⟨a, q, m', h2, h3⟩ := seg1 (D := C.D (ph c')) (K := C.K c') hg hl ok.lies stops hi h1 hn rfl H hcs ho hw
  refine ⟨a, q, m', h2, fun g => F.lay ok ⟨_, h3.me, ks_ok hk k, ?_⟩ g⟩
  rw [h3.mem, hM]; exact hF
/-- From elsewhere: all of it is the way. -/
theorem Ok.way' (ok : C.Ok) (hg : pkG c or = (c', s', cs)) (hl : pkT c or = L) (H : Pt C.P C.z c M R m) (k : C.Kr R) (hx : (parkT[c]?.elim true fun i => !isStx i) = true)
    (hk : ks s' = true) (hcs : ∀ x ∈ cs, x.holds (Vl.at C.P C.z M R)) (ho : OffE (C.D (ph c')) (Vl.at C.P C.z M R) L) (hw : OffE (C.K c') (Vl.at C.P C.z M R) (pkW c or))
    {M' : Nat → UInt8} (hM : s'.m.mm (Vl.at C.P C.z M R) = M') (hF : C.Fc c' (fun i => (s'.gs i).w (Vl.at C.P C.z M R)) (fun i => read64 M' (C.w i))) : C.To c' m := by
  obtain ⟨q, m', h2, h3⟩ := segN (D := C.D (ph c')) (K := C.K c') hg hl ok.lies stops (fun i q => by rw [q] at hx; simpa using hx) H hcs ho hw
  refine ⟨q, m', h2, fun g => F.lay ok ⟨_, h3.me, ks_ok hk k, ?_⟩ g⟩
  rw [h3.mem, hM]; exact hF

theorem offW {D' : Nat → Prop} {ρ : Vl} (h : (c, or, n) ∈ pkE) : OffE D' ρ ((pkW c or).drop n) := by
  have := List.isEmpty_iff.mp (List.all_eq_true.mp pkW_e _ h)
  dsimp only at this; rw [this]; exact off_nil
/-- The same, of the runs that write no more. -/
theorem Ok.cut (ok : C.Ok) (hg : pkG c or = (c', s', cs)) (hl : pkT c or = L) (H : Pt C.P C.z c M R m) (k : C.Kr R) (hi : parkT[c]? = some i) (h1 : (Cs.step parkT c Cs.init or).isSome = true) (hn : (Cs.init.touch i).length = n)
    (hk : ks s' = true) (hcs : ∀ x ∈ cs, x.holds (Vl.at C.P C.z M R)) (ho : OffE (C.D (ph c')) (Vl.at C.P C.z M R) (L.drop n))
    {M' : Nat → UInt8} (hM : s'.m.mm (Vl.at C.P C.z M R) = M') (hF : C.Fc c' (fun i => (s'.gs i).w (Vl.at C.P C.z M R)) (fun i => read64 M' (C.w i))) (hw : (c, or, (Cs.init.touchW i).length) ∈ pkE := by decide) : insAt C.code C.base m = some i ∧ C.To c' (exec i m) :=
  ok.cut' hg hl H k hi h1 hn hk hcs ho (offW hw) hM hF
theorem Ok.way (ok : C.Ok) (hg : pkG c or = (c', s', cs)) (hl : pkT c or = L) (H : Pt C.P C.z c M R m) (k : C.Kr R) (hx : (parkT[c]?.elim true fun i => !isStx i) = true)
    (hk : ks s' = true) (hcs : ∀ x ∈ cs, x.holds (Vl.at C.P C.z M R)) (ho : OffE (C.D (ph c')) (Vl.at C.P C.z M R) L)
    {M' : Nat → UInt8} (hM : s'.m.mm (Vl.at C.P C.z M R) = M') (hF : C.Fc c' (fun i => (s'.gs i).w (Vl.at C.P C.z M R)) (fun i => read64 M' (C.w i))) (hw : (c, or, 0) ∈ pkE := by decide) : C.To c' m :=
  ok.way' hg hl H k hx hk hcs ho (offW hw) hM hF

/-! ## The way from each cut point -/

variable {l : List KEv}
theorem sp0 : C.w 5 + 18446744073709551600 = C.w 0 := UInt64.add_assoc _ _ _
theorem sp1 : C.w 5 + 18446744073709551608 = C.w 1 := UInt64.add_assoc _ _ _
theorem sp5 : C.w 0 + 16 = C.w 5 := UInt64.add_assoc _ _ _
theorem sp6 : C.w 5 + 8 = C.w 6 := UInt64.add_assoc _ _ _
theorem sp7 : C.w 5 + 16 = C.w 7 := UInt64.add_assoc _ _ _
theorem sp8 : C.w 5 + 24 = C.w 8 := UInt64.add_assoc _ _ _
theorem spR : C.w 5 + 32 = C.R0 31 := (UInt64.add_assoc _ _ _).trans (UInt64.add_zero _)
theorem tbw {k : UInt64} : C.tb + k = C.da + (0x13000 + k) := UInt64.add_assoc _ _ _
/-- The table, loaded. -/
theorem ldT (h : read64 M (C.w 4) = C.da) : (Ex.ld (.mem 0) (.k 268438952) 8).w (Vl.at C.P C.z M R) = C.da := (readZ_8 _ _).trans h
theorem offT (ok : C.Ok) (c : Nat) {l : List (Ex × Nat)} (h : OffE (C.D (ph c)) (Vl.at C.P C.z M R) l) : OffE (C.D (ph c)) (Vl.at C.P C.z M R) ((.k 268438952, 8) :: l) :=
  off_w (a := C.w 4) rfl (ok.nD (Nat.le_trans (ph_le c) (by decide)) (by unfold ph; split <;> decide) (by decide)) h

/-- Memory after a store to one of the words. -/
theorem wm {a v : Ex} {j : Nat} (e : a.w (Vl.at C.P C.z M R) = C.w j) : (Ex.wr (.mem 0) a v 8).mm (Vl.at C.P C.z M R) = write64 M (C.w j) (v.w (Vl.at C.P C.z M R)) := by
  rw [Ex.mm_wr, writeN_8, e]; rfl
theorem Ok.mb (ok : C.Ok) {j : Nat} (v : UInt64) (h : C.MB fun i => read64 M (C.w i)) (hj : j < 19) (h3 : 3 ≠ j) (h4 : 4 ≠ j) : C.MB fun i => read64 (write64 M (C.w j) v) (C.w i) :=
  ⟨(ok.rd (by decide) hj h3 v).trans h.1, (ok.rd (by decide) hj h4 v).trans h.2⟩
/-- A word `e` compared with 0. -/
theorem q0 {e : Ex} {ρ : Vl} {u : UInt64} (t : Bool) (h : e.w ρ = u) (d : decide (u = 0) = t) : ∀ x ∈ [Cn.q (.eq e (.k 0)) t], x.holds ρ := al_mem (q_e (v := 0) t h rfl d) nofun

/-- The frontier is stored. -/
theorem c28 (ok : C.Ok) (h : C.F 28 m) : insAt C.code C.base m = some (.str 16 15 48) ∧ C.To 31 (exec (.str 16 15 48) m) := by
  obtain ⟨R, H, k, ⟨a3, a4, a5, a6, a7, a8⟩, b31, b15, b16⟩ := h
  refine ok.cut k28 k28T H k rfl rfl rfl rfl nofun off_nil (wm (j := 9) (congrArg (· + (48 : UInt64)) b15)) ?_
  have r : ∀ i, i < 9 → read64 (write64 m.mem (C.w 9) ((Ex.x 16).w (Vl.at C.P C.z m.mem R))) (C.w i) = read64 m.mem (C.w i) := fun i hi => ok.rd (by omega) (by decide) (by omega) _
  exact ⟨⟨(r 3 (by decide)).trans a3, (r 4 (by decide)).trans a4, (r 5 (by decide)).trans a5, (r 6 (by decide)).trans a6, (r 7 (by decide)).trans a7, (r 8 (by decide)).trans a8⟩, (read64_write64 _ _ _).trans b16, b31, rfl⟩
/-- It says PARKED. -/
theorem c31 (ok : C.Ok) (h : C.F 31 m) : insAt C.code C.base m = some (.str 16 14 104) ∧ C.To 35 (exec (.str 16 14 104) m) := by
  obtain ⟨R, H, k, ⟨a3, a4, -⟩, -, b31, b16⟩ := h
  refine ok.cut k31 k31T H k rfl rfl rfl rfl nofun off_nil (wm (j := 2) (congrArg (· + (104 : UInt64)) (k 14 (by decide)))) ?_
  exact ⟨ok.mb _ ⟨a3, a4⟩ (by decide) (by decide) (by decide), b31, rfl⟩
/-- The flag, for the first time. -/
theorem c35 (ok : C.Ok) (h : C.F 35 m) : insAt C.code C.base m = some (.ldr 12 11 0) ∧ (C.To 60 (exec (.ldr 12 11 0) m) ∨ C.To 43 (exec (.ldr 12 11 0) m)) := by
  obtain ⟨R, H, k, b, b31, b11⟩ := h
  have t := ldT (R := R) b.2
  by_cases z : (Ex.ld (.mem 0) (.x 11) 8).w (Vl.at C.P C.z m.mem R) = 0
  · have q := ok.cut k35t k35tT H k rfl rfl rfl rfl (q0 true rfl (dT z)) (offT ok 60 off_nil) rfl ⟨b, b31, congrArg (· + (78024 : UInt64)) t, congrArg (· + (77824 : UInt64)) t⟩
    exact ⟨q.1, .inl q.2⟩
  · have q := ok.cut k35f k35fT H k rfl rfl rfl rfl (q0 false rfl (dF z)) (offT ok 43 off_nil) rfl ⟨b, b31, congrArg (· + (78016 : UInt64)) t⟩
    exact ⟨q.1, .inr q.2⟩
/-- Does the collector sleep? -/
theorem c43 (ok : C.Ok) (h : C.F 43 m) : insAt C.code C.base m = some (.ldaxr 12 11) ∧ C.To 44 (exec (.ldaxr 12 11) m) := by
  obtain ⟨R, H, k, b, b31, b11⟩ := h
  exact ok.cut k43 k43T H k rfl rfl rfl rfl nofun off_nil rfl ⟨b, b31, b11⟩
/-- After a STLXR that has not stored. -/
theorem failed (H : Pt C.P C.z c M R m) {q : Nat} (hq : q < 31) : Pt C.P C.z (c + 1) M (fun i => if i = q then 1 else R i) (m.stfail q) := by
  unfold A64proof.A.stfail A64proof.A.wz; rw [ite_eq_right (by omega)]
  refine ⟨?_, fun i hi => ?_, H.mem, H.fx⟩
  · show m.pc + 4 = _; rw [H.pc]; exact pc_next c
  · have := H.reg i hi
    unfold A64proof.A.rs at this ⊢
    by_cases e : i = 31
    · rw [ite_eq_left e] at this ⊢; rw [ite_eq_right (by omega)]; exact this
    · rw [ite_eq_right e] at this ⊢
      show (if i = q then 1 else m.reg i) = _
      rw [this]
theorem Kr.set (k : C.Kr R) {q : Nat} (hq : krL.contains q = false) (v : UInt64) : C.Kr fun i => if i = q then v else R i := fun i hi => by
  show (if i = q then v else R i) = _
  rw [ite_eq_right fun e => by subst e; rw [List.contains_iff_mem.mpr hi] at hq; cases hq]; exact k i hi
/-- After a system call that writes nothing. -/
theorem called (H : Pt C.P C.z c M R m) {a : Ans} (ha : a.put m.mem = m.mem) : Pt C.P C.z (c + 1) M (fun i => if i = 0 then a.ret else R i) (m.sysret a) := by
  refine ⟨?_, fun i hi => ?_, ha.trans H.mem, H.fx⟩
  · show m.pc + 4 = _; rw [H.pc]; exact pc_next c
  · have := H.reg i hi
    unfold A64proof.A.rs at this ⊢
    by_cases e : i = 31
    · rw [ite_eq_left e] at this ⊢; rw [ite_eq_right (by omega)]; exact this
    · rw [ite_eq_right e] at this ⊢
      show (if i = 0 then a.ret else m.reg i) = _
      rw [this]

theorem c44 (ok : C.Ok) (h : C.F 44 m) : insAt C.code C.base m = some (.stlxr 0 31 11) ∧ (C.To 60 (exec (.stlxr 0 31 11) m) ∨ C.To 54 (exec (.stlxr 0 31 11) m)) ∧ C.To 43 (m.stfail 0) := by
  obtain ⟨R, H, k, b, b31, b11⟩ := h
  have f : C.To 43 (m.stfail 0) := ok.way k45t k45tT (failed H (by decide)) (k.set (by decide) 1) rfl rfl (q0 (u := 1) false rfl (by decide)) off_nil rfl ⟨b, b31, b11⟩
  have b' := ok.mb (j := 15) 0 b (by decide) (by decide) (by decide)
  have t := (ldT (R := R) b.2)
  by_cases z : R 12 = 0
  · have dj : (Cn.dj (.k 268438952) 8 (.x 11) 8).holds (Vl.at C.P C.z m.mem R) := c_dj (a := (C.w 4).toNat) rfl (congrArg UInt64.toNat b11) (ok.ln 4 (by decide)) (ok.ln 15 (by decide)) (ok.ap 4 (by decide) 15 (by decide) (by decide))
    have q := ok.cut k44t k44tT H k rfl rfl rfl rfl (al_mem (q_e (v := 0) true z rfl rfl) (al_mem dj nofun)) (offT ok 60 off_nil) (wm (j := 15) b11) ⟨b', b31, congrArg (· + (78024 : UInt64)) t, congrArg (· + (77824 : UInt64)) t⟩
    exact ⟨q.1, .inl q.2, f⟩
  · have q := ok.cut k44f k44fT H k rfl rfl rfl rfl (q0 false rfl (dF z)) off_nil (wm (j := 15) b11) ⟨b', b31, b11, rfl, rfl, rfl, rfl⟩
    exact ⟨q.1, .inr q.2, f⟩
/-- The collector has been woken. -/
theorem c54 (ok : C.Ok) (h : C.F 54 m) {a : Ans} (ha : a.put m.mem = m.mem) : C.To 60 (m.sysret a) := by
  obtain ⟨R, H, k, b, b31, -⟩ := h
  have t := (ldT (R := fun i => if i = 0 then a.ret else R i) b.2)
  exact ok.way k55 k55T (called H ha) (k.set (by decide) _) rfl rfl nofun (offT ok 60 off_nil) rfl ⟨b, b31, congrArg (· + (78024 : UInt64)) t, congrArg (· + (77824 : UInt64)) t⟩
/-- One more waits. -/
theorem c60 (ok : C.Ok) (h : C.F 60 m) : insAt C.code C.base m = some (.ldaxr 1 0) ∧ C.To 62 (exec (.ldaxr 1 0) m) := by
  obtain ⟨R, H, k, b, b31, b0, b15⟩ := h
  exact ok.cut k60 k60T H k rfl rfl rfl rfl nofun off_nil rfl ⟨b, b31, b0, b15⟩
theorem c62 (ok : C.Ok) (h : C.F 62 m) : insAt C.code C.base m = some (.stlxr 3 1 0) ∧ C.To 68 (exec (.stlxr 3 1 0) m) ∧ C.To 60 (m.stfail 3) := by
  obtain ⟨R, H, k, b, b31, b0, b15⟩ := h
  have q := ok.cut k62 k62T H k rfl rfl rfl rfl nofun off_nil (wm (j := 16) b0) ⟨ok.mb _ b (by decide) (by decide) (by decide), b31, rfl, b15⟩
  exact ⟨q.1, q.2, ok.way k63t k63tT (failed H (by decide)) (k.set (by decide) 1) rfl rfl (q0 (u := 1) false rfl (by decide)) off_nil rfl ⟨b, b31, b0, b15⟩⟩
/-- **The flag.**  Out only if it is 0. -/
theorem c68 (ok : C.Ok) (h : C.F 68 m) : insAt C.code C.base m = some (.ldr 12 11 0) ∧ ((read64 m.mem (C.w 14) = 0 ∧ C.To 109 (exec (.ldr 12 11 0) m)) ∨ (read64 m.mem (C.w 14) ≠ 0 ∧ C.To 72 (exec (.ldr 12 11 0) m))) := by
  obtain ⟨R, H, k, b, b31, b11, b15⟩ := h
  have t := ldT (R := R) b.2
  have e : (Ex.ld (.mem 0) (.x 11) 8).w (Vl.at C.P C.z m.mem R) = read64 m.mem (C.w 14) := by rw [Ex.w_ld, readZ_8]; exact congrArg _ b11
  by_cases z : read64 m.mem (C.w 14) = 0
  · have q := ok.cut k68t k68tT H k rfl rfl rfl rfl (q0 true e (dT z)) (offT ok 109 off_nil) rfl ⟨b, b31, congrArg (· + (78024 : UInt64)) t⟩
    exact ⟨q.1, .inl ⟨z, q.2⟩⟩
  · have q := ok.cut k68f k68fT H k rfl rfl rfl rfl (q0 false e (dF z)) off_nil rfl ⟨b, b31, (congrArg (· + (224 : UInt64)) b15).trans tbw, b11, b15, fun x => z (e.symm.trans x)⟩
    exact ⟨q.1, .inr ⟨z, q.2⟩⟩
/-- One more sleep. -/
theorem c72 (ok : C.Ok) (h : C.F 72 m) : insAt C.code C.base m = some (.ldaxr 1 0) ∧ C.To 74 (exec (.ldaxr 1 0) m) := by
  obtain ⟨R, H, k, b, b31, b0, b11, b15, b12⟩ := h
  exact ok.cut k72 k72T H k rfl rfl rfl rfl nofun off_nil rfl ⟨b, b31, b0, b11, b15, b12⟩
theorem c74 (ok : C.Ok) (h : C.F 74 m) : insAt C.code C.base m = some (.stlxr 3 1 0) ∧ C.To 85 (exec (.stlxr 3 1 0) m) ∧ C.To 72 (m.stfail 3) := by
  obtain ⟨R, H, k, b, b31, b0, b11, b15, b12⟩ := h
  have n0 : R 31 + 18446744073709551600 = C.w 0 := (congrArg (· + (18446744073709551600 : UInt64)) b31).trans sp0
  have n1 : R 31 + 18446744073709551608 = C.w 1 := (congrArg (· + (18446744073709551608 : UInt64)) b31).trans sp1
  have b1 := ok.mb (j := 1) 20000000 (ok.mb (j := 0) 0 (ok.mb (j := 17) (R 1) b (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have o : OffE (C.D (ph 85)) (Vl.at C.P C.z m.mem R) [((Ex.x 31).add (.k 18446744073709551600), 8), ((Ex.x 31).add (.k 18446744073709551608), 8)] :=
    off_w (a := C.w 0) n0 (ok.nD (i := 0) (by decide) (by decide) (by decide)) (off_w (a := C.w 1) n1 (ok.nD (i := 1) (by decide) (by decide) (by decide)) off_nil)
  have kk : ∀ {i : Nat}, i ∈ ws 85 → i < 19 → ∀ j : Nat, j < 8 → ¬ C.K 85 (C.w i + j.toUInt64).toNat := fun h1 h2 _ hj d => d _ h1 (Bw.of (ok.ln _ h2) hj)
  have ow : OffE (C.K 85) (Vl.at C.P C.z m.mem R) ((pkW 74 []).drop 1) := by
    rw [k74W]; exact off_w (a := C.w 0) n0 (kk (by decide) (by decide)) (off_w (a := C.w 1) n1 (kk (by decide) (by decide)) off_nil)
  have q := ok.cut' k74 k74T H k rfl rfl rfl rfl nofun o ow (M' := write64 (write64 (write64 m.mem (C.w 17) (R 1)) (C.w 0) 0) (C.w 1) 20000000)
    (by rw [← n0, ← n1, ← b0]; show writeN (writeN (writeN _ _ _ 8) _ _ 8) _ _ 8 = _; rw [writeN_8, writeN_8, writeN_8]; rfl)
    ⟨b1, (ok.rd (by decide) (by decide) (by decide) _).trans (read64_write64 _ _ _), read64_write64 _ _ _, n0, b11, b15, b11, rfl, b12, n0, rfl⟩
  exact ⟨q.1, q.2, ok.way k75t k75tT (failed H (by decide)) (k.set (by decide) 1) rfl rfl (q0 (u := 1) false rfl (by decide)) off_nil rfl ⟨b, b31, b0, b11, b15, b12⟩⟩
/-- Back from the sleep: the time was up, or not. -/
theorem c85 (ok : C.Ok) (h : C.F 85 m) {a : Ans} (ha : a.put m.mem = m.mem) : C.To 68 (m.sysret a) ∨ C.To 90 (m.sysret a) := by
  obtain ⟨R, H, k, b, -, -, b31, b11, b15, -⟩ := h
  have s : R 31 + 16 = C.w 5 := (congrArg (· + (16 : UInt64)) b31).trans sp5
  by_cases z : a.ret + 110 = 0
  · exact .inr (ok.way k86f k86fT (called H ha) (k.set (by decide) _) rfl rfl (q0 true rfl (dT z)) off_nil rfl ⟨b, s, b11, b15⟩)
  · exact .inl (ok.way k86t k86tT (called H ha) (k.set (by decide) _) rfl rfl (q0 false rfl (dF z)) off_nil rfl ⟨b, s, rfl, b15⟩)
/-- The flag, to see whether a wake was lost. -/
theorem c90 (ok : C.Ok) (h : C.F 90 m) : insAt C.code C.base m = some (.ldr 12 11 0) ∧ (C.To 98 (exec (.ldr 12 11 0) m) ∨ C.To 68 (exec (.ldr 12 11 0) m)) := by
  obtain ⟨R, H, k, b, b31, b11, b15⟩ := h
  have t := ldT (R := R) b.2
  by_cases z : (Ex.ld (.mem 0) (.x 11) 8).w (Vl.at C.P C.z m.mem R) = 0
  · have q := ok.cut k90f k90fT H k rfl rfl rfl rfl (q0 true rfl (dT z)) (offT ok 98 off_nil) rfl ⟨b, b31, congrArg (· + (78056 : UInt64)) t, congrArg (· + (77824 : UInt64)) t⟩
    exact ⟨q.1, .inl q.2⟩
  · have q := ok.cut k90t k90tT H k rfl rfl rfl rfl (q0 false rfl (dF z)) off_nil rfl ⟨b, b31, rfl, b15⟩
    exact ⟨q.1, .inr q.2⟩
/-- It was: one more. -/
theorem c98 (ok : C.Ok) (h : C.F 98 m) : insAt C.code C.base m = some (.ldaxr 1 0) ∧ C.To 100 (exec (.ldaxr 1 0) m) := by
  obtain ⟨R, H, k, b, b31, b0, b15⟩ := h
  exact ok.cut k98 k98T H k rfl rfl rfl rfl nofun off_nil rfl ⟨b, b31, b0, b15⟩
theorem c100 (ok : C.Ok) (h : C.F 100 m) : insAt C.code C.base m = some (.stlxr 3 1 0) ∧ C.To 68 (exec (.stlxr 3 1 0) m) ∧ C.To 98 (m.stfail 3) := by
  obtain ⟨R, H, k, b, b31, b0, b15⟩ := h
  have q := ok.cut k100 k100T H k rfl rfl rfl rfl nofun off_nil (wm (j := 18) b0) ⟨ok.mb _ b (by decide) (by decide) (by decide), b31, rfl, b15⟩
  exact ⟨q.1, q.2, ok.way k101t k101tT (failed H (by decide)) (k.set (by decide) 1) rfl rfl (q0 (u := 1) false rfl (by decide)) off_nil rfl ⟨b, b31, b0, b15⟩⟩
/-- One less waits. -/
theorem c109 (ok : C.Ok) (h : C.F 109 m) : insAt C.code C.base m = some (.ldaxr 1 0) ∧ C.To 111 (exec (.ldaxr 1 0) m) := by
  obtain ⟨R, H, k, b, b31, b0⟩ := h
  exact ok.cut k109 k109T H k rfl rfl rfl rfl nofun off_nil rfl ⟨b, b31, b0⟩
theorem c111 (ok : C.Ok) (h : C.F 111 m) : insAt C.code C.base m = some (.stlxr 3 1 0) ∧ C.To 115 (exec (.stlxr 3 1 0) m) ∧ C.To 109 (m.stfail 3) := by
  obtain ⟨R, H, k, b, b31, b0⟩ := h
  have q := ok.cut k111 k111T H k rfl rfl rfl rfl nofun off_nil (wm (j := 16) b0) ⟨ok.mb _ b (by decide) (by decide) (by decide), b31, rfl⟩
  exact ⟨q.1, q.2, ok.way k112t k112tT (failed H (by decide)) (k.set (by decide) 1) rfl rfl (q0 (u := 1) false rfl (by decide)) off_nil rfl ⟨b, b31, b0⟩⟩
/-- It says RUNNING. -/
theorem c115 (ok : C.Ok) (h : C.F 115 m) : insAt C.code C.base m = some (.str 16 14 104) ∧ C.To 119 (exec (.str 16 14 104) m) := by
  obtain ⟨R, H, k, b, b31, b16⟩ := h
  have e14 : (Ex.add (.x 14) (.k 104)).w (Vl.at C.P C.z m.mem R) = C.w 2 := congrArg (· + (104 : UInt64)) (k 14 (by decide))
  have n5 : (Ex.x 31).w (Vl.at C.P C.z m.mem R) = C.w 5 := b31
  have n6 : (Ex.add (.x 31) (.k 8)).w (Vl.at C.P C.z m.mem R) = C.w 6 := (congrArg (· + (8 : UInt64)) b31).trans sp6
  have n7 : (Ex.add (.x 31) (.k 16)).w (Vl.at C.P C.z m.mem R) = C.w 7 := (congrArg (· + (16 : UInt64)) b31).trans sp7
  have n8 : (Ex.add (.x 31) (.k 24)).w (Vl.at C.P C.z m.mem R) = C.w 8 := (congrArg (· + (24 : UInt64)) b31).trans sp8
  have dj : ∀ {i j : Nat}, i < 19 → j < 19 → i ≠ j → ∀ {e f : Ex}, e.w (Vl.at C.P C.z m.mem R) = C.w i → f.w (Vl.at C.P C.z m.mem R) = C.w j → (Cn.dj e 8 f 8).holds (Vl.at C.P C.z m.mem R) := fun h1 h2 h3 _ _ h4 h5 =>
    c_dj (congrArg UInt64.toNat h4) (congrArg UInt64.toNat h5) (ok.ln _ h1) (ok.ln _ h2) (ok.ap _ h1 _ h2 h3)
  have o : ∀ {i : Nat}, i < 14 → i ≠ 2 → ∀ {e : Ex} {l : List (Ex × Nat)}, e.w (Vl.at C.P C.z m.mem R) = C.w i → OffE (C.D (ph 119)) (Vl.at C.P C.z m.mem R) l → OffE (C.D (ph 119)) (Vl.at C.P C.z m.mem R) ((e, 8) :: l) := fun h1 h2 _ _ h3 h4 =>
    off_w h3 (ok.nD (by decide) h1 h2) h4
  refine ok.cut k115 k115T H k rfl rfl rfl rfl
    (al_mem (dj (i := 5) (j := 2) (by decide) (by decide) (by decide) n5 e14) (al_mem (dj (i := 6) (j := 2) (by decide) (by decide) (by decide) n6 e14) (al_mem (dj (i := 7) (j := 2) (by decide) (by decide) (by decide) n7 e14)
      (al_mem (dj (i := 8) (j := 2) (by decide) (by decide) (by decide) n8 e14) nofun))))
    (o (i := 5) (by decide) (by decide) n5 (o (i := 6) (by decide) (by decide) n6 (o (i := 7) (by decide) (by decide) n7 (o (i := 8) (by decide) (by decide) n8 off_nil)))) (wm (j := 2) e14) ?_
  have r : ∀ {i : Nat}, i < 19 → i ≠ 2 → ∀ {e : Ex}, e.w (Vl.at C.P C.z m.mem R) = C.w i → (Ex.ld (.mem 0) e 8).w (Vl.at C.P C.z m.mem R) = read64 (write64 m.mem (C.w 2) ((Ex.x 16).w (Vl.at C.P C.z m.mem R))) (C.w i) := fun h1 h2 _ h3 => by
    rw [ok.rd h1 (by decide) h2, Ex.w_ld, h3, readZ_8]; rfl
  exact ⟨(ok.rd (by decide) (by decide) (by decide) _).trans b.1, (congrArg (· + (32 : UInt64)) b31).trans spR, r (i := 7) (by decide) (by decide) n7, r (i := 8) (by decide) (by decide) n8, r (i := 5) (by decide) (by decide) n5, r (i := 6) (by decide) (by decide) n6⟩
end
end Pk
end A64proof.Gcr
