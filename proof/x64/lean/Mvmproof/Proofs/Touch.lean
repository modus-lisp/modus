import Mvmproof.Proofs.Blk
import Mvmproof.Proofs.Lane
import Mvmproof.Proofs.SymNat

/-!
# Code among other threads

`Oth`: the bytes that other threads may write meanwhile, and those they read.  `Tame i m`: the instruction does the same whatever others have written there, leaves it, and leaves what they read.  That follows from the places it reads and writes
(`Instr.io`, `tame_of`).  `Rch`: every run gets there, by such steps only.  `Rch.among`: so it gets there whatever the others write between its steps.  With no others (`Oth.none`, taken when none are in scope) `Rch` is `Reaches`.
-/
namespace Mvmproof
variable [Gca]

/-- What the other threads have to do with memory while this code runs. -/
class Oth where
  /-- what they may write: no step reads or writes it -/
  D : Nat → Prop
  /-- what they read: no step writes it -/
  R : Nat → Prop
  /-- words among `D` with a small number that is never 0, whatever they write: a step may ask whether one is 0 -/
  Z : UInt64 → Prop
  zD : ∀ a, Z a → ∀ i : Nat, i < 8 → D (a + i.toUInt64).toNat

/-- No others. -/
instance (priority := low) Oth.none : Oth := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ h => h.elim⟩

/-- Neither theirs to write nor theirs to read. -/
def Oth.Free [Oth] (y : Nat) : Prop := ¬ Oth.D y ∧ ¬ Oth.R y

/-- Memory that others leave behind: the words of `Z` are as said. -/
def Oth.Ok [Oth] (g : Nat → UInt8) : Prop := ∀ a, Oth.Z a → read64 g a ≠ 0 ∧ (read64 g a).toNat < 4

section
variable [Oth] {g g' M : Nat → UInt8}

open Classical in
/-- `M`, but what the others write is as in `g`. -/
noncomputable def lay (g M : Nat → UInt8) : Nat → UInt8 := fun x => if Oth.D x then g x else M x
theorem lay_in {x : Nat} (h : Oth.D x) : lay g M x = g x := by unfold lay; exact if_pos h
theorem lay_out {x : Nat} (h : ¬ Oth.D x) : lay g M x = M x := by unfold lay; exact if_neg h
theorem lay_self : lay M M = M := by funext x; unfold lay; split <;> rfl
theorem lay_lay : lay g' (lay g M) = lay g' M := by
  funext x; by_cases h : Oth.D x
  · rw [lay_in h, lay_in h]
  · rw [lay_out h, lay_out h, lay_out h]
/-- The words of `Z` are in what the others write. -/
theorem lay_z {a : UInt64} (h : Oth.Z a) : read64 (lay g M) a = read64 g a := read64_agree fun i hi => lay_in (Oth.zD a h i hi)
theorem lay_ok (h : Oth.Ok g) : Oth.Ok (lay g M) := fun a z => by rw [lay_z z]; exact h a z

/-- The machine `m`, but what the others write is as in `g`. -/
noncomputable def X.lay (m : X) (g : Nat → UInt8) : X := { m with mem := Mvmproof.lay g m.mem }
theorem X.lay_lay (m : X) : (m.lay g).lay g' = m.lay g' := by unfold X.lay; dsimp only; rw [Mvmproof.lay_lay]
theorem X.lay_self (m : X) : m.lay m.mem = m := by unfold X.lay; rw [Mvmproof.lay_self]

/-! ## Reads and writes elsewhere -/

/-- None of the `n` bytes at `a` is one of `P`. -/
def Nin (P : Nat → Prop) (p : UInt64 × Nat) : Prop := ∀ i : Nat, i < p.2 → ¬ P (p.1 + i.toUInt64).toNat

theorem readZ_lay {a : UInt64} {w : Nat} (h : Nin Oth.D (a, w)) : readZ (lay g M) a w = readZ M a w := readZ_congr fun i hi => lay_out (h i hi)
theorem read64_lay {a : UInt64} (h : Nin Oth.D (a, 8)) : read64 (lay g M) a = read64 M a := read64_agree fun i hi => lay_out (h i hi)
theorem writeN_nin {P : Nat → Prop} {a v : UInt64} {w : Nat} (h : Nin P (a, w)) {x : Nat} (hx : P x) : writeN M a v w x = M x := by
  by_cases l : x < 2 ^ 64
  · exact writeN_iff _ _ _ _ _ l fun i hi e => h i hi (by dsimp only; rw [e]; exact hx)
  · unfold writeN; exact if_neg fun c => l c.2
theorem writeN_lay {a v : UInt64} {w : Nat} (h : Nin Oth.D (a, w)) : writeN (lay g M) a v w = lay g (writeN M a v w) := by
  funext x
  by_cases c : Oth.D x
  · rw [writeN_nin h c, lay_in c, lay_in c]
  · rw [lay_out c]; exact writeN_eq _ _ _ (lay_out c)
/-- The low half of a word is in its first four bytes. -/
theorem read64_lo (M : Nat → UInt8) (a : UInt64) : (read64 M a).toUInt32.toNat = (readZ M a 4).toNat := by
  have h := readZ_44 M a
  have k : (readZ M a 4).toNat < 2 ^ 32 := by rw [← readZ_u32, UInt32.toNat_toUInt64]; exact UInt32.toNat_lt _
  rw [UInt64.toNat_toUInt32, ← readZ_8, h]; omega
theorem read64_lo_lay {a : UInt64} (h : Nin Oth.D (a, 4)) : (read64 (lay g M) a).toUInt32 = (read64 M a).toUInt32 := by
  rw [← UInt32.toNat_inj, read64_lo, read64_lo, readZ_lay h]
theorem write64_lay {a v : UInt64} (h : Nin Oth.D (a, 8)) : write64 (lay g M) a v = lay g (write64 M a v) := writeN_lay h

theorem nin_tail {P : Nat → Prop} {a : UInt64} {w n : Nat} (h : Nin P (a, w * (n + 1))) : Nin P (a, w) ∧ Nin P (a + UInt64.ofNat w, w * n) :=
  ⟨fun i hi => h i (by dsimp only at *; rw [Nat.mul_succ]; omega), fun i hi => by
    dsimp only at *
    rw [show a + UInt64.ofNat w + i.toUInt64 = a + (w + i).toUInt64 by show a + UInt64.ofNat w + UInt64.ofNat i = a + UInt64.ofNat (w + i); rw [UInt64.ofNat_add, UInt64.add_assoc]]
    exact h _ (by dsimp only; rw [Nat.mul_succ]; omega)⟩

theorem movsqUp_lay : ∀ (n : Nat) {M : Nat → UInt8} {d s : UInt64}, Nin Oth.D (s, 8 * n) → Nin Oth.D (d, 8 * n) → movsqUp (lay g M) d s n = lay g (movsqUp M d s n)
  | 0, _, _, _, _, _ => rfl
  | n + 1, M, d, s, hs, hd => by
    show movsqUp (write64 _ _ _) (d + 8) (s + 8) n = lay g (movsqUp (write64 _ _ _) (d + 8) (s + 8) n)
    rw [read64_lay (nin_tail hs).1, write64_lay (nin_tail hd).1]
    exact movsqUp_lay n (nin_tail hs).2 (nin_tail hd).2
theorem movsqUp_nin {P : Nat → Prop} : ∀ (n : Nat) {M : Nat → UInt8} {d s : UInt64}, Nin P (d, 8 * n) → ∀ {x}, P x → movsqUp M d s n x = M x
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, M, d, s, hd, x, hx => (movsqUp_nin n (nin_tail hd).2 hx).trans (writeN_nin (w := 8) (nin_tail hd).1 hx)
theorem stosUp_lay {v : UInt64} {w : Nat} : ∀ (n : Nat) {M : Nat → UInt8} {d : UInt64}, Nin Oth.D (d, w * n) → stosUp (lay g M) d v w n = lay g (stosUp M d v w n)
  | 0, _, _, _ => rfl
  | n + 1, M, d, hd => by
    show stosUp (writeN _ _ _ _) _ _ _ n = lay g (stosUp (writeN _ _ _ _) _ _ _ n)
    rw [writeN_lay (nin_tail hd).1]
    exact stosUp_lay n (nin_tail hd).2
theorem stosUp_nin {P : Nat → Prop} {v : UInt64} {w : Nat} : ∀ (n : Nat) {M : Nat → UInt8} {d : UInt64}, Nin P (d, w * n) → ∀ {x}, P x → stosUp M d v w n x = M x
  | 0, _, _, _, _, _ => rfl
  | n + 1, M, d, hd, x, hx => (stosUp_nin n (nin_tail hd).2 hx).trans (writeN_nin (nin_tail hd).1 hx)

/-! ## What an instruction reads and writes -/

/-- The places a form of the collector's reads, and those it writes. -/
def GI.io (m : X) : GI → List (UInt64 × Nat) × List (UInt64 × Nat)
  | .bt a r => ([(a.ea m + Sh.val .sar (m.reg r) 6 <<< 3, 8)], [])
  | .aluR _ _ a | .cmpI a _ => ([(a.ea m, 8)], [])
  | .rmw _ a _ | .incM a | .decM a | .cmpxchg a _ => ([(a.ea m, 8)], [(a.ea m, 8)])
  | .load w _ a => ([(a.ea m, w)], [])
  | .store w a _ | .storeI w a _ => ([], [(a.ea m, w)])
  | .testI32 .. | .cld => ([], [])
  | .pushI _ => ([], [(m.reg 4 - 8, 8)])
  | .movsq => ([(m.reg 6, 8 * (m.reg 1).toNat)], [(m.reg 7, 8 * (m.reg 1).toNat)])

/-- The same of an instruction; `none`: of this one it is not said. -/
def Instr.io (m : X) : Instr → Option (List (UInt64 × Nat) × List (UInt64 × Nat))
  | .movRR .. | .movImm .. | .movImm32 .. | .movImmZ .. | .xor32 .. | .alu .. | .aluImm .. | .test .. | .shImm .. | .leaX .. | .bts .. | .mfence | .jmp _ | .jcc .. => some ([], [])
  | .load _ b o => some ([(m.reg b + o, 8)], [])
  | .loadAbs _ a | .aluAbs _ _ a | .cmpAbs64 a _ => some ([(a, 8)], [])
  | .cmpAbs32 a _ => some ([(a, 4)], [])
  | .loadFsAbs _ a => some ([(m.fs + a, 8)], [])
  | .loadGsAbs _ a => some ([(m.gs + a, 8)], [])
  | .cmpMI b o _ => some ([(m.reg b + o, 8)], [])
  | .store b o _ | .storeI b o _ => some ([], [(m.reg b + o, 8)])
  | .storeAbsI a _ => some ([], [(a, 8)])
  | .storeFs w a _ => some ([], [(m.fs + a, w)])
  | .storeFsAbs a _ => some ([], [(m.fs + a, 8)])
  | .push _ | .call _ => some ([], [(m.reg 4 - 8, 8)])
  | .pop _ | .ret => some ([(m.reg 4, 8)], [])
  | .repStos w => some ([], [(m.reg 7, w * (m.reg 1).toNat)])
  | .gc i => some (i.io m)
  | _ => none

/-- Nothing that others write is read or written, nothing that they read is written. -/
def Apart (p : List (UInt64 × Nat) × List (UInt64 × Nat)) : Prop := (∀ q ∈ p.1, Nin Oth.D q) ∧ (∀ q ∈ p.2, Nin Oth.D q) ∧ ∀ q ∈ p.2, Nin Oth.R q

/-- **What the others do makes no difference to the instruction, nor it to them.** -/
def Tame (i : Instr) (m : X) : Prop := ∀ next m', Exec next i m m' →
  (∀ g, Oth.Ok g → Exec next i (m.lay g) (m'.lay g)) ∧ (∀ g, Oth.Ok g → ∀ m1, Exec next i (m.lay g) m1 → ∃ m2, Exec next i m m2 ∧ m1 = m2.lay g) ∧ ∀ y, Oth.D y ∨ Oth.R y → m'.mem y = m.mem y

theorem hd1 {α : Type} {P : α → Prop} {a : α} (h : ∀ q ∈ [a], P q) : P a := h _ List.mem_cons_self

theorem mk_eq {m m' : X} (h : m.rip = m'.rip ∧ m.reg = m'.reg ∧ m.zf = m'.zf ∧ m.sf = m'.sf ∧ m.cf = m'.cf ∧ m.of = m'.of ∧ m.mem = m'.mem ∧ m.fs = m'.fs ∧ m.gs = m'.gs ∧ m.xmm = m'.xmm) : m = m' := by
  cases m; cases m'; simp only at h; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; rfl

theorem Mo.ea_lay (a : Mo) (m : X) : a.ea (m.lay g) = a.ea m := rfl

theorem gi_lay {next : Nat} {z s o : Bool} (m : X) (i : GI) (h : Apart (i.io m)) : i.exec next z s o (m.lay g) = (i.exec next z s o m).lay g := by
  obtain ⟨h1, h2, -⟩ := h
  cases i with
  | bt a r => unfold GI.exec; dsimp only [Mo.ea_lay]; rw [show (m.lay g).mem = lay g m.mem from rfl, show (m.lay g).reg = m.reg from rfl, read64_lay (hd1 h1)]; rfl
  | aluR op d a => unfold GI.exec; dsimp only [Mo.ea_lay]; rw [show (m.lay g).mem = lay g m.mem from rfl, show (m.lay g).reg = m.reg from rfl, read64_lay (hd1 h1)]; rfl
  | cmpI a imm => unfold GI.exec; dsimp only [Mo.ea_lay]; rw [show (m.lay g).mem = lay g m.mem from rfl, read64_lay (hd1 h1)]; rfl
  | rmw op a r => unfold GI.exec; dsimp only [Mo.ea_lay]; rw [show (m.lay g).mem = lay g m.mem from rfl, show (m.lay g).reg = m.reg from rfl, read64_lay (hd1 h1), write64_lay (hd1 h2)]; rfl
  | incM a => unfold GI.exec; dsimp only [Mo.ea_lay]; rw [show (m.lay g).mem = lay g m.mem from rfl, read64_lay (hd1 h1), write64_lay (hd1 h2)]; rfl
  | decM a => unfold GI.exec; dsimp only [Mo.ea_lay]; rw [show (m.lay g).mem = lay g m.mem from rfl, read64_lay (hd1 h1), write64_lay (hd1 h2)]; rfl
  | cmpxchg a r =>
    unfold GI.exec; dsimp only [Mo.ea_lay]; rw [show (m.lay g).mem = lay g m.mem from rfl, show (m.lay g).reg = m.reg from rfl, read64_lay (hd1 h1), write64_lay (hd1 h2)]
    cases m.reg 0 == read64 m.mem (a.ea m) <;> rfl
  | load w d a => unfold GI.exec; dsimp only [Mo.ea_lay]; rw [show (m.lay g).mem = lay g m.mem from rfl, show (m.lay g).reg = m.reg from rfl, readZ_lay (hd1 h1)]; rfl
  | store w a r => unfold GI.exec; dsimp only [Mo.ea_lay]; rw [show (m.lay g).mem = lay g m.mem from rfl, show (m.lay g).reg = m.reg from rfl, writeN_lay (hd1 h2)]; rfl
  | storeI w a imm => unfold GI.exec; dsimp only [Mo.ea_lay]; rw [show (m.lay g).mem = lay g m.mem from rfl, writeN_lay (hd1 h2)]; rfl
  | testI32 d imm => rfl
  | cld => rfl
  | pushI imm => unfold GI.exec; dsimp only; rw [show (m.lay g).mem = lay g m.mem from rfl, show (m.lay g).reg = m.reg from rfl, write64_lay (hd1 h2)]; rfl
  | movsq => unfold GI.exec; dsimp only; rw [show (m.lay g).mem = lay g m.mem from rfl, show (m.lay g).reg = m.reg from rfl, movsqUp_lay _ (hd1 h1) (hd1 h2)]; rfl

theorem gi_keep {next : Nat} {z s o : Bool} (m : X) (i : GI) (h : Apart (i.io m)) {y : Nat} (hy : Oth.D y ∨ Oth.R y) : (i.exec next z s o m).mem y = m.mem y := by
  have h2 : ∀ q ∈ (i.io m).2, Nin (fun y => Oth.D y ∨ Oth.R y) q := fun q hq i hi c => c.elim (h.2.1 q hq i hi) (h.2.2 q hq i hi)
  cases i with
  | rmw op a r => exact writeN_nin (w := 8) (hd1 h2) hy
  | incM a => exact writeN_nin (w := 8) (hd1 h2) hy
  | decM a => exact writeN_nin (w := 8) (hd1 h2) hy
  | cmpxchg a r =>
    show (if m.reg 0 == read64 m.mem (a.ea m) then write64 m.mem (a.ea m) (m.reg r) else m.mem) y = _
    split
    · exact writeN_nin (w := 8) (hd1 h2) hy
    · rfl
  | store w a r => exact writeN_nin (hd1 h2) hy
  | storeI w a imm => exact writeN_nin (hd1 h2) hy
  | pushI imm => exact writeN_nin (w := 8) (hd1 h2) hy
  | movsq => exact movsqUp_nin _ (hd1 h2) hy
  | _ => rfl

/-- What an instruction does to a machine with other bytes where the others write. -/
theorem exec_lay {next : Nat} {i : Instr} {m m' : X} {p : List (UInt64 × Nat) × List (UInt64 × Nat)} (e : i.io m = some p) (h : Apart p) (x : Exec next i m m') : Exec next i (m.lay g) (m'.lay g) := by
  cases x <;> first
    | (cases e; done)
    | (cases e; constructor; done)
    | (cases e; constructor <;> assumption)
    | skip
  all_goals cases e
  all_goals obtain ⟨h1, h2, h3⟩ := h
  all_goals first
    | (rw [← read64_lay (g := g) (hd1 h1)]; constructor; done)
    | (rw [← read64_lay (g := g) (hd1 h1)]; constructor <;> assumption)
    | (unfold X.lay; dsimp only; first | rw [← write64_lay (hd1 h2)] | rw [← writeN_lay (hd1 h2)] | rw [← stosUp_lay _ (hd1 h2)]
       constructor <;> assumption)
    | skip
  case cmpAbs32 => unfold X.lay; dsimp only; rw [← read64_lo_lay (g := g) (hd1 h1)]; constructor
  case gc i z s o => rw [← gi_lay m i ⟨h1, h2, h3⟩]; exact .gc

/-- And what it leaves alone. -/
theorem exec_keep {next : Nat} {i : Instr} {m m' : X} {p : List (UInt64 × Nat) × List (UInt64 × Nat)} (e : i.io m = some p) (h : Apart p) (x : Exec next i m m') {y : Nat} (hy : Oth.D y ∨ Oth.R y) :
    m'.mem y = m.mem y := by
  have h2 : ∀ q ∈ p.2, Nin (fun y => Oth.D y ∨ Oth.R y) q := fun q hq i hi c => c.elim (h.2.1 q hq i hi) (h.2.2 q hq i hi)
  cases x <;> first
    | (cases e; done)
    | (cases e; rfl)
    | (cases e; exact writeN_nin (w := 8) (hd1 h2) hy)
    | (cases e; exact writeN_nin (hd1 h2) hy)
    | (cases e; exact stosUp_nin _ (hd1 h2) hy)
    | (cases e; exact gi_keep _ _ h hy)

theorem io_lay (i : Instr) (m : X) : i.io (m.lay g) = i.io m := by
  cases i <;> rfl

theorem X.ext_lay {m : X} (h : ∀ y, Oth.D y → m.mem y = g y) : m.lay g = m := by
  unfold X.lay
  have e : Mvmproof.lay g m.mem = m.mem := funext fun y => by
    by_cases c : Oth.D y
    · rw [lay_in c, h y c]
    · exact lay_out c
  rw [e]

theorem tame_of {i : Instr} {m : X} {p : List (UInt64 × Nat) × List (UInt64 × Nat)} (e : i.io m = some p) (h : Apart p) : Tame i m := fun next m' x =>
  ⟨fun g _ => exec_lay e h x, fun g _ m1 x1 => by
    have q := exec_lay (g := m.mem) ((io_lay i m).trans e) h x1
    rw [X.lay_lay, X.lay_self] at q
    refine ⟨_, q, ?_⟩
    rw [X.lay_lay]
    exact (X.ext_lay fun y hy => (exec_keep ((io_lay i m).trans e) h x1 (.inl hy)).trans (lay_in hy)).symm, fun _ hy => exec_keep e h x hy⟩

/-- The flags of a comparison with 0 do not tell small numbers apart. -/
theorem small_flags {v w : UInt64} (hv : v ≠ 0 ∧ v.toNat < 4) (hw : w ≠ 0 ∧ w.toNat < 4) : Alu.flags .cmp v 0 = Alu.flags .cmp w 0 := by
  have k : ∀ v : UInt64, v ≠ 0 ∧ v.toNat < 4 → v = 1 ∨ v = 2 ∨ v = 3 := fun v h => by
    have : v.toNat ≠ 0 := fun q => h.1 (UInt64.toNat_inj.mp q)
    rcases (by omega : v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3) with q | q | q
    · exact .inl (UInt64.toNat_inj.mp q)
    · exact .inr (.inl (UInt64.toNat_inj.mp q))
    · exact .inr (.inr (UInt64.toNat_inj.mp q))
  rcases k v hv with rfl | rfl | rfl <;> rcases k w hw with rfl | rfl | rfl <;> decide

/-- **To ask whether such a word is 0 is tame.** -/
theorem tame_z {b : Nat} {o : UInt64} {m : X} (hz : Oth.Z (m.reg b + o)) (ok : read64 m.mem (m.reg b + o) ≠ 0 ∧ (read64 m.mem (m.reg b + o)).toNat < 4) : Tame (.cmpMI b o 0) m := fun next m' x => by
  have f : ∀ {g : Nat → UInt8}, Oth.Ok g → ({ m.lay g with rip := next } : X).setFlags (Alu.flags .cmp (read64 (m.lay g).mem ((m.lay g).reg b + o)) (sx8 0)) =
      (({ m with rip := next } : X).setFlags (Alu.flags .cmp (read64 m.mem (m.reg b + o)) (sx8 0))).lay g := fun {g} hg => by
    rw [show (m.lay g).mem = lay g m.mem from rfl, show (m.lay g).reg = m.reg from rfl, lay_z hz, show sx8 0 = 0 from rfl, small_flags (hg _ hz) ok]; rfl
  cases x
  refine ⟨fun g hg => ?_, fun g hg m1 x1 => ?_, fun _ _ => rfl⟩
  · rw [← f hg]; exact .cmpMI
  · cases x1; exact ⟨_, .cmpMI, f hg⟩
end

/-! ## Runs -/
section
variable [Oth] {code : List UInt8} {base : Nat}

/-- Whatever is decoded at the machine's RIP is tame. -/
def TameAt (code : List UInt8) (base : Nat) (m : X) : Prop := ∀ i len, fetch m.rip (code.drop (m.rip - base)) = some (i, len) → Tame i m

/-- Every run from `m` reaches `P`, by tame steps. -/
inductive Rch (code : List UInt8) (base : Nat) (P : X → Prop) : X → Prop
  | done {m} : P m → Rch code base P m
  | step {m} : (∃ m', Step code base m m') → TameAt code base m → (∀ m', Step code base m m' → Rch code base P m') → Rch code base P m

/-- Every run from `m` reaches `P`, where before each step others put in `D` what they like (`Oth.Ok`). -/
inductive Among (code : List UInt8) (base : Nat) (P : X → Prop) : X → Prop
  | done {m} : P m → Among code base P m
  | step {m} : (∀ g, Oth.Ok g → ∃ m', Step code base (m.lay g) m') → (∀ g, Oth.Ok g → ∀ m', Step code base (m.lay g) m' → Among code base P m') → Among code base P m

variable {P Q : X → Prop} {m : X}

theorem Rch.reaches (h : Rch code base P m) : Reaches code base P m := by
  induction h with
  | done hp => exact .done hp
  | step he _ _ ih => exact .step he ih

theorem Rch.trans (h : Rch code base P m) (hq : ∀ m', P m' → Rch code base Q m') : Rch code base Q m := by
  induction h with
  | done hp => exact hq _ hp
  | step he t _ ih => exact .step he t ih

theorem Rch.mono (h : Rch code base P m) (hpq : ∀ m', P m' → Q m') : Rch code base Q m := h.trans fun m' hp => .done (hpq m' hp)

/-- What no step changes. -/
theorem Rch.keep {α : Type} {f : X → α} (hf : ∀ {m m' : X}, Step code base m m' → f m' = f m) (h : Rch code base P m) : Rch code base (fun m' => P m' ∧ f m' = f m) m := by
  induction h with
  | done hp => exact .done ⟨hp, rfl⟩
  | step he t _ ih => exact .step he t fun m' hs => (ih m' hs).mono fun _ ⟨hp, e⟩ => ⟨hp, e.trans (hf hs)⟩
theorem Rch.keepFs (h : Rch code base P m) : Rch code base (fun m' => P m' ∧ m'.fs = m.fs) m := h.keep Step.fs_eq
theorem Rch.keepX (h : Rch code base P m) : Rch code base (fun m' => P m' ∧ Same m m') m := by
  induction h with
  | done hp => exact .done ⟨hp, .rfl⟩
  | step he t _ ih => exact .step he t fun m' hs => (ih m' hs).mono fun _ ⟨hp, e⟩ => ⟨hp, e.next (let ⟨_, _, _, _, hx⟩ := hs; hx.same)⟩

theorem Rch.atF {r : Nat} {i : Instr} {len : Nat} (hr : m.rip = r) (hb : base ≤ r) (hd : fetch r (code.drop (r - base)) = some (i, len)) (ht : Tame i m) (hex : ∃ m', Exec (r + len) i m m')
    (h : ∀ m', Exec (r + len) i m m' → Rch code base P m') : Rch code base P m := by
  subst hr
  obtain ⟨m', hm⟩ := hex
  refine .step ⟨m', i, len, hb, hd, hm⟩ (fun i' len' hd' => by rw [hd] at hd'; cases hd'; exact ht) fun m'' ⟨i', len', _, hd', hm'⟩ => ?_
  rw [hd] at hd'; cases hd'
  exact h _ hm'

theorem Rch.sure {q : Prop} (h : Rch code base (fun m' => P m' ∨ q ∧ Q m') m) (n : ¬ q) : Rch code base P m := h.mono fun _ h => h.resolve_right fun c => n c.1

/-- What the others read stays, and so does what they write: they have to do that themselves. -/
theorem Rch.kept (h : Rch code base P m) : Rch code base (fun m' => P m' ∧ ∀ y, Oth.D y ∨ Oth.R y → m'.mem y = m.mem y) m := by
  induction h with
  | done hp => exact .done ⟨hp, fun _ _ => rfl⟩
  | step he t _ ih => exact .step he t fun m' hs => (ih m' hs).mono fun _ ⟨hp, e⟩ => ⟨hp, fun y hy => (e y hy).trans (let ⟨_, _, _, hd, hx⟩ := hs; (t _ _ hd _ _ hx).2.2 y hy)⟩

/-! ## Among others -/

theorem step_lay {m m' : X} {g : Nat → UInt8} (t : TameAt code base m) (hg : Oth.Ok g) (h : Step code base m m') : Step code base (m.lay g) (m'.lay g) :=
  let ⟨i, len, hb, hd, hx⟩ := h; ⟨i, len, hb, hd, (t i len hd _ _ hx).1 g hg⟩
theorem lay_step {m m' m1 : X} {g : Nat → UInt8} (t : TameAt code base m) (hg : Oth.Ok g) (h : Step code base m m') (h1 : Step code base (m.lay g) m1) : ∃ m2, Step code base m m2 ∧ m1 = m2.lay g := by
  obtain ⟨i, len, hb, hd, hx⟩ := h
  obtain ⟨i', len', _, hd', hx'⟩ := h1
  have hd' : fetch m.rip (code.drop (m.rip - base)) = some (i', len') := hd'
  rw [hd] at hd'; cases hd'
  obtain ⟨m2, h2, e⟩ := (t i len hd _ _ hx).2.1 g hg _ hx'
  exact ⟨m2, ⟨i, len, hb, hd, h2⟩, e⟩

/-- **What others write meanwhile can as well be written at the end.** -/
theorem Rch.among (h : Rch code base P m) : ∀ g, Oth.Ok g → Among code base (fun m' => ∃ m1 g, Oth.Ok g ∧ P m1 ∧ m' = m1.lay g) (m.lay g) := by
  induction h with
  | done hp => exact fun g hg => .done ⟨_, g, hg, hp, rfl⟩
  | step he t _ ih =>
    intro g _
    obtain ⟨m', hs⟩ := he
    refine .step (fun g' hg' => ⟨m'.lay g', ?_⟩) fun g' hg' m1 h1 => ?_
    · rw [X.lay_lay]; exact step_lay t hg' hs
    · rw [X.lay_lay] at h1
      obtain ⟨m2, h2, rfl⟩ := lay_step t hg' hs h1
      exact ih m2 h2 g' hg'
end

/-- With no others that is what every run does. -/
theorem _root_.Mvmproof.Reaches.rch {code : List UInt8} {base : Nat} {P : X → Prop} {m : X} (h : Reaches code base P m) : @Rch _ Oth.none code base P m := by
  have e : ∀ (g M : Nat → UInt8), @lay Oth.none g M = M := fun g M => funext fun x => @lay_out _ Oth.none g M x id
  have e' : ∀ (m : X) (g : Nat → UInt8), @X.lay Oth.none m g = m := fun m g => by unfold X.lay; rw [e]
  induction h with
  | done hp => exact @Rch.done _ Oth.none _ _ _ _ hp
  | step he _ ih =>
    refine @Rch.step _ Oth.none _ _ _ _ he (fun i len _ next m' x => ⟨fun g _ => ?_, fun g _ m1 x1 => ⟨m1, ?_, (e' _ _).symm⟩, fun _ hy => hy.elim (·.elim) (·.elim)⟩) ih
    · rw [e', e']; exact x
    · rwa [e'] at x1
end Mvmproof
