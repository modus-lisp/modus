import A64proof.Check
import A64proof.Proofs.Instance6

/-!
# A concrete run through two thunks

Function 0 puts the address of thunk A in a linkage cell and that of thunk B in A's cache, and calls through the cell.  A goes to B; B's cache is empty, so
B writes its name's index, 42, in the thread's window and goes to function 1, which returns what is there.  `thunks_run` has no hypothesis left.
-/
namespace A64proof
namespace DemoK
open Mvmproof
open Demo (env m0 s0 K0 back entry win0 cell cell_o)
open DemoC (can canS fits)

/-- Where the thunks are. -/
def tA : Nat := 160
def tB : Nat := 184
def aA : UInt64 := UInt64.ofNat (Demo.base + 4 * tA)
def aB : UInt64 := UInt64.ofNat (Demo.base + 4 * tB)
def chA : UInt64 := aA + 88
def chB : UInt64 := aB + 88
def ix : UInt64 := Demo.fs + idxA
def b0 : Array Ins := #[.op (.li 0 cell), .op (.li 1 aA), .op (.store 0 1 3), .op (.li 0 chA), .op (.li 1 aB), .op (.store 0 1 3), .callC cell, .ret]
def b1 : Array Ins := #[.op (.li 0 ix), .op (.load 16 0 2), .ret]

def e0 : Nat := Demo.e0
def adr0 : Array Nat := DemoC.entN 1 (by decide) e0 b0
def e1 : Nat := e0 + 64
def adr1 : Array Nat := DemoC.entN 0 (by decide) e1 b1
def code : Array UInt32 := (Demo.padTo tB (Demo.padTo tA (Demo.padTo e1 (Demo.padTo e0 [] ++ DemoC.fnWords 1 (by decide) adr0 b0) ++ DemoC.fnWords 0 (by decide) adr1 b1) ++
  thunkT true 7 (Demo.base + 4 * e1)) ++ thunkT true 42 (Demo.base + 4 * e1)).toArray
def img : Img := { code := code, base := Demo.base, fns := #[⟨1, e0, e0, b0, adr0, #[]⟩, ⟨0, e1, e1, b1, adr1, #[]⟩], thks := #[(tA, ⟨true, 7, 1⟩), (tB, ⟨true, 42, 1⟩)] }
theorem placed : Placed img.prog img.code.toList img.base img.ent img.obj img.adr img.cch := Img.placedB_sound (by decide +kernel)

/-! ## The bytecode's run -/

/-- Below the stack and outside the program's tables. -/
theorem low_o {a : UInt64} {n : Nat} (h1 : a.toNat + n ≤ 0x10000000) (i : Nat) (hi : i < n) : env.O (a + i.toUInt64) := by
  have e : (a + i.toUInt64).toNat = a.toNat + i := by
    rw [toNat_add, show i.toUInt64.toNat = i by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega]; omega
  refine ⟨.inl (by show _ < 0x40000000; omega), fun h' => ?_⟩
  rcases h' with h' | h'
  · have := Demo.cfg_lt h'; omega
  · have := Demo.win_lt h'; omega

theorem ix_o (i : Nat) (hi : i < 4) : env.O (ix + i.toUInt64) := by
  have e : (ix + i.toUInt64).toNat = 0x90000178 + i := by
    rw [toNat_add, show ix.toNat = 0x90000178 by decide, show i.toUInt64.toNat = i by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega]; omega
  refine ⟨.inr (by show 0x40100000 ≤ _; omega), fun h' => ?_⟩
  rcases h' with h' | h'
  · have := Demo.cfg_lt h'; omega
  · rw [hw_iff, hs_iff, toNat_sub, show Demo.fs.toNat = 0x80000000 from rfl] at h'; omega

/-- The memory at the call. -/
def M : Nat → UInt8 := writeN (writeN (fun _ => 0) cell aA 8) chA aB 8

theorem thru {t : UInt64} (ht : t = Demo.fs) {N : Nat → UInt8} (hN : N = M) : Thru env img.prog t N (readZ N cell 8 + 3) 1 (writeN M ix 42 4) := by
  subst ht hN
  have h1 : readZ M cell 8 + 3 = aA + 3 := by decide +kernel
  have h2 : readZ M (thkC (aA + 3)) 8 + 3 = aB + 3 := by decide +kernel
  rw [h1]
  refine .hit (T := ⟨true, 7, 1⟩) (by decide +kernel) rfl (low_o (by decide +kernel)) (by decide +kernel) ?_
  rw [h2]
  exact .miss (T := ⟨true, 42, 1⟩) (by decide +kernel) (fun _ => ⟨low_o (by decide +kernel), by decide +kernel⟩) ix_o

theorem run1 {z : Nat} {B : Act} {K : Nat → Bool} (h0 : B.stack = []) (hz : 1000 ≤ z) (h : B.hd = B.hd0) :
    Runs env img.prog 1 0 z B K (.ret ((B.s.set 0 ix).set 16 (readZ B.s.mem ix 4)) (kAfter (.load 16 0 2) (kAfter (.li 0 ix) K)) B.w) := by
  have hf : Fits 0 B.stack.length z := by rw [h0]; exact fits (by decide) (by decide) hz
  refine .op (F := ⟨0, b1.toList⟩) (o := .li 0 ix) rfl hf rfl (can (show okReg 0 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl nofun <|
    .op (F := ⟨0, b1.toList⟩) (o := .load 16 0 2) rfl hf rfl ⟨show okReg 16 ∧ okReg 0 ∧ 2 < 4 by decide, by decide, by simp [uses, kAfter, kdef, defs, kO, aliasMov, kill], ?_, by simp [Mvmproof.writes],
      by simp [InAlloc], by simp [InCheck]⟩ rfl nofun (.ret (F := ⟨0, b1.toList⟩) rfl hf rfl h)
  simp only [Mvmproof.reads, List.mem_singleton]
  rintro p rfl i hi
  exact ix_o i (by simpa using hi)

theorem run0 : ∃ r Kr, Runs env img.prog 0 0 0x100000 (start s0 [] none 0 0 []) K0 (.ret r Kr []) ∧ r.reg 16 = 42 ∧ Kr 16 = false := by
  have hf : Fits 1 0 0x100000 := fits (by decide) (by decide) (by decide)
  have st : ∀ {K : Nat → Bool} {s : S}, (K 0 = false ∧ K 1 = false) → s.reg 0 = chA → Can env K s (.store 0 1 3) := fun h2 h =>
    ⟨show okReg 0 ∧ okReg 1 ∧ 3 < 4 by decide, by decide, by simp [uses, h2], by simp [Mvmproof.reads], by
      simp only [Mvmproof.writes, List.mem_singleton]; rintro p rfl i hi; dsimp only at hi ⊢; rw [h]; exact low_o (n := 8) (by decide +kernel) i (by simpa using hi), by simp [InAlloc], by simp [InCheck]⟩
  refine ⟨_, _,
    .op (F := ⟨1, b0.toList⟩) (o := .li 0 cell) rfl hf rfl (can (show okReg 0 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl nofun <|
    .op (F := ⟨1, b0.toList⟩) (o := .li 1 aA) rfl hf rfl (can (show okReg 1 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl nofun <|
    .op (F := ⟨1, b0.toList⟩) (o := .store 0 1 3) rfl hf rfl (canS ⟨by decide, by decide⟩ rfl) rfl nofun <|
    .op (F := ⟨1, b0.toList⟩) (o := .li 0 chA) rfl hf rfl (can (show okReg 0 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl nofun <|
    .op (F := ⟨1, b0.toList⟩) (o := .li 1 aB) rfl hf rfl (can (show okReg 1 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl nofun <|
    .op (F := ⟨1, b0.toList⟩) (o := .store 0 1 3) rfl hf rfl (st ⟨by decide, by decide⟩ rfl) rfl nofun <|
    .callInd (gs := []) (F := ⟨1, b0.toList⟩) (i := .callC cell) (g := 1) (N := writeN M ix 42 4) rfl hf rfl ⟨fun i h => cell_o i h, thru rfl rfl⟩ (run1 rfl (by decide) rfl) <|
    .ret (F := ⟨1, b0.toList⟩) rfl hf rfl rfl, ?_, ?_⟩
  · decide +kernel
  · decide

theorem pc0 : img.prog.pad 0 = none ∧ m0.pc.toNat = img.base + 4 * img.ent 0 ∨ m0.pc.toNat = img.base + 4 * img.obj 0 := .inl (by decide +kernel)

/-- **A concrete run, with nothing assumed**: 42 in x0. -/
theorem thunks_run : GoesK env.kern img.code.toList img.base m0 [] (fun m' _ => m'.pc = back ∧ m'.sp = m0.sp ∧ m'.reg 0 = 42) := by
  obtain ⟨r, Kr, h, h1, h2⟩ := run0
  exact (function_returns placed (F := ⟨1, b0.toList⟩) rfl h pc0 entry Demo.sp0 (L := [⟨0, 0, 0⟩]) (l := []) rfl win0 rfl trivial).mono
    fun m' l' h => ⟨h.1, h.2.1, (h.2.2.2.1 16 0 rfl (by decide) h2).trans h1⟩

end DemoK
end A64proof
