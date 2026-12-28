import A64proof.Proofs.Instance9

/-!
# A concrete call of a function that was defined again

Function 1's call pad is patched.  Function 0 puts the address of a thunk in the pad, as `%kernel-patch-pad` does, and calls function 1.  The call goes through
the pad to the thunk, whose cache is empty; the thunk writes its name's index, 42, and goes to function 2, the new definition.  Function 1's own body, which
returns 7, does not run.  `pad_run` has no hypothesis left.
-/
namespace A64proof
namespace DemoP
open Mvmproof
open Demo (env m0 s0 K0 back entry win0)
open DemoC (can canS fits)
open DemoK (ix ix_o low_o)

def e0 : Nat := Demo.e0
def o1 : Nat := e0 + 64
def e2 : Nat := e0 + 96
def tB : Nat := 184
def aB : UInt64 := UInt64.ofNat (Demo.base + 4 * tB)
def chB : UInt64 := aB + 88
/-- The last two words of function 1's pad. -/
def q1 : UInt64 := UInt64.ofNat (Demo.base + 4 * (o1 - 4) + 8)

def b0 : Array Ins := #[.op (.li 0 q1), .op (.li 1 aB), .op (.store 0 1 3), .call 1, .ret]
def b1 : Array Ins := #[.op (.li 16 7), .ret]
def b2 : Array Ins := #[.op (.li 0 ix), .op (.load 16 0 2), .ret]
/-- Every call's displacement comes from `ent`. -/
def ent0 : Nat → Nat := fun g => if g = 1 then o1 - 4 else if g = 2 then e2 else e0
def words [Loc] (a : Nat) : Ins → List UInt32
  | .op o => emit o
  | .call g => [eBl ((ent0 g : Int) - a)]
  | .ret => retT
  | _ => []
def fnWords (n : Nat) (h : n ≤ 256) (adr : Array Nat) (b : Array Ins) : List UInt32 :=
  letI := Loc.of n h
  prologueT ++ (List.range b.size).flatMap fun i => words (adr.getD i 0) (b.getD i .ret)
def starts [Loc] : Nat → List Ins → List Nat
  | a, [] => [a]
  | a, i :: l => a :: starts (a + (words 0 i).length) l
def ent' (n : Nat) (h : n ≤ 256) (a : Nat) (b : Array Ins) : Array Nat := letI := Loc.of n h; (starts (a + prologueT.length) b.toList).toArray
def adr0 : Array Nat := ent' 1 (by decide) e0 b0
def adr1 : Array Nat := ent' 0 (by decide) o1 b1
def adr2 : Array Nat := ent' 0 (by decide) e2 b2

def code : Array UInt32 := (Demo.padTo tB (Demo.padTo e2 (Demo.padTo (o1 - 4) (Demo.padTo e0 [] ++ fnWords 1 (by decide) adr0 b0) ++ patchT ++ [0, 0] ++
  fnWords 0 (by decide) adr1 b1) ++ fnWords 0 (by decide) adr2 b2) ++ thunkT true 42 (Demo.base + 4 * e2)).toArray
def img : Img := { code := code, base := Demo.base, fns := #[⟨1, e0, e0, b0, adr0, #[]⟩, ⟨0, o1 - 4, o1, b1, adr1, #[]⟩, ⟨0, e2, e2, b2, adr2, #[]⟩], thks := #[(tB, ⟨true, 42, 2⟩)], reds := #[1] }
theorem placed : Placed img.prog img.code.toList img.base img.ent img.obj img.adr img.cch := Img.placedB_sound (by decide +kernel)

/-! ## The bytecode's run -/

/-- The memory at the call. -/
def M : Nat → UInt8 := writeN (fun _ => 0) q1 aB 8

theorem red {t : UInt64} (ht : t = Demo.fs) {s : S} (hs : s.mem = M) : Red env img.prog t s 1 2 (writeN M ix 42 4) := by
  subst ht
  refine ⟨q1, by decide +kernel, low_o (by decide +kernel), ?_⟩
  rw [hs, show readZ M q1 8 + 3 = aB + 3 by decide +kernel]
  exact .miss (T := ⟨true, 42, 2⟩) (by decide +kernel) (fun _ => ⟨low_o (by decide +kernel), by decide +kernel⟩) ix_o

theorem run2 {z : Nat} {B : Act} {K : Nat → Bool} (h0 : B.stack = []) (hz : 1000 ≤ z) (h : B.hd = B.hd0) :
    Runs env img.prog 2 0 z B K (.ret ((B.s.set 0 ix).set 16 (readZ B.s.mem ix 4)) (kAfter (.load 16 0 2) (kAfter (.li 0 ix) K)) B.w) := by
  have hf : Fits 0 B.stack.length z := by rw [h0]; exact fits (by decide) (by decide) hz
  refine .op (F := ⟨0, b2.toList⟩) (o := .li 0 ix) rfl hf rfl (can (show okReg 0 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl nofun <|
    .op (F := ⟨0, b2.toList⟩) (o := .load 16 0 2) rfl hf rfl ⟨show okReg 16 ∧ okReg 0 ∧ 2 < 4 by decide, by decide, by simp [uses, kAfter, kdef, defs, kO, aliasMov, kill], ?_, by simp [Mvmproof.writes],
      by simp [InAlloc], by simp [InCheck]⟩ rfl nofun (.ret (F := ⟨0, b2.toList⟩) rfl hf rfl h)
  simp only [Mvmproof.reads, List.mem_singleton]
  rintro p rfl i hi
  exact ix_o i (by simpa using hi)

theorem run0 : ∃ r Kr, Runs env img.prog 0 0 0x100000 (start s0 [] none 0 0 []) K0 (.ret r Kr []) ∧ r.reg 16 = 42 ∧ Kr 16 = false := by
  have hf : Fits 1 0 0x100000 := fits (by decide) (by decide) (by decide)
  have st : ∀ {K : Nat → Bool} {s : S}, (K 0 = false ∧ K 1 = false) → s.reg 0 = q1 → Can env K s (.store 0 1 3) := fun h2 h =>
    ⟨show okReg 0 ∧ okReg 1 ∧ 3 < 4 by decide, by decide, by simp [uses, h2], by simp [Mvmproof.reads], by
      simp only [Mvmproof.writes, List.mem_singleton]; rintro p rfl i hi; dsimp only at hi ⊢; rw [h]; exact low_o (n := 8) (by decide +kernel) i (by simpa using hi), by simp [InAlloc], by simp [InCheck]⟩
  refine ⟨_, _,
    .op (F := ⟨1, b0.toList⟩) (o := .li 0 q1) rfl hf rfl (can (show okReg 0 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl nofun <|
    .op (F := ⟨1, b0.toList⟩) (o := .li 1 aB) rfl hf rfl (can (show okReg 1 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl nofun <|
    .op (F := ⟨1, b0.toList⟩) (o := .store 0 1 3) rfl hf rfl (st ⟨by decide, by decide⟩ rfl) rfl nofun <|
    .callInd (gs := []) (F := ⟨1, b0.toList⟩) (i := .call 1) (g := 2) (N := writeN M ix 42 4) rfl hf rfl (red rfl rfl) (run2 rfl (by decide) rfl) <|
    .ret (F := ⟨1, b0.toList⟩) rfl hf rfl rfl, ?_, ?_⟩
  · decide +kernel
  · decide

theorem pc0 : img.prog.pad 0 = none ∧ m0.pc.toNat = img.base + 4 * img.ent 0 ∨ m0.pc.toNat = img.base + 4 * img.obj 0 := .inl (by decide +kernel)

/-- **A concrete run, with nothing assumed**: 42 in x0, not the old definition's 7. -/
theorem pad_run : GoesK env.kern img.code.toList img.base m0 [] (fun m' _ => m'.pc = back ∧ m'.sp = m0.sp ∧ m'.reg 0 = 42) := by
  obtain ⟨r, Kr, h, h1, h2⟩ := run0
  exact (function_returns placed (F := ⟨1, b0.toList⟩) rfl h pc0 entry Demo.sp0 (L := [⟨0, 0, 0⟩]) (l := []) rfl win0 rfl trivial).mono
    fun m' l' h => ⟨h.1, h.2.1, (h.2.2.2.1 16 0 rfl (by decide) h2).trans h1⟩

end DemoP
end A64proof
