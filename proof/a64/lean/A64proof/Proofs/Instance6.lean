import A64proof.Check
import A64proof.Proofs.Instance

/-!
# A concrete run with calls through a linkage cell

Function 0 stores the address of function 1 in the cell, calls through it, keeps the result, stores the address of function 2 in the same cell and calls
again, with the same words.  The second call goes to function 2: this is what redefining a function does.  `cells_run` has no hypothesis left.
-/
namespace A64proof
namespace DemoC
open Mvmproof
open Demo (env m0 s0 K0 back entry win0 cell cell_o)

def w1 : UInt64 := UInt64.ofNat (Demo.base + 4 * (Demo.e0 + 48))
def w2 : UInt64 := UInt64.ofNat (Demo.base + 4 * (Demo.e0 + 80))
def b0 : Array Ins := #[.op (.li 0 cell), .op (.li 1 w1), .op (.store 0 1 3), .callC cell, .fr (.slotSet 0 16),
  .op (.li 0 cell), .op (.li 1 w2), .op (.store 0 1 3), .callC cell, .fr (.slotRef 1 0), .op (.add 16 16 1), .ret]
def b1 : Array Ins := #[.op (.li 16 40), .ret]
def b2 : Array Ins := #[.op (.li 16 2), .ret]

def words [Loc] (a : Nat) : Ins → List UInt32
  | .callC x => callCT (((x.toNat / 4096 : Nat) : Int) - ((Demo.base + 4 * a) / 4096 : Nat)) x.toNat
  | i => Demo.words (fun _ => 0) (fun _ => 0) 0 0 a i

def starts [Loc] : Nat → List Ins → List Nat
  | a, [] => [a]
  | a, i :: l => a :: starts (a + (words 0 i).length) l
def entN (n : Nat) (h : n ≤ 256) (a : Nat) (b : Array Ins) : Array Nat := letI := Loc.of n h; (starts (a + prologueT.length) b.toList).toArray
def e0 : Nat := Demo.e0
def adr0 : Array Nat := entN 1 (by decide) e0 b0
def e1 : Nat := e0 + 48
def adr1 : Array Nat := entN 0 (by decide) e1 b1
def e2 : Nat := e0 + 80
def adr2 : Array Nat := entN 0 (by decide) e2 b2
def fnWords (n : Nat) (h : n ≤ 256) (adr : Array Nat) (b : Array Ins) : List UInt32 :=
  letI := Loc.of n h
  prologueT ++ (List.range b.size).flatMap fun i => words (adr.getD i 0) (b.getD i .ret)
def code : Array UInt32 := (Demo.padTo e2 (Demo.padTo e1 (Demo.padTo e0 [] ++ fnWords 1 (by decide) adr0 b0) ++
  fnWords 0 (by decide) adr1 b1) ++ fnWords 0 (by decide) adr2 b2).toArray
def img : Img := { code := code, base := Demo.base, fns := #[⟨1, e0, e0, b0, adr0, #[]⟩, ⟨0, e1, e1, b1, adr1, #[]⟩, ⟨0, e2, e2, b2, adr2, #[]⟩] }
theorem placed : Placed img.prog img.code.toList img.base img.ent img.obj img.adr img.cch := Img.placedB_sound (by decide +kernel)

/-! ## The bytecode's run -/

theorem can {K : Nat → Bool} {o : Op} {s : S} (h : o.ok) (h1 : Covered o = true) (h2 : ∀ v ∈ uses o, K v = false) (h3 : Mvmproof.reads s o = []) (h4 : Mvmproof.writes s o = [])
    (h5 : InAlloc o = false) (h6 : InCheck o = false) : Can env K s o :=
  ⟨h, h1, h2, by simp [h3], by simp [h4], by simp [h5], by simp [h6]⟩
theorem canS {K : Nat → Bool} {s : S} (h2 : K 0 = false ∧ K 1 = false) (h : s.reg 0 = cell) : Can env K s (.store 0 1 3) :=
  ⟨show okReg 0 ∧ okReg 1 ∧ 3 < 4 by decide, by decide, by simp [uses, h2], by simp [Mvmproof.reads], by
    simp only [Mvmproof.writes, List.mem_singleton]; rintro p rfl i hi; dsimp only at hi ⊢; rw [h]; exact cell_o i (by simpa using hi), by simp [InAlloc], by simp [InCheck]⟩

theorem fits {n l z : Nat} (hn : n ≤ 1) (hl : l ≤ 1) (hz : 1000 ≤ z) : Fits n l z := by unfold Fits localsOf; omega

theorem run1 {z : Nat} {B : Act} {K : Nat → Bool} (h0 : B.stack = []) (hz : 1000 ≤ z) (h : B.hd = B.hd0) :
    Runs env img.prog 1 0 z B K (.ret (B.s.set 16 40) (kAfter (.li 16 40) K) B.w) := by
  have hf : Fits 0 B.stack.length z := by rw [h0]; exact fits (by decide) (by decide) hz
  exact .op (F := ⟨0, b1.toList⟩) (o := .li 16 40) rfl hf rfl (can (show okReg 16 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl nofun
    (.ret (F := ⟨0, b1.toList⟩) rfl hf rfl h)
theorem run2 {z : Nat} {B : Act} {K : Nat → Bool} (h0 : B.stack = []) (hz : 1000 ≤ z) (h : B.hd = B.hd0) :
    Runs env img.prog 2 0 z B K (.ret (B.s.set 16 2) (kAfter (.li 16 2) K) B.w) := by
  have hf : Fits 0 B.stack.length z := by rw [h0]; exact fits (by decide) (by decide) hz
  exact .op (F := ⟨0, b2.toList⟩) (o := .li 16 2) rfl hf rfl (can (show okReg 16 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl nofun
    (.ret (F := ⟨0, b2.toList⟩) rfl hf rfl h)

theorem run0 : ∃ r Kr, Runs env img.prog 0 0 0x100000 (start s0 [] none 0 0 []) K0 (.ret r Kr []) ∧ r.reg 16 = 42 ∧ Kr 16 = false := by
  have hf : Fits 1 0 0x100000 := fits (by decide) (by decide) (by decide)
  refine ⟨_, _,
    .op (F := ⟨1, b0.toList⟩) (o := .li 0 cell) rfl hf rfl (can (show okReg 0 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl nofun <|
    .op (F := ⟨1, b0.toList⟩) (o := .li 1 w1) rfl hf rfl (can (show okReg 1 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl nofun <|
    .op (F := ⟨1, b0.toList⟩) (o := .store 0 1 3) rfl hf rfl (canS ⟨by decide, by decide⟩ rfl) rfl nofun <|
    .callInd (gs := []) (F := ⟨1, b0.toList⟩) (i := .callC cell) (g := 1) rfl hf rfl ⟨fun i h => cell_o i h, .fn (by decide +kernel)⟩ (run1 rfl (by decide) rfl) <|
    .fr (F := ⟨1, b0.toList⟩) (o := .slotSet 0 16) rfl hf rfl (show okReg 16 by decide) (by decide) rfl <|
    .op (F := ⟨1, b0.toList⟩) (o := .li 0 cell) rfl hf rfl (can (show okReg 0 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl nofun <|
    .op (F := ⟨1, b0.toList⟩) (o := .li 1 w2) rfl hf rfl (can (show okReg 1 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl nofun <|
    .op (F := ⟨1, b0.toList⟩) (o := .store 0 1 3) rfl hf rfl (canS ⟨by decide, by decide⟩ rfl) rfl nofun <|
    .callInd (gs := []) (F := ⟨1, b0.toList⟩) (i := .callC cell) (g := 2) rfl hf rfl ⟨fun i h => cell_o i h, .fn (by decide +kernel)⟩ (run2 rfl (by decide) rfl) <|
    .fr (F := ⟨1, b0.toList⟩) (o := .slotRef 1 0) rfl hf rfl (show okReg 1 by decide) nofun rfl <|
    .op (F := ⟨1, b0.toList⟩) (o := .add 16 16 1) rfl hf rfl (can (show okReg 16 ∧ okReg 16 ∧ okReg 1 by decide) (by decide) (by decide) rfl rfl rfl rfl) rfl nofun <|
    .ret (F := ⟨1, b0.toList⟩) rfl hf rfl rfl, ?_, ?_⟩
  · decide +kernel
  · decide

theorem pc0 : img.prog.pad 0 = none ∧ m0.pc.toNat = img.base + 4 * img.ent 0 ∨ m0.pc.toNat = img.base + 4 * img.obj 0 := .inl (by decide +kernel)

/-- **A concrete run, with nothing assumed**: 42 in x0. -/
theorem cells_run : GoesK env.kern img.code.toList img.base m0 [] (fun m' _ => m'.pc = back ∧ m'.sp = m0.sp ∧ m'.reg 0 = 42) := by
  obtain ⟨r, Kr, h, h1, h2⟩ := run0
  exact (function_returns placed (F := ⟨1, b0.toList⟩) rfl h pc0 entry Demo.sp0 (L := [⟨0, 0, 0⟩]) (l := []) rfl win0 rfl trivial).mono
    fun m' l' h => ⟨h.1, h.2.1, (h.2.2.2.1 16 0 rfl (by decide) h2).trans h1⟩

end DemoC
end A64proof
