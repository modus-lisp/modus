import A64proof.Check
import A64proof.Proofs.Instance

/-!
# A concrete run with a constant read through the vector

The function writes the vector's tagged address in the root word and 42 in the vector's element 5000, then loads constant 5000 as code made at run time
does.  `const_run` has no hypothesis left.
-/
namespace A64proof
namespace DemoV
open Mvmproof
open Demo (env m0 s0 K0 back entry win0 cell fs cfg_lt win_lt)

def vec : UInt64 := cell + 0x109
def b0 : Array Ins := #[.op (.li 0 cell), .op (.li 1 vec), .op (.store 0 1 3), .op (.li 0 (vec + 40007)), .op (.li 1 42), .op (.store 0 1 3), .x (.constV 16 cell 5000), .ret]

def words [Loc] : Ins → List UInt32
  | .x o => emitX o
  | i => Demo.words (fun _ => 0) (fun _ => 0) 0 0 0 i
def starts [Loc] : Nat → List Ins → List Nat
  | a, [] => [a]
  | a, i :: l => a :: starts (a + (words i).length) l
def adr0 : Array Nat := letI := Loc.of 1 (by decide); (starts (Demo.e0 + prologueT.length) b0.toList).toArray
def code : Array UInt32 := letI := Loc.of 1 (by decide); (Demo.padTo Demo.e0 [] ++ prologueT ++ b0.toList.flatMap words).toArray
def img : Img := { code := code, base := Demo.base, fns := #[⟨1, Demo.e0, Demo.e0, b0, adr0, #[]⟩] }
theorem placed : Placed img.prog img.code.toList img.base img.ent img.obj img.adr img.cch := Img.placedB_sound (by decide +kernel)

theorem far_o {x : UInt64} (h1 : 0x50000000 ≤ x.toNat) (h2 : x.toNat < 0x60000000) : env.O x := by
  refine ⟨.inr (by show 0x40100000 ≤ _; omega), fun h' => ?_⟩
  rcases h' with h' | h'
  · have := cfg_lt h'; omega
  · have := win_lt h'; omega
theorem at_o {a : UInt64} (h1 : 0x50000000 ≤ a.toNat) (h2 : a.toNat < 0x50010000) (i : Nat) (h : i < 8) : env.O (a + i.toUInt64) := by
  have e : (a + i.toUInt64).toNat = a.toNat + i := by
    rw [toNat_add, show i.toUInt64.toNat = i by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega]; omega
  exact far_o (by omega) (by omega)

theorem can {K : Nat → Bool} {o : Op} {s : S} (h : o.ok) (h1 : Covered o = true) (h2 : ∀ v ∈ uses o, K v = false) (h3 : Mvmproof.reads s o = []) (h4 : Mvmproof.writes s o = [])
    (h5 : InAlloc o = false) (h6 : InCheck o = false) : Can env K s o :=
  ⟨h, h1, h2, by simp [h3], by simp [h4], by simp [h5], by simp [h6]⟩
theorem canS {K : Nat → Bool} {s : S} (h2 : K 0 = false ∧ K 1 = false) (h : 0x50000000 ≤ (s.reg 0).toNat ∧ (s.reg 0).toNat < 0x50010000) : Can env K s (.store 0 1 3) :=
  ⟨show okReg 0 ∧ okReg 1 ∧ 3 < 4 by decide, by decide, by simp [uses, h2], by simp [Mvmproof.reads], by
    simp only [Mvmproof.writes, List.mem_singleton]; rintro p rfl i hi; exact at_o h.1 h.2 i (by simpa using hi), by simp [InAlloc], by simp [InCheck]⟩

theorem run0 : ∃ r Kr, Runs env img.prog 0 0 0x100000 (start s0 [] none 0 0 []) K0 (.ret r Kr []) ∧ r.reg 16 = 42 ∧ Kr 16 = false := by
  have hf : Fits 1 0 0x100000 := by unfold Fits localsOf; omega
  have li : ∀ {K : Nat → Bool} {s : S} {d : Nat} {w : UInt64}, okReg d → Can env K s (.li d w) := fun h => can h rfl (by simp [uses]) rfl rfl rfl rfl
  refine ⟨_, _,
    .op (F := ⟨1, b0.toList⟩) (o := .li 0 cell) rfl hf rfl (li (by decide)) rfl nofun <|
    .op (F := ⟨1, b0.toList⟩) (o := .li 1 vec) rfl hf rfl (li (by decide)) rfl nofun <|
    .op (F := ⟨1, b0.toList⟩) (o := .store 0 1 3) rfl hf rfl (canS ⟨by decide, by decide⟩ (by decide +kernel)) rfl nofun <|
    .op (F := ⟨1, b0.toList⟩) (o := .li 0 (vec + 40007)) rfl hf rfl (li (by decide)) rfl nofun <|
    .op (F := ⟨1, b0.toList⟩) (o := .li 1 42) rfl hf rfl (li (by decide)) rfl nofun <|
    .op (F := ⟨1, b0.toList⟩) (o := .store 0 1 3) rfl hf rfl (canS ⟨by decide, by decide⟩ (by decide +kernel)) rfl nofun <|
    .x (F := ⟨1, b0.toList⟩) (o := .constV 16 cell 5000) rfl hf rfl ⟨by decide, by decide⟩ nofun nofun (fun i h => at_o (by decide +kernel) (by decide +kernel) i h)
      (fun i h => at_o (by decide +kernel) (by decide +kernel) i h) trivial <|
    .ret (F := ⟨1, b0.toList⟩) rfl hf rfl rfl, ?_, ?_⟩
  · decide +kernel
  · decide

theorem pc0 : img.prog.pad 0 = none ∧ m0.pc.toNat = img.base + 4 * img.ent 0 ∨ m0.pc.toNat = img.base + 4 * img.obj 0 := .inl (by decide +kernel)

/-- **A concrete run, with nothing assumed**: 42 in x0. -/
theorem const_run : GoesK env.kern img.code.toList img.base m0 [] (fun m' _ => m'.pc = back ∧ m'.sp = m0.sp ∧ m'.reg 0 = 42) := by
  obtain ⟨r, Kr, h, h1, h2⟩ := run0
  exact (function_returns placed (F := ⟨1, b0.toList⟩) rfl h pc0 entry Demo.sp0 (L := [⟨0, 0, 0⟩]) (l := []) rfl win0 rfl trivial).mono
    fun m' l' h => ⟨h.1, h.2.1, (h.2.2.2.1 16 0 rfl (by decide) h2).trans h1⟩

end DemoV
end A64proof
