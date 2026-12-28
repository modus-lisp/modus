import A64proof.HomeCheck
import A64proof.Proofs.Instance

/-!
# A concrete run with slots in registers

The hypotheses of `function_returns_homes` can all hold: function 1 has five parameters, slots 0 and 4 in V10 and V9.  It stores its first argument, calls
function 2, reads the slot from its register, then once more from the register the slot cache knows, and adds the fifth argument, which the entry put in V9.
`homes_run` has no hypothesis left.
-/
namespace A64proof
namespace DemoH
open Mvmproof
open Demo (env m0 s0 K0 back entry win0)

def b0 : Array Ins := #[.op (.li 0 40), .op (.li 1 2), .fr (.push 1), .call 1, .fr (.pop 1), .ret]
def b1 : Array Ins := #[.fr (.enter 5), .fr (.slotSet 0 0), .call 2, .fr (.slotRef 1 0), .fr (.slotRef 2 0), .fr (.slotRef 3 4), .op (.add 16 2 3), .ret]
def b2 : Array Ins := #[.op (.li 0 0), .ret]
def homes1 : List (Nat × Nat) := [(4, 9), (0, 10)]
def via1 : Array (Option Nat) := #[none, none, none, none, some 1, none]
def b1' : Array Ins := b1.mapIdx fun pc i => homeIns homes1 (via1.getD pc none) i

def words [Loc] (ent : Nat → Nat) (a : Nat) : Ins → List UInt32
  | .op o => emit o
  | .fr o => emitF o
  | .call g => [eBl ((ent g : Int) - a)]
  | .ret => retT
  | .movH d s => movHT d s
  | .enterH np hs => enterHT hs (np - 4)
  | _ => []

def starts [Loc] : Nat → List Ins → List Nat
  | a, [] => [a]
  | a, i :: l => a :: starts (a + (words (fun _ => 0) 0 i).length) l
def entN (n : Nat) (h : n ≤ 256) (a : Nat) (b : Array Ins) : Array Nat := letI := Loc.of n h; (starts (a + prologueT.length) b.toList).toArray
def e0 : Nat := Demo.e0
def adr0 : Array Nat := entN 1 (by decide) e0 b0
def e1 : Nat := (adr0.getD 6 0 + 3) / 4 * 4
def adr1 : Array Nat := entN 5 (by decide) e1 b1'
def e2 : Nat := (adr1.getD 8 0 + 3) / 4 * 4
def adr2 : Array Nat := entN 0 (by decide) e2 b2
def entD : Nat → Nat := fun g => if g = 0 then e0 else if g = 1 then e1 else e2
def fnWords (n : Nat) (h : n ≤ 256) (adr : Array Nat) (b : Array Ins) : List UInt32 :=
  letI := Loc.of n h
  prologueT ++ (List.range b.size).flatMap fun i => words entD (adr.getD i 0) (b.getD i .ret)
def code : Array UInt32 := (Demo.padTo e2 (Demo.padTo e1 (Demo.padTo e0 [] ++ fnWords 1 (by decide) adr0 b0) ++
  fnWords 5 (by decide) adr1 b1') ++ fnWords 0 (by decide) adr2 b2).toArray

def himg : HImg := { code := code, base := Demo.base, fns := #[{ f := ⟨1, e0, e0, b0, adr0, #[]⟩ },
  { f := ⟨5, e1, e1, b1, adr1, #[]⟩, hs := homes1, src := #[[], [], [], [], [(0, 1)]], via := via1 }, { f := ⟨0, e2, e2, b2, adr2, #[]⟩ }] }

theorem homes : HomesOk himg.hs himg.src himg.prog himg.img.prog := HImg.homesB_sound (by decide +kernel)
theorem placed : Placed himg.img.prog himg.img.code.toList himg.img.base himg.img.ent himg.img.obj himg.img.adr himg.img.cch := Img.placedB_sound (by decide +kernel)

/-! ## The bytecode's run -/

theorem can {K : Nat → Bool} {o : Op} {s : S} (h : o.ok) (h1 : Covered o = true) (h2 : ∀ v ∈ uses o, K v = false) (h3 : Mvmproof.reads s o = []) (h4 : Mvmproof.writes s o = [])
    (h5 : InAlloc o = false) (h6 : InCheck o = false) : Can env K s o :=
  ⟨h, h1, h2, by simp [h3], by simp [h4], by simp [h5], by simp [h6]⟩

theorem fits {n l z : Nat} (hn : n ≤ 5) (hl : l ≤ 1) (hz : 1000 ≤ z) : Fits n l z := by unfold Fits localsOf; omega

theorem run2 {z : Nat} {B : Act} {K : Nat → Bool} (h0 : B.stack = []) (hz : 1000 ≤ z) (h : B.hd = B.hd0) :
    ∃ r Kr, Runs env himg.prog 2 0 z B K (.ret r Kr B.w) := by
  have hf : Fits 0 B.stack.length z := by rw [h0]; exact fits (by decide) (by decide) hz
  exact ⟨_, _, .op (F := ⟨0, b2.toList⟩) (o := .li 0 0) rfl hf rfl (can (show okReg 0 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl nofun
    (.ret (F := ⟨0, b2.toList⟩) rfl hf rfl h)⟩

theorem run1 {z : Nat} {B : Act} {K : Nat → Bool} (h0 : B.stack = []) (hup : B.up = [some 2]) (hz : 2000 ≤ z) (h : B.hd = B.hd0) (k0 : K 0 = false) :
    ∃ r Kr, Runs env himg.prog 1 0 z B K (.ret r Kr B.w) ∧ r.reg 16 = B.s.reg 0 + 2 ∧ Kr 16 = false := by
  obtain ⟨s, st, sl, up, ce, hd, hd0, w, fp⟩ := B
  dsimp only at h0 hup h; subst h0 hup h
  let B : Act := ⟨s, [], sl, [some 2], ce, hd, hd, w, fp⟩
  have hf : Fits 5 B.stack.length z := fits (by decide) (Nat.zero_le 1) (by omega)
  obtain ⟨r, Kr, h2⟩ := run2 (z := down 5 B.stack.length z) (K := kIn K)
    (B := Act.goIn { B with slot := fun j => if j = 0 then some (B.s.reg 0) else enterSlots B.up B.slot 1 j } B.stack) rfl
    (by show 1000 ≤ z - 112 - (80 + 8 * 5) - 16 * 0; omega) rfl
  refine ⟨_, _, .fr (F := ⟨5, b1.toList⟩) (o := .enter 5) rfl hf rfl trivial nofun (B' := { B with slot := enterSlots B.up B.slot 1 }) rfl
    (.fr (F := ⟨5, b1.toList⟩) (o := .slotSet 0 0) rfl hf rfl (show okReg 0 by decide) nofun
      (B' := { B with slot := fun j => if j = 0 then some (B.s.reg 0) else enterSlots B.up B.slot 1 j }) (by simp [stepF, known, kF, k0, B])
    (.call (gs := []) (F := ⟨5, b1.toList⟩) rfl hf rfl (by decide +kernel) h2
    (.fr (F := ⟨5, b1.toList⟩) (o := .slotRef 1 0) rfl hf rfl (show okReg 1 by decide) nofun rfl
    (.fr (F := ⟨5, b1.toList⟩) (o := .slotRef 2 0) rfl hf rfl (show okReg 2 by decide) nofun rfl
    (.fr (F := ⟨5, b1.toList⟩) (o := .slotRef 3 4) rfl hf rfl (show okReg 3 by decide) nofun rfl
    (.op (F := ⟨5, b1.toList⟩) (o := .add 16 2 3) rfl hf rfl (can (show okReg 16 ∧ okReg 2 ∧ okReg 3 by decide) (by decide) (by simp [uses, kF, kill, other]) rfl rfl rfl rfl) rfl nofun
    (.ret (F := ⟨5, b1.toList⟩) rfl hf rfl rfl))))))), rfl, ?_⟩
  simp [kAfter, kdef, defs, kO, aliasMov, kill]

theorem run0 : ∃ r Kr, Runs env himg.prog 0 0 0x100000 (start s0 [] none 0 0 []) K0 (.ret r Kr []) ∧ r.reg 16 = 42 ∧ Kr 16 = false := by
  let B1 : Act := { (start s0 [] none 0 0 []) with s := (s0.set 0 40).set 1 2, stack := [some 2] }
  obtain ⟨r, Kr, h1, h2, h3⟩ := run1 (z := down 1 1 0x100000) (B := B1.goIn [some 2]) (K := kIn (kAfter (.li 1 2) (kAfter (.li 0 40) K0))) rfl rfl (by decide) rfl (by decide)
  refine ⟨_, _, .op (F := ⟨1, b0.toList⟩) (o := .li 0 40) rfl (fits (by decide) (Nat.zero_le 1) (by decide)) rfl (can (show okReg 0 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl nofun
    (.op (F := ⟨1, b0.toList⟩) (o := .li 1 2) rfl (fits (by decide) (Nat.zero_le 1) (by decide)) rfl (can (show okReg 1 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl nofun
    (.fr (F := ⟨1, b0.toList⟩) (o := .push 1) (B' := B1) rfl (fits (by decide) (Nat.zero_le 1) (by decide)) rfl (show okReg 1 by decide) nofun rfl
    (.call (gs := []) (F := ⟨1, b0.toList⟩) rfl (fits (by decide) (Nat.le_refl 1) (by decide)) rfl (by decide +kernel) h1
    (.fr (F := ⟨1, b0.toList⟩) (o := .pop 1) rfl (fits (by decide) (Nat.le_refl 1) (by decide)) rfl (show okReg 1 by decide) nofun rfl
    (.ret (F := ⟨1, b0.toList⟩) rfl (fits (by decide) (Nat.zero_le 1) (by decide)) rfl rfl))))), ?_, ?_⟩
  · show r.reg 16 = 42; rw [h2]; decide +kernel
  · show Kr 16 = false; exact h3

theorem pc0 : himg.img.prog.pad 0 = none ∧ m0.pc.toNat = himg.img.base + 4 * himg.img.ent 0 ∨ m0.pc.toNat = himg.img.base + 4 * himg.img.obj 0 := .inl (by decide +kernel)

/-- **A concrete run, with nothing assumed**: 42 in x0. -/
theorem homes_run : GoesK env.kern himg.img.code.toList himg.img.base m0 [] (fun m' _ => m'.pc = back ∧ m'.sp = m0.sp ∧ m'.reg 0 = 42) := by
  obtain ⟨r, Kr, h, h1, h2⟩ := run0
  exact (function_returns_homes homes placed (F := ⟨1, b0.toList⟩) (HImg.img_fn (I := himg) (f := 0) rfl rfl) h pc0 Demo.entry Demo.sp0 (L := [⟨0, 0, 0⟩]) (l := []) rfl win0 rfl trivial).mono
    fun m' l' h => ⟨h.1, h.2.1, (h.2.2.2.1 16 0 rfl (by decide) h2).trans h1⟩

end DemoH
end A64proof
