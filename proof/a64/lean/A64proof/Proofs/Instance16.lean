import A64proof.Proofs.Instance15
import A64proof.Proofs.SettledHomes
import A64proof.HomeCheck

/-!
# A collection with a pointer in a slot's register only

As `Instance15.lean`, for code with its slot in a register: the program puts the cons in slot 0, which is in V10's register (x7), clears V1, comes to a GC check that finds no room, and returns what
is in the slot.  At the collection the cons has no other holder than that register.  `moved_run`: the machine comes back with the pointer that the collector has put in its place.
-/
namespace A64proof
namespace DemoMh
open Mvmproof Gcr
open Demo (fs nil back)
open DemoB (G)
open DemoMv (env m0 s0 K0 B0 B1 K1 s1 o1 pre1 Is swept_is win0 stGc canGc)

/-! ## The program, in memory -/

/-- The bytecode: V1 := (V0 . NIL); slot 0 := V1; V1 := 0; a GC check; VR := slot 0. -/
def body0 : Array Ins := #[.op o1, .fr (.slotSet 0 1), .op (.li 1 0), .op .gcCheck, .fr (.slotRef 16 0), .ret]
def homes0 : List (Nat × Nat) := [(0, 10)]
/-- What is in memory. -/
def body0' : Array Ins := #[.op o1, .movH 10 1, .op (.li 1 0), .op .gcCheck, .movH 16 10, .ret]
def ent0 : Nat := 40
def adr0 : Array Nat :=
  letI := Loc.of 1 (by decide)
  let a := ent0 + prologueT.length
  let b := a + (DemoB.alloc 0 o1).length
  let c := b + (movHT 10 1).length
  let d := c + (emit (.li 1 0)).length
  let e := d + (emitC .gcCheck).length
  let f := e + (movHT 16 10).length
  #[a, b, c, d, e, f, f + retT.length]
def pw : List UInt32 :=
  letI := Loc.of 1 (by decide)
  Demo.padTo 256 (Demo.padTo ent0 (bitSub 0xE18 ++ bitSub 0xE40) ++ (prologueT ++ (DemoB.alloc (adr0.getD 0 0) o1 ++ (movHT 10 1 ++ (emit (.li 1 0) ++ (emitC .gcCheck ++ (movHT 16 10 ++ retT)))))))
/-- All the words: the collector's behind the program's. -/
def code : List UInt32 := pw ++ Use.code

def himg : HImg := { code := (blank code 256).toArray, base := 0x400000, fns := #[{ f := ⟨1, ent0, ent0, body0, adr0, #[]⟩, hs := homes0 }] }
theorem homes : HomesOk himg.hs himg.src himg.prog himg.img.prog := HImg.homesB_sound (by decide +kernel)
theorem placed : Placed himg.img.prog (blank code 256) 0x400000 himg.img.ent himg.img.obj himg.img.adr himg.img.cch := by
  have : Placed himg.img.prog himg.img.code.toList himg.img.base himg.img.ent himg.img.obj himg.img.adr himg.img.cch := Img.placedB_sound (by decide +kernel)
  rwa [show himg.img.code.toList = blank code 256 from Code.ofArray_toList _] at this
theorem fn' : himg.img.prog.fn 0 = some ⟨1, body0'.toList⟩ := by
  have : body0.mapIdx (fun pc i => homeIns homes0 ((#[] : Array (Option Nat)).getD pc none) i) = body0' := by simp [body0, body0', homeIns, homes0, o1]
  show ((himg.fns.map HomeF.fn)[0]?).map _ = _
  rw [Array.getElem?_map]
  show some (⟨1, (body0.mapIdx (fun pc i => homeIns homes0 ((#[] : Array (Option Nat)).getD pc none) i)).toList⟩ : Fn) = _
  rw [this]
theorem settled : Settled env code 0x400000 256 0x400400 := ⟨DemoMv.ok, DemoMv.coll_of (by decide +kernel), by decide +kernel, by decide⟩

/-! ## The runs -/

abbrev Hg : Geo → Prop := (· = G)
/-- The process, with the collections of the machine's own run. -/
noncomputable abbrev envS : Env := env.st Hg code 0x400000 256 0x400400 m0 []

theorem fits : Fits 1 0 0x100000 := by show 112 + (80 + 8 * 1) + 16 * 0 + 16 ≤ 0x100000; decide
theorem canLi {E : Env} {K : Nat → Bool} {s : S} : Can E K s (.li 1 0) := ⟨by show okReg 1; decide, rfl, by simp [uses], nofun, nofun, nofun, nofun⟩

/-- At the check, the slot in its register. -/
def s2' : S := (s1.set 10 (s1.reg 1)).set 1 0
def K2' : Nat → Bool := kAfter (.li 1 0) (k99 10 K1 (kill K1 10))
theorem st2' : ∃ s', step s2' .gcCheck = .gc s' := by
  have a : s2'.reg 17 = 0x50000010 := DemoMv.va1
  have b : s2'.reg 18 = 0x50000010 := DemoMv.vl1
  simp only [step, check, a, b]; exact ⟨_, rfl⟩
theorem can2' {E : Env} : Can E K2' s2' .gcCheck := by
  have a : s2'.reg 17 = 0x50000010 := DemoMv.va1
  have b : s2'.reg 18 = 0x50000010 := DemoMv.vl1
  refine ⟨trivial, rfl, by decide, nofun, nofun, nofun, fun _ => ⟨?_, ?_, nofun⟩⟩
  · show (s2'.reg 17).toNat < _; rw [a]; decide
  · show (s2'.reg 18).toNat < _; rw [b]; decide

/-- **What is in memory comes to the check**, the cons in V10. -/
theorem before' {gc : Nat → Gc} : Runs (wi env gc) himg.img.prog 0 0 0x100000 B0 K0 (.coll s2' K2' []) := by
  obtain ⟨s', h⟩ := st2'
  exact DemoMv.first (F := ⟨1, body0'.toList⟩) fn' fits rfl (.movH (F := ⟨1, body0'.toList⟩) (d := 10) (s := 1) fn' fits rfl (by decide) (by decide) (by decide) (.inr rfl)
    (.op (F := ⟨1, body0'.toList⟩) (o := .li 1 0) fn' fits rfl canLi rfl nofun (.gc (F := ⟨1, body0'.toList⟩) (o := .gcCheck) (B := { B1 with s := s2' }) fn' fits rfl rfl can2' h)))

/-- **What the collection did**: the cons is at `q`, though only x7 had it. -/
theorem gc0 : ∃ q : Nat, (envS.gc 0).ρ 0x50000001 = UInt64.ofNat (q + 1) ∧ Is (envS.gc 0).mem (envS.gc 0).va q := by
  obtain ⟨m1, m2, M1, va, tp, G', t, ρ, q, p, N1, N2, T, -, rfl, -, S, e⟩ := settled_gc (H := Hg) (l0 := []) settled placed (F := ⟨1, body0'.toList⟩) fn' before' (by decide) pre1 (.inl (by decide +kernel))
    (DemoMv.entry_of (by decide)) (by decide +kernel) (L := [⟨0, 0, 0⟩]) rfl win0 rfl trivial rfl (by decide)
  have e : envS.gc 0 = _ := e
  rw [e]
  exact swept_is (i := frO.idxOf 7) S T.heap (by decide) ((T.regs 10 7 rfl (by decide)).trans DemoMv.v1)

/-- **The bytecode's whole run**: slot 0 has what has become of the cons. -/
theorem whole : ∃ r Kr w, Runs envS himg.prog 0 0 0x100000 B0 K0 (.ret r Kr w [0]) ∧ Kr 16 = false ∧ Kr 17 = false ∧ r.reg 16 = (envS.gc 0).ρ 0x50000001 ∧ r.reg 17 = (envS.gc 0).va ∧ r.mem = (envS.gc 0).mem := by
  let s2 : S := s1.set 1 0
  let B2 : Act := { B1 with s := s2, slot := fun j => if j = 0 then some 0x50000001 else B1.slot j }
  have a : s2.reg 17 = 0x50000010 := DemoMv.va1
  have b : s2.reg 18 = 0x50000010 := DemoMv.vl1
  have c : Can envS (kAfter (.li 1 0) K1) s2 .gcCheck := by
    refine ⟨trivial, rfl, by decide, nofun, nofun, nofun, fun _ => ⟨?_, ?_, nofun⟩⟩
    · show (s2.reg 17).toNat < _; rw [a]; decide
    · show (s2.reg 18).toNat < _; rw [b]; decide
  have h : ∃ s', step s2 .gcCheck = .gc s' := by simp only [step, check, a, b]; exact ⟨_, rfl⟩
  obtain ⟨s', h⟩ := h
  refine ⟨_, _, _, DemoMv.first (F := ⟨1, body0.toList⟩) rfl fits rfl (.fr (F := ⟨1, body0.toList⟩) (o := .slotSet 0 1) (B' := { B1 with slot := fun j => if j = 0 then some 0x50000001 else B1.slot j })
    rfl fits rfl (by show okReg 1; decide) (by decide) ?_ (.op (F := ⟨1, body0.toList⟩) (o := .li 1 0) rfl fits rfl canLi rfl nofun
    (.gcOn (F := ⟨1, body0.toList⟩) (o := .gcCheck) (B := B2) rfl fits rfl rfl c h (by decide) (by decide) ?_
    (.fr (F := ⟨1, body0.toList⟩) (o := .slotRef 16 0) (B := B2.gcd (envS.gc 0)) rfl fits rfl (by show okReg 16; decide) nofun rfl (.ret (F := ⟨1, body0.toList⟩) rfl fits rfl rfl))))), ?_, ?_, rfl, rfl, rfl⟩
  · show some { B1 with slot := fun j => if j = 0 then known K1 s1 1 else B1.slot j } = _
    rw [show known K1 s1 1 = some 0x50000001 by rw [← DemoMv.v1]; rfl]
  · show (gcOf _ _ _ _ _ _ _ 0).pre _ _ _
    rw [gcOf_pre]; exact pre1
  · decide
  · decide

/-- **The machine makes the cons, keeps it in the slot's register only, collects, and comes back with the cons where the collector has put it**: in the other space, with its words, the heap as the next
collection asks. -/
theorem moved_run : GoesK env.kern code 0x400000 m0 [] (fun m' _ => m'.pc = back ∧ m'.sp = m0.sp ∧ ∃ q : Nat, m'.reg 0 = UInt64.ofNat (q + 1) ∧ Is m'.mem (m'.reg 24) q) := by
  obtain ⟨r, Kr, w, h, k16, k17, r16, r17, rm⟩ := whole
  refine (settled_returns_homes (H := Hg) (l0 := []) settled homes placed (F := ⟨1, body0'.toList⟩) fn' h (.inl (by decide +kernel)) (DemoMv.entry_of (by decide)) (by decide +kernel) (L := [⟨0, 0, 0⟩]) rfl win0 rfl trivial rfl).mono ?_
  intro m' l' ⟨h1, h2, _, h4, h5, _⟩
  obtain ⟨q, g1, g⟩ := gc0
  refine ⟨h1.trans ((st_ok settled).gcod (b := 0xC0000) (by decide) _), h2, q, (h4 16 0 rfl (by decide) k16).trans (r16.trans g1), ?_⟩
  rw [h4 17 24 rfl (by decide) k17, r17]; exact g.agree fun x hx => (h5 x hx).trans (by rw [rm])

end DemoMh
end A64proof
