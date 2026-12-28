import A64proof.Proofs.Instance15

/-!
# A collection with a pointer in a caller's frame only

As `Instance15.lean`, with two functions: the first makes the cons, puts it in its frame slot and calls the second, which clears V1 and VR and comes to a GC check that finds no room.  At the
collection the cons has no other holder than the caller's frame.  `moved_run`: the first returns from its slot the pointer that the collector has put in its place.
-/
namespace A64proof
namespace DemoFr
open Mvmproof Gcr
open Demo (fs nil back)
open DemoB (G)
open DemoMv (env m0 s0 K0 B0 B1 K1 s1 o1 pre1 Is swept_is win0)

/-! ## The program, in memory -/

/-- V1 := (V0 . NIL); slot 0 := V1; a call; VR := slot 0. -/
def body0 : Array Ins := #[.op o1, .fr (.slotSet 0 1), .call 1, .fr (.slotRef 16 0), .ret]
/-- V1 := 0; VR := 0; a GC check. -/
def body1 : Array Ins := #[.op (.li 1 0), .op (.li 16 0), .op .gcCheck, .ret]
def ent0 : Nat := 40
def adr0 : Array Nat :=
  letI := Loc.of 1 (by decide)
  let a := ent0 + prologueT.length
  let b := a + (DemoB.alloc 0 o1).length
  let c := b + (emitF (.slotSet 0 1)).length
  let e := c + 1 + (emitF (.slotRef 16 0)).length
  #[a, b, c, c + 1, e, e + retT.length]
def ent1 : Nat := (adr0.getD 5 0 + 3) / 4 * 4
def adr1 : Array Nat :=
  letI := Loc.of 0 (by decide)
  let a := ent1 + prologueT.length
  let b := a + (emit (.li 1 0)).length
  let c := b + (emit (.li 16 0)).length
  let d := c + (emitC .gcCheck).length
  #[a, b, c, d, d + retT.length]
def w0 : List UInt32 :=
  letI := Loc.of 1 (by decide)
  prologueT ++ (DemoB.alloc (adr0.getD 0 0) o1 ++ (emitF (.slotSet 0 1) ++ (eBl ((ent1 : Int) - (adr0.getD 2 0 : Nat)) :: (emitF (.slotRef 16 0) ++ retT))))
def w1 : List UInt32 :=
  letI := Loc.of 0 (by decide)
  prologueT ++ (emit (.li 1 0) ++ (emit (.li 16 0) ++ (emitC .gcCheck ++ retT)))
def pw : List UInt32 := Demo.padTo 256 (Demo.padTo ent1 (Demo.padTo ent0 (bitSub 0xE18 ++ bitSub 0xE40) ++ w0) ++ w1)
/-- All the words: the collector's behind the program's. -/
def code : List UInt32 := pw ++ Use.code

def img : Img := { code := (blank code 256).toArray, base := 0x400000, fns := #[⟨1, ent0, ent0, body0, adr0, #[]⟩, ⟨0, ent1, ent1, body1, adr1, #[]⟩] }
theorem placed : Placed img.prog (blank code 256) 0x400000 img.ent img.obj img.adr img.cch := by
  have : Placed img.prog img.code.toList img.base img.ent img.obj img.adr img.cch := Img.placedB_sound (by decide +kernel)
  rwa [show img.code.toList = blank code 256 from Code.ofArray_toList _] at this
theorem settled : Settled env code 0x400000 256 0x400400 := ⟨DemoMv.ok, DemoMv.coll_of (by decide +kernel), by decide +kernel, by decide⟩

/-! ## The runs -/

abbrev Hg : Geo → UInt64 → Prop := fun G' _ => G' = G
/-- The process, with the collections of the machine's own run. -/
noncomputable abbrev envS : Env := env.st Hg code 0x400000 256 0x400400 m0 []

theorem fits0 : Fits 1 0 0x100000 := by show 112 + (80 + 8 * 1) + 16 * 0 + 16 ≤ 0x100000; decide
def z1 : Nat := down 1 0 0x100000
theorem fits1 : Fits 0 0 z1 := by show 112 + (80 + 8 * 0) + 16 * 0 + 16 ≤ 0x100000 - 112 - (80 + 8 * 1) - 16 * 0; decide
theorem canLi {E : Env} {K : Nat → Bool} {s : S} {d : Nat} (h : okReg d) (h9 : Covered (.li d 0) = true) : Can E K s (.li d 0) := ⟨h, h9, by simp [uses], nofun, nofun, nofun, nofun⟩

/-- The caller at the call. -/
def Bc : Act := { B1 with slot := fun j => if j = 0 then some 0x50000001 else B1.slot j }
/-- The callee at the check: it knows nothing of the cons. -/
def s2 : S := ((Bc.goIn []).s.set 1 0).set 16 0
def B2 : Act := { Bc.goIn [] with s := s2 }
def K2 : Nat → Bool := kAfter (.li 16 0) (kAfter (.li 1 0) (kIn K1))
theorem va2 : s2.reg 17 = 0x50000010 := DemoMv.va1
theorem vl2 : s2.reg 18 = 0x50000010 := DemoMv.vl1
theorem can2 {E : Env} : Can E K2 s2 .gcCheck := by
  refine ⟨trivial, rfl, by decide, nofun, nofun, nofun, fun _ => ⟨?_, ?_, nofun⟩⟩
  · show (s2.reg 17).toNat < _; rw [va2]; decide
  · show (s2.reg 18).toNat < _; rw [vl2]; decide
theorem st2 : ∃ s', step s2 .gcCheck = .gc s' := by simp only [step, check, va2, vl2]; exact ⟨_, rfl⟩

/-- The caller up to its call. -/
theorem upto {gc : Nat → Gc} {R : End} (h : Runs (wi env gc) img.prog 0 2 0x100000 Bc K1 R) : Runs (wi env gc) img.prog 0 0 0x100000 B0 K0 R := by
  refine DemoMv.first (F := ⟨1, body0.toList⟩) rfl fits0 rfl (.fr (F := ⟨1, body0.toList⟩) (o := .slotSet 0 1) (B' := Bc) rfl fits0 rfl (by show okReg 1; decide) (by decide) ?_ h)
  show some { B1 with slot := fun j => if j = 0 then known K1 s1 1 else B1.slot j } = _
  rw [show known K1 s1 1 = some 0x50000001 by rw [← DemoMv.v1]; rfl]; rfl
/-- The callee up to the check. -/
theorem upto1 {gc : Nat → Gc} {R : End} (h : Runs (wi env gc) img.prog 1 2 z1 B2 K2 R) : Runs (wi env gc) img.prog 1 0 z1 (Bc.goIn []) (kIn K1) R :=
  .op (F := ⟨0, body1.toList⟩) (o := .li 1 0) rfl fits1 rfl (canLi (by decide) rfl) rfl nofun (.op (F := ⟨0, body1.toList⟩) (o := .li 16 0) rfl fits1 rfl (canLi (by decide) rfl) rfl nofun h)

/-- **It comes to the check** in the callee, and there is no room. -/
theorem before {gc : Nat → Gc} : ∃ W, Runs (wi env gc) img.prog 0 0 0x100000 B0 K0 (.coll s2 K2 [] [] W) ∧ W false 0x50000001 := by
  obtain ⟨s', h⟩ := st2
  exact ⟨_, upto (.callX (F := ⟨1, body0.toList⟩) (g := 1) (z := 0x100000) (B := Bc) (K := K1) rfl fits0 rfl (by decide +kernel) (upto1 (.gc (F := ⟨0, body1.toList⟩) (o := .gcCheck) (B := B2) rfl fits1 rfl rfl can2 h)) rfl),
    .inr (.inl ⟨0, by decide, rfl⟩)⟩

/-- **What the collection did**: the cons is at `q`, though only the caller's frame had it. -/
theorem gc0 : ∃ q : Nat, (envS.gc 0).ρ 0x50000001 = UInt64.ofNat (q + 1) ∧ Is (envS.gc 0).mem (envS.gc 0).va q := by
  obtain ⟨W, b, hW⟩ := before
  obtain ⟨m1, m2, M1, va, tp, G', t, ρ, q, p, N1, N2, T, -, rfl, -, S, k, e⟩ := settled_gc (H := Hg) (l0 := []) settled placed (F := ⟨1, body0.toList⟩) rfl b (by decide) pre1 (.inl (by decide +kernel))
    (DemoMv.entry_of (by decide)) (by decide +kernel) (L := [⟨0, 0, 0⟩]) rfl win0 rfl trivial rfl (by decide)
  have e : envS.gc 0 = _ := e
  rw [e]
  exact swept_is S T.heap (k _ _ hW)

/-- **The whole run**: the caller's slot has what has become of the cons. -/
theorem whole : ∃ r Kr w, Runs envS img.prog 0 0 0x100000 B0 K0 (.ret r Kr w [0]) ∧ Kr 16 = false ∧ Kr 17 = false ∧ r.reg 16 = (envS.gc 0).ρ 0x50000001 ∧ r.reg 17 = (envS.gc 0).va ∧ r.mem = (envS.gc 0).mem := by
  obtain ⟨s', h⟩ := st2
  refine ⟨_, _, _, upto (.call (gs := [0]) (F := ⟨1, body0.toList⟩) (g := 1) (z := 0x100000) (B := Bc) (K := K1) rfl fits0 rfl (by decide +kernel)
    (upto1 (.gcOn (F := ⟨0, body1.toList⟩) (o := .gcCheck) (B := B2) rfl fits1 rfl rfl can2 h (by decide) (by decide) ?_ (.ret (F := ⟨0, body1.toList⟩) rfl fits1 rfl rfl)))
    (.fr (F := ⟨1, body0.toList⟩) (o := .slotRef 16 0) rfl fits0 rfl (by show okReg 16; decide) nofun rfl (.ret (F := ⟨1, body0.toList⟩) rfl fits0 rfl rfl))), ?_, ?_, rfl, rfl, rfl⟩
  · show (gcOf _ _ _ _ _ _ _ _ 0).pre _ _ _
    rw [gcOf_pre]; exact pre1
  · decide
  · decide

/-- **The machine makes the cons, keeps it in the caller's frame only, collects in the callee, and comes back with the cons where the collector has put it**: in the other space, with its words, the
heap as the next collection asks. -/
theorem moved_run : GoesK env.kern code 0x400000 m0 [] (fun m' _ => m'.pc = back ∧ m'.sp = m0.sp ∧ ∃ q : Nat, m'.reg 0 = UInt64.ofNat (q + 1) ∧ Is m'.mem (m'.reg 24) q) := by
  obtain ⟨r, Kr, w, h, k16, k17, r16, r17, rm⟩ := whole
  refine (settled_returns (H := Hg) (l0 := []) settled placed (F := ⟨1, body0.toList⟩) rfl h (.inl (by decide +kernel)) (DemoMv.entry_of (by decide)) (by decide +kernel) (L := [⟨0, 0, 0⟩]) rfl win0 rfl trivial rfl).mono ?_
  intro m' l' ⟨h1, h2, _, h4, h5, _⟩
  obtain ⟨q, g1, g⟩ := gc0
  refine ⟨h1.trans ((st_ok settled).gcod (b := 0xC0000) (by decide) _), h2, q, (h4 16 0 rfl (by decide) k16).trans (r16.trans g1), ?_⟩
  rw [h4 17 24 rfl (by decide) k17, r17]; exact g.agree fun x hx => (h5 x hx).trans (by rw [rm])

end DemoFr
end A64proof
