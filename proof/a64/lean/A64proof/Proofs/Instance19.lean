import A64proof.Proofs.Instance15

/-!
# A collection with a pointer parked by a `setjmp` only

As `Instance15.lean`, with a handler: the program makes the cons, moves it to V9 and arms a handler; that parks V9 in the frame.  It clears V1 and V9 and comes to a GC check that finds no room:
at the collection the cons has no other holder than the parked word.  Then it throws.  `moved_run`: where the throw lands V9 is the pointer that the collector has put in the word's place, and the
program returns it.
-/
namespace A64proof
namespace DemoPk
open Mvmproof Gcr
open Demo (fs nil back)
open DemoB (G)
open DemoMv (env m0 s0 K0 B0 B1 K1 s1 o1 pre1 Is swept_is win0 non fits)

/-! ## The program, in memory -/

/-- V1 := (V0 . NIL); V9 := V1; a handler; on the way in V1 := 0, V9 := 0, a GC check and a throw; where it lands VR := V9. -/
def body0 : Array Ins := #[.op o1, .op (.mov 9 1), .setjmp none, .br (.bnnull 16) 8, .op (.li 1 0), .op (.li 9 0), .op .gcCheck, .longjmp none, .op (.mov 16 9), .ret]
/-- The marks' routines, then the handlers'. -/
def pushAt : Nat := (bitSub 0xE18 ++ bitSub 0xE40).length
def popAt : Nat := pushAt + hPushT.length
def ent0 : Nat := (popAt + hPopT.length + 3) / 4 * 4
def words (adr : Nat → Nat) (a : Nat) (i : Ins) : List UInt32 :=
  letI := Loc.of 0 (by decide)
  match i with
  | .op (.cons d x y) => DemoB.alloc a (.cons d x y)
  | .op .gcCheck => emitC .gcCheck
  | i => Demo.words (fun _ => 0) adr pushAt popAt a i
def starts : Nat → List Ins → List Nat
  | a, [] => [a]
  | a, i :: l => a :: starts (a + (words (fun _ => 0) a i).length) l
def adr0 : Array Nat := letI := Loc.of 0 (by decide); (starts (ent0 + prologueT.length) body0.toList).toArray
def w0 : List UInt32 :=
  letI := Loc.of 0 (by decide)
  prologueT ++ (List.range body0.size).flatMap fun i => words (adr0.getD · 0) (adr0.getD i 0) (body0.getD i .ret)
def pw : List UInt32 := Demo.padTo 256 (Demo.padTo ent0 (bitSub 0xE18 ++ bitSub 0xE40 ++ hPushT ++ hPopT) ++ w0)
/-- All the words: the collector's behind the program's. -/
def code : List UInt32 := pw ++ Use.code

def img : Img := { code := (blank code 256).toArray, base := 0x400000, fns := #[⟨0, ent0, ent0, body0, adr0, #[]⟩] }
theorem placed : Placed img.prog (blank code 256) 0x400000 img.ent img.obj img.adr img.cch := by
  have : Placed img.prog img.code.toList img.base img.ent img.obj img.adr img.cch := Img.placedB_sound (by decide +kernel)
  rwa [show img.code.toList = blank code 256 from Code.ofArray_toList _] at this
theorem settled : Settled env code 0x400000 256 0x400400 := ⟨DemoMv.ok, DemoMv.coll_of (by decide +kernel), by decide +kernel, by decide⟩
/-- About to run the program. -/
def m1 : A := { m0 with pc := UInt64.ofNat (0x400000 + 4 * ent0) }
theorem entry : @Entry (Loc.of 0 (by decide)) env K0 s0 [] none m1 := by
  letI := Loc.of 0 (by decide)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := DemoMv.entry
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-! ## The runs -/

abbrev Hg : Geo → UInt64 → Prop := fun G' _ => G' = G
/-- The process, with the collections of the machine's own run. -/
noncomputable abbrev envS : Env := env.st Hg code 0x400000 256 0x400400 m1 []
abbrev F0 : Fn := ⟨0, body0.toList⟩

theorem canLi {E : Env} {K : Nat → Bool} {s : S} {d : Nat} (h : okReg d) (h9 : Covered (.li d 0) = true) : Can E K s (.li d 0) := ⟨h, h9, by simp [uses], nofun, nofun, nofun, nofun⟩

/-- At the `setjmp`. -/
def B2 : Act := { B1 with s := s1.set 9 (s1.reg 1) }
def K2 : Nat → Bool := kAfter (.mov 9 1) K1
/-- At the check: the parked word alone has the cons. -/
def s3 : S := (((arm K2 B2).s.clobber).set 1 0).set 9 0
def B3 : Act := { arm K2 B2 with s := s3 }
def K3 : Nat → Bool := kAfter (.li 9 0) (kAfter (.li 1 0) (kAfter (.bnnull 16) (kill K2 16)))
theorem parked : B3.slot 265 = some 0x50000001 := by
  show known K2 B2.s 9 = _
  rw [show known K2 B2.s 9 = some (s1.reg 1) from rfl, DemoMv.v1]
theorem va3 : s3.reg 17 = 0x50000010 := DemoMv.va1
theorem vl3 : s3.reg 18 = 0x50000010 := DemoMv.vl1
theorem can3 {E : Env} : Can E K3 s3 .gcCheck := by
  refine ⟨trivial, rfl, by decide, nofun, nofun, nofun, fun _ => ⟨?_, ?_, nofun⟩⟩
  · show (s3.reg 17).toNat < _; rw [va3]; decide
  · show (s3.reg 18).toNat < _; rw [vl3]; decide
theorem st3 : ∃ s', step s3 .gcCheck = .gc s' := by simp only [step, check, va3, vl3]; exact ⟨_, rfl⟩

/-- Up to the `setjmp`. -/
theorem upto {gc : Nat → Gc} {R : End} (h : Runs (wi env gc) img.prog 0 2 0x100000 B2 K2 R) : Runs (wi env gc) img.prog 0 0 0x100000 B0 K0 R :=
  DemoMv.first (F := F0) rfl fits rfl (.op (F := F0) (o := .mov 9 1) (B := B1) rfl fits rfl ⟨by unfold Op.ok; decide, rfl, by decide, nofun, nofun, nofun, nofun⟩ rfl nofun h)
/-- From it to the check, VR being NIL. -/
theorem body {gc : Nat → Gc} {R : End} (h : Runs (wi env gc) img.prog 0 6 0x100000 B3 K3 R) : Runs (wi env gc) img.prog 0 3 0x100000 (arm K2 B2) (kill K2 16) R :=
  .brNext (F := F0) (o := .bnnull 16) (t := 8) (s' := (arm K2 B2).s.clobber) rfl fits rfl rfl (show okReg 16 by decide) (by decide) (by simp [step, branch, arm, S.set, upd, S.clobber])
    (.op (F := F0) (o := .li 1 0) rfl fits rfl (canLi (by decide) rfl) rfl nofun (.op (F := F0) (o := .li 9 0) rfl fits rfl (canLi (by decide) rfl) rfl nofun h))

/-- **It comes to the check**, and there is no room. -/
theorem before {gc : Nat → Gc} : ∃ W, Runs (wi env gc) img.prog 0 0 0x100000 B0 K0 (.coll s3 K3 [] [] W) ∧ W false 0x50000001 := by
  obtain ⟨s', h⟩ := st3
  exact ⟨_, upto (.setjmp (F := F0) (B := B2) rfl fits rfl nofun rfl (by decide) (by decide) (body (.gc (F := F0) (o := .gcCheck) (B := B3) rfl fits rfl rfl can3 h)) nofun),
    .inl ⟨265, by decide, parked⟩⟩

/-- **What the collection did**: the cons is at `q`, though only the parked word had it.  NIL stays. -/
theorem gc0 : (∃ q : Nat, (envS.gc 0).ρ 0x50000001 = UInt64.ofNat (q + 1) ∧ Is (envS.gc 0).mem (envS.gc 0).va q) ∧ (envS.gc 0).ρ nil = nil := by
  obtain ⟨W, b, hW⟩ := before
  obtain ⟨m1, m2, M1, va, tp, G', t, ρ, q, p, N1, N2, T, -, rfl, -, S, k, e⟩ := settled_gc (H := Hg) (l0 := []) settled placed (F := F0) rfl b (by decide) pre1 (.inl (by decide +kernel))
    entry (by decide +kernel) (L := [⟨0, 0, 0⟩]) rfl win0 rfl trivial rfl (by decide)
  have e : envS.gc 0 = _ := e
  rw [e]
  exact ⟨swept_is S T.heap (k _ _ hW), S.mv.non nil (non (.inr (by decide)))⟩

/-- **The whole run**: the handler's V9 is what has become of the cons. -/
theorem whole : ∃ r Kr w, Runs envS img.prog 0 0 0x100000 B0 K0 (.ret r Kr w [0]) ∧ Kr 16 = false ∧ Kr 17 = false ∧ r.reg 16 = (envS.gc 0).ρ 0x50000001 ∧ r.reg 17 = (envS.gc 0).va ∧ r.mem = (envS.gc 0).mem := by
  obtain ⟨s', h⟩ := st3
  let g0 := envS.gc 0
  let B4 := B3.gcd g0
  let B5 := land (B2.mvs envS.gc [0]) B4.thrown (B4.kThrown K3) B4 B4.w
  let K5 := kLand (B4.kThrown K3) B4 K3
  have r9 : B5.s.reg 9 = g0.ρ 0x50000001 := by
    show ((B3.slot 265).map g0.ρ).getD 0 = _; rw [parked]; rfl
  have k9 : K5 9 = false := by
    show ((B3.slot 265).map g0.ρ).isNone = _; rw [parked]; rfl
  have r19 : B5.s.reg 19 = nil := gc0.2
  have sj : step B5.s (.bnnull 16) = .jump B5.s.clobber := by
    have a : B5.s.reg 16 = tW := rfl
    have b : (tW != nil) = true := by decide
    simp [step, branch, a, r19, b]
  let B6 : Act := { B5 with s := B5.s.clobber }
  let K6 := kAfter (.bnnull 16) K5
  have k6 : K6 9 = false := k9
  have last : ∃ r Kr w, Runs envS img.prog 0 3 0x100000 B5 K5 (.ret r Kr w []) ∧ Kr 16 = false ∧ Kr 17 = false ∧ r.reg 16 = B5.s.reg 9 ∧ r.reg 17 = B5.s.reg 17 ∧ r.mem = B5.s.mem := by
    refine ⟨_, _, _, .brJump (F := F0) (o := .bnnull 16) (t := 8) (B := B5) (K := K5) rfl fits rfl rfl (show okReg 16 by decide) (by decide) sj
      (.op (F := F0) (o := .mov 16 9) (B := B6) (K := K6) rfl fits rfl ⟨by unfold Op.ok; decide, rfl, ?_, nofun, nofun, nofun, nofun⟩ rfl nofun (.ret (F := F0) rfl fits rfl rfl)), ?_, ?_, rfl, rfl, rfl⟩
    · intro v hv; rw [List.mem_singleton.mp hv]; exact k6
    · simp [kAfter, kdef, defs, kO, aliasMov, kill, k6]; rfl
    · decide
  obtain ⟨r, Kr, w, l, k16, k17, e16, e17, em⟩ := last
  have t7 : Runs envS img.prog 0 7 0x100000 B4 K3 (.thr B4.hd B4.thrown (B4.kThrown K3) B4 K3 B4.w []) := .longjmp (v := none) (F := F0) (B := B4) rfl fits rfl nofun rfl (by decide)
  have t6 : Runs envS img.prog 0 6 0x100000 B3 K3 (.thr (B2.hd + 1) B4.thrown (B4.kThrown K3) B4 K3 B4.w [0]) := by
   show Runs envS img.prog 0 6 0x100000 B3 K3 (End.aft B3.w.length (.thr B4.hd B4.thrown (B4.kThrown K3) B4 K3 B4.w []))
   exact .gcOn (F := F0) (o := .gcCheck) (B := B3) rfl fits rfl rfl can3 h (by decide) (by decide) (by show (gcOf _ _ _ _ _ _ _ _ 0).pre _ _ _; rw [gcOf_pre]; exact pre1) t7
  have th := body t6
  exact ⟨r, Kr, w, upto (.caught (gs := [0]) (R := .ret r Kr w []) (v := none) (F := F0) (B := B2) rfl fits rfl nofun rfl (by decide) (by decide) th (Nat.le_refl _) l), k16, k17, e16.trans r9, e17, em⟩

/-- **The machine makes the cons, arms a handler with the cons in V9, collects with the parked word as its only holder, throws, and comes back with the cons where the collector has put it**: in the
other space, with its words, the heap as the next collection asks. -/
theorem moved_run : GoesK env.kern code 0x400000 m1 [] (fun m' _ => m'.pc = back ∧ m'.sp = m1.sp ∧ ∃ q : Nat, m'.reg 0 = UInt64.ofNat (q + 1) ∧ Is m'.mem (m'.reg 24) q) := by
  obtain ⟨r, Kr, w, h, k16, k17, r16, r17, rm⟩ := whole
  refine (settled_returns (H := Hg) (l0 := []) settled placed (F := F0) rfl h (.inl (by decide +kernel)) entry (by decide +kernel) (L := [⟨0, 0, 0⟩]) rfl win0 rfl trivial rfl).mono ?_
  intro m' l' ⟨h1, h2, _, h4, h5, _⟩
  obtain ⟨q, g1, g⟩ := gc0.1
  refine ⟨h1.trans ((st_ok settled).gcod (b := 0xC0000) (by decide) _), h2, q, (h4 16 0 rfl (by decide) k16).trans (r16.trans g1), ?_⟩
  rw [h4 17 24 rfl (by decide) k17, r17]; exact g.agree fun x hx => (h5 x hx).trans (by rw [rm])

end DemoPk
end A64proof
