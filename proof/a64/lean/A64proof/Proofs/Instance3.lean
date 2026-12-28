import A64proof.Proofs.Instance2

/-!
# The same for the slow ways

A function that asks for a stop, comes by a `yield`, which clamps the allocation limit, and adds two words whose sum does not fit: the
function behind the checked arithmetic is called.  `demo3_runs` has no hypothesis left.
-/
namespace A64proof
namespace Demo3
open Mvmproof Demo

/-- The first word: with 2 more it does not fit. -/
def big : UInt64 := 0x7FFFFFFFFFFFFFFE

def bodyOf (o1 o2 : Int) : Array Ins := #[
  .op (.li 3 stopFlag), .op (.li 4 1), .op (.store 3 4 2),
  .op (.li 18 0x1000), .op (.li 1 big), .op (.li 2 2),
  .x (.poll o1 false),
  .x (.chk false 5 1 2 o2),      -- V5 := what function 1 says
  .op (.mov 16 5), .ret]
/-- Behind the sum: it gives its second argument. -/
def body1 : Array Ins := #[.op (.mov 16 1), .ret]

def words3 [Loc] (a : Nat) : Ins → List UInt32
  | .x o => emitX o
  | i => words (fun _ => 0) (fun _ => 0) 0 0 a i

def starts3 [Loc] : Nat → List Ins → List Nat
  | a, [] => [a]
  | a, i :: l => a :: starts3 (a + (words3 0 i).length) l

def adrOf (a : Nat) (b : Array Ins) : Array Nat := letI := Loc.of 0 (by decide); (starts3 (a + prologueT.length) b.toList).toArray
def adr0 : Array Nat := adrOf 0 (bodyOf 0 0)
def e1 : Nat := (adr0.getD 10 0 + 3) / 4 * 4
def adr1 : Array Nat := adrOf e1 body1
/-- The tails. -/
def t1 : Nat := adr1.getD 2 0
def t2 : Nat := t1 + 29
def o1 : XOp := .poll ((t1 : Int) - (adr0.getD 6 0 + 3 : Nat)) false
def site2 : Nat := letI := Loc.of 0 (by decide); adr0.getD 7 0 + (XOp.chk false 5 1 2 0).site
def body0 : Array Ins := bodyOf ((t1 : Int) - (adr0.getD 6 0 + 3 : Nat)) ((t2 : Int) - site2)

def fnWords (adr : Array Nat) (b : Array Ins) : List UInt32 :=
  letI := Loc.of 0 (by decide)
  prologueT ++ (List.range b.size).flatMap fun i => words3 (adr.getD i 0) (b.getD i .ret)

def code : Array UInt32 := letI := Loc.of 0 (by decide)
  (padTo e1 (fnWords adr0 body0) ++ fnWords adr1 body1 ++
    clampT ((adr0.getD 6 0 + 4 : Nat) - (t1 + 28 : Nat) : Int) ++ genT 1 2 (genAdrT (base + 4 * e1 + 3)) ((site2 + 1 : Nat) - (t2 + 18 : Nat) : Int)).toArray

def img : Img := { code := code, base := base, fns := #[⟨0, 0, 0, body0, adr0, #[]⟩, ⟨0, e1, e1, body1, adr1, #[]⟩], gen := fun _ => some 1, stw := true }
theorem placed : Placed img.prog img.code.toList img.base img.ent img.obj img.adr img.cch := Img.placedB_sound (by decide +kernel)

def m3 : A := { m0 with pc := UInt64.ofNat base }

theorem entry : @Entry (Loc.of 0 (by decide)) env K0 s0 [] none m3 := by
  letI := Loc.of 0 (by decide)
  refine ⟨env_ok, fun v p hp hk => ?_, ⟨rfl, rfl⟩, rfl, by decide, by decide, fun _ _ => rfl, fun _ _ => rfl, fun j w h => ?_, fun w h => ?_⟩
  · have : v = 19 := by simpa [K0] using hk
    subst this; cases hp; rfl
  · simp at h
  · cases h

/-- The bytes below the collector's words, and the ones between them and the end of that page. -/
theorem low_own {x : UInt64} (h : 0x10000000 ≤ x.toNat ∧ x.toNat < 0x10000C00 ∨ 0x10000F00 ≤ x.toNat ∧ x.toNat < 0x10001000) : env.O x := by
  refine ⟨.inl (by show _ < 0x40000000; omega), fun h' => ?_⟩
  rcases h' with h' | h'
  · rcases h' with h' | h' | h'
    · rw [toNat_sub, show hdr.toNat = 0x10000CE0 from rfl] at h'; omega
    · rw [toNat_sub, show thr.toNat = 0x10000DB8 from rfl] at h'; omega
    · refine h' fun cfg hc => ?_
      rw [toNat_sub]
      rcases hc with rfl | rfl | rfl
      · rw [show ((0x10000000 : UInt64) + UInt64.ofNat 0xE00).toNat = 0x10000E00 from rfl]; omega
      · rw [show ((0x10000000 : UInt64) + UInt64.ofNat 0xE18).toNat = 0x10000E18 from rfl]; omega
      · rw [show ((0x10000000 : UInt64) + UInt64.ofNat 0xE40).toNat = 0x10000E40 from rfl]; omega
  · have := win_lt h'; omega

theorem low_word {a : UInt64} {n : Nat} (h : 0x10000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x10000C00 ∨ 0x10000F00 ≤ a.toNat ∧ a.toNat + n ≤ 0x10001000) (i : Nat) (hi : i < n) :
    env.O (a + i.toUInt64) := by
  have e : (a + i.toUInt64).toNat = a.toNat + i := by
    rw [toNat_add, show i.toUInt64.toNat = i by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega]; omega
  exact low_own (by omega)

theorem cnt_own (i : Nat) (h : i < 4) : env.O (fs + nargsA + i.toUInt64) := by
  have e : (fs + nargsA + i.toUInt64).toNat = 0x90000150 + i := by
    rw [toNat_add, show (fs + nargsA).toNat = 0x90000150 from by decide +kernel, show i.toUInt64.toNat = i by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega]; omega
  refine ⟨.inr (by show 0x40100000 ≤ _; omega), fun h' => ?_⟩
  rcases h' with h' | h'
  · have := cfg_lt h'; omega
  · rw [hw_iff, hs_iff, toNat_sub, e, show fs.toNat = 0x80000000 from rfl] at h'; omega

/-! ## The run -/

def F : Fn := ⟨0, body0.toList⟩

variable {pc : Nat} {B : Act} {K : Nat → Bool} {Q : End → Prop}

def Ex (pc : Nat) (B : Act) (K : Nat → Bool) (Q : End → Prop) : Prop := ∃ R, Runs env img.prog 0 pc 0x100000 B K R ∧ Q R

theorem fits (h0 : B.stack = []) : Fits F.n B.stack.length 0x100000 := by
  rw [h0]; show 112 + (80 + 8 * 0) + 16 * 0 + 16 ≤ 0x100000; decide

theorem ex_op {o : Op} {s' : S} (h0 : B.stack = []) (hi : F.body[pc]? = some (.op o)) (hc : Can env K B.s o) (hs : step B.s o = .next s')
    (h : Ex (pc + 1) { B with s := outS o B.s s' } (kAfter o K) Q) (hb : pairOf B.s.reg o = none := by rfl) : Ex pc B K Q :=
  have ⟨R, r, q⟩ := h; ⟨R, .op (F := F) rfl (fits h0) hi hc hs (by rw [hb]; nofun) r, q⟩

theorem ex_li {d : Nat} {w : UInt64} (h0 : B.stack = []) (hi : F.body[pc]? = some (.op (.li d w))) (hd : okReg d)
    (h : Ex (pc + 1) { B with s := outS (.li d w) B.s (B.s.set d w) } (kAfter (.li d w) K) Q) : Ex pc B K Q :=
  ex_op h0 hi (can hd rfl (by simp [uses]) rfl rfl rfl rfl) rfl h

/-- Where the limit goes. -/
def lim : UInt64 := 0x10000078

/-- It returned, with 2 in VR and the limit put by. -/
def Done : End → Prop
  | .ret r Kr w => r.reg 16 = 2 ∧ Kr 16 = false ∧ readZ r.mem lim 8 = 0x2000 ∧ w = []
  | _ => False

/-- The function behind the sum. -/
theorem run1 {z : Nat} {B : Act} {K : Nat → Bool} (hf : Fits 0 B.stack.length z) (h1 : K 1 = false) (h : B.hd = B.hd0) :
    ∃ r Kr, Runs env img.prog 1 0 z B K (.ret r Kr B.w) ∧ r.reg 16 = B.s.reg 1 ∧ r.mem = B.s.mem ∧ Kr 16 = false := by
  refine ⟨_, _, .op (F := ⟨0, body1.toList⟩) (o := .mov 16 1) rfl hf rfl (can (show okReg 16 ∧ okReg 1 by decide) rfl (by simp [uses, h1]) rfl rfl rfl rfl) rfl nofun
    (.ret (F := ⟨0, body1.toList⟩) rfl hf rfl h), rfl, rfl, ?_⟩
  simp [kAfter, kdef, defs, kO, aliasMov, kill, other, h1]

/-- The memory at the sum: the stop asked for, the limit put by. -/
def M1 : Nat → UInt8 := writeN (fun _ => 0) stopFlag 1 4
def M2 : Nat → UInt8 := writeN M1 lim 0x2000 8

/-- From the sum on. -/
theorem sum (h0 : B.stack = []) (hd : B.hd = B.hd0) (hw : B.w = []) (h1 : B.s.reg 1 = big) (h2 : B.s.reg 2 = 2) (k1 : K 1 = false) (k2 : K 2 = false) (hm : B.s.mem = M2) :
    Ex 7 B K Done := by
  obtain ⟨r, Kr, hr, r16, rm, k16⟩ := run1 (z := down F.n (2 + B.stack.length) 0x100000) (B := (genU env B 1 2).goIn (none :: none :: B.stack)) (K := kIn (kGen K))
    (by rw [h0]; show 112 + (80 + 8 * 0) + 16 * 0 + 16 ≤ 0x100000 - 112 - (80 + 8 * 0) - 16 * 2; decide) (by simp [kIn, kGen]) rfl
  have r16 : r.reg 16 = 2 := r16.trans h2
  have rm : r.mem = writeN M2 (fs + nargsA) 2 4 := by rw [rm, ← hm]; rfl
  let B' : Act := gotA B 5 r B.w
  have k5 : kGot K Kr 5 5 = false := by simp [kGot, kill]
  refine ⟨_, .slow (gs := []) (F := F) (o := .chk false 5 1 2 ((t2 : Int) - site2)) (d := 5) (a := 1) (b := 2) (g := 1) rfl (fits h0)
    ⟨rfl, ⟨.add, rfl, rfl⟩, (by decide +kernel), (by rw [h0]; show 112 + (80 + 8 * 0) + 16 * (2 + 0) + 16 ≤ 0x100000; decide), (by rw [hw]; rfl), cnt_own, k1, k2, (by
      show ¬ addOv (B.s.reg 1) (B.s.reg 2) = false; rw [h1, h2]; decide +kernel)⟩ hr k16
    (.op (F := F) (o := .mov 16 5) (B := B') rfl (fits h0) rfl (can (show okReg 16 ∧ okReg 5 by decide) rfl (by simp [uses, k5]) rfl rfl rfl rfl) rfl nofun
      (.ret (F := F) rfl (fits h0) rfl hd)), ?_, ?_, ?_, hw⟩
  · show r.reg 16 = 2; exact r16
  · simp [kAfter, kdef, defs, kO, aliasMov, kill, other, k5]
  · show readZ r.mem lim 8 = 0x2000; rw [rm]; decide +kernel

/-- From the `yield` on. -/
theorem yield (h0 : B.stack = []) (hd : B.hd = B.hd0) (hw : B.w = []) (h1 : B.s.reg 1 = big) (h2 : B.s.reg 2 = 2) (h18 : B.s.reg 18 = 0x1000)
    (k1 : K 1 = false) (k2 : K 2 = false) (k18 : K 18 = false) (hm : B.s.mem = M1) : Ex 6 B K Done := by
  have hl : limA fs M1 = lim := by decide +kernel
  have hs : clampS fs B.s = ⟨upd B.s.reg 18 0, none, none, M2⟩ := by
    unfold clampS; rw [h18, if_neg (by decide), hm, hl]; rfl
  obtain ⟨R, r, q⟩ := sum (B := { B with s := clampS fs B.s }) (K := K) h0 hd hw (by rw [hs]; exact h1) (by rw [hs]; exact h2) k1 k2 (by rw [hs])
  refine ⟨R, .pollS (F := F) rfl (fits h0) rfl (by decide +kernel) rfl (by rw [hw]; rfl) k18 (low_word (.inr (by decide))) (by rw [hm]; decide +kernel) (fun _ => ⟨fun p hp => ?_, ?_⟩) r, q⟩
  · rw [hm, show clampRds env.fs M1 = [(modeA, 4), (0x10000F08, 8)] by decide +kernel] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact low_word (.inr (by decide))
  · rw [hm, show limA env.fs M1 = lim from hl]; exact low_word (.inl (by decide))

theorem start_ok : Ex 0 (start s0 [] none 0 0 []) K0 Done := by
  refine ex_li rfl rfl (by decide) (ex_li rfl rfl (by decide) ?_)
  refine ex_op (o := .store 3 4 2) rfl rfl ⟨show okReg 3 ∧ okReg 4 ∧ 2 < 4 by decide, by decide, ?_, by simp [Mvmproof.reads], ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ rfl ?_
  · simp [uses, kAfter, kdef, defs, kO, aliasMov, kill, other]
  · intro p hp i hi
    have : p = (stopFlag, 4) := by simpa [Mvmproof.writes, S.set, upd, outS, S.clobber, InBarrier, InAlloc] using hp
    subst this; exact low_word (.inr (by decide)) i hi
  suffices h : ∀ B K, B.stack = [] → B.hd = B.hd0 → B.w = [] → B.s.mem = M1 → Ex 3 B K Done from h _ _ rfl rfl rfl (by
    show writeN (fun _ => 0) (0x10000FC8 : UInt64) 1 (2 ^ 2) = M1; unfold M1; rfl)
  intro B K h0 hd hw hm
  refine ex_li h0 rfl (by decide) (ex_li h0 rfl (by decide) (ex_li h0 rfl (by decide) ?_))
  exact yield h0 hd hw rfl rfl rfl (by simp [kAfter, kdef, defs, kO, aliasMov, kill, other]) (by simp [kAfter, kdef, defs, kO, aliasMov, kill, other])
    (by simp [kAfter, kdef, defs, kO, aliasMov, kill, other]) hm

theorem readZ_agree {f g : Nat → UInt8} {a : UInt64} {w : Nat} (h : ∀ i : Nat, i < w → f (a + i.toUInt64).toNat = g (a + i.toUInt64).toNat) : readZ f a w = readZ g a w := by
  unfold Mvmproof.readZ; congr 1
  exact @foldr_agree (Loc.of 0 (by decide)) _ _ _ fun i hi => by rw [h i (List.mem_range.mp hi)]

/-- **The run in the machine, with nothing assumed**: from `m3` back to `back`, 2 in x0 and the limit, doubled, in its word. -/
theorem demo3_runs : GoesK env.kern img.code.toList img.base m3 [] (fun m' _ => m'.pc = back ∧ m'.sp = m3.sp ∧ m'.reg 0 = 2 ∧ readZ m'.mem lim 8 = 0x2000 ∧
    Win fs [⟨0, 0, 0⟩] m'.mem) := by
  obtain ⟨R, h, q⟩ := start_ok
  cases R with
  | ret r Kr w' gs =>
    cases gs with
    | cons => exact q.elim
    | nil =>
    obtain ⟨q1, q2, q3, q4⟩ := q
    refine (function_returns placed (show img.prog.fn 0 = some F from rfl) h (.inl (by decide +kernel)) entry (by decide +kernel) (L := [⟨0, 0, 0⟩]) (l := []) rfl win0 rfl trivial).mono ?_
    intro m' l' h
    refine ⟨h.1, h.2.1, (h.2.2.2.1 16 0 rfl (by decide) q2).trans q1, ?_, h.2.2.2.2.2.2.1⟩
    exact (readZ_agree fun i hi => h.2.2.2.2.1 _ (low_word (.inl (by decide)) i hi)).trans q3
  | thr => exact q.elim
  | exit => exact q.elim
  | stop => exact q.elim
  | away => exact q.elim
  | coll => exact q.elim

end Demo3
end A64proof
