import A64proof.Proofs.Instance3

/-!
# The same for the shared-store guard, with more than one thread

The process says that it has threads, and this one's window is not the main thread's; its heap is 64 KiB at `heapA` or `heapB`.  Function 0 stores an
object of its own into another of its own, a shared one into a shared one, and moves a shared word from one shared vector to another: the guard lets each
through.  Then it moves two words, the second an object of its own: the guard refuses, and nothing is stored.  Function 1 stores an object of its own
into a shared one: refused.  `demo4_move` and `demo4_store` have no hypothesis left.
-/
namespace A64proof
namespace Demo4
open Mvmproof Demo Demo3

def heapA : UInt64 := 0x70000000
def heapB : UInt64 := 0x70100000
/-- A cons in the thread's heap, and one that is not. -/
def own : UInt64 := 0x70000101
def shared : UInt64 := 0x50000001
/-- Two vectors that are not. -/
def src : UInt64 := 0x50001009
def dst : UInt64 := 0x50002009

def mv : Mvmproof.BOp := .move 3 0 2 0 1 0
def body0 : Array Ins := #[
  .op (.li 4 shared), .op (.li 1 own), .op (.setcar 1 1), .op (.setcar 4 4),
  .op (.li 2 src), .op (.li 3 dst), .op (.li 0 0), .op (.li 1 2), .blk mv,
  .op (.li 1 4), .blk mv, .ret]
def body1 : Array Ins := #[.op (.li 4 shared), .op (.li 1 own), .op (.setcar 4 1), .ret]

/-! ## The words -/

/-- The guard's routine is first, the card marking's behind it. -/
def cardAt : Nat := guardSub.length
def e0 : Nat := (cardAt + cardSub.length + 3) / 4 * 4

def words4 [Loc] (a : Nat) : Ins → List UInt32
  | .op o => if InBarrier o then emitG (-((a + gEnd o - 1 : Nat) : Int)) ((cardAt + cardTarget o : Nat) - (a + (emitG 0 0 o).length - 1 : Nat) : Int) o else emit o
  | .blk o => emitBlk (-((a + guardAt o : Nat) : Int)) ((cardAt + 116 : Nat) - (a + (emitBlk 0 0 o).length - 1 : Nat) : Int) o
  | _ => retT

def starts4 [Loc] : Nat → List Ins → List Nat
  | a, [] => [a]
  | a, i :: l => a :: starts4 (a + (words4 0 i).length) l

def adrOf (a : Nat) (b : Array Ins) : Array Nat := letI := Loc.of 0 (by decide); (starts4 (a + prologueT.length) b.toList).toArray
def adr0 : Array Nat := adrOf e0 body0
def e1 : Nat := (adr0.getD 12 0 + 3) / 4 * 4
def adr1 : Array Nat := adrOf e1 body1

def fnWords (adr : Array Nat) (b : Array Ins) : List UInt32 :=
  letI := Loc.of 0 (by decide)
  prologueT ++ (List.range b.size).flatMap fun i => words4 (adr.getD i 0) (b.getD i .ret)

def code : Array UInt32 := (padTo e1 (padTo e0 (guardSub ++ cardSub) ++ fnWords adr0 body0) ++ fnWords adr1 body1).toArray

def img : Img := { code := code, base := base, fns := #[⟨0, e0, e0, body0, adr0, #[]⟩, ⟨0, e1, e1, body1, adr1, #[]⟩] }
theorem placed : Placed img.prog img.code.toList img.base img.ent img.obj img.adr img.cch := Img.placedB_sound (by decide +kernel)

/-! ## The process -/

/-- There are threads. -/
def g4 : Nat → UInt8 := fun x => if x = 0x10000DB8 then 1 else 0
def env4 : Env := { env with g := g4 }

theorem env4_ok : env4.Ok where
  hi := env_ok.hi
  cfg := env_ok.cfg
  apart := env_ok.apart
  tab h := absurd (show tbl env4.g = 0 by decide +kernel) h
  bitsT := env_ok.bitsT
  hT := env_ok.hT
  bits cfg hc h := by
    rcases hc with rfl | rfl
    · exact absurd (show cw env4.g 0xE18 = 0 by decide +kernel) h
    · exact absurd (show cw env4.g 0xE40 = 0 by decide +kernel) h

theorem threads : readZ env4.g thr 4 ≠ 0 := by decide +kernel

/-- The words between the stack and the window, and the guard's in the window. -/
theorem own_word {a : UInt64} {n : Nat} (h : 0x50000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80000000 ∨ 0x90005040 ≤ a.toNat ∧ a.toNat + n ≤ 0x90005068) (i : Nat) (hi : i < n) :
    env4.O (a + i.toUInt64) := by
  have e : (a + i.toUInt64).toNat = a.toNat + i := by
    rw [toNat_add, show i.toUInt64.toNat = i by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega]; omega
  refine ⟨.inr (by show 0x40100000 ≤ _; omega), fun h' => ?_⟩
  rcases h' with h' | h'
  · have := cfg_lt h'; omega
  · rw [hw_iff, hs_iff, toNat_sub, e, show fs.toNat = 0x80000000 from rfl] at h'; omega

theorem gwin_own (i : Nat) (hi : i < 40) : env4.O (gwin fs + i.toUInt64) := own_word (.inr (by decide +kernel)) i hi

theorem lets {M : Nat → UInt8} {v t : UInt64} (h : ¬ Mine M fs v ∨ Mine M fs t) : env4.Lets fs M v t := .inr (.inr (.inr ⟨fun i hi => gwin_own i (by omega), h⟩))
theorem refuses {M : Nat → UInt8} {v t : UInt64} (h : v &&& 5 = 1 ∧ Mine M fs v ∧ ¬ Mine M fs t) : env4.Refuses fs M v t :=
  ⟨gwin_own, threads, h.1, by decide, h.2.1, h.2.2⟩

/-- At the start: the thread's three words, and a shared object and one of its own in the vector `src`. -/
def M0 : Nat → UInt8 :=
  write64 (write64 (write64 (write64 (write64 g4 (gwin fs) heapA) (gwin fs + 8) heapB) (gwin fs + 16) 0x10000) (src + 7) shared) (src + 15) own

theorem M0_cfg {x : UInt64} (h : Cfg x) : M0 x.toNat = g4 x.toNat := by
  have := cfg_lt h
  have a0 : (gwin fs).toNat = 0x90005040 := by decide +kernel
  have a1 : (gwin fs + 8).toNat = 0x90005048 := by decide +kernel
  have a2 : (gwin fs + 16).toNat = 0x90005050 := by decide +kernel
  have a3 : (src + 7).toNat = 0x50001010 := by decide +kernel
  have a4 : (src + 15).toNat = 0x50001018 := by decide +kernel
  unfold M0
  rw [wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega)]

def m4 (e : Nat) : A := { m0 with pc := UInt64.ofNat (base + 4 * e), mem := M0 }
def s4 : S := { s0 with mem := M0 }

theorem entry (e : Nat) : @Entry (Loc.of 0 (by decide)) env4 K0 s4 [] none (m4 e) := by
  letI := Loc.of 0 (by decide)
  refine ⟨env4_ok, fun v p hp hk => ?_, ⟨rfl, rfl⟩, rfl, by show 0x40000000 + 112 + 80 ≤ 0x40100000; decide, by show 0x40100000 + 16 * 0 ≤ 0x40100000; decide,
    fun _ _ => rfl, fun _ h => M0_cfg h, fun j w h => ?_, fun w h => ?_⟩
  · have : v = 19 := by simpa [K0] using hk
    subst this; cases hp; rfl
  · simp at h
  · cases h

theorem win4 (e : Nat) : Win fs [⟨0, 0, 0⟩] (m4 e).mem := by
  show Win fs _ M0
  refine ⟨[], ⟨0, 0, 0⟩, rfl, by decide, ⟨by decide +kernel, fun i f h => ?_⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp at h

/-! ## The runs -/

def bodyOf : Nat → List Ins := fun f => if f = 0 then body0.toList else body1.toList

variable {f pc : Nat} {B : Act} {K : Nat → Bool} {Q : End → Prop}

def Ex (f pc : Nat) (B : Act) (K : Nat → Bool) (Q : End → Prop) : Prop := ∃ R, Runs env4 img.prog f pc 0x100000 B K R ∧ Q R

theorem fits {k : Nat} (h0 : B.stack = []) (hk : k < 8) : Fits 0 (B.stack.length + k) 0x100000 := by
  rw [h0]; show 112 + (80 + 8 * 0) + 16 * (0 + k) + 16 ≤ 0x100000; omega

theorem ex_li {d : Nat} {w : UInt64} (hf : img.prog.fn f = some ⟨0, bodyOf f⟩) (h0 : B.stack = []) (hi : (bodyOf f)[pc]? = some (.op (.li d w))) (hd : okReg d)
    (h : Ex f (pc + 1) { B with s := outS (.li d w) B.s (B.s.set d w) } (kAfter (.li d w) K) Q) : Ex f pc B K Q :=
  have ⟨R, r, q⟩ := h
  ⟨R, .op (o := .li d w) hf (fits (k := 0) h0 (by decide)) hi ⟨hd, rfl, by simp [uses], by simp [Mvmproof.reads], by simp [Mvmproof.writes], nofun, nofun⟩ rfl nofun r, q⟩

/-- A store the guard lets through. -/
theorem ex_setcar {d q : Nat} (hf : img.prog.fn f = some ⟨0, bodyOf f⟩) (h0 : B.stack = []) (hw : B.w = []) (hi : (bodyOf f)[pc]? = some (.op (.setcar d q))) (hd : okReg d ∧ okReg q)
    (hk : K d = false ∧ K q = false) (ha : 0x50000000 ≤ (B.s.reg d - 1).toNat ∧ (B.s.reg d - 1).toNat + 8 ≤ 0x80000000)
    (hl : ¬ Mine B.s.mem fs (B.s.reg q) ∨ Mine B.s.mem fs (B.s.reg d))
    (h : Ex f (pc + 1) { B with s := { B.s with mem := write64 B.s.mem (B.s.reg d - 1) (B.s.reg q) }.clobber } (kAfter (.setcar d q) K) Q) : Ex f pc B K Q := by
  obtain ⟨R, r, q'⟩ := h
  refine ⟨R, .op (o := .setcar d q) hf (fits (k := 0) h0 (by decide)) hi ⟨hd, rfl, by simp [uses, hk], by simp [Mvmproof.reads], fun p hp i hi => ?_, nofun, nofun⟩ rfl
    (fun p hp => ?_) r, q'⟩
  · obtain rfl : p = (B.s.reg d - 1, 8) := by simpa [Mvmproof.writes] using hp
    exact own_word (.inl ha) i hi
  · cases hp; rw [hw]; exact lets hl

def Vec (a : UInt64) (n : Nat) : Prop := 0x50000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80000000
instance (a : UInt64) (n : Nat) : Decidable (Vec a n) := by unfold Vec; infer_instance

/-- It stopped at a word 0, with the memory of a refusal at instruction `p`. -/
def Refd (p : Nat) (M : Nat → UInt8) : End → Prop
  | .stop i s _ w => i = 0 ∧ s.mem = refMem M fs (img.prog.site f p) ∧ w = []
  | _ => False

/-- Memory after the two stores, and after the first move. -/
def M2 : Nat → UInt8 := write64 (write64 M0 (own - 1) own) (shared - 1) shared
def M3 : Nat → UInt8 := moveB M2 (dst + 7) (src + 7) 8

/-- The second move. -/
theorem second (h0 : B.stack = []) (hw : B.w = []) (hm : B.s.mem = M3) (r0 : B.s.reg 0 = 0) (r1 : B.s.reg 1 = 4) (r2 : B.s.reg 2 = src) (r3 : B.s.reg 3 = dst)
    (hk : ∀ v, v < 4 → K v = false) : Ex 0 10 B K (Refd (f := 0) 10 M3) := by
  have e1 : mv.rd B.s.reg = (src + 7, 16) := by
    show (elW (B.s.reg 2) (B.s.reg 0), 8 * (sarW (B.s.reg 1) 1).toNat) = _; rw [r0, r1, r2]; decide +kernel
  have e2 : mv.wr B.s.reg = (dst + 7, 16) := by
    show (elW (B.s.reg 3) (B.s.reg 0), 8 * (sarW (B.s.reg 1) 1).toNat) = _; rw [r0, r1, r3]; decide +kernel
  have e3 : ∀ j, (blkPairs B.s.reg B.s.mem mv).2 j = (read64 M3 (src + 7 + UInt64.ofNat (8 * j)), dst) := fun j => by
    show (read64 B.s.mem ((mv.rd B.s.reg).1 + _), B.s.reg 3) = _; rw [e1, r3, hm]
  have e4 : (blkPairs B.s.reg B.s.mem mv).1 = 2 := by show (sarW (B.s.reg 1) 1).toNat = 2; rw [r1]; decide +kernel
  refine ⟨_, .blkR (o := mv) (J := 1) (F := ⟨0, bodyOf 0⟩) rfl (fits (k := 0) h0 (by decide)) rfl (by decide) (fun v hv => ?_) ⟨?_, ?_, fun _ => ?_, nofun⟩ (fun i hi => ?_)
    (fits h0 (by decide)) (by rw [e4]; decide) (fun j hj => ?_) ?_, rfl, by rw [hw, hm]; rfl, hw⟩
  · have : v = 3 ∨ v = 0 ∨ v = 2 ∨ v = 0 ∨ v = 1 := by simpa [mv, Mvmproof.BOp.uses] using hv
    exact hk v (by omega)
  · rw [e2]; decide +kernel
  · rw [e1]; decide +kernel
  · rw [r1]; decide
  · rw [e1] at hi ⊢; exact own_word (.inl (by decide +kernel)) i hi
  · obtain rfl : j = 0 := by omega
    rw [e3, hw, hm]; exact lets (by decide +kernel)
  · rw [e3, hw, hm]; exact refuses (by decide +kernel)

/-- The first. -/
theorem first (h0 : B.stack = []) (hw : B.w = []) (hm : B.s.mem = M2) (r0 : B.s.reg 0 = 0) (r1 : B.s.reg 1 = 2) (r2 : B.s.reg 2 = src) (r3 : B.s.reg 3 = dst)
    (hk : ∀ v, v < 4 → K v = false) : Ex 0 8 B K (Refd (f := 0) 10 M3) := by
  have e1 : mv.rd B.s.reg = (src + 7, 8) := by
    show (elW (B.s.reg 2) (B.s.reg 0), 8 * (sarW (B.s.reg 1) 1).toNat) = _; rw [r0, r1, r2]; decide +kernel
  have e2 : mv.wr B.s.reg = (dst + 7, 8) := by
    show (elW (B.s.reg 3) (B.s.reg 0), 8 * (sarW (B.s.reg 1) 1).toNat) = _; rw [r0, r1, r3]; decide +kernel
  have e3 : ∀ j, (blkPairs B.s.reg B.s.mem mv).2 j = (read64 M2 (src + 7 + UInt64.ofNat (8 * j)), dst) := fun j => by
    show (read64 B.s.mem ((mv.rd B.s.reg).1 + _), B.s.reg 3) = _; rw [e1, r3, hm]
  have e4 : (blkPairs B.s.reg B.s.mem mv).1 = 1 := by show (sarW (B.s.reg 1) 1).toNat = 1; rw [r1]; decide +kernel
  obtain ⟨R, r, q⟩ := ex_li (f := 0) (pc := 9) (B := { B with s := Mvmproof.stepB B.s mv }) (K := K) (d := 1) (w := 4) rfl h0 rfl (by decide)
    (second h0 hw (by show moveB B.s.mem (mv.wr B.s.reg).1 (mv.rd B.s.reg).1 (mv.wr B.s.reg).2 = M3; rw [e1, e2, hm]; rfl) r0 rfl r2 r3 fun v hv => by
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp [kAfter, kdef, defs, kO, aliasMov, kill, other, hk])
  refine ⟨R, .blk (o := mv) (F := ⟨0, bodyOf 0⟩) rfl (fits (k := 0) h0 (by decide)) rfl (by decide) (fun v hv => ?_) ⟨?_, ?_, fun _ => ?_, nofun⟩ (fun i hi => ?_) (fun i hi => ?_)
    (fun _ _ => fits h0 (by decide)) (fun j hj => ?_) r, q⟩
  · have : v = 3 ∨ v = 0 ∨ v = 2 ∨ v = 0 ∨ v = 1 := by simpa [mv, Mvmproof.BOp.uses] using hv
    exact hk v (by omega)
  · rw [e2]; decide +kernel
  · rw [e1]; decide +kernel
  · rw [r1]; decide
  · rw [e2] at hi ⊢; exact own_word (.inl (by decide +kernel)) i hi
  · rw [e1] at hi ⊢; exact own_word (.inl (by decide +kernel)) i hi
  · rw [e4] at hj
    obtain rfl : j = 0 := by omega
    rw [e3, hw, hm]; exact lets (by decide +kernel)

theorem run0 : Ex 0 0 (start s4 [] none 0 0 []) K0 (Refd (f := 0) 10 M3) := by
  refine ex_li rfl rfl rfl (by decide) (ex_li rfl rfl rfl (by decide) ?_)
  refine ex_setcar rfl rfl rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine ex_setcar rfl rfl rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine ex_li rfl rfl rfl (by decide) (ex_li rfl rfl rfl (by decide) (ex_li rfl rfl rfl (by decide) (ex_li rfl rfl rfl (by decide) ?_)))
  exact first rfl rfl rfl rfl rfl rfl rfl (by decide +kernel)

theorem store (h0 : B.stack = []) (hw : B.w = []) (hm : B.s.mem = M0) (r1 : B.s.reg 1 = own) (r4 : B.s.reg 4 = shared) (hk : ∀ v ∈ [4, 1], K v = false) :
    Ex 1 2 B K (Refd (f := 1) 2 M0) :=
  ⟨_, .opR (o := .setcar 4 1) (p := (B.s.reg 1, B.s.reg 4)) (F := ⟨0, bodyOf 1⟩) rfl (fits (k := 0) h0 (by decide)) rfl rfl (show okReg 4 ∧ okReg 1 by decide) hk rfl
    (by rw [hw, hm, r1, r4]; exact refuses (by decide +kernel)), rfl, by rw [hw, hm]; rfl, hw⟩

theorem run1 : Ex 1 0 (start s4 [] none 0 0 []) K0 (Refd (f := 1) 2 M0) :=
  ex_li rfl rfl rfl (by decide) (ex_li rfl rfl rfl (by decide) (store rfl rfl rfl rfl rfl (by decide +kernel)))

theorem pad4 (f : Nat) : img.prog.pad f = none := by
  show (img.fns[f]?.bind fun F => if img.reds.contains f then some (UInt64.ofNat (img.base + 4 * F.ent + 8)) else none) = none
  cases img.fns[f]? with
  | none => rfl
  | some F => exact if_neg (by simp [show img.reds = #[] from rfl])

/-- What the machine has done at a refusal at instruction `p` of function `f`: it is at a word 0, and the program's memory is `M` but for the two words. -/
theorem at_end {p e : Nat} {M : Nat → UInt8} (hf : img.prog.fn f = some ⟨0, bodyOf f⟩) (hp : (m4 e).pc.toNat = img.base + 4 * img.ent f)
    (h : Ex f 0 (start s4 [] none 0 0 []) K0 (Refd (f := f) p M)) :
    GoesK env4.kern img.code.toList img.base (m4 e) [] (fun m' _ => fetch img.code.toList img.base m'.pc.toNat = some 0 ∧
      ∀ a : UInt64, env4.O a → m'.mem a.toNat = refMem M fs (img.prog.site f p) a.toNat) := by
  obtain ⟨R, r, q⟩ := h
  cases R with
  | stop i s Kt w =>
    obtain ⟨rfl, q2, rfl⟩ := q
    refine (function_stops placed hf r (.inl ⟨pad4 f, hp⟩) (entry e) (by show m0.sp.toNat = 0x40000000 + 0x100000; decide +kernel) (L := [⟨0, 0, 0⟩]) (l := []) rfl (win4 e) rfl trivial).mono ?_
    exact fun m' l' h => ⟨h.1, fun a ha => by rw [h.2.2.1 a ha, q2]⟩
  | ret => exact q.elim
  | thr => exact q.elim
  | exit => exact q.elim
  | away => exact q.elim
  | coll => exact q.elim

theorem word_at {M M' : Nat → UInt8} (h : ∀ a : UInt64, env4.O a → M' a.toNat = M a.toNat) {a : UInt64}
    (ha : 0x50000000 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x80000000 ∨ 0x90005040 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x90005068) : read64 M' a = read64 M a :=
  @read64_agree (Loc.of 0 (by decide)) _ _ _ fun i hi => h _ (own_word ha i hi)

/-- **The move refused, with nothing assumed**: the machine is at a word 0; the two stores and the first move are done; of the second move nothing is; the window has the
mark and the site's address. -/
theorem demo4_move : GoesK env4.kern img.code.toList img.base (m4 e0) [] (fun m' _ => fetch img.code.toList img.base m'.pc.toNat = some 0 ∧
    read64 m'.mem (own - 1) = own ∧ read64 m'.mem (shared - 1) = shared ∧ read64 m'.mem (dst + 7) = shared ∧ read64 m'.mem (dst + 15) = 0 ∧
    read64 m'.mem (gwin fs + 24) = 1 ∧ read64 m'.mem (gwin fs + 32) = img.prog.site 0 10) := by
  refine (at_end (f := 0) rfl (by decide +kernel) run0).mono fun m' _ ⟨h1, h2⟩ => ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [word_at h2 (by decide +kernel)]; decide +kernel)

/-- **The store refused, with nothing assumed.** -/
theorem demo4_store : GoesK env4.kern img.code.toList img.base (m4 e1) [] (fun m' _ => fetch img.code.toList img.base m'.pc.toNat = some 0 ∧
    read64 m'.mem (shared - 1) = 0 ∧ read64 m'.mem (gwin fs + 24) = 1 ∧ read64 m'.mem (gwin fs + 32) = img.prog.site 1 2) := by
  refine (at_end (f := 1) rfl (by decide +kernel) run1).mono fun m' _ ⟨h1, h2⟩ => ⟨h1, ?_, ?_, ?_⟩ <;>
    (rw [word_at h2 (by decide +kernel)]; decide +kernel)

end Demo4
end A64proof
