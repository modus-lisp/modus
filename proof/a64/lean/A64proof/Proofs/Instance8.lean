import A64proof.Check
import A64proof.Proofs.Instance3

/-!
# Two concrete runs with addresses found the way that code made at run time finds them

`DemoS`: the handler traps call their routines through the words `pushV` and `popV`.  Function 0 puts the addresses there, arms a handler and calls
function 1, which throws; it lands, arms another, clears it, and returns 42.  `DemoT`: `Demo3`'s program with the overflow's tail loading the callee's
own address.  `slots_run` and `abs_run` have no hypothesis left.
-/
namespace A64proof
open Mvmproof

namespace DemoS
open Demo (env m0 s0 K0 back entry win0 fs)

def u : UInt64 := UInt64.ofNat (Demo.base + 4 * Demo.pushAt)
def p : UInt64 := UInt64.ofNat (Demo.base + 4 * Demo.popAt)
def b0 : Array Ins := #[.op (.li 0 pushV), .op (.li 1 u), .op (.store 0 1 3), .op (.li 0 popV), .op (.li 1 p), .op (.store 0 1 3),
  .setjmp (some u), .br (.bnnull 16) 9, .call 1, .setjmp (some u), .clearH (some p), .op (.li 16 42), .ret]
def b1 : Array Ins := #[.longjmp (some p)]

def words [Loc] (ent adr : Nat → Nat) (a : Nat) : Ins → List UInt32
  | .setjmp _ => setjmpT (viaT 0xF90)
  | .longjmp _ => longjmpT (viaT 0xF98)
  | .clearH _ => clearT (viaT 0xF98)
  | i => Demo.words ent adr 0 0 a i

def starts [Loc] : Nat → List Ins → List Nat
  | a, [] => [a]
  | a, i :: l => a :: starts (a + (words (fun _ => 0) (fun _ => 0) 0 i).length) l
def entN (n : Nat) (h : n ≤ 256) (a : Nat) (b : Array Ins) : Array Nat := letI := Loc.of n h; (starts (a + prologueT.length) b.toList).toArray
def e0 : Nat := Demo.e0
def adr0 : Array Nat := entN 1 (by decide) e0 b0
def e1 : Nat := (adr0.getD 13 0 + 3) / 4 * 4
def adr1 : Array Nat := entN 0 (by decide) e1 b1
def fnWords (n : Nat) (h : n ≤ 256) (adr : Array Nat) (b : Array Ins) : List UInt32 :=
  letI := Loc.of n h
  prologueT ++ (List.range b.size).flatMap fun i => words (fun g => if g = 0 then e0 else e1) (adr.getD · 0) (adr.getD i 0) (b.getD i .ret)
def code : Array UInt32 :=
  (Demo.padTo e1 (Demo.padTo e0 (hPushT ++ hPopT) ++ fnWords 1 (by decide) adr0 b0) ++ fnWords 0 (by decide) adr1 b1).toArray
def img : Img := { code := code, base := Demo.base, fns := #[⟨1, e0, e0, b0, adr0, #[]⟩, ⟨0, e1, e1, b1, adr1, #[]⟩] }
theorem placed : Placed img.prog img.code.toList img.base img.ent img.obj img.adr img.cch := Img.placedB_sound (by decide +kernel)

/-! ## The bytecode's run -/

def F0 : Fn := ⟨1, b0.toList⟩
def F1 : Fn := ⟨0, b1.toList⟩

/-- The memory with the two addresses in it. -/
def M : Nat → UInt8 := writeN (writeN (fun _ => 0) pushV u 8) popV p 8

theorem own (a : UInt64) (h : a = pushV ∨ a = popV) (i : Nat) (hi : i < 8) : env.O (a + i.toUInt64) := by
  rcases h with rfl | rfl
  · exact Demo3.low_word (n := 8) (.inr (by decide)) i hi
  · exact Demo3.low_word (n := 8) (.inr (by decide)) i hi
theorem viaU {s : S} (h : s.mem = M) : Via env s pushV (some u) := fun w e => by
  cases e; exact ⟨own _ (.inl rfl), by rw [h]; decide +kernel⟩
theorem viaP {s : S} (h : s.mem = M) : Via env s popV (some p) := fun w e => by
  cases e; exact ⟨own _ (.inr rfl), by rw [h]; decide +kernel⟩

theorem can {K : Nat → Bool} {o : Op} {s : S} (h : o.ok) (h1 : Covered o = true) (h2 : ∀ v ∈ uses o, K v = false) (h3 : Mvmproof.reads s o = []) (h4 : Mvmproof.writes s o = [])
    (h5 : InAlloc o = false) (h6 : InCheck o = false) : Can env K s o :=
  ⟨h, h1, h2, by simp [h3], by simp [h4], by simp [h5], by simp [h6]⟩
theorem canS {K : Nat → Bool} {s : S} {a : UInt64} (h2 : K 0 = false ∧ K 1 = false) (h : s.reg 0 = a) (ha : a = pushV ∨ a = popV) : Can env K s (.store 0 1 3) :=
  ⟨show okReg 0 ∧ okReg 1 ∧ 3 < 4 by decide, by decide, by simp [uses, h2], by simp [Mvmproof.reads], by
    simp only [Mvmproof.writes, List.mem_singleton]; rintro p rfl i hi; dsimp only at hi ⊢; rw [h]; exact own a ha i (by simpa using hi), by simp [InAlloc], by simp [InCheck]⟩

theorem fits {n l z : Nat} (hn : n ≤ 1) (hl : l ≤ 1) (hz : 1000 ≤ z) : Fits n l z := by unfold Fits localsOf; omega

variable {B : Act} {K : Nat → Bool}

def Done : End → Prop
  | .ret r Kr w => r.reg 16 = 42 ∧ Kr 16 = false ∧ w = []
  | _ => False
def Ex (pc : Nat) (B : Act) (K : Nat → Bool) : Prop := ∃ R, Runs env img.prog 0 pc 0x100000 B K R ∧ Done R

theorem hu {K : Nat → Bool} (a : K 16 = false) (b : K 19 = false) : ∀ v ∈ uses (.bnull 16), K v = false := fun v hv => by
  simp only [uses, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption

/-- Armed and cleared. -/
theorem second (h0 : B.stack = []) (h3 : B.hd = 0) (h4 : B.hd0 = 0) (h5 : B.w = []) (hm : B.s.mem = M) (hk : K 19 = false) : Ex 9 B K := by
  have hf : Fits 1 B.stack.length 0x100000 := by rw [h0]; exact fits (by decide) (by decide) (by decide)
  have ht : tpOf env B.w = fs := by rw [h5]; rfl
  refine ⟨_, .setjmp (F := F0) rfl hf rfl (viaU hm) ht hk (by omega)
    (.clearH (F := F0) rfl hf rfl (viaP hm) ht (by show B.hd0 < B.hd + 1; omega)
      (.op (F := F0) (o := .li 16 42) rfl hf rfl (can (show okReg 16 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl nofun
        (.ret (F := F0) rfl hf rfl (by show B.hd + 1 - 1 = B.hd0; omega)))) nofun, rfl, ?_, h5⟩
  simp [kAfter, kdef, defs, kO, aliasMov, kill]

/-- Armed, and thrown to. -/
theorem first (h0 : B.stack = []) (h3 : B.hd = 0) (h4 : B.hd0 = 0) (h5 : B.w = []) (hm : B.s.mem = M) (hn : B.s.reg 19 = Demo.nil) (hk : K 19 = false) : Ex 6 B K := by
  have hf : Fits 1 B.stack.length 0x100000 := by rw [h0]; exact fits (by decide) (by decide) (by decide)
  have ht : tpOf env B.w = fs := by rw [h5]; rfl
  have b : ∃ s Kt K', Runs env img.prog 0 7 0x100000 (arm K B) (kill K 16) (.thr (B.hd + 1) s Kt { arm K B with s := (arm K B).s.clobber } K' B.w) ∧ s.mem = B.s.mem ∧
      s.reg 19 = Demo.nil ∧ Kt 19 = false := by
    have c : Runs env img.prog 1 0 (down F0.n B.stack.length 0x100000) (Act.goIn { arm K B with s := (arm K B).s.clobber } B.stack) (kIn (kAfter (.bnnull 16) (kill K 16))) _ :=
      .longjmp (F := F1) rfl (by rw [h0]; show Fits 0 0 (0x100000 - 112 - (80 + 8 * 1) - 16 * 0); exact fits (by decide) (by decide) (by decide)) rfl (viaP hm) ht (Nat.succ_pos B.hd)
    refine ⟨_, _, _, .brNext (F := F0) (o := .bnnull 16) (t := 9) (s' := (arm K B).s.clobber) rfl hf rfl rfl (show okReg 16 by decide)
      (hu (by simp [kill]) (by simp [kill, other, hk])) (by simp [step, branch, arm, S.set, upd, S.clobber]) (.callT (gs := []) (F := F0) rfl hf rfl (by decide +kernel) c), rfl, hn, ?_⟩
    simp [Mvmproof.Act.kThrown, kIn, kAfter, kdef, defs, kO, kill, other, hk]
  obtain ⟨s, Kt, K', b, bm, bn, bk⟩ := b
  let B1 : Act := { arm K B with s := (arm K B).s.clobber }
  obtain ⟨R, r, q⟩ : Ex 9 { land B s Kt B1 B.w with s := (land B s Kt B1 B.w).s.clobber } (kAfter (.bnnull 16) (kLand Kt B1 K')) :=
    second (by simp [land, B1, arm, h0]) h3 h4 h5 (bm.trans hm) (by simp [kAfter, kdef, defs, kO, kLand, bk])
  refine ⟨R, .caught (gs := []) (F := F0) rfl hf rfl (viaU hm) ht hk (by omega) b (Nat.le_refl _) (.brJump (F := F0) (o := .bnnull 16) (t := 9) rfl
    (by rw [show (land (B.mvs env.gc []) s Kt B1 B.w).stack = [] by simp [land, B1, arm, h0]]; exact fits (by decide) (by decide) (by decide)) rfl rfl (show okReg 16 by decide)
    (hu (by simp [kLand]) (by simp [kLand, bk])) ?_ r), q⟩
  have : (tW != Demo.nil) = true := by decide
  simp [step, branch, land, S.clobber, bn, this]
  rfl

theorem ex_op {pc : Nat} {o : Op} {s' : S} (h0 : B.stack = []) (hi : F0.body[pc]? = some (.op o)) (hc : Can env K B.s o) (hs : step B.s o = .next s')
    (h : Ex (pc + 1) { B with s := outS o B.s s' } (kAfter o K)) (hb : pairOf B.s.reg o = none := by rfl) : Ex pc B K :=
  have ⟨R, r, q⟩ := h
  ⟨R, .op (F := F0) rfl (by rw [h0]; exact fits (by decide) (by decide) (by decide)) hi hc hs (by rw [hb]; nofun) r, q⟩

theorem start_ok : Ex 0 (start s0 [] none 0 0 []) K0 := by
  refine ex_op (o := .li 0 pushV) rfl rfl (can (show okReg 0 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl ?_
  refine ex_op (o := .li 1 u) rfl rfl (can (show okReg 1 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl ?_
  refine ex_op (o := .store 0 1 3) rfl rfl (canS ⟨by decide, by decide⟩ rfl (.inl rfl)) rfl ?_
  refine ex_op (o := .li 0 popV) rfl rfl (can (show okReg 0 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl ?_
  refine ex_op (o := .li 1 p) rfl rfl (can (show okReg 1 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl ?_
  refine ex_op (o := .store 0 1 3) rfl rfl (canS ⟨by decide, by decide⟩ rfl (.inr rfl)) rfl ?_
  exact first rfl rfl rfl rfl rfl rfl (by decide)

/-- **A concrete run, with nothing assumed**: 42 in x0. -/
theorem slots_run : GoesK env.kern img.code.toList img.base m0 [] (fun m' _ => m'.pc = back ∧ m'.sp = m0.sp ∧ m'.reg 0 = 42 ∧ Win fs [⟨0, 0, 0⟩] m'.mem) := by
  obtain ⟨R, h, q⟩ := start_ok
  cases R with
  | ret r Kr w' gs =>
    cases gs with
    | cons => exact q.elim
    | nil =>
    exact (function_returns placed (F := F0) rfl h (.inl (by decide +kernel)) entry Demo.sp0 (L := [⟨0, 0, 0⟩]) (l := []) rfl win0 rfl trivial).mono
      fun m' l' h => ⟨h.1, h.2.1, (h.2.2.2.1 16 0 rfl (by decide) q.2.1).trans q.1, h.2.2.2.2.2.2.1⟩
  | _ => exact q.elim
end DemoS

namespace DemoT
open Demo3
open Demo (env fs back win0)

def code : Array UInt32 := letI := Loc.of 0 (by decide)
  (Demo.padTo e1 (fnWords adr0 body0) ++ fnWords adr1 body1 ++
    clampT ((adr0.getD 6 0 + 4 : Nat) - (t1 + 28 : Nat) : Int) ++ genT 1 2 (loadImm 16 (Demo.base + 4 * e1)) ((site2 + 1 : Nat) - (t2 + ((loadImm 16 (Demo.base + 4 * e1)).length + 15) : Nat) : Int)).toArray
def img : Img := { Demo3.img with code := code }
theorem placed : Placed Demo3.img.prog img.code.toList Demo3.img.base Demo3.img.ent Demo3.img.obj Demo3.img.adr Demo3.img.cch :=
  Img.placedB_sound (I := img) (by decide +kernel)

/-- **`demo3_runs` for the other words**, with nothing assumed. -/
theorem abs_run : GoesK env.kern img.code.toList Demo.base m3 [] (fun m' _ => m'.pc = back ∧ m'.sp = m3.sp ∧ m'.reg 0 = 2 ∧ readZ m'.mem lim 8 = 0x2000 ∧
    Win fs [⟨0, 0, 0⟩] m'.mem) := by
  obtain ⟨R, h, q⟩ := start_ok
  cases R with
  | ret r Kr w' gs =>
    cases gs with
    | cons => exact q.elim
    | nil =>
    obtain ⟨q1, q2, q3, q4⟩ := q
    refine (function_returns placed (show Demo3.img.prog.fn 0 = some F from rfl) h (.inl (by decide +kernel)) entry (by decide +kernel) (L := [⟨0, 0, 0⟩]) (l := []) rfl win0 rfl trivial).mono ?_
    intro m' l' h
    refine ⟨h.1, h.2.1, (h.2.2.2.1 16 0 rfl (by decide) q2).trans q1, ?_, h.2.2.2.2.2.2.1⟩
    exact (Demo3.readZ_agree fun i hi => h.2.2.2.2.1 _ (low_word (.inl (by decide)) i hi)).trans q3
  | _ => exact q.elim
end DemoT
end A64proof
