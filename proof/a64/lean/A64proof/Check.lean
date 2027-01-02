import A64proof.Proofs.Call

/-!
# Is a program in memory?  A check, and its proof

`Img` is a whole image as the translator made it (`bin/dump-image`): its native words and, for each
function, its instructions, where each one's words start, and what the slot cache may hold there.
`placedB` looks at every instruction's words; when it says `true`, `Placed` holds (`placedB_sound`),
so `function_returns` and `function_throws` are about that image.
-/
namespace A64proof
open Mvmproof

/-- The words of the code, `len` of them.  Code made at run time is far from the image, so there may be none at a place (`none`): the
theorem's list of words has a 0 there, which the CPU refuses. -/
structure Code where
  word : Nat → Option UInt32
  len : Nat

namespace Code
def ofArray (a : Array UInt32) : Code := ⟨fun i => a[i]?, a.size⟩
instance : Coe (Array UInt32) Code := ⟨ofArray⟩
def get (c : Code) (i : Nat) : Option UInt32 := if i < c.len then c.word i else none
def getD (c : Code) (i : Nat) (d : UInt32) : UInt32 := (c.get i).getD d
def toList (c : Code) : List UInt32 := (List.range c.len).map fun i => (c.word i).getD 0

theorem get_toList {c : Code} {i : Nat} {w : UInt32} (h : c.get i = some w) : c.toList[i]? = some w := by
  unfold Code.get at h
  split at h
  · rename_i hi; simp [toList, List.getElem?_range hi, h]
  · cases h

theorem ofArray_toList (a : Array UInt32) : (ofArray a).toList = a.toList := by
  apply List.ext_getElem
  · simp [toList, ofArray]
  · intro i h1 h2; simp at h2; simp [toList, ofArray, h2]
end Code

structure FnI where
  n : Nat
  ent : Nat
  obj : Nat
  body : Array Ins
  /-- one more than `body` -/
  adr : Array Nat
  cch : Array Cache
  deriving Inhabited

structure Img where
  code : Code
  base : Nat
  fns : Array FnI
  /-- `Prog.gen`, `Prog.stw` -/
  gen : Gen → Option Nat := fun _ => none
  stw : Bool := false
  /-- the JIT's thunks, by the index of the first word -/
  thks : Array (Nat × Thk) := #[]
  /-- the functions whose call pads were patched -/
  reds : Array Nat := #[]

namespace Img

def ent (I : Img) (f : Nat) : Nat := (I.fns[f]?.map (·.ent)).getD 0
def obj (I : Img) (f : Nat) : Nat := (I.fns[f]?.map (·.obj)).getD 0
def adr (I : Img) (f i : Nat) : Nat := ((I.fns[f]?.map (·.adr)).getD #[]).getD i 0
def cch (I : Img) (f i : Nat) : Cache := ((I.fns[f]?.map (·.cch)).getD #[]).getD i []

/-- The `save-ctx` of function `f` whose way back is at `w`. -/
def labIn (I : Img) (w : UInt64) (f : Nat) : Option (Nat × Nat) :=
  ((List.range ((I.fns[f]?.map (·.body.size)).getD 0)).find? fun p =>
    (match (I.fns[f]?.bind (·.body[p]?)) with | some (.saveCtx _) => true | _ => false) && w.toNat == I.base + 4 * (I.adr f p + ctxBack)).map (f, ·)

def prog (I : Img) : Prog where
  fn f := I.fns[f]?.map fun F => ⟨F.n, F.body.toList⟩
  ptr w := I.fns.findIdx? fun F => I.base + 4 * F.obj + 3 == w.toNat
  thk w := (I.thks.find? fun t => I.base + 4 * t.1 + 3 == w.toNat).map (·.2)
  pad f := I.fns[f]?.bind fun F => if I.reds.contains f then some (UInt64.ofNat (I.base + 4 * F.ent + 8)) else none
  lab w := (List.range I.fns.size).findSome? (I.labIn w)
  sig f p := UInt64.ofNat (I.base + 4 * (I.adr f p + sigEntry))
  gen := I.gen
  stw := I.stw
  site f p := match I.fns[f]?.bind (·.body[p]?) with
    | some i => UInt64.ofNat (I.base + 4 * (I.adr f p + gSite i))
    | none => 0

/-! ## The check -/

/-- The words `c` are at index `i`. -/
def atB (code : Code) (i : Nat) : List UInt32 → Bool
  | [] => true
  | x :: c => code.get i == some x && atB code (i + 1) c

/-- The words `t` from `a`, then NOPs up to `b`. -/
def fitB (code : Code) (a : Nat) (t : List UInt32) (b : Nat) : Bool :=
  let j := a + t.length
  decide (j ≤ b) && atB code a t && atB code j (List.replicate (b - j) eNop)

/-- The signed 26-bit offset in the word at `p`. -/
def off26 (code : Code) (p : Nat) : Int := sext ((code.getD p 0).toNat % 2 ^ 26) 26

def r26 (k : Int) : Bool := decide (-2 ^ 25 ≤ k) && decide (k < 2 ^ 25)
def r19 (k : Int) : Bool := decide (-2 ^ 18 ≤ k) && decide (k < 2 ^ 18)

/-- The routine `sub` is `e` words before where a branch at `p` by `k` goes. -/
def linkB (code : Code) (base p e : Nat) (k : Int) (sub : List UInt32) : Bool :=
  let j := ((p : Int) + k - e).toNat
  r26 k && decide ((p : Int) + k = j + e) && decide (base + 4 * (j + sub.length) < 2 ^ 64) && atB code j sub

/-- `CallH` -/
def hcW (code : Code) (p off : Nat) : Option UInt64 → List UInt32
  | none => [eBl (off26 code p)]
  | some _ => viaT off
def hcB (code : Code) (base p : Nat) (T : List UInt32) : Option UInt64 → Bool
  | none => linkB code base p 0 (off26 code p) T
  | some w => let s := (w.toNat - base) / 4; w.toNat == base + 4 * s && decide (base + 4 * (s + T.length) < 2 ^ 64) && atB code s T

/-- The call in a cold call's stub, at word `p`. -/
def calleeW (code : Code) (base p : Nat) : Callee → List UInt32
  | .fn _ => [eBl (off26 code p)]
  | .cell x => callCT (((x.toNat / 4096 : Nat) : Int) - ((base + 4 * p) / 4096 : Nat)) x.toNat
def calleeB (code : Code) (base : Nat) (ent : Nat → Nat) (p : Nat) : Callee → Bool
  | .fn g => r26 (off26 code p) && decide ((p : Int) + off26 code p = ent g)
  | .cell x => let off : Int := ((x.toNat / 4096 : Nat) : Int) - ((base + 4 * p) / 4096 : Nat)
    decide (-2 ^ 20 ≤ off) && decide (off < 2 ^ 20) && decide (x.toNat % 8 = 0)

def opB [Loc] (code : Code) (base a b : Nat) (o : Op) : Bool :=
  if InBarrier o then
    let l := (emitG 0 0 o).length
    let k := off26 code (a + l - 1)
    let g := off26 code (a + gEnd o - 1)
    let t := emitG g k o
    fitB code a t b && linkB code base (a + t.length - 1) (cardTarget o) k cardSub && linkB code base (a + gEnd o - 1) 0 g guardSub
  else if InAlloc o then
    let s := off26 code (a + siteAt o + 1)
    let k := off26 code (a + siteAt o + 3)
    fitB code a (emitA s k o) b && linkB code base (a + siteAt o + 1) 0 s (bitSub 0xE18) &&
      (!isConsA o || linkB code base (a + siteAt o + 3) 0 k (bitSub 0xE40))
  else fitB code a (if InCheck o then emitC o else emit o) b

def slotB [Loc] (code : Code) (C : Cache) (a b d s : Nat) : Bool :=
  fitB code a (emitF (.slotRef d s)) b ||
    C.any fun e => e.1 == s && decide (okReg e.2) && (phys e.2).isSome && (phys d).isSome && fitB code a (slotCT d e.2) b

/-- `Tail` -/
def tailB [Loc] (code : Code) (base i : Nat) (o : XOp) (T : Int → List UInt32) (n : Nat) : Bool :=
  let s := (((i + o.site : Nat) : Int) + o.far).toNat
  let k : Int := ((i + o.site + 1 : Nat) : Int) - (s + n : Nat)
  r26 k && decide (((i + o.site : Nat) : Int) + o.far = s) && atB code s (T k) && decide (base + 4 * (s + n + 1) < 2 ^ 64)

def insB [Loc] (code : Code) (base : Nat) (ent adr : Nat → Nat) (C : Cache) (a b : Nat) : Ins → Bool
  | .op o => opB code base a b o
  | .br o t =>
    let off : Int := (adr t : Int) - (a + (brT o 0).length - 1 : Nat)
    let T := brT o off
    r19 off && decide (((a + T.length : Nat) : Int) - 1 + off = adr t) && fitB code a T b
  | .bchk x d v t =>
    let off : Int := (adr t : Int) - (a + (bchkT x d v 0).length - 1 : Nat)
    let T := bchkT x d v off
    r19 off && decide (((a + T.length : Nat) : Int) - 1 + off = adr t) && fitB code a T b
  | .fr (.slotRef d s) => slotB code C a b d s
  | .fr o => fitB code a (emitF o) b
  | .call g => let off : Int := (ent g : Int) - a
    r26 off && fitB code a [eBl off] b
  | .callInd r => fitB code a (callIndT r) b
  | .callC x =>
    let off : Int := ((x.toNat / 4096 : Nat) : Int) - ((base + 4 * a) / 4096 : Nat)
    decide (-2 ^ 20 ≤ off) && decide (off < 2 ^ 20) && decide (x.toNat % 8 = 0) && fitB code a (callCT off x.toNat) b
  | .ret => fitB code a retT b
  | .x o => fitB code a (emitX o) b
  | .f o => fitB code a (emitFp o) b
  | .lane o => fitB code a (emitLane o) b
  | .blk o =>
    let g := off26 code (a + guardAt o)
    let T := emitBlk g (off26 code (a + (emitBlk 0 0 o).length - 1)) o
    (!o.barrier || (linkB code base (a + T.length - 1) 116 (off26 code (a + (emitBlk 0 0 o).length - 1)) cardSub && linkB code base (a + guardAt o) 0 g guardSub)) &&
      fitB code a T b
  | .b o =>
    let p := a + (preB o).length + 1
    let ms := off26 code p
    linkB code base p 0 ms (bitSub 0xE18) && fitB code a (emitB ms o) b
  | .setCenv r => fitB code a (setCenvT r) b
  | .getCenv d => fitB code a (getCenvT d) b
  | .movH d s => fitB code a (movHT d s) b
  | .enterH np hs => fitB code a (enterHT hs (np - 4)) b
  | .cold pre ce post t =>
    let off : Int := (adr t : Int) - a
    let so := off26 code (a + 1)
    let s := ((a : Int) + 1 + so).toNat
    let p := s + 1 + (lineT pre).length
    let T := stubT pre post (calleeW code base p ce)
    r19 off && r26 so && decide ((a : Int) + 1 + so = s) && calleeB code base ent p ce &&
      atB code s T && decide (base + 4 * (s + T.length) < 2 ^ 64) && fitB code a [eAdr 15 off, eB26 so] b
  | .setjmp v => hcB code base (a + 5) hPushT v && fitB code a (setjmpT (hcW code (a + 5) 0xF90 v)) b
  | .longjmp v => hcB code base (a + 12) hPopT v && fitB code a (longjmpT (hcW code (a + 12) 0xF98 v)) b
  | .clearH v => hcB code base (a + 5) hPopT v && fitB code a (clearT (hcW code (a + 5) 0xF98 v)) b
  | .copyArgs => fitB code a copyT b
  | .sys k => fitB code a (sysT k) b
  | .sysA k => fitB code a (sysAT k) b
  | .clock q => fitB code a (clockT q) b
  | .page => fitB code a pageT b
  | .jit => fitB code a jitT b
  | .serial => fitB code a serialT b
  | .exit => fitB code a exitT b
  | .setTp => fitB code a setTpT b
  | .trap o => fitB code a (trapT o) b
  | .wake => fitB code a (trapT true) b
  | .look off => tailB code base a (.poll off false) clampT 28 && fitB code a (lookT off) b
  | .clone => fitB code a cloneT b
  | .signals => fitB code a sigT b
  | .saveCtx q => fitB code a (saveCtxT q) b
  | .restoreCtx q => fitB code a (restoreCtxT q) b
  | .stop o => fitB code a (stopT o) b
  | .other _ => false

def padB (code : Code) (a b : Nat) : Bool :=
  let n := (code.getD (a + 3) 0).toNat / 32 % 65536 - 0x5200
  b == a + 4 && (atB code a (padT none) || (decide (n < 256) && atB code a (padT (some n))))

def tgtB (cch : Nat → Cache) : Ins → Bool
  | .br _ t | .bchk _ _ _ t | .cold _ _ _ t => (cch t).isEmpty
  | _ => true

/-- The slow ways: `C` is the cache behind the instruction. -/
def slowB [Loc] (I : Img) (i : Nat) (C : Cache) : Ins → Bool
  | .x o =>
    (match o.gen with
      | some (k, _, a, b) => match I.gen k with
        | some g =>
          let e := I.base + 4 * I.obj g
          (decide (e + 3 < 2 ^ 32) && tailB I.code I.base i o (genT a b (genAdrT (e + 3))) 18 ||
            decide (e < 2 ^ 64) && tailB I.code I.base i o (genT a b (loadImm 16 e)) ((loadImm 16 e).length + 15)) && C.all fun e => decide (e.2 ≤ 16)
        | none => true
      | none => true) &&
    (match o with
      | .poll _ p => !I.stw || (tailB I.code I.base i o (pollT p) (pollN p) && C.all fun e => decide (e.2 ≤ 16))
      | _ => true)
  | _ => true

def fnB (I : Img) (f : Nat) (F : FnI) : Bool :=
  if h : F.n ≤ 256 then
    letI := Loc.of F.n h
    (if I.reds.contains f then atB I.code F.ent patchT && decide (I.base + 4 * (F.ent + 4) < 2 ^ 64) else F.ent == F.obj || padB I.code F.ent F.obj) && (I.base + 4 * F.obj) % 16 == 0 &&
    F.adr.getD 0 0 == F.obj + prologueT.length && atB I.code F.obj prologueT &&
    F.adr.all (fun a => decide (I.base + 4 * a < 2 ^ 64)) && (F.cch.getD 0 []).isEmpty &&
    (List.range F.body.size).all fun i => match F.body[i]? with
      | some x => slowB I (F.adr.getD i 0) (F.cch.getD (i + 1) []) x && (!x.spec || (insB I.code I.base I.ent (I.adr f) (F.cch.getD i []) (F.adr.getD i 0) (F.adr.getD (i + 1) 0) x &&
          tgtB (I.cch f) x && (F.cch.getD (i + 1) []).all fun e => ((F.cch.getD i []).next x).contains e))
      | none => true
  else false

/-- A thunk's words, and the 24 with its cache are below 2^64. -/
def thkB (I : Img) (t : Nat × Thk) : Bool :=
  decide (t.2.idx < 2 ^ 32) && decide (I.base + 4 * I.obj t.2.to < 2 ^ 64) && (I.base + 4 * t.1) % 16 == 0 &&
  atB I.code t.1 (thunkT t.2.cache t.2.idx (I.base + 4 * I.obj t.2.to)) && decide (I.base + 4 * (t.1 + 24) < 2 ^ 64)

def placedB (I : Img) : Bool :=
  decide (I.base < 2 ^ 64) && I.thks.all I.thkB && (List.range I.fns.size).all fun f => match I.fns[f]? with
    | some F => fnB I f F
    | none => true

/-! ## What it means -/

theorem atB_sound {code : Code} : ∀ {c : List UInt32} {i : Nat}, atB code i c = true → c <+: code.toList.drop i
  | [], _, _ => List.nil_prefix
  | x :: c, i, h => by
    simp only [atB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rest, hr⟩ := atB_sound h.2
    have h1 : code.toList[i]? = some x := Code.get_toList h.1
    obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.mp h1
    exact ⟨rest, by rw [List.drop_eq_getElem_cons hl, hx, ← hr]; rfl⟩

/-- Words, then NOPs. -/
def Fit (code : List UInt32) (a : Nat) (t : List UInt32) (b : Nat) : Prop :=
  HasAt code a t (a + t.length) ∧ ∃ k, HasAt code (a + t.length) (List.replicate k eNop) b

theorem fitB_sound {code : Code} {a b : Nat} {t : List UInt32} (h : fitB code a t b = true) : Fit code.toList a t b := by
  simp only [fitB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨rfl, atB_sound h.1.2⟩, _, by rw [List.length_replicate]; omega, atB_sound h.2⟩

theorem r26_sound {k : Int} (h : r26 k = true) : -2 ^ 25 ≤ k ∧ k < 2 ^ 25 := by
  simpa only [r26, Bool.and_eq_true, decide_eq_true_eq] using h
theorem r19_sound {k : Int} (h : r19 k = true) : -2 ^ 18 ≤ k ∧ k < 2 ^ 18 := by
  simpa only [r19, Bool.and_eq_true, decide_eq_true_eq] using h

theorem linkB_sound {code : Code} {base p e : Nat} {k : Int} {sub : List UInt32} (h : linkB code base p e k sub = true) :
    ∃ j : Nat, sub <+: code.toList.drop j ∧ base + 4 * (j + sub.length) < 2 ^ 64 ∧ (p : Int) + k = j + e ∧ -2 ^ 25 ≤ k ∧ k < 2 ^ 25 := by
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h5 := r26_sound h1
  exact ⟨((p : Int) + k - e).toNat, atB_sound h4, h3, h2, h5.1, h5.2⟩

theorem linkB_call {code : Code} {base p : Nat} {k : Int} {sub : List UInt32} (h : linkB code base p 0 k sub = true) :
    CallTo code.toList base p k sub := by
  obtain ⟨j, h1, h2, h3, h4⟩ := linkB_sound h
  exact ⟨h4, j, by omega, h1, h2⟩

theorem hcB_sound {code : Code} {base p off : Nat} {T : List UInt32} {v : Option UInt64} (h : hcB code base p T v = true) :
    CallH code.toList base p off T v (hcW code p off v) := by
  cases v with
  | none => exact ⟨_, rfl, linkB_call h⟩
  | some w =>
    simp only [hcB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨rfl, _, h.1.1, atB_sound h.2, h.1.2⟩

theorem calleeB_sound {code : Code} {base p : Nat} {ent : Nat → Nat} {ce : Callee} (h : calleeB code base ent p ce = true) :
    CalleeAt base ent p (calleeW code base p ce) ce := by
  cases ce with
  | fn g =>
    simp only [calleeB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, r26_sound h.1, h.2, rfl⟩
  | cell x =>
    simp only [calleeB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, h.1.1, h.1.2, by omega, h.2, rfl⟩

/-- An instruction's words, then NOPs. -/
def InsFit [Loc] (code : List UInt32) (base : Nat) (ent adr : Nat → Nat) (C : Cache) (a b : Nat) (i : Ins) : Prop :=
  ∃ j k, InsAt code base ent adr C a j i ∧ HasAt code j (List.replicate k eNop) b

set_option maxRecDepth 8000 in
theorem cardSub_len : cardSub.length = 136 := by decide

theorem opB_sound [Loc] {code : Code} {base a b : Nat} {o : Op} (h : opB code base a b o = true) :
    ∃ j k, OpAt code.toList base a j o ∧ HasAt code.toList j (List.replicate k eNop) b := by
  unfold opB at h; unfold OpAt opT
  by_cases h1 : InBarrier o = true
  · rw [if_pos h1] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h2, h3⟩, h4⟩ := h
    obtain ⟨x, k, y⟩ := fitB_sound h2
    have z := linkB_sound h3
    rw [cardSub_len] at z
    refine ⟨_, k, ⟨_, _, by rw [if_pos h1]; exact x, fun _ => (by unfold Linked; exact z), fun h2 => ?_, fun _ => linkB_call h4⟩, y⟩
    cases o <;> first | (cases h1; done) | (cases h2; done)
  · rw [if_neg h1] at h
    by_cases h2 : InAlloc o = true
    · rw [if_pos h2] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨h3, h4⟩, h5⟩ := h
      obtain ⟨x, k, y⟩ := fitB_sound h3
      refine ⟨_, k, ⟨_, _, by rw [if_neg h1, if_pos h2]; exact x, fun h => absurd h h1, fun _ => ⟨linkB_sound h4, fun hc => ?_⟩, fun h => absurd h h1⟩, y⟩
      rcases h5 with h5 | h5
      · rw [hc] at h5; cases h5
      · exact linkB_sound h5
    · rw [if_neg h2] at h
      obtain ⟨x, k, y⟩ := fitB_sound h
      exact ⟨_, k, ⟨0, 0, by rw [if_neg h1, if_neg h2]; exact x, fun h => absurd h h1, fun h => absurd h h2, fun h => absurd h h1⟩, y⟩

theorem tailB_sound [Loc] {code : Code} {base i n : Nat} {o : XOp} {T : Int → List UInt32} (h : tailB code base i o T n = true) : Tail code.toList base i o T n := by
  simp only [tailB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨_, _, r26_sound h1, h2, by omega, atB_sound h3, h4⟩

theorem insB_sound [Loc] {code : Code} {base : Nat} {ent adr : Nat → Nat} {C : Cache} {a b : Nat} {i : Ins}
    (h : insB code base ent adr C a b i = true) : InsFit code.toList base ent adr C a b i := by
  have F : ∀ {t}, Fit code.toList a t b → (∀ j, HasAt code.toList a t j → InsAt code.toList base ent adr C a j i) →
      InsFit code.toList base ent adr C a b i := fun ⟨x, k, y⟩ hh => ⟨_, k, hh _ x, y⟩
  cases i with
  | op o =>
    obtain ⟨j, k, x, y⟩ := opB_sound h
    exact ⟨j, k, x, y⟩
  | br o t =>
    simp only [insB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨x, k, y⟩ := fitB_sound h.2
    have := r19_sound h.1.1
    exact ⟨_, k, ⟨_, this.1, this.2, h.1.2, x⟩, y⟩
  | bchk x d v t =>
    simp only [insB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨x, k, y⟩ := fitB_sound h.2
    have := r19_sound h.1.1
    exact ⟨_, k, ⟨_, this.1, this.2, h.1.2, x⟩, y⟩
  | fr o =>
    cases o with
    | slotRef d s =>
      simp only [insB, slotB, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with h | ⟨⟨i, v⟩, he, ⟨⟨⟨rfl, h2⟩, h3⟩, h4⟩, h5⟩
      · exact F (fitB_sound h) fun j x => .inl x
      · exact F (fitB_sound h5) fun j x => .inr ⟨v, he, h2, h3, h4, x⟩
    | push _ | pop _ | slotSet _ _ | slotAref _ _ | enter _ => exact F (fitB_sound h) fun j x => x
  | call g =>
    simp only [insB, Bool.and_eq_true] at h
    have := r26_sound h.1
    exact F (fitB_sound h.2) fun j x => ⟨_, this.1, this.2, by omega, x⟩
  | callC x =>
    simp only [insB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact F (fitB_sound h.2) fun j y => ⟨_, h.1.1.1, h.1.1.2, by omega, h.1.2, y⟩
  | callInd _ | ret | x _ | f _ | lane _ | setCenv _ | getCenv _ | movH _ _ | enterH _ _ | copyArgs | sys _ | sysA _ | clock _ | page | jit | serial | exit | setTp | trap _ | clone | saveCtx _ | restoreCtx _ | stop _ => exact F (fitB_sound h) fun j x => x
  | wake => unfold insB at h; exact F (t := trapT true) (fitB_sound h) fun j x => x
  | look off =>
    simp only [insB, Bool.and_eq_true] at h
    exact F (fitB_sound h.2) fun j x => ⟨tailB_sound h.1, x⟩
  | signals =>
    unfold insB at h
    obtain ⟨x, k, y⟩ := fitB_sound h
    exact ⟨_, k, by unfold InsAt; exact x, y⟩
  | blk o =>
    simp only [insB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    refine F (fitB_sound h.2) fun j x => ⟨_, _, fun hB => ?_, x⟩
    rcases h.1 with h1 | h1
    · rw [hB] at h1; cases h1
    · have := linkB_sound h1.1; rw [cardSub_len] at this; rw [x.1]; exact ⟨this, linkB_call h1.2⟩
  | b o =>
    simp only [insB, Bool.and_eq_true] at h
    exact F (fitB_sound h.2) fun j x => ⟨_, linkB_sound h.1, x⟩
  | cold pre ce post t =>
    simp only [insB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    exact F (fitB_sound h8) fun j x => ⟨_, _, _, _, r19_sound h1, r26_sound h2, by omega, h4, calleeB_sound h5, atB_sound h6, h7, x⟩
  | setjmp | longjmp | clearH =>
    simp only [insB, Bool.and_eq_true] at h
    exact F (fitB_sound h.2) fun j x => ⟨_, hcB_sound h.1, x⟩
  | other _ => cases h

theorem padB_sound {code : Code} {a b : Nat} (h : padB code a b = true) :
    ∃ n, (∀ k, n = some k → k < 256) ∧ HasAt code.toList a (padT n) b := by
  unfold padB at h
  generalize (code.getD (a + 3) 0).toNat / 32 % 65536 - 0x5200 = n at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨rfl, h | ⟨h1, h2⟩⟩ := h
  · exact ⟨none, (fun _ h => nomatch h), by simp [padT], atB_sound h⟩
  · exact ⟨some n, (fun k e => by cases e; exact h1), by simp [padT], atB_sound h2⟩

/-- The check is right. -/
theorem placedB_sound {I : Img} (h : I.placedB = true) :
    Placed I.prog I.code.toList I.base I.ent I.obj I.adr I.cch := by
  simp only [placedB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hbase, ht⟩, h⟩ := h
  have key : ∀ {f F}, I.fns[f]? = some F → fnB I f F = true := by
    intro f F hF
    have := List.all_eq_true.mp h f (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hF).1)
    rw [hF] at this; exact this
  have adrE : ∀ {f F}, I.fns[f]? = some F → ∀ i, I.adr f i = F.adr.getD i 0 := by
    intro f F hF i; unfold adr; rw [hF]; rfl
  have cchE : ∀ {f F}, I.fns[f]? = some F → ∀ i, I.cch f i = F.cch.getD i [] := by
    intro f F hF i; unfold cch; rw [hF]; rfl
  have un : ∀ {f F}, I.fns[f]? = some F → ∃ h : F.n ≤ 256, letI := Loc.of F.n h
      (if I.reds.contains f then atB I.code F.ent patchT && decide (I.base + 4 * (F.ent + 4) < 2 ^ 64) else F.ent == F.obj || padB I.code F.ent F.obj) = true ∧ (I.base + 4 * F.obj) % 16 = 0 ∧ F.adr.getD 0 0 = F.obj + prologueT.length ∧
      atB I.code F.obj prologueT = true ∧ (∀ i, I.base + 4 * F.adr.getD i 0 < 2 ^ 64) ∧ F.cch.getD 0 [] = [] ∧
      (∀ (i : Nat) x, F.body[i]? = some x → slowB I (F.adr.getD i 0) (F.cch.getD (i + 1) []) x = true) ∧
      ∀ (i : Nat) x, F.body[i]? = some x → x.spec = true →
        insB I.code I.base I.ent (I.adr f) (F.cch.getD i []) (F.adr.getD i 0) (F.adr.getD (i + 1) 0) x = true ∧
        tgtB (I.cch f) x = true ∧ ∀ e ∈ F.cch.getD (i + 1) [], e ∈ (F.cch.getD i []).next x := by
    intro f F hF
    have hk := key hF
    unfold fnB at hk
    split at hk
    · rename_i hn
      refine ⟨hn, ?_⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hk
      refine ⟨h1, h2, h3, h4, fun i => ?_, h6, fun i x hx => ?_, fun i x hx hs => ?_⟩
      · rw [Array.getD_eq_getD_getElem?]
        cases hi : F.adr[i]? with
        | none => simpa using hbase
        | some y =>
          obtain ⟨hl, hy⟩ := Array.getElem?_eq_some_iff.mp hi
          have := Array.all_eq_true.mp h5 i hl
          rw [hy] at this; exact of_decide_eq_true this
      · have := List.all_eq_true.mp h7 i (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hx).1)
        rw [hx] at this
        exact (Bool.and_eq_true_iff.mp this).1
      · have := List.all_eq_true.mp h7 i (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hx).1)
        rw [hx] at this
        replace this := (Bool.and_eq_true_iff.mp this).2
        simp only [hs, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at this
        exact ⟨this.1.1, this.1.2, this.2⟩
    · cases hk
  have fnE : ∀ {f F'}, I.prog.fn f = some F' → ∃ F, I.fns[f]? = some F ∧ F' = ⟨F.n, F.body.toList⟩ := fun hf => by
    obtain ⟨F, hF, e⟩ := Option.map_eq_some_iff.mp hf; exact ⟨F, hF, e.symm⟩
  refine ⟨fun f F' hf => ?_, fun f F' hf hd => ?_, fun f c hd => ?_, fun f F' hf => ?_, fun f F' pc i hf hi hs => ?_, fun f => ?_, fun f F' pc i hf hi hs => ?_,
    fun f F' pc i t hf hi hs => ?_, fun f i => ?_, fun w g hg => ?_, fun w T hT => ?_, fun w f p h => ?_, fun _ _ _ _ _ => rfl,
    fun f F' p i hf hi _ => ?_, fun f F' p o k d a b g hf hi ho hg => ?_, fun f F' p off q hf hi hw => ?_⟩
  · obtain ⟨F, hF, rfl⟩ := fnE hf; exact (un hF).1
  · obtain ⟨F, hF, rfl⟩ := fnE hf
    have eE : I.ent f = F.ent := by unfold ent; rw [hF]; rfl
    have eO : I.obj f = F.obj := by unfold obj; rw [hF]; rfl
    obtain ⟨_, h1, _⟩ := un hF
    have hd : (I.fns[f]?.bind fun F => if I.reds.contains f then some (UInt64.ofNat (I.base + 4 * F.ent + 8)) else none) = none := hd
    rw [hF, Option.bind_some] at hd
    split at hd
    · cases hd
    · rename_i hr
      rw [if_neg hr] at h1
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rw [eE, eO]; exact h1.imp id padB_sound
  · obtain ⟨F, hF, hd⟩ := Option.bind_eq_some_iff.mp (show (I.fns[f]?.bind fun F => if I.reds.contains f then some (UInt64.ofNat (I.base + 4 * F.ent + 8)) else none) = some c from hd)
    have eE : I.ent f = F.ent := by unfold ent; rw [hF]; rfl
    obtain ⟨_, h1, _⟩ := un hF
    split at hd
    · rename_i hr
      cases hd
      rw [if_pos hr] at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      rw [eE]
      exact ⟨by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega), atB_sound h1.1, h1.2⟩
    · cases hd
  · obtain ⟨F, hF, rfl⟩ := fnE hf
    have eO : I.obj f = F.obj := by unfold obj; rw [hF]; rfl
    obtain ⟨_, _, _, h3, h4, _⟩ := un hF
    rw [eO, adrE hF]; exact ⟨h3, atB_sound h4⟩
  · obtain ⟨F, hF, rfl⟩ := fnE hf
    obtain ⟨h0, _, _, _, _, _, _, _, h7⟩ := un hF
    letI := Loc.of F.n h0
    have := (h7 pc i (by rw [← Array.getElem?_toList]; exact hi) hs).1
    rw [adrE hF, adrE hF, cchE hF]; exact insB_sound this
  · cases hF : I.fns[f]? with
    | none => unfold cch; rw [hF]; rfl
    | some F => obtain ⟨_, _, _, _, _, _, h6, _⟩ := un hF; rw [cchE hF]; exact h6
  · obtain ⟨F, hF, rfl⟩ := fnE hf
    obtain ⟨_, _, _, _, _, _, _, _, h7⟩ := un hF
    have := (h7 pc i (by rw [← Array.getElem?_toList]; exact hi) hs).2.2
    rw [cchE hF, cchE hF]; exact this
  · obtain ⟨F, hF, rfl⟩ := fnE hf
    obtain ⟨_, _, _, _, _, _, _, _, h7⟩ := un hF
    have := (h7 pc i (by rw [← Array.getElem?_toList]; exact hi) (by rcases hs with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl)).2.1
    rcases hs with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact List.isEmpty_iff.mp this
  · cases hF : I.fns[f]? with
    | none => unfold adr; rw [hF]; simpa using hbase
    | some F => obtain ⟨_, _, _, _, _, h5, _⟩ := un hF; rw [adrE hF]; exact h5 i
  · obtain ⟨hl, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hg
    have e : w.toNat = I.base + 4 * (I.fns[g]).obj + 3 := (beq_iff_eq.mp hp).symm
    have hF := Array.getElem?_eq_getElem hl
    have eO : I.obj g = (I.fns[g]).obj := by unfold obj; rw [hF]; rfl
    obtain ⟨_, _, h2, _⟩ := un hF
    rw [eO]; exact ⟨e, h2⟩
  · obtain ⟨⟨i, T'⟩, hf, e⟩ := Option.map_eq_some_iff.mp hT
    cases e
    have e := Array.find?_some hf
    obtain ⟨j, hj, e'⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some hf)
    have k := Array.all_eq_true.mp ht j hj
    rw [e'] at k
    simp only [thkB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k e
    obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := k
    exact ⟨k1, k2, i, e.symm, k3, atB_sound k4, k5⟩
  · obtain ⟨f', _, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨p', h, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    have := List.find?_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.2
  · obtain ⟨F, hF, rfl⟩ := fnE hf
    have e : F.body[p]? = some i := by rw [← Array.getElem?_toList]; exact hi
    show (match I.fns[f]?.bind (·.body[p]?) with | some i => _ | none => _) = _
    rw [hF, Option.bind_some, e]
  · obtain ⟨F, hF, rfl⟩ := fnE hf
    obtain ⟨h0, _, _, _, _, _, _, h7, _⟩ := un hF
    letI := Loc.of F.n h0
    have := h7 p _ (by rw [← Array.getElem?_toList]; exact hi)
    simp only [slowB, ho, show I.gen k = some g from hg, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at this
    rw [adrE hF, cchE hF]
    rcases this.1.1 with h | h
    · exact ⟨_, .inl ⟨rfl, h.1⟩, tailB_sound h.2, this.1.2⟩
    · exact ⟨_, .inr ⟨rfl, h.1⟩, tailB_sound h.2, this.1.2⟩
  · obtain ⟨F, hF, rfl⟩ := fnE hf
    obtain ⟨h0, _, _, _, _, _, _, h7, _⟩ := un hF
    letI := Loc.of F.n h0
    have := h7 p _ (by rw [← Array.getElem?_toList]; exact hi)
    simp only [slowB, show I.stw = true from hw, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
    rw [adrE hF, cchE hF]
    exact ⟨tailB_sound this.2.1, this.2.2⟩

end Img
end A64proof
