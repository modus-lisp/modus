import Mvmproof.Program
import Mvmproof.Proofs.Gc

/-!
# Is a program in memory?  A check, and its proof

`Img` is a whole image as the translator made it (`bin/dump-image`): its native bytes and, for
each function, its instructions and where each one's code starts.  `placedB` looks at every
instruction's bytes; when it says `true`, `Placed` holds (`placedB_sound`), so
`function_returns` is about that image.
-/
namespace Mvmproof
variable [Gca]

structure FnI where
  n : Nat
  ent : Nat
  obj : Nat
  body : Array Ins
  /-- one more than `body` -/
  adr : Array Nat

structure Img where
  code : Array UInt8
  base : Nat
  gc : Bool
  fns : Array FnI

namespace Img

def prog (I : Img) : Prog where
  fn f := I.fns[f]?.map fun F => ⟨F.n, F.body.toList⟩
  ptr w := I.fns.findIdx? fun F => F.obj + 3 == w.toNat
  lab w := (List.range I.fns.size).findSome? fun f => I.fns[f]?.bind fun F => (List.range F.body.size).findSome? fun p =>
    match F.body[p]? with
    | some (Ins.saveCtx q) => if w.toNat = F.adr.getD p 0 + contOff q then some (f, p) else none
    | _ => none
  sig f p := (UInt64.ofNat (((I.fns[f]?.map (·.adr)).getD #[]).getD p 0 + 5), UInt64.ofNat (((I.fns[f]?.map (·.adr)).getD #[]).getD p 0 + 5 + sigRest))

def ent (I : Img) (f : Nat) : Nat := (I.fns[f]?.map (·.ent)).getD 0
def obj (I : Img) (f : Nat) : Nat := (I.fns[f]?.map (·.obj)).getD 0
def adr (I : Img) (f i : Nat) : Nat := ((I.fns[f]?.map (·.adr)).getD #[]).getD i 0

/-! ## The check -/

/-- The bytes `c` are at index `i`. -/
def atB (code : Array UInt8) (i : Nat) : List UInt8 → Bool
  | [] => true
  | x :: c => code[i]? == some x && atB code (i + 1) c

def hasB (code : Array UInt8) (base a : Nat) (c : List UInt8) (b : Nat) : Bool :=
  decide (base ≤ a) && b == a + c.length && atB code (a - base) c

/-- The `n` bytes at address `a`, zeros past the end. -/
def peekN (code : Array UInt8) (base a n : Nat) : List UInt8 := (List.range n).map fun i => code.getD (a - base + i) 0

/-- The signed 32-bit number at address `a`. -/
def relAt (code : Array UInt8) (base a : Nat) : Int :=
  let u : Nat := (peekN code base a 4).foldr (fun x n => x.toNat + 256 * n) 0
  if u < 2^31 then (u : Int) else (u : Int) - 2^32

def rel32B (off : Int) : Bool := decide (-2^31 ≤ off) && decide (off < 2^31)

/-- Where the call in a collector-on template ends. -/
def callEnd : Op → Nat
  | .setcar d s | .setcdr d s | .objSet d _ s | .aset d _ s => guardEnd d s
  | .cons _ x y => (consPreG x y).length + 5
  | .allocCons _ => (markT false 12).length + 5
  | _ => 0

def kindB (code : Array UInt8) (base a : Nat) (k : Int) (l : Nat) : Bool :=
  let T := ((a + l : Nat) : Int) + k
  rel32B k && decide (0 ≤ T) && (decide (T.toNat ≠ gcA) && decide (base ≤ T.toNat)) && atB code (T.toNat - base) consBitT

def guardB (code : Array UInt8) (base a : Nat) (k : Int) (l : Nat) : Bool :=
  let T := ((a + l : Nat) : Int) + k
  rel32B k && decide (0 ≤ T) && (decide (T.toNat ≠ gcA) && decide (base ≤ T.toNat)) && atB code (T.toNat - base) guardRtT

def rangeB (code : Array UInt8) (base a : Nat) (k : Int) (l : Nat) : Bool :=
  let T := ((a + l : Nat) : Int) + k
  rel32B k && decide (0 ≤ T) && (decide (T.toNat ≠ gcA) && decide (base ≤ T.toNat)) && atB code (T.toNat - base) cardRangeT

/-- The `call` at `h` goes to the collector. -/
def gcCallB (code : Array UInt8) (base h : Nat) : Bool :=
  match fetch h (0xE8 :: peekN code base (h + 1) 4) with
  | some (.call t, 5) => t.toNat == gcA
  | _ => false

def insB (code : Array UInt8) (base : Nat) (gc : Bool) (ent obj adr : Nat → Nat) (a b : Nat) : Ins → Bool
  | .op .gcCheck => gcCallB code base (a + 9) && hasB code base a (gcCheckT (0xE8 :: peekN code base (a + 9 + 1) 4)) b
  | .op (.gcCheckN n ex) =>
    let p := (eLea 0 12 n).length + 9
    gcCallB code base (a + p) && hasB code base a (gcCheckNT n (0xE8 :: peekN code base (a + p + 1) 4)
      (if ex then some (peekN code base (a + p + 5 + p) 5) else none)) b
  | .op (.gcCheckR r kind ex) =>
    let q := (if r = 16 then 1 else 0) + ((checkEndT r kind).length + 9)
    let p := (checkEndT r kind).length + 9
    gcCallB code base (a + q) && hasB code base a (gcCheckRT r kind (0xE8 :: peekN code base (a + q + 1) 4)
      (if ex then some (peekN code base (a + q + 5 + p) 5) else none)) b
  | .op o =>
    if gc = true ∧ o.marked = true then
      let k := relAt code base (a + callEnd o - 4)
      match if bareM then emitGb k o else emitG k k o with
      | none => false
      | some bytes => hasB code base a bytes b && match o with
        | .cons _ x y => kindB code base a k ((consPreG x y).length + 5)
        | .allocCons _ => kindB code base a k ((markT false 12).length + 5)
        | .setcar d s | .setcdr d s | .objSet d _ s | .aset d _ s => bareM || guardB code base a k (guardEnd d s)
        | _ => true
    else hasB code base a (emit o) b
  | .br o t =>
    let off : Int := (adr t : Int) - b
    rel32B off && hasB code base a (brBytes o off) b
  | .fr o => hasB code base a (emitF o) b
  | .call g => let off : Int := (ent g : Int) - b
    rel32B off && decide (ent g ≠ gcA) && hasB code base a (eCallTo off) b
  | .callInd j r => hasB code base a (callIndT j r) b
  | .ret => hasB code base a retT b
  | .tail g => let off : Int := (ent g : Int) - b
    rel32B off && hasB code base a (teardownT ++ eJmpTo off) b
  | .skip one => hasB code base a (skipT one) b
  | .tls o => hasB code base a (if bareM then emitTb o else emitT o) b
  | .blk o =>
    let g := relAt code base (a + guardAt o)
    let l := (o.pre gc g).length
    let r := relAt code base (a + l + 1)
    hasB code base a (emitB gc g r o) b && (!(gc && o.barrier) || rangeB code base a r (l + 5) && (bareM || guardB code base a g (guardAt o + 4)))
  | .crypt o => hasB code base a (emitC o) b
  | .var k o => hasB code base a (emitV k o) b
  | .fnAddr d g =>
    let k : Int := (obj g : Int) - (a + 7)
    rel32B k && decide (obj g % 4 = 0) && hasB code base a (fnAddrT d k) b
  | .yield => let k : Int := (b : Int) - (a + 15 : Nat)
    rel32B k && hasB code base a (yieldT k) (a + 15)
  | .chk ck d x y =>
    let c := a + (chkPreT ck x y).length + 6
    let k := relAt code base (c - 4)
    let e : Int := (c : Int) + k
    rel32B k && decide (0 ≤ e) && hasB code base a (chkPreT ck x y ++ eJccTo 1 k) c &&
      hasB code base e.toNat (addPostT d) b
  | .setCenv q => hasB code base a (setCenvT q) b
  | .getCenv d => hasB code base a (getCenvT d) b
  | .copyArgs => hasB code base a (if bareM then copyArgsB else copyArgsT) b
  | .setjmp => let k := relAt code base (a + sjC - 4)
    let t := ((a : Int) + sjC + k).toNat
    rel32B k && decide (t ≠ gcA) && hasB code base a (setjmpM k) b && hasB code base t hPushM (t + hPushM.length)
  | .longjmp => let k := relAt code base (a + ljC - 4)
    let t := ((a : Int) + ljC + k).toNat
    rel32B k && decide (t ≠ gcA) && hasB code base a (longjmpM k) b && hasB code base t hPopM (t + hPopM.length)
  | .clearH => let k := relAt code base (a + clC - 4)
    let t := ((a : Int) + clC + k).toNat
    rel32B k && decide (t ≠ gcA) && hasB code base a (clearM k) b && hasB code base t hPopM (t + hPopM.length)
  | .sys k => !bareM && hasB code base a (sysT k) b
  | .serial => !bareM && hasB code base a serialT b
  | .exit => !bareM && hasB code base a exitT b
  | .trap o => hasB code base a (emitTr o) b
  | .cpu o => hasB code base a (emitCpu o) b
  | .stop o => (decide (o ≠ .collect) || gcCallB code base a) && hasB code base a (stopT (peekN code base (a + 1) 4) o) b
  | .clone => !bareM && hasB code base a cloneT b
  | .signals => !bareM && decide (a + 5 + sigRest < 2 ^ 64) && hasB code base a (sigT (peekN code base (a + 5 + sigStub1.length) 4)) b
  | .fp o => hasB code base a (emitFp gc o) b
  | .saveCtx q => hasB code base a (ctxSaveT q) b
  | .restoreCtx q => hasB code base a (ctxLoadT q) b
  | .other _ => true

def padB (code : Array UInt8) (base a b : Nat) : Bool :=
  let x := peekN code base (a + 4) 4
  let y := peekN code base (a + 12) 4
  hasB code base a (padT (fun i => x.getD i 0) ++ padT (fun i => y.getD i 0)) b

/-- The prologue, with the clearing of the frame or without. -/
def proB (code : Array UInt8) (base a n b : Nat) : Bool :=
  hasB code base a (prologueT n) b ||
    (hasB code base a (prologueT n) (a + (prologueT n).length) && hasB code base (a + (prologueT n).length) (zeroT n) b)

def fnB (I : Img) (f : Nat) (F : FnI) : Bool :=
  (F.ent == F.obj || padB I.code I.base F.ent F.obj) &&
  decide (F.n ≤ 504) && proB I.code I.base F.obj F.n (F.adr.getD 0 0) &&
  F.adr.all (· < 2 ^ 64) &&
  (List.range F.body.size).all fun i => match F.body[i]? with
    | some x => insB I.code I.base I.gc I.ent I.obj (I.adr f) (F.adr.getD i 0) (F.adr.getD (i + 1) 0) x
    | none => true

def placedB (I : Img) : Bool :=
  (List.range I.fns.size).all fun f => match I.fns[f]? with
    | some F => fnB I f F
    | none => true

/-! ## What it means -/

theorem atB_sound {code : Array UInt8} : ∀ {c : List UInt8} {i : Nat}, atB code i c = true →
    ∃ rest, code.toList.drop i = c ++ rest
  | [], _, _ => ⟨_, rfl⟩
  | x :: c, i, h => by
    simp only [atB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rest, hr⟩ := atB_sound h.2
    have h1 : code.toList[i]? = some x := by rw [Array.getElem?_toList]; exact h.1
    obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.mp h1
    exact ⟨rest, by rw [List.drop_eq_getElem_cons hl, hx, hr]; rfl⟩

theorem hasB_sound {code : Array UInt8} {base a b : Nat} {c : List UInt8} (h : hasB code base a c b = true) :
    HasAt code.toList base a c b := by
  simp only [hasB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, atB_sound h.2⟩

theorem proB_sound {code : Array UInt8} {base a n b : Nat} (h : proB code base a n b = true) : ProAt code.toList base a n b := by
  simp only [proB, Bool.or_eq_true, Bool.and_eq_true] at h
  exact h.imp hasB_sound fun h => ⟨_, hasB_sound h.1, hasB_sound h.2⟩

theorem rel32B_sound {off : Int} (h : rel32B off = true) : rel32 off := by
  simp only [rel32B, Bool.and_eq_true, decide_eq_true_eq] at h; exact h

theorem peekN_length (code : Array UInt8) (base a n : Nat) : (peekN code base a n).length = n := by
  simp [peekN]

theorem gcCallB_sound {code : Array UInt8} {base h : Nat} (hc : gcCallB code base h = true) : CallsGc h (peekN code base (h + 1) 4) := by
  unfold gcCallB at hc
  match e : peekN code base (h + 1) 4, peekN_length code base (h + 1) 4 with
  | [p, q, r, s], _ =>
    rw [e] at hc
    exact ⟨_, fun _ => rfl, beq_iff_eq.mp hc⟩

theorem kindB_sound {code : Array UInt8} {base a l : Nat} {k : Int} (h : kindB code base a k l = true) :
    rel32 k ∧ ∃ T, ((a + l : Nat) : Int) + k = (T : Nat) ∧ KindAt code.toList base T := by
  simp only [kindB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨rel32B_sound h.1.1.1, _, (Int.toNat_of_nonneg h.1.1.2).symm, h.1.2.1, h.1.2.2, atB_sound h.2⟩

theorem rangeB_sound {code : Array UInt8} {base a l : Nat} {k : Int} (h : rangeB code base a k l = true) :
    rel32 k ∧ ∃ T, ((a + l : Nat) : Int) + k = (T : Nat) ∧ RangeAt code.toList base T := by
  simp only [rangeB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨rel32B_sound h.1.1.1, _, (Int.toNat_of_nonneg h.1.1.2).symm, h.1.2.1, h.1.2.2, atB_sound h.2⟩

theorem guardB_sound {code : Array UInt8} {base a l : Nat} {k : Int} (h : guardB code base a k l = true) :
    rel32 k ∧ ∃ T, ((a + l : Nat) : Int) + k = (T : Nat) ∧ GuardAt code.toList base T := by
  simp only [guardB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨rel32B_sound h.1.1.1, _, (Int.toNat_of_nonneg h.1.1.2).symm, h.1.2.1, h.1.2.2, atB_sound h.2⟩

theorem insB_sound {code : Array UInt8} {base : Nat} {gc : Bool} {ent obj adr : Nat → Nat} {a b : Nat} {i : Ins}
    (h : insB code base gc ent obj adr a b i = true) : InsAt code.toList base gc ent obj adr a b i := by
  have opt : ∀ (ex : Bool) (p : Nat), ∀ c, (if ex then some (peekN code base p 5) else none) = some c → c.length = 5 := by
    intro ex p c hc; cases ex <;> simp at hc; rw [← hc]; exact peekN_length ..
  cases i with
  | op o =>
    by_cases hgm : gc = true ∧ o.marked = true
    · cases o
      case cons d x y =>
        cases hB : bareM <;>
        · simp only [insB, if_pos hgm, hB, emitG, emitGb, Bool.false_eq_true, if_true, if_false, Bool.and_eq_true] at h
          simp only [InsAt, if_pos hgm, hB, Bool.false_eq_true, if_true, if_false]
          exact ⟨0, relAt code base (a + callEnd (.cons d x y) - 4), _, rfl, hasB_sound h.1, kindB_sound h.2⟩
      case allocCons d =>
        cases hB : bareM <;>
        · simp only [insB, if_pos hgm, hB, emitG, emitGb, Bool.false_eq_true, if_true, if_false, Bool.and_eq_true] at h
          simp only [InsAt, if_pos hgm, hB, Bool.false_eq_true, if_true, if_false]
          exact ⟨0, relAt code base (a + callEnd (.allocCons d) - 4), _, rfl, hasB_sound h.1, kindB_sound h.2⟩
      all_goals first
        | exact Bool.noConfusion (show false = true from hgm.2)
        | (cases hB : bareM <;>
           (simp only [insB, if_pos hgm, hB, emitG, emitGb, Bool.false_eq_true, if_true, if_false, Bool.and_eq_true] at h
            simp only [InsAt, if_pos hgm, hB, Bool.false_eq_true, if_true, if_false]
            first
              | exact ⟨_, 0, _, rfl, hasB_sound h.1, fun _ => guardB_sound (by simpa using h.2)⟩
              | exact ⟨0, 0, _, rfl, hasB_sound h.1, fun e => Bool.noConfusion e⟩
              | exact ⟨0, 0, _, rfl, hasB_sound h.1, trivial⟩))
    · cases o <;> first
        | (simp only [insB, Bool.and_eq_true] at h; exact ⟨_, ⟨peekN_length .., gcCallB_sound h.1⟩, hasB_sound h.2⟩)
        | (simp only [insB, Bool.and_eq_true] at h; exact ⟨_, _, ⟨peekN_length .., gcCallB_sound h.1⟩, opt _ _, hasB_sound h.2⟩)
        | (simp only [insB, if_neg hgm] at h; simp only [InsAt, if_neg hgm]; exact hasB_sound h)
  | br o t =>
    simp only [insB, Bool.and_eq_true] at h
    exact ⟨_, rel32B_sound h.1, by omega, hasB_sound h.2⟩
  | call g =>
    simp only [insB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, rel32B_sound h.1.1, ⟨by omega, h.1.2⟩, hasB_sound h.2⟩
  | tail g =>
    simp only [insB, Bool.and_eq_true] at h
    exact ⟨_, rel32B_sound h.1, by omega, hasB_sound h.2⟩
  | fr _ | callInd _ _ | trap _ | cpu _ | ret | skip _ | tls _ | setCenv _ | getCenv _ | copyArgs | fp _ | saveCtx _ | restoreCtx _ | crypt _ | var _ _ => exact hasB_sound h
  | clone | sys _ | serial | exit =>
    simp only [insB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1, hasB_sound h.2⟩
  | blk o =>
    simp only [insB, Bool.and_eq_true] at h
    exact ⟨_, _, hasB_sound h.1, fun h1 h2 => by
      have := h.2
      simp only [h1, h2, Bool.and_self, Bool.not_true, Bool.false_or] at this
      rw [Bool.and_eq_true] at this
      obtain ⟨r1, T, r2, r3⟩ := rangeB_sound this.1
      subst h1
      exact ⟨r1, T, by rw [← r2, Nat.add_assoc], r3, fun hB => by
        obtain ⟨g1, T', g2, g3⟩ := guardB_sound (by simpa only [hB, Bool.false_or] using this.2)
        exact ⟨g1, T', by rw [← g2, Nat.add_assoc], g3⟩⟩⟩
  | fnAddr d g =>
    simp only [insB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, rel32B_sound h.1.1, by omega, h.1.2, hasB_sound h.2⟩
  | chk ck d x y =>
    simp only [insB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, _, _, rel32B_sound h.1.1.1, Int.toNat_of_nonneg h.1.1.2 |>.symm, hasB_sound h.1.2, hasB_sound h.2⟩
  | yield =>
    simp only [insB, Bool.and_eq_true] at h
    exact ⟨_, _, rel32B_sound h.1, by omega, hasB_sound h.2⟩
  | setjmp | longjmp | clearH =>
    simp only [insB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, ⟨rel32B_sound h.1.1.1, h.1.1.2⟩, hasB_sound h.1.2, _, hasB_sound h.2⟩
  | stop o =>
    simp only [insB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact ⟨_, ⟨peekN_length .., fun e => gcCallB_sound (h.1.resolve_left fun hn => hn e)⟩, hasB_sound h.2⟩
  | signals => simp only [insB, Bool.and_eq_true, Bool.not_eq_true'] at h; exact ⟨h.1.1, _, peekN_length .., hasB_sound h.2⟩
  | other _ => trivial

/-- The check is right. -/
theorem placedB_sound {I : Img} (h : I.placedB = true) :
    Placed I.prog I.gc I.code.toList I.base I.ent I.obj I.adr := by
  have key : ∀ {f F}, I.fns[f]? = some F → fnB I f F = true := by
    intro f F hF
    have := List.all_eq_true.mp h f (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hF).1)
    rw [hF] at this; exact this
  have adrE : ∀ {f F}, I.fns[f]? = some F → ∀ i, I.adr f i = F.adr.getD i 0 := by
    intro f F hF i; unfold adr; rw [hF]; rfl
  refine ⟨fun f F' hf => ?_, fun f F' hf => ?_, fun f F' pc i hf hi => ?_, fun f i => ?_, fun w g hg => ?_, fun w f p hl => ?_, fun f F' p hf hi => ?_⟩
  case refine_4 =>
    cases hF : I.fns[f]? with
    | none => unfold adr; rw [hF]; exact Nat.two_pow_pos 64
    | some F =>
      have := key hF
      simp only [fnB, Bool.and_eq_true] at this
      rw [adrE hF, Array.getD_eq_getD_getElem?]
      cases hi : F.adr[i]? with
      | none => exact Nat.two_pow_pos 64
      | some x =>
        obtain ⟨hl, hx⟩ := Array.getElem?_eq_some_iff.mp hi
        have := Array.all_eq_true.mp this.1.2 i hl
        rw [hx] at this; exact of_decide_eq_true this
  case refine_5 =>
    obtain ⟨hl, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hg
    have : w.toNat = (I.fns[g]).obj + 3 := (beq_iff_eq.mp hp).symm
    rw [this]; unfold obj; rw [Array.getElem?_eq_getElem hl]; rfl
  case refine_6 =>
    obtain ⟨f', _, h1⟩ := List.exists_of_findSome?_eq_some hl
    obtain ⟨F, hF, h2⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨p', _, h3⟩ := List.exists_of_findSome?_eq_some h2
    split at h3
    · rename_i q hq
      split at h3
      · rename_i hw
        cases h3
        exact ⟨_, q, by show Option.map _ _ = _; rw [hF]; rfl, by rw [← hq]; exact Array.getElem?_toList, by rw [adrE hF]; exact hw⟩
      · cases h3
    · cases h3
  case refine_7 =>
    obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp hf
    have hk := key hF
    simp only [fnB, Bool.and_eq_true] at hk
    have hi' : F.body[p]? = some .signals := by rw [← Array.getElem?_toList]; exact hi
    have := List.all_eq_true.mp hk.2 p (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hi').1)
    rw [hi'] at this
    simp only [insB, Bool.and_eq_true, decide_eq_true_eq] at this
    have h1 := this.1.2
    rw [← adrE hF] at h1
    show (UInt64.ofNat (I.adr f p + 5)).toNat = _ ∧ (UInt64.ofNat (I.adr f p + 5 + sigRest)).toNat = _
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h1⟩
  all_goals
    obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp hf
    have hk := key hF
    simp only [fnB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, h5⟩ := hk
    have eE : I.ent f = F.ent := by unfold ent; rw [hF]; rfl
    have eO : I.obj f = F.obj := by unfold obj; rw [hF]; rfl
  · rw [eE, eO]; exact h1.imp id fun h => ⟨_, _, hasB_sound h⟩
  · rw [eO, adrE hF]; exact ⟨h2, proB_sound h3⟩
  · have hi' : F.body[pc]? = some i := by rw [← Array.getElem?_toList]; exact hi
    have := List.all_eq_true.mp h5 pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hi').1)
    rw [hi'] at this
    rw [adrE hF, adrE hF]; exact insB_sound this

end Img
end Mvmproof
