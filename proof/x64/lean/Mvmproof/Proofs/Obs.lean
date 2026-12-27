import Mvmproof.Proofs.CollCpd
import Mvmproof.Proofs.CoHeap

/-!
# The marks a program makes

The collector tells an object from other words by two bits of its bitmaps: an object starts here, and it is a cons.  Here the program's own allocations set them (rules `opM` and `fpM` of `Runs`, where the bitmaps
are bytes the program follows).

* `Obs`: the bits are those of the objects `Ob`, no more and no fewer.  `Mo`: the objects that the bits of a memory say there are.
* `Obs.op`, and `Obs.obj` for a float box: an allocation adds the object it makes to `Ob`, and `Obs` still holds.  `Obs.keep`: an instruction that writes no byte of the bitmaps leaves it so.
* `canM_of`, `boxM_of`: what `opM` and `fpM` ask of the bitmaps follows from where they are.
* `Mks`: the marks are right and there are none where new objects go; what a program that allocates keeps (`Mks.op`).
* `mkO`: the marks in a memory, as the objects that the coroutines' proof speaks of (`Moved`).
-/
namespace Mvmproof.Gcp
open Mvmproof
open Mvmproof.Co (Rts PtrC PtrO boxed Live Slot Moved)
variable [Gca]

/-- The marks are those of the objects `Ob x k`: one at `x`, a cons if `k`. -/
structure Obs (B : Bm) (Ob : Nat → Bool → Prop) (M : Nat → UInt8) : Prop where
  at_ : B.At M
  al : ∀ x k, Ob x k → x % 16 = 0 ∧ B.pb ≤ x ∧ x < B.pe
  one : ∀ x, Ob x true → ¬ Ob x false
  start : ∀ z, z % 16 = 0 → B.pb ≤ z → z < B.pe → (bitAt M (B.base false) B.pb z = true ↔ ∃ k, Ob z k)
  cons : ∀ z, z % 16 = 0 → B.pb ≤ z → z < B.pe → (bitAt M (B.base true) B.pb z = true ↔ Ob z true)

/-- Where the bitmaps are: not in the collector's words. -/
structure Bm.Sep (B : Bm) : Prop where
  ok : B.Ok
  low : ∀ y, B.In y → ¬ Low y
  pb : B.pb % 16 = 0

theorem Geo.Ok.sep {G : Geo} (h : G.Ok) : G.toBm.Sep := ⟨h.bm, h.low, by have := h.al; omega⟩

/-- `Ob` and one more. -/
def And1 (Ob : Nat → Bool → Prop) (x0 : Nat) (k0 : Bool) (x : Nat) (k : Bool) : Prop := Ob x k ∨ (x = x0 ∧ k = k0)

section
variable {B : Bm} {Ob : Nat → Bool → Prop} {M N : Nat → UInt8} {va : UInt64}

omit [Gca] in
theorem Bm.Ok.in64 (h : B.Ok) {y : Nat} (hy : B.In y) : y < 2 ^ 64 := by have := h.b; have := h.c; unfold Bm.In at hy; omega

omit [Gca] in
theorem in_at (ho : B.Ok) (k : Bool) {z : Nat} (h1 : B.pb ≤ z) (h2 : z < B.pe) : B.In (B.base k + gr B.pb z / 8) := by
  have := (gr_lt (B := B) h1 h2).1
  unfold Bm.In; cases k
  · exact .inl ⟨Nat.le_add_right .., Nat.add_lt_add_left this _⟩
  · exact .inr ⟨Nat.le_add_right .., Nat.add_lt_add_left this _⟩

theorem cfg_low {b : UInt64} (h : b ∈ cfgWords) {i : Nat} (hi : i < 8) : Low (b + i.toUInt64).toNat := by
  have t : cfgWords.all (fun b => Nat.ble 0x10000000 b.toNat && Nat.ble (b.toNat + 8) 0x10001000) = true := by decide +kernel
  have := List.all_eq_true.mp t b h
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at this
  obtain ⟨h1, h2⟩ := this
  have e : (b + i.toUInt64).toNat = b.toNat + i := by
    have := an (a := b.toNat) (i := i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (Nat.le_trans h2 (by decide +kernel)))
    rwa [UInt64.ofNat_toNat] at this
  unfold Low; rw [e]
  exact ⟨Nat.le_trans h1 (Nat.le_add_right ..), Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) h2⟩

/-- The word that has the bit of `y` is in the bitmap. -/
theorem word_in (hA : B.At M) (ho : B.Ok) (k : Bool) (h1 : B.pb ≤ va.toNat) (h2 : va.toNat < B.pe) {x : UInt64} (hx : (x - bitWord k M va).toNat < 8) : B.In x.toNat := by
  have e := bitWord_eq hA ho k h1 h2
  rw [UInt64.ofNat_toNat] at e
  rw [e] at hx
  have l := (gr_lt (B := B) h1 h2).2
  have hk := ho.bk k
  have : x.toNat = B.base k + gr B.pb va.toNat / 64 * 8 + (x - UInt64.ofNat (B.base k + gr B.pb va.toNat / 64 * 8)).toNat := by
    rw [UInt64.toNat_sub, UInt64.toNat_ofNat'] at *
    have := toNat_lt64 x
    omega
  unfold Bm.In; cases k
  · exact .inl ⟨by have : B.base false = B.b := rfl; omega, by have : B.base false = B.b := rfl; omega⟩
  · exact .inr ⟨by have : B.base true = B.c := rfl; omega, by have : B.base true = B.c := rfl; omega⟩

/-- Off the bitmaps setting a bit changes nothing. -/
theorem setBit_in (hA : B.At M) (ho : B.Ok) (k : Bool) (h1 : B.pb ≤ va.toNat) (h2 : va.toNat < B.pe) {x : UInt64} (hx : ¬ B.In x.toNat) :
    setBit k M va x.toNat = M x.toNat := by
  unfold setBit
  exact write64_other _ _ _ _ (Nat.le_of_not_lt fun q => hx (word_in hA ho k h1 h2 q))

theorem Bm.At.keep (hA : B.At M) (h : ∀ b ∈ cfgWords, read64 N b = read64 M b) : B.At N := by
  have a := h pageBaseA (by simp [cfgWords]); have b := h bitmapA (by simp [cfgWords]); have c := h kindDeltaA (by simp [cfgWords])
  exact ⟨a.trans hA.pb, b.trans hA.b, by rw [b, c]; exact hA.c⟩

theorem setBit_cfg (hS : B.Sep) (hA : B.At M) (k : Bool) (h1 : B.pb ≤ va.toNat) (h2 : va.toNat < B.pe) : ∀ b ∈ cfgWords, read64 (setBit k M va) b = read64 M b := fun _ hb =>
  read64_agree fun _ hi => setBit_in hA hS.ok k h1 h2 fun q => hS.low _ q (cfg_low hb hi)

theorem bit_set (hS : B.Sep) (hA : B.At M) (k k' : Bool) (h1 : B.pb ≤ va.toNat) (h2 : va.toNat < B.pe) (h16 : va.toNat % 16 = 0) {z : Nat} (z16 : z % 16 = 0) (h3 : B.pb ≤ z) (h4 : z < B.pe) :
    bitAt (setBit k M va) (B.base k') B.pb z = (bitAt M (B.base k') B.pb z || (decide (k = k') && decide (z = va.toNat))) := by
  have := setBit_bit hA hS.ok k k' h1 h2 h3 h4
  rw [UInt64.ofNat_toNat] at this
  rw [this]; congr 2
  have := hS.pb
  exact decide_eq_decide.mpr (by unfold gr; omega)

/-- Memory that has the same bytes in the bitmaps and the collector's words has the same marks. -/
theorem Obs.keep (h : Obs B Ob M) (ho : B.Ok) (hc : ∀ b ∈ cfgWords, read64 N b = read64 M b) (hb : ∀ y, B.In y → N y = M y) : Obs B Ob N := by
  have e : ∀ k z, B.pb ≤ z → z < B.pe → bitAt N (B.base k) B.pb z = bitAt M (B.base k) B.pb z := fun k z h1 h2 => by unfold bitAt; rw [hb _ (in_at ho k h1 h2)]
  exact ⟨h.at_.keep hc, h.al, h.one, fun z a b c => by rw [e _ z b c]; exact h.start z a b c, fun z a b c => by rw [e _ z b c]; exact h.cons z a b c⟩

/-- **A start bit, set where no object is**: one more, not a cons. -/
theorem Obs.obj (h : Obs B Ob M) (hS : B.Sep) (h1 : B.pb ≤ va.toNat) (h2 : va.toNat < B.pe) (h16 : va.toNat % 16 = 0) (new : ∀ k, ¬ Ob va.toNat k) :
    Obs B (And1 Ob va.toNat false) (setBit false M va) where
  at_ := h.at_.keep (setBit_cfg hS h.at_ _ h1 h2)
  al x k := by rintro (q | ⟨rfl, -⟩); exact h.al x k q; exact ⟨h16, h1, h2⟩
  one x := by
    rintro (q | ⟨-, q⟩)
    · rintro (r | ⟨rfl, -⟩); exact h.one x q r; exact new _ q
    · cases q
  start z a b c := by
    rw [bit_set hS h.at_ _ _ h1 h2 h16 a b c]
    simp only [decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, h.start z a b c]
    exact ⟨fun q => q.elim (fun ⟨k, q⟩ => ⟨k, .inl q⟩) fun q => ⟨false, .inr ⟨q, rfl⟩⟩, fun ⟨k, q⟩ => q.elim (fun q => .inl ⟨k, q⟩) fun q => .inr q.1⟩
  cons z a b c := by
    rw [bit_set hS h.at_ _ _ h1 h2 h16 a b c]
    simp only [Bool.false_eq_true, decide_false, Bool.false_and, Bool.or_false, h.cons z a b c]
    exact ⟨.inl, fun q => q.elim id fun q => nomatch q.2⟩

/-- **Both bits, set where no object is**: one more, a cons. -/
theorem Obs.pair (h : Obs B Ob M) (hS : B.Sep) (h1 : B.pb ≤ va.toNat) (h2 : va.toNat < B.pe) (h16 : va.toNat % 16 = 0) (new : ∀ k, ¬ Ob va.toNat k) :
    Obs B (And1 Ob va.toNat true) (setBit true (setBit false M va) va) := by
  have hA := h.at_.keep (setBit_cfg hS h.at_ false h1 h2)
  exact {
    at_ := hA.keep (setBit_cfg hS hA _ h1 h2)
    al := fun x k => by rintro (q | ⟨rfl, -⟩); exact h.al x k q; exact ⟨h16, h1, h2⟩
    one := fun x => by
      rintro (q | ⟨rfl, -⟩)
      · rintro (r | ⟨-, r⟩); exact h.one x q r; cases r
      · rintro (r | ⟨-, r⟩); exact new _ r; cases r
    start := fun z a b c => by
      rw [bit_set hS hA _ _ h1 h2 h16 a b c, bit_set hS h.at_ _ _ h1 h2 h16 a b c]
      simp only [Bool.true_eq_false, decide_false, Bool.false_and, Bool.or_false, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, h.start z a b c]
      exact ⟨fun q => q.elim (fun ⟨k, q⟩ => ⟨k, .inl q⟩) fun q => ⟨true, .inr ⟨q, rfl⟩⟩, fun ⟨k, q⟩ => q.elim (fun q => .inl ⟨k, q⟩) fun q => .inr q.1⟩
    cons := fun z a b c => by
      rw [bit_set hS hA _ _ h1 h2 h16 a b c, bit_set hS h.at_ _ _ h1 h2 h16 a b c]
      simp only [Bool.false_eq_true, decide_false, Bool.false_and, Bool.or_false, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, h.cons z a b c]
      exact ⟨fun q => q.elim .inl fun q => .inr ⟨q, rfl⟩, fun q => q.elim .inl fun q => .inr q.1⟩ }

/-! ## The program's instructions -/

/-- What the instruction makes is a cons. -/
def pairs : Op → Bool
  | .cons .. | .allocCons _ => true
  | _ => false

/-- An instruction whose writes are off the bitmaps leaves them, and the collector's words, alone. -/
theorem step_in {s s' : S} {o : Op} (ho : B.Ok) (h : step s o = .next s') (hw : ∀ p ∈ writes s o, ∀ i : Nat, i < p.2 → ¬ B.In (p.1 + i.toUInt64).toNat) {y : Nat} (hy : B.In y) : s'.mem y = s.mem y := by
  have := step_writes h (x := UInt64.ofNat y) fun p hp => Nat.le_of_not_lt fun q => hw p hp _ q (by
    rw [show (UInt64.ofNat y - p.1).toNat.toUInt64 = UInt64.ofNat y - p.1 from UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel, on (ho.in64 hy)]; exact hy)
  rwa [on (ho.in64 hy)] at this

variable {E : Env} {K : Nat → Bool} {s s' : S} {o : Op}

/-- **An allocation's marks are those of the object it makes.** -/
theorem Obs.op (h : Obs B Ob s.mem) (hS : B.Sep) (hc : CanM E K s o) (ha : o.allocs = true) (st : step s o = .next s') (h1 : B.pb ≤ (s.reg 17).toNat) (h2 : (s.reg 17).toNat < B.pe) (h16 : (s.reg 17).toNat % 16 = 0)
    (new : ∀ k, ¬ Ob (s.reg 17).toNat k) (hw : ∀ p ∈ writes s o, ∀ i : Nat, i < p.2 → ¬ B.In (p.1 + i.toUInt64).toNat) : Obs B (And1 Ob (s.reg 17).toNat (pairs o)) (outM o s s').mem := by
  have k := h.keep hS.ok (hc.cfgEq st) fun y hy => step_in hS.ok st hw hy
  show Obs _ _ (markM o s s'.mem)
  cases o <;> first
    | (cases ha; done)
    | exact k.pair hS h1 h2 h16 new
    | exact k.obj hS h1 h2 h16 new

/-- What `opM` asks: the object goes to the program's bytes, off the bitmaps and the collector's words; the bitmaps are the program's bytes too. -/
theorem canM_of (hA : B.At s.mem) (hS : B.Sep) (ok : o.ok) (us : ∀ v ∈ uses o, K v = false) (h1 : B.pb ≤ (s.reg 17).toNat) (h2 : (s.reg 17).toNat < B.pe) (hO : ∀ x : UInt64, B.In x.toNat → E.O x)
    (hw : ∀ p ∈ writes s o, ∀ i : Nat, i < p.2 → E.O (p.1 + i.toUInt64) ∧ ¬ B.In (p.1 + i.toUInt64).toNat ∧ ¬ Low (p.1 + i.toUInt64).toNat) : CanM E K s o := by
  have far : ∀ x : UInt64, ¬ Low x.toNat → ∀ a ∈ cfgWords, 8 ≤ (x - a).toNat := fun x hx a ha => Nat.le_of_not_lt fun q => hx (by
    have := cfg_low ha q
    rwa [show (x - a).toNat.toUInt64 = x - a from UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel] at this)
  refine ⟨ok, us, fun p hp i hi => (hw p hp i hi).1, fun p hp i hi => far _ (hw p hp i hi).2.2, fun x ⟨k, _, hx⟩ => ?_⟩
  have hi := word_in hA hS.ok k h1 h2 hx
  refine ⟨hO x hi, far x (hS.low _ hi), fun p hp => Nat.le_of_not_lt fun q => (hw p hp _ q).2.1 ?_⟩
  rwa [show (x - p.1).toNat.toUInt64 = x - p.1 from UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel]

/-- Off the bitmaps an allocation's marks change nothing. -/
theorem outM_in (hA : B.At s.mem) (hS : B.Sep) (hc : CanM E K s o) (st : step s o = .next s') (h1 : B.pb ≤ (s.reg 17).toNat) (h2 : (s.reg 17).toNat < B.pe) {x : UInt64} (hx : ¬ B.In x.toNat) :
    (outM o s s').mem x.toNat = s'.mem x.toNat :=
  markM_after hc st fun ⟨k, _, q⟩ => hx (word_in hA hS.ok k h1 h2 q)

/-- What `fpM` asks. -/
theorem boxM_of (hA : B.At s.mem) (hS : B.Sep) (h1 : B.pb ≤ (s.reg 17).toNat) (h2 : (s.reg 17).toNat < B.pe) (hO : ∀ x : UInt64, B.In x.toNat → E.O x)
    (hw : ∀ i : Nat, i < 48 → E.O (s.reg 17 + i.toUInt64) ∧ ¬ B.In (s.reg 17 + i.toUInt64).toNat ∧ ¬ Low (s.reg 17 + i.toUInt64).toNat) : BoxM E s := by
  have far : ∀ x : UInt64, ¬ Low x.toNat → ∀ a ∈ cfgWords, 8 ≤ (x - a).toNat := fun x hx a ha => Nat.le_of_not_lt fun q => hx (by
    have := cfg_low ha q
    rwa [show (x - a).toNat.toUInt64 = x - a from UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel] at this)
  refine ⟨fun i hi => (hw i hi).1, fun i hi => far _ (hw i hi).2.2, fun x hx => ?_⟩
  have hi := word_in hA hS.ok false h1 h2 hx
  refine ⟨hO x hi, far x (hS.low _ hi), Nat.le_of_not_lt fun q => (hw _ q).2.1 ?_⟩
  rwa [show (x - s.reg 17).toNat.toUInt64 = x - s.reg 17 from UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel]

/-! ## What a program that allocates keeps -/

/-- The objects that the marks in `M` say there are. -/
def Mo (B : Bm) (M : Nat → UInt8) (x : Nat) (k : Bool) : Prop := (x % 16 = 0 ∧ B.pb ≤ x ∧ x < B.pe) ∧ bitAt M (B.base false) B.pb x = true ∧ bitAt M (B.base true) B.pb x = k

theorem Obs.mo (h : Obs B Ob M) (x : Nat) (k : Bool) : Ob x k ↔ Mo B M x k := by
  constructor
  · intro q
    obtain ⟨a, b, c⟩ := h.al x k q
    refine ⟨⟨a, b, c⟩, (h.start x a b c).mpr ⟨k, q⟩, ?_⟩
    cases k
    · exact Bool.eq_false_iff.mpr fun t => h.one x ((h.cons x a b c).mp t) q
    · exact (h.cons x a b c).mpr q
  · rintro ⟨⟨a, b, c⟩, s, t⟩
    cases k
    · obtain ⟨j, q⟩ := (h.start x a b c).mp s
      cases j
      · exact q
      · rw [(h.cons x a b c).mpr q] at t; cases t
    · exact (h.cons x a b c).mp t
theorem Obs.self (h : Obs B Ob M) : Obs B (Mo B M) M := by
  rwa [show Mo B M = Ob from funext fun x => funext fun k => propext (h.mo x k).symm]

/-- The marks in `M` are those of objects (a cons mark only where a start mark is), and there is none from `a` up to `b`, where new objects go. -/
structure Mks (B : Bm) (M : Nat → UInt8) (a b : Nat) : Prop where
  obs : Obs B (Mo B M) M
  free : ∀ x k, Mo B M x k → x < a ∨ b ≤ x

theorem Mks.of (h : Obs B Ob M) {a b : Nat} (f : ∀ x k, Ob x k → x < a ∨ b ≤ x) : Mks B M a b := ⟨h.self, fun x k q => f x k ((h.mo x k).mpr q)⟩
theorem Mks.up {a a' b : Nat} (h : Mks B M a b) (l : a ≤ a') : Mks B M a' b := ⟨h.obs, fun x k q => (h.free x k q).imp_left fun q => Nat.lt_of_lt_of_le q l⟩
/-- The same bytes in the bitmaps and the collector's words. -/
theorem Mks.same {a b : Nat} (h : Mks B M a b) (ho : B.Ok) (hc : ∀ b ∈ cfgWords, read64 N b = read64 M b) (hb : ∀ y, B.In y → N y = M y) : Mks B N a b := .of (h.obs.keep ho hc hb) h.free
/-- **An allocation**, of `n` bytes at the allocation pointer. -/
theorem Mks.op {E : Env} {K : Nat → Bool} {s s' : S} {o : Op} {b n : Nat} (h : Mks B s.mem (s.reg 17).toNat b) (hS : B.Sep) (hc : CanM E K s o) (ha : o.allocs = true) (st : step s o = .next s') (h1 : B.pb ≤ (s.reg 17).toNat) (h2 : (s.reg 17).toNat < B.pe) (h16 : (s.reg 17).toNat % 16 = 0)
    (lt : (s.reg 17).toNat < b) (hn : 0 < n) (hw : ∀ p ∈ writes s o, ∀ i : Nat, i < p.2 → ¬ B.In (p.1 + i.toUInt64).toNat) : Mks B (outM o s s').mem ((s.reg 17).toNat + n) b :=
  .of (h.obs.op hS hc ha st h1 h2 h16 (fun k q => (h.free _ k q).elim (Nat.lt_irrefl _) (Nat.not_le_of_lt lt)) hw) fun x k q => q.elim (fun q => (h.free x k q).imp_left fun q => by omega) fun q => .inl (by omega)

/-- And the objects `o` that the program knows of are marked. -/
structure Mkd (B : Bm) (o : Co.Obj) (M : Nat → UInt8) (a b : Nat) : Prop where
  mks : Mks B M a b
  ob : ∀ k y, o k y → Mo B M y.toNat k

variable {o : Co.Obj}
theorem Mkd.up {a a' b : Nat} (h : Mkd B o M a b) (l : a ≤ a') : Mkd B o M a' b := ⟨h.mks.up l, h.ob⟩
/-- The same bytes in the bitmaps, the same objects. -/
theorem Mo.same (ho : B.Ok) (hb : ∀ y, B.In y → N y = M y) {x : Nat} {k : Bool} (h : Mo B M x k) : Mo B N x k := by
  obtain ⟨a, b, c⟩ := h
  have e : ∀ k, bitAt N (B.base k) B.pb x = bitAt M (B.base k) B.pb x := fun k => by unfold bitAt; rw [hb _ (in_at ho k a.2.1 a.2.2)]
  exact ⟨a, by rw [e]; exact b, by rw [e]; exact c⟩
theorem Mkd.sameU {a b : Nat} (h : Mkd B o M a b) (ho : B.Ok) (hc : ∀ b ∈ cfgWords, read64 N b = read64 M b) (hb : ∀ y : UInt64, B.In y.toNat → N y.toNat = M y.toNat) : Mkd B o N a b :=
  have hb : ∀ y, B.In y → N y = M y := fun y hy => by
    have e := on (ho.in64 hy)
    have := hb (UInt64.ofNat y) (by rw [e]; exact hy)
    rwa [e] at this
  ⟨h.mks.same ho hc hb, fun k y q => (h.ob k y q).same ho hb⟩
/-- An allocation adds its object. -/
theorem Mkd.op {E : Env} {K : Nat → Bool} {s s' : S} {i : Op} {b n : Nat} (h : Mkd B o s.mem (s.reg 17).toNat b) (hS : B.Sep) (hc : CanM E K s i) (ha : i.allocs = true) (st : step s i = .next s') (h1 : B.pb ≤ (s.reg 17).toNat) (h2 : (s.reg 17).toNat < B.pe) (h16 : (s.reg 17).toNat % 16 = 0)
    (lt : (s.reg 17).toNat < b) (hn : 0 < n) (hw : ∀ p ∈ writes s i, ∀ i : Nat, i < p.2 → ¬ B.In (p.1 + i.toUInt64).toNat) :
    Mkd B o (outM i s s').mem ((s.reg 17).toNat + n) b ∧ Mo B (outM i s s').mem (s.reg 17).toNat (pairs i) := by
  have q := h.mks.obs.op hS hc ha st h1 h2 h16 (fun k q => (h.mks.free _ k q).elim (Nat.lt_irrefl _) (Nat.not_le_of_lt lt)) hw
  exact ⟨⟨h.mks.op hS hc ha st h1 h2 h16 lt hn hw, fun k y h' => (q.mo _ k).mp (.inl (h.ob k y h'))⟩, (q.mo _ _).mp (.inr ⟨rfl, rfl⟩)⟩

/-! ## The objects a pointer may be to -/

/-- The objects that are marked in `M`, among the bytes `H`; with no collector (`gc` is false) all of those. -/
def mkO (gc : Bool) (H : UInt64 → Prop) (B : Bm) (M : Nat → UInt8) : Co.Obj := fun k y => H y ∧ (gc = true → Mo B M y.toNat k)

variable {H : UInt64 → Prop} {gc : Bool}

/-- All that are marked are, of course. -/
theorem Mks.all {a b : Nat} (h : Mks B M a b) (g : gc = true) : Mkd B (mkO gc H B M) M a b := ⟨h, fun _ _ q => q.2 g⟩
theorem mkO.more (h : gc = true → ∀ x k, Mo B M x k → Mo B N x k) : ∀ k y, mkO gc H B M k y → mkO gc H B N k y := fun _ _ q => ⟨q.1, fun g => h g _ _ (q.2 g)⟩

end

end Mvmproof.Gcp
