import Mvmproof.Proofs.CollSwapAll
import Mvmproof.Proofs.CoHeap

/-!
# The collector does what is asked of one

`moved_ok`: a collection that has gone from the first root to the return (`coll_ok`) is one as the coroutine theorems count on (`Moved`).  What is made of a word (`mvL`): the
new address, if it points to an object that has been copied.  `Bef`: what must be so of the program's words when the collector is called.
-/
namespace Mvmproof.Gcp
open Mvmproof
open Mvmproof.Co (Rts PtrC PtrO boxed Live Slot Moved)
variable [Gca]

section
variable {G : Geo} {M0 M : Nat → UInt8} {L : List Ob} {S : Nat → Prop} {p top : Nat} {w w' : UInt64}

open Classical in
/-- What the collection makes of `w`. -/
noncomputable def mvL (G : Geo) (M0 : Nat → UInt8) (L : List Ob) (w : UInt64) : UInt64 := match L.find? fun o : Ob => decide (Isp G M0 w o.x o.k) with
  | some o => UInt64.ofNat (o.q + tg o.k)
  | none => w

open Classical in
theorem mvL_non (h : ∀ o ∈ L, ¬ Isp G M0 w o.x o.k) : mvL G M0 L w = w := by
  unfold mvL; split
  · rename_i o e; exact absurd (of_decide_eq_true (List.find?_some (p := fun o : Ob => decide (Isp G M0 w o.x o.k)) e)) (h o (List.mem_of_find?_eq_some e))
  · rfl

open Classical in
theorem mvL_ptr (hI : Inv G M0 L S p M) {o : Ob} (ho : o ∈ L) (h : Isp G M0 w o.x o.k) : mvL G M0 L w = UInt64.ofNat (o.q + tg o.k) := by
  unfold mvL; split
  · rename_i o' e
    have q := of_decide_eq_true (List.find?_some (p := fun o : Ob => decide (Isp G M0 w o.x o.k)) e)
    rw [hI.uni ho (List.mem_of_find?_eq_some e) (h.one q).1]
  · rename_i e
    exact absurd (decide_eq_true h) (List.find?_eq_none.mp e o ho)

/-- What a word that has been looked at becomes is that. -/
theorem Sc.mv (h : Sc G M0 L w w') (hI : Inv G M0 L S p M) : w' = mvL G M0 L w := by
  rcases h with ⟨n, e⟩ | ⟨o, h1, h2, e⟩
  · rw [e, mvL_non fun o _ => n _ _]
  · rw [e, mvL_ptr hI h1 h2]
end

section
variable {C : Rcx} {M1 N M : Nat → UInt8} {p : Nat} {L : List Ob} {S : Nat → Prop} {m : X}

/-- The bytes the collector does not touch. -/
structure Rcx.Quiet (C : Rcx) (y : Nat) : Prop where
  st : Off C.sp 14 y
  bm : ¬ C.G.In y
  w : ¬ C.W y
  d : ∀ c, C.D c → ¬ (c ≤ y ∧ y < c + 8)
  wd : ∀ i, i < 44 → ¬ Bw (C.wd i) y

/-- When the collector is called, the program knows the words `r`; memory is `M`. -/
structure Bef {ι : Type} (C : Rcx) (Y : _root_.Mvmproof.Lay ι) (H Ch : UInt64 → Prop) (r : Roots) (M : Nat → UInt8) : Prop where
  h : ∀ y, H y ↔ C.G.H y.toNat
  /-- until the first root is looked at the collector writes nothing where objects live -/
  hm : ∀ a, a < 2 ^ 64 → C.G.H a → C.M0 a = M a
  /-- the words known are among the roots; a register that is not saved points to no object -/
  reg : ∀ i w, r.reg i = some w → (∃ c, C.D c ∧ read64 C.M0 (UInt64.ofNat c) = w) ∨ (¬ PtrC H w ∧ ¬ PtrO H w)
  stk : ∀ w, r.stk w → ∃ c, C.D c ∧ read64 C.M0 (UInt64.ofNat c) = w
  /-- the program's bytes: the objects', the fixed roots', those of the space's bounds -/
  ho : ∀ y, H y → Y.O y
  lo : ∀ b ∈ Rts ++ [268435520, 268435536], ∀ k : Nat, k < 8 → Y.O (b + k.toUInt64)
  rts : ∀ b ∈ Rts, C.D b.toNat ∧ (b.toNat + 8 ≤ C.bp.toNat ∨ C.bp.toNat + 104 ≤ b.toNat) ∧ read64 C.M0 b = readZ M b 8
  /-- a pointer that can be reached points to an object that is marked so, a cons or none as its tag says -/
  ptr : ∀ w, Live H r M w → (PtrC H w → Isp C.G C.M0 w (w - 1).toNat true) ∧ (PtrO H w → Isp C.G C.M0 w (w - 9).toNat false)
  rest : ∀ y : UInt64, Y.O y → (∀ k, ¬ CcW (Y.fs k) y) → ¬ H y → ¬ Ch y → C.Quiet y.toNat ∧ C.M0 y.toNat = M y.toNat
  /-- the space is not too small for the reserve, nor too large -/
  big : 65536 ≤ C.G.hi - C.G.lo ∧ C.G.te < 2 ^ 61

/-! ## Memory when the collector has returned -/

theorem Ret.off (T : Ret C p M1 N m) (hf : C.Fin) (ho : C.Ok) {y : Nat} (h1 : Off C.sp 14 y) (h2 : y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y) : m.mem y = N y := by
  have b64 := (ho.rt _ (hf.fr 12 (by decide))).2.1
  have e : (C.bp + 104).toNat = C.bp.toNat + 104 := by rw [UInt64.toNat_add]; show (_ + 104) % 2 ^ 64 = _; omega
  exact T.mem y h1 (by unfold Off; rw [e]; omega)

theorem Ret.root (T : Ret C p M1 N m) (hf : C.Fin) (ho : C.Ok) {c : Nat} (hc : C.D c) (h2 : c + 8 ≤ C.bp.toNat ∨ C.bp.toNat + 104 ≤ c) : read64 m.mem (UInt64.ofNat c) = read64 M1 (UInt64.ofNat c) := by
  have r := ho.rt c hc
  refine rd_agree (by omega) fun b h1 h3 => ?_
  have := r.2.2 (b - c) (by omega); rw [show c + (b - c) = b by omega] at this
  refine (T.off hf ho this.2.2.2.2 (by omega)).trans (T.mm.fr b (by omega) ?_)
  rintro (q | ⟨j, hj, q⟩)
  · exact (hf.qz ho q).elim this.2.1 this.1
  · exact this.2.2.1 (Kw.at (hf.kw j hj).1 (hf.kw j hj).2 q)

theorem Fr.stkH (hf : C.Fin) (ho : C.Ok) {y : Nat} (h : C.G.H y) : y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y := by
  by_cases c : C.bp.toNat ≤ y ∧ y < C.bp.toNat + 104
  · have := ((ho.rt _ (hf.fr ((y - C.bp.toNat) / 8) (by omega))).2.2 ((y - C.bp.toNat) % 8) (by omega)).1
    rw [show C.bp.toNat + 8 * ((y - C.bp.toNat) / 8) + (y - C.bp.toNat) % 8 = y by omega] at this
    exact absurd h this
  · omega

/-- A word of the space that has been filled. -/
theorem Ret.copy (T : Ret C p M1 N m) (hf : C.Fin) (ho : C.Ok) (hs : ∀ y, C.G.H y → Off C.sp 14 y) {a : Nat} (h1 : C.G.ts ≤ a) (h2 : a + 8 ≤ C.G.te) : read64 m.mem (UInt64.ofNat a) = read64 M1 (UInt64.ofNat a) := by
  have tl := ho.wf.lt; have cv := hf.cv; have ne := ho.ok.ne; have := ho.ok.tl
  refine rd_agree (by omega) fun b h3 h4 => ?_
  have hb : C.G.H b := .inr (.inl ⟨by omega, by omega⟩)
  refine (T.off hf ho (hs b hb) (Fr.stkH hf ho hb)).trans (T.mm.fr b (by omega) ?_)
  rintro (q | ⟨j, hj, q⟩)
  · rcases q with ⟨k, q | q⟩ | q
    · exact (ho.ok.heap b hb).2 (q.in_ (by omega) (by omega))
    · exact (ho.ok.heap b hb).2 (q.in_ (by omega) (by omega))
    · omega
  · exact (ho.kp b (Kw.at (hf.kw j hj).1 (hf.kw j hj).2 q)).2.1 hb

/-! ## What is reached is copied -/

variable {ι : Type} {Y : _root_.Mvmproof.Lay ι} {H Ch : UInt64 → Prop} {r : Roots}

omit [Gca] in
theorem lf_boxed {h : UInt64} (hb : boxed h) : h &&& 255 ∉ leafs ∧ osz false h = ((((h >>> 8) + 2) <<< 3) + 15) &&& 0xFFFFFFFFFFFFFFF0 := by
  unfold osz
  rcases hb with e | e | e <;> rw [e] <;> exact ⟨by decide, rfl⟩

/-- The words of vectors and the like are in what the collector takes for the object. -/
theorem osz_boxed {h : UInt64} (hb : boxed h) : 16 + 8 * (h.toNat / 256) ≤ (osz false h).toNat := by
  rw [(lf_boxed hb).2, hi60]
  have := toNat_lt64 h
  have e : (h >>> 8).toNat = h.toNat / 256 := by rw [UInt64.toNat_shiftRight, show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftRight_eq_div_pow]
  have e2 : ((h >>> 8) + 2).toNat = h.toNat / 256 + 2 := by rw [UInt64.toNat_add, e]; show (_ + 2) % 2 ^ 64 = _; omega
  have e3 : (((h >>> 8) + 2) <<< 3).toNat = 8 * (h.toNat / 256 + 2) := by
    rw [UInt64.toNat_shiftLeft, e2, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq]; omega
  have e4 : ((((h >>> 8) + 2) <<< 3) + 15).toNat = 8 * (h.toNat / 256 + 2) + 15 := by rw [UInt64.toNat_add, e3]; show (_ + 15) % 2 ^ 64 = _; omega
  rw [e4]; omega

/-- A word of an object, before. -/
theorem Bef.rd (hB : Bef C Y H Ch r M) (ho : C.Ok) {x i : Nat} {k : Bool} (hs : Sta C.G C.M0 x k) (hi : 8 * i < szs C.M0 x k) : readZ M (UInt64.ofNat (x + 8 * i)) 8 = read64 C.M0 (UInt64.ofNat (x + 8 * i)) := by
  have o := (ho.wf.obj x k hs).2
  have n16 := szs16 C.M0 x k
  have := ho.wf.hi; have := ho.ok.lim
  rw [readZ_8]
  exact (rd_agree (by omega) fun b h1 h2 => hB.hm b (by omega) (by unfold Geo.H; omega)).symm

omit [Gca] in
theorem m9 (w : UInt64) : w - 9 + UInt64.ofNat 16 = w + 7 := by rw [UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
omit [Gca] in
theorem p9 (w : UInt64) : w + UInt64.ofNat (tg false) + 7 = w + UInt64.ofNat 16 := by rw [UInt64.add_assoc]; rfl

/-- An object that can be reached, and a word of it. -/
theorem Bef.obj (hB : Bef C Y H Ch r M) (ho : C.Ok) {w : UInt64} (hl : Live H r M w) :
    (PtrC H w → ∃ x, Isp C.G C.M0 w x true ∧ w - 1 = UInt64.ofNat (x + 8 * 0) ∧ w + 7 = UInt64.ofNat (x + 8 * 1) ∧ szs C.M0 x true = 16) ∧
    (PtrO H w → boxed (readZ M (w - 9) 8) → ∃ x, Isp C.G C.M0 w x false ∧ w - 9 = UInt64.ofNat (x + 8 * 0) ∧ 8 * 0 < szs C.M0 x false ∧ read64 C.M0 (UInt64.ofNat x) &&& 255 ∉ leafs ∧
      ∀ i, i < (readZ M (w - 9) 8).toNat / 256 → w + 7 + UInt64.ofNat (8 * i) = UInt64.ofNat (x + 8 * (i + 2)) ∧ 8 * (i + 2) < szs C.M0 x false) := by
  refine ⟨fun h => ⟨_, (hB.ptr w hl).1 h, ?_, ?_, rfl⟩, fun h hb => ?_⟩
  · rw [Nat.mul_zero, Nat.add_zero, UInt64.ofNat_toNat]
  · rw [UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
  · have q := (hB.ptr w hl).2 h
    have pos := (ho.wf.obj _ _ q.sta).1
    have e : w - 9 = UInt64.ofNat ((w - 9).toNat + 8 * 0) := by rw [Nat.mul_zero, Nat.add_zero, UInt64.ofNat_toNat]
    have rd : readZ M (w - 9) 8 = read64 C.M0 (UInt64.ofNat (w - 9).toNat) := by
      have := hB.rd ho (i := 0) q.sta pos
      rw [Nat.mul_zero, Nat.add_zero, UInt64.ofNat_toNat] at this; rw [UInt64.ofNat_toNat]; exact this
    refine ⟨_, q, e, pos, by rw [← rd]; exact (lf_boxed hb).1, fun i hi => ⟨?_, ?_⟩⟩
    · rw [UInt64.ofNat_add, UInt64.ofNat_toNat, show 8 * (i + 2) = 16 + 8 * i by omega, UInt64.ofNat_add, ← UInt64.add_assoc, m9]
    · have := osz_boxed hb
      unfold szs; rw [← rd]; omega

/-- What the copy of a word of an object is. -/
theorem Ended.word (he : Ended C L S p M1) {o : Ob} (h : o ∈ L) {i : Nat} (hi : 8 * i < o.n) (hl : ¬ Lf C.M0 o) :
    Sc C.G C.M0 L (read64 C.M0 (UInt64.ofNat (o.x + 8 * i))) (read64 M1 (UInt64.ofNat (o.q + 8 * i))) := (he.inv.done he.cur h hi).2 hl

theorem Isp.nat {G : Geo} {M : Nat → UInt8} {w : UInt64} {x : Nat} {k : Bool} (h : Isp G M w x k) : w.toNat = x + tg k ∧ x % 16 = 0 := by
  have e1 := congrArg UInt64.toNat h.adr; have e2 := congrArg UInt64.toNat h.tag
  have t : tg k < 16 := by cases k <;> decide
  rw [on h.lt, hi60] at e1; rw [low4, on (by omega)] at e2; omega

/-- A word that points to no object is not one that the collector takes for a pointer. -/
theorem not_isp (hH : ∀ y, H y ↔ C.G.H y.toNat) {w : UInt64} (h1 : ¬ PtrC H w) (h2 : ¬ PtrO H w) (x : Nat) (k : Bool) : ¬ Isp C.G C.M0 w x k := fun q => by
  have e := q.nat; have := toNat_lt64 w
  cases k
  · refine h2 ⟨q.tag, (hH _).2 ?_⟩
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e.1]; exact Nat.le_add_left _ _), e.1]; exact q.src.h
  · refine h1 ⟨q.tag, (hH _).2 ?_⟩
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e.1]; exact Nat.le_add_left _ _), e.1]; exact q.src.h

theorem Bef.not (hB : Bef C Y H Ch r M) {w : UInt64} (h1 : ¬ PtrC H w) (h2 : ¬ PtrO H w) (x : Nat) (k : Bool) : ¬ Isp C.G C.M0 w x k := not_isp hB.h h1 h2 x k

/-- **What can be reached has been looked at.** -/
theorem Ended.live (he : Ended C L S p M1) (ho : C.Ok) (hB : Bef C Y H Ch r M) {w : UInt64} (hl : Live H r M w) : ∃ w', Sc C.G C.M0 L w w' := by
  have step : ∀ {w x k i}, (∃ w', Sc C.G C.M0 L w w') → Isp C.G C.M0 w x k → 8 * i < szs C.M0 x k → (k = false → read64 C.M0 (UInt64.ofNat x) &&& 255 ∉ leafs) →
      ∃ w', Sc C.G C.M0 L (readZ M (UInt64.ofNat (x + 8 * i)) 8) w' := fun {w x k i} ⟨w', s⟩ q hi hk => by
    obtain ⟨o, h1, rfl, rfl, -⟩ := s.ptr q
    rw [hB.rd ho q.sta hi]
    exact ⟨_, he.word h1 (by rw [(he.inv.src o h1).2]; exact hi) fun l => hk l.1 l.2⟩
  induction hl with
  | reg h =>
    rcases hB.reg _ _ h with ⟨c, h1, rfl⟩ | n
    · exact ⟨_, he.rt c h1⟩
    · exact ⟨_, .inl ⟨hB.not n.1 n.2, rfl⟩⟩
  | stk h => obtain ⟨c, h1, rfl⟩ := hB.stk _ h; exact ⟨_, he.rt c h1⟩
  | root h => obtain ⟨h1, -, e⟩ := hB.rts _ h; have := he.rt _ h1; rw [UInt64.ofNat_toNat, e] at this; exact ⟨_, this⟩
  | car hl q ih => obtain ⟨x, h1, h2, h3, h4⟩ := (hB.obj ho hl).1 q; rw [h2]; exact step ih h1 (by omega) nofun
  | cdr hl q ih => obtain ⟨x, h1, h2, h3, h4⟩ := (hB.obj ho hl).1 q; rw [h3]; exact step ih h1 (by omega) nofun
  | el hl q hb hi ih => obtain ⟨x, h1, h2, h3, h4, h5⟩ := (hB.obj ho hl).2 q hb; rw [(h5 _ hi).1]; exact step ih h1 (h5 _ hi).2 fun _ => h4

/-- A word of a reached object: it is one of an object that has been copied, and where. -/
theorem Ended.slot (he : Ended C L S p M1) (ho : C.Ok) (hB : Bef C Y H Ch r M) {a a' : UInt64} (h : Slot H r M (mvL C.G C.M0 L) a a') :
    ∃ o ∈ L, ∃ i, 8 * i < o.n ∧ ¬ Lf C.M0 o ∧ a = UInt64.ofNat (o.x + 8 * i) ∧ a' = UInt64.ofNat (o.q + 8 * i) := by
  have cp : ∀ {w x k}, Live H r M w → Isp C.G C.M0 w x k → ∃ o ∈ L, o.x = x ∧ o.k = k ∧ o.n = szs C.M0 x k ∧ mvL C.G C.M0 L w = UInt64.ofNat (o.q + tg k) := fun {w x k} hl q => by
    obtain ⟨w', s⟩ := he.live ho hB hl
    obtain ⟨o, h1, rfl, rfl, -⟩ := s.ptr q
    exact ⟨o, h1, rfl, rfl, (he.inv.src o h1).2, mvL_ptr he.inv h1 q⟩
  cases h with
  | car hl q =>
    obtain ⟨x, h1, h2, h3, h4⟩ := (hB.obj ho hl).1 q
    obtain ⟨o, g1, rfl, g3, g4, g5⟩ := cp hl h1
    exact ⟨o, g1, 0, by omega, fun l => (by rw [l.1] at g3; cases g3), h2, by rw [g5, UInt64.ofNat_add, Nat.mul_zero, Nat.add_zero]; exact UInt64.add_sub_cancel _ _⟩
  | cdr hl q =>
    obtain ⟨x, h1, h2, h3, h4⟩ := (hB.obj ho hl).1 q
    obtain ⟨o, g1, rfl, g3, g4, g5⟩ := cp hl h1
    exact ⟨o, g1, 1, by omega, fun l => (by rw [l.1] at g3; cases g3), h3, by rw [g5, UInt64.ofNat_add, UInt64.ofNat_add, UInt64.add_assoc]; rfl⟩
  | hd hl q hb =>
    obtain ⟨x, h1, h2, h3, h4, h5⟩ := (hB.obj ho hl).2 q hb
    obtain ⟨o, g1, rfl, g3, g4, g5⟩ := cp hl h1
    exact ⟨o, g1, 0, by omega, fun l => h4 l.2, h2, by rw [g5, UInt64.ofNat_add, Nat.mul_zero, Nat.add_zero]; exact UInt64.add_sub_cancel _ _⟩
  | el hl q hb hi =>
    rename_i i
    obtain ⟨x, h1, h2, h3, h4, h5⟩ := (hB.obj ho hl).2 q hb
    obtain ⟨o, g1, rfl, g3, g4, g5⟩ := cp hl h1
    exact ⟨o, g1, i + 2, by rw [g4]; exact (h5 i hi).2, fun l => h4 l.2, (h5 i hi).1, by
      rw [g5, UInt64.ofNat_add, UInt64.ofNat_add, show 8 * (i + 2) = 16 + 8 * i by omega, UInt64.ofNat_add, ← UInt64.add_assoc, p9]⟩

/-- `a` tells what the machine is like when the collector has returned: the registers for taking objects, and the program's memory, `O`, but for the collector's stack. -/
structure Tells (C : Rcx) (O : UInt64 → Prop) (L : List Ob) (M : Nat → UInt8) (m : X) (a : Ans) : Prop where
  mv : a.mv = mvL C.G C.M0 L
  r12 : a.reg 12 = m.reg 12
  r14 : a.reg 14 = m.reg 14
  mem : ∀ y : UInt64, O y → Off C.sp 14 y.toNat → (y.toNat < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y.toNat) → a.oput M y.toNat = m.mem y.toNat

/-- `a` tells of a run of the collector, from the roots to the return. -/
def Ran (C : Rcx) (O : UInt64 → Prop) (M : Nat → UInt8) (a : Ans) : Prop := ∃ L S p M1 N m, Ended C L S p M1 ∧ Ret C p M1 N m ∧ Tells C O L M m a

/-- A word that stays where it is, or one that is written. -/
theorem Tells.kw {O : UInt64 → Prop} {a : Ans} (hT : Tells C O L M m a) (T : Ret C p M1 N m) (hf : C.Fin) (ho : C.Ok) {b : UInt64} (h : C.Kw b ∧ b.toNat + 8 ≤ 2 ^ 64) (hO : ∀ k : Nat, k < 8 → O (b + k.toUInt64)) : readZ (a.oput M) b 8 = read64 N b := by
  rw [readZ_8]
  refine read64_agree fun i hi => ?_
  have k := h.1 i hi
  have q := ho.kp _ k
  have fr : (b + i.toUInt64).toNat < C.bp.toNat ∨ C.bp.toNat + 104 ≤ (b + i.toUInt64).toNat := by
    by_cases c : C.bp.toNat ≤ (b + i.toUInt64).toNat ∧ (b + i.toUInt64).toNat < C.bp.toNat + 104
    · have := ((ho.rt _ (hf.fr (((b + i.toUInt64).toNat - C.bp.toNat) / 8) (by omega))).2.2 (((b + i.toUInt64).toNat - C.bp.toNat) % 8) (by omega)).2.2.1
      rw [show C.bp.toNat + 8 * (((b + i.toUInt64).toNat - C.bp.toNat) / 8) + ((b + i.toUInt64).toNat - C.bp.toNat) % 8 = (b + i.toUInt64).toNat by omega] at this
      exact absurd k this
    · omega
  rw [hT.mem _ (hO i hi) q.2.2.2.2 fr, T.off hf ho q.2.2.2.2 fr]

/-- **The collector does what is asked of one.** -/
theorem moved_ok {a : Ans} (ho : C.Ok) (hf : C.Fin) (hA : C.G.At C.M0) (hs : ∀ y, C.G.H y → Off C.sp 14 y) (hB : Bef C Y H Ch r M) (he : Ended C L S p M1) (T : Ret C p M1 N m) (hT : Tells C Y.O L M m a) :
    Moved Y H Ch r M a C.G.te := by
  have F := he.fr ho hf hA
  have ft := he.inv.facts ho.ok
  have p1 := F.p1; have p2 := F.p2
  have tl := ho.wf.lt; have ne := ho.ok.ne; have big := hB.big; have te := hf.te
  have rs : 4096 ≤ rsv (C.G.hi - C.G.lo) := by unfold rsv; omega
  have e12 : (a.reg 12).toNat = p := by rw [hT.r12, T.r12, on (by omega)]
  have e14 : (a.reg 14).toNat = C.G.te - rsv (C.G.hi - C.G.lo) := by rw [hT.r14, T.r14, on (by unfold Rcx.lim; omega)]; rfl
  have e40 : readZ (a.oput M) 268435520 8 = UInt64.ofNat C.G.ts := (hT.kw T hf ho (hf.kw 0 (by decide)) (hB.lo _ (List.mem_append_right _ (.head _)))).trans (T.mm.v 0 (by decide))
  have e50 : readZ (a.oput M) 268435536 8 = UInt64.ofNat (C.G.hi - C.G.lo) := by
    have k := hf.k 0x10000050 (by simp [Rcx.rds])
    refine (hT.kw T hf ho k (hB.lo _ (List.mem_append_right _ (.tail _ (.head _))))).trans (Eq.trans (read64_agree fun i hi => ?_) hf.n)
    refine (T.mm.fr _ (toNat_lt64 _) ?_).trans (he.k ho (k.1 i hi))
    rintro (q | ⟨j, hj, q⟩)
    · exact hf.nz ho (k.1 i hi) q
    · have ap := hf.ap j hj 0x10000050 (List.mem_cons_of_mem _ (by simp [Rcx.rds]))
      have := Bw.of k.2 hi
      unfold Ap at ap; unfold Bw at this q; omega
  have n40 : (readZ (a.oput M) 268435520 8).toNat = C.G.ts := by rw [e40, on (by omega)]
  have n50 : (readZ (a.oput M) 268435536 8).toNat = C.G.hi - C.G.lo := by rw [e50, on (by omega)]
  refine { fix := ?_, tag := ?_, slot := ?_, inj := ?_, root := ?_, rest := ?_, free := ?_, al := by rw [e12]; exact ft.1, room := by omega, top := by omega, lo := by omega, hi := by omega }
  · intro w h1 h2; rw [hT.mv]; exact mvL_non fun o _ => hB.not h1 h2 _ _
  · intro w hl h
    obtain ⟨w', s⟩ := he.live ho hB hl
    have : ∃ x k, Isp C.G C.M0 w x k := h.elim (fun h => ⟨_, _, (hB.ptr w hl).1 h⟩) fun h => ⟨_, _, (hB.ptr w hl).2 h⟩
    obtain ⟨x, k, q⟩ := this
    obtain ⟨o, h1, rfl, rfl, -⟩ := s.ptr q
    rw [hT.mv, mvL_ptr he.inv h1 q, q.tag]
    have g := ft.2.1 o h1
    have t : tg o.k < 16 := by cases o.k <;> decide
    refine UInt64.toNat_inj.mp ?_
    rw [low4, on (by omega), on (by omega)]; omega
  · intro b b' h
    rw [hT.mv] at h
    obtain ⟨o, h1, i, hi, hl, rfl, rfl⟩ := he.slot ho hB h
    have g := ft.2.1 o h1
    refine ⟨fun j hj => ?_, ?_⟩
    · have e := an (a := o.q + 8 * i) (i := j) (by omega)
      rw [e, hB.h, e, e12]
      exact ⟨.inr (.inl ⟨by omega, by omega⟩), by omega⟩
    · have s := he.inv.src o h1
      rw [hB.rd ho s.1 (by rw [← s.2]; exact hi), hT.mv, ← (he.word h1 hi hl).mv he.inv, ← T.copy hf ho hs (a := o.q + 8 * i) (by omega) (by omega), readZ_8]
      refine rd_agree (by omega) fun b h2 h3 => ?_
      have hb : C.G.H b := .inr (.inl ⟨by omega, by omega⟩)
      have e := on (a := b) (by omega)
      have := hT.mem (UInt64.ofNat b) (hB.ho _ ((hB.h _).2 (by rw [e]; exact hb))) (by rw [e]; exact hs b hb) (by rw [e]; exact Fr.stkH hf ho hb)
      rwa [e] at this
  · intro b c d h h'
    rw [hT.mv] at h h'
    obtain ⟨o, h1, i, hi, -, rfl, e⟩ := he.slot ho hB h
    obtain ⟨o', h1', i', hi', -, rfl, e'⟩ := he.slot ho hB h'
    have g := ft.2.1 o h1; have g' := ft.2.1 o' h1'
    have := congrArg UInt64.toNat (e.symm.trans e')
    rw [on (by omega), on (by omega)] at this
    have oo : o = o' := he.inv.lay.one h1 h1' (c := o.q + 8 * i) (by omega) (by omega) (by omega) (by omega)
    subst oo; rw [show i = i' by omega]
  · intro b hb
    obtain ⟨h1, h2, h3⟩ := hB.rts b hb
    have r := ho.rt _ h1
    have s := he.rt _ h1
    rw [← T.root hf ho h1 h2, UInt64.ofNat_toNat, h3] at s
    rw [hT.mv, ← s.mv he.inv, readZ_8]
    refine read64_agree fun i hi => ?_
    have e := an (a := b.toNat) (i := i) (by omega)
    rw [UInt64.ofNat_toNat] at e
    have o := hB.lo b (List.mem_append_left _ hb) i hi
    exact hT.mem _ o (by rw [e]; exact (r.2.2 i hi).2.2.2.2) (by omega)
  · intro y h1 h2 h3 h4
    obtain ⟨q, e⟩ := hB.rest y h1 h2 h3 h4
    have nh : ¬ C.G.H y.toNat := fun h => h3 ((hB.h y).2 h)
    have fr : y.toNat < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y.toNat := by
      by_cases c : C.bp.toNat ≤ y.toNat ∧ y.toNat < C.bp.toNat + 104
      · exact absurd (by omega) (q.d _ (hf.fr ((y.toNat - C.bp.toNat) / 8) (by omega)))
      · omega
    rw [hT.mem _ h1 q.st fr, T.off hf ho q.st fr, T.mm.fr _ (toNat_lt64 _) ?_, he.rest _ (toNat_lt64 _) nh q.bm q.w q.d, e]
    rintro (z | ⟨j, hj, z⟩)
    · exact (hf.qz ho z).elim q.bm nh
    · exact q.wd j hj z
  · intro y h1 h2; exact (hB.h y).2 (.inr (.inl ⟨by omega, h2⟩))

open Classical in
/-- What the machine `m` is when the collector has returned, as an answer. -/
noncomputable def ansC (C : Rcx) (L : List Ob) (m : X) : Ans where
  ret := m.reg 0
  oth y := if Off C.sp 14 y ∧ (y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y) then some (m.mem y) else none
  reg := m.reg
  mv := mvL C.G C.M0 L
  top := C.bp.toNat + 104

theorem tells {O : UInt64 → Prop} : Tells C O L M m (ansC C L m) := ⟨rfl, rfl, rfl, fun y _ h1 h2 => by
  show Option.getD (if _ then _ else _) _ = _; rw [if_pos ⟨h1, h2⟩]; rfl⟩

/-- **From the first root to the return, a collection is what the coroutine theorems count on.** -/
theorem coll_moved {R : Nat → UInt64} {s0 : UInt64} (hC : C.All s0) (hf : C.Fin) (hc : C.Code) (hc' : C.CodeS) (hx : Cpx C.code C.base C.A C.G C.sp 14 C.M0 R) (h13 : R 13 = UInt64.ofNat C.G.ts)
    (h5 : R 5 = C.bp) (H0 : Pt (C.A - 8028) C.sp 14 C.z 0 C.M0 R [] m) (hs : ∀ y, C.G.H y → Off C.sp 14 y) (hB : Bef C Y H Ch r M) :
    Reaches C.code C.base (fun m' => ∃ L S p M1 N, Ended C L S p M1 ∧ Ret C p M1 N m' ∧ Moved Y H Ch r M (ansC C L m') C.G.te) m :=
  (coll_ok hC hf hc hc' hx h13 h5 H0).mono fun _ ⟨L, S, p, M1, N, E, T⟩ => ⟨L, S, p, M1, N, E, T, moved_ok hC.ok hf hC.at_ hs hB E T tells⟩
end
end Mvmproof.Gcp
