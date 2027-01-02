import Mvmproof.Proofs.CollSwapAll
import Mvmproof.Proofs.CoHeap
import Mvmproof.Proofs.Obs

/-!
# The collector does what is asked of one

`moved_ok`: a collection that has gone from the first root to the return (`coll_ok`) is one as the coroutine theorems count on (`Moved`).  What is made of a word (`mvL`): the
new address, if it points to an object that has been copied.  `Bef`: what must be so of the program's words when the collector is called.  A pointer is one to `Moved` (`mkO`) if it is one to the collector (`Isp`): `isp_ptr`, `ptr_isp`.
So nothing is asked of the words the program knows; what is asked is that the marks are right, and where the collector looks for them.
`marks_ok`: at the return the marks are right again, those of the copies.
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

/-! ## What a pointer is -/
section
variable {H : UInt64 → Prop} {gc : Bool} {M : Nat → UInt8}

/-- Memory that has the same bitmaps, where the collector finds a pointer. -/
theorem isp_ptr {G : Geo} {M0 : Nat → UInt8} (ho : G.Ok) (hH : ∀ y : UInt64, G.H y.toNat → H y) (hb : ∀ y, G.In y → M0 y = M y) {w : UInt64} {x : Nat} {k : Bool} (h : Isp G M0 w x k) :
    if k then PtrC (mkO gc H G.toBm M) w else PtrO (mkO gc H G.toBm M) w := by
  have t : tg k < 16 := by cases k <;> decide
  have e1 := congrArg UInt64.toNat h.adr; have e2 := congrArg UInt64.toNat h.tag
  rw [on h.lt, hi60] at e1; rw [low4, on (by omega)] at e2
  have cv := ho.cov x h.src.h
  have e : (w - UInt64.ofNat (tg k)).toNat = x := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, on (by omega)]; omega), on (by omega)]; omega
  have bt : ∀ j, bitAt M (G.base j) G.pb x = bitAt M0 (G.base j) G.pb x := fun j => by unfold bitAt; rw [hb _ (in_at ho.bm j cv.1 cv.2)]
  have o : mkO gc H G.toBm M k (w - UInt64.ofNat (tg k)) := ⟨hH _ (by rw [e]; exact h.src.h), fun _ => by
    rw [e]; exact ⟨⟨by omega, cv.1, cv.2, ho.nr x h.src.h⟩, (bt false).trans h.start, (bt true).trans h.kind⟩⟩
  cases k
  · exact ⟨h.tag, o⟩
  · exact ⟨h.tag, o⟩

/-- And back: such a pointer is one to the collector, if marks are only where it looks. -/
theorem ptr_isp {G : Geo} {M0 : Nat → UInt8} (ho : G.Ok) (hF : ∀ x k, Mo G.toBm M x k → G.F x) (hb : ∀ y, G.In y → M0 y = M y) {w : UInt64} :
    (PtrC (mkO true H G.toBm M) w → Isp G M0 w (w - 1).toNat true) ∧ (PtrO (mkO true H G.toBm M) w → Isp G M0 w (w - 9).toNat false) := by
  have go : ∀ k, w &&& 15 = UInt64.ofNat (tg k) → mkO true H G.toBm M k (w - UInt64.ofNat (tg k)) → Isp G M0 w (w - UInt64.ofNat (tg k)).toNat k := fun k t h => by
    obtain ⟨⟨a, b, c, _⟩, s, c'⟩ := h.2 rfl
    have tl : tg k < 16 := by cases k <;> decide
    have t' := congrArg UInt64.toNat t
    rw [low4, on (by omega)] at t'
    have e : (w - UInt64.ofNat (tg k)).toNat = w.toNat - tg k := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, on (by omega)]; omega), on (by omega)]
    have bt : ∀ j, bitAt M0 (G.base j) G.pb (w - UInt64.ofNat (tg k)).toNat = bitAt M (G.base j) G.pb (w - UInt64.ofNat (tg k)).toNat := fun j => by unfold bitAt; rw [hb _ (in_at ho.bm j b c)]
    exact ⟨t, by apply UInt64.toNat_inj.mp; rw [hi60, on (toNat_lt64 _), e]; omega, toNat_lt64 _, hF _ _ (h.2 rfl), (bt false).trans s, (bt true).trans c'⟩
  exact ⟨fun q => go true q.1 q.2, fun q => go false q.1 q.2⟩
end

section
variable [o : Oth] {C : Rcx} {M1 N M : Nat → UInt8} {p : Nat} {L : List Ob} {S : Nat → Prop} {m : X}

/-- The objects that are marked. -/
abbrev Rcx.ob (C : Rcx) (H : UInt64 → Prop) : (Nat → UInt8) → Co.Obj := mkO true H C.G.toBm

/-- The bytes the collector does not touch. -/
structure Rcx.Quiet (C : Rcx) (y : Nat) : Prop where
  st : Off C.sp 15 y
  bm : ¬ C.G.In y
  w : ¬ C.W y
  d : ∀ c, C.D c → ¬ (c ≤ y ∧ y < c + 8)
  wd : ∀ i, i < nW → ¬ Bw (C.wd i) y

/-- The word that stops the threads: 0 at the call, set while the collector goes, 0 again when it returns.  The kernel's collector knows nothing of it. -/
def Flag (y : Nat) : Prop := 0x10000FC8 ≤ y ∧ y < 0x10000FD0

/-- When the collector is called, the program knows the words `r`; memory is `M`. -/
structure Bef {ι : Type} (C : Rcx) (Y : _root_.Mvmproof.Lay ι) (H Ch : UInt64 → Prop) (r : Roots) (M : Nat → UInt8) : Prop where
  h : ∀ y : UInt64, C.G.H y.toNat → H y
  /-- until the first root is looked at the collector writes nothing where objects live -/
  hm : ∀ a, a < 2 ^ 64 → C.G.H a → C.M0 a = M a
  /-- the words known are among the roots; a register that is not saved, a word of the stack that is no root, points to no object -/
  reg : ∀ i w, r.reg i = some w → (∃ c, C.D c ∧ read64 C.M0 (UInt64.ofNat c) = w) ∨ (¬ PtrC (C.ob H M) w ∧ ¬ PtrO (C.ob H M) w)
  stk : ∀ w, r.stk w → (∃ c, C.D c ∧ read64 C.M0 (UInt64.ofNat c) = w) ∨ (¬ PtrC (C.ob H M) w ∧ ¬ PtrO (C.ob H M) w)
  /-- the program's bytes: the objects', the fixed roots', those of the space's bounds -/
  ho : ∀ y, H y → Y.O y
  lo : ∀ b ∈ Rts ++ [268435520, 268435536], ∀ k : Nat, k < 8 → Y.O (b + k.toUInt64)
  rts : ∀ b ∈ Rts, C.D b.toNat ∧ (b.toNat + 8 ≤ C.bp.toNat ∨ C.bp.toNat + 104 ≤ b.toNat) ∧ read64 C.M0 b = readZ M b 8
  /-- the bitmaps and the words that say where they are are the program's; until the first root is looked at the collector writes none of the bitmaps -/
  bo : ∀ y : UInt64, C.G.In y.toNat → Y.O y
  co : ∀ b ∈ cfgWords, ∀ k : Nat, k < 8 → Y.O (b + k.toUInt64)
  bm : ∀ y, C.G.In y → C.M0 y = M y
  /-- the marks are right, and but for those in other threads' regions are those of objects in the space being left or in the lock arena -/
  mks : Obs C.G.toBm (Mo C.G.toBm M) M
  src : ∀ x k, Mo C.G.toBm M x k → C.G.F x
  /-- the first word of an object that is no cons is a header; no CAR looks as if the cons had been copied -/
  hd : ∀ x k, Mo C.G.toBm M x k → Hd C.G.toBm k (read64 M (UInt64.ofNat x))
  rest : ∀ y : UInt64, Y.O y → (∀ k, ¬ CcW (Y.fs k) y) → ¬ H y → ¬ Ch y → (C.Quiet y.toNat ∧ C.M0 y.toNat = M y.toNat) ∨ (bareM = false ∧ Flag y.toNat ∧ M y.toNat = 0)
  /-- the space is not too small for the reserve, nor too large -/
  big : 65536 ≤ C.G.hi - C.G.lo ∧ C.G.te < 2 ^ 61

/-! ## Memory when the collector has returned -/

theorem Ret.off (T : Ret C p M1 N m) (hf : C.Fin) (ho : C.Ok) {y : Nat} (h1 : Off C.sp 15 y) (h2 : y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y) : m.mem y = N y := by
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
theorem Ret.copy (T : Ret C p M1 N m) (hf : C.Fin) (ho : C.Ok) (hs : ∀ y, C.G.H y → Off C.sp 15 y) {a : Nat} (h1 : C.G.ts ≤ a) (h2 : a + 8 ≤ C.G.te) : read64 m.mem (UInt64.ofNat a) = read64 M1 (UInt64.ofNat a) := by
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

variable {ι : Type} {Y : _root_.Mvmproof.Lay ι} {H Ch : UInt64 → Prop} {r : Roots} {a : Ans}

/-- A pointer is one to the collector. -/
theorem Bef.ptr (hB : Bef C Y H Ch r M) (ho : C.Ok) (w : UInt64) : (PtrC (C.ob H M) w → Isp C.G C.M0 w (w - 1).toNat true) ∧ (PtrO (C.ob H M) w → Isp C.G C.M0 w (w - 9).toNat false) := ptr_isp ho.ok hB.src hB.bm
/-- A word that points to no object is not one that the collector takes for a pointer. -/
theorem not_isp (ho : C.Ok) (hH : ∀ y : UInt64, C.G.H y.toNat → H y) (hb : ∀ y, C.G.In y → C.M0 y = M y) {w : UInt64} (h1 : ¬ PtrC (C.ob H M) w) (h2 : ¬ PtrO (C.ob H M) w) (x : Nat) (k : Bool) : ¬ Isp C.G C.M0 w x k := fun q => by
  have := isp_ptr (gc := true) ho.ok hH hb q
  cases k
  · exact h2 this
  · exact h1 this
theorem Bef.not (hB : Bef C Y H Ch r M) (ho : C.Ok) {w : UInt64} (h1 : ¬ PtrC (C.ob H M) w) (h2 : ¬ PtrO (C.ob H M) w) (x : Nat) (k : Bool) : ¬ Isp C.G C.M0 w x k := not_isp ho hB.h hB.bm h1 h2 x k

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
theorem Bef.obj (hB : Bef C Y H Ch r M) (ho : C.Ok) {w : UInt64} (hl : Live (C.ob H M) r M w) :
    (PtrC (C.ob H M) w → ∃ x, Isp C.G C.M0 w x true ∧ w - 1 = UInt64.ofNat (x + 8 * 0) ∧ w + 7 = UInt64.ofNat (x + 8 * 1) ∧ szs C.M0 x true = 16) ∧
    (PtrO (C.ob H M) w → boxed (readZ M (w - 9) 8) → ∃ x, Isp C.G C.M0 w x false ∧ w - 9 = UInt64.ofNat (x + 8 * 0) ∧ 8 * 0 < szs C.M0 x false ∧ read64 C.M0 (UInt64.ofNat x) &&& 255 ∉ leafs ∧
      ∀ i, i < (readZ M (w - 9) 8).toNat / 256 → w + 7 + UInt64.ofNat (8 * i) = UInt64.ofNat (x + 8 * (i + 2)) ∧ 8 * (i + 2) < szs C.M0 x false) := by
  refine ⟨fun h => ⟨_, (hB.ptr ho w).1 h, ?_, ?_, rfl⟩, fun h hb => ?_⟩
  · rw [Nat.mul_zero, Nat.add_zero, UInt64.ofNat_toNat]
  · rw [UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
  · have q := (hB.ptr ho w).2 h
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

/-- **What can be reached has been looked at.** -/
theorem Ended.live (he : Ended C L S p M1) (ho : C.Ok) (hB : Bef C Y H Ch r M) {w : UInt64} (hl : Live (C.ob H M) r M w) : ∃ w', Sc C.G C.M0 L w w' := by
  have step : ∀ {w x k i}, (∃ w', Sc C.G C.M0 L w w') → Isp C.G C.M0 w x k → 8 * i < szs C.M0 x k → (k = false → read64 C.M0 (UInt64.ofNat x) &&& 255 ∉ leafs) →
      ∃ w', Sc C.G C.M0 L (readZ M (UInt64.ofNat (x + 8 * i)) 8) w' := fun {w x k i} ⟨w', s⟩ q hi hk => by
    obtain ⟨o, h1, rfl, rfl, -⟩ := s.ptr q
    rw [hB.rd ho q.sta hi]
    exact ⟨_, he.word h1 (by rw [(he.inv.src o h1).2]; exact hi) fun l => hk l.1 l.2⟩
  induction hl with
  | reg h =>
    rcases hB.reg _ _ h with ⟨c, h1, rfl⟩ | n
    · exact ⟨_, he.rt c h1⟩
    · exact ⟨_, .inl ⟨hB.not ho n.1 n.2, rfl⟩⟩
  | stk h =>
    rcases hB.stk _ h with ⟨c, h1, rfl⟩ | n
    · exact ⟨_, he.rt c h1⟩
    · exact ⟨_, .inl ⟨hB.not ho n.1 n.2, rfl⟩⟩
  | root h => obtain ⟨h1, -, e⟩ := hB.rts _ h; have := he.rt _ h1; rw [UInt64.ofNat_toNat, e] at this; exact ⟨_, this⟩
  | car hl q ih => obtain ⟨x, h1, h2, h3, h4⟩ := (hB.obj ho hl).1 q; rw [h2]; exact step ih h1 (by omega) nofun
  | cdr hl q ih => obtain ⟨x, h1, h2, h3, h4⟩ := (hB.obj ho hl).1 q; rw [h3]; exact step ih h1 (by omega) nofun
  | el hl q hb hi ih => obtain ⟨x, h1, h2, h3, h4, h5⟩ := (hB.obj ho hl).2 q hb; rw [(h5 _ hi).1]; exact step ih h1 (h5 _ hi).2 fun _ => h4

/-- A word of a reached object: it is one of an object that has been copied, and where. -/
theorem Ended.slot (he : Ended C L S p M1) (ho : C.Ok) (hB : Bef C Y H Ch r M) {a a' : UInt64} (h : Slot (C.ob H M) r M (mvL C.G C.M0 L) a a') :
    ∃ o ∈ L, ∃ i, 8 * i < o.n ∧ ¬ Lf C.M0 o ∧ a = UInt64.ofNat (o.x + 8 * i) ∧ a' = UInt64.ofNat (o.q + 8 * i) := by
  have cp : ∀ {w x k}, Live (C.ob H M) r M w → Isp C.G C.M0 w x k → ∃ o ∈ L, o.x = x ∧ o.k = k ∧ o.n = szs C.M0 x k ∧ mvL C.G C.M0 L w = UInt64.ofNat (o.q + tg k) := fun {w x k} hl q => by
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
  mem : ∀ y : UInt64, O y → Off C.sp 15 y.toNat → (y.toNat < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y.toNat) → a.oput M y.toNat = m.mem y.toNat

theorem zero_byte {M : Nat → UInt8} {a x : Nat} (h : read64 M (UInt64.ofNat a) = 0) (ha : a + 8 ≤ 2 ^ 64) (h1 : a ≤ x) (h2 : x < a + 8) : M x = 0 := by
  have e : (UInt64.ofNat a).toNat = a := on (by omega)
  have w := write64_in M (fun _ => 0) (a := UInt64.ofNat a) (v := 0) (x := x) (by rw [e]; exact ha) (by rw [e]; exact h1) (by rw [e]; exact h2)
  have s := write64_same (fun _ => 0) (UInt64.ofNat a)
  rw [show read64 (fun _ => 0) (UInt64.ofNat a) = 0 by unfold read64; simp] at s
  rw [s] at w
  have t := write64_same M (UInt64.ofNat a)
  rw [h] at t
  rwa [t] at w

/-- No byte of a word that stays, or is written, is in the frame. -/
theorem kw_fr (hf : C.Fin) (ho : C.Ok) {y : Nat} (k : C.K y) : y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y := by
  by_cases c : C.bp.toNat ≤ y ∧ y < C.bp.toNat + 104
  · have := ((ho.rt _ (hf.fr ((y - C.bp.toNat) / 8) (by omega))).2.2 ((y - C.bp.toNat) % 8) (by omega)).2.2.1
    rw [show C.bp.toNat + 8 * ((y - C.bp.toNat) / 8) + (y - C.bp.toNat) % 8 = y by omega] at this
    exact absurd k this
  · omega

/-- A word that stays where it is, or one that is written. -/
theorem Tells.kw {O : UInt64 → Prop} {a : Ans} (hT : Tells C O L M m a) (T : Ret C p M1 N m) (hf : C.Fin) (ho : C.Ok) {b : UInt64} (h : C.Kw b ∧ b.toNat + 8 ≤ 2 ^ 64) (hO : ∀ k : Nat, k < 8 → O (b + k.toUInt64)) : readZ (a.oput M) b 8 = read64 N b := by
  rw [readZ_8]
  refine read64_agree fun i hi => ?_
  have k := h.1 i hi
  have q := ho.kp _ k
  have fr := kw_fr hf ho k
  rw [hT.mem _ (hO i hi) q.2.2.2.2 fr, T.off hf ho q.2.2.2.2 fr]

/-! ## The marks at the return -/

/-- The objects then: the copies. -/
def Now (L : List Gcp.Ob) (x : Nat) (k : Bool) : Prop := ∃ o ∈ L, o.q = x ∧ o.k = k

/-- No byte of the bitmaps is in the frame. -/
theorem in_fr (hf : C.Fin) (ho : C.Ok) {y : Nat} (hy : C.G.In y) : y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y := by
  by_cases c : C.bp.toNat ≤ y ∧ y < C.bp.toNat + 104
  · have := ((ho.rt _ (hf.fr ((y - C.bp.toNat) / 8) (by omega))).2.2 ((y - C.bp.toNat) % 8) (by omega)).2.1
    rw [show C.bp.toNat + 8 * ((y - C.bp.toNat) / 8) + (y - C.bp.toNat) % 8 = y by omega] at this
    exact absurd hy this
  · omega

/-- **The marks at the return**: none in the space that was left and in the lock arena; elsewhere what there was, and the copies'. -/
theorem Ended.marks (he : Ended C L S p M1) (T : Ret C p M1 N m) (hf : C.Fin) (ho : C.Ok) (hb : ∀ y, C.G.In y → Off C.sp 15 y) (k : Bool) {z : Nat} (h1 : C.G.pb ≤ z) (h2 : z < C.G.pe) :
    (C.G.F z → bitAt m.mem (C.G.base k) C.G.pb z = false) ∧
      (¬ C.G.F z → bitAt m.mem (C.G.base k) C.G.pb z = (bitAt C.M0 (C.G.base k) C.G.pb z || L.any fun o => (!k || o.k) && decide (gr C.G.pb o.q = gr C.G.pb z))) := by
  have hy := in_at ho.ok.bm k h1 h2
  have y64 := ho.ok.bm.in64 hy
  have e := T.off hf ho (hb _ hy) (in_fr hf ho hy)
  have al := hf.al; have cv := hf.cv; have ne := ho.ok.ne
  obtain ⟨⟨a1, e1⟩, ⟨a2, e2⟩, ⟨a3, e3⟩, ⟨a4, e4⟩⟩ := al
  constructor
  · intro h
    have q : C.G.Qz (C.G.base k + gr C.G.pb z / 8) := .inl ⟨k, by
      unfold Geo.Mk gr; unfold Geo.F at h
      rcases h with h | h
      · exact .inl (by omega)
      · exact .inr (by omega)⟩
    unfold bitAt; rw [e, T.mm.zr _ y64 q]; exact Nat.zero_testBit _
  · intro h
    rw [← he.inv.bit k z h1 h2]
    unfold bitAt; rw [e, T.mm.fr _ y64 ?_]
    rintro (q | ⟨j, hj, q⟩)
    · rcases q with ⟨k', q⟩ | q
      · have l := (gr_lt (B := C.G.toBm) h1 h2).1
        have dj := ho.ok.bm.dj
        have b1 : C.G.base false = C.G.b := rfl
        have b2 : C.G.base true = C.G.c := rfl
        have len : C.G.len = (C.G.pe - C.G.pb) / 128 + 8 := rfl
        unfold Geo.F at h; unfold Geo.Mk at q
        have kk : k' = k := by
          cases k <;> cases k' <;> first | rfl | (exfalso; rw [b1, b2] at q; omega)
        subst kk
        unfold gr at q
        rcases q with q | q
        · exact h (.inl (by omega))
        · exact h (.inr (by omega))
      · exact (ho.ok.heap _ (.inr (.inr q))).2 hy
    · exact (ho.kp _ (Kw.at (hf.kw j hj).1 (hf.kw j hj).2 q)).2.2.1 hy

/-- **After a collection the marks are right**, those of the copies: all of them in the space that was filled, below the allocation pointer. -/
theorem marks_ok (ho : C.Ok) (hf : C.Fin) (hA : C.G.At C.M0) (hstk : C.G.Stk C.M0 C.sp 15) (hB : Bef C Y H Ch r M) (he : Ended C L S p M1) (T : Ret C p M1 N m) (hT : Tells C Y.O L M m a) :
    Obs C.G.toBm (Now L) (a.oput M) ∧ ∀ x k, Now L x k → C.G.ts ≤ x ∧ x < (a.reg 12).toNat := by
  have F := he.fr ho hf.toFin0 hA hstk.F
  have ft := he.inv.facts ho.ok
  have p2 := F.p2; have tl := ho.wf.lt; have pb := ho.ok.sep.pb
  have cv : ∀ y, C.G.F y → C.G.pb ≤ y ∧ y < C.G.pe := fun y h => ho.ok.cov y h.h
  have hq : ∀ o ∈ L, o.q % 16 = 0 ∧ o.q + 16 < 2 ^ 64 := fun o h => by have := ft.2.1 o h; omega
  have bits : ∀ k z, C.G.pb ≤ z → z < C.G.pe → bitAt C.M0 (C.G.base k) C.G.pb z = bitAt M (C.G.base k) C.G.pb z := fun k z h1 h2 => by unfold bitAt; rw [hB.bm _ (in_at ho.ok.bm k h1 h2)]
  have mb : ∀ k z, C.G.pb ≤ z → z < C.G.pe → bitAt (a.oput M) (C.G.base k) C.G.pb z = bitAt m.mem (C.G.base k) C.G.pb z := fun k z h1 h2 => by
    have hy := in_at ho.ok.bm k h1 h2
    have e := on (ho.ok.bm.in64 hy)
    have := hT.mem (UInt64.ofNat (C.G.base k + gr C.G.pb z / 8)) (hB.bo _ (by rw [e]; exact hy)) (by rw [e]; exact hstk.bm _ hy) (by rw [e]; exact in_fr hf ho hy)
    unfold bitAt; rw [e] at this; rw [this]
  have dt : ∀ {z}, C.G.ts ≤ z → z < C.G.te → ¬ C.G.F z := fun {z} h1 h2 q => by have := ho.ok.ft; have := ho.ok.tl; unfold Geo.F at q; omega
  have inF : ∀ o ∈ L, C.G.ts ≤ o.q ∧ o.q < C.G.te := fun o h => by have := ft.2.1 o h; omega
  have any : ∀ k z, z % 16 = 0 → C.G.pb ≤ z → z < C.G.pe → ¬ C.G.rg z → (bitAt (a.oput M) (C.G.base k) C.G.pb z = true ↔ ∃ o ∈ L, o.q = z ∧ (k = true → o.k = true)) := fun k z h0 h1 h2 h3 => by
    rw [mb k z h1 h2]
    obtain ⟨m1, m2⟩ := he.marks T hf ho hstk.bm k h1 h2
    by_cases f : C.G.F z
    · rw [m1 f]
      exact ⟨nofun, fun ⟨o, o1, o2, _⟩ => absurd (o2 ▸ f) (dt (inF o o1).1 (inF o o1).2)⟩
    · have no : bitAt C.M0 (C.G.base k) C.G.pb z = false := Bool.eq_false_iff.mpr fun q => by
        rw [bits k z h1 h2] at q
        cases k
        · obtain ⟨j, hj⟩ := (hB.mks.start z h0 h1 h2 h3).mp q; exact f (hB.src _ _ hj)
        · exact f (hB.src _ _ ((hB.mks.cons z h0 h1 h2 h3).mp q))
      rw [m2 f, no, Bool.false_or, List.any_eq_true]
      refine exists_congr fun o => and_congr_right fun o1 => ?_
      have g := ft.2.1 o o1
      have := cv o.x (he.inv.src o o1).1.src
      have cq := ho.ok.cov o.q (.inr (.inl (inF o o1)))
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
      have : gr C.G.pb o.q = gr C.G.pb z ↔ o.q = z := by unfold gr; omega
      rw [this, and_comm]
      exact and_congr_right fun _ => by cases k <;> simp
  have cfg : ∀ b ∈ [pageBaseA, bitmapA, kindDeltaA], read64 (a.oput M) b = read64 C.M0 b := fun b h => by
    have h' : b ∈ C.rds ∧ b ∈ cfgWords := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> exact ⟨by unfold Rcx.rds; simp [pageBaseA, bitmapA, kindDeltaA], by simp [cfgWords]⟩
    have k := hf.k b h'.1
    rw [← readZ_8, hT.kw T hf ho k (hB.co b h'.2)]
    refine read64_agree fun i hi => (T.mm.fr _ (toNat_lt64 _) ?_).trans (F.k _ (k.1 i hi))
    rintro (q | ⟨j, hj, q⟩)
    · exact hf.nz ho (k.1 i hi) q
    · have ap := hf.ap j hj b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'.1))
      have := Bw.of k.2 hi
      unfold Ap at ap; unfold Bw at this q; omega
  have uni : ∀ o ∈ L, ∀ o' ∈ L, o.q = o'.q → o = o' := fun o h o' h' e => by
    have g := ft.2.1 o h; have g' := ft.2.1 o' h'
    exact he.inv.lay.one h h' (c := o.q) (by omega) (by omega) (by omega) (by omega)
  refine ⟨⟨?_, ?_, ?_, fun z h0 h1 h2 h3 => ?_, fun z h0 h1 h2 h3 => ?_⟩, ?_⟩
  · have b := hA.bm
    exact ⟨(cfg _ (by simp)).trans b.pb, (cfg _ (by simp)).trans b.b, by rw [cfg _ (by simp), cfg _ (by simp)]; exact b.c⟩
  · rintro _ _ ⟨o, h, rfl, rfl⟩
    have q : C.G.H o.q := .inr (.inl (inF o h))
    exact ⟨(hq o h).1, (ho.ok.cov _ q).1, (ho.ok.cov _ q).2, ho.ok.nr _ q⟩
  · rintro _ ⟨o, h, rfl, k1⟩ ⟨o', h', e, k2⟩
    rw [uni o' h' o h e, k1] at k2; cases k2
  · rw [show C.G.base false = C.G.toBm.base false from rfl, any false z h0 h1 h2 h3]
    exact ⟨fun ⟨o, h, e, _⟩ => ⟨_, o, h, e, rfl⟩, fun ⟨_, o, h, e, _⟩ => ⟨o, h, e, nofun⟩⟩
  · rw [show C.G.base true = C.G.toBm.base true from rfl, any true z h0 h1 h2 h3]
    exact ⟨fun ⟨o, h, e, k⟩ => ⟨o, h, e, k rfl⟩, fun ⟨o, h, e, k⟩ => ⟨o, h, e, fun _ => k⟩⟩
  · rintro _ _ ⟨o, h, rfl, rfl⟩
    have g := ft.2.1 o h
    rw [hT.r12, T.r12, on (by omega)]; omega

/-- Where objects are when the collector has returned: in the space that was filled; the lock arena is empty. -/
def Rcx.dm (C : Rcx) : Dm := ⟨C.G.ts, C.tn, C.G.la, C.G.la⟩

omit [Gca] in
/-- A header is no pointer. -/
theorem Hdr.not {G : Geo} {w : UInt64} (h : Hdr w) (l : w &&& 255 ∉ leafs) (x : Nat) (k : Bool) : ¬ Isp G M w x k := fun q => by
  have := h.2 l
  cases k
  · exact this.2 q.tag
  · exact this.1 q.tag

/-- The first word of an object that has been copied, in the memory the collector started in and in the copy. -/
theorem Ended.fst (he : Ended C L S p M1) (ho : C.Ok) (hf : C.Fin) (hstk : C.G.Stk C.M0 C.sp 15) (hB : Bef C Y H Ch r M) (T : Ret C p M1 N m) (hT : Tells C Y.O L M m a) (F : Fr C M1 p) {o : Ob} (h : o ∈ L) :
    read64 (a.oput M) (UInt64.ofNat o.q) = read64 M1 (UInt64.ofNat o.q) ∧ Hd C.G.toBm o.k (read64 C.M0 (UInt64.ofNat o.x)) := by
  have g := (he.inv.facts ho.ok).2.1 o h
  have p2 := F.p2; have tl := ho.wf.lt
  have s := he.inv.src o h
  have hs := hstk.heap
  constructor
  · rw [← T.copy hf ho hs (a := o.q) (by omega) (by omega)]
    refine rd_agree (by omega) fun b h2 h3 => ?_
    have hb : C.G.H b := .inr (.inl ⟨by omega, by omega⟩)
    have e := on (a := b) (by omega)
    have := hT.mem (UInt64.ofNat b) (hB.ho _ (hB.h _ (by rw [e]; exact hb))) (by rw [e]; exact hs b hb) (by rw [e]; exact Fr.stkH hf ho hb)
    rwa [e] at this
  · have cv := ho.ok.cov o.x s.1.src.h
    have m1 : Mo C.G.toBm M o.x o.k := by
      have bt : ∀ j, bitAt C.M0 (C.G.base j) C.G.pb o.x = bitAt M (C.G.base j) C.G.pb o.x := fun j => by unfold bitAt; rw [hB.bm _ (in_at ho.ok.bm j cv.1 cv.2)]
      exact ⟨⟨s.1.al, cv.1, cv.2, ho.ok.nr _ s.1.src.h⟩, (bt false).symm.trans s.1.start, (bt true).symm.trans s.1.kind⟩
    have := hB.rd ho (i := 0) s.1 (by have := (ho.wf.obj _ _ s.1).1; omega)
    rw [show o.x + 8 * 0 = o.x by omega, readZ_8] at this
    rw [← this]; exact hB.hd _ _ m1

/-- Nor does a copy's CAR look like a mark. -/
theorem Ended.car (he : Ended C L S p M1) (ho : C.Ok) (hf : C.Fin) (hstk : C.G.Stk C.M0 C.sp 15) (hB : Bef C Y H Ch r M) (T : Ret C p M1 N m) (hT : Tells C Y.O L M m a) (F : Fr C M1 p) {o : Ob} (h : o ∈ L) (k : o.k = true) :
    Nf C.G.toBm (read64 (a.oput M) (UInt64.ofNat o.q)) := by
  obtain ⟨c, n⟩ := he.fst ho hf hstk hB T hT F h
  rw [k] at n
  have g := (he.inv.facts ho.ok).2.1 o h
  have d := he.inv.done he.cur h (i := 0) (by omega)
  rw [show o.x + 8 * 0 = o.x by omega, show o.q + 8 * 0 = o.q by omega] at d
  rw [c]
  rcases d.2 fun q => Bool.noConfusion (k.symm.trans q.1) with ⟨-, e⟩ | ⟨o', h', -, e⟩
  · rw [e]; exact n
  · have g' := (he.inv.facts ho.ok).2.1 o' h'
    have := F.p2; have := ho.wf.lt
    have t : tg o'.k = 1 ∨ tg o'.k = 9 := by cases o'.k <;> simp [tg]
    refine .of fun q => ?_
    have q := congrArg UInt64.toNat q
    rw [e, low4, on (by omega)] at q
    have : (15 : UInt64).toNat = 15 := rfl
    omega

/-- The first word of a copy that is no cons is the object's. -/
theorem Ended.hdr (he : Ended C L S p M1) (ho : C.Ok) (hf : C.Fin) (hstk : C.G.Stk C.M0 C.sp 15) (hB : Bef C Y H Ch r M) (T : Ret C p M1 N m) (hT : Tells C Y.O L M m a) (F : Fr C M1 p) {o : Ob} (h : o ∈ L) (k : o.k = false) :
    read64 (a.oput M) (UInt64.ofNat o.q) = read64 C.M0 (UInt64.ofNat o.x) ∧ Hdr (read64 C.M0 (UInt64.ofNat o.x)) := by
  obtain ⟨c, hd⟩ := he.fst ho hf hstk hB T hT F h
  rw [k] at hd
  have g := (he.inv.facts ho.ok).2.1 o h
  have e0 : ∀ z, z + 8 * 0 = z := fun z => by omega
  refine ⟨?_, hd⟩
  rw [c]
  have d := he.inv.done he.cur h (i := 0) (by omega)
  rw [e0, e0] at d
  by_cases l : Lf C.M0 o
  · exact d.1 l
  · exact (d.2 l).non fun x j => hd.not (fun q => l ⟨k, q⟩) x j

/-- **After a collection the heap is as the next one needs it**: the copies are whole, none is in another, and none is where new objects go. -/
theorem mks_ok (lt : p < C.lim) (ho : C.Ok) (hf : C.Fin) (hA : C.G.At C.M0) (hstk : C.G.Stk C.M0 C.sp 15) (hB : Bef C Y H Ch r M) (he : Ended C L S p M1) (T : Ret C p M1 N m) (hT : Tells C Y.O L M m a) :
    Mks C.G.toBm C.dm (a.oput M) (a.reg 12).toNat C.tn := by
  obtain ⟨h, l⟩ := marks_ok ho hf hA hstk hB he T hT
  have F := he.fr ho hf.toFin0 hA hstk.F
  have ft := he.inv.facts ho.ok
  have p1 := F.p1; have p2 := F.p2
  have tl := ho.wf.lt; have ne := ho.ok.ne; have te := hf.te
  unfold Rcx.lim at lt
  have tn : C.tn = C.G.ts + (C.G.hi - C.G.lo) := rfl
  have e12 : (a.reg 12).toNat = p := by rw [hT.r12, T.r12, on (by omega)]
  have cp : ∀ {x k}, Mo C.G.toBm (a.oput M) x k → ∃ o ∈ L, o.q = x ∧ o.k = k ∧ szs (a.oput M) x k = o.n := fun {x k} q => by
    obtain ⟨o, o1, rfl, rfl⟩ := (h.mo _ _).mpr q
    refine ⟨o, o1, rfl, rfl, ?_⟩
    rw [(he.inv.src o o1).2]
    unfold szs
    by_cases k : o.k = true
    · rw [k]; rfl
    · rw [(he.hdr ho hf hstk hB T hT F o1 (Bool.eq_false_iff.mpr k)).1]
  refine ⟨h.self, fun x k q => ?_, fun x k q => ?_, fun x k y j q q' n => ?_, fun x q => ?_, fun x q => ?_, fun y q => ?_, fun y q => ?_, ?_⟩
  · obtain ⟨o, o1, rfl, rfl, e⟩ := cp q
    have g := ft.2.1 o o1
    rw [e]; exact ⟨g.2.2.2.2, .inl ⟨g.2.2.1, by show _ ≤ C.tn; omega⟩⟩
  · obtain ⟨o, o1, rfl, rfl, e⟩ := cp q
    have g := ft.2.1 o o1
    rw [e, e12]; exact .inl g.2.2.2.1
  · obtain ⟨o, o1, rfl, rfl, e⟩ := cp q
    obtain ⟨o', o1', rfl, rfl, e'⟩ := cp q'
    have g := ft.2.1 o o1; have g' := ft.2.1 o' o1'
    rw [e, e']
    apply Classical.byContradiction; intro w
    refine n (congrArg Ob.q ?_)
    by_cases c : o.q ≤ o'.q
    · exact he.inv.lay.one o1 o1' (c := o'.q) c (by omega) (by omega) (by omega)
    · exact he.inv.lay.one o1 o1' (c := o.q) (by omega) (by omega) (by omega) (by omega)
  · obtain ⟨o, o1, rfl, k, e⟩ := cp q
    obtain ⟨e1, e2⟩ := he.hdr ho hf hstk hB T hT F o1 k
    rw [e1]; exact e2
  · obtain ⟨o, o1, rfl, k, e⟩ := cp q
    exact he.car ho hf hstk hB T hT F o1 k
  · refine (ho.ok.heap y ?_).2
    rcases q with q | q
    · have q : C.G.ts ≤ y ∧ y < C.tn := q; exact .inr (.inl ⟨q.1, by omega⟩)
    · have : C.G.la ≤ y ∧ y < C.G.la := q; omega
  · refine ho.ok.nr y ?_
    rcases q with q | q
    · have q : C.G.ts ≤ y ∧ y < C.tn := q; exact .inr (.inl ⟨q.1, by omega⟩)
    · have : C.G.la ≤ y ∧ y < C.G.la := q; omega
  · refine ⟨?_, Nat.le_refl _, by show C.tn < _; omega, ho.ok.lim.2.2.1⟩
    rw [e12]; exact ft.2.2

theorem Vz_0 {V : Nat → UInt64} : Vz C p V 0 = UInt64.ofNat C.G.ts := by unfold Vz; split <;> rfl
/-- The hosted build's. -/
theorem Vz_h (hb : bareM = false) {V : Nat → UInt64} : Vz C p V = set (set (set (set (set (set (set (Vf (set (set (set (set V 0 (UInt64.ofNat C.G.ts)) 1 (UInt64.ofNat C.G.lo)) 2 (V 2 - UInt64.ofNat (p - C.G.ts) <<< 1)) 3 (V 3 + 1)) (UInt64.ofNat C.G.la)) 10 0)
    4 (UInt64.ofNat p)) 5 (UInt64.ofNat (C.lm p))) 8 (V 3 + 1)) 6 0) 9 0) 7 (V 7 - 1) := by unfold Vz; rw [hb]; rfl
theorem Vz_b (hb : bareM = true) {V : Nat → UInt64} : Vz C p V 2 = 0 := by unfold Vz; rw [hb]; rfl
theorem Vz_6 (hb : bareM = false) {V : Nat → UInt64} : Vz C p V 6 = 0 := by unfold Vz; rw [hb]; rfl

/-- What the collector has left in the words it writes, as the program sees it. -/
theorem wds_ok (ho : C.Ok) (hf : C.Fin) (T : Ret C p M1 N m) {O : UInt64 → Prop} (hT : Tells C O L M m a) {i : Nat} (hi : i < nW) (hO : ∀ k : Nat, k < 8 → O (C.wd i + k.toUInt64)) :
    readZ (a.oput M) (C.wd i) 8 = Vz C p (fun i => C.r (C.wd i)) i := (hT.kw T hf ho (hf.kw i hi) hO).trans (T.mm.v i hi)

/-- What the program finds when the collector has returned: the heap's shape, and what is in the words the collector writes. -/
structure Aft (C : Rcx) (O : UInt64 → Prop) (M : Nat → UInt8) (a : Ans) : Prop where
  mks : Mks C.G.toBm C.dm (a.oput M) (a.reg 12).toNat C.tn
  top : C.G.ts ≤ (a.reg 12).toNat ∧ (a.reg 12).toNat < C.lim ∧ a.reg 14 = UInt64.ofNat (C.lm (a.reg 12).toNat)
  wd : ∀ i, i < nW → (∀ k : Nat, k < 8 → O (C.wd i + k.toUInt64)) → readZ (a.oput M) (C.wd i) 8 = Vz C (a.reg 12).toNat (fun i => C.r (C.wd i)) i
  /-- a root that is 0 stays so -/
  rt : ∀ b : UInt64, C.D b.toNat → (b.toNat + 8 ≤ C.bp.toNat ∨ C.bp.toNat + 104 ≤ b.toNat) → (∀ k : Nat, k < 8 → O (b + k.toUInt64)) → C.r b = 0 → readZ (a.oput M) b 8 = 0

theorem aft_ok (lt : p < C.lim) (ho : C.Ok) (hf : C.Fin) (hA : C.G.At C.M0) (hstk : C.G.Stk C.M0 C.sp 15) (hB : Bef C Y H Ch r M) (he : Ended C L S p M1) (T : Ret C p M1 N m) (hT : Tells C Y.O L M m a) : Aft C Y.O M a := by
  have F := he.fr ho hf.toFin0 hA hstk.F
  have p1 := F.p1; have p2 := F.p2
  have tl := ho.wf.lt
  have e12 : (a.reg 12).toNat = p := by rw [hT.r12, T.r12, on (by omega)]
  refine ⟨mks_ok lt ho hf hA hstk hB he T hT, by rw [e12]; exact ⟨p1, lt, hT.r14.trans T.r14⟩, fun i hi hO => by rw [e12]; exact wds_ok ho hf T hT hi hO, fun b hd h2 hO h0 => ?_⟩
  have r := ho.rt _ hd
  have s := T.root hf ho hd h2
  have v := he.rt _ hd
  rw [UInt64.ofNat_toNat] at s v
  rw [show read64 C.M0 b = 0 from h0] at v
  have z : read64 M1 b = 0 := v.non fun x k q => by
    have t := q.tag
    cases k <;> exact absurd t (by decide)
  rw [readZ_8, ← z, ← s]
  refine read64_agree fun i hi => ?_
  have e := an (a := b.toNat) (i := i) (by omega)
  rw [UInt64.ofNat_toNat] at e
  exact hT.mem _ (hO i hi) (by rw [e]; exact (r.2.2 i hi).2.2.2.2) (by omega)

/-- **The collector does what is asked of one**, if what it has copied leaves room.  The hosted collector ends the process when it does not (`Ret.lt`); the kernel's does not ask. -/
theorem moved_ok {a : Ans} (lt : p < C.lim) (ho : C.Ok) (hf : C.Fin) (hA : C.G.At C.M0) (hstk : C.G.Stk C.M0 C.sp 15) (hB : Bef C Y H Ch r M) (he : Ended C L S p M1) (T : Ret C p M1 N m) (hT : Tells C Y.O L M m a) :
    Moved Y H (C.ob H) Ch r M a C.tn := by
  have hs := hstk.heap
  have mko := (marks_ok ho hf hA hstk hB he T hT).1
  have F := he.fr ho hf.toFin0 hA hstk.F
  have ft := he.inv.facts ho.ok
  have p1 := F.p1; have p2 := F.p2
  have tl := ho.wf.lt; have ne := ho.ok.ne; have big := hB.big; have te := hf.te
  unfold Rcx.lim at lt
  have tn : C.tn = C.G.ts + (C.G.hi - C.G.lo) := rfl
  have rs : 4096 ≤ rsv (C.G.hi - C.G.lo) := by unfold rsv; omega
  have e12 : (a.reg 12).toNat = p := by rw [hT.r12, T.r12, on (by omega)]
  have ll := C.lm_le p; have l2 := C.lm_lt lt; unfold Rcx.lim at ll
  have e14 : (a.reg 14).toNat = C.lm p := by rw [hT.r14, T.r14, on (by omega)]
  have l8 : (a.reg 14).toNat % 8 = 0 := by
    rw [e14]; have := ho.ok.al; have := hf.al; have := ft.1
    have l0 : C.lim % 8 = 0 := by unfold Rcx.lim; unfold rsv at rs ⊢; omega
    unfold Rcx.lm; split <;> omega
  have e40 : readZ (a.oput M) 268435520 8 = UInt64.ofNat C.G.ts := (hT.kw T hf ho (hf.kw 0 (nW_4 (by decide))) (hB.lo _ (List.mem_append_right _ (.head _)))).trans ((T.mm.v 0 (nW_4 (by decide))).trans Vz_0)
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
  -- what a pointer becomes: one to a copy, which is marked
  have img : ∀ {w x k}, Live (C.ob H M) r M w → Isp C.G C.M0 w x k → if k then PtrC (C.ob H (a.oput M)) (a.mv w) else PtrO (C.ob H (a.oput M)) (a.mv w) := fun {w x k} hl q => by
    obtain ⟨w', s⟩ := he.live ho hB hl
    obtain ⟨o, h1, rfl, rfl, -⟩ := s.ptr q
    have g := ft.2.1 o h1
    have t : tg o.k < 16 := by cases o.k <;> decide
    have e : UInt64.ofNat (o.q + tg o.k) - UInt64.ofNat (tg o.k) = UInt64.ofNat o.q := by rw [UInt64.ofNat_add]; exact UInt64.add_sub_cancel _ _
    have tq : UInt64.ofNat (o.q + tg o.k) &&& 15 = UInt64.ofNat (tg o.k) := UInt64.toNat_inj.mp (by rw [low4, on (by omega), on (by omega)]; omega)
    have ob : C.ob H (a.oput M) o.k (UInt64.ofNat (o.q + tg o.k) - UInt64.ofNat (tg o.k)) := by
      rw [e]
      refine ⟨hB.h _ ?_, fun _ => ?_⟩ <;> rw [on (by omega)]
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact (mko.mo _ _).mp ⟨o, h1, rfl, rfl⟩
    rw [hT.mv, mvL_ptr he.inv h1 q]
    generalize o.k = k at *
    cases k
    · exact ⟨tq, ob⟩
    · exact ⟨tq, ob⟩
  refine { fix := ?_, ptc := ?_, pto := ?_, slot := ?_, inj := ?_, root := ?_, rest := ?_, free := ?_, al := by rw [e12]; exact ft.1, l8 := l8, room := by omega, top := by omega, lo := by omega, hi := by omega }
  · intro w h1 h2; rw [hT.mv]; exact mvL_non fun o _ => hB.not ho h1 h2 _ _
  · intro w hl h; exact img hl ((hB.ptr ho w).1 h)
  · intro w hl h; exact img hl ((hB.ptr ho w).2 h)
  · intro b b' h
    rw [hT.mv] at h
    obtain ⟨o, h1, i, hi, hl, rfl, rfl⟩ := he.slot ho hB h
    have g := ft.2.1 o h1
    refine ⟨fun j hj => ?_, ?_⟩
    · have e := an (a := o.q + 8 * i) (i := j) (by omega)
      rw [e, e12]
      exact ⟨hB.h _ (by rw [e]; exact .inr (.inl ⟨by omega, by omega⟩)), by omega⟩
    · have s := he.inv.src o h1
      rw [hB.rd ho s.1 (by rw [← s.2]; exact hi), hT.mv, ← (he.word h1 hi hl).mv he.inv, ← T.copy hf ho hs (a := o.q + 8 * i) (by omega) (by omega), readZ_8]
      refine rd_agree (by omega) fun b h2 h3 => ?_
      have hb : C.G.H b := .inr (.inl ⟨by omega, by omega⟩)
      have e := on (a := b) (by omega)
      have := hT.mem (UInt64.ofNat b) (hB.ho _ (hB.h _ (by rw [e]; exact hb))) (by rw [e]; exact hs b hb) (by rw [e]; exact Fr.stkH hf ho hb)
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
    rcases hB.rest y h1 h2 h3 h4 with ⟨q, e⟩ | ⟨hb, f, z⟩
    rotate_left
    · have k := Kw.at (hf.kw 6 (nW_i hb (by decide))).1 (hf.kw 6 (nW_i hb (by decide))).2 (show Bw (C.wd 6) y.toNat from f)
      have o := (ho.kp _ k).2.2.2.2
      have fr := kw_fr hf ho k
      rw [hT.mem _ h1 o fr, T.off hf ho o fr, z]
      exact zero_byte (a := 0x10000FC8) ((T.mm.v 6 (nW_i hb (by decide))).trans (Vz_6 hb)) (by decide) f.1 f.2
    have nh : ¬ C.G.H y.toNat := fun h => h3 (hB.h y h)
    have fr : y.toNat < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y.toNat := by
      by_cases c : C.bp.toNat ≤ y.toNat ∧ y.toNat < C.bp.toNat + 104
      · exact absurd (by omega) (q.d _ (hf.fr ((y.toNat - C.bp.toNat) / 8) (by omega)))
      · omega
    rw [hT.mem _ h1 q.st fr, T.off hf ho q.st fr, T.mm.fr _ (toNat_lt64 _) ?_, he.rest _ (toNat_lt64 _) nh q.bm q.w q.d, e]
    rintro (z | ⟨j, hj, z⟩)
    · exact (hf.qz ho z).elim q.bm nh
    · exact q.wd j hj z
  · intro y h1 h2; exact hB.h y (.inr (.inl ⟨by omega, by omega⟩))

open Classical in
/-- What the machine `m` is when the collector has returned, as an answer. -/
noncomputable def ansC (C : Rcx) (L : List Ob) (m : X) : Ans where
  ret := m.reg 0
  oth y := if Off C.sp 15 y ∧ (y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y) then some (m.mem y) else none
  reg := m.reg
  mv := mvL C.G C.M0 L
  top := C.bp.toNat + 104

theorem tells {O : UInt64 → Prop} : Tells C O L M m (ansC C L m) := ⟨rfl, rfl, rfl, fun y _ h1 h2 => by
  show Option.getD (if _ then _ else _) _ = _; rw [if_pos ⟨h1, h2⟩]; rfl⟩

/-- **From the first root to the return, a collection is what the coroutine theorems count on.** -/
theorem coll_moved (hn : bareM = false → o = .none) (fr : ∀ y, C.bp.toNat ≤ y → y < C.bp.toNat + 104 → Oth.Free y) {R : Nat → UInt64} {s0 : UInt64} (hC : C.All s0) (hf : C.Fin) (hc : C.Code) (hc' : C.CodeS) (hx : Cpx C.code C.base C.A C.G C.sp 15 C.M0 R) (h13 : R 13 = UInt64.ofNat C.G.ts)
    (h5 : R 5 = C.bp) (H0 : Pt (C.A - 8250) C.sp 15 C.z 0 C.M0 R [] m) (hstk : C.G.Stk C.M0 C.sp 15) (hB : Bef C Y H Ch r M) :
    Reaches C.code C.base (fun m' => (∃ L S p M1 N, Ended C L S p M1 ∧ Ret C p M1 N m' ∧ (p < C.lim → Moved Y H (C.ob H) Ch r M (ansC C L m') C.tn)) ∨ bareM = false ∧ C.Over ∧ Spent C.code C.base m') m :=
  (coll_ok hn fr hC hf hc hc' hx h13 h5 H0).mono fun _ h => h.imp_left fun ⟨L, S, p, M1, N, E, T⟩ => ⟨L, S, p, M1, N, E, T, fun lt => moved_ok lt hC.ok hf hC.at_ hstk hB E T tells⟩
end
end Mvmproof.Gcp
