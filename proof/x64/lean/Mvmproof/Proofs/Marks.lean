import Mvmproof.Proofs.CollCall
import Mvmproof.Proofs.Obs

/-!
# The marks a program makes, at the collector's call

`Obs.lean` has what the marks are, and that the program's own allocations make them.  Here: what the collector's proofs ask of them, and what the collector leaves.

* `called_ptr`: `Obs` and `Aims`, of the program's memory at the call, give what `Called.ptr` asks.
* `called_after`: when the collector has returned it is all so again (`After`), of the copies.  `After.mks`: so the marks are right.
-/
namespace Mvmproof.Gcp
open Mvmproof
open Mvmproof.Co (Rts PtrC PtrO boxed Live Slot Moved)
variable [Gca]

/-! ## When the collector is called -/

section
variable {ι : Type} {C : Rcx} {Y : _root_.Mvmproof.Lay ι} {i : ι} {H Ch : UInt64 → Prop} {m0 : X} {s0 : UInt64} {Ob : Nat → Bool → Prop}

/-- The bitmaps are as at the call when the first root is looked at. -/
theorem Ent.marks (E : Ent C m0) (hC : C.All s0) (hf : C.Fin) (hstk : C.G.Stk C.M0 C.sp 14) {y : Nat} (hy : C.G.In y) : C.M0 y = m0.mem y := by
  refine E.kept hf hC.ok (hstk.bm y hy) ?_ fun i h1 h2 b => (hC.ok.kp y (E.stayb hC hf h1 h2 b)).2.2.1 hy
  by_cases c : C.bp.toNat ≤ y ∧ y < C.bp.toNat + 104
  · have := ((hC.ok.rt _ (hf.fr ((y - C.bp.toNat) / 8) (by omega))).2.2 ((y - C.bp.toNat) % 8) (by omega)).2.1
    rw [show C.bp.toNat + 8 * ((y - C.bp.toNat) / 8) + (y - C.bp.toNat) % 8 = y by omega] at this
    exact absurd hy this
  · omega

/-- A word that aims at an object is a pointer to one, for the collector. -/
theorem aims_isp {G : Geo} {M0 M : Nat → UInt8} (hF : ∀ x k, Ob x k → G.F x) (bits : ∀ k z, G.pb ≤ z → z < G.pe → bitAt M0 (G.base k) G.pb z = bitAt M (G.base k) G.pb z) (hM : Obs G.toBm Ob M) {w : UInt64} (hw : Aims H Ob w) :
    (PtrC H w → Isp G M0 w (w - 1).toNat true) ∧ (PtrO H w → Isp G M0 w (w - 9).toNat false) := by
  have go : ∀ k, w &&& 15 = UInt64.ofNat (tg k) → Ob (w - UInt64.ofNat (tg k)).toNat k → Isp G M0 w (w - UInt64.ofNat (tg k)).toNat k := fun k t h => by
    obtain ⟨a, b, c⟩ := hM.al _ _ h
    have tl : tg k < 16 := by cases k <;> decide
    have t' := congrArg UInt64.toNat t
    rw [low4, on (by omega)] at t'
    have e : (w - UInt64.ofNat (tg k)).toNat = w.toNat - tg k := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, on (by omega)]; omega), on (by omega)]
    refine ⟨t, ?_, toNat_lt64 _, hF _ _ h, (bits false _ b c).trans ((hM.start _ a b c).mpr ⟨k, h⟩), ?_⟩
    · apply UInt64.toNat_inj.mp; rw [hi60, on (toNat_lt64 _), e]; omega
    · refine (bits true _ b c).trans ?_
      cases k
      · exact Bool.eq_false_iff.mpr fun q => hM.one _ ((hM.cons _ a b c).mp q) h
      · exact (hM.cons _ a b c).mpr h
  exact ⟨fun q => go true q.1 (hw.1 q), fun q => go false q.1 (hw.2 q)⟩

/-- **The program's own allocations give what `Called.ptr` asks**: the bitmaps are bytes the program follows, its memory at the call has the marks of the objects `Ob`, and what it can reach aims at those. -/
theorem called_ptr (E : Ent C m0) (hC : C.All s0) (hf : C.Fin) (hstk : C.G.Stk C.M0 C.sp 14) (hO : ∀ y : UInt64, C.G.In y.toNat → Y.O y) (hF : ∀ x k, Ob x k → C.G.F x)
    {r : Roots} {M : Nat → UInt8} {b : Bases} (hE : EvOk Y.O (Y.stk i) (.gc r M b) (.gc m0)) (hM : Obs C.G.toBm Ob M) {w : UInt64} (hw : Aims H Ob w) :
    (PtrC H w → Isp C.G C.M0 w (w - 1).toNat true) ∧ (PtrO H w → Isp C.G C.M0 w (w - 9).toNat false) := by
  have bits : ∀ k z, C.G.pb ≤ z → z < C.G.pe → bitAt C.M0 (C.G.base k) C.G.pb z = bitAt M (C.G.base k) C.G.pb z := fun k z h1 h2 => by
    have q := in_at hC.ok.ok.bm k h1 h2
    unfold bitAt
    have := hE.2.1 (UInt64.ofNat (C.G.base k + gr C.G.pb z / 8)) (hO _ (by rw [on (hC.ok.ok.bm.in64 q)]; exact q))
    rw [on (hC.ok.ok.bm.in64 q)] at this
    rw [E.marks hC hf hstk q, this]
  exact aims_isp hF bits hM hw

/-! ## When it has returned -/

/-- The objects then: the copies. -/
def Now (L : List Gcp.Ob) (x : Nat) (k : Bool) : Prop := ∃ o ∈ L, o.q = x ∧ o.k = k

/-- After the collection `a` the marks are those of the objects `Ob'`, all of them in the space that was filled, below the allocation pointer; each word that could be reached has become one that aims at them,
and so has each in them. -/
structure After (G : Geo) (H : UInt64 → Prop) (r : Roots) (M : Nat → UInt8) (a : Ans) (Ob' : Nat → Bool → Prop) : Prop where
  obs : Obs G.toBm Ob' (a.oput M)
  room : ∀ x k, Ob' x k → G.ts ≤ x ∧ x < (a.reg 12).toNat
  aims : ∀ w, Live H r M w → Aims H Ob' (a.mv w)
  full : Full H Ob' (a.oput M)

/-- So the marks are right then, and there are none where new objects go: what the coroutines' proof asks of a collection (`Sys.Ok.col`). -/
theorem After.mks {G : Geo} {r : Roots} {M : Nat → UInt8} {a : Ans} {Ob' : Nat → Bool → Prop} (h : After G H r M a Ob') (h1 : Nat) : Mks G.toBm (a.oput M) (a.reg 12).toNat h1 :=
  .of h.obs fun x k q => .inl (h.room x k q).2

variable {L : List Gcp.Ob} {S : Nat → Prop} {p : Nat} {M1 N M : Nat → UInt8} {m : X} {r : Roots} {a : Ans} {w w' : UInt64}

/-- An object that is marked is one of `Ob`. -/
theorem Obs.sta {G : Geo} {M0 : Nat → UInt8} (h : Obs G.toBm Ob M) (cv : ∀ y, G.F y → G.pb ≤ y ∧ y < G.pe) (hb : ∀ k z, G.pb ≤ z → z < G.pe → bitAt M0 (G.base k) G.pb z = bitAt M (G.base k) G.pb z)
    {x : Nat} {k : Bool} (s : Sta G M0 x k) : Ob x k := by
  obtain ⟨c1, c2⟩ := cv x s.src
  obtain ⟨j, hj⟩ := (h.start x s.al c1 c2).mp ((hb false x c1 c2).symm.trans s.start)
  have q := (hb true x c1 c2).symm.trans s.kind
  cases k
  · cases j
    · exact hj
    · have := (h.cons x s.al c1 c2).mpr hj; rw [q] at this; cases this
  · exact (h.cons x s.al c1 c2).mp q

/-- What the collection makes of a word aims at a copy. -/
theorem Sc.aims {G : Geo} {M0 : Nat → UInt8} (hq : ∀ o ∈ L, o.q % 16 = 0 ∧ o.q + 16 < 2 ^ 64) (hp : (PtrC H w → Isp G M0 w (w - 1).toNat true) ∧ (PtrO H w → Isp G M0 w (w - 9).toNat false))
    (s : Sc G M0 L w w') : Aims H (Now L) w' := by
  rcases s with ⟨n, rfl⟩ | ⟨o, h1, -, rfl⟩
  · exact ⟨fun q => absurd (hp.1 q) (n _ _), fun q => absurd (hp.2 q) (n _ _)⟩
  · obtain ⟨q1, q2⟩ := hq o h1
    have t : tg o.k < 16 := by cases o.k <;> decide
    have tl : ∀ {t' : UInt64}, UInt64.ofNat (o.q + tg o.k) &&& 15 = t' → tg o.k = t'.toNat := fun e => by
      have := congrArg UInt64.toNat e
      rw [low4, on (by omega)] at this; omega
    refine ⟨fun q => ⟨o, h1, ?_, ?_⟩, fun q => ⟨o, h1, ?_, ?_⟩⟩
    · have e := tl q.1
      rw [e, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, on (by simp; omega)]; exact Nat.le_add_left _ _), on (by simp; omega)]; omega
    · have e := tl q.1; revert e; cases o.k <;> decide
    · have e := tl q.1
      rw [e, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, on (by simp; omega)]; exact Nat.le_add_left _ _), on (by simp; omega)]; omega
    · have e := tl q.1; revert e; cases o.k <;> decide

/-- No byte of the bitmaps is in the frame. -/
theorem in_fr (hf : C.Fin) (ho : C.Ok) {y : Nat} (hy : C.G.In y) : y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y := by
  by_cases c : C.bp.toNat ≤ y ∧ y < C.bp.toNat + 104
  · have := ((ho.rt _ (hf.fr ((y - C.bp.toNat) / 8) (by omega))).2.2 ((y - C.bp.toNat) % 8) (by omega)).2.1
    rw [show C.bp.toNat + 8 * ((y - C.bp.toNat) / 8) + (y - C.bp.toNat) % 8 = y by omega] at this
    exact absurd hy this
  · omega

/-- **The marks at the return**: none in the space that was left and in the lock arena; elsewhere what there was, and the copies'. -/
theorem Ended.marks (he : Ended C L S p M1) (T : Ret C p M1 N m) (hf : C.Fin) (ho : C.Ok) (hb : ∀ y, C.G.In y → Off C.sp 14 y) (k : Bool) {z : Nat} (h1 : C.G.pb ≤ z) (h2 : z < C.G.pe) :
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

/-- A word of a copy. -/
theorem Bef.new_rd (hB : Bef C Y H Ch r M) (ho : C.Ok) (hf : C.Fin) (hs : ∀ y, C.G.H y → Off C.sp 14 y) (T : Ret C p M1 N m) (hT : Tells C Y.O L M m a) {b : Nat} (h1 : C.G.ts ≤ b) (h2 : b + 8 ≤ C.G.te) :
    readZ (a.oput M) (UInt64.ofNat b) 8 = read64 M1 (UInt64.ofNat b) := by
  have tl := ho.wf.lt
  rw [← T.copy hf ho hs h1 h2, readZ_8]
  refine rd_agree (by omega) fun b' h2 h3 => ?_
  have hb : C.G.H b' := .inr (.inl ⟨by omega, by omega⟩)
  have e := on (a := b') (by omega)
  have := hT.mem (UInt64.ofNat b') (hB.ho _ ((hB.h _).2 (by rw [e]; exact hb))) (by rw [e]; exact hs b' hb) (by rw [e]; exact Fr.stkH hf ho hb)
  rwa [e] at this

/-- **After a collection it is all so of the copies.** -/
theorem after_ok (ho : C.Ok) (hf : C.Fin) (hA : C.G.At C.M0) (hstk : C.G.Stk C.M0 C.sp 14) (hO : ∀ y : UInt64, C.G.In y.toNat → Y.O y) (hc : ∀ b ∈ cfgWords, ∀ k : Nat, k < 8 → Y.O (b + k.toUInt64))
    (hF : ∀ x k, Ob x k → C.G.F x) (hb : ∀ y, C.G.In y → C.M0 y = M y) (hB : Bef C Y H Ch r M) (hM : Obs C.G.toBm Ob M) (hQ : Full H Ob M) (hl : ∀ w, Live H r M w → Aims H Ob w)
    (he : Ended C L S p M1) (T : Ret C p M1 N m) (hT : Tells C Y.O L M m a) : After C.G H r M a (Now L) := by
  have F := he.fr ho hf hA
  have ft := he.inv.facts ho.ok
  have p2 := F.p2; have tl := ho.wf.lt; have pb := ho.ok.sep.pb
  have cv : ∀ y, C.G.F y → C.G.pb ≤ y ∧ y < C.G.pe := fun y h => ho.ok.cov y h.h
  have hq : ∀ o ∈ L, o.q % 16 = 0 ∧ o.q + 16 < 2 ^ 64 := fun o h => by have := ft.2.1 o h; omega
  have bits : ∀ k z, C.G.pb ≤ z → z < C.G.pe → bitAt C.M0 (C.G.base k) C.G.pb z = bitAt M (C.G.base k) C.G.pb z := fun k z h1 h2 => by unfold bitAt; rw [hb _ (in_at ho.ok.bm k h1 h2)]
  have isp : ∀ w, Aims H Ob w → (PtrC H w → Isp C.G C.M0 w (w - 1).toNat true) ∧ (PtrO H w → Isp C.G C.M0 w (w - 9).toNat false) := fun w h => aims_isp hF bits hM h
  have sta : ∀ {x k}, Sta C.G C.M0 x k → Ob x k := fun s => hM.sta cv bits s
  have mb : ∀ k z, C.G.pb ≤ z → z < C.G.pe → bitAt (a.oput M) (C.G.base k) C.G.pb z = bitAt m.mem (C.G.base k) C.G.pb z := fun k z h1 h2 => by
    have hy := in_at ho.ok.bm k h1 h2
    have e := on (ho.ok.bm.in64 hy)
    have := hT.mem (UInt64.ofNat (C.G.base k + gr C.G.pb z / 8)) (hO _ (by rw [e]; exact hy)) (by rw [e]; exact hstk.bm _ hy) (by rw [e]; exact in_fr hf ho hy)
    unfold bitAt; rw [e] at this; rw [this]
  have dt : ∀ {z}, C.G.ts ≤ z → z < C.G.te → ¬ C.G.F z := fun {z} h1 h2 q => by have := ho.ok.ft; have := ho.ok.tl; unfold Geo.F at q; omega
  have inF : ∀ o ∈ L, C.G.ts ≤ o.q ∧ o.q < C.G.te := fun o h => by have := ft.2.1 o h; omega
  have any : ∀ k z, z % 16 = 0 → C.G.pb ≤ z → z < C.G.pe → (bitAt (a.oput M) (C.G.base k) C.G.pb z = true ↔ ∃ o ∈ L, o.q = z ∧ (k = true → o.k = true)) := fun k z h0 h1 h2 => by
    rw [mb k z h1 h2]
    obtain ⟨m1, m2⟩ := he.marks T hf ho hstk.bm k h1 h2
    by_cases f : C.G.F z
    · rw [m1 f]
      exact ⟨nofun, fun ⟨o, o1, o2, _⟩ => absurd (o2 ▸ f) (dt (inF o o1).1 (inF o o1).2)⟩
    · have no : bitAt C.M0 (C.G.base k) C.G.pb z = false := Bool.eq_false_iff.mpr fun q => by
        rw [bits k z h1 h2] at q
        cases k
        · obtain ⟨j, hj⟩ := (hM.start z h0 h1 h2).mp q; exact f (hF _ _ hj)
        · exact f (hF _ _ ((hM.cons z h0 h1 h2).mp q))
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
    rw [← readZ_8, hT.kw T hf ho k (hc b h'.2)]
    refine read64_agree fun i hi => (T.mm.fr _ (toNat_lt64 _) ?_).trans (F.k _ (k.1 i hi))
    rintro (q | ⟨j, hj, q⟩)
    · exact hf.nz ho (k.1 i hi) q
    · have ap := hf.ap j hj b (List.mem_cons_of_mem _ h'.1)
      have := Bw.of k.2 hi
      unfold Ap at ap; unfold Bw at this q; omega
  have uni : ∀ o ∈ L, ∀ o' ∈ L, o.q = o'.q → o = o' := fun o h o' h' e => by
    have g := ft.2.1 o h; have g' := ft.2.1 o' h'
    exact he.inv.lay.one h h' (c := o.q) (by omega) (by omega) (by omega) (by omega)
  have wd : ∀ o ∈ L, ∀ i, 8 * i < o.n → readZ (a.oput M) (UInt64.ofNat (o.q + 8 * i)) 8 = read64 M1 (UInt64.ofNat (o.q + 8 * i)) ∧ readZ M (UInt64.ofNat (o.x + 8 * i)) 8 = read64 C.M0 (UInt64.ofNat (o.x + 8 * i)) := fun o h i hi => by
    have g := ft.2.1 o h; have s := he.inv.src o h
    exact ⟨hB.new_rd ho hf hstk.heap T hT (by omega) (by omega), hB.rd ho s.1 (by rw [← s.2]; exact hi)⟩
  refine ⟨⟨?_, ?_, ?_, fun z h0 h1 h2 => ?_, fun z h0 h1 h2 => ?_⟩, ?_, ?_, ?_, ?_⟩
  · have b := hA.bm
    exact ⟨(cfg _ (by simp)).trans b.pb, (cfg _ (by simp)).trans b.b, by rw [cfg _ (by simp), cfg _ (by simp)]; exact b.c⟩
  · rintro _ _ ⟨o, h, rfl, rfl⟩
    exact ⟨(hq o h).1, ho.ok.cov o.q (.inr (.inl (inF o h)))⟩
  · rintro _ ⟨o, h, rfl, k1⟩ ⟨o', h', e, k2⟩
    rw [uni o' h' o h e, k1] at k2; cases k2
  · rw [show C.G.base false = C.G.toBm.base false from rfl, any false z h0 h1 h2]
    exact ⟨fun ⟨o, h, e, _⟩ => ⟨_, o, h, e, rfl⟩, fun ⟨_, o, h, e, _⟩ => ⟨o, h, e, nofun⟩⟩
  · rw [show C.G.base true = C.G.toBm.base true from rfl, any true z h0 h1 h2]
    exact ⟨fun ⟨o, h, e, k⟩ => ⟨o, h, e, k rfl⟩, fun ⟨o, h, e, k⟩ => ⟨o, h, e, fun _ => k⟩⟩
  · rintro _ _ ⟨o, h, rfl, rfl⟩
    have g := ft.2.1 o h
    rw [hT.r12, T.r12, on (by omega)]; omega
  · intro w h
    obtain ⟨w', s⟩ := he.live ho hB h
    rw [hT.mv, ← s.mv he.inv]
    exact s.aims hq (isp w (hl w h))
  · rintro x ⟨o, h, e, k⟩
    have s := he.inv.src o h
    have g := ft.2.1 o h
    have n : o.n = 16 := by rw [s.2, k]; rfl
    have hx : x = UInt64.ofNat (o.q + 8 * 0) := by rw [Nat.mul_zero, Nat.add_zero, e, UInt64.ofNat_toNat]
    have hx' : x + 8 = UInt64.ofNat (o.q + 8 * 1) := by rw [UInt64.ofNat_add, e, UInt64.ofNat_toNat]; rfl
    have nl : ¬ Lf C.M0 o := fun l => by have := l.1; rw [k] at this; cases this
    have ob := sta s.1; rw [k] at ob
    have old := hQ.cons (UInt64.ofNat o.x) (by rw [on (by have := cv _ s.1.src; have := ho.ok.bm.pe; omega)]; exact ob)
    have o0 := (wd o h 0 (by omega)).2; have o1 := (wd o h 1 (by omega)).2
    rw [Nat.mul_zero, Nat.add_zero] at o0
    rw [Nat.mul_one, UInt64.ofNat_add] at o1
    rw [hx', hx, (wd o h 0 (by omega)).1, (wd o h 1 (by omega)).1]
    refine ⟨(he.word h (i := 0) (by omega) nl).aims hq (isp _ ?_), (he.word h (i := 1) (by omega) nl).aims hq (isp _ ?_)⟩
    · rw [Nat.mul_zero, Nat.add_zero, ← o0]; exact old.1
    · rw [Nat.mul_one, UInt64.ofNat_add, ← o1]; exact old.2
  · rintro x ⟨o, h, e, k⟩ bx i hi
    have s := he.inv.src o h
    have g := ft.2.1 o h
    have hx : x = UInt64.ofNat (o.q + 8 * 0) := by rw [Nat.mul_zero, Nat.add_zero, e, UInt64.ofNat_toNat]
    have w0 := wd o h 0 (by omega)
    rw [hx, w0.1] at bx hi
    -- the header is the one there was
    have hd : read64 M1 (UInt64.ofNat (o.q + 8 * 0)) = read64 C.M0 (UInt64.ofNat (o.x + 8 * 0)) := by
      have q := he.inv.wd o h 0 (by omega)
      by_cases c : S (o.q + 8 * 0)
      · rcases q.1 c with ⟨-, q⟩ | ⟨o', h', -, q⟩
        · exact q
        · have := Co.boxed_low bx
          refine absurd ?_ this
          have g' := hq o' h'
          have t : tg o'.k % 8 = 1 ∧ tg o'.k < 16 := by cases o'.k <;> decide
          rw [q]; apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_and, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, on (by omega)]
          show _ = 1; omega
      · exact q.2 c
    rw [hd] at bx hi
    rw [Nat.mul_zero, Nat.add_zero] at bx hi
    rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero] at w0
    have nl : ¬ Lf C.M0 o := fun l => (lf_boxed bx).1 l.2
    have sz : 16 + 8 * ((read64 C.M0 (UInt64.ofNat o.x)).toNat / 256) ≤ o.n := by rw [s.2, k]; exact osz_boxed bx
    have wi := wd o h (i + 2) (by omega)
    have ob := sta s.1; rw [k] at ob
    have old := hQ.obj (UInt64.ofNat o.x) (by rw [on (by have := cv _ s.1.src; have := ho.ok.bm.pe; omega)]; exact ob) (by rw [w0.2]; exact bx) i (by rw [w0.2]; exact hi)
    have ad : ∀ y : Nat, UInt64.ofNat y + 16 + UInt64.ofNat (8 * i) = UInt64.ofNat (y + 8 * (i + 2)) := fun y => by
      rw [show y + 8 * (i + 2) = y + 16 + 8 * i by omega, UInt64.ofNat_add, UInt64.ofNat_add]; rfl
    rw [show x = UInt64.ofNat o.q by rw [e, UInt64.ofNat_toNat], ad, wi.1]
    refine (he.word h (i := i + 2) (by omega) nl).aims hq (isp _ ?_)
    rw [← wi.2, ← ad]; exact old

/-- **The same, from the call**: if the program's memory at the call has the marks of `Ob`, the objects are `Full` and what it can reach aims at them, then the collection `a` leaves it so, of other objects, the copies. -/
theorem called_after (E : Ent C m0) (hC : C.All s0) (hf : C.Fin) (hstk : C.G.Stk C.M0 C.sp 14) (hK : Called C Y i H Ch m0) (hO : ∀ y : UInt64, C.G.In y.toNat → Y.O y) (hc : ∀ b ∈ cfgWords, ∀ k : Nat, k < 8 → Y.O (b + k.toUInt64))
    (hF : ∀ x k, Ob x k → C.G.F x) {b : Bases} (hE : EvOk Y.O (Y.stk i) (.gc r M b) (.gc m0)) (hM : Obs C.G.toBm Ob M) (hQ : Full H Ob M) (hl : ∀ w, Live H r M w → Aims H Ob w) (hR : Ran C Y.O M a) :
    ∃ Ob', After C.G H r M a Ob' := by
  obtain ⟨L, S, p, M1, N, m, he, T, hT⟩ := hR
  refine ⟨_, after_ok hC.ok hf hC.at_ hstk hO hc hF (fun y hy => ?_) ((hK.call E hC hf hstk.heap).bef hf hC.ok hE) hM hQ hl he T hT⟩
  have e := on (hC.ok.ok.bm.in64 hy)
  have := hE.2.1 (UInt64.ofNat y) (hO _ (by rw [e]; exact hy))
  rw [e] at this
  rw [E.marks hC hf hstk hy, this]
end
end Mvmproof.Gcp
