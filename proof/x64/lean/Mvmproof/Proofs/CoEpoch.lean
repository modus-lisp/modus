import Mvmproof.Proofs.CoMove

/-!
# The epoch after a collection

What everyone counts on holds again after a collection that is as asked (`Moved`): `Sys.Ok.gcOk`, `Sys.All.gc`.  The globals cache, the two cells and the vector of `*co-fns*` are where the
collector put them, and new objects go where it says.
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co.Bind

/-! ## What is reached -/
section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {fs : UInt64} {M : Nat → UInt8} {r : Roots} {ρ : UInt64 → UInt64} {o H : Obj}

/-- The word `i` of an object. -/
theorem Vc.slot {v L d : UInt64} {i : Nat} (h : Vc E W o fs M v L) (hP : ∀ k y, o k y → H k y) (l : Live H r M v) (hi : i < L.toNat / 256) (eo : 7 + UInt64.ofNat (8 * i) = d) :
    Slot H r M ρ (v + d) (ρ v + d) ∧ Live H r M (readZ M (v + d) 8) := by
  have p : PtrO H v := ⟨h.tag, hP _ _ h.hp⟩
  have e := h.hdr.eq
  have b : boxed (readZ M (v - 9) 8) := by rw [e]; exact h.bx
  have hi' : i < (readZ M (v - 9) 8).toNat / 256 := by rw [e]; exact hi
  have a : ∀ w : UInt64, w + 7 + UInt64.ofNat (8 * i) = w + d := fun w => by rw [UInt64.add_assoc, eo]
  have s := Slot.el (ρ := ρ) l p b hi'
  have q := Live.el l p b hi'
  rw [a, a] at s; rw [a] at q
  exact ⟨s, q⟩

/-- The globals cache. -/
theorem GI.cvL (g : GI E gc W G p fs M) (hP : ∀ k y, p.ob k y → H k y) : Live H r M p.cv ∧ ∃ L, Vc E W p.ob fs M p.cv L ∧ 436 < L.toNat / 256 := by
  obtain ⟨L, h1, h2, -, h4, h5⟩ := g.len
  have hL : 436 < L.toNat / 256 := by
    have a1 : (shrW L 8).toNat = L.toNat / 256 := nt_shr (by decide)
    have := toNat_lt64 L
    rw [nt_shl1 (by rw [a1]; omega), a1] at h2; omega
  have l0 : Live H r M (readZ M 268439456 8) := .root (by simp [Rts])
  rw [g.cv.eq] at l0
  exact ⟨l0, L, ⟨isObj_tag g.obj.1, h1, .inl h4, h5⟩, hL⟩
/-- `*co-value*`'s cell. -/
theorem GI.c2L (g : GI E gc W G p fs M) (hP : ∀ k y, p.ob k y → H k y) : Live H r M p.c2 ∧ PtrC H p.c2 := by
  obtain ⟨l0, L, vc, hL⟩ := g.cvL (r := r) hP
  have := (vc.slot (ρ := _root_.id) hP l0 (i := 436) (d := 3495) (by omega) rfl).2
  rw [g.s2.at_.eq] at this
  exact ⟨this, g.s2.tag, hP _ _ g.s2.hp⟩

section
variable {ι : Type} {Y : Lay ι} {H Ch : UInt64 → Prop} {mk : (Nat → UInt8) → Obj} {a : Ans} {h1 : Nat}
theorem tag16 {w t : UInt64} (h : w &&& 15 = t) : w.toNat % 16 = t.toNat := by
  have e := congrArg UInt64.toNat h
  rwa [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at e
/-- Words of objects are aligned. -/
theorem Moved.al8 (m : Moved Y H mk Ch r M a h1) {p p' : UInt64} (s : Slot (mk M) r M a.mv p p') : p'.toNat % 8 = 0 := by
  have t1 : ((1 : UInt64)).toNat = 1 := rfl
  have t9 : ((9 : UInt64)).toNat = 9 := rfl
  have t7 : ((7 : UInt64)).toNat = 7 := rfl
  cases s with
  | @car w l q => have := tag16 ((m.tag l).trans q.1); have := toNat_lt64 (a.mv w); rw [UInt64.toNat_sub]; omega
  | @cdr w l q => have := tag16 ((m.tag l).trans q.1); have := toNat_lt64 (a.mv w); rw [UInt64.toNat_add]; omega
  | @hd w l q => have := tag16 ((m.tag l).trans q.1); have := toNat_lt64 (a.mv w); rw [UInt64.toNat_sub]; omega
  | @el w i l q => have := tag16 ((m.tag l).trans q.1); have := toNat_lt64 (a.mv w); rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat']; omega
end
/-- Aligned words that share a byte are one. -/
theorem al_eq {x y : UInt64} {i i' : Nat} (hx : x.toNat % 8 = 0) (hy : y.toNat % 8 = 0) (hi : i < 8) (hi' : i' < 8) (e : x + i.toUInt64 = y + i'.toUInt64) : x = y := by
  have e := congrArg UInt64.toNat e
  have := toNat_lt64 x; have := toNat_lt64 y
  rw [nt_add (by rw [toU hi]; omega), nt_add (by rw [toU hi']; omega), toU hi, toU hi'] at e
  exact u64_eq (by omega)
end

variable {ι : Type} [DecidableEq ι] {S : Sys ι} {M M' : Nat → UInt8} {va vl : UInt64} {r : Roots} {a : Ans} {h1 : Nat} {dm : Gcp.Dm}

/-- The bytes anyone may write, when the free part of the heap starts at `n`. -/
def Sys.Vn (S : Sys ι) (n : Nat) (y : UInt64) : Prop := S.V0 y ∨ S.Vo y ∨ (n ≤ y.toNat ∧ y.toNat < S.h1)
/-- And what `j` cannot count on then (`W` is this when nothing has been allocated in the epoch). -/
def Sys.Wn (S : Sys ι) (n : Nat) (j : ι) (y : UInt64) : Prop := (S.Vn n y ∨ ∃ k, CcW (S.Y.fs k) y) ∧ ¬ CcW (S.Y.fs j) y
/-- The bytes that are not everyone's to count on. -/
def Sys.Un (S : Sys ι) (n : Nat) (y : UInt64) : Prop := ¬ S.Y.O y ∨ (∃ k, CcW (S.Y.fs k) y) ∨ S.Vn n y
theorem Sys.not_un {n : Nat} {y : UInt64} (h : ¬ S.Un n y) : S.Y.O y ∧ (∀ k, ¬ CcW (S.Y.fs k) y) ∧ ¬ S.Vn n y :=
  ⟨Classical.not_not.mp fun q => h (.inl q), fun k q => h (.inr (.inl ⟨k, q⟩)), fun q => h (.inr (.inr q))⟩
theorem Sys.un_not {n : Nat} {y : UInt64} (h : S.Y.O y ∧ (∀ k, ¬ CcW (S.Y.fs k) y) ∧ ¬ S.Vn n y) : ¬ S.Un n y := by
  rintro (q | ⟨k, q⟩ | q)
  · exact q h.1
  · exact h.2.1 k q
  · exact h.2.2 q

/-- Some answers, for what is said whatever they are. -/
def anA : Nat → Ans := fun _ => ⟨0, fun _ => none, fun _ => none, fun _ => 0, 0, 0, _root_.id, 0⟩

/-- The vector of `*co-fns*`. -/
theorem Sys.All.vfL (hS : S.Ok) (R : S.All M va vl) (j : ι) : Live (S.Mk M) r M S.e.vf ∧ ∃ L, (∀ i κ, Vc (S.Y.env i κ) (S.W i) S.e.ob (S.Y.fs i) M S.e.vf L) ∧ L &&& 255 = 50 ∧ ∀ k, (S.id k).toNat < L.toNat / 256 * 2 := by
  obtain ⟨cl, L, h, h5, hl⟩ := R.2.fns
  obtain ⟨c, d, -⟩ := h j anA
  obtain ⟨l0, L', vc, hL⟩ := (R.1 j j anA).gi.cvL (r := r) (R.2.ob hS)
  have l1 := (vc.slot (ρ := _root_.id) (R.2.ob hS) l0 (i := 435) (d := 3487) (by omega) rfl).2
  rw [c.at_.eq] at l1
  have l2 := Live.cdr l1 ⟨c.tag, R.2.ob hS _ _ c.hp⟩
  rw [d.eq] at l2
  exact ⟨l2, L, fun i κ => (h i κ).2.2, h5, hl⟩
/-- Its elements. -/
theorem Sys.All.elS (hS : S.Ok) (R : S.All M va vl) (ρ : UInt64 → UInt64) (k : ι) : Slot (S.Mk M) r M ρ (S.el k) (ρ S.e.vf + shlW (S.id k) 2 + 7) := by
  obtain ⟨l, L, vc, -, hl⟩ := R.vfL hS (r := r) k
  obtain ⟨e1, e2⟩ := hS.id k
  obtain ⟨f1, f2⟩ := fix_el e1 (n := L.toNat / 256) (by have := hl k; omega) (by omega)
  have := ((vc k anA).slot (ρ := ρ) (R.2.ob hS) l f1 f2).1
  rwa [← UInt64.add_assoc, ← UInt64.add_assoc] at this
theorem Sys.All.c2S (hS : S.Ok) (R : S.All M va vl) (j : ι) (ρ : UInt64 → UInt64) : Slot (S.Mk M) r M ρ (S.c2 + 7) (ρ S.c2 + 7) := by
  obtain ⟨l, p⟩ := (R.1 j j anA).gi.c2L (r := r) (R.2.ob hS)
  exact .cdr l p

/-- The words switches write, after a collection: each the place of one before. -/
theorem Sys.All.voS (hS : S.Ok) (R : S.All M va vl) (j : ι) {y : UInt64} (h : (S.at (S.egc M a h1 dm)).Vo y) :
    ∃ p p' i, i < 8 ∧ y = p' + i.toUInt64 ∧ Slot (S.Mk M) r M a.mv p p' ∧ ∀ i' : Nat, i' < 8 → S.Vo (p + i'.toUInt64) := by
  obtain ⟨i, hi, h | ⟨k, h⟩⟩ := h
  · exact ⟨_, _, i, hi, h, R.c2S hS j a.mv, fun i' h' => Sys.Vo.c2 h'⟩
  · exact ⟨_, _, i, hi, h, R.elS hS a.mv k, fun i' h' => Sys.Vo.el h'⟩

section
variable (hS : S.Ok) (R : S.All M va vl) (j : ι) (m : Moved S.Y S.Hb S.Mk S.Ch r M a h1)
include hS R j m

/-- **The conditions on the system hold in the new epoch.** -/
theorem Sys.Ok.gcOk : (S.at (S.egc M a h1 dm)).Ok := by
  refine hS.at (fun h => m.free _ h.1 h.2) (fun h => ?_) (fun k i hi i' hi' e => ?_) fun h => (h : S.Mk (a.oput M) _ _).1
  · obtain ⟨p, p', i, hi, rfl, s, -⟩ := R.voS (r := r) hS j h
    exact (m.slot _ _ s).1 i hi
  · have s1 := R.c2S hS (r := r) j a.mv
    have s2 := R.elS (r := r) hS a.mv k
    have := m.inj _ _ _ s1 (al_eq (m.al8 s1) (m.al8 s2) hi hi' e ▸ s2)
    exact hS.ne k 0 (by decide) 0 (by decide) (by rw [this])

/-- **What is known in the old epoch and in the new**, `X` words known besides.  `W0`: the bytes nothing is known of; `W1`: those after the collection, which are the program's no more than before, in the free part of the
heap, or `V0`'s that were in `W0`, or in the place of a word that had such a byte. -/
theorem Sys.Ok.gcCorG {W0 W1 : UInt64 → Prop} (h0 : ∀ y, ¬ S.Y.O y ∨ (∃ k, CcW (S.Y.fs k) y) → W0 y)
    (hw : ∀ y, W1 y → (¬ S.Y.O y ∨ ∃ k, CcW (S.Y.fs k) y) ∨ ((a.reg 12).toNat ≤ y.toNat ∧ y.toNat < h1) ∨ (S.V0 y ∧ W0 y) ∨ ∃ p p' i, i < 8 ∧ y = p' + i.toUInt64 ∧ Slot (S.Mk M) r M a.mv p p' ∧ ∃ i' : Nat, i' < 8 ∧ W0 (p + i'.toUInt64))
    {X : List UInt64} (hX : ∀ w ∈ X, Live (S.Mk M) r M w) : Cor S.Hb S.e.ob (S.egc M a h1 dm).ob X S.Ch W0 W1 M (a.oput M) a.mv := by
  have hT := hS.gcOk (dm := dm) R j m
  refine m.cor (R.2.ob hS) (fun M h => (hS.hb h.1).2.2.2.2.1 rfl) hX (fun p p' s o hh i hi q => ?_) (fun b hb i hi q => ?_) (fun y h => ⟨Classical.not_not.mp fun q => h (h0 y (.inl q)), fun k q => h (h0 y (.inr ⟨k, q⟩))⟩) fun y h h' _ q => ?_
  · obtain ⟨h, nf⟩ := hh i hi
    obtain ⟨b1, b2, b3, -⟩ := hS.hb h
    rcases hw _ q with (q | ⟨k, q⟩) | q | q | ⟨q, q', i', hi', e, s', i2, hi2, w2⟩
    · exact q b1
    · exact b2 k q
    · exact nf q
    · exact b3 q.1
    · have := m.inj _ _ _ s (al_eq (m.al8 s) (m.al8 s') hi hi' e ▸ s')
      exact o i2 hi2 (this ▸ w2)
  · obtain ⟨b1, b2, b3, b4⟩ := hS.rt b (List.mem_append_left _ hb) i hi
    rcases hw _ q with (q | ⟨k, q⟩) | q | q | ⟨q, q', i', hi', e, s', -⟩
    · exact q b1
    · exact b2 k q
    · exact b4 (m.free _ q.1 q.2)
    · exact b3 q.1
    · exact b4 (e ▸ ((m.slot _ _ s').1 i' hi').1)
  · rcases hw _ q with q | q | q | ⟨q, q', i', hi', e, s', -⟩
    · exact h (h0 y q)
    · exact h' (m.free _ q.1 q.2)
    · exact h q.2
    · exact h' (e ▸ ((m.slot _ _ s').1 i' hi').1)
theorem Sys.Ok.gcCor (n : Nat) {X : List UInt64} (hX : ∀ w ∈ X, Live (S.Mk M) r M w) : Cor S.Hb S.e.ob (S.egc M a h1 dm).ob X S.Ch (S.Un n) ((S.at (S.egc M a h1 dm)).Un (a.reg 12).toNat) M (a.oput M) a.mv := by
  refine hS.gcCorG R j m (fun y h => h.elim .inl fun h => .inr (.inl h)) (fun y h => ?_) hX
  rcases h with h | h | h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr (.inr (.inl ⟨h, .inr (.inr (.inl h))⟩))
  · obtain ⟨p, p', i, hi, e, s, vo⟩ := R.voS (r := r) hS j h
    exact .inr (.inr (.inr ⟨p, p', i, hi, e, s, 0, by decide, .inr (.inr (.inr (.inl (vo 0 (by decide)))))⟩))
  · exact .inr (.inl h)
theorem Sys.Ok.gcTr (n : Nat) {X : List UInt64} (hX : ∀ w ∈ X, Live (S.Mk M) r M w) (i k : ι) (κ : Nat → Ans) :
    Tr X S.Ch (S.Un n) ((S.at (S.egc M a h1 dm)).Un (a.reg 12).toNat) M (a.oput M) a.mv (S.Y.env i κ) (S.Wn n k) ((S.at (S.egc M a h1 dm)).W k) S.G S.e.ob (S.egc M a h1 dm).ob (S.Y.fs k) where
  C := hS.gcCor R j m n hX
  i0 y h1 h2 h3 := by
    have h : ¬ (S.Vn n y ∨ ∃ k, CcW (S.Y.fs k) y) := fun q => h3 ⟨q, h2⟩
    exact Sys.un_not ⟨Lay.env_O.mp h1, fun k q => h (.inr ⟨k, q⟩), fun q => h (.inl q)⟩
  i1 y h := by
    obtain ⟨h1, h2, h3⟩ := Sys.not_un h
    exact ⟨Lay.env_O.mpr h1, h2 k, fun q => q.1.elim h3 fun ⟨k', q⟩ => h2 k' q⟩
  nb _ h := (hS.hb (h : S.Mk (a.oput M) _ _).1).2.2.2.2.2 rfl
/-- Bytes away from the heap are none of everyone's. -/
theorem Sys.Ok.gcOut {y : UInt64} (h0 : S.Y.O y) (h2 : ∀ k, ¬ CcW (S.Y.fs k) y) (h3 : ¬ S.V0 y) (h4 : ¬ S.Hb y) : ¬ (S.at (S.egc M a h1 dm)).Un (a.reg 12).toNat y := by
  have hT := hS.gcOk (dm := dm) R j m
  refine Sys.un_not ⟨h0, h2, ?_⟩
  rintro (v | v | v)
  · exact h3 v
  · exact h4 (hT.old v).1
  · exact h4 (hT.new v)
omit R j in
/-- The collector's configuration and the words of the store guard stay. -/
theorem Sys.Ok.gcCfg : (∀ b ∈ cfgWords, Mvmproof.read64 (a.oput M) b = Mvmproof.read64 M b) ∧ ∀ k, ∀ b ∈ guardWords, Mvmproof.read64 (a.oput M) (S.Y.fs k + b) = Mvmproof.read64 M (S.Y.fs k + b) := by
  refine ⟨fun b hb => ?_, fun k b hb => ?_⟩ <;> rw [← readZ_8, ← readZ_8] <;> refine readZ_congr fun i hi => ?_
  · obtain ⟨h1, h2, h3⟩ := hS.cfg0 b hb i hi
    exact m.rest _ h1 h2 (hS.hb_cfg hb hi) (hS.chc b hb i hi)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hS.gw k b hb i hi
    exact m.rest _ h1 h2 h4 h5
end

/-- **Everyone's invariant holds in the new epoch.** -/
theorem Sys.All.gc (hS : S.Ok) (R : S.All M va vl) (j : ι) (m : Moved S.Y S.Hb S.Mk S.Ch r M a h1) (mk : S.gc = true → S.Cg dm (a.oput M) ∧ Gcp.Mks S.G.bm dm (a.oput M) (a.reg 12).toNat h1) : (S.at (S.egc M a h1 dm)).All (a.oput M) (a.reg 12) (a.reg 14) := by
  have hT := hS.gcOk (dm := dm) R j m
  obtain ⟨cf, gd⟩ := hS.gcCfg m
  have T := hS.gcTr (dm := dm) R j m S.h0 (X := []) (fun _ h => nomatch h)
  have tabs : S.gc = true → (∀ x : UInt64, S.Hb x → ∀ j κ, CardIn (S.Y.env j κ).G (a.oput M) x) ∧
      ∀ k, Mvmproof.read64 (a.oput M) (S.Y.fs k + selfA) = 0 ∨ Mvmproof.read64 (a.oput M) (S.Y.fs k + ssSize) = 0 := fun g =>
    ⟨fun x hx i κ => ((R.2.tabs g).1 x hx i κ).congr cf, fun k => by
      rw [gd k _ (by simp [guardWords]), gd k _ (by simp [guardWords])]; exact (R.2.tabs g).2 k⟩
  have k48 : 4096 ≤ h1 := by have := m.top; omega
  have rm := m.room; have tp := m.top; have hi := m.hi
  refine ⟨fun k i κ => ?_, ⟨Nat.le_refl _, m.al, m.l8, fun e => absurd (e ▸ m.room) (Nat.not_lt_zero _), m.top, m.hi.1, fun g => (mk g).2.all g, fun g => (mk g).1, tabs, ?_⟩⟩
  · have g := R.1 k i κ
    refine (T i k κ).ga (p := S.gp k) (p' := (S.at (S.egc M a h1 dm)).gp k) (b := S.sb k) rfl (hS.st k) rfl rfl rfl rfl rfl (fun i hi => hT.VW (hT.v2 i hi)) (fun y hy => ?_) (fun g M' hM v => ?_) (fun b hb i hi => ?_) m.lo ⟨by omega, m.hi.2⟩ (hT.sw.mono fun _ v => hT.VW v) g
    · have old : S.W k y → (S.Y.env i κ).O y ∧ ¬ CcW (S.Y.fs k) y ∧ (S.gc = true → ∀ c ∈ cfgWords, 8 ≤ (y - c).toNat) := g.gi.w y
      have hb : S.Hb y → (S.Y.env i κ).O y ∧ ¬ CcW (S.Y.fs k) y ∧ (S.gc = true → ∀ c ∈ cfgWords, 8 ≤ (y - c).toNat) := fun h => by
        obtain ⟨b1, b2, -, b4, -⟩ := hS.hb h
        exact ⟨Lay.env_O.mpr b1, b2 k, fun _ => b4⟩
      rcases hy with ⟨(v | v | v) | ⟨k', q⟩, n⟩
      · exact old ⟨.inl (.inl v), n⟩
      · exact hb (hT.old v).1
      · exact hb (hT.new v)
      · exact old ⟨.inr ⟨k', q⟩, n⟩
    · have := Sys.Room.grd hT (tabs g) (i := i) (j := k) (κ := κ) (fun y h0 => hM y (Lay.env_O.mpr h0)) (hT.old (Sys.Vo.c2 (S := S.at (S.egc M a h1 dm)) (i := 0) (by decide))).1 (S.at (S.egc M a h1 dm)).c2 v
      rwa [show ((0 : Nat).toUInt64) = 0 from rfl, UInt64.add_zero] at this
    · obtain ⟨h1, h2, h3, h4⟩ := hS.rt b (List.mem_append_right _ hb) i hi
      obtain ⟨q1, q2, q3⟩ := Sys.not_un (hS.gcOut R j m h1 h2 h3 h4)
      exact ⟨Lay.env_O.mpr q1, q2 k, fun q => q.1.elim q3 fun ⟨k', q⟩ => q2 k' q⟩
  · obtain ⟨cl, L, h, h5, hl⟩ := R.2.fns
    refine ⟨a.mv cl, L, fun i κ => ?_, h5, hl⟩
    obtain ⟨c, d, e⟩ := h i κ
    have g := (R.1 i i κ).gi
    obtain ⟨-, l0⟩ := (T i i κ).root (by simp [Rts]) g.cv
    obtain ⟨-, L', vc, hL⟩ := g.cvL (r := r) (R.2.ob hS)
    obtain ⟨c', lc⟩ := (T i i κ).cell (p' := (S.at (S.egc M a h1 dm)).gp i) (i := 435) vc l0 rfl (by omega) rfl (by decide) c
    obtain ⟨d', ld⟩ := (T i i κ).cdr ⟨c.nn, c.tag, d, c.hp⟩ lc
    exact ⟨c', d'.at_, (T i i κ).vc e ld⟩
end Mvmproof.Co
