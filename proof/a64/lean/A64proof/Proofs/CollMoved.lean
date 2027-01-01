import A64proof.Proofs.CollAll

/-!
# What a collection does, told of the program's words

`coll_ok` says what the collector leaves in terms of its own things.  Here it is said of the machine at the call and at the return.  `Reach`: the words the program can get at, from its
registers and roots through objects.  `Moved`: each object it can get at is there again, word for word, each word what the collection makes of it (`ρ`); no two have become one;
and the heap is as `Wf` asks when the next collection starts, the spaces having changed places.  `coll_moved`: a collection does that.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- The words that can be got at from those of `X`. -/
inductive Reach (G : Geo) (P : Nat → UInt8) (X : UInt64 → Prop) : UInt64 → Prop
  | kn {w : UInt64} : X w → Reach G P X w
  | wd {w : UInt64} {x : Nat} {k : Bool} {i : Nat} : Reach G P X w → Isp G P w x k → 8 * i < szs P x k → Sw P x k i → Reach G P X (read64 P (UInt64.ofNat (x + 8 * i)))

/-- The spaces have changed places. -/
def Geo.sw (G : Geo) : Geo := { G with lo := G.ts, hi := G.te, ts := G.lo, te := G.hi, live := fun _ => True }

/-- A first word that the collector takes for a forward. -/
def Fwd (G : Geo) (h : Nat) : Prop := h % 16 = 15 ∧ ((G.ts ≤ h ∧ h < G.te) ∨ (G.lo ≤ h ∧ h < G.hi))

/-- The heap after a collection that has emptied the lock arena. -/
def Geo.em (G : Geo) : Geo := { G.sw with lb := G.la }
theorem Geo.em_sw {G : Geo} (h : G.la = G.lb) : G.em = G.sw := by unfold Geo.em; rw [h]; rfl

/-- What `Wf` asks of the objects and their marks; not that there is room for the copies, nor which objects count for that. -/
structure Wf0 (G : Geo) (M : Nat → UInt8) (top : Nat) : Prop where
  obj : ∀ x k, Sta G M x k → 0 < szs M x k ∧ ((G.lo ≤ x ∧ x + szs M x k ≤ top) ∨ (G.la ≤ x ∧ x + szs M x k ≤ G.lb))
  dj : ∀ x k y j, Sta G M x k → Sta G M y j → x ≠ y → x + szs M x k ≤ y ∨ y + szs M y j ≤ x
  fw : ∀ x k, Sta G M x k → (read64 M (UInt64.ofNat x)).toNat % 16 = 15 →
    ¬ (G.ts ≤ (read64 M (UInt64.ofNat x)).toNat ∧ (read64 M (UInt64.ofNat x)).toNat < G.te) ∧ ¬ (G.lo ≤ (read64 M (UInt64.ofNat x)).toNat ∧ (read64 M (UInt64.ofNat x)).toNat < G.hi)
  clr : ∀ k z, G.ts ≤ z → z < G.te → bitAt M (G.base k) G.pb z = false
  hi : top ≤ G.hi
  lt : G.te < 2 ^ 64

/-- **The heap is as a collection asks**, objects being made at `top`.  If there is room for the copies is asked at the collection (`Rcx.Fits`). -/
structure Kept (G : Geo) (M : Nat → UInt8) (top : Nat) : Prop where
  wf : Wf0 G M top
  /-- no mark where the next objects go -/
  cl : ∀ k z, top ≤ z → z < G.hi → bitAt M (G.base k) G.pb z = false
  lo : G.lo ≤ top
  al : top % 16 = 0

/-- **What a collection does.**  `P` is memory at the call, `N` at the return; `X` the words the program knows; `ρ` what becomes of a word, `q` where the object at an address goes;
the copies end at `p`. -/
structure Moved (G : Geo) (P N : Nat → UInt8) (X : UInt64 → Prop) (ρ : UInt64 → UInt64) (q : Nat → Nat) (p : Nat) : Prop where
  /-- a word that points to no object stays -/
  non : ∀ w, (∀ x k, ¬ Isp G P w x k) → ρ w = w
  /-- a pointer becomes one to the copy, which is marked as the object was -/
  ptr : ∀ w x k, Reach G P X w → Isp G P w x k → Isp G.sw N (ρ w) (q x) k
  /-- the copy is as long, and has the same words, but for what becomes of those the collector looks at -/
  obj : ∀ w x k, Reach G P X w → Isp G P w x k → G.ts ≤ q x ∧ q x + szs P x k ≤ p ∧ szs N (q x) k = szs P x k ∧
    ∀ i, 8 * i < szs P x k → (Sw P x k i → read64 N (UInt64.ofNat (q x + 8 * i)) = ρ (read64 P (UInt64.ofNat (x + 8 * i)))) ∧
      (¬ Sw P x k i → read64 N (UInt64.ofNat (q x + 8 * i)) = read64 P (UInt64.ofNat (x + 8 * i)))
  /-- two objects stay two -/
  inj : ∀ w w' x x' k k', Reach G P X w → Reach G P X w' → Isp G P w x k → Isp G P w' x' k' → x ≠ x' → q x + szs P x k ≤ q x' ∨ q x' + szs P x' k' ≤ q x
  /-- the next collection can start, if no lock arena is being emptied -/
  wf : G.la = G.lb → Kept G.sw N p

section
variable {G : Geo} {M0 M N P : Nat → UInt8} {L : List Ob} {S : Nat → Prop} {p top : Nat} {w w' : UInt64} {X : UInt64 → Prop}

theorem Geo.Ok.sw (h : G.Ok) (ht : G.te < 2 ^ 64) (hl : G.la = G.lb) : G.sw.Ok := by
  have H : ∀ y, G.sw.H y → G.H y := fun y => by unfold Geo.H; show (G.ts ≤ y ∧ y < G.te) ∨ (G.lo ≤ y ∧ y < G.hi) ∨ (G.la ≤ y ∧ y < G.lb) → _; omega
  have ts : G.ts < 2 ^ 64 := Nat.lt_of_le_of_lt h.ne.2.1 ht
  exact ⟨h.bm, fun y q => h.cov y (H y q), fun y q => h.heap y (H y q), h.low, h.ft.symm, h.tl, h.fl, ⟨h.al.2.2.1, h.al.2.2.2.1, h.al.1, h.al.2.1, h.al.2.2.2.2⟩, ⟨h.ne.2.1, h.ne.1, h.ne.2.2⟩, ⟨ts, ht, h.lim.2.2⟩⟩

open Classical in
/-- What the collection makes of `w`. -/
noncomputable def mvL (G : Geo) (M0 : Nat → UInt8) (L : List Ob) (w : UInt64) : UInt64 := match L.find? fun o : Ob => decide (Isp G M0 w o.x o.k) with
  | some o => UInt64.ofNat (o.q + tg o.k)
  | none => w

/-- Where the object at `x` goes. -/
def qL (L : List Ob) (x : Nat) : Nat := match L.find? fun o : Ob => decide (o.x = x) with
  | some o => o.q
  | none => 0

open Classical in
theorem mvL_non (h : ∀ x k, ¬ Isp G M0 w x k) : mvL G M0 L w = w := by
  unfold mvL; split
  · rename_i o e; exact absurd (of_decide_eq_true (List.find?_some (p := fun o : Ob => decide (Isp G M0 w o.x o.k)) e)) (h _ _)
  · rfl

theorem Inv.uni (hI : Inv G M0 L S p M) {a b : Ob} (ha : a ∈ L) (hb : b ∈ L) (h : a.x = b.x) : a = b := by
  have nd := hI.nd
  clear hI
  revert ha hb nd
  induction L with
  | nil => intro ha; cases ha
  | cons o l ih =>
    intro ha hb nd
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp nd
    rcases List.mem_cons.mp ha with e | ha' <;> rcases List.mem_cons.mp hb with e' | hb'
    · rw [e, e']
    · subst e; exact absurd h (h1 _ hb')
    · subst e'; exact absurd h.symm (h1 _ ha')
    · exact ih ha' hb' h2

theorem qL_eq (hI : Inv G M0 L S p M) {o : Ob} (ho : o ∈ L) : qL L o.x = o.q := by
  unfold qL; split
  · rename_i o' e
    have q := of_decide_eq_true (List.find?_some (p := fun a : Ob => decide (a.x = o.x)) e)
    rw [hI.uni (List.mem_of_find?_eq_some e) ho q]
  · rename_i e; exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp e o ho)

open Classical in
theorem mvL_ptr (hI : Inv G M0 L S p M) {o : Ob} (ho : o ∈ L) (h : Isp G M0 w o.x o.k) : mvL G M0 L w = UInt64.ofNat (o.q + tg o.k) := by
  unfold mvL; split
  · rename_i o' e
    have q := of_decide_eq_true (List.find?_some (p := fun o : Ob => decide (Isp G M0 w o.x o.k)) e)
    rw [hI.uni ho (List.mem_of_find?_eq_some e) (h.uniq q).1]
  · rename_i e; exact absurd (decide_eq_true h) (List.find?_eq_none.mp e o ho)

/-- What a word that has been looked at has become is that. -/
theorem Sc.mv (h : Sc G M0 L w w') (hI : Inv G M0 L S p M) : w' = mvL G M0 L w := by
  rcases h with ⟨n, e⟩ | ⟨o, h1, h2, e⟩
  · rw [e, mvL_non n]
  · rw [e, mvL_ptr hI h1 h2]

/-! ## Two memories with the same heap -/

/-- The heap and the marks are the same. -/
def Hp (G : Geo) (P M : Nat → UInt8) : Prop := ∀ a, G.H a ∨ G.In a → P a = M a

theorem Hp.bit (h : Hp G P M0) (k : Bool) {z : Nat} (h1 : G.pb ≤ z) (h2 : z < G.pe) : bitAt P (G.base k) G.pb z = bitAt M0 (G.base k) G.pb z := bitAt_agree k h1 h2 fun a ha => h a (.inr ha)
theorem Hp.isp (h : Hp G P M0) (ho : G.Ok) {x : Nat} {k : Bool} : Isp G P w x k ↔ Isp G M0 w x k := by
  constructor <;> intro q <;> have c := ho.cov x q.src.h
  · exact ⟨q.eq, q.al, q.src, (h.bit false c.1 c.2).symm.trans q.start, (h.bit true c.1 c.2).symm.trans q.kind⟩
  · exact ⟨q.eq, q.al, q.src, (h.bit false c.1 c.2).trans q.start, (h.bit true c.1 c.2).trans q.kind⟩
theorem Hp.rd (h : Hp G P M0) (hw : Wf G M0 top) (ho : G.Ok) {x i : Nat} {k : Bool} (hs : Sta G M0 x k) (hi : 8 * i < szs M0 x k) : read64 P (UInt64.ofNat (x + 8 * i)) = read64 M0 (UInt64.ofNat (x + 8 * i)) := by
  have o := (hw.obj x k hs).2; have n16 := szs16 M0 x k; have := hw.hi; have := ho.lim
  exact rd_agree (by omega) fun b h1 h2 => h b (.inl (by unfold Geo.H; omega))
theorem Hp.hd (h : Hp G P M0) (hw : Wf G M0 top) (ho : G.Ok) {x : Nat} {k : Bool} (hs : Sta G M0 x k) : read64 P (UInt64.ofNat x) = read64 M0 (UInt64.ofNat x) := h.rd (i := 0) hw ho hs (hw.obj x k hs).1
theorem Hp.sz (h : Hp G P M0) (hw : Wf G M0 top) (ho : G.Ok) {x : Nat} {k : Bool} (hs : Sta G M0 x k) : szs P x k = szs M0 x k := by unfold szs; rw [h.hd hw ho hs]
theorem Hp.sw (h : Hp G P M0) (hw : Wf G M0 top) (ho : G.Ok) {x i : Nat} {k : Bool} (hs : Sta G M0 x k) : Sw P x k i ↔ Sw M0 x k i := by unfold Sw; rw [h.hd hw ho hs]
end

section
variable {C : Rcx} {M1 N P M : Nat → UInt8} {p : Nat} {L : List Ob} {S : Nat → Prop} {m m0 : A64proof.A} {t w : UInt64} {X : UInt64 → Prop}

/-! ## Memory at the return -/

/-- What `Moved` needs besides: the registers in the frame are looked at like the rest of the stack, and the space's bounds are where a byte of marks begins. -/
structure Rcx.Pg (C : Rcx) : Prop where
  fr : ∀ i, i < 28 → C.D (C.ea i).toNat ∧ ¬ C.W (C.ea i).toNat
  al : 128 ∣ C.G.lo - C.G.pb ∧ 128 ∣ C.G.hi - C.G.lo

/-- The collector's words are not in the heap. -/
theorem ea_nh [Oth] (hC : C.Alb) (hf : C.Fin) (hg : C.Pg) {i : Nat} (hi : i < 40) {y : Nat} (h : Bw (C.ea i) y) : ¬ C.G.H y := by
  have kd : C.Kw (C.ea i) ∨ C.D (C.ea i).toNat := by
    by_cases c : i < 28
    · exact .inr (hg.fr i c).1
    · by_cases c' : i = 28
      · subst c'; exact hC.kz.imp id And.left
      · exact .inl (hf.kw i (by omega) (by omega) (by omega))
  have e : (C.ea i + (y - (C.ea i).toNat).toUInt64).toNat = y := by
    have := hf.loc.tp i (by omega); unfold Bw at h
    have a := an (a := (C.ea i).toNat) (i := y - (C.ea i).toNat) (by omega)
    rw [UInt64.ofNat_toNat] at a; omega
  unfold Bw at h
  rcases kd with k | d
  · have := hC.ok.kp _ (k (y - (C.ea i).toNat) (by omega)); rw [e] at this; exact this.1
  · have := (hC.ok.rt _ d).2.2 (y - (C.ea i).toNat) (by omega)
    rw [show (C.ea i).toNat + (y - (C.ea i).toNat) = y by omega] at this; exact this.1

theorem Ret.off (T : Ret C p M1 m) {y : Nat} (h : ∀ i, i < 40 → ¬ Bw (C.ea i) y) : m.mem y = C.cl M1 y := by obtain ⟨V, e, -⟩ := T.em; exact e.fr y h
/-- The heap is as at the end of the scan loop. -/
theorem Ret.heap [Oth] (T : Ret C p M1 m) (hC : C.Alb) (hf : C.Fin) (hg : C.Pg) {y : Nat} (h : C.G.H y) : m.mem y = M1 y :=
  (T.off fun _ hi q => ea_nh hC hf hg hi q h).trans (cl_out hC hf (hC.ok.ok.heap y h).2)
theorem Ret.word (T : Ret C p M1 m) (hC : C.Alb) (hf : C.Fin) (hg : C.Pg) {a : Nat} (h1 : C.G.ts ≤ a) (h2 : a + 8 ≤ C.G.te) : read64 m.mem (UInt64.ofNat a) = read64 M1 (UInt64.ofNat a) := by
  have := hf.te
  exact rd_agree (by omega) fun b h3 h4 => T.heap hC hf hg (.inr (.inl ⟨by omega, by omega⟩))

/-- The marks: those of the space that is left are gone, the others stay. -/
theorem Ret.bit [Oth] (T : Ret C p M1 m) (hC : C.Alb) (hf : C.Fin) (hg : C.Pg) (k : Bool) {z : Nat} (h1 : C.G.pb ≤ z) (h2 : z < C.G.pe) :
    bitAt m.mem (C.G.base k) C.G.pb z = if C.G.lo ≤ z ∧ z < C.G.hi then false else bitAt M1 (C.G.base k) C.G.pb z := by
  have bi := in_byte (B := C.G.toBm) k h1 h2
  have dj := hC.ok.ok.bm.dj
  have l := gr_lt (B := C.G.toBm) h1 h2
  have ⟨a1, a2⟩ := hg.al
  have cv := hf.cv; have ne := hC.ok.ok.ne.1
  have ln : (C.G.lo - C.G.pb) / 128 + (C.G.hi - C.G.lo) / 128 ≤ C.G.len := by unfold Bm.len; omega
  have e : m.mem (C.G.base k + gr C.G.pb z / 8) = C.cl M1 (C.G.base k + gr C.G.pb z / 8) := T.off fun i hi q => hf.off i (by omega) _ q bi
  have g : gr C.G.pb z / 8 = (z - C.G.pb) / 128 := by unfold gr; omega
  have iff_ : (C.G.lo ≤ z ∧ z < C.G.hi) ↔ (C.G.lo - C.G.pb) / 128 ≤ gr C.G.pb z / 8 ∧ gr C.G.pb z / 8 < (C.G.lo - C.G.pb) / 128 + (C.G.hi - C.G.lo) / 128 := by rw [g]; omega
  have b0 : C.G.base false = C.G.b := rfl
  have b1 : C.G.base true = C.G.c := rfl
  unfold bitAt
  rw [e]
  generalize gr C.G.pb z / 8 = j at *
  unfold Rcx.cl zf Geo.me Geo.mb
  rw [b0, b1]
  by_cases c : C.G.lo ≤ z ∧ z < C.G.hi
  · rw [ite_eq_left (t := false) c]
    have c := iff_.mp c
    cases k
    · rw [b0, ite_eq_right (by omega), ite_eq_left (by omega)]; exact Nat.zero_testBit _
    · rw [b1, ite_eq_left (by omega)]; exact Nat.zero_testBit _
  · rw [ite_eq_right (t := false) c]
    have c := fun h => c (iff_.mpr h)
    cases k
    · rw [b0, ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [b1, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- What the copies need of memory `N` at the return; `M1` is memory at the end of the scan loop.  They are there, the marks of the space that is left are gone, and the others stay, but perhaps for the lock arena's. -/
structure Rh (C : Rcx) (M1 N : Nat → UInt8) : Prop where
  hp : ∀ y, C.G.ts ≤ y → y < C.G.te → N y = M1 y
  b1 : ∀ k z, C.G.lo ≤ z → z < C.G.hi → bitAt N (C.G.base k) C.G.pb z = false
  b2 : ∀ k z, C.G.pb ≤ z → z < C.G.pe → ¬ (C.G.lo ≤ z ∧ z < C.G.hi) → ¬ (C.G.la ≤ z ∧ z < C.G.lb) → bitAt N (C.G.base k) C.G.pb z = bitAt M1 (C.G.base k) C.G.pb z

theorem Rh.word (T : Rh C M1 N) (hf : C.Fin) {a : Nat} (h1 : C.G.ts ≤ a) (h2 : a + 8 ≤ C.G.te) : read64 N (UInt64.ofNat a) = read64 M1 (UInt64.ofNat a) := by
  have := hf.te
  exact rd_agree (by omega) fun b h3 h4 => T.hp b (by omega) (by omega)
theorem Ret.rh [Oth] (T : Ret C p M1 m) (hC : C.Alb) (hf : C.Fin) (hg : C.Pg) : Rh C M1 m.mem := by
  refine ⟨fun y h1 h2 => T.heap hC hf hg (.inr (.inl ⟨h1, h2⟩)), fun k z h1 h2 => ?_, fun k z h1 h2 h3 _ => (T.bit hC hf hg k h1 h2).trans (ite_eq_right h3)⟩
  have cv := hC.ok.ok.cov z (.inl ⟨h1, h2⟩)
  exact (T.bit hC hf hg k cv.1 cv.2).trans (ite_eq_left ⟨h1, h2⟩)

/-- **The marks in the space that has been filled are the copies'.** -/
theorem Rh.sta [Oth] (T : Rh C M1 N) (he : Ended C L S p M1) (hC : C.Alb) (hf : C.Fin) {x : Nat} {k : Bool} (h1 : C.G.ts ≤ x) (h2 : x < C.G.te) (h3 : x % 16 = 0) :
    (bitAt N C.G.b C.G.pb x = true ∧ bitAt N C.G.c C.G.pb x = k) ↔ ∃ o ∈ L, o.q = x ∧ o.k = k := by
  have ho := hC.ok.ok
  have cv := ho.cov x (.inr (.inl ⟨h1, h2⟩))
  have nl : ¬ (C.G.lo ≤ x ∧ x < C.G.hi) := by have := ho.ft; omega
  have na : ¬ (C.G.la ≤ x ∧ x < C.G.lb) := by have := ho.tl; omega
  have ft := he.inv.facts ho
  have pt := he.inv.pte hC.ok.wf ho
  have b : ∀ j, bitAt N (C.G.base j) C.G.pb x = L.any fun o => (!j || o.k) && decide (o.q = x) := fun j => by
    rw [T.b2 j x cv.1 cv.2 nl na, he.inv.bit j x cv.1 cv.2, hC.ok.wf.clr j x h1 h2, Bool.false_or]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine exists_congr fun o => and_congr_right fun h => and_congr_right fun _ => ⟨fun q => ?_, fun q => by rw [q]⟩
    have f := ft.2.1 o h
    have c := ho.cov o.q (.inr (.inl ⟨f.2.2.1, by omega⟩))
    exact gr_inj ho f.1 h3 c.1 cv.1 q
  have b0 := b false; have b1 := b true
  rw [show C.G.base false = C.G.b from rfl] at b0; rw [show C.G.base true = C.G.c from rfl] at b1
  rw [b0, b1]
  constructor
  · rintro ⟨q1, q2⟩
    obtain ⟨o, h, e⟩ := List.any_eq_true.mp q1
    have e : o.q = x := by simpa using e
    refine ⟨o, h, e, ?_⟩
    rw [← q2]
    cases c : o.k
    · symm; rw [List.any_eq_false]; intro o' h' r
      have r : o'.k = true ∧ o'.q = x := by simpa using r
      have f := ft.2.1 o h; have f' := ft.2.1 o' h'
      have := he.inv.lay.one h h' (c := x) (by omega) (by omega) (by omega) (by omega)
      subst this; rw [c] at r; cases r.1
    · symm; exact List.any_eq_true.mpr ⟨o, h, by simp [c, e]⟩
  · rintro ⟨o, h, e, rfl⟩
    refine ⟨List.any_eq_true.mpr ⟨o, h, by simp [e]⟩, ?_⟩
    cases c : o.k
    · rw [List.any_eq_false]; intro o' h' r
      have r : o'.k = true ∧ o'.q = x := by simpa using r
      have f := ft.2.1 o h; have f' := ft.2.1 o' h'
      have := he.inv.lay.one h h' (c := x) (by omega) (by omega) (by omega) (by omega)
      subst this; rw [c] at r; cases r.1
    · exact List.any_eq_true.mpr ⟨o, h, by simp [c, e]⟩

/-! ## The copies -/

/-- A word of a copy. -/
theorem Ended.word [Oth] (he : Ended C L S p M1) (T : Rh C M1 N) (hC : C.Alb) (hf : C.Fin) {o : Ob} (h : o ∈ L) {i : Nat} (hi : 8 * i < o.n) :
    (Sw C.M0 o.x o.k i → Sc C.G C.M0 L (read64 C.M0 (UInt64.ofNat (o.x + 8 * i))) (read64 N (UInt64.ofNat (o.q + 8 * i)))) ∧
    (¬ Sw C.M0 o.x o.k i → read64 N (UInt64.ofNat (o.q + 8 * i)) = read64 C.M0 (UInt64.ofNat (o.x + 8 * i))) := by
  have f := (he.inv.facts hC.ok.ok).2.1 o h
  have pt := he.inv.pte hC.ok.wf hC.ok.ok
  rw [T.word hf (a := o.q + 8 * i) (by omega) (by omega)]
  have w := he.inv.wd o h i hi
  have c := he.cur o h i hi
  exact ⟨fun s => w.1 (c.mpr ⟨by omega, s⟩), fun s => w.2 fun q => s (c.mp q).2⟩

/-- Its first word, and so its length. -/
theorem Ended.first [Oth] (he : Ended C L S p M1) (T : Rh C M1 N) (hC : C.Alb) (hf : C.Fin) {o : Ob} (h : o ∈ L) :
    (o.k = false → read64 N (UInt64.ofNat o.q) = read64 C.M0 (UInt64.ofNat o.x)) ∧ szs N o.q o.k = o.n := by
  have f := (he.inv.facts hC.ok.ok).2.1 o h
  have a : o.k = false → read64 N (UInt64.ofNat o.q) = read64 C.M0 (UInt64.ofNat o.x) := fun k =>
    (he.word T hC hf h (i := 0) (by omega)).2 fun s => by rcases s with s | ⟨-, s, -⟩; rw [k] at s; cases s; omega
  refine ⟨a, ?_⟩
  rw [(he.inv.src o h).2]
  cases k : o.k
  · unfold szs; rw [a k]
  · rfl

/-- **The next collection can start**, the lock arena being empty. -/
theorem Ended.wf [Oth] (he : Ended C L S p M1) (T : Rh C M1 N) (hC : C.Alb) (hf : C.Fin) : Wf0 C.G.em N p := by
  have ho := hC.ok.ok
  have hw := hC.ok.wf
  have ft := he.inv.facts ho
  have pt := he.inv.pte hw ho
  have sz := hf.sz
  have st : ∀ x k, Sta C.G.em N x k → ∃ o ∈ L, o.q = x ∧ o.k = k := fun x k h => by
    have r : C.G.ts ≤ x ∧ x < C.G.te := h.src.elim id fun q => by have q : C.G.la ≤ x ∧ x < C.G.la := q; omega
    exact (T.sta he hC hf r.1 r.2 h.al).mp ⟨h.start, h.kind⟩
  refine ⟨fun x k h => ?_, fun x k y j h h' n => ?_, fun x k h q => ?_, fun k z h1 h2 => ?_, pt, ho.lim.2.1⟩
  · obtain ⟨o, h1, rfl, rfl⟩ := st x k h
    have f := ft.2.1 o h1
    rw [(he.first T hC hf h1).2]
    exact ⟨f.2.2.2.2, .inl ⟨f.2.2.1, f.2.2.2.1⟩⟩
  · obtain ⟨o, h1, rfl, rfl⟩ := st x k h
    obtain ⟨o', h1', rfl, rfl⟩ := st y j h'
    rw [(he.first T hC hf h1).2, (he.first T hC hf h1').2]
    exact Classical.byContradiction fun c => by
      have f := ft.2.1 o h1; have f' := ft.2.1 o' h1'
      by_cases l : o.q ≤ o'.q
      · exact n (congrArg Ob.q (he.inv.lay.one h1 h1' (c := o'.q) (by omega) (by omega) (by omega) (by omega)))
      · exact n (congrArg Ob.q (he.inv.lay.one h1 h1' (c := o.q) (by omega) (by omega) (by omega) (by omega)))
  · obtain ⟨o, h1, rfl, rfl⟩ := st x k h
    have s := he.inv.src o h1
    have f := ft.2.1 o h1
    have same : read64 N (UInt64.ofNat o.q) = read64 C.M0 (UInt64.ofNat o.x) → ¬ (C.G.lo ≤ (read64 N (UInt64.ofNat o.q)).toNat ∧ (read64 N (UInt64.ofNat o.q)).toNat < C.G.hi) ∧
        ¬ (C.G.ts ≤ (read64 N (UInt64.ofNat o.q)).toNat ∧ (read64 N (UInt64.ofNat o.q)).toNat < C.G.te) := fun e => by
      rw [e] at q ⊢; exact (hw.fw _ _ s.1 q).symm
    cases c : o.k
    · exact same ((he.first T hC hf h1).1 c)
    · rcases (he.word T hC hf h1 (i := 0) (by omega)).1 (.inl c) with ⟨-, e⟩ | ⟨o', g1, -, e⟩
      · exact same e
      · exfalso
        have g := ft.2.1 o' g1
        have e : read64 N (UInt64.ofNat o.q) = _ := e
        have := hf.te
        have t : tg o'.k = 1 ∨ tg o'.k = 9 := by cases o'.k <;> simp [tg]
        rw [e, on (by omega)] at q; omega
  · exact T.b1 k z h1 h2

/-! ## What the program can get at -/

/-- **The heap at the return is as the next collection asks**, and has no marks after the copies. -/
theorem Ended.kept [Oth] (he : Ended C L S p M1) (T : Rh C M1 N) (hC : C.Alb) (hf : C.Fin) : Kept C.G.em N p := by
  have ho := hC.ok.ok; have hw := hC.ok.wf
  have ft := he.inv.facts ho
  have al := ho.al
  have sz : ∀ o ∈ L, 16 ≤ o.n := fun o h => by rw [(he.inv.src o h).2]; exact hw.big (he.inv.src o h).1
  refine ⟨he.wf T hC hf, fun k z h1 h2 => ?_, he.inv.lay.le.1, (he.inv.lay.mod (d := 16) (by omega) fun o h => ?_).1⟩
  · have h2 : z < C.G.te := h2
    have lo := he.inv.lay.le.1
    have cv := ho.cov z (.inr (.inl ⟨by omega, h2⟩))
    have nl : ¬ (C.G.lo ≤ z ∧ z < C.G.hi) := by have := ho.ft; omega
    have na : ¬ (C.G.la ≤ z ∧ z < C.G.lb) := by have := ho.tl; omega
    show bitAt N (C.G.base k) C.G.pb z = false
    rw [T.b2 k z cv.1 cv.2 nl na, he.inv.bit k z cv.1 cv.2, hw.clr k z (by omega) h2, Bool.false_or, List.any_eq_false]
    intro o h r
    have r : gr C.G.pb o.q = gr C.G.pb z := by
      have := Bool.and_eq_true_iff.mp r; exact of_decide_eq_true this.2
    have f := ft.2.1 o h; have s := sz o h
    have c := ho.cov o.q (.inr (.inl ⟨f.2.2.1, by omega⟩))
    unfold gr at r; omega
  · rw [(he.inv.src o h).2]; unfold szs osz
    repeat' split
    all_goals omega

/-- **What can be got at has been looked at.** -/
theorem Ended.reach [Oth] (he : Ended C L S p M1) (hC : C.Alb) (hP : Hp C.G P C.M0) (hX : ∀ w, X w → ∃ c, (C.D c ∧ ¬ C.W c) ∧ C.r (UInt64.ofNat c) = w) (h : Reach C.G P X w) : ∃ w', Sc C.G C.M0 L w w' := by
  have ho := hC.ok.ok; have hw := hC.ok.wf
  induction h with
  | kn h => obtain ⟨c, h1, rfl⟩ := hX _ h; exact ⟨_, he.rt c h1.1 h1.2⟩
  | wd h q hi hs ih =>
    obtain ⟨w', s⟩ := ih
    have q := (hP.isp ho).mp q
    rw [hP.sz hw ho q.sta] at hi
    rw [hP.sw hw ho q.sta] at hs
    rw [hP.rd hw ho q.sta hi]
    obtain ⟨o, h1, rfl, rfl, -⟩ := s.ptr q
    have e := (he.inv.src o h1).2
    have f := (he.inv.facts ho).2.1 o h1
    exact ⟨_, (he.inv.wd o h1 _ (by omega)).1 ((he.cur o h1 _ (by omega)).mpr ⟨by omega, hs⟩)⟩

/-- **The collection has moved what the program can get at.** -/
theorem Ended.moved [Oth] (he : Ended C L S p M1) (T : Rh C M1 N) (hC : C.Alb) (hf : C.Fin) (hP : Hp C.G P C.M0) (hX : ∀ w, X w → ∃ c, (C.D c ∧ ¬ C.W c) ∧ C.r (UInt64.ofNat c) = w) :
    Moved C.G P N X (mvL C.G C.M0 L) (qL L) p := by
  have ho := hC.ok.ok; have hw := hC.ok.wf
  have ft := he.inv.facts ho
  have pt := he.inv.pte hw ho
  have cp : ∀ {w x k}, Reach C.G P X w → Isp C.G P w x k → ∃ o ∈ L, o.x = x ∧ o.k = k ∧ qL L x = o.q ∧ Isp C.G C.M0 w o.x o.k ∧ szs P x k = o.n := fun h q => by
    obtain ⟨w', s⟩ := he.reach hC hP hX h
    have q := (hP.isp ho).mp q
    obtain ⟨o, h1, rfl, rfl, -⟩ := s.ptr q
    exact ⟨o, h1, rfl, rfl, qL_eq he.inv h1, q, (hP.sz hw ho q.sta).trans (he.inv.src o h1).2.symm⟩
  refine ⟨fun w h => mvL_non fun x k q => h x k ((hP.isp ho).mpr q), fun w x k h q => ?_, fun w x k h q => ?_, fun w w' x x' k k' h h' q q' n => ?_, fun hl => Geo.em_sw hl ▸ he.kept T hC hf⟩
  · obtain ⟨o, h1, rfl, rfl, e, i, -⟩ := cp h q
    have f := ft.2.1 o h1
    have b := (T.sta he hC hf f.2.2.1 (by omega) f.1).mpr ⟨o, h1, rfl, rfl⟩
    have := hf.te; have := tg_lt o.k
    rw [e, mvL_ptr he.inv h1 i]
    exact ⟨on (by omega), f.1, .inl ⟨f.2.2.1, by show o.q < C.G.te; omega⟩, b.1, b.2⟩
  · obtain ⟨o, h1, rfl, rfl, e, i, s⟩ := cp h q
    have f := ft.2.1 o h1
    rw [e, s]
    refine ⟨f.2.2.1, f.2.2.2.1, (he.first T hC hf h1).2, fun j hj => ?_⟩
    have wd := he.word T hC hf h1 hj
    rw [hP.sw hw ho i.sta, hP.rd hw ho i.sta (by rw [← (he.inv.src o h1).2]; exact hj)]
    exact ⟨fun a => (wd.1 a).mv he.inv, wd.2⟩
  · obtain ⟨o, h1, rfl, rfl, e, -, s⟩ := cp h q
    obtain ⟨o', h1', rfl, rfl, e', -, s'⟩ := cp h' q'
    rw [e, e', s, s']
    exact Classical.byContradiction fun c => by
      have f := ft.2.1 o h1; have f' := ft.2.1 o' h1'
      by_cases l : o.q ≤ o'.q
      · exact n (congrArg Ob.x (he.inv.lay.one h1 h1' (c := o'.q) (by omega) (by omega) (by omega) (by omega)))
      · exact n (congrArg Ob.x (he.inv.lay.one h1 h1' (c := o.q) (by omega) (by omega) (by omega) (by omega)))

/-! ## From the call to the return -/

/-- A root that is not one of the collector's own words: the program's. -/
def Rcx.Pd (C : Rcx) (c : Nat) : Prop := C.D c ∧ (∀ i, i < 40 → c ≠ (C.ea i).toNat) ∧ ¬ C.W c
/-- The words the program knows when it calls: 28 registers, and the roots. -/
def Rcx.Kn (C : Rcx) (m0 : A64proof.A) (w : UInt64) : Prop := (∃ i, i < 28 ∧ w = m0.reg (frO.getD i 0)) ∨ ∃ c, C.Pd c ∧ w = read64 m0.mem (UInt64.ofNat c)

/-- **What a call of the collector does to the program.** -/
structure Swept (C : Rcx) (m0 m : A64proof.A) (ρ : UInt64 → UInt64) (q : Nat → Nat) (p : Nat) : Prop where
  mv : Moved C.G m0.mem m.mem (C.Kn m0) ρ q p
  /-- the registers, and the roots -/
  reg : ∀ i, i < 28 → m.reg (frO.getD i 0) = ρ (m0.reg (frO.getD i 0))
  rt : ∀ c, C.Pd c → read64 m.mem (UInt64.ofNat c) = ρ (read64 m0.mem (UInt64.ofNat c))
  /-- the rest of memory is as it was -/
  rest : ∀ a, ¬ C.G.H a → ¬ C.G.In a → ¬ SB C.sp a → (∀ c, C.D c → ¬ (c ≤ a ∧ a < c + 8)) → (∀ i, i < 40 → ¬ Bw (C.ea i) a) → m.mem a = m0.mem a
  x18 : m.reg 18 = m0.reg 18
  sp : m.sp = m0.sp
  fx : m.tp = m0.tp ∧ m.q = m0.q
  /-- it returns to where x30 said, if that is no object -/
  pc : m.pc = ρ (m0.reg 30)
  /-- objects are allocated after the copies, up to the reserve -/
  x24 : (m.reg 24).toNat = p
  x25 : (m.reg 25).toNat = C.G.te - rsv (C.G.hi - C.G.lo)
  /-- the words with the two spaces' bounds have changed places, and nobody is collecting -/
  w40 : read64 m.mem C.rb = UInt64.ofNat C.G.ts <<< (1 : Nat).toUInt64
  w48 : read64 m.mem (C.rb + 8) = UInt64.ofNat C.G.lo <<< (1 : Nat).toUInt64
  wEE : read64 m.mem 0x10000EE0 = 0

theorem fr31 : ∀ i, i < 28 → frO.getD i 0 ≠ 31 := by decide

/-- One of the collector's words and a root are the same word or apart. -/
theorem Pd.apart [Oth] (hC : C.Alb) (hf : C.Fin) (hg : C.Pg) {c : Nat} (h : C.Pd c) {i : Nat} (hi : i < 40) {y : Nat} (h1 : c ≤ y) (h2 : y < c + 8) : ¬ Bw (C.ea i) y := fun q => by
  have r := hC.ok.rt c h.1
  have ne := h.2.1 i hi
  have a8 : ∀ {j}, j < 28 → (C.ea j).toNat % 8 = 0 := fun hj => (hC.ok.rt _ (hg.fr _ hj).1).1
  have l := hf.loc.tp i (by omega)
  have al : i < 29 → (C.ea i).toNat % 8 = 0 := fun hj => by
    by_cases c : i < 28
    · exact a8 c
    · have e : i = 28 := by omega
      subst e
      have b := a8 (j := 0) (by decide)
      have e0 : C.ea 0 = UInt64.ofNat C.sp + 64 := rfl
      have e1 : C.ea 28 = UInt64.ofNat C.sp + 16 := rfl
      rw [e0, UInt64.toNat_add, show (64 : UInt64).toNat = 64 from rfl] at b
      rw [e1, UInt64.toNat_add, show (16 : UInt64).toNat = 16 from rfl]; omega
  unfold Bw at q
  by_cases c' : i < 29
  · have := al c'; omega
  · have k := hf.kw i (by omega) (by omega) (by omega) (y - (C.ea i).toNat) (by omega)
    have a := an (a := (C.ea i).toNat) (i := y - (C.ea i).toNat) (by omega)
    rw [UInt64.ofNat_toNat] at a
    rw [a, show (C.ea i).toNat + (y - (C.ea i).toNat) = c + (y - c) by omega] at k
    exact (r.2.2 (y - c) (by omega)).2.2.1 k

theorem Ended.swept [Oth] (he : Ended C L S p M1) (T : Ret C p M1 m) (E : Ent C m0 t) (hC : C.Alb) (hf : C.Fin) (hg : C.Pg) : Swept C m0 m (mvL C.G C.M0 L) (qL L) p := by
  have out : ∀ a, (∀ i, i < 40 → ¬ Bw (C.ea i) a) → C.M0 a = m0.mem a := E.em.fr
  have hP : Hp C.G m0.mem C.M0 := fun a h => (out a fun i hi q => h.elim (ea_nh hC hf hg hi q) (hf.off i (by omega) a q)).symm
  have fr : ∀ i, i < 28 → C.r (C.ea i) = m0.reg (frO.getD i 0) := fun i hi => by
    refine (E.em.v i (by omega)).trans ?_
    unfold Rcx.ev; rw [ite_eq_left hi]; unfold A64proof.A.rs; rw [ite_eq_right (fr31 i hi)]
  have pd : ∀ c, C.Pd c → C.r (UInt64.ofNat c) = read64 m0.mem (UInt64.ofNat c) := fun c h =>
    rd_agree (Nat.le_of_lt (hC.ok.rt c h.1).2.1) fun b h1 h2 => out b fun i hi => Pd.apart hC hf hg h hi h1 h2
  have rg : ∀ i, i < 28 → m.reg (frO.getD i 0) = mvL C.G C.M0 L (m0.reg (frO.getD i 0)) := fun i hi => by
    have r := (he.rt _ (hg.fr i hi).1 (hg.fr i hi).2).mv he.inv
    rw [UInt64.ofNat_toNat] at r
    rw [T.reg i hi, r, fr i hi]
  have fx := T.fx.trans E.fx.symm
  obtain ⟨V, em, -, -, v30, v32, v33, -⟩ := T.em
  refine ⟨he.moved (T.rh hC hf hg) hC hf hP fun w h => ?_, rg, fun c h => ?_, fun a h1 h2 h3 h4 h5 => ?_, T.x18.trans E.x18.symm, T.sp.trans E.sp.symm, ⟨congrArg Prod.fst fx, congrArg Prod.snd fx⟩, ?_, T.x24, T.x25, (em.v 32 (by decide)).trans v32, (em.v 33 (by decide)).trans v33, (em.v 30 (by decide)).trans v30⟩
  · rcases h with ⟨i, hi, rfl⟩ | ⟨c, h1, rfl⟩
    · exact ⟨_, hg.fr i hi, by rw [UInt64.ofNat_toNat]; exact fr i hi⟩
    · exact ⟨c, ⟨h1.1, h1.2.2⟩, pd c h1⟩
  · have r := hC.ok.rt c h.1
    rw [← pd c h, ← (he.rt c h.1 h.2.2).mv he.inv]
    refine rd_agree (Nat.le_of_lt r.2.1) fun b h1 h2 => ?_
    have := r.2.2 (b - c) (by omega); rw [show c + (b - c) = b by omega] at this
    exact (T.off fun i hi => Pd.apart hC hf hg h hi h1 h2).trans (cl_out hC hf this.2.1)
  · rw [T.off h5, cl_out hC hf h2, he.rest a h1 h2 h3 h4, out a h5]
  · exact (T.pc.trans (T.reg 26 (by decide)).symm).trans (rg 26 (by decide))

/-- **A collection does what is asked of one**, from the call to the return.  The outside world is asked the time twice. -/
theorem coll_moved [Oth] [Oth.Nr] {κ : Nat → Ans} {l : List KEv} (E : Ent C m0 (κ l.length).ret) (hC : C.All) (hA : C.G.At C.M0) (hf : C.Fin) (hg : C.Pg) (h1 : C.EntC) (h2 : C.Code) (h3 : C.FinC)
    (hp : m0.pc = UInt64.ofNat (C.A + 4 * 1278)) (o : C.Oe := by exact .none) :
    RchK κ C.code C.base m0 l (fun m l' => (∃ N1 N2, l' = ⟨clkCall false, N2⟩ :: ⟨clkCall false, N1⟩ :: l) ∧ ∃ ρ q p, Swept C m0 m ρ q p) :=
  (coll_ok E hC hA hf h1 h2 h3 hp o).mono fun _ _ ⟨a, _, _, _, _, he, T⟩ => ⟨a, _, _, _, he.swept T E hC.toAlb hf hg⟩

theorem Ent.at_ (E : Ent C m0 t) (x : UInt64) : Ent C { m0 with pc := x } t :=
  ⟨⟨E.loc, E.em, E.sp, E.lt, E.x18, E.fx, E.who, E.cnt, E.sn, E.ft, E.old, E.lo, E.ts, E.hi, E.te, E.sb, E.pb, E.b, E.c⟩, E.own⟩
theorem Swept.at_ {ρ : UInt64 → UInt64} {q : Nat → Nat} {x : UInt64} (s : Swept C { m0 with pc := x } m ρ q p) : Swept C m0 m ρ q p := ⟨s.mv, s.reg, s.rt, s.rest, s.x18, s.sp, s.fx, s.pc, s.x24, s.x25, s.w40, s.w48, s.wEE⟩

/-- **`blr x28`**: from the collector's first word, as a heap check that finds no room calls it (`GcCheck.lean`). -/
theorem coll_callQ [Oth] [Oth.Nr] {κ : Nat → Ans} {l : List KEv} (E : Ent C m0 (κ l.length).ret) (hC : C.All) (hA : C.G.At C.M0) (hf : C.Fin) (hg : C.Pg) (h1 : C.EntC) (h2 : C.Code) (h3 : C.FinC)
    (h4 : 4 ≤ C.A) (h5 : fetch C.code C.base (C.A - 4) = some trampW) (hp : m0.pc = UInt64.ofNat (C.A - 4)) (o : C.Oe) :
    RchK κ C.code C.base m0 l (fun m l' => (∃ N1 N2, l' = ⟨clkCall false, N2⟩ :: ⟨clkCall false, N1⟩ :: l) ∧ ∃ ρ q p, Swept C m0 m ρ q p) := by
  have lt : C.A < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h2.s.top
  have pc0 : m0.pc.toNat = C.A - 4 := by rw [hp]; exact on (by omega)
  have st : mstep C.code C.base m0 = some { m0 with pc := m0.pc + UInt64.ofInt (4 * 1279) } := by
    have e : exec (.b 1279) m0 = { m0 with pc := m0.pc + UInt64.ofInt (4 * 1279) } := rfl
    unfold mstep; rw [pc0, h5]; simp only [tramp_dec]; rw [e]
  have go : Rch C.code C.base (fun m => m = { m0 with pc := m0.pc + UInt64.ofInt (4 * 1279) }) m0  := .one st (by
    have e : mtouch C.code C.base m0 = [] := by unfold mtouch; rw [pc0, h5]; simp only [Option.bind_some, tramp_dec]; rfl
    rw [e]; intro _ h; cases h) rfl (.inl Oth.Nr.r)
  refine go.kt.bind fun m1 l1 ⟨e, el⟩ => ?_
  subst e; subst el
  refine (coll_moved (E.at_ _) hC hA hf hg h1 h2 h3 ?_ o).mono fun m l' ⟨a, ρ, q, p, s⟩ => ⟨a, ρ, q, p, s.at_⟩
  show m0.pc + UInt64.ofInt (4 * 1279) = _
  rw [hp, show (4 * 1279 : Int) = ((5116 : Nat) : Int) by rfl, ofInt_nat, ← UInt64.ofNat_add]; congr 1; omega
/-- The same, no others being spoken of. -/
theorem coll_call {κ : Nat → Ans} {l : List KEv} (E : Ent C m0 (κ l.length).ret) (hC : C.All) (hA : C.G.At C.M0) (hf : C.Fin) (hg : C.Pg) (h1 : C.EntC) (h2 : C.Code) (h3 : C.FinC)
    (h4 : 4 ≤ C.A) (h5 : fetch C.code C.base (C.A - 4) = some trampW) (hp : m0.pc = UInt64.ofNat (C.A - 4)) :
    GoesK κ C.code C.base m0 l (fun m l' => (∃ N1 N2, l' = ⟨clkCall false, N2⟩ :: ⟨clkCall false, N1⟩ :: l) ∧ ∃ ρ q p, Swept C m0 m ρ q p) := (coll_callQ E hC hA hf hg h1 h2 h3 h4 h5 hp .none).go
end

/-! ## Room for what can be got at -/

/-- **There is room for the copies** of the objects that count (`Geo.live`): for all that there is, or for any of them.  What a root or an object that counts points to counts.
The roots have here what they have when the first one is looked at; that depends on the registers at the call and on what is in the stack below the caller's SP. -/
structure Rcx.Fits (C : Rcx) : Prop where
  room : (C.top - C.G.lo) + (C.G.lb - C.G.la) ≤ C.G.te - C.G.ts ∨
    ∀ l : List (Nat × Bool), l.Pairwise (fun a b => a.1 ≠ b.1) → (∀ a ∈ l, Sta C.G C.M0 a.1 a.2 ∧ C.G.live a.1) → (l.map fun a => szs C.M0 a.1 a.2).sum ≤ C.G.te - C.G.ts
  cls : ∀ x k i y j, Sta C.G C.M0 x k → C.G.live x → 8 * i < szs C.M0 x k → Sw C.M0 x k i → Isp C.G C.M0 (read64 C.M0 (UInt64.ofNat (x + 8 * i))) y j → C.G.live y
  lv : ∀ c, C.D c → ∀ x k, Isp C.G C.M0 (read64 C.M0 (UInt64.ofNat c)) x k → C.G.live x

theorem Rcx.Fits.wf {C : Rcx} (f : C.Fits) (h : Wf0 C.G C.M0 C.top) : Wf C.G C.M0 C.top := ⟨h.obj, h.dj, h.fw, h.clr, h.hi, f.room, h.lt, f.cls⟩
/-- If all objects count, and the other space holds as much as there is. -/
theorem Rcx.Fits.all {C : Rcx} (h : (C.top - C.G.lo) + (C.G.lb - C.G.la) ≤ C.G.te - C.G.ts) (lv : ∀ x, C.G.live x) : C.Fits := ⟨.inl h, fun _ _ _ y _ _ _ _ _ _ => lv y, fun _ _ y _ _ => lv y⟩

/-- The objects that can be got at from the roots. -/
def Rcx.Got (C : Rcx) (x : Nat) : Prop := ∃ w k, Reach C.G C.M0 (fun w => ∃ c, C.D c ∧ C.r (UInt64.ofNat c) = w) w ∧ Isp C.G C.M0 w x k
/-- The same collection, those alone counting for the room. -/
def Rcx.gt (C : Rcx) : Rcx := { C with G := { C.G with live := C.Got } }

/-- **A collection asks for room for the objects that can be got at**, and for no more: the space may be full. -/
theorem Rcx.gt_fits {C : Rcx}
    (room : ∀ l : List (Nat × Bool), l.Pairwise (fun a b => a.1 ≠ b.1) → (∀ a ∈ l, Sta C.G C.M0 a.1 a.2 ∧ C.Got a.1) → (l.map fun a => szs C.M0 a.1 a.2).sum ≤ C.G.te - C.G.ts) : C.gt.Fits where
  room := .inr fun l nd h => room l nd fun a ha => ⟨⟨(h a ha).1.al, (h a ha).1.src, (h a ha).1.start, (h a ha).1.kind⟩, (h a ha).2⟩
  cls x k i y j s := fun ⟨w, k', r, q⟩ h1 h2 p => by
    have e : k' = k := q.kind.symm.trans s.kind
    subst e
    exact ⟨_, j, .wd r q (i := i) h1 h2, ⟨p.eq, p.al, p.src, p.start, p.kind⟩⟩
  lv c h x k q := ⟨_, k, .kn ⟨c, h, rfl⟩, ⟨q.eq, q.al, q.src, q.start, q.kind⟩⟩
/-- They count, whatever else does. -/
theorem Rcx.Fits.got {C : Rcx} (f : C.Fits) {x : Nat} (h : C.Got x) : C.G.live x := by
  obtain ⟨w, k, r, q⟩ := h
  induction r generalizing x k with
  | kn h => obtain ⟨c, hc, rfl⟩ := h; exact f.lv c hc x k q
  | @wd w y j i r p h1 h2 ih => exact f.cls y j i x k ⟨p.al, p.src, p.start, p.kind⟩ (ih j p) h1 h2 q
end A64proof.Gcr
