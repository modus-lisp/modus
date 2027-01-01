import A64proof.Proofs.CollGeo
import A64proof.CollLoop
import A64proof.Proofs.CollStep

/-!
# The scan loop's pieces, run

One lemma for each piece between two places of the loop: `lp_top` (is there more, is it a cons), `lp_size` and `lp_kind` (the size; plain bytes?), `lp_word` (a word
of an object), `lp_car`, `lp_cdr`; and `lp_call`: a word is looked at by `scan_word`.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- The registers the loop leaves alone: `kl` but x23, x24, x26. -/
def kj : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 18, 19, 20, 22, 25, 27, 28, 29, 31]
def Kj (R R' : Nat → UInt64) : Prop := ∀ p ∈ kj, R' p = R p
theorem Kj.trans {R R' R'' : Nat → UInt64} (h : Kj R R') (h' : Kj R' R'') : Kj R R'' := fun p hp => (h' p hp).trans (h p hp)
theorem Kj.refl (R : Nat → UInt64) : Kj R R := fun _ _ => rfl
theorem Rg.kj {G : Geo} {R R' : Nat → UInt64} (h : Rg G R) (k : Kj R R') : Rg G R' := by
  have g : ∀ p, p ∈ Gcr.kj → R' p = R p := k
  exact ⟨by rw [g 2 (by decide)]; exact h.r2, by rw [g 3 (by decide)]; exact h.r3, by rw [g 5 (by decide)]; exact h.r5, by rw [g 6 (by decide)]; exact h.r6, by rw [g 8 (by decide)]; exact h.r8,
    by rw [g 7 (by decide)]; exact h.c, by rw [g 19 (by decide)]; exact h.lo, by rw [g 20 (by decide)]; exact h.hi, by rw [g 22 (by decide)]; exact h.ts,
    by rw [g 22 (by decide), g 25 (by decide)]; exact h.te, by rw [g 27 (by decide)]; exact h.pb, by rw [g 28 (by decide)]; exact h.b⟩

/-- The runs from an object's first word on.  The code that goes through a stopped thread's objects has the same. -/
def lpRuns : List (List Nat × Nat × List Bool) :=
  [([46], 21, [true]), ([46], 21, [false, true]), ([46], 21, [false, false, true]), ([46], 21, [false, false, false, true]), ([46], 21, [false, false, false, false, true]), ([46], 21, [false, false, false, false, false])] ++
  ((List.range 14).flatMap fun i => [([48 + 2 * i, 84], 46 + 2 * i, [true]), ([48 + 2 * i, 84], 46 + 2 * i, [false])]) ++
  [([84, 82, 81], 74, [true]), ([84, 82, 81], 74, [false, true]), ([84, 82, 81], 74, [false, false]), ([74], 82, []), ([92, 91], 86, [true]), ([92, 91], 86, [false]), ([98, 97], 92, [true]), ([98, 97], 92, [false])]
/-- The code runs as the scan loop does there. -/
def Like (T : List I) : Prop := ∀ r ∈ lpRuns, Cs.goes T r.1 r.2.1 Cs.c0 r.2.2 = Cs.goes loopT r.1 r.2.1 Cs.c0 r.2.2 ∧ Cs.goesT T r.1 r.2.1 Cs.c0 r.2.2 = Cs.goesT loopT r.1 r.2.1 Cs.c0 r.2.2
theorem Like.loop : Like loopT := fun _ _ => ⟨rfl, rfl⟩
theorem Like.go {T : List I} (h : Like T) {st : List Nat} {pc : Nat} {or : List Bool} {x : Nat × Cs × List Cn} (hx : Cs.goes loopT st pc Cs.c0 or = x) (hm : (st, pc, or) ∈ lpRuns) : Cs.goes T st pc Cs.c0 or = x := (h _ hm).1.trans hx
theorem Like.goT {T : List I} (h : Like T) {st : List Nat} {pc : Nat} {or : List Bool} {x : List (Ex × Nat)} (hx : Cs.goesT loopT st pc Cs.c0 or = x) (hm : (st, pc, or) ∈ lpRuns) : Cs.goesT T st pc Cs.c0 or = x := (h _ hm).2.trans hx

section
variable {code : List UInt32} {base B : Nat} {z : Fx} {M : Nat → UInt8} {R : Nat → UInt64} {m : A64proof.A} {G : Geo}

variable [Oth]

theorem segL {W : List UInt32} {T : List I} {stop : List Nat} {pc pc' : Nat} {s' : Cs} {or : List Bool} {cs : List Cn} {l : List (Ex × Nat)} (hg : Cs.goes T stop pc Cs.c0 or = (pc', s', cs)) (hl : Cs.goesT T stop pc Cs.c0 or = l) (hT : RtAt code base B W T)
    (hr : Rg G R) (H : Pt B z pc M R m) (hcs : ∀ c ∈ cs, c.holds (Vl.at B z M R)) (ho : OffE Oth.D (Vl.at B z M R) l)
    (hw : OffE Oth.R (Vl.at B z M R) s'.m.adr := by exact off_nil) :
    Rch code base (Pt B z pc' (s'.m.mm (Vl.at B z M R)) (fun i => (s'.gs i).w (Vl.at B z M R))) m := segQ hg hl hT rfl rfl rfl (c0_ok hr) H hcs ho hw

omit [Oth] in
/-- Registers with the same symbol are the same. -/
theorem sj (hr : Rg G R) {s' : Cs} (l : List Nat) (h : ∀ p ∈ kj ++ l, s'.gs p = Cs.c0.gs p ∧ p < 32) :
    Kj R (fun i => (s'.gs i).w (Vl.at B z M R)) ∧ ∀ p ∈ l, (s'.gs p).w (Vl.at B z M R) = R p :=
  ⟨fun p hp => by have := h p (List.mem_append_left _ hp); show (s'.gs p).w _ = _; rw [this.1]; exact c0_ok hr p this.2,
   fun p hp => by have := h p (List.mem_append_right _ hp); rw [this.1]; exact c0_ok hr p this.2⟩

/-- **More copies?  A cons?** -/
theorem lp_top (hT : RtAt code base B loopW loopT) (ho : G.Ok) (hr : Rg G R) (H : Pt B z 9 M R m) {c p : Nat} (h26 : (R 26).toNat = c) (h21 : (R 21).toNat = p) (hc : c < p → G.H c) (dI : ∀ k y, G.H y → ¬ Oth.D (G.base k + gr G.pb y / 8)) :
    Rch code base (fun m' => ∃ R', Kj R R' ∧ R' 26 = R 26 ∧ R' 21 = R 21 ∧ Pt B z (if c < p then if bitAt M G.c G.pb c then 86 else 21 else 100) M R' m') m := by
  have q0 := fun t h => q_lt (ρ := Vl.at B z M R) (a := .x 26) (b := .x 21) (t := t) h26 h21 h
  by_cases l : c < p
  · rw [ite_eq_left l]
    have cx := ho.cov c (hc l)
    have ga := gr_lt (B := G.toBm) cx.1 cx.2
    have bc := ho.bm.c
    have e := gb_read (M := M) (rb := R 7) h26 hr.pb hr.c cx.1 (by omega)
    have oc : OffE Oth.D (Vl.at B z M R) [(.add (.x 7) (.shr (.sub (.x 26) (.x 27)) 7), 1)] :=
      off_in (a := G.c + gr G.pb c / 8) ((congrArg UInt64.toNat (gb_addr h26 hr.pb hr.c cx.1 (by omega))).trans (on (by omega))) (by omega)
        (fun y a b => by rw [show y = G.c + gr G.pb c / 8 by omega]; exact dI true c (hc l)) off_nil
    have qb : ∀ t, (!bitAt M G.c G.pb c) = t →
        (Cn.q (.eq (.and (.ld (.mem 0) (.add (.x 7) (.shr (.sub (.x 26) (.x 27)) 7)) 1) (.shv (.k 1) (.and (.shr (.sub (.x 26) (.x 27)) 4) (.k 7)))) (.k 0)) t).holds (Vl.at B z M R) := fun t ht => e.trans ht
    cases b : bitAt M G.c G.pb c with
    | true =>
      refine (segL lpC lpCT hT hr H (al_mem (q0 _ (decide_eq_true l)) (al_mem (qb _ (by rw [b]; rfl)) nofun)) oc).mono fun m' h' => ?_
      have k := sj (B := B) (z := z) (M := M) hr (s' := (goes_lit% Cs.goes loopT [100, 21, 86] 9 Cs.c0 [false, true]).2.1) [26, 21] (by decide)
      exact ⟨_, k.1, k.2 26 (by decide), k.2 21 (by decide), h'⟩
    | false =>
      refine (segL lpO lpOT hT hr H (al_mem (q0 _ (decide_eq_true l)) (al_mem (qb _ (by rw [b]; rfl)) nofun)) oc).mono fun m' h' => ?_
      have k := sj (B := B) (z := z) (M := M) hr (s' := (goes_lit% Cs.goes loopT [100, 21, 86] 9 Cs.c0 [false, false]).2.1) [26, 21] (by decide)
      exact ⟨_, k.1, k.2 26 (by decide), k.2 21 (by decide), h'⟩
  · rw [ite_eq_right l]
    refine (segL lpE lpET hT hr H (al_mem (q0 _ (decide_eq_false l)) nofun) off_nil).mono fun m' h' => ?_
    have k := sj (B := B) (z := z) (M := M) hr (s' := (goes_lit% Cs.goes loopT [100, 21, 86] 9 Cs.c0 [true]).2.1) [26, 21] (by decide)
    exact ⟨_, k.1, k.2 26 (by decide), k.2 21 (by decide), h'⟩

/-- **The object's size**: x24 is the next object, x23 the third word, x26 the end of the words. -/
theorem lp_size {W : List UInt32} {T : List I} (hL : Like T) (hT : RtAt code base B W T) (hr : Rg G R) (H : Pt B z 21 M R m) {c h : Nat} (h26 : (R 26).toNat = c) (hh : (read64 M (UInt64.ofNat c)).toNat = h)
    (hn' : c + osz false h < 2 ^ 64) (dc : ∀ y, c ≤ y → y < c + 8 → ¬ Oth.D y) :
    Rch code base (fun m' => ∃ R', Kj R R' ∧ R' 21 = R 21 ∧ (R' 14).toNat = h % 256 ∧ (R' 23).toNat = c + 16 ∧ (R' 24).toNat = c + osz false h ∧ (c + 16 + 8 * (h / 256) < 2 ^ 64 → (R' 26).toNat = c + 16 + 8 * (h / 256)) ∧ Pt B z 46 M R' m') m := by
  have hl := u64 (read64 M (UInt64.ofNat c)); rw [hh] at hl
  have ld : (readZ M (R 26) 8).toNat = h := by rw [readZ_8, of_n h26, hh]
  have t9 : ((Ex.shr (.shl (.ld (.mem 0) (.x 26) 8) 56) 56).w (Vl.at B z M R)).toNat = h % 256 := by
    show ((readZ M (R 26) 8 <<< (56 : UInt64)) >>> (56 : UInt64)).toNat = _
    rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, show (56 : UInt64).toNat % 64 = 56 from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, ld]; omega
  have e8 : (readZ M (R 26) 8 >>> (8 : UInt64)).toNat = h / 256 := by rw [UInt64.toNat_shiftRight, show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftRight_eq_div_pow, ld]
  have s2 : ((readZ M (R 26) 8 >>> (8 : UInt64)) <<< (2 : UInt64)).toNat = 4 * (h / 256) := by
    rw [UInt64.toNat_shiftLeft, e8, show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftLeft_eq]; omega
  have s3 : ((readZ M (R 26) 8 >>> (8 : UInt64)) <<< (3 : UInt64)).toNat = 8 * (h / 256) := by
    rw [UInt64.toNat_shiftLeft, e8, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq]; omega
  have r1 := rnd _ e8 (by omega)
  have r2 := rnd _ s2 (by omega)
  have r3 := rnd _ s3 (by omega)
  have o16 : 16 ≤ osz false h := by unfold osz; rw [ite_eq_right (by decide)]; repeat (first | omega | split)
  have o : OffE Oth.D (Vl.at B z M R) [(.x 26, 8)] := off_in h26 (by omega) dc off_nil
  have a23 : (R 26 + 16).toNat = c + 16 := addN (b := 16) h26 rfl (by omega)
  have a26 : c + 16 + 8 * (h / 256) < 2 ^ 64 → (R 26 + 16 + (readZ M (R 26) 8 >>> (8 : UInt64)) <<< (3 : UInt64)).toNat = c + 16 + 8 * (h / 256) := addN a23 s3
  have t1 : ∀ {v : UInt64}, h % 256 = v.toNat → (Cn.q (.eq (.shr (.shl (.ld (.mem 0) (.x 26) 8) 56) 56) (.k v)) true).holds (Vl.at B z M R) := fun e => q_eq t9 rfl (decide_eq_true e)
  have f1 : ∀ {v : UInt64}, ¬ h % 256 = v.toNat → (Cn.q (.eq (.shr (.shl (.ld (.mem 0) (.x 26) 8) 56) 56) (.k v)) false).holds (Vl.at B z M R) := fun e => q_eq t9 rfl (decide_eq_false e)
  unfold osz at hn' ⊢; rw [ite_eq_right (by decide)] at hn' ⊢
  by_cases c1 : h % 256 = 17
  · rw [ite_eq_left (.inl c1)] at hn' ⊢
    refine (segL (hL.go lpS0 (by decide)) (hL.goT lpS0T (by decide)) hT hr H (al_mem (t1 c1) nofun) o).mono fun m' h' => ?_
    have k := sj (B := B) (z := z) (M := M) hr (s' := (goes_lit% Cs.goes loopT [46] 21 Cs.c0 [true]).2.1) [21] (by decide)
    exact ⟨_, k.1, k.2 21 (by decide), t9, a23, addN h26 r1 hn', a26, h'⟩
  by_cases c2 : h % 256 = 19
  · rw [ite_eq_left (.inr c2)] at hn' ⊢
    refine (segL (hL.go lpS1 (by decide)) (hL.goT lpS1T (by decide)) hT hr H (al_mem (f1 c1) (al_mem (t1 c2) nofun)) o).mono fun m' h' => ?_
    have k := sj (B := B) (z := z) (M := M) hr (s' := (goes_lit% Cs.goes loopT [46] 21 Cs.c0 [false, true]).2.1) [21] (by decide)
    exact ⟨_, k.1, k.2 21 (by decide), t9, a23, addN h26 r1 hn', a26, h'⟩
  rw [ite_eq_right (by omega)] at hn' ⊢
  by_cases c3 : h % 256 = 18
  · rw [ite_eq_left (.inl c3)] at hn' ⊢
    refine (segL (hL.go lpS2 (by decide)) (hL.goT lpS2T (by decide)) hT hr H (al_mem (f1 c1) (al_mem (f1 c2) (al_mem (t1 c3) nofun))) o).mono fun m' h' => ?_
    have k := sj (B := B) (z := z) (M := M) hr (s' := (goes_lit% Cs.goes loopT [46] 21 Cs.c0 [false, false, true]).2.1) [21] (by decide)
    exact ⟨_, k.1, k.2 21 (by decide), t9, a23, addN h26 r2 hn', a26, h'⟩
  by_cases c4 : h % 256 = 21
  · rw [ite_eq_left (.inr (.inl c4))] at hn' ⊢
    refine (segL (hL.go lpS3 (by decide)) (hL.goT lpS3T (by decide)) hT hr H (al_mem (f1 c1) (al_mem (f1 c2) (al_mem (f1 c3) (al_mem (t1 c4) nofun)))) o).mono fun m' h' => ?_
    have k := sj (B := B) (z := z) (M := M) hr (s' := (goes_lit% Cs.goes loopT [46] 21 Cs.c0 [false, false, false, true]).2.1) [21] (by decide)
    exact ⟨_, k.1, k.2 21 (by decide), t9, a23, addN h26 r2 hn', a26, h'⟩
  by_cases c5 : h % 256 = 23
  · rw [ite_eq_left (.inr (.inr c5))] at hn' ⊢
    refine (segL (hL.go lpS4 (by decide)) (hL.goT lpS4T (by decide)) hT hr H (al_mem (f1 c1) (al_mem (f1 c2) (al_mem (f1 c3) (al_mem (f1 c4) (al_mem (t1 c5) nofun))))) o).mono fun m' h' => ?_
    have k := sj (B := B) (z := z) (M := M) hr (s' := (goes_lit% Cs.goes loopT [46] 21 Cs.c0 [false, false, false, false, true]).2.1) [21] (by decide)
    exact ⟨_, k.1, k.2 21 (by decide), t9, a23, addN h26 r2 hn', a26, h'⟩
  rw [ite_eq_right (by omega)] at hn' ⊢
  refine (segL (hL.go lpS5 (by decide)) (hL.goT lpS5T (by decide)) hT hr H (al_mem (f1 c1) (al_mem (f1 c2) (al_mem (f1 c3) (al_mem (f1 c4) (al_mem (f1 c5) nofun))))) o).mono fun m' h' => ?_
  have k := sj (B := B) (z := z) (M := M) hr (s' := (goes_lit% Cs.goes loopT [46] 21 Cs.c0 [false, false, false, false, false]).2.1) [21] (by decide)
  exact ⟨_, k.1, k.2 21 (by decide), t9, a23, addN h26 r3 hn', a26, h'⟩

/-- One comparison of the type. -/
theorem lk {W : List UInt32} {T : List I} (hT : RtAt code base B W T) (hr : Rg G R) {pc : Nat} {v : UInt64} {st : List Nat}
    (a : Cs.goes T st pc Cs.c0 [true] = (84, { Cs.c0 with fl := some (.cmp (.x 14) (.k v)) }, [.q (.eq (.x 14) (.k v)) true]))
    (b : Cs.goes T st pc Cs.c0 [false] = (pc + 2, { Cs.c0 with fl := some (.cmp (.x 14) (.k v)) }, [.q (.eq (.x 14) (.k v)) false])) (aT : Cs.goesT T st pc Cs.c0 [true] = []) (bT : Cs.goesT T st pc Cs.c0 [false] = []) (H : Pt B z pc M R m) :
    Rch code base (Pt B z (if (R 14).toNat = v.toNat then 84 else pc + 2) M R) m := by
  have back : ∀ {pc' m'}, Pt B z pc' M (fun i => (Cs.c0.gs i).w (Vl.at B z M R)) m' → Pt B z pc' M R m' := fun h => ⟨h.pc, fun i hi => (h.reg i hi).trans (c0_ok hr i hi), h.mem, h.fx⟩
  by_cases e : (R 14).toNat = v.toNat
  · rw [ite_eq_left e]; exact (segL a aT hT hr H (al_mem (q_eq rfl rfl (decide_eq_true e)) nofun) off_nil).mono fun m' h' => back h'
  · rw [ite_eq_right e]; exact (segL b bT hT hr H (al_mem (q_eq rfl rfl (decide_eq_false e)) nofun) off_nil).mono fun m' h' => back h'

/-- **Plain bytes?** -/
theorem lp_kind {W : List UInt32} {T : List I} (hL : Like T) (hT : RtAt code base B W T) (hr : Rg G R) (H : Pt B z 46 M R m) {t : Nat} (h14 : (R 14).toNat = t) : Rch code base (Pt B z (if t ∈ leafs then 84 else 74) M R) m := by
  have go : ∀ {pc : Nat} {v : UInt64} {l : List Nat} {m : A64proof.A}, Rch code base (Pt B z (if (R 14).toNat = v.toNat then 84 else pc + 2) M R) m →
      (∀ m, Pt B z (pc + 2) M R m → Rch code base (Pt B z (if t ∈ l then 84 else 74) M R) m) → Rch code base (Pt B z (if t ∈ v.toNat :: l then 84 else 74) M R) m := by
    intro pc v l m h f
    rw [h14] at h
    by_cases e : t = v.toNat
    · rw [ite_eq_left e] at h; rw [ite_eq_left (by rw [e]; exact .head _)]; exact h
    · rw [ite_eq_right e] at h
      refine h.trans fun m' h' => (f m' h').mono fun m2 h2 => ?_
      have : (t ∈ v.toNat :: l) ↔ t ∈ l := by rw [List.mem_cons]; exact ⟨fun q => q.resolve_left e, .inr⟩
      simp only [this]; exact h2
  refine go (v := 16) (lk hT hr (st := [48, 84]) (hL.go (by kernel_rfl) (by decide)) (hL.go (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) H) fun _ H => ?_
  refine go (v := 17) (lk hT hr (st := [50, 84]) (hL.go (by kernel_rfl) (by decide)) (hL.go (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) H) fun _ H => ?_
  refine go (v := 18) (lk hT hr (st := [52, 84]) (hL.go (by kernel_rfl) (by decide)) (hL.go (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) H) fun _ H => ?_
  refine go (v := 19) (lk hT hr (st := [54, 84]) (hL.go (by kernel_rfl) (by decide)) (hL.go (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) H) fun _ H => ?_
  refine go (v := 20) (lk hT hr (st := [56, 84]) (hL.go (by kernel_rfl) (by decide)) (hL.go (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) H) fun _ H => ?_
  refine go (v := 21) (lk hT hr (st := [58, 84]) (hL.go (by kernel_rfl) (by decide)) (hL.go (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) H) fun _ H => ?_
  refine go (v := 22) (lk hT hr (st := [60, 84]) (hL.go (by kernel_rfl) (by decide)) (hL.go (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) H) fun _ H => ?_
  refine go (v := 23) (lk hT hr (st := [62, 84]) (hL.go (by kernel_rfl) (by decide)) (hL.go (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) H) fun _ H => ?_
  refine go (v := 24) (lk hT hr (st := [64, 84]) (hL.go (by kernel_rfl) (by decide)) (hL.go (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) H) fun _ H => ?_
  refine go (v := 49) (lk hT hr (st := [66, 84]) (hL.go (by kernel_rfl) (by decide)) (hL.go (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) H) fun _ H => ?_
  refine go (v := 96) (lk hT hr (st := [68, 84]) (hL.go (by kernel_rfl) (by decide)) (hL.go (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) H) fun _ H => ?_
  refine go (v := 100) (lk hT hr (st := [70, 84]) (hL.go (by kernel_rfl) (by decide)) (hL.go (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) H) fun _ H => ?_
  refine go (v := 101) (lk hT hr (st := [72, 84]) (hL.go (by kernel_rfl) (by decide)) (hL.go (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) H) fun _ H => ?_
  refine go (v := 102) (l := []) (lk hT hr (st := [74, 84]) (hL.go (by kernel_rfl) (by decide)) (hL.go (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) (hL.goT (by kernel_rfl) (by decide)) H) fun _ H => ?_
  exact .done H
end
end A64proof.Gcr
