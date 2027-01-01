import A64proof.Proofs.CollStopRs

/-!
# The objects of a stopped thread

A thread allocates from a piece that has been carved out of the first one's space.  What is in it stays where it is, but may point to what is moved; so the collector goes through its objects, one after the
other, and looks at the same words of them as at those of a copy (`Se`).  `Rcx.Wlk`: the piece is filled with objects.  `Os.walk`: from the first to the end.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- **From `a` to `e` there are the objects `L`**, one after the other, which stay where they are. -/
structure Rcx.Wlk [_root_.A64proof.Gcr.Oth] (C : Rcx) (a : Nat) (L : List Ob) (e : Nat) : Prop where
  lay : Lay a L e
  al : a % 16 = 0
  lt : e < 2 ^ 64
  cv : ∀ o ∈ L, C.G.pb ≤ o.q ∧ o.q < C.G.pe ∧ ¬ (C.G.ts ≤ o.q ∧ o.q < C.G.te)
  ob : ∀ o ∈ L, o.x = o.q ∧ o.n = szs C.M0 o.q o.k ∧ bitAt C.M0 C.G.c C.G.pb o.q = o.k
  /-- their first words are no roots -/
  hd : ∀ o ∈ L, o.k = false → C.Kw (UInt64.ofNat o.q)
  /-- the bytes that say which of them are conses are none of the others' -/
  om : ∀ o ∈ L, ¬ Oth.D (C.G.base true + gr C.G.pb o.q / 8) := by exact fun _ _ => id
/-- Their words that are looked at. -/
def Rcx.RO (C : Rcx) (L : List Ob) (c : Nat) : Prop := ∃ o ∈ L, ∃ i, 8 * i < o.n ∧ Se C.M0 o i ∧ c = o.q + 8 * i

/-- The code of such a walk, `n` words after `scan_word`: that of the scan loop, from word 11 on. -/
structure WkT (T : List I) (n : Nat) : Prop where
  like : Like T
  b81 : T[81]? = some (.bl (-(n + 81 : Nat)))
  b91 : T[91]? = some (.bl (-(n + 91 : Nat)))
  b97 : T[97]? = some (.bl (-(n + 97 : Nat)))
  w : ∀ r ∈ ([([100, 21, 86], 8, [true]), ([100, 21, 86], 8, [false, true]), ([100, 21, 86], 8, [false, false]), ([8], 84, []), ([8], 98, [])] : List (List Nat × Nat × List Bool)),
    Cs.goes T r.1 r.2.1 Cs.c0 r.2.2 = Cs.goes wkAT r.1 r.2.1 Cs.c0 r.2.2 ∧ Cs.goesT T r.1 r.2.1 Cs.c0 r.2.2 = Cs.goesT wkAT r.1 r.2.1 Cs.c0 r.2.2
theorem WkT.go {T : List I} {n : Nat} (h : WkT T n) {st : List Nat} {pc : Nat} {or : List Bool} {x : Nat × Cs × List Cn} (hx : Cs.goes wkAT st pc Cs.c0 or = x)
    (hm : (st, pc, or) ∈ ([([100, 21, 86], 8, [true]), ([100, 21, 86], 8, [false, true]), ([100, 21, 86], 8, [false, false]), ([8], 84, []), ([8], 98, [])] : List (List Nat × Nat × List Bool))) :
    Cs.goes T st pc Cs.c0 or = x := (h.w _ hm).1.trans hx
theorem WkT.goT {T : List I} {n : Nat} (h : WkT T n) {st : List Nat} {pc : Nat} {or : List Bool} {x : List (Ex × Nat)} (hx : Cs.goesT wkAT st pc Cs.c0 or = x)
    (hm : (st, pc, or) ∈ ([([100, 21, 86], 8, [true]), ([100, 21, 86], 8, [false, true]), ([100, 21, 86], 8, [false, false]), ([8], 84, []), ([8], 98, [])] : List (List Nat × Nat × List Bool))) :
    Cs.goesT T st pc Cs.c0 or = x := (h.w _ hm).2.trans hx
set_option maxRecDepth 100000 in
theorem wkA : WkT wkAT 1921 := ⟨(by unfold Like; decide +kernel), by kernel_rfl, by kernel_rfl, by kernel_rfl, fun _ _ => ⟨rfl, rfl⟩⟩
set_option maxRecDepth 100000 in
theorem wkB : WkT wkBT 2026 := ⟨(by unfold Like; decide +kernel), by kernel_rfl, by kernel_rfl, by kernel_rfl, by decide +kernel⟩

section
variable {C : Rcx} {T : Nat → Prop} {B pc p n : Nat} {R R' : Nat → UInt64} {m m' : A64proof.A} {W : List UInt32} {t : List I} {V : Nat → UInt64}
variable [Oth]

/-- A root is touched. -/
theorem Rcx.Ok.offD (ho : C.Ok) {ρ : Vl} {e : Ex} {c : Nat} {l : List (Ex × Nat)} (hd : C.D c) (he : (e.w ρ).toNat = c) (h' : OffE Oth.D ρ l) : OffE Oth.D ρ ((e, 8) :: l) :=
  off_in he (Nat.le_of_lt (ho.rt c hd).2.1) (fun y a b => by have := ho.oD c hd (y - c) (by omega); rwa [show c + (y - c) = y by omega] at this) h'

/-- Only registers have changed, and none of those that the loop leaves alone. -/
theorem Os.to {pc' : Nat} (h : Os C V T B pc R m) (k : Kj R R') (e : R' 21 = R 21) (H : Pt B C.z pc' m.mem R' m') : Os C V T B pc' R' m' := by
  have em : m'.mem = m.mem := H.mem
  obtain ⟨L, p, hR, hp⟩ := h.rs
  exact ⟨⟨⟨L, p, by rw [em]; exact hR, by rw [e]; exact hp⟩, by rw [em]; exact ⟨h.cx.tab, h.cx.ok, h.cx.rg.kj k, h.cx.mem, h.cx.stk, h.cx.dj⟩, by rw [k 31 (by decide)]; exact h.hsp, by rw [k 18 (by decide)]; exact h.r18, H.me⟩, by rw [em]; exact h.w⟩

/-- A word whose low three bits are not 001 need not be looked at. -/
theorem Os.pass (h : Os C V T B pc R m) {c : Nat} (hl : ¬ (read64 m.mem (UInt64.ofNat c)).toNat % 8 = 1) : Os C V (fun a => T a ∨ a = c) B pc R m := by
  obtain ⟨L, p, hR, hp⟩ := h.rs
  refine ⟨⟨⟨L, p, ⟨hR.inv, hR.rest, fun d hd hn => ⟨fun q => q.elim (hR.rt d hd hn).1 fun e => ?_, (hR.rt d hd hn).2⟩⟩, hp⟩, h.cx, h.hsp, h.r18, h.pt⟩, h.w⟩
  subst e
  rcases (hR.rt d hd hn).2 with e | e
  · refine .inl ⟨fun x k q => ?_, e⟩
    have a := q.eq; have b := q.al
    rw [← e] at a; rw [a] at hl
    cases k <;> simp only [tg, Bool.false_eq_true, ite_false, ite_true] at hl <;> omega
  · exact e

/-- The mark of a cons is as it was, where nothing is copied to. -/
theorem Os.mark (ho : C.Ok) (h : Os C V T B pc R m) {x : Nat} (h16 : x % 16 = 0) (h1 : C.G.pb ≤ x) (h2 : x < C.G.pe) (h3 : ¬ (C.G.ts ≤ x ∧ x < C.G.te)) : bitAt m.mem C.G.c C.G.pb x = bitAt C.M0 C.G.c C.G.pb x := by
  obtain ⟨L, p, hR, -⟩ := h.rs
  have e : bitAt m.mem C.G.c C.G.pb x = _ := hR.inv.bit true x h1 h2
  rw [e, List.any_eq_false.mpr, Bool.or_false]; rfl
  intro o hl q
  rw [Bool.and_eq_true] at q
  have f := (hR.inv.facts ho.ok).2.1 o hl
  have pt := hR.inv.pte ho.wf ho.ok
  have := gr_inj ho.ok f.1 h16 (ho.ok.cov o.q (.inr (.inl ⟨by omega, by omega⟩))).1 h1 (of_decide_eq_true q.2)
  omega

/-- **A word at `c` is looked at**, or passed over. -/
theorem Os.look (hW : C.Wok) (h : Os C V T B pc R m) (hT : RtAt C.code C.base B W t) (hB : B = C.A + 4 * n) {q c : Nat} (hi : t[q]? = some (.bl (-(n + q : Nat)))) (hd : C.D c ∧ ¬ C.W c)
    (run : Rch C.code C.base (fun m' => ∃ R', (∀ r ∈ [23, 24, 26], R' r = R r) ∧ (((read64 m.mem (UInt64.ofNat c)).toNat % 8 = 1 ∧ (R' 9).toNat = c ∧ Os C V T B q R' m') ∨
      (¬ (read64 m.mem (UInt64.ofNat c)).toNat % 8 = 1 ∧ Os C V T B (q + 1) R' m' ∧ m'.mem = m.mem))) m) :
    Rch C.code C.base (fun m' => ∃ R', Os C V (fun a => T a ∨ a = c) B (q + 1) R' m' ∧ ∀ r ∈ [23, 24, 26], R' r = R r) m := by
  refine run.trans fun m1 ⟨R1, k, H⟩ => ?_
  rcases H with ⟨-, h9, H⟩ | ⟨l, H, e⟩
  · exact (H.scan hW hT hB hi h9 hd).mono fun m2 ⟨R2, h2, k2⟩ => ⟨R2, h2, fun r hr => (k2.kp r (by revert r; decide)).trans (k r hr)⟩
  · exact .done ⟨R1, H.pass (by rw [e]; exact l), k⟩

theorem Os.words (hW : C.Wok) (hw : WkT t n) (hT : RtAt C.code C.base B W t) (hB : B = C.A + 4 * n) {s g : Nat} (hd : ∀ i, 2 ≤ i → i < 2 + g → C.D (s + 8 * i) ∧ ¬ C.W (s + 8 * i)) :
    ∀ (j i : Nat) (T : Nat → Prop) (R : Nat → UInt64) (m : A64proof.A), Os C V T B 74 R m → 2 ≤ i → i + j = 2 + g → (R 23).toNat = s + 8 * i → (R 26).toNat = s + 8 * (2 + g) → (∀ k, 2 ≤ k → k < i → T (s + 8 * k)) →
    Rch C.code C.base (fun m' => ∃ R', Os C V (fun c => T c ∨ ∃ k, 2 ≤ k ∧ k < 2 + g ∧ c = s + 8 * k) B 84 R' m' ∧ R' 24 = R 24) m
  | 0, i, T, R, m, h, h2, hj, a23, a26, ht => by
    refine (h.runQ (hw.like.go lpW0 (by decide)) (hw.like.goT lpW0T (by decide)) hT (by decide) (al_mem (q_lt a23 a26 (decide_eq_false (by omega))) nofun) off_nil).mono fun m1 h1 => ⟨_, h1.mono fun c q => q.elim id ?_, rfl⟩
    rintro ⟨k, k1, k2, rfl⟩; exact ht k k1 (by omega)
  | j + 1, i, T, R, m, h, h2, hj, a23, a26, ht => by
    have hD := hd i h2 (by omega)
    have r := hW.ok.rt _ hD.1
    have lt := q_lt (ρ := Vl.at B C.z m.mem R) (a := .x 23) (b := .x 26) a23 a26 (decide_eq_true (by omega))
    have ew : (Ex.ld (.mem 0) (.x 23) 8).w (Vl.at B C.z m.mem R) = read64 m.mem (UInt64.ofNat (s + 8 * i)) := by show readZ m.mem (R 23) 8 = _; rw [readZ_8, of_n a23]
    have ow : OffE Oth.D (Vl.at B C.z m.mem R) [(.x 23, 8)] := hW.ok.offD hD.1 a23 off_nil
    refine (h.look hW hT hB hw.b81 hD ?_).trans fun m1 ⟨R1, h1, e1⟩ => ?_
    · by_cases l : (read64 m.mem (UInt64.ofNat (s + 8 * i))).toNat % 8 = 1
      · exact (h.runQ (hw.like.go lpW2 (by decide)) (hw.like.goT lpW2T (by decide)) hT (by decide) (al_mem lt (al_mem (q7 ew (decide_eq_true l)) nofun)) ow).mono fun m1 h1 => ⟨_, (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rfl), .inl ⟨l, a23, h1⟩⟩
      · exact (h.toOn0.runQ (hw.like.go lpW1 (by decide)) (hw.like.goT lpW1T (by decide)) hT (by decide) (al_mem lt (al_mem (q7 ew (decide_eq_false l)) nofun)) ow).mono fun m1 ⟨h1, e⟩ =>
          ⟨_, (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rfl), .inr ⟨l, ⟨h1, by rw [e]; exact h.w⟩, e⟩⟩
    · refine (h1.runQ (hw.like.go lpN (by decide)) (hw.like.goT lpNT (by decide)) hT (by decide) nofun off_nil).trans fun m2 h2' => ?_
      have b23 : (R1 23).toNat = s + 8 * i := by rw [e1 23 (by decide)]; exact a23
      have c23 : (R1 23 + 8).toNat = s + 8 * (i + 1) := (addN (b := 8) b23 rfl (by omega)).trans (by omega)
      refine (Os.words hW hw hT hB hd j (i + 1) _ _ m2 h2' (by omega) (by omega) c23 ((congrArg UInt64.toNat (e1 26 (by decide))).trans a26) fun k k1 k2 => ?_).mono fun m3 ⟨R3, h3, e3⟩ =>
        ⟨R3, h3.mono fun c q => q.imp .inl id, e3.trans (e1 24 (by decide))⟩
      by_cases e : k = i
      · subst e; exact .inr rfl
      · exact .inl (ht k k1 (by omega))

/-- **One object.** -/
theorem Os.obj (hW : C.Wok) (hw : WkT t n) (hT : RtAt C.code C.base B W t) (hB : B = C.A + 4 * n) (h : Os C V T B 8 R m) {o : Ob} {e : Nat} (hv : (V 1).toNat = e) (a26 : (R 26).toNat = o.q) (le : o.q + o.n ≤ e) (lt : e < 2 ^ 64)
    (h16 : o.q % 16 = 0) (n0 : 0 < o.n) (cv : C.G.pb ≤ o.q ∧ o.q < C.G.pe ∧ ¬ (C.G.ts ≤ o.q ∧ o.q < C.G.te)) (ob : o.x = o.q ∧ o.n = szs C.M0 o.q o.k ∧ bitAt C.M0 C.G.c C.G.pb o.q = o.k)
    (hk : o.k = false → C.Kw (UInt64.ofNat o.q)) (om : ¬ Oth.D (C.G.base true + gr C.G.pb o.q / 8)) (hd : ∀ i, 8 * i < o.n → Se C.M0 o i → C.D (o.q + 8 * i) ∧ ¬ C.W (o.q + 8 * i)) :
    Rch C.code C.base (fun m' => ∃ R', Os C V (fun c => T c ∨ ∃ i, 8 * i < o.n ∧ Se C.M0 o i ∧ c = o.q + 8 * i) B 8 R' m' ∧ (R' 26).toNat = o.q + o.n) m := by
  have ho := hW.ok
  obtain ⟨ox, on', ok⟩ := ob
  have w1 : ((Ex.ld (.mem 0) (.add (.x 31) (.k 32)) 8).w (Vl.at B C.z m.mem R)).toNat = e := (congrArg UInt64.toNat (h.rw (j := 1) (by decide))).trans hv
  have q0 := q_lt (ρ := Vl.at B C.z m.mem R) (a := .x 26) (t := true) a26 w1 (dT (by omega))
  have ga := gr_lt (B := C.G.toBm) cv.1 cv.2.1
  have bc := ho.ok.bm.c
  have rg := h.cx.rg
  have eb := gb_read (M := m.mem) (rb := R 7) a26 rg.pb rg.c cv.1 (by omega)
  rw [h.mark ho h16 cv.1 cv.2.1 cv.2.2, ok] at eb
  have qb : ∀ t, (!o.k) = t → (Cn.q (.eq (.and (.ld (.mem 0) (.add (.x 7) (.shr (.sub (.x 26) (.x 27)) 7)) 1) (.shv (.k 1) (.and (.shr (.sub (.x 26) (.x 27)) 4) (.k 7)))) (.k 0)) t).holds (Vl.at B C.z m.mem R) :=
    fun t ht => eb.trans ht
  have oq : OffE Oth.D (Vl.at B C.z m.mem R) [(.add (.x 31) (.k 32), 8), (.add (.x 7) (.shr (.sub (.x 26) (.x 27)) 7), 1)] :=
    h.o hW 1 (by decide) (off_in (a := C.G.c + gr C.G.pb o.q / 8) ((congrArg UInt64.toNat (gb_addr a26 rg.pb rg.c cv.1 (by omega))).trans (on (by omega))) (by omega)
      (fun y a b => by rw [show y = C.G.c + gr C.G.pb o.q / 8 by omega]; exact om) off_nil)
  cases k : o.k with
  | true =>
    have n16 : o.n = 16 := by rw [on', k]; rfl
    have hd' : ∀ i, i < 2 → C.D (o.q + 8 * i) ∧ ¬ C.W (o.q + 8 * i) := fun i hi => hd i (by omega) (.inl k)
    refine (h.runQ (hw.go wkC (by decide)) (hw.goT wkCT (by decide)) hT (by decide) (al_mem q0 (al_mem (qb _ (by rw [k]; rfl)) nofun)) oq).trans fun m1 h1 => ?_
    generalize hR1 : (fun i => (Cs.gs _ i).w (Vl.at B C.z m.mem R)) = R1 at h1
    have b26 : (R1 26).toNat = o.q := by rw [← hR1]; exact a26
    -- the car
    have ew : (Ex.ld (.mem 0) (.x 26) 8).w (Vl.at B C.z m1.mem R1) = read64 m1.mem (UInt64.ofNat (o.q + 8 * 0)) := by show readZ m1.mem (R1 26) 8 = _; rw [readZ_8, of_n b26]; rfl
    have ex : OffE Oth.D (Vl.at B C.z m1.mem R1) [(.x 26, 8)] := ho.offD (hd' 0 (by decide)).1 b26 off_nil
    refine (h1.look hW hT hB hw.b91 (hd' 0 (by decide)) ?_).trans fun m2 ⟨R2, h2, e2⟩ => ?_
    · by_cases l : (read64 m1.mem (UInt64.ofNat (o.q + 8 * 0))).toNat % 8 = 1
      · exact (h1.runQ (hw.like.go lpA2 (by decide)) (hw.like.goT lpA2T (by decide)) hT (by decide) (al_mem (q7 ew (decide_eq_true l)) nofun) ex).mono fun m2 h2 => ⟨_, (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rfl), .inl ⟨l, b26, h2⟩⟩
      · exact (h1.toOn0.runQ (hw.like.go lpA1 (by decide)) (hw.like.goT lpA1T (by decide)) hT (by decide) (al_mem (q7 ew (decide_eq_false l)) nofun) ex).mono fun m2 ⟨h2, e⟩ =>
          ⟨_, (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rfl), .inr ⟨l, ⟨h2, by rw [e]; exact h1.w⟩, e⟩⟩
    -- the cdr
    have c26 : (R2 26).toNat = o.q := by rw [e2 26 (by decide)]; exact b26
    have c34 : (R2 26 + 8).toNat = o.q + 8 * 1 := addN (b := 8) c26 rfl (by omega)
    have ew : (Ex.ld (.mem 0) (.add (.x 26) (.k 8)) 8).w (Vl.at B C.z m2.mem R2) = read64 m2.mem (UInt64.ofNat (o.q + 8 * 1)) := by show readZ m2.mem (R2 26 + 8) 8 = _; rw [readZ_8, of_n c34]
    have ey : OffE Oth.D (Vl.at B C.z m2.mem R2) [(.add (.x 26) (.k 8), 8)] := ho.offD (hd' 1 (by decide)).1 c34 off_nil
    refine (h2.look hW hT hB hw.b97 (hd' 1 (by decide)) ?_).trans fun m3 ⟨R3, h3, e3⟩ => ?_
    · by_cases l : (read64 m2.mem (UInt64.ofNat (o.q + 8 * 1))).toNat % 8 = 1
      · exact (h2.runQ (hw.like.go lpD2 (by decide)) (hw.like.goT lpD2T (by decide)) hT (by decide) (al_mem (q7 ew (decide_eq_true l)) nofun) ey).mono fun m3 h3 => ⟨_, (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rfl), .inl ⟨l, c34, h3⟩⟩
      · exact (h2.toOn0.runQ (hw.like.go lpD1 (by decide)) (hw.like.goT lpD1T (by decide)) hT (by decide) (al_mem (q7 ew (decide_eq_false l)) nofun) ey).mono fun m3 ⟨h3, e⟩ =>
          ⟨_, (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rfl), .inr ⟨l, ⟨h3, by rw [e]; exact h2.w⟩, e⟩⟩
    have d26 : (R3 26).toNat = o.q := by rw [e3 26 (by decide)]; exact c26
    refine (h3.runQ (hw.go wkY (by decide)) (hw.goT wkYT (by decide)) hT (by decide) nofun off_nil).mono fun m4 h4 => ⟨_, h4.mono fun c q => ?_, (addN (x := R3 26) (b := 16) d26 rfl (by omega)).trans (by omega)⟩
    rcases q with q | ⟨i, hi, -, rfl⟩
    · exact .inl (.inl q)
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact .inl (.inr rfl)
      · exact .inr rfl
  | false =>
    have en : o.n = osz false (read64 C.M0 (UInt64.ofNat o.q)).toNat := by rw [on', k]; rfl
    refine (h.runQ (hw.go wkO (by decide)) (hw.goT wkOT (by decide)) hT (by decide) (al_mem q0 (al_mem (qb _ (by rw [k]; rfl)) nofun)) oq).trans fun m1 h1 => ?_
    generalize hR1 : (fun i => (Cs.gs _ i).w (Vl.at B C.z m.mem R)) = R1 at h1
    have b26 : (R1 26).toNat = o.q := by rw [← hR1]; exact a26
    have ew : read64 m1.mem (UInt64.ofNat o.q) = read64 C.M0 (UInt64.ofNat o.q) := (readZ_8 _ _).symm.trans (h1.rd ho (hk k))
    refine (lp_size hw.like hT h1.cx.rg h1.pt b26 (congrArg UInt64.toNat ew) (by omega) fun y a b => by have := ho.nK (hk k) (y - o.q) (by omega); rwa [an (by omega), show o.q + (y - o.q) = y by omega] at this).trans fun m2 ⟨R2, k2, e21, a14, a23, a24, c26, H2⟩ => ?_
    refine (lp_kind hw.like hT (h1.cx.rg.kj k2) H2 a14).trans fun m3 H3 => ?_
    have sx : ∀ i, Se C.M0 o i ↔ (read64 C.M0 (UInt64.ofNat o.q)).toNat % 256 ∉ leafs ∧ 2 ≤ i ∧ i < 2 + (read64 C.M0 (UInt64.ofNat o.q)).toNat / 256 := fun i => by
      unfold Se; rw [ox, k]; exact ⟨fun q => q.elim (fun q => by cases q) id, .inr⟩
    by_cases hl : (read64 C.M0 (UInt64.ofNat o.q)).toNat % 256 ∈ leafs
    · rw [ite_eq_left hl] at H3
      refine ((h1.to k2 e21 H3).runQ (hw.go wkX (by decide)) (hw.goT wkXT (by decide)) hT (by decide) nofun off_nil).mono fun m4 h4 => ⟨_, h4.mono fun c q => q.elim id ?_, by rw [en]; exact a24⟩
      rintro ⟨i, -, hs, -⟩; exact absurd hl ((sx i).mp hs).1
    · rw [ite_eq_right hl] at H3
      have ge := osz_ge hl
      refine (Os.words hW hw hT hB (s := o.q) (fun i i1 i2 => hd i (by omega) ((sx i).mpr ⟨hl, i1, i2⟩)) _ 2 _ _ m3 (h1.to k2 e21 H3) (Nat.le_refl _) rfl (by omega) (by rw [c26 (by omega)]; omega) fun k _ _ => by omega).trans fun m4 ⟨R4, h4, e24⟩ => ?_
      refine (h4.runQ (hw.go wkX (by decide)) (hw.goT wkXT (by decide)) hT (by decide) nofun off_nil).mono fun m5 h5 => ⟨_, h5.mono fun c q => q.imp id ?_, by rw [en]; exact (congrArg UInt64.toNat e24).trans a24⟩
      rintro ⟨i, -, hs, rfl⟩; have := (sx i).mp hs; exact ⟨i, this.2.1, this.2.2, rfl⟩

/-- **All of them.** -/
theorem Os.walk (hW : C.Wok) (hw : WkT t n) (hT : RtAt C.code C.base B W t) (hB : B = C.A + 4 * n) {e : Nat} (hv : (V 1).toNat = e) :
    ∀ (L : List Ob) (a : Nat) (T : Nat → Prop) (R : Nat → UInt64) (m : A64proof.A), C.Wlk a L e → (∀ c, C.RO L c → C.D c ∧ ¬ C.W c) → Os C V T B 8 R m → (R 26).toNat = a →
    Rch C.code C.base (fun m' => ∃ R', Os C V (fun c => T c ∨ C.RO L c) B 100 R' m') m
  | [], a, T, R, m, hx, hd, h, a26 => by
    have w1 : ((Ex.ld (.mem 0) (.add (.x 31) (.k 32)) 8).w (Vl.at B C.z m.mem R)).toNat = e := (congrArg UInt64.toNat (h.rw (j := 1) (by decide))).trans hv
    have ae : a = e := hx.lay
    exact (h.runQ (hw.go wkE (by decide)) (hw.goT wkET (by decide)) hT (by decide) (al_mem (q_lt a26 w1 (dF (by omega))) nofun) (h.o hW 1 (by decide) off_nil)).mono fun m1 h1 => ⟨_, h1.mono fun c q => q.elim id fun ⟨_, q, _⟩ => nomatch q⟩
  | o :: L, a, T, R, m, hx, hd, h, a26 => by
    obtain ⟨l1, l2, l3⟩ := hx.lay
    have le := l3.le.1
    have ob := hx.ob o (.head _)
    have n16 : o.n % 16 = 0 := by rw [ob.2.1]; exact szs16 _ _ _
    have := hx.al
    refine (h.obj hW hw hT hB hv (a26.trans l1.symm) (by omega) hx.lt (by omega) l2 (hx.cv o (.head _)) ob (hx.hd o (.head _)) (hx.om o (.head _)) fun i h1 h2 => hd _ ⟨o, .head _, i, h1, h2, rfl⟩).trans fun m1 ⟨R1, h1, b26⟩ => ?_
    refine (Os.walk hW hw hT hB hv L (a + o.n) _ R1 m1 ⟨l3, by omega, hx.lt, fun o h => hx.cv o (.tail _ h), fun o h => hx.ob o (.tail _ h), fun o h => hx.hd o (.tail _ h), fun o h => hx.om o (.tail _ h)⟩
      (fun c ⟨o, h, q⟩ => hd c ⟨o, .tail _ h, q⟩) h1 (by omega)).mono fun m2 ⟨R2, h2⟩ => ⟨R2, h2.mono fun c q => ?_⟩
    rcases q with q | ⟨o', hm, q⟩
    · exact .inl (.inl q)
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact .inl (.inr q)
      · exact .inr ⟨o', hm, q⟩
end
end A64proof.Gcr
