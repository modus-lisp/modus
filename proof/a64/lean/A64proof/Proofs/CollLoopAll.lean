import A64proof.Proofs.CollLook

/-!
# The scan loop, to its end
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

theorem osz_ge {h : Nat} (hl : h % 256 ∉ leafs) : 16 + 8 * (h / 256) ≤ osz false h := by
  simp only [leafs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
  unfold osz; rw [ite_eq_right (by decide), ite_eq_right (by omega), ite_eq_right (by omega)]; omega

section
variable {code : List UInt32} {base A B sp : Nat} {z : Fx} {G : Geo} {M0 M M' : Nat → UInt8} {R R' : Nat → UInt64} {m : A64proof.A} {top c p : Nat} {L : List Ob} {S : Nat → Prop}

variable [Oth]

omit [Oth] in
theorem Pt.me {pc : Nat} (h : Pt B z pc M R m) : Pt B z pc m.mem R m := ⟨h.pc, h.reg, rfl, h.fx⟩

/-- What a stretch of the loop has done: more copies `L1`, their end `p'`. -/
structure Did (code : List UInt32) (base A B sp : Nat) (G : Geo) (M0 : Nat → UInt8) (L : List Ob) (p c' : Nat) (M : Nat → UInt8) (R : Nat → UInt64) (L1 : List Ob) (S' : Nat → Prop) (p' : Nat)
    (M' : Nat → UInt8) (R' : Nat → UInt64) : Prop where
  st : Lps code base A B sp G M0 (L ++ L1) S' p' c' M' R'
  kj : Kj R R'
  pp : p ≤ p'
  ag : Ags G sp M M'

theorem Did.trans {L1 L2 : List Ob} {S1 S2 : Nat → Prop} {p1 p2 c1 c2 : Nat} {M1 M2 : Nat → UInt8} {R1 R2 : Nat → UInt64} (h : Did code base A B sp G M0 L p c1 M R L1 S1 p1 M1 R1)
    (h' : Did code base A B sp G M0 (L ++ L1) p1 c2 M1 R1 L2 S2 p2 M2 R2) : Did code base A B sp G M0 L p c2 M R (L1 ++ L2) S2 p2 M2 R2 :=
  ⟨by rw [← List.append_assoc]; exact h'.st, h.kj.trans h'.kj, Nat.le_trans h.pp h'.pp, h.ag.trans h'.ag⟩

theorem Lps.did (h : Lps code base A B sp G M0 L S p c M R) : Did code base A B sp G M0 L p c M R [] S p M R := ⟨by rw [List.append_nil]; exact h, .refl R, Nat.le_refl _, .refl M⟩
/-- Only registers have changed since. -/
theorem Did.kj' {L1 : List Ob} {S1 : Nat → Prop} {p1 : Nat} {M1 : Nat → UInt8} {R1 R2 : Nat → UInt64} (h : Did code base A B sp G M0 L p c M R L1 S1 p1 M1 R1) (k : Kj R1 R2) (e : R2 21 = R1 21) :
    Did code base A B sp G M0 L p c M R L1 S1 p1 M1 R2 := ⟨h.st.kj k e, h.kj.trans k, h.pp, h.ag⟩
theorem Did.pre {L1 : List Ob} {S1 : Nat → Prop} {p1 : Nat} {M1 : Nat → UInt8} {R1 R2 : Nat → UInt64} (h : Did code base A B sp G M0 L p c M R1 L1 S1 p1 M1 R2) (k : Kj R R1) :
    Did code base A B sp G M0 L p c M R L1 S1 p1 M1 R2 := ⟨h.st, k.trans h.kj, h.pp, h.ag⟩

omit [Oth] in
/-- The low three bits, as the loop asks for them. -/
theorem q7 {a : Ex} {w : UInt64} (h : a.w (Vl.at B z M R) = w) {t : Bool} (e : decide (w.toNat % 8 = 1) = t) : (Cn.q (.eq (.and a (.k 7)) (.k 1)) t).holds (Vl.at B z M R) :=
  q_eq (u := w.toNat % 8) (by rw [Ex.w_and, h]; show (w &&& 7).toNat = _; rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 3) rfl e

/-- **The words of an object**, from the one at x23. -/
theorem lp_words (hw : Wf G M0 top) : ∀ (j : Nat) {L : List Ob} {S : Nat → Prop} {p : Nat} {M : Nat → UInt8} {R : Nat → UInt64} {m : A64proof.A} {o : Ob} {i : Nat},
    Lps code base A B sp G M0 L S p (o.q + 8 * i) M R → o ∈ L → o.k = false → (read64 M0 (UInt64.ofNat o.x)).toNat % 256 ∉ leafs → 2 ≤ i → i + j = 2 + (read64 M0 (UInt64.ofNat o.x)).toNat / 256 →
    (R 23).toNat = o.q + 8 * i → (R 26).toNat = o.q + 8 * (i + j) → Pt B z 74 M R m →
    Rch code base (fun m' => ∃ L1 S' p' R', Did code base A B sp G M0 L p (o.q + 8 * (i + j)) M R L1 S' p' m'.mem R' ∧ R' 24 = R 24 ∧ Pt B z 84 m'.mem R' m') m
  | 0, L, S, p, M, R, m, o, i, h, ho, hk, hl, h2, hj, a23, a26, H => by
    refine (segL lpW0 lpW0T h.tab h.cx.rg H (al_mem (q_lt a23 a26 (decide_eq_false (by omega))) nofun) off_nil).mono fun m' h' => ?_
    have k := sj (B := B) (z := z) (M := M) h.cx.rg (s' := (goes_lit% Cs.goes loopT [84, 82, 81] 74 Cs.c0 [true]).2.1) [21, 24] (by decide)
    have e : m'.mem = M := h'.mem
    refine ⟨[], S, p, _, ?_, ?_, h'.me⟩
    · rw [e]; exact h.did.kj' k.1 (k.2 21 (by decide))
    · exact k.2 24 (by decide)
  | j + 1, L, S, p, M, R, m, o, i, h, ho, hk, hl, h2, hj, a23, a26, H => by
    have on' : o.n = osz false (read64 M0 (UInt64.ofNat o.x)).toNat := by rw [(h.inv.src o ho).2, hk]; rfl
    have ge := osz_ge hl
    have lt := q_lt (ρ := Vl.at B z M R) (a := .x 23) (b := .x 26) a23 a26 (decide_eq_true (by omega))
    have ew : (Ex.ld (.mem 0) (.x 23) 8).w (Vl.at B z M R) = read64 M (UInt64.ofNat (o.q + 8 * i)) := by show readZ M (R 23) 8 = _; rw [readZ_8, of_n a23]
    have ow : OffE Oth.D (Vl.at B z M R) [(.x 23, 8)] := by
      have f := (h.inv.facts h.cx.ok).2.1 o ho
      have pt := h.inv.pte hw h.cx.ok; have tl := hw.lt
      exact off_in a23 (by omega) (fun y a b => h.cx.dj.heap y (.inr (.inl ⟨by omega, by omega⟩))) off_nil
    refine (h.look (z := z) (q := 81) hw ho (by omega) rfl (.inr ⟨hl, h2, by omega⟩) (by rfl) ?_).trans fun m1 ⟨L1, p1, R1, h1, k1, e1, pp, ag, H1⟩ => ?_
    · by_cases t : (read64 M (UInt64.ofNat (o.q + 8 * i))).toNat % 8 = 1
      · refine (segL lpW2 lpW2T h.tab h.cx.rg H (al_mem lt (al_mem (q7 ew (decide_eq_true t)) nofun)) ow).mono fun m' h' => ?_
        have k := sj (B := B) (z := z) (M := M) h.cx.rg (s' := (goes_lit% Cs.goes loopT [84, 82, 81] 74 Cs.c0 [false, false]).2.1) [21, 23, 24, 26] (by decide)
        exact ⟨_, k.1, k.2, .inl ⟨t, a23, h'⟩⟩
      · refine (segL lpW1 lpW1T h.tab h.cx.rg H (al_mem lt (al_mem (q7 ew (decide_eq_false t)) nofun)) ow).mono fun m' h' => ?_
        have k := sj (B := B) (z := z) (M := M) h.cx.rg (s' := (goes_lit% Cs.goes loopT [84, 82, 81] 74 Cs.c0 [false, true]).2.1) [21, 23, 24, 26] (by decide)
        exact ⟨_, k.1, k.2, .inr ⟨t, h'⟩⟩
    · refine (segL lpN lpNT h.tab h1.cx.rg H1 nofun off_nil).trans fun m2 h' => ?_
      have k := sj (B := B) (z := z) (M := m1.mem) h1.cx.rg (s' := (goes_lit% Cs.goes loopT [74] 82 Cs.c0 []).2.1) [21, 24, 26] (by decide)
      have f := (h.inv.facts h.cx.ok).2.1 o ho
      have pt := h.inv.pte hw h.cx.ok; have tl := hw.lt
      have b23 : (R1 23).toNat = o.q + 8 * i := by rw [e1 23 (by decide)]; exact a23
      have c23 : (R1 23 + 8).toNat = o.q + 8 * (i + 1) := (addN (b := 8) b23 rfl (by omega)).trans (by omega)
      have h2' := h1.kj k.1 (k.2 21 (by decide))
      rw [show o.q + 8 * i + 8 = o.q + 8 * (i + 1) by omega] at h2'
      refine (lp_words hw j h2' (List.mem_append_left L1 ho) hk hl (by omega) (by omega) c23 (by
        show ((_ : Ex).w _).toNat = _
        rw [show ((Cs.gs _ 26).w (Vl.at B z m1.mem R1)) = R1 26 from k.2 26 (by decide), e1 26 (by decide), a26]; omega) h').mono fun m3 ⟨L2, S2, p2, R2, d, e24, H3⟩ => ?_
      refine ⟨L1 ++ L2, S2, p2, R2, ?_, e24.trans ((k.2 24 (by decide)).trans (e1 24 (by decide))), H3⟩
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact Did.trans (Did.kj' ⟨h1, k1, pp, ag⟩ k.1 (k.2 21 (by decide)) |> fun q => ⟨q.st, q.kj, q.pp, q.ag⟩) d

/-- The loop is between two objects. -/
def Btw (L : List Ob) (p c : Nat) : Prop := c = p ∨ ∃ o ∈ L, o.q = c

/-- **One object.** -/
theorem lp_round (h : Lps code base A B sp G M0 L S p c M R) (hw : Wf G M0 top) {o : Ob} (ho' : o ∈ L) (e : o.q = c) (a26 : (R 26).toNat = c) (H : Pt B z 9 M R m) :
    Rch code base (fun m' => ∃ L1 S' p' R', Did code base A B sp G M0 L p (c + o.n) M R L1 S' p' m'.mem R' ∧ (R' 26).toNat = c + o.n ∧ Pt B z 9 m'.mem R' m') m := by
  have ho := h.cx.ok
  have ⟨p16, fs, tp⟩ := h.inv.facts ho
  have f := fs o ho'
  have pt := h.inv.pte hw ho
  have tl := hw.lt
  subst e
  have cp : o.q < p := by omega
  have b := h.inv.start hw ho ho'
  refine (lp_top h.tab ho h.cx.rg H a26 h.hp (fun _ => .inr (.inl ⟨by omega, by omega⟩)) h.cx.dj.bm).trans fun m1 ⟨R1, k1, e26, e21, H1⟩ => ?_
  rw [ite_eq_left cp, b] at H1
  have h1 := h.kj k1 e21
  have b26 : (R1 26).toNat = o.q := by rw [e26]; exact a26
  have d0 := fun {L1 S' p' M' R'} (d : Did code base A B sp G M0 L p (o.q + o.n) M R1 L1 S' p' M' R') => d.pre k1
  cases hk : o.k with
  | true =>
    rw [hk] at H1
    have n16 : o.n = 16 := by rw [(h.inv.src o ho').2, hk]; rfl
    -- the car
    have ew : (Ex.ld (.mem 0) (.x 26) 8).w (Vl.at B z M R1) = read64 M (UInt64.ofNat (o.q + 8 * 0)) := by show readZ M (R1 26) 8 = _; rw [readZ_8, of_n b26]; rfl
    have hH : ∀ y, o.q ≤ y → y < o.q + 16 → ¬ Oth.D y := fun y a b => h.cx.dj.heap y (.inr (.inl ⟨by omega, by omega⟩))
    have ex : OffE Oth.D (Vl.at B z M R1) [(.x 26, 8)] := off_in b26 (by omega) (fun y a b => hH y (by omega) (by omega)) off_nil
    refine (Lps.look (z := z) (i := 0) (q := 91) h1 hw ho' (by omega) rfl (.inl hk) (by rfl) ?_).trans fun m2 ⟨L1, p1, R2, h2, k2, e2, pp, ag, H2⟩ => ?_
    · by_cases t : (read64 M (UInt64.ofNat (o.q + 8 * 0))).toNat % 8 = 1
      · refine (segL lpA2 lpA2T h.tab h1.cx.rg H1 (al_mem (q7 ew (decide_eq_true t)) nofun) ex).mono fun m' h' => ?_
        have k := sj (B := B) (z := z) (M := M) h1.cx.rg (s' := (goes_lit% Cs.goes loopT [92, 91] 86 Cs.c0 [false]).2.1) [21, 23, 24, 26] (by decide)
        exact ⟨_, k.1, k.2, .inl ⟨t, b26, h'⟩⟩
      · refine (segL lpA1 lpA1T h.tab h1.cx.rg H1 (al_mem (q7 ew (decide_eq_false t)) nofun) ex).mono fun m' h' => ?_
        have k := sj (B := B) (z := z) (M := M) h1.cx.rg (s' := (goes_lit% Cs.goes loopT [92, 91] 86 Cs.c0 [true]).2.1) [21, 23, 24, 26] (by decide)
        exact ⟨_, k.1, k.2, .inr ⟨t, h'⟩⟩
    -- the cdr
    have c26 : (R2 26).toNat = o.q := by rw [e2 26 (by decide)]; exact b26
    have c34 : (R2 26 + 8).toNat = o.q + 8 * 1 := addN (b := 8) c26 rfl (by omega)
    have ew : (Ex.ld (.mem 0) (.add (.x 26) (.k 8)) 8).w (Vl.at B z m2.mem R2) = read64 m2.mem (UInt64.ofNat (o.q + 8 * 1)) := by show readZ m2.mem (R2 26 + 8) 8 = _; rw [readZ_8, of_n c34]
    have ey : OffE Oth.D (Vl.at B z m2.mem R2) [(.add (.x 26) (.k 8), 8)] := off_in c34 (by omega) (fun y a b => hH y (by omega) (by omega)) off_nil
    refine (Lps.look (z := z) (i := 1) (q := 97) h2 hw (List.mem_append_left L1 ho') (by omega) (by omega) (.inl hk) (by rfl) ?_).trans fun m3 ⟨L2, p2, R3, h3, k3, e3, pp3, ag3, H3⟩ => ?_
    · rw [show o.q + 8 * 0 + 8 = o.q + 8 * 1 by omega]
      by_cases t : (read64 m2.mem (UInt64.ofNat (o.q + 8 * 1))).toNat % 8 = 1
      · refine (segL lpD2 lpD2T h.tab h2.cx.rg H2 (al_mem (q7 ew (decide_eq_true t)) nofun) ey).mono fun m' h' => ?_
        have k := sj (B := B) (z := z) (M := m2.mem) h2.cx.rg (s' := (goes_lit% Cs.goes loopT [98, 97] 92 Cs.c0 [false]).2.1) [21, 23, 24, 26] (by decide)
        exact ⟨_, k.1, k.2, .inl ⟨t, c34, h'⟩⟩
      · refine (segL lpD1 lpD1T h.tab h2.cx.rg H2 (al_mem (q7 ew (decide_eq_false t)) nofun) ey).mono fun m' h' => ?_
        have k := sj (B := B) (z := z) (M := m2.mem) h2.cx.rg (s' := (goes_lit% Cs.goes loopT [98, 97] 92 Cs.c0 [true]).2.1) [21, 23, 24, 26] (by decide)
        exact ⟨_, k.1, k.2, .inr ⟨t, h'⟩⟩
    refine (segL lpY lpYT h.tab h3.cx.rg H3 nofun off_nil).mono fun m4 h' => ?_
    have k := sj (B := B) (z := z) (M := m3.mem) h3.cx.rg (s' := (goes_lit% Cs.goes loopT [9] 98 Cs.c0 []).2.1) [21] (by decide)
    have em : m4.mem = m3.mem := h'.mem
    rw [show o.q + 8 * 0 + 8 + 8 = o.q + o.n by omega] at h3
    refine ⟨L1 ++ L2, fun a => (S a ∨ a = o.q + 8 * 0) ∨ a = o.q + 8 * 0 + 8, p2, _, ?_, ?_, h'.me⟩
    · rw [em]; exact d0 (Did.kj' (Did.trans ⟨h2, k2, pp, ag⟩ ⟨h3, k3, pp3, ag3⟩) k.1 (k.2 21 (by decide)))
    have d26 : (R3 26).toNat = o.q := by rw [e3 26 (by decide)]; exact c26
    exact (addN (x := R3 26) (b := 16) d26 rfl (by omega)).trans (by omega)
  | false =>
    rw [hk] at H1
    have en : o.n = osz false (read64 M0 (UInt64.ofNat o.x)).toNat := by rw [(h.inv.src o ho').2, hk]; rfl
    have ew := h1.was (i := 0) ho' (by omega) (by omega)
    rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero] at ew
    refine (lp_size .loop h.tab h1.cx.rg H1 b26 (congrArg UInt64.toNat ew) (by omega) fun y a b => h.cx.dj.heap y (.inr (.inl ⟨by omega, by omega⟩))).trans fun m2 ⟨R2, k2, e21, a14, a23, a24, c26, H2⟩ => ?_
    have h2 := h1.kj k2 e21
    refine (lp_kind .loop h.tab h2.cx.rg H2 a14).trans fun m3 H3 => ?_
    -- to the next object
    have next : ∀ {L1 S' p' R' m}, Did code base A B sp G M0 L p (o.q + o.n) M R1 L1 S' p' m.mem R' → (R' 24).toNat = o.q + o.n → Pt B z 84 m.mem R' m →
        Rch code base (fun m' => ∃ L1 S' p' R', Did code base A B sp G M0 L p (o.q + o.n) M R L1 S' p' m'.mem R' ∧ (R' 26).toNat = o.q + o.n ∧ Pt B z 9 m'.mem R' m') m := fun {L1 S' p' R' m} d e H => by
      refine (segL lpX lpXT h.tab d.st.cx.rg H nofun off_nil).mono fun m4 h' => ?_
      have k := sj (B := B) (z := z) (M := m.mem) d.st.cx.rg (s' := (goes_lit% Cs.goes loopT [9] 84 Cs.c0 []).2.1) [21] (by decide)
      have em : m4.mem = m.mem := h'.mem
      refine ⟨L1, S', p', _, ?_, e, h'.me⟩
      rw [em]; exact d0 (d.kj' k.1 (k.2 21 (by decide)))
    by_cases hl : (read64 M0 (UInt64.ofNat o.x)).toNat % 256 ∈ leafs
    · rw [ite_eq_left hl] at H3
      have hC : Cur M0 L S (o.q + o.n) := h.cur.skip h.inv.lay ho' (Nat.le_refl _) (Nat.le_add_right _ _) (Nat.le_refl _) fun i _ _ _ q => q.elim (fun q => by rw [hk] at q; cases q) fun q => q.1 hl
      exact next (by rw [H3.mem]; exact (h2.to hC).did.pre k2) (by rw [a24, en]) (by rw [H3.mem]; exact H3)
    · rw [ite_eq_right hl] at H3
      have ge := osz_ge hl
      have hC : Cur M0 L S (o.q + 8 * 2) := h.cur.skip h.inv.lay ho' (Nat.le_refl _) (Nat.le_add_right _ _) (by omega) fun i _ _ _ q => q.elim (fun q => by rw [hk] at q; cases q) fun q => by omega
      refine (lp_words hw _ (h2.to hC) ho' hk hl (Nat.le_refl _) rfl (by omega) (by rw [c26 (by omega)]; omega) H3).trans fun m4 ⟨L1, S', p', R', d, e24, H4⟩ => ?_
      have hC' := d.st.cur.skip (c' := o.q + o.n) d.st.inv.lay (List.mem_append_left L1 ho') (by omega) (by omega) (Nat.le_refl _) fun i _ _ _ q => q.elim (fun q => by rw [hk] at q; cases q) fun q => by omega
      exact next ⟨d.st.to hC', k2.trans d.kj, d.pp, d.ag⟩ (by rw [e24, a24, en]) H4

/-- **The scan loop**: all that has been copied is looked at, and what is copied on the way. -/
theorem lp_ok (hw : Wf G M0 top) : ∀ (n : Nat) {L : List Ob} {S : Nat → Prop} {c p : Nat} {M : Nat → UInt8} {R : Nat → UInt64} {m : A64proof.A}, G.te - c ≤ n → Lps code base A B sp G M0 L S p c M R →
    Btw L p c → (R 26).toNat = c → Pt B z 9 M R m →
    Rch code base (fun m' => ∃ L1 S' p' R', Did code base A B sp G M0 L p p' M R L1 S' p' m'.mem R' ∧ (R' 26).toNat = p' ∧ Pt B z 100 m'.mem R' m') m
  | n, L, S, c, p, M, R, m, hn, h, hb, a26, H => by
    have ho := h.cx.ok
    have pt := h.inv.pte hw ho
    rcases hb with rfl | ⟨o, ho', e⟩
    · refine (lp_top h.tab ho h.cx.rg H a26 h.hp (fun q => absurd q (Nat.lt_irrefl _)) h.cx.dj.bm).mono fun m1 ⟨R1, k1, e26, e21, H1⟩ => ?_
      rw [ite_eq_right (Nat.lt_irrefl _)] at H1
      exact ⟨[], S, c, R1, by rw [H1.mem]; exact h.did.kj' k1 e21, by rw [e26]; exact a26, by rw [H1.mem]; exact H1⟩
    · have f := (h.inv.facts ho).2.1 o ho'
      refine (lp_round h hw ho' e a26 H).trans fun m1 ⟨L1, S1, p1, R1, d, b26, H1⟩ => ?_
      cases n with
      | zero => omega
      | succ n =>
        have nx := d.st.inv.lay.next (List.mem_append_left L1 ho')
        rw [e] at nx
        refine (lp_ok hw n (by omega) d.st (nx.imp id fun q => q.2) b26 H1).mono fun m2 ⟨L2, S2, p2, R2, d2, c26, H2⟩ => ⟨L1 ++ L2, S2, p2, R2, d.trans d2, c26, H2⟩

/-- From the start of the copies. -/
theorem lp_all (h : Lps code base A B sp G M0 L (fun _ => False) p G.ts M R) (hw : Wf G M0 top) (H : Pt B z 0 M R m) :
    Rch code base (fun m' => ∃ L1 S' p' R', Inv G M0 (L ++ L1) S' p' m'.mem ∧ Cur M0 (L ++ L1) S' p' ∧ Lps code base A B sp G M0 (L ++ L1) S' p' p' m'.mem R' ∧ Ags G sp M m'.mem ∧ p ≤ p' ∧ R' 1 = 0 ∧
      (∀ r ∈ [4, 18, 19, 20, 22, 25, 29], R' r = R r) ∧ (R' 26).toNat = p' ∧ Pt B z 100 m'.mem R' m') m := by
  have rg := h.cx.rg
  have r1 : Rg G (upd R 1 0) := ⟨rg.r2, rg.r3, rg.r5, rg.r6, rg.r8, rg.c, rg.lo, rg.hi, rg.ts, rg.te, rg.pb, rg.b⟩
  have h1 : Lps code base A B sp G M0 L (fun _ => False) p G.ts M (upd R 1 0) := ⟨⟨h.cx.tab, h.cx.ok, r1, h.cx.mem, h.cx.stk, h.cx.dj⟩, h.tab, h.rel, h.hsp, h.hp, h.inv, h.cur⟩
  have hb : Btw L p G.ts := by
    have := h.inv.lay
    cases L with
    | nil => exact .inl this
    | cons o L => exact .inr ⟨o, .head _, this.1⟩
  refine (segL lpI lpIT h.tab rg H nofun off_nil).trans fun m1 h' => ?_
  have kj : Kj (upd R 1 0) (fun i => ((goes_lit% Cs.goes loopT [9] 0 Cs.c0 []).2.1.gs i).w (Vl.at B z M R)) := fun r hr => by
    by_cases e : r = 1
    · subst e; rfl
    · rw [upd_ne e]
      have q : ∀ p ∈ kj, p ≠ 1 → (goes_lit% Cs.goes loopT [9] 0 Cs.c0 []).2.1.gs p = Cs.c0.gs p ∧ p < 32 := by decide
      have := q r hr e
      show ((goes_lit% Cs.goes loopT [9] 0 Cs.c0 []).2.1.gs r).w _ = _
      rw [this.1]; exact c0_ok rg r this.2
  refine (lp_ok hw _ (Nat.le_refl _) (h1.kj kj rfl) hb rg.ts h').mono fun m2 ⟨L1, S', p', R', d, a26, H2⟩ => ?_
  have kk := kj.trans d.kj
  exact ⟨L1, S', p', R', d.st.inv, d.st.cur, d.st, d.ag, d.pp, kk 1 (by decide), fun r hr => by
    have : r ∈ Gcr.kj ∧ r ≠ 1 := by revert hr; simp only [Gcr.kj, List.mem_cons, List.not_mem_nil, or_false]; omega
    rw [kk r this.1, upd_ne this.2], a26, H2⟩
end
end A64proof.Gcr
