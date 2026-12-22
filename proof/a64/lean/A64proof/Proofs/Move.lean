import A64proof.Proofs.Unary

/-!
# Moves and constants: `mov`, `li`

`seg_loadImm`: `a64-load-imm64`'s sequence (MOVZ; MOVZ then MOVKs; or one MOVN) leaves the
64-bit value in the register, for every value.  `seg_storeDst`: `store-dst` (nothing, a MOV,
or the spill store).  Neither touches the flags, which the spec keeps for `mov` and `li`.
-/

namespace A64proof
open Mvmproof

theorem upd_same (f : Nat → UInt64) (p : Nat) (w : UInt64) (h : f p = w) : upd f p w = f := by
  funext q; simp only [upd]; split <;> simp_all

theorem upd_upd (f : Nat → UInt64) (p : Nat) (a b : UInt64) : upd (upd f p a) p b = upd f p b := by
  funext q; simp only [upd]; split <;> simp_all

/-! ## Immediates -/

/-- A half-word's weight, without `2 ^ (16 * hw)` (which the kernel reduces badly when `hw`
comes out of a pair). -/
def hwv : Nat → Nat
  | 0 => 1
  | 1 => 65536
  | 2 => 4294967296
  | _ => 281474976710656

theorem pow_hw {j : Nat} (hj : j < 4) : 2 ^ (16 * j) = hwv j := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem hwv_cases {j : Nat} (hj : j < 4) : (j = 0 ∧ hwv j = 1) ∨ (j = 1 ∧ hwv j = 65536) ∨
    (j = 2 ∧ hwv j = 4294967296) ∨ (j = 3 ∧ hwv j = 281474976710656) := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [hwv]

/-- The value of a list of (half-word, imm16) pairs. -/
def val : List (Nat × Nat) → Nat
  | [] => 0
  | c :: cs => c.2 * hwv c.1 + val cs

theorem val_chunks {v : Nat} (hv : v < 2 ^ 64) : val (chunks v) = v := by
  rw [chunks, val, val, val, val, val]
  show v % 65536 * 1 + (v / 65536 % 65536 * 65536 + (v / 2 ^ 32 % 65536 * 4294967296 +
    (v / 2 ^ 48 % 65536 * 281474976710656 + 0))) = v
  rw [show v / 2 ^ 32 = v / 65536 / 65536 by rw [Nat.div_div_eq_div_mul],
    show v / 2 ^ 48 = v / 65536 / 65536 / 65536 by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]]
  have h1 := Nat.mod_add_div v 65536
  have h2 := Nat.mod_add_div (v / 65536) 65536
  have h3 := Nat.mod_add_div (v / 65536 / 65536) 65536
  have h4 : v / 65536 / 65536 / 65536 < 65536 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; exact Nat.div_lt_of_lt_mul hv
  generalize v / 65536 / 65536 / 65536 = q3 at *
  generalize v / 65536 / 65536 = q2 at *
  generalize v / 65536 = q1 at *
  rw [Nat.mod_eq_of_lt h4]
  omega

theorem val_filter (L : List (Nat × Nat)) : val (L.filter (·.2 ≠ 0)) = val L := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    by_cases h : c.2 = 0
    · rw [List.filter_cons_of_neg (by simpa using h), ih, val, h, Nat.zero_mul, Nat.zero_add]
    · rw [List.filter_cons_of_pos (by simpa using h), val, val, ih]

theorem chunks_ok (v : Nat) : ∀ c ∈ chunks v, c.1 < 4 ∧ c.2 < 65536 := by
  intro c hc; simp only [chunks, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> exact ⟨by simp, Nat.mod_lt _ (by decide)⟩

theorem chunks_sorted (v : Nat) : (chunks v).Pairwise (·.1 < ·.1) := by
  simp [chunks]

/-- What a constant load leaves: `rd` holds the value; nothing else visible changes. -/
def LoadOut (rd : Nat) (w : UInt64) (m m' : A) : Prop :=
  m'.reg = upd m.reg rd w ∧ m'.mem = m.mem ∧ m'.sp = m.sp ∧ m'.fl = m.fl

theorem seg_movk1 {rd j i : Nat} (hrd : rd < 27) (hj : j < 4) (hi : i < 65536) :
    Seg [eMovk rd i j] (fun m m' => ∀ x, (m.reg rd).toNat = x → x < hwv j →
      LoadOut rd (UInt64.ofNat (x + i * hwv j)) m m') :=
  (seg_w (dec_movk (by omega) hi hj)).mono fun m m' e x hx hlt => by
    subst e; rw [ex_movk (by omega), pow_hw hj, hx, Nat.div_eq_of_lt hlt, Nat.zero_mod, Nat.zero_mul,
      Nat.sub_zero]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem hwv_bound (j : Nat) : hwv j ≤ 281474976710656 := by
  unfold hwv; split <;> decide

theorem hwv_succ {j : Nat} (hj : j < 3) : hwv (j + 1) = 65536 * hwv j := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> rfl

theorem hwv_le {h j : Nat} (hh : h ≤ j) (hj : j < 4) : hwv h ≤ hwv j := by
  rcases hwv_cases hj with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;>
  rcases hwv_cases (show h < 4 by omega) with ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ <;>
    (first | omega | (rw [e, e']; decide))

/-- The bound after half-word `j`: `hwv (j + 1)`, or 2^64 after the last. -/

theorem seg_movks {rd : Nat} (hrd : rd < 27) : ∀ (cs : List (Nat × Nat)) (h x : Nat), x < hwv h → h < 4 →
    (∀ c ∈ cs, h ≤ c.1 ∧ c.1 < 4 ∧ c.2 < 65536) → cs.Pairwise (·.1 < ·.1) →
    Seg (cs.map fun c => eMovk rd c.2 c.1) (fun m m' => (m.reg rd).toNat = x →
      LoadOut rd (UInt64.ofNat (x + val cs)) m m') := by
  intro cs
  induction cs with
  | nil =>
    intro h x _ _ _ _
    exact seg_nil.mono fun m m' e hx => by
      subst e; refine ⟨?_, rfl, rfl, rfl⟩
      rw [upd_same]; show m'.reg rd = UInt64.ofNat (x + 0)
      rw [Nat.add_zero, ← hx, UInt64.ofNat_toNat]
  | cons c cs ih =>
    intro h x hx hh hb hp
    obtain ⟨hc1, hc2, hc3⟩ := hb c (by simp)
    have hp' := List.pairwise_cons.mp hp
    have hxc : x < hwv c.1 := Nat.lt_of_lt_of_le hx (hwv_le hc1 hc2)
    by_cases hlast : cs = []
    · subst hlast
      refine (seg_movk1 hrd hc2 hc3).mono fun m m' h1 hx' => ?_
      have := h1 x hx' hxc
      rw [show x + val [c] = x + c.2 * hwv c.1 by simp [val]]; exact this
    · obtain ⟨c', hc'⟩ := List.exists_mem_of_ne_nil cs hlast
      have hc'1 := hp'.1 c' hc'
      have hc'4 := (hb c' (by simp [hc'])).2.1
      have hx' : x + c.2 * hwv c.1 < hwv (c.1 + 1) := by
        rw [hwv_succ (by omega)]
        have : c.2 * hwv c.1 ≤ 65535 * hwv c.1 := Nat.mul_le_mul_right _ (by omega)
        omega
      have IH := ih (c.1 + 1) (x + c.2 * hwv c.1) hx' (by omega)
        (fun c'' hc'' => ⟨by have := hp'.1 c'' hc''; omega, (hb c'' (by simp [hc''])).2⟩) hp'.2
      refine ((seg_movk1 hrd hc2 hc3).seq IH).mono ?_
      rintro m m' ⟨m1, h1, h2⟩ hrx
      obtain ⟨r1, r2, r3, r4⟩ := h1 x hrx hxc
      have hv64 : x + c.2 * hwv c.1 < 2 ^ 64 := by have := hwv_bound (c.1 + 1); omega
      obtain ⟨b1, b2, b3, b4⟩ := h2 (by rw [r1]; simp [upd] <;> omega)
      refine ⟨?_, by rw [b2, r2], by rw [b3, r3], by rw [b4, r4]⟩
      rw [b1, r1, upd_upd, val]; congr 2; omega

theorem seg_movz_one {rd j i : Nat} (hrd : rd < 27) (hj : j < 4) (hi : i < 65536) :
    Seg [eMovz rd i j] (fun m m' => LoadOut rd (UInt64.ofNat (i * hwv j)) m m') :=
  (seg_w (dec_movz (by omega) hi hj)).mono fun m m' e => by
    subst e; rw [ex_movz (by omega), pow_hw hj]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem seg_loadImm {rd v : Nat} (hrd : rd < 27) (hv : v < 2 ^ 64) :
    Seg (loadImm rd v) (LoadOut rd (UInt64.ofNat v)) := by
  unfold loadImm
  by_cases h0 : v = 0
  · subst h0; simp only [↓reduceIte]
    exact (seg_movz_one (j := 0) (i := 0) hrd (by decide) (by decide)).mono fun _ _ h => h
  simp only [h0, ↓reduceIte]
  have hnz : val ((chunks v).filter (·.2 ≠ 0)) = v := by rw [val_filter, val_chunks hv]
  have hinz : val ((chunks (2 ^ 64 - 1 - v)).filter (·.2 ≠ 0)) = 2 ^ 64 - 1 - v := by
    rw [val_filter, val_chunks (by omega)]
  have hmem : ∀ u, ∀ c ∈ (chunks u).filter (·.2 ≠ 0), c.1 < 4 ∧ c.2 < 65536 := fun u c hc =>
    chunks_ok u c (List.mem_filter.mp hc).1
  have hsort : ∀ u, ((chunks u).filter (·.2 ≠ 0)).Pairwise (·.1 < ·.1) := fun u =>
    (chunks_sorted u).filter _
  have hmN := hmem v
  have hmI := hmem (2 ^ 64 - 1 - v)
  have hsN := hsort v
  generalize (chunks v).filter (·.2 ≠ 0) = N at hnz hmN hsN ⊢
  generalize (chunks (2 ^ 64 - 1 - v)).filter (·.2 ≠ 0) = IN at hinz hmI ⊢
  rcases N with _ | ⟨c, _ | ⟨c2, cs⟩⟩
  · exact absurd hnz.symm (by simpa [val] using h0)
  · -- one non-zero half-word: MOVZ
    obtain ⟨hc1, hc2⟩ := hmN c (by simp)
    refine (seg_movz_one hrd hc1 hc2).mono fun m m' h => ?_
    rw [show v = c.2 * hwv c.1 by rw [← hnz]; simp [val]]; exact h
  · rcases IN with _ | ⟨e, _ | ⟨e2, es⟩⟩
    rotate_left
    · -- one non-zero half-word of the complement: MOVN
      obtain ⟨he1, he2⟩ := hmI e (by simp)
      refine (seg_w (dec_movn (by omega) he2 he1)).mono fun m m' h => ?_
      subst h; rw [ex_movn (by omega), pow_hw he1]
      rw [show v = 2 ^ 64 - 1 - e.2 * hwv e.1 by simp [val] at hinz; omega]
      exact ⟨rfl, rfl, rfl, rfl⟩
    all_goals
      -- MOVZ the first, MOVK the rest
      obtain ⟨hc1, hc2⟩ := hmN c (by simp)
      have hp := List.pairwise_cons.mp hsN
      have hc2' := hp.1 c2 (by simp)
      have hc24 := (hmN c2 (by simp)).1
      have hx : c.2 * hwv c.1 < hwv (c.1 + 1) := by
        rw [hwv_succ (by omega)]
        have : c.2 * hwv c.1 ≤ 65535 * hwv c.1 := Nat.mul_le_mul_right _ (by omega)
        have : 0 < hwv c.1 := by rcases hwv_cases hc1 with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> omega
        omega
      have IH := seg_movks hrd (c2 :: cs) (c.1 + 1) (c.2 * hwv c.1) hx (by omega)
        (fun c' hc' => ⟨by have := hp.1 c' hc'; omega, hmN c' (by simp [hc'])⟩) hp.2
      refine ((seg_movz_one hrd hc1 hc2).seq IH).mono ?_
      rintro m m' ⟨m1, ⟨a1, a2, a3, a4⟩, h⟩
      have hlt : c.2 * hwv c.1 < 2 ^ 64 := by have := hwv_bound (c.1 + 1); omega
      obtain ⟨b1, b2, b3, b4⟩ := h (by rw [a1]; simp [upd] <;> omega)
      refine ⟨?_, by rw [b2, a2], by rw [b3, a3], by rw [b4, a4]⟩
      rw [b1, a1, upd_upd]; congr 2

/-! ## `store-dst` -/

theorem Wr.of_load {d : Nat} {w : UInt64} {m m1 m2 : A} (h1 : ∀ r, r ≠ 16 → m1.reg r = m.reg r)
    (hm : m1.mem = m.mem) (hs : m1.sp = m.sp) (h : Wr d w m1 m2) : Wr d w m m2 := by
  have e29 : m1.reg 29 = m.reg 29 := h1 29 (by decide)
  refine ⟨fun r a b c => by rw [h.1 r a b c, h1 r a], by rw [h.2.1, hs], fun p hp => ?_, fun hp => ?_⟩
  · exact ⟨(h.2.2.1 p hp).1, by rw [(h.2.2.1 p hp).2, hm]⟩
  · rw [h.2.2.2 hp, hm, vslot_eq e29]

theorem seg_storeDst {p d : Nat} (hp : p < 27) (hp17 : p ≠ 17) (hd : okReg d) :
    Seg (storeDst p d) (fun m m' => Wr d (m.reg p) m m' ∧ m'.fl = m.fl) := by
  unfold storeDst
  cases hq : phys d with
  | some q =>
    have hqo := phys_ok hq
    have hdq : dreg d = q := by simp [dreg, hq]
    simp only
    split
    · rename_i e; subst e
      exact seg_nil.mono fun m m' e => by
        subst e
        exact ⟨⟨fun _ _ _ _ => rfl, rfl, fun p' hp' => (by rw [hq] at hp'; cases hp'; exact ⟨rfl, rfl⟩),
          fun h => (by rw [hq] at h; cases h)⟩, rfl⟩
    · refine (seg_w (dec_orrReg (by omega) (by decide) (by omega))).mono fun m m' e => ?_
      subst e
      have : exec (.logic .orr q 31 (.reg p)) m = m.put q (m.reg p) := by
        rw [ex_orrR (by omega)]; simp [A.rz, show p ≠ 31 by omega]
      rw [this]
      refine ⟨⟨fun r _ _ h => ?_, rfl, fun p' hp' => ?_, fun h => (by rw [hq] at h; cases h)⟩, rfl⟩
      · rw [hdq] at h; simp [A.put, upd, h]
      · rw [hq] at hp'; cases hp'; exact ⟨by simp [A.put, upd], rfl⟩
  | none =>
    have h14 := phys_none hd hq
    have hoff : slotOff d < 32768 ∧ slotOff d % 8 = 0 := by rcases h14 with rfl | rfl <;> decide
    simp only
    refine (seg_w (dec_str (by omega) (by decide) hoff.1 hoff.2)).mono fun m m' e => ?_
    subst e; rw [ex_str (by omega) (by decide)]
    exact ⟨⟨fun _ _ _ _ => rfl, rfl, fun p' hp' => (by rw [hq] at hp'; cases hp'), fun _ => rfl⟩, rfl⟩

/-! ## The ops -/

/-- An op that keeps the flags: the spec's `cc` and `v` stay, and so do NZCV. -/
theorem flagsOk_keep {s s' : S} {m m' : A} (hc : s'.cc = s.cc) (hv : s'.v = s.v) (hf : m'.fl = m.fl)
    (h : FlagsOk s m) : FlagsOk s' m' := by
  have e : m'.n = m.n ∧ m'.z = m.z ∧ m'.c = m.c ∧ m'.v = m.v := by
    simp only [A.fl, Prod.mk.injEq] at hf; exact hf
  refine ⟨fun c hc' => ?_, fun b hb => ?_⟩
  · rw [hc] at hc'; rw [e.2.1, e.1, e.2.2.2]; exact h.1 c hc'
  · rw [hv] at hb; rw [e.2.2.2]; exact h.2 b hb

theorem mov_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : Impl (.mov d r) [r] (some d) := by
  intro k s s' hst hk
  simp only [Mvmproof.step, Res.next.injEq] at hst; subst hst
  simp only [emit]
  have hA := seg_ensure hr (Or.inl rfl) (sc := 16)
  have hS := seg_storeDst (ensure_ne17 r).2 (ensure_ne17 r).1 hd
  refine (hA.seq hS).mono ?_
  rintro m m' ⟨m1, ⟨a1, a2, a3, a4, a5⟩, hw, hf⟩ hv hfo
  rw [a1, hv r hr (hk r (by simp))] at hw
  have hw' := Wr.of_load a2 a3 a4 hw
  exact ⟨fun v hv' hk' => vrep_wr hd hv hw' v hv' hk', flagsOk_keep rfl rfl (by rw [hf, a5]) hfo,
    hw'.frame hd⟩

theorem li_impl {d : Nat} (hd : okReg d) (imm : UInt64) : Impl (.li d imm) [] (some d) := by
  intro k s s' hst _
  simp only [Mvmproof.step, Res.next.injEq] at hst; subst hst
  simp only [emit]
  have hv64 := imm.toNat_lt
  cases hq : phys d with
  | some p =>
    simp only
    have hpo := phys_ok hq
    refine (seg_loadImm hpo.1 hv64).mono fun m m' ⟨h1, h2, h3, h4⟩ hv hfo => ?_
    rw [UInt64.ofNat_toNat] at h1
    have hw : Wr d imm m m' := by
      have hdp : dreg d = p := by simp [dreg, hq]
      refine ⟨fun r _ _ h => ?_, h3, fun p' hp' => ?_, fun h => (by rw [hq] at h; cases h)⟩
      · rw [hdp] at h; rw [h1]; simp [upd, h]
      · rw [hq] at hp'; cases hp'; exact ⟨by rw [h1]; simp [upd], h2⟩
    exact ⟨fun v hv' hk' => vrep_wr hd hv hw v hv' hk', flagsOk_keep rfl rfl h4 hfo, hw.frame hd⟩
  | none =>
    simp only
    refine ((seg_loadImm (rd := 16) (by decide) hv64).seq (seg_storeDst (by decide) (by decide) hd)).mono ?_
    rintro m m' ⟨m1, ⟨h1, h2, h3, h4⟩, hw, hf⟩ hv hfo
    rw [UInt64.ofNat_toNat] at h1
    have h16 : m1.reg 16 = imm := by rw [h1]; simp [upd]
    rw [h16] at hw
    have hw' := Wr.of_load (fun r hr => by rw [h1]; simp [upd, hr]) h2 h3 hw
    exact ⟨fun v hv' hk' => vrep_wr hd hv hw' v hv' hk', flagsOk_keep rfl rfl (by rw [hf, h4]) hfo,
      hw'.frame hd⟩

end A64proof
