import A64proof.Proofs.ParkExStart

/-!
# A whole run in which another thread's cons moves, 12: where the two may be

* `walk`: a way on which a thread touches nothing of the others' is a part of its run.
* `on_w`: so if the second one is in the handshake's piece, one of the words where that stops (`sfCuts`, `cuts`) is ahead of it; `fin_w`, `no_p3`: and that says when it is at its end, and that it does not go on while the flag is up.
* `scanP`: when the model says that the first one has waited for all, its registers and memory are those with which `gb` was made.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoWt
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] c a d

/-! ## A part of the run -/

theorem own_ms {cd : List UInt32} {x y : Sx} {m1 : A} (o : OwnX κ0 cd 0x400000 x y) (n : ∀ i, insAt cd 0x400000 x.1.1 = some i → isEx i = false) (e : mstep cd 0x400000 x.1.1 = some m1) : y.1.1 = m1 := by
  obtain ⟨⟨m, l⟩, v⟩ := x
  have h := Gcr.OwnX.stepK o n fun f => by
    unfold mstep at e
    rw [show fetch cd 0x400000 m.pc.toNat = some wClrex from f] at e
    dsimp only at e
    rw [dec_clrex] at e
    dsimp only at e
    rw [ite_eq_right (fun q => absurd q.1 (by decide))] at e
    cases e
  have h' : stepK κ0 cd 0x400000 (m, l) = some (m1, l) := stepK_m e
  rw [show stepK κ0 cd 0x400000 (m, l) = some y.1 from h] at h'
  rw [Option.some.inj h']
/-- **A way on which it touches nothing of the others' is a part of its run.** -/
theorem walk {g : Nat → Sx} {N : Nat} (own : ∀ t, t < N → OwnX κ0 code 0x400000 (g t) (g (t + 1))) {D K : Nat → Prop} {k : Nat} {m m' : A} (h : Quiet D K code 0x400000 k m m') :
    ∀ {t : Nat}, (g t).1.1 = m → (t + k ≤ N → m' = (g (t + k)).1.1) ∧ ∀ i, i < k → t + i < N → Off D (mtouch code 0x400000 (g (t + i)).1.1) := by
  induction h with
  | refl => exact fun e => ⟨fun _ => e.symm, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | @step k m _ _ o n e _ _ ih =>
    intro t ht
    by_cases c : t < N
    · subst ht
      obtain ⟨a, b⟩ := ih (t := t + 1) (own_ms (own t c) n e)
      refine ⟨fun q => ?_, fun i hi l => ?_⟩
      · rw [show t + (k + 1) = t + 1 + k by omega]; exact a (by omega)
      · cases i with
        | zero => exact o
        | succ i => rw [show t + (i + 1) = t + 1 + i by omega]; exact b i (by omega) (by omega)
    · exact ⟨fun q => by omega, fun i _ q => by omega⟩
/-- Words have different numbers. -/
theorem wd_inj {a b : Nat} (h : UInt64.ofNat (0x400000 + 4 * a) = UInt64.ofNat (0x400000 + 4 * b)) (ha : a < 10000) (hb : b < 10000) : a = b := by
  have h := congrArg UInt64.toNat h
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at h; omega

/-! ## The second thread's piece -/

abbrev K1 (r : Nat → UInt64) : Sf := X1.kc 1 r
theorem P1w (r : Nat → UInt64) : (K1 r).P = 0x400000 + 4 * 915 := rfl
theorem kokr (r : Nat → UInt64) : (K1 r).Cok := ⟨⟨kok.ok.lies, kok.ok.svc, kok.ok.me, kok.ok.ln, kok.ok.ap, kok.ok.rb0, kok.ok.da0⟩, rfl, kok.park, kok.svc⟩
theorem k1of0 : (K1 fun _ => 0).Of L 1 := ⟨rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem k1of (r : Nat → UInt64) : (K1 r).Of L 1 := by
  obtain ⟨-, -, -, -, h5, h6, h7, h8, h9⟩ := k1of0
  exact ⟨rfl, rfl, rfl, rfl, h5, h6, h7, h8, h9⟩
theorem cut3 : ∀ c ∈ sfCuts, knd c = 3 → (500 ≤ c ∧ c < 760) ∧ (Sf.pl c).holds = false ∧ Sf.pl c ≠ .p3 false ∧ Sf.pl c ≠ .l3 ∧ Sf.pl c ≠ .j3 ∧ Sf.pl c ≠ .rCnt true ∧ Sf.pl c ≠ .rFr true := by decide
/-- **Where it is in the piece**: in the 68 words, or in `park`; a word where that stops is ahead of it. -/
theorem on_w {r : Nat → UInt64} {p : Stw.Pc} {gh : Gh} {m : A} (h : (K1 r).On p gh m) :
    (∃ c, (c ∈ sfCuts ∧ knd c = 3 ∧ Sf.pl c = p) ∧ ∃ D K k m', Quiet D K code 0x400000 k m m' ∧ (K1 r).F gh c m' ∧ m'.pc = UInt64.ofNat (0x400000 + 4 * (915 + c))) ∨
    (∃ c, (c ∈ Gcr.cuts ∧ Pk.pl false c = p) ∧ ∃ (D K : Nat → Prop) (k : Nat) (m' : A), (c ≠ 28 → c ≠ 31 → c ≠ 119 → ∀ y, Bw 0x10000FC8 y → D y) ∧ Quiet D K code 0x400000 k m m' ∧ m'.pc = UInt64.ofNat (0x400000 + 4 * (1415 + c))) := by
  rcases h with ⟨c, e, ⟨k, m', q, f⟩, -⟩ | ⟨R0, hc, ⟨c, e, ⟨k, m', q, f⟩, -⟩, -⟩
  · have hh := f m'.mem; rw [A.lay_self] at hh
    have cu := hh.cut
    have h2 := hh
    obtain ⟨R, H, hu, -⟩ := h2
    exact .inl ⟨c, ⟨cu, hu, e⟩, _, _, k, m', q, hh, H.pc.trans (by rw [P1w]; congr 1; omega)⟩
  · have hh := f m'.mem; rw [A.lay_self] at hh
    have cu := hh.cut
    obtain ⟨R, H, -⟩ := hh
    refine .inr ⟨c, ⟨cu, e⟩, _, _, k, m', fun h1 h2 h3 y hy => ?_, q, H.pc.trans (by show UInt64.ofNat ((K1 r).P + 2000 + 4 * c) = _; rw [P1w]; congr 1; omega)⟩
    rintro ⟨i, hi, -, b⟩
    have p5 : Pk.ph c ≤ 5 := by unfold Pk.ph; split <;> first | omega | (exfalso; simp_all; done)
    rw [Sf.pw hc (by omega)] at b
    have := (by decide +kernel : ∀ i, i < 5 → ((K1 fun _ => 0).w (Sf.gw i)).toNat + 8 ≤ 0x10000FC8 ∨ 0x10000FD0 ≤ ((K1 fun _ => 0).w (Sf.gw i)).toNat) i (by omega)
    have b : Bw ((K1 fun _ => 0).w (Sf.gw i)) y := b
    have hy : 0x10000FC8 ≤ y ∧ y < 0x10000FC8 + 8 := hy
    unfold Bw at b; omega
/-- It does not have the flag. -/
theorem on_hold {r : Nat → UInt64} {p : Stw.Pc} {gh : Gh} {m : A} (h : (K1 r).On p gh m) : p.holds = false := by
  rcases on_w h with ⟨c, ⟨h1, h2, rfl⟩, -⟩ | ⟨c, ⟨h1, rfl⟩, -⟩
  · exact (cut3 c h1 h2).2.1
  · exact (by decide : ∀ c ∈ Gcr.cuts, (Pk.pl false c).holds = false) c h1
/-- Where a thread is that may not go on while another has the flag. -/
def Stop : Stw.Pc → Prop | .l3 | .j3 | .p3 _ | .rCnt true | .rFr true | .born | .lFlag => False | _ => True
theorem calm_of {s : Stw.S} {i : Nat} {p : Stw.Pc} (e : (s.th i).pc = p) (h : Stop p) (ac : Stw.Act) : Stw.Calm s i ac := fun _ => by
  rw [e]; revert h; unfold Stop; cases p <;> simp <;> rename_i b <;> cases b <;> simp
theorem on_stop {r : Nat → UInt64} {p : Stw.Pc} {gh : Gh} {m : A} (h : (K1 r).On p gh m) (n : p ≠ .p3 false) : Stop p := by
  rcases on_w h with ⟨c, ⟨h1, h2, rfl⟩, -⟩ | ⟨c, ⟨h1, rfl⟩, -⟩
  · exact (by decide : ∀ c ∈ sfCuts, knd c = 3 → c = 500 ∨ c = 660 ∨ c = 668 ∨ c = 700 ∨ c = 702 ∨ c = 711 ∨ c = 713 ∨ c = 716 ∨ c = 744) c h1 h2 |> fun h => by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp only [Gcr.cuts, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | trivial | exact absurd rfl n
/-- It is at its end only at one of two words. -/
theorem fin_pc {r : Nat → UInt64} {p : Stw.Pc} {gh : Gh} {m : A} (h : (K1 r).End p gh m) : p = .run ∧ (m.pc = UInt64.ofNat (0x400000 + 4 * 1631) ∨ m.pc = UInt64.ofNat (0x400000 + 4 * 1659)) := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨rfl, h.imp ?_ ?_⟩ <;> (rintro ⟨R, H, -⟩; exact H.pc)

/-! ## The words that it goes through -/

/-- The word where the second thread is after `u` steps of its own. -/
def wu (u : Nat) : Nat := if u ≤ 158 then wc u else wdD (u - 158)
theorem wuA : ∀ u, u ≤ 256 → (wu u < 4000) ∧ (wu u = 1563 ↔ u = 73) ∧ (wu u = 1631 ↔ u = 200) ∧ wu u ≠ 1659 ∧ (u < 256 → wu u ≠ wu (u + 1)) := by decide +kernel
theorem wcN : ∀ t, t ≤ 158 → wc t ≠ 1524 ∧ wc t ≠ 1526 ∧ wc t ≠ 1530 := by decide +kernel
theorem wdG {t : Nat} (h : 98 ≤ t) : wdD t = 1 := by
  by_cases e : t = 98
  · subst e; decide
  · unfold wdD; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [show pcD.length = 99 by decide]; omega)]; rfl
theorem wu_ge {u : Nat} (h : 256 ≤ u) : wu u = 1 := by unfold wu; rw [ite_eq_right (by omega)]; exact wdG (by omega)
theorem wuT (u : Nat) : (wu u < 4000) ∧ (wu u = 1563 ↔ u = 73) ∧ (wu u = 1631 ↔ u = 200) ∧ wu u ≠ 1659 ∧ (u < 256 → wu u ≠ wu (u + 1)) := by
  by_cases h : u ≤ 256
  · exact wuA u h
  · rw [wu_ge (by omega)]; omega
/-- After the 42 steps that bring it there the word where the piece ends is the only one where it stops. -/
theorem wdN1 : ∀ t, t ≤ 98 → 42 ≤ t → ∀ c ∈ sfCuts, knd c = 3 → wdD t = 915 + c → t = 42 ∧ c = 716 := by decide +kernel
theorem wdN2 : ∀ t, t ≤ 98 → 42 ≤ t → ∀ c ∈ Gcr.cuts, wdD t ≠ 1415 + c := by decide +kernel
theorem wdN' {t : Nat} (h : 42 ≤ t) : (∀ c ∈ sfCuts, knd c = 3 → wdD t = 915 + c → t = 42 ∧ c = 716) ∧ ∀ c ∈ Gcr.cuts, wdD t ≠ 1415 + c := by
  by_cases l : t ≤ 98
  · exact ⟨wdN1 t l h, wdN2 t l h⟩
  · rw [wdG (by omega)]; exact ⟨fun c _ _ q => by omega, fun c _ q => by omega⟩
set_option maxRecDepth 100000 in
theorem tc158 : mtouch code 0x400000 (c 158).1.1 = [(0x10000FC8, 8)] := by decide +kernel
/-- **While the flag is up it does not go on.** -/
theorem no_p3 {r : Nat → UInt64} {gh : Gh} {t : Nat} (ht : t ≤ 158) (h : (K1 r).On (.p3 false) gh (c t).1.1) : False := by
  rcases on_w h with ⟨c, ⟨h1, h2, e⟩, -⟩ | ⟨b, ⟨h1, e⟩, D, K, k, m', d, q, pc⟩
  · exact (cut3 c h1 h2).2.2.1 e
  · have hb := (by decide : ∀ b ∈ Gcr.cuts, Pk.pl false b = .p3 false → b = 109 ∨ b = 111 ∨ b = 115) b h1 e
    obtain ⟨e, o⟩ := walk (g := c) (N := 159) (fun t h => c_own (by omega)) q rfl
    have l : t + k ≤ 158 := Nat.le_of_not_lt fun l => by
      have o := o (158 - t) (by omega) (by omega)
      rw [show t + (158 - t) = 158 by omega, tc158] at o
      exact o _ List.mem_cons_self 0 (by decide) (d (by omega) (by omega) (by omega) _ (by unfold Bw; decide))
    rw [e (by omega), (cT _ l).1] at pc
    have w := wcN _ l
    have lt := (wuT (t + k)).1
    unfold wu at lt; rw [ite_eq_left l] at lt
    have := wd_inj pc (by omega) (by omega); omega
/-- **Where it comes to the word at which the piece ends it is at its end.** -/
theorem fin_w {r : Nat → UInt64} {p : Stw.Pc} {gh : Gh} (h : (K1 r).On p gh (e 42).1.1) : (K1 r).End p gh (e 42).1.1 := by
  have pcs : ∀ t, (e t).1.1.pc = UInt64.ofNat (0x400000 + 4 * wdD t) := fun t => (dA (t := t)).1
  have lt : ∀ t, wdD t < 4000 := fun t => by
    have := (wuT (158 + t)).1
    unfold wu at this
    by_cases z : t = 0
    · subst z; decide
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left] at this; exact this
  rcases on_w h with ⟨c, ⟨h1, h2, rfl⟩, D, K, k, m', q, f, pc⟩ | ⟨b, ⟨h1, -⟩, D, K, k, m', -, q, pc⟩
  · have e := (walk (g := e) (N := 42 + k) (fun t _ => e_own _ t) q rfl).1 (Nat.le_refl _)
    rw [e, pcs] at pc
    have c3 := (cut3 c h1 h2).1
    obtain ⟨a, rfl⟩ := (wdN' (by omega)).1 c h1 h2 (wd_inj pc (by have := lt (42 + k); omega) (by omega))
    obtain rfl : k = 0 := by omega
    rw [e] at f
    exact ⟨rfl, .inl f⟩
  · have e := (walk (g := e) (N := 42 + k) (fun t _ => e_own _ t) q rfl).1 (Nat.le_refl _)
    rw [e, pcs] at pc
    have := (by decide : ∀ c ∈ Gcr.cuts, c < 120) b h1
    exact ((wdN' (by omega)).2 b h1 (wd_inj pc (by have := lt (42 + k); omega) (by omega))).elim

/-! ## Where the first one has waited for all -/

theorem waA : ∀ t, t ≤ 274 → wa t < 4000 ∧ (wa t = 1842 → t = 273) := by decide +kernel
theorem tc274 : mtouch code 0x400000 (a 274).1.1 = [(0x23013088, 8)] := aAll.2.2.1
theorem aR' : (a 273).1.1.reg 24 = 0x50000010 ∧ (a 273).1.1.reg 25 = 0x50000010 := aAll.2.2.2
theorem tlW : ∀ i, i < 40 → ¬ Bw (Tl.w i) 0x23013088 := by unfold Bw; decide +kernel
theorem tw (r : Nat → UInt64) (i : Nat) : (X0.t r).w i = Tl.w i := by rw [← et]; rfl
theorem Ptw (r : Nat → UInt64) : (X0.t r).P = 0x400000 + 4 * 1415 := by show Cw.A + 4 * 1158 = _; rw [Aw]
theorem rs_r {m : A} {i : Nat} (h : i ≠ 31) : m.rs i = m.reg i := ite_eq_right h
/-- **When the model says that it has waited for all it is at step 273**, or the few words before; memory is `W`. -/
theorem scanP {r : Nat → UInt64} {t : Nat} {v : UInt64} (ht : t ≤ 273) (h : (X0.t r).At (.scan 0) v (a t).1.1) : (a t).1.1.mem = W ∧ r 18 = 0x10000000 ∧ r 24 = 0x50000010 ∧ r 25 = 0x50000010 := by
  obtain ⟨j, k, m', q, g⟩ : ∃ j, (X0.t r).To 427 j (a t).1.1 := by
    rcases h with ⟨c, j, e, t, -⟩ | h
    · refine ⟨j, ?_⟩
      unfold Tk.pl at e; split at e <;> first | (cases e; done) | exact t
    · have := h.places; simp at this
  have q' : Quiet (X0.t r).D ((X0.t r).K 427) code 0x400000 k (a t).1.1 m' := q
  obtain ⟨e, o⟩ := walk (g := a) (N := 275) (fun t h => a_own (by omega)) q' rfl
  have em : m'.mem = (a t).1.1.mem := q.mem fun _ _ h => by cases h
  have g := g m'.mem; rw [A.lay_self] at g
  obtain ⟨R, p, kr, -⟩ := g
  have pc : m'.pc = UInt64.ofNat (0x400000 + 4 * 1842) := by rw [p.pc, Ptw]
  have tk : t + k = 273 := by
    have l : t + k ≤ 274 := Nat.le_of_not_lt fun q => by
      have o := o (274 - t) (by omega) (by omega)
      rw [show t + (274 - t) = 274 by omega, tc274] at o
      refine o _ List.mem_cons_self 0 (by decide) ?_
      rintro ⟨i, hi, b⟩
      rw [tw] at b
      exact tlW i (by omega) b
    rw [e (by omega), (aT _ l).1] at pc
    have w := waA _ l
    exact w.2 (wd_inj pc (by omega) (by decide))
  have w := e (by omega); rw [tk] at w
  have kr : ∀ i ∈ Tk.krL, i < 31 → i ≠ 17 → (a 273).1.1.rs i = r i := fun i hi h1 h2 => by
    rw [← w, p.reg i (by omega), kr i hi]; exact ite_eq_right h2
  refine ⟨em.symm.trans (by rw [w]; exact mem_W), ?_, ?_, ?_⟩
  · rw [← kr 18 (by decide) (by decide) (by decide), rs_r (by decide)]; exact aR.2.1
  · rw [← kr 24 (by decide) (by decide) (by decide), rs_r (by decide)]; exact aR'.1
  · rw [← kr 25 (by decide) (by decide) (by decide), rs_r (by decide)]; exact aR'.2
end DemoWt
end A64proof
