import Mvmproof.Proofs.CoProto

/-!
# A coroutine's last switch

When its function has returned, `%co-entry` puts 3 in the coroutine's state word, stores the value in `*co-value*`, and calls
`%co-enter` on the one that resumed it last.  `finish_keeps`: such a call of `%co-enter` leaves as the protocol wants, with
nobody able to enter the finished one again.
-/
namespace Mvmproof.Co
variable [Gca]
open Mvmproof

section
variable {G : Gc} {c2 : UInt64} {y : UInt64} {M : Nat → UInt8}

theorem trB_far (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G c2) (hy : IdOk y) {a : UInt64} {m : Nat} (ha : IsAt a m)
    (h : G.c.toNat / 2 + 16 ≤ m ∧ m + 8 ≤ G.c.toNat / 2 + 5120 ∨ G.c.toNat / 2 + 8960 ≤ m ∧ m + 8 ≤ G.c.toNat / 2 + 11264) :
    readZ (wrs (trB G y) M) a 8 = readZ M a 8 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have y2 := hy.2; have c3 := hc.2.2
  have h' : G.c.toNat / 2 ≤ m ∧ m + 8 ≤ G.c.toNat / 2 + 11264 := by omega
  refine wrs_rd ?_
  simp only [trB, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hf.at c3 (by simp) ha h', hf.at c3 (by simp) ha h', hf.at c3 (by simp) ha h', b7.dj ha (by omega), b8.dj ha (by omega), hf.at c3 (by simp) ha h'⟩

theorem trB_cur (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G c2) (hy : IdOk y) : readZ (wrs (trB G y) M) G.cur 8 = shrW y 1 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have y2 := hy.2; have c3 := hc.2.2
  refine wrs_set (l := (trB G y).take 3) (l' := (trB G y).drop 4) ?_
  simp only [trB, List.drop, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨b8.dj b7 (by omega), hf.at c3 (by simp) b7 (by omega)⟩

theorem trB_rtop (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G c2) (hy : IdOk y) : readZ (wrs (trB G y) M) G.rtop 8 = shrW (shlW (G.top y) 1) 1 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have y2 := hy.2; have c3 := hc.2.2
  refine wrs_set (l := []) (l' := (trB G y).drop 1) ?_
  simp only [trB, List.drop, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hf.djr _ (by simp), hf.djr _ (by simp), (hf.at c3 (by simp) b7 (by omega)).symm, (hf.at c3 (by simp) b8 (by omega)).symm, hf.djr _ (by simp)⟩

theorem trB_v (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G c2) (hy : IdOk y) : readZ (wrs (trB G y) M) (c2 + 7) 8 = readZ M (c2 + 7) 8 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have y2 := hy.2; have c3 := hc.2.2
  refine wrs_rd ?_
  simp only [trB, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hf.djv _ (by simp), hf.djv _ (by simp), hf.djv _ (by simp), (hf.at c3 (by simp) b7 (by omega)).symm, (hf.at c3 (by simp) b8 (by omega)).symm, hf.djv _ (by simp)⟩

/-- The entry in the collector's table of one who is not entered. -/
theorem trB_scan (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G c2) (hy : IdOk y) {k : UInt64} (hk : IdOk k) (ny : k ≠ y) {a : UInt64}
    (ha : G.Tw k a) : readZ (wrs (trB G y) M) a 8 = readZ M a 8 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have y2 := hy.2; have c3 := hc.2.2; have k2 := hk.2
  have n2 := id_ne hy hk ny
  obtain ⟨t, c, t2⟩ := ha.at hc hk
  refine wrs_rd ?_
  simp only [trB, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hf.at c3 (by simp) c (by omega), hf.at c3 (by simp) c (by omega), hf.at c3 (by simp) c (by omega), b7.dj c (by omega), b8.dj c (by omega), hf.at c3 (by simp) c (by omega)⟩
end

variable {ι : Type} [DecidableEq ι] {S : Sys ι}

/-- **A finished `j` enters a live `k`.**  `M0` is memory when `j` was entered last. -/
theorem finish_keeps (hS : S.Ok) {P : Prog} (H : Fns P) {j k : ι} {κ : Nat → Ans} (hκ : ∀ n, S.Y.Good j (κ n))
    {A : Act} {K : Nat → Bool} {z : Nat} {va : UInt64} {M0 : Nat → UInt8}
    (h0 : A.stack = []) (hz : 6000 ≤ z) (hsb : A.sb = S.sb j) (hy : K 0 = false ∧ A.s.reg 0 = S.id k)
    (h17 : K 17 = false ∧ A.s.reg 17 = va) (h18 : K 18 = false) (h19 : K 19 = false ∧ A.s.reg 19 = nilWord)
    (hna : readZ A.s.mem (A.sb.fs + nargsA) 4 = 1) (R0 : S.Runs1 j M0 A.s.mem va (A.s.reg 18)) (bj : S.Bd j A.s.mem) (hjk : k ≠ j) (lv : S.live A.s.mem k) (dn : ¬ S.live A.s.mem j)
    (vn : readZ A.s.mem (S.c2 + 7) 8 ≠ 195932341)
    (hQ : ∀ M', (∀ q : UInt64, ¬ CcW (S.Y.fs j) q → ¬ CcW (S.Y.fs k) q → M' q.toNat = wrs (trB S.G (S.id k)) A.s.mem q.toNat) → S.Q S.e k M' va) :
    ∃ c M1, Runs (S.Y.env j κ) P S.gc coEnter 0 z A K (.off (.call c M1 :: A.w)) ∨
      ∃ a r M b, Leaves S.Y S.P j M0 (.away a r M b) ∧ ¬ S.live M j ∧ Runs (S.Y.env j κ) P S.gc coEnter 0 z A K (.off (.away a r M b :: .call c M1 :: A.w)) := by
  have iy := hS.id k
  have fsb : A.sb.fs = S.Y.fs j := by rw [hsb]; rfl
  have ek : (⟨sarW (S.G.dlt (S.id k)) 1, A.sb.gs⟩ : Bases) = S.sb k := by rw [hsb]; unfold Sys.sb; rw [hS.fs k]
  have hcl := hS.clr
  have hct := hS.ctl
  obtain ⟨M1, n1, alt⟩ := enter_run (E := S.Y.env j κ) (W := S.W j) (W' := S.W k) (p := S.gp j) (p' := S.gp k) (x := S.id k)
    H h0 hz hy iy h17 h18 h19 hna (by rw [hsb]; exact R0.all.1 j j κ) (by rw [ek]; exact R0.all.1 k j κ)
    (by rw [fsb, ← hS.fs k]; exact hS.pass j k) (fun y hy => by
      obtain ⟨a, h1, h2⟩ := (hκ _).1 y hy
      exact ⟨a, Lay.env_O.mpr h1, h2⟩)
  refine ⟨S.G.call (S.id k), M1, ?_⟩
  rcases alt with ⟨_, a2⟩ | ⟨M2, _, _, n2, a1, -⟩
  · exact .inl a2
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := cpAt hct iy
  have k2 := iy.2; have c3 := hct.2.2
  have lk : ∀ o ∈ [(0 : UInt64), 0x18, 0x38, 0x28], Dj schedLock (S.G.save (S.id k) + o) := fun o ho => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · rw [UInt64.add_zero]; exact hcl.at c3 (by simp) b1 (by omega)
    · exact hcl.at c3 (by simp) b2 (by omega)
    · exact hcl.at c3 (by simp) b3 (by omega)
    · exact hcl.at c3 (by simp) b4 (by omega)
  let Me := Mvmproof.write64 M2 schedLock 0
  let Ml := wrs (trB S.G (S.id k)) A.s.mem
  have me : ∀ q : UInt64, ¬ CcW (S.Y.fs j) q → ¬ CcW (S.Y.fs k) q → Me q.toNat = Ml q.toNat := fun q h1 h2 => by
    show Mvmproof.write64 M2 schedLock 0 q.toNat = Mvmproof.write64 (enter2 S.G (S.id k) (enter1 S.G (S.id k) A.s.mem)) schedLock 0 q.toNat
    exact writeN_pt (n2 q (by rw [fsb]; exact h1) (by rw [← hS.fs k]; exact h2))
  have rw8 : ∀ {a : UInt64}, In8 S.V a → readZ Me a 8 = readZ Ml a 8 := fun h => In8.rd h fun y hy => me y ((hS.O hy).2 j) ((hS.O hy).2 k)
  have sv : ∀ i, ∀ o ∈ [(0 : UInt64), 0x18, 0x38, 0x28], Mvmproof.read64 Me (S.G.save (S.id i) + o) = Mvmproof.read64 A.s.mem (S.G.save (S.id i) + o) := fun i o ho => by
    rw [← readZ_8, ← readZ_8]
    refine (rw8 (hS.sw.save _ (hS.id i) o ho)).trans ?_
    obtain ⟨d1, d2, d3, d4, -⟩ := cpAt hct (hS.id i)
    have i2 := (hS.id i).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · rw [UInt64.add_zero]; exact trB_far hct hcl iy d1 (by omega)
    · exact trB_far hct hcl iy d2 (by omega)
    · exact trB_far hct hcl iy d3 (by omega)
    · exact trB_far hct hcl iy d4 (by omega)
  have lv' : ∀ i, S.live Me i ↔ S.live A.s.mem i := fun i => by
    obtain ⟨-, -, -, -, -, d6, -⟩ := cpAt hct (hS.id i)
    have i2 := (hS.id i).2
    have e : readZ Me (S.G.state (S.id i)) 8 = readZ A.s.mem (S.G.state (S.id i)) 8 :=
      (rw8 (hS.sw.state _ (hS.id i))).trans (trB_far hct hcl iy d6 (by omega))
    unfold Sys.live; rw [e]
  have wj := hS.sw
  have inB : ∀ q ∈ trB S.G (S.id k), In8 (fun y => S.V y ∧ ¬ S.Nb A.s.mem y) q.1 := by
    have wj := R0.all.swb hS j
    have y0 := (wj.scan _ iy).1
    simp only [trB, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨wj.rtop, wj.mtop, wj.rwin, wj.cur, y0, wj.lock⟩
  have inW : ∀ q ∈ trB S.G (S.id k), In8 S.V q.1 := fun q hq i hi => (inB q hq i hi).1
  have all' : S.All Me va (A.s.reg 18) := R0.all.keep hS j (fun y hy => (me y (R0.all.nbc hS hy j) (R0.all.nbc hS hy k)).trans (wrs_in (fun h => h.2 hy) inB)) fun y _ h1 h2 => (me y (h1 j) (h1 k)).trans (wrs_in (fun h => h2 j (hS.VW h)) inW)
  have bd' : ∀ i, S.Bd i Me := fun i => hS.bdk (M := A.s.mem) (if e : i = j then e ▸ bj else R0.bd i e) fun y q h => (me y (h j) (h k)).trans
    (wrs_in (W := fun y => ∀ k, ¬ S.Bz k y) (fun h => h i q) (by
      have wj := hS.sz
      have y0 := (wj.scan _ iy).1
      simp only [trB, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨wj.rtop, wj.mtop, wj.rwin, wj.cur, y0, wj.lock⟩))
  have ld : ∀ o ∈ [(0 : UInt64), 0x18, 0x38, 0x28], Mvmproof.read64 M2 (S.G.save (S.id k) + o) = Mvmproof.read64 Me (S.G.save (S.id k) + o) := fun o ho =>
    (read64_write64_dj _ _ (lk o ho)).symm
  refine .inr ⟨_, _, Me, _, ⟨k, va, A.s.reg 18, hjk, (lv' k).mpr lv, ⟨?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, ek, ⟨S.e, hS, all', ?_, ?_, hQ Me me, bd'⟩, fun h => absurd ((lv' j).mp h) dn,
    fun i hi => ⟨fun h => (R0.oth i hi).1 ((lv' i).mp h), fun o ho => (sv i o ho).trans ((R0.oth i hi).2.1 o ho),
      fun hk => (hS.par_eq fun ht => (rw8 (hS.scan i ht)).trans (trB_scan hct hcl iy (hS.id i) (fun e => hk (hS.inj e)) (S.tw ht))).trans (R0.oth i hi).2.2⟩⟩, fun h => dn ((lv' j).mp h), a1⟩
  · show some (Mvmproof.read64 M2 (S.G.save (S.id k))) = some (Mvmproof.read64 Me (S.G.save (S.id k) + 0))
    rw [← ld 0 (by simp), UInt64.add_zero]
  · exact congrArg some (ld _ (by simp))
  · exact congrArg some (ld _ (by simp))
  · exact congrArg some (ld _ (by simp))
  · refine ⟨(rw8 wj.cur).trans (trB_cur hct hcl iy), (rw8 wj.rtop).trans (trB_rtop hct hcl iy), fun x hx => ?_⟩
    by_cases e : x = S.id k
    · subst e; exact .inl ((rw8 (hS.twV iy (.inl rfl))).trans (trB_fl hct hcl iy))
    have same : ∀ {a}, S.G.Tw x a → readZ Me a 8 = readZ A.s.mem a 8 := fun ht => (rw8 (hS.twV hx ht)).trans (trB_scan hct hcl iy hx e ht)
    rcases R0.cur.2.2 x hx with q | ⟨i, -, rfl, ⟨s, q⟩, q1, q2⟩
    · exact .inl ((same (.inl rfl)).trans q)
    · exact .inr ⟨i, fun h => e (by rw [h]), rfl, ⟨s, (hS.par_eq fun ht => same (S.tw ht)).trans q⟩, (same (.inr ⟨48, by simp, rfl⟩)).trans q1, (same (.inr ⟨64, by simp, rfl⟩)).trans q2⟩
  · rw [rw8 (hS.v2)]; exact fun h => vn ((trB_v hct hcl iy).symm.trans h)
end Mvmproof.Co
