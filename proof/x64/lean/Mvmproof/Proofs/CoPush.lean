import Mvmproof.Proofs.CoPast

/-!
# `%hc-frame-push`, a collection in it perhaps

`push_S`: a running coroutine calls it: the run ends, or the special has the new list, in the epoch it is then.
-/
namespace Mvmproof.Co.Entry
variable [Gca]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Catch

variable {ι : Type} [DecidableEq ι] {S : Sys ι} {j : ι} {n : Nat} {K : Nat → Bool} {A A1 : Act} {e : Ep} {ρ : UInt64 → UInt64} {κ : Nat → Ans} {c : Bc}

theorem kck {K : Nat → Bool} : kAfter .gcCheck K = K := funext fun v => by unfold kAfter kdef; simp [defs, kO]

/-- The binding stack across a check. -/
theorem Ckd.bs (hS : S.Ok) (h : Ckd S κ n K A e ρ A1) (R : S.All A.s.mem (A.s.reg 17) (A.s.reg 18)) (bk : BcOk S c) (md : (S.gp j).md = 2) (b : Bs S j c κ A.s.mem) : Bs (S.at e) j c κ A1.s.mem := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨h1, rfl, rfl, m, rfl⟩
  · exact b
  · exact b.gc hS m bk md R
theorem Ckd.stk (hS : S.Ok) (h : Ckd S κ n K A e ρ A1) (bk : BcOk S c) (b : Bs S j c κ A.s.mem) (st : Bind.Stk keys c A.s.mem bound) : Bind.Stk keys c A1.s.mem bound := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨h1, rfl, rfl, m, rfl⟩
  · exact st
  · exact stk_gc hS m bk b st (Nat.le_of_lt bound_n)

/-- **`%hc-frame-push`.** -/
theorem push_S {P : Prog} {z : Nat} {s : Stt} {l : List Ev} (hS : S.Ok) (H : Fns P) (hb : BFns P) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2) (bk : BcOk S c) (md : (S.gp j).md = 2) (al : (S.Y.lo j + z) % 8 = 0)
    (sb : A.sb = S.sb j) (R : S.Runs1 j (memAt κ s l) A.s.mem (A.s.reg 17) (A.s.reg 18)) (sw : SwOk S.Y S.P j κ s A.w) (le : LastE A.w l) (en : Entered S.P j κ s l) (b : Bs S j c κ A.s.mem) (st : Bind.Stk keys c A.s.mem bound)
    (s0 : A.stack = []) (hd : A.hd = A.hd0) (hz : 2100 ≤ z) (k0 : K 0 = false) (k17 : K 17 = false) (k18 : K 18 = false) (k19 : K 19 = false ∧ A.s.reg 19 = nilWord) (na : readZ A.s.mem (S.Y.fs j + nargsA) 4 = 1) :
    Quit S P j z κ s framePush 0 A K ∨
    ∃ A1 K1 e ρ A2 s1 K2, (S.at e).Ok ∧ A1.up = A.up ∧ A1.sb = A.sb ∧ A1.w = A.w ∧ A1.s.reg 17 = A.s.reg 17 ∧ A1.s.reg 18 = A.s.reg 18 ∧
      (∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zb keys c y → A1.s.mem y.toNat = A.s.mem y.toNat) ∧ Bind.Stk keys c A1.s.mem bound ∧
      Ckd S κ framePushF.n K1 A1 e ρ A2 ∧ (A2.s.reg 17).toNat < (A2.s.reg 18).toNat ∧ Runs (S.Y.env j κ) P S.gc framePush 0 z A K (.moved ρ (.ret s1 K2 A.sb A2.w)) ∧
      (K2 16 = false ∧ s1.reg 16 ≠ 195932341) ∧ (K2 17 = false ∧ s1.reg 17 = A2.s.reg 17 + 16) ∧ (K2 18 = false ∧ s1.reg 18 = A2.s.reg 18) ∧ (K2 19 = false ∧ s1.reg 19 = nilWord) ∧ Bind.Stk keys c s1.mem bound ∧
      ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zb keys c y → ¬ Rg (A2.s.reg 17).toNat 16 y → s1.mem y.toNat = A2.s.mem y.toNat := by
  have hF : P.fn framePush = some framePushF := hc (framePush, framePushF) (by simp [Catch.all])
  have fs : A.sb.fs = S.Y.fs j := by rw [sb]; rfl
  have hp := bk.hp hS
  have h0 := hb_of hS md R b st hp.dis
  obtain ⟨A1, K1, u, t1, ft, sl0, sl1, un, sm1, k4, k16, r17, r18, r19, H1, m1, r1⟩ := push_a (gc := S.gc) (z := z) H hb hc (by rw [fs]; exact h0) solo_kb s0 hz ⟨k0, rfl⟩ ⟨k17, rfl⟩ ⟨k18, rfl⟩ k19 (by rw [fs]; exact na)
  rw [fs] at m1 H1
  have zz := hp.zz
  have R1 : S.Runs1 j (memAt κ s l) A1.s.mem (A1.s.reg 17) (A1.s.reg 18) := by rw [r17.2, r18.2]; exact R.area hS zz m1
  have b1 : Bs S j c κ A1.s.mem := b.keep fun y h h' => m1 y h fun q => h' (hS.VW (zz.V y q))
  rcases gc_alt (P := P) (f := framePush) (pc := 64) (z := z) (o := .gcCheck) (A := A1) (K := K1) hS al (sm1.sb.trans sb) hF (by rw [t1]; exact ft) rfl rfl trivial (fun v hv => by
      simp only [uses, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact r17.1
      · exact r18.1) R1 (by rw [sm1.w]; exact sw) (by rw [sm1.w]; exact le) en with ⟨R', q1, q2, q3, q4⟩ | ⟨e, ρ, A2, hT, ck, lt, r2⟩
  · exact .inl ⟨R', r1 _ q1, q2, q3, q4⟩
  rw [kck] at r2
  obtain ⟨a1, a2, a3, a4, -, -, a7, a8, a9⟩ := ck.act
  have R2 := ck.runs hS R1
  have b2 := ck.bs hS R1.all bk md b1
  have H2 := hb_of hT md R2 b2 (ck.stk hS bk b1 H1.st) (bk.at e |>.hp hT).dis
  have fs2 : A2.sb.fs = S.Y.fs j := by rw [a7, sm1.sb, fs]
  obtain ⟨s1, K2, r3, v16, v17, v18, v19, H3, m3⟩ := push_b (gc := S.gc) (z := z) (A := A2) (K := K1) H hb hc (by rw [fs2]; exact H2) solo_kb (by rw [a3, t1]; rfl) (by rw [a8, a9, sm1.hd, sm1.hd0]; exact hd) hz ft lt
    (by rw [a4, sl0]; rfl) (by rw [a4, sl1]; rfl) k4 k16 ⟨r17.1, rfl⟩ ⟨r18.1, rfl⟩ ⟨r19.1, (a2 19 (by decide)).trans r19.2⟩
  rw [fs2] at m3 H3
  refine .inr ⟨A1, K1, e, ρ, A2, s1, K2, hT, sm1.up, sm1.sb, sm1.w, r17.2, r18.2, m1, H1.st, ck, lt, ?_, ⟨v16.1, by rw [v16.2]; exact ck.ne (by decide) (.slot (i := 1) (by decide) sl1) un⟩, v17, v18, v19, H3.st, m3⟩
  rw [a7, sm1.sb] at r3
  exact r1 _ (r2 _ r3)
end Mvmproof.Co.Entry
