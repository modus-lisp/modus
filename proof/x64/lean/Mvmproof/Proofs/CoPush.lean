import Mvmproof.Proofs.CoStep

/-!
# `%hc-frame-push` and a cons, a collection in them perhaps

`push_S`, `cons_S`: in a running coroutine, the run ends, or there is the new object, in the epoch it is then.
-/
namespace Mvmproof.Co.Entry
variable [Gca]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Catch

variable {ι : Type} [DecidableEq ι] {S : Sys ι} {j : ι} {K : Nat → Bool} {A : Act} {κ : Nat → Ans} {c : Bc} {P : Prog} {z : Nat} {s : Stt} {l : List Ev}

theorem kck {K : Nat → Bool} : kAfter .gcCheck K = K := funext fun v => by unfold kAfter kdef; simp [defs, kO]
theorem uck (h17 : K 17 = false) (h18 : K 18 = false) : ∀ v ∈ uses .gcCheck, K v = false := fun v hv => by
  simp only [uses, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact h17
  · exact h18
theorem Cur.hb {M : Nat → UInt8} {w : List Ev} {va vl : UInt64} (h : Cur S j c κ s l M w va vl) (bk : BcOk S c) (md : (S.gp j).md = 2) : Hb (S.Y.env j κ) S.gc (S.W j) S.G (S.gp j) c S.h0 S.h1 bound (S.Y.fs j) M va vl :=
  hb_of h.ok md h.runs h.bs h.st (bk.hp h.ok).dis

/-- **`%hc-frame-push`.** -/
theorem push_S (h : Cur S j c κ s l A.s.mem A.w (A.s.reg 17) (A.s.reg 18)) (H : Fns P) (hb : BFns P) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2) (bk : BcOk S c) (md : (S.gp j).md = 2) (al : (S.Y.lo j + z) % 8 = 0)
    (sb : A.sb = S.sb j) (s0 : A.stack = []) (hd : A.hd = A.hd0) (hz : 2100 ≤ z) (k0 : K 0 = false) (k17 : K 17 = false) (k18 : K 18 = false) (k19 : K 19 = false ∧ A.s.reg 19 = nilWord)
    (na : readZ A.s.mem (S.Y.fs j + nargsA) 4 = 1) :
    Quit S P j z κ s framePush 0 A K ∨
    ∃ e ρ s1 K1 w1, Runs (S.Y.env j κ) P S.gc framePush 0 z A K (.moved ρ (.ret s1 K1 (S.sb j) w1)) ∧ (K1 16 = false ∧ s1.reg 16 ≠ 195932341) ∧ K1 17 = false ∧ K1 18 = false ∧ (K1 19 = false ∧ s1.reg 19 = nilWord) ∧
      ∀ X, (∀ w ∈ X, some w ∈ A.up) → Stp S j c κ s l e ρ X A.s.mem A.w (A.s.reg 17) (A.s.reg 18) s1.mem w1 (s1.reg 17) (s1.reg 18) := by
  have hS := h.ok
  have hF : P.fn framePush = some framePushF := hc (framePush, framePushF) (by simp [Catch.all])
  have fs : A.sb.fs = S.Y.fs j := by rw [sb]; rfl
  obtain ⟨A1, K1, u, t1, ft, sl0, sl1, un, sm1, k4, k16, r17, r18, r19, H1, m1, r1⟩ := push_a (gc := S.gc) (z := z) H hb hc (by rw [fs]; exact h.hb bk md) solo_kb s0 hz ⟨k0, rfl⟩ ⟨k17, rfl⟩ ⟨k18, rfl⟩ k19 (by rw [fs]; exact na)
  rw [fs] at m1 H1
  have p1 : ∀ X, Stp S j c κ s l S.e _root_.id X A.s.mem A.w (A.s.reg 17) (A.s.reg 18) A1.s.mem A1.w (A1.s.reg 17) (A1.s.reg 18) := fun X => by
    have := h.wr (X := X) (M' := A1.s.mem) bk (n := 0) (.inl rfl) (fun y h1 h2 _ => m1 y h1 h2) H1.st
    rw [UInt64.add_zero] at this
    rw [r17.2, r18.2, sm1.w]; exact this
  rcases (p1 []).cur.check (P := P) (f := framePush) (pc := 64) (z := z) (o := .gcCheck) (A := A1) (K := K1) (bk.at _) md al (sm1.sb.trans sb) hF (by rw [t1]; exact ft) rfl rfl trivial (uck r17.1 r18.1) with ⟨R', q1, q2, q3, q4⟩ | ⟨e, ρ, A2, ck, lt, p2, r2⟩
  · exact .inl ⟨R', r1 _ q1, q2, q3, q4⟩
  rw [kck] at r2
  obtain ⟨a1, a2, a3, a4, -, -, a7, a8, a9⟩ := ck.act
  have fs2 : A2.sb.fs = S.Y.fs j := by rw [a7, sm1.sb, fs]
  have C2 := (p2 [] fun _ h => nomatch h).cur
  obtain ⟨s1, K2, r3, v16, v17, v18, v19, H3, m3⟩ := push_b (gc := S.gc) (z := z) (A := A2) (K := K1) H hb hc (by rw [fs2]; exact C2.hb ((bk.at _).at _) md) solo_kb (by rw [a3, t1]; rfl) (by rw [a8, a9, sm1.hd, sm1.hd0]; exact hd) hz ft lt
    (by rw [a4, sl0]; rfl) (by rw [a4, sl1]; rfl) k4 k16 ⟨r17.1, rfl⟩ ⟨r18.1, rfl⟩ ⟨r19.1, (a2 19 (by decide)).trans r19.2⟩
  rw [fs2] at m3 H3
  have p3 : ∀ X, Stp (S.at e) j c κ s l e _root_.id X A2.s.mem A2.w (A2.s.reg 17) (A2.s.reg 18) s1.mem A2.w (s1.reg 17) (s1.reg 18) := fun X => by
    have := C2.wr (X := X) (M' := s1.mem) ((bk.at _).at _) (n := 16) (.inr ⟨lt, by decide, by decide⟩) (fun y h1 h2 h3 => m3 y h1 h2 fun q => h3 q) H3.st
    rw [v17.2, v18.2]; exact this
  rw [a7, sm1.sb, sb] at r3
  refine .inr ⟨e, ρ, s1, K2, A2.w, r1 _ (r2 _ r3), ⟨v16.1, by rw [v16.2]; exact ck.ne (by decide) (.slot (i := 1) (by decide) sl1) un⟩, v17.1, v18.1, v19, fun X hX => ?_⟩
  exact ((p1 X).trans (p2 _ fun w hw => by
    rw [List.map_id] at hw
    exact .up (by rw [sm1.up]; exact hX w hw))).trans (p3 _)

/-- **A cons, with its check.** -/
theorem cons_S {F : Fn} {f pc d a b : Nat} (h : Cur S j c κ s l A.s.mem A.w (A.s.reg 17) (A.s.reg 18)) (bk : BcOk S c) (md : (S.gp j).md = 2) (al : (S.Y.lo j + z) % 8 = 0) (sb : A.sb = S.sb j) (hF : P.fn f = some F)
    (hz : Fits F.n A.stack.length z) (i0 : F.body[pc]? = some (.op .gcCheck)) (i1 : F.body[pc + 1]? = some (.op (.cons d a b))) (ok : (okReg d ∧ d ≠ 17) ∧ okReg a ∧ okReg b) (ab : a < 17 ∧ b < 17 ∧ d < 17) (k17 : K 17 = false) (k18 : K 18 = false)
    (ka : K a = false) (kb : K b = false) :
    Quit S P j z κ s f pc A K ∨
    ∃ e ρ A2 K2, A2.stack = A.stack.map (Option.map ρ) ∧ (∀ i, A2.slot i = (A.slot i).map ρ) ∧ A2.sb = A.sb ∧ A2.hd = A.hd ∧ A2.hd0 = A.hd0 ∧ K2 d = false ∧ (K2 17 = false ∧ K2 18 = false) ∧
      (∀ v, v ≠ d → v < 16 → K v = false → K2 v = false ∧ A2.s.reg v = ρ (A.s.reg v)) ∧ (d ≠ 19 → K 19 = false → K2 19 = false ∧ A2.s.reg 19 = A.s.reg 19) ∧
      (Car (S.Y.env j κ) ((S.at e).Wm c (A2.s.reg 17).toNat) S.G (S.Y.fs j) A2.s.mem (A2.s.reg d) (ρ (A.s.reg a)) ∧ Cdr (S.Y.env j κ) ((S.at e).Wm c (A2.s.reg 17).toNat) S.G (S.Y.fs j) A2.s.mem (A2.s.reg d) (ρ (A.s.reg b))) ∧
      (∀ X, (∀ w ∈ X, Kn F.n K A w) → Stp S j c κ s l e ρ X A.s.mem A.w (A.s.reg 17) (A.s.reg 18) A2.s.mem A2.w (A2.s.reg 17) (A2.s.reg 18)) ∧
      ∀ R, Runs (S.Y.env j κ) P S.gc f (pc + 2) z A2 K2 R → Runs (S.Y.env j κ) P S.gc f pc z A K (R.mv ρ) := by
  have hS := h.ok
  rcases h.check (P := P) (o := .gcCheck) bk md al sb hF hz i0 rfl trivial (uck k17 k18) with q | ⟨e, ρ, A1, ck, lt, p1, r1⟩
  · exact .inl q
  rw [kck] at r1
  obtain ⟨a1, a2, a3, a4, -, -, a7, a8, a9⟩ := ck.act
  have C1 := (p1 [] fun _ h => nomatch h).cur
  have hT := C1.ok
  have bT := bk.at e
  have fs1 : A1.sb.fs = S.Y.fs j := by rw [a7, sb]; rfl
  have H1 := C1.hb bT md
  obtain ⟨A2, K2, st2, sl2, sm2, m2, cd, c17, kp, r2⟩ := cons_op (pc := pc + 1) (A := A1) (K := K) (by rw [fs1]; exact H1.cx.g.w) (by rw [fs1]; exact H1.rm) lt hF (by rw [a3, List.length_map]; exact hz) i1 ok ⟨k17, rfl⟩ ka kb
  have v1 := H1.rm.va_; have v2 := H1.rm.vl_; have hi := H1.rm.hi; have lo := H1.rm.lo
  obtain ⟨n1, n2, n3⟩ := cons_mem (M := A1.s.mem) (x := A1.s.reg a) (y := A1.s.reg b) v1
  rw [← m2] at n1 n2 n3
  have e16 : (A1.s.reg 17 + 16).toNat = (A1.s.reg 17).toNat + 16 := nt_add (by show _ + 16 < _; omega)
  have e8 : (A1.s.reg 17 + 8).toNat = (A1.s.reg 17).toNat + 8 := nt_add (by show _ + 8 < _; omega)
  have e1' : (A1.s.reg 17 + 1).toNat = (A1.s.reg 17).toNat + 1 := nt_add (by show _ + 1 < _; omega)
  have ng : ∀ {v}, v < 17 → v ≠ 17 := fun h => by omega
  have r18 : K2 18 = false ∧ A2.s.reg 18 = A1.s.reg 18 := by
    exact kp 18 (fun q => by have := ab.2.2; omega) (by decide) (by decide) k18
  have nw : ∀ {x : UInt64} {o : Nat}, x.toNat = (A1.s.reg 17).toNat + o → o + 8 ≤ 16 → ∀ i : Nat, i < 8 → S.Hb (x + i.toUInt64) ∧ ¬ (S.at e).Um c (A2.s.reg 17).toNat (x + i.toUInt64) := fun hx ho i hi' => by
    have q := at_ (va := _) (i := i) (by omega) (show UInt64.toNat _ < 2 ^ 61 by rw [hx]; omega)
    rw [c17.2]
    exact um_new hT bT lo (by rw [e16]; omega) (by omega) (by rw [e16]; omega)
  have wd : ∀ {x v : UInt64} {o : Nat}, x.toNat = (A1.s.reg 17).toNat + o → o + 8 ≤ 16 → readZ A2.s.mem x 8 = v → Wd (S.Y.env j κ) ((S.at e).Wm c (A2.s.reg 17).toNat) (S.Y.fs j) A2.s.mem x 8 v := fun hx ho hv =>
    ⟨fun i hi' => by
      have := (nw hx ho i hi').2
      exact ⟨Lay.env_O.mpr (Classical.not_not.mp fun q => this (.inl q)), fun q => this (.inr (.inl (.inl ⟨j, q⟩))), fun q => this (.inr q)⟩, hv⟩
  have hb0 : S.Hb (A1.s.reg 17) := by have := (nw (x := A1.s.reg 17) (o := 0) rfl (by decide) 0 (by decide)).1; rwa [show ((0 : Nat).toUInt64) = 0 from rfl, UInt64.add_zero] at this
  have al16 := C1.runs.all.2.al
  have tg : (A1.s.reg 17 + 1) &&& 15 = 1 := UInt64.toNat_inj.mp (by rw [and15, e1']; show _ = 1; omega)
  have nn : A1.s.reg 17 + 1 ≠ nilWord := fun q => hS.nb.1 (by have := hb0; rwa [show A1.s.reg 17 = 0xDEAD0000 by rw [← UInt64.add_sub_cancel (a := A1.s.reg 17) (b := 1), q]; rfl] at this)
  have o1 : A1.s.reg 17 + 1 - 1 = A1.s.reg 17 := UInt64.add_sub_cancel _ _
  have o8 : A1.s.reg 17 + 1 + 7 = A1.s.reg 17 + 8 := by rw [UInt64.add_assoc]; rfl
  refine .inr ⟨e, ρ, A2, K2, st2.trans a3, fun i => (congrFun sl2 i).trans (a4 i), sm2.sb.trans a7, sm2.hd.trans a8, sm2.hd0.trans a9, cd.1, ⟨c17.1, r18.1⟩, fun v n1 n2 k => ?_, fun n1 k => ?_, ⟨?_, ?_⟩, fun X hX => ?_, fun R hR => r1 R (r2 R hR)⟩
  · obtain ⟨x, y⟩ := kp v n1 (by omega) (by omega) k; exact ⟨x, y.trans (a1 v (by omega))⟩
  · obtain ⟨x, y⟩ := kp 19 (Ne.symm n1) (by decide) (by decide) k; exact ⟨x, y.trans (a2 19 (by decide))⟩
  · rw [cd.2]; exact ⟨nn, tg, by rw [o1]; exact wd rfl (o := 0) (by decide) (n1.trans (a1 a ab.1)), by rw [o1]; exact hb0⟩
  · rw [cd.2]; exact ⟨nn, tg, by rw [o8]; exact wd e8 (by decide) (n2.trans (a1 b ab.2.1)), by rw [o1]; exact hb0⟩
  · refine Stp.trans (ρ' := _root_.id) (p1 X hX) ?_
    have := C1.wr (X := X.map ρ) (M' := A2.s.mem) bT (n := 16) (.inr ⟨lt, by decide, by decide⟩) (fun y _ _ h3 => n3 y fun q => h3 q) (stk_off C1.st C1.bs.bs (Nat.le_of_lt bound_n) fun y hy => n3 y fun q => (bT.hp hT).dis y ⟨by unfold Rg at q; omega, by unfold Rg at q; omega⟩ hy)
    rw [c17.2, r18.2, sm2.w]; exact this
end Mvmproof.Co.Entry
