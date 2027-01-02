import Mvmproof.Proofs.CoStep

/-!
# `%hc-frame-push` and a cons, a collection in them perhaps

`push_S`, `cons_S`: in a running coroutine, the run ends, or there is the new object, in the epoch it is then.
-/
namespace Mvmproof.Co.Entry
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Catch

variable {ι : Type} [DecidableEq ι] {S : Sys ι} {j : ι} {K : Nat → Bool} {A : Act} {κ : Nat → Ans} {c : Bc} {P : Prog} {z : Nat} {s : Stt} {l : List Ev}

theorem kck {K : Nat → Bool} : kAfter .gcCheck K = K := funext fun v => by unfold kAfter kdef; simp [defs, kO]
theorem uck (h17 : K 17 = false) (h18 : K 18 = false) : ∀ v ∈ uses .gcCheck, K v = false := fun v hv => by
  simp only [uses, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact h17
  · exact h18
/-- **A stretch of code**, from `pc` to `pc'`, the words `Y` known at its beginning. -/
structure Go (S : Sys ι) (j : ι) (c : Bc) (κ : Nat → Ans) (s : Stt) (l : List Ev) (P : Prog) (z f : Nat) (Y : UInt64 → Prop) (e : Ep) (ρ : UInt64 → UInt64) (pc : Nat) (A : Act) (K : Nat → Bool) (pc' : Nat) (A' : Act) (K' : Nat → Bool) : Prop where
  up : A'.up = A.up.map (Option.map ρ)
  sb : A'.sb = A.sb
  hd : A'.hd = A.hd
  hd0 : A'.hd0 = A.hd0
  stp : ∀ X, (∀ w ∈ X, Y w) → Stp S j c κ s l e ρ X A.s.mem A.w (A.s.reg 17) (A.s.reg 18) A'.s.mem A'.w (A'.s.reg 17) (A'.s.reg 18)
  runs : ∀ R, Runs (S.Y.env j κ) P S.gc f pc' z A' K' R → Runs (S.Y.env j κ) P S.gc f pc z A K (R.mv ρ)

theorem _root_.Mvmproof.Ends.mv_mv (R : Ends) (ρ ρ' : UInt64 → UInt64) : (R.mv ρ').mv ρ = R.mv fun x => ρ' (ρ x) := by cases R <;> rfl

theorem Go.trans {Y Y' : UInt64 → Prop} {e e' : Ep} {ρ ρ' : UInt64 → UInt64} {f pc pc' pc'' : Nat} {A' A'' : Act} {K' K'' : Nat → Bool} (h : Go S j c κ s l P z f Y e ρ pc A K pc' A' K')
    (h' : Go (S.at e) j c κ s l P z f Y' e' ρ' pc' A' K' pc'' A'' K'') (hY : ∀ x, Y x → Y' (ρ x)) : Go S j c κ s l P z f Y e' (fun x => ρ' (ρ x)) pc A K pc'' A'' K'' where
  up := by rw [h'.up, h.up, List.map_map]; exact List.map_congr_left fun x _ => by cases x <;> rfl
  sb := h'.sb.trans h.sb
  hd := h'.hd.trans h.hd
  hd0 := h'.hd0.trans h.hd0
  stp X hX := (h.stp X hX).trans (h'.stp _ fun w hw => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw; exact hY x (hX x hx))
  runs R hR := by rw [← Ends.mv_mv]; exact h.runs _ (h'.runs R hR)
theorem Go.cur {Y : UInt64 → Prop} {e : Ep} {ρ : UInt64 → UInt64} {f pc pc' : Nat} {A' : Act} {K' : Nat → Bool} (h : Go S j c κ s l P z f Y e ρ pc A K pc' A' K') : Cur (S.at e) j c κ s l A'.s.mem A'.w (A'.s.reg 17) (A'.s.reg 18) :=
  (h.stp [] fun _ h => nomatch h).cur
theorem Go.quit {Y : UInt64 → Prop} {e : Ep} {ρ : UInt64 → UInt64} {f pc pc' : Nat} {A' : Act} {K' : Nat → Bool} (h : Go S j c κ s l P z f Y e ρ pc A K pc' A' K') (q : Quit (S.at e) P j z κ s f pc' A' K') : Quit S P j z κ s f pc A K := by
  obtain ⟨R, q1, q2, q3, q4⟩ := q
  exact ⟨R, by have := h.runs R q1; rwa [q2.mv] at this, q2, q3, q4⟩

theorem Cur.hb {M : Nat → UInt8} {w : List Ev} {va vl : UInt64} (h : Cur S j c κ s l M w va vl) (bk : BcOk S j c) (md : (S.gp j).md = 2) : Hb (S.Y.env j κ) S.gc (S.W j) S.G (S.gp j) c S.h0 S.h1 S.e.d bound (S.Y.fs j) M va vl :=
  hb_of h.ok md h.runs h.bs h.st (bk.hp h.ok).dis bk.nb (bk.hp h.ok).zh.vb

/-- Code that writes the calling convention's words and new objects with their marks, in `n` bytes. -/
theorem Cur.goM {Y : UInt64 → Prop} {F : Fn} {f pc pc' : Nat} {A' : Act} {K' : Nat → Bool} (h : Cur S j c κ s l A.s.mem A.w (A.s.reg 17) (A.s.reg 18)) (bk : BcOk S j c) (al : (S.Y.lo j + z) % 8 = 0) (hF : P.fn f = some F) (hz : Fits F.n A.stack.length z) {n : UInt64} (hn : n = 0 ∨ (A.s.reg 17).toNat < (A.s.reg 18).toNat ∧ n.toNat ≤ 4096 ∧ n.toNat % 16 = 0)
    (mk : S.gc = true → (∀ b ∈ cfgWords, Mvmproof.read64 A'.s.mem b = Mvmproof.read64 A.s.mem b) → Gcp.Mkd S.G.bm S.e.d S.e.ob A'.s.mem (A.s.reg 17 + n).toNat S.h1)
    (hM : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ ((A.s.reg 17).toNat ≤ y.toNat ∧ y.toNat < (A.s.reg 17).toNat + n.toNat) → ¬ S.Bb y → A'.s.mem y.toNat = A.s.mem y.toNat) (sm : Entry.Same A A') (r17 : A'.s.reg 17 = A.s.reg 17 + n) (r18 : A'.s.reg 18 = A.s.reg 18)
    (r : ∀ R, Runs (S.Y.env j κ) P S.gc f pc' z A' K' R → Runs (S.Y.env j κ) P S.gc f pc z A K R) : Go S j c κ s l P z f Y S.e _root_.id pc A K pc' A' K' where
  up := by rw [Option.map_id, List.map_id]; exact sm.up
  sb := sm.sb
  hd := sm.hd
  hd0 := sm.hd0
  stp X _ := by
    have hS := h.ok
    have := h.wrM (X := X) (M' := A'.s.mem) bk hn mk (fun y h1 _ h3 h4 => hM y h1 h3 h4) (stk_off h.st h.bs.bs (Nat.le_of_lt bound_n) fun y hy => hM y ((hS.O ((bk.hp hS).zh.V y (.inl hy))).2 j) (fun q => by
      have lo := h.runs.all.2.lo; have hi := h.runs.all.2.hi
      rcases hn with rfl | hn
      · exact absurd q.2 (Nat.not_lt.mpr q.1)
      · exact (bk.hp hS).dis y ⟨by omega, by omega⟩ hy) (bk.nb y hy))
    rw [r17, r18, sm.w]; exact this
  runs R hR := .still hF hz ⟨h.ok.al j, al⟩ (r R hR)
/-- Code that writes the calling convention's words. -/
theorem Cur.go {Y : UInt64 → Prop} {F : Fn} {f pc pc' : Nat} {A' : Act} {K' : Nat → Bool} (h : Cur S j c κ s l A.s.mem A.w (A.s.reg 17) (A.s.reg 18)) (bk : BcOk S j c) (al : (S.Y.lo j + z) % 8 = 0) (hF : P.fn f = some F) (hz : Fits F.n A.stack.length z)
    (hM : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A'.s.mem y.toNat = A.s.mem y.toNat) (sm : Entry.Same A A') (r17 : A'.s.reg 17 = A.s.reg 17) (r18 : A'.s.reg 18 = A.s.reg 18)
    (r : ∀ R, Runs (S.Y.env j κ) P S.gc f pc' z A' K' R → Runs (S.Y.env j κ) P S.gc f pc z A K R) : Go S j c κ s l P z f Y S.e _root_.id pc A K pc' A' K' :=
  h.goM bk al hF hz (n := 0) (.inl rfl) (fun g cg => by
    rw [UInt64.add_zero]
    exact (h.runs.all.2.mks g).sameU h.ok.bm.1.ok cg (fun y hy => hM y (h.runs.all.nbc h.ok (.inl hy) j)) fun y hy => hM y (h.runs.all.nbc h.ok (.inr ⟨g, hy⟩) j)) (fun y h1 _ _ => hM y h1) sm (by rw [r17, UInt64.add_zero]) r18 r

/-- Every object marked is one known from here on. -/
theorem Cur.goK {Y : UInt64 → Prop} {F : Fn} {f pc : Nat} (h : Cur S j c κ s l A.s.mem A.w (A.s.reg 17) (A.s.reg 18)) (bk : BcOk S j c) (al : (S.Y.lo j + z) % 8 = 0) (hF : P.fn f = some F) (hz : Fits F.n A.stack.length z) : Go S j c κ s l P z f Y (S.emk A.s.mem) _root_.id pc A K pc A K where
  up := by rw [Option.map_id, List.map_id]
  sb := rfl
  hd := rfl
  hd0 := rfl
  stp _ _ := h.mark bk
  runs _ hR := .still hF hz ⟨h.ok.al j, al⟩ hR

/-- A heap check. -/
theorem Cur.chk {F : Fn} {f pc sz : Nat} {o : Op} (h : Cur S j c κ s l A.s.mem A.w (A.s.reg 17) (A.s.reg 18)) (bk : BcOk S j c) (md : (S.gp j).md = 2) (al : (S.Y.lo j + z) % 8 = 0) (sb : A.sb = S.sb j)
    (hF : P.fn f = some F) (hz : Fits F.n A.stack.length z) (i0 : F.body[pc]? = some (.op o)) (ho : szO o = some sz) (ok : o.ok) (hu : ∀ v ∈ uses o, K v = false) (vk : Vk K A) :
    Quit S P j z κ s f pc A K ∨ ∃ e ρ A1, Ckd S κ F.n K A e ρ A1 ∧ (A1.s.reg 17).toNat + sz < (A1.s.reg 18).toNat ∧ Go S j c κ s l P z f (Kn F.n K A) e ρ pc A K (pc + 1) A1 (kAfter o K) := by
  rcases h.check (P := P) bk md al sb hF hz i0 ho ok hu vk with q | ⟨e, ρ, A1, ck, lt, p, r⟩
  · exact .inl q
  · obtain ⟨-, -, -, -, a5, -, a7, a8, a9⟩ := ck.act
    exact .inr ⟨e, ρ, A1, ck, lt, a5, a7, a8, a9, p, r⟩

/-- **`%hc-frame-push`.** -/
theorem push_S (h : Cur S j c κ s l A.s.mem A.w (A.s.reg 17) (A.s.reg 18)) (H : Fns P) (hb : BFns P) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2) (bk : BcOk S j c) (md : (S.gp j).md = 2) (al : (S.Y.lo j + z) % 8 = 0)
    (sb : A.sb = S.sb j) (s0 : A.stack = []) (hd : A.hd = A.hd0) (hz : 2300 ≤ z) (k0 : K 0 = false) (k17 : K 17 = false) (k18 : K 18 = false) (k19 : K 19 = false ∧ A.s.reg 19 = nilWord)
    (na : readZ A.s.mem (S.Y.fs j + nargsA) 4 = 1) (nx : S.gc = true → Gcp.Nf S.G.bm (A.s.reg 0)) :
    Quit S P j z κ s framePush 0 A K ∨
    ∃ e ρ s1 K1 w1, Runs (S.Y.env j κ) P S.gc framePush 0 z A K (.moved ρ (.ret s1 K1 (S.sb j) w1)) ∧ (K1 16 = false ∧ s1.reg 16 ≠ 195932341) ∧ K1 17 = false ∧ K1 18 = false ∧ (K1 19 = false ∧ s1.reg 19 = nilWord) ∧
      ∀ X, (∀ w ∈ X, some w ∈ A.up) → Stp S j c κ s l e ρ X A.s.mem A.w (A.s.reg 17) (A.s.reg 18) s1.mem w1 (s1.reg 17) (s1.reg 18) := by
  have hS := h.ok
  have hF : P.fn framePush = some framePushF := hc (framePush, framePushF) (by simp [Catch.all])
  have fs : A.sb.fs = S.Y.fs j := by rw [sb]; rfl
  obtain ⟨A1, K1, u, t1, ft, sl0, sl1, un, sm1, k4, k16, r17, r18, r19, H1, m1, r1⟩ := push_a (gc := S.gc) (z := z) H hb hc (by rw [fs]; exact h.hb bk md) solo_kb s0 hz ⟨k0, rfl⟩ ⟨k17, rfl⟩ ⟨k18, rfl⟩ k19 (by rw [fs]; exact na)
  rw [fs] at m1 H1
  have p1 : ∀ X, Stp S j c κ s l S.e _root_.id X A.s.mem A.w (A.s.reg 17) (A.s.reg 18) A1.s.mem A1.w (A1.s.reg 17) (A1.s.reg 18) := fun X => by
    have := h.wr (X := X) (M' := A1.s.mem) bk (fun y h1 h2 => m1 y h1 h2) H1.st
    rw [r17.2, r18.2, sm1.w]; exact this
  rcases (p1 []).cur.check (P := P) (f := framePush) (pc := 64) (z := z) (o := .gcCheck) (A := A1) (K := K1) (bk.at _) md al (sm1.sb.trans sb) hF (by rw [t1]; exact ft) rfl rfl trivial (uck r17.1 r18.1) ⟨r17.1, r18.1, r19⟩ with ⟨R', q1, q2, q3, q4⟩ | ⟨e, ρ, A2, ck, lt, p2, r2⟩
  · exact .inl ⟨R', r1 _ q1, q2, q3, q4⟩
  rw [kck] at r2
  obtain ⟨a1, a2, a3, a4, -, -, a7, a8, a9⟩ := ck.act
  have fs2 : A2.sb.fs = S.Y.fs j := by rw [a7, sm1.sb, fs]
  have C2 := (p2 [] fun _ h => nomatch h).cur
  obtain ⟨s1, K2, r3, v16, v17, v18, v19, H3, m3⟩ := push_b (gc := S.gc) (z := z) (A := A2) (K := K1) H hb hc (by rw [fs2]; exact C2.hb ((bk.at _).at _) md) solo_kb (by rw [a3, t1]; rfl) (by rw [a8, a9, sm1.hd, sm1.hd0]; exact hd) hz ft lt
    (by rw [a4, sl0]; rfl) (by rw [a4, sl1]; rfl) ⟨k4.1, fun g => by rw [a1 4 (by decide)]; exact ck.nf (.reg (by decide) k4.1) (by rw [k4.2]; exact nx g)⟩ k16 ⟨r17.1, rfl⟩ ⟨r18.1, rfl⟩ ⟨r19.1, (a2 19 (by decide)).trans r19.2⟩
  rw [fs2] at m3 H3
  have p3 : ∀ X, Stp (S.at e) j c κ s l e _root_.id X A2.s.mem A2.w (A2.s.reg 17) (A2.s.reg 18) s1.mem A2.w (s1.reg 17) (s1.reg 18) := fun X => by
    have := C2.wrM (X := X) (M' := s1.mem) ((bk.at _).at _) (n := 16) (.inr ⟨lt, by decide, by decide⟩) (fun g _ => H3.rm.mks g) (fun y h1 h2 h3 h4 => m3 y h1 h2 (fun q => h3 q) h4) H3.st
    rw [v17.2, v18.2]; exact this
  rw [a7, sm1.sb, sb] at r3
  refine .inr ⟨e, ρ, s1, K2, A2.w, r1 _ (r2 _ r3), ⟨v16.1, by rw [v16.2]; exact ck.ne (by decide) (.slot (i := 1) (by decide) sl1) un⟩, v17.1, v18.1, v19, fun X hX => ?_⟩
  exact ((p1 X).trans (p2 _ fun w hw => by
    rw [List.map_id] at hw
    exact .up (by rw [sm1.up]; exact hX w hw))).trans (p3 _)

/-- **A cons, with its check.** -/
theorem cons_S {F : Fn} {f pc d a b : Nat} (h : Cur S j c κ s l A.s.mem A.w (A.s.reg 17) (A.s.reg 18)) (bk : BcOk S j c) (md : (S.gp j).md = 2) (al : (S.Y.lo j + z) % 8 = 0) (sb : A.sb = S.sb j) (hF : P.fn f = some F)
    (hz : Fits F.n A.stack.length z) (i0 : F.body[pc]? = some (.op .gcCheck)) (i1 : F.body[pc + 1]? = some (.op (.cons d a b))) (ok : (okReg d ∧ d ≠ 17) ∧ okReg a ∧ okReg b) (ab : a < 9 ∧ b < 17 ∧ d < 17) (k17 : K 17 = false) (k18 : K 18 = false) (k19 : K 19 = false ∧ A.s.reg 19 = nilWord)
    (ka : K a = false) (kb : K b = false) (nf : S.gc = true → Gcp.Nf S.G.bm (A.s.reg a)) :
    Quit S P j z κ s f pc A K ∨
    ∃ e ρ A2 K2, Go S j c κ s l P z f (Kn F.n K A) e ρ pc A K (pc + 2) A2 K2 ∧ A2.stack = A.stack.map (Option.map ρ) ∧ (∀ i, A2.slot i = (A.slot i).map ρ) ∧ K2 d = false ∧ (K2 17 = false ∧ K2 18 = false) ∧
      (∀ v, v ≠ d → v < 16 → K v = false → K2 v = false ∧ A2.s.reg v = ρ (A.s.reg v)) ∧ (d ≠ 19 → K 19 = false → K2 19 = false ∧ A2.s.reg 19 = A.s.reg 19) ∧
      (Car (S.Y.env j κ) ((S.at e).Wm c (A2.s.reg 17).toNat) e.ob (S.Y.fs j) A2.s.mem (A2.s.reg d) (ρ (A.s.reg a)) ∧ Cdr (S.Y.env j κ) ((S.at e).Wm c (A2.s.reg 17).toNat) e.ob (S.Y.fs j) A2.s.mem (A2.s.reg d) (ρ (A.s.reg b))) := by
  have hS := h.ok
  rcases h.chk (P := P) (o := .gcCheck) bk md al sb hF hz i0 rfl trivial (uck k17 k18) ⟨k17, k18, k19⟩ with q | ⟨e, ρ, A1, ck, lt, G1⟩
  · exact .inl q
  rw [kck] at G1
  obtain ⟨a1, a2, a3, a4, -, -, a7, a8, a9⟩ := ck.act
  have C1 := G1.cur
  have hT := C1.ok
  have bT := bk.at e
  have fs1 : A1.sb.fs = S.Y.fs j := by rw [a7, sb]; rfl
  have H1 := C1.hb bT md
  obtain ⟨A2, K2, st2, sl2, sm2, m2, cd, c17, kp, r2⟩ := cons_op (pc := pc + 1) (A := A1) (K := K) (by rw [fs1]; exact H1.cx.g.w) (by rw [fs1]; exact H1.rm) lt hF (by rw [a3, List.length_map]; exact hz) i1 ok ⟨k17, rfl⟩ ka kb fun g => by rw [a1 a (by omega)]; exact ck.nf (.reg ab.1 ka) (nf g)
  have v1 := H1.rm.va_; have v2 := H1.rm.vl_; have hi := H1.rm.hi; have lo := H1.rm.lo
  obtain ⟨n1, n2, n3⟩ := cons_mem (M := A1.s.mem) (x := A1.s.reg a) (y := A1.s.reg b) v1
  have rn : ∀ {x : UInt64} {o : Nat}, x.toNat = (A1.s.reg 17).toNat + o → o + 8 ≤ 16 → readZ A2.s.mem x 8 = readZ (Mvmproof.write64 (Mvmproof.write64 A1.s.mem (A1.s.reg 17) (A1.s.reg a)) (A1.s.reg 17 + 8) (A1.s.reg b)) x 8 := fun hx ho =>
    readZ_congr fun i hi' => m2.1 _ (H1.rm.bm.hp _ (by rw [at_ (by omega) (by omega)]; omega) (by rw [at_ (by omega) (by omega)]; omega)).2.2.2
  have e16 : (A1.s.reg 17 + 16).toNat = (A1.s.reg 17).toNat + 16 := nt_add (by show _ + 16 < _; omega)
  have e8 : (A1.s.reg 17 + 8).toNat = (A1.s.reg 17).toNat + 8 := nt_add (by show _ + 8 < _; omega)
  replace n1 := (rn (x := A1.s.reg 17) (o := 0) rfl (by decide)).trans n1
  replace n2 := (rn e8 (by decide)).trans n2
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
  have nn : A1.s.reg 17 + 1 ≠ nilWord := fun q => (hS.hb hb0).2.2.2.2.1 (by rw [← UInt64.add_sub_cancel (a := A1.s.reg 17) (b := 1), q]; rfl)
  have o1 : A1.s.reg 17 + 1 - 1 = A1.s.reg 17 := UInt64.add_sub_cancel _ _
  have o8 : A1.s.reg 17 + 1 + 7 = A1.s.reg 17 + 8 := by rw [UInt64.add_assoc]; rfl
  have G2 : Go (S.at e) j c κ s l P z f (fun _ => True) e _root_.id (pc + 1) A1 K (pc + 2) A2 K2 := C1.goM bT al hF (by rw [a3, List.length_map]; exact hz) (n := 16) (.inr ⟨lt, by decide, by decide⟩) (fun g _ => by rw [e16]; exact (m2.2 g).1) (fun y _ h3 h4 => (m2.1 y h4).trans (n3 y fun q => h3 q)) sm2 c17.2 r18.2 r2
  have mk : ((S.at e).emk A2.s.mem).ob true (A1.s.reg 17) := ⟨hb0, fun g => (m2.2 g).2⟩
  refine .inr ⟨(S.at e).emk A2.s.mem, ρ, A2, K2, (G1.trans G2 fun _ _ => trivial).trans (G2.cur.goK (S := S.at e) (Y := fun _ => True) bT al hF (by rw [st2, a3, List.length_map]; exact hz)) fun _ _ => trivial, st2.trans a3, fun i => (congrFun sl2 i).trans (a4 i), cd.1, ⟨c17.1, r18.1⟩, fun v n1 n2 k => ?_, fun n1 k => ?_, ⟨?_, ?_⟩⟩
  · obtain ⟨x, y⟩ := kp v n1 (by omega) (by omega) k; exact ⟨x, y.trans (a1 v (by omega))⟩
  · obtain ⟨x, y⟩ := kp 19 (Ne.symm n1) (by decide) (by decide) k; exact ⟨x, y.trans (a2 19 (by decide))⟩
  · rw [cd.2]; exact ⟨nn, tg, by rw [o1]; exact wd rfl (o := 0) (by decide) (n1.trans (a1 a (by omega))), by rw [o1]; exact mk⟩
  · rw [cd.2]; exact ⟨nn, tg, by rw [o8]; exact wd e8 (by decide) (n2.trans (a1 b ab.2.1)), by rw [o1]; exact mk⟩
end Mvmproof.Co.Entry
