import Mvmproof.Proofs.WayRun

/-!
# Back from a collection, while other threads run

* `to_run`: the flag is given back, and those that wait are woken, to 0x13c; as soon as the flag is clear the others run again;
* `to_ret`: the registers, and the return.
-/
namespace Mvmproof.Thr
open Mvmproof Mvmproof.Gcp

goes_def sJ := Cs.goes swD 15 [] 316 (Cs.at 0) []

variable [Gca] [Hosted]
section
variable {κ : Nat → Ans} {L : Wl} {W : Om κ L} {c0 : Nat} {s s' : Stw.S} {x y : Cf} {C C0 : Rcx} {cnt : UInt64} {m0 m : X} {w w' : Ws} {F : Rl} {z : Nat} {M M' : Nat → UInt8}

/-! ## The flag is given back -/

/-- What the first thread writes then. -/
def rlW (F : Rl) (z : Nat) : Prop := ∃ k ∈ [0, 1, 3, 4], Bw (F.w k) z

/-- What holds meanwhile: nothing else has changed, and region 0's block has the frontier and the limit when the thread has written them; at the end the flag is clear. -/
structure Rs {κ : Nat → Ans} (L : Wl) (W : Om κ L) (F : Rl) (w0 : Ws) (s : Stw.S) (w : Ws) : Prop where
  mem : ∀ z, ¬ W.U z → ¬ rlW F z → w.mem z = w0.mem z
  bl : (s.th 0).pc = .run → read64 w.mem (F.w 0) = F.R0 12 ∧ read64 w.mem (F.w 1) = F.R0 14 ∧ read64 w.mem (F.w 4) = 0

/-- The words of this piece are not the others'. -/
theorem rel_mine (ok : L.Ok) (h0 : 0 < L.n) (hw : ∀ z, W.W z → ∀ a, a.ok L.n → ¬ L.has a z) (f : F.Of L) {k : Nat} (hk : k ∈ [0, 1, 2, 3, 4, 5]) (hz : Bw (F.w k) z) : ¬ W.U z := fun q => by
  have h := f.has ((ok.rb 0 h0).mpr rfl) (k := k) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega) hz
  have o : (Lc.ok L.n ((Rl.kd k).at 0)) ∧ ((Rl.kd k).at 0).oth = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨h0, rfl⟩
    · exact ⟨(by decide : 1 < 2), rfl⟩
    · exact ⟨(by decide : 0 < 2), rfl⟩
    · exact ⟨⟨h0, (by decide : 0 < 2)⟩, rfl⟩
    · exact ⟨(by decide : 0 < 7), rfl⟩
    · exact ⟨(by decide : 0 < 4), rfl⟩
  rcases (W.sub q).kd with q | ⟨b, hb, h', o'⟩
  · exact hw z q _ o.1 h
  · rw [ok.sep _ b o.1 hb z h h', o'] at o; cases o.2

/-- **The flag is given back**, whatever the others do, that run again as soon as it is. -/
theorem to_run (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (hw : ∀ z, W.W z → ∀ a, a.ok L.n → ¬ L.has a z) (A : Sit L c0 s x.w (x.as (.rl F))) (hp : (s.th 0).pc = .front) :
    Wk κ L W (fun y => ∃ s', Sit L c0 s' y.w (y.as .prog) ∧ (s'.th 0).pc = .run ∧ s'.count = s.count ∧ (y.w.m 0).rip = F.A + 0x13c ∧ F.Done (y.w.m 0) ∧ Rs L W F x.w s' y.w) x := by
  have h0 := A.reach.pos
  have q := A.all.is 0 h0; rw [show x.as (.rl F) 0 = _ from upt_at _ _ _] at q
  obtain ⟨-, k, f, -, -⟩ := q
  have wk : ∀ {i}, i ∈ [0, 1, 2, 3, 4, 5] → i < relW.length := fun h => (by decide : ∀ i ∈ [0, 1, 2, 3, 4, 5], i < relW.length) _ h
  have kp : ∀ {i} {M M' : Nat → UInt8}, i ∈ [0, 1, 2, 3, 4, 5] → (∀ z, ¬ W.U z → M' z = M z) → read64 M' (F.w i) = read64 M (F.w i) := fun hi e =>
    rd_bytes (k.ln _ (wk hi)) fun z hz => e z (rel_mine ok h0 hw f hi hz)
  refine (piece_until (J := Rs L W F x.w) ok hκ h0 ?_ ?_ A ⟨fun _ _ _ => rfl, fun e => by rw [hp] at e; cases e⟩).mono fun y ⟨s', D, fi, j⟩ => ?_
  · intro s s' w w' j e
    exact ⟨fun z h1 h2 => (e.mem z h1).trans (j.mem z h1 h2), fun p => let ⟨a, b, c⟩ := j.bl (by rw [← e.me]; exact p); ⟨(kp (by decide) e.mem).trans a, (kp (by decide) e.mem).trans b, (kp (by decide) e.mem).trans c⟩⟩
  · intro s s' w w' R j A hr nf mv B ⟨y, l, o, e⟩
    subst e
    have a := A.all.is 0 h0; rw [hr] at a
    obtain ⟨-, -, -, a, -⟩ := a
    rw [← f.code, ← f.base] at o
    obtain ⟨t, ht, kt⟩ := (Rl.did k hκ a nf o).kept
    have km : ∀ i ∈ relMay t, i ∈ [0, 1, 3, 4] := by
      have : ∀ t, relMay t ⊆ [0, 1, 3, 4] := fun
        | 0 | 1 => by decide
        | _ + 2 => nofun
      exact fun i hi => this t hi
    refine ⟨fun z h1 h2 => (kt z fun i hi hb => h2 ⟨i, km i hi, hb⟩).trans (j.mem z h1 h2), fun p => ?_⟩
    have a' := B.all.is 0 h0; rw [hr] at a'
    -- where it was: the model's step
    have pc : (s.th 0).pc = .front ∨ (s.th 0).pc = .clear ∨ (s.th 0).pc = .run := by
      rw [← ht]; match t with | 0 => exact .inl rfl | 1 => exact .inr (.inl rfl) | _ + 2 => exact .inr (.inr rfl)
    have mv : (s.th 0).pc = .run ∨ (s.th 0).pc = .clear ∧ s'.flag = none := by
      have hn : ¬ L.n ≤ 0 := by omega
      rcases pc with q | q | q
      rotate_right
      · exact .inl q
      all_goals
        rcases mv with e | ⟨a, e⟩
        · subst e; rw [q] at p; cases p
        simp only [Stw.next, q, hn, ↓reduceIte] at e
        cases e
      · simp [Stw.S.put, Stw.upd] at p
      · exact .inr ⟨q, rfl⟩
    rcases mv with p0 | ⟨p0, fn⟩
    · obtain ⟨b1, b2, b3⟩ := j.bl p0
      have no : relMay t = [] := by
        have := Rl.pl2 t (ht.trans p0)
        match t, this with | _ + 2, _ => rfl
      have e : (w.put 0 y l).mem = w.mem := funext fun z => kt z (by rw [no]; exact nofun)
      rw [e]; exact ⟨b1, b2, b3⟩
    · have P := a.pub p0
      have t1 := Rl.pl1 t (ht.trans p0)
      have kr : ∀ i ∈ [0, 1], read64 (w.put 0 y l).mem (F.w i) = read64 w.mem (F.w i) := fun i hi =>
        Keeps.rd k.env kt ((by decide : ∀ i ∈ [0, 1], i < relE.W.length) i hi) (by rw [t1]; exact (by decide : ∀ i ∈ [0, 1], ((relMay 1).all fun k => decide (k < relE.W.length) && k != i) = true) i hi)
      exact ⟨(kr 0 (by decide)).trans P.front, (kr 1 (by decide)).trans P.limit, B.all.flag.mp fn⟩
  · have g := D.all.gave h0 (upt_at _ _ _) fi
    rw [Cf.upt_as] at g
    refine ⟨s', ⟨D.reach, g.2.2⟩, g.1, ?_, fi, g.2.1, j⟩
    exact same_count A.all D.all (by rw [show x.as (.rl F) 0 = _ from upt_at _ _ _]; exact nofun) (by rw [show y.as (.rl F) 0 = _ from upt_at _ _ _]; exact nofun)
      (rd_bytes (ok.ln (.r0 0) (by decide : 0 < 2)) fun z hz => j.mem z (rel_mine ok h0 hw f (k := 2) (by decide) hz) fun ⟨i, hi, c⟩ =>
        Gcp.Ap.not (k.ap 2 (by decide) i (wk ((by decide : ∀ i ∈ [0, 1, 3, 4], i ∈ [0, 1, 2, 3, 4, 5]) i hi)) ((by decide : ∀ i ∈ [0, 1, 3, 4], 2 ≠ i) i hi)) hz c)

/-! ## The registers, and the return -/

/-- What holds with others about holds with none. -/
theorem ok_none (o : Oth) (h : @Rcx.Ok o C) : @Rcx.Ok .none C :=
  @Rcx.Ok.mk .none C (@Rcx.Ok.ok o C h) (@Rcx.Ok.wf o C h) (@Rcx.Ok.fit o C h) (@Rcx.Ok.kp o C h) (@Rcx.Ok.own o C h) (@Rcx.Ok.gs o C h) (@Rcx.Ok.rt o C h) (@Rcx.Ok.rp o C h) (@Rcx.Ok.xs o C h) (@Rcx.Ok.xw o C h)
    (fun _ _ => id) (fun _ _ _ _ => id) (fun _ _ _ _ _ _ _ => id) fun _ _ => ⟨id, id⟩
theorem fin_none (o : Oth) (h : @Rcx.Fin0 _ o C) : @Rcx.Fin0 _ .none C :=
  @Rcx.Fin0.mk _ .none C (@Rcx.Fin0.k0 _ o C h) (@Rcx.Fin0.kw _ o C h) (@Rcx.Fin0.ap0 _ o C h) (@Rcx.Fin0.dj _ o C h) (@Rcx.Fin0.reg _ o C h) (@Rcx.Fin0.d88 _ o C h) (@Rcx.Fin0.n _ o C h) (@Rcx.Fin0.te _ o C h) (@Rcx.Fin0.tm _ o C h) (@Rcx.Fin0.big _ o C h) (@Rcx.Fin0.al _ o C h)
    (@Rcx.Fin0.cv _ o C h) (@Rcx.Fin0.c88 _ o C h) (@Rcx.Fin0.arm _ o C h) (@Rcx.Fin0.tb _ o C h) (@Rcx.Fin0.fc _ o C h) (@Rcx.Fin0.lb _ o C h) (@Rcx.Fin0.fr _ o C h) fun _ _ _ _ _ => ⟨id, id⟩

/-- The words of region 0's block, the count that is noted and the flag, by the collector's names. -/
theorem rl_wd {R0 : Nat → UInt64} : (rlOf C R0).w 0 = C.wd 4 ∧ (rlOf C R0).w 1 = C.wd 5 ∧ (rlOf C R0).w 3 = C.wd 8 ∧ (rlOf C R0).w 4 = C.wd 6 := ⟨rfl, rfl, rfl, rfl⟩
theorem rlW_wd {R0 : Nat → UInt64} (h : rlW (rlOf C R0) z) : ∃ i, i ∈ [4, 5, 6, 8] ∧ Bw (C.wd i) z := by
  obtain ⟨k, hk, h⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact ⟨4, by decide, h⟩
  · exact ⟨5, by decide, h⟩
  · exact ⟨8, by decide, h⟩
  · exact ⟨6, by decide, h⟩
theorem wd_rlW {R0 : Nat → UInt64} {i : Nat} (hi : i ∈ [4, 5, 6, 8]) (h : Bw (C.wd i) z) : rlW (rlOf C R0) z := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, h⟩
  · exact ⟨1, by decide, h⟩
  · exact ⟨4, by decide, h⟩
  · exact ⟨3, by decide, h⟩

/-- What is in the words that are written, when the flag has been given back. -/
def Vr (C : Rcx) (p : Nat) : Nat → UInt64 := set (set (set (set (Vy C p) 4 (UInt64.ofNat p)) 5 (UInt64.ofNat (C.lm p))) 8 (Vy C p 3)) 6 0

theorem Vr_v {p : Nat} : Vr C p 4 = UInt64.ofNat p ∧ Vr C p 5 = UInt64.ofNat (C.lm p) ∧ Vr C p 6 = 0 ∧ Vr C p 8 = Vy C p 3 := by
  unfold Vr
  generalize Vy C p = V
  generalize UInt64.ofNat p = a
  generalize UInt64.ofNat (C.lm p) = b
  unfold Gcp.set
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  · rw [ite_eq_left rfl]
  · rw [ite_eq_right (by decide), ite_eq_left rfl]

/-- **When the flag has been given back**, memory is what the collector left and the words of this piece, but for what is others' to write. -/
theorem back_mm {o : Oth} {R0 : Nat → UInt64} {p : Nat} {M1 : Nat → UInt8} (hC : @Rcx.Ok o C) (hf : @Rcx.Fin0 _ o C) (h : Mm C M1 C.G.Qz (Vy C p) M)
    (r4 : read64 M' (C.wd 4) = UInt64.ofNat p) (r5 : read64 M' (C.wd 5) = UInt64.ofNat (C.lm p)) (r8 : read64 M' (C.wd 8) = Vy C p 3) (r6 : read64 M' (C.wd 6) = 0) :
    ∃ N, Mm C M1 C.G.Qz (Vr C p) N ∧ (∀ z, rlW (rlOf C R0) z → N z = M' z) ∧ ∀ z, ¬ rlW (rlOf C R0) z → N z = M z := by
  classical
  letI := o
  let N : Nat → UInt8 := fun z => if rlW (rlOf C R0) z then M' z else M z
  have n1 : ∀ z, rlW (rlOf C R0) z → N z = M' z := fun z h => ite_eq_left h
  have n2 : ∀ z, ¬ rlW (rlOf C R0) z → N z = M z := fun z h => ite_eq_right h
  have v := Vr_v (C := C) (p := p)
  have s44 : ∀ i ∈ [4, 5, 6, 8], i < nW := fun i hi => nW_i Hosted.no ((by decide : ∀ i ∈ [4, 5, 6, 8], i < 44) i hi)
  refine ⟨N, ⟨fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun i hi => ?_⟩, n1, n2⟩
  · refine (n2 a fun c => h2 ?_).trans (h.fr a h1 h2)
    obtain ⟨i, hi, c⟩ := rlW_wd c
    exact .inr ⟨i, s44 i hi, c⟩
  · refine (n2 a fun c => ?_).trans (h.zr a h1 h2)
    obtain ⟨i, hi, c⟩ := rlW_wd c
    exact hf.nz hC (Kw.at (hf.kw i (s44 i hi)).1 (hf.kw i (s44 i hi)).2 c) h2
  · by_cases c : i ∈ [4, 5, 6, 8]
    · refine (Gcp.rd_bytes (hf.kw i hi).2 fun z hz => n1 z (wd_rlW c hz)).trans ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at c
      rcases c with rfl | rfl | rfl | rfl
      · exact r4.trans v.1.symm
      · exact r5.trans v.2.1.symm
      · exact r6.trans v.2.2.1.symm
      · exact r8.trans v.2.2.2.symm
    · refine (Gcp.rd_bytes (hf.kw i hi).2 fun z hz => n2 z fun q => ?_).trans ((h.v i hi).trans ?_)
      · obtain ⟨j, hj, q⟩ := rlW_wd q
        exact Gcp.Ap.not (hf.apn hi (s44 j hj) fun e => c (e ▸ hj)) hz q
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at c
        unfold Vr Gcp.set
        rw [ite_eq_right c.2.2.1, ite_eq_right c.2.2.2, ite_eq_right c.2.1, ite_eq_right c.1]

/-- The others, when the flag has been given back: what they may write, and what was not said of memory when they had stopped (`o`). -/
@[reducible] def Wl.back (L : Wl) (W : Om κ L) (o : Oth) : Oth := ⟨fun z => W.U z ∨ @Oth.D o z, fun y => ∃ a, a.ok L.n ∧ a ≠ .sk 0 ∧ L.has a y, fun _ => False, fun _ h => h.elim⟩

/-- **The registers, and back to where the collector was called from.** -/
theorem to_ret {o : Oth} {s0 : UInt64} {L1 : List Ob} {S : Nat → Prop} {p : Nat} {M1 : Nat → UInt8} {m1 : X} (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (O : One L W C0 cnt) (cd : C.code = L.code) (bs : C.base = L.base)
    (fr : ∀ y, C.bp.toNat ≤ y → y < C.bp.toNat + 104 → @Oth.Free (L.back W o) y) (fw : ∀ i, i = 7 ∨ i = 9 → ∀ y, Bw (C.wd i) y → @Oth.Free (L.back W o) y) (fs : ∀ y, ¬ Off C.sp 15 y → @Oth.Free (L.back W o) y)
    (hC : @Rcx.All _ o C s0) (hf : @Rcx.Fin0 _ o C) (hc : C.CodeS) (hA : 699 ≤ C.A) (he : Ended C L1 S p M1) (lt : p < C.lim) (h : Tl C M1 C.G.Qz (Vy C p) (Rd C p) (C.A - 699) 213 m1) (e : w.m 0 = @X.lay o m1 w.mem) 
    (A : Sit L c0 s x.w (x.as .prog)) (hr : (x.w.m 0).rip = C.A - 699 + 0x13c) (d : (rlOf C (w.m 0).reg).Done (x.w.m 0)) (rs : Rs L W (rlOf C (w.m 0).reg) w s x.w) (hp : (s.th 0).pc = .run) :
    Wk κ L W (fun y => ∃ s', Sit L c0 s' y.w (y.as .prog) ∧ (s'.th 0).pc = .run ∧ s'.count = s.count ∧ ∃ f N m5, f 0 = C.z.2.2.2 0 ∧ Gcp.Ret (hiR C f) p M1 N m5 ∧ y.w.m 0 = @X.lay (L.back W o) m5 y.w.mem) x := by
  obtain ⟨M, R, hM, hR, H⟩ := h
  have rg : (w.m 0).reg = m1.reg := by rw [e]; rfl
  have hk := @Rcx.All.ok _ o _ _ hC
  have g12 : (w.m 0).reg 12 = UInt64.ofNat p := by rw [rg, H.reg 12 (by decide) (by decide)]; exact hR.r12
  have g14 : (w.m 0).reg 14 = UInt64.ofNat (C.lm p) := by rw [rg, H.reg 14 (by decide) (by decide)]; exact hR.r14
  have g5 : (w.m 0).reg 5 = C.bp := by rw [rg, H.reg 5 (by decide) (by decide)]; exact hR.r5
  have g4 : (w.m 0).reg 4 = C.sp := by rw [rg, H.stk.rsp]; exact UInt64.sub_zero _
  obtain ⟨b0, b1, b4⟩ := rs.bl hp
  obtain ⟨N, hN, n1, n2⟩ := back_mm (R0 := (w.m 0).reg) (M' := x.w.mem) hk hf hM (b0.trans g12) (b1.trans g14) d.noted b4
  -- the machine as it would be with nobody else about
  have hsg := H.sg; have hstk := H.stk.oth
  letI := L.back W o
  let m2 : X := { x.w.m 0 with mem := lay N x.w.mem }
  have e2 : x.w.m 0 = m2.lay x.w.mem := by
    show x.w.m 0 = { x.w.m 0 with mem := lay x.w.mem (lay N x.w.mem) }
    rw [lay_lay, lay_self]; rfl
  have k := fun i hi => (d.kept i hi : (x.w.m 0).reg i = (w.m 0).reg i)
  let f : Nat → UInt64 := fun p => (x.w.m 0).reg (p + 15)
  have f0 : f 0 = C.z.2.2.2 0 := ((k 15 (by decide)).trans (congrFun rg 15)).trans (congrArg (·.2.2.2 0) hsg)
  have H2 : Pt (C.A - 699) C.sp 15 (C.z.1, C.z.2.1, C.z.2.2.1, f) 316 N (x.w.m 0).reg [] m2 := by
    have sg : Sgs m2 = (C.z.1, C.z.2.1, C.z.2.2.1, f) := congrArg (fun q : UInt64 × UInt64 × (Nat → XV) => (q.1, q.2.1, q.2.2, f)) d.sg
    refine .mkh Hosted.no hr ⟨fun _ _ => rfl, ((k 4 (by decide)).trans g4).trans (UInt64.sub_zero _).symm, trivial, (by decide : 0 ≤ 15), fun a ha => ?_⟩ (fun _ _ _ => rfl) sg
    show lay N x.w.mem a = N a
    by_cases c : W.U a ∨ @Oth.D o a
    · exact lay_in c
    refine (lay_out (g := N) (M := x.w.mem) c).trans ?_
    by_cases q : rlW (rlOf C (w.m 0).reg) a
    · exact (n1 a q).symm
    refine (rs.mem a (fun d => c (.inl d)) q).trans (.trans ?_ (n2 a q).symm)
    have : w.mem = @lay o w.mem m1.mem := congrArg X.mem e
    exact ((congrFun this a).trans (@lay_out _ o w.mem m1.mem a fun q => c (.inr q))).trans (hstk a ha)
  have F14 : Fit C.sp 15 := ⟨by have := @Rcx.Ok.fit o _ hk; omega, fs⟩
  have hR2 : Rd C p (x.w.m 0).reg := ⟨(k 5 (by decide)).trans g5, (k 12 (by decide)).trans g12, (k 14 (by decide)).trans g14⟩
  have r1 := Gcp.seg sJ ((hc.d Hosted.no).c Hosted.no) F14 rfl H2 nofun
  have r2 := r1.trans fun m3 H3 => by
    have fb : @Fr _ .none C M1 p := @Ended.fr _ C M1 p .none _ _ he (ok_none o hk) (fin_none o hf) (@Rcx.All.at_ _ o _ _ hC) (@Fit.mk .none _ _ F14.le fun _ _ => ⟨id, id⟩)
    refine Fr.e (z := (C.z.1, C.z.2.1, C.z.2.2.1, f)) (V := Vr C p) (B := C.A + 1632) Hosted.no rfl fb fr F14 fw (fun _ q => q) hc.e hN ?_ (H3.re (by omega) rfl)
    exact ⟨hR2.r5, hR2.r12, hR2.r14⟩
  rw [cd, bs] at r2
  refine (run_until ok hκ O (fun _ h => Or.inl h) (fun a h1 h2 _ h3 => (⟨a, h1, h2, h3⟩ : ∃ a, a.ok L.n ∧ a ≠ .sk 0 ∧ L.has a _)) (fun _ h => h) r2 A rfl e2).mono fun y ⟨s', m5, B, _, pc, ct, ⟨N', q1, q2, q3, q4, q5, q6, q7, q8⟩, e5⟩ => ⟨s', B, pc.trans hp, ct, f, N', m5, f0, ⟨(by rw [Vz_h Hosted.no]; exact hi_mm q1), q2, q3, q4, q5, q6, q7, q8, fun _ => lt⟩, e5⟩
end
end Mvmproof.Thr
