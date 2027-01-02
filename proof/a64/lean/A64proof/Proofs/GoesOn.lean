import A64proof.Proofs.WayOut
import A64proof.Proofs.ParkAll
import A64proof.Proofs.TourColl

/-!
# A collection comes to its end

What is said of a thread's steps elsewhere is said of any that are made.  Here is that there are some: from where the collection begins, others waiting or not, there is a run of the machine to where the thread is back in its program.

* `Ste K`: some steps, one after another, each of them `OwnX`, and none changes a byte of `K`.
* `Under.ste`: who is under way to the end of a block can go there.  `QtK.ste`, `Way.ste`: the same of a quiet way.
* `Sf.gives`: **the flag is given back**, and who waits for it is woken.
* `Rcx.outs`: **the count goes down, the registers come back from the frame, and it returns.**
* `Gb.Rd.runs`: all of it, from where the thread has waited for the others (word 1842) to its program.
-/
namespace A64proof
open Mvmproof
section
variable {K K' D R : Nat → Prop} {κ : Nat → Ans} {code : List UInt32} {base : Nat}

/-- Some steps, which leave the bytes of `K`. -/
inductive Ste (K : Nat → Prop) (κ : Nat → Ans) (code : List UInt32) (base : Nat) : (A × List KEv) × UInt64 → (A × List KEv) × UInt64 → Prop
  | refl (x : (A × List KEv) × UInt64) : Ste K κ code base x x
  | step {x y z : (A × List KEv) × UInt64} (o : OwnX κ code base x y) (h : ∀ b, K b → y.1.1.mem b = x.1.1.mem b) (r : Ste K κ code base y z) : Ste K κ code base x z
variable {x y z : (A × List KEv) × UInt64}
theorem Ste.trans (h : Ste K κ code base x y) (h' : Ste K κ code base y z) : Ste K κ code base x z := by
  induction h with
  | refl => exact h'
  | step o k _ ih => exact .step o k (ih h')
theorem Ste.mono (s : ∀ b, K' b → K b) (h : Ste K κ code base x y) : Ste K' κ code base x y := by
  induction h with
  | refl => exact .refl _
  | step o k _ ih => exact .step o (fun b q => k b (s b q)) ih
theorem Ste.mem (h : Ste K κ code base x y) : ∀ b, K b → y.1.1.mem b = x.1.1.mem b := by
  induction h with
  | refl => exact fun _ _ => rfl
  | step _ k _ ih => exact fun b q => (ih b q).trans (k b q)
theorem Ste.one (o : OwnX κ code base x y) (h : ∀ b, K b → y.1.1.mem b = x.1.1.mem b) : Ste K κ code base x y := .step o h (.refl _)
/-- As a list of moments. -/
theorem Ste.fn (h : Ste K κ code base x y) : ∃ (g : Nat → (A × List KEv) × UInt64) (n : Nat), g 0 = x ∧ g n = y ∧ ∀ t, t < n → OwnX κ code base (g t) (g (t + 1)) := by
  induction h with
  | refl x => exact ⟨fun _ => x, 0, rfl, rfl, fun t h => by omega⟩
  | @step x y z o _ r ih =>
    obtain ⟨g, n, a, b, c⟩ := ih
    refine ⟨fun t => match t with | 0 => x | t + 1 => g t, n + 1, rfl, b, fun t h => ?_⟩
    cases t with
    | zero => show OwnX κ code base x (g 0); rw [a]; exact o
    | succ t => exact c t (by omega)

/-- **Who is under way can go on to the end.** -/
theorem Under.ste (hR : ∃ y, R y) {Q : A → List KEv → Prop} (v : UInt64) : ∀ {k : Nat} {x : A × List KEv}, Under D R κ code base Q k x → ∃ y, Ste (fun b => D b ∨ R b) κ code base (x, v) (y, v) ∧ Done D Q y
  | k, x, h => by
    rcases h.goes hR v with d | ⟨⟨y, v'⟩, o⟩
    · exact ⟨x, .refl _, d⟩
    · rcases h.own hR o with d | ⟨⟨n, e, h'⟩, ev, kp⟩
      · exact ⟨x, .refl _, d⟩
      · subst e
        have ev : v' = v := ev
        subst ev
        obtain ⟨z, s, d⟩ := Under.ste hR v' h'
        exact ⟨z, .step o kp s, d⟩

theorem clk_nx {m : A} (f : fetch code base m.pc.toNat = some clkW9) : ∀ i, insAt code base m = some i → isEx i = false := fun i q => by
  unfold insAt at q; rw [f] at q
  exact absurd (show decode clkW9.toNat = some i from q) (by rw [show decode clkW9.toNat = none by decide +kernel]; nofun)
theorem QtK.ste (hR : ∃ y, R y) {k : Nat} {x y : A × List KEv} (h : QtK D R κ code base k x y) (v : UInt64) : Ste (fun b => D b ∨ R b) κ code base (x, v) (y, v) := by
  induction h with
  | refl => exact .refl _
  | step u e w n _ ih => exact .step (.other (stepK_m e) (n.resolve_left fun q => hR.elim q)) (fun b q => q.elim (fun d => mstep_kept e u d) (w b)) ih
  | clk f _ ih => exact .step (.other (stepK_clk9 f) (clk_nx f)) (fun _ _ => rfl) ih
theorem Quiet.ste {k : Nat} {m m' : A} (h : Quiet D K code base k m m') (l : List KEv) (v : UInt64) : Ste (fun b => D b ∨ K b) κ code base ((m, l), v) ((m', l), v) := by
  induction h with
  | refl => exact .refl _
  | step o n e w _ ih => exact .step (.other (stepK_m e) n) (fun b q => q.elim (fun d => mstep_kept e o d) (w b)) ih
theorem Way.ste {Q : A → Prop} {m : A} (h : Way D K code base Q m) (l : List KEv) (v : UInt64) : ∃ m', Ste (fun b => D b ∨ K b) κ code base ((m, l), v) ((m', l), v) ∧ Q m' := by
  obtain ⟨k, m', q, f⟩ := h
  have f := f m'.mem; rw [A.lay_self] at f
  exact ⟨m', q.ste l v, f⟩
/-- A step that is an instruction's, and no LDAXR or STLXR. -/
theorem Ste.ins {i : I} {m : A} {l : List KEv} {v : UInt64} (h : insAt code base m = some i) (n : isEx i = false) (k : ∀ b, K b → (exec i m).mem b = m.mem b) : Ste K κ code base ((m, l), v) ((exec i m, l), v) :=
  .one (.other (stepK_m (mstep_ins h)) fun j q => by rw [h] at q; cases q; exact n) k
end

namespace Gcr
attribute [local instance] anyLoc
section
variable {κ : Nat → Ans} {m : A64proof.A} {l : List KEv} {v : UInt64}

/-- The words that are written where the flag is given back. -/
def gvW : List Nat := [2, 3, 4, 5, 6, 7, 14, 17, 19, 20]
def Sf.Gk (C : Sf) (y : Nat) : Prop := ∀ i ∈ gvW, ¬ Bw (C.w i) y
theorem Sf.gk_to {C : Sf} {g : Gh} {c : Nat} (hc : ∀ i ∈ Sf.ws c, i ∈ gvW) (h : C.To g c m) : ∃ m', Ste C.Gk κ C.code C.base ((m, l), v) ((m', l), v) ∧ C.F g c m' := by
  obtain ⟨m', s, f⟩ := Way.ste (κ := κ) h l v
  exact ⟨m', s.mono fun b q => .inr fun i hi => q i (hc i hi), f⟩

/-- **The flag is given back**, whether or not anyone waits for it. -/
theorem Sf.gives {C : Sf} {g : Gh} (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) (h : C.To g 313 m) : ∃ m' l' g', Ste C.Gk κ C.code C.base ((m, l), v) ((m', l'), v) ∧ C.F g' 347 m' ∧ (g'.a = g.a ∧ g'.b = g.b) ∧ read64 m'.mem (C.w 20) = 0 := by
  have st : ∀ {m : A64proof.A} {t n off i : Nat} {y : Nat}, m.rs n + UInt64.ofNat off = C.w i → i ∈ gvW → C.Gk y → (exec (.str t n off) m).mem y = m.mem y := fun {m t n off i y} e hi k => by
    show write64 m.mem (m.rs n + UInt64.ofNat off) _ y = _
    rw [e]; exact wr_out (ok.ln i ((by decide : ∀ i ∈ gvW, i < 26) i hi)) (k i hi)
  obtain ⟨m1, s1, F1⟩ := Sf.gk_to (κ := κ) (l := l) (v := v) (by decide) h
  obtain ⟨i1, -, e1, T1⟩ := c313 ok F1
  obtain ⟨m2, s2, F2⟩ := Sf.gk_to (κ := κ) (l := l) (v := v) (by decide) T1
  obtain ⟨i2, e2, -, T2⟩ := c327 ok F2
  obtain ⟨k3, m3, q3, f3⟩ := T2
  have f3 := f3 m3.mem; rw [_root_.A64proof.A.lay_self] at f3
  have s3 : Ste C.Gk κ C.code C.base ((exec (.str 31 11 0) m2, l), v) ((m3, l), v) := (q3.ste l v).mono fun b q => .inr fun i hi => q i ((by decide : ∀ i ∈ Sf.ws 334, i ∈ gvW) i hi)
  have w3 : read64 m3.mem (C.w 20) = 0 := by
    refine (rd_bytes (ok.ln 20 (by decide)) fun y hy => (q3.ste (κ := κ) l v).mem y (.inr fun i hi => (ok.ap 20 (by decide) i ((by decide : ∀ i ∈ Sf.ws 334, i < 26) i hi) ((by decide : ∀ i ∈ Sf.ws 334, 20 ≠ i) i hi)).not hy)).trans ?_
    show read64 (write64 m2.mem (m2.rs 11 + UInt64.ofNat 0) (m2.rz 31)) _ = 0
    rw [e2, read64_write64]; rfl
  have s : Ste C.Gk κ C.code C.base ((m, l), v) ((m3, l), v) := s1.trans ((Ste.ins i1 rfl fun b q => st e1 (by decide) q).trans (s2.trans ((Ste.ins i2 rfl fun b q => st e2 (by decide) q).trans s3)))
  obtain ⟨i4, T⟩ := c334 ok f3
  have s4 := s.trans (Ste.ins (κ := κ) (l := l) (v := v) (K := C.Gk) i4 rfl fun _ _ => rfl)
  have keep : ∀ {m0 m' : A64proof.A} {c k : Nat}, Sf.ws c = [] → Quiet (C.D (Sf.ph c)) (C.K c) C.code C.base k m0 m' → m'.mem = m0.mem := fun hc q => q.mem fun y i hi => by rw [hc] at hi; cases hi
  rcases T with T | T
  · obtain ⟨k5, m5, q5, f5⟩ := T
    have f5 := f5 m5.mem; rw [_root_.A64proof.A.lay_self] at f5
    exact ⟨m5, l, _, s4.trans ((q5.ste l v).mono fun b q => .inr fun i hi => by cases hi), f5, ⟨rfl, rfl⟩, by rw [keep rfl q5]; exact w3⟩
  · obtain ⟨k5, m5, q5, f5⟩ := T
    have f5 := f5 m5.mem; rw [_root_.A64proof.A.lay_self] at f5
    obtain ⟨hf, r8, -⟩ := Sf.sys ok f5 (by decide)
    have T6 := c343 ok f5 (hκ l.length m5.mem)
    obtain ⟨k6, m6, q6, f6⟩ := T6
    have f6 := f6 m6.mem; rw [_root_.A64proof.A.lay_self] at f6
    have o : OwnX κ C.code C.base ((m5, l), v) ((m5.sysret (κ l.length), ⟨m5.kcall, m5.mem⟩ :: l), v) :=
      .other (step_svc hf (by rw [r8]; rfl)) fun i q => by
        unfold insAt at q; rw [show fetch C.code C.base m5.pc.toNat = some wSvc from hf] at q
        exact absurd (show decode wSvc.toNat = some i from q) (by rw [dec_svc]; nofun)
    have e5 : (m5.sysret (κ l.length)).mem = m5.mem := hκ _ _
    exact ⟨m6, _, _, s4.trans (((q5.ste l v).mono fun b q => .inr fun i hi => by cases hi).trans (.step o (fun b _ => congrFun e5 b) ((q6.ste _ v).mono fun b q => .inr fun i hi => by cases hi))), f6, ⟨rfl, rfl⟩, by
      rw [keep rfl q6, e5, keep rfl q5]; exact w3⟩

/-- All stays but the count of those who collect. -/
def Ck (y : Nat) : Prop := ¬ Bw 0x10000EE0 y
/-- **It counts itself no more, the registers come back from the frame, and it returns.** -/
theorem Rcx.outs {C : Rcx} {R : Nat → UInt64} (h : @Rcx.O3 ⟨Shd, fun _ => True, False⟩ C) (ap : ∀ i, i < 28 → Ap (C.ea i) 0x10000EE0) (H : Pt (C.A + 4 * 3427) C.z 0 m.mem R m) (h31 : R 31 = UInt64.ofNat C.sp) :
    ∃ m' v', Ste Ck κ C.code C.base ((m, l), v) ((m', l), v') ∧ m'.pc = read64 m.mem (C.ea 26) ∧ m'.mem = write64 m.mem 0x10000EE0 (read64 m.mem 0x10000EE0 + 18446744073709551615) ∧
      (∀ i, i < 28 → m'.reg (frO.getD i 0) = read64 m.mem (C.ea i)) ∧ (m'.reg 18 = R 18 ∧ m'.reg 24 = R 24 ∧ m'.reg 25 = R 25) ∧ m'.sp = UInt64.ofNat C.sp + 304 ∧ (m'.tp, m'.q) = C.z := by
  letI : _root_.A64proof.Gcr.Oth := ⟨Shd, fun _ => True, False⟩
  have go : ∀ {m : A64proof.A} {l : List KEv} {P : A64proof.A → List KEv → Prop} (_ : RchK κ C.code C.base m l P) (v : UInt64), ∃ m' l', Ste Ck κ C.code C.base ((m, l), v) ((m', l'), v) ∧ P m' l' := fun q v => by
    obtain ⟨k, m', l', h1, h2⟩ := @RchK.qt _ _ _ ⟨Shd, fun _ => True, False⟩ _ _ _ id q
    exact ⟨m', l', (QtK.ste (D := Shd) (R := fun _ => True) ⟨0, trivial⟩ h1 v).mono fun _ _ => .inr trivial, h2⟩
  obtain ⟨m1, l1, s1, ⟨R1, H1, h10, h31', k⟩, rfl⟩ := go (way_o1 (κ := κ) (l := l) h H h31 ⟨rfl, rfl, rfl⟩ v) v
  have i1 : insAt C.code C.base m1 = some (.ldaxr 11 10) := h.f.lies.ins (show finFT[3]? = some (.ldaxr 11 10) from rfl) nofun H1.pc
  generalize hu : read64 m1.mem (m1.rs 10) = u
  have s2 : OwnX κ C.code C.base ((m1, l1), v) ((m1.wn 11 u, l1), u) := by rw [← hu]; exact .load i1
  have u0 : read64 m.mem 0x10000EE0 = u := by rw [← hu, H1.mem, H1.reg 10 (by decide), h10]
  obtain ⟨n, m2, q, H2⟩ := segN (D := Shd) (K := fun _ => True) oB oBT h.f.lies stopsF (by decide) (H1.wn (q := 11) (by decide) u) nofun off_nil off_nil
  obtain ⟨m2, l2, s3, H2, rfl⟩ := go (Rch.kt (κ := κ) (l := l1) (Rch.of_quiet q (fun _ => id) (fun _ => id) H2)) u
  have i2 : insAt C.code C.base m2 = some (.stlxr 12 11 10) := h.f.lies.ins (show finFT[5]? = some (.stlxr 12 11 10) from rfl) nofun H2.pc
  have r10 : m2.rs 10 = 0x10000EE0 := (H2.reg 10 (by decide)).trans h10
  have r11 : m2.rz 11 = u + 18446744073709551615 := (H2.reg 11 (by decide)).trans rfl
  have s4 : OwnX κ C.code C.base ((m2, l2), u) ((({ m2 with mem := write64 m2.mem (m2.rs 10) (m2.rz 11) } : A64proof.A).wn 12 0, l2), u) :=
    .store i2 (by rw [r10, H2.mem]; exact u0)
  have em : m2.mem = m.mem := H2.mem
  have hN : write64 m2.mem (m2.rs 10) (m2.rz 11) = write64 m.mem 0x10000EE0 (u + 18446744073709551615) := by rw [r10, r11, em]
  rw [hN] at s4
  generalize hN' : write64 m.mem 0x10000EE0 (u + 18446744073709551615) = N at s4
  have H3 : Pt (C.A + 4 * 3427) C.z 5 N _ { m2 with mem := N } := ⟨H2.pc, H2.reg, rfl, H2.fx⟩
  have z := Rch.cbnz h.f.lies (show finFT[6]? = some (.cbnzw 12 (-3)) from rfl) (by decide) (b := 3) rfl (H3.wn (q := 12) (by decide) 0) (.inl (upd_eq ..))
  obtain ⟨m4, l4, s5, H4, rfl⟩ := go (Rch.kt (κ := κ) (l := l2) z) u
  obtain ⟨m5, l5, s6, Q⟩ := go (way_ret (κ := κ) (l := l4) h.f h.od H4 h31' (R0 := R) k) u
  obtain rfl := Q.log
  have rd : ∀ i, i < 28 → read64 N (C.ea i) = read64 m.mem (C.ea i) := fun i hi => by rw [← hN']; exact rd_apart (by decide) (h.loc.tp i (by omega)) (ap i hi)
  refine ⟨m5, u, s1.trans (.step s2 (fun _ _ => rfl) (s3.trans (.step s4 (fun b q => ?_) (s5.trans s6)))), Q.pc.trans (rd 26 (by decide)), by rw [Q.mem, ← hN', u0], fun i hi => (Q.reg i hi).trans (rd i hi), Q.k, Q.sp, Q.fx⟩
  show N b = m2.mem b
  rw [← hN', em]; exact wr_out (by decide) q
end

section
variable {κ : Nat → Ans} {n : A64proof.A} {l : List KEv} {v : UInt64}
variable {E : Env} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {M : Nat → UInt8} {va tp a t : UInt64} {code : List UInt32} {base : Nat} {m0 : A64proof.A}
local notation "𝐒" => rcxS E G PL AL m0 M code base a t
local notation "𝐂" => rcx E G m0 M code base a t
/-- **The collection runs to its end**, from where memory is as the call would have left it but for what is others' to write. -/
theorem coll_ste (D U : Nat → Prop) (hc : CollAtS code base a) (h : AtGc E base a M va tp m0) (r : ReadyS E G PL AL M va tp) (ft : (𝐒).Fits)
    (aw : (𝐒).Aw D U PL AL) (oe : @Rcx.Oe ⟨D, U, True⟩ 𝐒) (os : ∀ i, i < 31 → i ≠ 5 → ∀ j : Nat, j < 8 → ¬ D ((𝐒).sa (acW M tp) i + j.toUInt64).toNat) (oF : @Ow ⟨D, U, True⟩ ((𝐒).fa (acW M tp)) 51) (u : @Rcx.Um ⟨D, U, True⟩ 𝐒 (acW M tp))
    (hU : ∃ y, U y) (h31 : n.sp = UInt64.ofNat (𝐒).sp) (h18 : n.reg 18 = (𝐒).x18) (h17 : n.reg 17 = (𝐒).rb) (pc : n.pc = UInt64.ofNat ((𝐒).A + 4 * 1585)) (fx : (n.tp, n.q) = (𝐒).z)
    (hm : ∀ y, ¬ D y → n.mem y = write64 ((𝐒).sK (acW M tp) (𝐂).M0 16) ((𝐒).sa (acW M tp) 5) 0 y) :
    ∃ y, Ste (fun b => D b ∨ U b) κ code base ((n, l), v) (y, v) ∧ ∃ L S p M1 m' gg, Ended 𝐒 L S p M1 ∧ (𝐒).AtRel (acW M tp) p M1 m' ∧ y.1 = m'.lay D gg := by
  obtain ⟨c1, c2, c3, c4⟩ := hc.all ((𝐒).am D) rfl rfl rfl
  obtain ⟨c5, c6, c7⟩ := hc.stp ((𝐒).am D) rfl rfl rfl
  have HC : @Rcx.Als ⟨D, U, True⟩ ((𝐒).am D) PL AL := (als_of h r ft).am aw
  have hf : ((𝐒).am D).Fin := (fin_of h r).am oe
  have hF : ((𝐒).am D).Fs0 (acW M tp) := (fs_of h r).toFs0.am
  have hA : ((𝐒).am D).G.At ((𝐒).am D).M0 := at_of h r
  have hQ : Stops ((𝐒).am D) m0 t (acW M tp) (𝐂).M0 := (stops_of h r).am
  have ho : @Rcx.Oe ⟨D, U, True⟩ ((𝐒).am D) := Rcx.Oe.am oe
  have hu : @Rcx.Um ⟨D, U, True⟩ ((𝐒).am D) (acW M tp) := Rcx.Um.am u
  have hm : ∀ y, ¬ D y → n.mem y = write64 (((𝐒).am D).sK (acW M tp) (𝐂).M0 16) (((𝐒).am D).sa (acW M tp) 5) 0 y := by rw [am_sK, am_sa]; exact hm
  have os : ∀ i, i < 31 → i ≠ 5 → ∀ j : Nat, j < 8 → ¬ D (((𝐒).am D).sa (acW M tp) i + j.toUInt64).toNat := fun i => by rw [am_sa]; exact os i
  have oF : @Ow ⟨D, U, True⟩ (((𝐒).am D).fa (acW M tp)) 51 := by rw [am_fa]; exact oF
  have h31 : n.sp = UInt64.ofNat ((𝐒).am D).sp := h31
  have h18 : n.reg 18 = ((𝐒).am D).x18 := h18
  have h17 : n.reg 17 = ((𝐒).am D).rb := h17
  have pc : n.pc = UInt64.ofNat (((𝐒).am D).A + 4 * 1585) := pc
  have fx : (n.tp, n.q) = ((𝐒).am D).z := fx
  have hco : ((𝐒).am D).code = code := rfl
  have hba : ((𝐒).am D).base = base := rfl
  suffices q : ∃ y, Ste (fun b => D b ∨ U b) κ ((𝐒).am D).code ((𝐒).am D).base ((n, l), v) (y, v) ∧ ∃ L S p M1 m' gg, Ended ((𝐒).am D) L S p M1 ∧ ((𝐒).am D).AtRel (acW M tp) p M1 m' ∧ y.1 = m'.lay D gg by
    obtain ⟨y, s, L, S, p, M1, m', gg, a, b, c⟩ := q
    exact ⟨y, s, L, S, p, M1, m', gg, a.unam, b.unam, c⟩
  generalize (𝐒).am D = X at *
  letI : _root_.A64proof.Gcr.Oth := ⟨D, U, True⟩
  generalize hN : write64 _ _ 0 = N at hm
  have en : ({ n with mem := N } : A64proof.A).lay D n.mem = n := (lay_mem (m := { n with mem := N }) hm).symm
  have B := (coll_mid (κ := κ) (l := l) hQ HC hA hf hF c1 c2 c3 c5 c6 c7 ho os oF hu (R := n.rs) (m := { n with mem := N }) h31 h18 h17 ⟨pc, fun _ _ => rfl, hN.symm, fx⟩).tt
  obtain ⟨k, B⟩ := rchk_under B (.refl _) n.mem
  rw [en] at B
  obtain ⟨y, s, m', l', gg, ⟨-, L, S, p, M1, he, H⟩, -, e⟩ := Under.ste hU v B
  exact ⟨y, s, L, S, p, M1, m', gg, he, H, e⟩
end

section
variable {L : Wl} {X : Cll} {ρ : Nat → UInt64} {m : A64proof.A} {g : Gb} {κ : Nat → Ans} {l : List KEv} {v : UInt64}
theorem fr_or : ∀ i, i < 31 → i = 18 ∨ i = 24 ∨ i = 25 ∨ ∃ j, j < 28 ∧ frO.getD j 0 = i := by decide

set_option maxHeartbeats 1000000 in
/-- **A collection that begins comes to its end**, and the thread is back in its program: with the registers that the collector alone would have come back with, and memory as that leaves it, but for what is others' to write, which is as it was; the objects `L'` have been copied, up to where x24 points.  Nothing is asked of who waits for the flag. -/
theorem Gb.Rd.runs (oX : X.Ok L) (ca : ∀ i ∈ gvW, Ap 0x10000EE0 ((X.f fun _ => 0).w i)) (hκ : ∀ j M, (κ j).put M = M) (rd : g.Rd L X ρ m) (h : AtGc g.E X.C.base X.a (callM (Gb.wm X m.mem)) (ρ 24) X.C.z.1 (Gb.m0 X ρ m)) (f : (X.t ρ).Fix m.mem) (S : (g.C X ρ m).Since (Gb.tm m) m.mem)
    (h0 : read64 m.mem ((g.C X ρ m).sa (Gb.ac X m) 0) = (g.C X ρ m).da + 0x13000) (h1 : read64 m.mem ((g.C X ρ m).sa (Gb.ac X m) 1) = (g.C X ρ m).tok) (h2 : read64 m.mem ((g.C X ρ m).sa (Gb.ac X m) 2) = (g.C X ρ m).tok)
    (h3 : read64 m.mem ((g.C X ρ m).sa (Gb.ac X m) 3) = 1) (h4 : read64 m.mem ((g.C X ρ m).sa (Gb.ac X m) 4) = 16)
    (pc : m.pc = UInt64.ofNat (X.C.A + 4 * 1585)) (sp : m.sp = UInt64.ofNat X.C.sp) (fx : (m.tp, m.q) = X.C.z) (r18 : m.reg 18 = ρ 18) (r17 : m.reg 17 = X.C.rb) :
    ∃ y m' m5, Ste (fun _ => False) κ X.C.code X.C.base ((m, l), v) y ∧ (g.C X ρ m).Back (Gb.ac X m) (Gb.m0 X ρ m) m' m5 ∧ (∃ L' S p M1, Ended (g.C X ρ m) L' S p M1 ∧ (m5.reg 24).toNat = p) ∧
      (∀ b, Ck b → (X.f ρ).Gk b → (g.D b → y.1.1.mem b = m.mem b) ∧ (¬ g.D b → y.1.1.mem b = m'.mem b)) ∧
      (∀ i, i < 31 → y.1.1.reg i = m5.reg i) ∧ y.1.1.sp = m5.sp ∧ y.1.1.pc = m5.pc ∧ (y.1.1.tp, y.1.1.q) = X.C.z ∧ read64 y.1.1.mem 0x10000FC8 = 0 ∧ read64 y.1.1.mem 0x10000EE0 = 0 := by
  have Q := stops_of h rd.rs (code := X.C.code) (t := Gb.tm m)
  have oe := @Rcx.Oe.w ⟨g.D, g.U, True⟩ _ rd.oe
  have J : (g.C X ρ m).Jn (X.t ρ) (X.f ρ) := Gb.jn oX f (rd.rd8 (oe 40 (by decide))) Q
  have ot : ∀ {k : Nat}, k < 31 → k ≠ 5 → read64 (Gb.wm X m.mem) ((g.C X ρ m).sa (Gb.ac X m) k) = read64 m.mem ((g.C X ρ m).sa (Gb.ac X m) k) := fun hk n => rd.rd8 (rd.os _ hk n)
  have S' : (g.C X ρ m).Since (Gb.tm m) (Gb.wm X m.mem) := ⟨(rd.rd8 (oe 29 (by decide))).trans S.me, (rd.rd8 (oe 30 (by decide))).trans S.cnt, (rd.rd8 (oe 31 (by decide))).trans S.tm⟩
  have hm := now_mem Q (W := Gb.wm X m.mem) rfl (fun k hk => by
    refine (callNow_fr hk).trans ?_
    show read64 (Gb.wm X m.mem) _ = read64 (Gb.wm X m.mem) _
    congr 1
    exact Eq.trans (congrArg (fun s => frA s k) J.sp) (ea_fr hk).symm) S' ((ot (by decide) (by decide)).trans h0) ((ot (by decide) (by decide)).trans h1) ((ot (by decide) (by decide)).trans h2) ((ot (by decide) (by decide)).trans h3) ((ot (by decide) (by decide)).trans h4) rd.o5
  obtain ⟨⟨n1, l1⟩, s1, L1, Sx, p, M1, m', gg, he, H, e⟩ := coll_ste (κ := κ) (l := l) (v := v) g.D g.U rd.coll h rd.rs rd.ft rd.aw rd.oe rd.os rd.oF rd.um ⟨_, rd.fl _ (show Bw (L.ad (.sh 0)) (L.ad (.sh 0)).toNat from ⟨Nat.le_refl _, by omega⟩)⟩
    (sp.trans J.sp) (r18.trans J.x18) (r17.trans J.rb) (pc.trans (congrArg (fun n => UInt64.ofNat (n + 4 * 1585)) oX.a.symm)) fx fun y n => (rd.out n).symm.trans (hm y n)
  -- what is there then
  have hc := rd.coll
  obtain ⟨-, -, c3, -⟩ := hc.all (g.C X ρ m) rfl rfl rfl
  obtain ⟨-, -, c7⟩ := hc.stp (g.C X ρ m) rfl rfl rfl
  have hf := fin_of h rd.rs (code := X.C.code) (t := Gb.tm m)
  obtain ⟨m5, B⟩ := atRel_back he H Q (als_of h rd.rs rd.ft) hf (pg_of h rd.rs) (fs_of h rd.rs) (so_of h rd.rs) c3 c7
    ((Q.kM.rd (Q.loc.tp 31 (by decide)) fun j hj => (eaS h rd.rs (show 31 < 52 by decide)).ap h rd.rs (saS h rd.rs (show j < 31 by omega)) ((by decide : ∀ j, j < 8 → (eaL 31).ap (saL j) = true) j hj)).trans (Q.em.v 31 (by decide)))
  obtain ⟨a1, a2, a3, a4, a5, -, a7, -⟩ := H.at_ hf Q.first
  have e : n1 = m'.lay g.D gg := e
  have em : ∀ b, (g.D b → n1.mem b = m.mem b) ∧ (¬ g.D b → n1.mem b = m'.mem b) := fun b => ⟨fun d => s1.mem b (.inl d), fun d => by rw [e]; exact lay_out d⟩
  have rg : n1.reg = m'.reg := by rw [e]; rfl
  have rdn : ∀ {x : UInt64}, (∀ j : Nat, j < 8 → ¬ g.D (x + j.toUInt64).toNat) → read64 n1.mem x = read64 m'.mem x := fun n => by rw [e]; exact read64_lay n
  -- the flag
  let K : Sf := X.f m'.reg
  have kok : K.Ok := oX.fok _
  have T : K.To ⟨0, m'.reg 24, m'.reg 25⟩ 313 n1 := by
    have rs : ∀ i, i < 31 → n1.rs i = m'.reg i := fun i hi => by unfold _root_.A64proof.A.rs; rw [ite_eq_right (by omega), rg]
    refine Sf.t310 (R := n1.rs) kok ⟨?_, fun _ _ => rfl, rfl, ?_⟩ rfl (fun i hi => ?_) ⟨rs 24 (by decide), rs 25 (by decide)⟩ ?_ ⟨rs 1 (by decide), rs 2 (by decide), rs 3 (by decide), rs 8 (by decide)⟩ ⟨rs 0 (by decide), rs 9 (by decide)⟩ ?_ oX.rb
    · have fP : K.P = (g.C X ρ m).A + 4 * 3080 := J.fP
      rw [fP, e]; exact a1.trans (congrArg UInt64.ofNat (Nat.add_assoc _ (4 * 3080) (4 * 310)).symm)
    · rw [e]; exact a2.trans J.fz.symm
    · exact rs i ((by decide : ∀ i ∈ Sf.krs 2, i < 31) i hi)
    · rw [e]; exact a3.trans J.fsp.symm
    · show read64 n1.mem (UInt64.ofNat X.C.sp) = K.tb
      rw [show UInt64.ofNat X.C.sp = UInt64.ofNat (g.C X ρ m).sp from J.fsp]
      exact (rdn (rd.oF 44 (by decide))).trans (a7.trans J.ftb.symm)
  obtain ⟨m2, l2, g2, s2, F2, ⟨g24, g25⟩, z2⟩ := Sf.gives (κ := κ) (l := l1) (v := v) kok hκ T
  obtain ⟨R, H2, -, k2, ⟨x24, x25⟩, -, r31, -, -⟩ := F2
  -- the way back
  have er : ∀ i, i < 28 → read64 m2.mem (X.C.ea i) = read64 m'.mem ((g.C X ρ m).ea i) := fun i hi => by
    have ln := oX.i1.loc.tp i (by omega)
    refine (rd_bytes ln fun y hy => s2.mem y fun j hj => (oX.apf i (by omega) (by omega) j ((by decide : ∀ j ∈ gvW, j < 26) j hj)).not hy).trans ?_
    rw [← Gb.ea_ (ρ := ρ) (m := m) oX (by omega)]; exact rdn (oe i (by omega))
  have h3 := oX.o3
  obtain ⟨m3, v3, s3, pc3, mm3, rg3, ⟨r18', r24', r25'⟩, sp3, fx3⟩ := Rcx.outs (κ := κ) (l := l2) (v := v) (m := m2) (C := X.C) (R := R)
    (@Rcx.O3.mk ⟨Shd, fun _ => True, False⟩ X.C (@Rcx.O3.loc ⟨X.D, X.E, True⟩ _ h3) (@Rcx.O3.f ⟨X.D, X.E, True⟩ _ h3) (fun i hi j hj q => @Rcx.O3.od ⟨X.D, X.E, True⟩ _ h3 i hi j hj (oX.aps.sh _ q)) fun _ q => q)
    (fun i hi => (oX.i1.loc.ap 30 (by decide) i (by omega)).symm) ⟨H2.pc.trans (congrArg UInt64.ofNat (show X.C.A + 4 * 3080 + 4 * 347 = X.C.A + 4 * 3427 by omega)), H2.reg, rfl, H2.fx⟩ r31
  refine ⟨((m3, l2), v3), m', m5, (s1.mono nofun).trans ((s2.mono nofun).trans (s3.mono nofun)), B, ⟨L1, Sx, p, M1, he, (congrArg UInt64.toNat B.gv.k.1).trans a5⟩, fun b k1 k2 => ?_, fun i hi => ?_, sp3.trans ?_, pc3.trans ((er 26 (by decide)).trans B.pc.symm), fx3, ?_, ?_⟩
  · have q : m3.mem b = n1.mem b := (s3.mem b k1).trans (s2.mem b k2)
    exact ⟨fun d => q.trans ((em b).1 d), fun d => q.trans ((em b).2 d)⟩
  · rcases fr_or i hi with rfl | rfl | rfl | ⟨j, hj, rfl⟩
    · exact r18'.trans ((k2 18 (by show 18 ∈ Sf.krs 2; decide)).trans B.x18.symm)
    · exact r24'.trans (x24.trans (g24.trans B.gv.k.1.symm))
    · exact r25'.trans (x25.trans (g25.trans B.gv.k.2.symm))
    · exact (rg3 j hj).trans ((er j hj).trans (B.gv.fr j hj).symm)
  · rw [B.sp]; exact congrArg (fun n => UInt64.ofNat n + 304) (Gb.sp_ oX).symm
  · show read64 m3.mem _ = 0
    rw [mm3]; exact (rd_apart (by decide) (by decide) (by unfold Ap; decide)).trans z2
  · show read64 m3.mem _ = 0
    have c2 : read64 m2.mem 0x10000EE0 = 1 := by
      refine (rd_bytes (by decide) fun y hy => s2.mem y fun j hj => (ca j hj).not hy).trans ((rdn (oe 30 (by decide))).trans B.cnt)
    rw [mm3, read64_write64, c2]; rfl
end
end Gcr
end A64proof
