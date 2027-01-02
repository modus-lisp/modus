import A64proof.Proofs.TouchColl
import A64proof.Proofs.CollStopMoved

/-!
# What a collection touches, the other threads stopped

A collection of the first thread's space (`Stops`), from the call of the collector's first word to the return.  Besides what one touches that stops nobody (`TouchColl.lean`), it writes the words that stop the others
and let them go (`Rcx.sa`, `Rcx.fa`), and reads what says where their roots are: each record of the thread table, and for a thread that has been stopped where its stack, its window and its bindings are (`Rcx.rcL`); the pieces
that have been carved out for them, and in one that is in use the first word of each object and the byte that says whether it is a cons (`Rcx.pcL`): these are marks outside the spaces, that are read only.  Their
roots themselves are among `Rcx.D`.  `stop_touch`: nothing else is touched.  `stop_among`: so anything else may be written meanwhile, by the kernel for a thread that waits in a system call, or by anyone.

The way goes through no system call but the two clock reads: no one runs (`Stops.still`), so there is no wait, and no one waits for the flag (`Rcx.Fs.wt`), so there is no one to wake.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

namespace Rcx
/-- What is read of record `k`: what the thread does; if it has been stopped its SP, where its stack begins, its window, and what that has. -/
def rcL (C : Rcx) (k : Nat) : List (UInt64 × Nat) := (C.rw_ k 360, 8) :: if C.act k then
  [(C.rw_ k 368, 8), (C.rw_ k 376, 8), (C.rw_ k 312, 8), (268435600 + C.win k, 8), (268438880, 8), (268435456 + (C.at_ (C.win k)).hb + 3160, 8), (268435456 + (C.at_ (C.win k)).hb + 3168, 8)] else []
/-- What is read of the objects `L`, but for their words that are roots: is it a cons; if not, the first word. -/
def obL (C : Rcx) (L : List Ob) : List (UInt64 × Nat) := L.flatMap fun o => (UInt64.ofNat (C.G.base true + gr C.G.pb o.q / 8), 1) :: if o.k then [] else [(UInt64.ofNat o.q, 8)]
/-- What is read of piece `j`. -/
def pcL (C : Rcx) (PL : Nat → List Ob) (j : Nat) : List (UInt64 × Nat) := (C.pw j, 8) :: if C.ps j = 0 then [] else (C.pw j + 48, 8) :: C.obL (PL j)
instance {C : Rcx} : Decidable C.anA := by unfold Rcx.anA; infer_instance
/-- And of the lock arena, if it is not being emptied. -/
def anL (C : Rcx) (AL : List Ob) : List (UInt64 × Nat) := if C.anA then C.obL AL else []
/-- Where the caller's stack begins, how many pieces there are, from where to where the arena is in use. -/
def owL (C : Rcx) : List (UInt64 × Nat) := [(C.cpu <<< (6 : Nat).toUInt64 + C.tb + 376, 8), (C.tb + 96, 8), (C.r (C.tb + 88) + 48128, 8), (C.r (C.tb + 88) + 48136, 8)]
/-- The places: address and number of bytes. -/
def sL (C : Rcx) (ac : UInt64) (PL : Nat → List Ob) (AL : List Ob) : List (UInt64 × Nat) :=
  C.wL ++ ((List.range 31).map (fun i => (C.sa ac i, 8)) ++ ((List.range 52).map (fun i => (C.fa ac i, 8)) ++ ((List.range 16).flatMap C.rcL ++ (C.owL ++ ((List.range C.np).flatMap (C.pcL PL) ++ C.anL AL)))))
/-- **What such a collection touches.** -/
abbrev Ts (C : Rcx) (ac : UInt64) (PL : Nat → List Ob) (AL : List Ob) : Nat → Prop := C.Tl (C.sL ac PL AL)

section
variable {C : Rcx} {ac : UInt64} {PL : Nat → List Ob} {AL : List Ob} {l : List (UInt64 × Nat)} {p : UInt64 × Nat}
theorem sL_w : ∀ p ∈ C.wL, p ∈ C.sL ac PL AL := fun _ h => List.mem_append_left _ h
theorem sL_s {i : Nat} (hi : i < 31) : (C.sa ac i, 8) ∈ C.sL ac PL AL := List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
theorem sL_f {i : Nat} (hi : i < 52) : (C.fa ac i, 8) ∈ C.sL ac PL AL := List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))
theorem sL_r {k : Nat} (hk : k < 16) (h : p ∈ C.rcL k) : p ∈ C.sL ac PL AL :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, h⟩))))
theorem sL_o (h : p ∈ C.owL) : p ∈ C.sL ac PL AL := List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))))
theorem sL_p {j : Nat} (hj : j < C.np) (h : p ∈ C.pcL PL j) : p ∈ C.sL ac PL AL :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, h⟩))))))
theorem sL_a (h : p ∈ C.anL AL) : p ∈ C.sL ac PL AL := List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))))
theorem rcL_a {k i : Nat} (h : C.act k) (hi : [(C.rw_ k 368, 8), (C.rw_ k 376, 8), (C.rw_ k 312, 8), (268435600 + C.win k, 8), (268438880, 8), (268435456 + (C.at_ (C.win k)).hb + 3160, 8), (268435456 + (C.at_ (C.win k)).hb + 3168, 8)][i]? = some p) :
    p ∈ C.rcL k := by unfold rcL; rw [ite_eq_left h]; exact List.mem_cons_of_mem _ (List.mem_of_getElem? hi)

/-- The objects of a piece, no more being said of the others than that. -/
theorem Wlk.few {a e : Nat} {L : List Ob} (ho : C.G.Ok) (h : C.Wlk a L e) (hl : ∀ p ∈ C.obL L, p ∈ l) : @Rcx.Wlk (C.rest l) (C.few l) a L e :=
  @Rcx.Wlk.mk (C.rest l) (C.few l) a L e h.lay h.al h.lt h.cv h.ob
    (fun o hm hk => Kw.few (h.hd o hm hk) (hl _ (List.mem_flatMap.mpr ⟨o, hm, List.mem_cons_of_mem _ (by rw [ite_eq_right (by rw [hk]; decide)]; exact .head _)⟩)))
    fun o hm n => n (.inr (.inr (.inr (.inr ⟨_, hl _ (List.mem_flatMap.mpr ⟨o, hm, .head _⟩), 0, Nat.zero_lt_one, by
      have c := h.cv o hm
      have g := gr_lt (B := C.G.toBm) c.1 c.2.1
      have k := ho.bm.c
      have k : C.G.base true + gr C.G.pb o.q / 8 < 2 ^ 64 := by show C.G.c + _ < _; omega
      exact ((congrArg UInt64.toNat (UInt64.add_zero _)).trans (on k)).symm⟩))))

theorem Als.few (h : C.Als PL AL) : @Rcx.Als (C.rest (C.sL ac PL AL)) (C.few (C.sL ac PL AL)) PL AL :=
  have ho := h.ok.ok
  @Rcx.Als.mk (C.rest (C.sL ac PL AL)) (C.few (C.sL ac PL AL)) PL AL (Alb.few h.toAlb fun p q => sL_w p (wL_k p q)) h.lt h.ws
    ⟨h.f0.1.imp (fun q => Kw.few q (sL_s (i := 0) (by decide))) id, h.f0.2⟩ ⟨h.f1.1.imp (fun q => Kw.few q (sL_s (i := 1) (by decide))) id, h.f1.2⟩ h.f2
    ⟨Kw.few h.own.1 (sL_o (.head _)), h.own.2⟩ (fun k hk => Kw.few (h.rs k hk) (sL_r hk (.head _)))
    (fun k hk ha => have ha : C.act k := ha
      have r := h.rc k hk ha
      ⟨Kw.few r.1 (sL_r hk (rcL_a (i := 0) ha rfl)), Kw.few r.2.1 (sL_r hk (rcL_a (i := 1) ha rfl)), Kw.few r.2.2.1 (sL_r hk (rcL_a (i := 2) ha rfl)), Kw.few r.2.2.2.1 (sL_r hk (rcL_a (i := 3) ha rfl)),
        fun q => Kw.few (r.2.2.2.2.1 q) (sL_r hk (rcL_a (i := 4) ha rfl)), fun q => Kw.few (r.2.2.2.2.2.1 q) (sL_r hk (rcL_a (i := 5) ha rfl)), fun q => Kw.few (r.2.2.2.2.2.2 q) (sL_r hk (rcL_a (i := 6) ha rfl))⟩)
    ⟨Kw.few h.pn.1 (sL_o (.tail _ (.head _))), Kw.few h.pn.2 (sL_f (i := 46) (by decide))⟩
    (fun j hj => have hj : j < C.np := hj
      ⟨Kw.few (h.pk j hj).1 (sL_p hj (.head _)), fun n => have n : C.ps j ≠ 0 := n
        ⟨Kw.few ((h.pk j hj).2 n).1 (sL_p hj (by unfold pcL; rw [ite_eq_right n]; exact .tail _ (.head _))), Wlk.few ho ((h.pk j hj).2 n).2 fun p q => sL_p hj (by unfold pcL; rw [ite_eq_right n]; exact .tail _ (.tail _ q))⟩⟩)
    ⟨Kw.few h.ak.1 (sL_f (i := 10) (by decide)), fun q => Kw.few (h.ak.2.1 q) (sL_o (.tail _ (.tail _ (.head _)))), fun q => have q : C.anA := q
      ⟨Kw.few (h.ak.2.2 q).1 (sL_o (.tail _ (.tail _ (.tail _ (.head _))))), Wlk.few ho (h.ak.2.2 q).2 fun p m => sL_a (by unfold anL; rw [ite_eq_left q]; exact m)⟩⟩
    h.nw h.rt fun _ _ _ _ => id
theorem Fs.few (h : C.Fs ac) : (C.few (C.sL ac PL AL)).Fs ac := ⟨⟨h.lw, h.ae, h.nh, h.nd, h.first, h.tab, h.band, h.flag, h.bp, h.ar⟩, ⟨Kw.few h.wt.1 (sL_f (i := 51) (by decide)), h.wt.2⟩⟩
theorem ows : @Ow (C.rest (C.sL ac PL AL)) (C.sa ac) 31 := fun _ hi j hj n => n (.inr (.inr (.inr (.inr ⟨_, sL_s hi, j, hj, rfl⟩))))
theorem owf : @Ow (C.rest (C.sL ac PL AL)) (C.fa ac) 52 := fun _ hi j hj n => n (.inr (.inr (.inr (.inr ⟨_, sL_f hi, j, hj, rfl⟩))))
theorem _root_.A64proof.Gcr.Stops.few {m0 : A64proof.A} {t : UInt64} {N : Nat → UInt8} (Q : Stops C m0 t ac N) : Stops (C.few l) m0 t ac N := ⟨Q.toEntB.few, Q.first, Q.tab, Q.band, Q.ln, Q.ap, Q.ae, Q.ea, Q.still, Q.mem⟩
end
end Rcx

section
variable {C : Rcx} {κ : Nat → Ans} {l : List KEv} {m0 : A64proof.A} {ac : UInt64} {N : Nat → UInt8} {PL : Nat → List Ob} {AL : List Ob}

/-- What `call_stopped` says of the end. -/
def StopEnd (C : Rcx) (ac : UInt64) (m0 : A64proof.A) (l : List KEv) (m : A64proof.A) (l' : List KEv) : Prop := (∃ N1 N2, l' = ⟨clkCall false, N2⟩ :: ⟨clkCall false, N1⟩ :: l) ∧ ∃ ρ q p, SweptS C ac m0 m ρ q p

/-- **From the call to the return nothing is touched but `Ts`.** -/
theorem stop_touch (Q : Stops C m0 (κ l.length).ret ac N) (HC : C.Als PL AL) (hA : C.G.At C.M0) (hf : C.Fin) (hg : C.Pg) (hF : C.Fs ac) (hs : C.So ac) (h1 : C.EntC) (h2 : C.Code) (h3 : C.FinC)
    (h4 : C.StpC) (h5 : C.StrC) (h6 : C.RelC) (h7 : 4 ≤ C.A) (h8 : fetch C.code C.base (C.A - 4) = some trampW) (hp : m0.pc = UInt64.ofNat (C.A - 4)) :
    @RchK (C.rest (C.sL ac PL AL)) κ C.code C.base m0 l (StopEnd C ac m0 l) := by
  letI := C.rest (C.sL ac PL AL)
  exact (call_stoppedQ (C := C.few (C.sL ac PL AL)) (PL := PL) (AL := AL) Q.few HC.few hA (hf.few Rcx.sL_w) ⟨hg.fr, hg.al⟩ hF.few ⟨hs.nh, hs.fr, hs.rt⟩ ⟨h1.a, h1.h, h1.i, h1.b, h1.t, h1.c, h1.d⟩ ⟨h2.s, h2.r, h2.g, h2.l⟩
    ⟨h3.z, h3.a, h3.b, h3.c, h3.d, h3.t, h3.e, h3.f⟩ ⟨h4.a, h4.b, h4.c⟩ ⟨h5.r, h5.a, h5.n, h5.b⟩ ⟨h6.e, h6.r, h6.p⟩ h7 h8 hp (Rcx.oe Rcx.sL_w) Rcx.ows Rcx.owf).mono
    fun _ _ ⟨a, ρ, q, p, s⟩ => ⟨a, ρ, q, p, ⟨s.mv, s.kept, s.reg, s.rt, s.rest, s.x18, s.sp, s.fx, s.pc, s.x24, s.x25, s.w40, s.w48, s.wEE, s.blk, s.ar, s.flag, s.bits, s.ae⟩⟩

/-- **So anything else may be written meanwhile**: `D` is where. -/
theorem stop_among (Q : Stops C m0 (κ l.length).ret ac N) (HC : C.Als PL AL) (hA : C.G.At C.M0) (hf : C.Fin) (hg : C.Pg) (hF : C.Fs ac) (hs : C.So ac) (h1 : C.EntC) (h2 : C.Code) (h3 : C.FinC)
    (h4 : C.StpC) (h5 : C.StrC) (h6 : C.RelC) (h7 : 4 ≤ C.A) (h8 : fetch C.code C.base (C.A - 4) = some trampW) (hp : m0.pc = UInt64.ofNat (C.A - 4)) {D : Nat → Prop} (hD : ∀ y, D y → ¬ C.Ts ac PL AL y) :
    ∃ k m l', StopEnd C ac m0 l m l' ∧ ∀ w : List (Option (Nat → UInt8)), w.countP (·.isNone) = k → ∃ L, LogO D l' L ∧ runOK D κ C.code C.base w (m0, l) = some (m.lay D (lastO m0.mem w), L) := by
  obtain ⟨k, m, l', r1, r2⟩ := @RchK.qt _ _ _ (C.rest (C.sL ac PL AL)) _ _ _ id (stop_touch Q HC hA hf hg hF hs h1 h2 h3 h4 h5 h6 h7 h8 hp)
  exact @RchK.among _ _ _ { D := D } _ _ _ id (@RchK.of_qt _ _ _ { D := D } _ _ _ _ _ _ (r1.sub hD fun _ => id) r2)
end
end A64proof.Gcr
