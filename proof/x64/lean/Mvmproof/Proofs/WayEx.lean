import Mvmproof.Proofs.WayAll
import Mvmproof.Proofs.AmidEx
import Mvmproof.Proofs.AgainEx

/-!
# A call of the collector among threads that run, tried

`Ex18.back`: two threads, in the memory of `CollSweptEx.lean` and by the bytes there; in the code is also the check that calls the collector, for 576 MB, and the heap-exhausted routine (`AgainEx.lean`).  The second is asleep in a safe region, and its program writes what it likes on its stack below the SP that it has published, at any time: while the first takes the flag, waits, copies, and gives the flag back.
All that `call_ret` asks is so: the collector comes back, or the second writes for ever.
-/
namespace Mvmproof.Thr
open Mvmproof Mvmproof.Gcp

namespace Ex18
attribute [local instance] Ex.gca
open Mvmproof.Gcp.Ex3 Mvmproof.Gcp.Ex3.Am
open Mvmproof.Gcp.Ex (sp)

/-- What the check asks for. -/
def kb : Nat := 0x24000000
theorem hk : (eLea 0 12 kb).length = 8 := by decide +kernel
/-- The threads are the example's, with this code. -/
def L : Wl := { Ex17.L with code := cx kb, base := a0 }
theorem ok : L.Ok := ⟨Ex17.ok.sep, Ex17.ok.ln, Ex17.ok.rb⟩
def C3 : Rcx := C'.wc (cx kb) a0
theorem up {t : Rt} {A : Nat} (h : RtAt C'.code E0 A t) : RtAt (cx kb) a0 A t := Ex3.up hk h

/-- The heap and the machine at the call are the example's, but that the second thread says SAFE. -/
def C2 : Rcx := { C3 with M0 := write64 M 0x7B4655C001E8 2 }
def m0 : X := { mc with mem := write64 Mb 0x7B4655C001E8 2 }

/-! ## The second thread -/

/-- Its stack below the SP that it has published. -/
def U (z : Nat) : Prop := 0x7B4655F20000 ≤ z ∧ z < 0x7B4655F21000
theorem sk1 {z : Nat} (h : U z) : L.has (.sk 1) z := ⟨h.1, Nat.lt_trans h.2 (by decide)⟩
/-- It writes there, whatever it likes. -/
def G (κ : Nat → Ans) : Om κ L where
  St x y := ∃ m l, x.R 1 = .prog ∧ read64 x.w.mem (L.ad (.st 1)) = 2 ∧ read64 x.w.mem (L.ad (.mi 1 1)) = 0x7B4655F21000 ∧ (∀ z, ¬ U z → m.mem z = x.w.mem z) ∧ y = ⟨x.w.put 1 m l, x.R⟩
  W _ := False
  U := U
  alt := by
    rintro x _ ⟨m, l, r, s, p, h, rfl⟩
    exact .safe (by decide) (by decide) r s (fun a ha n z hz => h z fun u => n (ok.sep a (.sk 1) ha (by decide : 1 < 2) z hz (sk1 u))) fun z hz => h z fun u => hz ⟨sk1 u, by rw [p]; exact u.2⟩
  sub h := .inr (.inr ⟨1, by decide, by decide, .inr (.inr (.inr (sk1 h)))⟩)
  eff _ h z hz := by obtain ⟨m, l, -, -, -, h, rfl⟩ := h; exact h z hz
variable {κ : Nat → Ans}
theorem fro {x y : Cf} (h : Fro (Stp κ L (G κ)) x y) : y.R = x.R := by
  induction h with
  | here => rfl
  | step _ s ih =>
    cases s with
    | me _ => exact ih
    | alt h => obtain ⟨m, l, -, -, -, -, rfl⟩ := h; exact ih

/-! ## The threads at the call -/

def x0 : Cf where
  w := ⟨(Gcp.called m0).mem, fun i => if i = 0 then Gcp.called m0 else { Gcp.called m0 with rip := 0, fs := 0x7B4620000000, gs := 0x7B4620000000 }, fun _ => []⟩
  R _ := .prog
theorem start : ∃ s, Sit L 6 s x0.w (x0.as .prog) ∧ (s.th 0).pc = .run ∧ s.count = 0 := by
  obtain ⟨s, e, p0, p1, fl, c⟩ : ∃ s, Ex17.run (Stw.init 2) [(1, .sleep), (1, .go), (1, .go), (1, .go)] = some s ∧ (s.th 0).pc = .run ∧ (s.th 1).pc = .asleep ∧ s.flag = none ∧ s.count = 0 := ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨s, ⟨Ex17.run_reach (.init 2 (by decide) (by decide)) e, ⟨fun _ => by decide +kernel, fun _ => fl⟩, fun _ => by rw [c]; decide +kernel, by rw [c]; decide, fun i hi => ?_, fun h => ?_⟩, p0, c⟩
  · rcases (by have : i < 2 := hi; omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨.inl p0, by rw [p0]; decide +kernel⟩
    · exact ⟨.inr (.inl p1), by rw [p1]; decide +kernel⟩
  · have h : (s.th 0).pc = .asleep := h
    rw [p0] at h; cases h

/-! ## Where the first thread's things are -/

theorem parkT_ : RtAt code E0 (E0 + 9889) parkT :=
  park_at (rest := code.drop (9889 + 378)) (Nat.le_add_right ..) (by rw [Nat.add_sub_cancel_left]; decide +kernel) (by decide) fun u _ h => by have h : E0 + 9889 + u = E0 := h; omega
theorem tk_w {R0 : Nat → UInt64} (h : R0 5 = bp) : ∀ i, (tkOf C2 L R0).w i = (tkOf C2 L fun _ => bp).w i
  | 0 | 1 | 2 | 3 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => by show R0 5 + _ = bp + _; rw [h]; rfl
  | 4 | 5 | 6 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => rfl
  | _ + 22 => rfl
theorem tk_ok (R0 : Nat → UInt64) (h : R0 5 = bp) : (tkOf C2 L R0).Ok :=
  have ⟨a, b⟩ := Ex16.apart (n := takeW.length) (f := (tkOf C2 L fun _ => bp).w) (by decide +kernel)
  ⟨up entT, up parkT_, fun i hi => by rw [tk_w h]; exact a i hi, fun i hi j hj n => by rw [tk_w h, tk_w h]; exact b i hi j hj n, (by decide +kernel : C2.r 0x10000FF8 &&& 0xFFFFFFFF ≠ 0), (by decide : cpuN 0 + 2 ≠ 0)⟩
theorem wt_w {R0 : Nat → UInt64} (h : R0 5 = bp) (j : Nat) : ∀ i, (Wt.of (tkOf C2 L R0) 0 2).w j i = (Wt.of (tkOf C2 L fun _ => bp) 0 2).w j i
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => by show R0 5 + _ = bp + _; rw [h]; rfl
  | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | _ + 13 => rfl
theorem wt_ok (R0 : Nat → UInt64) (h : R0 5 = bp) : (Wt.of (tkOf C2 L R0) 0 2).Ok :=
  have q : ∀ j, j ≤ 2 → Pk.apB ((List.range waitW.length).map ((Wt.of (tkOf C2 L fun _ => bp) 0 2).w j)) = true := by decide +kernel
  ⟨up entT, fun j hj i hi => by rw [wt_w h]; exact (Ex16.apart (q j hj)).1 i hi, fun j hj i hi k hk n => by rw [wt_w h, wt_w h]; exact (Ex16.apart (q j hj)).2 i hi k hk n, (by decide : 2 < 2 ^ 32), (by decide : 0 < 2)⟩
theorem one : One L (G κ) C2 2 where
  code := rfl
  base := rfl
  A := rfl
  fs := rfl
  gs := rfl
  da := by decide +kernel
  num := by decide +kernel
  sp := by decide
  lo := by decide
  hi := by decide
  w _ h := h.elim
  tk := tk_ok
  wt := wt_ok
  n := rfl

theorem eaE2 : ∀ i, i < 41 → (C2.ea i).toNat = al.getD i 0 := by decide +kernel
/-- Bytes from `a` to `e` that are none of the handshake's words, nor on another's stack. -/
theorem fre {a e y : Nat} (t : ((Wl.locs 2).all fun k => k == .sk 0 || decide (e ≤ (Wl.iv L k).1) || decide ((Wl.iv L k).2 ≤ a)) = true) (h1 : a ≤ y) (h2 : y < e) : @Oth.Free (L.run (G κ)) y := by
  have q : ∀ k : Lc, k.ok 2 → k ≠ .sk 0 → ¬ L.has k y := fun k hk n h => by
    have q := List.all_eq_true.mp t k (Wl.mem_locs hk)
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at q
    have := Wl.has_iv h
    rcases q with (q | q) | q
    · exact n q
    · omega
    · omega
  exact ⟨fun u => q (.sk 1) (by decide : 1 < 2) nofun (sk1 u), fun ⟨k, hk, n, h⟩ => q k hk n h⟩
theorem entA : @EntA (L.run (G κ)) C2 m0 := by
  letI := L.run (G κ)
  have w : ∀ i, i < 41 → ∀ y, Gcp.Bw (C2.ea i) y → al.getD i 0 ≤ y ∧ y < al.getD i 0 + 8 := fun i hi y h => by unfold Gcp.Bw at h; rwa [eaE2 i hi] at h
  exact {
    loc := ⟨fun i hi => by rw [eaE2 i hi]; exact (by decide +kernel : ∀ i, i < 41 → al.getD i 0 + 8 ≤ 2 ^ 64 ∧ (al.getD i 0 + 128 ≤ C2.sp.toNat ∨ C2.sp.toNat ≤ al.getD i 0)) i hi, fun i hi j hj => by
      unfold Gcp.Ap; rw [eaE2 i hi, eaE2 j (by omega)]
      exact (by decide +kernel : ∀ i, i < 41 → ∀ j, j < i → al.getD i 0 + 8 ≤ al.getD j 0 ∨ al.getD j 0 + 8 ≤ al.getD i 0) i hi j hj⟩
    em := ⟨fun i => read64 C2.M0 (C2.ea i), fun a _ h => by
      show write64 M _ _ a = write64 Mb _ _ a
      unfold write64
      rw [mb fun p hp q => ?_]
      obtain ⟨i, hi, e⟩ := (by decide : ∀ p ∈ wb, ∃ i, i < 24 ∧ p.1 = al.getD i 0) p hp
      refine h i hi ?_
      unfold Gcp.Bw; rw [eaE2 i (by omega), ← e]; exact q, fun _ _ => rfl⟩
    sp := by decide +kernel
    rsp := by decide +kernel
    sg := rfl
    rip := by decide
    r14 := .inl (by decide +kernel)
    da := by decide +kernel
    tb := by decide +kernel
    arm := by decide +kernel
    fl := by decide +kernel
    cnt := by decide +kernel
    sn := by decide +kernel
    gate := .inr (by decide +kernel)
    reg := by decide +kernel
    lots := by decide +kernel
    top := by decide +kernel
    lim := by decide +kernel
    lO := fun y h u => by
      have h : 0x10000078 ≤ y ∧ y < 0x10000078 + 8 := h
      have u : U y := u
      unfold U at u; omega
    rO := fun i hi y h u => by
      have q := (by decide +kernel : ∀ i ∈ rdA, i < 41 ∧ al.getD i 0 + 8 ≤ 0x7B4655F20000) i hi
      have := w i q.1 y h
      have u : U y := u
      unfold U at u; omega
    wO := fun i hi y h => by
      rcases hi with rfl | rfl | rfl
      · have := w 15 (by decide) y h; exact fre (a := 0x7FFC736FC028) (e := 0x7FFC736FC030) (by decide +kernel) this.1 this.2
      · have := w 17 (by decide) y h; exact fre (a := 0x10005628) (e := 0x10005630) (by decide +kernel) this.1 this.2
      · have := w 18 (by decide) y h; exact fre (a := 0x10000EE0) (e := 0x10000EE8) (by decide +kernel) this.1 this.2
    fit := by decide
    stk := fun y h => fre (a := 0x7FFC736FBF88) (e := 0x7FFC736FC0A8) (by decide +kernel)
      (by have : C2.bp.toNat = 0x7FFC736FC040 := rfl; have : C2.sp.toNat = 0x7FFC736FC000 := rfl; unfold Off at h; omega)
      (by have : C2.bp.toNat = 0x7FFC736FC040 := rfl; have : C2.sp.toNat = 0x7FFC736FC000 := rfl; unfold Off at h; omega) }

/-! ## When the second has been waited for -/

/-- What the first thread writes on its way there. -/
def o1 : List (Nat × Nat) := [(0x10000FC8, 8), (0x7B4655C000C0, 48), (0x7B4655C00168, 16), (0x7FFC736FBF88, 0x78), (0x7FFC736FC010, 8), (0x7FFC736FC028, 24)]
theorem own {z : Nat} (h : own1 L C2 z) : In o1 z := by
  have t : ∀ a : Lc, a ∈ [.sh 0, .sh 1, .sh 2, .sh 3, .sh 4, .sh 5, .sh 6, .st 0, .mi 0 1] → Bw (L.ad a) z → In o1 z := fun a ha h => by
    obtain ⟨p, hp, a, b⟩ := (by decide +kernel : ∀ a ∈ [Lc.sh 0, .sh 1, .sh 2, .sh 3, .sh 4, .sh 5, .sh 6, .st 0, .mi 0 1], ∃ p ∈ o1, p.1 ≤ (L.ad a).toNat ∧ (L.ad a).toNat + 8 ≤ p.1 + p.2) a ha
    unfold Bw at h; exact ⟨p, hp, by omega, by omega⟩
  rcases h with ⟨k, hk, h⟩ | h | h | h | ⟨i, h1, h2, h⟩
  · exact t (.sh k) ((by decide : ∀ k, k < 7 → Lc.sh k ∈ [Lc.sh 0, .sh 1, .sh 2, .sh 3, .sh 4, .sh 5, .sh 6, .st 0, .mi 0 1]) k hk) h
  · exact t _ (by decide) h
  · exact t _ (by decide) h
  · have : C2.sp.toNat = 0x7FFC736FC000 := rfl
    unfold Off at h
    exact ⟨(0x7FFC736FBF88, 0x78), by decide, by show 0x7FFC736FBF88 ≤ z; omega, by show z < 0x7FFC736FBF88 + 0x78; omega⟩
  · obtain ⟨p, hp, a, b⟩ := (by decide +kernel : ∀ i, i < 17 → 13 ≤ i → ∃ p ∈ o1, p.1 ≤ al.getD i 0 ∧ al.getD i 0 + 8 ≤ p.1 + p.2) i h2 h1
    unfold Bw at h; rw [eaE2 i (by omega)] at h; exact ⟨p, hp, by omega, by omega⟩

section
variable {y : Cf} {Wa : Wt} {s : Stw.S}
/-- Memory from `a` to `e` is as at the call. -/
theorem kept (h : Halt L (G κ) C2 2 m0 Wa y.w) {a e z : Nat} (t : (∀ p ∈ o1, e ≤ p.1 ∨ p.1 + p.2 ≤ a) ∧ (∀ i, i < 19 → e ≤ al.getD i 0 ∨ al.getD i 0 + 8 ≤ a) ∧ (e ≤ 0x7B4655F20000 ∨ 0x7B4655F21000 ≤ a)) (h1 : a ≤ z) (h2 : z < e) : y.w.mem z = m0.mem z :=
  h.as0 z (fun u => by have u : U z := u; have := t.2.2; unfold U at u; omega) (fun q => by obtain ⟨p, hp, q⟩ := own q; have := t.1 p hp; omega)
    fun i hi q => by have := t.2.1 i hi; unfold Bw at q; rw [eaE2 i (by omega)] at q; omega
theorem st1 (h : Halt L (G κ) C2 2 m0 Wa y.w) : read64 y.w.mem (L.ad (.st 1)) = 2 :=
  (rd_bytes (by decide +kernel) fun _ hz => kept h (a := 0x7B4655C001E8) (e := 0x7B4655C001F0) (by decide +kernel) hz.1 hz.2).trans (by decide +kernel)
theorem mi1 (h : Halt L (G κ) C2 2 m0 Wa y.w) : read64 y.w.mem (L.ad (.mi 1 1)) = 0x7B4655F21000 :=
  (rd_bytes (by decide +kernel) fun _ hz => kept h (a := 0x7B4655C001F0) (e := 0x7B4655C001F8) (by decide +kernel) hz.1 hz.2).trans (by decide +kernel)

attribute [local instance] oth
/-- As if the collector had come there with nobody else about; what is where it pushes is not said. -/
def Nn (y : Cf) (z : Nat) : UInt8 := if z + 8 * 15 < sp.toNat ∨ sp.toNat ≤ z then N S20 z else y.w.mem z
theorem Nn_of {z : Nat} (h : Off sp 15 z) : Nn y z = N S20 z := ite_eq_left h
theorem em : Em C' mc.mem (C'.vat mc S20) (Nn y) := by
  have q := fill (l := S20) (by decide)
  exact ⟨fun a h1 h2 => (Nn_of h1).trans (q.fr a h1 h2), fun i hi => (rd_bytes (ent0.loc.tp i (by omega)).1 fun z hz => Nn_of (ent0.loc.off (i := i) (by omega) hz)).trans (q.v i hi)⟩
theorem now (A : Sit L 6 s y.w (y.as (.wt Wa))) (h : Halt L (G κ) C2 2 m0 Wa y.w) : ∀ z, ¬ In dw z → y.w.mem z = Nn y z := by
  intro z hz
  by_cases o : Off sp 15 z
  rotate_left
  · exact (ite_eq_right o).symm
  rw [Nn_of o]
  have q := fill (l := S20) (by decide)
  have n1 : ¬ Bw 0x7B4655C001E8 z := fun q => hz ⟨(0x7B4655C001E8, 8), by decide, q⟩
  have mz : m0.mem z = Mb z := wr_out (by decide) n1
  have w : ∀ i, i < 24 → (Gcp.Bw (C'.ea i) z ↔ al.getD i 0 ≤ z ∧ z < al.getD i 0 + 8) := fun i hi => by unfold Gcp.Bw; rw [show C'.ea i = Gcp.Ex3.C.ea i from rfl, eaE i (by omega)]
  by_cases c : ∃ i, i < 24 ∧ Bw (C'.ea i) z
  · obtain ⟨i, hi, b⟩ := c
    by_cases i20 : i < 20
    · refine by_word (((congrArg (read64 y.w.mem) (ea_eq (C := C2) (C' := C') rfl rfl i i20)).symm.trans (h.v i i20)).trans ((hv_eq (C' := C') (M := Mb) (by decide +kernel) (by decide +kernel) i i20).trans ?_)) (ent0.loc.tp i (by omega)).1 b
      refine Eq.trans ?_ (q.v i hi).symm
      unfold Rcx.vat; rw [ite_eq_left (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]; rfl
    by_cases e : i = 20
    · subst e
      exact absurd ⟨(0x7B4655C000C0, 48), by decide, ((w 20 (by decide)).mp b).1, Nat.lt_trans ((w 20 (by decide)).mp b).2 (by decide)⟩ hz
    have k := (w i hi).mp b
    refine (kept h (a := al.getD i 0) (e := al.getD i 0 + 8) ((by decide +kernel : ∀ i, i < 24 → 20 < i → (∀ p ∈ o1, al.getD i 0 + 8 ≤ p.1 ∨ p.1 + p.2 ≤ al.getD i 0) ∧ (∀ j, j < 19 → al.getD i 0 + 8 ≤ al.getD j 0 ∨ al.getD j 0 + 8 ≤ al.getD i 0) ∧
      (al.getD i 0 + 8 ≤ 0x7B4655F20000 ∨ 0x7B4655F21000 ≤ al.getD i 0)) i hi (by omega)) k.1 k.2).trans (mz.trans ?_)
    refine by_word (Eq.trans ?_ (q.v i hi).symm) (ent0.loc.tp i (by omega)).1 b
    unfold Rcx.vat; rw [ite_eq_right (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]; rfl
  have f : N S20 z = Mb z := q.fr z o fun i hi b => c ⟨i, hi, b⟩
  by_cases b : Bw (L.ad (.st 0)) z
  · refine by_word (Eq.trans ?_ (by decide +kernel : (3 : UInt64) = read64 (N S20) (L.ad (.st 0)))) (by decide +kernel) b
    exact (A.all.is 0 (by decide)).2.2.2.2
  refine (h.as0 z (fun u => hz ⟨(0x7B4655F20000, 0x1000), by decide, u⟩) (fun q => ?_) fun i hi b => c ⟨i, by omega, by rw [← ea_eq (C := C2) (C' := C') rfl rfl i (by omega)]; exact b⟩).trans (mz.trans f.symm)
  obtain ⟨p, hp, q⟩ := own q
  have c : ∀ i, i < 24 → ¬ (al.getD i 0 ≤ z ∧ z < al.getD i 0 + 8) := fun i hi q => c ⟨i, hi, (w i hi).mpr q⟩
  have b : ¬ (0x7B4655C00168 ≤ z ∧ z < 0x7B4655C00168 + 8) := b
  have o : z + 8 * 15 < 0x7FFC736FC000 ∨ 0x7FFC736FC000 ≤ z := o
  have d1 : ¬ (0x7B4655C000C0 ≤ z ∧ z < 0x7B4655C000C0 + 48) := fun q => hz ⟨(0x7B4655C000C0, 48), by decide, q⟩
  have d2 : ¬ (0x7B4655C00170 ≤ z ∧ z < 0x7B4655C00170 + 8) := fun q => hz ⟨(0x7B4655C00170, 8), by decide, q⟩
  have c13 : ¬ (0x7FFC736FC038 ≤ z ∧ z < 0x7FFC736FC038 + 8) := c 13 (by decide)
  have c14 : ¬ (0x7FFC736FC030 ≤ z ∧ z < 0x7FFC736FC030 + 8) := c 14 (by decide)
  have c15 : ¬ (0x7FFC736FC028 ≤ z ∧ z < 0x7FFC736FC028 + 8) := c 15 (by decide)
  have c16 : ¬ (0x7FFC736FC010 ≤ z ∧ z < 0x7FFC736FC010 + 8) := c 16 (by decide)
  have c19 : ¬ (0x10000FC8 ≤ z ∧ z < 0x10000FC8 + 8) := c 19 (by decide)
  simp only [o1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at q <;> omega

/-- **All that the collection asks.** -/
theorem cld (r : y.R 1 = .prog) (A : Sit L 6 s y.w (y.as (.wt Wa))) (c : s.count = 0) (h : Halt L (G κ) C2 2 m0 Wa y.w) : Cld L 6 s y m0 Wa C3 bp Mb (Nn y) := by
  have b1 : (y.pubd L).b 1 = true := by show (read64 _ _ != 0) = true; rw [st1 h]; rfl
  have s1 : (y.pubd L).sp 1 = 0x7B4655F21000 := by show min (read64 _ _).toNat _ = _; rw [mi1 h]; decide +kernel
  have k1 : (y.pubd L).pk 1 = false := by show (match y.R 1 with | .en _ => true | _ => false) = false; rw [r]
  have j1 : ∀ {j}, j < L.n → j ≠ 0 → j = 1 := fun {j} hj n => by have : j < 2 := hj; omega
  exact {
    oth := {
      d := fun z hz => Ex17.wr (hz.imp_right fun ⟨j, hj, n, q⟩ => ⟨j, hj, n, by
        obtain rfl := j1 hj n
        rw [s1] at q; exact q.imp_left fun q => ⟨rfl, q.2⟩⟩)
      r := fun z hz => Ex17.nd (hz.imp_right (·.imp_right (·.imp_right fun ⟨j, hj, n, q⟩ => ⟨j, hj, n, by
        obtain rfl := j1 hj n
        rw [b1, k1] at q
        rcases q with q | q | q | q
        · cases q.1
        · exact .inr (.inl q)
        · exact .inr (.inr (.inl q))
        · cases q.1⟩)))
      z := by rintro a rfl; exact ⟨1, by decide, by decide, b1, by decide +kernel⟩ }
    jn := by
      have e := h.wa
      refine ⟨rfl, rfl, by rw [e]; rfl, ?_, h.r5, ?_⟩
      · rw [h.r5]; decide +kernel
      · rw [e]; show C'.r 0x10000FC8 = cpuN 0 + 2; decide +kernel
    sg := h.sg
    ent := ent0.wc
    em := { em with }
    now := now A h
    all := Gcp.Ex3.Am.all.wc
    fin := fin0.wc
    code := ⟨cod.lo, up cod.a, up cod.b, up cod.d, up cod.e, up cod.f, up cod.l⟩
    codeS := ⟨up codS.a, up codS.b, up codS.c, up codS.x, up codS.d, up codS.e⟩
    enT := up entT
    A := rfl
    scanT := up (@Cpx.tab _ .none _ _ _ _ _ _ _ _ cpx)
    stk := stk
    cnt := by rw [c]; decide +kernel
    lt := by rw [c]; decide
    rl := fun R0 => ⟨up codS.d, (Ex17.rl_ok R0).2, (Ex17.rl_ok R0).3⟩
    rlO := fun R0 => ⟨rfl, rfl, (Ex17.rl_of R0).da, rfl⟩ }
end

/-- **The collector is called while the second thread writes on its stack, and comes back**: what can be reached has been copied, the first thread runs, one collection more is counted, and its machine is what the collector leaves, but for what is the second's to write.  It has a step to take until then, whatever the second has written. -/
theorem back (hκ : ∀ j M, (κ j).put M = M) : ∃ s, Sit L 6 s x0.w (x0.as .prog) ∧ Wk κ L (G κ) (fun y => ∃ s' L1 S p M1 N m5 f, Sit L 6 s' y.w (y.as .prog) ∧ (s'.th 0).pc = .run ∧ s'.count = 1 ∧
    Ended C3 L1 S p M1 ∧ Gcp.Ret (hiR C3 f) p M1 N m5 ∧ m5.reg 15 = m0.reg 15 ∧ y.w.m 0 = @X.lay (L.back (G κ) oth) m5 y.w.mem) x0 := by
  obtain ⟨s, A, p, c⟩ := start
  refine ⟨s, A, (call_ret (Pr := fun o C => o = oth ∧ C = C3) ok hκ one (up entT) entA A p (by decide +kernel) rfl fun y s1 Wa f B k _ h =>
    ⟨oth, C3, bp, Mb, Nn y, ⟨rfl, rfl⟩, cld (congrFun (fro f) 1) B (k.trans c) h⟩).mono fun y r => ?_⟩
  cases r with
  | ret h B q k e r m15 e6 _ => obtain ⟨-, -, -, -, -, -, -, -, -, ⟨rfl, rfl⟩, -⟩ := h; exact ⟨_, _, _, _, _, _, _, _, B, q, by rw [k, c], e, r, m15, e6⟩
  | full h _ e le => obtain ⟨-, -, -, -, -, -, -, -, -, ⟨rfl, rfl⟩, -⟩ := h; exact absurd ⟨_, _, e.inv.cps, le⟩ fits_
end Ex18
end Mvmproof.Thr
