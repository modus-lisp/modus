import Mvmproof.Proofs.WayIo
import Mvmproof.Proofs.AmidEx
import Mvmproof.Proofs.AgainEx

/-!
# A call of the collector among threads that run, tried

`Ex18.back`: two threads, in the memory of `CollSweptEx.lean` and by the bytes there; in the code is also the check that calls the collector, for 576 MB, and the heap-exhausted routine (`AgainEx.lean`).
**The second runs when the first calls the collector**, and has to be waited for.  It is as `WayIo.lean` says: it writes what it likes on its stack, goes into a safe region with the trap's bytes, from where it is at the call (`goes_in`) or at any later time, writes on its stack there too, comes out, and so on:
while the first takes the flag, waits, copies, and gives the flag back.  What it has published before the call is of no use: the SP, the frontier and the count in memory are old ones.
All that `call_ret` asks is so: the collector comes back, or the second goes on for ever.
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

/-- What the second thread has published is from an earlier time, and it says RUNNING. -/
def old (M : Nat → UInt8) : Nat → UInt8 := write64 (write64 (write64 (write64 M 0x7B4655C001E8 3) 0x7B4655C001F0 0x7B4655F20800) 0x7B4630005010 5) 0x7B4655C1A030 0x2070200010
/-- The heap and the machine at the call are the example's, but for that. -/
def C2 : Rcx := { C3 with M0 := old M }
def m0 : X := { mc with mem := old Mb }

/-! ## The second thread -/

/-- Where its frames end that the collector looks at, and its region's frontier. -/
abbrev sp1 : UInt64 := 0x7B4655F21000
abbrev fr1 : UInt64 := 0x2070200030
variable {κ : Nat → Ans}
/-- All that is asked of what the second does, to begin with: it writes some words of its own, and its stack below `tp`. -/
structure Is (G : Om κ L) (tp : UInt64) : Prop where
  w : ∀ z, ¬ G.W z
  u : G.U = Io.U L 1 tp
  t : tp.toNat ≤ 0x7B4655F21088
variable {tp : UInt64}
/-- What it writes in all. -/
def ul : List (Nat × Nat) := [(0x7B4655C001E8, 16), (0x7B4630005010, 8), (0x7B4655C1A030, 8), (0x7B4655C000C0, 16), (0x7B4655C000E0, 16), (0x7B4655F20000, 0x1088)]
theorem uin (t : tp.toNat ≤ 0x7B4655F21088) {z : Nat} (h : Io.U L 1 tp z) : In ul z := by
  rcases h with ⟨k, ha, h⟩ | h
  · obtain ⟨p, hp, a, b⟩ := (by decide +kernel : ∀ a ∈ Io.ws 1, ∃ p ∈ ul, p.1 ≤ (L.ad a).toNat ∧ (L.ad a).toNat + 8 ≤ p.1 + p.2) k ha
    have h : Bw (L.ad k) z := by
      simp only [Io.ws, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
    unfold Bw at h; exact ⟨p, hp, by omega, by omega⟩
  · have h : 0x7B4655F20000 ≤ z ∧ z < tp.toNat := h
    exact ⟨(0x7B4655F20000, 0x1088), by decide, h.1, by show z < 0x7B4655F20000 + 0x1088; omega⟩
theorem ulc (t : tp.toNat ≤ 0x7B4655F21088) {z : Nat} (h : Io.U L 1 tp z) : ∃ k : Lc, k.ok 2 ∧ k ≠ .sk 0 ∧ L.has k z := by
  rcases h with ⟨a, ha, h⟩ | h
  · simp only [Io.ws, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨_, ?_, ?_, h⟩ <;> simp [Lc.ok]
  · have h : 0x7B4655F20000 ≤ z ∧ z < tp.toNat := h
    exact ⟨.sk 1, (by decide : 1 < 2), nofun, h.1, by show z < 0x7B4655F30000; omega⟩
/-- The old words are its own. -/
theorem old_out {M : Nat → UInt8} {z : Nat} (h : ¬ Io.U L 1 tp z) : old M z = M z := by
  have w : ∀ a ∈ [Lc.st 1, .mi 1 1, .mi 1 0, .fr 1], ¬ Bw (L.ad a) z := fun a ha hb => h (.inl ⟨a, by revert ha; simp only [Io.ws, List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl | rfl) <;> simp, by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> exact hb⟩)
  have e : L.ad (.st 1) = 0x7B4655C001E8 ∧ L.ad (.mi 1 1) = 0x7B4655C001F0 ∧ L.ad (.mi 1 0) = 0x7B4630005010 ∧ L.ad (.fr 1) = 0x7B4655C1A030 := by decide +kernel
  have a := w (.st 1) (by simp); have b := w (.mi 1 1) (by simp); have c := w (.mi 1 0) (by simp); have d := w (.fr 1) (by simp)
  rw [e.1] at a; rw [e.2.1] at b; rw [e.2.2.1] at c; rw [e.2.2.2] at d
  unfold old
  rw [wr_out (by decide) d, wr_out (by decide) c, wr_out (by decide) b, wr_out (by decide) a]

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
section
variable {G : Om κ L}
theorem one (I : Is G tp) : One L G C2 2 where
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
  w z h := absurd h (I.w z)
  tk := tk_ok
  wt := wt_ok
  n := rfl

theorem eaE2 : ∀ i, i < 41 → (C2.ea i).toNat = al.getD i 0 := by decide +kernel
/-- Bytes from `a` to `e` that are none of the handshake's words, nor on another's stack. -/
theorem fre (I : Is G tp) {a e y : Nat} (t : ((Wl.locs 2).all fun k => k == .sk 0 || decide (e ≤ (Wl.iv L k).1) || decide ((Wl.iv L k).2 ≤ a)) = true) (h1 : a ≤ y) (h2 : y < e) : @Oth.Free (L.run G) y := by
  have q : ∀ k : Lc, k.ok 2 → k ≠ .sk 0 → ¬ L.has k y := fun k hk n h => by
    have q := List.all_eq_true.mp t k (Wl.mem_locs hk)
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at q
    have := Wl.has_iv h
    rcases q with (q | q) | q
    · exact n q
    · omega
    · omega
  exact ⟨fun u => let ⟨k, a, b, c⟩ := ulc I.t (I.u ▸ u); q k a b c, fun ⟨k, hk, n, h⟩ => q k hk n h⟩
theorem entA (I : Is G tp) : @EntA (L.run G) C2 m0 := by
  letI := L.run G
  have w : ∀ i, i < 41 → ∀ y, Gcp.Bw (C2.ea i) y → al.getD i 0 ≤ y ∧ y < al.getD i 0 + 8 := fun i hi y h => by unfold Gcp.Bw at h; rwa [eaE2 i hi] at h
  exact {
    loc := ⟨fun i hi => by rw [eaE2 i hi]; exact (by decide +kernel : ∀ i, i < 41 → al.getD i 0 + 8 ≤ 2 ^ 64 ∧ (al.getD i 0 + 128 ≤ C2.sp.toNat ∨ C2.sp.toNat ≤ al.getD i 0)) i hi, fun i hi j hj => by
      unfold Gcp.Ap; rw [eaE2 i hi, eaE2 j (by omega)]
      exact (by decide +kernel : ∀ i, i < 41 → ∀ j, j < i → al.getD i 0 + 8 ≤ al.getD j 0 ∨ al.getD j 0 + 8 ≤ al.getD i 0) i hi j hj⟩
    em := ⟨fun i => read64 C2.M0 (C2.ea i), fun a _ h => by
      show old M a = old Mb a
      have old_eq : ∀ {f g : Nat → UInt8}, f a = g a → old f a = old g a := fun h => by unfold old write64; simp only [h]
      refine old_eq (mb fun p hp q => ?_)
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
      have u : G.U y := u
      obtain ⟨p, hp, u⟩ := uin I.t (I.u ▸ u)
      have := (by decide : ∀ p ∈ ul, 0x10000080 ≤ p.1) p hp; omega
    rO := fun i hi y h u => by
      have q := (by decide +kernel : ∀ i ∈ rdA, i < 41 ∧ ∀ p ∈ ul, al.getD i 0 + 8 ≤ p.1 ∨ p.1 + p.2 ≤ al.getD i 0) i hi
      have := w i q.1 y h
      have u : G.U y := u
      obtain ⟨p, hp, u⟩ := uin I.t (I.u ▸ u)
      have := q.2 p hp; omega
    wO := fun i hi y h => by
      rcases hi with rfl | rfl | rfl
      · have := w 15 (by decide) y h; exact fre I (a := 0x7FFC736FC028) (e := 0x7FFC736FC030) (by decide +kernel) this.1 this.2
      · have := w 17 (by decide) y h; exact fre I (a := 0x10005628) (e := 0x10005630) (by decide +kernel) this.1 this.2
      · have := w 18 (by decide) y h; exact fre I (a := 0x10000EE0) (e := 0x10000EE8) (by decide +kernel) this.1 this.2
    fit := by decide
    stk := fun y h => fre I (a := 0x7FFC736FBF88) (e := 0x7FFC736FC0A8) (by decide +kernel)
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
theorem kept (I : Is G tp) (h : Halt L G C2 2 m0 Wa y.w) {a e z : Nat} (t : (∀ p ∈ o1, e ≤ p.1 ∨ p.1 + p.2 ≤ a) ∧ (∀ i, i < 19 → e ≤ al.getD i 0 ∨ al.getD i 0 + 8 ≤ a) ∧ (∀ p ∈ ul, e ≤ p.1 ∨ p.1 + p.2 ≤ a)) (h1 : a ≤ z) (h2 : z < e) : y.w.mem z = m0.mem z :=
  h.as0 z (fun u => by obtain ⟨p, hp, u⟩ := uin I.t (I.u ▸ u); have := t.2.2 p hp; omega) (fun q => by obtain ⟨p, hp, q⟩ := own q; have := t.1 p hp; omega)
    fun i hi q => by have := t.2.1 i hi; unfold Bw at q; rw [eaE2 i (by omega)] at q; omega
attribute [local instance] oth
/-- As if the collector had come there with nobody else about; what is where it pushes is not said. -/
def Nn (y : Cf) (z : Nat) : UInt8 := if z + 8 * 15 < sp.toNat ∨ sp.toNat ≤ z then N S20 z else y.w.mem z
theorem Nn_of {z : Nat} (h : Off sp 15 z) : Nn y z = N S20 z := ite_eq_left h
theorem em : Em C' mc.mem (C'.vat mc S20) (Nn y) := by
  have q := fill (l := S20) (by decide)
  exact ⟨fun a h1 h2 => (Nn_of h1).trans (q.fr a h1 h2), fun i hi => (rd_bytes (ent0.loc.tp i (by omega)).1 fun z hz => Nn_of (ent0.loc.off (i := i) (by omega) hz)).trans (q.v i hi)⟩
/-- What the second has published before it rests: its SP, its frontier, the count; and between that SP and `tp` its stack is as the example has it. -/
structure Pub (tp : UInt64) (M : Nat → UInt8) : Prop where
  p : Io.Pb L 1 6 sp1 fr1 M
  s : ∀ z, 0x7B4655F21000 ≤ z → z < tp.toNat → M z = N S20 z
theorem now (I : Is G tp) (P : Pub tp y.w.mem) (A : Sit L 6 s y.w (y.as (.wt Wa))) (h : Halt L G C2 2 m0 Wa y.w) : ∀ z, ¬ In dw z → y.w.mem z = Nn y z := by
  intro z hz
  by_cases o : Off sp 15 z
  rotate_left
  · exact (ite_eq_right o).symm
  rw [Nn_of o]
  have q := fill (l := S20) (by decide)
  by_cases u : Io.U L 1 tp z
  · -- what the second writes: it has published it, or it is its to write
    have t : ∀ a ∈ [Lc.st 1, .sh 1, .sh 2, .sh 5, .sh 6], ¬ Bw (L.ad a) z := fun a ha h => hz (by
      obtain ⟨p, hp, a, b⟩ := (by decide +kernel : ∀ a ∈ [Lc.st 1, .sh 1, .sh 2, .sh 5, .sh 6], ∃ p ∈ dw, p.1 ≤ (L.ad a).toNat ∧ (L.ad a).toNat + 8 ≤ p.1 + p.2) a ha
      unfold Bw at h; exact ⟨p, hp, by omega, by omega⟩)
    rcases u with ⟨a, ha, h⟩ | h
    · simp only [Io.ws, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (t _ (by simp) h).elim
      · exact by_word (P.p.2.2.trans (by decide +kernel : (6 : UInt64) = read64 (N S20) (L.ad (.mi 1 0)))) (by decide +kernel) h
      · exact by_word (P.p.1.trans (by decide +kernel : sp1 = read64 (N S20) (L.ad (.mi 1 1)))) (by decide +kernel) h
      · exact by_word (P.p.2.1.trans (by decide +kernel : fr1 = read64 (N S20) (L.ad (.fr 1)))) (by decide +kernel) h
      · exact (t _ (by simp) h).elim
      · exact (t _ (by simp) h).elim
      · exact (t _ (by simp) h).elim
      · exact (t _ (by simp) h).elim
    · have h : 0x7B4655F20000 ≤ z ∧ z < tp.toNat := h
      by_cases b : z < 0x7B4655F21000
      · exact (hz ⟨(0x7B4655F20000, 0x1000), by decide, h.1, b⟩).elim
      · exact P.s z (by omega) h.2
  have mz : m0.mem z = Mb z := old_out u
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
    refine (kept I h (a := al.getD i 0) (e := al.getD i 0 + 8) ((by decide +kernel : ∀ i, i < 24 → 20 < i → (∀ p ∈ o1, al.getD i 0 + 8 ≤ p.1 ∨ p.1 + p.2 ≤ al.getD i 0) ∧ (∀ j, j < 19 → al.getD i 0 + 8 ≤ al.getD j 0 ∨ al.getD j 0 + 8 ≤ al.getD i 0) ∧
      (∀ p ∈ ul, al.getD i 0 + 8 ≤ p.1 ∨ p.1 + p.2 ≤ al.getD i 0)) i hi (by omega)) k.1 k.2).trans (mz.trans ?_)
    refine by_word (Eq.trans ?_ (q.v i hi).symm) (ent0.loc.tp i (by omega)).1 b
    unfold Rcx.vat; rw [ite_eq_right (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]; rfl
  have f : N S20 z = Mb z := q.fr z o fun i hi b => c ⟨i, hi, b⟩
  by_cases b : Bw (L.ad (.st 0)) z
  · refine by_word (Eq.trans ?_ (by decide +kernel : (3 : UInt64) = read64 (N S20) (L.ad (.st 0)))) (by decide +kernel) b
    exact (A.all.is 0 (by decide)).2.2.2.2
  refine (h.as0 z (I.u ▸ u) (fun q => ?_) fun i hi b => c ⟨i, by omega, by rw [← ea_eq (C := C2) (C' := C') rfl rfl i (by omega)]; exact b⟩).trans (mz.trans f.symm)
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
theorem cld (I : Is G tp) (P : Pub tp y.w.mem) (b1 : (y.pubd L).b 1 = true) (A : Sit L 6 s y.w (y.as (.wt Wa))) (c : s.count = 0) (h : Halt L G C2 2 m0 Wa y.w) : Cld L 6 s y m0 Wa C3 bp Mb (Nn y) := by
  have s1 : (y.pubd L).sp 1 = 0x7B4655F21000 := by show min (read64 _ _).toNat _ = _; rw [P.p.1]; decide +kernel
  have j1 : ∀ {j}, j < L.n → j ≠ 0 → j = 1 := fun {j} hj n => by have : j < 2 := hj; omega
  exact {
    oth := {
      d := fun z hz => Ex17.wr (hz.imp_right fun ⟨j, hj, n, q⟩ => ⟨j, hj, n, by
        obtain rfl := j1 hj n
        rw [s1] at q; exact q.imp_left fun q => ⟨rfl, q.2⟩⟩)
      r := fun z hz => by
        rcases hz with q | q | q | ⟨j, hj, n, q⟩
        · exact Ex17.nd (.inl q)
        · exact Ex17.nd (.inr (.inl q))
        · exact Ex17.nd (.inr (.inr (.inl q)))
        obtain rfl := j1 hj n
        rw [s1, b1] at q
        rcases q with q | q | q | ⟨-, q⟩
        · cases q.1
        · exact Ex17.nd (.inr (.inr (.inr ⟨1, hj, n, .inr (.inl q)⟩)))
        · exact Ex17.nd (.inr (.inr (.inr ⟨1, hj, n, .inr (.inr (.inl q))⟩)))
        · exact ⟨(0x7B4655F21020, 8), by decide, by show 0x7B4655F21020 ≤ z; omega, by show z < 0x7B4655F21020 + 8; omega⟩
      z := by rintro a rfl; exact ⟨1, by decide, by decide, b1, by decide +kernel⟩ }
    jn := by
      have e := h.wa
      refine ⟨rfl, rfl, by rw [e]; rfl, ?_, h.r5, ?_⟩
      · rw [h.r5]; decide +kernel
      · rw [e]; show C'.r 0x10000FC8 = cpuN 0 + 2; decide +kernel
    sg := h.sg
    ent := ent0.wc
    em := { em with }
    now := now I P A h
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

/-- **What the second is like, from `x` on**, where the first has just called the collector: when it has been waited for, however long that was, it has published. -/
structure Sec (G : Om κ L) (tp : UInt64) (x : Cf) : Prop extends Is G tp where
  hκ : ∀ j M, (κ j).put M = M
  start : ∃ s, Sit L 6 s x.w (x.as .prog) ∧ (s.th 0).pc = .run ∧ s.count = 0 ∧ (s.th 1).pc = .run
  cn : read64 x.w.mem (L.ad (.fix 3)) = 2
  m0 : x.w.m 0 = Gcp.called m0
  rest : ∀ {y s Wa}, Fro (Stq κ L G 6 0) x y → Sit L 6 s y.w (y.as (.wt Wa)) → (y.w.m 0).rip = Wa.A + 0x5ff → Pub tp y.w.mem ∧ (y.pubd L).b 1 = true
variable {x : Cf}
attribute [local instance] oth
theorem Sec.clds (I : Sec G tp x) {y : Cf} {Wa : Wt} {s0 s1 : Stw.S} (c : s0.count = 0) (f : Fro (Stq κ L G 6 s0.count) x y) (A : Sit L 6 s1 y.w (y.as (.wt Wa))) (k : s1.count = s0.count) (e : (y.w.m 0).rip = Wa.A + 0x5ff) (h : Halt L G C2 2 Ex18.m0 Wa y.w) :
    ∃ o C' s0 Mb N, (o = oth ∧ C' = C3) ∧ @Cld _ o L 6 s1 y Ex18.m0 Wa C' s0 Mb N := by
  rw [c] at f
  obtain ⟨P, b⟩ := I.rest f A e
  exact ⟨oth, C3, bp, Mb, Nn y, ⟨rfl, rfl⟩, cld I.toIs P b A (k.trans c) h⟩

/-- **The collector is called while the second thread runs, and comes back**: what can be reached has been copied, the first thread runs, one collection more is counted, and its machine is what the collector leaves, but for what is the second's to write.  It has a step to take until then, whatever the second has done. -/
theorem Sec.back (I : Sec G tp x) : ∃ s, Sit L 6 s x.w (x.as .prog) ∧ (s.th 1).pc = .run ∧ Wk κ L G (fun y => ∃ s' L1 S p M1 N m5 f, Sit L 6 s' y.w (y.as .prog) ∧ (s'.th 0).pc = .run ∧ s'.count = 1 ∧
    Ended C3 L1 S p M1 ∧ Gcp.Ret (hiR C3 f) p M1 N m5 ∧ m5.reg 15 = Ex18.m0.reg 15 ∧ y.w.m 0 = @X.lay (L.back G oth) m5 y.w.mem) x := by
  obtain ⟨s, A, p, c, p1⟩ := I.start
  refine ⟨s, A, p1, (call_ret (Pr := fun o C => o = oth ∧ C = C3) ok I.hκ (one I.toIs) (up entT) (entA I.toIs) A p I.cn I.m0 fun y s1 Wa f B k e h => I.clds c f B k e h).mono fun y r => ?_⟩
  cases r with
  | ret h B q k e r m15 e6 _ => obtain ⟨-, -, -, -, -, -, -, -, -, ⟨rfl, rfl⟩, -⟩ := h; exact ⟨_, _, _, _, _, _, _, _, B, q, by rw [k, c], e, r, m15, e6⟩
  | full h _ e le => obtain ⟨-, -, -, -, -, -, -, -, -, ⟨rfl, rfl⟩, -⟩ := h; exact absurd ⟨_, _, e.inv.cps, le⟩ fits_

end

/-! ## A second thread that goes in and out of safe regions -/

/-- It goes in and out as it likes. -/
def G (hκ : ∀ j M, (κ j).put M = M) : Om κ L := Io.om (fr := fr1) (sp := sp1) ok hκ (j := 1) (by decide) (by decide) (by decide)
/-- The second is where it may go into a safe region. -/
def sfi : Sf := { Ex17.sf with lv := false, code := cx kb, base := a0, P := E0 + 8553, R0 := fun i => if i = 4 then 0x7B4655F20F00 else if i = 5 then 0x7B4655F21008 else if i = 12 then fr1 else UInt64.ofNat i }
def x0 : Cf where
  w := ⟨(Gcp.called m0).mem, fun i => if i = 0 then Gcp.called m0 else { Gcp.called m0 with rip := E0 + 8553, reg := sfi.R0, fs := 0x7B4620000000, gs := 0x7B4620000000, xmm := fun _ => ⟨0, 0⟩ }, fun _ => []⟩
  R _ := .prog
theorem start : ∃ s, Sit L 6 s x0.w (x0.as .prog) ∧ (s.th 0).pc = .run ∧ s.count = 0 ∧ (s.th 1).pc = .run := by
  obtain ⟨s, e, p0, p1, fl, c⟩ : ∃ s, Ex17.run (Stw.init 2) [] = some s ∧ (s.th 0).pc = .run ∧ (s.th 1).pc = .run ∧ s.flag = none ∧ s.count = 0 := ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨s, ⟨Ex17.run_reach (.init 2 (by decide) (by decide)) e, ⟨fun _ => by decide +kernel, fun _ => fl⟩, fun _ => by rw [c]; decide +kernel, by rw [c]; decide, fun i hi => ?_, fun h => ?_⟩, p0, c, p1⟩
  · rcases (by have : i < 2 := hi; omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨.inl p0, by rw [p0]; decide +kernel⟩
    · exact ⟨.inl p1, by rw [p1]; decide +kernel⟩
  · have h : (s.th 0).pc = .asleep := h
    rw [p0] at h; cases h
theorem sfi_ok : sfi.Ok :=
  have ⟨a, b⟩ := Ex16.apart (n := sfi.n) (f := sfi.w) (by decide +kernel)
  ⟨up (safe_at (lv := false) (rest := code.drop (8553 + (safeT false).length)) (by decide) (by decide +kernel) (by decide) fun u _ h => by have h : E0 + 8553 + u = E0 := h; omega), a, b, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem sfi_of : sfi.Of L 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
/-- **It may go in at once.** -/
theorem goes_in (hκ : ∀ j M, (κ j).put M = M) : (G hκ).St x0 ⟨x0.w, upt x0.R 1 (.sf sfi)⟩ :=
  .enter rfl (by decide +kernel) sfi_ok sfi_of rfl ⟨rfl, rfl, fun _ _ => rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, .inl (by decide +kernel), by decide +kernel⟩ rfl rfl
theorem inv0 : Io.Inv L 1 (6 + 0) sp1 fr1 x0 := ⟨.inr (by decide +kernel), fun h => absurd h (by decide +kernel), .inl rfl⟩

theorem sec (hκ : ∀ j M, (κ j).put M = M) : Sec (G hκ) sp1 x0 where
  w _ h := h
  u := rfl
  t := by decide
  hκ := hκ
  start := start
  cn := by decide +kernel
  m0 := rfl
  rest f A e :=
    have ⟨P, b, _⟩ := (Io.inv_fro ok hκ _ _ _ f inv0).rest ok (by decide) (by decide) A e
    ⟨⟨P, fun z h1 h2 => by have : (sp1).toNat = 0x7B4655F21000 := rfl; omega⟩, b⟩
/-- **So the collector comes back**, or the second goes on for ever. -/
theorem back (hκ : ∀ j M, (κ j).put M = M) : ∃ s, Sit L 6 s x0.w (x0.as .prog) ∧ (s.th 1).pc = .run ∧ Wk κ L (G hκ) (fun y => ∃ s' L1 S p M1 N m5 f, Sit L 6 s' y.w (y.as .prog) ∧ (s'.th 0).pc = .run ∧ s'.count = 1 ∧
    Ended C3 L1 S p M1 ∧ Gcp.Ret (hiR C3 f) p M1 N m5 ∧ m5.reg 15 = m0.reg 15 ∧ y.w.m 0 = @X.lay (L.back (G hκ) oth) m5 y.w.mem) x0 := (sec hκ).back
end Ex18
end Mvmproof.Thr
