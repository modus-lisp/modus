import Mvmproof.Proofs.WayIo
import Mvmproof.Proofs.AmidEx
import Mvmproof.Proofs.AgainEx
import Mvmproof.Proofs.CollVary

/-!
# A call of the collector among threads that run, tried

`Ex18.back`: two threads, in the memory of `CollSweptEx.lean` and by the bytes there; in the code is also the check that calls the collector, for 576 MB, and the heap-exhausted routine (`AgainEx.lean`).
**The second runs when the first calls the collector, goes on, and has to be waited for.**  It is as `WayIo.lean` says: while it runs it stores what it likes, in every slot of its stack and in the CAR and the CDR of a cons in its region; it goes into a safe region with the trap's bytes, from where it is at the call (`goes_in`) or at any later time, writes below its SP there, comes out, and so on:
while the first takes the flag, waits, copies, and gives the flag back.  What it has published before the call is of no use: the SP, the frontier and the count in memory are old ones.
So nobody can say at the call what the collector will find in the second's frames and in its cons.  It is what is there when the second has stopped (`C4`), whatever that is, a pointer or not: by `Rcx.Vary` the proof for one such memory is one for all.
All that `call_ret` asks is so: the collector comes back, or the second goes on for ever.

`Sec` is what is asked of a second thread here; `WayPkEx.lean` has another one.
-/
namespace Mvmproof.Thr
open Mvmproof Mvmproof.Gcp

namespace Ex18
attribute [local instance] Ex.gca Ex.hosted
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
/-- Where it keeps things: its frames, all that is above where its frames end, and a cons in its region. -/
def vl : List (Nat × Nat) := [(0x7B4655F21000, 0xF000), (0x2070200020, 16)]
/-- The cons. -/
def con (z : Nat) : Prop := 0x2070200020 ≤ z ∧ z < 0x2070200030
/-- All that is asked of what the second does, to begin with: it writes some words of its own, its stack, and its cons. -/
structure Is (G : Om κ L) : Prop where
  w : ∀ z, G.W z → con z
  u : ∀ z, G.U z → Io.U L 1 0x7B4655F21000 z ∨ In vl z
/-- What it writes in all. -/
def ul : List (Nat × Nat) := [(0x7B4655C001E8, 16), (0x7B4630005010, 8), (0x7B4655C1A030, 8), (0x7B4655C000C0, 16), (0x7B4655C000E0, 16), (0x7B4655F20000, 0x10000), (0x2070200020, 16)]
theorem uin {z : Nat} (h : Io.U L 1 0x7B4655F21000 z ∨ In vl z) : In ul z := by
  rcases h with (⟨k, ha, h⟩ | h) | ⟨p, hp, h1, h2⟩
  · obtain ⟨p, hp, a, b⟩ := (by decide +kernel : ∀ a ∈ Io.ws 1, ∃ p ∈ ul, p.1 ≤ (L.ad a).toNat ∧ (L.ad a).toNat + 8 ≤ p.1 + p.2) k ha
    have h : Bw (L.ad k) z := by
      simp only [Io.ws, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
    unfold Bw at h; exact ⟨p, hp, by omega, by omega⟩
  · have h : 0x7B4655F20000 ≤ z ∧ z < 0x7B4655F21000 := h
    exact ⟨(0x7B4655F20000, 0x10000), by decide, h.1, by show z < 0x7B4655F20000 + 0x10000; omega⟩
  · obtain ⟨q, hq, a, b⟩ := (by decide : ∀ p ∈ vl, ∃ q ∈ ul, q.1 ≤ p.1 ∧ p.1 + p.2 ≤ q.1 + q.2) p hp
    exact ⟨q, hq, by omega, by omega⟩
theorem ulc {z : Nat} (h : Io.U L 1 0x7B4655F21000 z ∨ In vl z) : (∃ k : Lc, k.ok 2 ∧ k ≠ .sk 0 ∧ L.has k z) ∨ con z := by
  rcases h with (⟨a, ha, h⟩ | h) | ⟨p, hp, h1, h2⟩
  · simp only [Io.ws, List.mem_cons, List.not_mem_nil, or_false] at ha
    refine .inl ?_
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨_, ?_, ?_, h⟩ <;> simp [Lc.ok]
  · have h : 0x7B4655F20000 ≤ z ∧ z < 0x7B4655F21000 := h
    exact .inl ⟨.sk 1, (by decide : 1 < 2), nofun, h.1, by show z < 0x7B4655F30000; omega⟩
  · simp only [vl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .inl ⟨.sk 1, (by decide : 1 < 2), nofun, by show 0x7B4655F20000 ≤ z; omega, by show z < 0x7B4655F30000; omega⟩
    · exact .inr ⟨h1, h2⟩
/-- The cons is none of the handshake's words, and on no stack. -/
theorem con_w {z : Nat} (h : con z) : ∀ k : Lc, k.ok L.n → ¬ L.has k z := fun k hk q => by
  have t : ((Wl.locs 2).all fun k => decide (0x2070200030 ≤ (Wl.iv L k).1) || decide ((Wl.iv L k).2 ≤ 0x2070200020)) = true := by decide +kernel
  have t := List.all_eq_true.mp t k (Wl.mem_locs hk)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at t
  have := Wl.has_iv q; unfold con at h; omega
/-- The old words are its own. -/
theorem old_out {M : Nat → UInt8} {z : Nat} (h : ¬ Io.U L 1 0x7B4655F21000 z) : old M z = M z := by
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
theorem one (I : Is G) : One L G C2 2 where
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
  w z h := con_w (I.w z h)
  tk := tk_ok
  wt := wt_ok
  n := rfl

theorem eaE2 : ∀ i, i < 41 → (C2.ea i).toNat = al.getD i 0 := by decide +kernel
/-- Bytes from `a` to `e` that are none of the handshake's words, nor on another's stack. -/
theorem fre (I : Is G) {a e y : Nat} (t0 : e ≤ 0x2070200020 ∨ 0x2070200030 ≤ a) (t : ((Wl.locs 2).all fun k => k == .sk 0 || decide (e ≤ (Wl.iv L k).1) || decide ((Wl.iv L k).2 ≤ a)) = true) (h1 : a ≤ y) (h2 : y < e) : @Oth.Free (L.run G) y := by
  have q : ∀ k : Lc, k.ok 2 → k ≠ .sk 0 → ¬ L.has k y := fun k hk n h => by
    have q := List.all_eq_true.mp t k (Wl.mem_locs hk)
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at q
    have := Wl.has_iv h
    rcases q with (q | q) | q
    · exact n q
    · omega
    · omega
  exact ⟨fun u => (ulc (I.u y u)).elim (fun ⟨k, a, b, c⟩ => q k a b c) fun u => by unfold con at u; omega, fun ⟨k, hk, n, h⟩ => q k hk n h⟩
theorem entA (I : Is G) : @EntA (L.run G) C2 m0 := by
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
      obtain ⟨p, hp, u⟩ := uin (I.u _ u)
      have := (by decide : ∀ p ∈ ul, 0x10000080 ≤ p.1) p hp; omega
    rO := fun i hi y h u => by
      have q := (by decide +kernel : ∀ i ∈ rdA, i < 41 ∧ ∀ p ∈ ul, al.getD i 0 + 8 ≤ p.1 ∨ p.1 + p.2 ≤ al.getD i 0) i hi
      have := w i q.1 y h
      have u : G.U y := u
      obtain ⟨p, hp, u⟩ := uin (I.u _ u)
      have := q.2 p hp; omega
    wO := fun i hi y h => by
      rcases hi with rfl | rfl | rfl
      · have := w 15 (by decide) y h; exact fre I (a := 0x7FFC736FC028) (e := 0x7FFC736FC030) (by decide) (by decide +kernel) this.1 this.2
      · have := w 17 (by decide) y h; exact fre I (a := 0x10005628) (e := 0x10005630) (by decide) (by decide +kernel) this.1 this.2
      · have := w 18 (by decide) y h; exact fre I (a := 0x10000EE0) (e := 0x10000EE8) (by decide) (by decide +kernel) this.1 this.2
    fit := by decide
    stk := fun y h => fre I (a := 0x7FFC736FBF88) (e := 0x7FFC736FC0A8) (by decide) (by decide +kernel)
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
theorem kept (I : Is G) (h : Halt L G C2 2 m0 Wa y.w) {a e z : Nat} (t : (∀ p ∈ o1, e ≤ p.1 ∨ p.1 + p.2 ≤ a) ∧ (∀ i, i < 19 → e ≤ al.getD i 0 ∨ al.getD i 0 + 8 ≤ a) ∧ (∀ p ∈ ul, e ≤ p.1 ∨ p.1 + p.2 ≤ a)) (h1 : a ≤ z) (h2 : z < e) : y.w.mem z = m0.mem z :=
  h.as0 z (fun u => by obtain ⟨p, hp, u⟩ := uin (I.u _ u); have := t.2.2 p hp; omega) (fun q => by obtain ⟨p, hp, q⟩ := own q; have := t.1 p hp; omega)
    fun i hi q => by have := t.2.1 i hi; unfold Bw at q; rw [eaE2 i (by omega)] at q; omega
attribute [local instance] oth
/-- As if the collector had come there with nobody else about; what is where it pushes is not said. -/
def Nn (y : Cf) (z : Nat) : UInt8 := if z + 8 * 15 < sp.toNat ∨ sp.toNat ≤ z then N S20 z else y.w.mem z
theorem Nn_of {z : Nat} (h : Off sp 15 z) : Nn y z = N S20 z := ite_eq_left h
theorem em : Em C' mc.mem (C'.vat mc S20) (Nn y) := by
  have q := fill (l := S20) (by decide)
  exact ⟨fun a h1 h2 => (Nn_of h1).trans (q.fr a h1 h2), fun i hi => (rd_bytes (ent0.loc.tp i (by omega)).1 fun z hz => Nn_of (ent0.loc.off (i := i) (by omega) hz)).trans (q.v i hi)⟩
/-- What is there is as the example has it, but for what the second has stored (`vl`): of its words it has published these. -/
theorem now (I : Is G) (P : Io.Pb L 1 6 sp1 fr1 y.w.mem) (A : Sit L 6 s y.w (y.as (.wt Wa))) (h : Halt L G C2 2 m0 Wa y.w) : ∀ z, ¬ In dw z → ¬ (G.U z ∧ In vl z) → y.w.mem z = Nn y z := by
  intro z hz hv
  by_cases o : Off sp 15 z
  rotate_left
  · exact (ite_eq_right o).symm
  rw [Nn_of o]
  have q := fill (l := S20) (by decide)
  by_cases u : Io.U L 1 0x7B4655F21000 z
  · -- what the second writes: it has published it, or it is its to write
    have t : ∀ a ∈ [Lc.st 1, .sh 1, .sh 2, .sh 5, .sh 6], ¬ Bw (L.ad a) z := fun a ha h => hz (by
      obtain ⟨p, hp, a, b⟩ := (by decide +kernel : ∀ a ∈ [Lc.st 1, .sh 1, .sh 2, .sh 5, .sh 6], ∃ p ∈ dw, p.1 ≤ (L.ad a).toNat ∧ (L.ad a).toNat + 8 ≤ p.1 + p.2) a ha
      unfold Bw at h; exact ⟨p, hp, by omega, by omega⟩)
    rcases u with ⟨a, ha, h⟩ | h
    · simp only [Io.ws, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (t _ (by simp) h).elim
      · exact by_word (P.2.2.trans (by decide +kernel : (6 : UInt64) = read64 (N S20) (L.ad (.mi 1 0)))) (by decide +kernel) h
      · exact by_word (P.1.trans (by decide +kernel : sp1 = read64 (N S20) (L.ad (.mi 1 1)))) (by decide +kernel) h
      · exact by_word (P.2.1.trans (by decide +kernel : fr1 = read64 (N S20) (L.ad (.fr 1)))) (by decide +kernel) h
      · exact (t _ (by simp) h).elim
      · exact (t _ (by simp) h).elim
      · exact (t _ (by simp) h).elim
      · exact (t _ (by simp) h).elim
    · exact (hz ⟨(0x7B4655F20000, 0x1000), by decide, h⟩).elim
  have nu : ¬ G.U z := fun g => (I.u z g).elim u fun v => hv ⟨g, v⟩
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
  refine (h.as0 z nu (fun q => ?_) fun i hi b => c ⟨i, by omega, by rw [← ea_eq (C := C2) (C' := C') rfl rfl i (by omega)]; exact b⟩).trans (mz.trans f.symm)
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

/-- The second thread's words, for the collection: what it may write then, and what it may read. -/
theorem wr_ (P : read64 y.w.mem (L.ad (.mi 1 1)) = sp1) {z : Nat} (hz : L.wrD (y.pubd L) z) : In dw z := by
  have s1 : (y.pubd L).sp 1 = 0x7B4655F21000 := by show min (read64 _ _).toNat _ = _; rw [P]; decide +kernel
  exact Ex17.wr (hz.imp_right fun ⟨j, hj, n, q⟩ => ⟨j, hj, n, by
    obtain rfl : j = 1 := by have : j < 2 := hj; omega
    rw [s1] at q; exact q.imp_left fun q => ⟨rfl, q.2⟩⟩)
theorem nd_ (P : read64 y.w.mem (L.ad (.mi 1 1)) = sp1) (b1 : (y.pubd L).b 1 = true) {z : Nat} (hz : L.ndR (y.pubd L) z) : In rw.dropLast z ∨ (y.pubd L).pk 1 = true ∧ 0x7B4655F21020 ≤ z ∧ z < 0x7B4655F21028 := by
  have s1 : (y.pubd L).sp 1 = 0x7B4655F21000 := by show min (read64 _ _).toNat _ = _; rw [P]; decide +kernel
  have k : ∀ {z}, L.ndR Ex17.P z → In rw.dropLast z := fun {z} hz => by
    obtain ⟨p, hp, q⟩ := Ex17.nd hz
    rcases (by decide : ∀ p ∈ rw, p ∈ rw.dropLast ∨ p = (0x7B4655F21020, 8)) p hp with h | rfl
    · exact ⟨p, h, q⟩
    · have c : ∀ a ∈ [Lc.sh 0, .fix 0, .fix 1, .fix 2, .fix 3, .st 0, .fi 1 0, .fi 1 1, .mi 1 0, .mi 1 1], ¬ Bw (L.ad a) z := fun a ha h => by
        have := (by decide +kernel : ∀ a ∈ [Lc.sh 0, .fix 0, .fix 1, .fix 2, .fix 3, .st 0, .fi 1 0, .fi 1 1, .mi 1 0, .mi 1 1], (L.ad a).toNat + 8 ≤ 0x7B4655F21020 ∨ 0x7B4655F21028 ≤ (L.ad a).toNat) a ha
        unfold Bw at h; dsimp only at q; omega
      exfalso
      rcases hz with h | ⟨k, hk, h⟩ | h | ⟨j, hj, n, h⟩
      · exact c _ (by decide) h
      · exact c (.fix k) ((by decide : ∀ k, k < 4 → Lc.fix k ∈ [Lc.sh 0, .fix 0, .fix 1, .fix 2, .fix 3, .st 0, .fi 1 0, .fi 1 1, .mi 1 0, .mi 1 1]) k hk) h
      · exact c _ (by decide) h
      · obtain rfl : j = 1 := by have : j < 2 := hj; omega
        rcases h with ⟨h, -⟩ | ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨h, -⟩
        · cases h
        · exact c (.fi 1 k) ((by decide : ∀ k, k < 2 → Lc.fi 1 k ∈ [Lc.sh 0, .fix 0, .fix 1, .fix 2, .fix 3, .st 0, .fi 1 0, .fi 1 1, .mi 1 0, .mi 1 1]) k hk) h
        · exact c (.mi 1 k) ((by decide : ∀ k, k < 2 → Lc.mi 1 k ∈ [Lc.sh 0, .fix 0, .fix 1, .fix 2, .fix 3, .st 0, .fi 1 0, .fi 1 1, .mi 1 0, .mi 1 1]) k hk) h
        · cases h
  rcases hz with q | q | q | ⟨j, hj, n, q⟩
  · exact .inl (k (.inl q))
  · exact .inl (k (.inr (.inl q)))
  · exact .inl (k (.inr (.inr (.inl q))))
  obtain rfl : j = 1 := by have : j < 2 := hj; omega
  rw [s1, b1] at q
  rcases q with q | q | q | ⟨p, q⟩
  · cases q.1
  · exact .inl (k (.inr (.inr (.inr ⟨1, hj, n, .inr (.inl q)⟩))))
  · exact .inl (k (.inr (.inr (.inr ⟨1, hj, n, .inr (.inr (.inl q))⟩))))
  · exact .inr ⟨p, by omega, by omega⟩

/-- **All that the collection asks**, when the second has stored nothing but what the example has. -/
theorem cld (I : Is G) (P : Io.Pb L 1 6 sp1 fr1 y.w.mem) (S : ∀ z, G.U z → In vl z → y.w.mem z = N S20 z) (b1 : (y.pubd L).b 1 = true) (A : Sit L 6 s y.w (y.as (.wt Wa))) (c : s.count = 0) (h : Halt L G C2 2 m0 Wa y.w) : Cld L 6 s y m0 Wa C3 bp Mb (Nn y) :=
  {
    oth := {
      d := fun z hz => wr_ P.1 hz
      r := fun z hz => (nd_ P.1 b1 hz).elim (fun ⟨p, hp, q⟩ => ⟨p, List.dropLast_subset _ hp, q⟩) fun ⟨_, q⟩ => ⟨(0x7B4655F21020, 8), by decide, q⟩
      z := by rintro a rfl; exact ⟨1, by decide, by decide, b1, by decide +kernel⟩ }
    jn := by
      have e := h.wa
      refine ⟨rfl, rfl, by rw [e]; rfl, ?_, h.r5, ?_⟩
      · rw [h.r5]; decide +kernel
      · rw [e]; show C'.r 0x10000FC8 = cpuN 0 + 2; decide +kernel
    sg := h.sg
    ent := ent0.wc
    em := { em with }
    now := fun z hz => by
      by_cases v : G.U z ∧ In vl z
      · refine (S z v.1 v.2).trans (Nn_of ?_).symm
        obtain ⟨p, hp, q⟩ := v.2
        have := (by decide : ∀ p ∈ vl, p.1 + p.2 + 120 ≤ 0x7FFC736FC000) p hp
        have : sp.toNat = 0x7FFC736FC000 := rfl
        unfold Off; omega
      · exact now I P A h z hz v
    all := Gcp.Ex3.Am.all.wc
    fin := fin0.wc
    code := ⟨cod.lo, up cod.a, fun _ => up (cod.b rfl), fun _ => up (cod.d rfl), up cod.e, up cod.f, up cod.l⟩
    codeS := ⟨up codS.a, up codS.b, up codS.c, fun _ => up (codS.x rfl), fun _ => up (codS.d rfl), up codS.e⟩
    enT := up entT
    A := rfl
    scanT := up (@Cpx.tab _ .none _ _ _ _ _ _ _ _ cpx)
    stk := stk
    cnt := by rw [c]; decide +kernel
    lt := by rw [c]; decide
    rl := fun R0 => ⟨up (codS.d rfl), (Ex17.rl_ok R0).2, (Ex17.rl_ok R0).3⟩
    rlO := fun R0 => ⟨rfl, rfl, (Ex17.rl_of R0).da, rfl⟩ }

/-! ### And when it has stored what it likes -/

/-- The heap is the example's, but for what the second has stored: that is as in `M`. -/
noncomputable abbrev C4 (M : Nat → UInt8) : Rcx := C3.va' (ptc (In vl) M C3.M0)
/-- A thread in a safe region reads no word of its frames that the collector may change. -/
@[reducible] def oth0 : Oth := { oth with R := In rw.dropLast }
theorem le0 : Oth.Le oth0 oth := ⟨fun _ h => h, fun _ ⟨p, hp, q⟩ => ⟨p, List.dropLast_subset _ hp, q⟩, fun _ h => h⟩
theorem nea : C3.Nea (In vl) := fun i hi z hz ⟨p, hp, q⟩ => by
  have := (by decide +kernel : ∀ i, i < 41 → ∀ p ∈ vl, al.getD i 0 + 8 ≤ p.1 ∨ p.1 + p.2 ≤ al.getD i 0) i hi p hp
  have hz : Gcp.Bw (C2.ea i) z := by
    have e : C2.ea i = C3.ea i := by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl | i + 20 => exact UInt64.toNat_inj.mp ((eaE2 _ hi).trans (eaE _ hi).symm)
    rw [e]; exact hz
  unfold Gcp.Bw at hz; rw [eaE2 i hi] at hz; omega
theorem all0 : @Rcx.All _ oth0 C3 bp := Rcx.All.less le0 Gcp.Ex3.Am.all.wc
/-- **What the second stores is in no place that the collection asks anything about.** -/
theorem vary (M : Nat → UInt8) : @Rcx.Vary oth0 C3 (In vl) (ptc (In vl) M C3.M0) :=
  letI := oth0
  { a := fun y h => ptc_out h
    k := fun y ⟨p, hp, q⟩ ⟨k, hk, r⟩ => by have := (by decide +kernel : ∀ p ∈ vl, ∀ k ∈ kl', p.1 + p.2 ≤ k.1 ∨ k.1 + k.2 ≤ p.1) p hp k hk; omega
    h := fun y ⟨p, hp, q⟩ => by
      have := (by decide : ∀ p ∈ vl, 0x2073100000 ≤ p.1 ∨ (0x2070100000 ≤ p.1 ∧ p.1 + p.2 ≤ 0x2071000000)) p hp
      exact out (by omega)
    z := by
      rintro a rfl i hi ⟨p, hp, q⟩
      have e : ((0x7B4655C001E8 : UInt64) + i.toUInt64).toNat = 0x7B4655C001E8 + i := an (a := 0x7B4655C001E8) (i := i) (by omega)
      rw [e] at q
      have := (by decide : ∀ p ∈ vl, 0x7B4655C001F0 ≤ p.1 ∨ p.1 + p.2 ≤ 0x7B4655C001E8) p hp; omega
    hd := fun c h1 h2 al _ k => by
      have h2 : c < 0x2071000000 := h2
      refine ⟨by omega, fun y a b ⟨p, hp, q⟩ => ?_⟩
      simp only [vl, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only at q
      · omega
      · obtain rfl : c = 0x2070200020 := by omega
        exact absurd (kcC.symm.trans k) (by decide)
    rp := fun c h x k _ => ⟨trivial, fun i hi ⟨p, hp, q⟩ => by
      have := (by decide +kernel : ∀ c ∈ dl, ∀ p ∈ rw.dropLast, c + 8 ≤ p.1 ∨ p.1 + p.2 ≤ c) c (dL h) p hp; omega⟩
    d88 := ptc_rd (by decide) (fun y hy ⟨p, hp, q⟩ => by
      have := (by decide : ∀ p ∈ vl, 0x10000D90 ≤ p.1 ∨ p.1 + p.2 ≤ 0x10000D88) p hp
      have hy : 0x10000D88 ≤ y ∧ y < 0x10000D88 + 8 := hy; omega) _ }
theorem C4r {M : Nat → UInt8} {a : UInt64} (h : ∀ p ∈ vl, a.toNat + 8 ≤ p.1 ∨ p.1 + p.2 ≤ a.toNat) (l : a.toNat + 8 ≤ 2 ^ 64) : (C4 M).r a = C3.r a :=
  ptc_rd l (fun y hy ⟨p, hp, q⟩ => by have := h p hp; unfold Gcp.Bw at hy; omega) _

/-- **All that the collection asks**, whatever the second has stored. -/
theorem cldV (I : Is G) (P : Io.Pb L 1 6 sp1 fr1 y.w.mem) (b1 : (y.pubd L).b 1 = true) (pk : (y.pubd L).pk 1 = false) (A : Sit L 6 s y.w (y.as (.wt Wa))) (c : s.count = 0) (h : Halt L G C2 2 m0 Wa y.w) :
    @Cld _ oth0 L 6 s y m0 Wa (C4 y.w.mem) bp (ptc (In vl) y.w.mem Mb) (ptc (In vl) y.w.mem (Nn y)) := by
  have al := all0
  have fi : @Rcx.Fin0 _ oth0 C3 := Rcx.Fin0.less le0 fin0.wc
  have sk : @Geo.Stk oth0 C3.G C3.M0 C3.sp 15 := Geo.Stk.less le0 stk
  have en : @EntR oth0 C3 { m0 with mem := Mb } := EntR.less le0 ent0.wc
  have lo : C3.Loc := ent0.wc.loc
  have v := vary y.w.mem
  have rl : ∀ R0, rlOf (C4 y.w.mem) R0 = rlOf C3 R0 := fun R0 => by
    unfold rlOf; rw [C4r (M := y.w.mem) (a := 0x10000DA8) (by decide) (by decide), C4r (M := y.w.mem) (a := 0x10000FC8) (by decide) (by decide), C4r (M := y.w.mem) (a := 0x10000060) (by decide) (by decide)]
  letI := oth0
  exact {
    oth := {
      d := fun z hz => wr_ P.1 hz
      r := fun z hz => (nd_ P.1 b1 hz).resolve_right fun q => by rw [pk] at q; cases q.1
      z := by rintro a rfl; exact ⟨1, by decide, by decide, b1, by decide +kernel⟩ }
    jn := by
      have e := h.wa
      refine ⟨rfl, rfl, by rw [e]; rfl, ?_, h.r5, ?_⟩
      · rw [h.r5]; exact (by decide +kernel : C2.bp - 64 = C3.sp)
      · rw [C4r (by decide) (by decide), e]; show C'.r 0x10000FC8 = cpuN 0 + 2; decide +kernel
    sg := h.sg
    ent := nea.ent en
    em := nea.em lo { em with } fun i hi => nea.vat lo S20 i hi
    now := fun z hz => by
      by_cases w : In vl z
      · exact (ptc_in w).symm
      · exact (now I P A h z hz fun q => w q.2).trans (ptc_out w).symm
    all := v.all al
    fin := v.fin al fi
    code := ⟨cod.lo, up cod.a, fun _ => up (cod.b rfl), fun _ => up (cod.d rfl), up cod.e, up cod.f, up cod.l⟩
    codeS := ⟨up codS.a, up codS.b, up codS.c, fun _ => up (codS.x rfl), fun _ => up (codS.d rfl), up codS.e⟩
    enT := up entT
    A := show gcA + 2017 = C3.A - 8250 from rfl
    scanT := up (@Cpx.tab _ .none _ _ _ _ _ _ _ _ cpx)
    stk := v.stk al.ok al.at_ sk
    cnt := by rw [C4r (by decide) (by decide), c]; decide +kernel
    lt := by rw [c]; decide
    rl := fun R0 => by rw [rl]; exact ⟨up (codS.d rfl), (Ex17.rl_ok R0).2, (Ex17.rl_ok R0).3⟩
    rlO := fun R0 => by rw [rl]; exact ⟨rfl, rfl, (Ex17.rl_of R0).da, rfl⟩ }
end

/-- The same spaces, and no more that can be copied. -/
structure Lk (C : Rcx) : Prop where
  G : C.G = C3.G
  cps : ∀ L p, Cps C.G C.M0 L p → Cps C3.G C3.M0 L p
theorem Lk.lim {C : Rcx} (h : Lk C) : C.lim = C3.lim := by unfold Rcx.lim; rw [h.G]
theorem Lk.fits {C : Rcx} (h : Lk C) : ¬ C.Over := fun ⟨L, p, a, b⟩ => fits_ ⟨L, p, h.cps L p a, h.lim ▸ b⟩
theorem lk3 : Lk C3 := ⟨rfl, fun _ _ h => h⟩
theorem lk4 (M : Nat → UInt8) : Lk (C4 M) := ⟨rfl, fun _ _ h => @Rcx.Vary.cps _ _ oth0 _ _ _ (vary M) (@Rcx.All.ok _ oth0 _ _ all0) _ _ h⟩

/-- **What the second is like, from `x` on**, where the first has just called the collector: when it has been waited for, however long that was, the heap is one that the collection takes, `Pr` says which. -/
structure Sec (Pr : Oth → Rcx → Prop) (G : Om κ L) (x : Cf) : Prop extends Is G where
  hκ : ∀ j M, (κ j).put M = M
  start : ∃ s, Sit L 6 s x.w (x.as .prog) ∧ (s.th 0).pc = .run ∧ s.count = 0 ∧ (s.th 1).pc = .run
  cn : read64 x.w.mem (L.ad (.fix 3)) = 2
  m0 : x.w.m 0 = Gcp.called m0
  lk : ∀ {o C}, Pr o C → Lk C
  cl : ∀ {y s Wa}, Fro (Stq κ L G 6 0) x y → Sit L 6 s y.w (y.as (.wt Wa)) → s.count = 0 → (y.w.m 0).rip = Wa.A + 0x5ff → Halt L G C2 2 Ex18.m0 Wa y.w → ∃ o C' s0 Mb N, Pr o C' ∧ @Cld _ o L 6 s y Ex18.m0 Wa C' s0 Mb N
variable {x : Cf} {Pr : Oth → Rcx → Prop}
theorem Sec.clds (I : Sec Pr G x) {y : Cf} {Wa : Wt} {s0 s1 : Stw.S} (c : s0.count = 0) (f : Fro (Stq κ L G 6 s0.count) x y) (A : Sit L 6 s1 y.w (y.as (.wt Wa))) (k : s1.count = s0.count) (e : (y.w.m 0).rip = Wa.A + 0x5ff) (h : Halt L G C2 2 Ex18.m0 Wa y.w) :
    ∃ o C' s0 Mb N, Pr o C' ∧ @Cld _ o L 6 s1 y Ex18.m0 Wa C' s0 Mb N := I.cl (c ▸ f) A (k.trans c) e h

/-- **The collector is called while the second thread runs, and comes back**: what can be reached has been copied, the first thread runs, one collection more is counted, and its machine is what the collector leaves, but for what is the second's to write.  It has a step to take until then, whatever the second has done. -/
theorem Sec.back (I : Sec Pr G x) : ∃ s, Sit L 6 s x.w (x.as .prog) ∧ (s.th 1).pc = .run ∧ Wk κ L G (fun y => ∃ o C s' L1 S p M1 N m5 f, Pr o C ∧ Sit L 6 s' y.w (y.as .prog) ∧ (s'.th 0).pc = .run ∧ s'.count = 1 ∧
    Ended C L1 S p M1 ∧ Gcp.Ret (hiR C f) p M1 N m5 ∧ m5.reg 15 = Ex18.m0.reg 15 ∧ y.w.m 0 = @X.lay (L.back G o) m5 y.w.mem) x := by
  obtain ⟨s, A, p, c, p1⟩ := I.start
  refine ⟨s, A, p1, (call_ret (Pr := Pr) ok I.hκ (one I.toIs) (up entT) (entA I.toIs) A p I.cn I.m0 fun y s1 Wa f B k e h => I.clds c f B k e h).mono fun y r => ?_⟩
  cases r with
  | ret h B q k e r m15 e6 _ => obtain ⟨-, -, -, -, -, -, -, -, -, pr, -⟩ := h; exact ⟨_, _, _, _, _, _, _, _, _, _, pr, B, q, by rw [k, c], e, r, m15, e6⟩
  | full h _ e le => obtain ⟨-, -, -, -, -, -, -, -, -, pr, -⟩ := h; exact absurd ⟨_, _, e.inv.cps, le⟩ (I.lk pr).fits

end

/-! ## A second thread that goes in and out of safe regions -/

/-- Its frames end at the same place each time that it goes in, and the frontier is the same; what is in its frames and in the cons is not said. -/
def Q (sp fr : UInt64) (_ : Nat → UInt8) : Prop := sp = sp1 ∧ fr = fr1
theorem own_ : Io.Own L 1 con Q := ⟨fun _ h => con_w h, fun h _ => h⟩
/-- It goes in and out, and stores, as it likes. -/
def G (hκ : ∀ j M, (κ j).put M = M) : Om κ L := Io.om ok hκ (j := 1) (by decide) (by decide) own_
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
  .enter rfl (by decide +kernel) sfi_ok sfi_of rfl ⟨rfl, rfl, fun _ _ => rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, .inl (by decide +kernel), by decide +kernel⟩ rfl rfl ⟨rfl, rfl⟩
/-- **Or store any word** in any slot of its stack, or in its cons, and the same after any step. -/
theorem stores (hκ : ∀ j M, (κ j).put M = M) {x : Cf} (r : x.R 1 = .prog) (e : read64 x.w.mem (L.ad (.st 1)) = 3) {a v : UInt64} (ha : ∀ z, Bw a z → con z ∨ L.has (.sk 1) z) (l : a.toNat + 8 ≤ 2 ^ 64) :
    (G hκ).St x ⟨x.w.put 1 { x.w.m 1 with mem := write64 x.w.mem a v } (x.w.lg 1), x.R⟩ :=
  .run r e fun z hz => wr_out l fun b => hz (ha z b)
theorem inv0 : Io.Inv L 1 (6 + 0) Q x0 := ⟨.inr (by decide +kernel), fun h => absurd h (by decide +kernel), .inl rfl⟩

/-- The heap that the collector finds: the second's frames and its cons are as they are at some time that the run comes to. -/
def Pr (hκ : ∀ j M, (κ j).put M = M) (o : Oth) (C : Rcx) : Prop := o = oth0 ∧ ∃ y, Fro (Stq κ L (G hκ) 6 0) x0 y ∧ C = C4 y.w.mem
theorem sec (hκ : ∀ j M, (κ j).put M = M) : Sec (Pr hκ) (G hκ) x0 where
  w _ h := h
  u z h := by
    have v : Io.U L 1 0x7B4655F30000 z ∨ con z := h
    rcases v with (h | h) | h
    · exact .inl (.inl h)
    · have h : 0x7B4655F20000 ≤ z ∧ z < 0x7B4655F30000 := h
      by_cases c : z < 0x7B4655F21000
      · exact .inl (.inr ⟨h.1, c⟩)
      · exact .inr ⟨(0x7B4655F21000, 0xF000), by decide, by show 0x7B4655F21000 ≤ z; omega, by show z < 0x7B4655F21000 + 0xF000; omega⟩
    · exact .inr ⟨(0x2070200020, 16), by decide, h⟩
  hκ := hκ
  start := start
  cn := by decide +kernel
  m0 := rfl
  lk := by rintro _ _ ⟨-, y, -, rfl⟩; exact lk4 _
  cl {y s Wa} f A c e h := by
    have is : Is (G hκ) := ⟨fun _ h => h, fun z h => by
      have v : Io.U L 1 0x7B4655F30000 z ∨ con z := h
      rcases v with (h | h) | h
      · exact .inl (.inl h)
      · have h : 0x7B4655F20000 ≤ z ∧ z < 0x7B4655F30000 := h
        by_cases c : z < 0x7B4655F21000
        · exact .inl (.inr ⟨h.1, c⟩)
        · exact .inr ⟨(0x7B4655F21000, 0xF000), by decide, by show 0x7B4655F21000 ≤ z; omega, by show z < 0x7B4655F21000 + 0xF000; omega⟩
      · exact .inr ⟨(0x2070200020, 16), by decide, h⟩⟩
    obtain ⟨⟨_, _, P, rfl, rfl⟩, b, pk⟩ := (Io.inv_fro ok hκ _ _ own_ f inv0).rest ok (by decide) (by decide) A e
    exact ⟨oth0, C4 y.w.mem, bp, _, _, ⟨rfl, y, f, rfl⟩, cldV is P b pk A c h⟩
/-- **So the collector comes back**, whatever the second stores until it has stopped, or the second goes on for ever. -/
theorem back (hκ : ∀ j M, (κ j).put M = M) : ∃ s, Sit L 6 s x0.w (x0.as .prog) ∧ (s.th 1).pc = .run ∧ Wk κ L (G hκ) (fun y => ∃ y1 s' L1 S p M1 N m5 f, Fro (Stq κ L (G hκ) 6 0) x0 y1 ∧ Sit L 6 s' y.w (y.as .prog) ∧ (s'.th 0).pc = .run ∧ s'.count = 1 ∧
    Ended (C4 y1.w.mem) L1 S p M1 ∧ Gcp.Ret (hiR (C4 y1.w.mem) f) p M1 N m5 ∧ m5.reg 15 = m0.reg 15 ∧ y.w.m 0 = @X.lay (L.back (G hκ) oth0) m5 y.w.mem) x0 := by
  obtain ⟨s, A, p, w⟩ := (sec hκ).back
  refine ⟨s, A, p, w.mono ?_⟩
  rintro y ⟨_, _, s', L1, S, p, M1, N, m5, f, ⟨rfl, y1, fr, rfl⟩, r⟩
  exact ⟨y1, s', L1, S, p, M1, N, m5, f, fr, r⟩
end Ex18
end Mvmproof.Thr
