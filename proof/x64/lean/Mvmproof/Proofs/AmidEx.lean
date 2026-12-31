import Mvmproof.Proofs.AmidColl
import Mvmproof.Proofs.AmidRest
import Mvmproof.Proofs.TogetherEx
import Mvmproof.Proofs.CollAmongEx

/-!
# A collection among the others, tried

`Ex.amid`: two threads, in the memory of `CollAllEx.lean` and by the bytes there.  The first has waited for the other and is at 0x5ff of the entry; the other is on its way out of a safe region, at the first byte.
All that `Amid.coll` asks is so: whatever the other thread does, the collection comes to where the flag is given back.
-/
namespace Mvmproof.Thr
open Mvmproof Mvmproof.Gcp

/-- More may be what others write, or need. -/
theorem AtRest.of [Gca] {o o' : Oth} {L : Wl} {j : Nat} {r : Ro} (h : @AtRest o L j r) (d : ∀ y, o.D y → o'.D y) (e : ∀ y, o.R y → o'.R y) : @AtRest o' L j r :=
  @AtRest.mk o' L j r (fun p hp y hy => ((@AtRest.nd o L j r h) p hp y hy).imp (d y) (e y)) fun p hp y hy => d y ((@AtRest.md o L j r h) p hp y hy)

theorem Fits.of {o o' : Oth} {L : Wl} (h : @Fits o L) (d : ∀ y, o.D y → o'.D y) (e : ∀ y, o.R y → o'.R y) : @Fits o' L :=
  @Fits.mk o' L (fun y hy => ((@Fits.fl o L h) y hy).imp (d y) (e y)) fun y hy => ((@Fits.st o L h) y hy).imp (d y) (e y)

namespace Ex17
attribute [local instance] Ex.gca
open Mvmproof.Gcp.Ex3 Mvmproof.Gcp.Ex3.Am

/-- What the threads do, from the start to where the first begins to scan. -/
def acts : List (Nat × Stw.Act) := [(1, .sleep), (1, .go), (1, .go), (1, .go), (0, .collect), (0, .go), (0, .go), (0, .go), (0, .go)]
def run (s : Stw.S) : List (Nat × Stw.Act) → Option Stw.S
  | [] => some s
  | (i, a) :: l => (Stw.next Stw.now 2 s i a).bind (run · l)
theorem run_reach : ∀ {l : List (Nat × Stw.Act)} {s s' : Stw.S}, Stw.Reach Stw.now 2 s → run s l = some s' → Stw.Reach Stw.now 2 s'
  | [], _, _, h, e => by cases e; exact h
  | (i, a) :: l, s, s', h, e => by
    unfold run at e
    cases q : Stw.next Stw.now 2 s i a with
    | none => rw [q] at e; cases e
    | some t => rw [q] at e; exact run_reach (h.step i a q) e

/-- Two threads.  The second's window, region and stack are those that `CollAllEx.lean` has of the stopped one. -/
def L : Wl := ⟨C'.code, E0, E0, 2, 0x7B4655BED000, fun i => if i = 0 then 0 else 0x7B4620000000, fun i => if i = 0 then 0 else 0x7B4620000000, fun i => if i = 0 then 0x10000040 else 0x7B4655C1A000,
  fun i => if i = 0 then 0x7FFC736FB000 else 0x7B4655F20000, fun i => if i = 0 then 0x7FFC736FE000 else 0x7B4655F30000⟩
theorem ok : L.Ok := Wl.ok_of (by decide +kernel) (by decide)

/-- The first thread, waiting; and the second on its way out. -/
def W : Wt := ⟨C'.code, E0, E0, 0, 0, C'.z.2.2.1, 0x7B4655BED000, 0, 2, ma.reg⟩
def sf : Sf := ⟨true, C'.code, E0, E0 + 8053, 0x7B4620000000, 0x7B4620000000, fun _ => ⟨0, 0⟩, 0x7B4655BED000, 2, 0x7B4655C1A000, 1, fun i => if i = 4 then 0x7B4655F21000 else if i = 5 then 0x7B4655F21100 else UInt64.ofNat i⟩
/-- Memory: that of the collector's example, but the second thread says SAFE. -/
def Mw : Nat → UInt8 := write64 (N S20) 0x7B4655C001E8 2
def w : Ws where
  mem := Mw
  th i := if i = 0 then { ma with reg := fun p => if p = 0 then 0x7B4655C00000 else if p = 7 then 2 else ma.reg p }
    else { ma with rip := E0 + 8053, reg := sf.R0, fs := 0x7B4620000000, gs := 0x7B4620000000, xmm := fun _ => ⟨0, 0⟩ }
  lg _ := []

theorem W_ok : W.Ok :=
  have q : ∀ j, j ≤ 2 → Pk.apB ((List.range waitW.length).map (W.w j)) = true := by decide +kernel
  ⟨entT, fun j hj => (Ex16.apart (q j hj)).1, fun j hj => (Ex16.apart (q j hj)).2, by decide, by decide⟩
theorem W_of : W.Of L := ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl, rfl, by decide +kernel, by decide +kernel⟩
theorem sf_ok : sf.Ok :=
  have ⟨a, b⟩ := Ex16.apart (n := sf.n) (f := sf.w) (by decide +kernel)
  ⟨safe_at (rest := code.drop (8053 + (safeT true).length)) (by decide) (by decide +kernel) (by decide) fun u _ h => by have h : E0 + 8053 + u = E0 := h; omega, a, b, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem sf_of : sf.Of L 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem sf_start : sf.Start (w.m 1) := ⟨rfl, rfl, fun _ _ => rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, .inl (by decide +kernel), by decide +kernel⟩

/-- The first thread is where it has seen that the other does not run. -/
theorem W_at : W.At (.scan 0) (w.m 0) := by
  have q : ((waitL false).any fun k => k.pc == 1535 && k.tag == 3 && k.f == some false && k.c == some false && k.r == [.e (.add (.x 20) (.k 77824)), .any, .any, .e (.x 3), .e (.add (.x 5) (.k 18446744073709551552)), .e (.x 5), .any, .e (.x 30), .any, .any, .any, .any,
      .e (.x 12), .e (.x 13), .e (.x 14), .e (.x 15)] && k.kn == [(0, .e (.add (.x 20) (.k 77824))), (1, .e (.add (.x 21) (.k 2))), (2, .e (.k 1)), (7, .e (.x 31)), (9, .e (.add (.x 21) (.k 2)))]) = true := by decide +kernel
  obtain ⟨k, hk, q⟩ := List.any_eq_true.mp q
  simp only [Bool.and_eq_true, beq_iff_eq] at q
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := q
  refine ⟨3, 2, rfl, Nat.le_refl 2, k, hk, h2, by rw [h1]; rfl, rfl, by rw [h5]; rfl, fun i hi => ?_, fun b h => (by rw [h3] at h; cases h; rfl), fun b h => (by rw [h4] at h; cases h; rfl), fun p hp => ?_⟩
  · unfold Nd.g; rw [h5]
    match i, hi with
    | 0, _ | 3, _ | 4, _ | 5, _ | 7, _ | 12, _ | 13, _ | 14, _ | 15, _ => show (_ : UInt64) = _; decide +kernel
    | 1, _ | 2, _ | 6, _ | 8, _ | 9, _ | 10, _ | 11, _ => trivial
    | i + 16, h => omega
  · rw [h6] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, ?_⟩ <;> show (_ : UInt64) = _ <;> decide +kernel

def R0 : Nat → Ro := fun i => if i = 0 then .wt W else .prog
theorem start : ∃ s, Sit L 6 s w (upt R0 1 (.sf sf)) ∧ (s.th 0).pc = .scan 0 ∧ (s.th 1).pc = .l3 ∧ s.count = 0 := by
  obtain ⟨s, e, p0, p1, fl, c⟩ : ∃ s, run (Stw.init 2) acts = some s ∧ (s.th 0).pc = .scan 0 ∧ (s.th 1).pc = .asleep ∧ s.flag = some 0 ∧ s.count = 0 := ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  have r := run_reach (.init 2 (by decide) (by decide)) e
  have A : All L 6 s w R0 := by
    refine ⟨by rw [fl]; exact ⟨nofun, fun h => absurd h (by decide +kernel)⟩, fun _ => by rw [c]; decide +kernel, by rw [c]; decide, fun i hi => ?_, fun h => h.elim⟩
    rcases (by have : i < 2 := hi; omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [p0]; exact ⟨rfl, W_ok, W_of, W_at, by decide +kernel⟩
    · rw [p1]; exact ⟨.inr (.inl rfl), by decide +kernel⟩
  obtain ⟨s', e', B⟩ := A.leave (i := 1) (by decide) rfl p1 sf_ok sf_of rfl sf_start (by decide +kernel)
  obtain ⟨o1, o2, -⟩ := next_own e' fun k e => by rw [p1] at e; cases e
  refine ⟨s', ⟨r.step 1 _ e', B⟩, by rw [o1 0 (by decide)]; exact p0, ?_, o2.trans c⟩
  have q := e'; simp only [Stw.next, p1] at q; split at q <;> cases q; simp [Stw.S.put, Stw.upd]

/-! ## What the others write -/

def P : Pubd := ⟨fun _ => 0x7B4655F21000, fun _ => true, fun _ => false⟩
theorem wr {y : Nat} (h : L.wrD P y) : In dw y := by
  rcases h with ⟨k, hk, h⟩ | ⟨j, hj, n, h⟩
  · obtain ⟨p, hp, a, b⟩ := (by decide +kernel : ∀ k ∈ [1, 2, 5, 6], ∃ p ∈ dw, p.1 ≤ (L.ad (.sh k)).toNat ∧ (L.ad (.sh k)).toNat + 8 ≤ p.1 + p.2) k hk
    unfold Bw at h; exact ⟨p, hp, by omega, by omega⟩
  · obtain rfl : j = 1 := by have : j < 2 := hj; omega
    rcases h with ⟨-, h⟩ | h
    · obtain ⟨p, hp, a, b⟩ := (by decide +kernel : ∃ p ∈ dw, p.1 ≤ (L.ad (.st 1)).toNat ∧ (L.ad (.st 1)).toNat + 8 ≤ p.1 + p.2)
      unfold Bw at h; exact ⟨p, hp, by omega, by omega⟩
    · have h : 0x7B4655F20000 ≤ y ∧ y < 0x7B4655F21000 := h
      exact ⟨(0x7B4655F20000, 0x1000), by decide, h.1, by omega⟩
theorem nd {y : Nat} (h : L.ndR P y) : In rw y := by
  have t : ∀ a : Lc, a ∈ [.sh 0, .fix 0, .fix 1, .fix 2, .fix 3, .st 0, .fi 1 0, .fi 1 1, .mi 1 0, .mi 1 1] → Bw (L.ad a) y → In rw y := fun a ha h => by
    obtain ⟨p, hp, a, b⟩ := (by decide +kernel : ∀ a ∈ [Lc.sh 0, .fix 0, .fix 1, .fix 2, .fix 3, .st 0, .fi 1 0, .fi 1 1, .mi 1 0, .mi 1 1], ∃ p ∈ Am.rw, p.1 ≤ (L.ad a).toNat ∧ (L.ad a).toNat + 8 ≤ p.1 + p.2) a ha
    unfold Bw at h; exact ⟨p, hp, by omega, by omega⟩
  rcases h with h | ⟨k, hk, h⟩ | h | ⟨j, hj, n, h⟩
  · exact t _ (by decide) h
  · exact t (.fix k) ((by decide : ∀ k, k < 4 → Lc.fix k ∈ [Lc.sh 0, .fix 0, .fix 1, .fix 2, .fix 3, .st 0, .fi 1 0, .fi 1 1, .mi 1 0, .mi 1 1]) k hk) h
  · exact t _ (by decide) h
  · obtain rfl : j = 1 := by have : j < 2 := hj; omega
    rcases h with ⟨h, -⟩ | ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨h, -⟩
    · cases h
    · exact t (.fi 1 k) ((by decide : ∀ k, k < 2 → Lc.fi 1 k ∈ [Lc.sh 0, .fix 0, .fix 1, .fix 2, .fix 3, .st 0, .fi 1 0, .fi 1 1, .mi 1 0, .mi 1 1]) k hk) h
    · exact t (.mi 1 k) ((by decide : ∀ k, k < 2 → Lc.mi 1 k ∈ [Lc.sh 0, .fix 0, .fix 1, .fix 2, .fix 3, .st 0, .fi 1 0, .fi 1 1, .mi 1 0, .mi 1 1]) k hk) h
    · cases h
attribute [local instance] oth

theorem rl_ok (r : Nat → UInt64) : (rlOf C' r).Ok := by
  have e : ∀ i, (rlOf C' r).w i = (rlOf C' fun _ => 0).w i := fun i => by
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | i + 7 => rfl
  have ⟨a, b⟩ := Ex16.apart (n := relW.length) (f := (rlOf C' fun _ => 0).w) (by decide +kernel)
  exact ⟨codS.d, fun i hi => by rw [e]; exact a i hi, fun i hi j hj n => by rw [e, e]; exact b i hi j hj n⟩
theorem rl_of (r : Nat → UInt64) : (rlOf C' r).Of L := ⟨rfl, rfl, (by decide +kernel : C'.r 0x10000DA8 = L.da), rfl⟩
theorem jn : Jn C' L W := ⟨rfl, rfl, rfl, by decide +kernel, rfl, by decide +kernel⟩

/-- **Whatever the other thread does**, and it may turn back and wait as often as it likes, **the first comes to where it gives the flag back**: everything has been copied, and each is where the handshake's model has it. -/
theorem amid {κ : Nat → Ans} : ∃ s, Sit L 6 s w (upt R0 1 (.sf sf)) ∧ Ends κ L 6 (fun s' w' R' => ∃ s2 L1 S p M1 m1, Sit L 6 s2 w' (upt R' 0 (.rl (rlOf C' (w'.m 0).reg))) ∧ s2.count = 1 ∧
    Ended C' L1 S p M1 ∧ Tl C' M1 C'.G.Qz (Vy C' p) (Rd C' p) (C'.A - 699) 213 m1 ∧ w'.m 0 = m1.lay w'.mem) s w (upt (upt R0 1 (.sf sf)) 0 .co) := by
  obtain ⟨s, A, p0, p1, c⟩ := start
  refine ⟨s, A, (Amid.coll (κ := κ) (N := N S20) ok (Fits.of (fits_oth (P := P) ok) (fun y => wr) fun y => nd) A rfl rfl jn ?_ ?_ ?_ ent0 all fin0 ⟨cod.lo, cod.a, cod.b, cod.d, cod.e, cod.f, cod.l⟩ ⟨codS.a, codS.b, codS.c, codS.x, codS.d, codS.e⟩ entT rfl
    (@Cpx.tab _ .none _ _ _ _ _ _ _ _ cpx) stk (fill (by decide)) ?_ rfl (by rw [c]; decide +kernel) (by rw [c]; decide) rl_ok rl_of).mono ?_⟩
  · rfl
  · intro j hj n
    obtain rfl : j = 1 := by have : j < 2 := hj; omega
    exact AtRest.of (rest_sf (P := P) hj n ok sf_of rfl (by decide +kernel)) (fun y => wr) fun y => nd
  · rintro a rfl
    exact ⟨1, by decide, by decide, by decide +kernel, by rw [p1]; decide⟩
  · intro y hy
    show write64 (N S20) 0x7B4655C001E8 2 y = _
    unfold write64
    refine if_neg fun ⟨h, h2⟩ => hy ⟨(0x7B4655C001E8, 8), by decide, ?_⟩
    rw [UInt64.toNat_sub, UInt64.toNat_ofNat', show (0x7B4655C001E8 : UInt64).toNat = 0x7B4655C001E8 from rfl] at h
    show 0x7B4655C001E8 ≤ y ∧ y < 0x7B4655C001E8 + 8
    omega
  · intro s' w' R' e
    cases e with
    | give a b c' d _ f g _ => exact ⟨_, _, _, _, _, _, a, c'.trans (by rw [c]), d, f, g⟩
    | full _ d le _ _ _ => exact absurd ⟨_, _, d.inv.cps, le⟩ fits_
end Ex17
end Mvmproof.Thr
