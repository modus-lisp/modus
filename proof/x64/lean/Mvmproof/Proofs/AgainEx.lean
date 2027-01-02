import Mvmproof.Proofs.AgainAll
import Mvmproof.Proofs.CollSweptEx

/-!
# A check that collects, used

The collection of `CollAllRun.lean`, called by a `gc-check-n`, the check's code and the heap-exhausted routine being in the code too.  Of the 880 MB of the new space some hundred bytes are used after the collection, and the
budget puts the limit 512 MB further.  `Ex3.more`: a check for 576 MB goes on, and the limit is then the end of the space.  `Ex3.much`: one for 1 GB ends the process with the message.
-/
namespace Mvmproof.Gcp
open Mvmproof

section
variable [Gca] [Hosted] [Oth]
omit [Gca] [Oth] in
/-- The same with other code. -/
def Rcx.wc (C : Rcx) (c : List UInt8) (b : Nat) : Rcx := { C with code := c, base := b }
variable {C : Rcx} {c : List UInt8} {b : Nat} {s0 : UInt64} {m0 : X}
theorem Rcx.Ok.wc (h : C.Ok) : (C.wc c b).Ok := { h with }
theorem Rcx.Fin0.wc (h : C.Fin0) : (C.wc c b).Fin0 := { h with }
theorem Rcx.Fin.wc (h : C.Fin) : (C.wc c b).Fin := { h with }
theorem Rcx.HfOk.wc {w} (h : C.HfOk w) : (C.wc c b).HfOk w := { h with }
theorem Rcx.EOk.wc {w} (h : C.EOk w) : (C.wc c b).EOk w := { h with h := fun q => (h.h q).wc }
theorem Rcx.TOk.wc {w} (h : C.TOk w) : (C.wc c b).TOk w := { h with hf := h.hf.wc }
theorem Rcx.GOk.wc {u v} (h : C.GOk u v) : (C.wc c b).GOk u v := { h with }
theorem Rcx.Loc.wc (h : C.Loc) : (C.wc c b).Loc := { h with }
theorem Rcx.AOk.wc (h : C.AOk s0) : (C.wc c b).AOk s0 := { h with hf := fun q => (h.hf q).wc }
theorem Rcx.BOk.wc (h : C.BOk) : (C.wc c b).BOk := { h with
  sl := fun i hi => (h.sl i hi).imp_right (·.imp_right (·.imp_right (·.imp_right (·.imp_right fun q => ⟨q.1.wc, q.2⟩))))
  sc := fun i hi => (h.sc i hi).imp_right (·.imp_right (·.imp_right (·.imp_right (·.imp_right (·.imp_right Rcx.GOk.wc)))))
  on := h.on.imp_right (·.imp_right (·.imp_right (·.imp_right Rcx.GOk.wc))) }
theorem Rcx.DOk.wc (h : C.DOk) : (C.wc c b).DOk := { h with e := fun q i hi => (h.e q i hi).wc }
theorem Rcx.All.wc (h : C.All s0) : (C.wc c b).All s0 := { h with ok := h.ok.wc, a := h.a.wc, b := fun q => (h.b q).wc, d := fun q => (h.d q).wc }
theorem EntR.wc (h : EntR C m0) : EntR (C.wc c b) m0 := { h with loc := h.loc.wc, em := { h.em with } }
omit [Oth] in
theorem Ent.wc (h : Ent C m0) : Ent (C.wc c b) m0 := { h with loc := h.loc.wc, em := { h.em with } }

/-- Code with more before it and after it. -/
theorem RtAt.wide {code pre post : List UInt8} {base b A : Nat} {t : Rt} (h : RtAt code base A t) (e : b + pre.length = base) : RtAt (pre ++ (code ++ post)) b A t := by
  obtain ⟨rest, hr⟩ := h.at_
  have := h.ge
  refine ⟨by omega, ⟨rest ++ post.drop (A - base - code.length), ?_⟩, h.ok, h.top, h.gca⟩
  rw [show A - b = pre.length + (A - base) by omega, ← List.drop_drop, List.drop_left, List.drop_append, hr, List.append_assoc]
end

namespace Ex3
open Mvmproof.Co (Rts PtrC PtrO boxed Live Moved)
attribute [local instance] Ex.gca Ex.hosted
open Mvmproof.Gcp.Ex (sp)

/-- The check begins here: its first call is `mc`'s. -/
def a0 : Nat := 0x1EFFFEA
/-- The offset bytes of its call of the heap-exhausted routine. -/
def g1 : List UInt8 := [0xE0, 0x6B, 0x0E, 0]
/-- The check for `k` bytes, what is between, the collector and the routine. -/
def ck (k : Nat) : List UInt8 := gcCheckNT k (eCallTo 0xE3D50) (some (0xE8 :: g1))
def cx (k : Nat) : List UInt8 := (ck k ++ List.replicate 0xE3D3A 0) ++ (code ++ raB)
theorem lcode : code.length = 11942 := by decide +kernel

section
variable {k : Nat}
theorem lck (hk : (eLea 0 12 k).length = 8) : (ck k).length = 44 := by
  show (checkT _ _ _ _ ++ checkT _ _ _ _).length = _
  rw [List.length_append, checkT_length, checkT_length, hk]; rfl
theorem lcx (hk : (eLea 0 12 k).length = 8) : a0 + (ck k ++ List.replicate 0xE3D3A 0).length = E0 := by
  rw [List.length_append, lck hk, List.length_replicate]; rfl

/-- What is in the collector's code is in this. -/
theorem up (hk : (eLea 0 12 k).length = 8) {t : Rt} {A : Nat} (h : RtAt C.code C.base A t) : RtAt (cx k) a0 A t := RtAt.wide h (lcx hk)

set_option maxRecDepth 100000 in
theorem site (hk : (eLea 0 12 k).length = 8) : Site (C.wc (cx k) a0) bp mc := by
  have u : ∀ {t A}, RtAt C.code C.base A t → RtAt (cx k) a0 A t := up hk
  have w : ∀ {t A o}, CAt C.code C.base A o t → CAt (cx k) a0 A o t := fun h => (u (h.h rfl)).c rfl
  refine ⟨all.wc, fin_.wc, ⟨cod.lo, w cod.a, fun q => u (cod.b q), fun q => u (cod.d q), w cod.e, w cod.f, w cod.l⟩, ⟨w codS.a, w codS.b, w codS.c, fun q => u (codS.x q), fun q => u (codS.d q), w codS.e⟩, u entT, rfl, u (cpx.tab.h rfl), ⟨(by decide : a0 ≤ A + 1675), ⟨[], ?_⟩, raT_ok, (by decide +kernel : A + 1675 + raT.bytes.length < 2 ^ 64), fun u _ h => ?_⟩, stk, ent.wc, fun x k q => ?_⟩
  · have := lcx hk
    show (cx k).drop (A + 1675 - a0) = raT.bytes ++ []
    rw [show A + 1675 - a0 = (ck k ++ List.replicate 0xE3D3A 0).length + code.length by rw [lcode]; unfold A; unfold E0 at this; omega, ← List.drop_drop, cx, List.drop_left, List.drop_left]
    decide +kernel
  · have h : 0x1fe656b + 1675 + u = 0x1fe3d50 := h; omega
  · have := q.tag; cases k <;> exact absurd this (by decide)

theorem calls : Calls (C.A + 1675) 0x1F00011 g1 := ⟨rfl, _, fun _ => rfl, by decide +kernel⟩

/-- **A check for `k` bytes**: it goes on, with the limit where `lim2` says, or it does not. -/
theorem asked (hk : (eLea 0 12 k).length = 8) (k0 : 0 < k) (k1 : k < 2 ^ 31) :
    Reaches (cx k) a0 (Asked (C.wc (cx k) a0) mc 0x1F00016 (fun m => m.reg 12 + UInt64.ofNat k) fun m => upd m.reg 0 (m.reg 12 + UInt64.ofNat k)) (called mc) := by
  have := (site hk).n (a := a0) (g0 := eCallTo 0xE3D50) (g := g1) (rest := List.replicate 0xE3D3A 0 ++ (code ++ raB)) k0 k1 (Nat.le_refl _) rfl (by
    show (cx k).drop (a0 - a0) = _; rw [Nat.sub_self]; show cx k = _; unfold cx; rw [List.append_assoc]; rfl)
  rw [hk, show (gcCheckNT k (eCallTo 0xE3D50) (some (0xE8 :: g1))).length = 44 from lck hk] at this
  exact this rfl calls (by decide)
end

/-- Where the copies can end at most. -/
theorem back_ {c : List UInt8} {b p : Nat} {m : X} (h : Back (C.wc c b) mc p m) : 0x2038000000 ≤ p ∧ p < 0x2038200000 := by
  obtain ⟨L, S, _, _, E, _⟩ := h.ret
  exact ⟨E.inv.lay.le.1, Nat.lt_of_le_of_lt (wf0.live E.inv.cps) (by decide +kernel)⟩

/-- **576 MB**: more than the budget leaves, less than there is.  On after the check; the limit was below what is asked for, and is the end of the space now. -/
theorem more : Reaches (cx 0x24000000) a0 (fun m' => ∃ p, C.lm p < p + 0x24000000 ∧ m'.rip = 0x1F00016 ∧ m'.reg 12 = UInt64.ofNat p ∧ m'.reg 14 = 0x206EFFFC00 ∧ p + 0x24000000 < 0x206EFFFC00) (called mc) := by
  refine (asked (by decide +kernel) (by decide) (by decide)).mono fun m' h => ?_
  rcases h with ⟨p, m1, hb, h⟩ | h
  rotate_left
  · exact absurd h.1 fits_
  obtain ⟨b1, b2⟩ := back_ hb
  have r12 := hb.r12
  have lE : C.lim = 0x206EFFFC00 := by decide +kernel
  have tE : C.G.ts = 0x2038000000 := rfl
  have e : (m1.reg 12 + UInt64.ofNat 0x24000000).toNat = p + 0x24000000 := by rw [r12, ← UInt64.ofNat_add, on (by omega)]
  have ll : C.lm p < p + 0x24000000 := by rw [C.lm_h rfl, lE, tE]; omega
  rcases h with h | ⟨h, -⟩
  · refine ⟨p, ll, h.rip, by rw [h.reg]; exact r12, ?_, by omega⟩
    rw [h.reg, upd_eq, e]
    have : lim2 ((C.wc (cx 0x24000000) a0).lm p) C.G.ts (C.G.hi - C.G.lo) (p + 0x24000000) = 0x206EFFFC00 := by
      show (if p + 0x24000000 < C.lm p then C.lm p else min (p + 0x24000000 + 0x20000000) (gEnd C.G.ts (C.G.hi - C.G.lo))) = _
      rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt ll)), Rcx.gEnd, lE]; omega
    exact congrArg UInt64.ofNat this
  · rw [e] at h; have h : C.lim ≤ p + 0x24000000 := h; omega

/-- **1 GB**: there is no such room.  The message, and the end of the process. -/
theorem much : Reaches (cx 0x40000000) a0 (Unfit (cx 0x40000000) a0) (called mc) := by
  refine (asked (by decide +kernel) (by decide) (by decide)).mono fun m' h => ?_
  rcases h with ⟨p, m1, hb, h⟩ | h
  rotate_left
  · exact absurd h.1 fits_
  obtain ⟨b1, b2⟩ := back_ hb
  have lE : C.lim = 0x206EFFFC00 := by decide +kernel
  have e : (m1.reg 12 + UInt64.ofNat 0x40000000).toNat = p + 0x40000000 := by rw [hb.r12, ← UInt64.ofNat_add, on (by omega)]
  rcases h with h | h
  · have := h.room; rw [e] at this
    have : p + 0x40000000 < C.lim := this
    omega
  · exact h.2
end Ex3
end Mvmproof.Gcp
