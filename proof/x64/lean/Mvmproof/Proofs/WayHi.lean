import Mvmproof.Proofs.Way

/-!
# R15, and the registers that there are none of

`Rcx.z` has the segment bases, the vector registers and all from R15 up.  What is asked of the heap does not depend on the last: so it can be shown before one knows what the thread has there (`hiR`).
-/
namespace Mvmproof.Thr
open Mvmproof Mvmproof.Gcp
variable [Gca] [Hosted] [Oth] {C : Rcx} {f : Nat → UInt64} {w e s0 : UInt64} {a b : Nat} {m0 : X} {P : Nat → UInt8} {V : Nat → UInt64} {M : Nat → UInt8}

/-- The heap `C`, seen by a machine that has `f` in R15 and in the registers above, which there are none of. -/
def hiR (C : Rcx) (f : Nat → UInt64) : Rcx := { C with z := (C.z.1, C.z.2.1, C.z.2.2.1, f) }
theorem hi_wd {f : Nat → UInt64} : ∀ i, (hiR C f).wd i = C.wd i
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | _ + 12 => rfl
theorem hi_mm {f : Nat → UInt64} {Z : Nat → Prop} {V : Nat → UInt64} {M1 : Nat → UInt8} (h : Mm C M1 Z V M) : Mm (hiR C f) M1 Z V M :=
  ⟨fun a h1 h2 => h.fr a h1 fun q => h2 (q.imp id fun ⟨i, hi, q⟩ => ⟨i, hi, by rw [hi_wd]; exact q⟩), h.zr, fun i hi => by rw [hi_wd]; exact h.v i hi⟩


theorem hi_ok (h : C.Ok) : (hiR C f).Ok := ⟨h.ok, h.wf, h.fit, h.kp, h.own, h.gs, h.rt, h.rp, h.xs, h.xw, h.kO, h.rO, h.rR, h.xO⟩
theorem hi_hf (h : C.HfOk w) : (hiR C f).HfOk w := ⟨h.d, h.c, h.s⟩
theorem hi_a (h : C.AOk s0) : (hiR C f).AOk s0 := ⟨h.f1, h.f2, h.on, h.se, h.rs, h.s0, h.w, h.mv, fun q => hi_hf (h.hf q)⟩
theorem hi_e (h : C.EOk e) : (hiR C f).EOk e := ⟨h.k, h.s, h.r, h.b, h.b', fun q => hi_hf (h.h q)⟩
theorem hi_d (h : C.DOk) : (hiR C f).DOk := ⟨h.t, h.t64, fun q i hi => hi_e (h.e q i hi)⟩
theorem hi_g (h : C.GOk a b) : (hiR C f).GOk a b := ⟨h.a8, h.e8, h.hi, h.cov, h.hd, h.cO⟩
theorem hi_t (h : C.TOk w) : (hiR C f).TOk w := ⟨h.w, h.sp, h.tp, h.c, h.c', h.mv, hi_hf h.hf⟩
theorem hi_b (h : C.BOk) : (hiR C f).BOk where
  tb := h.tb
  me := h.me
  w := h.w
  w64 := h.w64
  n := h.n
  n56 := h.n56
  sl i hi := (h.sl i hi).imp id fun ⟨a, b⟩ => ⟨a, b.imp id fun ⟨a, b⟩ => ⟨a, b.imp id fun ⟨a, b⟩ => ⟨hi_t a, b⟩⟩⟩
  c := h.c
  c56 := h.c56
  cb := h.cb
  sc i hi := let ⟨a, b, c, d⟩ := h.sc i hi; ⟨a, b, c, d.imp id (·.imp id (·.imp id hi_g))⟩
  ar := h.ar
  on := h.on.imp id fun ⟨a, b, c⟩ => ⟨a, b, c.imp id hi_g⟩
theorem hi_all (h : C.All s0) : (hiR C f).All s0 := ⟨hi_ok h.ok, h.at_, hi_a h.a, fun q => hi_b (h.b q), fun q => hi_d (h.d q), h.k, h.old, h.rt, h.nx⟩
theorem hi_fin (h : C.Fin0) : (hiR C f).Fin0 where
  k0 := h.k0
  kw i hi := by rw [hi_wd]; exact h.kw i hi
  ap0 i hi := by rw [hi_wd]; exact h.ap0 i hi
  dj i hi j hj := by rw [hi_wd, hi_wd]; exact h.dj i hi j hj
  reg := h.reg
  d88 := h.d88
  n := h.n
  te := h.te
  tm := h.tm
  big := h.big
  al := h.al
  cv := h.cv
  c88 := h.c88
  arm := h.arm
  tb := h.tb
  fc := h.fc
  lb q := (h.lb q).imp id fun ⟨a, b, c⟩ => ⟨a, b, fun i h1 h2 => (congrArg (read64 C.M0) (hi_wd i)).trans (c i h1 h2)⟩
  fr := h.fr
  wO i hi hw y hy := h.wO i hi hw y (by rw [hi_wd] at hy; exact hy)

theorem hi_ea : ∀ i, (hiR C f).ea i = C.ea i := fun i => by unfold Rcx.ea; split <;> rfl
theorem hi_loc (h : C.Loc) : (hiR C f).Loc := ⟨fun i hi => by rw [hi_ea]; exact h.tp i hi, fun i hi j hj => by rw [hi_ea, hi_ea]; exact h.ap i hi j hj⟩
theorem hi_em (h : Em C P V M) : Em (hiR C f) P V M := ⟨fun a h1 h2 => h.fr a h1 fun i hi q => h2 i hi (by rw [hi_ea]; exact q), fun i hi => by rw [hi_ea]; exact h.v i hi⟩
theorem hi_ev : (hiR C f).ev m0 = C.ev m0 := funext fun i => by unfold Rcx.ev; split <;> rfl
theorem hi_vat (S : List Nat) : (hiR C f).vat m0 S = C.vat m0 S := funext fun i => by unfold Rcx.vat; rw [hi_ev, hi_ea]
theorem hi_ent (h : EntR C m0) : EntR (hiR C f) m0 where
  loc := hi_loc h.loc
  em := by rw [hi_ev]; exact hi_em h.em
  dc := h.dc
  cb := h.cb
  ar := h.ar
  ft := h.ft
  lo := h.lo
  rO i hi n y hy := h.rO i hi n y (by rw [hi_ea] at hy; exact hy)
  wO i h1 h2 y hy := h.wO i h1 h2 y (by rw [hi_ea] at hy; exact hy)
theorem hi_code (h : C.Code) : (hiR C f).Code := ⟨h.lo, h.a, h.b, h.d, h.e, h.f, h.l⟩
theorem hi_codeS (h : C.CodeS) : (hiR C f).CodeS := ⟨h.a, h.b, h.c, h.x, h.d, h.e⟩

theorem hi_ended {L : List Ob} {S : Nat → Prop} {p : Nat} (h : Ended (hiR C f) L S p M) : Ended C L S p M := ⟨h.inv, h.cur, h.rt, h.rest⟩
end Mvmproof.Thr
