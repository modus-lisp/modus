import Shim.Proof.Stop.Step

/-!
# The forms of instruction that load or store, on any state whose bytes there the CPU can get at
-/

namespace Shim.Stop
open Snpfw Snpfw.Fwl Stage0

set_option autoImplicit false

variable {H : Hw} {s : S} {next : UInt64}

theorem kld_mk {rip : UInt64} {reg : Nat → UInt64} {xmm : Nat → Keyproof.V} {fl : Keyproof.Flags} {mem : UInt64 → UInt8}
    {ok : UInt64 → Bool} {a : UInt64} {n : Nat} (h : ∀ i < n, ok (a + .ofNat i) = true) :
    Keyproof.C.ld ⟨rip, reg, xmm, fl, mem, ok⟩ a n = some (rdM mem a n, ldE a n) := kld_ok h

theorem kst_mk {rip : UInt64} {reg : Nat → UInt64} {xmm : Nat → Keyproof.V} {fl : Keyproof.Flags} {mem : UInt64 → UInt8}
    {ok : UInt64 → Bool} {a : UInt64} {n v : Nat} (h : ∀ i < n, ok (a + .ofNat i) = true ∧ NotCode (a + .ofNat i)) :
    Keyproof.C.st ⟨rip, reg, xmm, fl, mem, ok⟩ a n v = some (⟨rip, reg, xmm, fl, wrM mem a n v, ok⟩, stE a n v) := kst_ok h

/-- Where `exec` takes keyproof's instruction to: the state after its loads and stores, with its registers. -/
theorem x_k {i : Keyproof.I} {c : Keyproof.C} {e : List Keyproof.Acc} (hs : isSse i = false ∨ s.sseOn = true)
    (h : Keyproof.exec H.k next s.kc i = some (c, e)) :
    exec H next s (.k i) = some { s.after e with rip := c.rip, reg := c.reg, xmm := c.xmm, fl := c.fl } := by
  simp only [exec]
  rcases hs with hs | hs <;> simp [hs, h]

theorem x_load {d : Nat} {a : Keyproof.Addr} {A : UInt64} (hA : s.kc.ea next a = A) (h : ∀ i < 8, s.ok (A + .ofNat i) = true) :
    exec H next s (.k (.mov .q (.reg d) (.mem a))) =
      some { s.after (ldE A 8) with rip := next, reg := fun q => if q = d then .ofNat (rdM s.see A 8 % 2 ^ 64) else s.reg q } := by
  simp only [exec, isSse, Bool.false_and, Bool.false_eq_true, if_false, Keyproof.exec, Keyproof.C.get, Keyproof.W.bits, S.kc]
  rw [show Keyproof.C.ea ⟨next, s.reg, s.xmm, s.fl, s.see, s.ok⟩ next a = A from hA, kld_mk h]
  simp [Keyproof.C.put, Keyproof.C.set, S.kc, Keyproof.mask, Keyproof.W.bits]

theorem x_store {w : Keyproof.W} {a : Keyproof.Addr} {src : Keyproof.Opd} {A : UInt64} {v : Nat} (hw : w ≠ .b)
    (hsrc : s.kc.get next w src = some (v, [])) (hA : s.kc.ea next a = A)
    (h : ∀ i < w.bits / 8, s.ok (A + .ofNat i) = true ∧ NotCode (A + .ofNat i)) :
    exec H next s (.k (.mov w (.mem a) src)) = some { s.after (stE A (w.bits / 8) v) with rip := next } := by
  simp only [exec, isSse, Bool.false_and, Bool.false_eq_true, if_false, Keyproof.exec, S.kc]
  rw [show Keyproof.C.get ⟨next, s.reg, s.xmm, s.fl, s.see, s.ok⟩ next w src = some (v, []) from hsrc]
  simp only [Option.bind_eq_bind, Option.bind_some, Keyproof.C.put]
  rw [show Keyproof.C.ea ⟨next, s.reg, s.xmm, s.fl, s.see, s.ok⟩ next a = A from hA, kst_mk h]
  simp [S.kc]

theorem x_incmem {a : Keyproof.Addr} {A : UInt64} (hA : s.kc.ea next a = A)
    (h : ∀ i < 8, s.ok (A + .ofNat i) = true ∧ NotCode (A + .ofNat i)) :
    ∃ f, exec H next s (.k (.incdec true .q (.mem a))) =
      some { s.after (ldE A 8 ++ stE A 8 ((rdM s.see A 8 + 1) % 2 ^ 64)) with rip := next, fl := f } := by
  refine ⟨?f, ?_⟩
  rotate_left
  simp only [exec, isSse, Bool.false_and, Bool.false_eq_true, if_false, Keyproof.exec, Keyproof.C.get, Keyproof.W.bits, S.kc]
  rw [show Keyproof.C.ea ⟨next, s.reg, s.xmm, s.fl, s.see, s.ok⟩ next a = A from hA, kld_mk (fun i hi => (h i hi).1)]
  simp only [Option.bind_eq_bind, Option.bind_some, Keyproof.C.put, Keyproof.aluVal, Keyproof.mask, Keyproof.W.bits]
  rw [show Keyproof.C.ea ⟨next, s.reg, s.xmm, s.fl, s.see, s.ok⟩ next a = A from hA, kst_mk h]
  simp [S.kc, Keyproof.C.flags]
  rfl

theorem x_call {t : UInt64} (h : ∀ i < 8, s.ok (s.reg 4 - 8 + .ofNat i) = true ∧ NotCode (s.reg 4 - 8 + .ofNat i)) :
    exec H next s (.k (.call t)) =
      some { s.after (stE (s.reg 4 - 8) 8 next.toNat) with rip := t, reg := fun q => if q = 4 then s.reg 4 - 8 else s.reg q } := by
  simp only [exec, isSse, Bool.false_and, Bool.false_eq_true, if_false, Keyproof.exec, S.kc]
  rw [kst_mk h]
  simp [S.kc, Keyproof.C.set]

theorem x_ret (h : ∀ i < 8, s.ok (s.reg 4 + .ofNat i) = true) :
    exec H next s (.k .ret) =
      some { s.after (ldE (s.reg 4) 8) with rip := .ofNat (rdM s.see (s.reg 4) 8), reg := fun q => if q = 4 then s.reg 4 + 8 else s.reg q } := by
  simp only [exec, isSse, Bool.false_and, Bool.false_eq_true, if_false, Keyproof.exec, S.kc]
  rw [kld_mk h]
  simp [S.kc, Keyproof.C.set]

theorem x_movdqu {a : Keyproof.Addr} {A : UInt64} {xr : Nat} (hs : s.sseOn = true) (hA : s.kc.ea next a = A)
    (h : ∀ i < 16, s.ok (A + .ofNat i) = true ∧ NotCode (A + .ofNat i)) :
    exec H next s (.k (.movdquSt a xr)) = some { s.after (stE A 16 (s.xmm xr).toNat) with rip := next } := by
  simp only [exec, isSse, hs, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false, Keyproof.exec, S.kc]
  rw [show Keyproof.C.ea ⟨next, s.reg, s.xmm, s.fl, s.see, s.ok⟩ next a = A from hA, kst_mk h]
  simp [S.kc]

theorem x_movzx {d : Nat} {a : Keyproof.Addr} {A : UInt64} (hA : s.kc.ea next a = A) (h : s.ok A = true) :
    exec H next s (.movzx d (.mem a)) = some { (s.after (ldE A 1)).set d (.ofNat (rdM s.see A 1)) with rip := next } := by
  simp only [exec]
  rw [hA, sld_ok (fun i hi => by rw [show i = 0 by omega]; simpa using h)]
  rfl

theorem x_storeImm {n : Nat} {a : Keyproof.Addr} {A v : UInt64} (hA : s.kc.ea next a = A) (h : ∀ i < n, s.ok (A + .ofNat i) = true) :
    exec H next s (.storeImm n a v) = some { s.after (stE A n v.toNat) with rip := next } := by
  simp only [exec]
  rw [hA, swr_ok h]
  rfl

/-- CMP of a register with an immediate: only the flags change (whatever they are). -/
theorem x_cmp (w : Keyproof.W) (d : Nat) (v : UInt64) :
    ∃ f, exec H next s (.k (.alu .cmp w (.reg d) (.imm v))) = some { s.after [] with rip := next, fl := f } := by
  refine ⟨?f, ?_⟩
  rotate_left
  simp only [exec, isSse, Bool.false_and, Bool.false_eq_true, if_false, Keyproof.exec, Keyproof.C.get, S.kc, Keyproof.aluVal,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.some.injEq, Keyproof.C.flags, Option.pure_def]
  rfl

/-- DEC of a 32-bit register: it and the flags change (whatever they are), nothing else. -/
theorem x_dec (r : Nat) :
    ∃ v f, exec H next s (.k (.incdec false .d (.reg r))) =
      some { s.after [] with rip := next, reg := fun q => if q = r then v else s.reg q, fl := f } := by
  simp only [exec, isSse, Bool.false_and, Bool.false_eq_true, if_false, Keyproof.exec, Keyproof.C.get, S.kc, Keyproof.C.put,
      Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.some.injEq, Keyproof.C.flags, Option.pure_def, reduceCtorEq,
      ite_false, Keyproof.C.set]
  exact ⟨_, _, rfl⟩

theorem x_rep0 (hd : s.df = false) (h1 : s.reg 1 = 0) : exec H next s (.rep .stosq) = some { s with rip := next } := by
  simp [exec, hd, h1, S.set]

theorem x_rep (hd : s.df = false) (h1 : s.reg 1 ≠ 0) (h : ∀ i < 8, s.ok (s.reg 7 + .ofNat i) = true) :
    exec H next s (.rep .stosq) =
      some ((((s.after (stE (s.reg 7) 8 ((s.reg 0).toNat % 256 ^ 8))).set 1 (s.reg 1 - 1)).set 7 (s.reg 7 + 8)).set 6 (s.reg 6)) := by
  simp only [exec, hd, h1, Bool.false_eq_true, if_false, Str.moves, Str.size]
  simp only [reduceIte, Option.map, swr_ok h]
  rfl

end Shim.Stop
