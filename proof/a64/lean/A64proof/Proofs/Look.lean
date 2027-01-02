import A64proof.Proofs.Gc
import A64proof.Proofs.Slow

/-!
# A poll whose flag others write

`lookT`: `yield`'s four words.  The second loads the flag, and what it finds is settled beforehand, as the kernel's answers are (`Gc.lk`, `GoesG.look`).
-/

namespace A64proof
open Mvmproof

variable [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m : A} {code : List UInt32} {base : Nat} {E : Env} {κ : Nat → Ans} {gc : Nat → Gc} {a : UInt64} {Q : A → List KEv → Prop} {l : List KEv}

/-- **The poll's words**: it goes on behind them where the flag is 0, and else to its tail at `s`.  What it has found has an entry of its own in the log. -/
theorem look_goes {off : Int} {i s : Nat} {v : UInt64} (ho : r19' off) (hA : ARep c K B m) (h1 : m.pc.toNat = base + 4 * i) (h3 : lookT off <+: code.drop i)
    (hb : base + 4 * (i + 3 + 1) < 2 ^ 64) (hs : ((i + 3 : Nat) : Int) + off = s) (hsb : base + 4 * s < 2 ^ 64) (hv : (gc l.length).lk = some v)
    (h' : ∀ m1 N, (∀ x : UInt64, E.O x → N x.toNat = (gc l.length).n1 x.toNat) → m1.pc.toNat = base + 4 * (if v = 0 then i + 4 else s) → ARep c K { B with s := B.s.clobber } m1 →
      m1.tp = m.tp ∧ m1.q = m.q → GoesG gc E κ code base a Q m1 (⟨clkCall false, N⟩ :: l)) : GoesG gc E κ code base a Q m l := by
  have p0 : ([eAddImm 16 18 0xFC8] ++ [0, eSubsImm 31 16 0, eBcondOff 1 off]) <+: code.drop i := h3
  have p1 : ([0, eSubsImm 31 16 0] ++ [eBcondOff 1 off]) <+: code.drop (i + 1) := pre_at (k := i + 1) 1 p0 rfl rfl
  have p2 : ([eSubsImm 31 16 0] ++ [eBcondOff 1 off]) <+: code.drop (i + 2) := pre_at (k := i + 2) (t := [0]) 1 p1 rfl rfl
  have p3 : [eBcondOff 1 off] <+: code.drop (i + 3) := pre_at (k := i + 3) 1 p2 rfl rfl
  have s1 : Seg [eAddImm 16 18 0xFC8] (fun m m' => (∀ r, r ≠ 16 → m'.reg r = m.reg r) ∧ m'.reg 16 = m.reg 18 + UInt64.ofNat 0xFC8 ∧ m'.mem = m.mem ∧ m'.sp = m.sp) :=
    (seg_w (dec_addImm (d := 16) (n := 18) (i := 0xFC8) (by decide) (by decide) (by decide))).mono fun m m' e => by
      rw [ex_addI (by decide) (by decide)] at e; subst e
      exact ⟨fun r hr => by simp [A.put, A.next, upd, hr], by simp [A.put, A.next, upd], rfl, rfl⟩
  have s2 : Seg [eSubsImm 31 16 0] (fun m m' => m'.reg = m.reg ∧ m'.mem = m.mem ∧ m'.sp = m.sp ∧ m'.fl = subF (m.reg 16) 0) :=
    (seg_w (dec_subsImm (d := 31) (n := 16) (i := 0) (by decide) (by decide) (by decide))).mono fun m m' e => by
      rw [ex_cmpI (by decide)] at e; subst e; exact ⟨rfl, rfl, rfl, rfl⟩
  refine (reach_at (k := i + 1) 1 s1.tp rfl rfl h1 (by omega) ((List.prefix_append _ _).trans p0)).tq.goesG fun m1 hp1 ⟨⟨⟨a1, a2, a3, a4⟩, _⟩, a5⟩ => ?_
  have x16 : m1.reg 16 = stopFlag := by rw [a2, hA.r18, win_stop]
  refine .look ⟨⟨i + 1, hp1, (List.prefix_append _ _).trans p1, by omega⟩, x16⟩ hv fun N hN => ?_
  have hp2 : (m1.looked v).pc.toNat = base + 4 * (i + 2) := pc_next hp1 (by omega)
  refine (reach_at (k := i + 3) 1 s2.tp rfl rfl hp2 (by omega) ((List.prefix_append _ _).trans p2)).tq.goesG fun m2 hp3 ⟨⟨⟨b1, b2, b3, b4⟩, _⟩, b5⟩ => ?_
  have b4 : m2.fl = subF v 0 := b4
  have hc : m2.cond 1 = !(v == 0) := by
    have h0 := cond_0 b4
    have : m2.cond 1 = !m2.cond 0 := by simp [A.cond]
    rw [this, h0]
  refine (reach_bcond (j := if v = 0 then i + 4 else s) (cc := 1) (off := off) (dec_bcondOff (by decide) ho.1 ho.2) hp3 p3 (by
    rw [hc]; by_cases z : v = 0
    · subst z; simp; omega
    · rw [beq_eq_false_iff_ne.mpr z, if_neg z]; exact hs) (by split <;> omega)).tq.goesG fun m3 hp4 ⟨e, d5⟩ => ?_
  refine h' m3 N hN hp4 ?_ ⟨d5.1.trans (b5.1.trans a5.1), d5.2.trans (b5.2.trans a5.2)⟩
  rw [e]
  refine hA.same (fun r hr => ?_) (b3.trans a4) (b2.trans a3) (flagsOk_none _ rfl rfl) rfl rfl
  have := (lf hr).2.2.2.1
  show m2.reg r = _
  rw [b1]; show upd m1.reg 16 v r = _
  simp only [upd, if_neg this]; exact a1 r this

end A64proof
