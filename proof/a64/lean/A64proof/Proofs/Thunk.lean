import A64proof.Thunk
import A64proof.Proofs.Ext
import A64proof.Proofs.Jump
import A64proof.Proofs.Signal
import A64proof.Proofs.Barrier
import A64proof.Proofs.Card

/-! # The thunks' words, run -/

namespace A64proof
open Mvmproof

theorem dec_ldrLit {t k : Nat} (ht : t < 32) (hk : k < 1024) : decode (eLdrLit t k).toNat = some (.ldrLit t k) := by
  unfold eLdrLit; dec2
  rw [show fld (0x58000000 + k * 32 + t) 5 19 = k by simp only [fld_def]; omega,
    show fld (0x58000000 + k * 32 + t) 0 5 = t by simp only [fld_def]; omega]
  unfold sext; rw [if_pos (by omega)]

theorem dec_strw0 {t n : Nat} (ht : t < 32) (hn : n < 32) : decode (eStrw0 t n).toNat = some (.strw t n 0) := by
  unfold eStrw0; dec2
  simp only [fld_def, Option.some.injEq, I.strw.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem thunkT_true (idx a : Nat) : thunkT true idx a = [eLdrLit 16 22, eCbzTo 16 2, eBr 16] ++ missT idx a := by unfold thunkT; rw [if_pos rfl]
theorem thunkT_false (idx a : Nat) : thunkT false idx a = missT idx a := by unfold thunkT; rw [if_neg (by decide), List.nil_append]
theorem loadQ_len (rd v : Nat) : (loadQ rd v).length = 4 := rfl
theorem missT_len (idx a : Nat) : (missT idx a).length = 16 := rfl

variable [Loc]

theorem seg_loadQ {rd v : Nat} (hrd : rd < 27) (hv : v < 2 ^ 64) : Seg (loadQ rd v) (LoadOut rd (UInt64.ofNat v)) := by
  have hb : ∀ a : Nat, a % 65536 < 65536 := fun a => Nat.mod_lt _ (by decide)
  have h0 : v % 65536 * hwv 0 < hwv 1 := by have := hb v; show _ * 1 < 65536; omega
  refine ((seg_movz_one (j := 0) hrd (by decide) (hb v)).seq (seg_movks hrd ((chunks v).drop 1) 1 _ h0 (by decide) (fun p hp => ?_) ?_)).mono ?_
  · have hp : p ∈ [(1, v / 65536 % 65536), (2, v / 2 ^ 32 % 65536), (3, v / 2 ^ 48 % 65536)] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨by simp, by simp, hb _⟩
  · simp [chunks]
  · rintro m m' ⟨m1, ⟨a1, a2, a3, a4⟩, h⟩
    obtain ⟨b1, b2, b3, b4⟩ := h (by
      rw [a1]; simp only [upd, if_true]; rw [UInt64.toNat_ofNat']
      have := hb v; exact Nat.mod_eq_of_lt (by show _ * 1 < _; omega))
    refine ⟨?_, b2.trans a2, b3.trans a3, b4.trans a4⟩
    rw [b1, a1, show v % 65536 * hwv 0 + val ((chunks v).drop 1) = v from val_chunks hv]
    funext r; simp only [upd]; split <;> rfl

/-- Only the scratch registers. -/
structure Scr3 (m m' : A) : Prop where
  regs : ∀ r, r ≠ 9 → r ≠ 16 → r ≠ 17 → m'.reg r = m.reg r
  sp : m'.sp = m.sp
  fl : m'.fl = m.fl

theorem ex_strw {t n off : Nat} {m : A} (ht : t < 31) (hn : n < 31) :
    exec (.strw t n off) m = { m.next with mem := writeN m.mem (m.reg n + UInt64.ofNat off) (m.reg t) 4 } := by
  simp only [exec, rs_of hn, rz_of ht]; rfl

theorem seg_miss1 {idx target : Nat} (hi : idx < 2 ^ 64) (ht : target < 2 ^ 64) :
    Seg (loadQ 17 idx ++ (loadQ 16 idxA.toNat ++ ([eMrsTp 9, eAddReg 16 16 9, eStrw0 17 16] ++ loadQ 16 target))) (fun m m' => Scr3 m m' ∧
      m'.mem = writeN m.mem (m.tp + idxA) (UInt64.ofNat idx) 4 ∧ m'.reg 16 = UInt64.ofNat target) := by
  refine ((seg_loadQ (rd := 17) (by decide) hi).tp.seq ((seg_loadQ (rd := 16) (by decide) idxA.toNat_lt).tp.seq
    ((seg_cons (dec_mrsTp (t := 9) (by decide)) <| seg_cons (dec_addReg (d := 16) (n := 16) (m := 9) (by decide) (by decide) (by decide)) <|
      seg_w (dec_strw0 (t := 17) (n := 16) (by decide) (by decide))).seq (seg_loadQ (rd := 16) (by decide) ht)))).mono ?_
  rintro m m' ⟨m1, ⟨⟨a1, a2, a3, a4⟩, ta⟩, m2, ⟨⟨b1, b2, b3, b4⟩, tb⟩, m3, e, d1, d2, d3, d4⟩
  rw [ex_mrsTp (by decide), ex_addR (by decide), ex_strw (by decide) (by decide)] at e
  have r2 : ∀ r, r ≠ 16 → r ≠ 17 → m2.reg r = m.reg r := fun r h1 h2 => by rw [b1, a1]; simp [upd, h1, h2]
  have r16 : m2.reg 16 = idxA := by rw [b1, UInt64.ofNat_toNat]; simp [upd]
  have r17 : m2.reg 17 = UInt64.ofNat idx := by rw [b1, a1]; simp [upd]
  have e1 : ∀ r, r ≠ 9 → r ≠ 16 → m3.reg r = m2.reg r := fun r h1 h2 => by rw [e]; simp [A.put, A.next, upd, h1, h2]
  have e2 : m3.mem = writeN m2.mem (idxA + m2.tp) (UInt64.ofNat idx) 4 := by
    rw [e, ← r16, ← r17]; simp [A.put, A.next, A.rz, upd]
  have e3 : m3.sp = m2.sp ∧ m3.fl = m2.fl := by rw [e]; exact ⟨rfl, rfl⟩
  refine ⟨⟨fun r h1 h2 h3 => ?_, by rw [d3, e3.1, b3, a3], by rw [d4, e3.2, b4, a4]⟩, ?_, by rw [d1]; simp [upd]⟩
  · rw [d1]; simp only [upd, if_neg h2]; rw [e1 r h1 h2, r2 r h2 h3]
  · rw [d2, e2, b2, a2, tb, ta, UInt64.add_comm]

variable {code : List UInt32} {base i t : Nat} {m : A}

/-- No cache, or nothing in it: the index to the window, and on to the function that finds the name. -/
theorem miss_ok {idx : Nat} (hi : idx < 2 ^ 64) (hc : missT idx (base + 4 * t) <+: code.drop i) (hb : base + 4 * (i + 16) < 2 ^ 64) (ht : base + 4 * t < 2 ^ 64)
    (hp : m.pc.toNat = base + 4 * i) : Reach code base t m (fun m' => Scr3 m m' ∧ m'.mem = writeN m.mem (m.tp + idxA) (UInt64.ofNat idx) 4) := by
  have hc' : (loadQ 17 idx ++ (loadQ 16 idxA.toNat ++ ([eMrsTp 9, eAddReg 16 16 9, eStrw0 17 16] ++ loadQ 16 (base + 4 * t)))) ++ [eBr 16] <+: code.drop i := by
    simpa only [missT, List.append_assoc] using hc
  refine (reach_at (k := i + 15) 15 (seg_miss1 hi ht) rfl rfl hp (by omega) ((List.prefix_append _ _).trans hc')).trans fun m1 hp1 ⟨a, b, c⟩ => ?_
  refine (reach_1 (j := t) (by decide : decode (eBr 16).toNat = some (.brr 16)) hp1 (pre_at 15 hc' rfl rfl) ?_).mono fun m2 e => ?_
  · show (m1.rz 16).toNat = _; show (m1.reg 16).toNat = _; rw [c, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt ht
  · subst e; exact ⟨⟨a.regs, a.sp, a.fl⟩, b⟩

/-- The cache's words, on a cached address. -/
theorem hit_ok {T : List UInt32} (hc : [eLdrLit 16 22, eCbzTo 16 2, eBr 16] ++ T <+: code.drop i) (hb : base + 4 * (i + 24) < 2 ^ 64)
    (hr : (read64 m.mem (m.pc + 88)).toNat = base + 4 * t) (h0 : read64 m.mem (m.pc + 88) ≠ 0) (hp : m.pc.toNat = base + 4 * i) :
    Reach code base t m (fun m' => Scr3 m m' ∧ m'.mem = m.mem) := by
  refine (reach_1 (j := i + 1) (dec_ldrLit (t := 16) (k := 22) (by decide) (by decide)) hp hc (by simp only [exec, A.wz]; exact pc_next hp (by omega))).trans fun m1 hp1 e1 => ?_
  have r16 : m1.reg 16 = read64 m.mem (m.pc + 88) := by rw [e1]; show upd m.reg 16 _ 16 = _; simp only [upd, if_true]; rfl
  have r1 : ∀ r, r ≠ 16 → m1.reg r = m.reg r := fun r h => by rw [e1]; show upd m.reg 16 _ r = _; simp only [upd, if_neg h]
  have r3 : m1.sp = m.sp ∧ m1.fl = m.fl ∧ m1.mem = m.mem := by rw [e1]; exact ⟨rfl, rfl, rfl⟩
  refine (reach_cbz (j := i + 1 + 1) (by decide) (by decide) rfl hp1 (pre_at 1 (t := [_]) hc rfl rfl) (if_neg (by rw [r16]; exact h0)) (by omega)).trans fun m2 hp2 e2 => ?_
  refine (reach_1 (j := t) (by decide : decode (eBr 16).toNat = some (.brr 16)) hp2 (pre_at 2 (t := [_, _]) hc rfl rfl) ?_).mono fun m3 e3 => ?_
  · show (m2.rz 16).toNat = _; show (m2.reg 16).toNat = _; rw [e2]; show (m1.reg 16).toNat = _; rw [r16, hr]
  · have f : m3.reg = m1.reg ∧ m3.sp = m1.sp ∧ m3.fl = m1.fl ∧ m3.mem = m1.mem := by rw [e3, e2]; exact ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨⟨fun r _ h _ => by rw [f.1, r1 r h], f.2.1.trans r3.1, f.2.2.1.trans r3.2.1⟩, f.2.2.2.trans r3.2.2⟩

/-- And on an empty cache. -/
theorem empty_ok {T : List UInt32} (hc : [eLdrLit 16 22, eCbzTo 16 2, eBr 16] ++ T <+: code.drop i) (hb : base + 4 * (i + 24) < 2 ^ 64)
    (h0 : read64 m.mem (m.pc + 88) = 0) (hp : m.pc.toNat = base + 4 * i) :
    Reach code base (i + 3) m (fun m' => Scr3 m m' ∧ m'.mem = m.mem ∧ m'.tp = m.tp) := by
  refine (reach_1 (j := i + 1) (dec_ldrLit (t := 16) (k := 22) (by decide) (by decide)) hp hc (by simp only [exec, A.wz]; exact pc_next hp (by omega))).trans fun m1 hp1 e1 => ?_
  have r16 : m1.reg 16 = 0 := by rw [← h0, e1]; show upd m.reg 16 _ 16 = _; simp only [upd, if_true]; rfl
  have r1 : ∀ r, r ≠ 16 → m1.reg r = m.reg r := fun r h => by rw [e1]; show upd m.reg 16 _ r = _; simp only [upd, if_neg h]
  have r3 : m1.sp = m.sp ∧ m1.fl = m.fl ∧ m1.mem = m.mem ∧ m1.tp = m.tp := by rw [e1]; exact ⟨rfl, rfl, rfl, rfl⟩
  refine (reach_cbz (j := i + 3) (by decide) (by decide) rfl hp1 (pre_at 1 (t := [_]) hc rfl rfl) (by rw [if_pos r16]) (by omega)).mono fun m2 e2 => ?_
  have f : m2.reg = m1.reg ∧ m2.sp = m1.sp ∧ m2.fl = m1.fl ∧ m2.mem = m1.mem ∧ m2.tp = m1.tp := by rw [e2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨⟨fun r _ h _ => by rw [f.1, r1 r h], f.2.1.trans r3.1, f.2.2.1.trans r3.2.1⟩, f.2.2.2.1.trans r3.2.2.1, f.2.2.2.2.trans r3.2.2.2⟩

/-- Through a patched call pad. -/
theorem patch_ok (hc : patchT <+: code.drop i) (hb : base + 4 * (i + 4) < 2 ^ 64) (hr : (read64 m.mem (m.pc + 8)).toNat = base + 4 * t)
    (hp : m.pc.toNat = base + 4 * i) : Reach code base t m (fun m' => (∀ r, r ≠ 17 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.fl = m.fl ∧ m'.mem = m.mem) := by
  have hc : [eLdrLit 17 2] ++ [wBr17] <+: code.drop i := by rw [show eLdrLit 17 2 = wLit17 by decide]; exact hc
  refine (reach_1 (j := i + 1) (dec_ldrLit (t := 17) (k := 2) (by decide) (by decide)) hp hc (by simp only [exec, A.wz]; exact pc_next hp (by omega))).trans fun m1 hp1 e1 => ?_
  have r17 : m1.reg 17 = read64 m.mem (m.pc + 8) := by rw [e1]; show upd m.reg 17 _ 17 = _; simp only [upd, if_true]; rfl
  have r1 : ∀ r, r ≠ 17 → m1.reg r = m.reg r := fun r h => by rw [e1]; show upd m.reg 17 _ r = _; simp only [upd, if_neg h]
  have r3 : m1.sp = m.sp ∧ m1.fl = m.fl ∧ m1.mem = m.mem := by rw [e1]; exact ⟨rfl, rfl, rfl⟩
  have f1 := fetch_at hp1 (pre_at (t := [_]) (k := i + 1) 1 hc rfl rfl)
  have f0 : fetch code base (m1.pc.toNat - 4) = some wLit17 := by
    rw [show m1.pc.toNat - 4 = m.pc.toNat by omega, fetch_at hp hc]; decide
  refine ⟨1, { m1 with pc := m1.reg 17 }, ?_, by show (m1.reg 17).toNat = _; rw [r17, hr], r1, r3⟩
  simp only [run, mstep, f1, f0, show decode wBr17.toNat = none by decide, and_self, if_true]; rfl

end A64proof
