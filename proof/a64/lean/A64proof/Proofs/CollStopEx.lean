import A64proof.Proofs.CollStopExMem

/-!
# A collection with another thread stopped, used: what comes of it
-/
namespace A64proof.Gcr.UseS
open Mvmproof A64proof A64proof.Gcr
open A64proof.Gcr.Use (mm pad sp κ)
attribute [local instance] anyLoc

/-! ## The words are there -/

theorem tabX {n : Nat} {W : List UInt32} {T : List I} (h : (code.drop (n + 1)).take W.length = W) (hd : decAll W = some T) (hn : n < 5000) (hw : W.length < 5000) : RtAx C.code C.base (C.A + 4 * n) W T := by
  have e : C.A + 4 * n - C.base = 4 * (n + 1) := by show Use.A + 4 * n - (Use.A - 4) = _; unfold Use.A; omega
  refine ⟨by show Use.A - 4 ≤ Use.A + 4 * n; omega, by rw [e]; omega, fun i hi => ?_, by show Use.A + 4 * n + 4 * W.length < _; unfold Use.A; omega, hd⟩
  rw [e, Nat.mul_div_cancel_left _ (by dc)]
  show code[n + 1 + i]? = _
  conv => rhs; rw [← h]
  rw [List.getElem?_take, ite_eq_left hi, List.getElem?_drop]
theorem tab {n : Nat} {W : List UInt32} {T : List I} (h : (code.drop (n + 1)).take W.length = W) (hd : decAll W = some T) (hn : n < 5000) (hw : W.length < 5000) (hx : T.any isEx = false := by dc) : RtAt C.code C.base (C.A + 4 * n) W T := ⟨tabX h hd hn hw, hx⟩

theorem cod : C.Code where
  s := tab (n := 0) (by dc) scan_dec (by dc) (by dc)
  r := tab (by dc) root_dec (by dc) (by dc)
  g := tab (by dc) gap_dec (by dc) (by dc)
  l := tab (by dc) loop_dec (by dc) (by dc)
theorem codE : C.EntC where
  a := tab (by dc) entA_dec (by dc) (by dc)
  h := tab (by dc) entH_dec (by dc) (by dc)
  i := tab (by dc) entI_dec (by dc) (by dc)
  b := tabX (by dc) entB_dec (by dc) (by dc)
  t := by dc
  c := tab (by dc) entC_dec (by dc) (by dc)
  d := tab (by dc) entD_dec (by dc) (by dc)
theorem codF : C.FinC where
  z := tab (by dc) finZ_dec (by dc) (by dc)
  a := tab (by dc) finA_dec (by dc) (by dc)
  b := tab (by dc) finB_dec (by dc) (by dc)
  c := tab (by dc) finC_dec (by dc) (by dc)
  d := tab (by dc) finD_dec (by dc) (by dc)
  t := by dc
  e := tab (by dc) finE_dec (by dc) (by dc)
  f := tabX (by dc) finF_dec (by dc) (by dc)
theorem codP : C.StpC where
  a := tabX (by dc) stpA_dec (by dc) (by dc)
  b := tab (by dc) stpB_dec (by dc) (by dc)
  c := tab (by dc) stpC_dec (by dc) (by dc)
theorem codR : C.StrC where
  r := tab (by dc) rec_dec (by dc) (by dc)
  a := tab (by dc) wkA_dec (by dc) (by dc)
  n := tab (by dc) arn_dec (by dc) (by dc)
  b := tab (by dc) wkB_dec (by dc) (by dc)
theorem codL : C.RelC where
  e := tab (by dc) eva_dec (by dc) (by dc)
  r := tab (by dc) rel_dec (by dc) (by dc)
  p := tab (by dc) pop_dec (by dc) (by dc)

/-- **This machine collects**, the other thread stopped. -/
theorem swept : GoesK κ C.code C.base m [] (fun m' _ => ∃ ρ q p, SweptS C ac m m' ρ q p) :=
  (call_stopped (l := []) stops als at_ fin_ pg fs so codE cod codF codP codR codL (by dc) (by dc) (by dc)).mono fun _ _ h => h.2

/-! ## What the threads have then -/

theorem i1 : Isp G (mm ws) 0x2000001001 0x2000001000 true := ⟨by decide, by decide, .inl (by dc), by dc, by dc⟩
theorem i2 : Isp G (mm ws) 0x2000001019 0x2000001010 false := ⟨by decide, by decide, .inl (by dc), by dc, by dc⟩
theorem i4 : Isp G (mm ws) 0x2000001051 0x2000001050 true := ⟨by decide, by decide, .inl (by dc), by dc, by dc⟩
theorem i5 : Isp G (mm ws) 0x2070000009 0x2070000000 false := ⟨by decide, by decide, .inr (by dc), by dc, by dc⟩

/-- Thread 1's words are roots, and none of them is one of the collector's own. -/
theorem pdo {c : Nat} (hc : c ∈ [0x30100008, 0x30100018, 0x10200C78, 0x2070800010]) : C.PdS ac c := by
  have a := (by dc : ∀ c ∈ [0x30100008, 0x30100018, 0x10200C78, 0x2070800010], (∀ i, i < 40 → c ≠ (C.ea i).toNat) ∧ (∀ j, j < 8 → c ≠ (C.sa ac j).toNat) ∧ ∀ j, j < 4 → c ≠ (UInt64.ofNat sp + UInt64.ofNat (24 + 8 * j)).toNat) c hc
  refine ⟨⟨.inr (.inr (.inr (.inr (.inr ?_)))), a.1, fun ⟨j, hj, e⟩ => a.2.2 j hj e⟩, a.2.1⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact .inl ⟨1, by dc, by dc, .inl ⟨1, by dc, by dc⟩⟩
  · exact .inl ⟨1, by dc, by dc, .inl ⟨3, by dc, by dc⟩⟩
  · exact .inl ⟨1, by dc, by dc, .inr (.inr ⟨0, by dc, by dc⟩)⟩
  · exact .inr (.inl ⟨0, by dc, by dc, _, List.mem_singleton.mpr rfl, 2, by dc, .inr (by dc), rfl⟩)
theorem kno {c : Nat} {w : UInt64} (hc : c ∈ [0x30100008, 0x30100018, 0x10200C78, 0x2070800010]) (e : read64 (mm ws) (UInt64.ofNat c) = w) : Reach G (mm ws) (C.KnS ac m) w := .kn (.inr ⟨c, pdo hc, e.symm⟩)

/-- **The caller's x10, thread 1's stack and binding, and the word in the piece have become** pointers to the copies: of the cons, `a`, that both threads had, one; of the vector, `b`; of the one in the arena, `v`, that still holds
the cons; and of the other cons, `d`.  The arena is empty: its bytes are 0; the flag is cleared. -/
theorem got : GoesK κ C.code C.base m [] (fun m' _ => ∃ a b d v : Nat, (G.ts ≤ a ∧ G.ts ≤ b ∧ G.ts ≤ d ∧ G.ts ≤ v) ∧ (a ≠ b ∧ a ≠ d ∧ a ≠ v ∧ b ≠ d ∧ b ≠ v ∧ d ≠ v) ∧ m'.reg 10 = UInt64.ofNat (a + 1) ∧
    read64 m'.mem 0x30100018 = UInt64.ofNat (a + 1) ∧ read64 m'.mem 0x30100008 = UInt64.ofNat (v + 9) ∧ read64 m'.mem 0x10200C78 = UInt64.ofNat (b + 9) ∧ read64 m'.mem 0x2070800010 = UInt64.ofNat (d + 1) ∧
    read64 m'.mem (UInt64.ofNat a) = UInt64.ofNat (b + 9) ∧ read64 m'.mem (UInt64.ofNat (d + 8)) = 22 ∧ read64 m'.mem (UInt64.ofNat v) = 0x232 ∧ read64 m'.mem (UInt64.ofNat (v + 16)) = UInt64.ofNat (a + 1) ∧
    (∀ y, G.la ≤ y → y < G.lb → m'.mem y = 0) ∧ read64 m'.mem 0x10000FC8 = 0 ∧ (m'.reg 24).toNat ≤ G.te ∧ m'.pc = 0x1F00000) := by
  refine swept.mono fun m' _ ⟨ρ, q, p, h⟩ => ?_
  have v := h.mv
  have r1 := kno (c := 0x30100018) (w := 0x2000001001) (by dc) (by dc)
  have r2 := kno (c := 0x10200C78) (w := 0x2000001019) (by dc) (by dc)
  have r4 := kno (c := 0x2070800010) (w := 0x2000001051) (by dc) (by dc)
  have r5 := kno (c := 0x30100008) (w := 0x2070000009) (by dc) (by dc)
  have w1 : szs (mm ws) 0x2000001000 true = 16 := rfl
  have w2 : szs (mm ws) 0x2000001010 false = 32 := by dc
  have w4 : szs (mm ws) 0x2000001050 true = 16 := rfl
  have w5 : szs (mm ws) 0x2070000000 false = 32 := by dc
  have o1 := v.obj _ _ _ r1 i1; have o2 := v.obj _ _ _ r2 i2; have o4 := v.obj _ _ _ r4 i4; have o5 := v.obj _ _ _ r5 i5
  have p1 := of_n (v.ptr _ _ _ r1 i1).eq; have p2 := of_n (v.ptr _ _ _ r2 i2).eq; have p4 := of_n (v.ptr _ _ _ r4 i4).eq; have p5 := of_n (v.ptr _ _ _ r5 i5).eq
  have j1 := v.inj _ _ _ _ _ _ r1 r2 i1 i2 (by dc); have j2 := v.inj _ _ _ _ _ _ r1 r4 i1 i4 (by dc); have j3 := v.inj _ _ _ _ _ _ r1 r5 i1 i5 (by dc)
  have j4 := v.inj _ _ _ _ _ _ r2 r4 i2 i4 (by dc); have j5 := v.inj _ _ _ _ _ _ r2 r5 i2 i5 (by dc); have j6 := v.inj _ _ _ _ _ _ r4 r5 i4 i5 (by dc)
  have P0 : m.mem = mm ws := rfl
  rw [P0] at o1 o2 o4 o5 j1 j2 j3 j4 j5 j6
  rw [w1] at o1 j1 j2 j3; rw [w2] at o2 j1 j4 j5; rw [w4] at o4 j2 j4 j6; rw [w5] at o5 j3 j5 j6
  have s5 : ∀ i, i < 4 → (Sw (mm ws) 0x2070000000 false i ↔ 2 ≤ i) := by unfold Sw; dc
  have non : ∀ w : UInt64, w.toNat < 0x2000000400 → ρ w = w := fun w hw => v.non _ fun x k q => by
    have := q.eq; have := q.src; unfold Geo.F at this; simp only [C, C0, G, Use.G] at this; omega
  refine ⟨q 0x2000001000, q 0x2000001010, q 0x2000001050, q 0x2070000000, ⟨o1.1, o2.1, o4.1, o5.1⟩, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, (h.reg 10 (by dc)).trans p1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.ar, h.flag, ?_, ?_⟩
  · exact ((h.rt 0x30100018 (pdo (by dc))).trans (congrArg ρ (by dc))).trans p1
  · exact ((h.rt 0x30100008 (pdo (by dc))).trans (congrArg ρ (by dc))).trans p5
  · exact ((h.rt 0x10200C78 (pdo (by dc))).trans (congrArg ρ (by dc))).trans p2
  · exact ((h.rt 0x2070800010 (pdo (by dc))).trans (congrArg ρ (by dc))).trans p4
  · exact (((o1.2.2.2 0 (by dc)).1 (.inl rfl)).trans (congrArg ρ (by dc))).trans p2
  · exact (((o4.2.2.2 1 (by dc)).1 (.inl rfl)).trans (congrArg ρ (show _ = (22 : UInt64) by dc))).trans (non _ (by dc))
  · exact ((o5.2.2.2 0 (by dc)).2 fun s => absurd ((s5 0 (by dc)).mp s) (by dc)).trans (by dc)
  · exact (((o5.2.2.2 2 (by dc)).1 ((s5 2 (by dc)).mpr (by dc))).trans (congrArg ρ (by dc))).trans p1
  · rw [h.x24]; exact h.kept.wf.hi
  · exact h.pc.trans (non _ (by dc))
end A64proof.Gcr.UseS
