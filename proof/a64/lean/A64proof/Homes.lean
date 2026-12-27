import A64proof.Proofs.Act

/-!
# Frame slots in registers: the words

Translating at run time, the translator gives a function's busiest frame slots the registers of those of V9-V13 that the function does not name
(`*a64-homes*`).  A slot's load or store is then a move, through x17 when the other side is V14 or V15 (`movHT`), and nothing when the slot cache knows the
slot is in the destination already.  At the entry an argument past the fourth goes to its slot's register (`enterHT`).

`hs` is the list of pairs (slot, vreg).
-/

namespace A64proof
open Mvmproof

/-- Vs to Vd as `obj-ref` and `obj-set` on a frame slot do it when the slot is in a register. -/
def movHT [Loc] (d s : Nat) : List UInt32 :=
  (ensureSrc s 17).1 ++ ((if dregS 17 d = (ensureSrc s 17).2 then [] else [eMovReg (dregS 17 d) (ensureSrc s 17).2]) ++
    (if (phys d).isNone then storeDst 17 d else []))

/-- `enterT` with some slots in registers. -/
def enterHT [Loc] (hs : List (Nat × Nat)) : Nat → List UInt32
  | 0 => []
  | k + 1 => enterHT hs k ++ match hs.lookup (4 + k) with
    | none => [eLdr 16 29 (Loc.L + 112 + 16 * k), eStr 16 29 (fslot (4 + k))]
    | some h => [eLdr (dreg h) 29 (Loc.L + 112 + 16 * k)]

/-- `K'` is what is unknown after vreg `d` was written, `K` before.  Vregs 9-13 have no other name, so there the mark for it (99) stays as it was: a
function with its slots in registers and the same function without agree in everything but the registers. -/
def k99 (d : Nat) (K K' : Nat → Bool) : Nat → Bool := fun v => if v = 99 ∧ 9 ≤ d ∧ d ≤ 13 then K v else K' v

/-- Arguments 4 ... 3+k copied, each to its slot or its slot's register; and what is unknown then. -/
def enterHS (hs : List (Nat × Nat)) (B : Act) (K : Nat → Bool) : Nat → Act × (Nat → Bool)
  | 0 => (B, K)
  | k + 1 => match hs.lookup (4 + k) with
    | none => ({ (enterHS hs B K k).1 with slot := fun i => if i = 4 + k then B.up[k]?.join else (enterHS hs B K k).1.slot i }, (enterHS hs B K k).2)
    | some h => match B.up[k]?.join with
      | some w => ((enterHS hs B K k).1.set h w, k99 h (enterHS hs B K k).2 (kill (enterHS hs B K k).2 h))
      | none => ((enterHS hs B K k).1, k99 h (enterHS hs B K k).2 (kU (enterHS hs B K k).2 h))

/-- The registers that can stand for slots: V9-V13's. -/
def okHs (hs : List (Nat × Nat)) : Prop := ∀ p ∈ hs, 9 ≤ p.2 ∧ p.2 ≤ 13
instance (hs : List (Nat × Nat)) : Decidable (okHs hs) := by unfold okHs; infer_instance

/-! ## The machine -/

variable [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A}

theorem seg_movH {d s : Nat} (hd : okReg d) (hs : okReg s) : Seg (movHT d s) (fun m m' => WrH d (vget m s) m m' ∧ m'.fl = m.fl) := by
  have hl := dregS_lt (Or.inr rfl) d
  have hp := ens_lt s (Or.inr rfl)
  have mid : Seg (if dregS 17 d = (ensureSrc s 17).2 then [] else [eMovReg (dregS 17 d) (ensureSrc s 17).2])
      (fun m m' => m'.reg (dregS 17 d) = m.reg (ensureSrc s 17).2 ∧ (∀ q, q ≠ dregS 17 d → m'.reg q = m.reg q) ∧ m'.mem = m.mem ∧ m'.sp = m.sp ∧ m'.fl = m.fl) := by
    split
    · rename_i e; exact seg_nil.mono fun m m' h => by subst h; exact ⟨by rw [e], fun _ _ => rfl, rfl, rfl, rfl⟩
    · refine (seg_w (dec_orrReg (d := dregS 17 d) (n := 31) (m := (ensureSrc s 17).2) (by omega) (by decide) (by omega))).mono fun m m' h => ?_
      rw [ex_mov (by omega) (by omega)] at h; subst h
      exact ⟨by simp [A.put, upd], fun q hq => by simp [A.put, upd, hq], rfl, rfl, rfl⟩
  refine ((seg_ensure hs (Or.inr rfl)).seq (mid.seq (seg_stored (Or.inr rfl) hd))).mono ?_
  rintro m m' ⟨m1, ⟨a1, a2, a3, a4, a5⟩, m2, ⟨b1, b2, b3, b4, b5⟩, h⟩
  obtain ⟨W, F⟩ := h m (vget m s) (b1.trans a1) (fun q hq h2 => (b2 q h2).trans (a2 q fun e => hq (by unfold free; omega))) (b3.trans a3) (b4.trans a4)
  exact ⟨W, F.trans (b5.trans a5)⟩

theorem ARep.k99' {K' K2 : Nat → Bool} {d : Nat} (h : ARep c K' B m) (e : K2 = K' ∨ K2 = A64proof.k99 d K K') : ARep c K2 B m := by
  rcases e with rfl | rfl
  · exact h
  · exact { h with regs := fun v hv hk => h.regs v hv (by unfold A64proof.k99 at hk; rwa [if_neg (by unfold okReg at hv; omega)] at hk) }

theorem ARep.k99 {K' : Nat → Bool} {d : Nat} (h : ARep c K' B m) : ARep c (k99 d K K') B m :=
  { h with regs := fun v hv hk => h.regs v hv (by unfold A64proof.k99 at hk; rwa [if_neg (by unfold okReg at hv; omega)] at hk) }

/-- Of a word the program knows. -/
theorem movH_ok {d s : Nat} (hd : okReg d) (hs : okReg s) (hk : K s = false) :
    Seg (movHT d s) (fun m m' => ARep c K B m → ARep c (kill K d) (B.set d (B.s.reg s)) m') :=
  (seg_movH hd hs).mono fun m m' ⟨W, F⟩ hA => by
    rw [hA.regs s hs hk] at W
    exact (hA.wrh hd W (flagsOk_keep rfl rfl F hA.flags) rfl rfl : ARep c (kill K d) (B.set d (B.s.reg s)) m')

/-- Of one it may not know. -/
theorem movHU_ok {d s : Nat} (hd : okReg d) (hs : okReg s) :
    Seg (movHT d s) (fun m m' => ARep c K B m → ARep c (kU K d) B m') :=
  (seg_movH hd hs).mono fun m m' ⟨W, F⟩ hA =>
    (hA.wrh (s' := B.s.set d (vget m s)) hd W (flagsOk_keep rfl rfl F hA.flags) rfl rfl : ARep c (kill K d) (B.set d (vget m s)) m').forget

omit [Loc] in
theorem lookup_mem {hs : List (Nat × Nat)} {i h : Nat} (e : hs.lookup i = some h) : (i, h) ∈ hs := by
  induction hs with
  | nil => cases e
  | cons p hs ih =>
    obtain ⟨a, b⟩ := p
    rw [List.lookup_cons] at e
    split at e
    · rename_i h1; cases e; rw [eq_of_beq h1]; exact .head _
    · exact .tail _ (ih e)

omit [Loc] in
theorem enterHS_up (hs : List (Nat × Nat)) (B : Act) (K : Nat → Bool) : ∀ k, (enterHS hs B K k).1.up = B.up
  | 0 => rfl
  | k + 1 => by
    unfold enterHS
    split
    · exact enterHS_up hs B K k
    · split <;> exact enterHS_up hs B K k

omit [Loc] in
theorem enterHS_same (hs : List (Nat × Nat)) (B : Act) (K : Nat → Bool) : ∀ k,
    (enterHS hs B K k).1.hd = B.hd ∧ (enterHS hs B K k).1.hd0 = B.hd0 ∧ (enterHS hs B K k).1.fp = B.fp ∧ (enterHS hs B K k).1.w = B.w
  | 0 => ⟨rfl, rfl, rfl, rfl⟩
  | k + 1 => by
    unfold enterHS
    split
    · exact enterHS_same hs B K k
    · split <;> exact enterHS_same hs B K k

theorem enterHT_ok {hs : List (Nat × Nat)} (hh : okHs hs) : ∀ k, (0 < k → 4 + k ≤ nslots) → Seg (enterHT hs k) (fun m m' => ∀ c K B, ARep c K B m → k ≤ B.up.length →
    ARep c (enterHS hs B K k).2 (enterHS hs B K k).1 m')
  | 0, _ => seg_nil.mono fun m m' h c K B hA _ => by subst h; exact hA
  | k + 1, hk => by
    have hi : 4 + k < nslots := by have := hk (Nat.succ_pos _); omega
    have hf := fslot_ok hi
    have hL := Loc.hi; have hL' := Loc.lo; have hal := Loc.al
    have hk' : k < 256 := by unfold nslots at hi; omega
    have ih := enterHT_ok hh k (fun _ => by omega)
    unfold enterHT
    cases hl : hs.lookup (4 + k) with
    | none =>
      refine (ih.seq (seg_cons (dec_ldr (t := 16) (n := 29) (off := Loc.L + 112 + 16 * k) (by decide) (by decide)
        (by omega) (by omega)) (seg_w (dec_str (t := 16) (n := 29) (off := fslot (4 + k)) (by decide) (by decide) hf.1 hf.2.1)))).mono ?_
      rintro m0 m' ⟨m, h0, h⟩ c K B hA0 hku
      have hA := h0 c K B hA0 (by omega)
      have hup := enterHS_up hs B K k
      rw [ex_ldr (by decide) (by decide), ex_str' (by decide) (by decide)] at h
      have hm : m'.mem = write64 m.mem (m.reg 29 + UInt64.ofNat (fslot (4 + k))) (read64 m.mem (m.reg 29 + UInt64.ofNat (Loc.L + 112 + 16 * k))) := by
        rw [h]; simp [A.st, A.put, upd]
      have f1 := hA.fp; have f2 := hA.top; have f4 := hA.env.hi
      rw [hup] at f2
      have := hA.argG hi (fun _ => by rw [off_nat (by omega)]; omega) (fun q h1 _ => by rw [h]; simp [A.st, A.put, upd, h1]) (by rw [h]; rfl) (by rw [h]; rfl) hm
      rw [hup] at this
      unfold enterHS; rw [hl]; simpa only [hup] using this
    | some r =>
      have hr := hh _ (lookup_mem hl)
      have hor : okReg r := by unfold okReg; simp only at hr; omega
      obtain ⟨p, hp⟩ : ∃ p, phys r = some p := by
        simp only at hr
        have : r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      have hd : dreg r = p := by simp [dreg, hp]
      have lp := (phys_ok hp).1
      refine (ih.seq (seg_w (dec_ldr (t := dreg r) (n := 29) (off := Loc.L + 112 + 16 * k) (by omega) (by decide) (by omega) (by omega)))).mono ?_
      rintro m0 m' ⟨m, h0, h⟩ c K B hA0 hku
      have hA := h0 c K B hA0 (by omega)
      have hup := enterHS_up hs B K k
      rw [ex_ldr (by omega) (by decide)] at h
      have f1 := hA.fp; have f2 := hA.top; have f4 := hA.env.hi
      rw [hup] at f2
      have hnat : (m.reg 29 + UInt64.ofNat (Loc.L + 112 + 16 * k)).toNat = c.e.sp.toNat + 16 * k := by rw [off_nat (by omega)]; omega
      have W : WrH r (read64 m.mem (m.reg 29 + UInt64.ofNat (Loc.L + 112 + 16 * k))) m m' := by
        subst h
        exact ⟨fun q _ h2 => by
            have hne : q ≠ p := fun e => h2 (by rw [hp, e])
            simp only [A.put, upd, hd, if_neg hne], rfl,
          fun p' h' => by rw [hp] at h'; cases h'; exact ⟨by simp [A.put, upd, hd], rfl⟩, fun h' => by rw [hp] at h'; cases h'⟩
      have hfl : m'.fl = m.fl := by rw [h]; rfl
      have key := hA.wrh (s' := (enterHS hs B K k).1.s.set r (read64 m.mem (m.reg 29 + UInt64.ofNat (Loc.L + 112 + 16 * k)))) hor W
        (flagsOk_keep rfl rfl hfl hA.flags) rfl rfl
      unfold enterHS; rw [hl]
      cases hw : B.up[k]?.join with
      | none => exact key.forget.k99
      | some w =>
        have hw' : (enterHS hs B K k).1.up[k]? = some (some w) := by
          rw [hup]
          cases hq : B.up[k]? with
          | none => rw [hq] at hw; cases hw
          | some o => rw [hq] at hw; exact congrArg some hw
        have e : read64 m.mem (m.reg 29 + UInt64.ofNat (Loc.L + 112 + 16 * k)) = w := by
          rw [rd_congr (M' := c.e.mem) (by omega) fun x x1 x2 => hA.up x (by omega) (by omega)]
          exact hA.args k w hw' _ hnat
        rw [e] at key; exact key.k99

end A64proof
