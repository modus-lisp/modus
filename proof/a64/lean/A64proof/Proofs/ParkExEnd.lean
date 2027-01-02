import A64proof.Proofs.ParkExWait
import A64proof.Check

/-!
# A whole run in which another thread's cons moves, 17: it returns the cons, moved

The second thread's function (`body1`: a poll, a GC check, VR := V0) is called with a cons in V0.  Its poll finds the flag up, so it makes its limit 0; so the check calls the collector; there it waits, and the first thread, that has the flag, moves the cons
from 0x50000000 to 0x50001000, and lets it go.

* `hme`, `not_stays`: it comes back from its call, at step `N1`; and it is in none of the places from which a thread does not come to its program's end (`Pth.Stays`).
* `placed`, `entry`, `win0`: its function is in the code that it is said to run, and begins as a compiled function does.
* `runs`: the run of the function's bytecode, the poll finding 2, and the check's call leaving of the words what the machine's run says.
* `returns`: **so it returns** (`Pth.returnsO`), and what it returns is the cons, where it is now: `moved`.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoWt
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] c a d

/-! ## It comes back from its call -/
section
variable {P : Pth L 0 κ0 Zp rs ks}
theorem gt44 : 44 < N1 := by unfold N1; omega
theorem jY (hJ : ∀ n, J n (P.X n)) (n : Nat) : J n (P.Y n) := (hJ n).tns (P.tn n)
theorem hme (hJ : ∀ n, J n (P.X n)) : ∃ ρ, P.Hme 1 cl0 env1 44 N1 ρ := by
  have w : P.Wtg 1 cl0 ts0 code' env1 ad 44 N1 := ⟨⟨in_le (Nat.le_refl _), ksA (by decide), pc44⟩, gt44, fun j h1 h2 q => by
    rcases hm_cases ev44 q with ⟨h, -⟩ | ⟨-, h⟩ <;> omega⟩
  obtain ⟨ρ, wt, I, fx⟩ := Pth.away usr (wat hJ) w
  have dn := (late (Nat.le_refl _) (jY hJ _) I).1
  obtain ⟨ρ', hm, fx'⟩ := Wt.home okO okV here45 I dn fx
  exact ⟨ρ', ⟨ρ, wt, I, dn⟩, hm, fx'⟩
/-- **It is not in any of the places where a thread may stay.** -/
theorem not_stays (hJ : ∀ n, J n (P.X n)) : ¬ P.Stays 1 cl0 ts0 code' env1 ad Rw0 := by
  rintro (⟨n, h⟩ | ⟨i, pc, h⟩ | ⟨i, out, ⟨-, -, t⟩, -⟩ | ⟨i, -, -, pc, b, pl, -⟩)
  · exact h (n + N1) (Nat.le_add_right _ _) (u1_ge (Nat.le_add_left _ _)).2
  · obtain rfl := (u1_lt (by decide)).mp (at_a.mp pc)
    obtain ⟨ρ, wt, I, -⟩ := h (N1 + 1) (Nat.lt_succ_of_lt gt44)
    have := (late (Nat.le_succ _) (jY hJ _) I).2; omega
  · exact no_trp t
  · rcases blk_iff.mp b with q | q
    · exact pl (plk q)
    · exact pc (at_a.mpr q)
theorem fst44 {ρ : UInt64 → UInt64} (h : P.Hme 1 cl0 env1 44 N1 ρ) : Fst (P.Hm 1 cl0 ts0 code' env1 ad) 44 N1 :=
  ⟨gt44, .inl ⟨pc44, ρ, h⟩, fun j h1 h2 q => by rcases hm_cases ev44 q with ⟨h, -⟩ | ⟨-, h⟩ <;> omega⟩

/-! ## What the program is told -/

/-- The second thread's run, and what its program sees of the events. -/
noncomputable abbrev Se (P : Pth L 0 κ0 Zp rs ks) : Seat := P.seat 1 cl0 ts0 code' env1 ad
noncomputable abbrev Es (P : Pth L 0 κ0 Zp rs ks) : Env := (Se P).env rs ks κ0 env1 0
set_option maxRecDepth 100000 in
theorem lgC : ∀ n, n ≤ 45 → (c n).1.2.length = 0 := by decide +kernel
theorem lg0 {n : Nat} (h : n ≤ 45) : ((rs n).lg 1).length = 0 := by
  rw [show (rs n).lg 1 = (c n).1.2 by rw [rsA (by omega)]; rfl]; exact lgC n h
theorem en0 {n : Nat} (h : n < 45) (n1 : n ≠ 12) (n2 : n ≠ 44) : (Se P).en rs ks n = 0 := by
  refine Seat.en_n (fun s => ?_) fun s => s.2 ?_
  · have q := (evt_iff.mp s.2).2
    rw [u1A (by omega)] at q; omega
  · exact (lg0 (by omega)).trans (lg0 (by omega)).symm
theorem cnZ (i : Nat) : ∀ d, i + d ≤ 45 → (∀ j, i ≤ j → j < i + d → j ≠ 12 ∧ j ≠ 44) → (Se P).cn rs ks (i + d) = (Se P).cn rs ks i
  | 0, _, _ => rfl
  | d + 1, h, n => by
    have q := n (i + d) (by omega) (by omega)
    show (Se P).cn rs ks (i + d) + (Se P).en rs ks (i + d) = _
    rw [en0 (by omega) q.1 q.2, cnZ i d (by omega) fun j h1 h2 => n j h1 (by omega), Nat.add_zero]
theorem S12 : (Se P).S 12 := ⟨in_le (by decide), ev12⟩
theorem S44 : (Se P).S 44 := ⟨in_le (by decide), ev44⟩
theorem cn12 : (Se P).cn rs ks 12 = 0 := cnZ 0 12 (by decide) fun j _ h => ⟨by omega, by omega⟩
theorem cn44 : (Se P).cn rs ks 44 = 1 := by
  refine (cnZ 13 31 (by decide) fun j _ h => ⟨by omega, by omega⟩).trans ?_
  show (Se P).cn rs ks 12 + (Se P).en rs ks 12 = 1
  rw [cn12 (P := P), Seat.en_s (S12 (P := P))]
  show 0 + ((if ((rs 12).m 1).pc = ad then 1 else 0) + 1) = 1
  rw [ite_eq_right (pl12 (P := P)).1]
theorem gc0 : (Es P).gc 0 = { lk := some 2, n1 := (rs 13).mem } := by
  have h := Seat.gc_at (r := rs) (k := ks) (c0 := 0) (S12 (P := P))
  rw [cn12 (P := P)] at h
  refine h.trans ?_
  show P.gO 1 cl0 ts0 code' env1 ad 12 = _
  unfold Pth.gO Pth.gOb
  rw [ite_eq_right (pl12 (P := P)).1, ite_eq_left (pl12 (P := P))]
  show ({ lk := some (((rs 13).m 1).reg 16), n1 := (rs 13).mem } : Gc) = _
  rw [m1A (by decide), nos12.2]
theorem gc1 (hJ : ∀ n, J n (P.X n)) : ∃ ρ, P.Hme 1 cl0 env1 44 N1 ρ ∧ (Es P).gc 1 = { gcT ((rs N1).m 1) ρ with stp := True, tr := False } := by
  obtain ⟨ρ0, h0⟩ := hme hJ
  obtain ⟨ρ, h, e⟩ := Pth.gO_call (ts := ts0) (code' := code') pc44 (fst44 h0)
  have q := Seat.gc_at (r := rs) (k := ks) (c0 := 0) (S44 (P := P))
  rw [cn44 (P := P)] at q
  exact ⟨ρ, h, q.trans e⟩

/-! ## The function -/

def img : Img := { code := code'.toArray, base := 0x400000, fns := #[⟨0, ent1, ent1, body1 offP, adr1, #[]⟩] }
theorem placed : Placed img.prog code' 0x400000 img.ent img.obj img.adr img.cch := by
  have : Placed img.prog img.code.toList img.base img.ent img.obj img.adr img.cch := Img.placedB_sound (by dc)
  rwa [show img.code.toList = code' from Code.ofArray_toList _] at this
abbrev F1 : Fn := ⟨0, (body1 offP).toList⟩
/-- V0 is the cons, VA and VL the region that its CPU has, VN nil. -/
def s0 : S := ⟨fun v => if v = 0 then 0x50000001 else if v = 17 then 0x70000000 else if v = 18 then 0x70001000 else if v = 19 then 0x60000001 else 0, none, none, M0⟩
def Kk : Nat → Bool := fun v => v != 0 && v != 17 && v != 18 && v != 19
theorem cfgK : ∀ r ∈ DemoSt.TR.take 5, ∀ i, i < r.2 - r.1 → M0 (r.1 + i) = DemoSt.g (r.1 + i) := by decide +kernel
theorem entry : @Entry (Loc.of 0 (by decide)) env1 Kk s0 [] none c0 := by
  letI := Loc.of 0 (by decide)
  refine ⟨env_ok, fun v p hp hk => ?_, ⟨rfl, rfl⟩, rfl, by show 0x24F00000 + 112 + 80 ≤ 0x24FFFFE0; decide, by show 0x24FFFFE0 + 16 * 0 ≤ 0x25000010; decide, fun _ _ => rfl, fun x h => ?_, fun j w h => ?_, fun w h => ?_⟩
  · have : v = 0 ∨ v = 17 ∨ v = 18 ∨ v = 19 := by
      simp only [Kk, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hk; omega
    rcases this with rfl | rfl | rfl | rfl <;> cases hp <;> rfl
  · obtain ⟨r, hr, h1, h2⟩ := DemoSt.trC h
    have q := cfgK r hr (x.toNat - r.1) (by omega)
    rwa [show r.1 + (x.toNat - r.1) = x.toNat by omega] at q
  · simp at h
  · cases h
theorem win0 : Win 0x200000 [⟨0, 0, 0⟩] c0.mem := by
  refine ⟨[], ⟨0, 0, 0⟩, rfl, by decide, ⟨?_, fun i f h => ?_⟩, ?_, ?_, ?_⟩
  · show read64 M0 (at' 0x200000 hDep) = 0; decide +kernel
  · simp at h
  · show read64 M0 (at' 0x200000 hArm) = 0; decide +kernel
  · show read64 M0 (at' 0x200000 (hArm + 8)) = 0; decide +kernel
  · show read64 M0 (at' 0x200000 (hArm + 16)) = 0; decide +kernel

/-! ## Its bytecode's run -/

/-- Bytes that are the program's. -/
def ownB (p : UInt64 × Nat) : Bool := (List.range p.2).all fun i => decide ((p.1 + i.toUInt64).toNat < 0x24F00000) && TR1.all fun r => !(decide (r.1 ≤ (p.1 + i.toUInt64).toNat) && decide ((p.1 + i.toUInt64).toNat < r.2))
theorem ownB_ok {p : UInt64 × Nat} (h : ownB p = true ∨ ∀ i : Nat, i < p.2 → 0x25000010 ≤ (p.1 + i.toUInt64).toNat) (i : Nat) (hi : i < p.2) : (Es P).O (p.1 + i.toUInt64) := by
  rcases h with h | h
  · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    refine ⟨.inl (of_decide_eq_true a), fun t => ?_⟩
    obtain ⟨r, hr, h1, h2⟩ := trT t
    have q := List.all_eq_true.mp b r hr
    rw [decide_eq_true h1, decide_eq_true h2] at q; cases q
  · have h := h i hi
    refine ⟨.inr h, fun t => ?_⟩
    obtain ⟨r, hr, h1, h2⟩ := trT t
    have := trF r hr; omega
theorem rdsB : (∀ p ∈ clampRds 0x200000 M0, ownB p = true ∨ ∀ i : Nat, i < p.2 → 0x25000010 ≤ (p.1 + i.toUInt64).toNat) ∧ (limA 0x200000 M0 = 0x26001038) := by decide +kernel
def B0 : Act := start s0 [] none 0 0 []
/-- After the poll, `g` being what it found. -/
def Bp (g : Gc) : Act := { B0.looked g with s := clampS 0x200000 B0.s }
theorem sp_r : (clampS 0x200000 B0.s).reg 17 = 0x70000000 ∧ (clampS 0x200000 B0.s).reg 18 = 0 ∧ (clampS 0x200000 B0.s).reg 0 = 0x50000001 := by decide +kernel
theorem fits : Fits 0 0 0xFFFE0 := by show 112 + (80 + 8 * 0) + 16 * 0 + 16 ≤ 0xFFFE0; decide
theorem can1 {E : Env} {g : Gc} : Can E Kk (Bp g).s .gcCheck := by
  refine ⟨trivial, rfl, by decide, nofun, nofun, nofun, fun _ => ⟨?_, ?_, nofun⟩⟩
  · show ((clampS 0x200000 B0.s).reg 17).toNat < _; rw [sp_r.1]; decide
  · show ((clampS 0x200000 B0.s).reg 18).toNat < _; rw [sp_r.2.1]; decide
theorem st1 {g : Gc} : ∃ s', step (Bp g).s .gcCheck = .gc s' := by
  show ∃ s', (match step (clampS 0x200000 B0.s) .gcCheck with | x => x) = .gc s'
  simp only [step, check, sp_r.1, sp_r.2.1]; exact ⟨_, rfl⟩
/-- **The run**: what the check's call says that the words become is what the machine's run has made of them. -/
theorem runs (hJ : ∀ n, J n (P.X n)) : ∃ t Kr ws', Runs (Es P) img.prog 0 0 0xFFFE0 B0 Kk (.ret t Kr ws' [1]) ∧ t.reg 16 = ((Es P).gc 1).ρ 0x50000001 ∧ Kr 16 = false := by
  obtain ⟨s', h1⟩ := st1 (g := (Es P).gc 0)
  have stp : ((Es P).gc 1).stp := by obtain ⟨ρ, -, e⟩ := gc1 hJ; rw [e]; trivial
  refine ⟨_, _, _, .lookS (F := F1) (off := offP) (v := 2) rfl fits rfl (by decide +kernel) (by show ((Es P).gc 0).lk = _; rw [gc0]) (by decide) rfl rfl (fun _ => ⟨fun p hp i hi => ?_, fun i hi => ?_⟩)
    (.gcW (F := F1) (o := .gcCheck) (B := Bp ((Es P).gc 0)) (R := .ret _ _ _) rfl fits rfl rfl can1 h1 rfl (by show (0x24F00000 + 0xFFFE0) % 8 = 0; decide) stp
      (.op (F := F1) (o := .mov 16 0) rfl fits rfl ?_ rfl nofun (.ret (F := F1) rfl fits rfl rfl))), ?_, ?_⟩
  · exact ownB_ok (rdsB.1 p hp) i hi
  · show (Es P).O (limA 0x200000 M0 + i.toUInt64)
    rw [rdsB.2]
    exact ownB_ok (p := (0x26001038, 8)) (.inr (by decide)) i hi
  · exact ⟨by show _ ∧ _; decide, rfl, by decide, nofun, nofun, nofun, nofun⟩
  · show ((Es P).gc 1).ρ ((clampS 0x200000 B0.s).reg 0) = _
    rw [sp_r.2.2]
  · rfl

/-! ## What it returns -/

theorem m10 : (rs 0).m 1 = c0 := by rw [m1A (by decide), c_0]
/-- **All that is asked of a thread whose program others stop holds of this run; so it comes to its program's end.** -/
theorem returns (hJ : ∀ n, J n (P.X n)) : ∃ n t Kr ws' m l, t.reg 16 = ((Es P).gc 1).ρ 0x50000001 ∧ Kr 16 = false ∧ Back (Es P) [1] [⟨0, 0, 0⟩] t Kr ws' c0 m l ∧ (Se P).Run rs m n := by
  obtain ⟨t, Kr, ws', R, r, k⟩ := runs hJ
  have h := Pth.returnsO (P := P) (l0 := []) (up := []) (ce := none) (s := s0) (hd := 0) (ws := []) usr (wat hJ) placed (F := F1) rfl R (.inl ⟨by decide +kernel, by rw [m10]; decide +kernel⟩) (by rw [m10]; exact entry) (by rw [m10]; decide) (by rw [m10]; rfl)
    (by rw [m10]; exact win0) rfl trivial (by rw [m10]; rfl)
  obtain ⟨n, m, l, B, Rn⟩ := h.resolve_right (not_stays hJ)
  rw [m10] at B
  exact ⟨n, t, Kr, ws', m, l, r, k, B, Rn⟩
end

theorem d89 : (d 89).1.1.reg 0 = 0x50001001 := dAll.2.2.1
set_option maxRecDepth 100000 in
theorem r45 : (c 45).1.1.reg 0 = 0x50000001 := by decide +kernel
theorem lay_reg (D : Nat → Prop) (G : Nat → UInt8) (x : Sx) : (layS D G x).1.1.reg = x.1.1.reg := rfl
theorem e_reg (t : Nat) : (e t).1.1.reg = (d t).1.1.reg := by unfold e; exact lay_reg _ _ _
theorem w1 : ∀ u, u ≤ 256 → wu u = 1 → 247 ≤ u := by decide +kernel
theorem ntC {y : Nat} (h : 0x50001000 ≤ y ∧ y < 0x50001010) : NT y := fun ⟨r, hr, h1, h2⟩ => by
  have := (by decide : ∀ r ∈ TL, r.2 ≤ 0x50001000 ∨ 0x50001010 ≤ r.1) r hr; omega
/-- **The second thread's function is called with the cons at 0x50000000, and the first thread is about to move it; the function returns it where it is then, at 0x50001000**: to its caller, with the caller's SP; and its two words are what they were. -/
theorem moved : ((rs 0).m 1 = c0 ∧ c0.reg 0 = 0x50000001 ∧ read64 (rs 0).mem 0x50000000 = 0x54 ∧ read64 (rs 0).mem 0x50000008 = 0x60000001) ∧
    ∃ n, (((rs n).m 1).pc = c0.reg 30 ∧ ((rs n).m 1).sp = c0.sp) ∧ ((rs n).m 1).reg 0 = 0x50001001 ∧ read64 (rs n).mem 0x50001000 = 0x54 ∧ read64 (rs n).mem 0x50001008 = 0x60000001 := by
  refine ⟨⟨m10, rfl, ?_⟩, ?_⟩
  · rw [show (rs 0).mem = M0 by rw [rsA (by decide), c_0]; rfl]; decide +kernel
  obtain ⟨P, -, hJ⟩ := path_
  obtain ⟨n, t, Kr, ws', m, l, rt, kr, ⟨pc, sp, -, rg, -⟩, -, e⟩ := returns hJ
  obtain ⟨ρ, ⟨-, hm, fx⟩, eg⟩ := gc1 hJ
  have er : ((Es P).gc 1).ρ = ρ := by rw [eg]; rfl
  have mp : m.pc = ((rs n).m 1).pc ∧ m.sp = ((rs n).m 1).sp ∧ m.reg 0 = ((rs n).m 1).reg 0 := by rw [e]; exact ⟨rfl, rfl, rfl⟩
  have e30 : ρ (c0.reg 30) = c0.reg 30 := fx _ (.inr ⟨1, by decide⟩)
  have pc : ((rs n).m 1).pc = c0.reg 30 := by
    rw [← mp.1, pc]; show ((Es P).gc 1).ρ _ = _; rw [er, e30]
  have x0 : ((rs n).m 1).reg 0 = 0x50001001 := by
    rw [← mp.2.2, rg 16 0 rfl (Nat.le_refl _) kr, rt, er]
    have q := hm.reg 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [show (rs (44 + 1)).m 1 = _ from m1A (by decide), r45] at q
    rw [← q]
    show ((rs (158 + T0 + 89)).m 1).reg 0 = _
    rw [m1C, e_reg]; exact d89
  refine ⟨n, ⟨pc, by rw [← mp.2.1, sp]⟩, x0, ?_⟩
  have u : 158 < u1 n := by
    have q := congrArg UInt64.toNat pc
    rw [pcn, show (c0.reg 30).toNat = 0x400000 + 4 * 1 by decide] at q
    by_cases h : u1 n ≤ 256
    · have := w1 _ h (by omega); omega
    · omega
  obtain ⟨k, rfl⟩ : ∃ k, n = 158 + T0 + k := ⟨n - (158 + T0), by have := u1_gt u; omega⟩
  have q : ∀ x : UInt64, 0x50001000 ≤ x.toNat → x.toNat + 8 ≤ 0x50001010 → read64 (rs (158 + T0 + k)).mem x = read64 (F T0).1.1.mem x := fun x h1 h2 => rd_bytes (by omega) fun y hy => by
    have hy : x.toNat ≤ y ∧ y < x.toNat + 8 := hy
    show ((rs (158 + T0 + k)).m 1).mem y = _
    rw [m1C]
    exact lay_in (ntC (by omega))
  exact ⟨(q _ (by decide) (by decide)).trans bkF.car, (q _ (by decide) (by decide)).trans bkF.cdr⟩
end DemoWt
end A64proof
