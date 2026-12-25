import A64proof.Proofs.SymRun
import A64proof.SymImg
import A64proof.SymAdd

/-!
# A run of `Sym` that makes a bignum

`IsBig`: a pointer to an object as `MAKE-BIGNUM` makes it, and the integer it stands for.  `big_sound`: when `run` ends as `bigB` wants it, the program
returns such an object, and has written nothing but the object and the two words of the thread's window.
-/
namespace A64proof
open Mvmproof

/-- `w` points to a bignum of two limbs, the integer `v`: the low limb has 62 bits, the high one the sign. -/
def IsBig (mem : Nat → UInt8) (w : UInt64) (v : Int) : Prop :=
  isObj w = true ∧ header mem w = objHeader 2 0x30 ∧ isFix (read64 mem (w + 7)) ∧ isFix (read64 mem (w + 15)) ∧
    0 ≤ untag (read64 mem (w + 7)) ∧ v = untag (read64 mem (w + 7)) + untag (read64 mem (w + 15)) * 2 ^ 62

/-- There is room for an object of 32 bytes at VA, below VL; it and two words of the thread's window are the program's, and apart; VN is not T. -/
structure Room (V : Env) (s : S) : Prop where
  heap : V.H (s.reg 17)
  al : (s.reg 17).toNat % 16 = 0
  own : ∀ i : Nat, i < 32 → V.O (s.reg 17 + i.toUInt64)
  room : (s.reg 17).toNat + 32 < (s.reg 18).toNat
  low : (s.reg 18).toNat < 2 ^ 63
  notT : s.reg 17 ≠ 0xDEAD1000
  nil : s.reg 19 ≠ tW
  cnt : ∀ i : Nat, i < 4 → V.O (V.fs + nargsA + i.toUInt64)
  mv : ∀ i : Nat, i < 8 → V.O (V.fs + mvA + i.toUInt64)
  sepC : ∀ i j : Nat, i < 32 → j < 4 → s.reg 17 + i.toUInt64 ≠ V.fs + nargsA + j.toUInt64
  sepM : ∀ i j : Nat, i < 32 → j < 8 → s.reg 17 + i.toUInt64 ≠ V.fs + mvA + j.toUInt64

/-- What the new object and the two words are apart from. -/
def Room.Else (V : Env) (s : S) (x : UInt64) : Prop :=
  (∀ i : Nat, i < 32 → x ≠ s.reg 17 + i.toUInt64) ∧ (∀ i : Nat, i < 4 → x ≠ V.fs + nargsA + i.toUInt64) ∧ ∀ i : Nat, i < 8 → x ≠ V.fs + mvA + i.toUInt64

namespace Sym

/-- The words of a run. -/
def rho (V : Env) (s : S) : Nat → UInt64 := fun i => if i = fsI then V.fs else s.reg i

variable {V : Env} {P : Prog} {B : Act} {K : Nat → Bool}

theorem at_off (a : UInt64) {o n : Nat} (i : Nat) (hi : i < n) (ho : o + n ≤ 32) : a + UInt64.ofNat o + i.toUInt64 = a + (o + i).toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat']; omega

theorem obs_hold (hr : Room V B.s) : ∀ x ∈ addObs, x.holds V (rho V B.s) := by
  have r17 : (E.x 17).ev (rho V B.s) = B.s.reg 17 := rfl
  have r18 : (E.x 18).ev (rho V B.s) = B.s.reg 18 := rfl
  have rfs : (E.x fsI).ev (rho V B.s) = V.fs := rfl
  have h1 := hr.room; have h2 := hr.low
  have O : ∀ o n : Nat, o + n ≤ 32 → ∀ i : Nat, i < n → V.O (B.s.reg 17 + UInt64.ofNat o + i.toUInt64) := fun o n h i hi => by
    rw [at_off _ i hi h]; exact hr.own _ (by omega)
  have C : ∀ o : Nat, o + 8 ≤ 32 → ∀ i j : Nat, i < 8 → j < 4 → B.s.reg 17 + UInt64.ofNat o + i.toUInt64 ≠ V.fs + nargsA + j.toUInt64 := fun o h i j hi hj => by
    rw [at_off _ i hi h]; exact hr.sepC _ _ (by omega) hj
  have D : ∀ o : Nat, o + 8 ≤ 32 → ∀ i j : Nat, i < 8 → j < 8 → B.s.reg 17 + UInt64.ofNat o + i.toUInt64 ≠ V.fs + mvA + j.toUInt64 := fun o h i j hi hj => by
    rw [at_off _ i hi h]; exact hr.sepM _ _ (by omega) hj
  intro x hx
  simp only [addObs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hr.cnt
  · exact hr.mv
  · show (B.s.reg 17 + 32).toNat < 2 ^ 63
    rw [UInt64.toNat_add, show (32 : UInt64).toNat = 32 from rfl]; omega
  · exact h2
  · exact ⟨hr.heap, hr.al⟩
  · exact O 0 32 (by omega)
  · exact O 0 8 (by omega)
  · exact O 16 8 (by omega)
  · exact O 24 8 (by omega)
  · exact C 0 (by omega)
  · exact D 0 (by omega)
  · exact C 16 (by omega)
  · exact D 16 (by omega)
  · exact C 24 (by omega)
  · exact D 24 (by omega)

theorem two_rel (hB : B.hd = B.hd0) (hl : B.stack = []) (h0 : K 0 = false) (h1 : K 1 = false) (h17 : K 17 = false) (h18 : K 18 = false) (h19 : K 19 = false) :
    Rel (rho V B.s) B.s.mem two B K where
  regs := ⟨rfl, fun r e he => by
    have hr : r < 20 := Nat.lt_of_not_le fun h => by rw [List.getElem?_eq_none (by simpa [two] using h)] at he; cases he
    have : ∀ r, r < 20 → ((two.reg)[r]?).join = none ∨ ((r = 0 ∨ r = 1 ∨ r = 17 ∨ r = 18 ∨ r = 19) ∧ ((two.reg)[r]?).join = some (.x r)) := by decide
    obtain h' | ⟨g, h'⟩ := this r hr
    · rw [h'] at he; cases he
    rw [h'] at he; cases he
    rcases g with rfl | rfl | rfl | rfl | rfl
    · exact ⟨h0, rfl⟩
    · exact ⟨h1, rfl⟩
    · exact ⟨h17, rfl⟩
    · exact ⟨h18, rfl⟩
    · exact ⟨h19, rfl⟩⟩
  cc := fun c h => by cases h
  stl := by rw [hl]; rfl
  st := fun i e h => by simp [two] at h
  sl := fun i e h => by cases h
  mem := rfl
  hd := hB

/-- What was not written is as it was. -/
theorem mems_else {ρ : Nat → UInt64} {M : Nat → UInt8} {x : UInt64} : ∀ {l : List W}, (∀ w ∈ l, ∀ i : Nat, i < w.n → x ≠ w.b.ev ρ + w.o + i.toUInt64) → mems ρ M l x.toNat = M x.toNat
  | [], _ => rfl
  | w :: l, h => by
    simp only [mems]
    rw [writeN_other _ _ _ _ _ (Nat.le_of_not_lt fun hlt => h w (List.mem_cons_self ..) _ hlt (by
      show x = _ + UInt64.ofNat _
      rw [UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel]))]
    exact mems_else fun w hw => h w (List.mem_cons_of_mem _ hw)

/-- What the new object is. -/
theorem new_obj (hr : Room V B.s) : isObj (B.s.reg 17 + 9) = true ∧ isCons (B.s.reg 17 + 9) (B.s.reg 19) = false ∧ ((B.s.reg 17 + 9) &&& 0xF) <<< 1 = 18 := by
  have h1 := hr.room; have h2 := hr.low; have h3 := hr.al
  have t : (B.s.reg 17 + 9) &&& 0xF = 9 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (0xF : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_add]
    show ((B.s.reg 17).toNat + 9) % 2 ^ 64 % 2 ^ 4 = 9
    omega
  refine ⟨?_, ?_, by rw [t]; rfl⟩
  · simp only [isObj, t, beq_self_eq_true, Bool.true_and, bne_iff_ne]
    intro e; apply hr.notT
    have := congrArg (· - 9) e
    simpa [UInt64.add_sub_cancel, tWord] using this
  · simp only [isCons, t]; simp

/-- `run` has found a run that makes the bignum with the limbs `lo` and `hi`. -/
theorem big_sound {T : Tbl} {F : List (C × Bool)} {fuel f z : Nat} {lo hi : E} (hT : Has P T) (hF : Facts F (rho V B.s)) (hb : bigB lo hi (run T F fuel f 0 two) = true)
    (htp : tpOf V B.w = V.fs) (hB : B.hd = B.hd0) (hl : B.stack = []) (h0 : K 0 = false) (h1 : K 1 = false) (h17 : K 17 = false) (h18 : K 18 = false) (h19 : K 19 = false)
    (hr : Room V B.s) (hz : addZ ≤ z) (f1 : isFix (lo.ev (rho V B.s))) (f2 : isFix (hi.ev (rho V B.s))) (f3 : 0 ≤ untag (lo.ev (rho V B.s))) :
    ∃ t Kt, Runs V P f 0 z B K (.ret t Kt B.w) ∧ Kt 16 = false ∧ Kt 17 = false ∧ Kt 18 = false ∧ Kt 19 = false ∧
      t.reg 16 = B.s.reg 17 + 9 ∧ IsBig t.mem (t.reg 16) (untag (lo.ev (rho V B.s)) + untag (hi.ev (rho V B.s)) * 2 ^ 62) ∧
      t.reg 17 = B.s.reg 17 + 32 ∧ t.reg 18 = B.s.reg 18 ∧ t.reg 19 = B.s.reg 19 ∧ ∀ x : UInt64, Room.Else V B.s x → t.mem x.toNat = B.s.mem x.toNat := by
  unfold bigB at hb
  split at hb
  · rename_i r obs need hrun
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨r16, r17⟩, r18⟩, r19⟩, w0⟩, w1⟩, w2⟩, hw⟩, ho⟩, hn⟩ := hb
    have hO := obs_hold hr
    have hmem : ∀ {l : List Ob}, l.all (addObs.contains ·) = true → ∀ x ∈ l, x.holds V (rho V B.s) := fun h x hx =>
      hO x (List.contains_iff_mem.mp (List.all_eq_true.mp h x hx))
    obtain ⟨t, Kt, h, hg, hm⟩ := run_sound (M := B.s.mem) hF hT rfl fuel f 0 two B K z r obs need hrun (two_rel hB hl h0 h1 h17 h18 h19) htp (hmem ho) (Nat.le_trans hn hz)
    have L : ∀ {o : UInt64} {v : E}, last r.mem o v = true → read64 t.mem (B.s.reg 17 + o) = v.ev (rho V B.s) := by
      intro o v h
      unfold last at h; split at h
      · rename_i w l e
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        have := rd8 (M := B.s.mem) e (hmem h.2)
        rw [h.1] at this
        rw [hm, ← Mvmproof.readZ_8]; exact this
      · cases h
    obtain ⟨a16, b16⟩ := hg.2 16 _ r16; obtain ⟨a17, b17⟩ := hg.2 17 _ r17; obtain ⟨a18, b18⟩ := hg.2 18 _ r18; obtain ⟨a19, b19⟩ := hg.2 19 _ r19
    have b16 : t.reg 16 = B.s.reg 17 + 9 := b16
    refine ⟨t, Kt, h, a16, a17, a18, a19, b16, ?_, b17, b18, b19, fun x hx => ?_⟩
    · have L0 := L w0; have L1 := L w1; have L2 := L w2
      have e7 : B.s.reg 17 + 9 + 7 = B.s.reg 17 + 16 := by rw [UInt64.add_assoc]; rfl
      have e15 : B.s.reg 17 + 9 + 15 = B.s.reg 17 + 24 := by rw [UInt64.add_assoc]; rfl
      unfold IsBig header
      rw [b16, e7, e15, L1, L2, UInt64.add_sub_cancel]
      refine ⟨(new_obj hr).1, ?_, f1, f2, f3, rfl⟩
      rw [UInt64.add_zero] at L0; exact L0
    · rw [hm]
      refine mems_else fun w hw' i hi => ?_
      have := List.contains_iff_mem.mp (List.all_eq_true.mp hw w hw')
      obtain ⟨x1, x2, x3⟩ := hx
      obtain ⟨b, o, v, n⟩ := w
      have Q : ∀ o n : Nat, o + n ≤ 32 → i < n → x ≠ B.s.reg 17 + UInt64.ofNat o + i.toUInt64 := fun o n h hi => by rw [at_off _ i hi h]; exact x1 _ (by omega)
      simp only [addWr, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Q 0 8 (by omega) hi
      · exact Q 8 8 (by omega) hi
      · exact Q 16 8 (by omega) hi
      · exact Q 24 8 (by omega) hi
      · exact x2 i hi
      · exact x3 i hi
  · cases hb

end Sym
end A64proof
