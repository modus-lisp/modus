import Mvmproof.Cx
import Mvmproof.Proofs.BlkLoop
import Mvmproof.Proofs.Touch

/-!
# A computed run is a run

`run_ok`: from a machine that is as the symbols say (`At`), if what `Cs.run` says must be so is so (`Cn.holds`), the machine goes where it says and is there as it says.
-/
namespace Mvmproof
variable [Gca]

/-! ## The simplified expressions -/

section
variable {ρ : Vl}
@[simp] theorem Ex.w_x (i : Nat) : (Ex.x i).w ρ = ρ.x i := rfl
@[simp] theorem Ex.w_k (c : UInt64) : (Ex.k c).w ρ = c := rfl
@[simp] theorem Ex.w_gs : Ex.gs.w ρ = ρ.z.1 := rfl
@[simp] theorem Ex.w_add (a b : Ex) : (Ex.add a b).w ρ = a.w ρ + b.w ρ := rfl
@[simp] theorem Ex.w_sub (a b : Ex) : (Ex.sub a b).w ρ = a.w ρ - b.w ρ := rfl
@[simp] theorem Ex.w_and (a b : Ex) : (Ex.and a b).w ρ = a.w ρ &&& b.w ρ := rfl
@[simp] theorem Ex.w_or (a b : Ex) : (Ex.or a b).w ρ = a.w ρ ||| b.w ρ := rfl
@[simp] theorem Ex.w_xor (a b : Ex) : (Ex.xor a b).w ρ = a.w ρ ^^^ b.w ρ := rfl
@[simp] theorem Ex.w_shl (a : Ex) (n : Nat) : (Ex.shl a n).w ρ = a.w ρ <<< (UInt64.ofNat n &&& 63) := rfl
@[simp] theorem Ex.w_shr (a : Ex) (n : Nat) : (Ex.shr a n).w ρ = a.w ρ >>> (UInt64.ofNat n &&& 63) := rfl
@[simp] theorem Ex.w_sar (a : Ex) (n : Nat) : (Ex.sar a n).w ρ = Sh.val .sar (a.w ρ) (UInt64.ofNat n) := rfl
@[simp] theorem Ex.w_bts (a i : Ex) : (Ex.bts a i).w ρ = a.w ρ ||| 1 <<< (i.w ρ &&& 63) := rfl
@[simp] theorem Ex.w_ld (m a : Ex) (n : Nat) : (Ex.ld m a n).w ρ = readZ (m.mm ρ) (a.w ρ) n := rfl
@[simp] theorem Ex.mm_mem (i : Nat) : (Ex.mem i).mm ρ = ρ.m i := rfl
@[simp] theorem Ex.mm_wr (m a v : Ex) (n : Nat) : (Ex.wr m a v n).mm ρ = writeN (m.mm ρ) (a.w ρ) (v.w ρ) n := rfl
@[simp] theorem Ex.mm_cp (m d s n : Ex) : (Ex.cp m d s n).mm ρ = movsqUp (m.mm ρ) (d.w ρ) (s.w ρ) (n.w ρ).toNat := rfl
@[simp] theorem Ex.mm_fl (m a v n : Ex) : (Ex.fl m a v n).mm ρ = stosUp (m.mm ρ) (a.w ρ) (v.w ρ) 8 (n.w ρ).toNat := rfl
@[simp] theorem Ex.mm_fb (m a v n : Ex) : (Ex.fb m a v n).mm ρ = stosUp (m.mm ρ) (a.w ρ) (v.w ρ) 1 (n.w ρ).toNat := rfl

@[simp] theorem Ex.w_add' (a b : Ex) : (Ex.add' a b).w ρ = a.w ρ + b.w ρ := by
  unfold Ex.add'
  split
  · rfl
  · split
    · rename_i a c b h; show a.w ρ = a.w ρ + c + b; rw [UInt64.add_assoc, h, UInt64.add_zero]
    · rename_i a c b h; show a.w ρ + (c + b) = a.w ρ + c + b; rw [UInt64.add_assoc]
  · split
    · rename_i h; subst h; exact (UInt64.add_zero _).symm
    · rfl
  · rfl

@[simp] theorem Ex.w_sub' (a b : Ex) : (Ex.sub' a b).w ρ = a.w ρ - b.w ρ := by
  unfold Ex.sub'
  split
  · rename_i b; rw [Ex.w_add']; show a.w ρ + (0 - b) = a.w ρ - b; rw [UInt64.zero_sub, UInt64.sub_eq_add_neg]
  · rfl

@[simp] theorem Ex.w_and' (a b : Ex) : (Ex.and' a b).w ρ = a.w ρ &&& b.w ρ := by unfold Ex.and'; split <;> rfl
@[simp] theorem Ex.w_or' (a b : Ex) : (Ex.or' a b).w ρ = a.w ρ ||| b.w ρ := by unfold Ex.or'; split <;> rfl
@[simp] theorem Ex.w_xor' (a b : Ex) : (Ex.xor' a b).w ρ = a.w ρ ^^^ b.w ρ := by
  unfold Ex.xor'; split
  · rename_i h; subst h; exact UInt64.xor_self.symm
  · split <;> rfl

theorem Qn.now_ok {q : Qn} {b : Bool} (h : q.now = some b) : q.val ρ = b := by
  unfold Qn.now at h
  split at h <;> cases h
  · rfl
  · rfl
  · rfl
  · rfl
  · show decide (_ < (0 : UInt64)) = false; simp
end

/-! ## Memory -/

theorem movsqUp_other {x : UInt64} : ∀ (n : Nat) (m : Nat → UInt8) (d s : UInt64), 8 * n ≤ (x - d).toNat → movsqUp m d s n x.toNat = m x.toNat
  | 0, _, _, _, _ => rfl
  | n + 1, m, d, s, h => by
    have h8 : (x - (d + 8)).toNat = (x - d).toNat - 8 := by
      have := toNat_lt64 x; have := toNat_lt64 d
      simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow] at *; omega
    show movsqUp _ _ _ n _ = _
    rw [movsqUp_other n _ _ _ (by omega), write64_other _ _ _ _ (by omega)]

theorem stos8_other {x v : UInt64} : ∀ (n : Nat) (m : Nat → UInt8) (d : UInt64), 8 * n ≤ (x - d).toNat → stosUp m d v 8 n x.toNat = m x.toNat
  | 0, _, _, _ => rfl
  | n + 1, m, d, h => by
    have h8 : (x - (d + 8)).toNat = (x - d).toNat - 8 := by
      have := toNat_lt64 x; have := toNat_lt64 d
      simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow] at *; omega
    show stosUp _ (d + 8) _ _ n _ = _
    rw [stos8_other n _ _ (by omega), writeN_other _ _ _ _ _ (by omega)]

theorem stos1_other {x v : UInt64} : ∀ (n : Nat) (m : Nat → UInt8) (d : UInt64), n ≤ (x - d).toNat → stosUp m d v 1 n x.toNat = m x.toNat
  | 0, _, _, _ => rfl
  | n + 1, m, d, h => by
    have h8 : (x - (d + 1)).toNat = (x - d).toNat - 1 := by
      have := toNat_lt64 x; have := toNat_lt64 d
      simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow] at *; omega
    show stosUp _ (d + 1) _ _ n _ = _
    rw [stos1_other n _ _ (by omega), writeN_other _ _ _ _ _ (by omega)]

section
variable {sp : UInt64} {cap : Nat}

theorem movsqUp_two : ∀ (n : Nat) {N N' : Nat → UInt8} {d s : UInt64}, (∀ x, Off sp cap x → N x = N' x) →
    (∀ i : Nat, i < 8 * n → Off sp cap (s + i.toUInt64).toNat) → (∀ i : Nat, i < 8 * n → Off sp cap (d + i.toUInt64).toNat) →
    (∀ x, Off sp cap x → movsqUp N d s n x = movsqUp N' d s n x) ∧ ∀ x, ¬ Off sp cap x → movsqUp N d s n x = N x
  | 0, _, _, _, _, h, _, _ => ⟨h, fun _ _ => rfl⟩
  | n + 1, N, N', d, s, h, hs, hd => by
    have e : ∀ (a : UInt64) (i : Nat), a + 8 + i.toUInt64 = a + (8 + i).toUInt64 := fun a i => by
      show a + 8 + UInt64.ofNat i = a + UInt64.ofNat (8 + i)
      rw [UInt64.ofNat_add, UInt64.add_assoc]; rfl
    have r : read64 N s = read64 N' s := read64_agree fun i hi => h _ (hs i (by omega))
    have hd1 : ∀ i : Nat, i < 8 → Off sp cap (d + i.toUInt64).toNat := fun i hi => hd i (by omega)
    obtain ⟨i1, i2⟩ := movsqUp_two n (N := write64 N d (read64 N s)) (N' := write64 N' d (read64 N' s)) (d := d + 8) (s := s + 8)
      (fun x hx => by rw [r]; exact writeN_eq _ _ 8 (h x hx)) (fun i hi => by rw [e]; exact hs _ (by omega)) (fun i hi => by rw [e]; exact hd _ (by omega))
    exact ⟨i1, fun x hx => (i2 x hx).trans (writeN_in (w := 8) _ hd1 hx)⟩
end

/-! ## What must be so -/

variable [Oth]

/-- A byte that may be read: not the stack's, and no other thread writes it. -/
def Ofr (sp : UInt64) (cap y : Nat) : Prop := Off sp cap y ∧ ¬ Oth.D y
/-- A byte that may be written: nor does another read it. -/
def Ofw (sp : UInt64) (cap y : Nat) : Prop := Off sp cap y ∧ Oth.Free y
theorem Ofw.r {sp : UInt64} {cap y : Nat} (h : Ofw sp cap y) : Ofr sp cap y := ⟨h.1, h.2.1⟩

/-- The stack: there is room, and it is nobody else's. -/
structure Fit (sp : UInt64) (cap : Nat) : Prop where
  le : 8 * cap ≤ sp.toNat
  fr : ∀ y, ¬ Off sp cap y → Oth.Free y := by exact fun _ _ => ⟨id, id⟩

def Cn.holds (ρ : Vl) (sp : UInt64) (cap : Nat) : Cn → Prop
  | .q a b => a.val ρ = b
  | .off a n => ∀ i : Nat, i < n → Ofr sp cap (a.w ρ + i.toUInt64).toNat
  | .offw a n => ∀ i : Nat, i < n → Ofw sp cap (a.w ρ + i.toUInt64).toNat
  | .offz a y => (∀ i : Nat, i < 8 → Off sp cap (a.w ρ + i.toUInt64).toNat) ∧ ((∀ i : Nat, i < 8 → ¬ Oth.D (a.w ρ + i.toUInt64).toNat) ∨ Oth.Z (a.w ρ) ∧ y.w ρ ≠ 0 ∧ (y.w ρ).toNat < 4)
  | .offs a n => ∀ i : Nat, i < 8 * (n.w ρ).toNat → Ofw sp cap (a.w ρ + i.toUInt64).toNat
  | .offb a n => ∀ i : Nat, i < (n.w ρ).toNat → Ofw sp cap (a.w ρ + i.toUInt64).toNat
  | .dj a n b m => ∀ i : Nat, i < n → m ≤ (a.w ρ + i.toUInt64 - b.w ρ).toNat
  | .djs a n b m => ∀ i : Nat, i < n → 8 * (m.w ρ).toNat ≤ (a.w ρ + i.toUInt64 - b.w ρ).toNat
  | .djb a n b m => ∀ i : Nat, i < n → (m.w ρ).toNat ≤ (a.w ρ + i.toUInt64 - b.w ρ).toNat

theorem far_ok {c d u : UInt64} (h : Ex.apart.far c d = true) {n : Nat} (hn : n ≤ 8) : ∀ i : Nat, i < n → 8 ≤ (u + c + i.toUInt64 - (u + d)).toNat := by
  intro i hi
  have h := of_decide_eq_true h
  have hi' : i.toUInt64.toNat = i := toU (by omega)
  have := toNat_lt64 u; have := toNat_lt64 c; have := toNat_lt64 d
  simp only [UInt64.toNat_sub, UInt64.toNat_add, Nat.reducePow, hi'] at *; omega

theorem Ex.apart_ok {ρ : Vl} {a b : Ex} (h : a.apart b = true) {n : Nat} (hn : n ≤ 8) : ∀ i : Nat, i < n → 8 ≤ (a.w ρ + i.toUInt64 - b.w ρ).toNat := by
  unfold Ex.apart at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, h⟩ := h; exact far_ok h hn
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, h⟩ := h
    intro i hi; have k := fun u => far_ok (u := u) h hn i hi; simp only [UInt64.add_zero] at k; exact k _
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, h⟩ := h
    intro i hi; have k := fun u => far_ok (u := u) h hn i hi; simp only [UInt64.add_zero] at k; exact k _
  · intro i hi; have := far_ok (u := 0) h hn i hi; rwa [UInt64.zero_add, UInt64.zero_add] at this
  · cases h

theorem Ex.look_wr {a m b v : Ex} {n : Nat} : a.look (.wr m b v 8) n = if a = b ∧ n = 8 then (v, []) else
    ((a.look m n).1, if a.apart b then (a.look m n).2 else .dj a n b 8 :: (a.look m n).2) := rfl
theorem Ex.look_wrN {a m b v : Ex} {n k : Nat} (h : k ≠ 8) : a.look (.wr m b v k) n = (.ld (.wr m b v k) a n, []) := by
  unfold Ex.look; split <;> first | rfl | (rename_i e; injection e; exact absurd ‹_› h) | (rename_i e; cases e)

theorem Ex.look_ok {ρ : Vl} {sp : UInt64} {cap : Nat} {a : Ex} {n : Nat} (hn : n ≤ 8) (m : Ex) (h : ∀ c ∈ (a.look m n).2, c.holds ρ sp cap) :
    readZ (m.mm ρ) (a.w ρ) n = (a.look m n).1.w ρ := by
  induction m with
  | wr m b v k ih =>
    by_cases hk : k = 8
    · subst hk
      rw [Ex.look_wr] at h ⊢
      by_cases c : a = b ∧ n = 8
      · rw [ite_eq_left c]
        obtain ⟨rfl, rfl⟩ := c
        rw [Ex.mm_wr, writeN8, readZ_8, read64_write64]
      · rw [ite_eq_right c] at h ⊢
        have hd : ∀ i : Nat, i < n → 8 ≤ (a.w ρ + i.toUInt64 - b.w ρ).toNat := by
          by_cases e : a.apart b = true
          · exact Ex.apart_ok e hn
          · exact h (.dj a n b 8) (by rw [ite_eq_right e]; exact List.mem_cons_self)
        have hr := ih fun c hc => h c (by dsimp only; split <;> simp [hc])
        dsimp only
        rw [← hr, Ex.mm_wr]
        exact readZ_congr fun i hi => writeN_other _ _ _ _ _ (hd i hi)
    · rw [Ex.look_wrN hk]; rfl
  | cp m d s c ih =>
    have hr := ih fun c hc => h c (by unfold Ex.look; exact List.mem_cons_of_mem _ hc)
    unfold Ex.look at h ⊢
    rw [← hr, Ex.mm_cp]
    exact readZ_congr fun i hi => movsqUp_other _ _ _ _ (h _ List.mem_cons_self i hi)
  | fl m d v c ih =>
    have hr := ih fun c hc => h c (by unfold Ex.look; exact List.mem_cons_of_mem _ hc)
    unfold Ex.look at h ⊢
    rw [← hr, Ex.mm_fl]
    exact readZ_congr fun i hi => stos8_other _ _ _ (h _ List.mem_cons_self i hi)
  | fb m d v c ih =>
    have hr := ih fun c hc => h c (by unfold Ex.look; exact List.mem_cons_of_mem _ hc)
    unfold Ex.look at h ⊢
    rw [← hr, Ex.mm_fb]
    exact readZ_congr fun i hi => stos1_other _ _ _ (h _ List.mem_cons_self i hi)
  | _ => rfl

/-! ## The machine as the symbols say -/

def FgOk (ρ : Vl) (f : Option Fg) (m : X) : Prop := ∀ g, f = some g → ∀ cc q p, g.ask cc = some (q, p) → cc.holds m = (q.val ρ == p)

/-- What this code leaves alone: FS and GS bases, vector registers, the registers from R15 on. -/
abbrev Sgt : Type := UInt64 × UInt64 × (Nat → XV) × (Nat → UInt64)
def Sgs (m : X) : Sgt := (m.fs, m.gs, m.xmm, fun p => m.reg (p + 15))
/-- The first three. -/
def Sg3 (m : X) : UInt64 × UInt64 × (Nat → XV) := (m.fs, m.gs, m.xmm)

theorem Sgs.upd {m m' : X} (h : Sg3 m' = Sg3 m) (hr : ∀ p, 15 ≤ p → m'.reg p = m.reg p) : Sgs m' = Sgs m := by
  unfold Sg3 at h; injection h with h1 h; injection h with h2 h3
  unfold Sgs; rw [h1, h2, h3, funext fun p => hr (p + 15) (by omega)]

/-- R15 and up are not among the registers written. -/
macro "up15" : tactic => `(tactic| (intro p hp; first | rfl | (simp only [upd]; repeat rw [ite_eq_right (by omega)])))

structure CxAt (ρ : Vl) (sp : UInt64) (cap : Nat) (s : Cs) (m : X) : Prop where
  stk : Stk sp (s.m.mm ρ) cap (s.st.map (·.w ρ)) m
  reg : ∀ p, p < 16 → p ≠ 4 → m.reg p = (s.g p).w ρ
  len : s.r.length = 16
  fl : FgOk ρ s.fl m
  fs : Sgs m = (ρ.x 41, ρ.z)

section
variable {ρ : Vl} {sp : UInt64} {cap : Nat} {s : Cs} {m m' : X}

theorem FgOk.none : FgOk ρ none m := nofun
theorem FgOk.same {f : Option Fg} (h : FgOk ρ f m) (e : Fl m' = Fl m) : FgOk ρ f m' := fun g hg cc q p ha => by
  rw [← h g hg cc q p ha]
  unfold Fl at e; injection e with e1 e; injection e with e2 e; injection e with e3 e4
  unfold Cc.holds; rw [e1, e2, e3, e4]

theorem fg_cmp {a b : Ex} (e : Fl m = Alu.flags .cmp (a.w ρ) (b.w ρ)) : FgOk ρ (some (.cmp a b)) m := by
  intro g hg cc q p ha
  cases hg
  unfold Fl at e; injection e with e1 e; injection e with e2 e; injection e with e3 e4
  have z : (a.w ρ - b.w ρ == 0) = (a.w ρ == b.w ρ) := by
    by_cases h : a.w ρ = b.w ρ
    · rw [h]; simp
    · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne]; exact fun c => h (by rw [← UInt64.sub_add_cancel (a.w ρ) (b.w ρ), c, UInt64.zero_add])
  have le : decide (a.w ρ ≤ b.w ρ) = (decide (a.w ρ < b.w ρ) || (a.w ρ == b.w ρ)) := by
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]; omega
  have sl : (m.sf != m.of) = slt (a.w ρ) (b.w ρ) := by rw [e2, e4]; exact (cmp_flags _ _).2
  have sr : slt (b.w ρ) (a.w ρ) = !((a.w ρ == b.w ρ) || slt (a.w ρ) (b.w ρ)) := by
    rw [slt_toNat, slt_toNat, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, decide_eq_false_iff_not]
    have := (a.w ρ).toNat_lt; have := (b.w ρ).toNat_lt
    split <;> split <;> omega
  have se : (m.sf == m.of) = !slt (a.w ρ) (b.w ρ) := by rw [← sl]; cases m.sf <;> cases m.of <;> rfl
  cases cc <;> simp only [Fg.ask, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha <;> obtain ⟨rfl, rfl⟩ := ha <;>
    simp only [Cc.holds, Qn.val, e1, e3, z, le, sl, se, sr] <;> cases decide (a.w ρ < b.w ρ) <;> cases (a.w ρ == b.w ρ) <;> cases slt (a.w ρ) (b.w ρ) <;> rfl

theorem fg_res {a : Ex} (e : m.zf = (a.w ρ == 0)) : FgOk ρ (some (.res a)) m := by
  intro g hg cc q p ha
  cases hg
  cases cc <;> simp only [Fg.ask, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha <;> obtain ⟨rfl, rfl⟩ := ha <;>
    simp only [Cc.holds, Qn.val, e, Ex.w_k] <;> cases (a.w ρ == 0) <;> rfl

theorem fg_bit {a i : Ex} (e : m.cf = ((a.w ρ >>> (i.w ρ &&& 63)) &&& 1 == 1)) : FgOk ρ (some (.bit a i)) m := by
  intro g hg cc q p ha
  cases hg
  cases cc <;> simp only [Fg.ask, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha <;> obtain ⟨rfl, rfl⟩ := ha <;>
    simp only [Cc.holds, Qn.val, e] <;> cases ((a.w ρ >>> (i.w ρ &&& 63)) &&& 1 == 1) <;> rfl

theorem g_set {s : Cs} (hl : s.r.length = 16) {d p : Nat} (hd : d < 16) (e : Ex) : (s.set d e).g p = if p = d then e else s.g p := by
  unfold Cs.set Cs.g
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : p = d
  · subst h; simp [hl, hd]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

namespace CxAt

theorem rg (H : CxAt ρ sp cap s m) {d : Nat} (h : Rg d) : m.reg d = (s.g d).w ρ := H.reg d (Nat.lt_succ_of_lt h.1) h.2

theorem flags (H : CxAt ρ sp cap s m) {f : Option Fg} (hr : m'.reg = m.reg) (hm : m'.mem = m.mem) (hs : Sg3 m' = Sg3 m) (hf : FgOk ρ f m') :
    CxAt ρ sp cap { s with fl := f } m' :=
  ⟨H.stk.reg (by rw [hr]) hm, fun p h1 h2 => by rw [hr]; exact H.reg p h1 h2, H.len, hf, (Sgs.upd hs fun _ _ => by rw [hr]).trans H.fs⟩

theorem setF (H : CxAt ρ sp cap s m) {f : Option Fg} {d : Nat} {e : Ex} (hd : Rg d) (hr : m'.reg = upd m.reg d (e.w ρ)) (hm : m'.mem = m.mem) (hs : Sg3 m' = Sg3 m)
    (hf : FgOk ρ f m') : CxAt ρ sp cap { s.set d e with fl := f } m' :=
  ⟨H.stk.reg (by rw [hr, upd_ne (Ne.symm hd.2)]) hm, fun p h1 h2 => by
    show _ = ((s.set d e).g p).w ρ
    rw [hr, g_set H.len (by have := hd.1; omega)]; simp only [upd]; split
    · rfl
    · exact H.reg p h1 h2, by show (s.r.set d e).length = 16; rw [List.length_set]; exact H.len, hf, (Sgs.upd hs fun p hp => by rw [hr]; have := hd.1; exact upd_ne (by omega) _).trans H.fs⟩

theorem set (H : CxAt ρ sp cap s m) {d : Nat} {e : Ex} (hd : Rg d) (hr : m'.reg = upd m.reg d (e.w ρ)) (hm : m'.mem = m.mem) (hs : Sg3 m' = Sg3 m)
    (hf : Fl m' = Fl m) : CxAt ρ sp cap (s.set d e) m' := H.setF (f := s.fl) hd hr hm hs (H.fl.same hf)

theorem wr (H : CxAt ρ sp cap s m) (hc : 8 * cap ≤ sp.toNat) {f : Option Fg} {a v : Ex} (ho : ∀ i : Nat, i < 8 → Off sp cap (a.w ρ + i.toUInt64).toNat)
    (hr : m'.reg = m.reg) (hm : m'.mem = write64 m.mem (a.w ρ) (v.w ρ)) (hs : Sg3 m' = Sg3 m) (hf : FgOk ρ f m') :
    CxAt ρ sp cap { s with m := .wr s.m a v 8, fl := f } m' :=
  ⟨H.stk.write hc (by rw [hr]) ho hm, fun p h1 h2 => by rw [hr]; exact H.reg p h1 h2, H.len, hf, (Sgs.upd hs fun _ _ => by rw [hr]).trans H.fs⟩

theorem rd (H : CxAt ρ sp cap s m) {a : Ex} {n : Nat} (hn : n ≤ 8) (ho : ∀ i : Nat, i < n → Off sp cap (a.w ρ + i.toUInt64).toNat)
    (h : ∀ c ∈ (a.look s.m n).2, c.holds ρ sp cap) : readZ m.mem (a.w ρ) n = (a.look s.m n).1.w ρ :=
  (Stk.readZ H.stk ho).trans (Ex.look_ok hn _ h)

theorem rd8 (H : CxAt ρ sp cap s m) {a : Ex} (ho : ∀ i : Nat, i < 8 → Off sp cap (a.w ρ + i.toUInt64).toNat)
    (h : ∀ c ∈ (a.look s.m).2, c.holds ρ sp cap) : read64 m.mem (a.w ρ) = (a.look s.m).1.w ρ := by
  rw [← readZ_8]; exact H.rd (Nat.le_refl _) ho h

theorem ea (H : CxAt ρ sp cap s m) {a : Mo} {e : Ex} (h : a.ex s = some e) : a.ea m = e.w ρ := by
  unfold Mo.ex at h
  split at h
  · cases h
  · rename_i hb
    have hb := Classical.not_not.mp hb
    obtain ⟨b, i, d, f⟩ := a
    dsimp only at hb h
    injection h with h; subst h
    have k6 : ∀ n, n < 64 → UInt64.ofNat n = UInt64.ofNat n &&& 63 := by decide
    have fin : ∀ (x : UInt64) (y : Ex), x = y.w ρ → (if f then m.fs else 0) + (x + d) = (if f then Ex.add' (.x 41) (y.add' (.k d)) else y.add' (.k d)).w ρ := by
      intro x y e; subst e
      cases f <;> simp [show m.fs = ρ.x 41 from congrArg Prod.fst H.fs]
    refine fin _ _ ?_
    cases b with
    | none =>
      cases i with
      | none => exact UInt64.add_zero _
      | some p =>
        have q := of_decide_eq_true hb.2
        show 0 + m.reg p.1 <<< UInt64.ofNat p.2 = (Ex.add' (.k 0) (.shl (s.g p.1) p.2)).w ρ
        rw [Ex.w_add', Ex.w_shl, H.rg q.1, ← k6 _ q.2]; rfl
    | some b =>
      have qb := of_decide_eq_true hb.1
      cases i with
      | none => exact (UInt64.add_zero _).trans (H.rg qb)
      | some p =>
        have q := of_decide_eq_true hb.2
        show m.reg b + m.reg p.1 <<< UInt64.ofNat p.2 = (Ex.add' (s.g b) (.shl (s.g p.1) p.2)).w ρ
        rw [Ex.w_add', Ex.w_shl, H.rg q.1, H.rg qb, ← k6 _ q.2]
end CxAt
end
end Mvmproof
