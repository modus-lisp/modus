import Mvmproof.Proofs.Blk
import Mvmproof.Proofs.FpBox

/-!
# The block operations' operands

They are pushed through RAX (`stageB`), so that no operand is read after its register was used.
-/
namespace Mvmproof

section
variable {sp : UInt64} {M : Nat → UInt8} {cap : Nat} {st : List UInt64} {m m' m0 : X}

/-- The word at depth `xs.length` written over. -/
theorem Words.setAt {M : Nat → UInt8} {sp y w : UInt64} : ∀ {xs ys : List UInt64}, 8 * (xs.length + ys.length + 1) ≤ sp.toNat →
    Words M sp (xs ++ y :: ys) → Words (write64 M (sp - UInt64.ofNat (8 * (ys.length + 1))) w) sp (xs ++ w :: ys)
  | [], ys, hl, h => by
    have := toNat_lt64 sp
    have e := down_toNat (sp := sp) (n := 8 * (ys.length + 1)) (by simp only [List.length_nil] at hl; omega)
    simp only [List.length_nil] at hl
    refine ⟨read64_write64 _ _ _, Words.congr (by omega) (fun a h1 h2 => ?_) h.2⟩
    exact wr_byte _ _ (by omega) (by omega)
  | x :: xs, ys, hl, h => by
    have := toNat_lt64 sp
    simp only [List.length_cons] at hl
    have e := down_toNat (sp := sp) (n := 8 * (ys.length + 1)) (by omega)
    have e2 := down_toNat (sp := sp) (n := 8 * ((xs ++ y :: ys).length + 1)) (by simp only [List.length_append, List.length_cons]; omega)
    have e4 : (xs ++ y :: ys).length = xs.length + (ys.length + 1) := by simp only [List.length_append, List.length_cons]
    refine ⟨?_, Words.setAt (by omega) h.2⟩
    have e3 : (xs ++ w :: ys).length = (xs ++ y :: ys).length := by simp only [List.length_append, List.length_cons]
    show read64 _ (sp - UInt64.ofNat (8 * ((xs ++ w :: ys).length + 1))) = x
    rw [e3, rd_other _ _ (by omega) (by omega) (by omega)]; exact h.1

theorem SAt.setAt {R : Nat → UInt64} {xs ys : List UInt64} {y w : UInt64} (hc : 8 * cap ≤ sp.toNat) (h : SAt sp M cap (R, xs ++ y :: ys) m)
    (hr : m'.reg = m.reg) (hm : m'.mem = write64 m.mem (m.reg 4 + UInt64.ofNat (8 * xs.length)) w) :
    SAt sp M cap (R, xs ++ w :: ys) m' := by
  have hl := h.len
  have hsp := h.rsp
  have := toNat_lt64 sp
  simp only [List.length_append, List.length_cons] at hl hsp
  have ea : m.reg 4 + UInt64.ofNat (8 * xs.length) = sp - UInt64.ofNat (8 * (ys.length + 1)) := by
    rw [hsp]; apply u64_eq
    rw [UInt64.toNat_add, down_toNat (by omega), down_toNat (by omega), UInt64.toNat_ofNat']
    omega
  rw [ea] at hm
  have e := down_toNat (sp := sp) (n := 8 * (ys.length + 1)) (by omega)
  refine ⟨fun p hp => by rw [hr]; exact h.regs p hp, by simp only [List.length_append, List.length_cons]; rw [hr]; exact hsp,
    by rw [hm]; exact Words.setAt (by omega) h.words, by simp only [List.length_append, List.length_cons]; exact hl, fun a ha => ?_⟩
  rw [hm, wr_byte _ _ (by omega) (by omega)]; exact h.oth a ha

/-- A vreg reads the same while the registers but RAX, and memory from RSP up, are the start's. -/
theorem SAt.vget0 {a : UInt64} (h : SAt (m0.reg 4) m0.mem cap (upd m0.reg 0 a, st) m) (hs : SlotsUp m0) {v : Nat} (hv : okReg v)
    (ha : a = m0.reg 0 ∨ v ≠ 16) : vget m v = vget m0 v := by
  cases hp : phys v with
  | some p =>
    rw [vget_phys hp, vget_phys hp, h.regs p (phys_ne hp).1]
    by_cases h0 : p = 0
    · subst h0
      rcases ha with rfl | h16
      · dsimp only; rw [upd_eq]
      · exact absurd (phys_zero hp) h16
    · exact upd_ne h0 _
  | none =>
    obtain ⟨h1, h2⟩ := hs v (phys_none hv hp)
    rw [vget_spill hp, vget_spill hp, vslot_regs (m := m0) (m' := m) (by rw [h.regs 5 (by decide)]; dsimp only; rw [upd_ne (by decide)])]
    exact rd_congr h2 fun x hx _ => h.oth x (.inr (by omega))

theorem push0_h (hc : 8 * cap ≤ sp.toNat) {R : Nat → UInt64} (hl : st.length < cap) : Hoare (ePush 0) (SAt sp M cap (R, st)) (SAt sp M cap (R, R 0 :: st)) :=
  sl_hoare (is := [.push 0]) (show Dec [0x50] _ from .cons 1 (by decide) (fun _ _ => rfl) .nil) hc (by simp [slRun, slStep, hl])

/-- A vreg to RAX. -/
theorem load0_h (hs : SlotsUp m0) {v : Nat} (hv : okReg v) {a : UInt64} (ha : a = m0.reg 0 ∨ v ≠ 16) :
    Hoare (loadV v 0) (SAt (m0.reg 4) m0.mem cap (upd m0.reg 0 a, st)) (SAt (m0.reg 4) m0.mem cap (upd m0.reg 0 (vget m0 v), st)) :=
  (seg_loadV (v := v) (by decide : (0 : Nat) < 16)).hoare fun m m' h ⟨r, e, _⟩ => by
    rw [h.vget0 hs hv ha] at r
    refine ⟨fun p hp => ?_, by rw [r, upd_ne (by decide)]; exact h.rsp, by rw [e]; exact h.words, h.len, by rw [e]; exact h.oth⟩
    rw [r]; simp only [upd]; split
    · rfl
    · rename_i h0; rw [h.regs p hp]; exact upd_ne h0 _

theorem stage_plain (hc : 8 * cap ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) : ∀ {vs : List Nat} {st : List UInt64} {a : UInt64}, (∀ v ∈ vs, okReg v) →
    st.length + vs.length ≤ cap → (a = m0.reg 0 ∧ vrLate vs = false ∨ ∀ v ∈ vs, v ≠ 16) →
    Hoare (vs.flatMap fun v => loadV v 0 ++ ePush 0) (SAt (m0.reg 4) m0.mem cap (upd m0.reg 0 a, st))
      (fun m => ∃ b, SAt (m0.reg 4) m0.mem cap (upd m0.reg 0 b, (vs.map (vget m0)).reverse ++ st) m)
  | [], _, a, _, _, _ => Hoare.nil.conseq (fun _ h => h) fun _ h => ⟨a, h⟩
  | v :: vs, st, a, hv, hl, ha => by
    simp only [List.length_cons] at hl
    have ha' : a = m0.reg 0 ∨ v ≠ 16 := ha.imp And.left fun h => h v List.mem_cons_self
    have next : vget m0 v = m0.reg 0 ∧ vrLate vs = false ∨ ∀ u ∈ vs, u ≠ 16 := by
      rcases ha with ⟨_, h⟩ | h
      · unfold vrLate at h
        split at h
        · rename_i e; subst e; exact .inl ⟨rfl, h⟩
        · exact .inr fun u hu e => by rw [List.any_eq_false] at h; exact h u hu (by simp [e])
      · exact .inr fun u hu => h u (List.mem_cons_of_mem _ hu)
    have ih := stage_plain hc hs (vs := vs) (st := vget m0 v :: st) (fun u hu => hv u (List.mem_cons_of_mem _ hu)) (by simp only [List.length_cons]; omega) next
    rw [List.flatMap_cons]
    refine (((load0_h hs (hv v List.mem_cons_self) ha').seq (push0_h hc (by omega))).seq ih).conseq (fun _ h => h) fun m ⟨b, h⟩ => ⟨b, ?_⟩
    rw [List.map_cons, List.reverse_cons, List.append_assoc]
    exact h

theorem pushN_h (hc : 8 * cap ≤ sp.toNat) {R : Nat → UInt64} : ∀ {vs : List Nat} {st : List UInt64}, st.length + vs.length ≤ cap →
    Hoare (vs.flatMap fun _ => ePush 0) (SAt sp M cap (R, st)) (SAt sp M cap (R, List.replicate vs.length (R 0) ++ st))
  | [], _, _ => Hoare.nil
  | _ :: vs, st, hl => by
    simp only [List.length_cons] at hl
    rw [List.flatMap_cons]
    refine ((push0_h hc (by omega)).seq (pushN_h hc (vs := vs) (by simp only [List.length_cons]; omega))).conseq (fun _ h => h) fun m h => ?_
    rw [List.length_cons, List.replicate_succ', List.append_assoc]; exact h

theorem disp8 : ∀ k, k < 16 → sx8 (UInt8.ofNat (8 * k)) = UInt64.ofNat (8 * k) := by decide

theorem slots_h (hc : 8 * cap ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) : ∀ {vs : List Nat} {D : List UInt64} {a : UInt64}, (∀ v ∈ vs, okReg v) →
    vs.length ≤ 16 → 
    Hoare (slotsT vs) (SAt (m0.reg 4) m0.mem cap (upd m0.reg 0 a, List.replicate vs.length (m0.reg 0) ++ D))
      (fun m => ∃ b, SAt (m0.reg 4) m0.mem cap (upd m0.reg 0 b, (vs.map (vget m0)).reverse ++ D) m)
  | [], _, a, _, _ => Hoare.nil.conseq (fun _ h => h) fun _ h => ⟨a, h⟩
  | v :: vs, D, a, hv, hl => by
    simp only [List.length_cons] at hl
    have ih := fun (a : UInt64) => slots_h hc hs (vs := vs) (D := vget m0 v :: D) (a := a) (fun u hu => hv u (List.mem_cons_of_mem _ hu)) (by omega)
    have fin : ∀ m, (∃ b, SAt (m0.reg 4) m0.mem cap (upd m0.reg 0 b, (vs.map (vget m0)).reverse ++ (vget m0 v :: D)) m) →
        ∃ b, SAt (m0.reg 4) m0.mem cap (upd m0.reg 0 b, ((v :: vs).map (vget m0)).reverse ++ D) m := fun m ⟨b, h⟩ => ⟨b, by
      rw [List.map_cons, List.reverse_cons, List.append_assoc]; exact h⟩
    rw [List.length_cons, List.replicate_succ', List.append_assoc]
    unfold slotsT
    by_cases h16 : v = 16
    · subst h16
      rw [if_pos rfl]
      exact (Hoare.nil.seq (ih a)).conseq (fun _ h => h) fin
    · rw [if_neg h16]
      refine (((load0_h hs (hv v List.mem_cons_self) (.inr h16)).seq (Seg.hoare (R := fun m m' => m'.reg = m.reg ∧
        m'.mem = write64 m.mem (m.reg 4 + UInt64.ofNat (8 * vs.length)) (m.reg 0)) ?_ ?_)).seq (ih (vget m0 v))).conseq (fun _ h => h) fin
      · split
        · rename_i e; subst e
          exact Seg.oneX (i := .store 4 0 0) (fun _ _ => rfl) (fun _ => ⟨_, .store⟩) (fun _ _ hx => by cases hx; rfl)
            fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩
        · refine Seg.oneX (i := .store 4 (sx8 (UInt8.ofNat (8 * vs.length))) 0) (fun _ _ => rfl) (fun _ => ⟨_, .store⟩) (fun _ _ hx => by cases hx; rfl)
            fun _ _ hx => ?_
          cases hx
          exact ⟨rfl, by rw [disp8 _ (by omega)]⟩
      · intro m m' h ⟨r, e⟩
        have h0 : m.reg 0 = vget m0 v := (h.regs 0 (by decide)).trans (by dsimp only; rw [upd_eq])
        rw [h0] at e
        exact h.setAt hc r (by rw [List.length_replicate]; exact e)

/-- The operands on the stack, the last on top. -/
theorem stage_h (hc : 8 * cap ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) {vs : List Nat} {st : List UInt64} (hv : ∀ v ∈ vs, okReg v)
    (hl : st.length + vs.length ≤ cap) (h16 : vs.length ≤ 16) :
    Hoare (stageB vs) (SAt (m0.reg 4) m0.mem cap (m0.reg, st))
      (fun m => ∃ b, SAt (m0.reg 4) m0.mem cap (upd m0.reg 0 b, (vs.map (vget m0)).reverse ++ st) m) := by
  have e : ∀ st m, SAt (m0.reg 4) m0.mem cap (m0.reg, st) m → SAt (m0.reg 4) m0.mem cap (upd m0.reg 0 (m0.reg 0), st) m := fun st m h =>
    h.regEq fun p _ => by simp only [upd]; split <;> first | rfl | (rename_i h; rw [h])
  unfold stageB
  split
  · exact ((pushN_h hc hl).seq ((slots_h hc hs hv h16).conseq (e _) fun _ h => h))
  · rename_i h
    exact (stage_plain hc hs hv hl (.inl ⟨rfl, by simpa using h⟩)).conseq (e _) fun _ h => h
end

end Mvmproof
