import A64proof.Proofs.Dec
import A64proof.Proofs.Word
import Mvmproof.Proofs.Mem

/-!
# Code segments

`Seg c R`: wherever the words `c` sit in the code, a state at the first runs, in some number of
steps, to the word after the last, and `R` holds between the two states.  Composed with
`Seg.seq`; one instruction is `seg_one` (from its decode lemma).
-/

namespace A64proof
open Mvmproof

def Seg (c : List UInt32) (R : A → A → Prop) : Prop :=
  ∀ (code : List UInt32) (base i : Nat) (m : A), m.pc.toNat = base + 4 * i →
    base + 4 * (i + c.length) < 2 ^ 64 → c <+: code.drop i →
    ∃ n m', run code base n m = some m' ∧ m'.pc.toNat = base + 4 * (i + c.length) ∧ R m m'

theorem mstep_none {code : List UInt32} {base : Nat} {m : A} {w : UInt32} (hf : fetch code base m.pc.toNat = some w) (hd : decode w.toNat = none)
    (h : w ≠ wBr17 ∨ fetch code base (m.pc.toNat - 4) ≠ some wLit17) : mstep code base m = none := by
  unfold mstep; rw [hf]; simp only [hd]; rw [if_neg fun x => h.elim (· x.1) (· x.2)]

theorem mstep_cases {code : List UInt32} {base : Nat} {m m' : A} (h : mstep code base m = some m') : (∃ i, m' = exec i m) ∨ m' = { m with pc := m.reg 17 } := by
  unfold mstep at h
  split at h
  · cases h
  · split at h
    · cases h; exact .inl ⟨_, rfl⟩
    · split at h
      · cases h; exact .inr rfl
      · cases h

theorem run_add (code : List UInt32) (base : Nat) (a b : Nat) (m : A) :
    run code base (a + b) m = (run code base a m).bind (run code base b) := by
  induction a generalizing m with
  | zero => simp [run]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [run]
    cases mstep code base m with
    | none => rfl
    | some m1 => simp only [Option.bind_some]; exact ih m1

theorem Seg.mono {c : List UInt32} {R Q : A → A → Prop} (h : Seg c R) (hq : ∀ m m', R m m' → Q m m') :
    Seg c Q := fun code base i m hp hb hc => by
  obtain ⟨n, m', hr, hp', hR⟩ := h code base i m hp hb hc
  exact ⟨n, m', hr, hp', hq _ _ hR⟩

theorem seg_nil : Seg [] (fun m m' => m' = m) := fun code base i m hp _ _ =>
  ⟨0, m, rfl, by simpa using hp, rfl⟩

theorem Seg.seq {c1 c2 : List UInt32} {R1 R2 : A → A → Prop} (h1 : Seg c1 R1) (h2 : Seg c2 R2) :
    Seg (c1 ++ c2) (fun m m'' => ∃ m', R1 m m' ∧ R2 m' m'') := fun code base i m hp hb hc => by
  simp only [List.length_append] at hb ⊢
  have hc1 : c1 <+: code.drop i := (List.prefix_append c1 c2).trans hc
  obtain ⟨n1, m1, hr1, hp1, hR1⟩ := h1 code base i m hp (by omega) hc1
  have hc2 : c2 <+: code.drop (i + c1.length) := by
    obtain ⟨t, ht⟩ := hc
    refine ⟨t, ?_⟩
    rw [← List.drop_drop, ← ht, List.append_assoc, List.drop_left]
  obtain ⟨n2, m2, hr2, hp2, hR2⟩ := h2 code base (i + c1.length) m1 hp1 (by omega) hc2
  refine ⟨n1 + n2, m2, ?_, by rw [hp2]; omega, m1, hR1, hR2⟩
  rw [run_add, hr1]; exact hr2

/-- One instruction that falls through. -/
theorem seg_one {w : UInt32} {i : I} (hd : decode w.toNat = some i)
    (hpc : ∀ m, (exec i m).pc = m.pc + 4) : Seg [w] (fun m m' => m' = exec i m) := by
  intro code base j m hp hb hc
  have hw : code[j]? = some w := by
    obtain ⟨t, ht⟩ := hc
    have := congrArg (·[0]?) ht
    simp only [List.cons_append, List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero] at this
    exact this.symm
  have hf : fetch code base m.pc.toNat = some w := by
    unfold fetch; rw [if_pos (by omega)]
    rw [show (m.pc.toNat - base) / 4 = j by omega]; exact hw
  refine ⟨1, exec i m, ?_, ?_, rfl⟩
  · simp only [run, mstep, hf]
    simp [hd]
  · rw [hpc, toNat_add]; simp only [List.length_singleton, UInt64.reduceToNat] at hb ⊢; omega

/-! ## The PC after an instruction that is not a branch -/

theorem exec_pc_of {i : I} (hb : i.isBr = false) (m : A) : (exec i m).pc = m.pc + 4 := by
  cases i with
  | b off => cases hb
  | bcond c off => cases hb
  | cbz t off => cases hb
  | cbnz t off => cases hb
  | cbzw t off => cases hb
  | cbnzw t off => cases hb
  | bl off => cases hb
  | ret n => cases hb
  | brr n => cases hb
  | blr n => cases hb
  | ldp t t2 n off => simp only [exec, A.wz]; split <;> split <;> rfl
  | stpPre t t2 n off => simp only [exec, A.ws]; split <;> rfl
  | ldpPost t t2 n off => simp only [exec, A.wz, A.ws]; split <;> split <;> split <;> rfl
  | ldx sz t n pre off => simp only [exec, A.wz, A.ws]; split <;> split <;> rfl
  | stx sz t n pre off => simp only [exec, A.ws]; split <;> rfl
  | stpPost t t2 n off => simp only [exec, A.ws]; split <;> rfl
  | addsub sub s d n o =>
    simp only [exec]; cases o <;> cases s <;> simp only [A.ws, A.wz, A.setNZCV] <;> split <;> rfl
  | logic op d n o =>
    simp only [exec]; cases op <;> cases o <;> simp only [A.ws, A.wz, A.setNZCV] <;> split <;> rfl
  | _ => simp only [exec, A.wz] <;> (try split) <;> (try rfl)

/-! ## The thread's register stays -/

theorem exec_tp (i : I) (m : A) : (exec i m).tp = m.tp := by
  cases i with
  | b off => rfl
  | bl off => rfl
  | ret n => rfl
  | brr n => rfl
  | blr n => rfl
  | bcond c off => simp only [exec]; split <;> rfl
  | cbz t off => simp only [exec]; split <;> rfl
  | cbnz t off => simp only [exec]; split <;> rfl
  | cbzw t off => simp only [exec]; split <;> rfl
  | cbnzw t off => simp only [exec]; split <;> rfl
  | ldp t t2 n off => simp only [exec, A.wz]; split <;> split <;> rfl
  | stpPre t t2 n off => simp only [exec, A.ws]; split <;> rfl
  | ldpPost t t2 n off => simp only [exec, A.wz, A.ws]; split <;> split <;> split <;> rfl
  | ldx sz t n pre off => simp only [exec, A.wz, A.ws]; split <;> split <;> rfl
  | stx sz t n pre off => simp only [exec, A.ws]; split <;> rfl
  | stpPost t t2 n off => simp only [exec, A.ws]; split <;> rfl
  | addsub sub s d n o =>
    simp only [exec]; cases o <;> cases s <;> simp only [A.ws, A.wz, A.setNZCV] <;> split <;> rfl
  | logic op d n o =>
    simp only [exec]; cases op <;> cases o <;> simp only [A.ws, A.wz, A.setNZCV] <;> split <;> rfl
  | _ => simp only [exec, A.wz] <;> (try split) <;> (try rfl)

theorem run_tp {code : List UInt32} {base : Nat} : ∀ {n : Nat} {m m' : A}, run code base n m = some m' → m'.tp = m.tp
  | 0, m, m', h => by simp only [run, Option.some.injEq] at h; rw [h]
  | n + 1, m, m', h => by
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨m1, h1, h2⟩ := h
    rw [run_tp h2]
    rcases mstep_cases h1 with ⟨i, rfl⟩ | rfl
    · exact exec_tp i m
    · rfl

/-! ## And the V registers -/

theorem exec_q (i : I) (m : A) : (exec i m).q = m.q := by
  cases i with
  | b off => rfl
  | bl off => rfl
  | ret n => rfl
  | brr n => rfl
  | blr n => rfl
  | bcond c off => simp only [exec]; split <;> rfl
  | cbz t off => simp only [exec]; split <;> rfl
  | cbnz t off => simp only [exec]; split <;> rfl
  | cbzw t off => simp only [exec]; split <;> rfl
  | cbnzw t off => simp only [exec]; split <;> rfl
  | ldp t t2 n off => simp only [exec, A.wz]; split <;> split <;> rfl
  | stpPre t t2 n off => simp only [exec, A.ws]; split <;> rfl
  | ldpPost t t2 n off => simp only [exec, A.wz, A.ws]; split <;> split <;> split <;> rfl
  | ldx sz t n pre off => simp only [exec, A.wz, A.ws]; split <;> split <;> rfl
  | stx sz t n pre off => simp only [exec, A.ws]; split <;> rfl
  | stpPost t t2 n off => simp only [exec, A.ws]; split <;> rfl
  | addsub sub s d n o =>
    simp only [exec]; cases o <;> cases s <;> simp only [A.ws, A.wz, A.setNZCV] <;> split <;> rfl
  | logic op d n o =>
    simp only [exec]; cases op <;> cases o <;> simp only [A.ws, A.wz, A.setNZCV] <;> split <;> rfl
  | _ => simp only [exec, A.wz] <;> (try split) <;> (try rfl)

theorem run_q {code : List UInt32} {base : Nat} : ∀ {n : Nat} {m m' : A}, run code base n m = some m' → m'.q = m.q
  | 0, m, m', h => by simp only [run, Option.some.injEq] at h; rw [h]
  | n + 1, m, m', h => by
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨m1, h1, h2⟩ := h
    rw [run_q h2]
    rcases mstep_cases h1 with ⟨i, rfl⟩ | rfl
    · exact exec_q i m
    · rfl

/-- A segment keeps it. -/
theorem Seg.tp {c : List UInt32} {R : A → A → Prop} (h : Seg c R) : Seg c (fun m m' => R m m' ∧ m'.tp = m.tp) :=
  fun code base i m hp hb hc => by
    obtain ⟨n, m', hr, hp', hR⟩ := h code base i m hp hb hc
    exact ⟨n, m', hr, hp', hR, run_tp hr⟩

theorem Seg.tq {c : List UInt32} {R : A → A → Prop} (h : Seg c R) : Seg c (fun m m' => R m m' ∧ m'.tp = m.tp ∧ m'.q = m.q) :=
  fun code base i m hp hb hc => by
    obtain ⟨n, m', hr, hp', hR⟩ := h code base i m hp hb hc
    exact ⟨n, m', hr, hp', hR, run_tp hr, run_q hr⟩

end A64proof
