import Shim.Proof.C.HCls

/-!
# C: the records of the shim's loads, by the instruction's form

For each form of load the shim has, what its step adds to the record: the bytes it loads (and stores).  With these, a load's
bytes being private is a fact about addresses (`ldp_range`).
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false
set_option linter.unusedSimpArgs false

def ldAt (A : UInt64) (n : Nat) : List Keyproof.Acc := (List.range n).map fun i => ⟨A + .ofNat i, false, 0⟩

theorem ldAt_load {A : UInt64} {n : Nat} {x : Keyproof.Acc} (hx : x ∈ ldAt A n) : ∃ i < n, x.addr = A + .ofNat i := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact ⟨i, List.mem_range.mp hi, rfl⟩

theorem ld_ldAt {c : Keyproof.C} {A : UInt64} {n v : Nat} {e : List Keyproof.Acc} (h : c.ld A n = some (v, e)) : e = ldAt A n := by
  unfold Keyproof.C.ld at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
  · simp at h

/-- A step whose new records are loads of `A`.. and stores. -/
theorem ldp_range {s s' : S} {A : UInt64} {n : Nat} {e2 : List Keyproof.Acc} (hl : s'.log = s.log ++ recs s (ldAt A n ++ e2))
    (hw : ∀ x ∈ e2, x.write = true) (h : ∀ i < n, s.st.shared (A + .ofNat i) = false) : LdP s s' :=
  ldp_of hl fun x hx hwr => by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, hi, e⟩ := ldAt_load hx; rw [e]; exact h i hi
    · rw [hw x hx] at hwr; cases hwr

theorem log_movld {H : Hw} {next : UInt64} {s s' : S} {w : Keyproof.W} {d : Nat} {a : Keyproof.Addr}
    (h : exec H next s (.k (.mov w (.reg d) (.mem a))) = some s') :
    s'.log = s.log ++ recs s (ldAt (s.kc.ea next a) (w.bits / 8) ++ []) := by
  simp only [exec, isSse, Bool.false_and, Bool.false_eq_true, if_false] at h
  obtain ⟨⟨c, e⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Keyproof.exec] at h2
  obtain ⟨⟨v, e1⟩, hg, h2⟩ := obind_some h2
  obtain ⟨⟨c3, e3⟩, hq, h2⟩ := obind_some h2
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h2
  simp only [Keyproof.C.put, Option.some.injEq, Prod.mk.injEq] at hq
  simp only [Keyproof.C.get] at hg
  rw [ld_ldAt hg] at h2
  rw [← h2.2, ← hq.2]; rfl

theorem log_ret {H : Hw} {next : UInt64} {s s' : S} (h : exec H next s (.k .ret) = some s') :
    s'.log = s.log ++ recs s (ldAt (s.reg 4) 8 ++ []) ∧ ∃ v, s.ld (s.reg 4) 8 = some (v, ldAt (s.reg 4) 8) ∧
      s'.rip = .ofNat v ∧ s'.reg 4 = s.reg 4 + 8 := by
  simp only [exec, isSse, Bool.false_and, Bool.false_eq_true, if_false] at h
  obtain ⟨⟨c, e⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Keyproof.exec] at h2
  obtain ⟨⟨v, e1⟩, hg, h2⟩ := obind_some h2
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h2
  have e1e := ld_ldAt hg
  rw [e1e] at h2 hg
  refine ⟨?_, v, hg, ?_, ?_⟩
  · rw [← h2.2]; first | rfl | simp; rfl
  · rw [← h2.1]
  · rw [← h2.1]; simp [Keyproof.C.set]; rfl

theorem log_movzx {H : Hw} {next : UInt64} {s s' : S} {d : Nat} {a : Keyproof.Addr}
    (h : exec H next s (.movzx d (.mem a)) = some s') : s'.log = s.log ++ recs s (ldAt (s.kc.ea next a) 1 ++ []) := by
  simp only [exec] at h
  obtain ⟨⟨v, e⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp h
  have := ld_ldAt (c := s.kc) h2
  rw [this]; simp; rfl

theorem log_lgdt {H : Hw} {next : UInt64} {s s' : S} {a : Keyproof.Addr} (h : exec H next s (.lgdt a) = some s' ∨ exec H next s (.lidt a) = some s') :
    s'.log = s.log ++ recs s (ldAt (s.kc.ea next a) 2 ++ ldAt (s.kc.ea next a + 2) 8) := by
  rcases h with h | h <;>
  · simp only [exec] at h
    split at h
    · rename_i lim e1 base e2 h1 h2
      simp only [Option.some.injEq] at h
      subst h
      rw [ld_ldAt (c := s.kc) h1, ld_ldAt (c := s.kc) h2]; rfl
    · simp at h

theorem log_rep {H : Hw} {next : UInt64} {s s' : S} {k : Str} (h : exec H next s (.rep k) = some s') (hm : k.moves = true) :
    s'.log = s.log ∨ ∃ e2, (∀ x ∈ e2, x.write = true) ∧ s'.log = s.log ++ recs s (ldAt (s.reg 6) k.size ++ e2) := by
  simp only [exec] at h
  split at h
  · simp at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; exact .inl rfl
    · split at h
      · rename_i v e1 hv
        obtain ⟨e2, h2, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [ld_ldAt (c := s.kc) hv]
        exact .inr ⟨e2, wr_writes h2, rfl⟩
      · simp at h

/-- The new bytes are 8-byte groups of a range that is not shared. -/
theorem nsh_range {s : S} {A : UInt64} {n : Nat} {lo hi : Nat} (hA : lo ≤ A.toNat) (hB : A.toNat + n ≤ hi) (hh : hi < 2 ^ 64)
    (h : ∀ x : UInt64, lo ≤ x.toNat → x.toNat < hi → s.st.shared x = false) : ∀ i < n, s.st.shared (A + .ofNat i) = false := by
  intro i hi'
  apply h
  · rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]; omega

end Shim.Proof.C
