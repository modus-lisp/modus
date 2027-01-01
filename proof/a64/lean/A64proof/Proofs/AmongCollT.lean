import A64proof.Proofs.AmidEx

/-!
# A whole run that comes back from a collection, 1: the way there, computed

The first thread of `AmongEx.lean` calls the collector.  Here are its steps to where it has waited for all, and one more: 403, which the kernel computes.

* `b t`: the thread after `t` steps, the log and what its last LDAXR found with it; `nxt_own`: each step is one of the machine's (`OwnX`).
* `stT`, `wd`: where it is after each.
* `Q`, `offT`: the word in which the second thread counts, and that none of these steps looks at it.
* `wokT`, `anB`, `anW`: the words that it writes, and what they say when it has waited for all.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoCo
open DemoAm
open DemoSt (env s1 readyS1)
attribute [local instance] Gcr.anyLoc

/-- The time is 0, always. -/
def κ0 : Nat → Ans := fun _ => { ret := 0, wr := fun _ => none }
theorem κ0_put : ∀ j M, (κ0 j).put M = M := fun _ _ => rfl

abbrev Sx := (A × List KEv) × UInt64
/-- Its next step: a STLXR stores; the one word that is no instruction here reads the clock. -/
def nxt (x : Sx) : Sx :=
  match insAt code 0x400000 x.1.1 with
  | some (.ldaxr t n) => ((exec (.ldaxr t n) x.1.1, x.1.2), read64 x.1.1.mem (x.1.1.rs n))
  | some i => ((exec i x.1.1, x.1.2), x.2)
  | none => ((x.1.1.clkret9 (κ0 x.1.2.length), ⟨clkCall false, x.1.1.mem⟩ :: x.1.2), x.2)
/-- A STLXR finds what the LDAXR did; what is no instruction reads the clock. -/
def good (x : Sx) : Bool :=
  match insAt code 0x400000 x.1.1 with
  | some (.stlxr _ _ n) => read64 x.1.1.mem (x.1.1.rs n) == x.2
  | some _ => true
  | none => fetch code 0x400000 x.1.1.pc.toNat == some clkW9
theorem nxt_own {x : Sx} (h : good x = true) : OwnX κ0 code 0x400000 x (nxt x) := by
  obtain ⟨⟨m, l⟩, v⟩ := x
  unfold good at h; unfold nxt
  dsimp only at h ⊢
  cases hi : insAt code 0x400000 m with
  | none =>
    rw [hi] at h; dsimp only at h ⊢
    exact .other (stepK_clk9 (eq_of_beq h)) fun i q => by rw [hi] at q; cases q
  | some i =>
    rw [hi] at h
    have st : stepK κ0 code 0x400000 (m, l) = some (exec i m, l) := stepK_m (mstep_ins hi)
    by_cases e : isEx i = true
    · cases i with
      | ldaxr t n => exact .load hi
      | stlxr s t n => dsimp only at h ⊢; exact .store hi (eq_of_beq h)
      | _ => cases e
    · have q : OwnX κ0 code 0x400000 ((m, l), v) ((exec i m, l), v) := .other st fun j q => by rw [hi] at q; cases q; exact Bool.eq_false_iff.mpr e
      cases i with
      | ldaxr t n => exact absurd rfl e
      | _ => exact q

/-- **The thread after `t` steps.** -/
def b : Nat → Sx | 0 => ((mc, []), 0) | t + 1 => nxt (b t)
theorem b_0 : b 0 = ((mc, []), 0) := rfl
theorem b_s (t : Nat) : b (t + 1) = nxt (b t) := rfl
attribute [local irreducible] b

/-- The words that it goes through, by number: the collector's first, its entry, the count and the time, the flag, 16 looks, and the first words of the collection. -/
def pcs : List Nat := 256 :: (List.range' 1535 43 ++ (List.range' 1631 2 ++ (List.range' 1666 14 ++ (List.range' 1686 5 ++ (List.range' 1706 21 ++ (List.range' 1729 3 ++ (List.range' 1734 36 ++ (List.range' 1775 17 ++
  ((List.replicate 15 (List.range' 1779 17)).flatten ++ (List.range' 1779 3 ++ List.range' 1840 4))))))))))
def wd (t : Nat) : Nat := pcs.getD t 0

/-! ### What the kernel computes of it -/

/-- After `t` steps it is there, and can go on. -/
def StAt (t : Nat) : Prop := (b t).1.1.pc = UInt64.ofNat (0x400000 + 4 * wd t) ∧ good (b t) = true
instance (t : Nat) : Decidable (StAt t) := inferInstanceAs (Decidable (_ ∧ _))
theorem stT : ∀ t, t ≤ 403 → StAt t := by decide +kernel
theorem wdT : (∀ t, t ≤ 403 → t ≠ 402 → wd t ≠ 1842) ∧ (∀ t, t ≤ 403 → t ≠ 1 → wd t ≠ 1535) ∧ (∀ t, t ≤ 403 → 256 ≤ wd t ∧ wd t < 1900) := by decide +kernel
/-- At the two LDAXRs; and when it has waited for all. -/
theorem at_ex : wd 54 = 1674 ∧ wd 118 = 1763 ∧ wd 402 = 1842 ∧ wd 403 = 1843 := by decide +kernel
/-- The words that the collector's entry and its look at the flag write, 47 of them, and what `W` has in them. -/
def AN : List (Nat × Nat) := [(1074265872, 0), (1074265880, 0), (1074265888, 0), (1074265896, 0), (1074265904, 0), (1074265912, 0), (1074265920, 0), (1074265928, 0), (1074265936, 0), (1074265944, 0), (1074265952, 0), (1074265960, 0), (1074265968, 0), (1074265976, 0), (1074265984, 0), (1074265992, 0), (1074266000, 0), (1074266008, 0), (1074266024, 0), (1074266032, 0), (1074266040, 0), (1074266048, 0), (1074266056, 0), (1074266064, 0), (1074266072, 0), (1074266080, 0), (1074266088, 4194304), (1074266096, 4195328), (1074265824, 1), (268457512, 1), (268439264, 1), (268500736, 0), (268435520, 2684354560), (268435528, 2684362752), (268435552, 0), (268500744, 0), (268500752, 0), (268500760, 0), (268500768, 0), (268500776, 0), (1074265808, 587280384), (1074265816, 2), (268439496, 2), (1074265832, 16), (587280576, 0), (587280520, 0), (587280512, 0)]
theorem anE : (∀ i, i < 40 → (AN.any fun a => a.1 == (C.ea i).toNat) = true) ∧ ∀ i, i < 8 → (AN.any fun a => a.1 == (C.sa ac i).toNat) = true := by decide +kernel
theorem anL : ∀ a ∈ AN, a.1 + 8 ≤ 2 ^ 64 := by decide
/-- What a step writes is in these. -/
def wok (x : Sx) : Bool :=
  match insAt code 0x400000 x.1.1 with
  | some i => !isSto i || (i.touch x.1.1).all fun p => AN.any fun a => Nat.ble a.1 p.1.toNat && Nat.ble (p.1.toNat + p.2) (a.1 + 8)
  | none => true
theorem wokT : ∀ t, t < 402 → wok (b t) = true := by decide +kernel
theorem anB : (AN.all fun a => read64 (b 402).1.1.mem (UInt64.ofNat a.1) == UInt64.ofNat a.2) = true := by decide +kernel
theorem anW : (AN.all fun a => read64 W (UInt64.ofNat a.1) == UInt64.ofNat a.2) = true := by decide +kernel
theorem end_ : ((b 402).1.1.tp = 0 ∧ (b 402).1.1.rs 31 = 0x4007FED0) ∧ (b 402).1.1.rs 18 = 0x10000000 ∧ (b 402).1.1.rs 17 = 0x10000040 ∧ (b 402).1.1.rs 24 = 0x50000010 ∧ (b 402).1.1.rs 25 = 0x50000010 := by decide +kernel
/-- The word on the second thread's stack, below the SP that it has published, in which that one counts. -/
def Q (y : Nat) : Prop := 0x24FFFF00 ≤ y ∧ y < 0x24FFFF08
/-- No such byte is looked at or written. -/
def offb (l : List (UInt64 × Nat)) : Bool := l.all fun p => (Nat.ble (p.1.toNat + p.2) 0x24FFFF00 || Nat.ble 0x24FFFF08 p.1.toNat) && Nat.ble (p.1.toNat + p.2) (2 ^ 64)
theorem offb_ok {l : List (UInt64 × Nat)} (h : offb l = true) : Off Q l := fun p hp i hi => by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h p hp)
  have h2 := Nat.le_of_ble_eq_true h2
  have q := an (a := p.1.toNat) (i := i) (by omega)
  rw [UInt64.ofNat_toNat] at q
  unfold Q; rw [q]
  rcases Bool.or_eq_true_iff.mp h1 with h | h <;> have := Nat.le_of_ble_eq_true h <;> omega
theorem offT : ∀ t, t ≤ 403 → offb (mtouch code 0x400000 (b t).1.1) = true := by decide +kernel
theorem tc403 : mtouch code 0x400000 (b 403).1.1 = [(0x23013088, 8)] := by decide +kernel
end DemoCo
end A64proof
