import Mvmproof.Proofs.Amid

/-!
# Which words the others write while the first thread collects, and which they need

`Wl.oth`: **what the others have to do with memory then.**  They write (`Wl.wrD`) the word that says whether the collector sleeps, the count of those that wait, two counts of sleeps, their states, and of each stack what is below the SP that its thread has published.
They need (`Wl.ndR`) the flag, where the tables are, each one's number, its region, what it has noted and published, and for a thread in `park` the way back, which is above the SP that it has published.  Some threads may not have begun: their states are 0, and stay.
`rest_prog`, `rest_sf`, `rest_en`: **in the program, on the way out of a safe region and in `park`, that is all** (`AtRest`).  `fits_oth`: the flag and the first thread's state are needed.
-/
namespace Mvmproof.Thr
open Mvmproof

/-- `sp j`: the SP that thread `j` has published; `b j`: it has begun; `pk j`: it is in `park`. -/
structure Pubd where
  sp : Nat → Nat
  b : Nat → Bool
  pk : Nat → Bool
section
variable [Gca] {L : Wl} {P : Pubd} {j k y : Nat}
def Wl.wrD (L : Wl) (P : Pubd) (y : Nat) : Prop := (∃ k ∈ [1, 2, 5, 6], Bw (L.ad (.sh k)) y) ∨ ∃ j, j < L.n ∧ j ≠ 0 ∧ (P.b j = true ∧ Bw (L.ad (.st j)) y ∨ L.lo j ≤ y ∧ y < P.sp j)
def Wl.ndR (L : Wl) (P : Pubd) (y : Nat) : Prop := Bw (L.ad (.sh 0)) y ∨ (∃ k, k < 4 ∧ Bw (L.ad (.fix k)) y) ∨ Bw (L.ad (.st 0)) y ∨
  ∃ j, j < L.n ∧ j ≠ 0 ∧ (P.b j = false ∧ Bw (L.ad (.st j)) y ∨ (∃ k, k < 2 ∧ Bw (L.ad (.fi j k)) y) ∨ (∃ k, k < 2 ∧ Bw (L.ad (.mi j k)) y) ∨ P.pk j = true ∧ P.sp j + 32 ≤ y ∧ y < P.sp j + 40)
/-- The others, at rest.  A state of one that has begun is never 0. -/
@[reducible] def Wl.oth (L : Wl) (P : Pubd) (ok : L.Ok) : Oth where
  D := L.wrD P
  R := L.ndR P
  Z a := ∃ j, j < L.n ∧ j ≠ 0 ∧ P.b j = true ∧ a = L.ad (.st j)
  zD := by
    rintro _ ⟨j, hj, n, b, rfl⟩ i hi
    exact .inr ⟨j, hj, n, .inl ⟨b, Bw.of (ok.ln (.st j) hj) hi⟩⟩

theorem fits_oth (ok : L.Ok) : @Fits (L.oth P ok) L := @Fits.mk (L.oth P ok) L (fun _ h => .inr (.inl h)) fun _ h => .inr (.inr (.inr (.inl h)))

variable {C : Sf} {N : En}
/-- The words that the traps have on their stack are below the SP that they start with. -/
theorem Sf.under (h : C.Of L j) (hk : k ∈ [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]) (hy : Bw (C.w k) y) : L.lo j ≤ y ∧ y < (C.R0 4).toNat := by
  have sk : ∀ d, 8 ≤ d → d ≤ 96 → Bw (C.R0 4 + (0 - UInt64.ofNat d)) y → L.lo j ≤ y ∧ y < (C.R0 4).toNat := fun d h8 h3 q => below (by have := h.lo; omega) (Nat.le_refl _) h8 q
  have c : k < 26 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  rw [wE C c] at hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sk 96 (by decide) (by decide) hy
  · exact sk 88 (by decide) (by decide) hy
  · exact sk 80 (by decide) (by decide) hy
  · exact sk 72 (by decide) (by decide) hy
  · exact sk 64 (by decide) (by decide) hy
  · exact sk 56 (by decide) (by decide) hy
  · exact sk 48 (by decide) (by decide) hy
  · exact sk 40 (by decide) (by decide) hy
  · exact sk 32 (by decide) (by decide) hy
  · exact sk 24 (by decide) (by decide) hy
  · exact sk 16 (by decide) (by decide) hy
  · exact sk 8 (by decide) (by decide) hy
/-- And those of the entry, where it parks: two are below the SP that it publishes, and the way back 32 bytes above. -/
theorem En.under (h : N.Of L j) : (Bw (N.w 17) y ∨ Bw (N.w 18) y → L.lo j ≤ y ∧ y < (N.R0 4).toNat - 136) ∧ (Bw (N.w 12) y → (N.R0 4).toNat - 136 + 32 ≤ y ∧ y < (N.R0 4).toNat - 136 + 40) := by
  have lo := h.lo
  have e : ∀ d, d ≤ 152 → (N.R0 4 + (0 - UInt64.ofNat d)).toNat = (N.R0 4).toNat - d := fun d hd => dn (by omega)
  refine ⟨fun q => ?_, fun q => ?_⟩
  · rw [wE N (by decide), wE N (by decide)] at q
    rcases q with q | q
    · have q : Bw (N.R0 4 + (0 - UInt64.ofNat 144)) y := q
      unfold Bw at q; rw [e _ (by decide)] at q; omega
    · have q : Bw (N.R0 4 + (0 - UInt64.ofNat 152)) y := q
      unfold Bw at q; rw [e _ (by decide)] at q; omega
  · rw [wE N (by decide)] at q
    have q : Bw (N.R0 4 + (0 - UInt64.ofNat 104)) y := q
    unfold Bw at q; rw [e _ (by decide)] at q; omega

variable (hj : j < L.n) (n : j ≠ 0)
include hj n

theorem nd_st (h : Bw (L.ad (.st j)) y) : L.wrD P y ∨ L.ndR P y := by
  cases b : P.b j
  · exact .inr (.inr (.inr (.inr ⟨j, hj, n, .inl ⟨b, h⟩⟩)))
  · exact .inl (.inr ⟨j, hj, n, .inl ⟨b, h⟩⟩)
theorem nd_fi (hk : k < 2) (h : Bw (L.ad (.fi j k)) y) : L.wrD P y ∨ L.ndR P y := .inr (.inr (.inr (.inr ⟨j, hj, n, .inr (.inl ⟨k, hk, h⟩)⟩)))
theorem nd_mi (hk : k < 2) (h : Bw (L.ad (.mi j k)) y) : L.wrD P y ∨ L.ndR P y := .inr (.inr (.inr (.inr ⟨j, hj, n, .inr (.inr (.inl ⟨k, hk, h⟩))⟩)))
omit hj n in
theorem nd_fix (hk : k < 4) (h : Bw (L.ad (.fix k)) y) : L.wrD P y ∨ L.ndR P y := .inr (.inr (.inl ⟨k, hk, h⟩))
theorem wr_sk (h : L.lo j ≤ y ∧ y < P.sp j) : L.wrD P y := .inr ⟨j, hj, n, .inr h⟩

/-- **In the program**, in a safe region or before it begins. -/
theorem rest_prog (ok : L.Ok) : @AtRest (L.oth P ok) L j .prog := @AtRest.mk (L.oth P ok) L j .prog (fun _ _ _ h => nd_st hj n h) nofun

/-- **On the way out of a safe region**, which it does not leave: it finds the flag, and waits.  Or its way in is just over. -/
theorem rest_sf (ok : L.Ok) (h : C.Of L j) (b : P.b j = true) (e : (C.R0 4).toNat ≤ P.sp j) : @AtRest (L.oth P ok) L j (.sf C) := by
  have sk : ∀ {k y}, k ∈ [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] → Bw (C.w k) y → L.wrD P y := fun hk hy => wr_sk hj n (let q := Sf.under h hk hy; ⟨q.1, by omega⟩)
  refine @AtRest.mk (L.oth P ok) L j (.sf C) (fun p hp y ⟨k, hk, kn, hy⟩ => ?_) fun p hp y ⟨k, hk, hy⟩ => ?_
  · have q := h.has kn hy
    have hk : k ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 0, 1] := by
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [Sf.own, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢ <;> omega
    by_cases c : k ∈ [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
    · exact .inl (sk c hy)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk c
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by omega
    · exact nd_st hj n q
    · exact nd_mi hj n (k := 1) (by decide) q
    · exact nd_fix (k := 0) (by decide) q
    · exact nd_fix (k := 1) (by decide) q
    · exact nd_fi hj n (k := 0) (by decide) q
    · exact nd_fi hj n (k := 1) (by decide) q
    · exact nd_fix (k := 2) (by decide) q
    · exact nd_mi hj n (k := 0) (by decide) q
  · have hk : k ∈ [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] ∨ k = 2 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [Sf.may, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢ <;> omega
    rcases hk with c | hk
    · exact sk c hy
    have q := h.has (Sf.n27 C (by omega)) hy
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact .inr ⟨j, hj, n, .inl ⟨b, q⟩⟩
    · exact .inl ⟨1, by decide, q⟩
    · exact .inl ⟨2, by decide, q⟩
    · exact .inl ⟨5, by decide, q⟩
    · exact .inl ⟨6, by decide, q⟩

/-- **In `park`.** -/
theorem rest_en (ok : L.Ok) (h : N.Of L j) (b : P.b j = true) (pk : P.pk j = true) (e : P.sp j = (N.R0 4).toNat - 136) : @AtRest (L.oth P ok) L j (.en N) := by
  have t4 : ∀ {t p}, Ro.qt p (.en N) → En.pl t = p → t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := fun {t p} hp e => by
    subst e
    match t with
    | 4 | 5 | 6 | 7 => simp
    | 0 | 1 | 2 | 3 | 8 | 9 | 10 | _ + 11 => simp [Ro.qt, En.pl] at hp
  refine @AtRest.mk (L.oth P ok) L j (.en N) (fun p hp y ⟨t, et, k, hk, kn, hy⟩ => ?_) fun p hp y ⟨t, et, k, hk, hy⟩ => ?_
  · have q := h.has kn hy
    have hk : k ∈ [12, 19, 20, 21, 22, 23, 24, 25, 26, 17, 18] := by
      rcases t4 hp et with rfl | rfl | rfl | rfl <;> simp only [entOwn, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢ <;> omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr (.inr (.inr (.inr ⟨j, hj, n, .inr (.inr (.inr ⟨pk, by rw [e]; exact (En.under h).2 hy⟩))⟩)))
    · exact nd_st hj n q
    · exact nd_mi hj n (k := 1) (by decide) q
    · exact nd_fix (k := 0) (by decide) q
    · exact nd_fix (k := 1) (by decide) q
    · exact nd_fi hj n (k := 0) (by decide) q
    · exact nd_fi hj n (k := 1) (by decide) q
    · exact nd_fix (k := 2) (by decide) q
    · exact nd_mi hj n (k := 0) (by decide) q
    · exact .inl (wr_sk hj n (by rw [e]; exact (En.under h).1 (.inl hy)))
    · exact .inl (wr_sk hj n (by rw [e]; exact (En.under h).1 (.inr hy)))
  · have hk : k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 := by
      rcases t4 hp et with rfl | rfl | rfl | rfl <;> simp only [entMay, List.mem_cons, List.not_mem_nil, or_false] at hk <;> omega
    have q := h.has (k := k) (Nat.lt_of_lt_of_le (show k < 34 by omega) (by show 34 ≤ (entW N.r0).length; cases N.r0 <;> decide)) hy
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wr_sk hj n (by rw [e]; exact (En.under h).1 (.inl hy))
    · exact wr_sk hj n (by rw [e]; exact (En.under h).1 (.inr hy))
    · exact .inr ⟨j, hj, n, .inl ⟨b, q⟩⟩
    · exact .inl ⟨1, by decide, q⟩
    · exact .inl ⟨2, by decide, q⟩
    · exact .inl ⟨5, by decide, q⟩
    · exact .inl ⟨6, by decide, q⟩
end
end Mvmproof.Thr
