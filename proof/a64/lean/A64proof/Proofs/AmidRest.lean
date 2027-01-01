import A64proof.Proofs.AmidColl

/-!
# Which words the others may write while one collects, and which they need

`Wl.frD`: the word on which the collector sleeps, three counts, and of each other thread's stack what is below the SP that it has published.  `Wl.frE`: the flag, all states, where the tables are, each one's block and number, what it has noted and published, and for one in `park` before a collection of its own the two words at its SP.
`rest_sf`, `rest_cm`, `rest_tk`, `rest_prog`: **where the others stay, that is all.**
-/
namespace A64proof.Gcr
open Mvmproof A64proof
section
variable {L : Wl} {i j : Nat} {sp f : Nat → Nat} {C : Sf} {T : Tk} {g : Gh} {p : Stw.Pc}

/-- What the others may write; thread `i` collects, and `sp j` is the SP that thread `j` has published. -/
def Wl.frD (L : Wl) (i : Nat) (sp : Nat → Nat) (y : Nat) : Prop := (∃ k ∈ [1, 2, 5, 6], Bw (L.ad (.sh k)) y) ∨ ∃ j, j < 16 ∧ j ≠ i ∧ L.lo j ≤ y ∧ y < sp j
/-- What they need as it is; `f j`: how many bytes from its SP on.  Those are roots, and the collector writes a root that is a pointer: so 0 for one that sleeps in the program, 16 for one in `park` before a collection of its own. -/
def Wl.frE (L : Wl) (i : Nat) (sp f : Nat → Nat) (y : Nat) : Prop :=
  Bw (L.ad (.sh 0)) y ∨ (∃ k, k < 3 ∧ Bw (L.ad (.fix k)) y) ∨ (∃ j, j < 16 ∧ Bw (L.ad (.st j)) y) ∨
    ∃ j, j < 16 ∧ j ≠ i ∧ ((∃ k, k < 3 ∧ Bw (L.ad (.fi j k)) y) ∨ (∃ k, k < 2 ∧ Bw (L.ad (.mi j k)) y) ∨ (sp j ≤ y ∧ y < sp j + f j))

/-- The words below its SP are. -/
theorem Sf.Of.under (h : C.Of L j) {k y : Nat} (hk : k < 8) (hy : Bw (C.w k) y) : L.lo j ≤ y ∧ y < C.sp.toNat := by
  have h1 := h.lo
  have sk : ∀ d, 0 < d → d ≤ 64 → 8 ≤ d → Bw (C.sp + UInt64.ofNat (2 ^ 64 - d)) y → L.lo j ≤ y ∧ y < C.sp.toNat := fun d h0 h3 h4 q => by
    have := dn (a := C.sp) (k := d) (by omega) (by omega) h0
    unfold Bw at q; rw [this] at q; exact ⟨by omega, by omega⟩
  match k, hk with
  | 0, _ => exact sk 64 (by decide) (by decide) (by decide) hy
  | 1, _ => exact sk 56 (by decide) (by decide) (by decide) hy
  | 2, _ => exact sk 48 (by decide) (by decide) (by decide) hy
  | 3, _ => exact sk 40 (by decide) (by decide) (by decide) hy
  | 4, _ => exact sk 32 (by decide) (by decide) (by decide) hy
  | 5, _ => exact sk 24 (by decide) (by decide) (by decide) hy
  | 6, _ => exact sk 16 (by decide) (by decide) (by decide) hy
  | 7, _ => exact sk 8 (by decide) (by decide) (by decide) hy
theorem Tk.Of.under (h : T.Of L j) {y : Nat} (hy : Bw (T.w 4) y ∨ Bw (T.w 5) y) : L.lo j ≤ y ∧ y < T.sp.toNat := by
  have h1 := h.lo
  have sk : ∀ d, 0 < d → d ≤ 48 → 8 ≤ d → Bw (T.sp + UInt64.ofNat (2 ^ 64 - d)) y → L.lo j ≤ y ∧ y < T.sp.toNat := fun d h0 h3 h4 q => by
    have := dn (a := T.sp) (k := d) (by omega) (by omega) h0
    unfold Bw at q; rw [this] at q; exact ⟨by omega, by omega⟩
  exact hy.elim (sk 48 (by decide) (by decide) (by decide)) (sk 40 (by decide) (by decide) (by decide))

variable (hj : j < 16) (n : j ≠ i)
include hj n
theorem frE_fi {k y : Nat} (hk : k < 3) (h : Bw (L.ad (.fi j k)) y) : L.frE i sp f y := .inr (.inr (.inr ⟨j, hj, n, .inl ⟨k, hk, h⟩⟩))
theorem frE_mi {k y : Nat} (hk : k < 2) (h : Bw (L.ad (.mi j k)) y) : L.frE i sp f y := .inr (.inr (.inr ⟨j, hj, n, .inr (.inl ⟨k, hk, h⟩)⟩))
theorem frD_sk {y : Nat} (h : L.lo j ≤ y ∧ y < sp j) : L.frD i sp y := .inr ⟨j, hj, n, h⟩

/-- In the program, in a safe region or before it begins. -/
theorem rest_prog : AtRest L (L.frD i sp) (L.frE i sp f) j (.prog g) p :=
  ⟨fun _ h => .inr (h.elim (fun h => .inr (.inr (.inl ⟨j, hj, h⟩))) fun h => frE_mi hj n (by decide) h), nofun⟩

/-- A word that such a piece needs. -/
theorem sf_nd (h0 : L.rb 0 = 0x10000040) (h : C.Of L j) (e : sp j = C.sp.toNat) {k y : Nat} (hk : k < 16 ∨ k = 25) (hy : Bw (C.w k) y) : L.frD i sp y ∨ L.frE i sp f y := by
  by_cases c : k < 8
  · exact .inl (frD_sk hj n (by rw [e]; exact h.under c hy))
  have q := h.has h0 (k := k) (by omega) hy
  have fx : ∀ {k}, k < 3 → Bw (L.ad (.fix k)) y → L.frE i sp f y := fun hk h => .inr (.inl ⟨_, hk, h⟩)
  refine .inr ?_
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 25 := by omega
  · exact fx (k := 0) (by decide) q
  · exact frE_fi hj n (k := 0) (by decide) q
  · exact frE_fi hj n (k := 1) (by decide) q
  · exact frE_fi hj n (k := 2) (by decide) q
  · exact fx (k := 1) (by decide) q
  · exact fx (k := 2) (by decide) q
  · exact frE_mi hj n (k := 0) (by decide) q
  · exact frE_mi hj n (k := 1) (by decide) q
  · exact .inr (.inr (.inl ⟨j, hj, q⟩))
/-- One that it writes. -/
theorem sf_md (h0 : L.rb 0 = 0x10000040) (h : C.Of L j) (e : sp j = C.sp.toNat) {k y : Nat} (hk : k < 8 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24) (hy : Bw (C.w k) y) : L.frD i sp y := by
  rcases hk with c | hk
  · exact frD_sk hj n (by rw [e]; exact h.under c hy)
  have q := h.has h0 (k := k) (by omega) hy
  rcases hk with rfl | rfl | rfl | rfl
  · exact .inl ⟨1, by decide, q⟩
  · exact .inl ⟨2, by decide, q⟩
  · exact .inl ⟨5, by decide, q⟩
  · exact .inl ⟨6, by decide, q⟩

/-- **On the way into a safe region, or out of it.** -/
theorem rest_sf (h0 : L.rb 0 = 0x10000040) (h : C.Of L j) (e : sp j = C.sp.toNat) (hp : p = .asleep ∨ p = .lWait) : AtRest L (L.frD i sp) (L.frE i sp f) j (.sf C g) p where
  nd := by
    rintro y ⟨k, hk, hy⟩
    refine sf_nd hj n h0 h e (hk.imp_left fun h => ?_) hy
    rcases hp with rfl | rfl <;> exact h
  md := by
    rintro y ⟨k, hk, -, hy⟩
    refine sf_md hj n h0 h e ?_ hy
    rcases hp with rfl | rfl <;> simp only [Sf.may, List.mem_cons, List.not_mem_nil, or_false] at hk <;> omega
/-- **In `park`, from a poll.** -/
theorem rest_cm (h0 : L.rb 0 = 0x10000040) (h : C.Of L j) (e : sp j = C.sp.toNat) {b : Bool} : AtRest L (L.frD i sp) (L.frE i sp f) j (.cm C g) (.pWait b) where
  nd := by
    rintro y ⟨k, hk, hy⟩
    refine sf_nd hj n h0 h e ?_ hy
    simp only [Sf.ownP, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  md := by
    rintro y ⟨k, hk, -, hy⟩
    refine sf_md hj n h0 h e ?_ hy
    simp only [Sf.mayP, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
/-- **In `park`, on the way to a collection of its own.** -/
theorem rest_tk (h : T.Of L j) (e : sp j = T.sp.toNat) (e2 : f j = 16) {b : Bool} : AtRest L (L.frD i sp) (L.frE i sp f) j (.tk T) (.pWait b) where
  nd := by
    rintro y ⟨k, hk, hy⟩
    have hm := h.me
    have q : k < 40 → L.has (Tk.lc j k) y := fun hk => h.has hk hy
    have fx : ∀ {k}, k < 3 → Bw (L.ad (.fix k)) y → L.frE i sp f y := fun hk h => .inr (.inl ⟨_, hk, h⟩)
    have h3 := h.hi; have h4 := h.top
    simp only [Tk.own, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine .inr (.inr (.inr (.inr ⟨j, hj, n, .inr (.inr ?_)⟩)))
      have hy : T.sp.toNat ≤ y ∧ y < T.sp.toNat + 8 := hy
      rw [e, e2]; omega
    · refine .inr (.inr (.inr (.inr ⟨j, hj, n, .inr (.inr ?_)⟩)))
      have := upp (a := T.sp) (k := 8) (by omega)
      have hy : (T.sp + UInt64.ofNat 8).toNat ≤ y ∧ y < (T.sp + UInt64.ofNat 8).toNat + 8 := hy
      rw [e, e2]; omega
    · exact .inl (frD_sk hj n (by rw [e]; exact h.under (.inl hy)))
    · exact .inl (frD_sk hj n (by rw [e]; exact h.under (.inr hy)))
    · exact .inr (fx (k := 0) (by decide) (q (by decide)))
    · exact .inr (frE_fi hj n (k := 0) (by decide) (q (by decide)))
    · exact .inr (frE_fi hj n (k := 1) (by decide) (q (by decide)))
    · exact .inr (frE_fi hj n (k := 2) (by decide) (q (by decide)))
    · exact .inr (fx (k := 1) (by decide) (q (by decide)))
    · exact .inr (frE_mi hj n (k := 1) (by decide) (q (by decide)))
    · have q := q (by omega)
      rw [Nat.add_comm 24, show Tk.lc j (T.me + 24) = .st T.me from rfl] at q
      exact .inr (.inr (.inr (.inl ⟨T.me, by omega, q⟩)))
  md := by
    rintro y ⟨k, hk, -, hy⟩
    have q : k < 40 → L.has (Tk.lc j k) y := fun hk => h.has hk hy
    simp only [Tk.may, Pk.may, Tk.g, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact frD_sk hj n (by rw [e]; exact h.under (.inl hy))
    · exact frD_sk hj n (by rw [e]; exact h.under (.inr hy))
    · exact .inl ⟨1, by decide, q (by decide)⟩
    · exact .inl ⟨2, by decide, q (by decide)⟩
    · exact .inl ⟨5, by decide, q (by decide)⟩
    · exact .inl ⟨6, by decide, q (by decide)⟩
end
end A64proof.Gcr
