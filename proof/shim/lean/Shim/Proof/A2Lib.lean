import Shim.Proof.Basic

/-!
# A2's library: memory after stores, loads, the requests by index
-/

namespace Shim.Proof.A2
open Shim Snpfw Stage0

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Shim.Proof

/-! ## Memory after an instruction's stores -/

/-- The records of a store of the `n` low bytes of `v` at `a` (`S.wr`'s, and keyproof's `C.st`'s). -/
def wrE (a : UInt64) (n v : Nat) : List Keyproof.Acc := (List.range n).map fun i => ⟨a + .ofNat i, true, UInt8.ofNat (v / 256 ^ i)⟩

theorem after_mem_in {s : S} {e : List Keyproof.Acc} {x : UInt64} {b : UInt8}
    (hex : ∃ a ∈ e, a.write = true ∧ a.addr = x) (hall : ∀ a ∈ e, a.write = true → a.addr = x → a.val = b) :
    (s.after e).st.mem x = b := by
  unfold S.after
  simp only
  split
  · rename_i a ha
    have hm := List.mem_of_find?_eq_some ha
    have hx := List.find?_some ha
    simp only [beq_iff_eq] at hx
    obtain ⟨hm1, hm2⟩ := List.mem_filter.mp (List.mem_reverse.mp hm)
    exact hall a hm1 (by simpa using hm2) hx
  · rename_i hn
    obtain ⟨a, ha, hw, hx⟩ := hex
    have := List.find?_eq_none.mp hn a (List.mem_reverse.mpr (List.mem_filter.mpr ⟨ha, by simp [hw]⟩))
    simp [hx] at this

theorem toNat_add_of {a : UInt64} {i : Nat} (h : a.toNat + i < 2 ^ 64) : (a + .ofNat i).toNat = a.toNat + i := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt h]

/-- Memory after loads `l` and a store of `n` bytes at `a`. -/
theorem after_wr {s : S} {l : List Keyproof.Acc} (hl : ∀ r ∈ l, r.write = false) {a : UInt64} {n v : Nat}
    (ha : a.toNat + n < 2 ^ 64) (x : UInt64) :
    (s.after (l ++ wrE a n v)).st.mem x =
      if a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n then .ofNat (v / 256 ^ (x.toNat - a.toNat)) else s.st.mem x := by
  split
  · rename_i hx
    apply after_mem_in
    · refine ⟨⟨a + .ofNat (x.toNat - a.toNat), true, UInt8.ofNat (v / 256 ^ (x.toNat - a.toNat))⟩,
        List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_range.mpr (by omega), rfl⟩), rfl, ?_⟩
      apply UInt64.toNat_inj.mp; rw [toNat_add_of (by omega)]; omega
    · intro r hr hw hx'
      rcases List.mem_append.mp hr with h | h
      · rw [hl r h] at hw; cases hw
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        have hi' := List.mem_range.mp hi
        have : (a + UInt64.ofNat i).toNat = x.toNat := by rw [← hx']
        rw [toNat_add_of (by omega)] at this
        simp only
        rw [show i = x.toNat - a.toNat by omega]
  · rename_i hx
    apply S.after_mem_off
    intro r hr hw
    rcases List.mem_append.mp hr with h | h
    · rw [hl r h] at hw; cases hw
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have hi' := List.mem_range.mp hi
      intro hx'
      have : (a + UInt64.ofNat i).toNat = x.toNat := by rw [← hx']
      rw [toNat_add_of (by omega)] at this
      omega

theorem after_wr0 {s : S} {a : UInt64} {n v : Nat} (ha : a.toNat + n < 2 ^ 64) (x : UInt64) :
    (s.after (wrE a n v)).st.mem x =
      if a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n then .ofNat (v / 256 ^ (x.toNat - a.toNat)) else s.st.mem x := by
  have := after_wr (s := s) (l := []) (by simp) ha (v := v) x
  simpa using this

/-- A little-endian load of the bytes of `w`. -/
theorem foldr8 {f : Nat → UInt8} {w : Nat} (hw : w < 2 ^ 64) (h : ∀ i < 8, f i = .ofNat (w / 256 ^ i)) :
    (List.range 8).foldr (fun i acc => (f i).toNat + 256 * acc) 0 = w := by
  simp only [List.range, List.range.loop, List.foldr]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide),
    h 7 (by decide)]
  simp only [UInt8.toNat_ofNat', Nat.pow_zero, Nat.div_one]
  omega

/-! ## The requests by index -/

theorem flatMap_pair {α β : Type} (l : List α) (f g : α → β) (k : Nat) :
    (l.flatMap fun x => [f x, g x])[2 * k]? = l[k]?.map f ∧ (l.flatMap fun x => [f x, g x])[2 * k + 1]? = l[k]?.map g := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      have e1 : 2 * (k + 1) = 2 * k + 2 := by omega
      have e2 : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
      simp only [List.flatMap_cons, e1, e2]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_succ]
      exact ih k

theorem flatMap_pair_len {α β : Type} (l : List α) (f g : α → β) : (l.flatMap fun x => [f x, g x]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]; omega

theorem pages_len (lo hi : Nat) : (pages lo hi).length = (hi - lo) / 0x1000 := by simp [pages]
theorem pages_get (lo hi k : Nat) (hk : k < (hi - lo) / 0x1000) : (pages lo hi)[k]? = some (.ofNat (lo + 0x1000 * k)) := by
  simp [pages, hk]

theorem takeReqs_len (lo hi : Nat) : (takeReqs lo hi).length = 2 * ((hi - lo) / 0x1000) := by
  rw [takeReqs, flatMap_pair_len, pages_len]
theorem shareReqs_len (lo hi : Nat) : (shareReqs lo hi).length = (hi - lo) / 0x1000 := by simp [shareReqs, pages_len]

theorem takeReqs_get (lo hi k : Nat) (hk : k < (hi - lo) / 0x1000) :
    (takeReqs lo hi)[2 * k]? = some (.msr (.ofNat (lo + 0x1000 * k) ||| (0x14 : UInt64) ||| ((1 : UInt64) <<< 52))) ∧
    (takeReqs lo hi)[2 * k + 1]? = some (.pvalidate (.ofNat (lo + 0x1000 * k)) 0 1) := by
  obtain ⟨h1, h2⟩ := flatMap_pair (pages lo hi) (fun p => Ev.msr (p ||| (0x14 : UInt64) ||| ((1 : UInt64) <<< 52)))
    (fun p => Ev.pvalidate p 0 1) k
  rw [pages_get lo hi k hk] at h1 h2
  exact ⟨h1, h2⟩

theorem shareReqs_get (lo hi k : Nat) (hk : k < (hi - lo) / 0x1000) :
    (shareReqs lo hi)[k]? = some (.msr (.ofNat (lo + 0x1000 * k) ||| (0x14 : UInt64) ||| ((2 : UInt64) <<< 52))) := by
  simp [shareReqs, pages_get lo hi k hk]

/-- `requests`, as its pieces' lengths say. -/
theorem req_split :
    requests = takeReqs 0 0xA0000 ++ (shareReqs 0xC000000 0xC200000 ++ (shareReqs 0xA8000000 ramEnd ++
      ([.msr (.ofNat (ghcb + 0x12))] ++ (takeReqs kernelAt 0x800000 ++ (takeReqs 0x812000 blobAt ++
      (takeReqs validEnd 0xC000000 ++ (takeReqs 0xC200000 0xA8000000 ++ List.replicate 42 ioReq))))))) := by
  simp [requests, List.append_assoc]

macro "lens" : tactic => `(tactic| simp [takeReqs_len, shareReqs_len, ramEnd, kernelAt, blobAt, Stage0.blobAt, validEnd, Stage0.limitOf,
  Bytes.blobSize])

/-- The request at index `i`, by the piece of `requests` it is in. -/
theorem req_seg (i : Nat) : requests[i]? =
    if i < 320 then (takeReqs 0 0xA0000)[i]?
    else if i < 832 then (shareReqs 0xC000000 0xC200000)[i - 320]?
    else if i < 29504 then (shareReqs 0xA8000000 ramEnd)[i - 832]?
    else if i = 29504 then some (.msr (.ofNat (ghcb + 0x12)))
    else if i < 33089 then (takeReqs kernelAt 0x800000)[i - 29505]?
    else if i < 37149 then (takeReqs 0x812000 blobAt)[i - 33089]?
    else if i < 107261 then (takeReqs validEnd 0xC000000)[i - 37149]?
    else if i < 1384189 then (takeReqs 0xC200000 0xA8000000)[i - 107261]?
    else (List.replicate 42 ioReq)[i - 1384189]? := by
  rw [req_split]
  have l1 : (takeReqs 0 0xA0000).length = 320 := by lens
  have l2 : (shareReqs 0xC000000 0xC200000).length = 512 := by lens
  have l3 : (shareReqs 0xA8000000 ramEnd).length = 28672 := by lens
  have l5 : (takeReqs kernelAt 0x800000).length = 3584 := by lens
  have l6 : (takeReqs 0x812000 blobAt).length = 4060 := by lens
  have l7 : (takeReqs validEnd 0xC000000).length = 70112 := by lens
  have l8 : (takeReqs 0xC200000 0xA8000000).length = 1276928 := by lens
  by_cases c1 : i < 320
  · simp only [c1, ↓reduceIte]; rw [List.getElem?_append_left (by omega)]
  simp only [c1, ↓reduceIte]; rw [List.getElem?_append_right (by omega), l1]; try simp only [Nat.sub_sub, Nat.reduceAdd]
  by_cases c2 : i < 832
  · simp only [c2, ↓reduceIte]; rw [List.getElem?_append_left (by omega)]
  simp only [c2, ↓reduceIte]; rw [List.getElem?_append_right (by omega), l2]; try simp only [Nat.sub_sub, Nat.reduceAdd]
  by_cases c3 : i < 29504
  · simp only [c3, ↓reduceIte]; rw [List.getElem?_append_left (by omega)]; try simp only [Nat.sub_sub, Nat.reduceAdd]
  simp only [c3, ↓reduceIte]; rw [List.getElem?_append_right (by omega), l3]; try simp only [Nat.sub_sub, Nat.reduceAdd]
  by_cases c4 : i = 29504
  · simp only [c4, ↓reduceIte]; rw [List.getElem?_append_left (by simp)]; rfl
  simp only [c4, ↓reduceIte]; rw [List.getElem?_append_right (by simp; omega), List.length_singleton]
  by_cases c5 : i < 33089
  · simp only [c5, ↓reduceIte]; rw [List.getElem?_append_left (by omega)]; try simp only [Nat.sub_sub, Nat.reduceAdd]
  simp only [c5, ↓reduceIte]; rw [List.getElem?_append_right (by omega), l5]; try simp only [Nat.sub_sub, Nat.reduceAdd]
  by_cases c6 : i < 37149
  · simp only [c6, ↓reduceIte]; rw [List.getElem?_append_left (by omega)]; try simp only [Nat.sub_sub, Nat.reduceAdd]
  simp only [c6, ↓reduceIte]; rw [List.getElem?_append_right (by omega), l6]; try simp only [Nat.sub_sub, Nat.reduceAdd]
  by_cases c7 : i < 107261
  · simp only [c7, ↓reduceIte]; rw [List.getElem?_append_left (by omega)]; try simp only [Nat.sub_sub, Nat.reduceAdd]
  simp only [c7, ↓reduceIte]; rw [List.getElem?_append_right (by omega), l7]; try simp only [Nat.sub_sub, Nat.reduceAdd]
  by_cases c8 : i < 1384189
  · simp only [c8, ↓reduceIte]; rw [List.getElem?_append_left (by omega)]; try simp only [Nat.sub_sub, Nat.reduceAdd]
  simp only [c8, ↓reduceIte]; rw [List.getElem?_append_right (by omega), l8]; try simp only [Nat.sub_sub, Nat.reduceAdd]
  try simp only [Nat.sub_sub, Nat.reduceAdd]

end Shim.Proof.A2
