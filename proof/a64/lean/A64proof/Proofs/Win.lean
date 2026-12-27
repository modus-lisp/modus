import A64proof.Proofs.Cache

/-!
# The handler stack

`Win fs L M`: in memory `M` the handler stack of the thread at `fs` holds `L`, the first of which is whatever was armed
before any handler of the program's: `L.length - 1` frames stored, the last of `L` armed.  The bytes are among the
system's (`Env.Ok.hT`), and no template but the three traps' writes them (`ARep.win`).
-/
namespace A64proof
open Mvmproof

/-- A handler frame: where a longjmp to it lands. -/
structure Hfr where
  sp : UInt64
  fp : UInt64
  ip : UInt64

/-- The thread's address `fs + o`. -/
def at' (fs : UInt64) (o : Nat) : UInt64 := fs + UInt64.ofNat o

def FrAt (fs : UInt64) (M : Nat → UInt8) (o : Nat) (f : Hfr) : Prop :=
  read64 M (at' fs o) = f.sp ∧ read64 M (at' fs (o + 8)) = f.fp ∧ read64 M (at' fs (o + 16)) = f.ip

def hArm : Nat := 0x10000180
def hDep : Nat := 0x10010000
def hFrm (i : Nat) : Nat := 0x10010008 + 24 * i

/-- `L` stored, all of it. -/
def Stored (fs : UInt64) (L : List Hfr) (M : Nat → UInt8) : Prop :=
  read64 M (at' fs hDep) = UInt64.ofNat L.length ∧ ∀ i f, L[i]? = some f → FrAt fs M (hFrm i) f

/-- `L ++ [f]`: `L` stored and `f` armed. -/
def Win (fs : UInt64) (L : List Hfr) (M : Nat → UInt8) : Prop :=
  ∃ L0 f, L = L0 ++ [f] ∧ L0.length ≤ 170 ∧ Stored fs L0 M ∧ FrAt fs M hArm f

/-! ## The bytes -/

/-- The lemmas about stores ask for a frame size; any will do. -/
local instance : Loc := Loc.of 0 (by decide)

theorem at_byte (fs y : UInt64) {o : Nat} (ho : o < 2 ^ 32) : (y - at' fs o).toNat = ((y - fs).toNat + 2 ^ 64 - o) % 2 ^ 64 := by
  unfold at'
  have := y.toNat_lt; have := fs.toNat_lt
  rw [toNat_sub, toNat_sub, toNat_add, UInt64.toNat_ofNat']; omega

theorem at_sub (fs : UInt64) {o i : Nat} (ho : o + i < 2 ^ 64) : (at' fs o + i.toUInt64 - fs).toNat = o + i := by
  unfold at'
  have := fs.toNat_lt
  rw [toNat_sub, toNat_add, toNat_add, UInt64.toNat_ofNat', show i.toUInt64.toNat = i by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega]
  omega

/-- A byte outside the word. -/
theorem at_out (M : Nat → UInt8) {fs v y : UInt64} {o : Nat} (ho : o < 2 ^ 32) (h : (y - fs).toNat < o ∨ o + 8 ≤ (y - fs).toNat) :
    write64 M (at' fs o) v y.toNat = M y.toNat := by
  rw [← writeN_8]; refine writeN_out _ ?_
  have := (y - fs).toNat_lt
  rw [at_byte fs y ho]; omega

/-- A word beside the word. -/
theorem at_ne (M : Nat → UInt8) {fs v : UInt64} {o p : Nat} (ho : o < 2 ^ 32) (hp : p < 2 ^ 32) (h : p + 8 ≤ o ∨ o + 8 ≤ p) :
    read64 (write64 M (at' fs o) v) (at' fs p) = read64 M (at' fs p) :=
  read64_agree fun i hi => at_out M ho (by rw [at_sub fs (by omega)]; omega)

theorem hw_iff (fs y : UInt64) : Hw fs y ↔ (0x10000180 ≤ (y - fs).toNat ∧ (y - fs).toNat < 0x10000198) ∨
    (0x10010000 ≤ (y - fs).toNat ∧ (y - fs).toNat < 0x10010FF8) := by
  have h1 := at_byte fs y (o := 0x10000180) (by decide)
  have h2 := at_byte fs y (o := 0x10010000) (by decide)
  unfold at' at h1 h2
  have := (y - fs).toNat_lt
  unfold Hw; rw [h1, h2]; omega

theorem hs_iff (fs y : UInt64) : Hs fs y ↔ (0x1000FFF0 ≤ (y - fs).toNat ∧ (y - fs).toNat < 0x1000FFF8) ∨
    (0x10000C10 ≤ (y - fs).toNat ∧ (y - fs).toNat < 0x10000C28) := by
  have h1 := at_byte fs y (o := 0x1000FFF0) (by decide)
  have h2 := at_byte fs y (o := 0x10000C10) (by decide)
  unfold at' at h1 h2
  have := (y - fs).toNat_lt
  unfold Hs; rw [h1, h2]; omega

/-- A word of these bytes reads the same in memories that agree on them. -/
theorem read_hw {fs : UInt64} {M M' : Nat → UInt8} (h : ∀ x : UInt64, Hw fs x → M' x.toNat = M x.toNat) {o : Nat}
    (ho : (0x10000180 ≤ o ∧ o + 8 ≤ 0x10000198) ∨ (0x10010000 ≤ o ∧ o + 8 ≤ 0x10010FF8)) : read64 M' (at' fs o) = read64 M (at' fs o) :=
  read64_agree fun i hi => h _ ((hw_iff fs _).mpr (by rw [at_sub fs (by omega)]; omega))

theorem Win.congr {fs : UInt64} {L : List Hfr} {M M' : Nat → UInt8} (h : ∀ x : UInt64, Hw fs x → M' x.toNat = M x.toNat)
    (hW : Win fs L M) : Win fs L M' := by
  obtain ⟨L0, f, e, hl, ⟨h1, h2⟩, h3⟩ := hW
  refine ⟨L0, f, e, hl, ⟨(read_hw h (by unfold hDep; omega)).trans h1, fun i g hg => ?_⟩, ?_⟩
  · have hi := (List.getElem?_eq_some_iff.mp hg).1
    obtain ⟨a, b, d⟩ := h2 i g hg
    exact ⟨(read_hw h (by unfold hFrm; omega)).trans a, (read_hw h (by unfold hFrm; omega)).trans b, (read_hw h (by unfold hFrm; omega)).trans d⟩
  · obtain ⟨a, b, d⟩ := h3
    exact ⟨(read_hw h (by unfold hArm; omega)).trans a, (read_hw h (by unfold hArm; omega)).trans b, (read_hw h (by unfold hArm; omega)).trans d⟩

/-! ## What the routines do to it -/

/-- The three words at `s` copied to `d`. -/
def copyM (fs : UInt64) (s d : Nat) (M : Nat → UInt8) : Nat → UInt8 :=
  write64 (write64 (write64 M (at' fs d) (read64 M (at' fs s))) (at' fs (d + 8)) (read64 M (at' fs (s + 8)))) (at' fs (d + 16)) (read64 M (at' fs (s + 16)))

theorem copyM_out {fs : UInt64} {s d : Nat} {M : Nat → UInt8} (hd : d < 2 ^ 31) {y : UInt64} (h : (y - fs).toNat < d ∨ d + 24 ≤ (y - fs).toNat) :
    copyM fs s d M y.toNat = M y.toNat := by
  unfold copyM; rw [at_out _ (by omega) (by omega), at_out _ (by omega) (by omega), at_out _ (by omega) (by omega)]

theorem copyM_ne {fs : UInt64} {s d p : Nat} {M : Nat → UInt8} (hd : d < 2 ^ 31) (hp : p < 2 ^ 31) (h : p + 8 ≤ d ∨ d + 24 ≤ p) :
    read64 (copyM fs s d M) (at' fs p) = read64 M (at' fs p) := by
  unfold copyM; rw [at_ne _ (by omega) (by omega) (by omega), at_ne _ (by omega) (by omega) (by omega), at_ne _ (by omega) (by omega) (by omega)]

theorem copyM_fr {fs : UInt64} {s d : Nat} {M : Nat → UInt8} (hd : d < 2 ^ 31) {f : Hfr} (h : FrAt fs M s f) : FrAt fs (copyM fs s d M) d f := by
  obtain ⟨a, b, e⟩ := h
  unfold copyM
  refine ⟨?_, ?_, ?_⟩
  · rw [at_ne _ (by omega) (by omega) (by omega), at_ne _ (by omega) (by omega) (by omega), read64_write64]; exact a
  · rw [at_ne _ (by omega) (by omega) (by omega), read64_write64]; exact b
  · rw [read64_write64]; exact e

theorem FrAt.keep {fs : UInt64} {o : Nat} {M M' : Nat → UInt8} {f : Hfr} (h : FrAt fs M o f)
    (k : ∀ p, o ≤ p → p + 8 ≤ o + 24 → read64 M' (at' fs p) = read64 M (at' fs p)) : FrAt fs M' o f :=
  ⟨(k _ (by omega) (by omega)).trans h.1, (k _ (by omega) (by omega)).trans h.2.1, (k _ (by omega) (by omega)).trans h.2.2⟩

/-- `__handler_push` at depth `k` -/
def pushM (fs : UInt64) (k : Nat) (M : Nat → UInt8) : Nat → UInt8 := write64 (copyM fs hArm (hFrm k) M) (at' fs hDep) (UInt64.ofNat (k + 1))
/-- `__handler_pop` to depth `k` -/
def popM (fs : UInt64) (k : Nat) (M : Nat → UInt8) : Nat → UInt8 := copyM fs (hFrm k) hArm (write64 M (at' fs hDep) (UInt64.ofNat k))

theorem Win.push {fs : UInt64} {L : List Hfr} {M : Nat → UInt8} {k : Nat} (hW : Win fs L M) (hL : L.length = k + 1) (hk : k < 170) :
    Stored fs L (pushM fs k M) := by
  obtain ⟨L0, f, rfl, hl, ⟨h1, h2⟩, h3⟩ := hW
  have hk0 : L0.length = k := by simpa using hL
  unfold pushM
  refine ⟨by rw [read64_write64, hL], fun i g hg => ?_⟩
  have hi := (List.getElem?_eq_some_iff.mp hg).1
  rw [hL] at hi
  have kd : ∀ p, hFrm i ≤ p → p + 8 ≤ hFrm i + 24 → read64 (write64 (copyM fs hArm (hFrm k) M) (at' fs hDep) (UInt64.ofNat (k + 1))) (at' fs p) =
      read64 (copyM fs hArm (hFrm k) M) (at' fs p) := fun p p1 p2 => by
    unfold hFrm at p1 p2; exact at_ne _ (by unfold hDep; omega) (by omega) (by unfold hDep; omega)
  by_cases e : i < k
  · rw [List.getElem?_append_left (by omega)] at hg
    refine FrAt.keep (h2 i g hg) fun p p1 p2 => (kd p p1 p2).trans ?_
    unfold hFrm at p1 p2 ⊢; exact copyM_ne (by omega) (by omega) (by omega)
  · have : i = k := by omega
    subst this
    rw [List.getElem?_append_right (by omega), hk0, Nat.sub_self] at hg
    cases hg
    exact FrAt.keep (copyM_fr (by unfold hFrm; omega) h3) kd

/-- The new frame armed. -/
theorem Stored.arm {fs : UInt64} {L : List Hfr} {M M' : Nat → UInt8} {f : Hfr} (h : Stored fs L M) (hL : L.length ≤ 170)
    (hf : FrAt fs M' hArm f) (hM : ∀ x : UInt64, Hw fs x → ¬ (0x10000180 ≤ (x - fs).toNat ∧ (x - fs).toNat < 0x10000198) → M' x.toNat = M x.toNat) :
    Win fs (L ++ [f]) M' := by
  have rd : ∀ {o}, 0x10010000 ≤ o ∧ o + 8 ≤ 0x10010FF8 → read64 M' (at' fs o) = read64 M (at' fs o) := fun ho =>
    read64_agree fun i hi => hM _ ((hw_iff fs _).mpr (by rw [at_sub fs (by omega)]; omega)) (by rw [at_sub fs (by omega)]; omega)
  refine ⟨L, f, rfl, hL, ⟨(rd (by unfold hDep; omega)).trans h.1, fun i g hg => ?_⟩, hf⟩
  have hi := (List.getElem?_eq_some_iff.mp hg).1
  exact (h.2 i g hg).keep fun p p1 p2 => rd (by unfold hFrm at p1 p2; omega)

theorem Win.pop {fs : UInt64} {L : List Hfr} {f : Hfr} {M : Nat → UInt8} {k : Nat} (hW : Win fs (L ++ [f]) M) (hL : L.length = k + 1) :
    Win fs L (popM fs k M) := by
  obtain ⟨L0, g, e, hl, ⟨h1, h2⟩, h3⟩ := hW
  obtain ⟨rfl, -⟩ := List.append_inj' e rfl
  rw [hL] at hl
  have hkl : k < L.length := by omega
  obtain ⟨x, hx⟩ : ∃ x, L[k]? = some x := ⟨L[k], List.getElem?_eq_getElem hkl⟩
  have e : L = L.take k ++ [x] := by
    have := List.take_append_getElem (l := L) (i := k) hkl
    rw [show L.take (k + 1) = L from List.take_of_length_le (by omega)] at this
    rw [List.getElem?_eq_getElem hkl] at hx; cases hx; exact this.symm
  have hl' : (L.take k).length = k := by rw [List.length_take]; omega
  have kd : ∀ p, 0x10010008 ≤ p → p < 2 ^ 31 → read64 (write64 M (at' fs hDep) (UInt64.ofNat k)) (at' fs p) = read64 M (at' fs p) :=
    fun p p1 p2 => at_ne _ (by unfold hDep; omega) (by omega) (by unfold hDep; omega)
  refine ⟨L.take k, x, e, by omega, ⟨?_, fun i g hg => ?_⟩, ?_⟩
  · unfold popM; rw [copyM_ne (by unfold hArm; omega) (by unfold hDep; omega) (by unfold hArm hDep; omega), read64_write64, hl']
  · have hi := (List.getElem?_eq_some_iff.mp hg).1
    rw [List.getElem?_take, if_pos (by omega)] at hg
    refine (h2 i g hg).keep fun p p1 p2 => ?_
    unfold hFrm at p1 p2
    unfold popM; rw [copyM_ne (by unfold hArm; omega) (by omega) (by unfold hArm; omega)]; exact kd p (by omega) (by omega)
  · refine copyM_fr (by unfold hArm; omega) ((h2 k x hx).keep fun p p1 p2 => ?_)
    unfold hFrm at p1 p2; exact kd p (by omega) (by omega)

/-- The depth word. -/
theorem Win.dep {fs : UInt64} {L : List Hfr} {M : Nat → UInt8} {k : Nat} (hW : Win fs L M) (hL : L.length = k + 1) :
    k ≤ 170 ∧ read64 M (at' fs hDep) = UInt64.ofNat k := by
  obtain ⟨L0, g, rfl, hl, ⟨h1, _⟩, _⟩ := hW
  have : L0.length = k := by simpa using hL
  subst this; exact ⟨hl, h1⟩

/-- The armed frame. -/
theorem Win.top {fs : UInt64} {L : List Hfr} {f : Hfr} {M : Nat → UInt8} (hW : Win fs (L ++ [f]) M) : FrAt fs M hArm f := by
  obtain ⟨L0, g, e, _, _, h3⟩ := hW
  obtain ⟨-, e⟩ := List.append_inj' e rfl
  cases e; exact h3

theorem pushM_out {fs : UInt64} {k : Nat} {M : Nat → UInt8} (hk : k < 170) {x : UInt64} (h : ¬ Hw fs x) : pushM fs k M x.toNat = M x.toNat := by
  rw [hw_iff] at h; unfold pushM
  rw [at_out _ (by unfold hDep; omega) (by unfold hDep; omega), copyM_out (by unfold hFrm; omega) (by unfold hFrm; omega)]
theorem popM_out {fs : UInt64} {k : Nat} {M : Nat → UInt8} {x : UInt64} (h : ¬ Hw fs x) : popM fs k M x.toNat = M x.toNat := by
  rw [hw_iff] at h; unfold popM
  rw [copyM_out (by unfold hArm; omega) (by unfold hArm; omega), at_out _ (by unfold hDep; omega) (by unfold hDep; omega)]

end A64proof
