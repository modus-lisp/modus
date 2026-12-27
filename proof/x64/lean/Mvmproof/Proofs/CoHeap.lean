import Mvmproof.Proofs.CoInv
import Mvmproof.Proofs.Path

/-!
# What the program counts on when the collector has run

The collector moves objects.  `Moved` says, of a collection at which the program knew the words `r` in its registers and on its stack: what it makes of a word
(`a.mv`), which words it rewrites, where the objects are after it, and where new ones go.  Of the objects it speaks of those that can be reached (`Live`) from
those words and from the three roots the code here reads; and of a reached word with a pointer's tag it takes for granted that it is a pointer, to an object that is there.
That the collector does what is said here is not proved.
-/
namespace Mvmproof.Co
variable [Gca]
open Mvmproof

/-- The words in low memory that point to objects: the globals table, the globals cache, the vector of constants. -/
def Rts : List UInt64 := [268435584, 268439456, 268439472]

section
variable (H : UInt64 → Prop)

/-- `w` points into the bytes `H`, where objects live, with the tag of a cons or of an object. -/
def PtrC (w : UInt64) : Prop := w &&& 15 = 1 ∧ H (w - 1)
def PtrO (w : UInt64) : Prop := w &&& 15 = 9 ∧ H (w - 9)

/-- Objects of tagged words: vectors, symbols, closures. -/
def boxed (hd : UInt64) : Prop := hd &&& 255 = 50 ∨ hd &&& 255 = 80 ∨ hd &&& 255 = 82

variable (r : Roots) (M : Nat → UInt8)

/-- The words that can be reached. -/
inductive Live : UInt64 → Prop
  | reg {i w} : r.reg i = some w → Live w
  | stk {w} : r.stk w → Live w
  | root {a} : a ∈ Rts → Live (readZ M a 8)
  | car {w} : Live w → PtrC H w → Live (readZ M (w - 1) 8)
  | cdr {w} : Live w → PtrC H w → Live (readZ M (w + 7) 8)
  | el {w} {i : Nat} : Live w → PtrO H w → boxed (readZ M (w - 9) 8) → i < (readZ M (w - 9) 8).toNat / 256 → Live (readZ M (w + 7 + UInt64.ofNat (8 * i)) 8)

variable (ρ : UInt64 → UInt64)

/-- The word at `p`, of a reached object, is at `p'` after the collection. -/
inductive Slot : UInt64 → UInt64 → Prop
  | car {w} : Live H r M w → PtrC H w → Slot (w - 1) (ρ w - 1)
  | cdr {w} : Live H r M w → PtrC H w → Slot (w + 7) (ρ w + 7)
  | hd {w} : Live H r M w → PtrO H w → boxed (readZ M (w - 9) 8) → Slot (w - 9) (ρ w - 9)
  | el {w} {i : Nat} : Live H r M w → PtrO H w → boxed (readZ M (w - 9) 8) → i < (readZ M (w - 9) 8).toNat / 256 → Slot (w + 7 + UInt64.ofNat (8 * i)) (ρ w + 7 + UInt64.ofNat (8 * i))
end

/-- **What is asked of a collection.**  `Y`: whose stacks and windows are where.  `H`: the bytes objects live in.  `Ch`: the program's bytes elsewhere that the collector
may write, its own words, the values on the binding stacks and the like.  `M` is memory before, `a.oput M` after, off the stacks; `h1` where the free part of the new space ends. -/
structure Moved {ι : Type} (Y : Lay ι) (H Ch : UInt64 → Prop) (r : Roots) (M : Nat → UInt8) (a : Ans) (h1 : Nat) : Prop where
  /-- a word that points to no object stays -/
  fix : ∀ w, ¬ PtrC H w → ¬ PtrO H w → a.mv w = w
  /-- a pointer keeps its tag -/
  tag : ∀ w, Live H r M w → PtrC H w ∨ PtrO H w → a.mv w &&& 15 = w &&& 15
  /-- each word of a reached object is there, and is what the collection made of the word it was; it is not in the free part -/
  slot : ∀ p p', Slot H r M a.mv p p' → (∀ i : Nat, i < 8 → H (p' + i.toUInt64) ∧ ¬ ((a.reg 12).toNat ≤ (p' + i.toUInt64).toNat ∧ (p' + i.toUInt64).toNat < h1)) ∧ readZ (a.oput M) p' 8 = a.mv (readZ M p 8)
  /-- no two at one place -/
  inj : ∀ p q p', Slot H r M a.mv p p' → Slot H r M a.mv q p' → p = q
  root : ∀ b ∈ Rts, readZ (a.oput M) b 8 = a.mv (readZ M b 8)
  /-- the rest of memory is as it was (`Ch` has the bytes of the roots, too) -/
  rest : ∀ y : UInt64, Y.O y → (∀ k, ¬ CcW (Y.fs k) y) → ¬ H y → ¬ Ch y → a.oput M y.toNat = M y.toNat
  /-- the free part: the allocation pointer is there, below the limit, which leaves room for what a passed check allows; both in the region the collector's words describe -/
  free : ∀ y : UInt64, (a.reg 12).toNat ≤ y.toNat → y.toNat < h1 → H y
  al : (a.reg 12).toNat % 16 = 0
  room : (a.reg 12).toNat < (a.reg 14).toNat
  top : (a.reg 14).toNat + 4096 ≤ h1
  lo : (readZ (a.oput M) 268435520 8).toNat ≤ (a.reg 12).toNat
  hi : (a.reg 14).toNat + 4096 ≤ (readZ (a.oput M) 268435520 8).toNat + (readZ (a.oput M) 268435536 8).toNat ∧ (readZ (a.oput M) 268435520 8).toNat + (readZ (a.oput M) 268435536 8).toNat < 2 ^ 61

section
variable {ι : Type} {Y : Lay ι} {H Ch : UInt64 → Prop} {r : Roots} {M : Nat → UInt8} {a : Ans} {h1 : Nat}

theorem ptr_low {w : UInt64} (h : w &&& 7 ≠ 1) : ¬ PtrC H w ∧ ¬ PtrO H w := by
  have k : w &&& 7 = w &&& 15 &&& 7 := by rw [UInt64.and_assoc]; rfl
  constructor <;> rintro ⟨e, -⟩ <;> rw [k, e] at h <;> exact h rfl

theorem Moved.even (h : Moved Y H Ch r M a h1) {w : UInt64} (e : w.toNat % 2 = 0) : a.mv w = w := by
  have : w &&& 7 ≠ 1 := fun q => by
    have q := congrArg UInt64.toNat q
    rw [UInt64.toNat_and, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at q
    have : (1 : UInt64).toNat = 1 := rfl
    omega
  exact h.fix w (ptr_low this).1 (ptr_low this).2
theorem Moved.low (h : Moved Y H Ch r M a h1) {w : UInt64} (e : w &&& 7 ≠ 1) : a.mv w = w := h.fix w (ptr_low e).1 (ptr_low e).2

/-- A reached word of memory that has moved. -/
theorem Moved.rd (h : Moved Y H Ch r M a h1) {p p' v : UInt64} (s : Slot H r M a.mv p p') (e : readZ M p 8 = v) : readZ (a.oput M) p' 8 = a.mv v := by rw [(h.slot p p' s).2, e]
end

/-- `n` bytes at `a` where no objects live and the collector does not write. -/
def Fix (H Ch : UInt64 → Prop) (a : UInt64) (n : Nat) : Prop := ∀ i : Nat, i < n → ¬ H (a + i.toUInt64) ∧ ¬ Ch (a + i.toUInt64)

/-- The words of low memory and of the control page the coroutine code reads. -/
def lowW (G : Gc) : List (UInt64 × Nat) :=
  [(268438968, 4), (268438880, 8), (268588933, 1), (268587077, 1), (stopFlag, 8), (268438952, 8), (268439544, 4), (268439304, 8), (shrW G.c 1, 8), (shrW (G.c + 64) 1, 8)]

/-- Those stay, and those of a computation's window and its filter. -/
structure Stl (H Ch : UInt64 → Prop) (G : Gc) (md : Nat) (wf fs gs : UInt64) : Prop where
  low : ∀ q ∈ lowW G, Fix H Ch q.1 q.2
  top : ∀ x : UInt64, x.toNat % 2 = 0 → x.toNat < 128 → Fix H Ch (shrW (G.c + (mulW x 16 + 18432)) 1) 8
  gs : Fix H Ch (gs + 16) 8
  self : Fix H Ch (fs + 268438576) 8
  win : md = 2 → ∀ o ∈ [(268438624 : UInt64), 268438640], Fix H Ch (fs + o) 8
  cnt : md = 2 → ∀ k : UInt64, Fix H Ch (shrW ((k &&& 8190) + wf) 1) 1

/-! ## A program's view of the heap, before and after -/

/-- None of the eight bytes at `a` is in `W`. -/
def Off (W : UInt64 → Prop) (a : UInt64) : Prop := ∀ i : Nat, i < 8 → ¬ W (a + i.toUInt64)

section
variable (H : UInt64 → Prop) (X : List UInt64) (W : UInt64 → Prop) (M : Nat → UInt8)

/-- The words that can be reached from the three roots and from `X`, through words that are not in `W`. -/
inductive Lk : UInt64 → Prop
  | root {b} : b ∈ Rts → Lk (readZ M b 8)
  | kn {w} : w ∈ X → Lk w
  | car {w} : Lk w → PtrC H w → Off W (w - 1) → Lk (readZ M (w - 1) 8)
  | cdr {w} : Lk w → PtrC H w → Off W (w + 7) → Lk (readZ M (w + 7) 8)
  | el {w} {i : Nat} : Lk w → PtrO H w → boxed (readZ M (w - 9) 8) → Off W (w - 9) → i < (readZ M (w - 9) 8).toNat / 256 → Off W (w + 7 + UInt64.ofNat (8 * i)) → Lk (readZ M (w + 7 + UInt64.ofNat (8 * i)) 8)

theorem Lk.live {H W : UInt64 → Prop} {X : List UInt64} {M : Nat → UInt8} {w : UInt64} (h : Lk H X W M w) {r : Roots} (hX : ∀ w ∈ X, Live H r M w) : Live H r M w := by
  induction h with
  | root h => exact .root h
  | kn h => exact hX _ h
  | car _ p _ ih => exact .car ih p
  | cdr _ p _ ih => exact .cdr ih p
  | el _ p b _ l _ ih => exact .el ih p b l

/-- **What memory `M0` had is in `M1`**, `ρ` what became of a word: of the objects, those reached through words not in `W0`, of whose words those not in `W0` are, at their new places, not in `W1`;
of the rest of memory, the bytes in neither `W0` nor `Ch`. -/
structure Cor (Ch W0 W1 : UInt64 → Prop) (M0 M1 : Nat → UInt8) (ρ : UInt64 → UInt64) : Prop where
  fix : ∀ w, ¬ PtrC H w → ¬ PtrO H w → ρ w = w
  tg : ∀ {w}, Lk H X W0 M0 w → PtrC H w ∨ PtrO H w → ρ w &&& 15 = w &&& 15
  pc : ∀ {w}, Lk H X W0 M0 w → PtrC H w → PtrC H (ρ w)
  po : ∀ {w}, Lk H X W0 M0 w → PtrO H w → boxed (readZ M0 (w - 9) 8) → Off W0 (w - 9) → PtrO H (ρ w)
  root : ∀ b ∈ Rts, Off W1 b ∧ readZ M1 b 8 = ρ (readZ M0 b 8)
  car : ∀ {w}, Lk H X W0 M0 w → PtrC H w → Off W0 (w - 1) → Off W1 (ρ w - 1) ∧ readZ M1 (ρ w - 1) 8 = ρ (readZ M0 (w - 1) 8)
  cdr : ∀ {w}, Lk H X W0 M0 w → PtrC H w → Off W0 (w + 7) → Off W1 (ρ w + 7) ∧ readZ M1 (ρ w + 7) 8 = ρ (readZ M0 (w + 7) 8)
  hd : ∀ {w}, Lk H X W0 M0 w → PtrO H w → boxed (readZ M0 (w - 9) 8) → Off W0 (w - 9) → Off W1 (ρ w - 9) ∧ readZ M1 (ρ w - 9) 8 = readZ M0 (w - 9) 8
  el : ∀ {w} {i : Nat}, Lk H X W0 M0 w → PtrO H w → boxed (readZ M0 (w - 9) 8) → Off W0 (w - 9) → i < (readZ M0 (w - 9) 8).toNat / 256 → Off W0 (w + 7 + UInt64.ofNat (8 * i)) →
    Off W1 (ρ w + 7 + UInt64.ofNat (8 * i)) ∧ readZ M1 (ρ w + 7 + UInt64.ofNat (8 * i)) 8 = ρ (readZ M0 (w + 7 + UInt64.ofNat (8 * i)) 8)
  rest : ∀ {y : UInt64}, ¬ W0 y → ¬ H y → ¬ Ch y → ¬ W1 y ∧ M1 y.toNat = M0 y.toNat
end

section
variable {H Ch W0 W1 W2 : UInt64 → Prop} {X : List UInt64} {M0 M1 M2 : Nat → UInt8} {ρ σ : UInt64 → UInt64}

theorem Cor.lk (C : Cor H X Ch W0 W1 M0 M1 ρ) {w : UInt64} (h : Lk H X W0 M0 w) : Lk H (X.map ρ) W1 M1 (ρ w) := by
  induction h with
  | root h => rw [← (C.root _ h).2]; exact .root h
  | kn h => exact .kn (List.mem_map_of_mem h)
  | car l p o ih => obtain ⟨o', e⟩ := C.car l p o; rw [← e]; exact .car ih (C.pc l p) o'
  | cdr l p o ih => obtain ⟨o', e⟩ := C.cdr l p o; rw [← e]; exact .cdr ih (C.pc l p) o'
  | el l p b oh hi o ih =>
    obtain ⟨o', e⟩ := C.el l p b oh hi o
    obtain ⟨oh', eh⟩ := C.hd l p b oh
    rw [← e]; exact .el ih (C.po l p b oh) (by rw [eh]; exact b) oh' (by rw [eh]; exact hi) o'

theorem Cor.trans (C : Cor H X Ch W0 W1 M0 M1 ρ) (D : Cor H (X.map ρ) Ch W1 W2 M1 M2 σ) : Cor H X Ch W0 W2 M0 M2 (fun w => σ (ρ w)) where
  fix w a b := by show σ (ρ w) = w; rw [C.fix w a b, D.fix w a b]
  tg {w} l p := by
    show σ (ρ w) &&& 15 = _
    by_cases q : PtrC H (ρ w) ∨ PtrO H (ρ w)
    · rw [D.tg (C.lk l) q, C.tg l p]
    · rw [D.fix _ (fun h => q (.inl h)) fun h => q (.inr h), C.tg l p]
  pc l p := D.pc (C.lk l) (C.pc l p)
  po l p b o := by obtain ⟨o', e⟩ := C.hd l p b o; exact D.po (C.lk l) (C.po l p b o) (by rw [e]; exact b) o'
  root b h := ⟨(D.root b h).1, (D.root b h).2.trans (congrArg σ (C.root b h).2)⟩
  car l p o := by obtain ⟨o', e⟩ := C.car l p o; obtain ⟨o2, e2⟩ := D.car (C.lk l) (C.pc l p) o'; exact ⟨o2, e2.trans (congrArg σ e)⟩
  cdr l p o := by obtain ⟨o', e⟩ := C.cdr l p o; obtain ⟨o2, e2⟩ := D.cdr (C.lk l) (C.pc l p) o'; exact ⟨o2, e2.trans (congrArg σ e)⟩
  hd l p b o := by obtain ⟨o', e⟩ := C.hd l p b o; obtain ⟨o2, e2⟩ := D.hd (C.lk l) (C.po l p b o) (by rw [e]; exact b) o'; exact ⟨o2, e2.trans e⟩
  el l p b oh hi o := by
    obtain ⟨oh', eh⟩ := C.hd l p b oh
    obtain ⟨o', e⟩ := C.el l p b oh hi o
    obtain ⟨o2, e2⟩ := D.el (C.lk l) (C.po l p b oh) (by rw [eh]; exact b) oh' (by rw [eh]; exact hi) o'
    exact ⟨o2, e2.trans (congrArg σ e)⟩
  rest a b c := by obtain ⟨a', e⟩ := C.rest a b c; obtain ⟨a2, e2⟩ := D.rest a' b c; exact ⟨a2, e2.trans e⟩

/-- Writes to the bytes `W0`. -/
theorem Cor.of_eq (hW : ∀ y, W1 y → W0 y) (hM : ∀ y : UInt64, ¬ W0 y → M1 y.toNat = M0 y.toNat) (rt : ∀ b ∈ Rts, Off W0 b) : Cor H X Ch W0 W1 M0 M1 _root_.id := by
  have k : ∀ {a}, Off W0 a → Off W1 a ∧ readZ M1 a 8 = readZ M0 a 8 := fun o => ⟨fun i hi q => o i hi (hW _ q), readZ_congr fun i hi => hM _ (o i hi)⟩
  exact ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ p => p, fun _ p _ _ => p, fun b h => k (rt b h), fun _ _ o => k o, fun _ _ o => k o, fun _ _ _ o => k o, fun _ _ _ _ _ o => k o, fun o _ _ => ⟨fun q => o (hW _ q), hM _ o⟩⟩

/-- A header is no pointer. -/
theorem boxed_low {hd : UInt64} (h : boxed hd) : hd &&& 7 ≠ 1 := by
  have k : hd &&& 7 = hd &&& 255 &&& 7 := by rw [UInt64.and_assoc]; rfl
  rw [k]; rcases h with h | h | h <;> rw [h] <;> decide

/-- **A collection.** -/
theorem Moved.cor {ι : Type} {Y : Lay ι} {r : Roots} {a : Ans} {h1 : Nat} (m : Moved Y H Ch r M0 a h1) (hX : ∀ w ∈ X, Live H r M0 w)
    (hW : ∀ p p', Slot H r M0 a.mv p p' → Off W0 p → (∀ i : Nat, i < 8 → H (p' + i.toUInt64) ∧ ¬ ((a.reg 12).toNat ≤ (p' + i.toUInt64).toNat ∧ (p' + i.toUInt64).toNat < h1)) → Off W1 p')
    (rt : ∀ b ∈ Rts, Off W1 b) (h0 : ∀ y, ¬ W0 y → Y.O y ∧ ∀ k, ¬ CcW (Y.fs k) y) (hr : ∀ y, ¬ W0 y → ¬ H y → ¬ Ch y → ¬ W1 y) : Cor H X Ch W0 W1 M0 (a.oput M0) a.mv := by
  have k : ∀ {p p'}, Slot H r M0 a.mv p p' → Off W0 p → Off W1 p' ∧ readZ (a.oput M0) p' 8 = a.mv (readZ M0 p 8) := fun s o => ⟨hW _ _ s o (m.slot _ _ s).1, (m.slot _ _ s).2⟩
  have z : ∀ {p p'}, Slot H r M0 a.mv p p' → H p' := fun {p p'} s => by have := ((m.slot _ _ s).1 0 (by decide)).1; rwa [show ((0 : Nat).toUInt64) = 0 from rfl, UInt64.add_zero] at this
  exact
    { fix := m.fix
      tg := fun l p => m.tag _ (l.live hX) p
      pc := fun l p => ⟨(m.tag _ (l.live hX) (.inl p)).trans p.1, z (.car (l.live hX) p)⟩
      po := fun l p b _ => ⟨(m.tag _ (l.live hX) (.inr p)).trans p.1, z (.hd (l.live hX) p b)⟩
      root := fun b h => ⟨rt b h, m.root b h⟩
      car := fun l p o => k (.car (l.live hX) p) o
      cdr := fun l p o => k (.cdr (l.live hX) p) o
      hd := fun l p b o => by have := k (.hd (l.live hX) p b) o; rwa [m.low (boxed_low b)] at this
      el := fun l p b _ hi o => k (.el (l.live hX) p b hi) o
      rest := fun o h c => ⟨hr _ o h c, m.rest _ (h0 _ o).1 (h0 _ o).2 h c⟩ }

theorem Cor.low (C : Cor H X Ch W0 W1 M0 M1 ρ) {w : UInt64} (e : w &&& 7 ≠ 1) : ρ w = w := C.fix w (ptr_low e).1 (ptr_low e).2
theorem even_low {w : UInt64} (e : w.toNat % 2 = 0) : w &&& 7 ≠ 1 := fun q => by
  have q := congrArg UInt64.toNat q
  rw [UInt64.toNat_and, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at q
  have : (1 : UInt64).toNat = 1 := rfl
  omega
end

/-! ## The coroutine code's objects -/
section
variable {X : List UInt64} {Ch W0 W1 : UInt64 → Prop} {M0 M1 : Nat → UInt8} {ρ : UInt64 → UInt64} {E : Env} {W W' : UInt64 → Prop} {G : Gc} {fs : UInt64}

/-- What is counted on, before (`W`) and after (`W'`), in the terms of a `Cor`. -/
structure Tr (X : List UInt64) (Ch W0 W1 : UInt64 → Prop) (M0 M1 : Nat → UInt8) (ρ : UInt64 → UInt64) (E : Env) (W W' : UInt64 → Prop) (G : Gc) (fs : UInt64) : Prop where
  C : Cor G.hb X Ch W0 W1 M0 M1 ρ
  i0 : ∀ y, E.O y → ¬ CcW fs y → ¬ W y → ¬ W0 y
  i1 : ∀ y, ¬ W1 y → E.O y ∧ ¬ CcW fs y ∧ ¬ W' y
  nb : ¬ G.hb 0xDEAD0000 ∧ ¬ G.hb 0xDEAD1000

variable (T : Tr X Ch W0 W1 M0 M1 ρ E W W' G fs)
include T

theorem Tr.off {a v : UInt64} (h : Wd E W fs M0 a 8 v) : Off W0 a := fun i hi => T.i0 _ (h.1 i hi).1 (h.1 i hi).2.1 (h.1 i hi).2.2
theorem Tr.wd {a v : UInt64} (o : Off W1 a) (e : readZ M1 a 8 = v) : Wd E W' fs M1 a 8 v := ⟨fun i hi => T.i1 _ (o i hi), e⟩
/-- Elsewhere than in the heap. -/
theorem Tr.st {a v : UInt64} {n : Nat} (h : Wd E W fs M0 a n v) (hs : ∀ i : Nat, i < n → ¬ G.hb (a + i.toUInt64) ∧ ¬ Ch (a + i.toUInt64)) : Wd E W' fs M1 a n v := by
  have k := fun i hi => T.C.rest (T.i0 _ (h.1 i hi).1 (h.1 i hi).2.1 (h.1 i hi).2.2) (hs i hi).1 (hs i hi).2
  exact ⟨fun i hi => T.i1 _ (k i hi).1, (readZ_congr fun i hi => (k i hi).2).trans h.2⟩
theorem Tr.nil : ρ nilWord = nilWord := T.C.fix _ (fun h => T.nb.1 h.2) fun h => absurd h.1 (by decide)
theorem Tr.nnc {w : UInt64} (h : PtrC G.hb w) : w ≠ nilWord := fun e => T.nb.1 (by have := h.2; rwa [e] at this)
theorem Tr.nno {w : UInt64} (h : PtrO G.hb w) : isObj w nilWord = true ∧ w ≠ nilWord ∧ w.toNat % 2 = 1 := by
  refine ⟨?_, fun e => absurd (e ▸ h.1) (by decide), ?_⟩
  · unfold isObj
    rw [show (w &&& 0xF) = 9 from h.1]
    have : w ≠ nilWord + 0x1008 := fun e => T.nb.2 (by have := h.2; rwa [e] at this)
    simpa using this
  · have e := congrArg UInt64.toNat h.1
    rw [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at e
    have : (9 : UInt64).toNat = 9 := rfl
    omega
theorem Tr.root {b v : UInt64} (hb : b ∈ Rts) (h : Wd E W fs M0 b 8 v) : Wd E W' fs M1 b 8 (ρ v) ∧ Lk G.hb X W0 M0 v := by
  obtain ⟨o, e⟩ := T.C.root b hb
  rw [h.eq] at e
  exact ⟨T.wd o e, by rw [← h.eq]; exact .root hb⟩
theorem Tr.car {a v : UInt64} (h : Car E W G fs M0 a v) (l : Lk G.hb X W0 M0 a) : Car E W' G fs M1 (ρ a) (ρ v) ∧ Lk G.hb X W0 M0 v := by
  have p : PtrC G.hb a := ⟨h.tag, h.hp⟩
  have o := T.off h.at_
  obtain ⟨o', e⟩ := T.C.car l p o
  have p' := T.C.pc l p
  rw [h.at_.eq] at e
  exact ⟨⟨T.nnc p', p'.1, T.wd o' e, p'.2⟩, by rw [← h.at_.eq]; exact .car l p o⟩
theorem Tr.cdr {a v : UInt64} (h : Cdr E W G fs M0 a v) (l : Lk G.hb X W0 M0 a) : Cdr E W' G fs M1 (ρ a) (ρ v) ∧ Lk G.hb X W0 M0 v := by
  have p : PtrC G.hb a := ⟨h.tag, h.hp⟩
  have o := T.off h.at_
  obtain ⟨o', e⟩ := T.C.cdr l p o
  have p' := T.C.pc l p
  rw [h.at_.eq] at e
  exact ⟨⟨T.nnc p', p'.1, T.wd o' e, p'.2⟩, by rw [← h.at_.eq]; exact .cdr l p o⟩

omit T in
/-- An object `v` with the header `L`. -/
structure Vc (E : Env) (W : UInt64 → Prop) (G : Gc) (fs : UInt64) (M : Nat → UInt8) (v L : UInt64) : Prop where
  tag : v &&& 15 = 9
  hdr : Wd E W fs M (v - 9) 8 L
  bx : boxed L
  hp : G.hb (v - 9)
omit T in
theorem isObj_tag {v : UInt64} (h : isObj v nilWord = true) : v &&& 15 = 9 := by
  unfold isObj at h
  rw [Bool.and_eq_true] at h
  exact beq_iff_eq.mp h.1
theorem Tr.vc {v L : UInt64} (h : Vc E W G fs M0 v L) (l : Lk G.hb X W0 M0 v) : Vc E W' G fs M1 (ρ v) L := by
  have p : PtrO G.hb v := ⟨h.tag, h.hp⟩
  have b : boxed (readZ M0 (v - 9) 8) := by rw [h.hdr.eq]; exact h.bx
  have p' := T.C.po l p b (T.off h.hdr)
  obtain ⟨o', e⟩ := T.C.hd l p b (T.off h.hdr)
  rw [h.hdr.eq] at e
  exact ⟨p'.1, T.wd o' e, h.bx, p'.2⟩
/-- Its word `i`, at the offset `o`. -/
theorem Tr.el {v L x o : UInt64} {i : Nat} (h : Vc E W G fs M0 v L) (l : Lk G.hb X W0 M0 v) (hi : i < L.toNat / 256) (eo : 7 + UInt64.ofNat (8 * i) = o) (hx : Wd E W fs M0 (v + o) 8 x) :
    Wd E W' fs M1 (ρ v + o) 8 (ρ x) ∧ Lk G.hb X W0 M0 x := by
  have p : PtrO G.hb v := ⟨h.tag, h.hp⟩
  have b : boxed (readZ M0 (v - 9) 8) := by rw [h.hdr.eq]; exact h.bx
  have hi' : i < (readZ M0 (v - 9) 8).toNat / 256 := by rw [h.hdr.eq]; exact hi
  have a : ∀ w : UInt64, w + 7 + UInt64.ofNat (8 * i) = w + o := fun w => by rw [UInt64.add_assoc, eo]
  have ox : Off W0 (v + 7 + UInt64.ofNat (8 * i)) := by rw [a]; exact T.off hx
  obtain ⟨o', e⟩ := T.C.el l p b (T.off h.hdr) hi' ox
  have lx := Lk.el l p b (T.off h.hdr) hi' ox
  rw [a] at o' e lx
  rw [a, hx.eq] at e
  rw [hx.eq] at lx
  exact ⟨T.wd o' e, lx⟩
/-- A cell of the globals cache. -/
theorem Tr.cell {p p' : Gp} {L off k c : UInt64} {i : Nat} (h : Vc E W G fs M0 p.cv L) (l : Lk G.hb X W0 M0 p.cv) (ep : p'.cv = ρ p.cv) (hi : i < L.toNat / 256) (eo : 7 + UInt64.ofNat (8 * i) = off) (hk : k.toNat % 2 = 0)
    (hc : Cell E W G p fs M0 off k c) : Cell E W' G p' fs M1 off k (ρ c) ∧ Lk G.hb X W0 M0 c := by
  obtain ⟨a, lc⟩ := T.el h l hi eo hc.at_
  obtain ⟨b, -⟩ := T.car ⟨hc.nn, hc.tag, hc.car, hc.hp⟩ lc
  rw [T.C.low (even_low hk)] at b
  exact ⟨⟨by rw [ep]; exact a, b.nn, b.tag, b.at_, b.hp⟩, lc⟩

/-- Another key stays another. -/
theorem Tr.ne {k k' : UInt64} (hk : k &&& 7 ≠ 1) (l : Lk G.hb X W0 M0 k') (n : k' ≠ k) : ρ k' ≠ k := by
  by_cases q : PtrC G.hb k' ∨ PtrO G.hb k'
  · intro e
    have := T.C.tg l q
    rw [e] at this
    exact hk (by rw [show k &&& 7 = k &&& 15 &&& 7 by rw [UInt64.and_assoc]; rfl, this]; rcases q with q | q <;> rw [q.1] <;> rfl)
  · rw [T.C.fix _ (fun h => q (.inl h)) fun h => q (.inr h)]; exact n
end
end Mvmproof.Co
