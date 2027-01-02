import Mvmproof.Proofs.CoInv
import Mvmproof.Proofs.Path

/-!
# What the program counts on when the collector has run

The collector moves objects.  `Moved` says, of a collection at which the program knew the words `r` in its registers and on its stack: what it makes of a word
(`a.mv`), which words it rewrites, where the objects are after it, and where new ones go.  Of the objects it speaks of those that can be reached (`Live`) from
those words and from the three roots the code here reads.  A pointer is a word with a pointer's tag and the address of an object that is marked, as for the collector; of other words, whatever their tag, it says no
more than that their tags stay.
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof

/-- The words in low memory that point to objects: the globals table, the globals cache, the vector of constants. -/
def Rts : List UInt64 := [268435584, 268439456, 268439472]

section
variable (H : Obj)

/-- `w` points to one of the objects `H`, with the tag of a cons or of another. -/
def PtrC (w : UInt64) : Prop := w &&& 15 = 1 ∧ H true (w - 1)
def PtrO (w : UInt64) : Prop := w &&& 15 = 9 ∧ H false (w - 9)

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

/-- **What is asked of a collection.**  `Y`: whose stacks and windows are where.  `H`: the bytes objects live in.  `mk`: the objects that the marks in a memory are for.  `Ch`: the program's bytes elsewhere that the collector
may write, its own words, the values on the binding stacks and the like.  `M` is memory before, `a.oput M` after, off the stacks; `h1` where the free part of the new space ends. -/
structure Moved {ι : Type} (Y : Lay ι) (H : UInt64 → Prop) (mk : (Nat → UInt8) → Obj) (Ch : UInt64 → Prop) (r : Roots) (M : Nat → UInt8) (a : Ans) (h1 : Nat) : Prop where
  /-- a word that points to no object stays -/
  fix : ∀ w, ¬ PtrC (mk M) w → ¬ PtrO (mk M) w → a.mv w = w
  /-- a pointer keeps its tag, and points to an object that is marked -/
  ptc : ∀ w, Live (mk M) r M w → PtrC (mk M) w → PtrC (mk (a.oput M)) (a.mv w)
  pto : ∀ w, Live (mk M) r M w → PtrO (mk M) w → PtrO (mk (a.oput M)) (a.mv w)
  /-- each word of a reached object is there, and is what the collection made of the word it was; it is not in the free part -/
  slot : ∀ p p', Slot (mk M) r M a.mv p p' → (∀ i : Nat, i < 8 → H (p' + i.toUInt64) ∧ ¬ ((a.reg 12).toNat ≤ (p' + i.toUInt64).toNat ∧ (p' + i.toUInt64).toNat < h1)) ∧ readZ (a.oput M) p' 8 = a.mv (readZ M p 8)
  /-- no two at one place -/
  inj : ∀ p q p', Slot (mk M) r M a.mv p p' → Slot (mk M) r M a.mv q p' → p = q
  root : ∀ b ∈ Rts, readZ (a.oput M) b 8 = a.mv (readZ M b 8)
  /-- the rest of memory is as it was (`Ch` has the bytes of the roots, too) -/
  rest : ∀ y : UInt64, Y.O y → (∀ k, ¬ CcW (Y.fs k) y) → ¬ H y → ¬ Ch y → a.oput M y.toNat = M y.toNat
  /-- the free part: the allocation pointer is there, below the limit, which leaves room for what a passed check allows; both in the region the collector's words describe -/
  free : ∀ y : UInt64, (a.reg 12).toNat ≤ y.toNat → y.toNat < h1 → H y
  al : (a.reg 12).toNat % 16 = 0
  l8 : (a.reg 14).toNat % 8 = 0
  room : (a.reg 12).toNat < (a.reg 14).toNat
  top : (a.reg 14).toNat + 4096 ≤ h1
  lo : (readZ (a.oput M) 268435520 8).toNat ≤ (a.reg 12).toNat
  hi : (a.reg 14).toNat + 4096 ≤ (readZ (a.oput M) 268435520 8).toNat + (readZ (a.oput M) 268435536 8).toNat ∧ (readZ (a.oput M) 268435520 8).toNat + (readZ (a.oput M) 268435536 8).toNat < 2 ^ 61

section
variable {ι : Type} {Y : Lay ι} {H Ch : UInt64 → Prop} {mk : (Nat → UInt8) → Obj} {P : Obj} {r : Roots} {M : Nat → UInt8} {a : Ans} {h1 : Nat}

theorem ptr_low {w : UInt64} (h : w &&& 7 ≠ 1) : ¬ PtrC P w ∧ ¬ PtrO P w := by
  have k : w &&& 7 = w &&& 15 &&& 7 := by rw [UInt64.and_assoc]; rfl
  constructor <;> rintro ⟨e, -⟩ <;> rw [k, e] at h <;> exact h rfl

theorem Moved.low (h : Moved Y H mk Ch r M a h1) {w : UInt64} (e : w &&& 7 ≠ 1) : a.mv w = w := h.fix w (ptr_low e).1 (ptr_low e).2
theorem Moved.even (h : Moved Y H mk Ch r M a h1) {w : UInt64} (e : w.toNat % 2 = 0) : a.mv w = w := by
  refine h.low fun q => ?_
  have q := congrArg UInt64.toNat q
  rw [UInt64.toNat_and, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at q
  have : (1 : UInt64).toNat = 1 := rfl
  omega
/-- Every reached word keeps its tag. -/
theorem Moved.tag (h : Moved Y H mk Ch r M a h1) {w : UInt64} (l : Live (mk M) r M w) : a.mv w &&& 15 = w &&& 15 := by
  by_cases c : PtrC (mk M) w
  · exact (h.ptc w l c).1.trans c.1.symm
  by_cases o : PtrO (mk M) w
  · exact (h.pto w l o).1.trans o.1.symm
  rw [h.fix w c o]
/-- None becomes one that points to no object, but that one itself. -/
theorem Moved.ne (h : Moved Y H mk Ch r M a h1) {w x : UInt64} (l : Live (mk M) r M w) (hx : ¬ PtrC (mk (a.oput M)) x ∧ ¬ PtrO (mk (a.oput M)) x) (n : w ≠ x) : a.mv w ≠ x := fun e => by
  by_cases c : PtrC (mk M) w
  · exact hx.1 (e ▸ h.ptc w l c)
  by_cases o : PtrO (mk M) w
  · exact hx.2 (e ▸ h.pto w l o)
  exact n ((h.fix w c o).symm.trans e)

/-- A reached word of memory that has moved. -/
theorem Moved.rd (h : Moved Y H mk Ch r M a h1) {p p' v : UInt64} (s : Slot (mk M) r M a.mv p p') (e : readZ M p 8 = v) : readZ (a.oput M) p' 8 = a.mv v := by rw [(h.slot p p' s).2, e]

variable {P Q : Obj} (hP : ∀ k y, P k y → Q k y)
include hP
omit [Hosted] in
theorem PtrC.mono {w : UInt64} (h : PtrC P w) : PtrC Q w := ⟨h.1, hP _ _ h.2⟩
omit [Hosted] in
theorem PtrO.mono {w : UInt64} (h : PtrO P w) : PtrO Q w := ⟨h.1, hP _ _ h.2⟩
theorem Live.mono {w : UInt64} (h : Live P r M w) : Live Q r M w := by
  induction h with
  | reg h => exact .reg h
  | stk h => exact .stk h
  | root h => exact .root h
  | car _ p ih => exact .car ih (p.mono hP)
  | cdr _ p ih => exact .cdr ih (p.mono hP)
  | el _ p b i ih => exact .el ih (p.mono hP) b i
theorem Slot.mono {ρ : UInt64 → UInt64} {p p' : UInt64} (h : Slot P r M ρ p p') : Slot Q r M ρ p p' := by
  cases h with
  | car l p => exact .car (l.mono hP) (p.mono hP)
  | cdr l p => exact .cdr (l.mono hP) (p.mono hP)
  | hd l p b => exact .hd (l.mono hP) (p.mono hP) b
  | el l p b i => exact .el (l.mono hP) (p.mono hP) b i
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
variable (P : Obj) (X : List UInt64) (W : UInt64 → Prop) (M : Nat → UInt8)

/-- The words that can be reached from the three roots and from `X`, through words that are not in `W`. -/
inductive Lk : UInt64 → Prop
  | root {b} : b ∈ Rts → Lk (readZ M b 8)
  | kn {w} : w ∈ X → Lk w
  | car {w} : Lk w → PtrC P w → Off W (w - 1) → Lk (readZ M (w - 1) 8)
  | cdr {w} : Lk w → PtrC P w → Off W (w + 7) → Lk (readZ M (w + 7) 8)
  | el {w} {i : Nat} : Lk w → PtrO P w → boxed (readZ M (w - 9) 8) → Off W (w - 9) → i < (readZ M (w - 9) 8).toNat / 256 → Off W (w + 7 + UInt64.ofNat (8 * i)) → Lk (readZ M (w + 7 + UInt64.ofNat (8 * i)) 8)

theorem Lk.live {P Q : Obj} {W : UInt64 → Prop} {X : List UInt64} {M : Nat → UInt8} {w : UInt64} (h : Lk P X W M w) (hP : ∀ k y, P k y → Q k y) {r : Roots} (hX : ∀ w ∈ X, Live Q r M w) : Live Q r M w := by
  induction h with
  | root h => exact .root h
  | kn h => exact hX _ h
  | car _ p _ ih => exact .car ih (p.mono hP)
  | cdr _ p _ ih => exact .cdr ih (p.mono hP)
  | el _ p b _ l _ ih => exact .el ih (p.mono hP) b l

/-- **What memory `M0` had is in `M1`**, `ρ` what became of a word: of the objects `P`, those reached through words not in `W0`, of whose words those not in `W0` are, at their new places, not in `W1`, and they are
of the objects `P'`; of the rest of memory, the bytes in neither `W0` nor `Ch`. -/
structure Cor (H : UInt64 → Prop) (P P' : Obj) (X : List UInt64) (Ch W0 W1 : UInt64 → Prop) (M0 M1 : Nat → UInt8) (ρ : UInt64 → UInt64) : Prop where
  low : ∀ {w}, w &&& 7 ≠ 1 → ρ w = w
  nil : ρ nilWord = nilWord
  tg : ∀ {w}, Lk P X W0 M0 w → ρ w &&& 15 = w &&& 15
  nn : ∀ {w}, Lk P X W0 M0 w → w ≠ nilWord → ρ w ≠ nilWord
  pc : ∀ {w}, Lk P X W0 M0 w → PtrC P w → PtrC P' (ρ w)
  po : ∀ {w}, Lk P X W0 M0 w → PtrO P w → PtrO P' (ρ w)
  root : ∀ b ∈ Rts, Off W1 b ∧ readZ M1 b 8 = ρ (readZ M0 b 8)
  car : ∀ {w}, Lk P X W0 M0 w → PtrC P w → Off W0 (w - 1) → Off W1 (ρ w - 1) ∧ readZ M1 (ρ w - 1) 8 = ρ (readZ M0 (w - 1) 8)
  cdr : ∀ {w}, Lk P X W0 M0 w → PtrC P w → Off W0 (w + 7) → Off W1 (ρ w + 7) ∧ readZ M1 (ρ w + 7) 8 = ρ (readZ M0 (w + 7) 8)
  hd : ∀ {w}, Lk P X W0 M0 w → PtrO P w → boxed (readZ M0 (w - 9) 8) → Off W0 (w - 9) → Off W1 (ρ w - 9) ∧ readZ M1 (ρ w - 9) 8 = readZ M0 (w - 9) 8
  el : ∀ {w} {i : Nat}, Lk P X W0 M0 w → PtrO P w → boxed (readZ M0 (w - 9) 8) → Off W0 (w - 9) → i < (readZ M0 (w - 9) 8).toNat / 256 → Off W0 (w + 7 + UInt64.ofNat (8 * i)) →
    Off W1 (ρ w + 7 + UInt64.ofNat (8 * i)) ∧ readZ M1 (ρ w + 7 + UInt64.ofNat (8 * i)) 8 = ρ (readZ M0 (w + 7 + UInt64.ofNat (8 * i)) 8)
  rest : ∀ {y : UInt64}, ¬ W0 y → ¬ H y → ¬ Ch y → ¬ W1 y ∧ M1 y.toNat = M0 y.toNat
end

section
variable {H Ch W0 W1 W2 : UInt64 → Prop} {P P' P'' : Obj} {X : List UInt64} {M0 M1 M2 : Nat → UInt8} {ρ σ : UInt64 → UInt64}

theorem Cor.lk (C : Cor H P P' X Ch W0 W1 M0 M1 ρ) {w : UInt64} (h : Lk P X W0 M0 w) : Lk P' (X.map ρ) W1 M1 (ρ w) := by
  induction h with
  | root h => rw [← (C.root _ h).2]; exact .root h
  | kn h => exact .kn (List.mem_map_of_mem h)
  | car l p o ih => obtain ⟨o', e⟩ := C.car l p o; rw [← e]; exact .car ih (C.pc l p) o'
  | cdr l p o ih => obtain ⟨o', e⟩ := C.cdr l p o; rw [← e]; exact .cdr ih (C.pc l p) o'
  | el l p b oh hi o ih =>
    obtain ⟨o', e⟩ := C.el l p b oh hi o
    obtain ⟨oh', eh⟩ := C.hd l p b oh
    rw [← e]; exact .el ih (C.po l p) (by rw [eh]; exact b) oh' (by rw [eh]; exact hi) o'

theorem Cor.trans (C : Cor H P P' X Ch W0 W1 M0 M1 ρ) (D : Cor H P' P'' (X.map ρ) Ch W1 W2 M1 M2 σ) : Cor H P P'' X Ch W0 W2 M0 M2 (fun w => σ (ρ w)) where
  low h := by show σ (ρ _) = _; rw [C.low h, D.low h]
  nil := by show σ (ρ _) = _; rw [C.nil, D.nil]
  tg l := (D.tg (C.lk l)).trans (C.tg l)
  nn l n := D.nn (C.lk l) (C.nn l n)
  pc l p := D.pc (C.lk l) (C.pc l p)
  po l p := D.po (C.lk l) (C.po l p)
  root b h := ⟨(D.root b h).1, (D.root b h).2.trans (congrArg σ (C.root b h).2)⟩
  car l p o := by obtain ⟨o', e⟩ := C.car l p o; obtain ⟨o2, e2⟩ := D.car (C.lk l) (C.pc l p) o'; exact ⟨o2, e2.trans (congrArg σ e)⟩
  cdr l p o := by obtain ⟨o', e⟩ := C.cdr l p o; obtain ⟨o2, e2⟩ := D.cdr (C.lk l) (C.pc l p) o'; exact ⟨o2, e2.trans (congrArg σ e)⟩
  hd l p b o := by obtain ⟨o', e⟩ := C.hd l p b o; obtain ⟨o2, e2⟩ := D.hd (C.lk l) (C.po l p) (by rw [e]; exact b) o'; exact ⟨o2, e2.trans e⟩
  el l p b oh hi o := by
    obtain ⟨oh', eh⟩ := C.hd l p b oh
    obtain ⟨o', e⟩ := C.el l p b oh hi o
    obtain ⟨o2, e2⟩ := D.el (C.lk l) (C.po l p) (by rw [eh]; exact b) oh' (by rw [eh]; exact hi) o'
    exact ⟨o2, e2.trans (congrArg σ e)⟩
  rest a b c := by obtain ⟨a', e⟩ := C.rest a b c; obtain ⟨a2, e2⟩ := D.rest a' b c; exact ⟨a2, e2.trans e⟩

/-- Writes to the bytes `W0`; more objects perhaps. -/
theorem Cor.of_eq (hP : ∀ k y, P k y → P' k y) (hW : ∀ y, W1 y → W0 y) (hM : ∀ y : UInt64, ¬ W0 y → M1 y.toNat = M0 y.toNat) (rt : ∀ b ∈ Rts, Off W0 b) : Cor H P P' X Ch W0 W1 M0 M1 _root_.id := by
  have k : ∀ {a}, Off W0 a → Off W1 a ∧ readZ M1 a 8 = readZ M0 a 8 := fun o => ⟨fun i hi q => o i hi (hW _ q), readZ_congr fun i hi => hM _ (o i hi)⟩
  exact ⟨fun _ => rfl, rfl, fun _ => rfl, fun _ h => h, fun _ p => p.mono hP, fun _ p => p.mono hP, fun b h => k (rt b h), fun _ _ o => k o, fun _ _ o => k o, fun _ _ _ o => k o, fun _ _ _ _ _ o => k o,
    fun o _ _ => ⟨fun q => o (hW _ q), hM _ o⟩⟩

/-- A header is no pointer. -/
theorem boxed_low {hd : UInt64} (h : boxed hd) : hd &&& 7 ≠ 1 := by
  have k : hd &&& 7 = hd &&& 255 &&& 7 := by rw [UInt64.and_assoc]; rfl
  rw [k]; rcases h with h | h | h <;> rw [h] <;> decide

/-- **A collection.**  The objects `P` known of are marked. -/
theorem Moved.cor {ι : Type} {Y : Lay ι} {mk : (Nat → UInt8) → Obj} {r : Roots} {a : Ans} {h1 : Nat} (m : Moved Y H mk Ch r M0 a h1) (hP : ∀ k y, P k y → mk M0 k y) (hn : ∀ M, ¬ mk M true 0xDEAD0000) (hX : ∀ w ∈ X, Live (mk M0) r M0 w)
    (hW : ∀ p p', Slot (mk M0) r M0 a.mv p p' → Off W0 p → (∀ i : Nat, i < 8 → H (p' + i.toUInt64) ∧ ¬ ((a.reg 12).toNat ≤ (p' + i.toUInt64).toNat ∧ (p' + i.toUInt64).toNat < h1)) → Off W1 p')
    (rt : ∀ b ∈ Rts, Off W1 b) (h0 : ∀ y, ¬ W0 y → Y.O y ∧ ∀ k, ¬ CcW (Y.fs k) y) (hr : ∀ y, ¬ W0 y → ¬ H y → ¬ Ch y → ¬ W1 y) : Cor H P (mk (a.oput M0)) X Ch W0 W1 M0 (a.oput M0) a.mv := by
  have k : ∀ {p p'}, Slot (mk M0) r M0 a.mv p p' → Off W0 p → Off W1 p' ∧ readZ (a.oput M0) p' 8 = a.mv (readZ M0 p 8) := fun s o => ⟨hW _ _ s o (m.slot _ _ s).1, (m.slot _ _ s).2⟩
  have nl : ∀ M, ¬ PtrC (mk M) nilWord ∧ ¬ PtrO (mk M) nilWord := fun M => ⟨fun h => hn M h.2, fun h => absurd h.1 (by decide)⟩
  exact
    { low := m.low
      nil := m.fix _ (nl _).1 (nl _).2
      tg := fun l => m.tag (l.live hP hX)
      nn := fun l => m.ne (l.live hP hX) (nl _)
      pc := fun l p => m.ptc _ (l.live hP hX) (p.mono hP)
      po := fun l p => m.pto _ (l.live hP hX) (p.mono hP)
      root := fun b h => ⟨rt b h, m.root b h⟩
      car := fun l p o => k (.car (l.live hP hX) (p.mono hP)) o
      cdr := fun l p o => k (.cdr (l.live hP hX) (p.mono hP)) o
      hd := fun l p b o => by have := k (.hd (l.live hP hX) (p.mono hP) b) o; rwa [m.low (boxed_low b)] at this
      el := fun l p b _ hi o => k (.el (l.live hP hX) (p.mono hP) b hi) o
      rest := fun o h c => ⟨hr _ o h c, m.rest _ (h0 _ o).1 (h0 _ o).2 h c⟩ }

theorem even_low {w : UInt64} (e : w.toNat % 2 = 0) : w &&& 7 ≠ 1 := fun q => by
  have q := congrArg UInt64.toNat q
  rw [UInt64.toNat_and, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at q
  have : (1 : UInt64).toNat = 1 := rfl
  omega
end

/-! ## The coroutine code's objects -/
section
variable {X : List UInt64} {Ch W0 W1 : UInt64 → Prop} {M0 M1 : Nat → UInt8} {ρ : UInt64 → UInt64} {E : Env} {W W' : UInt64 → Prop} {G : Gc} {o o' : Obj} {fs : UInt64}

/-- What is counted on, before (`W`, `o` the objects known) and after (`W'`, `o'`), in the terms of a `Cor`. -/
structure Tr (X : List UInt64) (Ch W0 W1 : UInt64 → Prop) (M0 M1 : Nat → UInt8) (ρ : UInt64 → UInt64) (E : Env) (W W' : UInt64 → Prop) (G : Gc) (o o' : Obj) (fs : UInt64) : Prop where
  C : Cor G.hb o o' X Ch W0 W1 M0 M1 ρ
  i0 : ∀ y, E.O y → ¬ CcW fs y → ¬ W y → ¬ W0 y
  i1 : ∀ y, ¬ W1 y → E.O y ∧ ¬ CcW fs y ∧ ¬ W' y
  nb : ∀ k, ¬ o' k 0xDEAD1000

variable (T : Tr X Ch W0 W1 M0 M1 ρ E W W' G o o' fs)
include T

theorem Tr.off {a v : UInt64} (h : Wd E W fs M0 a 8 v) : Off W0 a := fun i hi => T.i0 _ (h.1 i hi).1 (h.1 i hi).2.1 (h.1 i hi).2.2
theorem Tr.wd {a v : UInt64} (o : Off W1 a) (e : readZ M1 a 8 = v) : Wd E W' fs M1 a 8 v := ⟨fun i hi => T.i1 _ (o i hi), e⟩
/-- Elsewhere than in the heap. -/
theorem Tr.st {a v : UInt64} {n : Nat} (h : Wd E W fs M0 a n v) (hs : ∀ i : Nat, i < n → ¬ G.hb (a + i.toUInt64) ∧ ¬ Ch (a + i.toUInt64)) : Wd E W' fs M1 a n v := by
  have k := fun i hi => T.C.rest (T.i0 _ (h.1 i hi).1 (h.1 i hi).2.1 (h.1 i hi).2.2) (hs i hi).1 (hs i hi).2
  exact ⟨fun i hi => T.i1 _ (k i hi).1, (readZ_congr fun i hi => (k i hi).2).trans h.2⟩
theorem Tr.nil : ρ nilWord = nilWord := T.C.nil
theorem Tr.nno {w : UInt64} (h : PtrO o' w) : isObj w nilWord = true ∧ w ≠ nilWord ∧ w.toNat % 2 = 1 := by
  refine ⟨?_, fun e => absurd (e ▸ h.1) (by decide), ?_⟩
  · unfold isObj
    rw [show (w &&& 0xF) = 9 from h.1]
    have : w ≠ nilWord + 0x1008 := fun e => T.nb _ (by have := h.2; rwa [e] at this)
    simpa using this
  · have e := congrArg UInt64.toNat h.1
    rw [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at e
    have : (9 : UInt64).toNat = 9 := rfl
    omega
theorem Tr.root {b v : UInt64} (hb : b ∈ Rts) (h : Wd E W fs M0 b 8 v) : Wd E W' fs M1 b 8 (ρ v) ∧ Lk o X W0 M0 v := by
  obtain ⟨o, e⟩ := T.C.root b hb
  rw [h.eq] at e
  exact ⟨T.wd o e, by rw [← h.eq]; exact .root hb⟩
theorem Tr.car {a v : UInt64} (h : Car E W o fs M0 a v) (l : Lk o X W0 M0 a) : Car E W' o' fs M1 (ρ a) (ρ v) ∧ Lk o X W0 M0 v := by
  have p : PtrC o a := ⟨h.tag, h.hp⟩
  have o := T.off h.at_
  obtain ⟨o', e⟩ := T.C.car l p o
  have p' := T.C.pc l p
  rw [h.at_.eq] at e
  exact ⟨⟨T.C.nn l h.nn, p'.1, T.wd o' e, p'.2⟩, by rw [← h.at_.eq]; exact .car l p o⟩
theorem Tr.cdr {a v : UInt64} (h : Cdr E W o fs M0 a v) (l : Lk o X W0 M0 a) : Cdr E W' o' fs M1 (ρ a) (ρ v) ∧ Lk o X W0 M0 v := by
  have p : PtrC o a := ⟨h.tag, h.hp⟩
  have o := T.off h.at_
  obtain ⟨o', e⟩ := T.C.cdr l p o
  have p' := T.C.pc l p
  rw [h.at_.eq] at e
  exact ⟨⟨T.C.nn l h.nn, p'.1, T.wd o' e, p'.2⟩, by rw [← h.at_.eq]; exact .cdr l p o⟩

omit T in
/-- An object `v` with the header `L`. -/
structure Vc (E : Env) (W : UInt64 → Prop) (o : Obj) (fs : UInt64) (M : Nat → UInt8) (v L : UInt64) : Prop where
  tag : v &&& 15 = 9
  hdr : Wd E W fs M (v - 9) 8 L
  bx : boxed L
  hp : o false (v - 9)
omit T in
theorem isObj_tag {v : UInt64} (h : isObj v nilWord = true) : v &&& 15 = 9 := by
  unfold isObj at h
  rw [Bool.and_eq_true] at h
  exact beq_iff_eq.mp h.1
theorem Tr.vc {v L : UInt64} (h : Vc E W o fs M0 v L) (l : Lk o X W0 M0 v) : Vc E W' o' fs M1 (ρ v) L := by
  have p : PtrO o v := ⟨h.tag, h.hp⟩
  have b : boxed (readZ M0 (v - 9) 8) := by rw [h.hdr.eq]; exact h.bx
  have p' := T.C.po l p
  obtain ⟨o', e⟩ := T.C.hd l p b (T.off h.hdr)
  rw [h.hdr.eq] at e
  exact ⟨p'.1, T.wd o' e, h.bx, p'.2⟩
/-- Its word `i`, at the offset `d`. -/
theorem Tr.el {v L x d : UInt64} {i : Nat} (h : Vc E W o fs M0 v L) (l : Lk o X W0 M0 v) (hi : i < L.toNat / 256) (eo : 7 + UInt64.ofNat (8 * i) = d) (hx : Wd E W fs M0 (v + d) 8 x) :
    Wd E W' fs M1 (ρ v + d) 8 (ρ x) ∧ Lk o X W0 M0 x := by
  have p : PtrO o v := ⟨h.tag, h.hp⟩
  have b : boxed (readZ M0 (v - 9) 8) := by rw [h.hdr.eq]; exact h.bx
  have hi' : i < (readZ M0 (v - 9) 8).toNat / 256 := by rw [h.hdr.eq]; exact hi
  have a : ∀ w : UInt64, w + 7 + UInt64.ofNat (8 * i) = w + d := fun w => by rw [UInt64.add_assoc, eo]
  have ox : Off W0 (v + 7 + UInt64.ofNat (8 * i)) := by rw [a]; exact T.off hx
  obtain ⟨o', e⟩ := T.C.el l p b (T.off h.hdr) hi' ox
  have lx := Lk.el l p b (T.off h.hdr) hi' ox
  rw [a] at o' e lx
  rw [a, hx.eq] at e
  rw [hx.eq] at lx
  exact ⟨T.wd o' e, lx⟩
/-- A cell of the globals cache. -/
theorem Tr.cell {p p' : Gp} {L off k c : UInt64} {i : Nat} (h : Vc E W o fs M0 p.cv L) (l : Lk o X W0 M0 p.cv) (ep : p'.cv = ρ p.cv) (hi : i < L.toNat / 256) (eo : 7 + UInt64.ofNat (8 * i) = off) (hk : k.toNat % 2 = 0)
    (hc : Cell E W p fs M0 off k c) (eb : p.ob = o := by rfl) (eb' : p'.ob = o' := by rfl) : Cell E W' p' fs M1 off k (ρ c) ∧ Lk o X W0 M0 c := by
  subst eb eb'
  obtain ⟨a, lc⟩ := T.el h l hi eo hc.at_
  obtain ⟨b, -⟩ := T.car ⟨hc.nn, hc.tag, hc.car, hc.hp⟩ lc
  rw [T.C.low (even_low hk)] at b
  exact ⟨⟨by rw [ep]; exact a, b.nn, b.tag, b.at_, b.hp⟩, lc⟩

/-- Another key stays another. -/
theorem Tr.ne {k k' : UInt64} (hk : k &&& 7 ≠ 1) (l : Lk o X W0 M0 k') (n : k' ≠ k) : ρ k' ≠ k := fun e => by
  have tr : ∀ x : UInt64, x &&& 7 = x &&& 15 &&& 7 := fun x => by rw [UInt64.and_assoc]; rfl
  have h : k' &&& 7 ≠ 1 := by rw [tr, ← T.C.tg l, e, ← tr]; exact hk
  exact n ((T.C.low h).symm.trans e)
end
end Mvmproof.Co
