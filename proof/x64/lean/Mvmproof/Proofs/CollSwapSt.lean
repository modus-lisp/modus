import Mvmproof.Proofs.CollRootsAll
import Mvmproof.CollSwap

/-!
# After the scan loop: what is written

`Rcx.wd`: the words the code after the loop writes, numbered.  `Geo.Qz`: the bytes it clears.  `Mm`: memory differs from what it was in those bytes only, some of
them (`Z`) are 0, and what is in the words is known.  One lemma for each kind of piece: one that writes a word (`Mm.wr`), many (`Mm.nest`), one that clears bytes (`Mm.fill`).
`Rcx.Fin`: what must be so for the collector to go this way.
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Oth]

/-- The two words are apart. -/
def Ap (a b : UInt64) : Prop := a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat
instance (a b : UInt64) : Decidable (Ap a b) := by unfold Ap; infer_instance
theorem Ap.symm {a b : UInt64} (h : Ap a b) : Ap b a := h.elim .inr .inl
/-- A byte of the word at `a`. -/
def Bw (a : UInt64) (y : Nat) : Prop := a.toNat ≤ y ∧ y < a.toNat + 8

theorem stos1_nat : ∀ (n : Nat) (M : Nat → UInt8) (a : Nat), a + n ≤ 2 ^ 64 → ∀ y, y < 2 ^ 64 → stosUp M (UInt64.ofNat a) 0 1 n y = if a ≤ y ∧ y < a + n then 0 else M y
  | 0, M, a, _, y, _ => by rw [ite_eq_right (by omega)]; rfl
  | n + 1, M, a, h, y, hy => by
    show stosUp (writeN M (UInt64.ofNat a) 0 1) (UInt64.ofNat a + UInt64.ofNat 1) 0 1 n y = _
    have w : writeN M (UInt64.ofNat a) 0 1 y = if y = a then 0 else M y := by
      have := writeN1_at M (UInt64.ofNat a) 0 y
      rwa [on (by omega)] at this
    rw [← UInt64.ofNat_add, stos1_nat n _ (a + 1) (by omega) y hy, w]
    by_cases c1 : a ≤ y ∧ y < a + (n + 1)
    · rw [ite_eq_left c1]
      by_cases c2 : y = a
      · rw [ite_eq_right (by omega), ite_eq_left c2]
      · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right c1, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem rd_apart {M : Nat → UInt8} {a b v : UInt64} (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) (h : Ap b a) : read64 (write64 M a v) b = read64 M b := by
  have := rd_agree (M := write64 M a v) (M' := M) (a := b.toNat) hb fun c h1 h2 => by
    have := wr_other (M := M) (v := v) (a := a.toNat) (b := c) ha (by omega) (by unfold Ap at h; omega)
    rwa [UInt64.ofNat_toNat] at this
  rwa [UInt64.ofNat_toNat] at this

theorem Bw.of {a : UInt64} (h : a.toNat + 8 ≤ 2 ^ 64) {i : Nat} (hi : i < 8) : Bw a (a + i.toUInt64).toNat := by
  have := an (a := a.toNat) (i := i) (by omega)
  rw [UInt64.ofNat_toNat] at this; unfold Bw; omega

/-- The marks, in the bitmap `k`, of the `n` bytes from `a` up. -/
def Geo.Mk (G : Geo) (k : Bool) (a n y : Nat) : Prop := G.base k + (a - G.pb) / 128 ≤ y ∧ y < G.base k + (a - G.pb) / 128 + n / 128
/-- What is cleared: the marks of the space that is left and of the lock arena, and the arena. -/
def Geo.Qz (G : Geo) (y : Nat) : Prop := (∃ k, G.Mk k G.lo (G.hi - G.lo) y ∨ G.Mk k G.la (G.lb - G.la) y) ∨ (G.la ≤ y ∧ y < G.lb)

/-- The block the threads' slices are in. -/
def Rcx.cb (C : Rcx) : UInt64 := C.r (C.tb + 88)
/-- The words that are written.  The kernel writes the first `nW` only, and of those it has its own third. -/
def nW : Nat := if bareM then 4 else 44
omit [Oth] in
theorem nW_4 {i : Nat} (h : i < 4) : i < nW := by unfold nW; split <;> omega
omit [Oth] in
theorem nW_h (hb : bareM = false) : nW = 44 := by unfold nW; rw [hb]; rfl
omit [Oth] in
theorem nW_b (hb : bareM = true) : nW = 4 := ite_eq_left hb
def Rcx.wd (C : Rcx) : Nat → UInt64
  | 0 => 0x10000040 | 1 => 0x10000048 | 2 => if bareM then 0x10000D28 else 0x10000D38 | 3 => 0x10000060 | 4 => 0x10000070 | 5 => 0x10000078 | 6 => 0x10000FC8 | 7 => 0x10000EE0
  | 8 => C.z.1 + 0x10005010 | 9 => C.z.1 + 0x10005628 | 10 => C.tb + 136 | 11 => C.cb + 48136
  | i + 12 => C.cb + UInt64.ofNat (47152 + 64 * (i / 2) + 8 * (i % 2))
/-- Those that are only read. -/
def Rcx.rds (C : Rcx) : List UInt64 := [0x10000F08, 0x10000050, 0x10000E00, 0x10000E18, 0x10000F98, 0x10000C88] ++ if bareM then [] else [C.bp + 18446744073709551592, C.bp + 18446744073709551608, C.tb + 128, C.tb + 88,
  0x10000DA8, C.r 0x10000DA8 + 0x130c8]

/-- Of these, all but how many threads wait: that changes until the flag is given back, and is read after. -/
def Rcx.rd0 (C : Rcx) : List UInt64 := [0x10000F08, 0x10000050, 0x10000E00, 0x10000E18, 0x10000F98, 0x10000C88] ++ if bareM then [] else [C.bp + 18446744073709551592, C.bp + 18446744073709551608, C.tb + 128, C.tb + 88,
  0x10000DA8]
theorem Rcx.rd0_sub {C : Rcx} {a : UInt64} (h : a ∈ C.rd0) : a ∈ C.rds := by
  unfold Rcx.rd0 at h; unfold Rcx.rds
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · refine List.mem_append_right _ ?_
    split at h
    · cases h
    · rename_i q; rw [ite_eq_right q]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | h | h <;> simp only [h, true_or, or_true]

/-- What may be written. -/
def Rcx.Q (C : Rcx) (y : Nat) : Prop := C.G.Qz y ∨ ∃ i, i < nW ∧ Bw (C.wd i) y

/-- What is kept free at the end of a space of `n` bytes. -/
def rsv (n : Nat) : Nat := min (n / 16) 0x1000000

/-- Where the space that is copied to ends.  The copies may run on up to `G.te`: whether they did is looked at when all is copied. -/
def Rcx.tn (C : Rcx) : Nat := C.G.ts + (C.G.hi - C.G.lo)

/-- Until the flag is given back (the kernel has no other threads, no arena and no such flag): no old space, no space being set up, the arena emptied or empty; nothing in the way of what is written. -/
structure Rcx.Fin0 (C : Rcx) : Prop where
  k0 : ∀ a ∈ C.rd0, C.Kw a ∧ a.toNat + 8 ≤ 2 ^ 64
  kw : ∀ i, i < nW → C.Kw (C.wd i) ∧ (C.wd i).toNat + 8 ≤ 2 ^ 64
  ap0 : ∀ i, i < nW → ∀ a ∈ 0x10000FF8 :: (C.G.gs + 16) :: C.rd0, Ap (C.wd i) a
  dj : ∀ i, i < nW → ∀ j, j < i → Ap (C.wd i) (C.wd j)
  reg : C.r 0x10000F08 = 0
  d88 : C.D 0x10000D88 ∧ C.r 0x10000D88 = 0
  n : C.r 0x10000050 = UInt64.ofNat (C.G.hi - C.G.lo)
  te : C.G.ts + (C.G.hi - C.G.lo) ≤ C.G.te
  tm : C.G.te < 2 ^ 61
  big : 0 < C.G.hi - C.G.lo
  al : 128 ∣ C.G.lo - C.G.pb ∧ 128 ∣ C.G.hi - C.G.lo ∧ 128 ∣ C.G.la - C.G.pb ∧ 128 ∣ C.G.lb - C.G.la
  cv : C.G.pb ≤ C.G.lo ∧ C.G.hi ≤ C.G.pe ∧ C.G.pb ≤ C.G.la ∧ C.G.lb ≤ C.G.pe
  c88 : Sh.val .sar (C.r 0x10000C88) 1 ≠ UInt64.ofNat C.G.lo
  arm : bareM = false → C.r (C.bp + 18446744073709551592) ≠ 0
  tb : bareM = false → C.tb = C.r 0x10000DA8 + 0x13000
  fc : bareM = false → C.r 0x10000FC8 ≠ 0
  /-- the arena is being emptied, or nothing is in it and no slice is in use -/
  lb : bareM = false → C.r (C.wd 10) ≠ 0 ∨ C.G.la = C.G.lb ∧ C.r (C.wd 11) = UInt64.ofNat C.G.la ∧ ∀ i, 12 ≤ i → i < nW → C.r (C.wd i) = 0
  /-- the registers' words and the return address are roots -/
  fr : ∀ i, i < 13 → C.D (C.bp.toNat + 8 * i)
  /-- no other thread has to do with the words that are written before the release -/
  wO : ∀ i, i < nW → (i < 4 ∨ 10 ≤ i) → ∀ y, Bw (C.wd i) y → Oth.Free y := by exact fun _ _ _ _ _ => ⟨id, id⟩

/-- And to the end: nobody waits. -/
structure Rcx.Fin (C : Rcx) : Prop extends Rcx.Fin0 C where
  k : ∀ a ∈ C.rds, C.Kw a ∧ a.toNat + 8 ≤ 2 ^ 64
  ap : ∀ i, i < nW → ∀ a ∈ 0x10000FF8 :: (C.G.gs + 16) :: C.rds, Ap (C.wd i) a
  thr : bareM = false → C.r (C.r 0x10000DA8 + 0x130c8) = 0
  k0 := fun a h => k a (Rcx.rd0_sub h)
  ap0 := fun i hi a h => ap i hi a (by
    rcases List.mem_cons.mp h with h | h
    · exact h ▸ List.mem_cons_self
    rcases List.mem_cons.mp h with h | h
    · exact h ▸ List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (Rcx.rd0_sub h)))

theorem nW_i (hb : bareM = false) {i : Nat} (h : i < 44) : i < nW := by rw [nW_h hb]; exact h
theorem Rcx.wd2 {C : Rcx} (hb : bareM = false) : C.wd 2 = 0x10000D38 := ite_eq_right (by rw [hb]; exact Bool.noConfusion)
theorem Rcx.wd2b {C : Rcx} (hb : bareM = true) : C.wd 2 = 0x10000D28 := ite_eq_left hb

/-- Memory `M`, that was `M1`; `V i` is in word `i`. -/
structure Mm (C : Rcx) (M1 : Nat → UInt8) (Z : Nat → Prop) (V : Nat → UInt64) (M : Nat → UInt8) : Prop where
  fr : ∀ a, a < 2 ^ 64 → ¬ C.Q a → M a = M1 a
  zr : ∀ a, a < 2 ^ 64 → Z a → M a = 0
  v : ∀ i, i < nW → read64 M (C.wd i) = V i

theorem Mm.eqv {C : Rcx} {M1 : Nat → UInt8} {Z Z' : Nat → Prop} {V V' : Nat → UInt64} {M : Nat → UInt8} (h : Mm C M1 Z V M) (hz : ∀ y, Z' y → Z y) (hv : ∀ i, i < nW → V i = V' i) : Mm C M1 Z' V' M :=
  ⟨h.fr, fun a h1 h2 => h.zr a h1 (hz a h2), fun i hi => (h.v i hi).trans (hv i hi)⟩

/-- `v` is written to word `i`. -/
def set (V : Nat → UInt64) (i : Nat) (v : UInt64) (j : Nat) : UInt64 := if j = i then v else V j

section
variable {C : Rcx} {M1 M : Nat → UInt8} {Z Z' : Nat → Prop} {V V' : Nat → UInt64} {B pc : Nat} {R : Nat → UInt64} {m : X} {T : Rt} {s : List Nat} {pc' : Nat} {s' : Cs} {or : List Bool} {cs : List Cn} {o : Option Nat}

theorem Geo.Mk.in_ {G : Geo} {k : Bool} {a n y : Nat} (h : G.Mk k a n y) (h1 : G.pb ≤ a) (h2 : a + n ≤ G.pe) : G.In y := by
  unfold Geo.Mk at h
  have : G.base k + G.len ≥ G.base k + (a - G.pb) / 128 + n / 128 := by unfold Bm.len; omega
  unfold Bm.In; cases k
  · exact .inl ⟨by have : G.base false = G.b := rfl; omega, by have : G.base false = G.b := rfl; omega⟩
  · exact .inr ⟨by have : G.base true = G.c := rfl; omega, by have : G.base true = G.c := rfl; omega⟩

theorem Rcx.Fin0.qz (hf : C.Fin0) (ho : C.Ok) {y : Nat} (h : C.G.Qz y) : C.G.In y ∨ C.G.H y := by
  have := hf.cv; have := ho.ok.ne
  rcases h with ⟨k, h | h⟩ | h
  · exact .inl (h.in_ (by omega) (by omega))
  · exact .inl (h.in_ (by omega) (by omega))
  · exact .inr (.inr (.inr h))

theorem Kw.at {a : UInt64} (h : C.Kw a) (hl : a.toNat + 8 ≤ 2 ^ 64) {y : Nat} (hy : Bw a y) : C.K y := by
  unfold Bw at hy
  have := h (y - a.toNat) (by omega)
  have e := an (a := a.toNat) (i := y - a.toNat) (by omega)
  rw [UInt64.ofNat_toNat] at e; rw [e, show a.toNat + (y - a.toNat) = y by omega] at this; exact this

/-- No byte of a word that is read or written is cleared. -/
theorem Rcx.Fin0.nz (hf : C.Fin0) (ho : C.Ok) {y : Nat} (h : C.K y) : ¬ C.G.Qz y := fun q => (hf.qz ho q).elim (ho.kp y h).2.2.1 (ho.kp y h).2.1

theorem Rcx.Fin0.apn (hf : C.Fin0) {i j : Nat} (hi : i < nW) (hj : j < nW) (h : i ≠ j) : Ap (C.wd i) (C.wd j) := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact (hf.dj j hj i h).symm
  · exact hf.dj i hi j h

theorem Mm.wr (h : Mm C M1 Z V M) (hf : C.Fin0) (ho : C.Ok) (hZ : ∀ y, Z y → C.G.Qz y) {i : Nat} (hi : i < nW) {a : UInt64} (ha : a = C.wd i) (v : UInt64) : Mm C M1 Z (set V i v) (write64 M a v) := by
  subst ha
  obtain ⟨k, l⟩ := hf.kw i hi
  have o : ∀ b, b < 2 ^ 64 → ¬ Bw (C.wd i) b → write64 M (C.wd i) v b = M b := fun b h1 h2 => by
    have := wr_other (M := M) (v := v) (a := (C.wd i).toNat) (b := b) l h1 (by unfold Bw at h2; omega)
    rwa [UInt64.ofNat_toNat] at this
  refine ⟨fun b h1 h2 => (o b h1 fun q => h2 (.inr ⟨i, hi, q⟩)).trans (h.fr b h1 h2), fun b h1 h2 => (o b h1 fun q => hf.nz ho (Kw.at k l q) (hZ b h2)).trans (h.zr b h1 h2), fun j hj => ?_⟩
  unfold set; split
  · rename_i e; subst e; exact read64_write64 _ _ _
  · rename_i e; exact (rd_apart l (hf.kw j hj).2 (hf.apn hj hi e)).trans (h.v j hj)

theorem Mm.fill (h : Mm C M1 Z V M) (hf : C.Fin0) (ho : C.Ok) {a n : Nat} (hn : a + n ≤ 2 ^ 64) (hq : ∀ y, a ≤ y → y < a + n → C.G.Qz y)
    (hz : ∀ y, Z' y → Z y ∨ (a ≤ y ∧ y < a + n)) : Mm C M1 Z' V (stosUp M (UInt64.ofNat a) 0 1 n) := by
  have s := stos1_nat n M a hn
  refine ⟨fun b h1 h2 => ?_, fun b h1 h2 => ?_, fun i hi => ?_⟩
  · rw [s b h1, ite_eq_right fun ⟨p1, p2⟩ => h2 (.inl (hq b p1 p2))]; exact h.fr b h1 h2
  · rw [s b h1]; split
    · rfl
    · exact h.zr b h1 ((hz b h2).resolve_right ‹_›)
  · obtain ⟨k, l⟩ := hf.kw i hi
    rw [← h.v i hi]
    have := rd_agree (M := stosUp M (UInt64.ofNat a) 0 1 n) (M' := M) (a := (C.wd i).toNat) l fun b p1 p2 => by
      rw [s b (by omega), ite_eq_right fun ⟨q1, q2⟩ => hf.nz ho (Kw.at k l ⟨p1, p2⟩) (hq b q1 q2)]
    rwa [UInt64.ofNat_toNat] at this

/-- The words of a list, written one after the other, the last first. -/
def nest : List (Nat × Ex × Ex) → Ex
  | [] => .mem 0
  | (_, a, v) :: l => .wr (nest l) a v 8
def sets (ρ : Vl) (V : Nat → UInt64) : List (Nat × Ex × Ex) → Nat → UInt64
  | [] => V
  | (i, _, v) :: l => set (sets ρ V l) i (v.w ρ)

theorem Mm.nest {ρ : Vl} (hf : C.Fin0) (ho : C.Ok) (hZ : ∀ y, Z y → C.G.Qz y) (hρ : ρ.m 0 = M) (h : Mm C M1 Z V M) : ∀ (l : List (Nat × Ex × Ex)), (∀ q ∈ l, q.1 < nW ∧ q.2.1.w ρ = C.wd q.1) → Mm C M1 Z (sets ρ V l) ((nest l).mm ρ)
  | [], _ => by show Mm C M1 Z V (ρ.m 0); rw [hρ]; exact h
  | (i, a, v) :: l, hl => (Mm.nest hf ho hZ hρ h l fun q hq => hl q (List.mem_cons_of_mem _ hq)).wr hf ho hZ (hl _ List.mem_cons_self).1 (hl _ List.mem_cons_self).2 _

/-! ## What is read -/

theorem Kw.off {a : UInt64} (h : C.Kw a) (ho : C.Ok) {ρ : Vl} {e : Ex} (he : e.w ρ = a) : (Cn.off e 8).holds ρ C.sp 15 := fun i hi => by rw [he]; exact ⟨(ho.kp _ (h i hi)).2.2.2.2, ho.kO _ (h i hi)⟩

/-- One that is written before the release. -/
theorem Rcx.Fin0.wr (hf : C.Fin0) (ho : C.Ok) {i : Nat} (hi : i < nW) (hw : i < 4 ∨ 10 ≤ i) {ρ : Vl} {e : Ex} (he : e.w ρ = C.wd i) : (Cn.offw e 8).holds ρ C.sp 15 := fun j hj => by
  rw [he]; exact ⟨(ho.kp _ ((hf.kw i hi).1 j hj)).2.2.2.2, hf.wO i hi hw _ (.of (hf.kw i hi).2 hj)⟩

/-- A word that stays. -/
theorem Mm.rd (h : Mm C M1 Z V M) (hf : C.Fin0) (ho : C.Ok) (h0 : ∀ y, C.K y → M1 y = C.M0 y) {a : UInt64} (ha : a ∈ C.rd0) {ρ : Vl} (hρ : ρ.m 0 = M) {e : Ex} (he : e.w ρ = a) :
    (Cn.off e 8).holds ρ C.sp 15 ∧ (Ex.ld (.mem 0) e 8).w ρ = C.r a := by
  obtain ⟨k, l⟩ := hf.k0 a ha
  refine ⟨Kw.off k ho he, ?_⟩
  show readZ (ρ.m 0) (e.w ρ) 8 = _
  rw [he, readZ_8, hρ]
  refine read64_agree fun i hi => (h.fr _ (toNat_lt64 _) ?_).trans (h0 _ (k i hi))
  rintro (q | ⟨j, hj, q⟩)
  · exact hf.nz ho (k i hi) q
  · have := hf.ap0 j hj a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)); have b := Bw.of l hi
    unfold Ap at this; unfold Bw at q b; omega

/-- How many wait. -/
theorem Mm.rdT (hb : bareM = false) (h : Mm C M1 Z V M) (hf : C.Fin) (ho : C.Ok) (h0 : ∀ y, C.K y → M1 y = C.M0 y) {ρ : Vl} (hρ : ρ.m 0 = M) {e : Ex} (he : e.w ρ = C.r 0x10000DA8 + 0x130c8) :
    (Cn.off e 8).holds ρ C.sp 15 ∧ (Ex.ld (.mem 0) e 8).w ρ = 0 := by
  have ha : C.r 0x10000DA8 + 0x130c8 ∈ C.rds := by simp [Rcx.rds, hb]
  obtain ⟨k, l⟩ := hf.k _ ha
  refine ⟨Kw.off k ho he, ?_⟩
  show readZ (ρ.m 0) (e.w ρ) 8 = _
  rw [he, readZ_8, hρ, ← hf.thr hb]
  refine read64_agree fun i hi => (h.fr _ (toNat_lt64 _) ?_).trans (h0 _ (k i hi))
  rintro (q | ⟨j, hj, q⟩)
  · exact hf.nz ho (k i hi) q
  · have := hf.ap j hj _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)); have b := Bw.of l hi
    unfold Ap at this; unfold Bw at q b; omega

/-- One that is written, here or later. -/
theorem Mm.rdw (h : Mm C M1 Z V M) (hf : C.Fin0) (ho : C.Ok) {i : Nat} (hi : i < nW) {ρ : Vl} (hρ : ρ.m 0 = M) {e : Ex} (he : e.w ρ = C.wd i) :
    (Cn.off e 8).holds ρ C.sp 15 ∧ (Ex.ld (.mem 0) e 8).w ρ = V i := by
  refine ⟨Kw.off (hf.kw i hi).1 ho he, ?_⟩
  show readZ (ρ.m 0) (e.w ρ) 8 = _
  rw [he, readZ_8, hρ]; exact h.v i hi

/-- The gate. -/
theorem Mm.gate (h : Mm C M1 Z V M) (hf : C.Fin0) (ho : C.Ok) (h0 : ∀ y, C.K y → M1 y = C.M0 y) (hg : readZ C.M0 0x10000FF8 4 = 0 ∨ read64 C.M0 (C.G.gs + 16) = 0) {ρ : Vl} (hρ : ρ.m 0 = M) (hz : ρ.z.1 = C.G.gs) :
    Gat ρ C.sp 15 := by
  have k : ∀ i : Nat, i < 4 → C.K ((0x10000FF8 : UInt64) + i.toUInt64).toNat ∧ ((0x10000FF8 : UInt64) + i.toUInt64).toNat = 0x10000FF8 + i := fun i hi => by
    have e := an (a := 0x10000FF8) (i := i) (by omega)
    exact ⟨ho.own _ (.inl ⟨(0x10000FF8, 4), by decide, by show _ ≤ _ ∧ _; rw [show (0x10000FF8 : UInt64) = UInt64.ofNat 0x10000FF8 from rfl, e]; omega⟩), e⟩
  have l : (C.G.gs + 16).toNat + 8 ≤ 2 ^ 64 := by
    have := ho.ok.gsl
    have e := an (a := C.G.gs.toNat) (i := 16) (by omega)
    rw [UInt64.ofNat_toNat] at e; rw [show (16 : UInt64) = Nat.toUInt64 16 from rfl, e]; omega
  have kg : ∀ i : Nat, i < 8 → C.K (C.G.gs + 16 + i.toUInt64).toNat := fun i hi => ho.own _ (.inr (.inr (.inr ⟨i, hi, rfl⟩)))
  refine .of (fun i hi => ⟨(ho.kp _ (k i hi).1).2.2.2.2, ho.kO _ (k i hi).1⟩) hρ hz (hg.imp (fun hg => ?_) fun hg => ?_) fun i hi => ⟨(ho.kp _ (kg i hi)).2.2.2.2, ho.kO _ (kg i hi)⟩
  case refine_2 =>
    rw [← hg]
    refine read64_agree fun i hi => (h.fr _ (toNat_lt64 _) ?_).trans (h0 _ (kg i hi))
    rintro (q | ⟨j, hj, q⟩)
    · exact hf.nz ho (kg i hi) q
    · have := hf.ap0 j hj (C.G.gs + 16) (List.mem_cons_of_mem _ List.mem_cons_self); have b := Bw.of l hi
      unfold Ap at this; unfold Bw at q b; omega
  rw [← hg]
  refine readZ_agree fun i hi => (h.fr _ (toNat_lt64 _) ?_).trans (h0 _ (k i hi).1)
  rintro (q | ⟨j, hj, q⟩)
  · exact hf.nz ho (k i hi).1 q
  · have := hf.ap0 j hj 0x10000FF8 List.mem_cons_self; have e := (k i hi).2
    have : (0x10000FF8 : UInt64).toNat = 0x10000FF8 := rfl
    unfold Ap at *; unfold Bw at q; omega

/-! ## A piece -/

/-- The machine is at offset `pc` of the code at `B`; its registers are such. -/
def Tl (C : Rcx) (M1 : Nat → UInt8) (Z : Nat → Prop) (V : Nat → UInt64) (P : (Nat → UInt64) → Prop) (B pc : Nat) (m : X) : Prop :=
  ∃ M R, Mm C M1 Z V M ∧ P R ∧ Pt B C.sp 15 C.z pc M R [] m

theorem Tl.goR {P : (Nat → UInt64) → Prop} (hg : Rn C.code C.base B 15 pc (Cs.at 0) (pc', s', cs)) (hF : Fit C.sp 15) (hs : s'.st = []) (H : Pt B C.sp 15 C.z pc M R [] m)
    (hcs : ∀ c ∈ cs, c.holds (Vl.at B C.sp M R [] m) C.sp 15) (hM : Mm C M1 Z V (s'.m.mm (Vl.at B C.sp M R [] m))) (hP : P fun p => (s'.g p).w (Vl.at B C.sp M R [] m)) :
    Rch C.code C.base (Tl C M1 Z V P B pc') m :=
  (segR1 hg hF rfl H hcs).mono fun m' H' => ⟨_, _, hM, hP, by rw [hs] at H'; exact H'⟩
theorem Tl.go {P : (Nat → UInt64) → Prop} (hg : Goes o T 15 s pc (Cs.at 0) or (pc', s', cs)) (hT : CAt C.code C.base B o T) (hF : Fit C.sp 15) (hs : s'.st = []) (H : Pt B C.sp 15 C.z pc M R [] m)
    (hcs : ∀ c ∈ cs, c.holds (Vl.at B C.sp M R [] m) C.sp 15) (hM : Mm C M1 Z V (s'.m.mm (Vl.at B C.sp M R [] m))) (hP : P fun p => (s'.g p).w (Vl.at B C.sp M R [] m)) :
    Rch C.code C.base (Tl C M1 Z V P B pc') m := Tl.goR (hg.rn hT) hF hs H hcs hM hP

theorem Tl.goR0 {P : (Nat → UInt64) → Prop} {st : List UInt64} {n : Nat} (hg : Rn C.code C.base B 15 pc (Cs.at0 n) (pc', s', cs)) (hF : Fit C.sp 15) (hs : s'.st = [])
    (H : Pt B C.sp 15 C.z pc M R st m) (hn : st.length = n) (h12 : R 12 = 0) (h14 : R 14 = 0)
    (hcs : ∀ c ∈ cs, c.holds (Vl.at B C.sp M R st m) C.sp 15) (hM : Mm C M1 Z V (s'.m.mm (Vl.at B C.sp M R st m))) (hP : P fun p => (s'.g p).w (Vl.at B C.sp M R st m)) (hl : n ≤ 4000 := by decide) :
    Rch C.code C.base (Tl C M1 Z V P B pc') m :=
  (segR0 hg hF hn h12 h14 H hcs hl).mono fun m' H' => ⟨_, _, hM, hP, by rw [hs] at H'; exact H'⟩
theorem Tl.go0 {P : (Nat → UInt64) → Prop} {st : List UInt64} {n : Nat} (hg : Goes o T 15 s pc (Cs.at0 n) or (pc', s', cs)) (hT : CAt C.code C.base B o T) (hF : Fit C.sp 15) (hs : s'.st = [])
    (H : Pt B C.sp 15 C.z pc M R st m) (hn : st.length = n) (h12 : R 12 = 0) (h14 : R 14 = 0)
    (hcs : ∀ c ∈ cs, c.holds (Vl.at B C.sp M R st m) C.sp 15) (hM : Mm C M1 Z V (s'.m.mm (Vl.at B C.sp M R st m))) (hP : P fun p => (s'.g p).w (Vl.at B C.sp M R st m)) (hl : n ≤ 4000 := by decide) :
    Rch C.code C.base (Tl C M1 Z V P B pc') m := Tl.goR0 (hg.rn hT) hF hs H hn h12 h14 hcs hM hP hl
end
end Mvmproof.Gcp
