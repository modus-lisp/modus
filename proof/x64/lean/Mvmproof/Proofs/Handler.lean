import Mvmproof.Program

/-!
# The handler stack

`setjmp` (trap #x0510), `longjmp` (#x0511) and `clear-handler` (#x0512) keep a stack of
handler frames in the thread's window: the armed frame (RSP, RBP, IP, RBX) at `hArmed`, the
number of frames stored at `hDepth`, the frames from `hFrames`, 32 bytes each.  `Win fs L M`:
in memory `M` the stack holds `L`, the first of which is whatever was armed before any
handler of the program's (`L.length - 1` frames stored, the last of `L` armed).

The bytes are among the tables (`Env.H`): no template of the program's writes them, so an
activation keeps them (`ARep.hw`), and only these three traps change them.
-/
namespace Mvmproof
variable [Gca]

/-- A handler frame: where a longjmp to it lands.  (Its fourth word, RBX, is left out: a collection moves it if the stack is
one that waits, and not if it is the running one.) -/
structure Hfr where
  rsp : UInt64
  rbp : UInt64
  ip : UInt64

def frameAt (M : Nat → UInt8) (a : UInt64) : Hfr :=
  ⟨read64 M a, read64 M (a + 8), read64 M (a + 16)⟩

/-- The handler stack in `M` holds `L` (and in the bare build no pop is to be left out). -/
def Win (fs : UInt64) (L : List Hfr) (M : Nat → UInt8) : Prop :=
  read64 M (fs + hDepth) = UInt64.ofNat (L.length - 1) ∧
  (∀ i (hi : i + 1 < L.length), frameAt M (fs + hFrames + UInt64.ofNat (32 * i)) = L[i]) ∧
  (∀ f, L.getLast? = some f → frameAt M (fs + hArmed) = f) ∧
  (bareM = true → read64 M (fs + UInt64.ofNat 0x10000D20) = 0)

/-- The depth there. -/
theorem Win.dep {fs : UInt64} {L : List Hfr} {M : Nat → UInt8} (h : Win fs L M) (l : L.length ≤ 513) : (read64 M (fs + 0x10000400)).toNat ≤ 512 := by
  rw [show read64 M (fs + 0x10000400) = _ from h.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega

/-- The handler stack's bytes are among the tables, outside the stack; and in the bare build the window is at 0. -/
def Env.Hw (E : Env) : Prop := (bareM = true → E.fs = 0) ∧ ∀ o, hByte o → E.H (E.fs + UInt64.ofNat o)

theorem ofNat_add' (a : UInt64) (o i : Nat) : a + UInt64.ofNat o + i.toUInt64 = a + UInt64.ofNat (o + i) := by
  rw [UInt64.add_assoc, UInt64.ofNat_add]

/-- A word of the handler stack's bytes, not a saved RBX, reads the same in memories that agree on them. -/
theorem read64_H {E : Env} (hw : E.Hw) {M M' : Nat → UInt8} (hM : ∀ x, E.Hk x → M x.toNat = M' x.toNat)
    {o : Nat} (ho : ∀ i, i < 8 → hByte (o + i) ∧ ¬ hRbx (o + i)) :
    read64 M (E.fs + UInt64.ofNat o) = read64 M' (E.fs + UInt64.ofNat o) :=
  read64_agree fun i hi => by
    rw [ofNat_add']
    refine hM _ ⟨hw.2 _ (ho i hi).1, ?_⟩
    have h := ho i hi
    rw [add_sub_left', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := h.1; have := hFr_or; unfold hByte at *; omega)]
    exact h.2

theorem frameAt_H {E : Env} (hw : E.Hw) {M M' : Nat → UInt8} (hM : ∀ x, E.Hk x → M x.toNat = M' x.toNat)
    {o : Nat} (ho : ∀ i, i < 24 → hByte (o + i) ∧ ¬ hRbx (o + i)) :
    frameAt M (E.fs + UInt64.ofNat o) = frameAt M' (E.fs + UInt64.ofNat o) := by
  have e : ∀ k : Nat, E.fs + UInt64.ofNat o + UInt64.ofNat k = E.fs + UInt64.ofNat (o + k) := fun k => by
    rw [UInt64.add_assoc, UInt64.ofNat_add]
  unfold frameAt
  rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, show (16 : UInt64) = UInt64.ofNat 16 from rfl, e, e,
    read64_H hw hM (o := o) (fun i hi => ho i (by omega)),
    read64_H hw hM (o := o + 8) (fun i hi => by rw [Nat.add_assoc]; exact ho _ (by omega)),
    read64_H hw hM (o := o + 16) (fun i hi => by rw [Nat.add_assoc]; exact ho _ (by omega))]

theorem hDepth_eq : hDepth = UInt64.ofNat 0x10000400 := rfl
theorem hArmed_eq : hArmed = UInt64.ofNat 0x10000180 := rfl

theorem frames_eq (fs : UInt64) (i : Nat) :
    fs + hFrames + UInt64.ofNat (32 * i) = fs + UInt64.ofNat (hFr + 32 * i) := by
  rw [UInt64.add_assoc, show hFrames = UInt64.ofNat hFr from rfl, ← UInt64.ofNat_add]

/-- `Win` reads only the handler stack's bytes (of at most 512 frames), and no saved RBX. -/
theorem Win.congr {E : Env} (hw : E.Hw) {L : List Hfr} {M M' : Nat → UInt8} (hL : L.length ≤ 513)
    (hM : ∀ x, E.Hk x → M x.toNat = M' x.toNat) (h : Win E.fs L M) : Win E.fs L M' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hor := hFr_or
  refine ⟨?_, fun i hi => ?_, fun f hf => ?_, fun hB => ?_⟩
  · rw [hDepth_eq, ← read64_H hw hM (fun i hi => ⟨.inr (.inl ⟨by omega, by omega⟩), by unfold hRbx; omega⟩)]; exact h1
  · rw [frames_eq, ← frameAt_H hw hM (fun j hj => ⟨.inr (.inr (.inr (.inl ⟨by omega, by omega⟩))), by unfold hRbx; omega⟩), ← frames_eq]; exact h2 i hi
  · rw [hArmed_eq, ← frameAt_H hw hM (fun i hi => ⟨.inl ⟨by omega, by omega⟩, by unfold hRbx; omega⟩)]; exact h3 f hf
  · have := hFr_bare hB
    rw [← read64_H hw hM (fun i hi => ⟨.inr (.inr (.inr (.inr ⟨by omega, by omega⟩))), by unfold hRbx; omega⟩)]; exact h4 hB

theorem Win.take {fs : UInt64} {L : List Hfr} {M : Nat → UInt8} {d : Nat} (h : Win fs L M) (hd : L.length ≤ d) :
    Win fs (L.take d) M := by rw [List.take_of_length_le hd]; exact h

/-! ## Words of the window -/

theorem fs_sub (fs : UInt64) (a b : Nat) : fs + UInt64.ofNat b - (fs + UInt64.ofNat a) = UInt64.ofNat b - UInt64.ofNat a := by
  rw [← sub_sub', add_sub_left']

theorem fs_add (fs : UInt64) (a k : Nat) : fs + UInt64.ofNat a + UInt64.ofNat k = fs + UInt64.ofNat (a + k) := by
  rw [UInt64.add_assoc, UInt64.ofNat_add]

/-- A word of the window written, another read. -/
theorem rdw (M : Nat → UInt8) (fs : UInt64) {a b : Nat} (v : UInt64) (ha : a < 2 ^ 40) (hb : b < 2 ^ 40)
    (h : a + 8 ≤ b ∨ b + 8 ≤ a) :
    read64 (write64 M (fs + UInt64.ofNat a) v) (fs + UInt64.ofNat b) = read64 M (fs + UInt64.ofNat b) :=
  read64_write64_dj _ _ ⟨by rw [fs_sub]; simp only [UInt64.toNat_sub, UInt64.toNat_ofNat', Nat.reducePow]; omega,
    by rw [fs_sub]; simp only [UInt64.toNat_sub, UInt64.toNat_ofNat', Nat.reducePow]; omega⟩

/-- A write of the handler stack's bytes leaves the others. -/
theorem wrw_other (M : Nat → UInt8) (fs v : UInt64) {a : Nat} (ha : ∀ i, i < 8 → hByte (a + i)) (ha' : a < 2 ^ 40)
    {x : UInt64} (hx : ¬ hByte (x - fs).toNat) : write64 M (fs + UInt64.ofNat a) v x.toNat = M x.toNat := by
  apply write64_other
  rw [show x - (fs + UInt64.ofNat a) = (x - fs) - UInt64.ofNat a by rw [sub_sub']]
  generalize x - fs = y at *
  have : ¬ (a ≤ y.toNat ∧ y.toNat < a + 8) := fun ⟨h1, h2⟩ => hx (by
    have := ha (y.toNat - a) (by omega); rwa [show a + (y.toNat - a) = y.toNat by omega] at this)
  have := toNat_lt64 y
  simp only [UInt64.toNat_sub, UInt64.toNat_ofNat', Nat.reducePow]; omega

theorem frameAt_eq (M : Nat → UInt8) (fs : UInt64) (b : Nat) :
    frameAt M (fs + UInt64.ofNat b) = ⟨read64 M (fs + UInt64.ofNat b), read64 M (fs + UInt64.ofNat (b + 8)),
      read64 M (fs + UInt64.ofNat (b + 16))⟩ := by
  unfold frameAt; rw [← fs_add, ← fs_add]; rfl

/-- A word written outside a frame. -/
theorem frameAt_w (M : Nat → UInt8) (fs : UInt64) {a b : Nat} (v : UInt64) (ha : a < 2 ^ 40) (hb : b + 32 < 2 ^ 40)
    (h : a + 8 ≤ b ∨ b + 32 ≤ a) :
    frameAt (write64 M (fs + UInt64.ofNat a) v) (fs + UInt64.ofNat b) = frameAt M (fs + UInt64.ofNat b) := by
  rw [frameAt_eq, frameAt_eq, rdw _ _ _ ha (by omega) (by omega), rdw _ _ _ ha (by omega) (by omega),
    rdw _ _ _ ha (by omega) (by omega)]

/-- A byte of the stack, or of the program's, is not the handler stack's. -/
theorem Env.Hw.not {E : Env} (hw : E.Hw) {x : UInt64} (hx : (E.lo ≤ x.toNat ∧ x.toNat < E.hi) ∨ ¬ E.T x) :
    ¬ hByte (x - E.fs).toNat := fun hb => by
  have := hw.2 _ hb
  rw [UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel] at this
  rcases hx with hx | hx
  · rcases this.2.2 with h | h <;> omega
  · exact hx this.1

end Mvmproof
