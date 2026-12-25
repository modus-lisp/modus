import Mvmproof.Block
import Mvmproof.Proofs.Syscall
import Mvmproof.Proofs.Tls

/-!
# Tools for the block operations' code

A Hoare triple over a piece of code (`Hoare`), with the machine described as the system calls'
lines describe it (`SAt`: registers, the words pushed, and memory but for the stack under the
start's RSP).  `Stk` is that with the registers left alone: what a loop keeps.
-/
namespace Mvmproof
variable [Gca]

/-! ## Triples -/

def Hoare (l : List UInt8) (P Q : X → Prop) : Prop :=
  ∀ (code rest : List UInt8) (base a : Nat), base ≤ a → code.drop (a - base) = l ++ rest →
    ∀ m : X, m.rip = a → P m → Reaches code base (fun m' => m'.rip = a + l.length ∧ Q m') m

theorem Hoare.seq {l1 l2 : List UInt8} {P Q R : X → Prop} (h1 : Hoare l1 P Q) (h2 : Hoare l2 Q R) : Hoare (l1 ++ l2) P R := by
  intro code rest base a hb hd m hm hp
  rw [List.append_assoc] at hd
  refine (h1 code _ base a hb hd m hm hp).trans fun m1 ⟨r1, q1⟩ => ?_
  refine (h2 code rest base _ (by omega) (drop_at hb hd) m1 r1 q1).mono fun m2 ⟨r2, q2⟩ => ⟨?_, q2⟩
  rw [r2, List.length_append]; omega

theorem Hoare.conseq {l : List UInt8} {P P' Q Q' : X → Prop} (h : Hoare l P Q) (hp : ∀ m, P' m → P m) (hq : ∀ m, Q m → Q' m) :
    Hoare l P' Q' := fun code rest base a hb hd m hm p => (h code rest base a hb hd m hm (hp m p)).mono fun _ ⟨r, q⟩ => ⟨r, hq _ q⟩

theorem Hoare.nil {P : X → Prop} : Hoare [] P P := fun _ _ _ _ _ _ _ hm hp => .done ⟨hm, hp⟩

theorem Seg.hoare {l : List UInt8} {R : X → X → Prop} (h : Seg l R) {P Q : X → Prop} (hq : ∀ m m', P m → R m m' → Q m') : Hoare l P Q :=
  fun code rest base a hb hd m hm hp => (h code rest base a hb hd m hm).mono fun _ ⟨r, q⟩ => ⟨r, hq _ _ hp q⟩

/-- One instruction inside `T`, at `a + o`. -/
theorem stepAt {T code rest : List UInt8} {base a : Nat} (hd : code.drop (a - base) = T ++ rest) (hb : base ≤ a) {o : Nat}
    (ho : o ≤ T.length) {i : Instr} {len : Nat} {P : X → Prop} {m : X} (hf : fetch (a + o) (T.drop o ++ rest) = some (i, len))
    (hm : m.rip = a + o) (hex : ∃ m', Exec (a + o + len) i m m')
    (h : ∀ m', Exec (a + o + len) i m m' → Reaches code base P m') : Reaches code base P m := by
  refine Reaches.atF hm (by omega) ?_ hex h
  rw [show a + o - base = (a - base) + o by omega, ← List.drop_drop, hd, List.drop_append_of_le_length ho]
  exact hf

/-! ## The stack -/

section
variable {sp : UInt64} {M : Nat → UInt8} {cap : Nat} {st : List UInt64} {m m' : X}

/-- Not in the `8 * cap` bytes under `sp`. -/
def Off (sp : UInt64) (cap : Nat) (x : Nat) : Prop := x + 8 * cap < sp.toNat ∨ sp.toNat ≤ x

abbrev Stk (sp : UInt64) (M : Nat → UInt8) (cap : Nat) (st : List UInt64) (m : X) : Prop := SAt sp M cap (m.reg, st) m

theorem SAt.stk {R : Nat → UInt64} (h : SAt sp M cap (R, st) m) : Stk sp M cap st m := ⟨fun _ _ => rfl, h.rsp, h.words, h.len, h.oth⟩
theorem SAt.regEq {R R' : Nat → UInt64} (h : SAt sp M cap (R, st) m) (e : ∀ p, p ≠ 4 → R' p = R p) : SAt sp M cap (R', st) m :=
  ⟨fun p hp => (h.regs p hp).trans (e p hp).symm, h.rsp, h.words, h.len, h.oth⟩

/-- Registers but RSP change. -/
theorem Stk.reg (h : Stk sp M cap st m) (h4 : m'.reg 4 = m.reg 4) (hm : m'.mem = m.mem) : Stk sp M cap st m' :=
  ⟨fun _ _ => rfl, h4.trans h.rsp, by rw [hm]; exact h.words, h.len, by rw [hm]; exact h.oth⟩

/-- Memory off the stack changes. -/
theorem Stk.mem {M' : Nat → UInt8} (h : Stk sp M cap st m) (hc : 8 * cap ≤ sp.toNat) (h4 : m'.reg 4 = m.reg 4)
    (hi : ∀ x, ¬ Off sp cap x → m'.mem x = m.mem x) (ho : ∀ x, Off sp cap x → m'.mem x = M' x) : Stk sp M' cap st m' := by
  have hl : st.length ≤ cap := h.len
  refine ⟨fun _ _ => rfl, h4.trans h.rsp, ?_, h.len, fun x hx => ho x hx⟩
  refine Words.congr (st := st) (by omega) (fun a h1 h2 => hi a ?_) h.words
  unfold Off; omega

theorem writeN_iff (N : Nat → UInt8) (a v : UInt64) (w x : Nat) (hx : x < 2 ^ 64) (h : ∀ i : Nat, i < w → (a + i.toUInt64).toNat ≠ x) :
    writeN N a v w x = N x := by
  have := writeN_other N a v w (UInt64.ofNat x) (outside fun i hi e => h i hi (by rw [e, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hx))
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hx] at this

/-- A write off the stack. -/
theorem writeN_in (N : Nat → UInt8) {a v : UInt64} {w : Nat} (ho : ∀ i : Nat, i < w → Off sp cap (a + i.toUInt64).toNat)
    {x : Nat} (hx : ¬ Off sp cap x) : writeN N a v w x = N x := by
  have := toNat_lt64 sp
  exact writeN_iff _ _ _ _ _ (by unfold Off at hx; omega) fun i hi e => hx (e ▸ ho i hi)

theorem writeN_eq {N N' : Nat → UInt8} (a v : UInt64) (w : Nat) {x : Nat} (h : N x = N' x) : writeN N a v w x = writeN N' a v w x := by
  simp only [writeN]; split
  · rfl
  · exact h

theorem Stk.write {a v : UInt64} {w : Nat} (h : Stk sp M cap st m) (hc : 8 * cap ≤ sp.toNat) (h4 : m'.reg 4 = m.reg 4)
    (ho : ∀ i : Nat, i < w → Off sp cap (a + i.toUInt64).toNat) (hm : m'.mem = writeN m.mem a v w) :
    Stk sp (writeN M a v w) cap st m' :=
  h.mem hc h4 (fun x hx => by rw [hm]; exact writeN_in _ ho hx) fun x hx => by rw [hm]; exact writeN_eq _ _ _ (h.oth x hx)

theorem Stk.readZ {R : Nat → UInt64} (h : SAt sp M cap (R, st) m) {a : UInt64} {w : Nat} (ho : ∀ i : Nat, i < w → Off sp cap (a + i.toUInt64).toNat) :
    readZ m.mem a w = readZ M a w := readZ_congr fun i hi => h.oth _ (ho i hi)

/-! ## The string instructions on two memories that agree off the stack -/

theorem movsUp_two {N N' : Nat → UInt8} {d s : UInt64} {n : Nat} (h : ∀ x, Off sp cap x → N x = N' x)
    (hs : ∀ i : Nat, i < n → Off sp cap (s + i.toUInt64).toNat) (hd : ∀ i : Nat, i < n → Off sp cap (d + i.toUInt64).toNat) :
    (∀ x, Off sp cap x → movsUp N d s n x = movsUp N' d s n x) ∧ ∀ x, ¬ Off sp cap x → movsUp N d s n x = N x := by
  induction n generalizing N N' d s with
  | zero => exact ⟨h, fun _ _ => rfl⟩
  | succ n ih =>
    have e : ∀ (a : UInt64) (i : Nat), a + 1 + i.toUInt64 = a + (i + 1).toUInt64 := fun a i => by
      show a + 1 + UInt64.ofNat i = a + UInt64.ofNat (i + 1)
      rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm 1]; rfl
    have s0 := hs 0 (by omega); have d0 := hd 0 (by omega)
    rw [show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero] at s0 d0
    have hd1 : ∀ i : Nat, i < 1 → Off sp cap (d + i.toUInt64).toNat := fun i hi => hd i (by omega)
    obtain ⟨i1, i2⟩ := ih (N := writeN N d (N s.toNat).toUInt64 1) (N' := writeN N' d (N' s.toNat).toUInt64 1) (d := d + 1) (s := s + 1)
      (fun x hx => by rw [h _ s0]; exact writeN_eq _ _ _ (h x hx)) (fun i hi => by rw [e]; exact hs _ (by omega)) (fun i hi => by rw [e]; exact hd _ (by omega))
    exact ⟨i1, fun x hx => (i2 x hx).trans (writeN_in _ hd1 hx)⟩

theorem stosUp_two {N N' : Nat → UInt8} {a v : UInt64} {w n : Nat} (h : ∀ x, Off sp cap x → N x = N' x)
    (hd : ∀ i : Nat, i < w * n → Off sp cap (a + i.toUInt64).toNat) :
    (∀ x, Off sp cap x → stosUp N a v w n x = stosUp N' a v w n x) ∧ ∀ x, ¬ Off sp cap x → stosUp N a v w n x = N x := by
  induction n generalizing N N' a with
  | zero => exact ⟨h, fun _ _ => rfl⟩
  | succ n ih =>
    have hd1 : ∀ i : Nat, i < w → Off sp cap (a + i.toUInt64).toNat := fun i hi => hd i (by rw [Nat.mul_succ]; omega)
    obtain ⟨i1, i2⟩ := ih (N := writeN N a v w) (N' := writeN N' a v w) (a := a + UInt64.ofNat w)
      (fun x hx => writeN_eq _ _ _ (h x hx)) fun i hi => by
        rw [show a + UInt64.ofNat w + i.toUInt64 = a + (w + i).toUInt64 by
          show a + UInt64.ofNat w + UInt64.ofNat i = a + UInt64.ofNat (w + i); rw [UInt64.ofNat_add, UInt64.add_assoc]]
        exact hd _ (by rw [Nat.mul_succ]; omega)
    exact ⟨i1, fun x hx => (i2 x hx).trans (writeN_in _ hd1 hx)⟩
end

/-! ## Lines -/

theorem sl_hoare {l : List UInt8} {is : List Instr} (hd : Dec l is) {sp : UInt64} {M : Nat → UInt8} {cap : Nat} (hc : 8 * cap ≤ sp.toNat)
    {x x' : SL} (hx : slRun sp cap is x = some x') : Hoare l (SAt sp M cap x) (SAt sp M cap x') :=
  fun _ _ _ _ hb hdr _ hm h => sl_run hc hd hx hb hdr hm h

end Mvmproof
