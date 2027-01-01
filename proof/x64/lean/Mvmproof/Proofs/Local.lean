import Mvmproof.Proofs.Gc

/-!
# An instruction depends only on what it reads

`step_local`: two MVM states that agree on the registers an instruction reads and on the bytes
it reads give results that agree on what the instruction wrote, and still agree everywhere they
did.  The templates' theorems are about a spec state that knows every vreg and all of memory;
with this they also speak about a program state where some vregs are unknown (lost in a call, or
never set) and some memory is not the program's (the stack, the collector's tables).
-/
namespace Mvmproof
variable [Gca]

/-- The vregs `o` reads. -/
def uses : Op → List Nat
  | .mov _ s | .neg _ s | .shl _ s _ | .shr _ s _ | .sar _ s _ | .car _ s | .cdr _ s | .objTag _ s
  | .objRef _ s _ | .load _ s _ => [s]
  | .objSubtag _ s | .arrayLen _ s | .consp _ s | .atom _ s | .bnull s | .bnnull s => [s, 19]
  | .li .. | .br | .beq | .bne | .blt | .bge | .ble | .bgt | .bvs => []
  | .add _ a b | .sub _ a b | .adds _ a b | .subs _ a b | .band _ a b | .bor _ a b | .bxor _ a b
  | .mul _ a b | .div _ a b | .mod _ a b | .shlv _ a b | .sarv _ a b | .aref _ a b | .u8ref _ a b | .cmp a b | .test a b
  | .setcar a b | .setcdr a b | .objSet a _ b | .store a b _ => [a, b]
  | .inc d | .dec d => [d]
  | .cmpImm a _ | .testImm a _ => [a]
  | .aset o i s | .u8set o i s => [o, i, s]
  | .cons _ a b => [a, b, 17]
  | .sapNew _ a => [a, 17]
  | .allocCons _ | .allocObj .. => [17]
  | .allocVec _ _ n => [n, 17]
  | .gcCheck | .gcCheckN .. => [17, 18]
  | .gcCheckR r _ _ => [r, 17, 18]

/-- The vregs `o` writes. -/
def defs : Op → List Nat
  | .mov d _ | .li d _ | .add d _ _ | .sub d _ _ | .adds d _ _ | .subs d _ _ | .band d _ _
  | .bor d _ _ | .bxor d _ _ | .mul d _ _ | .div d _ _ | .mod d _ _ | .neg d _ | .inc d | .dec d
  | .shl d _ _ | .shr d _ _ | .sar d _ _ | .shlv d _ _ | .sarv d _ _ | .car d _ | .cdr d _ | .objRef d _ _ | .aref d _ _ | .u8ref d _ _
  | .load d _ _ | .objTag d _ | .consp d _ | .atom d _ | .objSubtag d _ | .arrayLen d _ => [d]
  | .cons d _ _ | .allocCons d | .allocObj d _ _ | .sapNew d _ | .allocVec _ d _ => [d, 17]
  | _ => []

/-- `K` without the vregs in `ds`. -/
def kdef (ds : List Nat) (K : Nat → Bool) : Nat → Bool := fun v => K v && !decide (v ∈ ds)

theorem kdef1 (K : Nat → Bool) (d : Nat) {v : Nat} (h : kdef [d] K v = false) : v = d ∨ K v = false := by
  unfold kdef at h
  by_cases e : v = d
  · exact .inl e
  · right; cases hk : K v with
    | false => rfl
    | true => rw [hk] at h; simp [e] at h

theorem kdef0 {K : Nat → Bool} {v : Nat} (h : kdef [] K v = false) : K v = false := by
  simpa [kdef] using h

theorem kdef2 (K : Nat → Bool) (d e : Nat) {v : Nat} (h : kdef [d, e] K v = false) : v = d ∨ v = e ∨ K v = false := by
  unfold kdef at h
  by_cases h1 : v = d
  · exact .inl h1
  · by_cases h2 : v = e
    · exact .inr (.inl h2)
    · right; right; cases hk : K v with
      | false => rfl
      | true => rw [hk] at h; simp [h1, h2] at h

/-- The same on the vregs outside `K`, on the bytes in `O`, and on the flags. -/
structure Agree (K : Nat → Bool) (O : UInt64 → Prop) (s s0 : S) : Prop where
  reg : ∀ v, okReg v → K v = false → s0.reg v = s.reg v
  mem : ∀ x, O x → s0.mem x.toNat = s.mem x.toNat
  cc : s0.cc = s.cc
  v : s0.v = s.v

section
variable {K : Nat → Bool} {O : UInt64 → Prop} {s s0 : S}

theorem Agree.set (h : Agree K O s s0) (d : Nat) (w : UInt64) : Agree (kdef [d] K) O (s.set d w) (s0.set d w) := by
  refine ⟨fun v hv hk => ?_, h.mem, h.cc, h.v⟩
  simp only [S.set, upd]
  by_cases e : v = d
  · simp [e]
  · simp only [e, ↓reduceIte]; exact h.reg v hv ((kdef1 K d hk).resolve_left e)

theorem Agree.clobber (h : Agree K O s s0) : Agree K O s.clobber s0.clobber := ⟨h.reg, h.mem, rfl, rfl⟩

theorem Agree.flags (h : Agree K O s s0) (c : Option CC) (b : Option Bool) :
    Agree K O { s with cc := c, v := b } { s0 with cc := c, v := b } := ⟨h.reg, h.mem, rfl, rfl⟩

theorem Agree.none (h : Agree K O s s0) : Agree (kdef [] K) O s s0 := ⟨fun v hv hk => h.reg v hv (kdef0 hk), h.mem, h.cc, h.v⟩

theorem Agree.setMem (h : Agree K O s s0) {M M0 : Nat → UInt8} (hm : ∀ x : UInt64, O x → M0 x.toNat = M x.toNat) :
    Agree K O { s with mem := M } { s0 with mem := M0 } := ⟨h.reg, hm, h.cc, h.v⟩

theorem Agree.alloc (h : Agree K O s s0) (h17 : s0.reg 17 = s.reg 17) (d : Nat) (w : UInt64) (z : Nat) :
    Agree (kdef [d, 17] K) O (s.alloc d w z) (s0.alloc d w z) := by
  refine ⟨fun v hv hk => ?_, h.mem, rfl, rfl⟩
  simp only [S.alloc, S.clobber, S.set, upd, h17]
  by_cases e7 : v = 17
  · simp [e7]
  · by_cases e : v = d
    · simp [e]
    · simp only [e7, e, ↓reduceIte]
      exact h.reg v hv (((kdef2 K d 17 hk).resolve_left e).resolve_left e7)

/-- A word read from bytes both have. -/
theorem Agree.read (h : Agree K O s s0) {a : UInt64} (ha : ∀ i : Nat, i < 8 → O (a + i.toUInt64)) :
    read64 s0.mem a = read64 s.mem a := read64_agree fun i hi => h.mem _ (ha i hi)
end

/-- The outcomes correspond. -/
def SameRes (K : Nat → Bool) (O : UInt64 → Prop) : Res → Res → Prop
  | .next s, .next s0 => Agree K O s s0
  | .jump s, .jump s0 => Agree K O s s0
  | .gc s, .gc s0 => Agree K O s s0
  | .undef, .undef => True
  | _, _ => False

theorem step_local {K : Nat → Bool} {O : UInt64 → Prop} {s s0 : S} (h : Agree K O s s0) {o : Op} (ho : o.ok)
    (hu : ∀ v ∈ uses o, K v = false) (hr : ∀ p ∈ reads s o, ∀ i : Nat, i < p.2 → O (p.1 + i.toUInt64)) :
    SameRes (kdef (defs o) K) O (step s o) (step s0 o) := by
  have r17 := h.reg 17 (by decide)
  have r18 := h.reg 18 (by decide)
  have r19 := h.reg 19 (by decide)
  have ck : ∀ e : UInt64, K 18 = false → SameRes (kdef [] K) O (check s e) (check s0 e) := fun e h18 => by
    unfold check; rw [r18 h18]; split <;> exact h.clobber.none
  have br : ∀ c : Option Bool, SameRes (kdef [] K) O (branch s c) (branch s0 c) := fun c => by
    cases c with
    | none => trivial
    | some b => cases b <;> exact h.none
  have br' : ∀ c : Option Bool, SameRes (kdef [] K) O (branch s.clobber c) (branch s0.clobber c) := fun c => by
    cases c with
    | none => trivial
    | some b => cases b <;> exact h.clobber.none
  cases o with
  | mov d a => rw [step, step, h.reg a ho.2 (hu a (by simp [uses]))]; exact h.set d _
  | li d i => exact h.set d i
  | neg d a => rw [step, step, h.reg a ho.2 (hu a (by simp [uses]))]; exact (h.set d _).clobber
  | shl d a | shr d a | sar d a =>
    rw [step, step, h.reg a ho.2 (hu a (by simp [uses]))]; exact (h.set d _).clobber
  | objTag d a => rw [step, step, h.reg a ho.2 (hu a (by simp [uses]))]; exact (h.set d _).clobber
  | inc d | dec d => rw [step, step, h.reg d ho (hu d (by simp [uses]))]; exact (h.set d _).clobber
  | add d a b | sub d a b | band d a b | bor d a b | bxor d a b | mul d a b =>
    rw [step, step, h.reg a ho.2.1 (hu a (by simp [uses])), h.reg b ho.2.2 (hu b (by simp [uses]))]
    exact (h.set d _).clobber
  | shlv d a c | sarv d a c =>
    rw [step, step, h.reg a ho.2.1 (hu a (by simp [uses])), h.reg c ho.2.2 (hu c (by simp [uses]))]
    exact (h.set d _).clobber
  | adds d a b | subs d a b =>
    rw [step, step, h.reg a ho.2.1 (hu a (by simp [uses])), h.reg b ho.2.2 (hu b (by simp [uses]))]
    exact (h.set d _).flags _ _
  | div d a b | mod d a b =>
    rw [step, step, h.reg a ho.2.1 (hu a (by simp [uses])), h.reg b ho.2.2 (hu b (by simp [uses]))]
    split
    · trivial
    · exact (h.set d _).clobber
  | cmp a b | test a b =>
    rw [step, step, h.reg a ho.1 (hu a (by simp [uses])), h.reg b ho.2 (hu b (by simp [uses]))]
    exact (h.flags _ _).none
  | cmpImm a i | testImm a i => rw [step, step, h.reg a ho (hu a (by simp [uses]))]; exact (h.flags _ _).none
  | br => exact h.none
  | beq | bne | blt | bge | ble | bgt => rw [step, step, h.cc]; exact br _
  | bvs => rw [step, step, h.v]; exact br _
  | bnull a | bnnull a =>
    rw [step, step, h.reg a ho (hu a (by simp [uses])), r19 (hu 19 (by simp [uses]))]; exact br' _
  | consp d a | atom d a =>
    rw [step, step, h.reg a ho.2.1 (hu a (by simp [uses])), r19 (hu 19 (by simp [uses]))]; exact (h.set d _).clobber
  | car d a | cdr d a =>
    rw [step, step, h.reg a ho.2 (hu a (by simp [uses])), h.read (hr (_, 8) (.head _))]; exact h.set d _
  | objRef d a i =>
    rw [step, step, h.reg a ho.2.1 (hu a (by simp [uses])), h.read (hr (_, 8) (.head _))]; exact h.set d _
  | aref d a i =>
    rw [step, step, h.reg a ho.2.1 (hu a (by simp [uses])), h.reg i ho.2.2 (hu i (by simp [uses])),
      h.read (hr (_, 8) (.head _))]
    exact (h.set d _).clobber
  | load d a w =>
    rw [step, step, h.reg a ho.2.1 (hu a (by simp [uses])),
      readZ_agree (m := s0.mem) (m' := s.mem) fun i hi => h.mem _ (hr (s.reg a, 2 ^ w) (by simp [reads]) i hi)]
    exact h.set d _
  | objSubtag d a | arrayLen d a =>
    rw [step, step, h.reg a ho.2.1 (hu a (by simp [uses])), h.reg 19 (by decide) (hu 19 (by simp [uses]))]
    by_cases e : isObj (s.reg a) (s.reg 19)
    · simp only [e, ite_true, header]; rw [h.read (a := s.reg a - 9) (hr (_, 8) (by simp [reads, e]))]; exact (h.set d _).clobber
    · simp only [e]; exact (h.set d _).clobber
  | setcar a b | setcdr a b =>
    rw [step, step, h.reg a ho.1 (hu a (by simp [uses])), h.reg b ho.2 (hu b (by simp [uses]))]
    exact (h.setMem fun x hx => writeN_congr _ _ _ _ (h.mem x hx)).none
  | objSet a i b =>
    rw [step, step, h.reg a ho.1 (hu a (by simp [uses])), h.reg b ho.2.1 (hu b (by simp [uses]))]
    exact (h.setMem fun x hx => writeN_congr _ _ _ _ (h.mem x hx)).none
  | aset a i b =>
    rw [step, step, h.reg a ho.1 (hu a (by simp [uses])), h.reg i ho.2.1 (hu i (by simp [uses])),
      h.reg b ho.2.2 (hu b (by simp [uses]))]
    exact (h.setMem fun x hx => writeN_congr _ _ _ _ (h.mem x hx)).clobber.none
  | store a b w =>
    rw [step, step, h.reg a ho.1 (hu a (by simp [uses])), h.reg b ho.2.1 (hu b (by simp [uses]))]
    exact (h.setMem fun x hx => writeN_congr _ _ _ _ (h.mem x hx)).none
  | cons d a b =>
    have e17 := r17 (hu 17 (by simp [uses]))
    rw [step, step, h.reg a ho.2.2.1 (hu a (by simp [uses])), h.reg b ho.2.2.2 (hu b (by simp [uses])), e17]
    exact (h.alloc e17 d _ _).setMem fun x hx => writeN_congr _ _ _ _ (writeN_congr _ _ _ _ (h.mem x hx))
  | sapNew d a =>
    have e17 := r17 (hu 17 (by simp [uses]))
    rw [step, step, h.reg a ho.2.2 (hu a (by simp [uses])), e17]
    exact (h.alloc e17 d _ _).setMem fun x hx => sapMem_congr _ _ _ (h.mem x hx)
  | allocCons d =>
    have e17 := r17 (hu 17 (by simp [uses]))
    rw [step, step, e17]; exact h.alloc e17 d _ _
  | allocObj d n st =>
    have e17 := r17 (hu 17 (by simp [uses]))
    rw [step, step, e17]
    exact (h.alloc e17 d _ _).setMem fun x hx => zeroW_congr _ _ (writeN_congr _ _ _ _ (h.mem x hx)) _
  | allocVec k d n =>
    have e17 := r17 (hu 17 (by simp [uses]))
    rw [step, step, h.reg n ho.2.2 (hu n (by simp [uses])), e17]
    split
    · exact (h.alloc e17 d _ _).setMem fun x hx => Vec.mem_congr _ _ _ _ (h.mem x hx)
    · trivial
  | gcCheck | gcCheckN n ex =>
    rw [step, step, r17 (hu 17 (by simp [uses]))]; exact ck _ (hu 18 (by simp [uses]))
  | gcCheckR r k ex =>
    rw [step, step, r17 (hu 17 (by simp [uses])), h.reg r ho (hu r (by simp [uses]))]
    exact ck _ (hu 18 (by simp [uses]))
  | u8ref d a i =>
    have ea : u8a s0 a i = u8a s a i := by
      unfold u8a; rw [h.reg a ho.2.1 (hu a (by simp [uses])), h.reg i ho.2.2 (hu i (by simp [uses]))]
    rw [step, step, ea, readZ_agree (m := s0.mem) (m' := s.mem)
      fun j hj => h.mem _ (hr (u8a s a i, 1) (by simp [reads]) j hj)]
    exact (h.set d _).clobber
  | u8set a i b =>
    have ea : u8a s0 a i = u8a s a i := by
      unfold u8a; rw [h.reg a ho.1 (hu a (by simp [uses])), h.reg i ho.2.1 (hu i (by simp [uses]))]
    rw [step, step, ea, h.reg b ho.2.2 (hu b (by simp [uses]))]
    exact (h.setMem fun x hx => writeN_congr _ _ _ _ (h.mem x hx)).clobber.none

theorem reads_local {K : Nat → Bool} {O : UInt64 → Prop} {s s0 : S} (h : Agree K O s s0) {o : Op} (ho : o.ok)
    (hu : ∀ v ∈ uses o, K v = false) : reads s0 o = reads s o ∧ writes s0 o = writes s o := by
  have r17 := h.reg 17 (by decide)
  cases o with
  | car d a | cdr d a =>
    simp only [reads, writes, h.reg a ho.2 (hu a (by simp [uses])), and_self]
  | objSubtag d a | arrayLen d a =>
    simp only [reads, writes, h.reg a ho.2.1 (hu a (by simp [uses])), h.reg 19 (by decide) (hu 19 (by simp [uses])), and_self]
  | objRef d a i | load d a i => simp only [reads, writes, h.reg a ho.2.1 (hu a (by simp [uses])), and_self]
  | aref d a i =>
    simp only [reads, writes, h.reg a ho.2.1 (hu a (by simp [uses])), h.reg i ho.2.2 (hu i (by simp [uses])), and_self]
  | setcar a b | setcdr a b | objSet a i b | store a b w =>
    simp only [reads, writes, h.reg a ho.1 (hu a (by simp [uses])), and_self]
  | aset a i b =>
    simp only [reads, writes, h.reg a ho.1 (hu a (by simp [uses])), h.reg i ho.2.1 (hu i (by simp [uses])), and_self]
  | cons d a b | allocObj d n st | sapNew d a => simp only [reads, writes, r17 (hu 17 (by simp [uses])), and_self]
  | allocVec k d n =>
    simp only [reads, writes, r17 (hu 17 (by simp [uses])), h.reg n ho.2.2 (hu n (by simp [uses])), and_self]
  | u8ref d a i =>
    simp only [reads, writes, u8a, h.reg a ho.2.1 (hu a (by simp [uses])), h.reg i ho.2.2 (hu i (by simp [uses])),
      and_self]
  | u8set a i b =>
    simp only [reads, writes, u8a, h.reg a ho.1 (hu a (by simp [uses])), h.reg i ho.2.1 (hu i (by simp [uses])),
      and_self]
  | _ => exact ⟨rfl, rfl⟩

end Mvmproof
