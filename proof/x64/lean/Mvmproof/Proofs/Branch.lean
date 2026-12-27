import Mvmproof.Proofs.Imm

/-!
# Branches: `br beq bne blt bge ble bgt bvs bnull bnnull`

A branch template ends in `jcc rel32` (or `jmp rel32`) whose offset the label fixup fills in
later; the translator emits it as 0 (`eJcc_zero`).  So the theorems hold for every offset `off`
in the rel32 range: from a representing state, the code falls through to the next byte when
the spec says `next` and lands on `here + off` when it says `jump`, in a state that represents
the spec's.  `bnull`/`bnnull` compare with R15 (VN) first.
-/

namespace Mvmproof
variable [Gca]

/-- A branch template `pre ++ jcc c, rel32` implements `o`. -/
def BrImpl (o : Op) (pre : List UInt8) (c : Cc) : Prop :=
  emit o = pre ++ eJccTo c.nibble 0 ∧
  ∀ off : Int, -2^31 ≤ off → off < 2^31 → ∀ (code rest : List UInt8) (base a : Nat), base ≤ a →
    code.drop (a - base) = pre ++ eJccTo c.nibble off ++ rest →
    ∀ m s, m.rip = a → Rep s m → StackOk m →
      (∀ s', step s o = .next s' → Reaches code base (fun m' =>
        m'.rip = a + pre.length + 6 ∧ Rep s' m' ∧ Frame m m') m) ∧
      (∀ s', step s o = .jump s' → Reaches code base (fun m' =>
        m'.rip = (((a + pre.length + 6 : Nat) : Int) + off).toNat ∧ Rep s' m' ∧ Frame m m') m)

/-- Where `jcc c, rel32 off` at `a` goes from `m`. -/
def jccTo (c : Cc) (m : X) (a : Nat) (off : Int) : Nat :=
  if c.holds m then (((a + 6 : Nat) : Int) + off).toNat else a + 6

theorem reach_jcc (c : Cc) {off : Int} (h1 : -2^31 ≤ off) (h2 : off < 2^31) {code rest : List UInt8}
    {base a : Nat} (hb : base ≤ a) (hd : code.drop (a - base) = eJccTo c.nibble off ++ rest)
    {m : X} (hm : m.rip = a) :
    Reaches code base (fun m' => m' = { m with rip := jccTo c m a off }) m :=
  Reaches.at hm hb (by rw [hd]; exact decode_jcc a rest c h1 h2) ⟨_, .jcc⟩
    fun m' hx => by cases hx; exact .done rfl

theorem Rep.rip {s : S} {m : X} (h : Rep s m) (r : Nat) : Rep s { m with rip := r } := h

theorem Frame.rip (m : X) (r : Nat) : Frame m { m with rip := r } := Frame.refl m

/-- A branch on the condition codes, `c` reading the flags as `f` reads the codes. -/
theorem cond_br {o : Op} {c : Cc} (f : CC → Bool) (he : emit o = eJccTo c.nibble 0)
    (hs : ∀ s, step s o = branch s (s.cc.map f))
    (hc : ∀ (m : X) (k : CC), m.zf = k.eq → (m.sf != m.of) = k.lt → c.holds m = f k) :
    BrImpl o [] c := by
  refine ⟨by rw [he]; rfl, fun off h1 h2 code rest base a hb hd m s hm hr _ => ?_⟩
  simp only [List.nil_append, List.length_nil, Nat.add_zero] at hd ⊢
  have hj := reach_jcc c h1 h2 hb hd hm
  cases hcc : s.cc with
  | none => refine ⟨fun s' h => ?_, fun s' h => ?_⟩ <;> simp [hs, hcc, branch] at h
  | some k =>
    have hk := hc m k (hr.2.1 k hcc).1 (hr.2.1 k hcc).2
    refine ⟨fun s' h => hj.mono fun m' hm' => ?_, fun s' h => hj.mono fun m' hm' => ?_⟩ <;>
      rw [hs, hcc] at h <;> subst hm' <;> cases hf : f k <;> simp [branch, hf] at h <;> subst h <;>
      simp only [jccTo, hk, hf, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨trivial, hr.rip _, Frame.rip _ _⟩

theorem beq_impl : BrImpl .beq [] .e :=
  cond_br (·.eq) rfl (fun _ => rfl) fun m k hz _ => by simp [Cc.holds, hz]
theorem bne_impl : BrImpl .bne [] .ne :=
  cond_br (fun k => !k.eq) rfl (fun _ => rfl) fun m k hz _ => by simp [Cc.holds, hz]
theorem blt_impl : BrImpl .blt [] .l :=
  cond_br (·.lt) rfl (fun _ => rfl) fun m k _ hl => by simp [Cc.holds, hl]
theorem bge_impl : BrImpl .bge [] .ge :=
  cond_br (fun k => !k.lt) rfl (fun _ => rfl) fun m k _ hl => by
    simp only [Cc.holds, ← hl]; cases m.sf <;> cases m.of <;> rfl
theorem ble_impl : BrImpl .ble [] .le :=
  cond_br (fun k => k.eq || k.lt) rfl (fun _ => rfl) fun m k hz hl => by simp [Cc.holds, hz, hl]
theorem bgt_impl : BrImpl .bgt [] .g :=
  cond_br (fun k => !k.eq && !k.lt) rfl (fun _ => rfl) fun m k hz hl => by
    simp only [Cc.holds, hz, ← hl]; cases m.sf <;> cases m.of <;> rfl

/-- `bvs` reads V, which is OF. -/
theorem bvs_impl : BrImpl .bvs [] .o := by
  refine ⟨rfl, fun off h1 h2 code rest base a hb hd m s hm hr _ => ?_⟩
  simp only [List.nil_append, List.length_nil, Nat.add_zero] at hd ⊢
  have hj := reach_jcc .o h1 h2 hb hd hm
  cases hv : s.v with
  | none => refine ⟨fun s' h => ?_, fun s' h => ?_⟩ <;> simp [step, hv, branch] at h
  | some k =>
    have hk : Cc.holds .o m = k := hr.2.2 k hv
    refine ⟨fun s' h => hj.mono fun m' hm' => ?_, fun s' h => hj.mono fun m' hm' => ?_⟩ <;>
      simp only [step, hv] at h <;> subst hm' <;> cases k <;> simp [branch] at h <;> subst h <;>
      simp only [jccTo, hk, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨trivial, hr.rip _, Frame.rip _ _⟩

/-- `br`: always jumps. -/
theorem br_impl : emit .br = eJmpTo 0 ∧
    ∀ off : Int, -2^31 ≤ off → off < 2^31 → ∀ (code rest : List UInt8) (base a : Nat), base ≤ a →
      code.drop (a - base) = eJmpTo off ++ rest → ∀ m s, m.rip = a → Rep s m →
      step s .br = .jump s ∧ Reaches code base (fun m' =>
        m'.rip = (((a + 5 : Nat) : Int) + off).toNat ∧ Rep s m' ∧ Frame m m') m :=
  ⟨rfl, fun off h1 h2 code rest base a hb hd m s hm hr => ⟨rfl,
    Reaches.at hm hb (by rw [hd]; exact decode_jmp a rest h1 h2) ⟨_, .jmp⟩
      fun m' hx => by cases hx; exact .done ⟨rfl, hr.rip _, Frame.rip _ _⟩⟩⟩

/-! ## `bnull bnnull`: `cmp Vs, r15` then the branch -/

theorem nullT_shape (cc : Nat) (r : Nat) : nullT cc r = cmpRRt 0 0x39 r 19 ++ eJccTo cc 0 := by
  unfold nullT cmpRRt
  cases phys r <;> rfl

theorem null_br {o : Op} {c : Cc} {r : Nat} (hr : okReg r) (f : Bool → Bool)
    (he : emit o = nullT c.nibble r)
    (hs : ∀ s, step s o = branch s.clobber (some (f (s.reg r == s.reg 19))))
    (hc : ∀ m : X, c.holds m = f m.zf) : BrImpl o (cmpRRt 0 0x39 r 19) c := by
  refine ⟨by rw [he, nullT_shape], fun off h1 h2 code rest base a hb hd m s hm hrep hst => ?_⟩
  have hcmp := cmpRR_ok (t := 0) (F := Alu.flags .cmp) (opc := Alu.cmp.opc) (fun _ _ hx hy => seg_cmp hx hy)
    (by decide) (by decide) (by decide) hr (by decide : okReg 19)
    (fun _ _ h => by simp [phys] at h) (fun p hp _ => by simp [phys] at hp; omega) code (eJccTo c.nibble off ++ rest) base a hb
    (by rw [hd, List.append_assoc]; rfl) m hm
  have key : ∀ m1 : X, m1.rip = a + (cmpRRt 0 0x39 r 19).length →
      (StackOk m → m1.reg = m.reg ∧ StackW m m1 ∧
        (m1.zf, m1.sf, m1.cf, m1.of) = Alu.flags .cmp (vget m r) (vget m 19)) →
      Reaches code base (fun m' => m' = { m1 with rip := jccTo c m1 (a + (cmpRRt 0 0x39 r 19).length) off }) m1 ∧
        Rep s.clobber m1 ∧ Frame m m1 ∧
        c.holds m1 = f (s.reg r == s.reg 19) := by
    intro m1 hm1 h
    obtain ⟨hreg, hw, hf⟩ := h hst
    have hd2 : code.drop (a + (cmpRRt 0 0x39 r 19).length - base) = eJccTo c.nibble off ++ rest := by
      rw [show a + (cmpRRt 0 0x39 r 19).length - base = (a - base) + (cmpRRt 0 0x39 r 19).length by omega,
        ← List.drop_drop, hd, List.append_assoc, List.drop_left]
    have h5 : m1.reg 5 = m.reg 5 := by rw [hreg]
    refine ⟨reach_jcc c h1 h2 (by omega) hd2 hm1, ⟨vrep_congr hrep.1 fun v hv => by
      rw [vget_sw hst h5 hw hv, hreg], fun _ h => by simp [S.clobber] at h,
      fun _ h => by simp [S.clobber] at h⟩, Frame.stackw (by rw [hreg]) h5 (by rw [hreg]) hw, ?_⟩
    rw [hc, ← hrep.1 r hr rfl, ← hrep.1 19 (by decide) rfl]
    have hz : m1.zf = (Alu.flags .cmp (vget m r) (vget m 19)).1 := by rw [← hf]
    rw [hz, (cmp_flags _ _).1]
  refine ⟨fun s' h => hcmp.trans fun m1 ⟨hm1, h1'⟩ => ?_, fun s' h => hcmp.trans fun m1 ⟨hm1, h1'⟩ => ?_⟩ <;>
    obtain ⟨hj, hrep1, hfr, hk⟩ := key m1 hm1 h1' <;>
    refine hj.mono fun m' hm' => ?_ <;> subst hm' <;> rw [hs] at h <;>
    cases hb' : f (s.reg r == s.reg 19) <;> simp [branch, hb'] at h <;> subst h <;>
    simp only [jccTo, hk, hb', Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨trivial, hrep1.rip _, hfr.trans (Frame.rip _ _)⟩

theorem bnull_impl {r : Nat} (hr : okReg r) : BrImpl (.bnull r) (cmpRRt 0 0x39 r 19) .e :=
  null_br hr id rfl (fun _ => rfl) fun _ => rfl

theorem bnnull_impl {r : Nat} (hr : okReg r) : BrImpl (.bnnull r) (cmpRRt 0 0x39 r 19) .ne :=
  null_br hr (fun b => !b) rfl (fun _ => rfl) fun _ => rfl

end Mvmproof
