import Mvmproof.Proofs.MulDiv
import Mvmproof.Proofs.Branch

/-!
# Heap reads: `car cdr obj-ref aref load`, and the type tests

**Memory.**  The MVM state's `mem` is the machine's memory outside the frame's scratch: the
spill slots and the two words below RSP, which belong to the templates (`Out`).  `MemRep s m`
says the two agree there; every template keeps it (`Frame`).  A read is proved for an address
whose bytes are `Out` (`Readable`): a pointer into the scratch of its own frame is not a heap
pointer, and what a template would read there is not what the spec's memory holds.
-/

namespace Mvmproof

/-! ## Decoding the general memory operand -/

theorem le32_length (v : Int) : (le32 v).length = 4 := rfl

theorem sx8_zero : sx8 0 = wOfInt 0 := by decide

/- Three rule sets.  `sx8_imm` is kept away from the disp32 forms (matching its `% 256` against
`le32`'s `% 2 ^ 32` makes the unifier evaluate the power), and `decode32` away from the 64-bit
forms (simp unfolds it in the decoder's untaken branches). -/
macro "dec_mem" : tactic => `(tactic| (
  simp only [List.length_cons, List.length_append, List.length_nil, le32_length, Nat.reduceAdd,
    List.cons_append, List.nil_append, List.append_assoc]
  try simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  simp (disch := omega) only [List.cons_append, List.nil_append, List.append_assoc, decode, decodeW,
     rexW_toNat, modrm_toNat, UInt8.reduceToNat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff,
    Nat.reduceEqDiff, ↓reduceIte, if_pos, if_neg, false_and, and_false, aluOfRax, aluOfExt, aluOfOpc,
    Option.isSome_none, Option.isSome_some, Bool.false_eq_true, Option.map_some, Option.bind_some,
    Option.some.injEq, Prod.mk.injEq, Instr.load.injEq, Instr.loadZ.injEq, and_true, true_and,
    memOperand, UInt8.toNat_ofNat', Nat.mod_eq_of_lt, rd32_le32, sx8_imm,
    List.append_nil, modrm_reg_field, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, or_true, true_or,
    or_false, false_or]
  <;> (repeat' apply And.intro) <;> first | omega | decide))

macro "dec_mem32" : tactic => `(tactic| (
  simp only [List.length_cons, List.length_append, List.length_nil, le32_length, Nat.reduceAdd,
    List.cons_append, List.nil_append, List.append_assoc]
  try simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  simp (disch := omega) only [List.cons_append, List.nil_append, List.append_assoc, decode, decodeW,
     rexW_toNat, modrm_toNat, UInt8.reduceToNat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff,
    Nat.reduceEqDiff, ↓reduceIte, if_pos, if_neg, false_and, and_false, aluOfRax, aluOfExt, aluOfOpc,
    Option.isSome_none, Option.isSome_some, Bool.false_eq_true, Option.map_some, Option.bind_some,
    Option.some.injEq, Prod.mk.injEq, Instr.load.injEq, Instr.loadZ.injEq, and_true, true_and,
    memOperand, UInt8.toNat_ofNat', Nat.mod_eq_of_lt, rd32_le32, sx32_imm,
    List.append_nil, modrm_reg_field, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, or_true, true_or,
    or_false, false_or]
  <;> (repeat' apply And.intro) <;> first | omega | decide))

macro "dec_memz" : tactic => `(tactic| (
  simp only [List.length_cons, List.length_append, List.length_nil, le32_length, Nat.reduceAdd,
    List.cons_append, List.nil_append, List.append_assoc]
  try simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  simp (disch := omega) only [List.cons_append, List.nil_append, List.append_assoc, decode, decodeW,
    decode32, rexW_toNat, modrm_toNat, UInt8.reduceToNat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff,
    Nat.reduceEqDiff, ↓reduceIte, if_pos, if_neg, false_and, and_false, aluOfRax, aluOfExt, aluOfOpc,
    Option.isSome_none, Option.isSome_some, Bool.false_eq_true, Option.map_some, Option.bind_some,
    Option.some.injEq, Prod.mk.injEq, Instr.load.injEq, Instr.loadZ.injEq, and_true, true_and,
    memOperand, UInt8.toNat_ofNat', Nat.mod_eq_of_lt, rd32_le32, sx8_imm,
    List.append_nil, modrm_reg_field, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, or_true, true_or,
    or_false, false_or]
  <;> (repeat' apply And.intro) <;> first | omega | decide))

theorem decode_loadM (here : Nat) (rest : List UInt8) {d base : Nat} (hd : d < 16) (hb : base < 16)
    {off : Int} (h1 : -2^31 ≤ off) (h2 : off < 2^31) :
    decode here (eLoadM d base off ++ rest) =
      some (.load d base (wOfInt off), 2 + (memEnc d base off).length) := by
  unfold eLoadM memEnc
  by_cases h0 : off = 0
  · subst h0
    by_cases h5 : base % 8 = 5
    · simp only [h5, ↓reduceIte]; dec_mem
    · by_cases h4 : base % 8 = 4
      · simp only [h4, ↓reduceIte, (by decide : ¬ (4 : Nat) = 5)]; dec_mem
      · simp only [h5, h4, ↓reduceIte]; dec_mem
  · by_cases h8 : -128 ≤ off ∧ off ≤ 127
    · by_cases h4 : base % 8 = 4
      · simp only [h0, h8, h4, ↓reduceIte, and_self]; dec_mem
      · simp only [h0, h8, h4, ↓reduceIte, and_self]; dec_mem
    · by_cases h4 : base % 8 = 4
      · simp only [h0, h8, h4, ↓reduceIte]; dec_mem32
      · simp only [h0, h8, h4, ↓reduceIte]; dec_mem32

theorem eLoadM_length (d base : Nat) (off : Int) :
    (eLoadM d base off).length = 2 + (memEnc d base off).length := by
  simp only [eLoadM, List.length_append, List.length_cons, List.length_nil, Nat.add_comm]


theorem seg_loadM {d base : Nat} (hd : R16 d) (hb : R16 base) {off : Int} (h1 : -2^31 ≤ off)
    (h2 : off < 2^31) :
    Seg (eLoadM d base off) (fun m m' =>
      m' = { m with rip := m'.rip, reg := upd m.reg d (read64 m.mem (m.reg base + wOfInt off)) }) :=
  Seg.one (fun h r => by rw [eLoadM_length]; exact decode_loadM h r hd hb h1 h2) (fun _ => ⟨_, .load⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rfl)

/-! ## The memory relation -/

/-- `x` is outside the frame's scratch: no spill slot, not in the two words below RSP. -/
def Out (m : X) (x : UInt64) : Prop :=
  (∀ v, spilled v = true → 8 ≤ (x - vslot m v).toNat) ∧ 16 ≤ (x - (m.reg 4 - 16)).toNat

/-- The MVM memory is the machine's, outside the scratch. -/
def MemRep (s : S) (m : X) : Prop := ∀ x : UInt64, Out m x → m.mem x.toNat = s.mem x.toNat

/-- The `w` bytes at `a` are outside the scratch. -/
def Readable (m : X) (a : UInt64) (w : Nat) : Prop := ∀ i : Nat, i < w → Out m (a + i.toUInt64)

theorem Frame.out {m m' : X} (h : Frame m m') {x : UInt64} (ho : Out m x) :
    m'.mem x.toNat = m.mem x.toNat := h.2.2.2 x ho.1 ho.2

theorem StackW.out {m m' : X} (hw : StackW m m') {x : UInt64} (ho : Out m x) :
    m'.mem x.toNat = m.mem x.toNat := by
  have hk := ho.2
  rcases hw with hm | ⟨w, hm⟩ | ⟨w1, w2, hm⟩
  · rw [hm]
  · rw [hm]; exact write64_other _ _ _ x (push_room _ _ hk)
  · rw [hm, write64_other _ _ _ x (by omega)]; exact write64_other _ _ _ x (push_room _ _ hk)

/-- Every template keeps the memory relation: it writes only the scratch. -/
theorem MemRep.frame {s s' : S} {m m' : X} (h : MemRep s m) (hf : Frame m m') (hs : s'.mem = s.mem) :
    MemRep s' m' := by
  intro x ho
  have ho' : Out m x := by
    refine ⟨fun v hv => ?_, ?_⟩
    · have := ho.1 v hv; unfold vslot at this ⊢; rwa [hf.2.1] at this
    · have := ho.2; rwa [hf.1] at this
  rw [hf.out ho', hs]; exact h x ho'

theorem read64_agree {m m' : Nat → UInt8} {a : UInt64}
    (h : ∀ i : Nat, i < 8 → m (a + i.toUInt64).toNat = m' (a + i.toUInt64).toNat) :
    read64 m a = read64 m' a := by
  have h0 : m (a + 0).toNat = m' (a + 0).toNat := h 0 (by decide)
  have h1 : m (a + 1).toNat = m' (a + 1).toNat := h 1 (by decide)
  have h2 : m (a + 2).toNat = m' (a + 2).toNat := h 2 (by decide)
  have h3 : m (a + 3).toNat = m' (a + 3).toNat := h 3 (by decide)
  have h4 : m (a + 4).toNat = m' (a + 4).toNat := h 4 (by decide)
  have h5 : m (a + 5).toNat = m' (a + 5).toNat := h 5 (by decide)
  have h6 : m (a + 6).toNat = m' (a + 6).toNat := h 6 (by decide)
  have h7 : m (a + 7).toNat = m' (a + 7).toNat := h 7 (by decide)
  simp only [read64, h0, h1, h2, h3, h4, h5, h6, h7]

/-- A readable word is the same in any memory that agrees outside the scratch. -/
theorem Readable.read {m : X} {mem' : Nat → UInt8} {a : UInt64} (hr : Readable m a 8)
    (h : ∀ x, Out m x → mem' x.toNat = m.mem x.toNat) : read64 mem' a = read64 m.mem a :=
  read64_agree fun i hi => h _ (hr i hi)

theorem MemRep.read {s : S} {m : X} {a : UInt64} (h : MemRep s m) (hr : Readable m a 8) :
    read64 m.mem a = read64 s.mem a := read64_agree fun i hi => h _ (hr i hi)

/-! ## Against the spec, with memory -/

/-- The addresses an instruction reads, with their widths in bytes. -/
def reads (s : S) : Op → List (UInt64 × Nat)
  | .car _ r => [(s.reg r - 1, 8)]
  | .cdr _ r => [(s.reg r + 7, 8)]
  | .objRef _ o idx => [(s.reg o + UInt64.ofNat (8 * idx + 7), 8)]
  | .aref _ o i => [(s.reg o + (s.reg i <<< 2) + 7, 8)]
  | .u8ref _ o i => [(u8a s o i, 1)]
  | .load _ a w => [(s.reg a, 2 ^ w)]
  | .objSubtag _ r | .arrayLen _ r => if isObj (s.reg r) then [(s.reg r - 9, 8)] else []
  | _ => []

/-- The template for `o` implements `step` from any representing state whose memory represents
the MVM memory, when what it reads is outside the scratch; it keeps the memory relation. -/
def ImplM (k : Nat → Bool) (o : Op) : Prop :=
  Seg (emit o) (fun m m' => ∀ s s', step s o = .next s' → Rep s m → MemRep s m → StackOk m →
    (∀ p ∈ reads s o, Readable m p.1 p.2) →
    VRep k s' m' ∧ FlagsOk s' m' ∧ Frame m m' ∧ MemRep s' m')

/-! ## `car`, `cdr`, `obj-ref` -/

/-- What a read body does: `dd` gets the word at `[Vs + off]`; flags stay. -/
def ReadOut (dd r : Nat) (off : UInt64) (m m2 : X) : Prop :=
  StackOk m → Readable m (vget m r + off) 8 →
    m2.reg = upd m.reg dd (read64 m.mem (vget m r + off)) ∧ StackW m m2 ∧
    (m2.zf, m2.sf, m2.cf, m2.of) = (m.zf, m.sf, m.cf, m.of)

theorem seg_readBody {dd r : Nat} (hdd : dd < 16) (hdn : dd ≠ 4 ∧ dd ≠ 5 ∧ dd ≠ 13) (hr : okReg r)
    {off : Int} (h1 : -2^31 ≤ off) (h2 : off < 2^31) :
    Seg (match phys r with
      | some ps => eLoadM dd ps off
      | none => ePush (tmpFor dd) ++ loadV r (tmpFor dd) ++ eLoadM dd (tmpFor dd) off ++ ePop (tmpFor dd))
      (ReadOut dd r (wOfInt off)) := by
  split
  · rename_i ps hps
    refine (seg_loadM hdd (phys_lt hps) h1 h2).mono fun m m2 h _ _ => ?_
    rw [vget_phys hps]
    exact ⟨by rw [h], .inl (by rw [h]), by rw [h]⟩
  · rename_i hps
    have hss := phys_none hr hps
    have ht : tmpFor dd < 16 := by unfold tmpFor; split <;> decide
    have ht4 : tmpFor dd ≠ 4 := by unfold tmpFor; split <;> decide
    have htd : tmpFor dd ≠ dd := by unfold tmpFor; split <;> omega
    generalize tmpFor dd = tmp at *
    simp only [loadV, hps]
    refine ((((seg_push ht).seq (seg_load ht _)).seq (seg_loadM hdd ht h1 h2)).seq (seg_pop ht ht4)).mono ?_
    rintro m m2 ⟨mC, ⟨mB, ⟨mA, hA, hB⟩, hC⟩, hD⟩ hst hrd
    have rA : mA.reg = upd m.reg 4 (m.reg 4 - 8) := by rw [hA]
    have memA : mA.mem = write64 m.mem (m.reg 4 - 8) (m.reg tmp) := by rw [hA]
    have fA : (mA.zf, mA.sf, mA.cf, mA.of) = (m.zf, m.sf, m.cf, m.of) := by rw [hA]
    have rB : mB.reg = upd mA.reg tmp (read64 mA.mem (mA.reg 5 + sx8 (spillDisp r))) := by rw [hB]
    have memB : mB.mem = mA.mem := by rw [hB]
    have fB : (mB.zf, mB.sf, mB.cf, mB.of) = (mA.zf, mA.sf, mA.cf, mA.of) := by rw [hB]
    have rC : mC.reg = upd mB.reg dd (read64 mB.mem (mB.reg tmp + wOfInt off)) := by rw [hC]
    have memC : mC.mem = mB.mem := by rw [hC]
    have fC : (mC.zf, mC.sf, mC.cf, mC.of) = (mB.zf, mB.sf, mB.cf, mB.of) := by rw [hC]
    have rD : m2.reg = upd (upd mC.reg 4 (mC.reg 4 + 8)) tmp (read64 mC.mem (mC.reg 4)) := by rw [hD]
    have memD : m2.mem = mC.mem := by rw [hD]
    have fD : (m2.zf, m2.sf, m2.cf, m2.of) = (mC.zf, mC.sf, mC.cf, mC.of) := by rw [hD]
    have a5 : mA.reg 5 = m.reg 5 := by rw [rA, upd_ne (by decide)]
    have vb : read64 mA.mem (mA.reg 5 + sx8 (spillDisp r)) = vget m r := by
      rw [memA, a5, vget_spill hps]; exact read64_write64_dj _ _ (hst r hss).1
    have btmp : mB.reg tmp = vget m r := by rw [rB, upd_eq, vb]
    have c4 : mC.reg 4 = m.reg 4 - 8 := by
      rw [rC, upd_ne (Ne.symm hdn.1), rB, upd_ne (Ne.symm ht4), rA, upd_eq]
    have cmem : mC.mem = write64 m.mem (m.reg 4 - 8) (m.reg tmp) := by rw [memC, memB, memA]
    have rdv : read64 mB.mem (mB.reg tmp + wOfInt off) = read64 m.mem (vget m r + wOfInt off) := by
      rw [btmp, memB, memA]
      exact hrd.read fun x ho => write64_other _ _ _ x (push_room _ _ ho.2)
    refine ⟨?_, .inr (.inl ⟨m.reg tmp, by rw [memD, cmem]⟩), by rw [fD, fC, fB, fA]⟩
    funext q
    rw [rD]
    by_cases hq : q = tmp
    · subst hq; rw [upd_eq, upd_ne htd, c4, cmem, read64_write64]
    · rw [upd_ne hq]
      by_cases h4 : q = 4
      · subst h4; rw [upd_eq, c4, UInt64.sub_add_cancel, upd_ne (Ne.symm hdn.1)]
      · rw [upd_ne h4, rC]
        by_cases hqd : q = dd
        · subst hqd; rw [upd_eq, upd_eq, rdv]
        · rw [upd_ne hqd, upd_ne hqd, rB, upd_ne hq, rA, upd_ne h4]

/-- A template `readAt d r off` for an op whose spec is `d := [Vr + off]`, flags kept. -/
theorem readAt_impl {o : Op} {d r : Nat} {off : Int} (hd : okReg d) (hr : okReg r)
    (h1 : -2^31 ≤ off) (h2 : off < 2^31) (he : emit o = readAt d r off)
    (hs : ∀ s, step s o = .next (s.set d (read64 s.mem (s.reg r + wOfInt off))))
    (hrd : ∀ s, reads s o = [(s.reg r + wOfInt off, 8)]) : ImplM (clob d) o := by
  unfold ImplM; rw [he]; unfold readAt
  refine ((seg_readBody (dest_lt d) (dest_ne d) hr h1 h2).seq (seg_finish hd)).mono ?_
  rintro m m3 ⟨m2, hb, h3⟩ s s' hst hrep hmem hso hread
  rw [hs, Res.next.injEq] at hst; subst hst
  have va : vget m r = s.reg r := hrep.1 r hr rfl
  have hR : Readable m (vget m r + wOfInt off) 8 := by
    rw [va]; exact hread (s.reg r + wOfInt off, 8) (by rw [hrd]; exact List.mem_singleton.mpr rfl)
  obtain ⟨r2, w2, f2⟩ := hb hso hR
  obtain ⟨hv, hfl, hf⟩ := h3 m s (read64 s.mem (s.reg r + wOfInt off)) hrep hso
    (by rw [r2, hmem.read hR, va]) w2
  have e := hfl.trans f2
  simp only [Prod.mk.injEq] at e
  exact ⟨hv, hrep.2.same rfl rfl e.1 e.2.1 e.2.2.2, hf, hmem.frame hf rfl⟩

theorem wOfInt_natCast (n : Nat) : wOfInt (n : Int) = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp
  simp only [wOfInt, UInt64.toNat_ofNat']
  omega

theorem car_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : ImplM (clob d) (.car d r) := by
  have e : ∀ a : UInt64, a + wOfInt (-1) = a - 1 := fun a => by
    rw [show wOfInt (-1) = -1 from by decide, ← UInt64.sub_eq_add_neg]
  exact readAt_impl (off := -1) hd hr (by decide) (by decide) rfl
    (fun s => by rw [e]; rfl) (fun s => by rw [e]; rfl)

theorem cdr_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : ImplM (clob d) (.cdr d r) :=
  readAt_impl (off := 7) hd hr (by decide) (by decide) rfl (fun _ => rfl) (fun _ => rfl)

theorem objRef_impl {d o idx : Nat} (hd : okReg d) (ho : okReg o) (hi : idx < 256) :
    ImplM (clob d) (.objRef d o idx) := by
  have e : wOfInt (8 * (idx : Int) + 7) = UInt64.ofNat (8 * idx + 7) := by
    rw [← wOfInt_natCast]; congr 1
  exact readAt_impl (off := 8 * (idx : Int) + 7) hd ho (by omega) (by omega) rfl
    (fun s => by rw [e]; rfl) (fun s => by rw [e]; rfl)


/-! ## The earlier theorems, with memory -/

/-- The ops that write memory; no other changes it. -/
def Op.isStore : Op → Bool
  | .setcar .. | .setcdr .. | .objSet .. | .aset .. | .store .. | .cons .. | .allocObj .. | .sapNew .. | .allocVec .. | .u8set .. => true
  | _ => false

theorem step_mem {s s' : S} {o : Op} (hn : o.isStore = false) (h : step s o = .next s') :
    s'.mem = s.mem := by
  cases o <;> (first | (cases hn; done) | skip) <;>
    simp only [step, branch, check] at h <;> (try split at h) <;> cases h <;> rfl

theorem Impl.toM {k : Nat → Bool} {o : Op} (hn : o.isStore = false) (h : Impl k o) : ImplM k o :=
  h.mono fun _ _ H s s' hst hrep hmem hso _ =>
    have ⟨a, b, c⟩ := H s s' hst hrep hso
    ⟨a, b, c, hmem.frame c (step_mem hn hst)⟩

/-! ## `obj-tag` -/

theorem objTag_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : Impl (clob d) (.objTag d r) :=
  unary_impl (f := fun w => (w &&& 0xF) <<< 1) hd hr
    (((seg_aluImm (op := .and) (by decide) (dest_lt d) (imm := 15) (by decide) (by decide)).seq
      (seg_shImm .shl (dest_lt d) (n := 1) (by decide))).mono
      fun m m2 ⟨m1, h1, h2⟩ => ⟨by rw [h2.1, h1.1, upd_eq, upd_upd]; rfl, h2.2.trans h1.2⟩)
    (by simp only [emit, List.append_assoc]; rfl) fun _ => rfl

/-! ## `load` -/

theorem readZ_8 (m : Nat → UInt8) (a : UInt64) : readZ m a 8 = read64 m a := by
  simp only [readZ, read64, List.range, List.range.loop, List.foldr]
  have e : ∀ k : Nat, m (a + k.toUInt64).toNat = m (a + UInt64.ofNat k).toNat := fun _ => rfl
  rw [e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7]
  show UInt64.ofNat ((m (a + 0).toNat).toNat + 256 * ((m (a + 1).toNat).toNat + 256 * ((m (a + 2).toNat).toNat +
    256 * ((m (a + 3).toNat).toNat + 256 * ((m (a + 4).toNat).toNat + 256 * ((m (a + 5).toNat).toNat +
    256 * ((m (a + 6).toNat).toNat + 256 * ((m (a + 7).toNat).toNat + 256 * 0)))))))) = _
  congr 1
  omega

theorem foldr_agree {f g : Nat → Nat} : ∀ l : List Nat, (∀ i ∈ l, f i = g i) →
    l.foldr (fun i acc => f i + 256 * acc) 0 = l.foldr (fun i acc => g i + 256 * acc) 0
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.foldr]
    rw [h x (List.mem_cons_self), foldr_agree l fun i hi => h i (List.mem_cons_of_mem _ hi)]

theorem readZ_agree {m m' : Nat → UInt8} {a : UInt64} {w : Nat}
    (h : ∀ i : Nat, i < w → m (a + i.toUInt64).toNat = m' (a + i.toUInt64).toNat) :
    readZ m a w = readZ m' a w := by
  unfold readZ
  congr 1
  exact foldr_agree _ fun i hi => by rw [h i (List.mem_range.mp hi)]

theorem decode_movzx (here : Nat) (rest : List UInt8) {d base : Nat} (hd : d < 16) (hb : base < 16)
    {opc : UInt8} (ho : opc = 0xB6 ∨ opc = 0xB7) :
    decode here (eMovzx opc d base ++ rest) =
      some (.loadZ (if opc = 0xB6 then 1 else 2) d base 0, 3 + (memEnc d base 0).length) := by
  unfold eMovzx memEnc
  rcases ho with rfl | rfl <;> simp only [↓reduceIte, (by decide : ¬ ((0xB7 : UInt8) = 0xB6))]
  all_goals
    by_cases h5 : base % 8 = 5
    · simp only [h5, ↓reduceIte]; dec_mem
    · by_cases h4 : base % 8 = 4
      · simp only [h4, ↓reduceIte, (by decide : ¬ (4 : Nat) = 5)]; dec_mem
      · simp only [h5, h4, ↓reduceIte]; dec_mem
theorem eMovzx_length (opc : UInt8) (d base : Nat) :
    (eMovzx opc d base).length = 3 + (memEnc d base 0).length := by
  simp only [eMovzx, List.length_append, List.length_cons, List.length_nil, Nat.add_comm]

theorem seg_movzx {d base : Nat} (hd : R16 d) (hb : R16 base) {opc : UInt8} (ho : opc = 0xB6 ∨ opc = 0xB7) :
    Seg (eMovzx opc d base) (fun m m' => m' =
      { m with rip := m'.rip, reg := upd m.reg d (readZ m.mem (m.reg base + 0) (if opc = 0xB6 then 1 else 2)) }) :=
  Seg.one (fun h r => by rw [eMovzx_length]; exact decode_movzx h r hd hb ho) (fun _ => ⟨_, .loadZ⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rfl)

/-- The 32-bit load: the decoder down to `decode32` first, then `decode32` itself (given to simp
together, it is unfolded in the decoder's untaken branches). -/
macro "dec_z" : tactic => `(tactic| (
  simp only [List.length_cons, List.length_append, List.length_nil, Nat.reduceAdd,
    List.cons_append, List.nil_append, List.append_assoc]
  try simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  simp (disch := omega) only [decode, UInt8.reduceToNat, UInt8.toNat_ofNat', Nat.mod_eq_of_lt,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte, if_pos, if_neg,
    false_and, and_false, and_true, true_and, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub]
  simp (disch := omega) only [decode32, modrm_toNat, UInt8.reduceToNat, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte, if_pos, if_neg, false_and, and_false,
    Option.map_some, Option.some.injEq, Prod.mk.injEq, Instr.loadZ.injEq, and_true, true_and,
    memOperand, Nat.mod_eq_of_lt, modrm_reg_field, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub]
  <;> (repeat' apply And.intro) <;> first | omega | decide))

set_option maxHeartbeats 1600000 in
theorem decode_load32 (here : Nat) (rest : List UInt8) {d base : Nat} (hd : d < 16) (hb : base < 16) :
    decode here (eLoad32 d base ++ rest) = some (.loadZ 4 d base 0, (eLoad32 d base).length) := by
  unfold eLoad32 memEnc
  by_cases hd8 : d < 8 <;> by_cases hb8 : base < 8 <;>
    simp only [hd8, hb8, and_self, and_false, false_and, ↓reduceIte] <;>
    (by_cases h5 : base % 8 = 5
     · simp only [h5, ↓reduceIte]; dec_z
     · by_cases h4 : base % 8 = 4
       · simp only [h4, ↓reduceIte, (by decide : ¬ (4 : Nat) = 5)]; dec_z
       · simp only [h5, h4, ↓reduceIte]; dec_z)

theorem seg_load32 {d base : Nat} (hd : R16 d) (hb : R16 base) :
    Seg (eLoad32 d base) (fun m m' => m' =
      { m with rip := m'.rip, reg := upd m.reg d (readZ m.mem (m.reg base + 0) 4) }) :=
  Seg.one (fun h r => decode_load32 h r hd hb) (fun _ => ⟨_, .loadZ⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rfl)

/-- The read of `:load`, by width code. -/
theorem seg_loadW {dd pa w : Nat} (hdd : dd < 16) (hpa : pa < 16) (hw : w < 4) :
    Seg (match (generalizing := false) w with
      | 0 => eMovzx 0xB6 dd pa
      | 1 => eMovzx 0xB7 dd pa
      | 2 => eLoad32 dd pa
      | _ => eLoadM dd pa 0) (fun m m' => Upd dd (readZ m.mem (m.reg pa) (2 ^ w)) m m') := by
  match w, hw with
  | 0, _ =>
    refine (seg_movzx hdd hpa (.inl rfl)).mono fun m m' h => ?_
    exact ⟨by rw [h, UInt64.add_zero]; try rfl, by rw [h], by rw [h], by rw [h], by rw [h], by rw [h]⟩
  | 1, _ =>
    refine (seg_movzx hdd hpa (.inr rfl)).mono fun m m' h => ?_
    exact ⟨by rw [h, UInt64.add_zero]; try rfl, by rw [h], by rw [h], by rw [h], by rw [h], by rw [h]⟩
  | 2, _ =>
    refine (seg_load32 hdd hpa).mono fun m m' h => ?_
    exact ⟨by rw [h, UInt64.add_zero]; try rfl, by rw [h], by rw [h], by rw [h], by rw [h], by rw [h]⟩
  | 3, _ =>
    refine (seg_loadM hdd hpa (off := 0) (by decide) (by decide)).mono fun m m' h => ?_
    have e : m.reg pa + wOfInt 0 = m.reg pa := by
      rw [show wOfInt 0 = 0 from by decide, UInt64.add_zero]
    exact ⟨by rw [h, e, ← readZ_8], by rw [h], by rw [h], by rw [h], by rw [h], by rw [h]⟩

/-! ## The spill store over a clobber set -/

theorem vrep_reg' {k : Nat → Bool} {s : S} {m m' : X} {d p : Nat} {w : UInt64} (h : VRep k s m)
    (hp : phys d = some p) (hr : m'.reg = upd m.reg p w) (hm : m'.mem = m.mem) :
    VRep (fun v => k v && v != d) (s.set d w) m' := by
  intro v hv hk
  rw [vget_of_reg (phys_ne hp).2.1 hr hm v]
  simp only [S.set, upd]
  by_cases hvd : v = d
  · subst hvd; simp [hp]
  · have : phys v ≠ some p := fun h' => hvd (phys_inj h' hp)
    simp only [this, hvd, ↓reduceIte]
    exact h v hv (by simpa [hvd] using hk)

theorem vrep_slot' {k : Nat → Bool} {s : S} {m m' : X} {d : Nat} {w : UInt64} (h : VRep k s m)
    (hd : spilled d = true) (hr : m'.reg = m.reg) (hm : m'.mem = write64 m.mem (vslot m d) w) :
    VRep (fun v => k v && v != d) (s.set d w) m' := by
  intro v hv hk
  rw [vget_of_slot hd hr hm hv]
  simp only [S.set, upd]
  by_cases hvd : v = d
  · simp [hvd]
  · simp only [hvd, ↓reduceIte]; exact h v hv (by simpa [hvd] using hk)

/-- `seg_finish` from a state that represents `s` up to a clobber set `k`: Vd is right
afterwards whether or not it was in `k`. -/
theorem seg_finishK {d : Nat} (hd : okReg d) :
    Seg (storeScratch d) (fun m2 m3 => ∀ (k : Nat → Bool) (m : X) (s : S) (w : UInt64),
      VRep k s m → StackOk m → m2.reg = upd m.reg (dest d) w → StackW m m2 →
      VRep (fun v => (k v || clob d v) && v != d) (s.set d w) m3 ∧
      (m3.zf, m3.sf, m3.cf, m3.of) = (m2.zf, m2.sf, m2.cf, m2.of) ∧ Frame m m3) := by
  cases hpd : phys d with
  | some pd =>
    have hdd : dest d = pd := by simp [dest, hpd]
    have hss : storeScratch d = [] := by simp [storeScratch, phys_some_not_spilled hpd]
    rw [hss]
    refine Seg.nil.mono fun m2 m3 h3 k m s w hr hst r2 w2 => ?_
    subst h3
    rw [hdd] at r2
    have h5 : m3.reg 5 = m.reg 5 := by rw [r2, upd_ne (by have := (phys_ne hpd).2.1; omega)]
    refine ⟨?_, rfl, Frame.stackw ?_ h5 ?_ w2⟩
    · refine vrep_mono (vrep_congr (vrep_reg' (m' := { m with reg := m3.reg }) hr hpd r2 rfl)
        fun v hv => vget_sw hst h5 w2 hv) fun v hk => ?_
      simpa [clob, phys_some_not_spilled hpd] using hk
    · rw [r2, upd_ne (by have := (phys_ne hpd).1; omega)]
    · rw [r2, upd_ne (by have := (phys_ne hpd).2.2; omega)]
  | none =>
    have hsd := phys_none hd hpd
    have hdd : dest d = 0 := by simp [dest, hpd]
    have hss : storeScratch d = eStore (spillDisp d) 0 := by simp [storeScratch, storeV, hsd, hpd]
    rw [hss]
    refine (seg_store (by decide : R16 0) _).mono fun m2 m3 h3 k m s w hr hst r2 w2 => ?_
    rw [hdd] at r2
    have h5 : m2.reg 5 = m.reg 5 := by rw [r2, upd_ne (by decide)]
    have r3 : m3.reg = m2.reg := by rw [h3]
    have mem3 : m3.mem = write64 m2.mem (vslot m2 d) w := by
      have e0 : m2.reg 0 = w := by rw [r2, upd_eq]
      rw [h3]; show write64 _ _ (m2.reg 0) = _; rw [e0]; rfl
    have hv2 := vrep_congr (vrep_clob (m' := { m with reg := m2.reg }) hr
      (show phys 16 = some 0 from rfl) r2 rfl) fun v hv => vget_sw hst h5 w2 hv
    refine ⟨vrep_mono (vrep_slot' hv2 hsd r3 mem3) (fun v hk => by simpa [clob, hsd] using hk),
      by rw [h3], (Frame.stackw ?_ h5 ?_ w2).trans (Frame.slot hsd r3 mem3)⟩
    · rw [r2, upd_ne (by decide)]
    · rw [r2, upd_ne (by decide)]

/-- `:load`'s clobber set: VR, when the destination or the address is spilled (a spilled address
goes through RAX, which is not saved). -/
def kload (d a : Nat) : Nat → Bool := fun v => (spilled d || spilled a) && v == 16 && v != d

theorem load_impl {d a w : Nat} (hd : okReg d) (ha : okReg a) (hw : w < 4) :
    ImplM (kload d a) (.load d a w) := by
  unfold ImplM
  show Seg (loadT d a w) _
  unfold loadT
  cases hpa : phys a with
  | some pa =>
    simp only [Option.getD_some, List.nil_append]
    refine ((seg_loadW (dest_lt d) (phys_lt hpa) hw).seq (seg_finishK hd)).mono ?_
    rintro m m3 ⟨m2, ⟨r2, mem2, hz, hs, hc, ho⟩, h3⟩ s s' hst hrep hmem hso hread
    simp only [step, Res.next.injEq] at hst; subst hst
    have va : m.reg pa = s.reg a := by rw [← vget_phys hpa]; exact hrep.1 a ha rfl
    have hR : Readable m (s.reg a) (2 ^ w) := hread (s.reg a, 2 ^ w) (List.mem_singleton.mpr rfl)
    have hval : readZ m.mem (m.reg pa) (2 ^ w) = readZ s.mem (s.reg a) (2 ^ w) := by
      rw [va]; exact readZ_agree fun i hi => hmem _ (hR i hi)
    obtain ⟨hv, hfl, hf⟩ := h3 (fun _ => false) m s _ hrep.1 hso (by rw [r2, hval]) (.inl mem2)
    simp only [Prod.mk.injEq] at hfl
    refine ⟨vrep_mono hv fun v hk => ?_, hrep.2.same rfl rfl (hfl.1.trans hz) (hfl.2.1.trans hs)
      (hfl.2.2.2.trans ho), hf, hmem.frame hf rfl⟩
    simp only [kload, phys_some_not_spilled hpa, Bool.or_false] at hk
    simpa [clob] using hk
  | none =>
    have hsa := phys_none ha hpa
    simp only [Option.getD_none, loadV, hpa]
    refine (((seg_load (by decide : R16 0) _).seq (seg_loadW (dest_lt d) (by decide : (0 : Nat) < 16) hw)).seq
      (seg_finishK hd)).mono ?_
    rintro m m3 ⟨m2, ⟨m1, h1, r2, mem2, hz, hs, hc, ho⟩, h3⟩ s s' hst hrep hmem hso hread
    simp only [step, Res.next.injEq] at hst; subst hst
    have r1 : m1.reg = upd m.reg 0 (s.reg a) := by
      rw [h1, ← hrep.1 a ha rfl, vget_spill hpa]; rfl
    have mem1 : m1.mem = m.mem := by rw [h1]
    have hso1 : StackOk m1 := hso.of_regs (by rw [r1, upd_ne (by decide)]) (by rw [r1, upd_ne (by decide)])
    have hv1 := vrep_clob hrep.1 (show phys 16 = some 0 from rfl) r1 mem1
    have hR : Readable m (s.reg a) (2 ^ w) := hread (s.reg a, 2 ^ w) (List.mem_singleton.mpr rfl)
    have hval : readZ m1.mem (m1.reg 0) (2 ^ w) = readZ s.mem (s.reg a) (2 ^ w) := by
      rw [r1, upd_eq, mem1]; exact readZ_agree fun i hi => hmem _ (hR i hi)
    obtain ⟨hv, hfl, hf⟩ := h3 _ m1 s _ hv1 hso1 (by rw [r2, hval]) (.inl mem2)
    simp only [Prod.mk.injEq] at hfl
    have f1 : Frame m m1 := Frame.reg (by decide) r1 mem1
    have e1 : (m1.zf, m1.sf, m1.cf, m1.of) = (m.zf, m.sf, m.cf, m.of) := by rw [h1]
    simp only [Prod.mk.injEq] at e1
    refine ⟨vrep_mono hv fun v hk => ?_, hrep.2.same rfl rfl ((hfl.1.trans hz).trans e1.1)
      ((hfl.2.1.trans hs).trans e1.2.1) ((hfl.2.2.2.trans ho).trans e1.2.2.2), f1.trans hf,
      hmem.frame (f1.trans hf) rfl⟩
    simp only [kload, hsa, Bool.or_true, Bool.true_and, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      bne_eq_false_iff_eq] at hk
    rcases hk with hk | hk
    · simp [clob, hk]
    · simp [hk]

/-! ## `aref` -/

/-- `:aref`'s clobber set: VR (the address is computed in RAX), unless the object is in VR (then
R13 carries it) and the destination has a register. -/
def karef (d o : Nat) : Nat → Bool := fun v => v == 16 && (o != 16 || spilled d) && v != d

theorem shl2 (w : UInt64) : Sh.val .shl w (UInt8.ofNat 2).toUInt64 = w <<< 2 := rfl

theorem StackW.mem_eq {m m1 m2 : X} (h : StackW m m1) (hm : m2.mem = m1.mem) : StackW m m2 := by
  rcases h with h | ⟨w, h⟩ | ⟨w1, w2, h⟩
  · exact .inl (hm.trans h)
  · exact .inr (.inl ⟨w, hm.trans h⟩)
  · exact .inr (.inr ⟨w1, w2, hm.trans h⟩)

/-- The object in RAX: the address through R13. -/
theorem seg_arefVR {dd i : Nat} (hdd : dd < 16) (hdn : dd ≠ 4 ∧ dd ≠ 5 ∧ dd ≠ 13) (hi : okReg i) :
    Seg (ePush 13 ++ loadV i 13 ++ eShImm Sh.shl.ext 13 2 ++ eAlu Alu.add.opc 13 0 ++ eLoadM dd 13 7 ++ ePop 13)
      (fun m m2 => StackOk m → Readable m (m.reg 0 + (vget m i <<< 2) + 7) 8 →
        m2.reg = upd m.reg dd (read64 m.mem (m.reg 0 + (vget m i <<< 2) + 7)) ∧ StackW m m2) := by
  have h13 : R16 13 := by decide
  refine ((((((seg_push h13).seq (seg_loadV h13)).seq (seg_shImm .shl h13 (by decide))).seq
    (seg_alu (op := .add) (by decide) h13 (by decide : R16 0))).seq
    (seg_loadM hdd h13 (off := 7) (by decide) (by decide))).seq (seg_pop h13 (by decide))).mono ?_
  rintro m m2 ⟨mE, ⟨mD, ⟨mC, ⟨mB, ⟨mA, hA, hB⟩, hC⟩, hD⟩, hE⟩, hF⟩ hst hrd
  have rA : mA.reg = upd m.reg 4 (m.reg 4 - 8) := by rw [hA]
  have memA : mA.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13) := by rw [hA]
  obtain ⟨rB, memB, -⟩ := hB
  obtain ⟨rC, memC⟩ := hC
  have rD : mD.reg = upd mC.reg 13 (mC.reg 13 + mC.reg 0) := by rw [hD]; rfl
  have memD : mD.mem = mC.mem := by rw [hD]; rfl
  have rE : mE.reg = upd mD.reg dd (read64 mD.mem (mD.reg 13 + wOfInt 7)) := by rw [hE]
  have memE : mE.mem = mD.mem := by rw [hE]
  have r2 : m2.reg = upd (upd mE.reg 4 (mE.reg 4 + 8)) 13 (read64 mE.mem (mE.reg 4)) := by rw [hF]
  have mem2 : m2.mem = mE.mem := by rw [hF]
  have viA : vget mA i = vget m i := by
    cases hpi : phys i with
    | some q => rw [vget_phys hpi, vget_phys hpi, rA, upd_ne (phys_ne hpi).1]
    | none =>
      rw [vget_spill hpi, vget_spill hpi]; unfold vslot
      rw [memA, rA, upd_ne (by decide)]
      exact read64_write64_dj _ _ (hst i (phys_none hi hpi)).1
  have memD' : mD.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13) := by rw [memD, memC, memB, memA]
  have c13 : mC.reg 13 = vget m i <<< 2 := by rw [rC, upd_eq, rB, upd_eq, viA, shl2]
  have c0 : mC.reg 0 = m.reg 0 := by
    rw [rC, upd_ne (by decide), rB, upd_ne (by decide), rA, upd_ne (by decide)]
  have d13 : mD.reg 13 = m.reg 0 + (vget m i <<< 2) := by
    rw [rD, upd_eq, c13, c0, UInt64.add_comm]
  have e7 : wOfInt 7 = 7 := by decide
  have rdv : read64 mD.mem (mD.reg 13 + wOfInt 7) = read64 m.mem (m.reg 0 + (vget m i <<< 2) + 7) := by
    rw [d13, e7, memD']
    exact hrd.read fun x ho => write64_other _ _ _ x (push_room _ _ ho.2)
  have e4 : mE.reg 4 = m.reg 4 - 8 := by
    rw [rE, upd_ne (Ne.symm hdn.1), rD, upd_ne (by decide), rC, upd_ne (by decide), rB,
      upd_ne (by decide), rA, upd_eq]
  refine ⟨?_, .inr (.inl ⟨m.reg 13, by rw [mem2, memE, memD']⟩)⟩
  funext q
  rw [r2]
  by_cases q13 : q = 13
  · subst q13; rw [upd_eq, upd_ne (Ne.symm hdn.2.2), e4, memE, memD', read64_write64]
  rw [upd_ne q13]
  by_cases q4 : q = 4
  · subst q4; rw [upd_eq, e4, UInt64.sub_add_cancel, upd_ne (Ne.symm hdn.1)]
  rw [upd_ne q4, rE]
  by_cases qd : q = dd
  · subst qd; rw [upd_eq, upd_eq, rdv]
  rw [upd_ne qd, upd_ne qd, rD, upd_ne q13, rC, upd_ne q13, rB, upd_ne q13, rA, upd_ne q4]

/-- The object elsewhere: index into RAX, times 4, plus the object, read `[rax + 7]`. -/
theorem seg_arefMain {dd o i : Nat} (hdd : dd < 16) (ho : okReg o) (hno : phys o ≠ some 0) :
    Seg ((match phys i with
        | some q => eMovRR 0 q
        | none => loadV i 0) ++ eShImm Sh.shl.ext 0 2 ++
      (match phys o with
        | some po => eAlu Alu.add.opc 0 po
        | none => ePush 13 ++ loadV o 13 ++ eAlu Alu.add.opc 0 13 ++ ePop 13) ++ eLoadM dd 0 7)
      (fun m m4 => StackOk m → Readable m (vget m o + (vget m i <<< 2) + 7) 8 →
        m4.reg = upd (upd m.reg 0 (vget m o + (vget m i <<< 2))) dd
          (read64 m.mem (vget m o + (vget m i <<< 2) + 7)) ∧ StackW m m4) := by
  have h0 : R16 0 := by decide
  have s1 : Seg (match phys i with
      | some q => eMovRR 0 q
      | none => loadV i 0) (fun m m1 => Upd 0 (vget m i) m m1) := by
    split
    · rename_i q hq
      refine (seg_movRR h0 (phys_lt hq)).mono fun m m1 h => ?_
      rw [vget_phys hq]
      exact ⟨by rw [h], by rw [h], by rw [h], by rw [h], by rw [h], by rw [h]⟩
    · exact seg_loadV h0
  have s3 := seg_s2 (op := .add) (by decide) (dd := 0) h0 (by decide) ho
  refine (((s1.seq (seg_shImm .shl h0 (by decide))).seq s3).seq
    (seg_loadM hdd h0 (off := 7) (by decide) (by decide))).mono ?_
  rintro m m4 ⟨m3, ⟨m2, ⟨m1, ⟨r1, mem1, -⟩, r2, mem2⟩, h3⟩, h4⟩ hst hrd
  have r2' : m2.reg = upd m.reg 0 (vget m i <<< 2) := by rw [r2, r1, upd_eq, upd_upd, shl2]
  have hst2 : StackOk m2 := hst.of_regs (by rw [r2', upd_ne (by decide)]) (by rw [r2', upd_ne (by decide)])
  obtain ⟨r3, -, w3⟩ := h3 hst2
  have vo : vget m2 o = vget m o := by
    rw [vget_of_reg (by decide) r2' (mem2.trans mem1) o, if_neg hno]
  have r3' : m3.reg = upd m.reg 0 (vget m o + (vget m i <<< 2)) := by
    rw [r3, vo, r2', upd_eq, upd_upd]
    show upd _ _ ((vget m i <<< 2) + vget m o) = _
    rw [UInt64.add_comm]
  have w3' : StackW m m3 := w3.of (mem2.trans mem1) (by rw [r2', upd_ne (by decide)])
  have r4 : m4.reg = upd m3.reg dd (read64 m3.mem (m3.reg 0 + wOfInt 7)) := by rw [h4]
  have mem4 : m4.mem = m3.mem := by rw [h4]
  have e7 : wOfInt 7 = 7 := by decide
  have rdv : read64 m3.mem (m3.reg 0 + wOfInt 7) = read64 m.mem (vget m o + (vget m i <<< 2) + 7) := by
    rw [r3', upd_eq, e7]; exact hrd.read fun x ho => w3'.out ho
  exact ⟨by rw [r4, rdv, r3'], w3'.mem_eq mem4⟩

theorem aref_impl {d o i : Nat} (hd : okReg d) (ho : okReg o) (hi : okReg i) :
    ImplM (karef d o) (.aref d o i) := by
  unfold ImplM
  show Seg (arefT d o i) _
  unfold arefT
  by_cases hc : phys o = some 0
  · rw [if_pos hc]
    have ho16 : o = 16 := phys_zero hc
    refine ((seg_arefVR (dest_lt d) (dest_ne d) hi).seq (seg_finishK hd)).mono ?_
    rintro m m3 ⟨m2, hb, h3⟩ s s' hst hrep hmem hso hread
    simp only [step, Res.next.injEq] at hst; subst hst
    have vo : m.reg 0 = s.reg o := by rw [← vget_phys hc]; exact hrep.1 o ho rfl
    have vi : vget m i = s.reg i := hrep.1 i hi rfl
    have hR : Readable m (m.reg 0 + (vget m i <<< 2) + 7) 8 := by
      rw [vo, vi]; exact hread (s.reg o + (s.reg i <<< 2) + 7, 8) (List.mem_singleton.mpr rfl)
    obtain ⟨r2, w2⟩ := hb hso hR
    obtain ⟨hv, -, hf⟩ := h3 (fun _ => false) m s _ hrep.1 hso (by rw [r2, hmem.read hR, vo, vi]) w2
    refine ⟨vrep_mono hv fun v hk => ?_, ?_, hf, hmem.frame hf rfl⟩
    · by_cases h16 : v = 16 <;> by_cases hvd : v = d <;> simp_all [karef, clob]
    · exact ⟨fun c hc => by simp [S.clobber] at hc, fun v hv' => by simp [S.clobber] at hv'⟩
  · rw [if_neg hc]
    have ho16 : o ≠ 16 := fun h => hc (by rw [h]; rfl)
    refine ((seg_arefMain (dest_lt d) ho hc).seq (seg_finishK hd)).mono ?_
    rintro m m3 ⟨m2, hb, h3⟩ s s' hst hrep hmem hso hread
    simp only [step, Res.next.injEq] at hst; subst hst
    have vo : vget m o = s.reg o := hrep.1 o ho rfl
    have vi : vget m i = s.reg i := hrep.1 i hi rfl
    have hR : Readable m (vget m o + (vget m i <<< 2) + 7) 8 := by
      rw [vo, vi]; exact hread (s.reg o + (s.reg i <<< 2) + 7, 8) (List.mem_singleton.mpr rfl)
    obtain ⟨r2, w2⟩ := hb hso hR
    rw [hmem.read hR, vo, vi] at r2
    let mb : X := { m with reg := upd m.reg 0 (s.reg o + (s.reg i <<< 2)) }
    have hvb : VRep (fun v => false || v == 16) s mb :=
      vrep_clob (m' := mb) hrep.1 (show phys 16 = some 0 from rfl) rfl rfl
    have hsob : StackOk mb := hso.of_regs (m' := mb)
      (show upd m.reg 0 (s.reg o + (s.reg i <<< 2)) 4 = m.reg 4 from upd_ne (by decide) _)
      (show upd m.reg 0 (s.reg o + (s.reg i <<< 2)) 5 = m.reg 5 from upd_ne (by decide) _)
    have fb : Frame m mb := Frame.reg (m' := mb) (by decide) rfl rfl
    obtain ⟨hv, -, hf⟩ := h3 _ mb s _ hvb hsob r2
      (StackW.of (m := mb) (m1 := m) rfl
        (show m.reg 4 = upd m.reg 0 (s.reg o + (s.reg i <<< 2)) 4 from (upd_ne (by decide) _).symm) w2)
    refine ⟨vrep_mono hv fun v hk => ?_, ?_, fb.trans hf, hmem.frame (fb.trans hf) rfl⟩
    · by_cases h16 : v = 16 <;> by_cases hvd : v = d <;> simp_all [karef, clob]
    · exact ⟨fun c hc => by simp [S.clobber] at hc, fun v hv' => by simp [S.clobber] at hv'⟩

/-! ## Templates with jumps inside

`:consp`, `:atom`, `:obj-subtag` and `:array-len` are two guards and two arms:
`jcc c1, L1; A; jcc c2, L2; B; jmp end; F; end:` where the second guard skips to `F` and the
first to `B` (`:consp`: NIL is not a cons) or to `F`.  `seg_guard2` runs it by cases. -/

theorem eJccTo_length (cc : Nat) (off : Int) : (eJccTo cc off).length = 6 := rfl
theorem eJmpTo_length (off : Int) : (eJmpTo off).length = 5 := rfl

theorem drop_at {code : List UInt8} {base a : Nat} (hb : base ≤ a) {pre tl : List UInt8}
    (hd : code.drop (a - base) = pre ++ tl) : code.drop (a + pre.length - base) = tl := by
  rw [show a + pre.length - base = (a - base) + pre.length by omega, ← List.drop_drop, hd,
    List.drop_left]

theorem reach_jmp {off : Int} (h1 : -2^31 ≤ off) (h2 : off < 2^31) {code rest : List UInt8}
    {base a : Nat} (hb : base ≤ a) (hd : code.drop (a - base) = eJmpTo off ++ rest) {m : X}
    (hm : m.rip = a) :
    Reaches code base (fun m' => m' = { m with rip := (((a + 5 : Nat) : Int) + off).toNat }) m :=
  Reaches.at hm hb (by rw [hd]; exact decode_jmp a rest h1 h2) ⟨_, .jmp⟩
    fun m' hx => by cases hx; exact .done rfl

/-- `x0` is `x` somewhere else in the code. -/
def AtRip (x x0 : X) : Prop := x0 = { x with rip := x0.rip }

/-- From `x`: the arm `B`, then the jump to the end. -/
def RunB (RB : X → X → Prop) (x m' : X) : Prop := ∃ x0 x1, AtRip x x0 ∧ RB x0 x1 ∧ AtRip x1 m'
/-- From `x`: the arm `F`, which is last. -/
def RunF (RF : X → X → Prop) (x m' : X) : Prop := ∃ x0, AtRip x x0 ∧ RF x0 m'

theorem seg_guard2 (toB : Bool) (c1 c2 : Cc) {A B F : List UInt8} {RA RB RF : X → X → Prop}
    (hA : Seg A RA) (hB : Seg B RB) (hF : Seg F RF) (hsz : A.length + B.length + F.length < 2 ^ 30)
    {o1 o2 o3 : Int}
    (h1 : o1 = if toB then ((A.length + 6 : Nat) : Int) else ((A.length + 6 + B.length + 5 : Nat) : Int))
    (h2 : o2 = ((B.length + 5 : Nat) : Int)) (h3 : o3 = ((F.length : Nat) : Int)) :
    Seg (eJccTo c1.nibble o1 ++ A ++ eJccTo c2.nibble o2 ++ B ++ eJmpTo o3 ++ F) (fun m m' =>
      (c1.holds m = true ∧ (if toB then RunB RB m m' else RunF RF m m')) ∨
      (c1.holds m = false ∧ ∃ m0 m1, AtRip m m0 ∧ RA m0 m1 ∧
        ((c2.holds m1 = true ∧ RunF RF m1 m') ∨ (c2.holds m1 = false ∧ RunB RB m1 m')))) := by
  intro code rest base a hb hd m hm
  have hlen : (eJccTo c1.nibble o1 ++ A ++ eJccTo c2.nibble o2 ++ B ++ eJmpTo o3 ++ F).length =
      6 + A.length + 6 + B.length + 5 + F.length := by
    simp only [List.length_append, eJccTo_length, eJmpTo_length]
  rw [hlen]
  simp only [List.append_assoc] at hd
  have dA := drop_at hb hd
  rw [eJccTo_length] at dA
  have dJ2 := drop_at (by omega : base ≤ a + 6) dA
  have dB := drop_at (by omega : base ≤ a + 6 + A.length) dJ2
  rw [eJccTo_length] at dB
  have dJ3 := drop_at (by omega : base ≤ a + 6 + A.length + 6) dB
  have dF := drop_at (by omega : base ≤ a + 6 + A.length + 6 + B.length) dJ3
  rw [eJmpTo_length] at dF
  have runF : ∀ x : X, x.rip = a + 6 + A.length + 6 + B.length + 5 →
      Reaches code base (fun m' => m'.rip = a + (6 + A.length + 6 + B.length + 5 + F.length) ∧ RF x m') x :=
    fun x hx => (hF code rest base _ (by omega) dF x hx).mono fun m' ⟨hr, hR⟩ => ⟨by rw [hr]; omega, hR⟩
  have runB : ∀ x : X, x.rip = a + 6 + A.length + 6 →
      Reaches code base (fun m' => m'.rip = a + (6 + A.length + 6 + B.length + 5 + F.length) ∧
        ∃ x1, RB x x1 ∧ AtRip x1 m') x :=
    fun x hx => (hB code _ base _ (by omega) dB x hx).trans fun x1 ⟨hr1, hR1⟩ =>
      (reach_jmp (by omega) (by omega) (by omega) dJ3 hr1).mono fun m' hm' =>
        ⟨by rw [hm']; show (_ : Int).toNat = _; omega, x1, hR1, by rw [hm']; rfl⟩
  have b1 : 0 ≤ o1 ∧ o1 < 2 ^ 31 := by rw [h1]; split <;> omega
  refine (reach_jcc c1 (by omega) b1.2 hb hd hm).trans fun m0 e0 => ?_
  have a0 : AtRip m m0 := by rw [e0]; rfl
  have c0 : c1.holds m0 = c1.holds m := by rw [e0]; cases c1 <;> rfl
  by_cases hc : c1.holds m = true
  · have r0 : m0.rip = (((a + 6 : Nat) : Int) + o1).toNat := by rw [e0]; simp [jccTo, hc]
    cases toB with
    | true =>
      simp only [↓reduceIte] at h1
      refine (runB m0 (by rw [r0, h1]; omega)).mono fun m' ⟨hr, x1, hR, hx⟩ => ⟨hr, .inl ⟨hc, ?_⟩⟩
      exact ⟨m0, x1, a0, hR, hx⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      refine (runF m0 (by rw [r0, h1]; omega)).mono fun m' ⟨hr, hR⟩ => ⟨hr, .inl ⟨hc, ?_⟩⟩
      exact ⟨m0, a0, hR⟩
  · have hc' : c1.holds m = false := by simpa using hc
    have r0 : m0.rip = a + 6 := by rw [e0]; simp [jccTo, hc']
    refine (hA code _ base _ (by omega) dA m0 r0).trans fun m1 ⟨hr1, hRA⟩ => ?_
    refine (reach_jcc c2 (by omega) (by omega) (by omega) dJ2 hr1).trans fun m2 e2 => ?_
    have a2 : AtRip m1 m2 := by rw [e2]; rfl
    by_cases hc2 : c2.holds m1 = true
    · have r2 : m2.rip = (((a + 6 + A.length + 6 : Nat) : Int) + o2).toNat := by rw [e2]; simp [jccTo, hc2]
      refine (runF m2 (by rw [r2, h2]; omega)).mono fun m' ⟨hr, hR⟩ =>
        ⟨hr, .inr ⟨hc', m0, m1, a0, hRA, .inl ⟨hc2, m2, a2, hR⟩⟩⟩
    · have hc2' : c2.holds m1 = false := by simpa using hc2
      have r2 : m2.rip = a + 6 + A.length + 6 := by rw [e2]; simp [jccTo, hc2']
      refine (runB m2 r2).mono fun m' ⟨hr, x1, hR, hx⟩ =>
        ⟨hr, .inr ⟨hc', m0, m1, a0, hRA, .inr ⟨hc2', m2, x1, a2, hR, hx⟩⟩⟩

theorem AtRip.reg {x x0 : X} (h : AtRip x x0) : x0.reg = x.reg := by rw [h]
theorem AtRip.mem {x x0 : X} (h : AtRip x x0) : x0.mem = x.mem := by rw [h]
theorem AtRip.zf {x x0 : X} (h : AtRip x x0) : x0.zf = x.zf := by rw [h]

theorem Seg.cast {c c' : List UInt8} {R : X → X → Prop} (h : Seg c R) (e : c = c') : Seg c' R := e ▸ h

theorem phys_15 {v : Nat} (h : phys v = some 15) : v = 19 := by
  unfold phys at h; split at h <;> cases h; rfl

theorem dest_ne15 {d : Nat} (h : d ≠ 19) : dest d ≠ 15 := by
  unfold dest
  cases hp : phys d with
  | none => decide
  | some p => intro e; exact h (phys_15 (by rw [hp]; exact congrArg some e))

theorem eAluImm_length_le (ext : Nat) (rax : UInt8) (r : Nat) (imm : Int) :
    (eAluImm ext rax r imm).length ≤ 7 := by
  unfold eAluImm; split
  · simp
  · split <;> simp [le32]

theorem eMovImm_length (r : Nat) (imm : UInt64) : (eMovImm r imm).length = 10 := by
  simp [eMovImm, le64]

/-! ## `consp`, `atom` -/

/-- T or NIL for a type test: `atom` flips it. -/
def typeVal (atom : Bool) (w nil : UInt64) : UInt64 :=
  if isCons w nil then (if atom then nil else tWord) else (if atom then tWord else nil)

/-- The two arms, as they leave the destination register. -/
theorem runB_nil {dd : Nat} {x m' : X}
    (h : RunB (fun m m' => m'.reg = upd m.reg dd (m.reg 15) ∧ m'.mem = m.mem) x m') :
    m'.reg = upd x.reg dd (x.reg 15) ∧ m'.mem = x.mem := by
  obtain ⟨x0, x1, a0, ⟨r1, mem1⟩, a1⟩ := h
  exact ⟨by rw [a1.reg, r1, a0.reg], by rw [a1.mem, mem1, a0.mem]⟩

theorem runF_t {dd : Nat} {w : UInt64} {x m' : X}
    (h : RunF (fun m m' => m'.reg = upd m.reg dd w ∧ m'.mem = m.mem) x m') :
    m'.reg = upd x.reg dd w ∧ m'.mem = x.mem := by
  obtain ⟨x0, a0, r1, mem1⟩ := h
  exact ⟨by rw [r1, a0.reg], by rw [mem1, a0.mem]⟩

theorem seg_conspBody (atom : Bool) {dd r : Nat} (hdd : dd < 16) (hd15 : dd ≠ 15) {o1 o2 o3 : Int}
    (h1 : o1 = if !atom then
        (((eAluImm Alu.and.ext Alu.and.raxOpc dd 15 ++ eAluImm 7 0x3D dd 1).length + 6 : Nat) : Int)
      else (((eAluImm Alu.and.ext Alu.and.raxOpc dd 15 ++ eAluImm 7 0x3D dd 1).length + 6 +
        (eMovRR dd 15).length + 5 : Nat) : Int))
    (h2 : o2 = (((eMovRR dd 15).length + 5 : Nat) : Int))
    (h3 : o3 = (((eMovImm dd tWord).length : Nat) : Int)) :
    Seg (loadV r dd ++ eAlu Alu.cmp.opc dd 15 ++
      (eJccTo Cc.e.nibble o1 ++ (eAluImm Alu.and.ext Alu.and.raxOpc dd 15 ++ eAluImm 7 0x3D dd 1) ++
        eJccTo (if atom then Cc.ne else Cc.e).nibble o2 ++ eMovRR dd 15 ++ eJmpTo o3 ++ eMovImm dd tWord))
      (fun m m2 => m2.reg = upd m.reg dd (typeVal atom (vget m r) (m.reg 15)) ∧ m2.mem = m.mem) := by
  have sA : Seg (eAluImm Alu.and.ext Alu.and.raxOpc dd 15 ++ eAluImm 7 0x3D dd 1) (fun m m' =>
      m'.reg = upd m.reg dd (m.reg dd &&& 15) ∧ m'.mem = m.mem ∧ m'.zf = ((m.reg dd &&& 15) == 1)) := by
    refine ((seg_aluImm (op := .and) (by decide) hdd (imm := 15) (by decide) (by decide)).seq
      (seg_cmpImm hdd (imm := 1) (by decide) (by decide))).mono ?_
    rintro m m2 ⟨m1, ⟨r1, mem1⟩, r2, mem2, f2⟩
    have z := congrArg Prod.fst f2
    simp only at z
    refine ⟨by rw [r2, r1]; rfl, mem2.trans mem1, ?_⟩
    rw [z, (cmp_flags _ _).1, r1, upd_eq]; rfl
  have sB : Seg (eMovRR dd 15) (fun m m' => m'.reg = upd m.reg dd (m.reg 15) ∧ m'.mem = m.mem) :=
    (seg_movRR hdd (by decide)).mono fun m m' h => ⟨by rw [h], by rw [h]⟩
  have sF : Seg (eMovImm dd tWord) (fun m m' => m'.reg = upd m.reg dd tWord ∧ m'.mem = m.mem) :=
    (seg_movImm hdd tWord).mono fun m m' h => ⟨by rw [h], by rw [h]⟩
  have pre : Seg (loadV r dd ++ eAlu Alu.cmp.opc dd 15) (fun m m1 =>
      m1.reg = upd m.reg dd (vget m r) ∧ m1.mem = m.mem ∧ m1.zf = (vget m r == m.reg 15)) := by
    refine ((seg_loadV hdd).seq (seg_cmp hdd (by decide : R16 15))).mono ?_
    rintro m m2 ⟨m1, ⟨r1, mem1, -⟩, h2⟩
    refine ⟨by rw [h2]; exact r1, by rw [h2]; exact mem1, ?_⟩
    rw [h2]
    show (Alu.flags .cmp (m1.reg dd) (m1.reg 15)).1 = _
    rw [(cmp_flags _ _).1, r1, upd_eq, upd_ne (Ne.symm hd15)]
  have hsz : (eAluImm Alu.and.ext Alu.and.raxOpc dd 15 ++ eAluImm 7 0x3D dd 1).length +
      (eMovRR dd 15).length + (eMovImm dd tWord).length < 2 ^ 30 := by
    have := eAluImm_length_le Alu.and.ext Alu.and.raxOpc dd 15
    have := eAluImm_length_le 7 0x3D dd 1
    rw [List.length_append, eMovImm_length]
    show _ + _ + 3 + 10 < _
    omega
  refine (pre.seq (seg_guard2 (!atom) .e (if atom then .ne else .e) sA sB sF hsz h1 h2 h3)).mono ?_
  rintro m m2 ⟨m1, ⟨r1, mem1, z1⟩, hg⟩
  have e15 : m1.reg 15 = m.reg 15 := by rw [r1, upd_ne (Ne.symm hd15)]
  have ed : m1.reg dd = vget m r := by rw [r1, upd_eq]
  -- either arm, from `m1` or from the state after the tag test
  have outB : ∀ x : X, x.reg = upd m.reg dd (x.reg dd) → x.mem = m.mem →
      RunB (fun m m' => m'.reg = upd m.reg dd (m.reg 15) ∧ m'.mem = m.mem) x m2 →
      m2.reg = upd m.reg dd (m.reg 15) ∧ m2.mem = m.mem := by
    intro x hx hxm h
    obtain ⟨a, b⟩ := runB_nil h
    have x15 : x.reg 15 = m.reg 15 := by rw [hx, upd_ne (Ne.symm hd15)]
    exact ⟨by rw [a, x15, hx, upd_upd], b.trans hxm⟩
  have outF : ∀ x : X, x.reg = upd m.reg dd (x.reg dd) → x.mem = m.mem →
      RunF (fun m m' => m'.reg = upd m.reg dd tWord ∧ m'.mem = m.mem) x m2 →
      m2.reg = upd m.reg dd tWord ∧ m2.mem = m.mem := by
    intro x hx hxm h
    obtain ⟨a, b⟩ := runF_t h
    exact ⟨by rw [a, hx, upd_upd], b.trans hxm⟩
  have hx1 : m1.reg = upd m.reg dd (m1.reg dd) := by rw [ed]; exact r1
  rcases hg with ⟨hc, hrun⟩ | ⟨hc, m0, mA, a0, ⟨rA, memA, zA⟩, hrest⟩
  · -- the word is NIL
    have hnil : (vget m r == m.reg 15) = true := by rw [← z1]; exact hc
    cases atom with
    | false =>
      obtain ⟨a, b⟩ := outB m1 hx1 mem1 hrun
      exact ⟨by rw [a]; simp [typeVal, isCons, bne, hnil], b⟩
    | true =>
      obtain ⟨a, b⟩ := outF m1 hx1 mem1 hrun
      exact ⟨by rw [a]; simp [typeVal, isCons, bne, hnil], b⟩
  · have hnil : (vget m r == m.reg 15) = false := by rw [← z1]; exact hc
    have hxA : mA.reg = upd m.reg dd (mA.reg dd) := by
      rw [rA, a0.reg, upd_eq, r1, upd_upd]
    have hmA : mA.mem = m.mem := by rw [memA, a0.mem, mem1]
    have ztag : mA.zf = ((vget m r &&& 15) == 1) := by rw [zA, a0.reg, ed]
    cases atom with
    | false =>
      rcases hrest with ⟨hc2, hrun⟩ | ⟨hc2, hrun⟩
      · have htag : ((vget m r &&& 15) == 1) = true := by rw [← ztag]; exact hc2
        obtain ⟨a, b⟩ := outF mA hxA hmA hrun
        exact ⟨by rw [a]; simp [typeVal, isCons, bne, hnil, htag], b⟩
      · have htag : ((vget m r &&& 15) == 1) = false := by rw [← ztag]; exact hc2
        obtain ⟨a, b⟩ := outB mA hxA hmA hrun
        exact ⟨by rw [a]; simp [typeVal, isCons, bne, hnil, htag], b⟩
    | true =>
      rcases hrest with ⟨hc2, hrun⟩ | ⟨hc2, hrun⟩
      · have htag : ((vget m r &&& 15) == 1) = false := by
          have : (!mA.zf) = true := hc2
          rw [← ztag]; simpa using this
        obtain ⟨a, b⟩ := outF mA hxA hmA hrun
        exact ⟨by rw [a]; simp [typeVal, isCons, bne, hnil, htag], b⟩
      · have htag : ((vget m r &&& 15) == 1) = true := by
          have : (!mA.zf) = false := hc2
          rw [← ztag]; simpa using this
        obtain ⟨a, b⟩ := outB mA hxA hmA hrun
        exact ⟨by rw [a]; simp [typeVal, isCons, bne, hnil, htag], b⟩


/-- A type-test template against its spec. -/
theorem typeTest_impl (atom : Bool) {o : Op} {d r : Nat} (hd : okReg d) (hr : okReg r) (hd19 : d ≠ 19)
    (he : emit o = conspT atom d r)
    (hs : ∀ s, step s o = .next (s.set d (typeVal atom (s.reg r) (s.reg 19))).clobber) :
    Impl (clob d) o := by
  unfold Impl; rw [he]
  have key := (seg_conspBody atom (r := r) (dest_lt d) (dest_ne15 hd19) rfl rfl rfl).seq (seg_finish hd)
  refine (key.cast ?_).mono ?_
  · cases atom <;>
      simp only [conspT, List.append_assoc, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Bool.not_true, eMovImm_length, List.length_append] <;> rfl
  · rintro m m3 ⟨m2, ⟨r2, mem2⟩, h3⟩ s s' hst hrep hso
    rw [hs, Res.next.injEq] at hst; subst hst
    have vr : vget m r = s.reg r := hrep.1 r hr rfl
    have v19 : m.reg 15 = s.reg 19 := by
      rw [← vget_phys (show phys 19 = some 15 from rfl)]; exact hrep.1 19 (by decide) rfl
    obtain ⟨hv, -, hf⟩ := h3 m s _ hrep hso (by rw [r2, vr, v19]) (.inl mem2)
    exact ⟨hv, ⟨fun c hc => by simp [S.clobber] at hc, fun v hv' => by simp [S.clobber] at hv'⟩, hf⟩

theorem consp_impl {d r : Nat} (hd : okReg d) (hr : okReg r) (hd19 : d ≠ 19) :
    Impl (clob d) (.consp d r) :=
  typeTest_impl false hd hr hd19 rfl fun _ => rfl

theorem atom_impl {d r : Nat} (hd : okReg d) (hr : okReg r) (hd19 : d ≠ 19) :
    Impl (clob d) (.atom d r) :=
  typeTest_impl true hd hr hd19 rfl fun _ => rfl

/-! ## `obj-subtag`, `array-len` -/

/-- The header field: the element count (`len`) or the subtag byte, as a fixnum. -/
def hdrFld (len : Bool) (h : UInt64) : UInt64 := if len then (h >>> 8) <<< 1 else (h &&& 0xFF) <<< 1

/-- What the template computes from the word `w`. -/
def hdrVal (len : Bool) (w : UInt64) (mem : Nat → UInt8) : UInt64 :=
  if isObj w then hdrFld len (read64 mem (w - 9)) else 0

theorem memEnc_length_le (r base : Nat) (off : Int) : (memEnc r base off).length ≤ 6 := by
  unfold memEnc
  repeat' split
  all_goals simp [le32]

theorem eShImm_length_le (ext r n : Nat) : (eShImm ext r n).length ≤ 4 := by
  unfold eShImm; split <;> simp

theorem seg_fieldOps (len : Bool) {dd : Nat} (hdd : dd < 16) :
    Seg (fieldOps len dd) (fun m m' => m'.reg = upd m.reg dd (hdrFld len (m.reg dd)) ∧ m'.mem = m.mem) := by
  unfold fieldOps
  cases len with
  | true =>
    refine ((seg_shImm .shr hdd (n := 8) (by decide)).seq (seg_shImm .shl hdd (n := 1) (by decide))).mono ?_
    rintro m m2 ⟨m1, ⟨r1, mem1⟩, r2, mem2⟩
    exact ⟨by rw [r2, r1, upd_eq, upd_upd]; rfl, mem2.trans mem1⟩
  | false =>
    refine ((seg_aluImm (op := .and) (by decide) hdd (imm := 255) (by decide) (by decide)).seq
      (seg_shImm .shl hdd (n := 1) (by decide))).mono ?_
    rintro m m2 ⟨m1, ⟨r1, mem1⟩, r2, mem2⟩
    exact ⟨by rw [r2, r1, upd_eq, upd_upd]; rfl, mem2.trans mem1⟩

theorem seg_hdrBody (len : Bool) {dd src : Nat} (hdd : dd < 16) (hsrc : src < 16) (hne : src ≠ dd) :
    Seg (hdrBody len dd src)
      (fun m m2 => m2.reg = upd m.reg dd (hdrVal len (m.reg src) m.mem) ∧ m2.mem = m.mem) := by
  have sA : Seg (eMovImm dd tWord ++ eAlu Alu.cmp.opc src dd) (fun m m' =>
      m'.reg = upd m.reg dd tWord ∧ m'.mem = m.mem ∧ m'.zf = (m.reg src == tWord)) := by
    refine ((seg_movImm hdd tWord).seq (seg_cmp hsrc hdd)).mono ?_
    rintro m m2 ⟨m1, h1, h2⟩
    have r1 : m1.reg = upd m.reg dd tWord := by rw [h1]
    refine ⟨by rw [h2]; exact r1, by rw [h2]; show m1.mem = _; rw [h1], ?_⟩
    rw [h2]
    show (Alu.flags .cmp (m1.reg src) (m1.reg dd)).1 = _
    rw [(cmp_flags _ _).1, r1, upd_eq, upd_ne hne]
  have sB : Seg (eLoadM dd src (-9) ++ fieldOps len dd) (fun m m' =>
      m'.reg = upd m.reg dd (hdrFld len (read64 m.mem (m.reg src - 9))) ∧ m'.mem = m.mem) := by
    refine ((seg_loadM hdd hsrc (off := -9) (by decide) (by decide)).seq (seg_fieldOps len hdd)).mono ?_
    rintro m m2 ⟨m1, h1, r2, mem2⟩
    have r1 : m1.reg = upd m.reg dd (read64 m.mem (m.reg src - 9)) := by
      rw [h1]
      show upd _ _ (read64 m.mem (m.reg src + wOfInt (-9))) = _
      rw [show wOfInt (-9) = -9 from by decide, ← UInt64.sub_eq_add_neg]
    exact ⟨by rw [r2, r1, upd_eq, upd_upd], by rw [mem2, h1]⟩
  have sF : Seg (eMovImm dd 0) (fun m m' => m'.reg = upd m.reg dd 0 ∧ m'.mem = m.mem) :=
    (seg_movImm hdd 0).mono fun m m' h => ⟨by rw [h], by rw [h]⟩
  have pre : Seg (eMovRR dd src ++ eAluImm Alu.and.ext Alu.and.raxOpc dd 15 ++ eAluImm 7 0x3D dd 9)
      (fun m m1 => m1.reg = upd m.reg dd (m1.reg dd) ∧ m1.mem = m.mem ∧
        m1.zf = ((m.reg src &&& 15) == 9)) := by
    refine (((seg_movRR hdd hsrc).seq (seg_aluImm (op := .and) (by decide) hdd (imm := 15) (by decide)
      (by decide))).seq (seg_cmpImm hdd (imm := 9) (by decide) (by decide))).mono ?_
    rintro m m3 ⟨m2, ⟨m1, h1, r2, mem2⟩, r3, mem3, f3⟩
    have r1 : m1.reg = upd m.reg dd (m.reg src) := by rw [h1]
    have r2' : m2.reg = upd m.reg dd (m.reg src &&& 15) := by rw [r2, r1, upd_eq, upd_upd]; rfl
    have z := congrArg Prod.fst f3
    simp only at z
    refine ⟨by rw [r3, r2', upd_eq], by rw [mem3, mem2, h1], ?_⟩
    rw [z, (cmp_flags _ _).1, r2', upd_eq]; rfl
  have hsz : (eMovImm dd tWord ++ eAlu Alu.cmp.opc src dd).length +
      (eLoadM dd src (-9) ++ fieldOps len dd).length + (eMovImm dd 0).length < 2 ^ 30 := by
    have := memEnc_length_le dd src (-9)
    have := eShImm_length_le 5 dd 8
    have := eShImm_length_le 4 dd 1
    have := eAluImm_length_le 4 0x25 dd 255
    simp only [List.length_append, eMovImm_length, eLoadM_length, fieldOps]
    show _ + 3 + _ + 10 < _
    cases len <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  refine (pre.seq (seg_guard2 false .ne .e sA sB sF hsz rfl rfl rfl)).mono ?_
  rintro m m2 ⟨m1, ⟨r1, mem1, z1⟩, hg⟩
  have s1 : m1.reg src = m.reg src := by rw [r1, upd_ne hne]
  rcases hg with ⟨hc, hrun⟩ | ⟨hc, m0, mA, a0, ⟨rA, memA, zA⟩, hrest⟩
  · -- tag is not 9
    have htag : ((m.reg src &&& 15) == 9) = false := by
      have : (!m1.zf) = true := hc
      rw [← z1]; simpa using this
    obtain ⟨a, b⟩ := runF_t hrun
    exact ⟨by rw [a, r1, upd_upd]; simp [hdrVal, isObj, htag], b.trans mem1⟩
  · have htag : ((m.reg src &&& 15) == 9) = true := by
      have : (!m1.zf) = false := hc
      rw [← z1]; simpa using this
    have hxA : mA.reg = upd m.reg dd tWord := by rw [rA, a0.reg, r1, upd_upd]
    have hmA : mA.mem = m.mem := by rw [memA, a0.mem, mem1]
    have zt : mA.zf = (m.reg src == tWord) := by rw [zA, a0.reg, s1]
    have sA' : mA.reg src = m.reg src := by rw [hxA, upd_ne hne]
    rcases hrest with ⟨hc2, hrun⟩ | ⟨hc2, hrun⟩
    · have ht : (m.reg src == tWord) = true := by rw [← zt]; exact hc2
      obtain ⟨a, b⟩ := runF_t hrun
      exact ⟨by rw [a, hxA, upd_upd]; simp [hdrVal, isObj, htag, bne, ht], b.trans hmA⟩
    · have ht : (m.reg src == tWord) = false := by rw [← zt]; exact hc2
      obtain ⟨x0, x1, ax, ⟨rx, memx⟩, ae⟩ := hrun
      refine ⟨?_, by rw [ae.mem, memx, ax.mem, hmA]⟩
      rw [ae.reg, rx, ax.reg, ax.mem, sA', hmA, hxA, upd_upd]
      simp [hdrVal, isObj, htag, bne, ht]

/-- What the guarded header read leaves: the field in `dd`, perhaps a pushed word. -/
def HdrOut (len : Bool) (dd r : Nat) (m m2 : X) : Prop :=
  StackOk m → (isObj (vget m r) = true → Readable m (vget m r - 9) 8) →
    m2.reg = upd m.reg dd (hdrVal len (vget m r) m.mem) ∧ StackW m m2

/-- Through a pushed temporary `t`. -/
theorem seg_hdrPushed (len : Bool) {dd r t : Nat} (hdd : dd < 16) (hd4 : dd ≠ 4) (ht : t < 16)
    (ht4 : t ≠ 4) (htd : t ≠ dd) (hr : okReg r) :
    Seg (ePush t ++ loadV r t ++ hdrBody len dd t ++ ePop t) (HdrOut len dd r) := by
  refine ((((seg_push ht).seq (seg_loadV ht)).seq (seg_hdrBody len hdd ht htd)).seq (seg_pop ht ht4)).mono ?_
  rintro m m2 ⟨mC, ⟨mB, ⟨mA, hA, ⟨rB, memB, -⟩⟩, rC, memC⟩, hD⟩ hst hrd
  have rA : mA.reg = upd m.reg 4 (m.reg 4 - 8) := by rw [hA]
  have memA : mA.mem = write64 m.mem (m.reg 4 - 8) (m.reg t) := by rw [hA]
  have rD : m2.reg = upd (upd mC.reg 4 (mC.reg 4 + 8)) t (read64 mC.mem (mC.reg 4)) := by rw [hD]
  have memD : m2.mem = mC.mem := by rw [hD]
  have viA : vget mA r = vget m r := by
    cases hpi : phys r with
    | some q => rw [vget_phys hpi, vget_phys hpi, rA, upd_ne (phys_ne hpi).1]
    | none =>
      rw [vget_spill hpi, vget_spill hpi]; unfold vslot
      rw [memA, rA, upd_ne (by decide)]
      exact read64_write64_dj _ _ (hst r (phys_none hr hpi)).1
  have bt : mB.reg t = vget m r := by rw [rB, upd_eq, viA]
  have memB' : mB.mem = write64 m.mem (m.reg 4 - 8) (m.reg t) := by rw [memB, memA]
  have hval : hdrVal len (mB.reg t) mB.mem = hdrVal len (vget m r) m.mem := by
    rw [bt, memB']
    by_cases ho : isObj (vget m r) = true
    · simp only [hdrVal, ho, ↓reduceIte]
      rw [(hrd ho).read fun x hx => write64_other _ _ _ x (push_room _ _ hx.2)]
    · simp only [hdrVal, ho, Bool.false_eq_true, ↓reduceIte]
  have c4 : mC.reg 4 = m.reg 4 - 8 := by
    rw [rC, upd_ne (Ne.symm hd4), rB, upd_ne (Ne.symm ht4), rA, upd_eq]
  have cmem : mC.mem = write64 m.mem (m.reg 4 - 8) (m.reg t) := by rw [memC, memB']
  refine ⟨?_, .inr (.inl ⟨m.reg t, by rw [memD, cmem]⟩)⟩
  funext q
  rw [rD]
  by_cases hq : q = t
  · subst hq; rw [upd_eq, upd_ne htd, c4, cmem, read64_write64]
  · rw [upd_ne hq]
    by_cases h4 : q = 4
    · subst h4; rw [upd_eq, c4, UInt64.sub_add_cancel, upd_ne (Ne.symm hd4)]
    · rw [upd_ne h4, rC]
      by_cases hqd : q = dd
      · subst hqd; rw [upd_eq, upd_eq, hval]
      · rw [upd_ne hqd, upd_ne hqd, rB, upd_ne hq, rA, upd_ne h4]

theorem hdr_impl (len : Bool) {o : Op} {d r : Nat} (hd : okReg d) (hr : okReg r)
    (he : emit o = hdrT len d r)
    (hs : ∀ s, step s o = .next (s.set d (hdrVal len (s.reg r) s.mem)).clobber)
    (hrd : ∀ s, reads s o = if isObj (s.reg r) then [(s.reg r - 9, 8)] else []) :
    ImplM (clob d) o := by
  have hdl := dest_lt d
  have hdn := dest_ne d
  have ht : tmpFor (dest d) < 16 := by unfold tmpFor; split <;> decide
  have ht4 : tmpFor (dest d) ≠ 4 := by unfold tmpFor; split <;> decide
  have htd : tmpFor (dest d) ≠ dest d := by unfold tmpFor; split <;> omega
  have hbody : Seg (match phys r with
      | some ps =>
        if ps ≠ dest d then hdrBody len (dest d) ps
        else ePush (tmpFor (dest d)) ++ eMovRR (tmpFor (dest d)) ps ++ hdrBody len (dest d) (tmpFor (dest d)) ++
          ePop (tmpFor (dest d))
      | none => ePush (tmpFor (dest d)) ++ loadV r (tmpFor (dest d)) ++ hdrBody len (dest d) (tmpFor (dest d)) ++
          ePop (tmpFor (dest d))) (HdrOut len (dest d) r) := by
    split
    · rename_i ps hps
      split
      · rename_i hne
        refine (seg_hdrBody len hdl (phys_lt hps) hne).mono fun m m2 ⟨r2, mem2⟩ _ _ => ?_
        rw [vget_phys hps]; exact ⟨r2, .inl mem2⟩
      · rename_i heq
        have hpd : ps = dest d := Classical.byContradiction heq
        have e : eMovRR (tmpFor (dest d)) ps = loadV r (tmpFor (dest d)) := by
          simp only [loadV, hps]; rw [if_neg (by rw [hpd]; exact Ne.symm htd)]
        rw [e]; exact seg_hdrPushed len hdl hdn.1 ht ht4 htd hr
    · exact seg_hdrPushed len hdl hdn.1 ht ht4 htd hr
  unfold ImplM; rw [he]
  show Seg (_ ++ storeScratch d) _
  refine (hbody.seq (seg_finish hd)).mono ?_
  rintro m m3 ⟨m2, hb, h3⟩ s s' hst hrep hmem hso hread
  rw [hs, Res.next.injEq] at hst; subst hst
  have vr : vget m r = s.reg r := hrep.1 r hr rfl
  have hb' := hb hso
  rw [vr] at hb'
  have hR : isObj (s.reg r) = true → Readable m (s.reg r - 9) 8 := fun ho =>
    hread (s.reg r - 9, 8) (by rw [hrd, if_pos ho]; exact List.mem_singleton.mpr rfl)
  obtain ⟨r2, w2⟩ := hb' hR
  have hval : hdrVal len (s.reg r) m.mem = hdrVal len (s.reg r) s.mem := by
    by_cases ho : isObj (s.reg r) = true
    · simp only [hdrVal, ho, ↓reduceIte]; rw [hmem.read (hR ho)]
    · simp only [hdrVal, ho, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hv, -, hf⟩ := h3 m s _ hrep hso (by rw [r2, hval]) w2
  exact ⟨hv, ⟨fun c hc => by simp [S.clobber] at hc, fun v hv' => by simp [S.clobber] at hv'⟩, hf,
    hmem.frame hf rfl⟩

theorem objSubtag_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : ImplM (clob d) (.objSubtag d r) :=
  hdr_impl false hd hr rfl (fun _ => rfl) (fun _ => rfl)

theorem arrayLen_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : ImplM (clob d) (.arrayLen d r) :=
  hdr_impl true hd hr rfl (fun _ => rfl) (fun _ => rfl)

end Mvmproof
