import Mvmproof.Proofs.Vec
import Mvmproof.Proofs.Cmp

/-!
# GC checks: `gc-check gc-check-n gc-check-r`

The model has no `call`, so the claims stop at it.  From the start of a check: when the spec
goes on, the run reaches the end of the template; when the spec goes to the collector, the run
reaches the `call` of the collector, with the same MVM state.  With a heap-exhausted routine
there is a second check after the first call: the same claim from the address the collector
returns to, whatever state it returns (`VRep` with VR unknown), to the end or to the `call` of
that routine.  The five bytes of each call are arbitrary.

The last section: a check that goes on leaves room for the allocation it was made for.
-/
namespace Mvmproof

/-! ## `lea` with any displacement, `call` sites -/

theorem decode_lea32 (here : Nat) (rest : List UInt8) {d base : Nat} (hd : d < 16) (hb : base < 16)
    {off : Int} (h1 : -2^31 ≤ off) (h2 : off < 2^31) (h0 : off ≠ 0) (h8 : ¬ (-128 ≤ off ∧ off ≤ 127)) :
    decode here (eLea d base off ++ rest) =
      some (.lea d base (wOfInt off), 2 + (memEnc d base off).length) := by
  unfold eLea memEnc
  by_cases h4 : base % 8 = 4 <;>
  · simp only [h0, h8, h4, ↓reduceIte]
    simp only [List.length_cons, List.length_append, List.length_nil, le32_length, Nat.reduceAdd,
      List.cons_append, List.nil_append, List.append_assoc]
    simp (disch := omega) only [List.cons_append, List.nil_append, List.append_assoc, decode, decodeW,
      rexW_toNat, modrm_toNat, UInt8.reduceToNat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff,
      Nat.reduceEqDiff, ↓reduceIte, if_pos, if_neg, false_and, and_false, aluOfRax, aluOfExt, aluOfOpc,
      Option.isSome_none, Option.isSome_some, Bool.false_eq_true, Option.map_some, Option.bind_some,
      Option.some.injEq, Prod.mk.injEq, Instr.lea.injEq, and_true, true_and,
      memOperand, UInt8.toNat_ofNat', Nat.mod_eq_of_lt, rd32_le32, sx32_imm,
      List.append_nil, modrm_reg_field, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, or_true, true_or,
      or_false, false_or]
    <;> (repeat' apply And.intro) <;> first | omega | decide

theorem seg_leaN {d base : Nat} (hd : d < 16) (hb : base < 16) {n : Nat} (h0 : 0 < n) (h2 : n < 2^31) :
    Seg (eLea d base n) (fun m m' => m'.reg = upd m.reg d (m.reg base + UInt64.ofNat n) ∧ m'.mem = m.mem) := by
  rw [← wOfInt_natCast]
  by_cases h8 : n ≤ 127
  · exact seg_lea hd hb (by omega) (by omega) (by omega)
  · exact Seg.one (fun h r => by
        rw [show (eLea d base n).length = 2 + (memEnc d base n).length by
          simp only [eLea, List.length_append, List.length_cons, List.length_nil, Nat.add_comm]]
        exact decode_lea32 h r hd hb (by omega) (by omega) (by omega) (by omega))
      (fun _ => ⟨_, .lea⟩) (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩)

/-! ## One check -/

theorem eAlu_length (o : UInt8) (d s : Nat) : (eAlu o d s).length = 3 := rfl

/-- `pre`, the compare with R14, the jump: to `skip` bytes past the end of the `jl` when below
the limit, else on to the call. -/
theorem reach_check {pre g : List UInt8} {r skip : Nat} (hr : r < 16) (hskip : skip < 2 ^ 31)
    {R : X → X → Prop} (hp : Seg pre R) {code rest : List UInt8} {base a : Nat} (hb : base ≤ a)
    (hd : code.drop (a - base) = checkT pre r skip g ++ rest) {m : X} (hm : m.rip = a) :
    Reaches code base (fun m' => ∃ m1, R m m1 ∧ m'.reg = m1.reg ∧ m'.mem = m1.mem ∧
      m'.rip = if slt (m1.reg r) (m1.reg 14) then a + (pre.length + 9) + skip else a + (pre.length + 9)) m := by
  simp only [checkT, List.append_assoc] at hd
  have d2 := drop_at hb hd
  have d3 := drop_at (by omega) d2
  rw [eAlu_length] at d3
  refine (hp code _ base a hb hd m hm).trans ?_
  rintro m1 ⟨r1, h1⟩
  refine (seg_cmp (d := r) (s := 14) hr (by decide) code _ base _ (by omega) d2 m1 r1).trans ?_
  rintro m2 ⟨r2, h2⟩
  rw [show (eAlu Alu.cmp.opc r 14).length = 3 from rfl] at r2
  refine (reach_jcc .l (off := skip) (by omega) (by omega) (by omega) d3 r2).mono ?_
  rintro m3 h3
  refine ⟨m1, h1, by rw [h3, h2]; rfl, by rw [h3, h2]; rfl, ?_⟩
  have hl : Cc.l.holds m2 = slt (m1.reg r) (m1.reg 14) := by
    rw [h2]; exact (cmp_flags (m1.reg r) (m1.reg 14)).2
  rw [h3]; show jccTo _ _ _ _ = _
  unfold jccTo; rw [hl]
  split <;> omega

/-! ## The claims -/

/-- From `start` the run goes where the spec does: to `fin`, or to the call at `call`. -/
def CheckFrom (o : Op) (k : Nat → Bool) (code : List UInt8) (base start call fin : Nat) : Prop :=
  ∀ (m : X) (s : S), m.rip = start → VRep k s m →
    (∀ s', step s o = .next s' →
      Reaches code base (fun m' => m'.rip = fin ∧ VRep k s' m' ∧ FlagsOk s' m' ∧ Frame m m') m) ∧
    (∀ s', step s o = .gc s' →
      Reaches code base (fun m' => m'.rip = call ∧ VRep k s' m' ∧ FlagsOk s' m' ∧ Frame m m') m)

/-- VR is lost. -/
def kvr : Nat → Bool := fun v => v == 16

theorem flags_clobber (s : S) (m : X) : FlagsOk s.clobber m :=
  ⟨fun c hc => by simp [S.clobber] at hc, fun v hv => by simp [S.clobber] at hv⟩

theorem check_next {s s' : S} {e : UInt64} (h : check s e = .next s') : slt e (s.reg 18) = true ∧ s' = s.clobber := by
  unfold check at h; split at h
  · rename_i h1; cases h; exact ⟨h1, rfl⟩
  · cases h
theorem check_gc {s s' : S} {e : UInt64} (h : check s e = .gc s') : slt e (s.reg 18) = false ∧ s' = s.clobber := by
  unfold check at h; split at h
  · cases h
  · rename_i h1; cases h; exact ⟨by simpa using h1, rfl⟩

/-- A state that differs only in RAX represents the same, but for VR. -/
theorem kvr_of_reg0 {s : S} {m m' : X} {w : UInt64} (h : VRep kvr s m) (hr : m'.reg = upd m.reg 0 w)
    (hm : m'.mem = m.mem) : VRep kvr s.clobber m' ∧ Frame m m' := by
  refine ⟨fun v hv hk => ?_, Frame.reg (by decide) hr hm⟩
  rw [vget_of_reg (by decide) hr hm v]
  have : phys v ≠ some 0 := fun h0 => by rw [phys_zero h0] at hk; cases hk
  rw [if_neg this]; exact h v hv hk

/-- A check through RAX whose end value is the spec's. -/
theorem check_rax {o : Op} {pre g : List UInt8} {E : X → UInt64} {e : S → UInt64} {skip : Nat}
    (hskip : skip < 2 ^ 31)
    (hp : Seg pre (fun m m1 => m1.reg = upd m.reg 0 (E m) ∧ m1.mem = m.mem))
    (hs : ∀ s, step s o = check s (e s)) (hE : ∀ s m, VRep kvr s m → E m = e s)
    {code rest : List UInt8} {base a : Nat} (hb : base ≤ a)
    (hd : code.drop (a - base) = checkT pre 0 skip g ++ rest) :
    CheckFrom o kvr code base a (a + (pre.length + 9)) (a + (pre.length + 9) + skip) := by
  intro m s hm hrep
  have H := reach_check (r := 0) (by decide) hskip hp hb hd hm
  have key : ∀ m1 m' : X, m1.reg = upd m.reg 0 (E m) → m1.mem = m.mem → m'.reg = m1.reg → m'.mem = m1.mem →
      slt (m1.reg 0) (m1.reg 14) = slt (e s) (s.reg 18) ∧ VRep kvr s.clobber m' ∧ Frame m m' := by
    intro m1 m' r1 e1 r2 e2
    have ⟨a, b⟩ := kvr_of_reg0 hrep (r2.trans r1) (e2.trans e1)
    refine ⟨?_, a, b⟩
    rw [r1, upd_eq, upd_ne (by decide), hE s m hrep, ← hrep 18 (by decide) rfl]; rfl
  constructor <;> intro s' hst <;> rw [hs] at hst
  · obtain ⟨hl, rfl⟩ := check_next hst
    refine H.mono ?_
    rintro m' ⟨m1, ⟨r1, e1⟩, r2, e2, hrip⟩
    obtain ⟨q, A, B⟩ := key m1 m' r1 e1 r2 e2
    rw [q, hl] at hrip
    exact ⟨hrip, A, flags_clobber _ _, B⟩
  · obtain ⟨hl, rfl⟩ := check_gc hst
    refine H.mono ?_
    rintro m' ⟨m1, ⟨r1, e1⟩, r2, e2, hrip⟩
    obtain ⟨q, A, B⟩ := key m1 m' r1 e1 r2 e2
    rw [q, hl] at hrip
    exact ⟨hrip, A, flags_clobber _ _, B⟩

/-! ## `gc-check` -/

theorem emit_gcCheck : emit .gcCheck = gcCheckT (eCallTo 0x100) := rfl

/-- Every register but the flags survives. -/
theorem gcCheck_impl {g rest code : List UInt8} {base a : Nat} (hb : base ≤ a)
    (hd : code.drop (a - base) = gcCheckT g ++ rest) :
    CheckFrom .gcCheck (fun _ => false) code base a (a + 9) (a + 14) := by
  intro m s hm hrep
  have H := reach_check (r := 12) (by decide) (by decide) Seg.nil hb hd hm
  have hv : slt (m.reg 12) (m.reg 14) = slt (s.reg 17) (s.reg 18) := by
    rw [← hrep 17 (by decide) rfl, ← hrep 18 (by decide) rfl]; rfl
  have key : ∀ m' : X, m'.reg = m.reg → m'.mem = m.mem → VRep (fun _ => false) s.clobber m' ∧ Frame m m' := by
    intro m' r e
    refine ⟨fun v hv hk => ?_, by rw [r], by rw [r], by rw [r], fun x _ _ => by rw [e]⟩
    have : vget m' v = vget m v := by unfold vget vslot; rw [r, e]
    rw [this]; exact hrep v hv hk
  constructor <;> intro s' hst
  · obtain ⟨hl, rfl⟩ := check_next (e := s.reg 17) hst
    refine H.mono ?_
    rintro m' ⟨m1, rfl, r2, e2, hrip⟩
    rw [hv, hl] at hrip
    obtain ⟨A, B⟩ := key m' r2 e2
    exact ⟨hrip, A, flags_clobber _ _, B⟩
  · obtain ⟨hl, rfl⟩ := check_gc (e := s.reg 17) hst
    refine H.mono ?_
    rintro m' ⟨m1, rfl, r2, e2, hrip⟩
    rw [hv, hl] at hrip
    obtain ⟨A, B⟩ := key m' r2 e2
    exact ⟨hrip, A, flags_clobber _ _, B⟩

/-! ## `gc-check-n`, `gc-check-r` with the count not in VR -/

theorem checkT_length (pre g : List UInt8) (r s : Nat) : (checkT pre r s g).length = pre.length + 9 + g.length := by
  simp only [checkT, List.length_append, eAlu_length, eJccTo_length]

/-- One check, or two. -/
theorem checks_rax {o : Op} {pre g : List UInt8} {ge : Option (List UInt8)} {E : X → UInt64} {e : S → UInt64}
    (hg : g.length = 5) (hge : ∀ c, ge = some c → c.length = 5) (hlen : pre.length < 2 ^ 20)
    (hp : Seg pre (fun m m1 => m1.reg = upd m.reg 0 (E m) ∧ m1.mem = m.mem))
    (hs : ∀ s, step s o = check s (e s)) (hE : ∀ s m, VRep kvr s m → E m = e s)
    {code rest : List UInt8} {base a : Nat} (hb : base ≤ a)
    (hd : code.drop (a - base) = checksT pre g ge ++ rest) :
    CheckFrom o kvr code base a (a + (pre.length + 9)) (a + (checksT pre g ge).length) ∧
    (ge ≠ none → CheckFrom o kvr code base (a + (pre.length + 9) + 5)
      (a + (pre.length + 9) + 5 + (pre.length + 9)) (a + (checksT pre g ge).length)) := by
  cases ge with
  | none =>
    refine ⟨?_, fun h => absurd rfl h⟩
    have := check_rax (by decide) hp hs hE hb hd
    rwa [show a + (checksT pre g none).length = a + (pre.length + 9) + 5 by
      show a + (checkT pre 0 5 g).length = _; rw [checkT_length, hg]; omega]
  | some c =>
    have hc := hge c rfl
    have hfin : a + (checksT pre g (some c)).length = a + (pre.length + 9) + 5 + (pre.length + 9) + 5 := by
      show a + (checkT _ _ _ _ ++ checkT _ _ _ _).length = _
      rw [List.length_append, checkT_length, checkT_length, hg, hc]; omega
    simp only [checksT, List.append_assoc] at hd
    rw [hfin]
    constructor
    · have := check_rax (skip := 5 + (pre.length + 9) + 5) (by omega) hp hs hE hb hd
      rwa [show a + (pre.length + 9) + (5 + (pre.length + 9) + 5) = a + (pre.length + 9) + 5 + (pre.length + 9) + 5 by omega] at this
    · intro _
      have d2 := drop_at hb hd
      rw [checkT_length, hg, show a + (pre.length + 9 + 5) = a + (pre.length + 9) + 5 by omega] at d2
      exact check_rax (by decide) hp hs hE (by omega) d2

/-- The translator's templates are instances (the calls' offsets are `gen/templates.lisp`'s). -/
theorem emit_gcCheckN (n : Nat) : emit (.gcCheckN n false) = gcCheckNT n (eCallTo 0x100) none ∧
    emit (.gcCheckN n true) =
      gcCheckNT n (eCallTo ((eLea 0 12 n).length + 9 + 5 + 0x100 : Nat)) (some (eCallTo 0x200)) :=
  ⟨rfl, rfl⟩

theorem memEnc_length (r b : Nat) (off : Int) : (memEnc r b off).length ≤ 6 := by
  unfold memEnc; simp only []
  split
  · split
    · simp
    · split <;> simp
  · split <;> split <;> simp [le32_length]

theorem gcCheckN_impl {n : Nat} {ex : Bool} (h0 : 0 < n) (hn : n < 2 ^ 31) {g : List UInt8}
    {ge : Option (List UInt8)} (hg : g.length = 5) (hge : ∀ c, ge = some c → c.length = 5)
    {code rest : List UInt8} {base a : Nat} (hb : base ≤ a)
    (hd : code.drop (a - base) = gcCheckNT n g ge ++ rest) :
    let p := (eLea 0 12 n).length + 9
    let fin := a + (gcCheckNT n g ge).length
    CheckFrom (.gcCheckN n ex) kvr code base a (a + p) fin ∧
    (ge ≠ none → CheckFrom (.gcCheckN n ex) kvr code base (a + p + 5) (a + p + 5 + p) fin) :=
  checks_rax (E := fun m => m.reg 12 + UInt64.ofNat n) (e := fun s => s.reg 17 + UInt64.ofNat n) hg hge
    (by
      have := memEnc_length 0 12 n
      simp only [eLea, List.length_append, List.length_cons, List.length_nil]; omega)
    (seg_leaN (by decide) (by decide) h0 hn) (fun _ => rfl)
    (fun s m h => by show _ = s.reg 17 + _; rw [← h 17 (by decide) rfl]; rfl) hb hd

/-- The arithmetic of `gc-check-r`, from the count in RAX. -/
theorem seg_checkEnd (kind : Nat) : Seg ((if kind = 0 then eShImm 4 0 3 else eShImm 7 0 1) ++ eAluImm 0 0x05 0 32 ++
    eAlu 0x01 0 12) (fun m m1 => m1.reg = upd m.reg 0 (checkEnd (m.reg 12) (m.reg 0) kind) ∧ m1.mem = m.mem) := by
  have s1 : Seg (if kind = 0 then eShImm 4 0 3 else eShImm 7 0 1) (fun m m' =>
      m'.reg = upd m.reg 0 (if kind = 0 then m.reg 0 <<< 3 else sarW (m.reg 0) 1) ∧ m'.mem = m.mem) := by
    split
    · refine (seg_shImm .shl (d := 0) (by decide) (n := 3) (by decide)).mono ?_
      rintro m m' ⟨r, e⟩
      refine ⟨?_, e⟩
      rw [r]; show upd _ _ (_ <<< ((UInt8.ofNat 3).toUInt64 &&& 63)) = _
      rw [show (UInt8.ofNat 3).toUInt64 &&& 63 = 3 from by decide]
    · refine (seg_shImm .sar (d := 0) (by decide) (n := 1) (by decide)).mono ?_
      rintro m m' ⟨r, e⟩
      exact ⟨by rw [r, sar1], e⟩
  refine ((s1.seq (seg_aluImm (op := .add) (by decide) (r := 0) (by decide) (imm := 32) (by decide) (by decide))).seq
    (seg_alu (op := .add) (by decide) (d := 0) (s := 12) (by decide) (by decide))).mono ?_
  rintro m m3 ⟨m2, ⟨m1, ⟨r1, e1⟩, r2, e2⟩, h3⟩
  refine ⟨?_, by rw [h3]; show m2.mem = _; rw [e2, e1]⟩
  rw [h3]; show upd m2.reg 0 (m2.reg 0 + m2.reg 12) = _
  rw [r2, r1, upd_eq, upd_upd, upd_eq, upd_ne (by decide), upd_upd]; rfl

theorem seg_checkEndT {r kind : Nat} (hr0 : phys r ≠ some 0) : Seg (checkEndT r kind) (fun m m1 =>
    m1.reg = upd m.reg 0 (checkEnd (m.reg 12) (vget m r) kind) ∧ m1.mem = m.mem) := by
  unfold checkEndT
  rw [if_neg hr0, List.append_assoc, List.append_assoc]
  refine ((seg_movRax (v := r)).seq ((seg_checkEnd kind).cast (by rw [List.append_assoc]))).mono ?_
  rintro m m2 ⟨m1, ⟨r1, e1, -⟩, r2, e2⟩
  exact ⟨by rw [r2, r1, upd_upd, upd_eq, upd_ne (by decide)], e2.trans e1⟩

/-- The same with the count on the stack. -/
theorem seg_checkEndT0 {r kind : Nat} (hr0 : phys r = some 0) : Seg (checkEndT r kind) (fun m m1 =>
    m1.reg = upd m.reg 0 (checkEnd (m.reg 12) (read64 m.mem (m.reg 4)) kind) ∧ m1.mem = m.mem) := by
  unfold checkEndT
  rw [if_pos hr0, List.append_assoc, List.append_assoc]
  refine ((seg_loadM (d := 0) (base := 4) (off := 0) (by decide) (by decide) (by decide) (by decide)).seq
    ((seg_checkEnd kind).cast (by rw [List.append_assoc]))).mono ?_
  rintro m m2 ⟨m1, h1, r2, e2⟩
  have r1 : m1.reg = upd m.reg 0 (read64 m.mem (m.reg 4)) := by
    rw [h1]; show upd _ _ (read64 _ (_ + wOfInt 0)) = _
    rw [show wOfInt 0 = 0 from by decide, UInt64.add_zero]
  exact ⟨by rw [r2, r1, upd_upd, upd_eq, upd_ne (by decide)], by rw [e2, h1]⟩

theorem checkEndT_length (r kind : Nat) : (checkEndT r kind).length < 2 ^ 20 := by
  have h1 : (if phys r = some 0 then eLoadM 0 4 0 else movRax r).length ≤ 10 := by
    split
    · decide
    · unfold movRax; split <;> simp [eMovRR, eLoad]
  have h2 : (if kind = 0 then eShImm 4 0 3 else eShImm 7 0 1).length ≤ 4 := by split <;> decide
  have h3 : (eAluImm 0 0x05 0 32).length = 4 := by decide
  simp only [checkEndT, List.length_append, eAlu_length, h3]; omega

theorem gcCheckR_impl {r kind : Nat} {ex : Bool} (hr : okReg r) (hr16 : r ≠ 16) {g : List UInt8}
    {ge : Option (List UInt8)} (hg : g.length = 5) (hge : ∀ c, ge = some c → c.length = 5)
    {code rest : List UInt8} {base a : Nat} (hb : base ≤ a)
    (hd : code.drop (a - base) = gcCheckRT r kind g ge ++ rest) :
    let p := (checkEndT r kind).length + 9
    let fin := a + (gcCheckRT r kind g ge).length
    CheckFrom (.gcCheckR r kind ex) kvr code base a (a + p) fin ∧
    (ge ≠ none → CheckFrom (.gcCheckR r kind ex) kvr code base (a + p + 5) (a + p + 5 + p) fin) := by
  have hr0 : phys r ≠ some 0 := fun h => hr16 (phys_zero h)
  have hT : gcCheckRT r kind g ge = checksT (checkEndT r kind) g ge := by
    unfold gcCheckRT; rw [if_neg hr0, if_neg hr0, List.nil_append, List.append_nil]
  rw [hT] at hd ⊢
  exact checks_rax (E := fun m => checkEnd (m.reg 12) (vget m r) kind)
    (e := fun s => checkEnd (s.reg 17) (s.reg r) kind) hg hge (checkEndT_length r kind) (seg_checkEndT hr0)
    (fun _ => rfl) (fun s m h => by
      show _ = checkEnd (s.reg 17) (s.reg r) kind
      rw [← h 17 (by decide) rfl, ← h r hr (by simp [kvr, hr16])]; rfl) hb hd

/-! ## `gc-check-r` with the count in VR

It is pushed before the check and popped after it, so VR survives a check that goes on; the
collector is called with the count pushed. -/

/-- From the second check's start: the count is the word at RSP. -/
def CheckFromPushed (r : Nat) (o : Op) (code : List UInt8) (base start call fin : Nat) : Prop :=
  ∀ (m : X) (s : S), m.rip = start → VRep kvr s m → read64 m.mem (m.reg 4) = s.reg r →
    (∀ s', step s o = .next s' → Reaches code base (fun m' => m'.rip = fin ∧ VRep (fun _ => false) s' m' ∧
      FlagsOk s' m' ∧ m'.reg = upd (upd m.reg 4 (m.reg 4 + 8)) 0 (s.reg r) ∧ m'.mem = m.mem) m) ∧
    (∀ s', step s o = .gc s' → Reaches code base (fun m' => m'.rip = call ∧ VRep kvr s' m' ∧
      FlagsOk s' m' ∧ (∃ w, m'.reg = upd m.reg 0 w) ∧ m'.mem = m.mem) m)

theorem check_pushed {kind : Nat} {ex : Bool} {g : List UInt8} {skip : Nat} (hskip : skip < 2 ^ 31)
    {code rest rest2 : List UInt8} {base a : Nat} (hb : base ≤ a)
    (hd : code.drop (a - base) = checkT (checkEndT 16 kind) 0 skip g ++ rest)
    (hpop : code.drop (a + ((checkEndT 16 kind).length + 9) + skip - base) = ePop 0 ++ rest2) :
    CheckFromPushed 16 (.gcCheckR 16 kind ex) code base a (a + ((checkEndT 16 kind).length + 9))
      (a + ((checkEndT 16 kind).length + 9) + skip + 1) := by
  intro m s hm hrep hcnt
  have H := reach_check (r := 0) (by decide) hskip (seg_checkEndT0 (r := 16) (kind := kind) rfl) hb hd hm
  have hs : ∀ s, step s (.gcCheckR 16 kind ex) = check s (checkEnd (s.reg 17) (s.reg 16) kind) := fun _ => rfl
  have hv : ∀ m1 : X, m1.reg = upd m.reg 0 (checkEnd (m.reg 12) (read64 m.mem (m.reg 4)) kind) →
      slt (m1.reg 0) (m1.reg 14) = slt (checkEnd (s.reg 17) (s.reg 16) kind) (s.reg 18) := by
    intro m1 r1
    rw [r1, upd_eq, upd_ne (by decide), hcnt, ← hrep 18 (by decide) rfl, ← hrep 17 (by decide) rfl]; rfl
  constructor <;> intro s' hst <;> rw [hs] at hst
  · obtain ⟨hl, rfl⟩ := check_next hst
    refine H.trans ?_
    rintro m2 ⟨m1, ⟨r1, e1⟩, r2, e2, hrip⟩
    rw [hv m1 r1, hl] at hrip
    simp only [↓reduceIte] at hrip
    refine (seg_pop (r := 0) (by decide) (by decide) code rest2 base _ (by omega) hpop m2 hrip).mono ?_
    rintro m3 ⟨r3, h3⟩
    have g3 : m3.reg = upd (upd m.reg 4 (m.reg 4 + 8)) 0 (s.reg 16) := by
      rw [h3]; show upd (upd m2.reg 4 (m2.reg 4 + 8)) 0 (read64 m2.mem (m2.reg 4)) = _
      rw [r2, e2, e1, r1, upd_ne (by decide : 4 ≠ 0), hcnt]
      funext q
      by_cases q0 : q = 0
      · subst q0; rw [upd_eq, upd_eq]
      rw [upd_ne q0, upd_ne q0]
      by_cases q4 : q = 4
      · subst q4; rw [upd_eq, upd_eq]
      rw [upd_ne q4, upd_ne q4, upd_ne q0]
    have e3 : m3.mem = m.mem := by rw [h3]; show m2.mem = _; rw [e2, e1]
    refine ⟨r3, fun v hv _ => ?_, flags_clobber _ _, g3, e3⟩
    by_cases v16 : v = 16
    · subst v16; rw [vget_phys (show phys 16 = some 0 from rfl), g3, upd_eq]; rfl
    have := hrep v hv (by simp [kvr, v16])
    show _ = s.reg v
    rw [← this]
    cases hp : phys v with
    | some p =>
      have p0 : p ≠ 0 := fun h => v16 (phys_zero (by rw [hp, h]))
      rw [vget_phys hp, vget_phys hp, g3, upd_ne p0, upd_ne (phys_ne hp).1]
    | none =>
      rw [vget_spill hp, vget_spill hp]; unfold vslot
      rw [g3, upd_ne (by decide), upd_ne (by decide), e3]
  · obtain ⟨hl, rfl⟩ := check_gc hst
    refine H.mono ?_
    rintro m2 ⟨m1, ⟨r1, e1⟩, r2, e2, hrip⟩
    rw [hv m1 r1, hl] at hrip
    exact ⟨hrip, (kvr_of_reg0 hrep (r2.trans r1) (e2.trans e1)).1, flags_clobber _ _, ⟨_, r2.trans r1⟩, e2.trans e1⟩

theorem gcCheckR_vr {kind : Nat} {ex : Bool} {g : List UInt8} {ge : Option (List UInt8)} (hg : g.length = 5)
    (hge : ∀ c, ge = some c → c.length = 5) {code rest : List UInt8} {base a : Nat} (hb : base ≤ a)
    (hd : code.drop (a - base) = gcCheckRT 16 kind g ge ++ rest) :
    let p := 1 + ((checkEndT 16 kind).length + 9)
    let fin := a + (gcCheckRT 16 kind g ge).length
    -- from the start
    (∀ m s, m.rip = a → Rep s m → StackOk m →
      (∀ s', step s (.gcCheckR 16 kind ex) = .next s' → Reaches code base (fun m' =>
        m'.rip = fin ∧ VRep (fun _ => false) s' m' ∧ FlagsOk s' m' ∧ Frame m m') m) ∧
      (∀ s', step s (.gcCheckR 16 kind ex) = .gc s' → Reaches code base (fun m' =>
        m'.rip = a + p ∧ VRep kvr s' m' ∧ FlagsOk s' m' ∧ (∃ w, m'.reg = upd (upd m.reg 4 (m.reg 4 - 8)) 0 w) ∧
        m'.mem = write64 m.mem (m.reg 4 - 8) (s.reg 16)) m)) ∧
    -- from the return of the first call
    (ge ≠ none → CheckFromPushed 16 (.gcCheckR 16 kind ex) code base (a + p + 5)
      (a + p + 5 + ((checkEndT 16 kind).length + 9)) fin) := by
  intro p fin
  have hlen := checkEndT_length 16 kind
  have l1 : (ePush 0).length = 1 := rfl
  have hT : gcCheckRT 16 kind g ge = ePush 0 ++ checksT (checkEndT 16 kind) g ge ++ ePop 0 := rfl
  have hfin : fin = a + 1 + (checksT (checkEndT 16 kind) g ge).length + 1 := by
    show a + (gcCheckRT _ _ _ _).length = _
    rw [hT, List.length_append, List.length_append, l1, show (ePop 0).length = 1 from rfl]; omega
  rw [hT, List.append_assoc, List.append_assoc] at hd
  have d1 := drop_at hb hd
  rw [l1] at d1
  -- the checks, from `a + 1`
  have C : CheckFromPushed 16 (.gcCheckR 16 kind ex) code base (a + 1) (a + p) fin ∧
      (ge ≠ none → CheckFromPushed 16 (.gcCheckR 16 kind ex) code base (a + p + 5)
        (a + p + 5 + ((checkEndT 16 kind).length + 9)) fin) := by
    have dpop := drop_at (by omega) d1
    cases hG : ge with
    | none =>
      subst hG
      have L : (checksT (checkEndT 16 kind) g none).length = (checkEndT 16 kind).length + 9 + 5 := by
        show (checkT _ _ _ _).length = _; rw [checkT_length, hg]
      rw [L] at dpop hfin
      refine ⟨?_, fun h => absurd rfl h⟩
      have := check_pushed (ex := ex) (skip := 5) (by decide) (by omega) d1
        (by rw [show a + 1 + ((checkEndT 16 kind).length + 9) + 5 = a + 1 + ((checkEndT 16 kind).length + 9 + 5) by omega]; exact dpop)
      rwa [show a + 1 + ((checkEndT 16 kind).length + 9) + 5 + 1 = fin by omega,
        show a + 1 + ((checkEndT 16 kind).length + 9) = a + p by omega] at this
    | some c =>
      subst hG
      have hc := hge c rfl
      have L : (checksT (checkEndT 16 kind) g (some c)).length =
          ((checkEndT 16 kind).length + 9 + 5) + ((checkEndT 16 kind).length + 9 + 5) := by
        show (checkT _ _ _ _ ++ checkT _ _ _ _).length = _
        rw [List.length_append, checkT_length, checkT_length, hg, hc]
      rw [L] at dpop hfin
      simp only [checksT, List.append_assoc] at d1
      have d2 := drop_at (by omega) d1
      rw [checkT_length, hg] at d2
      constructor
      · have := check_pushed (ex := ex) (skip := 5 + ((checkEndT 16 kind).length + 9) + 5) (by omega) (by omega) d1
          (by rw [show a + 1 + ((checkEndT 16 kind).length + 9) + (5 + ((checkEndT 16 kind).length + 9) + 5) =
            a + 1 + (((checkEndT 16 kind).length + 9 + 5) + ((checkEndT 16 kind).length + 9 + 5)) by omega]; exact dpop)
        rwa [show a + 1 + ((checkEndT 16 kind).length + 9) + (5 + ((checkEndT 16 kind).length + 9) + 5) + 1 = fin by omega,
          show a + 1 + ((checkEndT 16 kind).length + 9) = a + p by omega] at this
      · intro _
        have := check_pushed (ex := ex) (skip := 5) (by decide) (by omega) d2
          (by rw [show a + 1 + ((checkEndT 16 kind).length + 9 + 5) + ((checkEndT 16 kind).length + 9) + 5 =
            a + 1 + (((checkEndT 16 kind).length + 9 + 5) + ((checkEndT 16 kind).length + 9 + 5)) by omega]; exact dpop)
        rwa [show a + 1 + ((checkEndT 16 kind).length + 9 + 5) + ((checkEndT 16 kind).length + 9) + 5 + 1 = fin by omega,
          show a + 1 + ((checkEndT 16 kind).length + 9 + 5) = a + p + 5 by omega] at this
  refine ⟨fun m s hm hrep hso => ?_, C.2⟩
  have P := seg_push (r := 0) (by decide) code _ base a hb hd m hm
  -- after the push
  have aft : ∀ m1 : X, m1 = { m with rip := m1.rip, reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (m.reg 0) } →
      VRep kvr s m1 ∧ read64 m1.mem (m1.reg 4) = s.reg 16 := by
    intro m1 h
    have r1 : m1.reg = upd m.reg 4 (m.reg 4 - 8) := by rw [h]
    have e1 : m1.mem = write64 m.mem (m.reg 4 - 8) (m.reg 0) := by rw [h]
    refine ⟨fun v hv _ => ?_, ?_⟩
    · rw [← hrep.1 v hv rfl]
      exact vget_junk hso (by rw [r1, upd_ne (by decide)]) (by rw [e1]; exact junk1 m _) hv
        fun q hq => by rw [r1, upd_ne (phys_ne hq).1]
    · rw [r1, e1, upd_eq, read64_write64, ← hrep.1 16 (by decide) rfl]; rfl
  have h16 : m.reg 0 = s.reg 16 := by rw [← hrep.1 16 (by decide) rfl]; rfl
  constructor <;> intro s' hst
  · refine P.trans ?_
    rintro m1 ⟨r1, h1⟩
    obtain ⟨A, B⟩ := aft m1 h1
    refine ((C.1 m1 s r1 A B).1 s' hst).mono ?_
    rintro m2 ⟨r2, V, F, g2, e2⟩
    have g2' : m2.reg = m.reg := by
      rw [g2, h1]; show upd (upd (upd m.reg 4 (m.reg 4 - 8)) 4 (upd m.reg 4 (m.reg 4 - 8) 4 + 8)) 0 (s.reg 16) = _
      rw [upd_eq, upd_upd, UInt64.sub_add_cancel, upd_self, ← h16, upd_self]
    refine ⟨r2, V, F, by rw [g2'], by rw [g2'], by rw [g2'], fun x _ hx => ?_⟩
    rw [e2, h1]; exact write64_other _ _ _ x (push_room _ _ hx)
  · refine P.trans ?_
    rintro m1 ⟨r1, h1⟩
    obtain ⟨A, B⟩ := aft m1 h1
    refine ((C.1 m1 s r1 A B).2 s' hst).mono ?_
    rintro m2 ⟨r2, V, F, ⟨w, g2⟩, e2⟩
    exact ⟨r2, V, F, ⟨w, by rw [g2, h1]⟩, by rw [e2, h1, h16]⟩

/-! ## A check that goes on leaves room

`VA + size < VL` for the allocation that follows, when the sum the check computes is below
2^63.  For the run-time sizes that is a condition on the count: the check does not reject a
count that wraps (`count * 8` is taken mod 2^64), so the front end must. -/

theorem slt_room {e l : UInt64} (h : slt e l = true) (he : e.toNat < 2 ^ 63) : e.toNat < l.toNat := by
  rw [slt_toNat] at h
  simp only [decide_eq_true_eq] at h
  have := toNat_lt64 l
  split at h <;> split at h <;> omega

theorem gcCheck_room {s s' : S} (h : step s .gcCheck = .next s') (hv : (s.reg 17).toNat < 2 ^ 63) :
    (s.reg 17).toNat < (s.reg 18).toNat := slt_room (check_next (e := s.reg 17) h).1 hv

/-- `:gc-check-n` with `%alloc-obj-bytes n` covers `:alloc-obj` of `n` slots. -/
theorem gcCheckN_room {s s' : S} {n : Nat} {ex : Bool} (h : step s (.gcCheckN (8 * objWords n + 8) ex) = .next s')
    (hv : (s.reg 17).toNat + (8 * objWords n + 8) < 2 ^ 63) :
    (s.reg 17).toNat + (8 * objWords n + 8) < (s.reg 18).toNat := by
  have e : (s.reg 17 + UInt64.ofNat (8 * objWords n + 8)).toNat = (s.reg 17).toNat + (8 * objWords n + 8) := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
  have := slt_room (check_next (e := s.reg 17 + UInt64.ofNat (8 * objWords n + 8)) h).1 (by rw [e]; exact hv)
  rwa [e] at this

/-- The kind `fuse-gc-checks` gives each allocator. -/
def Vec.checkKind : Vec → Nat
  | .u8 => 1 | _ => 0

theorem sarW_half {w : UInt64} (h : (sarW w 1).toNat < 2 ^ 62) : (sarW w 1).toNat = w.toNat / 2 := by
  have a := ival_sar1 w
  rw [ival_eq, ival_eq, if_pos (by omega)] at a
  have := toNat_lt64 w
  split at a <;> omega

theorem gcCheckR_room {s s' : S} {k : Vec} {r : Nat} {ex : Bool}
    (h : step s (.gcCheckR r k.checkKind ex) = .next s')
    (hv : (s.reg 17).toNat + 16 * k.count (s.reg r) + 40 < 2 ^ 63) :
    (s.reg 17).toNat + k.bytes (k.count (s.reg r)) < (s.reg 18).toNat := by
  have h1 := (check_next (e := checkEnd (s.reg 17) (s.reg r) k.checkKind) h).1
  have shl3 : ∀ w : UInt64, w.toNat * 8 < 2 ^ 64 → (w <<< 3).toNat = w.toNat * 8 := fun w hw => by
    rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq]; omega
  have lo : k.bytes (k.count (s.reg r)) ≤ (checkEnd (s.reg 17) (s.reg r) k.checkKind).toNat - (s.reg 17).toNat ∧
      (checkEnd (s.reg 17) (s.reg r) k.checkKind).toNat < 2 ^ 63 ∧
      (s.reg 17).toNat ≤ (checkEnd (s.reg 17) (s.reg r) k.checkKind).toNat := by
    cases k <;> simp only [Vec.count, Vec.tagged, Bool.false_eq_true, ↓reduceIte] at hv <;>
      simp only [Vec.count, Vec.tagged, Bool.false_eq_true, ↓reduceIte, Vec.checkKind, Vec.bytes, Vec.esize, checkEnd,
        UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow, (by decide : ¬ (1 : Nat) = 0)]
    · rw [shl3 _ (by omega)]; omega
    · rw [shl3 _ (by omega)]; omega
    · omega
    · have := sarW_half (w := s.reg r) (by omega)
      rw [shl3 _ (by omega)]; omega
  have := slt_room h1 lo.2.1
  omega

end Mvmproof
