import Mvmproof.Program
import Mvmproof.Proofs.Vec
import Mvmproof.Proofs.Unary
import Mvmproof.Proofs.Bitmap

/-!
# The window words' templates

`:set-nargs` and `:set-mv-count` are one `fs:` store each; `:get-nargs` is an `fs:` load into
EAX, `shl rax, 1`, and the move to the destination.  The window's bytes are the program's
(`Runs.tls` asks it), so outside the stack: the stores leave the frame alone.
-/
namespace Mvmproof
variable [Gca]

section
variable {c : Ctx} {k : Nat → Bool} {A : Act} {m m' : X}

theorem FlagsOk.clob (s : S) (m : X) : FlagsOk s.clobber m :=
  ⟨fun _ h => (by simp [S.clobber] at h), fun _ h => (by simp [S.clobber] at h)⟩

/-- RAX gets anything and the flags change: VR is lost, the flags forgotten. -/
theorem ARep.raxF {w : UInt64} (h : ARep c k A m) (hr : m'.reg = upd m.reg 0 w) (hm : m'.mem = m.mem) :
    ARep c (fun v => k v || v == 16) { A with s := A.s.clobber } m' :=
  h.regw (s' := A.s.clobber) (by decide) hr hm (vrep_clob h.regs rfl hr hm) (FlagsOk.clob _ _) rfl

/-- The register of vreg `d` gets `w`, and the flags change. -/
theorem ARep.setRegF {d p : Nat} {w : UInt64} (h : ARep c k A m) (hp : phys d = some p)
    (hr : m'.reg = upd m.reg p w) (hm : m'.mem = m.mem) :
    ARep c (fun v => k v && v != d) { A with s := (A.s.set d w).clobber } m' := by
  refine h.regw (phys_ne hp) hr hm (fun v hv hk => ?_) (FlagsOk.clob _ _) rfl
  simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hk
  rw [vget_of_reg (phys_ne hp).2.1 hr hm v]
  simp only [S.clobber, S.set, upd]
  by_cases hvd : v = d
  · subst hvd; simp [hp]
  · have : phys v ≠ some p := fun h' => hvd (phys_inj h' hp)
    simp only [this, hvd, ↓reduceIte]; exact h.regs v hv (hk.resolve_right hvd)

/-- A write of the program's bytes misses the stack. -/
theorem writeN_stack {M : Nat → UInt8} {a v : UInt64} {n : Nat} (hO : ∀ i : Nat, i < n → c.O (a + i.toUInt64))
    {x : UInt64} (hx1 : c.lo ≤ x.toNat) (hx2 : x.toNat < c.hi) : writeN M a v n x.toNat = M x.toNat :=
  writeN_other _ _ _ _ x (outside fun i hi e => by have := (hO i hi).1; rw [e] at this; omega)

/-- A write of the program's bytes misses the tables. -/
theorem writeN_T {M : Nat → UInt8} {a v : UInt64} {n : Nat} (hO : ∀ i : Nat, i < n → c.O (a + i.toUInt64))
    {x : UInt64} (hx : c.T x) : writeN M a v n x.toNat = M x.toNat :=
  writeN_other _ _ _ _ x (outside fun i hi e => by have := (hO i hi).2; rw [e] at this; exact this hx)

/-- A store of `n` of the program's bytes at `a`: the spec's memory gets the same store. -/
theorem ARep.window {a v : UInt64} {n : Nat} (h : ARep c k A m) (hO : ∀ i : Nat, i < n → c.O (a + i.toUInt64))
    (hr : m'.reg = m.reg) (hf : Fl m' = Fl m) (hm : m'.mem = writeN m.mem a v n) :
    ARep c k { A with s := { A.s with mem := writeN A.s.mem a v n } } m' := by
  have hl := h.low
  simp only [Fl, Prod.mk.injEq] at hf
  -- the spilled vregs read the same
  have hv : ∀ v, okReg v → vget m' v = vget m v := fun v hv' => by
    unfold vget
    cases hq : phys v with
    | some p => simp only; rw [hr]
    | none =>
      simp only
      have hs := phys_none hv' hq
      have e : vslot m' v = vslot m v := by unfold vslot; rw [hr]
      rw [e, hm]
      refine read64_agree fun i hi => ?_
      have := h.slotIn hs hi
      exact writeN_stack hO (by omega) this.2
  have F := h.finish (m' := m') (ds := []) (k := fun _ => false)
    (s' := { A.s with mem := writeN A.s.mem a v n }) (s0' := full { A.s with mem := writeN A.s.mem a v n } m')
    ⟨fun u hu hk => by show vget m' u = _; rw [hv u hu]; exact h.regs u hu (kdef0 hk), fun x hx => by
      show m'.mem x.toNat = _; rw [hm]; simp only [writeN]; split
      · rfl
      · exact h.heap x hx.1 hx.2, rfl, rfl⟩
    (fun _ _ _ => rfl) (h.flags.same rfl rfl hf.1 hf.2.1 hf.2.2.2) (by rw [hr]) (by rw [hr]) (by rw [hr]) (fun _ _ => rfl)
    (fun x hx => by rw [hm]; exact writeN_stack hO (by have := hx.1; omega) hx.2.1)
    (fun x hx => by rw [hm]; exact writeN_T hO hx.1)
  exact F.mono fun u _ hu => by simpa [kdef] using hu
end

theorem readZ_congr {M M' : Nat → UInt8} {a : UInt64} {w : Nat}
    (h : ∀ i : Nat, i < w → M (a + i.toUInt64).toNat = M' (a + i.toUInt64).toNat) : readZ M a w = readZ M' a w := by
  unfold readZ
  have : ∀ l : List Nat, (∀ i ∈ l, i < w) →
      l.foldr (fun i acc => (M (a + i.toUInt64).toNat).toNat + 256 * acc) 0 =
      l.foldr (fun i acc => (M' (a + i.toUInt64).toNat).toNat + 256 * acc) 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.foldr_cons]
      rw [ih fun j hj => hl j (List.mem_cons_of_mem _ hj), h i (hl i List.mem_cons_self)]
  rw [this _ fun i hi => List.mem_range.mp hi]

/-! ## The bytes -/

theorem rd32_le32n (n : Nat) (h : n < 2 ^ 32) (rest : List UInt8) :
    rd32 (le32 n ++ rest) = some (UInt32.ofNat n) := by
  rw [rd32_le32]
  have : (n : Int) % 2 ^ 32 = n := Int.emod_eq_of_lt (by omega) (by omega)
  rw [this]; rfl

theorem fetch_fs {here : Nat} {r : List UInt8} {x : Instr × Nat} (h : decodeFs r = some x) : fetch here (0x64 :: r) = some x := by
  have h1 : decodeX here (0x64 :: r) = some x := h
  exact fetch_of_decodeX rfl h1

theorem decodeFs_win {l : List UInt8} {r : Instr × Nat} (hs : segOf (decode 0 l) = none)
    (h : decodeWin l = some r) : decodeFs l = some r := by
  simp only [decodeFs, hs, h]

theorem decodeFs_seg {l : List UInt8} {r : Instr × Nat} (h : segOf (decode 0 l) = some r) :
    decodeFs l = some r := by
  simp only [decodeFs, h]

theorem sx32_small {n : Nat} (h : n < 2 ^ 31) : sx32 (UInt32.ofNat n) = UInt64.ofNat n := by
  unfold sx32
  have e : (UInt32.ofNat n).toNat = n := by rw [UInt32.toNat_ofNat']; omega
  rw [if_pos (by omega)]
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, e, UInt64.toNat_ofNat']; omega

theorem fetch_setNargs (here n : Nat) (hn : n < 256) (rest : List UInt8) :
    fetch here (emitT (.setNargs n) ++ rest) = some (.storeFs 4 nargsA (UInt64.ofNat n), 12) := by
  have e : emitT (.setNargs n) ++ rest = 0x64 :: 0xC7 :: 0x04 :: 0x25 :: (le32 0x10000150 ++ (le32 n ++ rest)) := by
    simp [emitT]
  rw [e]
  refine fetch_fs (decodeFs_win rfl ?_)
  show (rd32 (le32 0x10000150 ++ (le32 n ++ rest))).bind (fun d =>
    (rd32 ((le32 0x10000150 ++ (le32 n ++ rest)).drop 4)).map fun i => (Instr.storeFs 4 (sx32 d) i.toUInt64, 12)) = _
  rw [rd32_le32, show (le32 0x10000150 ++ (le32 n ++ rest)).drop 4 = le32 n ++ rest from rfl, rd32_le32n _ (by omega)]
  simp only [Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq, Instr.storeFs.injEq, and_true]
  refine ⟨(by decide), (by decide), ?_⟩
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, UInt32.toNat_ofNat', UInt64.toNat_ofNat']; omega

theorem fetch_setMv (here n : Nat) (hn : n < 256) (rest : List UInt8) :
    fetch here (emitT (.setMv n) ++ rest) = some (.storeFs 8 mvA (UInt64.ofNat (2 * n)), 13) := by
  have e : emitT (.setMv n) ++ rest =
      0x64 :: 0x48 :: 0xC7 :: 0x04 :: 0x25 :: (le32 0x10000090 ++ (le32 (2 * n) ++ rest)) := by
    simp [emitT]
  rw [e]
  refine fetch_fs (decodeFs_win rfl ?_)
  show (rd32 (le32 0x10000090 ++ (le32 (2 * n) ++ rest))).bind (fun d =>
    (rd32 ((le32 0x10000090 ++ (le32 (2 * n) ++ rest)).drop 4)).map fun i => (Instr.storeFs 8 (sx32 d) (sx32 i), 13)) = _
  rw [rd32_le32, show (le32 0x10000090 ++ (le32 (2 * n) ++ rest)).drop 4 = le32 (2 * n) ++ rest from rfl,
    show (2 * (n : Int)) = ((2 * n : Nat) : Int) by omega, rd32_le32n _ (by omega)]
  simp only [Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq, Instr.storeFs.injEq, and_true]
  exact ⟨(by decide), (by decide), sx32_small (by omega)⟩

theorem fetch_loadNargs (here : Nat) (rest : List UInt8) :
    fetch here (([0x64, 0xA1] ++ le64 nargsA) ++ rest) = some (.loadEaxFs nargsA, 10) := rfl

/-! ## `fs:` loads and stores -/

theorem fetch_fsMem {c : List UInt8} {i i' : Instr} (here : Nat) (rest : List UInt8)
    (hd : decode 0 (c ++ rest) = some (i, c.length)) (hs : segOf (some (i, c.length)) = some (i', c.length + 1)) :
    fetch here ((0x64 :: c) ++ rest) = some (i', (0x64 :: c).length) := by
  rw [List.cons_append, fetch_fs (decodeFs_seg (by rw [hd, hs]))]; rfl

/-- The read of a window `:load`, by width code. -/
theorem seg_loadWF {dd pa w : Nat} (hdd : dd < 16) (hpa : pa < 16) (hw : w < 4) :
    Seg (0x64 :: (match (generalizing := false) w with
      | 0 => eMovzx 0xB6 dd pa
      | 1 => eMovzx 0xB7 dd pa
      | 2 => eLoad32 dd pa
      | _ => eLoadM dd pa 0)) (fun m m' => Upd dd (readZ m.mem (m.fs + m.reg pa) (2 ^ w)) m m') := by
  match w, hw with
  | 0, _ =>
    refine Seg.oneX (i := .loadZFs 1 dd pa 0)
      (fun h r => fetch_fsMem (c := eMovzx 0xB6 dd pa) h r (by rw [eMovzx_length]; exact decode_movzx 0 r hdd hpa (.inl rfl)) rfl)
      (fun _ => ⟨_, .loadZFs⟩) (fun _ _ hx => by cases hx; rfl) fun m m' hx => ?_
    cases hx
    exact ⟨by rw [UInt64.add_zero]; try rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 1, _ =>
    refine Seg.oneX (i := .loadZFs 2 dd pa 0)
      (fun h r => fetch_fsMem (c := eMovzx 0xB7 dd pa) h r (by rw [eMovzx_length]; exact decode_movzx 0 r hdd hpa (.inr rfl)) rfl)
      (fun _ => ⟨_, .loadZFs⟩) (fun _ _ hx => by cases hx; rfl) fun m m' hx => ?_
    cases hx
    exact ⟨by rw [UInt64.add_zero]; try rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 2, _ =>
    refine Seg.oneX (i := .loadZFs 4 dd pa 0)
      (fun h r => fetch_fsMem (c := eLoad32 dd pa) h r (decode_load32 0 r hdd hpa) rfl)
      (fun _ => ⟨_, .loadZFs⟩) (fun _ _ hx => by cases hx; rfl) fun m m' hx => ?_
    cases hx
    exact ⟨by rw [UInt64.add_zero]; try rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 3, _ =>
    refine Seg.oneX (i := .loadFs dd pa (wOfInt 0))
      (fun h r => fetch_fsMem (c := eLoadM dd pa 0) h r (by rw [eLoadM_length]; exact decode_loadM 0 r hdd hpa (by decide) (by decide)) rfl)
      (fun _ => ⟨_, .loadFs⟩) (fun _ _ hx => by cases hx; rfl) fun m m' hx => ?_
    cases hx
    have e : wOfInt 0 = 0 := by decide
    exact ⟨by rw [e, UInt64.add_zero, ← readZ_8]; try rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The store of a window `:store`, by width code: `StR` with the FS base for the offset. -/
theorem seg_storeWF {pa ps w : Nat} (hpa : pa < 16) (hps : ps < 16) (hw : w < 4) :
    Seg (0x64 :: eStoreN w pa ps) (fun m m' => StR pa m.fs ps (2 ^ w) m m') := by
  match w, hw with
  | 0, _ =>
    refine Seg.oneX (i := .storeNFs 1 pa 0 ps) (fun h r => fetch_fsMem h r (decode_store8 0 r hpa hps) rfl)
      (fun _ => ⟨_, .storeNFs⟩) (fun _ _ hx => by cases hx; rfl) fun m m' hx => ?_
    cases hx
    exact ⟨rfl, rfl, by show writeN _ (m.fs + (m.reg pa + 0)) _ _ = _; rw [UInt64.add_zero, UInt64.add_comm]; try rfl⟩
  | 1, _ =>
    refine Seg.oneX (i := .storeNFs 2 pa 0 ps) (fun h r => fetch_fsMem h r (decode_store16 0 r hpa hps) rfl)
      (fun _ => ⟨_, .storeNFs⟩) (fun _ _ hx => by cases hx; rfl) fun m m' hx => ?_
    cases hx
    exact ⟨rfl, rfl, by show writeN _ (m.fs + (m.reg pa + 0)) _ _ = _; rw [UInt64.add_zero, UInt64.add_comm]; try rfl⟩
  | 2, _ =>
    refine Seg.oneX (i := .storeNFs 4 pa 0 ps) (fun h r => fetch_fsMem h r (decode_store32 0 r hpa hps) rfl)
      (fun _ => ⟨_, .storeNFs⟩) (fun _ _ hx => by cases hx; rfl) fun m m' hx => ?_
    cases hx
    exact ⟨rfl, rfl, by show writeN _ (m.fs + (m.reg pa + 0)) _ _ = _; rw [UInt64.add_zero, UInt64.add_comm]; try rfl⟩
  | 3, _ =>
    refine Seg.oneX (i := .storeRFs pa (wOfInt 0) ps)
      (fun h r => fetch_fsMem (c := eStoreM pa ps 0) h r (by rw [eStoreM_length]; exact decode_storeM 0 r hpa hps (by decide) (by decide)) rfl)
      (fun _ => ⟨_, .storeRFs⟩) (fun _ _ hx => by cases hx; rfl) fun m m' hx => ?_
    cases hx
    have e : wOfInt 0 = 0 := by decide
    exact ⟨rfl, rfl, by show write64 _ (m.fs + (m.reg pa + wOfInt 0)) _ = _; rw [e, UInt64.add_zero, UInt64.add_comm]; try rfl⟩

section
variable {c : Ctx} {k : Nat → Bool} {A : Act} {m m' : X}

/-- `ARep.window` over `M`, `m`'s memory but for the words below RSP (a template's pushes). -/
theorem ARep.windowJ {a v : UInt64} {n : Nat} {M : Nat → UInt8} (h : ARep c k A m) (hz : c.room m 40)
    (hO : ∀ i : Nat, i < n → c.O (a + i.toUInt64)) (hr : m'.reg = m.reg) (hf : Fl m' = Fl m) (hj : Junk m M)
    (hm : m'.mem = writeN M a v n) :
    ARep c k { A with s := { A.s with mem := writeN A.s.mem a v n } } m' := by
  have hl := h.low
  have hso := h.stackOk hz
  simp only [Fl, Prod.mk.injEq] at hf
  have hv : ∀ u, okReg u → vget m' u = vget m u := fun u hu => by
    unfold vget
    cases hq : phys u with
    | some p => simp only; rw [hr]
    | none =>
      simp only
      have hs := phys_none hu hq
      have e : vslot m' u = vslot m u := by unfold vslot; rw [hr]
      rw [e, hm]
      refine read64_agree fun i hi => ?_
      have := h.slotIn hs hi
      rw [writeN_stack hO (by omega) this.2]
      exact hj _ (slot_far (hso u hs).1 (hso u hs).2 i hi)
  have F := h.finish (m' := m') (ds := []) (k := fun _ => false)
    (s' := { A.s with mem := writeN A.s.mem a v n }) (s0' := full { A.s with mem := writeN A.s.mem a v n } m')
    ⟨fun u hu hk => by show vget m' u = _; rw [hv u hu]; exact h.regs u hu (kdef0 hk), fun x hx => by
      show m'.mem x.toNat = _; rw [hm]; simp only [writeN]; split
      · rfl
      · rw [hj x (red16 (h.out hz hx.1).2)]; exact h.heap x hx.1 hx.2, rfl, rfl⟩
    (fun _ _ _ => rfl) (h.flags.same rfl rfl hf.1 hf.2.1 hf.2.2.2) (by rw [hr]) (by rw [hr]) (by rw [hr]) (fun _ _ => rfl)
    (fun x hx => by
      rw [hm, writeN_stack hO (by have := hx.1; omega) hx.2.1]; exact hj x (red16 (hx.red h hz)))
    (fun x hx => by rw [hm, writeN_T hO hx.1]; exact hj x (red16 (h.out hz hx.2.2).2))
  exact F.mono fun u _ hu => by simpa [kdef] using hu
end

/-- `seg_storeT` in the window. -/
theorem seg_storeTF {a v w : Nat} (ha : okReg a) (hv : okReg v) (hw : w < 4) :
    Seg (emitT (.store a v w)) (fun m m' => StackOk m → Readable m (vget m a + m.fs) (2 ^ w) →
      StoreOut (vget m a + m.fs) (vget m v) (2 ^ w) m m') := by
  have h13 : R16 13 := by decide
  have h0 : R16 0 := by decide
  cases hpa : phys a with
  | some pa =>
    cases hpv : phys v with
    | some ps =>
      simp only [emitT, hpa, hpv, Option.getD_some, reduceCtorEq, ↓reduceIte, List.nil_append,
        List.append_nil]
      refine (seg_storeWF (phys_lt hpa) (phys_lt hpv) hw).mono ?_
      rintro m m' ⟨rg, fl, mem⟩ _ _
      rw [vget_phys hpa, vget_phys hpv]
      exact ⟨rg, fl, _, junk0 m, mem⟩
    | none =>
      simp only [emitT, hpa, hpv, Option.getD_some, Option.getD_none, reduceCtorEq, ↓reduceIte,
        List.nil_append, List.append_nil]
      have S := seg_st1G (g := fun x => x) (x := v) (seg_storeWF (phys_lt hpa) h13 hw) h13 (by decide) (phys_ne hpa).1
        (by decide)
      refine (S.cast (by simp only [List.append_assoc])).mono ?_
      rintro m m' H hso hrd
      rw [vget_phys hpa] at hrd ⊢
      have e1 : upd m.reg 13 (vget m v) pa = m.reg pa := by rw [upd_ne (phys_ne hpa).2.2]
      obtain ⟨rg, fl, mem⟩ := H (fun _ => (hso v (phys_none hv hpv)).1)
        (by rw [e1]; exact hrd.clear8)
      rw [e1, upd_eq] at mem
      exact ⟨rg, fl, _, junk1 m _, mem⟩
  | none =>
    cases hpv : phys v with
    | some ps =>
      have key : ∀ t : Nat, t < 16 → t ≠ 4 → t ≠ ps →
          Seg (ePush t ++ loadV a t ++ (0x64 :: eStoreN w t ps) ++ ePop t) (fun m m' => StackOk m →
            Readable m (vget m a + m.fs) (2 ^ w) → StoreOut (vget m a + m.fs) (vget m v) (2 ^ w) m m') := by
        intro t ht ht4 htp
        have S := seg_st1G (g := fun x => x) (x := a) (seg_storeWF ht (phys_lt hpv) hw) ht ht4 ht4 (phys_ne hpv).1
        refine (S.cast (by simp only [List.append_assoc])).mono ?_
        rintro m m' H hso hrd
        rw [vget_phys hpv]
        have e1 : upd m.reg t (vget m a) ps = m.reg ps := by rw [upd_ne (Ne.symm htp)]
        obtain ⟨rg, fl, mem⟩ := H (fun _ => (hso a (phys_none ha hpa)).1)
          (by rw [upd_eq]; exact hrd.clear8)
        rw [e1, upd_eq] at mem
        exact ⟨rg, fl, _, junk1 m _, mem⟩
      by_cases hz : ps = 0
      · subst hz
        simp only [emitT, hpa, hpv, Option.getD_some, Option.getD_none, reduceCtorEq, ↓reduceIte,
          List.nil_append, List.append_nil]
        exact key 13 h13 (by decide) (by decide)
      · simp only [emitT, hpa, hpv, Option.getD_some, Option.getD_none, reduceCtorEq, ↓reduceIte,
          List.nil_append, List.append_nil, Option.some.injEq, hz]
        exact key 0 h0 (by decide) (Ne.symm hz)
    | none =>
      simp only [emitT, hpa, hpv, Option.getD_some, Option.getD_none, reduceCtorEq, ↓reduceIte,
        List.nil_append, List.append_nil]
      have S := seg_stDG (g := fun x => x) (a := a) (seg_storeWF h0 h13 hw) hpv (phys_none hv hpv) (phys_none ha)
      refine (S.cast (by simp only [List.append_assoc])).mono ?_
      rintro m m' H hso hrd
      have hrd' : Readable m (vget m a + m.fs) (2 ^ w) := hrd
      obtain ⟨rg, fl, mem⟩ := H hso hrd'.clear8 hrd'.clear16
      exact ⟨rg, fl, _, junk2 m _ _, mem⟩

/-! ## The CPU's words, the exchange, the fence -/

theorem fetch_gs {r p : Nat} (hp : phys r = some p) (here off : Nat) (h : off < 65536) (rest : List UInt8) :
    fetch here (([0x65, rexW p 0, 0x8B, modrm 0 p 4, 0x25] ++ le32 off) ++ rest) = some (.loadGsAbs p (UInt64.ofNat off), 9) ∧
    fetch here (([0x65, rexW p 0, 0x89, modrm 0 p 4, 0x25] ++ le32 off) ++ rest) = some (.storeGsAbs (UInt64.ofNat off) p, 9) := by
  have e1 := rd32_le32n off (by omega) rest
  have e2 := sx32_small (n := off) (by omega)
  have key : ∀ f : Nat × UInt64 → Instr × Nat, ((rd32 (le32 off ++ rest)).map fun d => (p, sx32 d)).map f = some (f (p, UInt64.ofNat off)) := fun f => by
    rw [e1]; simp only [Option.map_some, e2]
  unfold phys at hp; split at hp <;> cases hp <;> 
    exact ⟨key fun (d, a) => (.loadGsAbs d a, 9), key fun (d, a) => (.storeGsAbs a d, 9)⟩

theorem fetch_mfence (here : Nat) (rest : List UInt8) : fetch here ([0x0F, 0xAE, 0xF0] ++ rest) = some (.mfence, 3) := rfl

theorem fetch_xchgM {v b : Nat} (hb : phys v = some b ∨ b = 13) (here : Nat) (rest : List UInt8) :
    fetch here (eXchgM b 0 ++ rest) = some (.xchgM b 0 0, (eXchgM b 0).length) := by
  rcases hb with hb | rfl
  · unfold phys at hb; split at hb <;> cases hb <;> rfl
  · rfl

theorem seg_xchgM {v b : Nat} (hb : phys v = some b ∨ b = 13) : Seg (eXchgM b 0) (fun m m' =>
    m'.reg = upd m.reg 0 (read64 m.mem (m.reg b)) ∧ Fl m' = Fl m ∧ m'.mem = writeN m.mem (m.reg b) (m.reg 0) 8) :=
  Seg.oneX (fun h r => fetch_xchgM hb h r) (fun _ => ⟨_, .xchgM⟩) (fun _ _ hx => by cases hx; rfl) fun m m' hx => by
    cases hx
    have e : m.reg b + 0 = m.reg b := UInt64.add_zero _
    refine ⟨?_, rfl, ?_⟩
    · show upd _ _ (read64 _ (m.reg b + 0)) = _; rw [e]
    · show write64 _ (m.reg b + 0) _ = _; rw [e]; rfl

/-- What the exchange leaves: the old word in RAX. -/
def XOut (a v : UInt64) (m m' : X) : Prop :=
  m'.reg = upd m.reg 0 (read64 m.mem a) ∧ Fl m' = Fl m ∧ ∃ M, Junk m M ∧ m'.mem = writeN M a v 8

theorem read_clear {M : Nat → UInt8} {a b w : UInt64} (h : Clear a 8 b) : read64 (write64 M b w) a = read64 M a :=
  read64_agree fun i hi => write64_other _ _ _ _ (h i hi)

/-- The exchange at `[r13]`, R13 pushed around it. -/
theorem xchg_wrap {a : Nat} {m mB mC m' : X} {w : UInt64} (hrd : Readable m (vget m a) 8)
    (rB : mB.reg = upd (upd m.reg 4 (m.reg 4 - 8)) 13 (vget m a)) (memB : mB.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13))
    (rC : mC.reg = upd mB.reg 0 (read64 mB.mem (mB.reg 13))) (memC : mC.mem = writeN mB.mem (mB.reg 13) w 8)
    (rD : m'.reg = upd (upd mC.reg 4 (mC.reg 4 + 8)) 13 (read64 mC.mem (mC.reg 4))) (memD : m'.mem = mC.mem) :
    m'.reg = upd m.reg 0 (read64 m.mem (vget m a)) ∧ ∃ M, Junk m M ∧ m'.mem = writeN M (vget m a) w 8 := by
  have hcl := hrd.clear8
  have b13 : mB.reg 13 = vget m a := by rw [rB, upd_eq]
  have c4 : mC.reg 4 = m.reg 4 - 8 := by rw [rC, upd_ne (by decide), rB, upd_ne (by decide), upd_eq]
  rw [b13, memB] at memC
  rw [b13, memB, read_clear hcl] at rC
  refine ⟨?_, _, junk1 m _, memD.trans memC⟩
  rw [rD, c4, memC, read64_writeN _ _ hcl, read64_write64, UInt64.sub_add_cancel, rC, rB]
  funext q
  simp only [upd]
  by_cases h13 : q = 13
  · subst h13; simp
  · by_cases h4 : q = 4
    · subst h4; simp
    · simp [h13, h4]

theorem seg_xchg {a v : Nat} (ha : okReg a) (hv : okReg v) : Seg (xchgT a v) (fun m m' => StackOk m →
    Readable m (vget m a) 8 → XOut (vget m a) (vget m v) m m') := by
  have h13 : R16 13 := by decide
  have h0 : R16 0 := by decide
  unfold xchgT
  split
  · rename_i hc
    refine (seg_wrap1F (x := a) h13 (by decide) ((seg_loadV (v := v) h0).seq (seg_xchgM (v := 0) (.inr rfl)))).mono ?_
    rintro m m' H hso hrd
    obtain ⟨mB, mC, rB, memB, fB, -, ⟨m1, ⟨r1, e1, z, s, cf, o⟩, r2, f2, e2⟩, rD, memD, fD⟩ := H fun hp => (hso a (phys_none ha hp)).1
    have vv : vget mB v = vget m v := by
      cases hp : phys v with
      | some q => rw [vget_phys hp, vget_phys hp, rB, upd_ne (phys_ne hp).2.2, upd_ne (phys_ne hp).1]
      | none =>
        rw [vget_spill hp, vget_spill hp]; unfold vslot
        rw [memB, rB, upd_ne (by decide), upd_ne (by decide)]
        exact read64_write64_dj _ _ (hso v (phys_none hv hp)).1
    rw [r1, e1, upd_upd, upd_ne (by decide)] at r2
    rw [e1, r1, upd_ne (by decide), upd_eq, vv] at e2
    obtain ⟨h1, h2⟩ := xchg_wrap hrd rB memB r2 e2 rD memD
    exact ⟨h1, by rw [fD, f2, ← fB]; simp only [Fl, z, s, cf, o], h2⟩
  · rename_i hc
    cases hpa : phys a with
    | some p =>
      refine ((seg_loadV (v := v) h0).seq (seg_xchgM (.inl hpa))).mono ?_
      rintro m m' ⟨m1, ⟨r1, e1, z, s, cf, o⟩, r2, f2, e2⟩ hso hrd
      have ap : m1.reg p = vget m a := by
        rw [vget_phys hpa, r1]
        by_cases hp : p = 0
        · subst hp
          have hpv : phys v = some 0 := Classical.byContradiction fun h => hc ⟨hpa, h⟩
          rw [upd_eq, vget_phys hpv]
        · exact upd_ne hp _
      rw [ap, e1, r1, upd_upd] at r2
      rw [ap, e1, r1, upd_eq] at e2
      exact ⟨r2, by rw [f2]; simp only [Fl, z, s, cf, o], _, junk0 m, e2⟩
    | none =>
      have hsa := phys_none ha hpa
      refine ((seg_loadV (v := v) h0).seq (seg_wrap1F (x := a) h13 (by decide) (seg_xchgM (v := 0) (.inr rfl)))).mono ?_
      rintro m m' ⟨m1, ⟨r1, e1, z, s, cf, o⟩, H⟩ hso hrd
      have r4 : m1.reg 4 = m.reg 4 := by rw [r1, upd_ne (by decide)]
      have r13 : m1.reg 13 = m.reg 13 := by rw [r1, upd_ne (by decide)]
      have sl : vslot m1 a = vslot m a := by unfold vslot; rw [r1, upd_ne (by decide)]
      have va : vget m1 a = vget m a := by rw [vget_spill hpa, vget_spill hpa, sl, e1]
      obtain ⟨mB, mC, rB, memB, fB, -, ⟨r2, f2, e2⟩, rD, memD, fD⟩ := H fun _ => by rw [r4, sl]; exact (hso a hsa).1
      have b0 : mB.reg 0 = vget m v := by rw [rB, upd_ne (by decide), upd_ne (by decide), r1, upd_eq]
      rw [b0] at e2
      have hrd1 : Readable m1 (vget m1 a) 8 := fun i hi => by
        obtain ⟨h1, h2⟩ := hrd i hi
        rw [va]
        exact ⟨fun u hu => by rw [show vslot m1 u = vslot m u by unfold vslot; rw [r1, upd_ne (by decide)]]; exact h1 u hu, by rw [r4]; exact h2⟩
      obtain ⟨h1, M, h2, h3⟩ := xchg_wrap hrd1 rB memB r2 e2 rD memD
      rw [va] at h1 h3
      refine ⟨by rw [h1, r1, upd_upd, e1], by rw [fD, f2, fB]; simp only [Fl, z, s, cf, o], M, fun x hx => ?_, h3⟩
      rw [h2 x (by rw [r4]; exact hx), e1]

/-! ## The templates -/

/-- RAX goes to Vd. -/
theorem fromRax_seg {d : Nat} (hd : okReg d) : Seg (fromRax d) (fun m m' => ∀ c K A, ARep c K A m →
    ARep c (fun v => (K v || v == 16) && v != d) (A.set d (m.reg 0)) m') := by
  unfold fromRax
  cases hp : phys d with
  | some p =>
    have hdp : dest d = p := by simp [dest, hp]
    rw [hdp, show storeScratch d = [] by simp [storeScratch, phys_some_not_spilled hp], List.append_nil]
    have k1 : ∀ K : Nat → Bool, ∀ v, okReg v → ((K v || v == 16) && v != d) = false → (K v && v != d) = false := by
      intro K v _ h; revert h; cases K v <;> simp
    split
    · rename_i e0
      refine Seg.nil.mono fun m m' h c K A hA => ?_
      subst h
      exact (hA.setReg hp (w := m'.reg 0) (by rw [e0]; exact (upd_self _ _).symm) rfl rfl).mono (k1 K)
    · refine (seg_movRR (phys_lt hp) (by decide : R16 0)).mono fun m m' h c K A hA => ?_
      exact (hA.setReg hp ((congrArg X.reg h).trans rfl) ((congrArg X.mem h).trans rfl) ((congrArg Fl h).trans rfl)).mono (k1 K)
  | none =>
    have hs := phys_none hd hp
    rw [show dest d = 0 by simp [dest, hp], show storeScratch d = storeV d 0 by simp [storeScratch, hs]]
    exact (seg_storeScratch_spilled hd hp).mono fun m m' h c K A hA => hA.spill hs (upd_self _ _).symm rfl rfl h

/-- RAX to Vd by a move that is always there. -/
theorem toDest_seg {d : Nat} (hd : okReg d) : Seg (eMovRR (dest d) 0 ++ storeScratch d) (fun m m' => ∀ c K A, ARep c K A m →
    ARep c (fun v => (K v || v == 16) && v != d) (A.set d (m.reg 0)) m') := by
  by_cases h : dest d = 0
  · refine ((seg_movRR (by decide : R16 0) (by decide : R16 0)).seq (fromRax_seg hd)).cast (by unfold fromRax; rw [h]; rfl) |>.mono ?_
    intro m m' ⟨m1, h1, h2⟩ c K A hA
    have r1 : m1.reg = m.reg := by rw [h1]; exact upd_self _ _
    rw [← r1]
    exact h2 c K A (hA.same r1 (by rw [h1]) (by rw [h1]; rfl))
  · exact (fromRax_seg hd).cast (by unfold fromRax; rw [if_neg h])

theorem dbl_shl (w : UInt64) : w + w = w <<< 1 := by
  apply UInt64.toNat_inj.mp
  have := toNat_lt64 w
  simp only [UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq, Nat.reducePow]; omega

/-- `:sap-addr`'s first instruction or two. -/
theorem seg_loadSap {s : Nat} (hs : okReg s) : Seg (loadSapT s) (fun m m1 =>
    m1.reg = upd m.reg 0 (vget m s + wOfInt (-9)) ∧ m1.mem = m.mem) := by
  unfold loadSapT
  cases hp : phys s with
  | some p =>
    simp only [reduceCtorEq, ↓reduceIte, List.nil_append, Option.getD_some]
    exact (seg_lea (by decide) (phys_lt hp) (by decide) (by decide) (by decide)).mono fun m m1 h => by
      rw [vget_phys hp]; exact h
  | none =>
    simp only [↓reduceIte, Option.getD_none]
    refine ((seg_loadV (v := s) (by decide : 0 < 16)).seq (seg_lea (by decide) (by decide : 0 < 16) (off := -9) (by decide) (by decide) (by decide))).mono ?_
    rintro m m2 ⟨m1, ⟨r1, e1, -⟩, r2, e2⟩
    exact ⟨by rw [r2, r1, upd_eq, upd_upd], by rw [e2, e1]⟩

theorem sapAddr_seg {d p : Nat} (hd : okReg d) (hp : okReg p) : Seg (emitT (.sapAddr d p)) (fun m m' => ∀ c K A (b : Bases), ARep c K A m → c.room m 40 →
    m.fs = b.fs → (∀ v ∈ (TOp.sapAddr d p).uses, K v = false) →
    m.gs = b.gs → (∀ i : Nat, i < ((TOp.sapAddr d p).span b.fs b.gs A.s).2 → c.O (((TOp.sapAddr d p).span b.fs b.gs A.s).1 + i.toUInt64)) →
    ARep c (kT (.sapAddr d p) K) { A with s := stepT b.fs b.gs A.s (.sapAddr d p) } m') := by
  refine ((((seg_loadSap hp).seq (seg_loadM (d := 0) (base := 0) (off := 8) (by decide) (by decide) (by decide) (by decide))).seq
    (seg_alu (op := .add) (by decide) (by decide : R16 0) (by decide : R16 0))).seq (toDest_seg hd)).mono
    fun m m' ⟨m3, ⟨m2, ⟨m1, ⟨r1, e1⟩, h2⟩, h3⟩, h4⟩ c K A b hA _ _ hu _ hO => ?_
  have vp : vget m p = A.s.reg p := hA.regs p hp (hu p (by simp [TOp.uses]))
  have ea : A.s.reg p + wOfInt (-9) + wOfInt 8 = A.s.reg p - 1 := by
    rw [UInt64.add_assoc, UInt64.sub_eq_add_neg, show wOfInt (-9) + wOfInt 8 = -1 from by decide]
  have val : readZ m.mem (A.s.reg p - 1) 8 = readZ A.s.mem (A.s.reg p - 1) 8 :=
    readZ_congr fun i hi => hA.heap _ (hO i hi).1 (hO i hi).2
  have r2 : m2.reg = upd m.reg 0 (readZ A.s.mem (A.s.reg p - 1) 8) := by
    rw [h2]; show upd m1.reg 0 (read64 m1.mem (m1.reg 0 + _)) = _
    rw [r1, e1, upd_eq, upd_upd, vp, ea, ← readZ_8, val]
  have e2 : m2.mem = m.mem := by rw [h2]; exact e1
  have r3 : m3.reg = upd m.reg 0 (readZ A.s.mem (A.s.reg p - 1) 8 <<< 1) := by
    rw [h3]; show upd m2.reg 0 (m2.reg 0 + m2.reg 0) = _
    rw [r2, upd_eq, upd_upd, dbl_shl]
  have e3 : m3.mem = m.mem := by rw [h3]; exact e2
  have := h4 c _ _ (hA.raxF r3 e3)
  rw [r3, upd_eq] at this
  exact this.mono fun u _ hk => by simp only [kT] at hk; revert hk; cases K u <;> cases (u == 16) <;> simp

/-- `getNargs` but for its load of the dword, `pre`: where `Q` holds, that is the window's. -/
theorem getNargs_seg {pre0 : List UInt8} {Q : X → Prop} {d : Nat} (hd : okReg d)
    (hld : Seg pre0 (fun m m' => Q m → m' = { m with rip := m'.rip, reg := upd m.reg 0 (readZ m.mem (m.fs + nargsA) 4) })) :
    Seg ((pre0 ++ eShImm Sh.shl.ext 0 1) ++ ((if dest d = 0 then [] else eMovRR (dest d) 0) ++ storeScratch d)) (fun m m' =>
      ∀ c K A (b : Bases), Q m → ARep c K A m → c.room m 40 → m.fs = b.fs → (∀ v ∈ (TOp.getNargs d).uses, K v = false) →
      m.gs = b.gs → (∀ i : Nat, i < 4 → c.O (b.fs + nargsA + i.toUInt64)) →
      ARep c (kT (.getNargs d) K) { A with s := stepT b.fs b.gs A.s (.getNargs d) } m') := by
  have hsh := seg_shImm .shl (d := 0) (by decide) (n := 1) (by decide)
  -- the load and the shift: RAX holds the tagged count, the memory is the same
  have pre := (hld.seq hsh).mono (R' := fun m m2 => Q m →
      m2.reg = upd m.reg 0 (readZ m.mem (m.fs + nargsA) 4 <<< 1) ∧ m2.mem = m.mem) fun m m2 ⟨m1, h1, h2⟩ q => by
    replace h1 := h1 q
    have r1 : m1.reg = upd m.reg 0 (readZ m.mem (m.fs + nargsA) 4) := by rw [h1]
    have e1 : m1.mem = m.mem := by rw [h1]
    exact ⟨by rw [h2.1, r1, upd_eq, upd_upd]; rfl, h2.2.trans e1⟩
  -- the count the spec reads is the machine's
  have val : ∀ {c : Ctx} {b : Bases} {K A} {m : X}, ARep c K A m → m.fs = b.fs →
      (∀ i : Nat, i < 4 → c.O (b.fs + nargsA + i.toUInt64)) →
      readZ m.mem (m.fs + nargsA) 4 = readZ A.s.mem (b.fs + nargsA) 4 := fun hA hfs hO => by
    rw [hfs]; exact readZ_congr fun i hi => hA.heap _ (hO i hi).1 (hO i hi).2
  have kk : ∀ K : Nat → Bool, ∀ v, okReg v → kT (.getNargs d) K v = false → ((K v || v == 16) && v != d) = false := by
    intro K v _ h
    simp only [kT] at h
    by_cases e : v = d
    · simp [e]
    · simp only [e, ↓reduceIte] at h; simp [h]
  cases hp : phys d with
  | some p =>
    have hdp : dest d = p := by simp [dest, hp]
    have hns := phys_some_not_spilled hp
    rw [hdp, show storeScratch d = [] by simp [storeScratch, hns], List.append_nil]
    by_cases p0 : p = 0
    · subst p0
      simp only [↓reduceIte]
      refine (pre.seq Seg.nil).mono fun m m' ⟨m2, h2, h3⟩ c K A b q hA _ hfs _ _ hO => ?_
      replace h2 := h2 q
      subst h3
      simp only [stepT]; rw [← val hA hfs hO]
      refine (hA.setRegF hp h2.1 h2.2).mono fun v hv hk => ?_
      simp only [kT] at hk
      by_cases e : v = d
      · simp [e]
      · simp only [e, ↓reduceIte, Bool.or_eq_false_iff] at hk; simp [hk.1]
    · simp only [p0, ↓reduceIte]
      refine (pre.seq (seg_movRR (phys_lt hp) (by decide))).mono fun m m' ⟨m2, h2, h3⟩ c K A b q hA _ hfs _ _ hO => ?_
      replace h2 := h2 q
      simp only [stepT]; rw [← val hA hfs hO]
      have h3r : m'.reg = upd m2.reg p (readZ m.mem (m.fs + nargsA) 4 <<< 1) := by
        rw [h3, h2.1, upd_eq]
      exact ((hA.raxF h2.1 h2.2).setReg hp h3r (by rw [h3]) (by rw [h3]; rfl)).mono fun v hv hk => kk K v hv hk
  | none =>
    have hs := phys_none hd hp
    have hdp : dest d = 0 := by simp [dest, hp]
    rw [hdp, show storeScratch d = storeV d 0 by simp [storeScratch, hs]]
    simp only [↓reduceIte, List.nil_append]
    refine (pre.seq (seg_storeScratch_spilled hd hp)).mono fun m m' ⟨m2, h2, h3⟩ c K A b q hA _ hfs _ _ hO => ?_
    replace h2 := h2 q
    simp only [stepT]; rw [← val hA hfs hO]
    refine ((hA.raxF h2.1 h2.2).setSlot hs (by rw [h3]) ?_ (by rw [h3]; rfl)).mono fun v hv hk => kk K v hv hk
    rw [h3, h2.1, upd_eq]


theorem tls_seg {o : TOp} (ho : o.ok) : Seg (emitT o) (fun m m' => ∀ c K A (b : Bases), ARep c K A m → c.room m 40 →
    m.fs = b.fs → (∀ v ∈ o.uses, K v = false) →
    m.gs = b.gs → (∀ i : Nat, i < (o.span b.fs b.gs A.s).2 → c.O ((o.span b.fs b.gs A.s).1 + i.toUInt64)) →
    ARep c (kT o K) { A with s := stepT b.fs b.gs A.s o } m') := by
  cases o with
  | setNargs n =>
    have hn : n < 256 := ho
    refine Seg.oneX (fun here rest => fetch_setNargs here n hn rest) (fun _ => ⟨_, .storeFs⟩)
      (fun _ _ hx => by cases hx; rfl) fun m m' hx c K A b hA _ hfs _ _ hO => ?_
    cases hx
    rw [hfs]
    exact hA.window hO rfl rfl rfl
  | setMv n =>
    have hn : n < 256 := ho
    refine Seg.oneX (fun here rest => fetch_setMv here n hn rest) (fun _ => ⟨_, .storeFs⟩)
      (fun _ _ hx => by cases hx; rfl) fun m m' hx c K A b hA _ hfs _ _ hO => ?_
    cases hx
    rw [hfs]
    exact hA.window hO rfl rfl rfl
  | load d a w =>
    obtain ⟨hd, ha, hw⟩ := ho
    -- the value the spec reads is the machine's
    have val : ∀ {c : Ctx} {b : Bases} {K A} {m : X} {x : UInt64}, ARep c K A m → m.fs = b.fs → x = A.s.reg a →
        (∀ i : Nat, i < 2 ^ w → c.O (b.fs + A.s.reg a + i.toUInt64)) →
        readZ m.mem (m.fs + x) (2 ^ w) = readZ A.s.mem (b.fs + A.s.reg a) (2 ^ w) := fun hA hfs hx hO => by
      rw [hfs, hx]; exact readZ_congr fun i hi => hA.heap _ (hO i hi).1 (hO i hi).2
    have k1 : ∀ K : Nat → Bool, ∀ v, okReg v → kT (.load d a w) K v = false → (K v && v != d) = false := by
      intro K v _ h; simp only [kT, Bool.or_eq_false_iff] at h; exact h.1
    have k2 : spilled d = true ∨ spilled a = true → ∀ K : Nat → Bool, ∀ v, okReg v →
        kT (.load d a w) K v = false → ((K v || v == 16) && v != d) = false := by
      intro hs K v _ h
      simp only [kT, Bool.or_eq_false_iff] at h
      by_cases e : v = d
      · simp [e]
      · have hK : K v = false := by simpa [e] using h.1
        have h16 : (v == 16) = false := by rcases hs with hs | hs <;> simpa [e, hs] using h.2
        simp [hK, h16]
    have e : emitT (.load d a w) = (match phys a with | some _ => [] | none => loadV a 0) ++
        ((0x64 :: (match (generalizing := false) w with
          | 0 => eMovzx 0xB6 (dest d) ((phys a).getD 0)
          | 1 => eMovzx 0xB7 (dest d) ((phys a).getD 0)
          | 2 => eLoad32 (dest d) ((phys a).getD 0)
          | _ => eLoadM (dest d) ((phys a).getD 0) 0)) ++ storeScratch d) := List.append_assoc _ _ _
    rw [e]
    cases hpa : phys a with
    | some pa =>
      simp only [Option.getD_some, List.nil_append]
      cases hpd : phys d with
      | some p =>
        have hdp : dest d = p := by simp [dest, hpd]
        rw [hdp, show storeScratch d = [] by simp [storeScratch, phys_some_not_spilled hpd], List.append_nil]
        refine (seg_loadWF (phys_lt hpd) (phys_lt hpa) hw).mono fun m m' h c K A b hA _ hfs hu _ hO => ?_
        have hk : K a = false := hu a (by simp [TOp.uses])
        have va : m.reg pa = A.s.reg a := by rw [← vget_phys hpa]; exact hA.regs a ha hk
        obtain ⟨r1, m1, z, s', cf, o⟩ := h
        simp only [stepT]
        rw [← val hA hfs va hO]
        exact (hA.setReg hpd r1 m1 (by simp only [Fl, z, s', cf, o])).mono fun v hv hk' => k1 K v hv hk'
      | none =>
        have hs := phys_none hd hpd
        have hdp : dest d = 0 := by simp [dest, hpd]
        rw [hdp, show storeScratch d = storeV d 0 by simp [storeScratch, hs]]
        refine ((seg_loadWF (by decide) (phys_lt hpa) hw).seq (seg_storeScratch_spilled hd hpd)).mono
          fun m m' ⟨m2, ⟨r2, m2m, z, s', cf, o⟩, h3⟩ c K A b hA _ hfs hu _ hO => ?_
        have hk : K a = false := hu a (by simp [TOp.uses])
        have va : m.reg pa = A.s.reg a := by rw [← vget_phys hpa]; exact hA.regs a ha hk
        simp only [stepT]; rw [← val hA hfs va hO]
        refine ((hA.rax r2 m2m (by simp only [Fl, z, s', cf, o])).setSlot hs (by rw [h3]) ?_
          (by rw [h3]; rfl)).mono fun v hv hk' => k2 (.inl hs) K v hv hk'
        rw [h3, r2, upd_eq]
    | none =>
      have hsa := phys_none ha hpa
      simp only [Option.getD_none]
      have pre := (seg_loadV (v := a) (by decide : R16 0)).keepFs
      cases hpd : phys d with
      | some p =>
        have hdp : dest d = p := by simp [dest, hpd]
        rw [hdp, show storeScratch d = [] by simp [storeScratch, phys_some_not_spilled hpd], List.append_nil]
        refine (pre.seq (seg_loadWF (phys_lt hpd) (by decide) hw)).mono
          fun m m' ⟨m1, ⟨⟨r1, m1m, z1, s1, c1, o1⟩, f1⟩, ⟨r2, m2m, z2, s2, c2, o2⟩⟩ c K A b hA _ hfs hu _ hO => ?_
        have hk : K a = false := hu a (by simp [TOp.uses])
        have va : m1.reg 0 = A.s.reg a := by rw [r1, upd_eq]; exact hA.regs a ha hk
        have hA1 := hA.rax r1 m1m (by simp only [Fl, z1, s1, c1, o1])
        simp only [stepT]; rw [← val hA1 (f1.trans hfs) va hO]
        exact (hA1.setReg hpd r2 m2m (by simp only [Fl, z2, s2, c2, o2])).mono
          fun v hv hk' => k2 (.inr hsa) K v hv hk'
      | none =>
        have hs := phys_none hd hpd
        have hdp : dest d = 0 := by simp [dest, hpd]
        rw [hdp, show storeScratch d = storeV d 0 by simp [storeScratch, hs]]
        refine (pre.seq ((seg_loadWF (by decide) (by decide) hw).seq (seg_storeScratch_spilled hd hpd))).mono
          fun m m' ⟨m1, ⟨⟨r1, m1m, z1, s1, c1, o1⟩, f1⟩, ⟨m2, ⟨r2, m2m, z2, s2, c2, o2⟩, h3⟩⟩
            c K A b hA _ hfs hu _ hO => ?_
        have hk : K a = false := hu a (by simp [TOp.uses])
        have va : m1.reg 0 = A.s.reg a := by rw [r1, upd_eq]; exact hA.regs a ha hk
        have hA1 := hA.rax r1 m1m (by simp only [Fl, z1, s1, c1, o1])
        simp only [stepT]; rw [← val hA1 (f1.trans hfs) va hO]
        refine ((hA1.rax r2 m2m (by simp only [Fl, z2, s2, c2, o2])).setSlot hs (by rw [h3]) ?_
          (by rw [h3]; rfl)).mono fun v hv hk' => by
            have h := k2 (.inl hs) K v hv hk'
            simp only [Bool.or_assoc, Bool.or_self]; exact h
        rw [h3, r2, upd_eq]
  | store a v w =>
    obtain ⟨ha, hv, hw⟩ := ho
    refine (seg_storeTF ha hv hw).mono fun m m' H c K A b hA hz hfs hu _ hO => ?_
    have hka : K a = false := hu a (by simp [TOp.uses])
    have hkv : K v = false := hu v (by simp [TOp.uses])
    have va : vget m a = A.s.reg a := hA.regs a ha hka
    have vv : vget m v = A.s.reg v := hA.regs v hv hkv
    have hO' : ∀ i : Nat, i < 2 ^ w → c.O (b.fs + A.s.reg a + i.toUInt64) := hO
    have ea : vget m a + m.fs = b.fs + A.s.reg a := by rw [va, hfs, UInt64.add_comm]
    have hrd : Readable m (vget m a + m.fs) (2 ^ w) := fun i hi => by
      have := hA.out hz (hO' i hi).1
      rw [ea]
      exact ⟨this.1, red16 this.2⟩
    obtain ⟨rg, fl, M, hj, mem⟩ := H (hA.stackOk hz) hrd
    rw [ea, vv] at mem
    exact hA.windowJ hz hO' rg fl hj mem
  | cpuRef d off =>
    obtain ⟨hd, hoff⟩ := ho
    have val : ∀ {c : Ctx} {b : Bases} {K A} {m : X}, ARep c K A m → m.gs = b.gs →
        (∀ i : Nat, i < 8 → c.O (b.gs + UInt64.ofNat off + i.toUInt64)) →
        read64 m.mem (m.gs + UInt64.ofNat off) = readZ A.s.mem (b.gs + UInt64.ofNat off) 8 := fun hA hgs hO => by
      rw [hgs, ← readZ_8]; exact readZ_congr fun i hi => hA.heap _ (hO i hi).1 (hO i hi).2
    have ld : ∀ {r p : Nat}, phys r = some p → Seg ([0x65, rexW p 0, 0x8B, modrm 0 p 4, 0x25] ++ le32 off)
        (fun m m' => Upd p (read64 m.mem (m.gs + UInt64.ofNat off)) m m') := fun hp =>
      Seg.oneX (fun here rest => (fetch_gs hp here off hoff rest).1) (fun _ => ⟨_, .loadGsAbs⟩)
        (fun _ _ hx => by cases hx; rfl) fun _ _ hx => by cases hx; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [emitT]
    cases hpd : phys d with
    | some p =>
      have hdp : dest d = p := by simp [dest, hpd]
      have hns := phys_some_not_spilled hpd
      rw [hdp, show storeScratch d = [] by simp [storeScratch, hns], List.append_nil]
      refine (ld hpd).mono fun m m' ⟨r1, m1, z, s', cf, o⟩ c K A b hA _ _ _ hgs hO => ?_
      simp only [stepT]; rw [← val hA hgs hO]
      exact (hA.setReg hpd r1 m1 (by simp only [Fl, z, s', cf, o])).mono fun v _ hk => by simpa [kT, hns] using hk
    | none =>
      have hs := phys_none hd hpd
      have hdp : dest d = 0 := by simp [dest, hpd]
      rw [hdp, show storeScratch d = storeV d 0 by simp [storeScratch, hs]]
      refine ((ld (r := 16) rfl).seq (seg_storeScratch_spilled hd hpd)).mono
        fun m m' ⟨m2, ⟨r2, m2m, z, s', cf, o⟩, h3⟩ c K A b hA _ _ _ hgs hO => ?_
      simp only [stepT]; rw [← val hA hgs hO]
      refine ((hA.rax r2 m2m (by simp only [Fl, z, s', cf, o])).setSlot hs (by rw [h3]) ?_
        (by rw [h3]; rfl)).mono fun v _ hk => by simpa [kT, hs] using hk
      rw [h3, r2, upd_eq]
  | cpuSet off v =>
    obtain ⟨hv, hoff⟩ := ho
    have st : ∀ {r p : Nat}, phys r = some p → Seg ([0x65, rexW p 0, 0x89, modrm 0 p 4, 0x25] ++ le32 off)
        (fun m m' => m'.reg = m.reg ∧ Fl m' = Fl m ∧ m'.mem = writeN m.mem (m.gs + UInt64.ofNat off) (m.reg p) 8) := fun hp =>
      Seg.oneX (fun here rest => (fetch_gs hp here off hoff rest).2) (fun _ => ⟨_, .storeGsAbs⟩)
        (fun _ _ hx => by cases hx; rfl) fun _ _ hx => by cases hx; exact ⟨rfl, rfl, rfl⟩
    simp only [emitT]
    cases hpv : phys v with
    | some p =>
      simp only [reduceCtorEq, ↓reduceIte, List.nil_append, Option.getD_some]
      refine (st hpv).mono fun m m' ⟨r1, f1, m1⟩ c K A b hA _ _ hu hgs hO => ?_
      have va : m.reg p = A.s.reg v := by rw [← vget_phys hpv]; exact hA.regs v hv (hu v (by simp [TOp.uses]))
      rw [hgs, va] at m1
      exact (hA.window hO r1 f1 m1).mono fun v _ hk => by simpa [kT, phys_some_not_spilled hpv] using hk
    | none =>
      have hs := phys_none hv hpv
      simp only [↓reduceIte, Option.getD_none]
      refine ((seg_loadV (v := v) (by decide : R16 0)).keepGs.seq (st (r := 16) rfl)).mono
        fun m m' ⟨m1, ⟨⟨r1, m1m, z, s', cf, o⟩, g1⟩, r2, f2, m2⟩ c K A b hA _ _ hu hgs hO => ?_
      have va : m1.reg 0 = A.s.reg v := by rw [r1, upd_eq]; exact hA.regs v hv (hu v (by simp [TOp.uses]))
      rw [g1, hgs, va] at m2
      exact ((hA.rax r1 m1m (by simp only [Fl, z, s', cf, o])).window hO r2 f2 m2).mono fun u _ hk => by simpa [kT, hs] using hk
  | fence =>
    refine Seg.oneX (fun here rest => fetch_mfence here rest) (fun _ => ⟨_, .mfence⟩)
      (fun _ _ hx => by cases hx; rfl) fun m m' hx c K A b hA _ _ _ _ _ => ?_
    cases hx
    exact hA.same rfl rfl rfl
  | xchg d a v =>
    obtain ⟨hd, ha, hv⟩ := ho
    have core : ∀ {m m1 : X} {c : Ctx} {K A}, (StackOk m → Readable m (vget m a) 8 → XOut (vget m a) (vget m v) m m1) →
        ARep c K A m → c.room m 40 → (∀ u ∈ (TOp.xchg d a v).uses, K u = false) →
        (∀ i : Nat, i < 8 → c.O (A.s.reg a + i.toUInt64)) →
        ARep c (fun u => K u || u == 16) { A with s := { A.s with mem := writeN A.s.mem (A.s.reg a) (A.s.reg v) 8 } } m1 ∧
        m1.reg 0 = readZ A.s.mem (A.s.reg a) 8 := fun {m m1 c K A} H hA hz hu hO => by
      have va : vget m a = A.s.reg a := hA.regs a ha (hu a (by simp [TOp.uses]))
      have vv : vget m v = A.s.reg v := hA.regs v hv (hu v (by simp [TOp.uses]))
      have hrd : Readable m (vget m a) 8 := fun i hi => by
        have := hA.out hz (hO i hi).1
        rw [va]; exact ⟨this.1, red16 this.2⟩
      obtain ⟨r1, f1, M, hj, m1m⟩ := H (hA.stackOk hz) hrd
      rw [va, vv] at m1m
      rw [va] at r1
      have h1 := hA.windowJ (m' := { m1 with reg := m.reg }) hz hO rfl f1 hj m1m
      refine ⟨h1.rax (m' := m1) r1 rfl rfl, ?_⟩
      rw [r1, upd_eq, ← readZ_8]; exact readZ_congr fun i hi => hA.heap _ (hO i hi).1 (hO i hi).2
    simp only [emitT]
    cases hpd : phys d with
    | some p =>
      by_cases p0 : p = 0
      · subst p0
        rw [show storeV d 0 = [] by simp [storeV, hpd], List.append_nil]
        refine (seg_xchg ha hv).mono fun m m' H c K A b hA hz _ hu _ hO => ?_
        obtain ⟨h1, h2⟩ := core H hA hz hu hO
        have h3 := h1.setReg (m' := m') hpd (w := readZ A.s.mem (A.s.reg a) 8) (by rw [← h2, upd_self]) rfl rfl
        exact h3.mono fun u _ hk => by simpa [kT] using hk
      · rw [show storeV d 0 = eMovRR p 0 by simp [storeV, hpd, p0]]
        refine ((seg_xchg ha hv).seq (seg_movRR (phys_lt hpd) (by decide))).mono fun m m' ⟨m1, H, h3⟩ c K A b hA hz _ hu _ hO => ?_
        obtain ⟨h1, h2⟩ := core H hA hz hu hO
        have h4 := h1.setReg (m' := m') hpd (w := readZ A.s.mem (A.s.reg a) 8) (by rw [h3, ← h2]) (by rw [h3]) (by rw [h3]; rfl)
        exact h4.mono fun u _ hk => by simpa [kT] using hk
    | none =>
      have hs := phys_none hd hpd
      refine ((seg_xchg ha hv).seq (seg_storeScratch_spilled hd hpd)).mono fun m m' ⟨m1, H, h3⟩ c K A b hA hz _ hu _ hO => ?_
      obtain ⟨h1, h2⟩ := core H hA hz hu hO
      have h4 := h1.setSlot (m' := m') hs (w := readZ A.s.mem (A.s.reg a) 8) (by rw [h3]) (by rw [h3, h2]) (by rw [h3]; rfl)
      exact h4.mono fun u _ hk => by simpa [kT] using hk
  | sapAddr d p => exact sapAddr_seg ho.1 ho.2
  | getNargs d =>
    have e : emitT (.getNargs d) = (([0x64, 0xA1] ++ le64 nargsA) ++ eShImm Sh.shl.ext 0 1) ++
        ((if dest d = 0 then [] else eMovRR (dest d) 0) ++ storeScratch d) := by
      simp only [emitT, Sh.ext, List.append_assoc]
    rw [e]
    exact (getNargs_seg (Q := fun _ => True) ho (Seg.oneX (fun here rest => fetch_loadNargs here rest) (fun _ => ⟨_, .loadEaxFs⟩)
      (fun _ _ hx => by cases hx; rfl) (fun _ _ hx _ => by cases hx; rfl))).mono
      fun m m' h c K A b hA hz hfs hu hgs hO => h c K A b trivial hA hz hfs hu hgs hO

/-! ## The bare build's -/

theorem fetch_setNargsB (here n : Nat) (hn : n < 256) (rest : List UInt8) :
    fetch here (emitTb (.setNargs n) ++ rest) = some (.storeAbsW nargsA (UInt64.ofNat n), 11) := by
  have e : emitTb (.setNargs n) ++ rest = 0xC7 :: 0x04 :: 0x25 :: (le32 0x10000150 ++ (le32 n ++ rest)) := by
    simp [emitTb, emitT]
  rw [e]
  refine fetch_of_decodeX rfl ?_
  show ((rd32 (le32 0x10000150 ++ (le32 n ++ rest))).bind fun d => some (0, sx32 d)).bind (fun (d, a) => if d = 0 then
    (rd32 ((le32 0x10000150 ++ (le32 n ++ rest)).drop 4)).map fun i => (Instr.storeAbsW a i.toUInt64, 11) else none) = _
  rw [rd32_le32, show (le32 0x10000150 ++ (le32 n ++ rest)).drop 4 = le32 n ++ rest from rfl, rd32_le32n _ (by omega)]
  simp only [Option.bind_some, Option.map_some, if_true, Option.some.injEq, Prod.mk.injEq, Instr.storeAbsW.injEq, and_true]
  refine ⟨(by decide), ?_⟩
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, UInt32.toNat_ofNat', UInt64.toNat_ofNat']; omega

theorem fetch_setMvB (here n : Nat) (hn : n < 256) (rest : List UInt8) :
    fetch here (emitTb (.setMv n) ++ rest) = some (.storeAbsI mvA (UInt64.ofNat (2 * n)), 12) := by
  have e : emitTb (.setMv n) ++ rest = 0x48 :: 0xC7 :: 0x04 :: 0x25 :: (le32 0x10000090 ++ (le32 (2 * n) ++ rest)) := by
    simp [emitTb, emitT]
  rw [e]
  refine fetch_of_decodeX rfl ?_
  show ((rd32 (le32 0x10000090 ++ (le32 (2 * n) ++ rest))).bind fun d => some (0, sx32 d)).bind (fun (d, a) => if d = 0 then
    (rd32 ((le32 0x10000090 ++ (le32 (2 * n) ++ rest)).drop 4)).map fun i => (Instr.storeAbsI a (sx32 i), 12) else none) = _
  rw [rd32_le32, show (le32 0x10000090 ++ (le32 (2 * n) ++ rest)).drop 4 = le32 (2 * n) ++ rest from rfl,
    show (2 * (n : Int)) = ((2 * n : Nat) : Int) by omega, rd32_le32n _ (by omega)]
  simp only [Option.bind_some, Option.map_some, if_true, Option.some.injEq, Prod.mk.injEq, Instr.storeAbsI.injEq, and_true]
  exact ⟨(by decide), sx32_small (by omega)⟩

theorem fetch_loadNargsB (here : Nat) (rest : List UInt8) :
    fetch here (([0xA1] ++ le64 nargsA) ++ rest) = some (.loadEaxA nargsA, 9) := rfl

/-- The bare build's code, where FS is 0. -/
theorem tlsB_seg {o : TOp} (ho : o.ok) : Seg (emitTb o) (fun m m' => ∀ c K A (b : Bases), b.fs = 0 → ARep c K A m → c.room m 40 →
    m.fs = b.fs → (∀ v ∈ o.uses, K v = false) →
    m.gs = b.gs → (∀ i : Nat, i < (o.span b.fs b.gs A.s).2 → c.O ((o.span b.fs b.gs A.s).1 + i.toUInt64)) →
    ARep c (kT o K) { A with s := stepT b.fs b.gs A.s o } m') := by
  cases o with
  | setNargs n =>
    have hn : n < 256 := ho
    refine Seg.oneX (fun here rest => fetch_setNargsB here n hn rest) (fun _ => ⟨_, .storeAbsW⟩)
      (fun _ _ hx => by cases hx; rfl) fun m m' hx c K A b h0 hA _ hfs _ _ hO => ?_
    cases hx
    exact hA.window hO rfl rfl (by rw [h0, UInt64.zero_add])
  | setMv n =>
    have hn : n < 256 := ho
    refine Seg.oneX (fun here rest => fetch_setMvB here n hn rest) (fun _ => ⟨_, .storeAbsI⟩)
      (fun _ _ hx => by cases hx; rfl) fun m m' hx c K A b h0 hA _ hfs _ _ hO => ?_
    cases hx
    exact hA.window hO rfl rfl (by rw [h0, UInt64.zero_add]; rfl)
  | getNargs d =>
    have e : emitTb (.getNargs d) = (([0xA1] ++ le64 nargsA) ++ eShImm Sh.shl.ext 0 1) ++
        ((if dest d = 0 then [] else eMovRR (dest d) 0) ++ storeScratch d) := by
      show (emitT (.getNargs d)).tail = _
      simp only [emitT, Sh.ext, List.append_assoc]; rfl
    rw [e]
    exact (getNargs_seg (Q := fun m => m.fs = 0) ho (Seg.oneX (fun here rest => fetch_loadNargsB here rest) (fun _ => ⟨_, .loadEaxA⟩)
      (fun _ _ hx => by cases hx; rfl) (fun _ _ hx q => by cases hx; rw [q, UInt64.zero_add]))).mono
      fun m m' h c K A b h0 hA hz hfs hu hgs hO => h c K A b (hfs.trans h0) hA hz hfs hu hgs hO
  | _ => exact (tls_seg ho).mono fun m m' h c K A b _ => h c K A b

/-- Each build's. -/
theorem tlsM_seg {o : TOp} (ho : o.ok) : Seg (if bareM then emitTb o else emitT o) (fun m m' => ∀ c K A (b : Bases),
    (bareM = true → b.fs = 0) → ARep c K A m → c.room m 40 →
    m.fs = b.fs → (∀ v ∈ o.uses, K v = false) →
    m.gs = b.gs → (∀ i : Nat, i < (o.span b.fs b.gs A.s).2 → c.O ((o.span b.fs b.gs A.s).1 + i.toUInt64)) →
    ARep c (kT o K) { A with s := stepT b.fs b.gs A.s o } m') := by
  cases bareM with
  | true => exact (tlsB_seg ho).mono fun m m' h c K A b h0 => h c K A b (h0 rfl)
  | false => exact (tls_seg ho).mono fun m m' h c K A b _ => h c K A b

end Mvmproof
