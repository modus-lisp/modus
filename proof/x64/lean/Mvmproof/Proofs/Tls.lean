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
  refine h.regw ⟨(phys_ne hp).1, (phys_ne hp).2.1⟩ hr hm (fun v hv hk => ?_) (FlagsOk.clob _ _) rfl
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
    (fun _ _ _ => rfl) (h.flags.same rfl rfl hf.1 hf.2.1 hf.2.2.2) (by rw [hr]) (by rw [hr]) (fun _ _ => rfl)
    (fun x hx => by rw [hm]; exact writeN_stack hO (by have := hx.1; omega) hx.2.1)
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

theorem fetch_fs (here : Nat) (r : List UInt8) : fetch here (0x64 :: r) = decodeFs r := rfl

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
  rw [e, fetch_fs]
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
  rw [e, fetch_fs]
  show (rd32 (le32 0x10000090 ++ (le32 (2 * n) ++ rest))).bind (fun d =>
    (rd32 ((le32 0x10000090 ++ (le32 (2 * n) ++ rest)).drop 4)).map fun i => (Instr.storeFs 8 (sx32 d) (sx32 i), 13)) = _
  rw [rd32_le32, show (le32 0x10000090 ++ (le32 (2 * n) ++ rest)).drop 4 = le32 (2 * n) ++ rest from rfl,
    show (2 * (n : Int)) = ((2 * n : Nat) : Int) by omega, rd32_le32n _ (by omega)]
  simp only [Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq, Instr.storeFs.injEq, and_true]
  exact ⟨(by decide), (by decide), sx32_small (by omega)⟩

theorem fetch_loadNargs (here : Nat) (rest : List UInt8) :
    fetch here (([0x64, 0xA1] ++ le64 nargsA) ++ rest) = some (.loadEaxFs nargsA, 10) := rfl

/-! ## The templates -/

theorem tls_seg {o : TOp} (ho : o.ok) : Seg (emitT o) (fun m m' => ∀ c K A, ARep c K A m → m.fs = c.fs →
    (∀ i : Nat, i < o.span.2 → c.O (c.fs + o.span.1 + i.toUInt64)) →
    ARep c (kT o K) { A with s := stepT c.fs A.s o } m') := by
  cases o with
  | setNargs n =>
    have hn : n < 256 := ho
    refine Seg.oneX (fun here rest => fetch_setNargs here n hn rest) (fun _ => ⟨_, .storeFs⟩)
      (fun _ _ hx => by cases hx; rfl) fun m m' hx c K A hA hfs hO => ?_
    cases hx
    rw [hfs]
    exact hA.window hO rfl rfl rfl
  | setMv n =>
    have hn : n < 256 := ho
    refine Seg.oneX (fun here rest => fetch_setMv here n hn rest) (fun _ => ⟨_, .storeFs⟩)
      (fun _ _ hx => by cases hx; rfl) fun m m' hx c K A hA hfs hO => ?_
    cases hx
    rw [hfs]
    exact hA.window hO rfl rfl rfl
  | getNargs d =>
    have hd : okReg d := ho
    have hld : Seg ([0x64, 0xA1] ++ le64 nargsA) (fun m m' =>
        m' = { m with rip := m'.rip, reg := upd m.reg 0 (readZ m.mem (m.fs + nargsA) 4) }) :=
      Seg.oneX (fun here rest => fetch_loadNargs here rest) (fun _ => ⟨_, .loadEaxFs⟩)
        (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rfl)
    have hsh := seg_shImm .shl (d := 0) (by decide) (n := 1) (by decide)
    -- the load and the shift: RAX holds the tagged count, the memory is the same
    have pre := (hld.seq hsh).mono (R' := fun m m2 =>
        m2.reg = upd m.reg 0 (readZ m.mem (m.fs + nargsA) 4 <<< 1) ∧ m2.mem = m.mem) fun m m2 ⟨m1, h1, h2⟩ => by
      have r1 : m1.reg = upd m.reg 0 (readZ m.mem (m.fs + nargsA) 4) := by rw [h1]
      have e1 : m1.mem = m.mem := by rw [h1]
      exact ⟨by rw [h2.1, r1, upd_eq, upd_upd]; rfl, h2.2.trans e1⟩
    -- the count the spec reads is the machine's
    have val : ∀ {c : Ctx} {K A} {m : X}, ARep c K A m → m.fs = c.fs →
        (∀ i : Nat, i < 4 → c.O (c.fs + nargsA + i.toUInt64)) →
        readZ m.mem (m.fs + nargsA) 4 = readZ A.s.mem (c.fs + nargsA) 4 := fun hA hfs hO => by
      rw [hfs]; exact readZ_congr fun i hi => hA.heap _ (hO i hi).1 (hO i hi).2
    have kk : ∀ K : Nat → Bool, ∀ v, okReg v → kT (.getNargs d) K v = false → ((K v || v == 16) && v != d) = false := by
      intro K v _ h
      simp only [kT] at h
      by_cases e : v = d
      · simp [e]
      · simp only [e, ↓reduceIte] at h; simp [h]
    have e : emitT (.getNargs d) = (([0x64, 0xA1] ++ le64 nargsA) ++ eShImm Sh.shl.ext 0 1) ++
        ((if dest d = 0 then [] else eMovRR (dest d) 0) ++ storeScratch d) := by
      simp only [emitT, Sh.ext, List.append_assoc]
    rw [e]
    cases hp : phys d with
    | some p =>
      have hdp : dest d = p := by simp [dest, hp]
      have hns := phys_some_not_spilled hp
      rw [hdp, show storeScratch d = [] by simp [storeScratch, hns], List.append_nil]
      by_cases p0 : p = 0
      · subst p0
        simp only [↓reduceIte]
        refine (pre.seq Seg.nil).mono fun m m' ⟨m2, h2, h3⟩ c K A hA hfs hO => ?_
        subst h3
        simp only [stepT]; rw [← val hA hfs hO]
        refine (hA.setRegF hp h2.1 h2.2).mono fun v hv hk => ?_
        simp only [kT] at hk
        by_cases e : v = d
        · simp [e]
        · simp only [e, ↓reduceIte, Bool.or_eq_false_iff] at hk; simp [hk.1]
      · simp only [p0, ↓reduceIte]
        refine (pre.seq (seg_movRR (phys_lt hp) (by decide))).mono fun m m' ⟨m2, h2, h3⟩ c K A hA hfs hO => ?_
        simp only [stepT]; rw [← val hA hfs hO]
        have h3r : m'.reg = upd m2.reg p (readZ m.mem (m.fs + nargsA) 4 <<< 1) := by
          rw [h3, h2.1, upd_eq]
        exact ((hA.raxF h2.1 h2.2).setReg hp h3r (by rw [h3]) (by rw [h3]; rfl)).mono fun v hv hk => kk K v hv hk
    | none =>
      have hs := phys_none hd hp
      have hdp : dest d = 0 := by simp [dest, hp]
      rw [hdp, show storeScratch d = storeV d 0 by simp [storeScratch, hs]]
      simp only [↓reduceIte, List.nil_append]
      refine (pre.seq (seg_storeScratch_spilled hd hp)).mono fun m m' ⟨m2, h2, h3⟩ c K A hA hfs hO => ?_
      simp only [stepT]; rw [← val hA hfs hO]
      refine ((hA.raxF h2.1 h2.2).setSlot hs (by rw [h3]) ?_ (by rw [h3]; rfl)).mono fun v hv hk => kk K v hv hk
      rw [h3, h2.1, upd_eq]

end Mvmproof
