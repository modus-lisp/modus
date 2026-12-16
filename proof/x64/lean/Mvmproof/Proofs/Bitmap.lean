import Mvmproof.Proofs.Alloc

/-!
# The collector's bitmaps: the object-start bit and the cons-kind bit

In a build with the collector, every allocation also sets a bit, one per 16-byte granule of
the heap, in the object-start bitmap (`emit-mcgc-set-start-bit`, inline), and a `cons` sets
the same granule's bit in the cons-kind bitmap, through a shared routine it `call`s
(`emit-mcgc-cons-bit-subroutine`).  Both keep every register and leave the stack pointer where
it was; they push three words, so three words below RSP must be free.
-/
namespace Mvmproof

/-! ## The fixed words the collector publishes (`mvm/translate-x64.lisp`) -/

/-- `+mcgc-cfg-page-base-addr+`: the address the granules count from -/
def pageBaseA : UInt64 := 0x10000E00
/-- `+mcgc-cfg-bitmap-addr+`: the object-start bitmap -/
def bitmapA : UInt64 := 0x10000E18
/-- `+mcgc-kind-delta-addr+`: the cons-kind bitmap's distance from it -/
def kindDeltaA : UInt64 := 0x10000F98

/-- `op d, [a]`, absolute (`%gen-abs-op`) -/
def eAbs (opc : UInt8) (d : Nat) (a : Int) : List UInt8 := [rexW d 0, opc, modrm 0 d 4, 0x25] ++ le32 a
/-- `bts rdx, rax` -/
def eBtsDA : List UInt8 := [0x48, 0x0F, 0xAB, 0xC2]

/-- `emit-x64-bts-qword rcx rax rdx` -/
def btsQwordT : List UInt8 :=
  eMovRR 2 0 ++ (eShImm 5 2 6 ++ (eShImm 4 2 3 ++ (eAlu 0x01 1 2 ++ (eAluImm 4 0x25 0 63 ++
    (eLoadM 2 1 0 ++ (eBtsDA ++ eStoreM 1 2 0))))))

/-- Between the pushes and the pops, for the object whose raw address is in `r`. -/
def setBitT (kind : Bool) (r : Nat) : List UInt8 :=
  eMovRR 0 r ++ (eAbs 0x2B 0 0x10000E00 ++ (eShImm 5 0 4 ++ (eAbs 0x8B 1 0x10000E18 ++
    ((if kind then eAbs 0x03 1 0x10000F98 else []) ++ btsQwordT))))

/-- `emit-mcgc-set-start-bit` (`kind` false); the cons-kind routine without its `ret` (true). -/
def markT (kind : Bool) (r : Nat) : List UInt8 :=
  ePush 0 ++ (ePush 1 ++ (ePush 2 ++ (setBitT kind r ++ (ePop 2 ++ (ePop 1 ++ ePop 0)))))

/-! ## What they do -/

/-- The granule of the object at `a`. -/
def granule (mem : Nat → UInt8) (a : UInt64) : UInt64 := (a - read64 mem pageBaseA) >>> 4

/-- The bitmap word that holds the granule's bit. -/
def bitWord (kind : Bool) (mem : Nat → UInt8) (a : UInt64) : UInt64 :=
  read64 mem bitmapA + (if kind then read64 mem kindDeltaA else 0) + (granule mem a >>> 6) <<< 3

/-- Memory with the bit of the object at `a` set. -/
def setBit (kind : Bool) (mem : Nat → UInt8) (a : UInt64) : Nat → UInt8 :=
  write64 mem (bitWord kind mem a) (read64 mem (bitWord kind mem a) ||| 1 <<< (granule mem a &&& 63))

/-! ## The instructions -/

theorem Seg.oneX {c : List UInt8} {i : Instr} {R : X → X → Prop}
    (hd : ∀ here rest, fetch here (c ++ rest) = some (i, c.length))
    (hex : ∀ m : X, ∃ m', Exec (m.rip + c.length) i m m')
    (hrip : ∀ m m' : X, Exec (m.rip + c.length) i m m' → m'.rip = m.rip + c.length)
    (hR : ∀ m m' : X, Exec (m.rip + c.length) i m m' → R m m') : Seg c R := by
  intro code rest base a hb hdrop m hm
  refine Reaches.atF hm hb (by rw [hdrop]; exact hd a rest) (hm ▸ hex m) fun m' hx => ?_
  subst hm
  exact .done ⟨hrip m m' hx, hR m m' hx⟩

theorem seg_subPage : Seg (eAbs 0x2B 0 0x10000E00) (fun m m' =>
    m'.reg = upd m.reg 0 (m.reg 0 - read64 m.mem pageBaseA) ∧ m'.mem = m.mem) :=
  Seg.oneX (i := .aluAbs .sub 0 pageBaseA) (fun _ _ => rfl) (fun _ => ⟨_, .aluAbs (by decide)⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩)

theorem seg_loadBitmap : Seg (eAbs 0x8B 1 0x10000E18) (fun m m' =>
    m'.reg = upd m.reg 1 (read64 m.mem bitmapA) ∧ m'.mem = m.mem) :=
  Seg.oneX (i := .loadAbs 1 bitmapA) (fun _ _ => rfl) (fun _ => ⟨_, .loadAbs⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩)

theorem seg_addDelta (kind : Bool) : Seg (if kind then eAbs 0x03 1 0x10000F98 else []) (fun m m' =>
    m'.reg = upd m.reg 1 (m.reg 1 + if kind then read64 m.mem kindDeltaA else 0) ∧ m'.mem = m.mem) := by
  cases kind with
  | false =>
    refine Seg.nil.mono fun m m' h => ?_
    subst h
    refine ⟨funext fun q => ?_, rfl⟩
    by_cases hq : q = 1 <;> simp [upd, hq]
  | true =>
    exact Seg.oneX (i := .aluAbs .add 1 kindDeltaA) (fun _ _ => rfl) (fun _ => ⟨_, .aluAbs (by decide)⟩)
      (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩)

theorem seg_bts : Seg eBtsDA (fun m m' =>
    m'.reg = upd m.reg 2 (m.reg 2 ||| 1 <<< (m.reg 0 &&& 63)) ∧ m'.mem = m.mem) :=
  Seg.oneX (i := .bts 2 0) (fun _ _ => rfl)
    (fun m => ⟨_, .bts (zf := m.zf) (sf := m.sf) (cf := m.cf) (of := m.of)⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩)

/-- Only RAX, RCX and RDX changed. -/
def Only3 (m m' : X) : Prop := ∀ q, q ≠ 0 → q ≠ 1 → q ≠ 2 → m'.reg q = m.reg q

theorem writeN8 (m : Nat → UInt8) (a v : UInt64) : writeN m a v 8 = write64 m a v := rfl

theorem seg_btsQword : Seg btsQwordT (fun m m' => Only3 m m' ∧
    m'.mem = write64 m.mem (m.reg 1 + (m.reg 0 >>> 6) <<< 3)
      (read64 m.mem (m.reg 1 + (m.reg 0 >>> 6) <<< 3) ||| 1 <<< (m.reg 0 &&& 63))) := by
  refine (Seg.seq (seg_movRR (d := 2) (s := 0) (by decide) (by decide)) <|
    Seg.seq (seg_shImm .shr (d := 2) (by decide) (n := 6) (by decide)) <|
    Seg.seq (seg_shImm .shl (d := 2) (by decide) (n := 3) (by decide)) <|
    Seg.seq (seg_alu (op := .add) (by decide) (d := 1) (s := 2) (by decide) (by decide)) <|
    Seg.seq (seg_aluImm (op := .and) (by decide) (r := 0) (by decide) (imm := 63) (by decide) (by decide)) <|
    Seg.seq (seg_loadM (d := 2) (base := 1) (by decide) (by decide) (off := 0) (by decide) (by decide)) <|
    Seg.seq seg_bts (seg_storeM (base := 1) (s := 2) (by decide) (by decide) (off := 0) (by decide) (by decide))).mono ?_
  rintro m m' ⟨m1, h1, m2, ⟨r2, e2⟩, m3, ⟨r3, e3⟩, m4, h4, m5, ⟨r5, e5⟩, m6, h6, m7, ⟨r7, e7⟩, r8, _, e8⟩
  have r1 : m1.reg = upd m.reg 2 (m.reg 0) := by rw [h1]
  have e1 : m1.mem = m.mem := by rw [h1]
  have r4 : m4.reg = upd m3.reg 1 (m3.reg 1 + m3.reg 2) := by rw [h4]; rfl
  have e4 : m4.mem = m3.mem := by rw [h4]; rfl
  have r6 : m6.reg = upd m5.reg 2 (read64 m5.mem (m5.reg 1 + wOfInt 0)) := by rw [h6]
  have e6 : m6.mem = m5.mem := by rw [h6]
  have z : wOfInt 0 = 0 := by decide
  have i63 : wOfInt 63 = 63 := by decide
  have c6 : (UInt8.ofNat 6).toUInt64 &&& 63 = 6 := by decide
  have c3 : (UInt8.ofNat 3).toUInt64 &&& 63 = 3 := by decide
  refine ⟨fun q a b c => ?_, ?_⟩
  · rw [r8, r7, upd_ne c, r6, upd_ne c, r5, upd_ne a, r4, upd_ne b, r3, upd_ne c, r2, upd_ne c, r1, upd_ne c]
  · rw [e8, writeN8, e7, e6, e5, e4, e3, e2, e1, r7, r6, r5, r4, r3, r2, r1]
    simp [upd, z, i63, Sh.val, Alu.val, c6, c3, UInt64.and_assoc, e5, e4, e3, e2, e1]

theorem seg_setBit (kind : Bool) {r : Nat} (hr : r < 16) : Seg (setBitT kind r) (fun m m' =>
    Only3 m m' ∧ m'.mem = setBit kind m.mem (m.reg r)) := by
  refine (Seg.seq (seg_movRR (d := 0) (s := r) (by decide) hr) <| Seg.seq seg_subPage <|
    Seg.seq (seg_shImm .shr (d := 0) (by decide) (n := 4) (by decide)) <| Seg.seq seg_loadBitmap <|
    Seg.seq (seg_addDelta kind) seg_btsQword).mono ?_
  rintro m m' ⟨m1, h1, m2, ⟨r2, e2⟩, m3, ⟨r3, e3⟩, m4, ⟨r4, e4⟩, m5, ⟨r5, e5⟩, o6, e6⟩
  have r1 : m1.reg = upd m.reg 0 (m.reg r) := by rw [h1]
  have e1 : m1.mem = m.mem := by rw [h1]
  have c4 : (UInt8.ofNat 4).toUInt64 &&& 63 = 4 := by decide
  have g0 : m5.reg 0 = granule m.mem (m.reg r) := by
    rw [r5, r4, r3, r2, r1, e1]; simp [upd, Sh.val, c4, granule]
  have g1 : m5.reg 1 = read64 m.mem bitmapA + (if kind then read64 m.mem kindDeltaA else 0) := by
    rw [r5, e4, r4, e3, e2, e1]; simp [upd]
  have e5' : m5.mem = m.mem := by rw [e5, e4, e3, e2, e1]
  refine ⟨fun q a b c => ?_, ?_⟩
  · rw [o6 q a b c, r5, upd_ne b, r4, upd_ne b, r3, upd_ne a, r2, upd_ne a, r1, upd_ne a]
  · rw [e6, g0, g1, e5']; rfl

/-! ## With the pushes and pops -/

theorem sub_sub' (a b c : UInt64) : a - b - c = a - (b + c) := by
  have := toNat_lt64 a; have := toNat_lt64 b; have := toNat_lt64 c
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_sub, UInt64.toNat_add, Nat.reducePow]
  omega

/-- Memory after the three pushes. -/
def push3 (m : X) : Nat → UInt8 :=
  write64 (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 0)) (m.reg 4 - 16) (m.reg 1)) (m.reg 4 - 24) (m.reg 2)

/-- The three words below RSP are none of the collector's words, nor the bitmap word. -/
def MarkOk (kind : Bool) (a : UInt64) (m : X) : Prop :=
  ∀ k : UInt64, k = 8 ∨ k = 16 ∨ k = 24 → Dj (m.reg 4 - k) pageBaseA ∧ Dj (m.reg 4 - k) bitmapA ∧
    Dj (m.reg 4 - k) kindDeltaA ∧ Dj (m.reg 4 - k) (bitWord kind m.mem a)

theorem dj_sub (p : UInt64) : Dj (p - 8) (p - 16) ∧ Dj (p - 8) (p - 24) ∧ Dj (p - 16) (p - 24) := by
  have := toNat_lt64 p
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow] <;> omega

/-- Setting an object-start or cons-kind bit: every register is as it was, and memory is the
old memory with the three pushed words and the bit. -/
theorem mark_seg (kind : Bool) {r : Nat} (hr : r < 16) (hr4 : r ≠ 4) : Seg (markT kind r) (fun m m' =>
    MarkOk kind (m.reg r) m → m'.reg = m.reg ∧
      m'.mem = write64 (push3 m) (bitWord kind m.mem (m.reg r))
        (read64 m.mem (bitWord kind m.mem (m.reg r)) ||| 1 <<< (granule m.mem (m.reg r) &&& 63))) := by
  refine (Seg.seq (seg_push (r := 0) (by decide)) <| Seg.seq (seg_push (r := 1) (by decide)) <|
    Seg.seq (seg_push (r := 2) (by decide)) <| Seg.seq (seg_setBit kind hr) <|
    Seg.seq (seg_pop (r := 2) (by decide) (by decide)) <|
    Seg.seq (seg_pop (r := 1) (by decide) (by decide)) (seg_pop (r := 0) (by decide) (by decide))).mono ?_
  rintro m m' ⟨m1, h1, m2, h2, m3, h3, m4, ⟨o4, e4⟩, m5, h5, m6, h6, h7⟩ hok
  have r1 : m1.reg = upd m.reg 4 (m.reg 4 - 8) := by rw [h1]
  have e1 : m1.mem = write64 m.mem (m.reg 4 - 8) (m.reg 0) := by rw [h1]
  have s2 : m1.reg 4 - 8 = m.reg 4 - 16 := by rw [r1, upd_eq, sub_sub']; rfl
  have r2 : m2.reg = upd m1.reg 4 (m.reg 4 - 16) := by rw [h2]; simp only [s2]
  have e2 : m2.mem = write64 m1.mem (m.reg 4 - 16) (m.reg 1) := by
    rw [h2]; simp only [s2]; rw [r1, upd_ne (by decide)]
  have s3 : m2.reg 4 - 8 = m.reg 4 - 24 := by rw [r2, upd_eq, sub_sub']; rfl
  have r3 : m3.reg = upd m2.reg 4 (m.reg 4 - 24) := by rw [h3]; simp only [s3]
  have e3 : m3.mem = push3 m := by
    rw [h3]; simp only [s3]; rw [e2, e1, r2, upd_ne (by decide), r1, upd_ne (by decide)]; rfl
  have k3 : ∀ q, q ≠ 4 → m3.reg q = m.reg q := fun q h => by
    rw [r3, upd_ne h, r2, upd_ne h, r1, upd_ne h]
  -- the collector's words read through the pushes
  have rd : ∀ b, Dj (m.reg 4 - 8) b → Dj (m.reg 4 - 16) b → Dj (m.reg 4 - 24) b →
      read64 (push3 m) b = read64 m.mem b := fun b a1 a2 a3 => by
    unfold push3; rw [read64_write64_dj _ _ a3, read64_write64_dj _ _ a2, read64_write64_dj _ _ a1]
  obtain ⟨p1, b1, d1, w1⟩ := hok 8 (by simp)
  obtain ⟨p2, b2, d2, w2⟩ := hok 16 (by simp)
  obtain ⟨p3, b3, d3, w3⟩ := hok 24 (by simp)
  have gr : granule (push3 m) (m.reg r) = granule m.mem (m.reg r) := by
    unfold granule; rw [rd _ p1 p2 p3]
  have bw : bitWord kind (push3 m) (m.reg r) = bitWord kind m.mem (m.reg r) := by
    unfold bitWord; rw [gr, rd _ b1 b2 b3, rd _ d1 d2 d3]
  have e4' : m4.mem = write64 (push3 m) (bitWord kind m.mem (m.reg r))
      (read64 m.mem (bitWord kind m.mem (m.reg r)) ||| 1 <<< (granule m.mem (m.reg r) &&& 63)) := by
    rw [e4, e3, k3 r hr4]; unfold setBit; rw [bw, gr, rd _ w1 w2 w3]
  obtain ⟨j1, j2, j3⟩ := dj_sub (m.reg 4)
  have m44 : m4.reg 4 = m.reg 4 - 24 := by rw [o4 4 (by decide) (by decide) (by decide), r3, upd_eq]
  have q2 : read64 m4.mem (m.reg 4 - 24) = m.reg 2 := by
    rw [e4', read64_write64_dj _ _ w3.symm]; unfold push3; rw [read64_write64]
  have q1 : read64 m4.mem (m.reg 4 - 16) = m.reg 1 := by
    rw [e4', read64_write64_dj _ _ w2.symm]; unfold push3
    rw [read64_write64_dj _ _ j3.symm, read64_write64]
  have q0 : read64 m4.mem (m.reg 4 - 8) = m.reg 0 := by
    rw [e4', read64_write64_dj _ _ w1.symm]; unfold push3
    rw [read64_write64_dj _ _ j2.symm, read64_write64_dj _ _ j1.symm, read64_write64]
  have a1 : m.reg 4 - 24 + 8 = m.reg 4 - 16 := by
    rw [show (24 : UInt64) = 16 + 8 by decide, ← sub_sub', UInt64.sub_add_cancel]
  have a2 : m.reg 4 - 16 + 8 = m.reg 4 - 8 := by
    rw [show (16 : UInt64) = 8 + 8 by decide, ← sub_sub', UInt64.sub_add_cancel]
  have r5 : m5.reg = upd (upd m4.reg 4 (m.reg 4 - 16)) 2 (m.reg 2) := by
    rw [h5]; simp only [m44, a1, q2]
  have e5 : m5.mem = m4.mem := by rw [h5]
  have m54 : m5.reg 4 = m.reg 4 - 16 := by rw [r5, upd_ne (by decide), upd_eq]
  have r6 : m6.reg = upd (upd m5.reg 4 (m.reg 4 - 8)) 1 (m.reg 1) := by
    rw [h6]; simp only [m54, a2, e5, q1]
  have e6 : m6.mem = m4.mem := by rw [h6]; exact e5
  have m64 : m6.reg 4 = m.reg 4 - 8 := by rw [r6, upd_ne (by decide), upd_eq]
  have r7 : m'.reg = upd (upd m6.reg 4 (m.reg 4)) 0 (m.reg 0) := by
    rw [h7]; simp only [m64, e6, q0, UInt64.sub_add_cancel]
  refine ⟨funext fun q => ?_, by rw [h7]; exact e6.trans e4'⟩
  rw [r7]
  by_cases h0 : q = 0
  · rw [h0, upd_eq]
  rw [upd_ne h0]
  by_cases h4 : q = 4
  · rw [h4, upd_eq]
  rw [upd_ne h4, r6]
  by_cases h1 : q = 1
  · rw [h1, upd_eq]
  rw [upd_ne h1, upd_ne h4, r5]
  by_cases h2 : q = 2
  · rw [h2, upd_eq]
  rw [upd_ne h2, upd_ne h4, o4 q h0 h1 h2, k3 q h4]

/-! ## The call of the cons-kind routine -/

theorem fetch_call (here : Nat) (rest : List UInt8) {off : Int} (h1 : -2^31 ≤ off) (h2 : off < 2^31) :
    fetch here (eCallTo off ++ rest) = some (.call (((here + 5 : Nat) : Int) + off), 5) := by
  have hn : decode here (eCallTo off ++ rest) = none := rfl
  have hx : decodeX here (eCallTo off ++ rest) =
      (rd32 (le32 off ++ rest)).map fun d => (.call (here + 5 + sxI32 d), 5) := rfl
  unfold fetch
  rw [hn]
  show decodeX here _ = _
  rw [hx, rd32_le32, Option.map_some, sxI32_imm off h1 h2]
  rfl

theorem fetch_ret (here : Nat) (rest : List UInt8) : fetch here ([0xC3] ++ rest) = some (.ret, 1) := rfl

/-- The four words below RSP (the return address and the routine's three pushes) are none of
the collector's words, nor the bitmap word. -/
def CallOk (a : UInt64) (m : X) : Prop :=
  ∀ k : UInt64, k = 8 ∨ k = 16 ∨ k = 24 ∨ k = 32 → Dj (m.reg 4 - k) pageBaseA ∧ Dj (m.reg 4 - k) bitmapA ∧
    Dj (m.reg 4 - k) kindDeltaA ∧ Dj (m.reg 4 - k) (bitWord true m.mem a)

/-- The call, as the routine's first instruction finds it. -/
def called (m : X) (next : Nat) : X :=
  { m with reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (UInt64.ofNat next) }

/-- `call` of the shared cons-kind setter from a cons whose raw address is in R12: it comes
back to the byte after the call with every register as it was, and memory is the old memory
with the four words below RSP written and the cons's bit set. -/
theorem callKind {code rest rest' : List UInt8} {base a T : Nat} {off : Int} (h1 : -2^31 ≤ off)
    (h2 : off < 2^31) (hb : base ≤ a) (hd : code.drop (a - base) = eCallTo off ++ rest)
    (hT : ((a + 5 : Nat) : Int) + off = T) (hbT : base ≤ T)
    (hdT : code.drop (T - base) = markT true 12 ++ ([0xC3] ++ rest')) (ha : a + 5 < 2 ^ 64)
    {m : X} (hm : m.rip = a) (hok : CallOk (m.reg 12) m) :
    Reaches code base (fun m' => m'.rip = a + 5 ∧ m'.reg = m.reg ∧
      m'.mem = write64 (push3 (called m (a + 5))) (bitWord true m.mem (m.reg 12))
        (read64 m.mem (bitWord true m.mem (m.reg 12)) ||| 1 <<< (granule m.mem (m.reg 12) &&& 63))) m := by
  refine Reaches.atF hm hb (by rw [hd]; exact fetch_call a rest h1 h2) ⟨_, .call⟩ fun m1 hx => ?_
  cases hx
  obtain ⟨p0, b0, d0, w0⟩ := hok 8 (by simp)
  have c12 : (called m (a + 5)).reg 12 = m.reg 12 := by simp [called, upd]
  have c4 : (called m (a + 5)).reg 4 = m.reg 4 - 8 := by simp [called, upd]
  have cm : (called m (a + 5)).mem = write64 m.mem (m.reg 4 - 8) (UInt64.ofNat (a + 5)) := rfl
  -- the collector's words read through the return address
  have gr : granule (called m (a + 5)).mem (m.reg 12) = granule m.mem (m.reg 12) := by
    unfold granule; rw [cm, read64_write64_dj _ _ p0]
  have bw : bitWord true (called m (a + 5)).mem (m.reg 12) = bitWord true m.mem (m.reg 12) := by
    unfold bitWord; rw [gr, cm, read64_write64_dj _ _ b0, read64_write64_dj _ _ d0]
  have bv : read64 (called m (a + 5)).mem (bitWord true m.mem (m.reg 12)) =
      read64 m.mem (bitWord true m.mem (m.reg 12)) := by rw [cm, read64_write64_dj _ _ w0]
  have ok1 : MarkOk true (m.reg 12) (called m (a + 5)) := by
    intro k hk
    rw [c4, bw, sub_sub']
    exact hok (8 + k) (by rcases hk with rfl | rfl | rfl <;> decide)
  -- the routine
  refine (mark_seg true (r := 12) (by decide) (by decide) code ([0xC3] ++ rest') base T hbT hdT
    { called m (a + 5) with rip := (((a + 5 : Nat) : Int) + off).toNat } (by rw [hT]; rfl)).trans ?_
  rintro m2 ⟨r2, hR⟩
  obtain ⟨g2, e2⟩ := hR (by rw [show (X.reg _) 12 = m.reg 12 from c12]; exact ok1)
  have e2' : m2.mem = write64 (push3 (called m (a + 5))) (bitWord true m.mem (m.reg 12))
      (read64 m.mem (bitWord true m.mem (m.reg 12)) ||| 1 <<< (granule m.mem (m.reg 12) &&& 63)) := by
    rw [e2]
    show write64 (push3 (called m (a + 5))) (bitWord true (called m (a + 5)).mem ((called m (a + 5)).reg 12))
      (read64 (called m (a + 5)).mem (bitWord true (called m (a + 5)).mem ((called m (a + 5)).reg 12)) |||
        1 <<< (granule (called m (a + 5)).mem ((called m (a + 5)).reg 12) &&& 63)) = _
    rw [c12, bw, gr, bv]
  have g2' : m2.reg = (called m (a + 5)).reg := g2
  -- the return address is still there
  have back : read64 m2.mem (m.reg 4 - 8) = UInt64.ofNat (a + 5) := by
    obtain ⟨j1, j2, j3⟩ := dj_sub (m.reg 4)
    have far : ∀ k : UInt64, k = 8 ∨ k = 16 ∨ k = 24 → Dj (m.reg 4 - 8 - k) (m.reg 4 - 8) := by
      intro k hk
      have := toNat_lt64 (m.reg 4 - 8)
      rcases hk with rfl | rfl | rfl <;> constructor <;>
        simp only [UInt64.toNat_sub (m.reg 4 - 8), UInt64.toNat_sub (_ - _) (m.reg 4 - 8), UInt64.reduceToNat, Nat.reducePow] <;> omega
    rw [e2', read64_write64_dj _ _ w0.symm]
    unfold push3
    rw [c4, read64_write64_dj _ _ (far 24 (by simp)), read64_write64_dj _ _ (far 16 (by simp)),
      read64_write64_dj _ _ (far 8 (by simp)), cm, read64_write64]
  refine Reaches.atF r2 (by omega) (by rw [drop_at hbT hdT]; exact fetch_ret _ rest') ⟨_, .ret⟩ fun m3 hx => ?_
  cases hx
  have m24 : m2.reg 4 = m.reg 4 - 8 := by rw [g2', c4]
  refine .done ⟨?_, funext fun q => ?_, e2'⟩
  · show (read64 m2.mem (m2.reg 4)).toNat = a + 5
    rw [m24, back, UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha]
  · show upd m2.reg 4 (m2.reg 4 + 8) q = m.reg q
    by_cases h4 : q = 4
    · rw [h4, upd_eq, m24, UInt64.sub_add_cancel]
    · rw [upd_ne h4, g2']; exact upd_ne h4 _

end Mvmproof
