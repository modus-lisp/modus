import Mvmproof.Proofs.CoEntry
import Mvmproof.CoBindBody

/-!
# A dynamic binding on a coroutine

A coroutine has a binding stack of its own: a block of words in its window (`next` and `depth`), the entries, key and value, with
the index cache after them, and a filter of 4096 counters.  `%dynbind` pushes an entry, `%dynunbind` pops it.  What the helpers of the two do
is said here in the constants of one binding (`Bp`): the depth `D` before it (a fixnum word), its key, the filter's count `v` of the key's counter.
`W`, what the code writes, has all of the stack in it but the counters of `*co-ctl*` and `*co-value*`.
-/
namespace Mvmproof.Co.Bind
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co

/-- `y` is one of the `n` bytes from `a` on. -/
def _root_.Mvmproof.Co.Rg (a n : Nat) (y : UInt64) : Prop := a ≤ y.toNat ∧ y.toNat < a + n

/-- A coroutine's binding stack: its FS base, the extension's word (entry 0's address, twice), the word below it (the capacity, twice), the filter's word;
and one binding: the depth before it (twice), its key, the count of its counter before. -/
structure Bp where
  f0 : UInt64
  ex : UInt64
  cw : UInt64
  wf : UInt64
  D : UInt64
  key : UInt64
  v : UInt64
  /-- the frame's slots, slot `i` the variable `100 + i` (`Lb`) -/
  sg : Nat → UInt64 := fun _ => 0
  /-- for the look-up of a key that is bound: its entry, the value there -/
  ix : Nat := 0
  vv : UInt64 := 0

/-- The entry's address, twice. -/
def Bp.N (b : Bp) : UInt64 := UInt64.ofNat (b.ex.toNat + 16 * b.D.toNat)
/-- The window block, twice. -/
def Bp.bk (b : Bp) : UInt64 := UInt64.ofNat (2 * b.f0.toNat + 536870912)
/-- The key's counter; its slot in the cache, twice; the words `next` and `depth`. -/
def Bp.fa (b : Bp) : UInt64 := UInt64.ofNat (((b.key &&& 8190).toNat + b.wf.toNat) / 2)
def Bp.ca (b : Bp) : UInt64 := UInt64.ofNat (16 * b.cw.toNat + 2 * (b.key &&& 1022).toNat + b.ex.toNat)
/-- The word that remembers a key looked for in vain, one of 64: with 65535 in the key's place in the cache it says that the key is not bound. -/
def Bp.nk (b : Bp) : UInt64 := UInt64.ofNat (b.f0.toNat + 268438656 + 4 * (b.key &&& 126).toNat)
def Bp.nx (b : Bp) : UInt64 := b.f0 + 268438608
def Bp.dp (b : Bp) : UInt64 := b.f0 + 268438616
/-- Entry `j`'s key word; the value of the key's entry, its address twice; what a read makes of it. -/
def Bp.ek (b : Bp) (j : Nat) : UInt64 := UInt64.ofNat (b.ex.toNat / 2 + 16 * j)
def Bp.va (b : Bp) : UInt64 := UInt64.ofNat (b.ex.toNat + 32 * b.ix + 16)
def Bp.un (b : Bp) : UInt64 := if b.vv = 195932341 then nilWord else b.vv

/-- The numbers are in range, and the three areas apart. -/
structure Num (b : Bp) : Prop where
  f1 : 2 ^ 32 ≤ b.f0.toNat
  f2 : b.f0.toNat < 2 ^ 47
  ex0 : b.ex.toNat % 2 = 0
  ex1 : 2 ^ 17 ≤ b.ex.toNat
  ex2 : b.ex.toNat < 2 ^ 48
  cw0 : b.cw.toNat % 2 = 0
  cw2 : b.cw.toNat ≤ 131070
  wf0 : b.wf.toNat % 2 = 0
  wf1 : 0 < b.wf.toNat
  wf2 : b.wf.toNat < 2 ^ 48
  D0 : b.D.toNat % 2 = 0
  D1 : b.D.toNat + 128 < b.cw.toNat
  k0 : b.key.toNat % 2 = 0
  k1 : b.key.toNat < 2 ^ 32
  v1 : b.v.toNat < 254
  s1 : b.f0.toNat + 268438624 ≤ b.ex.toNat / 2 ∨ b.ex.toNat / 2 + 8 * b.cw.toNat + 1024 ≤ b.f0.toNat + 268438608
  s2 : b.f0.toNat + 268438624 ≤ b.wf.toNat / 2 ∨ b.wf.toNat / 2 + 4096 ≤ b.f0.toNat + 268438608
  s3 : b.ex.toNat / 2 + 8 * b.cw.toNat + 1024 ≤ b.wf.toNat / 2 ∨ b.wf.toNat / 2 + 4096 ≤ b.ex.toNat / 2

section
variable (E : Env) (gc : Bool) (W : UInt64 → Prop) (G : Gc) (p : Gp) (b : Bp) (fs : UInt64) (M : Nat → UInt8)

/-- What a binding does not change. -/
structure Bk : Prop where
  fs_ : fs = b.f0
  g : GI E gc W G p fs M
  co : GCo E W p fs M
  wfe : p.wf = b.wf
  exw : Wd E W fs M (b.f0 + 268438624) 8 b.ex
  cap : Wd E W fs M (UInt64.ofNat (b.ex.toNat / 2 - 8)) 8 b.cw
  num : Num b
  w1 : ∀ y, Rg (b.f0.toNat + 268438608) 16 y → W y
  w2 : ∀ y, Rg (b.ex.toNat / 2) (8 * b.cw.toNat + 1024) y → W y
  w3 : W b.fa
  w4 : ∀ y, Rg (b.f0.toNat + 268438656) 512 y → W y

/-- Before the binding, and after it. -/
def Pre : Prop := readZ M b.nx 8 = b.N ∧ readZ M b.dp 8 = b.D
def Cnt : Prop := readZ M b.fa 1 = b.v
def Post : Prop := readZ M b.nx 8 = b.N + 32 ∧ readZ M b.dp 8 = b.D + 2 ∧ readZ M (shrW b.N 1) 8 = b.key
def Cnt1 : Prop := readZ M b.fa 1 = b.v + 1
/-- The key is bound, once: by entry `ix`. -/
structure Ent : Prop where
  lt : b.ix < b.D.toNat / 2
  ev : ∀ j, j < b.D.toNat / 2 → (readZ M (b.ek j) 8).toNat % 2 = 0
  key : ∀ j, j < b.D.toNat / 2 → (readZ M (b.ek j) 8 = b.key ↔ j = b.ix)
  val : readZ M (shrW b.va 1) 8 = b.vv
  cn : 0 < b.v.toNat
  nm : readZ M (shrW b.ca 1) 2 = 65535 → readZ M b.nk 8 ≠ b.key

/-- Facts: 0 `Bk`, 1 `Pre`, 2 `Cnt`, 4 `Post`, 5 `Cnt1`, 8 `Ent`.  Variables from 25 on: the constants of the binding. -/
def Lb : Amb where
  I := fun i fs M _ => match i with
    | 0 => Bk E gc W G p b fs M
    | 1 => Pre b M
    | 2 => Cnt b M
    | 4 => Post b M
    | 5 => Cnt1 b M
    | 8 => Ent b M
    | _ => True
  X := fun i => match i with
    | 25 => b.bk | 26 => b.ex | 27 => b.D | 28 => b.N | 29 => b.key | 30 => b.cw | 31 => b.wf | 32 => b.fa | 33 => b.ca | 34 => b.v | 35 => b.nx | 36 => b.dp | 37 => b.va | 38 => UInt64.ofNat (b.ix + 1) | 39 => b.vv | 40 => b.un
    | i => b.sg (i - 100)
end

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {b : Bp} {fs : UInt64} {M : Nat → UInt8} {P : Prog}

theorem nt_sar {a : UInt64} {n : Nat} (hn : n < 64) (h : a.toNat < 2 ^ 63) : (sarW a n).toNat = a.toNat / 2 ^ n := by
  have h1 : ival (sarW a n) = ival a / ((2 ^ n : Nat) : Int) := by
    unfold ival sarW
    rw [show min n 63 = n by omega, show ∀ y : Int64, y.toUInt64.toInt64 = y from fun y => rfl]
    simp only [Int64.toInt, Int64.toBitVec_shiftRight]
    have h3 : (Int64.toBitVec n.toUInt64.toInt64).smod 64 = BitVec.ofNat 64 n := by
      have : ∀ m : _root_.Fin 64, (Int64.toBitVec m.val.toUInt64.toInt64).smod 64 = BitVec.ofNat 64 m.val := by decide +kernel
      exact this ⟨n, hn⟩
    rw [h3, BitVec.sshiftRight', BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [ival_eq, ival_eq, if_pos h] at h1
  have := toNat_lt64 (sarW a n)
  have e : ((a.toNat : Int) / ((2 ^ n : Nat) : Int)) = ((a.toNat / 2 ^ n : Nat) : Int) := rfl
  rw [e] at h1
  generalize a.toNat / 2 ^ n = q at h1 ⊢
  split at h1 <;> omega
theorem ofN {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by simp; omega

theorem and_le (a b : UInt64) : (a &&& b).toNat ≤ b.toNat := by rw [UInt64.toNat_and]; exact Nat.and_le_right
theorem and_ev {a b : UInt64} (h : a.toNat % 2 = 0) : (a &&& b).toNat % 2 = 0 := by
  rw [UInt64.toNat_and, ← Nat.and_one_is_mod, Nat.and_assoc, Nat.and_comm b.toNat, ← Nat.and_assoc, Nat.and_one_is_mod, h, Nat.zero_and]

/-- The constants as numbers. -/
structure Nums (b : Bp) : Prop extends Num b where
  N : b.N.toNat = b.ex.toNat + 16 * b.D.toNat
  bk : b.bk.toNat = 2 * b.f0.toNat + 536870912
  a0 : (b.key &&& 8190).toNat % 2 = 0
  a1 : (b.key &&& 8190).toNat ≤ 8190
  c0 : (b.key &&& 1022).toNat % 2 = 0
  c1 : (b.key &&& 1022).toNat ≤ 1022
  fa : b.fa.toNat = ((b.key &&& 8190).toNat + b.wf.toNat) / 2
  ca : b.ca.toNat = 16 * b.cw.toNat + 2 * (b.key &&& 1022).toNat + b.ex.toNat
  nx : b.nx.toNat = b.f0.toNat + 268438608
  dp : b.dp.toNat = b.f0.toNat + 268438616

theorem Num.nums (h : Num b) : Nums b := by
  have a1 : (b.key &&& 8190).toNat ≤ 8190 := and_le _ _
  have c1 : (b.key &&& 1022).toNat ≤ 1022 := and_le _ _
  obtain ⟨f1, f2, ex0, ex1, ex2, cw0, cw2, wf0, wf1, wf2, D0, D1, k0, k1, v1, s1, s2, s3⟩ := id h
  refine ⟨h, ofN (by omega), ofN (by omega), and_ev k0, a1, and_ev k0, c1, ofN (by omega), ofN (by omega), ?_, ?_⟩
  · exact nt_add (by show _ + 268438608 < _; omega)
  · exact nt_add (by show _ + 268438616 < _; omega)

/-- The bytes at `a` are among those of an area. -/
theorem rg {a : UInt64} {n s l : Nat} (h1 : s ≤ a.toNat) (h2 : a.toNat + n ≤ s + l) (h3 : a.toNat + n ≤ 2 ^ 64) (h4 : n ≤ 256) : ∀ i : Nat, i < n → Rg s l (a + i.toUInt64) := fun i hi => by
  have e : (a + i.toUInt64).toNat = a.toNat + i := by rw [nt_add (by rw [toU32 (by omega)]; omega), toU32 (by omega)]
  unfold Rg; omega

/-- Bytes written elsewhere. -/
theorem rd_away {M : Nat → UInt8} {a c v : UInt64} {n k : Nat} (h : a.toNat + n ≤ c.toNat ∨ c.toNat + k ≤ a.toNat) (h1 : a.toNat + n ≤ 2 ^ 64) (h2 : c.toNat + k ≤ 2 ^ 64) (h4 : n ≤ 256) :
    readZ (writeN M c v k) a n = readZ M a n := readZ_congr fun i hi => writeN_other _ _ _ _ _ (by
  have e : (a + i.toUInt64).toNat = a.toNat + i := by rw [nt_add (by rw [toU32 (by omega)]; omega), toU32 (by omega)]
  have := toNat_lt64 c
  rw [UInt64.toNat_sub, e]; omega)
theorem rd_same {M : Nat → UInt8} (a v : UInt64) : readZ (writeN M a v 8) a 8 = v := by rw [readZ_8]; exact read64_write64 _ _ _
theorem rd_byte {M : Nat → UInt8} (a : UInt64) {v : UInt64} (h : v.toNat < 256) : readZ (writeN M a v 1) a 1 = v := by
  have h1 := writeN_at M a v (w := 1) (i := 0) (by decide) (by decide)
  have e : a + (0 : Nat).toUInt64 = a := UInt64.add_zero _
  rw [e] at h1
  apply u64_eq
  simp only [readZ, List.range, List.range.loop, List.foldr, e]
  rw [h1]; simp; omega

theorem rd_half {M : Nat → UInt8} (a : UInt64) {v : UInt64} (h : v.toNat < 65536) : readZ (writeN M a v 2) a 2 = v := by
  have h0 := writeN_at M a v (w := 2) (i := 0) (by decide) (by decide)
  have h1 := writeN_at M a v (w := 2) (i := 1) (by decide) (by decide)
  apply u64_eq
  simp only [readZ, List.range, List.range.loop, List.foldr]
  rw [h0, h1]; simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; omega
theorem and_ev' {a b : UInt64} (h : b.toNat % 2 = 0) : (a &&& b).toNat % 2 = 0 := by
  rw [UInt64.toNat_and, ← Nat.and_one_is_mod, Nat.and_assoc, Nat.and_one_is_mod, h, Nat.and_zero]

theorem Bk.keep {M' : Nat → UInt8} (h : Bk E gc W G p b fs M) (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) : Bk E gc W G p b fs M' where
  fs_ := h.fs_
  g := h.g.keep hM
  co := by
    have k : ∀ {a n v}, Wd E W fs M a n v → Wd E W fs M' a n v := fun h => h.keep hM
    exact ⟨h.co.md, h.co.lo, h.co.hi, k h.co.self, h.co.ext.imp fun _ h => ⟨h.1, k h.2⟩, k h.co.wide, h.co.wf, k h.co.f1, k h.co.f2⟩
  wfe := h.wfe
  exw := h.exw.keep hM
  cap := h.cap.keep hM
  num := h.num
  w1 := h.w1
  w2 := h.w2
  w3 := h.w3
  w4 := h.w4

/-- What was written is `W`'s. -/
theorem Bk.put (h : Bk E gc W G p b fs M) {a : UInt64} {n : Nat} (hw : ∀ i : Nat, i < n → W (a + i.toUInt64)) (hn : n ≤ 8) (v : UInt64) : Bk E gc W G p b fs (writeN M a v n) :=
  h.keep fun y _ hy => writeN_other _ _ _ _ _ (Nat.le_of_not_lt fun hl => by
    have := hw _ hl
    have hs : (y - a).toNat < 8 := by omega
    rw [show a + (y - a).toNat.toUInt64 = y from by
      have e : (y - a).toNat.toUInt64 = y - a := by simp
      rw [e]; rw [UInt64.add_comm]; exact UInt64.sub_add_cancel _ _] at this
    exact hy this)

theorem Bk.rd (h : Bk E gc W G p b fs M) {a : UInt64} {n : Nat} (hw : ∀ i : Nat, i < n → W (a + i.toUInt64)) :
    ∀ i : Nat, i < n → E.O (a + i.toUInt64) ∧ ¬ CcW fs (a + i.toUInt64) := fun i hi => ⟨(h.g.w _ (hw i hi)).1, (h.g.w _ (hw i hi)).2.1⟩
theorem Bk.wr (h : Bk E gc W G p b fs M) {a : UInt64} {n : Nat} (hw : ∀ i : Nat, i < n → W (a + i.toUInt64)) :
    ∀ i : Nat, i < n → E.O (a + i.toUInt64) ∧ ¬ CcW fs (a + i.toUInt64) ∧ (gc = true → ∀ c ∈ cfgWords, 8 ≤ (a + i.toUInt64 - c).toNat) := fun i hi => h.g.w _ (hw i hi)

/-- The words written are `W`'s. -/
structure Ins5 (W : UInt64 → Prop) (b : Bp) : Prop where
  nx : ∀ i : Nat, i < 8 → W (b.nx + i.toUInt64)
  dp : ∀ i : Nat, i < 8 → W (b.dp + i.toUInt64)
  e1 : ∀ i : Nat, i < 8 → W (shrW b.N 1 + i.toUInt64)
  e2 : ∀ i : Nat, i < 8 → W (shrW (b.N + 16) 1 + i.toUInt64)
  fa : ∀ i : Nat, i < 1 → W (b.fa + i.toUInt64)
  ca : ∀ i : Nat, i < 2 → W (shrW b.ca 1 + i.toUInt64)
theorem Num.ins {Z : UInt64 → Prop} (h : Num b) (w1 : ∀ y, Rg (b.f0.toNat + 268438608) 16 y → Z y) (w2 : ∀ y, Rg (b.ex.toNat / 2) (8 * b.cw.toNat + 1024) y → Z y) (w3 : Z b.fa) : Ins5 Z b := by
  have n := h.nums
  obtain ⟨⟨f1, f2, ex0, ex1, ex2, cw0, cw2, wf0, wf1, wf2, D0, D1, k0, k1, v1, s1, s2, s3⟩, nN, nbk, a0, a1, c0, c1, nfa, nca, nnx, ndp⟩ := n
  have e16 : (b.N + 16).toNat = b.N.toNat + 16 := nt_add (by show _ + 16 < _; omega)
  refine ⟨fun i hi => w1 _ (rg (n := 8) ?_ ?_ ?_ (by decide) i hi), fun i hi => w1 _ (rg (n := 8) ?_ ?_ ?_ (by decide) i hi), fun i hi => w2 _ (rg (n := 8) ?_ ?_ ?_ (by decide) i hi),
    fun i hi => w2 _ (rg (n := 8) ?_ ?_ ?_ (by decide) i hi), fun i hi => ?_, fun i hi => w2 _ (rg (n := 2) ?_ ?_ ?_ (by decide) i hi)⟩
  case refine_13 => obtain rfl : i = 0 := by omega
                    rw [show b.fa + (0 : Nat).toUInt64 = b.fa from UInt64.add_zero _]; exact w3
  all_goals (try rw [nt_shr1]); omega
theorem Bk.ins (h : Bk E gc W G p b fs M) : Ins5 W b := h.num.ins h.w1 h.w2 h.w3
end

/-! ## The helpers -/

/-- `Bk` holds of memory `m`. -/
def st0 (m : T) : C := .inv 0 m (.k 0)
def bblkS : Summ := { n := 0, res := .x 25, cs := [st0 (.mem 0)], need := 700 }
def depthS : Summ := { n := 1, res := .x 27, cs := [.eq (.x 0) (.x 25), st0 (.mem 0), .inv 1 (.mem 0) (.k 0)], need := 300 }
def nextS : Summ := { n := 1, res := .x 28, cs := [.eq (.x 0) (.x 25), st0 (.mem 0), .inv 1 (.mem 0) (.k 0)], need := 300 }
def capacityS : Summ := { n := 1, res := .x 30, cs := [.eq (.x 0) (.x 25), st0 (.mem 0)], need := 500 }
def filterS : Summ := { n := 1, res := .x 31, cs := [.eq (.x 0) (.x 25), st0 (.mem 0)], need := 300 }
def baseS : Summ := { n := 1, res := .x 26, cs := [.eq (.x 0) (.x 25), st0 (.mem 0)], need := 300 }
def setTopS : Summ := { n := 3, res := .x 2, m := .wr (.wr (.mem 0) (.x 35) (.x 1) 8) (.x 36) (.x 2) 8, cs := [.eq (.x 0) (.x 25), st0 (.mem 0)], need := 300 }
def filterCountS : Summ := { n := 3, res := .k 0, m := .wr (.mem 0) (.x 32) (.add (.x 34) (.k 1)) 1, cs := [.eq (.x 0) (.x 25), .eq (.x 1) (.x 31), .eq (.x 2) (.x 29), st0 (.mem 0), .inv 2 (.mem 0) (.k 0)], need := 500 }
def cacheSlotS : Summ := { n := 2, res := .x 33, cs := [.eq (.x 0) (.x 26), .eq (.x 1) (.x 29), st0 (.mem 0)], need := 500 }
/-- `(%dynbind key val)`: an entry more. -/
def dynbindS : Summ where
  n := 2
  res := .x 1
  m := .wr (.wr (.wr (.wr (.wr (.wr (.mem 0) (.shr (.x 28) 1) (.x 0) 8) (.shr (.add (.x 28) (.k 16)) 1) (.x 1) 8) (.x 35) (.add (.x 28) (.k 32)) 8) (.x 36) (.add (.x 27) (.k 2)) 8)
    (.x 32) (.add (.x 34) (.k 1)) 1) (.shr (.x 33) 1) (.sar (.add (.x 27) (.k 2)) 1) 2
  cs := [.eq (.x 0) (.x 29), st0 (.mem 0), .inv 1 (.mem 0) (.k 0), .inv 2 (.mem 0) (.k 0)]
  need := 1000
def dynbindCS : Summ := { dynbindS with n := 3, na := 3, need := 1500 }

def nos (_ : Nat) : Option Summ := none
def blockR : Summ := sym_lit% Sy.summ [] nos blockF 0 3000 [true, false, true, false, false, false, false]
/-- What `%dynb-block` answers, and the variable for it. -/
def blockS : Summ := { bblkS with need := 300 }
def bblkR : Summ := sym_lit% Sy.summ [] (sumOf [(block, blockS)]) bblkF 0 3000 [true]
def depthR : Summ := sym_lit% Sy.summ [] nos depthF 1 3000 [false]
def nextR : Summ := sym_lit% Sy.summ [] nos nextF 1 3000 [false, true]
def baseR : Summ := sym_lit% Sy.summ [] nos baseF 1 3000 [false, true]
def extR : Summ := sym_lit% Sy.summ [] nos extCapF 1 3000 [false]
def lx : List (Nat × Summ) := [(extCap, extR)]
def capacityR : Summ := sym_lit% Sy.summ [] (sumOf lx) capacityF 1 3000 [false, true]
def cacheR : Summ := sym_lit% Sy.summ [] (sumOf lx) cacheSlotF 2 3000 [true, true, false, true, true, false, false]
def filterR : Summ := sym_lit% Sy.summ [] nos filterF 1 3000 [false, true, false, true]
def wideR : Summ := sym_lit% Sy.summ [] nos widePF 1 3000 [false, false]
def setTopR : Summ := sym_lit% Sy.summ [] nos setTopF 3 3000 [false, false]
def countR : Summ := sym_lit% Sy.summ [] (sumOf [(wideP, wideR)]) filterCountF 3 3000 [false, false, false, false, false]
def lb : List (Nat × Summ) := [(bblk, bblkS), (depth, depthS), (next, nextS), (capacity, capacityS), (filter, filterS), (setTop, setTopS), (filterCount, filterCountS), (cacheSlot, cacheSlotS)]
def dynbindR : Summ := sym_lit% Sy.summ [] (sumOf lb) dynbindF 2 3000 [true, false, true, true, false, true, false, false, false, false, true, false, false, false, true, false, false]
/-- The same with a low half of the FS base that is not 0. -/
def dynbindR2 : Summ := sym_lit% Sy.summ [] (sumOf lb) dynbindF 2 3000 [true, true, true, false, true, false, false, false, false, true, false, false, false, true, false, false]
def dynbindCR : Summ := sym_lit% Sy.summ [] (sumOf [(dynbind, dynbindS)]) dynbindCF 3 3000 [false, false, true]
def dynbindCR2 : Summ := sym_lit% Sy.summ [] (sumOf [(dynbind, dynbindS)]) dynbindCF 3 3000 [false, true]

set_option hygiene false in
/-- The conditions as statements about words. -/
macro "b_prep" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro ρ bs ok hc
  have hI := ok.I; have hF := ok.fs
  have h25 : (ρ.x 25).1 = b.bk := ok.X 25 (by decide) (by decide) (by decide)
  have h26 : (ρ.x 26).1 = b.ex := ok.X 26 (by decide) (by decide) (by decide)
  have h27 : (ρ.x 27).1 = b.D := ok.X 27 (by decide) (by decide) (by decide)
  have h28 : (ρ.x 28).1 = b.N := ok.X 28 (by decide) (by decide) (by decide)
  have h29 : (ρ.x 29).1 = b.key := ok.X 29 (by decide) (by decide) (by decide)
  have h30 : (ρ.x 30).1 = b.cw := ok.X 30 (by decide) (by decide) (by decide)
  have h31 : (ρ.x 31).1 = b.wf := ok.X 31 (by decide) (by decide) (by decide)
  have h32 : (ρ.x 32).1 = b.fa := ok.X 32 (by decide) (by decide) (by decide)
  have h33 : (ρ.x 33).1 = b.ca := ok.X 33 (by decide) (by decide) (by decide)
  have h34 : (ρ.x 34).1 = b.v := ok.X 34 (by decide) (by decide) (by decide)
  have h35 : (ρ.x 35).1 = b.nx := ok.X 35 (by decide) (by decide) (by decide)
  have h36 : (ρ.x 36).1 = b.dp := ok.X 36 (by decide) (by decide) (by decide)
  obtain ⟨fs, gs⟩ := bs
  dsimp only at hc hF
  simp only [$ls,*, st0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
    Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, show (ρ.x 51).1 = fs from hF, Lb] at hc ⊢))

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {b : Bp} {fs : UInt64} {M : Nat → UInt8} {P : Prog}

/-- The addresses in the block: `d` bytes into it, twice. -/
theorem Nums.at_ (n : Nums b) {d : UInt64} {k : Nat} (h0 : d.toNat % 2 = 0) (h1 : d.toNat < 2 ^ 20) (hk : k = 268435456 + d.toNat / 2) :
    shrW (b.bk + d) 1 = b.f0 + UInt64.ofNat k ∧ (!(CC.test (b.bk ||| d) 1).eq) = false ∧ addOv b.bk d = false := by
  have h2 := n.bk; have h3 := n.f2
  refine ⟨u64_eq ?_, even_bne (or_even (by omega) h0), no_addOv (by omega)⟩
  rw [nt_shr1, nt_add (by omega), nt_add (by rw [ofN (by omega)]; omega), ofN (by omega)]; omega

theorem ne0 {a : UInt64} (h : 0 < a.toNat) : (!(CC.cmp a 0).eq) = true := cmp_ne (by simp only [UInt64.reduceToNat]; omega)

theorem depth_ok (h : P.fn depth = some depthF) : SumOk E P gc (Lb E gc W G p b) depth depthS := by
  refine (SumOk.of_run h (sum := nos) nofun (h := []) (m := 1) (fuel := 3000) (or := [false]) (S := depthR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  b_prep [depthR, depthS]
  obtain ⟨x0, k, q⟩ := hc
  obtain ⟨a, a1, a2⟩ := k.num.nums.at_ (d := 6320) (k := 268438616) (by decide) (by decide) (by decide)
  have a : _ = b.dp := a
  rw [x0, a]
  exact ⟨⟨a1, a2, k.rd k.ins.dp⟩, q.2, fun _ _ => trivial⟩

theorem next_ok (h : P.fn next = some nextF) : SumOk E P gc (Lb E gc W G p b) next nextS := by
  refine (SumOk.of_run h (sum := nos) nofun (h := []) (m := 1) (fuel := 3000) (or := [false, true]) (S := nextR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  b_prep [nextR, nextS]
  obtain ⟨x0, k, q⟩ := hc
  obtain ⟨a, a1, a2⟩ := k.num.nums.at_ (d := 6304) (k := 268438608) (by decide) (by decide) (by decide)
  have a : _ = b.nx := a
  rw [x0, a, q.1]
  exact ⟨⟨a1, a2, k.rd k.ins.nx, ne0 (by have := k.num.nums.N; have := k.num.ex1; omega)⟩, rfl, fun _ _ => trivial⟩

theorem base_ok (h : P.fn base = some baseF) : SumOk E P gc (Lb E gc W G p b) base baseS := by
  refine (SumOk.of_run h (sum := nos) nofun (h := []) (m := 1) (fuel := 3000) (or := [false, true]) (S := baseR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  b_prep [baseR, baseS]
  obtain ⟨x0, k⟩ := hc
  obtain ⟨a, a1, a2⟩ := k.num.nums.at_ (d := 6336) (k := 268438624) (by decide) (by decide) (by decide)
  have a : _ = b.f0 + 268438624 := a
  rw [x0, a, k.exw.eq]
  exact ⟨⟨a1, a2, k.exw.rd, ne0 (by have := k.num.ex1; omega)⟩, rfl, fun _ _ => trivial⟩

theorem filter_ok (h : P.fn filter = some filterF) : SumOk E P gc (Lb E gc W G p b) filter filterS := by
  refine (SumOk.of_run h (sum := nos) nofun (h := []) (m := 1) (fuel := 3000) (or := [false, true, false, true]) (S := filterR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  b_prep [filterR, filterS]
  obtain ⟨x0, k⟩ := hc
  obtain ⟨a, a1, a2⟩ := k.num.nums.at_ (d := 6336) (k := 268438624) (by decide) (by decide) (by decide)
  obtain ⟨c, c1, c2⟩ := k.num.nums.at_ (d := 6368) (k := 268438640) (by decide) (by decide) (by decide)
  have a : _ = b.f0 + 268438624 := a
  have c : _ = b.f0 + 268438640 := c
  have wd := k.co.wide
  rw [k.fs_, k.wfe] at wd
  rw [x0, a, c, k.exw.eq, k.fs_, wd.eq]
  exact ⟨⟨a1, a2, by have := k.exw.rd; rwa [k.fs_] at this, ne0 (by have := k.num.ex1; omega), c1, c2, wd.rd, ne0 k.num.wf1⟩, rfl, fun _ _ => trivial⟩

theorem setTop_ok (h : P.fn setTop = some setTopF) : SumOk E P gc (Lb E gc W G p b) setTop setTopS := by
  refine (SumOk.of_run h (sum := nos) nofun (h := []) (m := 3) (fuel := 3000) (or := [false, false]) (S := setTopR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  b_prep [setTopR, setTopS]
  obtain ⟨x0, k⟩ := hc
  obtain ⟨a, a1, a2⟩ := k.num.nums.at_ (d := 6304) (k := 268438608) (by decide) (by decide) (by decide)
  obtain ⟨c, c1, c2⟩ := k.num.nums.at_ (d := 6320) (k := 268438616) (by decide) (by decide) (by decide)
  have a : _ = b.nx := a
  have c : _ = b.dp := c
  rw [x0, a, c]
  exact ⟨⟨a1, a2, k.wr k.ins.nx, c1, c2, k.wr k.ins.dp⟩, trivial, fun _ _ => rfl⟩

/-- The word below the extension. -/
theorem Nums.cap_ (n : Nums b) : shrW (b.ex - 16) 1 = UInt64.ofNat (b.ex.toNat / 2 - 8) ∧ (!(CC.test (b.ex ||| 16) 1).eq) = false ∧ subOv b.ex 16 = false := by
  have h1 := n.ex1; have h2 := n.ex2; have h0 := n.ex0
  refine ⟨u64_eq ?_, even_bne (or_even h0 (by decide)), no_subOv (by omega) (by decide)⟩
  rw [nt_shr1, nt_sub (by show 16 ≤ _; omega), ofN (by omega)]; show (_ - 16) / 2 = _; omega

theorem lx_ok (h : P.fn extCap = some extCapF) : ∀ g S, sumOf lx g = some S → SumOk E P gc (Lb E gc W G p b) g S := sumOf_ok (by
  simp only [lx, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact SumOk.of_run h (sum := nos) nofun (h := []) (m := 1) (fuel := 3000) (or := [false]) (S := extR) (by kernel_rfl))

theorem capacity_ok (h1 : P.fn extCap = some extCapF) (h : P.fn capacity = some capacityF) : SumOk E P gc (Lb E gc W G p b) capacity capacityS := by
  refine (SumOk.of_run h (lx_ok h1) (h := []) (m := 1) (fuel := 3000) (or := [false, true]) (S := capacityR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  b_prep [capacityR, capacityS]
  obtain ⟨x0, k⟩ := hc
  obtain ⟨a, a1, a2⟩ := k.num.nums.at_ (d := 6336) (k := 268438624) (by decide) (by decide) (by decide)
  have a : _ = b.f0 + 268438624 := a
  obtain ⟨c, c1, c2⟩ := k.num.nums.cap_
  rw [x0, a, k.exw.eq, c, k.cap.eq]
  exact ⟨⟨a1, a2, k.exw.rd, ne0 (by have := k.num.ex1; omega), c1, c2, k.cap.rd⟩, rfl, fun _ _ => trivial⟩

theorem block_ok (h : P.fn block = some blockF) : SumOk E P gc (Lb E gc W G p b) block blockS := by
  refine (SumOk.of_run h (sum := nos) nofun (h := []) (m := 0) (fuel := 3000) (or := [true, false, true, false, false, false, false]) (S := blockR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  b_prep [blockR, blockS, bblkS]
  have k := hc
  obtain ⟨s1, s2, s3, s4⟩ := k.co.self.half
  have lo := k.co.lo; have hi := k.co.hi
  have e2 : fs + 268438576 + 4 = fs + 268438580 := by rw [UInt64.add_assoc]; rfl
  rw [e2] at s2 s4
  have ebk := k.num.nums.bk
  rw [← k.fs_] at ebk
  revert s3 s4
  generalize readZ (ρ.m 0).2 (fs + 268438576) 4 = L
  generalize readZ (ρ.m 0).2 (fs + 268438580) 4 = H
  intro s3 s4
  have n17 : (131072 : UInt64).toNat = 131072 := rfl
  have nb : (536870912 : UInt64).toNat = 536870912 := rfl
  have h31 := nt_shl1 (a := H) (by omega)
  have l31 := nt_shl1 (a := L) (by omega)
  have m1 : (mulW (shlW H 1) 131072).toNat = H.toNat * 131072 := by rw [nt_mulW (by omega) (by rw [n17]; omega), h31, n17]; omega
  have m2 : (mulW (mulW (shlW H 1) 131072) 131072).toNat = H.toNat * 8589934592 := by rw [nt_mulW (by omega) (by rw [n17]; omega), m1, n17]; omega
  have b1 : (mulW (mulW (shlW H 1) 131072) 131072 + shlW L 1).toNat = 2 * fs.toNat := by rw [nt_add (by omega), m2, l31]; omega
  have b2 : (mulW (mulW (shlW H 1) 131072) 131072 + shlW L 1 + 536870912).toNat = 2 * fs.toNat + 536870912 := by rw [nt_add (by omega), b1, nb]
  have nz : (!(CC.cmp (shlW H 1) 0).eq) = true := ne0 (by omega)
  exact ⟨⟨s1, s2, nz, even_bne (or_even (by omega) rfl), cmp_lt (by omega) (by decide) (by simp only [UInt64.reduceToNat]; omega),
    even_bne (or_even (by omega) rfl), no_mulOv (by omega) (by decide) (by rw [n17]; omega), even_bne (or_even (by omega) rfl),
    no_mulOv (by omega) (by decide) (by rw [n17]; omega), even_bne (or_even (by omega) (by omega)), no_addOv (by omega), even_bne (or_even (by omega) rfl),
    no_addOv (by omega)⟩, u64_eq (by rw [b2, ebk]), fun _ _ => trivial⟩

theorem bblk_ok (h1 : P.fn block = some blockF) (h : P.fn bblk = some bblkF) : SumOk E P gc (Lb E gc W G p b) bblk bblkS := by
  refine (SumOk.of_run h (sum := sumOf [(block, blockS)]) (sumOf_ok (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact block_ok h1))
    (h := []) (m := 0) (fuel := 3000) (or := [true]) (S := bblkR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  b_prep [bblkR, bblkS]
  exact ⟨⟨hc, ne0 (by have := hc.num.nums.bk; omega)⟩, trivial, fun _ _ => trivial⟩

/-- The key's counter. -/
theorem Nums.fa_ (n : Nums b) : shrW ((b.key &&& 8190) + b.wf) 1 = b.fa ∧ (!(CC.test (b.key ||| 8190) 1).eq) = false ∧
    (!(CC.test ((b.key &&& 8190) ||| b.wf) 1).eq) = false ∧ addOv (b.key &&& 8190) b.wf = false := by
  have h1 := n.a0; have h2 := n.a1; have h3 := n.wf0; have h4 := n.wf2
  refine ⟨u64_eq ?_, even_bne (or_even n.k0 (by decide)), even_bne (or_even h1 h3), no_addOv (by omega)⟩
  rw [nt_shr1, nt_add (by omega), n.fa]

theorem filterCount_ok (h1 : P.fn wideP = some widePF) (h : P.fn filterCount = some filterCountF) : SumOk E P gc (Lb E gc W G p b) filterCount filterCountS := by
  have hw : SumOk E P gc (Lb E gc W G p b) wideP wideR := SumOk.of_run h1 (sum := nos) nofun (h := []) (m := 1) (fuel := 3000) (or := [false, false]) (S := wideR) (by kernel_rfl)
  refine (SumOk.of_run h (sum := sumOf [(wideP, wideR)]) (sumOf_ok (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact hw))
    (h := []) (m := 3) (fuel := 3000) (or := [false, false, false, false, false]) (S := countR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  b_prep [countR, filterCountS]
  obtain ⟨x0, x1, x2, k, q⟩ := hc
  obtain ⟨c, c1, c2⟩ := k.num.nums.at_ (d := 6368) (k := 268438640) (by decide) (by decide) (by decide)
  have c : _ = b.f0 + 268438640 := c
  obtain ⟨f, f1, f2, f3⟩ := k.num.nums.fa_
  have wd := k.co.wide
  rw [k.fs_, k.wfe] at wd
  have q : readZ (ρ.m 0).2 b.fa 1 = b.v := q
  have v1 := k.num.v1
  have e1 := nt_shl1 (a := b.v) (by omega)
  have n2 : (2 : UInt64).toNat = 2 := rfl
  have e2 : sarW (shlW b.v 1 + 2) 1 = b.v + 1 := u64_eq (by
    rw [nt_sar1 (by rw [nt_add (by omega)]; omega), nt_add (by omega), nt_add (by show _ + 1 < _; omega), e1]; show _ = _ + 1; omega)
  rw [x0, x1, x2, c, f, k.fs_, wd.eq, q, e2]
  exact ⟨⟨c1, c2, wd.rd, by rw [← Bool.not_eq_true']; exact ne0 k.num.wf1, f1, f2, f3, by have := k.rd k.ins.fa; rwa [k.fs_] at this, even_bne (by omega),
    by rw [cmp_lt (by omega) (by decide) (by show _ < 510; omega)]; rfl, even_bne (or_even (by omega) rfl), no_addOv (by omega), by have := k.wr k.ins.fa; rwa [k.fs_] at this⟩, trivial, fun _ _ => rfl⟩

/-- The key's slot in the cache. -/
theorem cacheSlot_ok (h1 : P.fn extCap = some extCapF) (h : P.fn cacheSlot = some cacheSlotF) : SumOk E P gc (Lb E gc W G p b) cacheSlot cacheSlotS := by
  refine (SumOk.of_run h (lx_ok h1) (h := []) (m := 2) (fuel := 3000) (or := [true, true, false, true, true, false, false]) (S := cacheR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  b_prep [cacheR, cacheSlotS]
  obtain ⟨x0, x1, k⟩ := hc
  obtain ⟨c, c1, c2⟩ := k.num.nums.cap_
  have n := k.num.nums
  have h1 := n.cw0; have h2 := n.cw2; have h3 := n.c0; have h4 := n.c1; have h5 := n.ex0; have h6 := n.ex2; have h7 := n.ca
  have e4 : (shlW b.cw 4).toNat = 16 * b.cw.toNat := by
    show (b.cw <<< (4 : UInt64)).toNat = _
    rw [UInt64.toNat_shiftLeft, show (4 : UInt64).toNat % 64 = 4 from rfl, Nat.shiftLeft_eq]; omega
  have e1 := nt_shl1 (a := b.key &&& 1022) (by omega)
  have s4 : sarW (shlW b.cw 4) 4 = b.cw := u64_eq (by rw [nt_sar (n := 4) (by decide) (by omega), e4]; omega)
  have s1 : sarW (shlW (b.key &&& 1022) 1) 1 = b.key &&& 1022 := u64_eq (by rw [nt_sar1 (by omega), e1]; omega)
  have t1 : (shlW b.cw 4 + shlW (b.key &&& 1022) 1).toNat = 16 * b.cw.toNat + 2 * (b.key &&& 1022).toNat := by rw [nt_add (by omega), e4, e1]
  rw [x0, x1, c, k.cap.eq, s4, s1]
  exact ⟨⟨c1, c2, k.cap.rd, even_beq h1, cmp_t rfl, even_bne (or_even n.k0 (by decide)), even_beq h3, cmp_t rfl, even_bne (or_even (by omega) (by omega)), no_addOv (by omega),
    even_bne (or_even (by omega) (by omega)), no_addOv (by omega)⟩, u64_eq (by rw [nt_add (by omega), t1, h7]), fun _ _ => trivial⟩
end
end Mvmproof.Co.Bind
