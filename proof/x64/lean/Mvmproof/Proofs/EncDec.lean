import Mvmproof.Emit

/-!
# The encoders decode to what they mean

For every register (0-15) and immediate, each encoder `Emit.lean` uses produces bytes that
`decode` (written from the manual, `X64.lean`) reads back as the intended instruction, whatever
follows them.  Proved over symbolic register numbers by arithmetic (`omega`), not by
enumerating them.  (snpfw's `EncodeOk` plays this role for FWL's encoder.)
-/

namespace Mvmproof

theorem rexW_toNat {r b : Nat} (hr : r < 16) (hb : b < 16) :
    (rexW r b).toNat = 0x48 + 4 * (r / 8) + b / 8 := by
  rw [rexW, UInt8.toNat_ofNat']; omega

theorem modrm_toNat {md r b : Nat} (hm : md < 4) : (modrm md r b).toNat = 64 * md + 8 * (r % 8) + b % 8 := by
  rw [modrm, UInt8.toNat_ofNat']; omega


theorem sx8_imm {imm : Int} (h1 : -128 ≤ imm) (h2 : imm ≤ 127) :
    sx8 (UInt8.ofNat (imm % 256).toNat) = wOfInt imm := by
  apply UInt64.toNat_inj.mp
  unfold sx8
  have : ((imm % 256).toNat : Nat) < 256 := by omega
  split
  · simp only [UInt8.toNat_toUInt64, UInt8.toNat_ofNat', wOfInt, UInt64.toNat_ofNat'] at *
    omega
  · simp only [UInt64.toNat_add, UInt8.toNat_toUInt64, UInt8.toNat_ofNat', wOfInt, UInt64.toNat_ofNat', UInt64.reduceToNat] at *
    omega

theorem rd32_le32 (imm : Int) (rest : List UInt8) :
    rd32 (le32 imm ++ rest) = some (UInt32.ofNat (imm % 2 ^ 32).toNat) := by
  simp only [le32, List.cons_append, rd32, Option.some.injEq]
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', UInt8.toNat_ofNat']
  omega

theorem sx32_imm {imm : Int} (h1 : -2^31 ≤ imm) (h2 : imm < 2^31) :
    sx32 (UInt32.ofNat (imm % 2 ^ 32).toNat) = wOfInt imm := by
  apply UInt64.toNat_inj.mp
  unfold sx32
  split
  · simp only [UInt32.toNat_toUInt64, UInt32.toNat_ofNat', wOfInt, UInt64.toNat_ofNat'] at *
    omega
  · simp only [UInt64.toNat_add, UInt32.toNat_toUInt64, UInt32.toNat_ofNat', wOfInt, UInt64.toNat_ofNat', UInt64.reduceToNat] at *
    omega

theorem sxI32_imm (imm : Int) (h1 : -2^31 ≤ imm) (h2 : imm < 2^31) :
    sxI32 (UInt32.ofNat (imm % 2 ^ 32).toNat) = imm := by
  unfold sxI32; simp only [UInt32.toNat_ofNat'] ; split <;> omega

theorem rd64_le64 (v : UInt64) (rest : List UInt8) : rd64 (le64 v ++ rest) = some v := by
  have hl := v.toNat_lt
  simp only [le64, List.range, List.range.loop, List.map, List.cons_append, rd64, rd32, List.drop,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_ofNat', UInt32.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow, Nat.reduceMul, Nat.reduceMod, Nat.reducePow, Nat.pow_zero, Nat.div_one]
  omega

theorem modrm_reg_field {c r : Nat} (h : c % 8 = 0) : (c + r % 8) / 8 % 8 = c / 8 % 8 := by omega

theorem u8_ofNat_one : UInt8.ofNat 1 = 1 := rfl

/-- The common steps: unfold, compute the opcode bytes, decide the decoder's tests by `omega`. -/
macro "dec_tac" : tactic => `(tactic| (
  simp (disch := omega) only [List.cons_append, List.nil_append, List.append_assoc, decode, decodeW,
    rexW_toNat, modrm_toNat, UInt8.reduceToNat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff,
    Nat.reduceEqDiff, ↓reduceIte, if_pos, if_neg, false_and, and_false, aluOfRax, aluOfExt, aluOfOpc, shOfExt,
    Option.isSome_none, Option.isSome_some, Bool.false_eq_true, Option.map_some, Option.bind_some,
    Option.some.injEq, Prod.mk.injEq, Instr.movRR.injEq, Instr.load.injEq, Instr.store.injEq,
    Instr.alu.injEq, Instr.aluImm.injEq, Instr.test.injEq, Instr.testImm.injEq, Instr.neg.injEq,
    Instr.shImm.injEq, Instr.push.injEq, Instr.pop.injEq, Instr.movImm.injEq, Instr.jcc.injEq,
    Instr.jmp.injEq, Instr.imul.injEq, Instr.idiv.injEq, and_true, true_and, memOperand, UInt8.toNat_ofNat', Nat.mod_eq_of_lt,
    rd32_le32, rd64_le64, sx8_imm, sx32_imm, sxI32_imm, List.append_nil,
    modrm_reg_field, Nat.reduceDiv, Nat.reduceMod, u8_ofNat_one, Nat.reduceSub, Cc.ofNibble]
  <;> omega))

theorem decode_movRR (here : Nat) (rest : List UInt8) {d s : Nat} (hd : d < 16) (hs : s < 16) :
    decode here (eMovRR d s ++ rest) = some (.movRR d s, 3) := by
  simp only [eMovRR]; dec_tac

theorem decode_load (here : Nat) (rest : List UInt8) {d : Nat} (hd : d < 16) (disp : UInt8) :
    decode here (eLoad d disp ++ rest) = some (.load d 5 (sx8 disp), 4) := by
  simp only [eLoad]; dec_tac

theorem decode_store (here : Nat) (rest : List UInt8) {s : Nat} (hs : s < 16) (disp : UInt8) :
    decode here (eStore disp s ++ rest) = some (.store 5 (sx8 disp) s, 4) := by
  simp only [eStore]; dec_tac

/-- The reg-reg opcode of an ALU operation. -/
def Alu.opc : Alu → UInt8
  | .add => 0x01 | .or => 0x09 | .and => 0x21 | .sub => 0x29 | .xor => 0x31 | .cmp => 0x39

theorem decode_alu (here : Nat) (rest : List UInt8) (op : Alu) {d s : Nat} (hd : d < 16) (hs : s < 16) :
    decode here (eAlu op.opc d s ++ rest) = some (.alu op d s, 3) := by
  cases op <;> simp only [eAlu, Alu.opc] <;> dec_tac

theorem decode_test (here : Nat) (rest : List UInt8) {d s : Nat} (hd : d < 16) (hs : s < 16) :
    decode here (eAlu 0x85 d s ++ rest) = some (.test d s, 3) := by
  simp only [eAlu]; dec_tac

theorem decode_neg (here : Nat) (rest : List UInt8) {d : Nat} (hd : d < 16) :
    decode here (eNeg d ++ rest) = some (.neg d, 3) := by
  simp only [eNeg]; dec_tac

theorem decode_push (here : Nat) (rest : List UInt8) {r : Nat} (hr : r < 16) :
    decode here (ePush r ++ rest) = some (.push r, if r < 8 then 1 else 2) := by
  simp only [ePush]; split <;> dec_tac

theorem decode_pop (here : Nat) (rest : List UInt8) {r : Nat} (hr : r < 16) :
    decode here (ePop r ++ rest) = some (.pop r, if r < 8 then 1 else 2) := by
  simp only [ePop]; split <;> dec_tac

/-- The `/ext` digit and the RAX short opcode of an ALU operation with an immediate. -/
def Alu.ext : Alu → Nat
  | .add => 0 | .or => 1 | .and => 4 | .sub => 5 | .xor => 6 | .cmp => 7
def Alu.raxOpc : Alu → UInt8
  | .add => 0x05 | .or => 0x0D | .and => 0x25 | .sub => 0x2D | .xor => 0x35 | .cmp => 0x3D

/-- The length of `eAluImm`. -/
def aluImmLen (r : Nat) (imm : Int) : Nat := if -128 ≤ imm ∧ imm ≤ 127 then 4 else if r = 0 then 6 else 7

theorem decode_aluImm (here : Nat) (rest : List UInt8) (op : Alu) {r : Nat} (hr : r < 16) {imm : Int}
    (h1 : -2^31 ≤ imm) (h2 : imm < 2^31) :
    decode here (eAluImm op.ext op.raxOpc r imm ++ rest) = some (.aluImm op r (wOfInt imm), aluImmLen r imm) := by
  unfold eAluImm aluImmLen
  cases op <;> simp only [Alu.ext, Alu.raxOpc] <;> split <;> (try split) <;> dec_tac

/-- The length of `eTestImm`. -/
def testImmLen (r : Nat) (imm : Int) : Nat := if r = 0 ∧ 0 ≤ imm ∧ imm ≤ 127 then 2 else 7

/-- `test`-with-immediate: the 8-bit form on AL, or the 64-bit one. -/
def testImmInstr (r : Nat) (imm : Int) : Instr :=
  if r = 0 ∧ 0 ≤ imm ∧ imm ≤ 127 then .testAl (UInt8.ofNat imm.toNat) else .testImm r (wOfInt imm)

theorem decode_testImm (here : Nat) (rest : List UInt8) {r : Nat} (hr : r < 16) {imm : Int}
    (h1 : -2^31 ≤ imm) (h2 : imm < 2^31) :
    decode here (eTestImm r imm ++ rest) = some (testImmInstr r imm, testImmLen r imm) := by
  unfold eTestImm testImmLen testImmInstr
  split <;> dec_tac

theorem decode_movImm (here : Nat) (rest : List UInt8) {r : Nat} (hr : r < 16) (imm : UInt64) :
    decode here (eMovImm r imm ++ rest) = some (.movImm r imm, 10) := by
  simp only [eMovImm]; dec_tac

def Sh.ext : Sh → Nat
  | .shl => 4 | .shr => 5 | .sar => 7

theorem decode_shImm (here : Nat) (rest : List UInt8) (k : Sh) {r : Nat} (hr : r < 16) {n : Nat} (hn : n < 256) :
    decode here (eShImm k.ext r n ++ rest) = some (.shImm k r (UInt8.ofNat n), if n = 1 then 3 else 4) := by
  unfold eShImm
  cases k <;> simp only [Sh.ext] <;> split <;> (try subst_vars) <;> dec_tac

/-- A branch whose offset field holds `off` (the label fixup's value). -/
def eJccTo (cc : Nat) (off : Int) : List UInt8 := [0x0F, UInt8.ofNat (0x80 + cc)] ++ le32 off
def eJmpTo (off : Int) : List UInt8 := [0xE9] ++ le32 off

def Cc.nibble : Cc → Nat
  | .o => 0 | .no => 1 | .b => 2 | .ae => 3 | .e => 4 | .ne => 5 | .be => 6 | .a => 7 | .s => 8
  | .ns => 9 | .l => 12 | .ge => 13 | .le => 14 | .g => 15

theorem decode_jcc (here : Nat) (rest : List UInt8) (cc : Cc) {off : Int}
    (h1 : -2^31 ≤ off) (h2 : off < 2^31) :
    decode here (eJccTo cc.nibble off ++ rest) = some (.jcc cc (((here + 6 : Nat) : Int) + off), 6) := by
  unfold eJccTo
  cases cc <;> simp only [Cc.nibble] <;> dec_tac

theorem decode_jmp (here : Nat) (rest : List UInt8) {off : Int} (h1 : -2^31 ≤ off) (h2 : off < 2^31) :
    decode here (eJmpTo off ++ rest) = some (.jmp (((here + 5 : Nat) : Int) + off), 5) := by
  unfold eJmpTo; dec_tac

theorem eJcc_zero (cc : Nat) : eJcc cc = eJccTo cc 0 := rfl
theorem eJmp_zero : eJmp = eJmpTo 0 := rfl

end Mvmproof
