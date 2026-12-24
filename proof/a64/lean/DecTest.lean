import A64proof.Fp
open A64proof

/-! `dectest WORDS`: print each word's decoding in a normal form that `gen/dec-check.py`
compares with objdump's. -/

def op2s : Op2 → String
  | .reg r => s!"reg {r}"
  | .imm w => s!"imm {w.toNat}"

def lops : LOp → String
  | .and => "and" | .orr => "orr" | .eor => "eor" | .ands => "ands"

def showI (i : I) : String :=
  match i with
  | .addsub sub s d n o => s!"{if sub then "sub" else "add"}{if s then "s" else ""} {d} {n} {op2s o}"
  | .logic op d n o => s!"{lops op} {d} {n} {op2s o}"
  | .lsl d n k => s!"lsl {d} {n} {k}"
  | .lsr d n k => s!"lsr {d} {n} {k}"
  | .asr d n k => s!"asr {d} {n} {k}"
  | .ubfiz d n l w => s!"ubfiz {d} {n} {l} {w}"
  | .addlsl d n m k => s!"addlsl {d} {n} {m} {k}"
  | .csel d n m c => s!"csel {d} {n} {m} {c}"
  | .csinc d n m c => s!"csinc {d} {n} {m} {c}"
  | .ldur sz t n off => s!"ldur{sz} {t} {n} {off}"
  | .stur sz t n off => s!"stur{sz} {t} {n} {off}"
  | .movz d imm hw => s!"movi {d} {imm * 2 ^ (16 * hw)}"
  | .movn d imm hw => s!"movi {d} {(~~~ UInt64.ofNat (imm * 2 ^ (16 * hw))).toNat}"
  | .movk d imm hw => s!"movk {d} {imm} {hw}"
  | .ldr t n off => s!"ldr {t} {n} {off}"
  | .str t n off => s!"str {t} {n} {off}"
  | .b off => s!"b {off}"
  | .bcond c off => s!"bcond {c} {off}"
  | .cbz t off => s!"cbz {t} {off}"
  | .cbnz t off => s!"cbnz {t} {off}"
  | .cbzw t off => s!"cbzw {t} {off}"
  | .cbnzw t off => s!"cbnzw {t} {off}"
  | .ldaxr t n => s!"ldaxr {t} {n}"
  | .stlxr s t n => s!"stlxr {s} {t} {n}"
  | .bl off => s!"bl {off}"
  | .ret n => s!"ret {n}"
  | .ldp t t2 n off => s!"ldp {t} {t2} {n} {off}"
  | .ldrw t n off => s!"ldrw {t} {n} {off}"
  | .strb t n off => s!"strb {t} {n} {off}"
  | .ldrb t n off => s!"ldrb {t} {n} {off}"
  | .stp t t2 n off => s!"stp {t} {t2} {n} {off}"
  | .stpPre t t2 n off => s!"stppre {t} {t2} {n} {off}"
  | .ldpPost t t2 n off => s!"ldppost {t} {t2} {n} {off}"
  | .adr d off => s!"adr {d} {off}"
  | .adrp d off => s!"adrp {d} {off}"
  | .lslv d n r => s!"lslv {d} {n} {r}"
  | .ldrLit t o => s!"ldrlit {t} {o}"
  | .strw t n off => s!"strw {t} {n} {off}"
  | .asrv d n r => s!"asrv {d} {n} {r}"
  | .brr n => s!"br {n}"
  | .blr n => s!"blr {n}"
  | .nop => "nop"
  | .ldx sz t n pre off => s!"ldx{sz} {t} {n} {pre} {off}"
  | .stx sz t n pre off => s!"stx{sz} {t} {n} {pre} {off}"
  | .stpPost t t2 n off => s!"stppost {t} {t2} {n} {off}"
  | .mrsTp t => s!"mrstp {t}"
  | .dmb => "dmb"
  | .addasr d n m k => s!"addasr {d} {n} {m} {k}"
  | .madd s d n m a => s!"{if s then "msub" else "madd"} {d} {n} {m} {a}"
  | .strPre t off => s!"strpre {t} {off}"
  | .ldrPost t off => s!"ldrpost {t} {off}"
  | .smulh d n m => s!"smulh {d} {n} {m}"
  | .sdiv d n m => s!"sdiv {d} {n} {m}"
  | .subsasr d n m k => s!"subsasr {d} {n} {m} {k}"

def showF : FA → String
  | .movDX d n => s!"fmovdx {d} {n}"
  | .movXD d n => s!"fmovxd {d} {n}"
  | .ar o d n m => s!"{match o with | .add => "fadd" | .sub => "fsub" | .mul => "fmul" | .div => "fdiv"} {d} {n} {m}"
  | .abs d n => s!"fabs {d} {n}"
  | .cmp n m => s!"fcmp {n} {m}"
  | .scvtf d n => s!"scvtf {d} {n}"
  | .fcvtzs d n => s!"fcvtzs {d} {n}"
  | .orrV d n m => s!"orrv {d} {n} {m}"
  | .sqrt d n => s!"fsqrt {d} {n}"
  | .cvtSD d n => s!"fcvtsd {d} {n}"
  | .cvtDS d n => s!"fcvtds {d} {n}"
  | .movSW d n => s!"fmovsw {d} {n}"
  | .movWS d n => s!"fmovws {d} {n}"
  | .ldur big t n off => s!"fldur{if big then "d" else "s"} {t} {n} {off}"
  | .stur big t n off => s!"fstur{if big then "d" else "s"} {t} {n} {off}"

def hexVal (s : String) : Nat :=
  s.foldl (fun acc ch =>
    let d := if ch.isDigit then ch.toNat - '0'.toNat
      else if 'a' ≤ ch ∧ ch ≤ 'f' then ch.toNat - 'a'.toNat + 10 else ch.toNat - 'A'.toNat + 10
    acc * 16 + d) 0

def main (args : List String) : IO Unit := do
  let ls ← IO.FS.lines (args.headD "words.txt")
  for l in ls do
    let l := l.trimAscii.toString
    if l.isEmpty then continue
    let w := hexVal l
    IO.println s!"{l} {match decode w with | some i => showI i | none => match decodeF w with | some i => showF i | none => "none"}"
