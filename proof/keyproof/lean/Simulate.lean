import Sim

/-! # simulate: the model runs the released block, `Ops.intel`, on cases from stdin (sim.py writes them and checks the answers)

One case a line:
  `gcm OP KEYS PAGE`                     LISP-GCM, RSI = 2 * OP (tagged), the message page PAGE (4096 bytes, hex), the four VMPCKs KEYS
  `erase KEYS PAGE ROWS EXTRA`           LISP-ERASE, with the scan's table replaced by ROWS (`lo,hi,step;...`) and the bytes of EXTRA
                                         (`addr:hex;...`) in memory
One answer a line: `ok RAX STEPS XMMZERO PAGE KEYS`, the state where the run left the block; or `err WHY`. -/

open Keyproof Sim

def parseNat (s : String) : Nat := if s.startsWith "0x" then (unhex' (s.drop 2).toString) else s.toNat!
where unhex' (s : String) : Nat := s.foldl (fun acc ch => 16 * acc + (if ch.isDigit then ch.toNat - 48 else if ch ≥ 'a' then ch.toNat - 87 else ch.toNat - 55)) 0

def runCase (words : List String) : String :=
  match words with
  | "gcm" :: op :: keys :: page :: _ => go (0x21000 : UInt64) Block.bytes (unhex keys) (unhex page) [] (some (2 * op.toNat!))
  | "erase" :: keys :: page :: rows :: extra :: _ =>
    let rows := (rows.splitOn ";").filter (· ≠ "") |>.map fun r =>
      match (r.splitOn ",").map parseNat with | [a, b, c] => (a, b, c) | _ => (0, 0, 0)
    let extra := (extra.splitOn ";").filter (· ≠ "") |>.map fun e =>
      match e.splitOn ":" with | [a, h] => (parseNat a, unhex h) | _ => (0, [])
    go 0x21020 (withTable Block.bytes rows) (unhex keys) (unhex page) extra none
  | _ => "err bad case"
where
  go (rip : UInt64) (code keys page : List UInt8) (extra : List (Nat × List UInt8)) (rsi : Option Nat) : String :=
    let c0 := cpu rip (memOf code keys page extra)
    let c0 := match rsi with | some v => c0.set 6 (.ofNat v) | none => c0
    let (o, c) := Sim.run intel c0 100000000
    match o.err with
    | some e => s!"err {e}"
    | none =>
      if Inside c then s!"err still in the block after {o.steps} steps" else
      let xz := (List.range 16).all fun i => c.xmm i = 0
      s!"ok {c.reg 0} {o.steps} {xz} {hex ((List.range 4096).map fun i => c.mem (.ofNat (msgPage + i)))} {hex ((List.range 128).map fun i => c.mem (.ofNat (keysLo + i)))} {c.rip} {c.reg 4}"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    stdout.putStrLn (runCase ((String.ofList (line.toList.filter (· ≠ '\n'))).splitOn " " |>.filter (· ≠ "")))
    stdout.flush
