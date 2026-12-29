import Sim

/-! # controls: the claim's parts, checked by running the model on pairs of runs, and controls that must break them

Claim 1 is checked as it is stated: two runs from twins (`Twins`: the keys differ, nothing else), compared state by state, for as
long as their zero tests agree: the views, and every step's accesses (`masked`).  The other parts as they are stated too, of the
state where the run leaves the block.  LISP-ERASE runs with the scan's table cut down to a few pages (the real one covers 3 GB, more
than the model runs in a day); the claim's `places` are then that table's.

  real         the released block, under random keys: seal, open (refused: a random tag), an open that one twin accepts and the
               other refuses (the runs agree up to that zero test, and claim 1 says nothing after it), erase.  Claim 1 holds, and the
               ends are as claimed.
  old-count    the scan's loop as it was through commit 9ff6fdd5 (PCMPEQB, PMOVMSKB into EAX): claim 1 must fail, with the zero
               tests agreeing.
  h-to-stack   GCM-TAG stores H to the stack (MOVDQU [RSP], XMM7 in place of a load): claim 1 must fail, on what is stored.
  erase-half   LISP-ERASE zeroes the low half of each key twice and the high half never: EraseEnds must fail.
  no-wipe      GCM-WIPE clears XMM9 twice and XMM8 (the key's low half) never: GcmEnds must fail.
  short-scan   the scan's table without the range where a copy of a key is: EraseClean must fail; with it, the caller refuses. -/

open Keyproof Sim

def rel32 (next to : Nat) : List UInt8 := le ((to + 2 ^ 32 - next) % 2 ^ 32) 4

/-- The block with the count's loop of 9ff6fdd5 in place of today's (test/snp/builder-machine-test.py, `old_count`), at the same place. -/
def oldBytes : List UInt8 :=
  let place := 0xDC
  let group := fun (p s : Nat) =>
    [0x66] ++ (if p > 7 then [0x41] else []) ++ [0x0F, 0x6F, UInt8.ofNat (0xC8 ||| (p % 8))] ++
    [0x66, 0x0F, 0x74, 0xC8, 0x66, 0x0F, 0xD7, 0xC1, 0xFF, 0xC0, 0xC1, 0xE8, 0x10, 0x41, 0x01, UInt8.ofNat (0xC0 ||| s)]
  let body := [0xF3, 0x0F, 0x6F, 0x07] ++ group 8 0 ++ group 9 1 ++ group 7 2 ++ group 6 2 ++ group 10 2 ++ [0x48, 0x01, 0xD7, 0x48, 0x39, 0xCF]
  let jb := place + body.length
  let code := body ++ [0x0F, 0x82] ++ rel32 (jb + 6) place ++ [0xE9] ++ rel32 (jb + 11) 0xC4 ++ [0xC3]
  let done := place + code.length - 1
  patch (patch Block.bytes place code) 0xD6 ([0x0F, 0x84] ++ rel32 0xDC done)

def dflt : C := cpu 0 fun _ => 0

def views0 (sts : Array C) (es : Array (List Acc)) (i : Nat) : List Acc × View :=
  (masked (sts.getD i dflt) (es.getD i []), view (sts.getD (i + 1) dflt))

instance (m : UInt64 → UInt8) : Decidable (Accepted m) := by unfold Accepted; infer_instance

/-- Twin runs compared as claim 1 says. -/
inductive Cmp where
  | agree (n : Nat)
  /-- the zero tests differ at step `i`: claim 1 says nothing of what follows -/
  | zeroDiffer (i : Nat) (rip : UInt64)
  | differ (i : Nat) (rip : UInt64) (what : String)

def compare (H : Hw) (c1 c2 : C) (limit : Nat) : Cmp × C × C :=
  let (o1, e1) := Sim.run H c1 limit true
  let (o2, e2) := Sim.run H c2 limit true
  let n := min o1.effs.size o2.effs.size
  let rec go (i fuel : Nat) : Cmp :=
    match fuel with
    | 0 => .agree i
    | fuel + 1 =>
      let s1 := o1.states.getD i e1; let s2 := o2.states.getD i e2
      if zeroBit s1 ≠ zeroBit s2 then .zeroDiffer i s1.rip
      else if i = 0 ∧ view s1 ≠ view s2 then .differ 0 s1.rip "the first view"
      else if i ≥ n then (if o1.effs.size = o2.effs.size then .agree i else .differ i s1.rip "one run is longer")
      else
        let v1 := views0 o1.states o1.effs i; let v2 := views0 o2.states o2.effs i
        if v1.1 ≠ v2.1 then .differ i s1.rip s!"what step {i} loads and stores: {repr (v1.1.take 4)} and {repr (v2.1.take 4)}"
        else if v1.2 ≠ v2.2 then
          let r := (List.range 16).filter fun q => v1.2.regs.getD q 0 ≠ v2.2.regs.getD q 0
          .differ i s1.rip s!"the state after step {i}: registers {r}: {r.map (v1.2.regs.getD · 0)} and {r.map (v2.2.regs.getD · 0)}, flags {repr v1.2.fl} and {repr v2.2.fl}"
        else go (i + 1) fuel
  (go 0 (n + 2), e1, e2)

def rnd (seed n : Nat) : List UInt8 :=
  let rec go (s k : Nat) (acc : List UInt8) : List UInt8 :=
    match k with
    | 0 => acc.reverse
    | k + 1 => let s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64; go s k (UInt8.ofNat (s / 2 ^ 56) :: acc)
  go (seed * 7919 + 17) n []

/-- A message page: the size at +0x36, the sequence number, a header and payload, all from `seed`. -/
def pageFor (seed size : Nat) : List UInt8 :=
  let r := rnd seed 4096
  (List.range 4096).map fun i => if i = 0x36 then UInt8.ofNat (size % 256) else if i = 0x37 then UInt8.ofNat (size / 256) else r.getD i 0

def gcmCpu (code : List UInt8) (op : Nat) (keys page : List UInt8) : C := (cpu gcmAt (memOf code keys page [])).set 6 (.ofNat (2 * op))

def finalOf (code : List UInt8) (op : Nat) (keys page : List UInt8) : C := (Sim.run intel (gcmCpu code op keys page) 10000000).2
def pageOf (c : C) : List UInt8 := (List.range 4096).map fun i => c.mem (.ofNat (msgPage + i))

def smallTable : List (Nat × Nat × Nat) := [(0x1C000, 0x1D000, 16), (0x30000, 0x30400 - 12, 4)]

def eraseCpu (code : List UInt8) (keys : List UInt8) (extra : List (Nat × List UInt8)) : C :=
  cpu eraseAt (memOf (withTable code smallTable) keys (List.replicate 4096 0) extra)

def allZero (c : C) : Bool := (List.range 16).all fun i => c.xmm i = 0
def keysZero (c : C) : Bool := (List.range 128).all fun i => c.mem (.ofNat (keysLo + i)) = 0

def report (name : String) (ok : Bool) (what : String) : IO Bool := do
  IO.println s!"{if ok then "PASS" else "FAIL"} {name}: {what}"
  pure ok

def showCmp : Cmp → String
  | .agree n => s!"the runs agree for all {n} steps"
  | .zeroDiffer i rip => s!"the zero tests differ at step {i} (rip {rip})"
  | .differ i rip w => s!"they differ at step {i} (rip {rip}): {w}"

def main (args : List String) : IO Unit := do
  let mut ok := true
  -- the released block (`controls quick`: one seed)
  for seed in (if args = ["quick"] then [1] else [1, 2, 3]) do
    let k1 := rnd (100 + seed) 128; let k2 := rnd (200 + seed) 128
    let size := 16 * seed * 3
    let p := pageFor seed size
    let (r, _, _) := compare intel (gcmCpu Block.bytes 0 k1 p) (gcmCpu Block.bytes 0 k2 p) 10000000
    ok := (← report s!"real seal, {size} bytes" (match r with | .agree _ => true | _ => false) (showCmp r)) && ok
    let (r, _, _) := compare intel (gcmCpu Block.bytes 1 k1 p) (gcmCpu Block.bytes 1 k2 p) 10000000
    ok := (← report s!"real open, refused by both" (match r with | .agree _ => true | _ => false) (showCmp r)) && ok
    let sealed := pageOf (finalOf Block.bytes 0 k1 p)
    let (r, a, b) := compare intel (gcmCpu Block.bytes 1 k1 sealed) (gcmCpu Block.bytes 1 k2 sealed) 10000000
    ok := (← report s!"real open, accepted by one twin only" (match r with | .zeroDiffer _ rip => rip = 0x21262 ∧ a.reg 0 = 2 ∧ b.reg 0 = 0 | _ => false)
      (showCmp r ++ s!"; RAX {a.reg 0} and {b.reg 0}")) && ok
    let (r, a, b) := compare intel (eraseCpu Block.bytes k1 []) (eraseCpu Block.bytes k2 []) 100000000
    ok := (← report s!"real erase" ((match r with | .agree _ => true | _ => false) && keysZero a && keysZero b && allZero a && allZero b)
      (showCmp r ++ s!"; keys zero {keysZero a}, XMM zero {allZero a}")) && ok
    let a := finalOf Block.bytes 0 k1 p
    ok := (← report "real seal ends" (allZero a && a.rip = 0x7FFF000 && (a.reg 0 = 2)) s!"XMM zero {allZero a}, RAX {a.reg 0}") && ok
  -- old-count: VMPCK0's low half has one byte equal to the memory at address 0, in one twin only
  let k1 := [0x00] ++ (List.replicate 15 0x5A) ++ rnd 7 112
  let k2 := [0x01] ++ (List.replicate 15 0x5A) ++ rnd 7 112
  let (r, _, _) := compare intel (eraseCpu oldBytes k1 []) (eraseCpu oldBytes k2 []) 100000000
  ok := (← report "old-count breaks claim 1" (match r with | .differ .. => true | _ => false) (showCmp r)) && ok
  let (r, _, _) := compare intel (eraseCpu Block.bytes k1 []) (eraseCpu Block.bytes k2 []) 100000000
  ok := (← report "and the released count, on the same keys, does not" (match r with | .agree _ => true | _ => false) (showCmp r)) && ok
  -- h-to-stack
  let hstack := patch Block.bytes 0x3A3 [0xF3, 0x0F, 0x7F, 0x3C, 0x24]
  let p := pageFor 9 96
  let (r, _, _) := compare intel (gcmCpu hstack 0 (rnd 1 128) p) (gcmCpu hstack 0 (rnd 2 128) p) 10000000
  ok := (← report "h-to-stack breaks claim 1" (match r with | .differ .. => true | _ => false) (showCmp r)) && ok
  -- erase-half
  let half := patch Block.bytes 0x7A [0xF3, 0x41, 0x0F, 0x7F, 0x44, 0x24, 0x00]
  let a := (Sim.run intel (eraseCpu half (rnd 3 128) []) 100000000).2
  ok := (← report "erase-half breaks EraseEnds" (!keysZero a) s!"keys zero at the end: {keysZero a}") && ok
  -- no-wipe
  let nowipe := patch Block.bytes 0x2A9 [0x66, 0x45, 0x0F, 0xEF, 0xC9]
  let a := finalOf nowipe 0 (rnd 4 128) (pageFor 4 32)
  ok := (← report "no-wipe breaks GcmEnds" (a.xmm 8 ≠ 0) s!"XMM8 zero at the end: {decide (a.xmm 8 = 0)}") && ok
  -- short-scan: a copy of VMPCK0's low half at 0x30100
  let keys := rnd 5 128
  let plant := [(0x30100, keys.take 16)]
  let accepted := fun (c : C) => decide (Accepted c.mem)
  let clean := fun (c : C) => (smallTable.flatMap fun (lo, hi, st) => (List.range ((hi - lo + st - 1) / st)).map fun j => lo + st * j).all
    fun q => window c.mem q ≠ window (memOf Block.bytes keys [] []) keysLo
  let short := fun (c : C) => { c with mem := fun a => if 0x21160 ≤ a.toNat ∧ a.toNat < 0x211F0 then
      (le 0x1C000 8 ++ le 0x1D000 8 ++ le 16 8 ++ List.replicate 24 0).getD (a.toNat - 0x21160) 0 else c.mem a }
  let a := (Sim.run intel (eraseCpu Block.bytes keys plant) 100000000).2
  ok := (← report "short-scan control: with the whole table the caller refuses" (!accepted a) s!"accepted {accepted a}") && ok
  let a := (Sim.run intel (short (eraseCpu Block.bytes keys plant)) 100000000).2
  ok := (← report "short-scan breaks EraseClean" (accepted a && !clean a) s!"accepted {accepted a}, no copy left {clean a}") && ok
  IO.println (if ok then "PASS controls" else "FAIL controls")
  if !ok then IO.Process.exit 1
