import Mvmproof.Thr
import Mvmproof.SymElab

/-!
# The routine in which a thread waits for another's collection

`emit-x64-stw-park`: 378 bytes, the last before `scan_word` (`tools/collbody.py DUMP BASE park`).  R9 is the thread's record.  It pushes RDI, RSI, RDX and R10, publishes its SP and, if its region is not region 0, its frontier; says PARKED (1); wakes the collector
if that sleeps; waits for the flag at 0x10000FC8 to be 0; says RUNNING (3) and looks at the flag again: if it is taken it says PARKED again and waits on.  Then it pops and returns.

`parkL r0` is the table of it (`Thr.lean`), `r0` saying whether the thread's region is region 0.  `Proofs/Park.lean` says what it comes to.
-/
namespace Mvmproof.Thr
open Mvmproof

def parkB : List UInt8 := [
  0x57, 0x56, 0x52, 0x41, 0x52, 0x49, 0x89, 0x61, 0x70, 0x83, 0x3c, 0x25, 0xf8, 0x0f, 0x00, 0x10, 0x00, 0x0f, 0x85, 0x0d, 0x00, 0x00, 0x00, 0x4c,
  0x8b, 0x04, 0x25, 0x08, 0x0f, 0x00, 0x10, 0xe9, 0x14, 0x00, 0x00, 0x00, 0x65, 0x4c, 0x8b, 0x04, 0x25, 0x10, 0x00, 0x00, 0x00, 0x49, 0xc1, 0xe0,
  0x02, 0x4d, 0x8b, 0x80, 0x08, 0x0f, 0x00, 0x10, 0x49, 0x83, 0xf8, 0x00, 0x0f, 0x85, 0x0a, 0x00, 0x00, 0x00, 0x49, 0xb8, 0x40, 0x00, 0x00, 0x10,
  0x00, 0x00, 0x00, 0x00, 0x49, 0x81, 0xf8, 0x40, 0x00, 0x00, 0x10, 0x0f, 0x84, 0x04, 0x00, 0x00, 0x00, 0x4d, 0x89, 0x60, 0x30, 0x49, 0xc7, 0x41,
  0x68, 0x01, 0x00, 0x00, 0x00, 0x0f, 0xae, 0xf0, 0x48, 0x83, 0x3c, 0x25, 0xc8, 0x0f, 0x00, 0x10, 0x00, 0x0f, 0x84, 0x3c, 0x00, 0x00, 0x00, 0x48,
  0x8b, 0x04, 0x25, 0xa8, 0x0d, 0x00, 0x10, 0x48, 0x05, 0x00, 0x30, 0x01, 0x00, 0x31, 0xc9, 0x48, 0x87, 0x88, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x83,
  0xf9, 0x00, 0x0f, 0x84, 0x1b, 0x00, 0x00, 0x00, 0x48, 0x8d, 0xb8, 0xc0, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x45, 0x31, 0xd2, 0xbe,
  0x81, 0x00, 0x00, 0x00, 0xb8, 0xca, 0x00, 0x00, 0x00, 0x0f, 0x05, 0x48, 0x8b, 0x04, 0x25, 0xa8, 0x0d, 0x00, 0x10, 0x48, 0x05, 0x00, 0x30, 0x01,
  0x00, 0xf0, 0x48, 0xff, 0x80, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x14, 0x25, 0xc8, 0x0f, 0x00, 0x10, 0x48, 0x83, 0xfa, 0x00, 0x0f, 0x84, 0x69,
  0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x25, 0xa8, 0x0d, 0x00, 0x10, 0x48, 0x05, 0x00, 0x30, 0x01, 0x00, 0xf0, 0x48, 0xff, 0x80, 0xe0, 0x00, 0x00,
  0x00, 0xbf, 0xc8, 0x0f, 0x00, 0x10, 0x68, 0x00, 0x2d, 0x31, 0x01, 0x6a, 0x00, 0x49, 0x89, 0xe2, 0xbe, 0x80, 0x00, 0x00, 0x00, 0xb8, 0xca, 0x00,
  0x00, 0x00, 0x0f, 0x05, 0x48, 0x83, 0xc4, 0x10, 0x48, 0x83, 0xf8, 0x92, 0x0f, 0x85, 0xaf, 0xff, 0xff, 0xff, 0x48, 0x83, 0x3c, 0x25, 0xc8, 0x0f,
  0x00, 0x10, 0x00, 0x0f, 0x85, 0xa0, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x04, 0x25, 0xa8, 0x0d, 0x00, 0x10, 0x48, 0x05, 0x00, 0x30, 0x01, 0x00, 0xf0,
  0x48, 0xff, 0x80, 0xe8, 0x00, 0x00, 0x00, 0xe9, 0x85, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x04, 0x25, 0xa8, 0x0d, 0x00, 0x10, 0x48, 0x05, 0x00, 0x30,
  0x01, 0x00, 0xf0, 0x48, 0xff, 0x88, 0xc8, 0x00, 0x00, 0x00, 0x49, 0xc7, 0x41, 0x68, 0x03, 0x00, 0x00, 0x00, 0x0f, 0xae, 0xf0, 0x48, 0x83, 0x3c,
  0x25, 0xc8, 0x0f, 0x00, 0x10, 0x00, 0x0f, 0x85, 0xe9, 0xfe, 0xff, 0xff, 0x41, 0x5a, 0x5a, 0x5e, 0x5f, 0xc3]

def parkT : Rt := rt_lit% parkB
set_option maxRecDepth 100000 in
theorem parkT_ok : Rt.Ok parkT 0 := by
  unfold parkT
  rt_ok

/-- The words.  0 and 1: the time that the wait is given; the record's state and SP; the word that says where the thread table is; R10, RDX, RSI, RDI pushed; the way back; whether there are regions, the CPU's number, and the block of its region.
From 13 on they are for all threads: the flag; that the collector sleeps; how many wait, have waited, and have waited too long.  18: the frontier in the region's block.
`.x 0` to `.x 15` are the registers at the call, 20 the thread table's page, 21 the CPU's number, 22 the region's block, 23 the word that says whether there are regions. -/
def parkW (r0 : Bool) : List Ex :=
  [.add (.x 4) (.k (0 - 48)), .add (.x 4) (.k (0 - 40)), .add (.x 9) (.k 0x68), .add (.x 9) (.k 0x70), .k 0x10000DA8,
   .add (.x 4) (.k (0 - 32)), .add (.x 4) (.k (0 - 24)), .add (.x 4) (.k (0 - 16)), .add (.x 4) (.k (0 - 8)), .x 4,
   .k 0x10000FF8, .add .gs (.k 16), .add (.shl (.x 21) 2) (.k 0x10000F08),
   .k 0x10000FC8, .add (.x 20) (.k 0x130C0), .add (.x 20) (.k 0x130C8), .add (.x 20) (.k 0x130E0), .add (.x 20) (.k 0x130E8)] ++ if r0 then [] else [.add (.x 22) (.k 0x30)]

/-- There are regions; the thread's has a block, and that is region 0's or not. -/
def parkE (r0 : Bool) : Env where
  T := parkT
  W := parkW r0
  fa := [(.and (.x 23) (.k 0xFFFFFFFF), 0, false), (.x 22, 0, false), (.x 22, 0x10000040, r0)]
  sh := [2, 3, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18]

/-- Where the thread is, by the model's names (`Stw.Pc`): 0 `pPub`, 1 `p1`, 2 `pWait`, 3 `p3`, 4 `pChk`, 5 `pBack`, 6 `pOut`. -/
def parkSt : Nat → UInt64 | 2 | 3 => 1 | _ => 3
/-- The words that others leave alone while it is there.  While it says PARKED, or has not yet seen the flag clear after saying RUNNING, the collector may change what it pushed. -/
def parkOwn : Nat → List Nat | 0 | 1 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18] | 2 | 3 | 4 | 5 => [0, 1, 2, 3, 4] | _ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
/-- The words that it may write there. -/
def parkMay : Nat → List Nat | 0 => [3, 5, 6, 7, 8, 18] | 1 => [2] | 2 => [0, 1, 14, 15, 16, 17] | 3 => [2, 15] | 5 => [2] | _ => []
/-- The steps from one place to another, and what they do: they are the model's. -/
def parkMv (t u : Nat) (ev : List Ev) : Bool :=
  ev.all (fun | .wr i => (parkMay t).contains i | .sys => t == 2 | _ => true) &&
  match t, u with
  | 0, 1 => true
  | 1, 2 | 3, 4 | 5, 2 => ev == [.wr 2]
  | 2, 3 | 4, 6 => ev == [.rd 13 true]
  | 4, 5 => ev == [.rd 13 false]
  | t, u => t == u

/-- The two calls of the kernel: wake one that sleeps on the collector's word; sleep on the flag, which was not 0, for 20 ms. -/
def parkWake (n : Nd) : Bool := n.g 7 == .e (.add (.x 20) (.k 0x130C0)) && n.g 6 == .e (.k 129) && n.g 2 == .e (.k 1)
def parkWait (n : Nd) : Bool := n.g 7 == .e (.k 0x10000FC8) && n.g 6 == .e (.k 128) && n.g 2 == .nz && n.g 10 == .e (.add (.x 4) (.k (0 - 48))) && look 0 n.kn == some (.e (.k 0)) && look 1 n.kn == some (.e (.k 20000000))

/-- What is known at every place: the state in the record; when it is about to say PARKED, what it has published; at the kernel, the call; at the return, the registers. -/
def parkEn (r0 : Bool) (n : Nd) : Bool :=
  look 2 n.kn == some (.e (.k (parkSt n.tag))) && (n.tag == 0 || look 3 n.kn == some (.e (.add (.x 4) (.k (0 - 32))))) &&
  (n.tag != 1 || (look 5 n.kn == some (.e (.x 10)) && look 6 n.kn == some (.e (.x 2)) && look 7 n.kn == some (.e (.x 6)) && look 8 n.kn == some (.e (.x 7)) && (r0 || look 18 n.kn == some (.e (.x 12))))) &&
  (!n.atSys (parkE r0) || (n.tag == 2 && (parkWake n || parkWait n))) &&
  (!n.atRet (parkE r0) || (n.tag == 6 && n.g 4 == .e (.x 4) && n.g 10 == .wd 5 && n.g 2 == .wd 6 && n.g 6 == .wd 7 && n.g 7 == .wd 8 && [3, 5, 9, 12, 13, 14, 15].all fun i => n.g i == .e (.x i)))

/-- At the call. -/
def parkS (r0 z : Bool) : Nd where
  pc := 0
  tag := 0
  r := (List.range 16).map fun i => .e (.x i)
  kn := [(2, .e (.k 3)), (4, .e (.x 20)), (10, .e (.x 23)), (11, .e (.x 21)), (12, .e (rgX r0 z))]

def parkPlace (r0 : Bool) (n _n' : Nd) (ev : List Ev) : Nat := match n.tag with
  | 0 => if ev.contains (.wr (if r0 then 3 else 18)) then 1 else 0
  | 1 => if ev.contains (.wr 2) then 2 else 1
  | 2 => if n.pc = 0xc9 ∧ ev.contains (.rd 13 true) then 3 else 2
  | 3 => if ev.contains (.wr 2) then 4 else 3
  | 4 => if ev.contains (.rd 13 true) then 6 else if ev.contains (.rd 13 false) then 5 else 4
  | 5 => if ev.contains (.wr 2) then 2 else 5
  | t => t
/-- Only words of its own are kept; and nothing at all of the registers the wait uses, where loops begin. -/
def parkTrim (n : Nd) : Nd :=
  let hd := [0x5d, 0xb3, 0xc9, 0x144].contains n.pc
  let kn := n.kn.filter fun p => (parkOwn n.tag).contains p.1 && !(hd && p.1 < 2)
  let kn := if n.tag = 6 then kn ++ ([5, 6, 7, 8, 9].filter fun i => (look i kn).isNone).map fun i => (i, .wd i) else kn
  let n := { n with kn := kn.mergeSort fun a b => a.1 ≤ b.1 }
  if hd then { n with f := none, r := [0, 1, 2, 6, 7, 8, 10, 11].foldl (fun r i => r.set i .any) n.r } else n

def parkA : List Nd := nds_lit% (parkE true).make (parkPlace true) parkTrim [parkS true true, parkS true false]
def parkB' : List Nd := nds_lit% (parkE false).make (parkPlace false) parkTrim [parkS false false]
/-- **The table.** -/
def parkL (r0 : Bool) : List Nd := if r0 then parkA else parkB'

def parkChk (r0 : Bool) : Bool := (parkE r0).chk parkOwn parkMv (parkEn r0) (parkL r0) && [true, false].all fun z => (parkL r0).any fun m => (parkS r0 z).le m && m.tag == 0
end Mvmproof.Thr
