import Mvmproof.Thr
import Mvmproof.SymElab
import Mvmproof.Traps

/-!
# Going into a safe region and out of it, once there are threads

`emit-x64-gc-safe-trap`, the templates of `trap #x0542` and `#x0543` (`safeT`, `Traps.lean`).  A thread goes into a safe region before it asks the kernel for something that may take long; a collector need not wait for it then.
* In (281 bytes): it pushes ten registers; publishes its frame's top (RBP - 8) and the frontier; notes region 0's count of collections; says SAFE (2); wakes the collector if that sleeps.
* Out (500 bytes): it says RUNNING (3) and looks at the flag; if it is taken it says SAFE again, waits until it is clear and begins once more.  Then, if its region is region 0 and the count is not the one it noted, it takes the frontier and the limit from the block and notes the count.

`safeL lv r0` is the table (`Thr.lean`): `lv` says which of the two, `r0` whether the thread's region is region 0.  Here the thread table is there and says that there are threads; that nothing happens if not is `safe_run` in `Proofs/Traps.lean`.  `Proofs/Safe.lean` says what the table comes to.
-/
namespace Mvmproof.Thr
open Mvmproof

def enterT : Rt := rt_lit% (safeT false)
def leaveT : Rt := rt_lit% (safeT true)
def safeRt (lv : Bool) : Rt := if lv then leaveT else enterT
def safeN (lv : Bool) : Nat := if lv then 500 else 281
set_option maxRecDepth 100000 in
theorem enterT_ok : Rt.Ok enterT 0 := by
  unfold enterT
  rt_ok
set_option maxRecDepth 100000 in
theorem leaveT_ok : Rt.Ok leaveT 0 := by
  unfold leaveT
  rt_ok

/-- The block of the thread's region. -/
def safeBl (r0 : Bool) : Ex := if r0 then .k 0x10000040 else .x 22
/-- The words.  0 and 1: the time that the wait is given; the record's state and SP; the word that says where the thread table is; from 5 on R11, R10, R9, R8, RDI, RSI, RDX, RCX, RBX and RAX pushed;
15: whether there are regions, the CPU's number, the block of its region; 18: that there are threads; 19: the count that the thread noted, in its window.
From 20 on they are for all threads: region 0's count; the flag; that the collector sleeps; how many wait, have waited, and have waited too long.  26: the frontier in the block of its region; 27: if that is region 0, the limit.
`.x 0` to `.x 15` are the registers at the call, 20 the thread table's page, 21 the CPU's number (twice it), 22 the region's block, 23 the word that says whether there are regions. -/
def safeW (r0 : Bool) : List Ex :=
  [.add (.x 4) (.k (0 - 96)), .add (.x 4) (.k (0 - 88)), .add (.add (.shl (.x 21) 6) (.x 20)) (.k 0x13168), .add (.add (.shl (.x 21) 6) (.x 20)) (.k 0x13170), .k 0x10000DA8,
   .add (.x 4) (.k (0 - 80)), .add (.x 4) (.k (0 - 72)), .add (.x 4) (.k (0 - 64)), .add (.x 4) (.k (0 - 56)), .add (.x 4) (.k (0 - 48)),
   .add (.x 4) (.k (0 - 40)), .add (.x 4) (.k (0 - 32)), .add (.x 4) (.k (0 - 24)), .add (.x 4) (.k (0 - 16)), .add (.x 4) (.k (0 - 8)),
   .k 0x10000FF8, .add .gs (.k 16), .add (.shl (.x 21) 2) (.k 0x10000F08), .add (.x 20) (.k 0x13050), .add (.x 41) (.k 0x10005010),
   .k 0x10000060, .k 0x10000FC8, .add (.x 20) (.k 0x130C0), .add (.x 20) (.k 0x130C8), .add (.x 20) (.k 0x130E0), .add (.x 20) (.k 0x130E8),
   (safeBl r0).add' (.k 0x30)] ++ if r0 then [.k 0x10000078] else []

/-- There is a thread table; there are regions; the thread's has a block, which is not region 0's or is. -/
def safeE (lv r0 : Bool) : Env where
  T := safeRt lv
  W := safeW r0
  fa := [(.x 20, 0, false), (.and (.x 23) (.k 0xFFFFFFFF), 0, false)] ++ if r0 then [] else [(.x 22, 0, false), (.x 22, 0x10000040, false)]
  sh := [2, 3, 20, 21, 22, 23, 24, 25, 26, 27]
  stop := [safeN lv]

/-- Where the thread is, by the model's names (`Stw.Pc`): 0 `sPub`, 1 `sSnap`, 2 `sSt`, 3 `asleep`; 4 `l3`, 5 `lFlag`, 6 `l2`, 7 `lWait`, 8 `rCnt`, 9 `rFr`; 10 and 11 `run`, without the block's frontier and with it. -/
def safeSt : Nat → UInt64 | 3 | 4 | 7 => 2 | _ => 3
/-- The words that others leave alone while it is there.  Region 0's block too, while a collector would have to wait for the thread: it says RUNNING and has not gone back since. -/
def safeOwn (t : Nat) : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] ++ match t with | 0 | 1 | 2 => [20, 26] | 3 | 4 | 5 | 6 => [] | 7 => [0, 1] | _ => [20, 26, 27]
/-- The words that it may write there. -/
def safeMay : Nat → List Nat | 0 => [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 26] | 1 => [19] | 2 => [2] | 3 => [22] | 4 => [2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 23] | 6 => [2] | 7 => [0, 1, 22, 23, 24, 25] | 9 => [19] | _ => []
/-- The steps from one place to another, and what they do: they are the model's. -/
def safeMv (r0 : Bool) (t u : Nat) (ev : List Ev) : Bool :=
  ev.all (fun | .wr i => (safeMay t).contains i | .sys => t == 3 || t == 7 | _ => true) &&
  match t, u with
  | 0, 1 => ev == [.wr 26]
  | 1, 2 => ev == [.wr 19]
  | 2, 3 | 4, 5 | 6, 7 => ev == [.wr 2]
  | 5, 6 => ev == [.rd 21 false]
  | 5, 8 | 7, 4 => ev == [.rd 21 true]
  | 8, 10 => ev == if r0 then [.cp 19 20 true] else []
  | 8, 9 => r0 && ev == [.cp 19 20 false]
  | 9, 11 => r0
  | t, u => t == u

/-- The two calls of the kernel: wake one that sleeps on the collector's word; sleep on the flag, which was not 0, for 20 ms. -/
def safeWake (n : Nd) : Bool := n.g 7 == .e (.add (.x 20) (.k 0x130C0)) && n.g 6 == .e (.k 129) && n.g 2 == .e (.k 1)
def safeWait (n : Nd) : Bool := n.g 7 == .e (.k 0x10000FC8) && n.g 6 == .e (.k 128) && n.g 2 == .nz && n.g 10 == .e (.add (.x 4) (.k (0 - 96))) && look 0 n.kn == some (.e (.k 0)) && look 1 n.kn == some (.e (.k 20000000))

/-- What is known at every place: the state in the record; what it has published, and the count it has noted; at the kernel, the call; at the end, the registers. -/
def safeEn (lv r0 : Bool) (n : Nd) : Bool :=
  look 2 n.kn == some (.e (.k (safeSt n.tag))) &&
  (!(n.tag == 1 || n.tag == 2 || n.tag == 3) || look 3 n.kn == some (.e (.add (.x 5) (.k (0 - 8))))) &&
  (!(n.tag == 1 || n.tag == 2) || look 26 n.kn == some (.e (.x 12))) &&
  (!(n.tag == 2 || n.tag == 11) || look 19 n.kn == some (.wd 20)) &&
  (!n.atSys (safeE lv r0) || (n.tag == 3 && safeWake n) || (n.tag == 7 && (safeWake n || safeWait n))) &&
  (n.pc != safeN lv || ((if lv then n.tag == 10 || n.tag == 11 else n.tag == 3) && n.g 6 == .e (.x 15) && ([0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 15].all fun i => n.g i == .e (.x i)) &&
    (if n.tag == 11 then n.g 12 == .wd 26 && n.g 14 == .wd 27 else n.g 12 == .e (.x 12) && n.g 14 == .e (.x 14))))

/-- At the first byte. -/
def safeS (lv r0 z : Bool) : Nd where
  pc := 0
  tag := if lv then 4 else 0
  r := (List.range 16).map fun i => .e (.x i)
  kn := [(2, .e (.k (if lv then 2 else 3))), (4, .e (.x 20)), (15, .e (.x 23)), (16, .e (.x 21)), (17, .e (rgX r0 z)), (18, .nz)]

def safePlace (lv r0 : Bool) (n _n' : Nd) (ev : List Ev) : Nat := match n.tag with
  | 0 => if ev.contains (.wr 26) then 1 else 0
  | 1 => if ev.contains (.wr 19) then 2 else 1
  | 2 => if ev.contains (.wr 2) then 3 else 2
  | 4 => if ev.contains (.wr 2) then 5 else 4
  | 5 => if ev.contains (.rd 21 true) then 8 else if ev.contains (.rd 21 false) then 6 else 5
  | 6 => if ev.contains (.wr 2) then 7 else 6
  | 7 => if n.pc = 0xd5 ∧ ev.contains (.rd 21 true) then 4 else 7
  | 8 => if ev.contains (.cp 19 20 true) ∨ (r0 = false ∧ n.pc = 0x1b4) then 10 else if ev.contains (.cp 19 20 false) then 9 else 8
  | 9 => if lv ∧ n.pc = 0x1da then 11 else 9
  | t => t
/-- Only words of its own are kept; and nothing at all of the registers the wait uses, where loops begin. -/
def safeTrim (lv r0 : Bool) (n : Nd) : Nd :=
  let own := safeOwn n.tag
  let hd := lv && [0x4f, 0xbf, 0xd5, 0x150].contains n.pc
  let keep (v : Av) : Bool := match v with | .wd i => own.contains i | _ => true
  let kn := n.kn.filter fun p => own.contains p.1 && keep p.2 && !(hd && p.1 < 2)
  let ob := if n.tag < 3 then [20] else if 8 ≤ n.tag then (if r0 then [20, 26, 27] else [20]) else []
  let kn := kn ++ (ob.filter fun i => (look i kn).isNone).map fun i => (i, .wd i)
  let n := { n with kn := kn.mergeSort (fun a b => a.1 ≤ b.1), r := n.r.map fun v => if keep v then v else .any }
  if hd then { n with f := none, r := [0, 1, 2, 6, 7, 10, 11].foldl (fun r i => r.set i .any) n.r } else n

def safeGo (lv r0 : Bool) : List Nd := (safeE lv r0).make (safePlace lv r0) (safeTrim lv r0) [safeTrim lv r0 (safeS lv r0 true), safeTrim lv r0 (safeS lv r0 false)]
def safeA : List Nd := nds_lit% safeGo false true
def safeB : List Nd := nds_lit% safeGo false false
def safeC : List Nd := nds_lit% safeGo true true
def safeD : List Nd := nds_lit% safeGo true false
/-- **The table.** -/
def safeL (lv r0 : Bool) : List Nd := if lv then (if r0 then safeC else safeD) else if r0 then safeA else safeB

def safeChk (lv r0 : Bool) : Bool := (safeE lv r0).chk safeOwn (safeMv r0) (safeEn lv r0) (safeL lv r0) && [true, false].all fun z => (safeL lv r0).any fun m => (safeS lv r0 z).le m && m.tag == (safeS lv r0 z).tag
end Mvmproof.Thr
