import Mvmproof.Take
import Mvmproof.Safe

/-!
# The collector's entry, for a thread that finds another collecting

`emit-x64-stw-entry`: the first 0x101 bytes of the collector's entry (`enT`, `CollEntry.lean`), with `park` (at 0x267f) called from there.  The thread comes because its allocation did not fit.  It pushes twelve registers and looks at the flag.  If that is clear, or has its own token, it goes on at 0x101.
If not, another collects: it notes region 0's count, parks, and comes back; then, if its region is region 0 and the count is another, it takes the frontier and the limit from region 0's block, notes the count and goes on at 0x161, where the allocation is tried again; if not it goes on at 0x101.

`entL r0` is the table of it (`Thr.lean`), `r0` saying whether the thread's region is region 0.  `Proofs/Entry.lean` says what it comes to.
-/
namespace Mvmproof.Thr
open Mvmproof

/-- The words.  From 0 on what the thread pushes: RAX, RSI, RDI, R8, R9, RBX, RCX, RDX, R10, R11, R13, RBP; 12: the way back from `park`, then RDI, RSI, RDX, R10 and the time that a wait is given; 19: the record's state and SP; where the thread table is;
22: whether there are regions, the CPU's number, the block of its region; 25: that there are threads; 26: the count that the thread has noted, in its window.
From 27 on they are for all threads: region 0's count; the flag; that the collector sleeps; how many wait, have waited, and have waited too long; 33: the frontier in the block of its region; 34: if that is region 0, the limit.
`.x 0` to `.x 15` are the registers at the entry, 20 the thread table's page, 21 the CPU's number (twice it), 22 the region's block, 23 the word that says whether there are regions, 40 the entry. -/
def entW (r0 : Bool) : List Ex :=
  ((List.range 19).map fun i => .add (.x 4) (.k (0 - 8 * UInt64.ofNat (i + 1)))) ++
  [.add recX (.k 0x13168), .add recX (.k 0x13170), .k 0x10000DA8, .k 0x10000FF8, .add .gs (.k 16), .add (.shl (.x 21) 2) (.k 0x10000F08), .add (.x 20) (.k 0x13050), .add (.x 41) (.k 0x10005010),
   .k 0x10000060, .k 0x10000FC8, .add (.x 20) (.k 0x130C0), .add (.x 20) (.k 0x130C8), .add (.x 20) (.k 0x130E0), .add (.x 20) (.k 0x130E8), (safeBl r0).add' (.k 0x30)] ++ if r0 then [.k 0x10000078] else []
/-- There is a thread table; there are regions; the thread's has a block, which is not region 0's or is. -/
def entE (r0 : Bool) : Env where
  T := enT
  W := entW r0
  fa := [(.x 20, 0, false), (.and (.x 23) (.k 0xFFFFFFFF), 0, false)] ++ if r0 then [] else [(.x 22, 0, false), (.x 22, 0x10000040, false)]
  sh := [19, 20, 27, 28, 29, 30, 31, 32, 33, 34]
  stop := [0x101, 0x161]
  U := [(9855, parkT)]

/-- Where the thread is, by the model's names: 0 `run`; 1 `pSnap`, 2 `pPub`, 3 `p1`, 4 `pWait`, 5 `p3`, 6 `pChk`, 7 `pBack`, 8 `pOut`; 9 `rCnt`, 10 `rFr`; 11 and 12 `run`, without the block's frontier and with it. -/
def entSt : Nat → UInt64 | 4 | 5 => 1 | _ => 3
/-- The words that others leave alone while it is there.  What it pushed is the collector's to change while a collector need not wait for it; region 0's block is its own while one must. -/
def entOwn (t : Nat) : List Nat := [12, 19, 20, 21, 22, 23, 24, 25, 26] ++ match t with
  | 0 | 1 | 2 | 3 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 27, 33] | 4 => [17, 18] | 5 | 6 | 7 => [] | _ => [27, 33, 34]
/-- The words that it may write there. -/
def entMay : Nat → List Nat | 0 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] | 1 => [26] | 2 => [12, 13, 14, 15, 16, 20, 33] | 3 => [19] | 4 => [17, 18, 29, 30, 31, 32] | 5 => [19, 30] | 7 => [19] | 10 => [26] | _ => []
/-- The steps from one place to another, and what they do: they are the model's. -/
def entMv (r0 : Bool) (t u : Nat) (ev : List Ev) : Bool :=
  ev.all (fun | .wr i => (entMay t).contains i | .sys => t == 4 | _ => true) &&
  match t, u with
  | 0, 1 => ev == []
  | 1, 2 => ev == [.wr 26]
  | 2, 3 => ev == [.wr (if r0 then 20 else 33)]
  | 3, 4 | 5, 6 | 7, 4 => ev == [.wr 19]
  | 4, 5 | 6, 8 => ev == [.rd 28 true]
  | 6, 7 => ev == [.rd 28 false]
  | 8, 9 => ev == []
  | 9, 11 => ev == if r0 then [.cp 26 27 true] else []
  | 9, 10 => r0 && ev == [.cp 26 27 false]
  | 10, 12 => r0
  | t, u => t == u

/-- The two calls of the kernel: `takeWake`; sleep on the flag, which was not 0, for 20 ms. -/
def entWait (n : Nd) : Bool := n.g 7 == .e (.k 0x10000FC8) && n.g 6 == .e (.k 128) && n.g 2 == .nz && n.g 10 == .e (.add (.x 4) (.k (0 - 152))) && look 18 n.kn == some (.e (.k 0)) && look 17 n.kn == some (.e (.k 20000000))
/-- What it has pushed, and what is in it when it parks. -/
def entPu : List (Nat × Nat) := [(0, 0), (1, 6), (2, 7), (3, 8), (4, 9), (5, 3), (6, 1), (7, 2), (8, 10), (9, 11), (10, 13), (11, 5), (13, 7), (16, 12)]
/-- What is known at every place: the state in the record; the SP, once it is published, and what it has pushed and published when it is to say PARKED; the count it has noted; at the kernel, the call; at the end, the registers. -/
def entEn (r0 : Bool) (n : Nd) : Bool :=
  look 19 n.kn == some (.e (.k (entSt n.tag))) &&
  (!(3 ≤ n.tag && n.tag ≤ 7) || look 20 n.kn == some (.e (.add (.x 4) (.k (0 - 136))))) &&
  (n.tag != 3 || ((entPu.all fun p => look p.1 n.kn == some (.e (.x p.2))) && (r0 || look 33 n.kn == some (.e (.x 12))))) &&
  (!(n.tag == 2 || n.tag == 12) || look 26 n.kn == some (.wd 27)) &&
  (!n.atSys (entE r0) || (n.tag == 4 && (takeWake n || entWait n))) && !n.atRet (entE r0) &&
  (!(n.pc == 0x101 || n.pc == 0x161) || ((if n.pc == 0x101 then n.tag == 0 || n.tag == 11 else n.tag == 12) && n.g 4 == .e (.add (.x 4) (.k (0 - 96))) && n.g 5 == .e (.add (.x 4) (.k (0 - 96))) &&
    ([3, 13, 15].all fun i => n.g i == .e (.x i)) && (if n.tag == 12 then n.g 12 == .wd 33 && n.g 14 == .wd 34 else n.g 12 == .e (.x 12) && n.g 14 == .e (.x 14))))

/-- At the first byte. -/
def entS (r0 z : Bool) : Nd where
  pc := 0
  tag := 0
  r := (List.range 16).map fun i => .e (.x i)
  kn := [(19, .e (.k 3)), (21, .e (.x 20)), (22, .e (.x 23)), (23, .e (.x 21)), (24, .e (rgX r0 z)), (25, .nz)]

def entPlace (r0 : Bool) (n n' : Nd) (ev : List Ev) : Nat := match n.tag with
  | 0 => if n'.pc = 0x70 then 1 else 0
  | 1 => if ev.contains (.wr 26) then 2 else 1
  | 2 => if ev.contains (.wr (if r0 then 20 else 33)) then 3 else 2
  | 3 => if ev.contains (.wr 19) then 4 else 3
  | 4 => if n.pc = 0x2748 ∧ ev.contains (.rd 28 true) then 5 else 4
  | 5 => if ev.contains (.wr 19) then 6 else 5
  | 6 => if ev.contains (.rd 28 true) then 8 else if ev.contains (.rd 28 false) then 7 else 6
  | 7 => if ev.contains (.wr 19) then 4 else 7
  | 8 => if n'.pc = 0x89 then 9 else 8
  | 9 => if ev.contains (.cp 26 27 true) ∨ (r0 = false ∧ n'.pc = 0x101) then 11 else if ev.contains (.cp 26 27 false) then 10 else 9
  | 10 => if n.pc = 0xf8 then 12 else 10
  | t => t
/-- Only words of its own are kept; and nothing at all of the registers the wait uses, where loops begin. -/
def entTrim (r0 : Bool) (n : Nd) : Nd :=
  let own := entOwn n.tag
  let hd := [0x26dc, 0x2732, 0x2748, 0x27c3].contains n.pc
  let keep (v : Av) : Bool := match v with | .wd i => own.contains i | _ => true
  let kn := n.kn.filter fun p => own.contains p.1 && keep p.2 && !(hd && (p.1 = 17 || p.1 = 18))
  let ob := if n.tag < 3 then [27] else if 8 ≤ n.tag then (if r0 then [27, 33, 34] else [27]) else []
  let kn := kn ++ (ob.filter fun i => (look i kn).isNone).map fun i => (i, .wd i)
  let n : Nd := { n with kn := kn.mergeSort (fun a b => a.1 ≤ b.1), r := n.r.map fun v => if keep v then v else .any }
  if hd then { n with f := none, r := [0, 1, 2, 6, 7, 8, 10, 11].foldl (fun r i => if n.tag = 3 ∧ i = 8 then r else r.set i .any) n.r }
  else if n.tag = 8 then { n with r := [2, 6, 7, 10].foldl (fun r i => r.set i .any) n.r } else n
def entGo (r0 : Bool) : List Nd := (entE r0).make (entPlace r0) (entTrim r0) [entTrim r0 (entS r0 true), entTrim r0 (entS r0 false)]
def entA : List Nd := nds_lit% entGo true
def entB : List Nd := nds_lit% entGo false
/-- **The table.** -/
def entL (r0 : Bool) : List Nd := if r0 then entA else entB
def entChk (r0 : Bool) : Bool := (entE r0).chk entOwn (entMv r0) (entEn r0) (entL r0) && [true, false].all fun z => (entL r0).any fun m => (entS r0 z).le m && m.tag == 0
end Mvmproof.Thr
