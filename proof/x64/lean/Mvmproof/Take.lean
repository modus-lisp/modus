import Mvmproof.Park
import Mvmproof.CollEntry

/-!
# The collector's side of the handshake: taking the flag, waiting for the others, giving it back

`emit-x64-stw-collector-begin` and `emit-x64-stw-release`, in three pieces, each with its table (`Thr.lean`); offsets are from the collector's entry (`enT`, `CollEntry.lean`).
* **Taking the flag** (from 0x4b6 to 0x50c): the thread writes down where the table and its record are, and its token (twice its number, and 2), and puts the token into the flag if that is 0; if it is not, another collects, and it calls `park` (at 0x26a1) and tries again.  The call is part of the table.
* **Waiting** (from 0x50c to 0x5ff): record after record, until each other thread's does not say RUNNING; it sleeps while one does.  Then it says that it does not sleep.  `.x 30` is the record's number.
* **Giving back** (`Release.lean`).

`Proofs/Take.lean` and `Proofs/Wait.lean` say what the tables come to.
-/
namespace Mvmproof.Thr
open Mvmproof

/-- The thread's record. -/
def recX : Ex := .add (.shl (.x 21) 6) (.x 20)
/-- What a thread puts into the flag. -/
def tokX : Ex := .add (.x 21) (.k 2)

/-! ## Taking the flag -/

/-- The words.  From 0 on: the frame's, where the table, the token, whether the flag was taken, and the record are; 4: the record's state and SP; where the thread table is; 7: the way back from `park`, and RDI, RSI, RDX and R10 pushed; the time that a wait is given;
14: whether there are regions, the CPU's number, the block of its region.  From 17 on they are for all threads: the flag; that the collector sleeps; how many wait, have waited, and have waited too long.
`.x 5` is RBP, `.x 20` the thread table's page, `.x 21` the CPU's number (twice it), `.x 23` the word that says whether there are regions, `.x 40` the collector's entry. -/
def takeW : List Ex :=
  [.add (.x 5) (.k (0 - 8)), .add (.x 5) (.k (0 - 16)), .add (.x 5) (.k (0 - 24)), .add (.x 5) (.k (0 - 48)), .add recX (.k 0x13168), .add recX (.k 0x13170), .k 0x10000DA8,
   .add (.x 5) (.k (0 - 0x48)), .add (.x 5) (.k (0 - 0x50)), .add (.x 5) (.k (0 - 0x58)), .add (.x 5) (.k (0 - 0x60)), .add (.x 5) (.k (0 - 0x68)), .add (.x 5) (.k (0 - 0x70)), .add (.x 5) (.k (0 - 0x78)),
   .k 0x10000FF8, .add .gs (.k 16), .add (.shl (.x 21) 2) (.k 0x10000F08),
   .k 0x10000FC8, .add (.x 20) (.k 0x130C0), .add (.x 20) (.k 0x130C8), .add (.x 20) (.k 0x130E0), .add (.x 20) (.k 0x130E8)]
def takeE : Env where
  T := enT
  W := takeW
  fa := [(.and (.x 23) (.k 0xFFFFFFFF), 0, false)]
  sh := [4, 5, 17, 18, 19, 20, 21]
  stop := [0x50c]
  U := [(9889, parkT)]

/-- Where the thread is, by the model's names: 0 `cas`; 1 `pPub`, 2 `p1`, 3 `pWait`, 4 `p3`, 5 `pChk`, 6 `pBack`, 7 `pOut`; 8 `wait 0`. -/
def takeSt : Nat → UInt64 | 3 | 4 => 1 | _ => 3
/-- The words that others leave alone while it is there.  Among them are the frame's, though they are in what another collector reads of a thread that is parked: none is a pointer into the heap.  The flag is its own once it is taken. -/
def takeOwn (t : Nat) : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 14, 15, 16] ++ match t with | 1 | 2 | 7 => [8, 9, 10, 11] | 3 => [12, 13] | 8 => [17] | _ => []
/-- The words that it may write there; besides, the flag, when it takes it. -/
def takeMay : Nat → List Nat | 0 => [0, 1, 3] | 1 => [5, 7, 8, 9, 10, 11] | 2 => [4] | 3 => [12, 13, 18, 19, 20, 21] | 4 => [4, 19] | 6 => [4] | _ => []
def takeMv (t u : Nat) (ev : List Ev) : Bool :=
  ev.all (fun | .wr i => (takeMay t).contains i || (i == 17 && t == 0 && u == 8) | .sys => t == 3 | _ => true) &&
  match t, u with
  | 0, 8 => ev == [.rd 17 true, .wr 17]
  | 0, 1 => ev == [.rd 17 false]
  | 1, 2 => ev == [.wr 5]
  | 2, 3 | 4, 5 | 6, 3 => ev == [.wr 4]
  | 3, 4 | 5, 7 => ev == [.rd 17 true]
  | 5, 6 => ev == [.rd 17 false]
  | 7, 0 => ev == []
  | t, u => t == u

def takeWake (n : Nd) : Bool := n.g 7 == .e (.add (.x 20) (.k 0x130C0)) && n.g 6 == .e (.k 129) && n.g 2 == .e (.k 1)
def takeWait (n : Nd) : Bool := n.g 7 == .e (.k 0x10000FC8) && n.g 6 == .e (.k 128) && n.g 2 == .nz && n.g 10 == .e (.add (.x 5) (.k (0 - 0x78))) && look 13 n.kn == some (.e (.k 0)) && look 12 n.kn == some (.e (.k 20000000))
/-- What is known at every place: the state in the record; in `park`, once it is published, SP; at the kernel, the call; at the end, that the flag has the token, the frame's words, and the registers that go on; and the end is not reached in any other way. -/
def takeEn (n : Nd) : Bool :=
  look 4 n.kn == some (.e (.k (takeSt n.tag))) &&
  (n.tag < 2 || n.tag == 8 || look 5 n.kn == some (.e (.add (.x 5) (.k (0 - 0x68))))) &&
  (!n.atSys takeE || (n.tag == 3 && (takeWake n || takeWait n))) && !n.atRet takeE &&
  (n.tag != 8 || (look 17 n.kn == some (.e tokX) && look 0 n.kn == some (.e (.add (.x 20) (.k 0x13000))) && look 1 n.kn == some (.e tokX) && look 3 n.kn == some (.e (.add recX (.k 0x13100))) &&
    n.g 4 == .e (.add (.x 5) (.k (0 - 0x40))) && [3, 5, 12, 13, 14, 15].all fun i => n.g i == .e (.x i))) &&
  (n.pc != 0x50c || n.tag == 8)

/-- At 0x4b6: RAX is the thread table, RSP 64 below RBP; the flag has not been taken. -/
def takeS (z : Bool) : Nd where
  pc := 0x4b6
  tag := 0
  r := (List.range 16).map fun i => if i = 0 then .e (.add (.x 20) (.k 0x13000)) else if i = 4 then .e (.add (.x 5) (.k (0 - 0x40))) else .e (.x i)
  kn := [(2, .e (.k 0)), (4, .e (.k 3)), (6, .e (.x 20)), (14, .e (.x 23)), (15, .e (.x 21)), (16, .e (rgX true z))]

def takePlace (n n' : Nd) (ev : List Ev) : Nat := match n.tag with
  | 0 => if ev.contains (.wr 17) then 8 else if ev.contains (.rd 17 false) then 1 else 0
  | 1 => if ev.contains (.wr 5) then 2 else 1
  | 2 => if ev.contains (.wr 4) then 3 else 2
  | 3 => if n.pc = 0x276a ∧ ev.contains (.rd 17 true) then 4 else 3
  | 4 => if ev.contains (.wr 4) then 5 else 4
  | 5 => if ev.contains (.rd 17 true) then 7 else if ev.contains (.rd 17 false) then 6 else 5
  | 6 => if ev.contains (.wr 4) then 3 else 6
  | 7 => if n'.pc = 0x507 then 0 else 7
  | t => t
def takeTrim (n : Nd) : Nd :=
  let own := takeOwn n.tag
  let keep (v : Av) : Bool := match v with | .wd i => own.contains i | _ => true
  let lp := [0x26fe, 0x2754, 0x276a, 0x27e5].contains n.pc
  let hd := lp || n.pc = 0x4e0 || n.pc = 0x507
  let n : Nd := { n with kn := (n.kn.filter fun p => own.contains p.1 && keep p.2 && !(lp && (p.1 = 12 || p.1 = 13))).mergeSort (fun a b => a.1 ≤ b.1), r := n.r.map fun v => if keep v then v else .any }
  let n : Nd := if n.tag = 0 ∨ n.tag = 8 then { n with kn := n.kn.filter fun p => p.1 != 5 && p.1 != 7 } else n
  if hd then { n with f := none, r := [0, 1, 2, 6, 7, 8, 9, 10, 11].foldl (fun r i => if n.pc ≠ 0x4e0 ∧ n.pc ≠ 0x507 ∧ (i = 9 ∨ i = 8) then r else r.set i .any) n.r } else n
/-- **The table.** -/
def takeL : List Nd := nds_lit% takeE.make takePlace takeTrim [takeTrim (takeS true), takeTrim (takeS false)]
def takeChk : Bool := takeE.chk takeOwn takeMv takeEn takeL && [true, false].all fun z => takeL.any fun m => (takeS z).le m && m.tag == 0
end Mvmproof.Thr
