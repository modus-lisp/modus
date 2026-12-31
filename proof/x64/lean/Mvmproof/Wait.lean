import Mvmproof.Take

/-!
# The collector's side of the handshake: waiting for the others

From 0x50c to 0x5ff of the collector's entry (`enT`): record after record, until each other thread's does not say RUNNING; it sleeps while one does.  Then it says that it does not sleep.
`.x 30` is the number of the record that it is at (`j` of the model's `wait j`); at a step it may become the next (`Env.chkL`).  `Proofs/Wait.lean` says what the table comes to.
-/
namespace Mvmproof.Thr
open Mvmproof

/-- The words.  0, 1, 2: the frame's: where the table, the token are, whether the flag was taken; 3 to 6: RDI and RSI pushed, and the time that a wait is given; 7: how many records there are (16 if it says 0); 8: the state in record `.x 30`;
9: the flag; 10: that the collector sleeps; 11, 12: how often it has slept, and too long. -/
def waitW : List Ex :=
  [.add (.x 5) (.k (0 - 8)), .add (.x 5) (.k (0 - 16)), .add (.x 5) (.k (0 - 24)), .add (.x 5) (.k (0 - 0x48)), .add (.x 5) (.k (0 - 0x50)), .add (.x 5) (.k (0 - 0x58)), .add (.x 5) (.k (0 - 0x60)),
   .add (.x 20) (.k 0x130F8), .add (.add (.shl (.x 30) 7) (.x 20)) (.k 0x13168),
   .k 0x10000FC8, .add (.x 20) (.k 0x130C0), .add (.x 20) (.k 0x130D0), .add (.x 20) (.k 0x130D8)]
/-- `z`: the word 7 is 0; if it is not, it is `.x 31`. -/
def waitE (z : Bool) : Env where
  T := enT
  W := waitW
  fa := if z then [] else [(.x 31, 0, false)]
  sh := [7, 8, 9, 10, 11, 12]
  stop := [0x5ff]
/-- What the word 7 has, and how many records that is. -/
def waitC (z : Bool) : Ex := if z then .k 0 else .x 31
def waitN (z : Bool) : Ex := if z then .k 16 else .x 31
/-- The next record. -/
def nxX : Ex := .add (.x 30) (.k 1)

/-- Where the thread is: 0 at the start, `wait 0`; 1 at the loop's head, `wait .x 30`; 2 there, and `.x 30` is a record; 3 `scan 0`. -/
def waitOwn : Nat → List Nat | 2 => [0, 1, 2, 3, 4, 5, 6, 7, 9] | _ => [0, 1, 2, 7, 9]
def waitMay : Nat → List Nat | 0 => [2] | 2 => [3, 4, 5, 6, 10, 11, 12] | 3 => [10] | _ => []
def waitMv (z : Bool) (t u : Nat) (s : Option Ex) (ev : List Ev) : Bool :=
  ev.all (fun | .wr i => (waitMay t).contains i | .sys => t == 2 | _ => true) &&
  match t, u with
  | 0, 1 => s == some (.k 0) && ev == []
  | 1, 2 => s == none && ev == [.ord (.x 30) (waitN z) true false]
  | 1, 3 => s == none && (ev == [.ord (.x 30) (waitN z) false true] || ev == [.ord (.x 30) (waitN z) false false])
  | 2, 1 => s == some nxX && (ev == [.ord (.shl nxX 1) tokX false true] || ev == [.is 8 3 false])
  | t, u => t == u && s == none

/-- The call of the kernel: `FUTEX_WAIT` on the word that says that the collector sleeps, if it says 1, for 10 ms. -/
def waitSl (n : Nd) : Bool := n.g 7 == .e (.add (.x 20) (.k 0x130C0)) && n.g 6 == .e (.k 128) && n.g 2 == .e (.k 1) && n.g 10 == .e (.add (.x 5) (.k (0 - 0x60))) && look 6 n.kn == some (.e (.k 0)) && look 5 n.kn == some (.e (.k 10000000))
/-- What is known at every place: the frame's words, the number of records and the flag; at the kernel, the call; at the end, the word that says that it does not sleep, and the registers that go on. -/
def waitEn (z : Bool) (n : Nd) : Bool :=
  look 0 n.kn == some (.e (.add (.x 20) (.k 0x13000))) && look 1 n.kn == some (.e tokX) && look 7 n.kn == some (.e (waitC z)) && look 9 n.kn == some (.e tokX) &&
  (!n.atSys (waitE z) || (n.tag == 2 && waitSl n)) && !n.atRet (waitE z) && decide (n.tag ≤ 3) &&
  (n.pc != 0x5ff || (n.tag == 3 && look 2 n.kn == some (.e (.k 1)) && n.g 4 == .e (.add (.x 5) (.k (0 - 0x40))) && [3, 5, 12, 13, 14, 15].all fun i => n.g i == .e (.x i)))

/-- At 0x50c. -/
def waitS (z : Bool) : Nd where
  pc := 0x50c
  tag := 0
  r := (List.range 16).map fun i => if i = 4 then .e (.add (.x 5) (.k (0 - 0x40))) else if [3, 5, 12, 13, 14, 15].contains i then .e (.x i) else .any
  kn := [(0, .e (.add (.x 20) (.k 0x13000))), (1, .e tokX), (7, .e (waitC z)), (9, .e tokX)]

def waitPlace (n n' : Nd) (ev : List Ev) : Nat := match n.tag with
  | 0 => if n'.pc = 0x51e then 1 else 0
  | 1 => if ev.any (fun | .ord _ _ lt _ => lt | _ => false) then 2 else if n.pc = 0x53d then 3 else 1
  | 2 => if (n.pc = 0x569 ∧ ev.any (fun | .ord _ _ _ eq => eq | _ => false)) ∨ (n.pc ≠ 0x5d4 ∧ ev.contains (.is 8 3 false)) then 1 else 2
  | t => t
def waitTrim (E : Env) (n : Nd) : Nd :=
  let own := waitOwn n.tag
  let n : Nd := { n with kn := (n.kn.filter fun p => own.contains p.1).mergeSort fun a b => a.1 ≤ b.1 }
  let n : Nd := if n.tag = 1 then { n with r := n.r.map fun v => if v = .e nxX ∨ v = .e (.x 30) then .e (.x 30) else if v.fr E then v else .any } else n
  if n.pc = 0x51e then { n with f := none, c := none, r := [0, 1, 2, 6, 8, 9, 10, 11].foldl (fun r i => r.set i .any) (if n.r[7]? = some (.e (.k 0)) then n.r.set 7 (.e (.x 30)) else n.r) }
  else if n.pc = 0x572 then { n with f := none, c := none, r := [0, 1, 2, 8, 9, 10, 11].foldl (fun r i => r.set i .any) n.r, kn := n.kn.filter fun p => ![3, 4, 5, 6].contains p.1 } else n
/-- **The table.** -/
def waitL : Bool → List Nd
  | true => nds_lit% (waitE true).make waitPlace (waitTrim (waitE true)) (waitTrim (waitE true) (waitS true))
  | false => nds_lit% (waitE false).make waitPlace (waitTrim (waitE false)) (waitTrim (waitE false) (waitS false))
def waitChk (z : Bool) : Bool := (waitE z).chkL waitOwn (waitMv z) (waitEn z) [.k 0, nxX] (waitL z) && (waitL z).any fun m => (waitS z).le m && m.tag == 0
end Mvmproof.Thr
