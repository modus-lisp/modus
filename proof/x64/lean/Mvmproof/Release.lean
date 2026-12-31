import Mvmproof.Thr
import Mvmproof.CollSwap

/-!
# The collector's side of the handshake: giving the flag back

`emit-x64-stw-release`: from 0xd5 to 0x13c of `swD` (`CollSwap.lean`; 9568 bytes into the collector).  The thread, whose region is region 0, writes its frontier and limit into region 0's block and notes the count of collections, as `park`'s caller does when it comes back;
clears the flag; and wakes those that wait, if any do.  `Proofs/Release.lean` says what the table comes to.
-/
namespace Mvmproof.Thr
open Mvmproof

/-- The words: region 0's frontier and limit; the count of its collections, and what this thread has noted of it; the flag; where the thread table is; how many wait.
`.x 20` is the thread table's page, `.x 22` what the flag has, `.x 24` the count, `.x 41` FS. -/
def relW : List Ex := [.k 0x10000070, .k 0x10000078, .k 0x10000060, .add (.x 41) (.k 0x10005010), .k 0x10000FC8, .k 0x10000DA8, .add (.x 20) (.k 0x130C8)]
def relE : Env where
  T := swD
  W := relW
  fa := []
  sh := [0, 1, 2, 4, 6]
  stop := [0x13c]

/-- Where the thread is, by the model's names: 0 `front`, 1 `clear`, 2 `run`. -/
def relOwn : Nat → List Nat | 2 => [3, 5] | _ => [0, 1, 2, 3, 4, 5]
def relMay : Nat → List Nat | 0 => [0, 1, 3] | 1 => [4] | _ => []
def relMv (t u : Nat) (ev : List Ev) : Bool :=
  ev.all (fun | .wr i => (relMay t).contains i | .sys => t == 2 | _ => true) &&
  match t, u with
  | 0, 1 => ev == [.wr 3]
  | 1, 2 => ev == [.wr 4]
  | t, u => t == u && !ev.contains (.wr 3) && !ev.contains (.wr 4)

/-- The call of the kernel: `FUTEX_WAKE` of all, on the flag. -/
def relWake (n : Nd) : Bool := n.g 7 == .e (.k 0x10000FC8) && n.g 6 == .e (.k 129) && n.g 2 == .e (.k 0x7FFFFFFF)
/-- What is known at every place: the count noted, once it is; the block, until the flag is clear; the call at the kernel; and at the end, that the flag has been cleared, and the registers that go on. -/
def relEn (n : Nd) : Bool :=
  (n.tag == 0 || look 3 n.kn == some (.e (.x 24))) && (n.tag != 1 || (look 0 n.kn == some (.e (.x 12)) && look 1 n.kn == some (.e (.x 14)) && look 2 n.kn == some (.e (.x 24)))) &&
  (!n.atSys relE || (n.tag == 2 && relWake n)) && !n.atRet relE &&
  (n.pc != 0x13c || (n.tag == 2 && !n.buf && [3, 4, 5, 8, 9, 12, 13, 14, 15].all fun i => n.g i == .e (.x i)))

/-- At 0xd5. -/
def relS : Nd where
  pc := 0xd5
  tag := 0
  r := (List.range 16).map fun i => .e (.x i)
  kn := [(2, .e (.x 24)), (4, .e (.x 22)), (5, .e (.x 20))]
def relPlace (n _n' : Nd) (ev : List Ev) : Nat := if ev.contains (.wr 3) then 1 else if ev.contains (.wr 4) then 2 else n.tag
def relTrim (n : Nd) : Nd := { n with kn := (n.kn.filter fun p => (relOwn n.tag).contains p.1).mergeSort fun a b => a.1 ≤ b.1 }
/-- **The table.** -/
def relL : List Nd := nds_lit% relE.make relPlace relTrim [relTrim relS]
def relChk : Bool := relE.chk relOwn relMv relEn relL && relL.any fun m => relS.le m && m.tag == 0
end Mvmproof.Thr
