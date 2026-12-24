import A64proof.Fp
import Mvmproof.Kernel

/-!
# System calls

`A64.lean`'s machine has no rule for `svc`: what one does is up to the kernel.  As in mvmproof, the kernel is a list of
answers settled in advance, `κ i` the answer to the `i`-th call: the word it leaves in x0 and the bytes it writes.  What is
proved for every `κ` is proved for whatever the kernel does, as long as it returns to the instruction after the `svc`
with the other registers, SP, the flags, TPIDR_EL0 and the rest of memory as they were.  Linux keeps all of these on AArch64.  The calls that
do not come back so (`nrOkA`) the machine does not get past.

The spec's calls have x86-64's numbers, which is what Modus's source writes; the translator's words turn them into
AArch64's (`remap`).
-/
namespace A64proof
open Mvmproof

/-- `*aarch64-linux-syscall-remap*`: an x86-64 number and AArch64's. -/
def sysMap : List (Nat × Nat) := [
  (56, 220), (59, 221), (61, 260), (293, 59), (33, 24), (80, 49), (62, 129), (13, 134), (14, 135), (112, 157),
  (231, 94), (257, 56), (262, 79), (263, 35), (266, 36), (267, 78), (268, 53), (269, 48), (271, 73), (79, 17),
  (104, 176), (74, 82), (75, 83), (77, 46), (10, 226), (131, 132), (186, 178), (202, 98), (35, 101), (24, 124),
  (72, 25), (102, 174), (0, 63), (1, 64), (3, 57), (5, 80), (8, 62), (9, 222), (11, 215), (39, 172), (41, 198),
  (42, 203), (43, 202), (44, 206), (45, 207), (48, 210), (51, 204), (54, 208), (55, 209), (49, 200), (50, 201),
  (60, 93), (93, 93), (217, 61), (228, 113), (16, 29), (298, 241)]

/-- AArch64's number for x86-64's `nr`: `nr` itself when the table does not have it. -/
def remapL (l : List (Nat × Nat)) (nr : UInt64) : UInt64 := l.foldl (fun x p => if nr = UInt64.ofNat p.1 then UInt64.ofNat p.2 else x) nr
def remap (nr : UInt64) : UInt64 := remapL sysMap nr

/-- The calls that return to the next instruction with everything but x0 kept: not `exit`, `exit_group`,
`rt_sigreturn`, `clone` and `clone3`.  (`execve` returns only when it fails.) -/
def nrOkA (nr : UInt64) : Bool := !(nr == 93 || nr == 94 || nr == 139 || nr == 220 || nr == 435)

/-- `svc #0` -/
def wSvc : UInt32 := 0xD4000001

/-- The call the machine makes: x8, and x0-x5. -/
def A.kcall (m : A) : KCall := ⟨m.reg 8, m.reg 0, m.reg 1, m.reg 2, m.reg 3, m.reg 4, m.reg 5⟩

/-- Back from a call answered `a`. -/
def A.sysret (m : A) (a : Ans) : A := { m with pc := m.pc + 4, reg := upd m.reg 0 a.ret, mem := a.put m.mem }

/-- `mrs x0, cntvct_el0` and `mrs x0, cntfrq_el0`: the time, and how many of it are a second -/
def clkW (freq : Bool) : UInt32 := if freq then 0xD53BE000 else 0xD53BE040

/-- Reading the clock is a question too, to the world outside the program: it goes in the log as a call with a number no
system call has, and its answer is the next one of the list.  It writes no memory, whatever the answer says. -/
def clkCall (freq : Bool) : KCall := ⟨if freq then 0x100000001 else 0x100000000, 0, 0, 0, 0, 0, 0⟩
def A.clkret (m : A) (a : Ans) : A := { m with pc := m.pc + 4, reg := upd m.reg 0 a.ret }

/-- One step with the kernel, or of a floating-point instruction (`Fp.lean`); with the machine goes what the kernel was asked, the last call first. -/
def stepK (κ : Nat → Ans) (code : List UInt32) (base : Nat) (x : A × List KEv) : Option (A × List KEv) :=
  match mstep code base x.1 with
  | some m' => some (m', x.2)
  | none => if fetch code base x.1.pc.toNat = some wSvc ∧ nrOkA (x.1.reg 8) = true then
      some (x.1.sysret (κ x.2.length), ⟨x.1.kcall, x.1.mem⟩ :: x.2)
    else if fetch code base x.1.pc.toNat = some (clkW false) then some (x.1.clkret (κ x.2.length), ⟨clkCall false, x.1.mem⟩ :: x.2)
    else if fetch code base x.1.pc.toNat = some (clkW true) then some (x.1.clkret (κ x.2.length), ⟨clkCall true, x.1.mem⟩ :: x.2)
    else ((fetch code base x.1.pc.toNat).bind fun w => decodeF w.toNat).map fun i => (execF i x.1, x.2)

def runK (κ : Nat → Ans) (code : List UInt32) (base : Nat) : Nat → A × List KEv → Option (A × List KEv)
  | 0, x => some x
  | k + 1, x => (stepK κ code base x).bind (runK κ code base k)

/-- How many arguments a call takes, by AArch64's number (Linux's `syscalls(2)`); 6 for the ones not here.  What is in the
registers past them is not said: the kernel does not look. -/
def arityMap : List (Nat × Nat) := [
  (23, 1), (24, 3), (29, 3), (34, 3), (35, 3), (38, 4), (46, 2), (56, 4), (57, 1), (62, 3), (63, 3), (64, 3), (79, 4), (82, 1), (83, 1),
  (101, 2), (124, 0), (129, 2), (131, 3), (172, 0), (173, 0), (178, 0), (215, 2), (226, 3), (233, 3)]
def arity (nr : UInt64) : Nat := ((arityMap.find? fun p => nr = UInt64.ofNat p.1).map (·.2)).getD 6

/-- Its `i`-th argument, from 0. -/
def argOf (c : KCall) : Nat → UInt64
  | 0 => c.a1 | 1 => c.a2 | 2 => c.a3 | 3 => c.a4 | 4 => c.a5 | _ => c.a6

/-- The machine's call is the spec's: the number, the arguments it takes, and the memories agree on the program's bytes, `O`.  A byte out is a `write(1, a, 1)`, the
byte at `a`. -/
def EvOkA (O : UInt64 → Prop) : Ev → KEv → Prop
  | .call c M, e => e.c.nr = remap c.nr ∧ (∀ i, i < arity (remap c.nr) → argOf e.c i = argOf c i) ∧ ∀ x, O x → e.mem x.toNat = M x.toNat
  | .out b, e => e.c.nr = 64 ∧ e.c.a1 = 1 ∧ e.c.a3 = 1 ∧ e.mem e.c.a2.toNat = b

/-- The machine made the spec's calls. -/
def LogOkA (O : UInt64 → Prop) : List Ev → List KEv → Prop
  | [], [] => True
  | v :: w, e :: l => EvOkA O v e ∧ LogOkA O w l
  | _, _ => False

theorem LogOkA.length {O : UInt64 → Prop} : ∀ {w : List Ev} {l : List KEv}, LogOkA O w l → l.length = w.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) h.2.length

end A64proof
