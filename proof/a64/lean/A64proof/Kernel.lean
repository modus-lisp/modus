import A64proof.Fp
import A64proof.Ans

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
`rt_sigreturn`, `clone` and `clone3`; nor the four numbers that are no call's but the log's own.  (`execve` returns only when it fails.) -/
def nrOkA (nr : UInt64) : Bool := !(nr == 93 || nr == 94 || nr == 139 || nr == 220 || nr == 435 || nr == 0x100000005 || nr == 0x100000006 || nr == 0x100000002 || nr == 0x100000003)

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
/-- `mrs x9, cntvct_el0`: the collector reads the time so. -/
def clkW9 : UInt32 := 0xD53BE049
def A.clkret9 (m : A) (a : Ans) : A := { m with pc := m.pc + 4, reg := upd m.reg 9 a.ret }

/-- `msr tpidr_el0, x0`: this thread's window from now on is the one at x0.  It goes in the log too, so that the log says where the window is. -/
def wTp : UInt32 := 0xD51BD040
def tpCall (v : UInt64) : KCall := ⟨0x100000002, v, 0, 0, 0, 0, 0⟩
def A.tpset (m : A) : A := { m with pc := m.pc + 4, tp := m.reg 0 }

/-- `br x17`, the end of a context switch: from here on the machine runs on other stacks, by code that is not followed, until something switches
back to this one.  How the machine is then is the next answer: all of it but x18 and x28, which nobody writes, and the memory
the others wrote.  The log says where it went: SP, x29, x27, x19 and the address, and the window it had. -/
def wAway : UInt32 := 0xD61F0220
def A.away (m : A) : KCall := ⟨0x100000003, m.sp, m.reg 29, m.reg 27, m.reg 19, m.reg 17, m.tp⟩
def A.back (m : A) (a : Ans) : A :=
  { pc := a.pc, reg := fun r => if r = 18 ∨ r = 28 then m.reg r else a.reg r, sp := a.sp, n := a.fl.1, z := a.fl.2.1, c := a.fl.2.2.1, v := a.fl.2.2.2,
    mem := a.put m.mem, tp := a.tp, q := a.q }

/-- `clone` with a stack for the child, as the parent sees it: it returns, not with 0.  Of the child nothing is said. -/
def cloneOk (m : A) (a : Ans) : Prop := m.reg 8 = 220 ∧ m.reg 1 ≠ 0 ∧ a.ret ≠ 0
instance (m : A) (a : Ans) : Decidable (cloneOk m a) := by unfold cloneOk; infer_instance

/-- One step with the kernel, or of a floating-point instruction (`Fp.lean`); with the machine goes what the kernel was asked, the last call first. -/
def stepK (κ : Nat → Ans) (code : List UInt32) (base : Nat) (x : A × List KEv) : Option (A × List KEv) :=
  match mstep code base x.1 with
  | some m' => some (m', x.2)
  | none => if fetch code base x.1.pc.toNat = some wSvc ∧ (nrOkA (x.1.reg 8) = true ∨ cloneOk x.1 (κ x.2.length)) then
      some (x.1.sysret (κ x.2.length), ⟨x.1.kcall, x.1.mem⟩ :: x.2)
    else if fetch code base x.1.pc.toNat = some (clkW false) then some (x.1.clkret (κ x.2.length), ⟨clkCall false, x.1.mem⟩ :: x.2)
    else if fetch code base x.1.pc.toNat = some (clkW true) then some (x.1.clkret (κ x.2.length), ⟨clkCall true, x.1.mem⟩ :: x.2)
    else if fetch code base x.1.pc.toNat = some wTp then some (x.1.tpset, ⟨tpCall (x.1.reg 0), x.1.mem⟩ :: x.2)
    else if fetch code base x.1.pc.toNat = some wAway then some (x.1.back (κ x.2.length), ⟨x.1.away, x.1.mem⟩ :: x.2)
    else if fetch code base x.1.pc.toNat = some clkW9 then some (x.1.clkret9 (κ x.2.length), ⟨clkCall false, x.1.mem⟩ :: x.2)
    else ((fetch code base x.1.pc.toNat).bind fun w => decodeF w.toNat).map fun i => (execF i x.1, x.2)

def runK (κ : Nat → Ans) (code : List UInt32) (base : Nat) : Nat → A × List KEv → Option (A × List KEv)
  | 0, x => some x
  | k + 1, x => (stepK κ code base x).bind (runK κ code base k)

/-- How many arguments a call takes, by AArch64's number (Linux's `syscalls(2)`); 6 for the ones not here.  What is in the
registers past them is not said: the kernel does not look. -/
def arityMap : List (Nat × Nat) := [
  (23, 1), (24, 3), (29, 3), (34, 3), (35, 3), (38, 4), (46, 2), (56, 4), (57, 1), (62, 3), (63, 3), (64, 3), (79, 4), (82, 1), (83, 1),
  (101, 2), (124, 0), (129, 2), (131, 3), (172, 0), (173, 0), (178, 0), (215, 2), (220, 5), (226, 3), (233, 3)]
def arity (nr : UInt64) : Nat := ((arityMap.find? fun p => nr = UInt64.ofNat p.1).map (·.2)).getD 6

/-- Its `i`-th argument, from 0. -/
def argOf (c : KCall) : Nat → UInt64
  | 0 => c.a1 | 1 => c.a2 | 2 => c.a3 | 3 => c.a4 | 4 => c.a5 | _ => c.a6

/-! `trap #x0520` hands the kernel two structures from its own stack, which the program does not see.  The log says what is in them: such a call has
a number of the log's own and, for arguments, the words. -/

/-- `rt_sigaction(n, {h, SA_SIGINFO | SA_ONSTACK | SA_NODEFER, no restorer, an empty mask}, NULL, 8)` -/
def sigCall (n : Nat) (h : UInt64) : KCall := ⟨0x100000005, UInt64.ofNat n, h, 0x48000004, 0, 0, 0⟩
/-- `sigaltstack({p, 0, 65536}, NULL)` -/
def altCall (p : UInt64) : KCall := ⟨0x100000006, p, 0x10000, 0, 0, 0, 0⟩

/-- The machine's call is the spec's: the number, the arguments it takes, and the memories agree on the program's bytes, `O`. -/
def AskIs (O : UInt64 → Prop) (c : KCall) (M : Nat → UInt8) (e : KEv) : Prop :=
  e.c.nr = remap c.nr ∧ (∀ i, i < arity (remap c.nr) → argOf e.c i = argOf c i) ∧ ∀ x, O x → e.mem x.toNat = M x.toNat

/-- The same of a call with a structure, whose words are read at the pointer that the machine passes. -/
def SetIs (O : UInt64 → Prop) (c : KCall) (M : Nat → UInt8) (e : KEv) : Prop :=
  ((c.nr = 0x100000005 ∧ e.c.nr = 134 ∧ e.c.a1 = c.a1 ∧ e.c.a3 = 0 ∧ e.c.a4 = 8 ∧
      read64 e.mem e.c.a2 = c.a2 ∧ read64 e.mem (e.c.a2 + 8) = c.a3 ∧ read64 e.mem (e.c.a2 + 16) = 0 ∧ read64 e.mem (e.c.a2 + 24) = 0) ∨
    (c.nr = 0x100000006 ∧ e.c.nr = 132 ∧ e.c.a2 = 0 ∧
      read64 e.mem e.c.a1 = c.a1 ∧ read64 e.mem (e.c.a1 + 8) = 0 ∧ read64 e.mem (e.c.a1 + 16) = c.a2)) ∧
  ∀ x, O x → e.mem x.toNat = M x.toNat

/-- The machine did what the spec's log says.  A byte out is a `write(1, a, 1)`, the byte at `a`. -/
def EvOkA (O : UInt64 → Prop) : Ev → KEv → Prop
  | .call c M, e => AskIs O c M e ∨ SetIs O c M e
  | .out b, e => e.c.nr = 64 ∧ e.c.a1 = 1 ∧ e.c.a3 = 1 ∧ e.mem e.c.a2.toNat = b

/-- The machine made the spec's calls. -/
def LogOkA (O : UInt64 → Prop) : List Ev → List KEv → Prop
  | [], [] => True
  | v :: w, e :: l => EvOkA O v e ∧ LogOkA O w l
  | _, _ => False

theorem LogOkA.length {O : UInt64 → Prop} : ∀ {w : List Ev} {l : List KEv}, LogOkA O w l → l.length = w.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) h.2.length

/-- Where the thread's window is after what the log says, `fs` where it was before: set last, or as the last switch back found it. -/
def tpL (κ : Nat → Ans) (fs : UInt64) : List KEv → UInt64
  | [] => fs
  | e :: l => if e.c.nr = 0x100000002 then e.c.a1 else if e.c.nr = 0x100000003 then (κ l.length).tp else tpL κ fs l
/-- The same, of the program's log. -/
def tpW (κ : Nat → Ans) (fs : UInt64) : List Ev → UInt64
  | [] => fs
  | .call c _ :: w => if c.nr = 0x100000002 then c.a1 else if c.nr = 0x100000003 then (κ w.length).tp else tpW κ fs w
  | .out _ :: w => tpW κ fs w

end A64proof
