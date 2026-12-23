import Mvmproof.X64

/-!
# System calls

`X64.lean`'s machine has no rule for `syscall`: what one does is up to the kernel.  Here the
kernel is a list of answers settled in advance, `κ i` the answer to the `i`-th call: the word it
leaves in RAX and the bytes it writes.  What is proved for every `κ` is proved for whatever the
kernel does, as long as it returns to the instruction after the call with the other registers,
the FS base and the rest of memory as they were.  The calls that do not (`nrOk`) the machine
does not get past.

`rdtscp` is such a call too: the time stamp comes from outside, the answer's word.

A context switch leaves the stack: `restore-ctx` ends in a `jmp rax` into another context, on another
stack, and this one goes on when something, some time, jumps back to a context saved here.  What
runs between is outside too: its answer is the registers and the memory at that jump back
(`X.landed`).  `ReachesK` may pass such a jump that way (`away`); a run that did has an `away` in
its log, and a run without one is the machine's own, step by step.

The machine's `log` has what the kernel was asked, the last call first: the number, the six
arguments, and the memory at the time (what a `write` writes is there).
-/
namespace Mvmproof

/-- A system call's number and arguments: RAX; RDI, RSI, RDX, R10, R8, R9. -/
structure KCall where
  nr : UInt64
  a1 : UInt64
  a2 : UInt64
  a3 : UInt64
  a4 : UInt64
  a5 : UInt64
  a6 : UInt64
  deriving DecidableEq, Repr

/-- The kernel's answer: the result, and the bytes it writes.  After a switch away: the bytes the others
wrote, and the registers as the jump back leaves them. -/
structure Ans where
  ret : UInt64
  wr : Nat → Option UInt8 := fun _ => none
  reg : Nat → UInt64 := fun _ => 0

/-- Memory after the kernel's writes. -/
def Ans.put (a : Ans) (M : Nat → UInt8) : Nat → UInt8 := fun x => (a.wr x).getD (M x)

/-- The calls that return to the next instruction, the registers but RAX, RCX and R11, the FS
base and the stack kept: not `rt_sigreturn`, `clone`, `vfork` and `clone3` (a child on another
stack, or on ours), `exit`, `arch_prctl` (it can move FS) and `exit_group`.  (`execve` returns
only when it fails; after `fork` both processes go on, each with its own answers.) -/
def nrOk (nr : UInt64) : Bool :=
  !(nr == 15 || nr == 56 || nr == 58 || nr == 60 || nr == 158 || nr == 231 || nr == 435)

/-- One call as the machine made it: the call, and memory then; or a reading of the time-stamp
counter; or a switch away, through the save area at `a`, and memory then. -/
inductive KEv where
  | sys (c : KCall) (mem : Nat → UInt8)
  | tsc
  | away (a : UInt64) (mem : Nat → UInt8)

def X.kcall (m : X) : KCall := ⟨m.reg 0, m.reg 7, m.reg 6, m.reg 2, m.reg 10, m.reg 8, m.reg 9⟩

/-- What the spec's program asked of the kernel: a call, the memory then being `M`; or a byte
written to standard output (the serial port of a hosted build: `write(1, a, 1)`, the byte at
`a`, a word of the trap's own). -/
inductive Ev where
  | call (c : KCall) (M : Nat → UInt8)
  | out (b : UInt8)
  /-- the clock read (`trap #x0310`) -/
  | clock
  /-- `restore-ctx` of the area at `a`, the memory then `M` -/
  | away (a : UInt64) (M : Nat → UInt8)

/-- The machine's call is the spec's: the memories agree on the program's bytes, `O`. -/
def EvOk (O : UInt64 → Prop) : Ev → KEv → Prop
  | .call c M, .sys c' M' => c' = c ∧ ∀ x, O x → M' x.toNat = M x.toNat
  | .out b, .sys c' M' => c'.nr = 1 ∧ c'.a1 = 1 ∧ c'.a3 = 1 ∧ M' c'.a2.toNat = b
  | .clock, .tsc => True
  | .away a M, .away a' M' => a' = a ∧ ∀ x, O x → M' x.toNat = M x.toNat
  | _, _ => False

/-- The machine made the spec's calls. -/
def LogOk (O : UInt64 → Prop) : List Ev → List KEv → Prop
  | [], [] => True
  | v :: w, e :: l => EvOk O v e ∧ LogOk O w l
  | _, _ => False

theorem LogOk.length {O : UInt64 → Prop} : ∀ {w : List Ev} {l : List KEv}, LogOk O w l → l.length = w.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) h.2.length

/-- RIP is at a `syscall`, `len` bytes. -/
def SysAt (code : List UInt8) (base : Nat) (m : X) (len : Nat) : Prop :=
  base ≤ m.rip ∧ fetch m.rip (code.drop (m.rip - base)) = some (.syscall, len)

/-- Back from a call answered `a`: RAX the answer, RCX the next instruction's address, R11 (the
flags word) and the flags anything. -/
def X.back (m : X) (len : Nat) (a : Ans) (r11 : UInt64) (zf sf cf of : Bool) : X :=
  { m with rip := m.rip + len, zf := zf, sf := sf, cf := cf, of := of, mem := a.put m.mem,
           reg := upd (upd (upd m.reg 1 (UInt64.ofNat (m.rip + len))) 11 r11) 0 a.ret }

/-- RIP is at an `rdtscp`. -/
def TscAt (code : List UInt8) (base : Nat) (m : X) : Prop :=
  base ≤ m.rip ∧ fetch m.rip (code.drop (m.rip - base)) = some (.rdtscp, 3)

/-- After an `rdtscp` that read `w`: RAX its low half, RDX its high half, RCX the CPU's number
(anything). -/
def X.ticked (m : X) (w aux : UInt64) : X :=
  { m with rip := m.rip + 3, reg := upd (upd (upd m.reg 1 aux) 2 (w >>> 32)) 0 (w &&& 0xFFFFFFFF) }

/-- RIP is at a `jmp rax`. -/
def JmpAt (code : List UInt8) (base : Nat) (m : X) : Prop :=
  base ≤ m.rip ∧ fetch m.rip (code.drop (m.rip - base)) = some (.jmpReg 0, 2)

/-- After another context's `jmp rax` back: its registers and memory, RIP its RAX, the bases of FS and
GS as they were here.  The flags and the FP registers are anything (`j`'s). -/
def X.landed (m : X) (a : Ans) (j : X) : X :=
  { j with rip := (a.reg 0).toNat, reg := a.reg, mem := a.put m.mem, fs := m.fs, gs := m.gs }

/-- RIP is at the float instruction `i`, `len` bytes. -/
def SseAt (code : List UInt8) (base : Nat) (m : X) (i : FI) (len : Nat) : Prop :=
  base ≤ m.rip ∧ fetch m.rip (code.drop (m.rip - base)) = some (.sse i, len)

/-- One step with the kernel: an instruction (a float one apart), or a call. -/
inductive StepK (κ : Nat → Ans) (code : List UInt8) (base : Nat) : X → List KEv → X → List KEv → Prop
  | step {m m' l} : Step code base m m' → StepK κ code base m l m' l
  | sys {m l len r11 zf sf cf of} : SysAt code base m len → nrOk (m.reg 0) = true →
      StepK κ code base m l (m.back len (κ l.length) r11 zf sf cf of) (.sys m.kcall m.mem :: l)
  | tsc {m l aux} : TscAt code base m → StepK κ code base m l (m.ticked (κ l.length).ret aux) (.tsc :: l)
  | sse {m l i len} : SseAt code base m i len → StepK κ code base m l (i.exec (m.rip + len) m) l

/-- Every run from `m`, the calls of `l` made, reaches `P`; at a `jmp rax` it may go on from where the
outside comes back. -/
inductive ReachesK (κ : Nat → Ans) (code : List UInt8) (base : Nat) (P : X → List KEv → Prop) : X → List KEv → Prop where
  | done {m l} : P m l → ReachesK κ code base P m l
  | step {m l} : (∃ m' l', StepK κ code base m l m' l') →
      (∀ m' l', StepK κ code base m l m' l' → ReachesK κ code base P m' l') → ReachesK κ code base P m l
  | away {m l} : JmpAt code base m →
      (∀ j, ReachesK κ code base P (m.landed (κ l.length) j) (.away (m.reg 11) m.mem :: l)) → ReachesK κ code base P m l

variable {κ : Nat → Ans} {code : List UInt8} {base : Nat}

theorem ReachesK.trans {P Q : X → List KEv → Prop} {m : X} {l : List KEv} (h : ReachesK κ code base P m l)
    (hq : ∀ m' l', P m' l' → ReachesK κ code base Q m' l') : ReachesK κ code base Q m l := by
  induction h with
  | done hp => exact hq _ _ hp
  | step he _ ih => exact .step he ih
  | away hj _ ih => exact .away hj ih

theorem ReachesK.mono {P Q : X → List KEv → Prop} {m : X} {l : List KEv} (h : ReachesK κ code base P m l)
    (hpq : ∀ m' l', P m' l' → Q m' l') : ReachesK κ code base Q m l := h.trans fun m' l' hp => .done (hpq m' l' hp)

theorem StepK.fs_eq {m m' : X} {l l' : List KEv} (h : StepK κ code base m l m' l') : m'.fs = m.fs := by
  cases h with
  | step h => exact h.fs_eq
  | sys => rfl
  | tsc => rfl
  | sse => exact FI.fs_eq _ _ _

theorem ReachesK.keepFs {P : X → List KEv → Prop} {m : X} {l : List KEv} (h : ReachesK κ code base P m l) :
    ReachesK κ code base (fun m' l' => P m' l' ∧ m'.fs = m.fs) m l := by
  induction h with
  | done hp => exact .done ⟨hp, rfl⟩
  | step he _ ih => exact .step he fun m' l' hs => (ih m' l' hs).mono fun _ _ ⟨hp, e⟩ => ⟨hp, e.trans hs.fs_eq⟩
  | away hj _ ih => exact .away hj ih

theorem StepK.gs_eq {m m' : X} {l l' : List KEv} (h : StepK κ code base m l m' l') : m'.gs = m.gs := by
  cases h with
  | step h => obtain ⟨_, _, _, _, hx⟩ := h; exact hx.same.2.2
  | sys => rfl
  | tsc => rfl
  | sse => exact FI.gs_eq _ _ _

theorem ReachesK.keepGs {P : X → List KEv → Prop} {m : X} {l : List KEv} (h : ReachesK κ code base P m l) :
    ReachesK κ code base (fun m' l' => P m' l' ∧ m'.gs = m.gs) m l := by
  induction h with
  | done hp => exact .done ⟨hp, rfl⟩
  | step he _ ih => exact .step he fun m' l' hs => (ih m' l' hs).mono fun _ _ ⟨hp, e⟩ => ⟨hp, e.trans hs.gs_eq⟩
  | away hj _ ih => exact .away hj ih

/-- An instruction that `Exec` knows is not a call. -/
theorem Step.stepK {m m' m'' : X} {l l' : List KEv} (h : Step code base m m') (h' : StepK κ code base m l m'' l') :
    Step code base m m'' ∧ l' = l := by
  cases h' with
  | step h => exact ⟨h, rfl⟩
  | sys hs _ | sse hs | tsc hs =>
    obtain ⟨i, len, _, hf, hx⟩ := h
    rw [hs.2] at hf; cases hf; cases hx

/-- A run without calls, and on. -/
theorem Reaches.transK {P : X → Prop} {Q : X → List KEv → Prop} {m : X} {l : List KEv} (h : Reaches code base P m)
    (hq : ∀ m', P m' → ReachesK κ code base Q m' l) : ReachesK κ code base Q m l := by
  induction h with
  | done hp => exact hq _ hp
  | step he _ ih =>
    obtain ⟨m', hs⟩ := he
    exact .step ⟨m', l, .step hs⟩ fun m'' l' h' => by
      obtain ⟨h1, rfl⟩ := hs.stepK h'
      exact ih _ h1

theorem Reaches.monoK {P : X → Prop} {Q : X → List KEv → Prop} {m : X} {l : List KEv} (h : Reaches code base P m)
    (hq : ∀ m', P m' → Q m' l) : ReachesK κ code base Q m l := h.transK fun m' hp => .done (hq m' hp)

/-- One instruction at `r`, then `P` from wherever it leads. -/
theorem ReachesK.atF {P : X → List KEv → Prop} {m : X} {l : List KEv} {r : Nat} {i : Instr} {len : Nat} (hr : m.rip = r)
    (hb : base ≤ r) (hd : fetch r (code.drop (r - base)) = some (i, len)) (hex : ∃ m', Exec (r + len) i m m')
    (h : ∀ m', Exec (r + len) i m m' → ReachesK κ code base P m' l) : ReachesK κ code base P m l :=
  (Reaches.atF (P := fun m' => Exec (r + len) i m m') hr hb hd hex fun _ h => .done h).transK h

/-- One system call. -/
theorem ReachesK.sys {P : X → List KEv → Prop} {m : X} {l : List KEv} {len : Nat} (hs : SysAt code base m len)
    (hn : nrOk (m.reg 0) = true)
    (h : ∀ r11 zf sf cf of, ReachesK κ code base P (m.back len (κ l.length) r11 zf sf cf of) (.sys m.kcall m.mem :: l)) : ReachesK κ code base P m l := by
  refine .step ⟨_, _, .sys (r11 := 0) (zf := false) (sf := false) (cf := false) (of := false) hs hn⟩ fun m' l' h' => ?_
  cases h' with
  | step h' =>
    obtain ⟨i, len', _, hf, hx⟩ := h'
    rw [hs.2] at hf; cases hf; cases hx
  | sys hs' _ =>
    have := hs.2.symm.trans hs'.2
    cases this
    exact h ..
  | sse hs' | tsc hs' => have := hs.2.symm.trans hs'.2; cases this

/-- One float instruction. -/
theorem ReachesK.sse {P : X → List KEv → Prop} {m : X} {l : List KEv} {i : FI} {len : Nat} (hs : SseAt code base m i len)
    (h : ReachesK κ code base P (i.exec (m.rip + len) m) l) : ReachesK κ code base P m l := by
  refine .step ⟨_, _, .sse hs⟩ fun m' l' h' => ?_
  cases h' with
  | step h' =>
    obtain ⟨i, len', _, hf, hx⟩ := h'
    rw [hs.2] at hf; cases hf; cases hx
  | sys hs' _ | tsc hs' => have := hs.2.symm.trans hs'.2; cases this
  | sse hs' => have := hs.2.symm.trans hs'.2; cases this; exact h

/-- One reading of the time-stamp counter. -/
theorem ReachesK.tsc {P : X → List KEv → Prop} {m : X} {l : List KEv} (hs : TscAt code base m)
    (h : ∀ aux, ReachesK κ code base P (m.ticked (κ l.length).ret aux) (.tsc :: l)) : ReachesK κ code base P m l := by
  refine .step ⟨_, _, .tsc (aux := 0) hs⟩ fun m' l' h' => ?_
  cases h' with
  | step h' =>
    obtain ⟨i, len', _, hf, hx⟩ := h'
    rw [hs.2] at hf; cases hf; cases hx
  | sys hs' _ | sse hs' => have := hs.2.symm.trans hs'.2; cases this
  | tsc _ => exact h _

end Mvmproof
