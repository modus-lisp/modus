import Mvmproof.X64

/-!
# System calls

`X64.lean`'s machine has no rule for `syscall`: what one does is up to the kernel.  Here the
kernel is a list of answers settled in advance, `κ i` the answer to the `i`-th call: the word it
leaves in RAX and the bytes it writes.  What is proved for every `κ` is proved for whatever the
kernel does, as long as it returns to the instruction after the call with the other registers and
the rest of memory as they were, and the FS and GS bases too unless the call was to set one
(`Bases.after`).  The calls that do not (`KCall.ok`) the machine does not get past.

`rdtscp` and `cpuid` are such calls too (`CpuQ`): the time stamp, and what the CPU says of itself, come from
outside, in the answer.

`clone` comes back twice, once in each thread.  The machine here goes on as the parent, where the answer is not 0
(`KCall.comes`); the child is another machine, which nothing here says anything of.

A context switch leaves the stack: `restore-ctx` ends in a `jmp rax` into another context, on another
stack, and this one goes on when something, some time, jumps back to a context saved here.  What
runs between is outside too: its answer is the registers and the memory at that jump back
(`X.landed`).  `ReachesK` may pass such a jump that way (`away`); a run that did has an `away` in
its log, and a run without one is the machine's own, step by step.

The garbage collector is outside in the same way: at a `call` of it `ReachesK` may go on after the call (`gc`), the
answer saying what the collection did (`X.swept`, `Ans.mv`); the log has a `gc` then.  `weave` (`Proofs/Weave.lean`) puts
several stacks' runs together into one run of the machine that passes nothing.

The machine's `log` has what the kernel was asked, the last call first: the number, the six
arguments, and the memory at the time (what a `write` writes is there).
-/
namespace Mvmproof
variable [Gca]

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

/-- An answer from outside.  The kernel's: the result, and the bytes it writes (`wr`).  After a switch away:
the bytes the others wrote (`oth`), the registers and the FS and GS bases as the jump back leaves them, and `mv` and `top` for
the collections that scanned this stack meanwhile.  A collection's: what it makes of a word it scans (`mv`: the object's new
address, or the word as it was), where the stack it scans ends (`top`), the bytes it writes elsewhere (`oth`), and R12 and
R14 (`reg`). -/
structure Ans where
  ret : UInt64
  wr : Nat → Option UInt8 := fun _ => none
  oth : Nat → Option UInt8 := fun _ => none
  reg : Nat → UInt64 := fun _ => 0
  fs : UInt64 := 0
  gs : UInt64 := 0
  mv : UInt64 → UInt64 := id
  top : Nat := 0

/-- The segment bases: the window FS is on, and the CPU's own words. -/
structure Bases where
  fs : UInt64
  gs : UInt64

/-- Memory after the kernel's writes. -/
def Ans.put (a : Ans) (M : Nat → UInt8) : Nat → UInt8 := fun x => (a.wr x).getD (M x)

/-- Memory after the others ran. -/
def Ans.oput (a : Ans) (M : Nat → UInt8) : Nat → UInt8 := fun x => (a.oth x).getD (M x)

/-- The answer to the call `c`: a `write` writes no memory. -/
def Ans.on (a : Ans) (c : KCall) : Ans := if c.nr = 1 then { a with wr := fun _ => none } else a

theorem Ans.on_wr {a : Ans} {c : KCall} {x : Nat} (h : a.wr x = none) : (a.on c).wr x = none := by
  unfold Ans.on; split <;> first | rfl | exact h

/-- The calls that return to the next instruction, the registers but RAX, RCX and R11, the FS and GS
bases and the stack kept: not `rt_sigreturn`, `clone`, `vfork` and `clone3` (a child on another
stack, or on ours), `exit`, `arch_prctl` (it can move them) and `exit_group`.  (`execve` returns
only when it fails; after `fork` both processes go on, each with its own answers.) -/
def nrOk (nr : UInt64) : Bool :=
  !(nr == 15 || nr == 56 || nr == 58 || nr == 60 || nr == 158 || nr == 231 || nr == 435)

/-- Those, and `arch_prctl(ARCH_SET_GS, _)`, `arch_prctl(ARCH_SET_FS, _)`. -/
def KCall.ok (c : KCall) : Bool := nrOk c.nr || (c.nr == 158 && (c.a1 == 0x1001 || c.a1 == 0x1002))

/-- The calls that return so when the answer is `ret`: those; and in the parent, the `clone` of a child with a stack
of its own. -/
def KCall.comes (c : KCall) (ret : UInt64) : Bool := c.ok || (c.nr == 56 && c.a2 != 0 && ret != 0)

theorem KCall.ok.comes {c : KCall} {ret : UInt64} (h : c.ok = true) : c.comes ret = true := by unfold KCall.comes; rw [h]; rfl

/-- Its `i`-th argument, from 0. -/
def KCall.arg (c : KCall) : Nat → UInt64
  | 0 => c.a1 | 1 => c.a2 | 2 => c.a3 | 3 => c.a4 | 4 => c.a5 | _ => c.a6

/-- What the program asks the CPU: the time-stamp counter, or `cpuid`'s leaf and subleaf. -/
inductive CpuQ where
  /-- `rdtscp`, which says the CPU's number too, and `rdtsc` -/
  | tsc
  | tsc0
  | id (leaf sub : UInt64)
  deriving DecidableEq, Repr

/-- The bases after the call `c` answered `ret`: `arch_prctl` sets one, unless it fails. -/
def Bases.after (b : Bases) (c : KCall) (ret : UInt64) : Bases :=
  if c.nr = 158 ∧ ret = 0 then (if c.a1 = 0x1002 then { b with fs := c.a2 } else { b with gs := c.a2 }) else b

/-- One call as the machine made it: the call, and memory then; or a question to the CPU; or a switch away, and the machine at its `jmp rax`: the registers loaded, R11 the save area. -/
inductive KEv where
  | sys (c : KCall) (mem : Nat → UInt8)
  | cpu (q : CpuQ)
  | away (m : X)
  /-- a collection, `m` the machine at its call of the collector -/
  | gc (m : X)

def X.sb (m : X) : Bases := ⟨m.fs, m.gs⟩

def X.kcall (m : X) : KCall := ⟨m.reg 0, m.reg 7, m.reg 6, m.reg 2, m.reg 10, m.reg 8, m.reg 9⟩

/-- An argument of a call: its value; or it is the address of these words. -/
inductive Arg where
  | val (v : UInt64)
  | ptr (ws : List UInt64)

/-- What a program knows of the words the collector finds at a call: the registers', and words on the stack. -/
structure Roots where
  reg : Nat → Option UInt64
  stk : UInt64 → Prop

/-- What the spec's program asked of the kernel: a call, the memory then being `M`; or a byte
written to standard output (the serial port of a hosted build: `write(1, a, 1)`, the byte at
`a`, a word of the trap's own). -/
inductive Ev where
  | call (c : KCall) (M : Nat → UInt8)
  | out (b : UInt8)
  /-- a call of which this much is said: the first arguments, one for each of `args` -/
  | callW (nr : UInt64) (args : List Arg) (M : Nat → UInt8)
  /-- the clock read (`trap #x0310`), `cpuid` -/
  | cpu (q : CpuQ)
  /-- `restore-ctx` of the area at `a`: what the program knows of the registers (by number) at the jump, the
  memory and the bases then -/
  | away (a : UInt64) (r : Nat → Option UInt64) (M : Nat → UInt8) (b : Bases)
  /-- a collection: what the program knows of the registers at the call, the memory and the bases then -/
  | gc (r : Roots) (M : Nat → UInt8) (b : Bases)

/-- The machine's call is the spec's: the memories agree on the program's bytes, `O`; at a collection RSP is on the stack, `S`, and a multiple of 8; at a switch away the handler stack, in the window `fs`, is not more than it has room for.
At both memory is as `V` says: what is above the outermost frame has stayed. -/
def EvOk (O S : UInt64 → Prop) (fs : UInt64) (V : (Nat → UInt8) → Prop) : Ev → KEv → Prop
  | .call c M, .sys c' M' => c' = c ∧ ∀ x, O x → M' x.toNat = M x.toNat
  | .out b, .sys c' M' => c'.nr = 1 ∧ c'.a1 = 1 ∧ c'.a3 = 1 ∧ M' c'.a2.toNat = b
  | .callW nr args M, .sys c' M' => c'.nr = nr ∧ (∀ i v, args[i]? = some (.val v) → c'.arg i = v) ∧
      (∀ i ws, args[i]? = some (.ptr ws) → ∀ j w, ws[j]? = some w → read64 M' (c'.arg i + UInt64.ofNat (8 * j)) = w) ∧
      ∀ x, O x → M' x.toNat = M x.toNat
  | .cpu q, .cpu q' => q' = q
  | .away a r M b, .away m => m.reg 11 = a ∧ (∀ p w, r p = some w → m.reg p = w) ∧
      (∀ x, O x → m.mem x.toNat = M x.toNat) ∧ m.sb = b ∧ (read64 m.mem (fs + 0x10000400)).toNat ≤ 512 ∧ V m.mem
  | .gc r M b, .gc m => (∀ p w, r.reg p = some w → p < 16 ∧ m.reg p = w) ∧ (∀ x, O x → m.mem x.toNat = M x.toNat) ∧ m.sb = b ∧ S (m.reg 4) ∧
      (∀ w, r.stk w → ∃ a : UInt64, a.toNat % 8 = 0 ∧ (m.reg 4).toNat ≤ a.toNat ∧ S (a + 7) ∧ read64 m.mem a = w) ∧ (m.reg 4).toNat % 8 = 0 ∧ V m.mem
  | _, _ => False

/-- The machine made the spec's calls. -/
def LogOk (O S : UInt64 → Prop) (fs : UInt64) (V : (Nat → UInt8) → Prop) : List Ev → List KEv → Prop
  | [], [] => True
  | v :: w, e :: l => EvOk O S fs V v e ∧ LogOk O S fs V w l
  | _, _ => False

theorem LogOk.length {O S : UInt64 → Prop} {fs : UInt64} {V : (Nat → UInt8) → Prop} : ∀ {w : List Ev} {l : List KEv}, LogOk O S fs V w l → l.length = w.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) h.2.length

/-- RIP is at a `syscall`, `len` bytes. -/
def SysAt (code : List UInt8) (base : Nat) (m : X) (len : Nat) : Prop :=
  base ≤ m.rip ∧ fetch m.rip (code.drop (m.rip - base)) = some (.syscall, len)

/-- Back from a call answered `a`: RAX the answer, RCX the next instruction's address, R11 (the
flags word) and the flags anything, the bases what the call made them. -/
def X.back (m : X) (len : Nat) (a : Ans) (r11 : UInt64) (zf sf cf of : Bool) : X :=
  { m with rip := m.rip + len, zf := zf, sf := sf, cf := cf, of := of, mem := (a.on m.kcall).put m.mem,
           reg := upd (upd (upd m.reg 1 (UInt64.ofNat (m.rip + len))) 11 r11) 0 a.ret,
           fs := (m.sb.after m.kcall a.ret).fs, gs := (m.sb.after m.kcall a.ret).gs }

def CpuQ.ins : CpuQ → Instr
  | .tsc => .rdtscp | .tsc0 => .rdtsc | .id .. => .cpuid
def CpuQ.len : CpuQ → Nat
  | .tsc => 3 | .tsc0 => 2 | .id .. => 2
/-- The registers ask it: `cpuid`'s leaf is EAX, the subleaf ECX. -/
def CpuQ.of (m : X) : CpuQ → Prop
  | .tsc | .tsc0 => True | .id l s => l = m.reg 0 &&& 0xFFFFFFFF ∧ s = m.reg 1 &&& 0xFFFFFFFF

/-- RIP is at an `rdtscp`, an `rdtsc` or a `cpuid`, the registers asking `q`. -/
def CpuAt (code : List UInt8) (base : Nat) (m : X) (q : CpuQ) : Prop :=
  base ≤ m.rip ∧ fetch m.rip (code.drop (m.rip - base)) = some (q.ins, q.len) ∧ q.of m

theorem CpuAt.uniq {code : List UInt8} {base : Nat} {m : X} {q q' : CpuQ} (h : CpuAt code base m q) (h' : CpuAt code base m q') : q' = q := by
  have := h.2.1.symm.trans h'.2.1
  cases q <;> cases q' <;> first | rfl | (cases this; done) | skip
  have h1 := h.2.2; have h2 := h'.2.2
  dsimp only [CpuQ.of] at h1 h2
  rw [h1.1, h1.2, h2.1, h2.2]

/-- After an `rdtscp` that read `a`'s word: RAX its low half, RDX its high half, RCX the CPU's number
(anything); an `rdtsc` leaves RCX alone.  After a `cpuid`: EAX, EBX, ECX and EDX are `a`'s registers', the upper halves 0. -/
def X.told (m : X) (a : Ans) (aux : UInt64) : CpuQ → X
  | .tsc => { m with rip := m.rip + 3, reg := upd (upd (upd m.reg 1 aux) 2 (a.ret >>> 32)) 0 (a.ret &&& 0xFFFFFFFF) }
  | .tsc0 => { m with rip := m.rip + 2, reg := upd (upd m.reg 2 (a.ret >>> 32)) 0 (a.ret &&& 0xFFFFFFFF) }
  | .id .. => { m with rip := m.rip + 2, reg := upd (upd (upd (upd m.reg 3 (a.reg 3 &&& 0xFFFFFFFF)) 2 (a.reg 2 &&& 0xFFFFFFFF))
      1 (a.reg 1 &&& 0xFFFFFFFF)) 0 (a.reg 0 &&& 0xFFFFFFFF) }

/-- RIP is at a `jmp rax`. -/
def JmpAt (code : List UInt8) (base : Nat) (m : X) : Prop :=
  base ≤ m.rip ∧ fetch m.rip (code.drop (m.rip - base)) = some (.jmpReg 0, 2)

/-- Memory after a collection: the words at the multiples of 8 in `[lo, hi)` what `ρ` makes of them, elsewhere `N`. -/
def mvMem (ρ : UInt64 → UInt64) (lo hi : Nat) (M N : Nat → UInt8) : Nat → UInt8 := fun x =>
  if lo ≤ x ∧ x < hi then write64 M (UInt64.ofNat (x / 8 * 8)) (ρ (read64 M (UInt64.ofNat (x / 8 * 8)))) x else N x

/-- After another context's `jmp rax` back: its registers, bases and memory, RIP its RAX.  The stack from the RSP it comes back
with to its top was scanned by the collections meanwhile, `a.mv` what they made of a word; elsewhere memory is what the answer
says.  The flags and the FP registers are anything (`j`'s). -/
def X.landed (m : X) (a : Ans) (j : X) : X :=
  { j with rip := (a.reg 0).toNat, reg := a.reg, mem := mvMem a.mv (a.reg 4).toNat a.top m.mem (a.oput m.mem), fs := a.fs, gs := a.gs }

/-- RIP is at a `call` of the collector. -/
def CallAt (code : List UInt8) (base : Nat) (m : X) : Prop :=
  base ≤ m.rip ∧ ∃ t, fetch m.rip (code.drop (m.rip - base)) = some (.call t, 5) ∧ t.toNat = gcA

/-- After a collection answered `a`, called at `m`.  The collector pushes the registers but RSP, R12, R14 and R15, scans
the stack from there to its top, each word in place, and pops them: each is what `a.mv` makes of it.  R12 and
R14 are the new allocation pointer and limit.  Below RSP, and off the stack, memory is what the answer says.
The flags and the FP registers are anything (`j`'s). -/
def X.swept (m : X) (a : Ans) (j : X) : X :=
  { j with rip := m.rip + 5, fs := m.fs, gs := m.gs, mem := mvMem a.mv (m.reg 4).toNat a.top m.mem (a.oput m.mem),
           reg := fun p => if p = 4 ∨ 15 ≤ p then m.reg p else if p = 12 ∨ p = 14 then a.reg p else a.mv (m.reg p) }

/-- RIP is at the float instruction `i`, `len` bytes. -/
def SseAt (code : List UInt8) (base : Nat) (m : X) (i : FI) (len : Nat) : Prop :=
  base ≤ m.rip ∧ fetch m.rip (code.drop (m.rip - base)) = some (.sse i, len)

/-- One step with the kernel: an instruction (a float one apart), or a call. -/
inductive StepK (κ : Nat → Ans) (code : List UInt8) (base : Nat) : X → List KEv → X → List KEv → Prop
  | step {m m' l} : Step code base m m' → StepK κ code base m l m' l
  | sys {m l len r11 zf sf cf of} : SysAt code base m len → m.kcall.comes (κ l.length).ret = true →
      StepK κ code base m l (m.back len (κ l.length) r11 zf sf cf of) (.sys m.kcall m.mem :: l)
  | cpu {m l q aux} : CpuAt code base m q → StepK κ code base m l (m.told (κ l.length) aux q) (.cpu q :: l)
  | sse {m l i len} : SseAt code base m i len → StepK κ code base m l (i.exec (m.rip + len) m) l

/-- Every run from `m`, the calls of `l` made, reaches `P`; at a `jmp rax` it may go on from where the
outside comes back, and at a `call` from after a collection. -/
inductive ReachesK (κ : Nat → Ans) (code : List UInt8) (base : Nat) (P : X → List KEv → Prop) : X → List KEv → Prop where
  | done {m l} : P m l → ReachesK κ code base P m l
  | step {m l} : (∃ m' l', StepK κ code base m l m' l') →
      (∀ m' l', StepK κ code base m l m' l' → ReachesK κ code base P m' l') → ReachesK κ code base P m l
  | away {m l} : JmpAt code base m →
      (∀ j, ReachesK κ code base P (m.landed (κ l.length) j) (.away m :: l)) → ReachesK κ code base P m l
  | gc {m l} : CallAt code base m →
      (∀ j, ReachesK κ code base P (m.swept (κ l.length) j) (.gc m :: l)) → ReachesK κ code base P m l

variable {κ : Nat → Ans} {code : List UInt8} {base : Nat}

theorem ReachesK.trans {P Q : X → List KEv → Prop} {m : X} {l : List KEv} (h : ReachesK κ code base P m l)
    (hq : ∀ m' l', P m' l' → ReachesK κ code base Q m' l') : ReachesK κ code base Q m l := by
  induction h with
  | done hp => exact hq _ _ hp
  | step he _ ih => exact .step he ih
  | away hj _ ih => exact .away hj ih
  | gc hj _ ih => exact .gc hj ih

theorem ReachesK.mono {P Q : X → List KEv → Prop} {m : X} {l : List KEv} (h : ReachesK κ code base P m l)
    (hpq : ∀ m' l', P m' l' → Q m' l') : ReachesK κ code base Q m l := h.trans fun m' l' hp => .done (hpq m' l' hp)

theorem Same.sb {m m' : X} (h : Same m m') : m'.sb = m.sb := by unfold X.sb; rw [h.1, h.2.2]

/-- An instruction that `Exec` knows is not a call. -/
theorem Step.stepK {m m' m'' : X} {l l' : List KEv} (h : Step code base m m') (h' : StepK κ code base m l m'' l') :
    Step code base m m'' ∧ l' = l := by
  cases h' with
  | step h => exact ⟨h, rfl⟩
  | sys hs _ | sse hs =>
    obtain ⟨i, len, _, hf, hx⟩ := h
    rw [hs.2] at hf; cases hf; cases hx
  | @cpu _ q _ hs =>
    obtain ⟨i, len, _, hf, hx⟩ := h
    rw [hs.2.1] at hf; cases q <;> (cases hf; cases hx)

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
    (hn : m.kcall.comes (κ l.length).ret = true)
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
  | sse hs' => have := hs.2.symm.trans hs'.2; cases this
  | @cpu _ q _ hs' => have := hs.2.symm.trans hs'.2.1; cases q <;> cases this

/-- One float instruction. -/
theorem ReachesK.sse {P : X → List KEv → Prop} {m : X} {l : List KEv} {i : FI} {len : Nat} (hs : SseAt code base m i len)
    (h : ReachesK κ code base P (i.exec (m.rip + len) m) l) : ReachesK κ code base P m l := by
  refine .step ⟨_, _, .sse hs⟩ fun m' l' h' => ?_
  cases h' with
  | step h' =>
    obtain ⟨i, len', _, hf, hx⟩ := h'
    rw [hs.2] at hf; cases hf; cases hx
  | sys hs' _ => have := hs.2.symm.trans hs'.2; cases this
  | @cpu _ q _ hs' => have := hs.2.symm.trans hs'.2.1; cases q <;> cases this
  | sse hs' => have := hs.2.symm.trans hs'.2; cases this; exact h

/-- One question to the CPU. -/
theorem ReachesK.cpu {P : X → List KEv → Prop} {m : X} {l : List KEv} {q : CpuQ} (hs : CpuAt code base m q)
    (h : ∀ aux, ReachesK κ code base P (m.told (κ l.length) aux q) (.cpu q :: l)) : ReachesK κ code base P m l := by
  refine .step ⟨_, _, .cpu (aux := 0) hs⟩ fun m' l' h' => ?_
  cases h' with
  | step h' =>
    obtain ⟨i, len', _, hf, hx⟩ := h'
    rw [hs.2.1] at hf; cases q <;> (cases hf; cases hx)
  | sys hs' _ | sse hs' => have := hs.2.1.symm.trans hs'.2; cases q <;> cases this
  | cpu hs' => cases hs.uniq hs'; exact h _

/-- An instruction the CPU refuses: the machine has no step. -/
theorem StepK.refused {m m' : X} {l l' : List KEv} {i : Instr} {len : Nat} (hf : fetch m.rip (code.drop (m.rip - base)) = some (i, len))
    (hi : i = .hlt ∨ i = .cli ∨ i = .sti ∨ ∃ n, i = .int n) : ¬ StepK κ code base m l m' l' := fun h => by
  cases h with
  | step h => obtain ⟨i', len', _, hf', hx⟩ := h; rw [hf] at hf'; cases hf'; rcases hi with rfl | rfl | rfl | ⟨n, rfl⟩ <;> cases hx
  | sys hs _ | sse hs => have := hf.symm.trans hs.2; rcases hi with rfl | rfl | rfl | ⟨n, rfl⟩ <;> cases this
  | @cpu _ q _ hs => have := hf.symm.trans hs.2.1; rcases hi with rfl | rfl | rfl | ⟨n, rfl⟩ <;> cases q <;> cases this

end Mvmproof
