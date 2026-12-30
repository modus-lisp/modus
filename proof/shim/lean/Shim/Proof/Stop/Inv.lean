import Shim.Proof.Stop.Sem
import Shim.Proof.Stop.DecodedTail
import Shim.Proof.Decoded

/-!
# STOP's invariant: what holds at each of its instructions

`Good H s0 s`: `Base` (`Armed`, the requests and stores since the event `s0` was delivered in), and the CPU at one of STOP's
instructions (or a stub's) with what `At` says there: the stack of return addresses, and what STOP has zeroed so far.
-/

namespace Shim.Stop
open Snpfw Snpfw.Fwl Stage0

set_option autoImplicit false

/-! ## What is zero -/

def XZ (x : Nat → Keyproof.V) : Prop := ∀ i < 16, x i = 0
def XZn (x : Nat → Keyproof.V) (n : Nat) : Prop := ∀ i < n, x i = 0
def KZ (m : UInt64 → UInt8) : Prop := ∀ i < 128, m (.ofNat (0x1C020 + i)) = 0
/-- `[a, a + n)` zero. -/
def PZ (m : UInt64 → UInt8) (a n : Nat) : Prop := ∀ i < n, m (.ofNat (a + i)) = 0
def RZ (g : Nat → UInt64) (rs : List Nat) : Prop := ∀ r ∈ rs, g r = 0

/-- The keys and the XMM registers. -/
def EK (m : UInt64 → UInt8) (x : Nat → Keyproof.V) : Prop := KZ m ∧ XZ x
/-- At TERMINATE: those, or STOP has begun more than eight times. -/
def EK' (m : UInt64 → UInt8) (x : Nat → Keyproof.V) : Prop := 8 < word m stoppingAt ∨ EK m x

def regsA : List Nat := [2, 6, 8, 9, 10, 11]
def sayRegs : List Nat := [0, 1, 2, 3, 5, 6, 8, 9, 10, 11]

/-- What `Erased.atSay` asks, in components. -/
def SayZ (m : UInt64 → UInt8) (x : Nat → Keyproof.V) (g : Nat → UInt64) : Prop :=
  PZ m 0x1C000 0x1000 ∧ PZ m 0x22000 0x1000 ∧ PZ m 0x811000 0x1000 ∧
  (∀ y, kernelAt ≤ y → y < word m wipeEndAt → m (.ofNat y) = 0) ∧ XZ x ∧ RZ g sayRegs

/-- RAM from 1 MB: what the wipe stores. -/
def wipeN : Nat := (ramEnd - kernelAt) / 8

/-! ## The stack -/

def putsRets : List Nat := [0x197D4, 0x197E8, 0x1980E, 0x19822, 0x1983A]
def hexRets : List Nat := [0x197DC, 0x197F0, 0x19802, 0x19816, 0x1982E]
/-- Where PUTC (and IO-INFO, which it jumps to) can return. -/
def PutcStk (l : List Nat) : Prop := l = [0x197FA] ∨ (∃ r ∈ putsRets, l = [0x199CC, r]) ∨ (∃ r ∈ hexRets, l = [0x19A05, r])

/-- STOP's strings, from the first's first byte to the last's terminator. -/
def InStr (x : UInt64) : Prop := 0x19A30 ≤ x.toNat ∧ x.toNat < 0x19A85

/-- When PUTC returns into PUTS: RSI at a byte of a string, not its terminator. -/
def PutsOn (l : List Nat) (g : Nat → UInt64) : Prop := l.head? = some 0x199CC → InStr (g 6) ∧ codeAt (g 6).toNat ≠ 0

/-! ## At each instruction -/

/-- `AtM`, part 1. -/
def AtM1 (pc : Nat) (l : List Nat) (s : S) : Prop :=
  let m := s.st.mem; let x := s.xmm; let g := s.reg; let D := s.df = false
  match pc with
  -- STOP's beginning
  | 0x19700 | 0x19701 => l = []
  | 0x19702 | 0x19706 | 0x1970A | 0x1970F | 0x19713 | 0x1971A | 0x1972B => l = [] ∧ D
  | 0x19721 => l = [] ∧ D ∧ g 1 = .ofNat (word m stoppingAt)
  | 0x19725 => l = [] ∧ D ∧ (Keyproof.cond s.fl 7 = true → 8 < word m stoppingAt)
  -- ZERO-REGS
  | _ => False

/-- `AtM`, part 2. -/
def AtM2 (pc : Nat) (l : List Nat) (s : S) : Prop :=
  let m := s.st.mem; let x := s.xmm; let g := s.reg; let D := s.df = false
  match pc with
  | 0x19730 => l = [] ∧ D ∧ XZ x ∧ RZ g regsA ∧ PZ m 0x1C020 0
  | 0x19739 => l = [] ∧ D ∧ XZ x ∧ RZ g regsA ∧ PZ m 0x1C020 16
  | 0x19742 => l = [] ∧ D ∧ XZ x ∧ RZ g regsA ∧ PZ m 0x1C020 32
  | 0x1974B => l = [] ∧ D ∧ XZ x ∧ RZ g regsA ∧ PZ m 0x1C020 48
  | 0x19754 => l = [] ∧ D ∧ XZ x ∧ RZ g regsA ∧ PZ m 0x1C020 64
  | 0x1975D => l = [] ∧ D ∧ XZ x ∧ RZ g regsA ∧ PZ m 0x1C020 80
  | 0x19766 => l = [] ∧ D ∧ XZ x ∧ RZ g regsA ∧ PZ m 0x1C020 96
  | 0x1976F => l = [] ∧ D ∧ XZ x ∧ RZ g regsA ∧ PZ m 0x1C020 112
  | 0x19778 | 0x1977F | 0x19783 | 0x19789 => l = [] ∧ D ∧ XZ x ∧ RZ g regsA ∧ KZ m
  -- the copy and the message page
  | _ => False

/-- `AtM`, part 3. -/
def AtM3 (pc : Nat) (l : List Nat) (s : S) : Prop :=
  let m := s.st.mem; let x := s.xmm; let g := s.reg; let D := s.df = false
  match pc with
  | 0x1978B => l = [] ∧ D ∧ XZ x ∧ RZ g (0 :: regsA) ∧ KZ m
  | 0x19790 => l = [] ∧ D ∧ XZ x ∧ RZ g (0 :: regsA) ∧ KZ m ∧ g 7 = 0x1C000
  | 0x19795 => l = [] ∧ D ∧ XZ x ∧ RZ g (0 :: regsA) ∧ KZ m ∧
      ∃ k ≤ 0x200, g 1 = .ofNat (0x200 - k) ∧ g 7 = .ofNat (0x1C000 + 8 * k) ∧ PZ m 0x1C000 (8 * k)
  | 0x19798 => l = [] ∧ D ∧ XZ x ∧ RZ g (0 :: regsA) ∧ KZ m ∧ PZ m 0x1C000 0x1000
  | 0x1979D => l = [] ∧ D ∧ XZ x ∧ RZ g (0 :: regsA) ∧ KZ m ∧ PZ m 0x1C000 0x1000 ∧ g 7 = 0x22000
  | 0x197A2 => l = [] ∧ D ∧ XZ x ∧ RZ g (0 :: regsA) ∧ KZ m ∧ PZ m 0x1C000 0x1000 ∧
      ∃ k ≤ 0x200, g 1 = .ofNat (0x200 - k) ∧ g 7 = .ofNat (0x22000 + 8 * k) ∧ PZ m 0x22000 (8 * k)
  | 0x197A5 => l = [] ∧ D ∧ XZ x ∧ RZ g (0 :: regsA) ∧ KZ m ∧ PZ m 0x1C000 0x1000 ∧ PZ m 0x22000 0x1000
  | 0x197A7 => l = [] ∧ D ∧ XZ x ∧ RZ g (0 :: 3 :: regsA) ∧ KZ m ∧ PZ m 0x1C000 0x1000 ∧ PZ m 0x22000 0x1000
  -- the wipe
  | 0x197A9 => l = [] ∧ D ∧ XZ x ∧ RZ g (0 :: 3 :: 5 :: regsA) ∧ KZ m ∧ PZ m 0x1C000 0x1000 ∧ PZ m 0x22000 0x1000
  | 0x197B0 => l = [] ∧ D ∧ XZ x ∧ RZ g (0 :: 3 :: 5 :: regsA) ∧ KZ m ∧ PZ m 0x1C000 0x1000 ∧ PZ m 0x22000 0x1000 ∧
      g 1 = .ofNat (word m wipeEndAt)
  | 0x197B3 => l = [] ∧ D ∧ XZ x ∧ RZ g (0 :: 3 :: 5 :: regsA) ∧ KZ m ∧ PZ m 0x1C000 0x1000 ∧ PZ m 0x22000 0x1000 ∧
      g 1 = .ofNat (word m wipeEndAt) ∧ s.fl.zf = decide (word m wipeEndAt = 0)
  | 0x197B9 => l = [] ∧ D ∧ XZ x ∧ RZ g (0 :: 3 :: 5 :: regsA) ∧ KZ m ∧ PZ m 0x1C000 0x1000 ∧ PZ m 0x22000 0x1000 ∧
      word m wipeEndAt = ramEnd ∧ g 1 = .ofNat ramEnd
  | 0x197BE => l = [] ∧ D ∧ XZ x ∧ RZ g (0 :: 3 :: 5 :: regsA) ∧ KZ m ∧ PZ m 0x1C000 0x1000 ∧ PZ m 0x22000 0x1000 ∧
      word m wipeEndAt = ramEnd ∧ g 1 = .ofNat ramEnd ∧ g 7 = .ofNat kernelAt
  | 0x197C1 => l = [] ∧ D ∧ XZ x ∧ RZ g (0 :: 3 :: 5 :: regsA) ∧ KZ m ∧ PZ m 0x1C000 0x1000 ∧ PZ m 0x22000 0x1000 ∧
      word m wipeEndAt = ramEnd ∧ g 1 = .ofNat (ramEnd - kernelAt) ∧ g 7 = .ofNat kernelAt
  | 0x197C5 => l = [] ∧ D ∧ XZ x ∧ RZ g (0 :: 3 :: 5 :: regsA) ∧ KZ m ∧ PZ m 0x1C000 0x1000 ∧ PZ m 0x22000 0x1000 ∧
      word m wipeEndAt = ramEnd ∧
      ∃ k ≤ wipeN, g 1 = .ofNat (wipeN - k) ∧ g 7 = .ofNat (kernelAt + 8 * k) ∧ PZ m kernelAt (8 * k)
  -- STOP-SAY: all of it zero; then the message
  | _ => False

/-- `AtM`, part 4. -/
def AtM4 (pc : Nat) (l : List Nat) (s : S) : Prop :=
  let m := s.st.mem; let x := s.xmm; let g := s.reg; let D := s.df = false
  match pc with
  | 0x197C8 => l = [] ∧ SayZ m x g ∧ EK m x
  | 0x197CF => l = [] ∧ EK m x ∧ g 6 = 0x19A30
  | 0x197E3 => l = [] ∧ EK m x ∧ g 6 = 0x19A4C
  | 0x19809 => l = [] ∧ EK m x ∧ g 6 = 0x19A54
  | 0x1981D => l = [] ∧ EK m x ∧ g 6 = 0x19A5A
  | 0x19835 => l = [] ∧ EK m x ∧ g 6 = 0x19A7B
  | 0x197D4 | 0x197D7 | 0x197DC | 0x197E8 | 0x197EB | 0x197F0 | 0x197F5 | 0x197FA | 0x197FD | 0x19802 | 0x1980E | 0x19811
  | 0x19816 | 0x19822 | 0x19829 | 0x1982E => l = [] ∧ EK m x
  -- TERMINATE
  | _ => False

/-- `AtM`, part 5. -/
def AtM5 (pc : Nat) (l : List Nat) (s : S) : Prop :=
  let m := s.st.mem; let x := s.xmm; let g := s.reg; let D := s.df = false
  match pc with
  | 0x1983A | 0x1983C => l.length ≤ 3 ∧ EK' m x
  | 0x1983F => l.length ≤ 3 ∧ EK' m x ∧ (g 0).toNat < 256
  | 0x19842 => l.length ≤ 3 ∧ EK' m x ∧ ∃ c < 256, g 0 = .ofNat (c * 65536)
  | 0x19847 => l.length ≤ 3 ∧ EK' m x ∧ ∃ c < 256, g 0 = .ofNat (0xB100 + c * 65536)
  | 0x19849 => l.length ≤ 3 ∧ EK' m x ∧ (∃ c < 256, g 0 = .ofNat (0xB100 + c * 65536)) ∧ g 2 = 0
  | 0x1984E => l.length ≤ 3 ∧ EK' m x ∧ (∃ c < 256, g 0 = .ofNat (0xB100 + c * 65536)) ∧ g 2 = 0 ∧ g 1 = 0xC0010130
  | 0x19850 => l.length ≤ 3 ∧ EK' m x ∧ ∃ c < 256, s.msr = .ofNat (0xB100 + c * 65536)
  | 0x19854 | 0x19855 | 0x19856 => l.length ≤ 3
  -- PUTS
  | _ => False

/-- `AtM`, part 6. -/
def AtM6 (pc : Nat) (l : List Nat) (s : S) : Prop :=
  let m := s.st.mem; let x := s.xmm; let g := s.reg; let D := s.df = false
  match pc with
  | 0x1985B | 0x19867 | 0x19873 | 0x1987B | 0x19887 | 0x1988F | 0x1989B | 0x198A3 | 0x198AB
  | 0x198B5 | 0x198C0 | 0x198C5 | 0x198CD | 0x198CF | 0x198D1 | 0x198D7 | 0x198DF => PutcStk l ∧ EK m x ∧ PutsOn l g
  -- the GHCB exit
  | 0x198E0 | 0x198F2 => (∃ l', l = 0x198C5 :: l' ∧ PutcStk l' ∧ PutsOn l' g) ∧ EK m x
  | 0x198E5 => (∃ l', l = 0x198C5 :: l' ∧ PutcStk l' ∧ PutsOn l' g) ∧ EK m x ∧ g 0 = 0xC1FF000
  | 0x198E7 => (∃ l', l = 0x198C5 :: l' ∧ PutcStk l' ∧ PutsOn l' g) ∧ EK m x ∧ g 0 = 0xC1FF000 ∧ g 2 = 0
  | 0x198EC => (∃ l', l = 0x198C5 :: l' ∧ PutcStk l' ∧ PutsOn l' g) ∧ EK m x ∧ g 0 = 0xC1FF000 ∧ g 2 = 0 ∧ g 1 = 0xC0010130
  | 0x198EE => (∃ l', l = 0x198C5 :: l' ∧ PutcStk l' ∧ PutsOn l' g) ∧ EK m x ∧ s.msr = 0xC1FF000
  -- HEX
  | _ => False

/-- `AtM`, part 7. -/
def AtM7 (pc : Nat) (l : List Nat) (s : S) : Prop :=
  let m := s.st.mem; let x := s.xmm; let g := s.reg; let D := s.df = false
  match pc with
  | 0x19950 => l = [0x19730] ∧ D ∧ XZn x 0
  | 0x19954 => l = [0x19730] ∧ D ∧ XZn x 1
  | 0x19958 => l = [0x19730] ∧ D ∧ XZn x 2
  | 0x1995C => l = [0x19730] ∧ D ∧ XZn x 3
  | 0x19960 => l = [0x19730] ∧ D ∧ XZn x 4
  | 0x19964 => l = [0x19730] ∧ D ∧ XZn x 5
  | 0x19968 => l = [0x19730] ∧ D ∧ XZn x 6
  | 0x1996C => l = [0x19730] ∧ D ∧ XZn x 7
  | 0x19970 => l = [0x19730] ∧ D ∧ XZn x 8
  | 0x19975 => l = [0x19730] ∧ D ∧ XZn x 9
  | 0x1997A => l = [0x19730] ∧ D ∧ XZn x 10
  | 0x1997F => l = [0x19730] ∧ D ∧ XZn x 11
  | 0x19984 => l = [0x19730] ∧ D ∧ XZn x 12
  | 0x19989 => l = [0x19730] ∧ D ∧ XZn x 13
  | 0x1998E => l = [0x19730] ∧ D ∧ XZn x 14
  | 0x19993 => l = [0x19730] ∧ D ∧ XZn x 15
  | 0x19998 => l = [0x19730] ∧ D ∧ XZ x
  | 0x1999A => l = [0x19730] ∧ D ∧ XZ x ∧ RZ g []
  | 0x1999C => l = [0x19730] ∧ D ∧ XZ x ∧ RZ g [1]
  | 0x1999E => l = [0x19730] ∧ D ∧ XZ x ∧ RZ g [1, 2]
  | 0x199A0 => l = [0x19730] ∧ D ∧ XZ x ∧ RZ g [1, 2, 6]
  | 0x199A2 => l = [0x19730] ∧ D ∧ XZ x ∧ RZ g [1, 2, 6]
  | 0x199A5 => l = [0x19730] ∧ D ∧ XZ x ∧ RZ g [1, 2, 6, 8]
  | 0x199A8 => l = [0x19730] ∧ D ∧ XZ x ∧ RZ g [1, 2, 6, 8, 9]
  | 0x199AB => l = [0x19730] ∧ D ∧ XZ x ∧ RZ g [1, 2, 6, 8, 9, 10]
  | 0x199AE => l = [0x19730] ∧ D ∧ XZ x ∧ RZ g regsA
  -- the keys
  | _ => False

/-- `AtM`, part 8. -/
def AtM8 (pc : Nat) (l : List Nat) (s : S) : Prop :=
  let m := s.st.mem; let x := s.xmm; let g := s.reg; let D := s.df = false
  match pc with
  | 0x199BC | 0x199CF => (∃ r ∈ putsRets, l = [r]) ∧ EK m x ∧ InStr (g 6)
  | 0x199BF => (∃ r ∈ putsRets, l = [r]) ∧ EK m x ∧ InStr (g 6) ∧ g 0 = .ofNat (codeAt (g 6).toNat).toNat
  | 0x199C1 => (∃ r ∈ putsRets, l = [r]) ∧ EK m x ∧ InStr (g 6) ∧ s.fl.zf = decide (codeAt (g 6).toNat = 0)
  | 0x199C7 | 0x199CC => (∃ r ∈ putsRets, l = [r]) ∧ EK m x ∧ InStr (g 6) ∧ codeAt (g 6).toNat ≠ 0
  | 0x199D4 => (∃ r ∈ putsRets, l = [r]) ∧ EK m x
  -- PUTC, IO-INFO
  | 0x199AF | 0x199B2 | 0x199B7 => PutcStk l ∧ EK m x ∧ PutsOn l g
  | 0x199D5 | 0x199D9 | 0x199DE => l = [0x197DC] ∧ EK m x
  | 0x199E3 | 0x199E8 | 0x199EB | 0x199EF | 0x199F2 | 0x19A00 | 0x19A05 | 0x19A07 | 0x19A0D =>
      (∃ r ∈ hexRets, l = [r]) ∧ EK m x
  | 0x199F5 => (∃ r ∈ hexRets, l = [r]) ∧ EK m x ∧ (g 0).toNat < 16
  | 0x199FC => (∃ r ∈ hexRets, l = [r]) ∧ EK m x ∧ (g 0).toNat < 16 ∧ g 2 = 0x19A20
  | _ => False

/-- What holds at STOP's instruction `pc`, with `l` the return addresses on its stack (in eight parts, so that each match is
short for the kernel). -/
def AtM (pc : Nat) (l : List Nat) (s : S) : Prop :=
  if pc < 0x19730 then AtM1 pc l s else if pc < 0x1978B then AtM2 pc l s else if pc < 0x197C8 then AtM3 pc l s else if pc < 0x1983A then AtM4 pc l s else if pc < 0x1985B then AtM5 pc l s else if pc < 0x19950 then AtM6 pc l s else if pc < 0x199AF then AtM7 pc l s else AtM8 pc l s

/-- A stub: `MOV AL, v` at 0x19000 + 7v, `JMP STOP` two bytes on. -/
def StubAt (pc : Nat) : Prop := ∃ v < 256, pc = 0x19000 + 7 * v ∨ pc = 0x19002 + 7 * v

def At (pc : Nat) (l : List Nat) (s : S) : Prop := if pc < 0x19700 then StubAt pc ∧ l = [] else AtM pc l s

/-- **STOP's invariant.** -/
def Good (H : Hw) (s0 s : S) : Prop := Base H s0 s ∧ ∃ l, Stk s l ∧ l.length ≤ 3 ∧ At s.rip.toNat l s

end Shim.Stop
