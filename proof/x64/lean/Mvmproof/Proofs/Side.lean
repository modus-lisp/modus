import Mvmproof.Proofs.Entry
import Mvmproof.Proofs.Safe
import Mvmproof.Proofs.Wait
import Mvmproof.Proofs.Release
import Mvmproof.Proofs.XvBytes

/-!
# The threads side by side: whose word is whose

`Sf`, `En`, `Tk`, `Wt` and `Rl` have for each place of the handshake's model the words that a thread writes there (`may`) and those that others must leave alone (`own`).  Here are all threads' words at once (`Lc`), each once (`Wl.Ok`):

* `Sf.kd`, `En.kd`, `Tk.kd`, `Wt.kd`, `Rl.kd`: which of them a word of a thread's piece is.
* `Lc.wr s i a`: thread `i`, where it is in `s`, may write `a`; `Lc.ow s i a`: it needs there that others leave `a` alone.
* `clash`: **no two threads get in each other's way.**  Region 0's frontier, its limit and its count, and the flag, are written by one thread and needed by another at other times; that the times do not meet is the handshake's own invariant (`Stw.Inv`).
-/
namespace Mvmproof.Thr
open Mvmproof

/-- A word, or a stack.  `fix`: no one writes it (where the thread table is, are there regions, are there threads, how many records); `fi`: the same, of thread `i` (its CPU's number, its region).
`sh`: for all (the flag; does the collector sleep; how many wait; four counts of sleeps).  `r0`: region 0's count and its limit.  `fr`: the frontier in the block of thread `i`'s region.
`st`, `mi`: thread `i`'s state; the count it has noted, the SP it has published.  `sk`: its stack. -/
inductive Lc
  | fix (k : Nat) | fi (i k : Nat) | sh (k : Nat) | r0 (k : Nat) | fr (i : Nat) | st (i : Nat) | mi (i k : Nat) | sk (i : Nat)
  deriving DecidableEq, Repr
def Lc.ok (n : Nat) : Lc → Prop
  | .fix k => k < 4 | .fi i k => i < n ∧ k < 2 | .sh k => k < 7 | .r0 k => k < 2 | .fr i | .st i | .sk i => i < n | .mi i k => i < n ∧ k < 2

/-- Where things are: the code, and the collector's entry; how many threads; the thread table's page; of each thread FS, GS, its region's block, and from where to where its stack is. -/
structure Wl where
  code : List UInt8
  base : Nat
  A : Nat
  n : Nat
  da : UInt64
  fs : Nat → UInt64
  gs : Nat → UInt64
  rb : Nat → UInt64
  lo : Nat → Nat
  hi : Nat → Nat

/-- A thread's number for the CPU is twice its own. -/
def cpuN (i : Nat) : UInt64 := UInt64.ofNat (2 * i)
namespace Wl
def ad (L : Wl) : Lc → UInt64
  | .fix 0 => 0x10000DA8 | .fix 1 => 0x10000FF8 | .fix 2 => L.da + 0x13050 | .fix _ => L.da + 0x130F8
  | .fi i 0 => L.gs i + 16 | .fi i _ => (cpuN i <<< 2) + 0x10000F08
  | .sh 0 => 0x10000FC8 | .sh 1 => L.da + 0x130C0 | .sh 2 => L.da + 0x130C8 | .sh 3 => L.da + 0x130D0 | .sh 4 => L.da + 0x130D8 | .sh 5 => L.da + 0x130E0 | .sh _ => L.da + 0x130E8
  | .r0 0 => 0x10000060 | .r0 _ => 0x10000078
  | .fr i => L.rb i + 0x30
  | .st i => (cpuN i <<< 6) + L.da + 0x13168
  | .mi i 0 => L.fs i + 0x10005010 | .mi i _ => (cpuN i <<< 6) + L.da + 0x13170
  | .sk _ => 0
/-- Byte `y` is one of its. -/
def has (L : Wl) : Lc → Nat → Prop
  | .sk i, y => L.lo i ≤ y ∧ y < L.hi i
  | a, y => Bw (L.ad a) y
/-- No byte is in two of them; region 0 is the first thread's. -/
structure Ok (L : Wl) : Prop where
  sep : ∀ a b, a.ok L.n → b.ok L.n → ∀ y, L.has a y → L.has b y → a = b
  ln : ∀ a, a.ok L.n → (L.ad a).toNat + 8 ≤ 2 ^ 64
  rb : ∀ i, i < L.n → (L.rb i = 0x10000040 ↔ i = 0)
end Wl

/-! ## Which word a word of a piece is -/

/-- The same without the thread's number.  `stj`: some thread's state, which the collector waits for. -/
inductive Kd
  | fix (k : Nat) | fi (k : Nat) | sh (k : Nat) | r0 (k : Nat) | fr | st | stj | mi (k : Nat) | sk
  deriving DecidableEq, Repr
/-- Thread `i`'s. -/
def Kd.at (i : Nat) : Kd → Lc
  | .fix k => .fix k | .fi k => .fi i k | .sh k => .sh k | .r0 k => .r0 k | .fr => .fr i | .st | .stj => .st i | .mi k => .mi i k | .sk => .sk i
def Kd.okB : Kd → Bool | .fix k => decide (k < 4) | .fi k | .r0 k | .mi k => decide (k < 2) | .sh k => decide (k < 7) | _ => true
theorem Kd.ok {n i : Nat} (hi : i < n) : ∀ {k : Kd}, k.okB = true → (k.at i).ok n
  | .fix k, h => (of_decide_eq_true h : k < 4) | .sh k, h => (of_decide_eq_true h : k < 7) | .r0 k, h => (of_decide_eq_true h : k < 2)
  | .fi k, h | .mi k, h => ⟨hi, (of_decide_eq_true h : k < 2)⟩
  | .fr, _ | .st, _ | .stj, _ | .sk, _ => hi

/-- The piece is thread `i`'s.  In a trap the frame is above RSP. -/
structure Sf.Of (L : Wl) (i : Nat) (C : Sf) : Prop where
  code : C.code = L.code
  base : C.base = L.base
  da : C.da = L.da
  cpu : C.cpu = cpuN i
  fs : C.fs = L.fs i
  gs : C.gs = L.gs i
  rb : C.rb = L.rb i
  lo : L.lo i + 96 ≤ (C.R0 4).toNat
  bp : (C.R0 4).toNat + 8 ≤ (C.R0 5).toNat
  hi : (C.R0 5).toNat ≤ L.hi i
structure En.Of (L : Wl) (i : Nat) (C : En) : Prop where
  code : C.code = L.code
  base : C.base = L.base
  A : C.A = L.A
  da : C.da = L.da
  cpu : C.cpu = cpuN i
  fs : C.fs = L.fs i
  gs : C.gs = L.gs i
  rb : C.rb = L.rb i
  lo : L.lo i + 152 ≤ (C.R0 4).toNat
  hi : (C.R0 4).toNat ≤ L.hi i
/-- The other pieces are the first thread's, whose region is region 0. -/
structure Tk.Of (L : Wl) (C : Tk) : Prop where
  code : C.code = L.code
  base : C.base = L.base
  A : C.A = L.A
  da : C.da = L.da
  cpu : C.cpu = cpuN 0
  fs : C.fs = L.fs 0
  gs : C.gs = L.gs 0
  lo : L.lo 0 + 120 ≤ (C.R0 5).toNat
  hi : (C.R0 5).toNat ≤ L.hi 0
structure Wt.Of (L : Wl) (C : Wt) : Prop where
  code : C.code = L.code
  base : C.base = L.base
  A : C.A = L.A
  da : C.da = L.da
  i : C.i = 0
  n : C.n = L.n
  fs : C.fs = L.fs 0
  gs : C.gs = L.gs 0
  lo : L.lo 0 + 120 ≤ (C.R0 5).toNat
  hi : (C.R0 5).toNat ≤ L.hi 0
structure Rl.Of (L : Wl) (C : Rl) : Prop where
  code : C.code = L.code
  base : C.base = L.base
  da : C.da = L.da
  fs : C.fs = L.fs 0

def Sf.kd : Nat → Kd
  | 2 => .st | 3 => .mi 1 | 4 => .fix 0 | 15 => .fix 1 | 16 => .fi 0 | 17 => .fi 1 | 18 => .fix 2 | 19 => .mi 0 | 20 => .r0 0 | 21 => .sh 0 | 22 => .sh 1 | 23 => .sh 2 | 24 => .sh 5 | 25 => .sh 6 | 26 => .fr | 27 => .r0 1 | _ => .sk
def En.kd : Nat → Kd
  | 19 => .st | 20 => .mi 1 | 21 => .fix 0 | 22 => .fix 1 | 23 => .fi 0 | 24 => .fi 1 | 25 => .fix 2 | 26 => .mi 0 | 27 => .r0 0 | 28 => .sh 0 | 29 => .sh 1 | 30 => .sh 2 | 31 => .sh 5 | 32 => .sh 6 | 33 => .fr | 34 => .r0 1 | _ => .sk
def Tk.kd : Nat → Kd
  | 4 => .st | 5 => .mi 1 | 6 => .fix 0 | 14 => .fix 1 | 15 => .fi 0 | 16 => .fi 1 | 17 => .sh 0 | 18 => .sh 1 | 19 => .sh 2 | 20 => .sh 5 | 21 => .sh 6 | _ => .sk
def Wt.kd : Nat → Kd
  | 7 => .fix 3 | 8 => .stj | 9 => .sh 0 | 10 => .sh 1 | 11 => .sh 3 | 12 => .sh 4 | _ => .sk
def Rl.kd : Nat → Kd
  | 0 => .fr | 1 => .r0 1 | 2 => .r0 0 | 3 => .mi 0 | 4 => .sh 0 | 5 => .fix 0 | _ => .sh 2

theorem dn {a : UInt64} {k : Nat} (h : k ≤ a.toNat) : (a + (0 - UInt64.ofNat k)).toNat = a.toNat - k := by
  have := a.toNat_lt
  have e : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.zero_sub, ← UInt64.sub_eq_add_neg, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; exact h), e]
/-- A word below a place in a stack. -/
theorem below {a : UInt64} {lo hi d y : Nat} (h1 : lo + d ≤ a.toNat) (h2 : a.toNat ≤ hi) (h8 : 8 ≤ d) (h : Bw (a + (0 - UInt64.ofNat d)) y) : lo ≤ y ∧ y < hi := by
  unfold Bw at h; rw [dn (by omega)] at h; omega

section
variable [Gca] {L : Wl} {i j : Nat} {s s' : Stw.S} {a : Lc}

theorem Sf.Of.has {C : Sf} (h : C.Of L i) {k y : Nat} (hk : k < C.n) (hy : Bw (C.w k) y) : L.has ((Sf.kd k).at i) y := by
  have k28 : k < 28 := Nat.lt_of_lt_of_le hk (by show (safeW C.r0).length ≤ 28; cases C.r0 <;> decide)
  have h2 : (C.R0 4).toNat ≤ L.hi i := by have := h.bp; have := h.hi; omega
  have sk : ∀ d, 8 ≤ d → d ≤ 96 → Bw (C.R0 4 + (0 - UInt64.ofNat d)) y → L.has (.sk i) y := fun d h8 h3 q => below (by have := h.lo; omega) h2 h8 q
  by_cases c : k < 26
  · rw [wE C c] at hy
    match k, c with
    | 0, _ => exact sk 96 (by decide) (by decide) hy
    | 1, _ => exact sk 88 (by decide) (by decide) hy
    | 5, _ => exact sk 80 (by decide) (by decide) hy
    | 6, _ => exact sk 72 (by decide) (by decide) hy
    | 7, _ => exact sk 64 (by decide) (by decide) hy
    | 8, _ => exact sk 56 (by decide) (by decide) hy
    | 9, _ => exact sk 48 (by decide) (by decide) hy
    | 10, _ => exact sk 40 (by decide) (by decide) hy
    | 11, _ => exact sk 32 (by decide) (by decide) hy
    | 12, _ => exact sk 24 (by decide) (by decide) hy
    | 13, _ => exact sk 16 (by decide) (by decide) hy
    | 14, _ => exact sk 8 (by decide) (by decide) hy
    | 2, _ => show Bw ((cpuN i <<< 6) + L.da + 0x13168) y; rw [← h.da, ← h.cpu]; exact hy
    | 3, _ => show Bw ((cpuN i <<< 6) + L.da + 0x13170) y; rw [← h.da, ← h.cpu]; exact hy
    | 4, _ | 15, _ | 20, _ | 21, _ => exact hy
    | 16, _ => show Bw (L.gs i + 16) y; rw [← h.gs]; exact hy
    | 17, _ => show Bw ((cpuN i <<< 2) + 0x10000F08) y; rw [← h.cpu]; exact hy
    | 18, _ | 22, _ | 23, _ | 24, _ | 25, _ => show Bw (L.da + _) y; rw [← h.da]; exact hy
    | 19, _ => show Bw (L.fs i + 0x10005010) y; rw [← h.fs]; exact hy
    | k + 26, c => omega
  · obtain rfl | rfl : k = 26 ∨ k = 27 := by omega
    · rw [wF] at hy; show Bw (L.rb i + 0x30) y; rw [← h.rb]; exact hy
    · have e : C.r0 = true := by
        cases e : C.r0 with
        | true => rfl
        | false => exact absurd (show 27 < (safeW false).length from e ▸ hk) (by decide)
      have w : C.w 27 = 0x10000078 := by show ((safeW C.r0).getD 27 (.k 0)).w C.v = _; rw [e]; rfl
      rw [w] at hy; exact hy

theorem En.Of.has {C : En} (h : C.Of L i) {k y : Nat} (hk : k < C.n) (hy : Bw (C.w k) y) : L.has ((En.kd k).at i) y := by
  have k35 : k < 35 := Nat.lt_of_lt_of_le hk (by show (entW C.r0).length ≤ 35; cases C.r0 <;> decide)
  have sk : ∀ d, 8 ≤ d → d ≤ 152 → Bw (C.R0 4 + (0 - UInt64.ofNat d)) y → L.has (.sk i) y := fun d h8 h3 q => below (by have := h.lo; omega) h.hi h8 q
  by_cases c : k < 33
  · rw [wE C c] at hy
    match k, c with
    | 0, _ => exact sk 8 (by decide) (by decide) hy
    | 1, _ => exact sk 16 (by decide) (by decide) hy
    | 2, _ => exact sk 24 (by decide) (by decide) hy
    | 3, _ => exact sk 32 (by decide) (by decide) hy
    | 4, _ => exact sk 40 (by decide) (by decide) hy
    | 5, _ => exact sk 48 (by decide) (by decide) hy
    | 6, _ => exact sk 56 (by decide) (by decide) hy
    | 7, _ => exact sk 64 (by decide) (by decide) hy
    | 8, _ => exact sk 72 (by decide) (by decide) hy
    | 9, _ => exact sk 80 (by decide) (by decide) hy
    | 10, _ => exact sk 88 (by decide) (by decide) hy
    | 11, _ => exact sk 96 (by decide) (by decide) hy
    | 12, _ => exact sk 104 (by decide) (by decide) hy
    | 13, _ => exact sk 112 (by decide) (by decide) hy
    | 14, _ => exact sk 120 (by decide) (by decide) hy
    | 15, _ => exact sk 128 (by decide) (by decide) hy
    | 16, _ => exact sk 136 (by decide) (by decide) hy
    | 17, _ => exact sk 144 (by decide) (by decide) hy
    | 18, _ => exact sk 152 (by decide) (by decide) hy
    | 19, _ => show Bw ((cpuN i <<< 6) + L.da + 0x13168) y; rw [← h.da, ← h.cpu]; exact hy
    | 20, _ => show Bw ((cpuN i <<< 6) + L.da + 0x13170) y; rw [← h.da, ← h.cpu]; exact hy
    | 21, _ | 22, _ | 27, _ | 28, _ => exact hy
    | 23, _ => show Bw (L.gs i + 16) y; rw [← h.gs]; exact hy
    | 24, _ => show Bw ((cpuN i <<< 2) + 0x10000F08) y; rw [← h.cpu]; exact hy
    | 25, _ | 29, _ | 30, _ | 31, _ | 32, _ => show Bw (L.da + _) y; rw [← h.da]; exact hy
    | 26, _ => show Bw (L.fs i + 0x10005010) y; rw [← h.fs]; exact hy
    | k + 33, c => omega
  · obtain rfl | rfl : k = 33 ∨ k = 34 := by omega
    · rw [wF] at hy; show Bw (L.rb i + 0x30) y; rw [← h.rb]; exact hy
    · have e : C.r0 = true := by
        cases e : C.r0 with
        | true => rfl
        | false => exact absurd (show 34 < (entW false).length from e ▸ hk) (by decide)
      have w : C.w 34 = 0x10000078 := by show ((entW C.r0).getD 34 (.k 0)).w C.v = _; rw [e]; rfl
      rw [w] at hy; exact hy

theorem Tk.Of.has {C : Tk} (h : C.Of L) {k y : Nat} (hk : k < 22) (hy : Bw (C.w k) y) : L.has ((Tk.kd k).at 0) y := by
  have sk : ∀ d, 8 ≤ d → d ≤ 120 → Bw (C.R0 5 + (0 - UInt64.ofNat d)) y → L.has (.sk 0) y := fun d h8 h3 q => below (by have := h.lo; omega) h.hi h8 q
  match k, hk with
  | 0, _ => exact sk 8 (by decide) (by decide) hy
  | 1, _ => exact sk 16 (by decide) (by decide) hy
  | 2, _ => exact sk 24 (by decide) (by decide) hy
  | 3, _ => exact sk 48 (by decide) (by decide) hy
  | 7, _ => exact sk 72 (by decide) (by decide) hy
  | 8, _ => exact sk 80 (by decide) (by decide) hy
  | 9, _ => exact sk 88 (by decide) (by decide) hy
  | 10, _ => exact sk 96 (by decide) (by decide) hy
  | 11, _ => exact sk 104 (by decide) (by decide) hy
  | 12, _ => exact sk 112 (by decide) (by decide) hy
  | 13, _ => exact sk 120 (by decide) (by decide) hy
  | 4, _ => show Bw ((cpuN 0 <<< 6) + L.da + 0x13168) y; rw [← h.da, ← h.cpu]; exact hy
  | 5, _ => show Bw ((cpuN 0 <<< 6) + L.da + 0x13170) y; rw [← h.da, ← h.cpu]; exact hy
  | 6, _ | 14, _ | 17, _ => exact hy
  | 15, _ => show Bw (L.gs 0 + 16) y; rw [← h.gs]; exact hy
  | 16, _ => show Bw ((cpuN 0 <<< 2) + 0x10000F08) y; rw [← h.cpu]; exact hy
  | 18, _ | 19, _ | 20, _ | 21, _ => show Bw (L.da + _) y; rw [← h.da]; exact hy
  | k + 22, _ => omega

theorem Wt.Of.has {C : Wt} (h : C.Of L) {k y : Nat} (hk : k < 13) (h8 : k ≠ 8) (hy : Bw (C.w j k) y) : L.has ((Wt.kd k).at 0) y := by
  have sk : ∀ d, 8 ≤ d → d ≤ 120 → Bw (C.R0 5 + (0 - UInt64.ofNat d)) y → L.has (.sk 0) y := fun d h8 h3 q => below (by have := h.lo; omega) h.hi h8 q
  match k, hk with
  | 0, _ => exact sk 8 (by decide) (by decide) hy
  | 1, _ => exact sk 16 (by decide) (by decide) hy
  | 2, _ => exact sk 24 (by decide) (by decide) hy
  | 3, _ => exact sk 72 (by decide) (by decide) hy
  | 4, _ => exact sk 80 (by decide) (by decide) hy
  | 5, _ => exact sk 88 (by decide) (by decide) hy
  | 6, _ => exact sk 96 (by decide) (by decide) hy
  | 7, _ | 10, _ | 11, _ | 12, _ => show Bw (L.da + _) y; rw [← h.da]; exact hy
  | 8, _ => exact absurd rfl h8
  | 9, _ => exact hy
  | k + 13, _ => omega

theorem Rl.Of.has {C : Rl} (r0 : L.rb 0 = 0x10000040) (h : C.Of L) {k y : Nat} (hk : k < 7) (hy : Bw (C.w k) y) : L.has ((Rl.kd k).at 0) y := by
  match k, hk with
  | 0, _ => show Bw (L.rb 0 + 0x30) y; rw [r0]; exact hy
  | 1, _ | 2, _ | 4, _ | 5, _ => exact hy
  | 3, _ => show Bw (L.fs 0 + 0x10005010) y; rw [← h.fs]; exact hy
  | 6, _ => show Bw (L.da + _) y; rw [← h.da]; exact hy
  | k + 7, _ => omega

/-! ## Who writes what, and who needs what -/

/-- Its region's frontier is written there: when it is published, and when the flag is given back. -/
def fpub : Stw.Pc → Bool | .sPub | .pPub _ | .front => true | _ => false
/-- A thread at `p` may write it.  The flag, but for the thread that takes it, only where it is given back. -/
def Kd.wr (p : Stw.Pc) : Kd → Bool
  | .fix _ | .fi _ | .stj => false | .sh k => k != 0 || p == .clear | .r0 k => k != 0 && p == .front | .fr => fpub p | .st | .mi _ | .sk => true
/-- It needs there that no other writes it. -/
def Kd.ow (p : Stw.Pc) : Kd → Bool
  | .fix _ | .fi _ => true | .sh k => k == 0 && p.holds | .r0 _ | .fr => !p.quiet | .st | .mi _ | .sk => true | .stj => false

/-- Thread `i` may write it. -/
def Lc.wr (s : Stw.S) (i : Nat) : Lc → Prop
  | .fix _ | .fi _ _ => False | .sh k => k = 0 → (s.th i).pc = .clear ∨ ((s.th i).pc = .cas ∧ s.flag = none) | .r0 k => k ≠ 0 ∧ (s.th i).pc = .front
  | .fr j => j = i ∧ fpub (s.th i).pc = true | .st j | .mi j _ | .sk j => j = i
/-- Thread `i` needs that no other writes it. -/
def Lc.ow (s : Stw.S) (i : Nat) : Lc → Prop
  | .fix _ | .fi _ _ => True | .sh k => k = 0 ∧ (s.th i).pc.holds = true | .r0 _ => (s.th i).pc.quiet = false
  | .fr j => j = i ∧ (s.th i).pc.quiet = false | .st j | .mi j _ | .sk j => j = i
theorem Kd.wr_ok : ∀ {k : Kd}, k.wr (s.th i).pc = true → (k.at i).wr s i
  | .sh k, h => fun e => by subst e; exact .inl (by simpa [Kd.wr] using h)
  | .r0 k, h => by
    have h : ¬ k = 0 ∧ (s.th i).pc = .front := by simpa [Kd.wr] using h
    exact h
  | .fr, h => ⟨rfl, h⟩
  | .st, _ | .mi _, _ | .sk, _ => rfl
theorem Kd.ow_ok : ∀ {k : Kd}, k.ow (s.th i).pc = true → (k.at i).ow s i
  | .sh k, h => by
    have h : k = 0 ∧ (s.th i).pc.holds = true := by simpa [Kd.ow] using h
    exact h
  | .r0 _, h => by
    have h : (s.th i).pc.quiet = false := by simpa [Kd.ow] using h
    exact h
  | .fr, h => ⟨rfl, by simpa [Kd.ow] using h⟩
  | .fix _, _ | .fi _, _ => trivial
  | .st, _ | .mi _, _ | .sk, _ => rfl

/-- **No thread writes what another one needs.** -/
theorem clash {n : Nat} (h : Stw.Inv n s) (ij : i ≠ j) (w : a.wr s i) (o : a.ow s j) : False := by
  cases a with
  | fix k => exact w
  | fi k l => exact w
  | st k => exact ij (w.symm.trans o)
  | mi k l => exact ij (w.symm.trans o)
  | sk k => exact ij (w.symm.trans o)
  | fr k => exact ij (w.1.symm.trans o.1)
  | sh k =>
    obtain ⟨k0, o⟩ := o
    have fj := (h.hold j).1 o
    rcases w k0 with e | ⟨-, e⟩
    · rw [(h.hold i).1 (by rw [e]; rfl)] at fj; exact ij (Option.some.inj fj)
    · rw [e] at fj; cases fj
  | r0 k =>
    have fi : s.flag = some i := (h.hold i).1 (by rw [w.2]; rfl)
    have : (s.th j).pc.quiet = true := (h.own j).past (by unfold Stw.S.q Stw.S.ph; rw [fi]; simp [w.2, Stw.Pc.passed, ij])
    rw [show (s.th j).pc.quiet = false from o] at this; cases this

/-! ## What a step leaves as it was -/

/-- Of the words here, only such are other than before as thread `i` may write. -/
def Wl.Lets (L : Wl) (s : Stw.S) (i : Nat) (M M' : Nat → UInt8) : Prop := ∀ a, a.ok L.n → ¬ a.wr s i → ∀ y, L.has a y → M' y = M y
variable {M M' : Nat → UInt8} {W : Nat → UInt64} {kd : Nat → Kd} {l : List Nat}

theorem word_eq {a : UInt64} (h : a.toNat + 8 ≤ 2 ^ 64) (e : read64 M' a = read64 M a) {y : Nat} (hy : Bw a y) : M' y = M y := by
  unfold Bw at hy
  have b := read64_b M a (i := y - a.toNat) (by omega)
  have b' := read64_b M' a (i := y - a.toNat) (by omega)
  have q : (a + UInt64.ofNat (y - a.toNat)).toNat = y := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show y - a.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [e] at b'; rw [q] at b b'; exact b'.symm.trans b

/-- The words of `l` are all that a step of a piece writes, and of the flag it is known that it stays or may be written. -/
theorem lets_of (ok : L.Ok) (hi : i < L.n) (has : ∀ k ∈ l, ∀ y, Bw (W k) y → L.has ((kd k).at i) y) (hl : ∀ k ∈ l, (kd k).okB = true ∧ ((kd k).wr (s.th i).pc = true ∨ kd k = .sh 0))
    (fl : Lc.wr s i (.sh 0) ∨ read64 M' 0x10000FC8 = read64 M 0x10000FC8) (K : ∀ y, (∀ k ∈ l, ¬ Bw (W k) y) → M' y = M y) : L.Lets s i M M' := fun a ha hw y hy => by
  by_cases e : a = .sh 0
  · subst e; exact word_eq (ok.ln _ ha) (fl.resolve_left hw) hy
  · refine K y fun k hk hb => ?_
    obtain ⟨h1, h2⟩ := hl k hk
    have q := ok.sep _ _ ha (Kd.ok hi h1) y hy (has k hk y hb)
    rcases h2 with h2 | h2
    · exact hw (q ▸ Kd.wr_ok h2)
    · rw [h2] at q; exact e q

theorem Wl.Lets.rd (ok : L.Ok) (h : L.Lets s i M M') (ha : a.ok L.n) (hn : ¬ a.wr s i) (hs : ∀ k, a ≠ .sk k) : read64 M' (L.ad a) = read64 M (L.ad a) :=
  read64_agree fun k hk => h a ha hn _ (by
    have b := Bw.of (ok.ln a ha) hk
    unfold Wl.has; split
    · exact absurd rfl (hs _)
    · exact b)
/-- What another thread needs is as it was. -/
theorem Wl.Lets.need (h : L.Lets s j M M') (I : Stw.Inv L.n s) (n : j ≠ i) (hi : i < L.n) {k : Kd} (hk : k.okB = true) (o : k.ow (s.th i).pc = true) {y : Nat} (hy : L.has (k.at i) y) : M' y = M y :=
  h _ (Kd.ok hi hk) (fun w => clash I n w (Kd.ow_ok o)) y hy

/-! ## So for each piece -/

variable {C : Sf} {N : En} {T : Tk} {W' : Wt} {F : Rl} {p : Stw.Pc} {m m' : X} {l0 l1 : List KEv}

theorem Sf.may_wr (p : Stw.Pc) : ∀ k ∈ Sf.may p, k < 27 ∧ (Sf.kd k).okB = true ∧ ((Sf.kd k).wr p = true ∨ Sf.kd k = .sh 0) := by
  cases p <;> first | (intro k hk; simp [Sf.may] at hk; done) | exact (by decide) | (cases ‹Bool› <;> decide)
theorem En.may_wr : ∀ t, ∀ k ∈ entMay t, k < 34 ∧ (En.kd k).okB = true ∧ ((En.kd k).wr (En.pl t) = true ∨ En.kd k = .sh 0)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => by decide
  | _ + 11 => nofun
theorem Tk.may_wr : ∀ t, ∀ k ∈ 17 :: takeMay t, k < 22 ∧ (Tk.kd k).okB = true ∧ ((Tk.kd k).wr (Tk.pl t) = true ∨ Tk.kd k = .sh 0)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => by decide
  | 7 => by decide
  | _ + 8 => fun k hk => by cases List.mem_singleton.mp hk; exact ⟨by decide, rfl, .inr rfl⟩
theorem Wt.may_wr (j : Nat) : ∀ t, ∀ k ∈ waitMay t, k < 13 ∧ k ≠ 8 ∧ (Wt.kd k).okB = true ∧ ((Wt.kd k).wr (Wt.pl t j) = true ∨ Wt.kd k = .sh 0) := by
  have h : ∀ p t, ∀ k ∈ waitMay t, k < 13 ∧ k ≠ 8 ∧ (Wt.kd k).okB = true ∧ ((Wt.kd k).wr p = true ∨ Wt.kd k = .sh 0) := fun p t => by
    have : ∀ k ∈ [2, 3, 4, 5, 6, 10, 11, 12], k < 13 ∧ k ≠ 8 ∧ (Wt.kd k).okB = true ∧ ((Wt.kd k).wr p = true ∨ Wt.kd k = .sh 0) := by
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, .inl rfl⟩
    intro k hk
    refine this k ?_
    have : ∀ t, waitMay t ⊆ [2, 3, 4, 5, 6, 10, 11, 12] := fun t => by
      match t with
      | 0 | 1 | 2 | 3 => decide
      | _ + 4 => exact nofun
    exact this t hk
  exact fun t => h _ t
theorem Rl.may_wr : ∀ t, ∀ k ∈ relMay t, k < 7 ∧ (Rl.kd k).okB = true ∧ ((Rl.kd k).wr (Rl.pl t) = true ∨ Rl.kd k = .sh 0)
  | 0 | 1 => by decide
  | _ + 2 => nofun

theorem Sf.own_ow : ∀ t, ∀ k ∈ Sf.own (Sf.pl t), (Sf.kd k).okB = true ∧ (Sf.kd k).ow (Sf.pl t) = true
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => by decide
  | _ + 10 => by show ∀ k ∈ Sf.own .run, (Sf.kd k).okB = true ∧ (Sf.kd k).ow .run = true; decide
theorem En.own_ow : ∀ t, ∀ k ∈ entOwn t, (En.kd k).okB = true ∧ (En.kd k).ow (En.pl t) = true
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => by decide
  | _ + 11 => by show ∀ k ∈ entOwn 11, (En.kd k).okB = true ∧ (En.kd k).ow .run = true; decide
theorem Tk.own_ow : ∀ t, ∀ k ∈ takeOwn t, (Tk.kd k).okB = true ∧ (Tk.kd k).ow (Tk.pl t) = true
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => by decide
  | _ + 9 => by show ∀ k ∈ takeOwn 0, (Tk.kd k).okB = true ∧ (Tk.kd k).ow (.wait 0) = true; decide
theorem Wt.own_ow (j : Nat) : ∀ t, ∀ k ∈ waitOwn t, k ≠ 8 ∧ (Wt.kd k).okB = true ∧ (Wt.kd k).ow (Wt.pl t j) = true := fun t => by
  have h : ∀ p : Stw.Pc, p.holds = true → ∀ k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 9], k ≠ 8 ∧ (Wt.kd k).okB = true ∧ (Wt.kd k).ow p = true := by
    intro p hp k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, by decide, ?_⟩ <;> first | rfl | (show (true && p.holds) = true; rw [hp]; rfl)
  have a : (Wt.pl t j).holds = true := by unfold Wt.pl; split <;> rfl
  have b : waitOwn t ⊆ [0, 1, 2, 3, 4, 5, 6, 7, 9] := by unfold waitOwn; split <;> decide
  exact fun k hk => h _ a k (b hk)
set_option maxRecDepth 100000 in
theorem Rl.tags : (relL.all fun k => decide (k.tag ≤ 2)) = true := by decide +kernel
theorem Rl.own_ow : ∀ t, t ≤ 2 → ∀ k ∈ relOwn t, (Rl.kd k).okB = true ∧ (Rl.kd k).ow (Rl.pl t) = true
  | 0, _ | 1, _ | 2, _ => by decide
  | _ + 3, h => by omega

theorem Sf.lets (ok : L.Ok) (k : C.Ok) (o : C.Of L i) (hi : i < L.n) (hp : (s.th i).pc = p) (d : C.Did p m l0 m' l1) : L.Lets s i m.mem m'.mem :=
  lets_of ok hi (W := C.w) (kd := Sf.kd) (l := Sf.may p) (fun k hk _ hy => o.has (n27 C (may_wr p k hk).1) hy) (fun k hk => by rw [hp]; exact (may_wr p k hk).2) (.inr (word_kept k d.kept (j := 21) (by decide) (by cases p <;> simp [may]))) d.kept
theorem En.lets (ok : L.Ok) (k : N.Ok) (o : N.Of L i) (hi : i < L.n) (hp : (s.th i).pc = p) (d : N.Did p m l0 m' l1) : L.Lets s i m.mem m'.mem := by
  obtain ⟨t, rfl, q⟩ := id d.kept
  exact lets_of ok hi (W := N.w) (kd := En.kd) (l := entMay t) (fun k hk _ hy => o.has (n34 N (may_wr t k hk).1) hy) (fun k hk => by rw [hp]; exact (may_wr t k hk).2) (.inr (word_kept k d.kept (j := 28) (.inr (.inl rfl)))) q
theorem Wt.may9 : ∀ t, ((waitMay t).all fun i => decide (i < waitW.length) && i != 9) = true
  | 0 | 1 | 2 | 3 => by decide
  | _ + 4 => rfl
theorem Wt.lets (ok : L.Ok) (k : W'.Ok) (o : W'.Of L) (h0 : 0 < L.n) (hp : (s.th 0).pc = p) (d : W'.Did p m l0 m' l1) : L.Lets s 0 m.mem m'.mem := by
  obtain ⟨t, ⟨j, rfl⟩, q⟩ := id d.kept
  exact lets_of ok h0 (W := W'.w 0) (kd := Wt.kd) (l := waitMay t) (fun k hk _ hy => o.has (may_wr j t k hk).1 (may_wr j t k hk).2.1 hy) (fun k hk => by rw [hp]; exact (may_wr j t k hk).2.2)
    (.inr (Keeps.rd (k.env (Nat.zero_le _)) q (j := 9) (show 9 < waitW.length by decide) (may9 t))) q
theorem Rl.lets (ok : L.Ok) (o : F.Of L) (h0 : 0 < L.n) (hp : (s.th 0).pc = p) (d : F.Did p m l0 m' l1) : L.Lets s 0 m.mem m'.mem := by
  obtain ⟨t, rfl, q⟩ := id d.kept
  refine lets_of ok h0 (W := F.w) (kd := Rl.kd) (l := relMay t) (fun k hk _ hy => o.has ((ok.rb 0 h0).mpr rfl) (may_wr t k hk).1 hy) (fun k hk => by rw [hp]; exact (may_wr t k hk).2) ?_ q
  rcases d.to with ⟨-, f⟩ | ⟨p', mv, -, f⟩
  · exact .inr f
  · generalize Rl.pl t = p at mv hp
    cases mv with
    | front => exact .inr (by rw [ite_eq_right nofun] at f; exact f)
    | clear => exact .inl fun _ => .inl hp
/-- The flag is written where it is taken, if it was 0. -/
theorem Tk.lets (ok : L.Ok) (o : T.Of L) (h0 : 0 < L.n) (hp : (s.th 0).pc = p) (fl : s.flag = none ↔ read64 m.mem 0x10000FC8 = 0) (d : T.Did p m l0 m' l1) : L.Lets s 0 m.mem m'.mem := by
  obtain ⟨t, rfl, q⟩ := id d.kept
  refine lets_of ok h0 (W := T.w) (kd := Tk.kd) (l := 17 :: takeMay t) (fun k hk _ hy => o.has (may_wr t k hk).1 hy) (fun k hk => by rw [hp]; exact (may_wr t k hk).2) ?_ q
  rcases d.to with ⟨-, f⟩ | ⟨p', mv, -, f | f⟩
  · exact .inr f
  · have e := f.1
    generalize Tk.pl t = p at mv hp
    cases mv with
    | got z => exact .inl fun _ => .inr ⟨hp, fl.mpr z⟩
    | busy _ => cases e
    | park v => subst e; cases v
    | back => cases e
  · exact .inr f.2

/-! ### Another thread's step leaves it where it is -/

variable {M1 : Nat → UInt8}
theorem Sf.At.side (kk : C.Ok) (o : C.Of L i) (hi : i < L.n) (h : C.At p m) (K : L.Lets s j m.mem M1) (I : Stw.Inv L.n s) (hp : (s.th i).pc = p) (n : j ≠ i) : C.At p { m with mem := M1 } := by
  obtain ⟨t, rfl⟩ : ∃ t, Sf.pl t = p := by obtain ⟨k, _, e, _⟩ := h; exact ⟨_, e⟩
  exact h.oth kk fun k hk kn y hy => K.need I n hi (own_ow t k hk).1 (by rw [hp]; exact (own_ow t k hk).2) (o.has kn hy)
theorem En.At.side (kk : N.Ok) (o : N.Of L i) (hi : i < L.n) (h : N.At p m) (K : L.Lets s j m.mem M1) (I : Stw.Inv L.n s) (hp : (s.th i).pc = p) (n : j ≠ i) : N.At p { m with mem := M1 } :=
  h.oth kk fun t e k hk kn y hy => K.need I n hi (own_ow t k hk).1 (by rw [hp, ← e]; exact (own_ow t k hk).2) (o.has kn hy)
theorem Tk.At.side (kk : T.Ok) (o : T.Of L) (h0 : 0 < L.n) (h : T.At p m) (K : L.Lets s j m.mem M1) (I : Stw.Inv L.n s) (hp : (s.th 0).pc = p) (n : j ≠ 0) : T.At p { m with mem := M1 } :=
  h.oth kk fun t e k hk kn y hy => K.need I n h0 (own_ow t k hk).1 (by rw [hp, ← e]; exact (own_ow t k hk).2) (o.has kn hy)
theorem Wt.At.side (kk : W'.Ok) (o : W'.Of L) (h0 : 0 < L.n) (h : W'.At p m) (K : L.Lets s j m.mem M1) (I : Stw.Inv L.n s) (hp : (s.th 0).pc = p) (n : j ≠ 0) : W'.At p { m with mem := M1 } :=
  h.oth kk fun t x e _ k hk kn y hy => K.need I n h0 (own_ow x t k hk).2.1 (by rw [hp, ← e]; exact (own_ow x t k hk).2.2) (o.has kn (own_ow x t k hk).1 hy)
theorem Rl.At.side (ok : L.Ok) (kk : F.Ok) (o : F.Of L) (h0 : 0 < L.n) (h : F.At p m) (K : L.Lets s j m.mem M1) (I : Stw.Inv L.n s) (hp : (s.th 0).pc = p) (n : j ≠ 0) : F.At p { m with mem := M1 } :=
  let ⟨t, e, h⟩ := h
  have t2 : t ≤ 2 := by obtain ⟨k, hk, rfl, -⟩ := h; exact of_decide_eq_true (List.all_eq_true.mp tags k hk)
  ⟨t, e, h.oth kk.env (fun k hk => (chk_nd chk hk).1) fun k hk kn y hy => K.need I n h0 (own_ow t t2 k hk).1 (by rw [hp, ← e]; exact (own_ow t t2 k hk).2) (o.has ((ok.rb 0 h0).mpr rfl) kn hy)⟩
end
end Mvmproof.Thr
