import A64proof.Proofs.ReadyOn
import A64proof.Proofs.CollStopMoved

/-!
# What a program must have brought about when it collects for all

As `Ready`, for a collection of the first thread's space with other threads stopped.  `ReadyS E G PL AL M va tp` speaks of the program's memory `M`: what the records of the thread table say, where the others' stacks, windows and pieces
are, and what is in the lock arena.  `readyS_run` (`SettledStop.lean`): then a machine that calls the collector is one that `call_stopped` is about, and `didS_of`: what that says the collector does is what a run takes for granted (`Gc.Did`).
Assumed is what `call_stopped` assumes: that the others are stopped at the call, and write nothing until the flag is cleared.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-! ## The others, by the program's memory -/

/-- The collector has the arena's bounds put aside, or 0 for none, before it looks at a root. -/
def asM (da ac : UInt64) (M : Nat → UInt8) : Nat → UInt8 :=
  if Rcx.arU ac M then write64 (write64 (write64 (write64 M (da + 0x130C0) 0) (da + 0x13088) 0) (da + 0x13080) (read64 M (ac + 0xBC00))) (da + 0x13088) (read64 M (ac + 0xBC08))
  else write64 (write64 M (da + 0x130C0) 0) (da + 0x13088) 0

section
variable (G : Geo) (M : Nat → UInt8) (tp : UInt64)
/-- Where the band is that has the pieces' descriptions and the arena's. -/
def acW : UInt64 := read64 M ((useW M tp).da + 0x13058)
/-- The others' records, windows and pieces, as memory has them. -/
def othAt : Rcx :=
  { rootsAt (asM (useW M tp).da (acW M tp) M) tp with G := G, rb := (useW M tp).rb, cb := (useW M tp).cb, cpu := (useW M tp).cpu, da := (useW M tp).da }
end

/-- The words that say where the others' roots are, but for those with the arena's bounds.  `PL j` are the objects of piece `j`, `AL` those of the arena. -/
inductive Rcx.KP (C : Rcx) (PL : Nat → List Ob) (AL : List Ob) : UInt64 → Prop
  | own : C.KP PL AL (C.cpu <<< (6 : Nat).toUInt64 + C.tb + 376)
  | np : C.KP PL AL (C.tb + 96)
  | bd : C.KP PL AL (C.tb + 88)
  | wt : C.KP PL AL (C.tb + 200)
  | r0 {k} : k < 16 → C.KP PL AL (C.rw_ k 360)
  | r1 {k} : k < 16 → C.act k → C.KP PL AL (C.rw_ k 368)
  | r2 {k} : k < 16 → C.act k → C.KP PL AL (C.rw_ k 376)
  | r3 {k} : k < 16 → C.act k → C.KP PL AL (C.rw_ k 312)
  | w1 {k} : k < 16 → C.act k → C.KP PL AL (268435600 + C.win k)
  | w2 {k} : k < 16 → C.act k → C.win k = 0 → C.KP PL AL 268438880
  | w3 {k} : k < 16 → C.act k → (C.at_ (C.win k)).hb ≠ 0 → C.KP PL AL (268435456 + (C.at_ (C.win k)).hb + 3160)
  | w4 {k} : k < 16 → C.act k → 0 < (C.at_ (C.win k)).hn → C.KP PL AL (268435456 + (C.at_ (C.win k)).hb + 3168)
  | p0 {j} : j < C.np → C.KP PL AL (C.pw j)
  | p1 {j} : j < C.np → C.ps j ≠ 0 → C.KP PL AL (C.pw j + 48)
  | po {j o} : j < C.np → C.ps j ≠ 0 → o ∈ PL j → o.k = false → C.KP PL AL (UInt64.ofNat o.q)
  | ao {o} : C.anA → o ∈ AL → o.k = false → C.KP PL AL (UInt64.ofNat o.q)
/-- All of them. -/
inductive Rcx.KO (C : Rcx) (PL : Nat → List Ob) (AL : List Ob) : UInt64 → Prop
  | kp {w} : C.KP PL AL w → C.KO PL AL w
  | ar : C.KO PL AL (C.tb + 136)
  | a0 : C.r (C.tb + 136) = 0 → C.KO PL AL (C.r (C.tb + 88) + 48128)
  | a1 : C.anA → C.KO PL AL (C.r (C.tb + 88) + 48136)

/-- Objects one after the other from `a` to `e`, with their marks, where they stay: `Rcx.Wlk`, but for the bytes that stay. -/
structure Rcx.Wl0 (C : Rcx) (a : Nat) (L : List Ob) (e : Nat) : Prop where
  lay : Lay a L e
  al : a % 16 = 0
  lt : e < 2 ^ 64
  cv : ∀ o ∈ L, C.G.pb ≤ o.q ∧ o.q < C.G.pe ∧ ¬ (C.G.ts ≤ o.q ∧ o.q < C.G.te)
  ob : ∀ o ∈ L, o.x = o.q ∧ o.n = szs C.M0 o.q o.k ∧ bitAt C.M0 C.G.c C.G.pb o.q = o.k

section
variable {C O : Rcx} {PL : Nat → List Ob} {AL : List Ob}

/-- **Two memories with the same words there, the arena's bounds apart, say the same of the other threads and of the pieces.** -/
structure SameP (C O : Rcx) (PL : Nat → List Ob) (AL : List Ob) : Prop where
  cpu : C.cpu = O.cpu
  da : C.da = O.da
  rp : ∀ w, O.KP PL AL w → C.r w = O.r w
section
variable (s : SameP C O PL AL)
include s
theorem SameP.tb : C.tb = O.tb := congrArg (· + (0x13000 : UInt64)) s.da
theorem SameP.rw_ (k : Nat) (d : UInt64) : C.rw_ k d = O.rw_ k d := by unfold Rcx.rw_; rw [s.tb]
theorem SameP.act {k : Nat} (hk : k < 16) : C.act k ↔ O.act k := by unfold Rcx.act Rcx.tok; rw [s.cpu, s.rw_, s.rp _ (.r0 hk)]
theorem SameP.win {k : Nat} (hk : k < 16) (a : O.act k) : C.win k = O.win k := by unfold Rcx.win; rw [s.rw_, s.rp _ (.r3 hk a)]
theorem SameP.hb {k : Nat} (hk : k < 16) (a : O.act k) : (C.at_ (C.win k)).hb = (O.at_ (O.win k)).hb := by
  rw [s.win hk a]
  show (if O.win k = 0 then C.r 268438880 >>> 8 <<< 8 else O.win k) = if O.win k = 0 then O.r 268438880 >>> 8 <<< 8 else O.win k
  by_cases z : O.win k = 0
  · rw [ite_eq_left z, ite_eq_left z, s.rp _ (.w2 hk a z)]
  · rw [ite_eq_right z, ite_eq_right z]
theorem SameP.hn {k : Nat} (hk : k < 16) (a : O.act k) : (C.at_ (C.win k)).hn = (O.at_ (O.win k)).hn := by
  unfold Rcx.hn Rcx.hw; rw [s.hb hk a]
  by_cases z : (O.at_ (O.win k)).hb = 0
  · rw [ite_eq_left z, ite_eq_left z]
  · rw [ite_eq_right z, ite_eq_right z]
    exact congrArg (fun w => nn (sarW w 1)) (s.rp _ (.w3 hk a z))
theorem SameP.RT {k : Nat} (hk : k < 16) (a : O.act k) (c : Nat) : C.RT k c ↔ O.RT k c := by
  have e1 : (C.at_ (C.win k)).RX c ↔ (O.at_ (O.win k)).RX c := by
    rw [s.win hk a]
    unfold Rcx.RX Rcx.xn Rcx.xw
    rw [show (C.at_ (O.win k)).r (268435600 + (C.at_ (O.win k)).z.1) = (O.at_ (O.win k)).r (268435600 + (O.at_ (O.win k)).z.1) from s.rp _ (.w1 hk a)]
    exact Iff.rfl
  have e2 : (C.at_ (C.win k)).RB c ↔ (O.at_ (O.win k)).RB c := by
    unfold Rcx.RB; rw [s.hn hk a]
    refine exists_congr fun i => and_congr_right fun hi => ?_
    unfold Rcx.hs
    rw [s.hb hk a, show (C.at_ (C.win k)).r (268435456 + (O.at_ (O.win k)).hb + 3168) = (O.at_ (O.win k)).r (268435456 + (O.at_ (O.win k)).hb + 3168) from s.rp _ (.w4 hk a (by omega))]
  unfold Rcx.RT
  rw [e1, e2, s.rw_, s.rw_, s.rp _ (.r1 hk a), s.rp _ (.r2 hk a)]
theorem SameP.np : C.np = O.np := by unfold Rcx.np; rw [s.tb, s.rp _ .np]
theorem SameP.pw (j : Nat) : C.pw j = O.pw j := by unfold Rcx.pw; rw [s.tb, s.rp _ .bd]
theorem SameP.ps {j : Nat} (hj : j < O.np) : C.ps j = O.ps j := by unfold Rcx.ps; rw [s.pw, s.rp _ (.p0 hj)]
theorem SameP.pe {j : Nat} (hj : j < O.np) (n : O.ps j ≠ 0) : C.pe j = O.pe j := by unfold Rcx.pe; rw [s.pw, s.rp _ (.p1 hj n)]
omit s in
/-- Objects whose first words are the same. -/
theorem RO_congr {L : List Ob} (hx : ∀ o ∈ L, o.x = o.q) (h : ∀ o ∈ L, o.k = false → C.r (UInt64.ofNat o.q) = O.r (UInt64.ofNat o.q)) (c : Nat) : C.RO L c ↔ O.RO L c := by
  unfold Rcx.RO
  refine exists_congr fun o => and_congr_right fun ho => exists_congr fun i => and_congr_right fun _ => and_congr_left fun _ => ?_
  unfold Se; rw [hx o ho]
  cases e : o.k
  · rw [show read64 C.M0 (UInt64.ofNat o.q) = read64 O.M0 (UInt64.ofNat o.q) from h o ho e]
  · simp
/-- The threads' roots, and those in the pieces, are the same. -/
theorem SameP.oth (h1 : ∀ j, j < O.np → O.ps j ≠ 0 → ∀ o ∈ PL j, o.x = o.q) (c : Nat) :
    ((∃ k, k < 16 ∧ C.act k ∧ C.RT k c) ∨ ∃ j, j < C.np ∧ C.ps j ≠ 0 ∧ C.RO (PL j) c) ↔ (∃ k, k < 16 ∧ O.act k ∧ O.RT k c) ∨ ∃ j, j < O.np ∧ O.ps j ≠ 0 ∧ O.RO (PL j) c := by
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨k, hk, a, h⟩; have a := (s.act hk).mp a; exact ⟨k, hk, a, (s.RT hk a c).mp h⟩
  · rintro ⟨k, hk, a, h⟩; exact ⟨k, hk, (s.act hk).mpr a, (s.RT hk a c).mpr h⟩
  · rintro ⟨j, hj, n, h⟩; rw [s.np] at hj; rw [s.ps hj] at n
    exact ⟨j, hj, n, (RO_congr (h1 j hj n) (fun o ho e => s.rp _ (.po hj n ho e)) c).mp h⟩
  · rintro ⟨j, hj, n, h⟩
    exact ⟨j, by rw [s.np]; exact hj, by rw [s.ps hj]; exact n, (RO_congr (h1 j hj n) (fun o ho e => s.rp _ (.po hj n ho e)) c).mpr h⟩
/-- And so are the words. -/
theorem SameP.kp {AL' : List Ob} (ha : C.anA → ∀ o ∈ AL', o ∈ AL ∧ O.anA) {w : UInt64} (h : C.KP PL AL' w) : O.KP PL AL w := by
  cases h with
  | own => rw [s.cpu, s.tb]; exact .own
  | np => rw [s.tb]; exact .np
  | bd => rw [s.tb]; exact .bd
  | wt => rw [s.tb]; exact .wt
  | r0 hk => rw [s.rw_]; exact .r0 hk
  | r1 hk a => rw [s.rw_]; exact .r1 hk ((s.act hk).mp a)
  | r2 hk a => rw [s.rw_]; exact .r2 hk ((s.act hk).mp a)
  | r3 hk a => rw [s.rw_]; exact .r3 hk ((s.act hk).mp a)
  | w1 hk a => have a := (s.act hk).mp a; rw [s.win hk a]; exact .w1 hk a
  | w2 hk a z => have a := (s.act hk).mp a; rw [s.win hk a] at z; exact .w2 hk a z
  | w3 hk a z => have a := (s.act hk).mp a; rw [s.hb hk a] at z ⊢; exact .w3 hk a z
  | w4 hk a z => have a := (s.act hk).mp a; rw [s.hn hk a] at z; rw [s.hb hk a]; exact .w4 hk a z
  | p0 hj => rw [s.np] at hj; rw [s.pw]; exact .p0 hj
  | p1 hj n => rw [s.np] at hj; rw [s.ps hj] at n; rw [s.pw]; exact .p1 hj n
  | po hj n ho k => rw [s.np] at hj; rw [s.ps hj] at n; exact .po hj n ho k
  | ao a ho k => obtain ⟨h1, h2⟩ := ha a _ ho; exact .ao h2 h1 k
end

/-- **Two memories with the same words there say the same of the others.** -/
structure Same (C O : Rcx) (PL : Nat → List Ob) (AL : List Ob) : Prop extends SameP C O PL AL where
  G : C.G = O.G
  r : ∀ w, O.KO PL AL w → C.r w = O.r w
  bit : ∀ y, O.G.pb ≤ y → y < O.G.pe → bitAt C.M0 O.G.c O.G.pb y = bitAt O.M0 O.G.c O.G.pb y
variable (s : Same C O PL AL)
include s
theorem Same.anA : C.anA ↔ O.anA := by
  unfold Rcx.anA; rw [s.tb, s.r _ .ar, s.rp _ .bd]
  exact and_congr_right fun z => by rw [s.r _ (.a0 z)]
/-- The others' roots are the same. -/
theorem Same.oth (h1 : ∀ j, j < O.np → O.ps j ≠ 0 → ∀ o ∈ PL j, o.x = o.q) (h2 : O.anA → ∀ o ∈ AL, o.x = o.q) (c : Nat) : C.Oth PL AL c ↔ O.Oth PL AL c := by
  unfold Rcx.Oth
  rw [← or_assoc, ← or_assoc]
  refine or_congr (s.toSameP.oth h1 c) ⟨?_, ?_⟩
  · rintro ⟨a, h⟩; have a := s.anA.mp a; exact ⟨a, (RO_congr (h2 a) (fun o ho e => s.rp _ (.ao a ho e)) c).mp h⟩
  · rintro ⟨a, h⟩; exact ⟨s.anA.mpr a, (RO_congr (h2 a) (fun o ho e => s.rp _ (.ao a ho e)) c).mpr h⟩
/-- And so are the pieces. -/
theorem Same.wlk {a e : Nat} {L : List Ob} (h : O.Wl0 a L e) (hk : ∀ o ∈ L, o.k = false → C.Kw (UInt64.ofNat o.q) ∧ C.r (UInt64.ofNat o.q) = O.r (UInt64.ofNat o.q)) : C.Wlk a L e where
  lay := h.lay
  al := h.al
  lt := h.lt
  cv := by rw [s.G]; exact h.cv
  ob o ho := by
    obtain ⟨h1, h2, h3⟩ := h.ob o ho
    have c := h.cv o ho
    refine ⟨h1, h2.trans ?_, by rw [s.G]; exact (s.bit _ c.1 c.2.1).trans h3⟩
    unfold szs
    cases e : o.k
    · rw [show read64 C.M0 (UInt64.ofNat o.q) = read64 O.M0 (UInt64.ofNat o.q) from (hk o ho e).2]
    · rfl
  hd o ho e := (hk o ho e).1
end

/-! ## The condition -/

/-- The words that such a collection writes besides `kwL`: a word of the table, two of the block, one of the thread's window, and in the band where the arena's objects end, and its 16 slices' bounds. -/
def xwW (da ac tp : UInt64) : List UInt64 :=
  [da + 0x130C0, 0x10000070, 0x10000078, 0x10005010 + tp, ac + 48136] ++ (List.range 32).map fun j => ac + 47104 + UInt64.ofNat (64 * (j / 2)) + UInt64.ofNat (48 + 8 * (j % 2))
/-- And those that it reads: the lock, where the band is, where the arena begins, who waits, and what each thread does. -/
def xwR (da ac : UInt64) : List UInt64 := [0x10000DC0, da + 0x13058, ac + 0xBC00, da + 0x13000 + 200] ++ (List.range 16).map fun i => da + 0x13168 + UInt64.ofNat (128 * i)
/-- By the program's memory. -/
abbrev xws (M : Nat → UInt8) (tp : UInt64) : List UInt64 := xwW (useW M tp).da (acW M tp) tp ++ xwR (useW M tp).da (acW M tp)

/-- A word is the program's, and not in the heap, among the marks or in the stack. -/
def WdOk (E : Env) (G : Geo) (w : UInt64) : Prop := w.toNat + 8 ≤ 2 ^ 64 ∧ ∀ y, Bw w y → E.O (UInt64.ofNat y) ∧ ¬ G.H y ∧ ¬ G.In y ∧ ¬ Env.Sb E y

/-- **A collection for all**: the first thread's space, threads having been started, all others stopped. -/
structure ReadyS (E : Env) (G : Geo) (PL : Nat → List Ob) (AL : List Ob) (M : Nat → UInt8) (va tp : UInt64) : Prop extends Rdy E G M va tp where
  on : readZ M 0x10000FF8 4 ≠ 0
  first : (useW M tp).rb = 0x10000040
  /-- the caller is on CPU 0, whose space that is -/
  cpu : (useW M tp).cpu = 0
  /-- no other thread runs -/
  still : ∀ k, k < 16 → (UInt64.ofNat k + 1) <<< (1 : Nat).toUInt64 ≠ (othAt G M tp).tok → read64 M ((othAt G M tp).rw_ k 360) ≠ 3
  /-- the caller's record says where its stack begins; no one waits -/
  sbr : ((othAt G M tp).r ((useW M tp).cpu <<< (6 : Nat).toUInt64 + (othAt G M tp).tb + 376)).toNat = E.hi
  wt : read64 M ((othAt G M tp).tb + 200) = 0
  /-- the lock arena: from where to where it is, if anything is in it -/
  ar : if Rcx.arU (acW M tp) M then (read64 M (acW M tp + 0xBC00) = UInt64.ofNat G.la ∧ read64 M (acW M tp + 0xBC08) = UInt64.ofNat G.lb) ∧ (G.pb ≤ G.la ∧ G.lb ≤ G.pe) ∧ 128 ∣ G.la - G.pb ∧ 1024 ∣ G.lb - G.la
    else G.la = G.lb
  /-- the pieces in use are filled with objects, and so is the arena where it is not emptied -/
  pk : ∀ j, j < (othAt G M tp).np → (othAt G M tp).ps j ≠ 0 → (othAt G M tp).Wl0 ((othAt G M tp).ps j).toNat (PL j) ((othAt G M tp).pe j).toNat
  ak : (othAt G M tp).anA → (othAt G M tp).Wl0 ((othAt G M tp).r (acW M tp + 48128)).toNat AL ((othAt G M tp).r (acW M tp + 48136)).toNat
  /-- two numbers of the collector's do not look like pointers -/
  tb4 : (othAt G M tp).tb.toNat % 4 = 0
  z1 : ¬ G.H 0
  /-- all the words are apart, and where words can be; and the others' roots, too -/
  xap : (kws M tp ++ (xws M tp ++ [0x10000D88])).Pairwise Ap
  xO : ∀ w ∈ xws M tp, WdOk E G w
  kO : ∀ w, (othAt G M tp).KO PL AL w → WdOk E G w ∧ ∀ y, Bw w y → (∀ a ∈ (kws M tp).take 11, ¬ Bw a y) ∧ ¬ Bw 0x10000FC8 y
  /-- those that say so afterwards, too, are none that it writes then -/
  kX : ∀ w, (othAt G M tp).KP PL AL w → ∀ y, Bw w y → ∀ a ∈ [(useW M tp).da + 0x13080, (useW M tp).da + 0x13088] ++ xwW (useW M tp).da (acW M tp) tp, ¬ Bw a y
  rO : ∀ c, (othAt G M tp).Oth PL AL c → RtOk E G (kws M tp) c
  rX : ∀ c, Rw M tp c ∨ (othAt G M tp).Oth PL AL c → ∀ y, c ≤ y → y < c + 8 → (∀ w ∈ xws M tp, ¬ Bw w y) ∧ ∀ w, (othAt G M tp).KO PL AL w → ¬ Bw w y
  fixS : ∀ x : UInt64, Cfg x ∨ Hw E.fs x → ∀ a ∈ [0x10000FC8, (useW M tp).da + 0x13080, (useW M tp).da + 0x13088] ++ xwW (useW M tp).da (acW M tp) tp, ¬ Bw a x.toNat

/-! ## Where the words are -/

/-- A word is one of the frame, so far from 352 below the caller's SP, or one of the list. -/
inductive Wh
  | f (n : Nat)
  | l (i : Nat)
  deriving DecidableEq
def Wh.ap : Wh → Wh → Bool
  | .f n, .f k => decide (n + 8 ≤ k ∨ k + 8 ≤ n)
  | .l i, .l j => decide (i ≠ j)
  | _, _ => true

def eaL (i : Nat) : Wh :=
  if i < 18 then .f (112 + 8 * i) else if i < 28 then .f (120 + 8 * i) else if i = 28 then .f 64 else if i = 50 then .l 91 else if i = 51 then .l 21 else .l (i - 29)
def saL : Nat → Wh
  | 0 => .f 48 | 1 => .f 56 | 2 => .l 22 | 3 => .f 64 | 4 => .f 72 | 5 => .l 34 | 6 => .l 24 | 7 => .l 23 | 8 => .l 31 | 9 => .l 32 | 10 => .l 14 | 11 => .l 71 | 12 => .l 72 | 13 => .l 73 | 14 => .l 38
  | i => .l (60 + i)
def faL : Nat → Wh
  | 0 => .l 35 | 1 => .l 36 | 2 => .l 37 | 3 => .l 22 | 4 => .f 32 | 5 => .f 40 | 6 => .f 16 | 7 => .f 24 | 8 => .f 0 | 9 => .f 8 | 10 => .l 24 | 11 => .l 38
  | 44 => .f 48 | 45 => .l 23 | 46 => .l 72 | 47 => .l 18 | 48 => .l 19 | 49 => .l 20 | 50 => .l 5 | 51 => .l 74
  | i => .l (27 + i)

/-- `x` is there. -/
def IsAt (M : Nat → UInt8) (tp sp : UInt64) (x : UInt64) : Wh → Prop
  | .f n => n + 8 ≤ 352 ∧ x.toNat + 352 = sp.toNat + n
  | .l i => (kws M tp ++ (xws M tp ++ [0x10000D88]))[i]? = some x

section
variable {E : Env} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {M : Nat → UInt8} {va tp a t : UInt64} {code : List UInt32} {base : Nat} {m : A64proof.A}

/-- The same call, with other memory at the first root, other words that stay, other roots. -/
def Rcx.wi (C : Rcx) (M0 : Nat → UInt8) (K D W : Nat → Prop) : Rcx := { C with M0 := M0, K := K, D := D, W := W }
section
variable {C : Rcx} {M0 N : Nat → UInt8} {K D W : Nat → Prop} {ac : UInt64}
theorem wi_ea (i : Nat) : (C.wi M0 K D W).ea i = C.ea i := rfl
theorem wi_sa (i : Nat) : (C.wi M0 K D W).sa ac i = C.sa ac i := rfl
theorem wi_fa (i : Nat) : (C.wi M0 K D W).fa ac i = C.fa ac i := rfl
theorem wi_loc (h : C.Loc) : (C.wi M0 K D W).Loc := ⟨h.tp, h.ap⟩
theorem wi_entB (B : EntB C m t N) : EntB (C.wi M0 K D W) m t N :=
  ⟨wi_loc B.loc, ⟨B.em.fr, B.em.v⟩, B.sp, B.lt, B.x18, B.fx, B.who.imp (fun ⟨a, b⟩ => ⟨⟨a.gate, a.reg, a.rb⟩, b⟩) (fun ⟨a, b⟩ => ⟨⟨a.gate, a.v0, a.v1, a.v2, a.n0⟩, b⟩), B.cnt, B.sn, B.ft, B.old, B.lo, B.ts, B.hi, B.te, B.sb, B.pb, B.b, B.c⟩
end

variable (E G m PL AL) in
/-- The run of the collector called at `m`, the others stopped. -/
def rcxS (M : Nat → UInt8) (code : List UInt32) (base : Nat) (a t : UInt64) : Rcx :=
  (rcx E G m M code base a t).wi ((rcx E G m M code base a t).sm (acW M m.tp) m.mem (rcx E G m M code base a t).M0)
    (fun y => (∃ w ∈ kws M m.tp, Bw w y) ∨ ∃ w, (othAt G M m.tp).KO PL AL w ∧ Bw w y)
    (fun c => (∃ i, c = m.sp.toNat - 304 + 8 * i ∧ c < E.hi) ∨ Rw M m.tp c ∨ (othAt G M m.tp).Oth PL AL c)
    (fun c => ∃ j, j < 4 ∧ c = ((rcx E G m M code base a t).sw j).toNat)

variable (h : AtGc E base a M va tp m) (r : ReadyS E G PL AL M va tp)
local notation "𝐂" => rcx E G m M code base a t
local notation "𝐒" => rcxS E G PL AL m M code base a t
local notation "𝐎" => othAt G M tp

include r in
theorem ReadyS.da : (useW M tp).da ≠ 0 := by
  rcases r.whB with ⟨g, -⟩ | ⟨-, -, d, -⟩
  · exact absurd g r.on
  · exact d
include r in
theorem ReadyS.cp2 : (useW M tp).cpu.toNat % 2 = 0 ∧ (useW M tp).cpu.toNat + 2 < 2 ^ 64 := by rw [r.cpu]; decide
include r in
theorem ReadyS.len : (kws M tp).length = 34 := by
  show ([_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] ++ thL (useW M tp) tp).length = 34
  unfold thL; rw [ite_eq_right r.da, ite_eq_left r.cpu]; rfl
include r in
theorem ReadyS.ixK {i : Nat} (hi : i < 34) : (kws M tp ++ (xws M tp ++ [0x10000D88]))[i]? = (kws M tp)[i]? := List.getElem?_append_left (by rw [r.len]; exact hi)
include r in
theorem ReadyS.ixX (i : Nat) : (kws M tp ++ (xws M tp ++ [0x10000D88]))[34 + i]? = (xws M tp ++ [0x10000D88])[i]? := by
  rw [List.getElem?_append_right (by rw [r.len]; omega), r.len, Nat.add_sub_cancel_left]

include h r in
theorem sp352 : 352 ≤ m.sp.toNat ∧ m.sp.toNat ≤ E.hi ∧ E.hi < 2 ^ 64 ∧ E.lo ≤ m.sp.toNat := by have := h.low; have := h.top; have := r.s1; have := r.s3; omega

include h r in
theorem eaAt {i : Nat} (hi : i < 52) : IsAt M tp m.sp ((𝐂).ea i) (eaL i) := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  obtain rfl := h.tp
  unfold eaL
  by_cases c : i < 29
  · have e := ea_fr' (C := 𝐂) (by show m.sp.toNat - 304 + 304 < _; omega) c
    have e' : (𝐂).sp = m.sp.toNat - 304 := rfl
    split
    · rw [ite_eq_right (by omega), ite_eq_left (by assumption)] at e; show _ ∧ _; omega
    · split
      · rw [ite_eq_right (by omega), ite_eq_right (by assumption)] at e; show _ ∧ _; omega
      · rw [ite_eq_left (show i = 28 by omega)] at e ⊢; show _ ∧ _; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    split
    · rename_i q; subst q
      show (kws M m.tp ++ (xws M m.tp ++ [0x10000D88]))[34 + 57]? = _
      rw [r.ixX]; rfl
    · rename_i q
      have k := kw_ix (C := 𝐂) (show 29 ≤ i by omega) hi q (hbW M m.tp)
      split
      · rename_i q; rw [ite_eq_left q] at k; exact (r.ixK (by decide)).trans k
      · rename_i q; rw [ite_eq_right q] at k; exact (r.ixK (by omega)).trans k

theorem rec_ix (M : Nat → UInt8) (tp : UInt64) {i : Nat} (hi : i < 16) : (xws M tp ++ [0x10000D88])[41 + i]? = some ((useW M tp).da + 0x13168 + UInt64.ofNat (128 * i)) := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem sl_ix (M : Nat → UInt8) (tp : UInt64) {j : Nat} (hj : j < 32) : (xws M tp ++ [0x10000D88])[5 + j]? = some (acW M tp + 47104 + UInt64.ofNat (64 * (j / 2)) + UInt64.ofNat (48 + 8 * (j % 2))) := by
  have k : (xwW (useW M tp).da (acW M tp) tp)[5 + j]? = some (acW M tp + 47104 + UInt64.ofNat (64 * (j / 2)) + UInt64.ofNat (48 + 8 * (j % 2))) := by
    unfold xwW
    rw [List.getElem?_append_right (by show 5 ≤ _; omega), show 5 + j - [_, _, _, _, _].length = j from Nat.add_sub_cancel_left 5 j, List.getElem?_map, List.getElem?_range hj]; rfl
  have l := (List.getElem?_eq_some_iff.mp k).1
  rw [List.getElem?_append_left (by rw [List.length_append]; omega), List.getElem?_append_left l]; exact k

include h r in
theorem saAt {i : Nat} (hi : i < 31) : IsAt M tp m.sp ((𝐂).sa (acW M tp) i) (saL i) := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  obtain rfl := h.tp
  have e' : (𝐂).sp = m.sp.toNat - 304 := rfl
  have o0 : (UInt64.ofNat (𝐂).sp).toNat = m.sp.toNat - 304 := on (by omega)
  have fr : ∀ n : UInt64, n.toNat ≤ 100 → (UInt64.ofNat (𝐂).sp + n).toNat = m.sp.toNat - 304 + n.toNat := fun n hn => addN o0 rfl (by omega)
  have x := thAt (M := M) (tp := m.tp) r.da
  have K : ∀ {i y}, i < 34 → (kws M m.tp)[i]? = some y → IsAt M m.tp m.sp y (.l i) := fun hi q => (r.ixK hi).trans q
  have X : ∀ {i y}, (xws M m.tp ++ [0x10000D88])[i]? = some y → IsAt M m.tp m.sp y (.l (34 + i)) := fun {i _} q => (r.ixX i).trans q
  by_cases c : i < 15
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by show (UInt64.ofNat (𝐂).sp).toNat + 352 = _; omega⟩
    · exact ⟨by decide, by have := fr 8 (by decide); have z : (8 : UInt64).toNat = 8 := rfl; show (UInt64.ofNat (𝐂).sp + 8).toNat + 352 = _; omega⟩
    · exact K (by decide) rfl
    · exact ⟨by decide, by have := fr 16 (by decide); have z : (16 : UInt64).toNat = 16 := rfl; show (UInt64.ofNat (𝐂).sp + 16).toNat + 352 = _; omega⟩
    · exact ⟨by decide, by have := fr 24 (by decide); have z : (24 : UInt64).toNat = 24 := rfl; show (UInt64.ofNat (𝐂).sp + 24).toNat + 352 = _; omega⟩
    · exact X (i := 0) rfl
    · exact K (by decide) rfl
    · exact K (by decide) rfl
    · exact K (by decide) x.1
    · exact K (by decide) x.2.1
    · refine K (i := 14) (by decide) ?_
      show some (0x10000F08 : UInt64) = some (0x10000F08 + (useW M m.tp).cpu <<< (2 : Nat).toUInt64); rw [r.cpu]; rfl
    · exact X (i := 37) (by rfl)
    · exact X (i := 38) (by rfl)
    · exact X (i := 39) (by rfl)
    · exact X (i := 4) rfl
  · obtain ⟨j, rfl⟩ : ∃ j, i = 15 + j := ⟨i - 15, by omega⟩
    have hj : j < 16 := by omega
    have := X (rec_ix M m.tp hj)
    have e1 : saL (15 + j) = .l (34 + (41 + j)) := (by decide : ∀ j, j < 16 → saL (15 + j) = .l (34 + (41 + j))) j hj
    have e2 : (𝐂).sa (acW M m.tp) (15 + j) = (useW M m.tp).da + 0x13168 + UInt64.ofNat (128 * j) := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [e1, e2]; exact this

include h r in
theorem faAt {i : Nat} (hi : i < 52) : IsAt M tp m.sp ((𝐂).fa (acW M tp) i) (faL i) := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  obtain rfl := h.tp
  have e' : (𝐂).sp = m.sp.toNat - 304 := rfl
  have o0 : (UInt64.ofNat (𝐂).sp).toNat = m.sp.toNat - 304 := on (by omega)
  have fr : ∀ n : UInt64, 2 ^ 64 - 48 ≤ n.toNat → (UInt64.ofNat (𝐂).sp + n).toNat + (2 ^ 64 - n.toNat) = m.sp.toNat - 304 := fun n hn => by rw [UInt64.toNat_add, o0]; have := u64 n; omega
  have K : ∀ {i y}, i < 34 → (kws M m.tp)[i]? = some y → IsAt M m.tp m.sp y (.l i) := fun hi q => (r.ixK hi).trans q
  have X : ∀ {i y}, (xws M m.tp ++ [0x10000D88])[i]? = some y → IsAt M m.tp m.sp y (.l (34 + i)) := fun {i _} q => (r.ixX i).trans q
  have F : ∀ (n : UInt64) (k : Nat), 2 ^ 64 - 48 ≤ n.toNat → k + (2 ^ 64 - n.toNat) = 48 → IsAt M m.tp m.sp (UInt64.ofNat (𝐂).sp + n) (.f k) := fun n k h1 h2 => by
    have := fr n h1; have := u64 n; exact ⟨by omega, by omega⟩
  by_cases c : i < 12
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact X (i := 1) rfl
    · exact X (i := 2) rfl
    · exact X (i := 3) rfl
    · exact K (by decide) rfl
    · exact F _ _ (by decide) (by decide)
    · exact F _ _ (by decide) (by decide)
    · exact F _ _ (by decide) (by decide)
    · exact F _ _ (by decide) (by decide)
    · exact F _ _ (by decide) (by decide)
    · exact F _ _ (by decide) (by decide)
    · refine K (i := 24) (y := (𝐂).tb + 136) (by decide) ?_
      show some ((useW M m.tp).da + 0x13088) = some ((useW M m.tp).da + 0x13000 + 136); rw [UInt64.add_assoc]; rfl
    · exact X (i := 4) rfl
  · by_cases c : i < 44
    · obtain ⟨j, rfl⟩ : ∃ j, i = 12 + j := ⟨i - 12, by omega⟩
      have hj : j < 32 := by omega
      have := X (sl_ix M m.tp hj)
      have e1 : faL (12 + j) = .l (34 + (5 + j)) := (by decide : ∀ j, j < 32 → faL (12 + j) = .l (34 + (5 + j))) j hj
      have e2 : (𝐂).fa (acW M m.tp) (12 + j) = acW M m.tp + 47104 + UInt64.ofNat (64 * (j / 2)) + UInt64.ofNat (48 + 8 * (j % 2)) := by
        have g : ∀ j, j < 32 → ∀ ac : UInt64, (𝐂).fa ac (12 + j) = ac + 47104 + UInt64.ofNat (64 * ((12 + j - 12) / 2)) + UInt64.ofNat (48 + 8 * ((12 + j - 12) % 2)) := fun j hj ac => by
          unfold Rcx.fa; split <;> first | omega | rfl
        rw [g j hj, Nat.add_sub_cancel_left]
      rw [e1, e2]; exact this
    · have : i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, by show (UInt64.ofNat (𝐂).sp).toNat + 352 = _; omega⟩
      · refine K (i := 23) (y := (𝐂).tb + 128) (by decide) ?_
        show some ((useW M m.tp).da + 0x13080) = some ((useW M m.tp).da + 0x13000 + 128); rw [UInt64.add_assoc]; rfl
      · refine X (i := 38) (y := (𝐂).tb + 88) ?_
        show some ((useW M m.tp).da + 0x13058) = some ((useW M m.tp).da + 0x13000 + 88); rw [UInt64.add_assoc]; rfl
      · exact K (by decide) rfl
      · exact K (by decide) rfl
      · exact K (by decide) rfl
      · refine K (i := 5) (y := 0x10000060) (by decide) ?_
        show some ((useW M m.tp).rb + 32) = _; rw [r.first]; rfl
      · exact X (i := 40) (by rfl)

include r in
/-- What is at a place that is not the frame's. -/
theorem lOk {i : Nat} {x : UInt64} (hx : (kws M tp ++ (xws M tp ++ [0x10000D88]))[i]? = some x) : x.toNat + 8 ≤ 2 ^ 64 ∧ ∀ y, Bw x y → ¬ G.H y ∧ ¬ G.In y ∧ ¬ Env.Sb E y := by
  have hm := List.mem_of_getElem? hx
  rcases List.mem_append.mp hm with q | q
  · exact r.kap x q
  rcases List.mem_append.mp q with q | q
  · exact ⟨(r.xO x q).1, fun y hy => ((r.xO x q).2 y hy).2⟩
  · rw [List.mem_singleton.mp q]
    exact ⟨by decide, fun y hy => by have := (r.rt _ (.inl (show 0x10000D88 ∈ fixR by decide))).2.2 y hy.1 hy.2; exact ⟨this.1, this.2.1, this.2.2.1⟩⟩
include h r in
/-- **Words at two places are apart.** -/
theorem IsAt.ap {x y : UInt64} {u v : Wh} (hx : IsAt M tp m.sp x u) (hy : IsAt M tp m.sp y v) (d : u.ap v = true) : Ap x y := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  have fl : ∀ {x y : UInt64} {n i : Nat}, IsAt M tp m.sp x (.f n) → IsAt M tp m.sp y (.l i) → Ap x y := fun {x y n i} hx hy => .of fun z b b' => by
    have := (lOk r hy).2 z b'
    obtain ⟨q1, q2⟩ := hx
    unfold Bw at b; refine this.2.2 ?_; unfold Env.Sb; omega
  cases u <;> cases v
  · obtain ⟨-, a⟩ := hx; obtain ⟨-, b⟩ := hy; have d := of_decide_eq_true d; unfold Ap; omega
  · exact fl hx hy
  · exact (fl hy hx).symm
  · rename_i i j
    obtain ⟨a1, b1⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨a2, b2⟩ := List.getElem?_eq_some_iff.mp hy
    have P := List.pairwise_iff_getElem.mp r.xap
    have d : i ≠ j := of_decide_eq_true d
    rcases Nat.lt_or_gt_of_ne d with c | c
    · have := P i j a1 a2 c; rwa [b1, b2] at this
    · have := P j i a2 a1 c; rw [b1, b2] at this; exact this.symm
include h r in
theorem IsAt.lt {x : UInt64} {u : Wh} (hx : IsAt M tp m.sp x u) : x.toNat + 8 ≤ 2 ^ 64 := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  cases u
  · obtain ⟨a, b⟩ := hx; omega
  · exact (lOk r hx).1
include h r in
theorem IsAt.nh {x : UInt64} {u : Wh} (hx : IsAt M tp m.sp x u) {y : Nat} (hy : Bw x y) : ¬ G.H y ∧ ¬ G.In y := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  cases u
  · obtain ⟨a, b⟩ := hx; unfold Bw at hy; have := r.stk y (by omega) (by omega); exact ⟨this.1, this.2.1⟩
  · have := (lOk r hx).2 y hy; exact ⟨this.1, this.2.1⟩
end
end A64proof.Gcr
