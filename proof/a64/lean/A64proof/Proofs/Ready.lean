import A64proof.Proofs.Joined

/-!
# What a program must have brought about when it calls the collector

`Ready E G M va tp`: with its memory `M`, VA `va` and the thread's window at `tp` a program's heap is as a collection asks (`Kept`), and the system's words say what `Ent`, `Rcx.All` and
`Rcx.Fin` want.  It speaks of the program's own bytes and of the config words.  `ready_at`: then a machine that calls the collector is one that `coll_call` is about, and `did_of`: what
that says the collector does is what a run takes for granted (`Gc.Did`).
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- The window of the bindings. -/
def hbW (M : Nat → UInt8) (tp : UInt64) : UInt64 := if tp = 0 then read64 M 268438880 >>> 8 <<< 8 else tp
/-- Which block has the space's bounds, and with threads the CPU's block, its number and the thread table. -/
structure Use where
  (rb cb cpu da : UInt64)
/-- The first block's. -/
abbrev Use.one : Use := ⟨0x10000040, 0, 0, 0⟩
/-- What memory says of that: the first block, if threads have never been started; else the block of the thread's CPU. -/
def useW (M : Nat → UInt8) (tp : UInt64) : Use :=
  if readZ M 0x10000FF8 4 = 0 then .one else
    ⟨read64 M (0x10000F08 + read64 M (read64 M (0x1000FFE8 + tp) + 16) <<< (2 : Nat).toUInt64), read64 M (0x1000FFE8 + tp), read64 M (read64 M (0x1000FFE8 + tp) + 16), read64 M 0x10000DA8⟩
/-- With threads: the words that say so, and that the thread table is in use; and the CPU's own cell, by which it finds its block: that of CPU 0 is the word at 0x10000F08, which is in the list anyway. -/
def thL (u : Use) (tp : UInt64) : List UInt64 := if u.da = 0 then [] else [0x1000FFE8 + tp, u.cb + 16, u.da + 0x13050] ++ if u.cpu = 0 then [] else [0x10000F08 + u.cpu <<< (2 : Nat).toUInt64]
/-- The collector's words that are no roots: the first 11 it writes. -/
def kwL (u : Use) (tp hb : UInt64) : List UInt64 :=
  [0x10005628 + tp, 0x10000EE0, 0x1000FF00, u.rb, u.rb + 8, u.rb + 32, 0x1000FF08, 0x1000FF10, 0x1000FF18, 0x1000FF20, 0x1000FF28, 0x10000DA8,
  0x10000EF0, 0x10000FF8, 0x10000F08, 0x10005630 + tp, u.rb + 16, u.rb + 24, 0x10000E00, 0x10000E18, 0x10000E40, 0x10000C88, 0x10000FC8, u.da + 0x13080,
  u.da + 0x13088, u.rb + 40, 268435600 + tp, 268438880, 268435456 + hb + 3160, 268435456 + hb + 3168, 0x10000CC8] ++ thL u tp
/-- Those of threads are behind the others. -/
theorem kw_th {u : Use} {tp hb : UInt64} (j : Nat) : (kwL u tp hb)[31 + j]? = (thL u tp)[j]? := by
  unfold kwL; rw [List.getElem?_append_right (Nat.le_add_right 31 j)]; exact congrArg _ (Nat.add_sub_cancel_left 31 j)
/-- Those of a program's, by its memory. -/
abbrev kws (M : Nat → UInt8) (tp : UInt64) : List UInt64 := kwL (useW M tp) tp (hbW M tp)

/-- The program's roots that are not on the stack, by its memory. -/
def rootsAt (M : Nat → UInt8) (tp : UInt64) : Rcx := ⟨[], 0, 0, { pb := 0, pe := 0, b := 0, c := 0, lo := 0, hi := 0, ts := 0, te := 0, la := 0, lb := 0 }, M, 0, 0, (tp, fun _ => ⟨0, 0⟩), 0, 0, fun _ => False, fun _ => False, 0x10000040, 0, 0, 0, fun _ => False⟩
def Rw (M : Nat → UInt8) (tp : UInt64) (c : Nat) : Prop := c ∈ fixR ∨ (rootsAt M tp).RX c ∨ (rootsAt M tp).RB c

/-- A byte of the stack, or of the 352 below it, where the collector has its frame (with other threads stopped it goes that deep, else 320). -/
def Env.Sb (E : Env) (y : Nat) : Prop := E.lo ≤ y + 352 ∧ y < E.hi

/-- What both kinds of collection ask: `Ready`, of a space that is the caller's alone, and `ReadyS`, of the first one with other threads stopped. -/
structure Rdy (E : Env) (G : Geo) (M : Nat → UInt8) (va tp : UInt64) : Prop where
  ok : G.Ok
  kept : Kept G M va.toNat
  mine : G.Mine E
  /-- the config words, and the space's bounds -/
  pb : (sarW (read64 E.g 0x10000E00) 1).toNat = G.pb
  b : (sarW (read64 E.g 0x10000E18) 1).toNat = G.b
  c : (sarW (read64 E.g 0x10000E40) 1).toNat = G.c
  lo : (sarW (read64 M (useW M tp).rb) 1).toNat = G.lo
  ts : (sarW (read64 M ((useW M tp).rb + 8)) 1).toNat = G.ts
  hi : (sarW (read64 M (useW M tp).rb) 1 + sarW (read64 M ((useW M tp).rb + 16)) 1).toNat = G.hi
  te : (sarW (read64 M ((useW M tp).rb + 8)) 1 + sarW (read64 M ((useW M tp).rb + 16)) 1).toNat = G.te
  /-- threads have never been started, or this one is on a CPU and the thread table is in use -/
  whB : (readZ M 0x10000FF8 4 = 0 ∧ read64 M 0x10000F08 = 0 ∧ read64 M 0x10000DA8 = 0) ∨
    (readZ M 0x10000FF8 4 ≠ 0 ∧ (useW M tp).rb ≠ 0 ∧ (useW M tp).da ≠ 0 ∧ read64 M ((useW M tp).da + 0x13050) ≠ 0)
  /-- nobody collecting or asking others to stop, no old space -/
  cnt : read64 M 0x10000EE0 = 0
  sn : read64 M 0x10000EF0 = 0
  ft : read64 M (0x10005630 + tp) = 0
  od : (useW M tp).rb = 0x10000040 → read64 M 0x10000D88 = 0
  old : (useW M tp).rb = 0x10000040 → read64 M 0x10000CC8 = 0
  fc : read64 M 0x10000FC8 = 0
  c88 : (useW M tp).rb = 0x10000040 → sarW (read64 M 0x10000C88) 1 ≠ UInt64.ofNat G.lo ∧ sarW (read64 M 0x10000C88) 1 ≠ UInt64.ofNat G.ts
  sz : G.te = G.ts + (G.hi - G.lo)
  pos : G.lo < G.hi
  te64 : G.te < 2 ^ 64
  cv : G.pb ≤ G.lo ∧ G.hi ≤ G.pe
  b7 : 7 ≤ G.b ∧ 7 ≤ G.c
  al : 128 ∣ G.lo - G.pb ∧ 128 ∣ G.hi - G.lo
  /-- the other space is so, too: the next collection is of that one -/
  tsp : G.pb ≤ G.ts ∧ G.te ≤ G.pe ∧ 128 ∣ G.ts - G.pb
  /-- the stack: scanned from SP to its end -/
  sb : (sarW (read64 M ((useW M tp).rb + 24)) 1).toNat = E.hi
  s0 : read64 M ((useW M tp).rb + 40) = 0
  s1 : 352 ≤ E.lo
  s2 : E.hi % 8 = 0
  s3 : E.hi < 2 ^ 64
  stk : ∀ y, E.lo ≤ y + 352 → y ≤ E.hi → ¬ G.H y ∧ ¬ G.In y ∧ ¬ Low y
  /-- all of these are apart, and the program's own but for the config words -/
  own : ∀ a ∈ kws M tp, a ∉ [(0x10000E00 : UInt64), 0x10000E18, 0x10000E40] → ∀ y, Bw a y → E.O (UInt64.ofNat y)
  kap : ∀ a ∈ kws M tp, a.toNat + 8 ≤ 2 ^ 64 ∧ ∀ y, Bw a y → ¬ G.H y ∧ ¬ G.In y ∧ ¬ Env.Sb E y
  ap : (kws M tp).Pairwise Ap
  rt : ∀ c, Rw M tp c → c % 8 = 0 ∧ c + 8 < 2 ^ 64 ∧ ∀ y, c ≤ y → y < c + 8 → ¬ G.H y ∧ ¬ G.In y ∧ ¬ Env.Sb E y ∧ (∀ a ∈ kws M tp, ¬ Bw a y) ∧ ∀ x : UInt64, x.toNat = y → ¬ (Cfg x ∨ Hw E.fs x)
  d88 : ∀ y, Bw 0x10000D88 y → E.O (UInt64.ofNat y)
  fix : ∀ x : UInt64, Cfg x ∨ Hw E.fs x → ¬ G.H x.toNat ∧ ¬ G.In x.toNat ∧ ¬ Env.Sb E x.toNat ∧ ∀ a ∈ (kws M tp).take 11, ¬ Bw a x.toNat

/-- **A collection of a space that is the caller's alone**: threads have never been started, or its CPU has a space of its own.  There is no lock arena. -/
structure Ready (E : Env) (G : Geo) (M : Nat → UInt8) (va tp : UInt64) : Prop extends Rdy E G M va tp where
  nf : readZ M 0x10000FF8 4 ≠ 0 → (useW M tp).rb ≠ 0x10000040
  la : G.la = G.lb
  /-- every object counts for the room; there is room for all, the spaces being of one size -/
  lv : ∀ x, G.live x
theorem Ready.who {E : Env} {G : Geo} {M : Nat → UInt8} {va tp : UInt64} (r : Ready E G M va tp) : (readZ M 0x10000FF8 4 = 0 ∧ read64 M 0x10000F08 = 0 ∧ read64 M 0x10000DA8 = 0) ∨
    (readZ M 0x10000FF8 4 ≠ 0 ∧ (useW M tp).rb ≠ 0 ∧ (useW M tp).rb ≠ 0x10000040 ∧ (useW M tp).da ≠ 0 ∧ read64 M ((useW M tp).da + 0x13050) ≠ 0) :=
  r.whB.imp id fun ⟨a, b, c⟩ => ⟨a, b, r.nf a, c⟩

/-- Words with a byte in common are the same place in the list. -/
theorem Rdy.ix {E : Env} {G : Geo} {M : Nat → UInt8} {va tp : UInt64} (r : Rdy E G M va tp) {i j : Nat} {x : UInt64} (h1 : (kws M tp)[i]? = some x) (h2 : (kws M tp)[j]? = some x) : i = j := by
  have P := List.pairwise_iff_getElem.mp r.ap
  obtain ⟨a1, b1⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨a2, b2⟩ := List.getElem?_eq_some_iff.mp h2
  have n : ¬ Ap x x := by unfold Ap; omega
  rcases Nat.lt_trichotomy i j with c | c | c
  · have := P i j a1 a2 c; rw [b1, b2] at this; exact absurd this n
  · exact c
  · have := P j i a2 a1 c; rw [b1, b2] at this; exact absurd this n
/-- Only three places are config words. -/
theorem Rdy.nc {E : Env} {G : Geo} {M : Nat → UInt8} {va tp : UInt64} (r : Rdy E G M va tp) (i : Nat) {x : UInt64} (e : (kws M tp)[i]? = some x) (hi : i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 20) :
    x ∉ [(0x10000E00 : UInt64), 0x10000E18, 0x10000E40] := fun q => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at q
  rcases q with rfl | rfl | rfl
  · exact hi.1 (r.ix e (j := 18) rfl)
  · exact hi.2.1 (r.ix e (j := 19) rfl)
  · exact hi.2.2 (r.ix e (j := 20) rfl)
/-- The gate goes by its word. -/
theorem gate_of {M M' : Nat → UInt8} (h : read64 M' 0x10000FF8 = read64 M 0x10000FF8) : readZ M' 0x10000FF8 4 = readZ M 0x10000FF8 4 := readZ_agree fun i hi => by
  have e : i.toUInt64.toNat = i := on (by omega)
  rw [← read64_byte M' 0x10000FF8 i.toUInt64 (by omega), ← read64_byte M 0x10000FF8 i.toUInt64 (by omega), h]
/-- Words with no byte in common are apart. -/
theorem Ap.of {u v : UInt64} (q : ∀ y, Bw u y → ¬ Bw v y) : Ap u v := by
  have q1 := q u.toNat; have q2 := q v.toNat; have q3 := q (u.toNat + 7)
  unfold Bw at q1 q2 q3; unfold Ap; omega

/-- The collector is in the code, called at `a`. -/
structure CollAt (code : List UInt32) (base : Nat) (a : UInt64) : Prop where
  all : ∀ C : Rcx, C.code = code → C.base = base → C.A = a.toNat + 4 → C.EntC ∧ C.Code ∧ C.FinC ∧ fetch C.code C.base (C.A - 4) = some trampW
  /-- the code is where a word can be called -/
  base4 : base % 4 = 0
  at_ : ∃ b, a.toNat = base + 4 * b

variable {E : Env} {G : Geo} {M : Nat → UInt8} {va tp a : UInt64} {code : List UInt32} {base : Nat} {m : A64proof.A}

section
variable (E G m)
/-- The run of the collector called at `m`. -/
def rcx0 (u : Use) (code : List UInt32) (base : Nat) (a : UInt64) (M0 : Nat → UInt8) : Rcx where
  code := code
  base := base
  A := a.toNat + 4
  G := G
  M0 := M0
  top := (m.reg 24).toNat
  sp := m.sp.toNat - 304
  z := (m.tp, m.q)
  sb := E.hi
  x18 := m.reg 18
  K := fun _ => False
  D := fun _ => False
  rb := u.rb
  cb := u.cb
  cpu := u.cpu
  da := u.da
/-- What its entry writes. -/
def entM (C : Rcx) (t : UInt64) : Nat → Nat → UInt8
  | 0 => m.mem
  | n + 1 => write64 (entM C t n) (C.ea n) (C.ev m t n)
end

theorem entM_em {C : Rcx} {t : UInt64} (hl : C.Loc) : ∀ n, n ≤ 40 → Em C m.mem (fun i => if i < n then C.ev m t i else read64 m.mem (C.ea i)) (entM m C t n)
  | 0, _ => by simpa [entM] using (Em.start (C := C) (P := m.mem))
  | n + 1, h => ((entM_em hl n (by omega)).wr hl (by omega) rfl (C.ev m t n)).eqv fun i _ => by
      unfold set
      by_cases e : i = n
      · subst e; simp
      · by_cases c : i < n
        · simp [e, c, show i < n + 1 by omega]
        · simp [e, c, show ¬ i < n + 1 by omega]

/-- Bytes of the machine's that are the program's. -/
theorem at_rd (h : AtGc E base a M va tp m) {x : UInt64} (hx : x.toNat + 8 ≤ 2 ^ 64) (ho : ∀ y, Bw x y → E.O (UInt64.ofNat y)) : read64 m.mem x = read64 M x :=
  rd_bytes hx fun y hy => by
    have := h.heap _ (ho y hy); rwa [on (show y < 2 ^ 64 by unfold Bw at hy; omega)] at this

theorem cfg_b {x : UInt64} (hx : x = 0x10000E00 ∨ x = 0x10000E18 ∨ x = 0x10000E40) {y : Nat} (h : Bw x y) : Cfg (UInt64.ofNat y) := by
  refine .inr (.inr fun q => ?_)
  unfold Bw at h
  have k : ∀ n : Nat, x.toNat = 0x10000000 + n → n < 4096 → (UInt64.ofNat y - (0x10000000 + UInt64.ofNat n)).toNat < 8 := fun n e l => by
    have e1 : (UInt64.ofNat y).toNat = y := on (by omega)
    have e2 : (0x10000000 + UInt64.ofNat n : UInt64).toNat = 0x10000000 + n := by rw [UInt64.toNat_add, on (by omega), show (0x10000000 : UInt64).toNat = 0x10000000 from rfl]; omega
    rw [UInt64.toNat_sub, e1, e2]; omega
  rcases hx with rfl | rfl | rfl
  · exact absurd (q 0xE00 (.inl rfl)) (by have := k 0xE00 rfl (by decide); omega)
  · exact absurd (q 0xE18 (.inr (.inl rfl))) (by have := k 0xE18 rfl (by decide); omega)
  · exact absurd (q 0xE40 (.inr (.inr rfl))) (by have := k 0xE40 rfl (by decide); omega)
theorem at_rdc (h : AtGc E base a M va tp m) {x : UInt64} (hx : x = 0x10000E00 ∨ x = 0x10000E18 ∨ x = 0x10000E40) : read64 m.mem x = read64 E.g x :=
  rd_bytes (by rcases hx with rfl | rfl | rfl <;> decide) fun y hy => by
    have := h.cfg _ (cfg_b hx hy)
    have l : x.toNat < 0x10001000 := by rcases hx with rfl | rfl | rfl <;> decide
    rwa [on (show y < 2 ^ 64 by unfold Bw at hy; omega)] at this

/-! ## The collector's run at that call -/

section
variable (E G m)
def rcxM (u : Use) (code : List UInt32) (base : Nat) (a t : UInt64) : Nat → UInt8 := entM m (rcx0 E G m u code base a (fun _ => 0)) t 40
def rcx (M : Nat → UInt8) (code : List UInt32) (base : Nat) (a t : UInt64) : Rcx :=
  { rcx0 E G m (useW M m.tp) code base a (rcxM E G m (useW M m.tp) code base a t) with
    K := fun y => ∃ w ∈ kws M m.tp, Bw w y
    D := fun c => (∃ i, c = m.sp.toNat - 304 + 8 * i ∧ c < E.hi) ∨ Rw M m.tp c }
end

section
variable {t : UInt64} (h : AtGc E base a M va tp m) (r : Rdy E G M va tp)
local notation "𝐂" => rcx E G m M code base a t

theorem kw_ix {C : Rcx} {i : Nat} (h1 : 29 ≤ i) (h2 : i < 52) (h3 : i ≠ 50) (hb : UInt64) : (kwL ⟨C.rb, C.cb, C.cpu, C.da⟩ C.z.1 hb)[if i = 51 then 21 else i - 29]? = some (C.ea i) := by
  have : i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 51 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem kw_mem {C : Rcx} {i : Nat} (h1 : 29 ≤ i) (h2 : i < 52) (h3 : i ≠ 50) (hb : UInt64) : C.ea i ∈ kwL ⟨C.rb, C.cb, C.cpu, C.da⟩ C.z.1 hb := List.mem_of_getElem? (kw_ix h1 h2 h3 hb)
theorem kw_mem11 {C : Rcx} {i : Nat} (h1 : 29 ≤ i) (h2 : i < 40) (hb : UInt64) : C.ea i ∈ (kwL ⟨C.rb, C.cb, C.cpu, C.da⟩ C.z.1 hb).take 11 := by
  refine List.mem_of_getElem? (i := i - 29) ?_
  rw [List.getElem?_take, ite_eq_left (by omega)]
  have := kw_ix (C := C) h1 (by omega) (by omega) hb
  rwa [ite_eq_right (by omega)] at this

theorem ea_fr' {C : Rcx} (hs : C.sp + 304 < 2 ^ 64) {i : Nat} (hi : i < 29) : (C.ea i).toNat = C.sp + if i = 28 then 16 else if i < 18 then 64 + 8 * i else 72 + 8 * i := by
  by_cases e : i = 28
  · subst e; show (UInt64.ofNat C.sp + 16).toNat = _
    rw [UInt64.toNat_add, on (by omega), show (16 : UInt64).toNat = 16 from rfl]; simp; omega
  · rw [ea_fr (by omega), UInt64.toNat_add, on (by omega), on (by split <;> omega), ite_eq_right e]
    split <;> omega

include h in
theorem at_sp (h1 : 352 ≤ E.lo) : (𝐂).sp + 304 = m.sp.toNat := by have := h.low; show m.sp.toNat - 304 + 304 = _; omega

include h r
theorem fr_sb {i : Nat} (hi : i < 29) {y : Nat} (hy : Bw ((𝐂).ea i) y) : Env.Sb E y ∧ y < m.sp.toNat := by
  have e := at_sp h (G := G) (M := M) (code := code) (t := t) r.s1
  have l := h.low; have tp := h.top; have := r.s3; have := r.s1
  unfold Bw at hy; rw [ea_fr' (by omega) hi] at hy
  unfold Env.Sb
  repeat' split at hy
  all_goals omega

theorem rw88 : Rw M tp 0x10000D88 := .inl (by decide)

theorem ready_loc : (𝐂).Loc := by
  have e := at_sp h (G := G) (M := M) (code := code) (t := t) r.s1
  have l := h.low; have tp' := h.top; have := r.s3; have := r.s1
  obtain rfl := h.tp
  have ht : m.tp = m.tp := rfl
  have km : ∀ i, 29 ≤ i → i < 52 → i ≠ 50 → (𝐂).ea i ∈ kws M m.tp := fun i a b c => kw_mem (C := 𝐂) a b c _
  have tp8 : ∀ i, i < 52 → ((𝐂).ea i).toNat + 8 ≤ 2 ^ 64 := fun i hi => by
    by_cases c : i < 29
    · rw [ea_fr' (by omega) c]; (repeat' split) <;> omega
    · by_cases c' : i = 50
      · subst c'; show (0x10000D88 : UInt64).toNat + 8 ≤ _; decide
      · exact (r.kap _ (km i (by omega) hi c')).1
  -- words with no byte in common are apart
  have key : ∀ {u v : UInt64}, u.toNat + 8 ≤ 2 ^ 64 → v.toNat + 8 ≤ 2 ^ 64 → (∀ y, Bw u y → ¬ Bw v y) → Ap u v := fun {u v} _ _ q => by
    have q1 := q u.toNat; have q2 := q v.toNat; have q3 := q (u.toNat + 7)
    unfold Bw at q1 q2 q3; unfold Ap; omega
  refine ⟨tp8, fun i hi j hj => ?_⟩
  by_cases c : i < 29
  · have e1 := ea_fr' (C := 𝐂) (by omega) c; have e2 := ea_fr' (C := 𝐂) (by omega) (show j < 29 by omega)
    unfold Ap; rw [e1, e2]
    repeat' split
    all_goals omega
  · refine key (tp8 i hi) (tp8 j (by omega)) fun y hy hy' => ?_
    by_cases c50 : i = 50
    · subst c50
      have R := (r.rt _ (.inl (show 0x10000D88 ∈ fixR by decide))).2.2 y (by unfold Bw at hy; exact hy.1) (by unfold Bw at hy; exact hy.2)
      by_cases cj : j < 29
      · exact R.2.2.1 (fr_sb h r cj hy').1
      · exact R.2.2.2.1 _ (km j (by omega) (by omega) (by omega)) hy'
    · by_cases cj : j < 29
      · exact ((r.kap _ (km i (by omega) hi c50)).2 y hy).2.2 (fr_sb h r cj hy').1
      · by_cases cj50 : j = 50
        · subst cj50
          have R := (r.rt _ (.inl (show 0x10000D88 ∈ fixR by decide))).2.2 y (by unfold Bw at hy'; exact hy'.1) (by unfold Bw at hy'; exact hy'.2)
          exact R.2.2.2.1 _ (km i (by omega) hi c50) hy
        · have P := List.pairwise_iff_getElem.mp (r.ap.sublist (List.take_sublist 22 _))
          have a1 := kw_ix (C := 𝐂) (show 29 ≤ i by omega) hi c50 (hbW M m.tp)
          have a2 := kw_ix (C := 𝐂) (show 29 ≤ j by omega) (by omega) cj50 (hbW M m.tp)
          have ln : ((kws M m.tp).take 22).length = 22 := rfl
          have g : ∀ k u, k < 22 → (kws M m.tp)[k]? = some u → ∃ hk : k < ((kws M m.tp).take 22).length, ((kws M m.tp).take 22)[k] = u := fun k u hk q => by
            refine ⟨by omega, ?_⟩
            rw [List.getElem_take]; exact (List.getElem?_eq_some_iff.mp q).2
          obtain ⟨b1, d1⟩ := g _ _ (by split <;> omega) a1
          obtain ⟨b2, d2⟩ := g _ _ (by split <;> omega) a2
          have := P _ _ b2 b1 (by split <;> split <;> omega)
          rw [d1, d2] at this
          exact this.not hy' hy

/-! ### What memory says when the first root is looked at -/

theorem kw_lt {x : UInt64} (hx : x ∈ kws M tp) : x.toNat + 8 ≤ 2 ^ 64 := (r.kap _ hx).1

omit h r in
theorem hbL (ht : m.tp = tp) {i : Nat} (h1 : 29 ≤ i) (h2 : i < 52) (h3 : i ≠ 50) : (𝐂).ea i ∈ kws M tp := by subst ht; exact kw_mem (C := 𝐂) h1 h2 h3 _

/-- What the machine has in a word of the program's. -/
theorem kw_m {x : UInt64} (hx : x ∈ kws M tp) (hc : x ∉ [(0x10000E00 : UInt64), 0x10000E18, 0x10000E40]) : read64 m.mem x = read64 M x :=
  at_rd h (kw_lt h r hx) (r.own x hx hc)

/-- A byte of the words from the 12th on is none that the entry writes. -/
theorem kw_off {x : UInt64} (hx : x ∈ (kws M tp).drop 11) {y : Nat} (hy : Bw x y) {i : Nat} (hi : i < 40) : ¬ Bw ((𝐂).ea i) y := fun q => by
  by_cases c : i < 29
  · exact ((r.kap x (List.mem_of_mem_drop hx)).2 y hy).2.2 (fr_sb h r c q).1
  · have e := kw_mem11 (C := 𝐂) (show 29 ≤ i by omega) hi (hbW M tp)
    rw [show kwL ⟨(𝐂).rb, (𝐂).cb, (𝐂).cpu, (𝐂).da⟩ (𝐂).z.1 (hbW M tp) = kws M tp by rw [← h.tp]; rfl] at e
    have P := r.ap; rw [← List.take_append_drop 11 (kws M tp)] at P
    exact ((List.pairwise_append.mp P).2.2 _ e _ hx).not q hy

theorem ready_em : Em 𝐂 m.mem ((𝐂).ev m t) (𝐂).M0 := by
  have k : ∀ n, entM m (rcx0 E G m (useW M m.tp) code base a (fun _ => 0)) t n = entM m 𝐂 t n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      show write64 (entM m _ t n) _ _ = write64 (entM m _ t n) _ _
      rw [ih]; rfl
  show Em 𝐂 m.mem _ (entM m (rcx0 E G m (useW M m.tp) code base a (fun _ => 0)) t 40)
  rw [k]
  refine (entM_em (ready_loc h r) 40 (Nat.le_refl _)).eqv fun i _ => ?_
  by_cases c : i < 40
  · simp only [c, if_true]
  · simp only [c, if_false]
    unfold Rcx.ev; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem kw_r {x : UInt64} (hx : x ∈ (kws M tp).drop 11) (hc : x ∉ [(0x10000E00 : UInt64), 0x10000E18, 0x10000E40]) : (𝐂).r x = read64 M x := by
  have hx' := List.mem_of_mem_drop hx
  exact (rd_bytes (kw_lt h r hx') fun y hy => (ready_em h r).fr y fun i hi => kw_off h r hx hy hi).trans (kw_m h r hx' hc)

/-! ### What the collector asks -/

omit h r in
/-- By place in the list. -/
theorem kwM (i : Nat) {x : UInt64} (e : (kws M tp)[i]? = some x) : x ∈ kws M tp := List.mem_of_getElem? e
omit h r in
theorem kwD (i : Nat) {x : UInt64} (e : (kws M tp)[11 + i]? = some x) : x ∈ (kws M tp).drop 11 := List.mem_of_getElem? (i := i) (by rw [List.getElem?_drop]; exact e)

/-- The words that say where the block is. -/
theorem xa_kw (hr : (useW M tp).da ≠ 0) {j : Nat} (hj : j < 4) : ∃ i, (i = 3 ∨ 20 ≤ i) ∧ (kws M tp)[11 + i]? = some ((𝐂).xa j) := by
  obtain rfl := h.tp
  have k : ∀ j, (kws M m.tp)[11 + (20 + j)]? = (thL (useW M m.tp) m.tp)[j]? := fun j => by rw [show 11 + (20 + j) = 31 + j by omega]; exact kw_th j
  unfold thL at k; rw [ite_eq_right hr] at k
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact ⟨20, by omega, (k 0).trans rfl⟩
  · exact ⟨21, by omega, (k 1).trans rfl⟩
  · by_cases c : (useW M m.tp).cpu = 0
    · refine ⟨3, .inl rfl, ?_⟩
      show some (0x10000F08 : UInt64) = some (0x10000F08 + (useW M m.tp).cpu <<< (2 : Nat).toUInt64); rw [c]; rfl
    · exact ⟨23, by omega, (k 3).trans (by rw [ite_eq_right c]; rfl)⟩
  · exact ⟨22, by omega, (k 2).trans rfl⟩
omit h r in
theorem use_1 (hg : readZ M 0x10000FF8 4 = 0) : useW M tp = .one := by unfold useW; exact ite_eq_left hg
/-- The machine sees the gate as the program does. -/
theorem gate_m : readZ m.mem 0x10000FF8 4 = readZ M 0x10000FF8 4 := readZ_agree fun i hi => by
  have := h.heap _ (r.own _ (kwM (M := M) (tp := tp) 13 rfl) (by decide) _ (Bw.of (by decide) (show i < 8 by omega)))
  rwa [UInt64.ofNat_toNat] at this
theorem use_eq : (𝐂).rb = (useW M tp).rb ∧ (𝐂).cb = (useW M tp).cb ∧ (𝐂).cpu = (useW M tp).cpu ∧ (𝐂).da = (useW M tp).da := by obtain rfl := h.tp; exact ⟨rfl, rfl, rfl, rfl⟩
/-- Which thread it is. -/
theorem ready_who : (𝐂).Who m := by
  have k := fun i x (e : (kws M tp)[i]? = some x) (hi : i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 20) => kw_m h r (kwM i e) (r.nc i e hi)
  obtain ⟨u1, u2, u3, u4⟩ := use_eq h r (code := code) (base := base) (t := t)
  rcases r.whB with ⟨g, f, d⟩ | ⟨g, n0, nd, ar⟩
  · refine .inl ⟨⟨(gate_m h r).trans g, (k 14 _ rfl (by decide)).trans f, ?_⟩, (k 11 _ rfl (by decide)).trans d⟩
    rw [u1, use_1 g]
  · have x := fun j (hj : j < 4) => (xa_kw h r (code := code) (base := base) (t := t) nd hj).elim fun i e => k _ _ e.2 (by have := e.1; omega)
    have us : useW M tp = ⟨read64 M (0x10000F08 + read64 M (read64 M (0x1000FFE8 + tp) + 16) <<< (2 : Nat).toUInt64), read64 M (0x1000FFE8 + tp), read64 M (read64 M (0x1000FFE8 + tp) + 16), read64 M 0x10000DA8⟩ := by
      unfold useW; exact ite_eq_right g
    have x0 : (𝐂).xa 0 = 0x1000FFE8 + tp := by rw [← h.tp]; rfl
    have x1 : (𝐂).xa 1 = read64 M (0x1000FFE8 + tp) + 16 := by show (𝐂).cb + 16 = _; rw [u2, us]
    have x2 : (𝐂).xa 2 = 0x10000F08 + read64 M (read64 M (0x1000FFE8 + tp) + 16) <<< (2 : Nat).toUInt64 := by show (0x10000F08 : UInt64) + (𝐂).cpu <<< _ = _; rw [u3, us]
    have x3 : (𝐂).xa 3 = (useW M tp).da + 0x13050 := by show (𝐂).da + _ = _; rw [u4]
    refine .inr ⟨⟨by rw [gate_m h r]; exact g, ?_, ?_, ?_, by rw [u1]; exact n0⟩, ?_, by rw [u4]; exact nd, ?_, (k 22 _ rfl (by decide)).trans r.fc, h.r25, fun j hj => ?_⟩
    · rw [x 0 (by decide), x0, u2, us]
    · rw [x 1 (by decide), x1, u3, us]
    · rw [x 2 (by decide), x2, u1, us]
    · rw [k 11 _ rfl (by decide), u4, us]
    · rw [x 3 (by decide), x3]; exact ar
    · have q : ∃ i, (kws M tp)[11 + i]? = some ((𝐂).xa j) := by
        by_cases c : j < 4
        · exact (xa_kw h r nd c).imp fun _ e => e.2
        · obtain rfl : j = 4 := by omega
          exact ⟨11, rfl⟩
      obtain ⟨i, e⟩ := q
      exact ⟨kw_lt h r (kwM _ e), fun i hi => Ap.of fun y hy => kw_off h r (kwD _ e) hy hi⟩

theorem kw_K {x : UInt64} (hx : x ∈ kws M tp) : (𝐂).Kw x := fun i hi => by
  show ∃ w ∈ kws M m.tp, Bw w _
  rw [h.tp]; exact ⟨x, hx, Bw.of (kw_lt h r hx) hi⟩

theorem sb_out {y : Nat} (hy : SB (𝐂).sp y) : Env.Sb E y := by
  have e := at_sp h (G := G) (M := M) (code := code) (t := t) r.s1
  have := h.low; have := h.top; have := r.s1
  unfold SB at hy; unfold Env.Sb; omega
theorem sb_no {y : Nat} (hy : Env.Sb E y) : ¬ G.H y ∧ ¬ G.In y ∧ ¬ Low y := r.stk y hy.1 (Nat.le_of_lt hy.2)

theorem ready_hx {i : Nat} (hi : i < 40) {y : Nat} (hy : Bw ((𝐂).ea i) y) : ¬ G.H y ∧ ¬ G.In y := by
  by_cases c : i < 29
  · have := sb_no h r (fr_sb h r c hy).1; exact ⟨this.1, this.2.1⟩
  · have := (r.kap _ (hbL h.tp (show 29 ≤ i by omega) (by omega) (by omega))).2 y hy; exact ⟨this.1, this.2.1⟩

theorem ready_entB : EntB 𝐂 m t (𝐂).M0 := by
  have e := at_sp h (G := G) (M := M) (code := code) (t := t) r.s1
  have l := h.top; have l2 := r.s3
  have k := fun i x (e : (kws M tp)[i]? = some x) (hi : i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 20) => kw_m h r (kwM i e) (r.nc i e hi)
  have u := (use_eq h r (code := code) (base := base) (t := t)).1
  refine ⟨ready_loc h r, ready_em h r, ?_, by omega, rfl, rfl, ready_who h r, (k 1 _ rfl (by decide)).trans r.cnt, (k 12 _ rfl (by decide)).trans r.sn,
    ?_, fun q => (at_rd h (by decide) r.d88).trans (r.od (u.symm.trans q)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine UInt64.toNat_inj.mp ?_
    rw [UInt64.toNat_add, on (by omega), show (304 : UInt64).toNat = 304 from rfl]; omega
  · show read64 m.mem (0x10005630 + m.tp) = 0
    rw [h.tp]; exact (k 15 _ rfl (by decide)).trans r.ft
  · rw [u, k 3 _ rfl (by decide)]; exact r.lo
  · rw [u, k 4 _ rfl (by decide)]; exact r.ts
  · rw [u, k 3 _ rfl (by decide), k 16 _ rfl (by decide)]; exact r.hi
  · rw [u, k 4 _ rfl (by decide), k 16 _ rfl (by decide)]; exact r.te
  · rw [u, k 17 _ rfl (by decide)]; exact r.sb
  · rw [at_rdc h (.inl rfl)]; exact r.pb
  · rw [at_rdc h (.inr (.inl rfl))]; exact r.b
  · rw [at_rdc h (.inr (.inr rfl))]; exact r.c

omit r in
theorem ready_ent (r : Ready E G M va tp) : Ent 𝐂 m t := ⟨ready_entB h r.toRdy, fun q => by
  rw [kw_m h r.toRdy (kwM 11 rfl) (r.nc 11 rfl (by decide))]
  rcases r.who with ⟨-, -, d⟩ | ⟨-, -, n1, -⟩
  · exact d
  · exact absurd ((use_eq h r.toRdy (code := code) (base := base) (t := t)).1.symm.trans q) n1⟩

theorem ready_D {c : Nat} (hc : (𝐂).D c) : c % 8 = 0 ∧ c + 8 < 2 ^ 64 ∧ ∀ y, c ≤ y → y < c + 8 → ¬ G.H y ∧ ¬ G.In y ∧ ¬ (𝐂).K y ∧ ¬ SB (𝐂).sp y := by
  have e := at_sp h (G := G) (M := M) (code := code) (t := t) r.s1
  have a := h.al; have l := h.low; have l1 := r.s1; have l2 := r.s2; have l3 := r.s3
  rcases hc with ⟨i, rfl, q⟩ | q
  · have e' : m.sp.toNat - 304 + 304 = m.sp.toNat := e
    refine ⟨by omega, by omega, fun y h1 h2 => ?_⟩
    have s : Env.Sb E y := by unfold Env.Sb; omega
    have n := sb_no h r s
    refine ⟨n.1, n.2.1, fun ⟨w, hw, b⟩ => ?_, fun q => ?_⟩
    · rw [h.tp] at hw; exact ((r.kap w hw).2 y b).2.2 s
    · have q : m.sp.toNat - 304 - 16 ≤ y ∧ y < m.sp.toNat - 304 := q; omega
  · rw [h.tp] at q
    obtain ⟨q1, q2, q3⟩ := r.rt c q
    refine ⟨q1, q2, fun y h1 h2 => ?_⟩
    obtain ⟨a1, a2, a3, a4, -⟩ := q3 y h1 h2
    refine ⟨a1, a2, fun ⟨w, hw, b⟩ => ?_, fun q => a3 (sb_out h r q)⟩
    rw [h.tp] at hw; exact a4 w hw b

omit h in
theorem use_da : (useW M tp).da = read64 M 0x10000DA8 := by
  unfold useW; split
  · rename_i g
    rcases r.whB with ⟨-, -, d⟩ | ⟨n, -⟩
    · exact d.symm
    · exact absurd g n
  · rfl
theorem ready_ar : arW (𝐂).M0 = (useW M tp).da + 0x13080 := by
  unfold arW; rw [show read64 (𝐂).M0 0x10000DA8 = _ from kw_r h r (kwD 0 rfl) (by decide), use_da r]
theorem ready_arK (i : Nat) (hi : i < 16) : (𝐂).K (arW (𝐂).M0 + i.toUInt64).toNat := by
  rw [ready_ar h r]
  by_cases c : i < 8
  · exact kw_K h r (kwM 23 rfl) i c
  · have := kw_K h r (kwM 24 rfl) (t := t) (code := code) (G := G) (i - 8) (by omega)
    rw [UInt64.add_assoc] at this ⊢
    rw [show (0x13080 : UInt64) + i.toUInt64 = 0x13088 + (i - 8).toUInt64 from ?_]
    · exact this
    · have : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem ready_kp {y : Nat} (hy : (𝐂).K y) : ¬ G.H y ∧ ¬ G.In y ∧ ¬ SB (𝐂).sp y := by
  obtain ⟨w, hw, b⟩ := hy
  rw [h.tp] at hw
  obtain ⟨a1, a2, a3⟩ := (r.kap w hw).2 y b
  exact ⟨a1, a2, fun q => a3 (sb_out h r q)⟩

theorem ready_hb : (𝐂).hb = hbW M tp := by
  unfold Rcx.hb hbW
  rw [show (𝐂).z.1 = tp from h.tp, kw_r h r (kwD 16 rfl) (show (268438880 : UInt64) ∉ _ by decide)]

/-- Threads have been started: the thread table is somewhere. -/
theorem thr_da (n : (𝐂).Thr (𝐂).M0) : (useW M tp).da ≠ 0 := by
  rcases r.whB with ⟨g, -⟩ | ⟨-, -, n1, -⟩
  · refine absurd ?_ n.gate
    exact (readZ_agree fun i hi => (ready_em h r).fr _ fun k hk => kw_off h r (kwD 2 rfl) (Bw.of (a := 0x10000FF8) (by decide) (show i < 8 by omega)) hk).trans ((gate_m h r).trans g)
  · exact n1

theorem ready_all (F : (𝐂).Fits) : (𝐂).All := by
  have e := at_sp h (G := G) (M := M) (code := code) (t := t) r.s1
  have a := h.al; have l := h.low; have l0 := h.top; have l1 := r.s1; have l2 := r.s2; have l3 := r.s3
  have ht : (𝐂).z.1 = tp := h.tp
  have EN := ready_entB h r (code := code) (t := t)
  have R := fun i x (e : (kws M tp)[11 + i]? = some x) (hi : 11 + i ≠ 18 ∧ 11 + i ≠ 19 ∧ 11 + i ≠ 20) => kw_r h r (t := t) (code := code) (kwD i e) (r.nc _ e hi)
  have u := use_eq h r (code := code) (base := base) (t := t)
  have st : (𝐂).st = m.sp.toNat - 304 := by
    unfold Rcx.st Rcx.stw; rw [u.1, R 14 _ rfl (by decide), r.s0]; rfl
  have xw : (𝐂).xw = (rootsAt M tp).xw := by
    unfold Rcx.xw; rw [ht, R 15 _ rfl (by decide)]; rfl
  have hb := ready_hb h r (code := code) (t := t)
  have hw : (𝐂).hw = (rootsAt M tp).hw := by unfold Rcx.hw; rw [hb, R 17 _ rfl (by decide)]; rfl
  have hs : (𝐂).hs = (rootsAt M tp).hs := by unfold Rcx.hs; rw [hb, R 18 _ rfl (by decide)]; rfl
  have hn : (𝐂).hn = (rootsAt M tp).hn := by unfold Rcx.hn; rw [hw, hb]; rfl
  refine ⟨⟨⟨r.ok, ?_, ⟨?_, ?_, fun y hy => sb_no h r (sb_out h r hy), fun i hi => (ready_kp h r (ready_arK h r i hi)).2.2⟩, fun y hy => ready_kp h r hy, fun c hc => ?_,
    kw_K h r (kwM 11 rfl), .inl (kw_K h r (kwM 22 rfl)), ready_arK h r, F.lv, fun _ _ => Oth.nwn id, fun _ _ _ => Oth.nwn id, fun _ _ => Oth.nwn id, fun _ _ => id, fun _ _ _ _ => id, fun _ _ _ _ _ _ _ => id⟩, EN.who.lk (ready_loc h r) (ready_em h r), fun i hi => kw_K h r (kwM 13 rfl) i (by omega), kw_K h r (kwM 14 rfl), fun n j hj => ?_, ?_, .inr ⟨?_, id⟩, ?_, ?_, ?_, ?_,
    kw_K h r (kwM 30 rfl), fun q => (R 19 _ rfl (by decide)).trans (r.old (u.1.symm.trans q)), fun c q => ⟨.inr (.inl q), id⟩⟩, ?_, fun _ => id, fun c => ?_⟩
  · refine F.wf (EN.wf r.ok (fun i hi y hy => ready_hx h r hi hy) ?_)
    show Kept G m.mem (m.reg 24).toNat
    rw [h.r24]; exact r.kept.mach r.ok r.mine h.heap
  · omega
  · omega
  · obtain ⟨a1, a2, a3⟩ := ready_D h r hc
    exact ⟨a1, a2, fun i hi => a3 _ (by omega) (by omega)⟩
  · exact (xa_kw h r (thr_da h r n) (Nat.lt_succ_of_lt hj)).elim fun _ e => kw_K h r (kwM _ e.2)
  · rw [u.1]; exact kw_K h r (kwM 25 rfl)
  · refine .inl ⟨2, ?_, ?_⟩
    · have := ea_fr' (C := 𝐂) (by omega) (show 28 < 29 by decide); exact this
    · have := ea_fr' (C := 𝐂) (by omega) (show 28 < 29 by decide)
      have := this.trans (show _ = (𝐂).sp + 16 from rfl)
      show ((𝐂).ea 28).toNat < E.hi; omega
  · rw [ht]; exact kw_K h r (kwM 26 rfl)
  · exact fun _ => kw_K h r (kwM 27 rfl)
  · rw [hb]; exact fun _ => kw_K h r (kwM 28 rfl)
  · rw [hb]; exact fun _ => kw_K h r (kwM 29 rfl)
  · exact (ready_em h r).v 28 (by decide)
  · have e1 : (𝐂).RS c ↔ ∃ i, c = m.sp.toNat - 304 + 8 * i ∧ c < E.hi := by unfold Rcx.RS; rw [st]; exact Iff.rfl
    have e2 : (𝐂).RX c ↔ (rootsAt M tp).RX c := by unfold Rcx.RX Rcx.xn; rw [xw, ht]; exact Iff.rfl
    have e3 : (𝐂).RB c ↔ (rootsAt M tp).RB c := by unfold Rcx.RB; rw [hn, hs]
    rw [e1, e2, e3]
    show (_ ∨ Rw M m.tp c) ↔ _
    rw [h.tp]; exact Iff.rfl

theorem ready_fin : (𝐂).Fin := by
  have R := fun i x (e : (kws M tp)[11 + i]? = some x) (hi : 11 + i ≠ 18 ∧ 11 + i ≠ 19 ∧ 11 + i ≠ 20) => kw_r h r (t := t) (code := code) (kwD i e) (r.nc _ e hi)
  have u := use_eq h r (code := code) (base := base) (t := t)
  have V := (ready_em h r (code := code) (t := t)).v
  refine ⟨ready_loc h r, fun i hi y hy => ?_, fun i h1 h2 h3 => kw_K h r (hbL h.tp h1 h2 h3), V 30 (by decide), fun q1 => ?_, fun q1 => ?_, ?_, r.sz, r.te64, r.cv, r.b7⟩
  · by_cases c : i < 29
    · exact (sb_no h r (fr_sb h r c hy).1).2.1
    · by_cases c' : i = 50
      · subst c'; exact ((r.rt _ (.inl (show 0x10000D88 ∈ fixR by decide))).2.2 y (by unfold Bw at hy; exact hy.1) (by unfold Bw at hy; exact hy.2)).2.1
      · exact ((r.kap _ (hbL h.tp (show 29 ≤ i by omega) hi c')).2 y hy).2.1
  · exact (V 50 (by decide)).trans ((at_rd h (by decide) r.d88).trans (r.od (u.1.symm.trans q1)))
  · rw [R 10 _ rfl (by decide)]; exact (r.c88 (u.1.symm.trans q1)).1
  · have v : (𝐂).r 0x10000E40 = read64 m.mem 0x10000E40 := V 49 (by decide)
    rw [v, at_rdc h (.inr (.inr rfl))]; exact r.c

theorem ready_pg : (𝐂).Pg := by
  have e := at_sp h (G := G) (M := M) (code := code) (t := t) r.s1
  have l := h.low; have l0 := h.top; have l3 := r.s3
  refine ⟨fun i hi => ⟨.inl ?_, id⟩, r.al⟩
  have q := ea_fr' (C := 𝐂) (by omega) (show i < 29 by omega)
  rw [ite_eq_right (by omega)] at q
  rw [q]
  have e' : (𝐂).sp = m.sp.toNat - 304 := rfl
  split
  · exact ⟨8 + i, by omega, by omega⟩
  · exact ⟨9 + i, by omega, by omega⟩

omit r in
include h in
/-- There is room: the spaces are of one size, and there is no lock arena. -/
theorem Ready.fits (r : Ready E G M va tp) : (𝐂).Fits := .all (by
  show ((m.reg 24).toNat - G.lo) + (G.lb - G.la) ≤ G.te - G.ts
  have := r.sz; have := r.la; have := r.kept.wf.hi; rw [h.r24]; omega) r.lv

omit r in
/-- **At a call the program has made ready, the collector runs.** -/
theorem ready_at (r : Ready E G M va tp) (hc : CollAt code base a) : (𝐂).At code base G m t := by
  obtain ⟨c1, c2, c3, c4⟩ := hc.all 𝐂 rfl rfl rfl
  have A := ready_all h r.toRdy (code := code) (t := t) (r.fits h)
  have F := ready_fin h r.toRdy (code := code) (t := t)
  refine ⟨rfl, rfl, rfl, ready_ent h r, A, ⟨?_, fun i hi => ?_⟩, F, ready_pg h r.toRdy, c1, c2, c3, Nat.le_add_left _ _, c4, ?_⟩
  · rw [show read64 (𝐂).M0 0x10000FC8 = _ from kw_r h r.toRdy (kwD 11 rfl) (by decide), r.fc]; exact r.la
  · have := ready_kp h r.toRdy (ready_arK (code := code) (t := t) h r.toRdy i hi); exact ⟨this.1, this.2.1⟩
  · rw [h.pc]; show a = UInt64.ofNat (a.toNat + 4 - 4); rw [Nat.add_sub_cancel, UInt64.ofNat_toNat]

/-! ### What it does -/

omit h r in
/-- Neither an address in the stack nor one in the code is a pointer. -/
theorem no_ptr (ho : G.Ok) (hs : ∀ y, E.lo ≤ y + 352 → y ≤ E.hi → ¬ G.H y ∧ ¬ G.In y ∧ ¬ Low y) {N : Nat → UInt8} {w : UInt64} (hw : (E.lo ≤ w.toNat ∧ w.toNat ≤ E.hi) ∨ w.toNat % 4 = 0) (x : Nat) (k : Bool) :
    ¬ Isp G N w x k := fun q => by
  have e := q.eq; have a := q.al; have s := q.src
  have tk : tg k = 1 ∨ tg k = 9 := by cases k <;> simp [tg]
  rcases hw with hw | hw
  · refine (hs w.toNat (by omega) hw.2).1 ?_
    have al := ho.al
    unfold Geo.F at s; unfold Geo.H; omega
  · omega

/-- What the collection did, as a run is told of it. -/
def gcM (m' : A64proof.A) (ρ : UInt64 → UInt64) (N1 N2 : Nat → UInt8) : Gc := ⟨ρ, m'.mem, m'.reg 24, m'.reg 25, N1, N2, fun _ _ _ => False, False, none, False, False⟩

theorem did_of (he : E.Ok) (hc : CollAt code base a) {m' : A64proof.A} {ρ : UInt64 → UInt64} {q : Nat → Nat} {p : Nat} (S : Swept 𝐂 m m' ρ q p) {N1 N2 : Nat → UInt8} {l : List KEv} :
    (gcM m' ρ N1 N2).Did E m l m' (⟨clkCall false, N2⟩ :: ⟨clkCall false, N1⟩ :: l) := by
  have e := at_sp h (G := G) (M := M) (code := code) (t := t) r.s1
  have a8 := h.al; have lo := h.low; have l0 := h.top; have l1 := r.s1; have l2 := r.s2; have l3 := r.s3
  have b4 := hc.base4
  have cod : ∀ {w : UInt64} {b : Nat}, w.toNat = base + 4 * b → ρ w = w := fun e => S.mv.non _ (no_ptr r.ok r.stk (.inr (by omega)))
  refine ⟨?_, S.fx, ⟨fun i h1 h2 h3 h4 => ?_, S.sp, fun x hx => ?_⟩, N1, N2, rfl, fun x _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨b, hb⟩ := h.r30; exact S.pc.trans (cod hb)
  · show _ = if i = 18 ∨ i = 28 then m.reg i else if i = 24 then m'.reg 24 else if i = 25 then m'.reg 25 else ρ (m.reg i)
    by_cases c : i = 18
    · subst c; exact S.x18
    by_cases c1 : i = 28
    · subst c1
      obtain ⟨b, hb⟩ := hc.at_
      exact (S.reg 27 (by decide)).trans (cod (by show (m.reg 28).toNat = _; rw [h.r28]; exact hb))
    rw [ite_eq_right (by omega)]
    by_cases c2 : i = 24
    · subst c2; rfl
    by_cases c3 : i = 25
    · subst c3; rfl
    rw [ite_eq_right c2, ite_eq_right c3]
    have : ∃ j, j < 28 ∧ frO.getD j 0 = i := (by decide : ∀ i, i < 31 → i ≠ 18 → i ≠ 24 → i ≠ 25 → ∃ j, j < 28 ∧ frO.getD j 0 = i) i h4 c c2 c3
    obtain ⟨j, hj, rfl⟩ := this
    exact S.reg j hj
  · by_cases st : E.lo ≤ x.toNat ∧ x.toNat < E.hi
    · rcases hx with hx | hx | hx
      · -- a word of the stack
        have hx : m.sp.toNat ≤ x.toNat ∧ x.toNat < E.hi := hx
        rw [Gc.mach_in st.1 st.2]
        have q8 : m.sp.toNat + 8 * ((x.toNat - m.sp.toNat) / 8) + 8 ≤ E.hi := by omega
        generalize hc : m.sp.toNat + 8 * ((x.toNat - m.sp.toNat) / 8) = c at q8
        have oc : (UInt64.ofNat c).toNat = c := on (by omega)
        have B : Bw (UInt64.ofNat c) x.toNat := by unfold Bw; rw [oc]; omega
        have pd : (𝐂).Pd c := by
          refine ⟨.inl ⟨38 + (x.toNat - m.sp.toNat) / 8, by omega, by omega⟩, fun i hi q => ?_, id⟩
          have b : Bw ((𝐂).ea i) c := by unfold Bw; omega
          by_cases c : i < 29
          · have := (fr_sb h r c b).2; omega
          · exact ((r.kap _ (hbL h.tp (show 29 ≤ i by omega) (by omega) (by omega))).2 _ b).2.2 (by unfold Env.Sb; omega)
        unfold stkM; rw [hc, ite_eq_left ⟨by omega, q8⟩]
        show _ = write64 m.mem _ (ρ _) _
        rw [← S.rt c pd]; exact word_byte (by omega) B
      · exact absurd hx.1 (by omega)
      · have := he.apart x (he.fixT hx); omega
    · rcases hx with hx | hx | hx
      · have hx : m.sp.toNat ≤ x.toNat ∧ x.toNat < E.hi := hx
        omega
      · show (gcM m' ρ N1 N2).mem x.toNat = _; exact (Gc.mach_O hx).symm
      · rw [Gc.mach_T he (he.fixT hx)]
        obtain ⟨f1, f2, f3, f4⟩ := r.fix x hx
        refine S.rest _ f1 f2 (fun q => f3 (sb_out h r q)) (fun c hc q => ?_) fun i hi b => ?_
        · rcases hc with ⟨i, rfl, hc⟩ | hc
          · refine f3 ?_
            have e' : m.sp.toNat - 304 + 304 = m.sp.toNat := e
            unfold Env.Sb; omega
          · rw [h.tp] at hc
            exact ((r.rt c hc).2.2 _ q.1 q.2).2.2.2.2 x rfl hx
        · by_cases c : i < 29
          · exact f3 (fr_sb h r c b).1
          · have e := kw_mem11 (C := 𝐂) (show 29 ≤ i by omega) hi (hbW M tp)
            rw [show kwL ⟨(𝐂).rb, (𝐂).cb, (𝐂).cpu, (𝐂).da⟩ (𝐂).z.1 (hbW M tp) = kws M tp by rw [← h.tp]; rfl] at e
            exact f4 _ e b
end
end A64proof.Gcr
