import Mvmproof.Proofs.CoSum
import Mvmproof.Proofs.CollMark

/-!
# What the coroutine code finds in memory

`GI`: the facts about memory every one of its functions rests on and none changes.  Threads are armed; the globals
cache has the cells of `*co-ctl*` and `*co-value*`; the running computation is the main one, with or without a
binding stack, or a coroutine, and binds neither global.  `W` is what the code writes.
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof

/-- The keys of `*co-ctl*` and `*co-value*`. -/
def kc : UInt64 := 354152202
def kv : UInt64 := 512458890

/-- `n` bytes at `a` that hold `v`: the program's, not the calling convention's, and not in `W`. -/
def Wd (E : Env) (W : UInt64 → Prop) (fs : UInt64) (M : Nat → UInt8) (a : UInt64) (n : Nat) (v : UInt64) : Prop :=
  (∀ i : Nat, i < n → E.O (a + i.toUInt64) ∧ ¬ CcW fs (a + i.toUInt64) ∧ ¬ W (a + i.toUInt64)) ∧ readZ M a n = v

/-- Objects, by their addresses: the conses (`true`) and the others. -/
abbrev Obj := Bool → UInt64 → Prop

/-- What does not change while one computation runs: who it is (0: main without a binding stack, 1: main with one,
2: a coroutine), the globals cache, the two cells, a coroutine's filter; and `ob`, objects that are marked, among them each that the code here goes to. -/
structure Gp where
  md : Nat
  cv : UInt64
  c1 : UInt64
  c2 : UInt64
  wf : UInt64 := 0
  ob : Obj

/-- What does not change at all: the control page's word `c` (`*co-ctl*`) and the thread page's word. -/
structure Gc where
  c : UInt64
  pg : UInt64
  /-- the base of the coroutines' windows, and the stack tops (by a coroutine's word) -/
  win : UInt64
  top : UInt64 → UInt64
  /-- the bytes objects live in, now or after a collection -/
  hb : UInt64 → Prop
  /-- the collector's two bitmaps -/
  bm : Gcp.Bm

/-- A computation's window delta, as a word: 0 for the main one. -/
def Gc.dlt (G : Gc) (w : UInt64) : UInt64 := if w = 0 then 0 else shlW G.win 1 + mulW w 65536 - 536870912

section
variable (E : Env) (gc : Bool) (W : UInt64 → Prop) (G : Gc) (p : Gp) (o : Obj) (fs : UInt64) (M : Nat → UInt8)

/-- The main computation: its window's own segment base is 0; no binding stack, or the fixed one with nothing in it for
the two globals. -/
def GMain : Prop := Wd E W fs M (fs + 268438576) 8 0 ∧
  (p.md = 0 ∧ Wd E W fs M 268438880 8 0 ∨
   p.md = 1 ∧ (∃ v, v ≠ 0 ∧ Wd E W fs M 268438880 8 v) ∧ Wd E W fs M 268588933 1 0 ∧ Wd E W fs M 268587077 1 0)

/-- A coroutine: its window's own segment base; its binding stack's block, whose filter has nothing for the two. -/
structure GCo : Prop where
  md : p.md = 2
  lo : 2 ^ 32 ≤ fs.toNat
  hi : fs.toNat < 2 ^ 47
  self : Wd E W fs M (fs + 268438576) 8 fs
  ext : ∃ v, v ≠ 0 ∧ Wd E W fs M (fs + 268438624) 8 v
  wide : Wd E W fs M (fs + 268438640) 8 p.wf
  wf : p.wf.toNat % 2 = 0 ∧ 0 < p.wf.toNat ∧ p.wf.toNat < 2 ^ 48
  f1 : Wd E W fs M (shrW ((kc &&& 8190) + p.wf) 1) 1 0
  f2 : Wd E W fs M (shrW ((kv &&& 8190) + p.wf) 1) 1 0

/-- A cell of the globals cache. -/
structure Cell (off k c : UInt64) : Prop where
  at_ : Wd E W fs M (p.cv + off) 8 c
  nn : c ≠ nilWord
  tag : c &&& 15 = 1
  car : Wd E W fs M (c - 1) 8 k
  hp : p.ob true (c - 1)

/-- A cons whose CAR (CDR) holds `v`. -/
structure Car (a v : UInt64) : Prop where
  nn : a ≠ nilWord
  tag : a &&& 15 = 1
  at_ : Wd E W fs M (a - 1) 8 v
  hp : o true (a - 1)
structure Cdr (a v : UInt64) : Prop where
  nn : a ≠ nilWord
  tag : a &&& 15 = 1
  at_ : Wd E W fs M (a + 7) 8 v
  hp : o true (a - 1)

/-- A bucket of the globals table from `cur` on, `*co-value*`'s cell `c` in it. -/
inductive Chain (c : UInt64) : UInt64 → Prop
  | hit {cur} : Car E W o fs M cur c → Chain c cur
  | next {cur e k d} : Car E W o fs M cur e → Car E W o fs M e k → k ≠ kv → Cdr E W o fs M cur d → Chain c d → Chain c cur

/-- What `%ht-hash` makes of `*co-value*`'s key, before the mask. -/
def kvMix : UInt64 := 513086848

/-- The globals table: a list whose seventh CDR's CAR's CAR is the vector of buckets; the bucket of `*co-value*`.  And nobody holds
the stop flag. -/
structure Tab (c : UInt64) : Prop where
  way : ∃ ht d0 d1 d2 d3 d4 d5 h v L b, Wd E W fs M 268435584 8 ht ∧ Cdr E W o fs M ht d0 ∧ Cdr E W o fs M d0 d1 ∧ Cdr E W o fs M d1 d2 ∧ Cdr E W o fs M d2 d3 ∧ Cdr E W o fs M d3 d4 ∧
    Cdr E W o fs M d4 d5 ∧ Car E W o fs M d5 h ∧ Car E W o fs M h v ∧ isObj v nilWord = true ∧ v ≠ nilWord ∧ v.toNat % 2 = 1 ∧ Wd E W fs M (v - 9) 8 L ∧
    0 < L.toNat / 256 ∧ L.toNat / 256 < 2 ^ 48 ∧ Wd E W fs M (v + shlW (kvMix &&& (shlW (shrW L 8) 1 - 2)) 2 + 7) 8 b ∧ Chain E W o fs M c b ∧ L &&& 255 = 50 ∧ o false (v - 9)
  stop : Wd E W fs M stopFlag 8 0

structure GI : Prop where
  arm : ∃ v, v ≠ 0 ∧ Wd E W fs M 268438968 4 v
  cv : Wd E W fs M 268439456 8 p.cv
  obj : isObj p.cv nilWord = true ∧ p.cv.toNat % 2 = 1
  len : ∃ L, Wd E W fs M (p.cv - 9) 8 L ∧ 872 < (shlW (shrW L 8) 1).toNat ∧ (shlW (shrW L 8) 1).toNat < 2 ^ 63 ∧ L &&& 255 = 50 ∧ p.ob false (p.cv - 9)
  s1 : Cell E W p fs M 3471 kc p.c1
  v1 : Wd E W fs M (p.c1 + 7) 8 G.c
  s2 : Cell E W p fs M 3495 kv p.c2
  v2 : ∀ i : Nat, i < 8 → W (p.c2 + 7 + i.toUInt64)
  me : GMain E W p fs M ∨ GCo E W p fs M
  w : ∀ y, W y → E.O y ∧ ¬ CcW fs y ∧ (gc = true → ∀ c ∈ cfgWords, 8 ≤ (y - c).toNat)
  st : gc = true → ∀ M' : Nat → UInt8, (∀ y : UInt64, E.O y → ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) → ∀ v,
    CardIn E.G M' (p.c2 + 7) ∧ Guarded E M' fs (guardLets M' fs p.c2 v = true)
  ctl : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48
  on : Wd E W fs M (shrW G.c 1) 8 1
  tab : Tab E W p.ob fs M p.c2
  win : Wd E W fs M (shrW (G.c + 64) 1) 8 G.win ∧ 2 ^ 32 ≤ G.win.toNat ∧ G.win.toNat < 2 ^ 46
  top : ∀ x : UInt64, x.toNat % 2 = 0 → x.toNat < 128 → Wd E W fs M (shrW (G.c + (mulW x 16 + 18432)) 1) 8 (G.top x) ∧ (G.top x).toNat < 2 ^ 48
  pg : Wd E W fs M 268438952 8 (shrW G.pg 1) ∧ G.pg.toNat % 2 = 0 ∧ 0 < G.pg.toNat ∧ G.pg.toNat < 2 ^ 48
end

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {o : Obj} {fs : UInt64} {M : Nat → UInt8} {P : Prog}

theorem Wd.rd {a : UInt64} {n : Nat} {v : UInt64} (h : Wd E W fs M a n v) : ∀ i : Nat, i < n → E.O (a + i.toUInt64) ∧ ¬ CcW fs (a + i.toUInt64) :=
  fun i hi => ⟨(h.1 i hi).1, (h.1 i hi).2.1⟩
theorem Wd.eq {a : UInt64} {n : Nat} {v : UInt64} (h : Wd E W fs M a n v) : readZ M a n = v := h.2

/-- The invariant is of the bytes the code does not write. -/
theorem Wd.keepO {M' : Nat → UInt8} (hM : ∀ y : UInt64, E.O y → ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) {a : UInt64} {n : Nat} {v : UInt64}
    (h : Wd E W fs M a n v) : Wd E W fs M' a n v :=
  ⟨h.1, (readZ_congr fun i hi => hM _ (h.1 i hi).1 (h.1 i hi).2.1 (h.1 i hi).2.2).trans h.2⟩
theorem Wd.keep {M' : Nat → UInt8} (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) {a : UInt64} {n : Nat} {v : UInt64}
    (h : Wd E W fs M a n v) : Wd E W fs M' a n v := h.keepO fun y _ => hM y

theorem GI.keepO {M' : Nat → UInt8} (hM : ∀ y : UInt64, E.O y → ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) (h : GI E gc W G p fs M) : GI E gc W G p fs M' := by
  have k : ∀ {a n v}, Wd E W fs M a n v → Wd E W fs M' a n v := fun h => h.keepO hM
  have kc : ∀ {o k' c}, Cell E W p fs M o k' c → Cell E W p fs M' o k' c := fun h => ⟨k h.at_, h.nn, h.tag, k h.car, h.hp⟩
  have ka : ∀ {a v}, Car E W p.ob fs M a v → Car E W p.ob fs M' a v := fun h => ⟨h.nn, h.tag, k h.at_, h.hp⟩
  have kd : ∀ {a v}, Cdr E W p.ob fs M a v → Cdr E W p.ob fs M' a v := fun h => ⟨h.nn, h.tag, k h.at_, h.hp⟩
  have kh : ∀ {c b}, Chain E W p.ob fs M c b → Chain E W p.ob fs M' c b := fun h => by
    induction h with
    | hit a => exact .hit (ka a)
    | next a b n d _ ih => exact .next (ka a) (ka b) n (kd d) ih
  have kt : Tab E W p.ob fs M' p.c2 := by
    obtain ⟨⟨ht, d0, d1, d2, d3, d4, d5, h, v, L, b, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩, st⟩ := h.tab
    exact ⟨⟨ht, d0, d1, d2, d3, d4, d5, h, v, L, b, k a0, kd a1, kd a2, kd a3, kd a4, kd a5, kd a6, ka a7, ka a8, a9, a10, a11, k a12, a13, a14, k a15, kh a16.1, a16.2⟩, k st⟩
  refine ⟨h.arm.imp fun v h => ⟨h.1, k h.2⟩, k h.cv, h.obj, h.len.imp fun _ h => ⟨k h.1, h.2⟩, kc h.s1, k h.v1, kc h.s2, h.v2, ?_, h.w,
    fun g M'' h'' => h.st g M'' fun y h0 h1 h2 => (h'' y h0 h1 h2).trans (hM y h0 h1 h2), h.ctl,
    k h.on, kt, ⟨k h.win.1, h.win.2⟩, fun x a b => ⟨k (h.top x a b).1, (h.top x a b).2⟩, k h.pg.1, h.pg.2⟩
  rcases h.me with ⟨h1, h2⟩ | h1
  · refine .inl ⟨k h1, ?_⟩
    rcases h2 with ⟨a, b⟩ | ⟨a, ⟨v, b, c⟩, d, e⟩
    · exact .inl ⟨a, k b⟩
    · exact .inr ⟨a, ⟨v, b, k c⟩, k d, k e⟩
  · exact .inr ⟨h1.md, h1.lo, h1.hi, k h1.self, h1.ext.imp fun _ h => ⟨h.1, k h.2⟩, k h1.wide, h1.wf, k h1.f1, k h1.f2⟩
theorem GI.keep {M' : Nat → UInt8} (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) (h : GI E gc W G p fs M) : GI E gc W G p fs M' :=
  h.keepO fun y _ => hM y

/-- The two halves of a word. -/
theorem Wd.half {a v : UInt64} (h : Wd E W fs M a 8 v) : (∀ i : Nat, i < 4 → E.O (a + i.toUInt64) ∧ ¬ CcW fs (a + i.toUInt64)) ∧
    (∀ i : Nat, i < 4 → E.O (a + 4 + i.toUInt64) ∧ ¬ CcW fs (a + 4 + i.toUInt64)) ∧
    (readZ M a 4).toNat = v.toNat % 4294967296 ∧ (readZ M (a + 4) 4).toNat = v.toNat / 4294967296 := by
  obtain ⟨h1, h2⟩ := rd_lo (p := fun a => E.O a ∧ ¬ CcW fs a) h.rd
  have h3 := readZ_44 M a
  have h4 := readZ4_lt M a
  rw [h.eq] at h3
  exact ⟨h1, h2, by omega, by omega⟩

theorem cmp_ne {a b : UInt64} (h : a.toNat ≠ b.toNat) : (!(CC.cmp a b).eq) = true := by
  rw [CC.cmp_eq]; have : a ≠ b := fun e => h (e ▸ rfl)
  simp [this]
theorem cmp_f {a b : UInt64} (h : a.toNat ≠ b.toNat) : (CC.cmp a b).eq = false := by have := cmp_ne h; revert this; cases (CC.cmp a b).eq <;> simp
theorem cmp_t {a b : UInt64} (h : a.toNat = b.toNat) : (CC.cmp a b).eq = true := by rw [CC.cmp_eq, u64_eq h]; simp
theorem cmp_lt' {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) : (CC.cmp a b).lt = decide (a.toNat < b.toNat) := by
  have h1 := ival_eq a; have h2 := ival_eq b
  rw [if_pos ha] at h1; rw [if_pos hb] at h2
  show decide (ival a < ival b) = _
  rw [h1, h2]; simp
theorem cmp_lt {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) (h : a.toNat < b.toNat) : (CC.cmp a b).lt = true := by
  rw [cmp_lt' ha hb]; exact decide_eq_true h
theorem cmp_ge {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) (h : b.toNat ≤ a.toNat) : (CC.cmp a b).lt = false := by
  rw [cmp_lt' ha hb]; exact decide_eq_false (by omega)

/-- The percpu words: they are on, and this is CPU 0 (`g`: the GS base). -/
def GCpu (E : Env) (W : UInt64 → Prop) (fs : UInt64) (M : Nat → UInt8) (g : UInt64) : Prop :=
  (∃ v, v ≠ 0 ∧ Wd E W fs M 268439544 4 v) ∧ Wd E W fs M (g + 16) 8 0

/-- Region 0 is the active one, and the allocation pointer `a` is inside it. -/
def GReg (E : Env) (W : UInt64 → Prop) (fs : UInt64) (M : Nat → UInt8) (a : UInt64) : Prop :=
  Wd E W fs M 268439304 8 0 ∧ ∃ f s, Wd E W fs M 268435520 8 f ∧ Wd E W fs M 268435536 8 s ∧
    f.toNat ≤ a.toNat ∧ a.toNat < f.toNat + s.toNat ∧ f.toNat + s.toNat < 2 ^ 61

/-- What every summary here is about.  Variables: 20 `*co-ctl*`, 21 and 22 the cells of the two globals, 23 the thread
page's word, 24 the windows' base.  Functions: 0 a computation's window delta, 1 its stack top.  Facts: 0 `GI`; 1 the eight bytes at the word are the code's to write; 2 `GCpu`; 3 `GReg`; 4 a coroutine runs;
5 the key of one of the two globals. -/
def Lam (E : Env) (gc : Bool) (W : UInt64 → Prop) (G : Gc) (p : Gp) : Amb where
  I := fun i fs M a => match i with
    | 0 => GI E gc W G p fs M
    | 1 => ∀ i : Nat, i < 8 → W (a + i.toUInt64)
    | 2 => GCpu E W fs M a
    | 3 => GReg E W fs M a
    | 4 => GCo E W p fs M
    | _ => a = kc ∨ a = kv
  X := fun i => if i = 20 then G.c else if i = 21 then p.c1 else if i = 22 then p.c2 else if i = 23 then G.pg else if i = 24 then shlW G.win 1 else 0
  F := fun i w => if i = 0 then G.dlt w else shlW (G.top w) 1

/-- `t` is a fixnum word not below 0 and under 2^48. -/
def isSm (t : T) : List C := [.eq (.and t (.k 1)) (.k 0), .eq (.shr t 48) (.k 0)]
theorem isSm_iff {ρ : Val} {t : T} : (∀ c ∈ isSm t, c.holds ρ E gc fs) ↔ (t.w ρ).toNat % 2 = 0 ∧ (t.w ρ).toNat < 2 ^ 48 := by
  have e1 : (T.and t (.k 1)).w ρ = t.w ρ &&& 1 := rfl
  have e2 : (T.shr t 48).w ρ = shrW (t.w ρ) 48 := rfl
  have e3 : (T.k 0).w ρ = 0 := rfl
  simp only [isSm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, e1, e2, e3]
  constructor
  · rintro ⟨h1, h2⟩
    have h1 := congrArg UInt64.toNat h1; have h2 := congrArg UInt64.toNat h2
    rw [nt_even] at h1; rw [nt_shr (by decide)] at h2
    simp only [UInt64.reduceToNat] at h1 h2
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨u64_eq (by rw [nt_even, h1]; rfl), u64_eq (by rw [nt_shr (by decide)]; simp only [UInt64.reduceToNat]; omega)⟩

/-- The address `x` bytes into the control page. -/
def adr (x : T) : T := .shr (.add (.x 20) x) 1

/-- `(%co-get x)` -/
def coGetS : Summ where
  n := 1
  res := .shl (.ld (.mem 0) (adr (.x 0)) 8) 1
  cs := .inv 0 (.mem 0) (.k 0) :: .rd (adr (.x 0)) 8 :: isSm (.x 0) ++ [.eq (.shr (.ld (.mem 0) (adr (.x 0)) 8) 62) (.k 0)]
  need := 2000
end

end Mvmproof.Co
