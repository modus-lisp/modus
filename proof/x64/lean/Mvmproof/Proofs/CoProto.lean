import Mvmproof.Proofs.CoTab
import Mvmproof.Proofs.Obs
import Mvmproof.Proofs.Proto

/-!
# Coroutines keep the protocol

`coP` is the protocol of `Proto.lean` for coroutines: the save areas are the control page's, a computation can be entered when
its state word says made or run, and what memory must be is `GA` for everyone, `cur` the one entered, and a value in flight.
`transfer_keeps`: a call of `coroutine-transfer` leaves as the protocol wants, and when it is entered again it returns the value.
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof

variable {ι : Type} [DecidableEq ι]

/-- What a collection changes of where things are: the globals cache, the cells of `*co-ctl*` and `*co-value*`, where new objects go: from `h0` up to `h1`; the objects `ob` known then, all of them marked; and where objects are, `d`. -/
structure Ep where
  cv : UInt64
  c1 : UInt64
  c2 : UInt64
  vf : UInt64
  h0 : Nat
  h1 : Nat
  ob : Obj
  d : Gcp.Dm

/-- The computations: where their stacks and windows are, their ids, what each is (`md`, `wf`: as in `Gp`), the words a switch writes and the binding stacks (`V0`);
`Bz j` are the bytes of the words that say where `j`'s binding stack is and how deep, and `Bd j` what is so of them whenever the collector may look; `Q`, what the program itself wants of memory when `j` is entered and the allocation pointer is `va`; `Ch`, the bytes where no objects live and the collector may write; `Full`, what is known when a run ends because an
object finds no room after a collection either; `Cg`, what the collector's own words are when objects are where `d` says; and `e`, how things are since the last collection. -/
structure Sys (ι : Type) where
  Y : Lay ι
  gc : Bool
  G : Gc
  gs : UInt64
  id : ι → UInt64
  md : ι → Nat
  wf : ι → UInt64
  V0 : UInt64 → Prop
  Bz : ι → UInt64 → Prop
  Bd : ι → (Nat → UInt8) → Prop
  Q : Ep → ι → (Nat → UInt8) → UInt64 → Prop
  Ch : UInt64 → Prop
  Full : (Nat → Ans) → Prop
  Cg : Gcp.Dm → (Nat → UInt8) → Prop
  e : Ep

/-- The same, with `e` after a collection. -/
@[reducible] def Sys.at (S : Sys ι) (e : Ep) : Sys ι := { S with e := e }

variable (S : Sys ι)

/-- The objects that are marked in `M`. -/
@[reducible] def Sys.Mk (M : Nat → UInt8) : Obj := Gcp.mkO S.gc S.G.hb S.G.bm M
/-- After a collection, with memory `M` before it and the answer `a`; new objects go up to `h1`, and objects are where `dm` says. -/
def Sys.egc (M : Nat → UInt8) (a : Ans) (h1 : Nat) (dm : Gcp.Dm) : Ep := ⟨a.mv S.e.cv, a.mv S.e.c1, a.mv S.e.c2, a.mv S.e.vf, (a.reg 12).toNat, h1, S.Mk (a.oput M), dm⟩
@[reducible] def Sys.c2 : UInt64 := S.e.c2
@[reducible] def Sys.h0 : Nat := S.e.h0
@[reducible] def Sys.h1 : Nat := S.e.h1
/-- What `j` knows of its globals. -/
def Sys.gp (j : ι) : Gp := ⟨S.md j, S.e.cv, S.e.c1, S.e.c2, S.wf j, S.e.ob⟩
/-- The bytes objects live in. -/
@[reducible] def Sys.Hb (y : UInt64) : Prop := S.G.hb y
/-- The bytes of the collector's bitmaps. -/
@[reducible] def Sys.Bb (y : UInt64) : Prop := S.G.bm.In y.toNat
/-- New objects' bytes. -/
def Sys.Hp (y : UInt64) : Prop := S.h0 ≤ y.toNat ∧ y.toNat < S.h1
/-- The element for `k` in the vector of `*co-fns*`. -/
def Sys.el (k : ι) : UInt64 := S.e.vf + shlW (S.id k) 2 + 7
/-- The bytes of the objects that switches write: the value in flight, and the elements of `*co-fns*`. -/
def Sys.Vo (y : UInt64) : Prop := ∃ i : Nat, i < 8 ∧ (y = S.c2 + 7 + i.toUInt64 ∨ ∃ k, y = S.el k + i.toUInt64)
/-- The bytes anyone may write: those of `V0`, those, and new objects'. -/
def Sys.V (y : UInt64) : Prop := S.V0 y ∨ S.Vo y ∨ S.Hp y

/-- What `j` cannot count on: the words a switch writes, and the calling convention's words in the others' windows. -/
def Sys.W (j : ι) (y : UInt64) : Prop := (S.V y ∨ ∃ k, CcW (S.Y.fs k) y) ∧ ¬ CcW (S.Y.fs j) y
def Sys.sb (j : ι) : Bases := ⟨S.Y.fs j, S.gs⟩
/-- The allocation pointer `va` is among the new objects' bytes, a multiple of 16, and the limit `vl` leaves room for what a passed check allows (modus leaves a megabyte), there and
in region 0; the collector's tables have a card for each byte of the heap, its bitmaps the marks of objects, those known among them, and none where new ones go, and no window but the main thread's has semispaces of its own; and the special `*co-fns*` (its key 705815946, its cell
`cl` in the globals cache) has the vector `vf`, with an element for each computation. -/
structure Sys.Room (M : Nat → UInt8) (va vl : UInt64) : Prop where
  lo : S.h0 ≤ va.toNat
  al : va.toNat % 16 = 0
  l8 : vl.toNat % 8 = 0
  nz : vl ≠ 0
  hi : vl.toNat + 4096 ≤ S.h1
  reg : vl.toNat + 4096 ≤ (readZ M 268435520 8).toNat + (readZ M 268435536 8).toNat
  mks : S.gc = true → Gcp.Mkd S.G.bm S.e.d S.e.ob M va.toNat S.h1
  cg : S.gc = true → S.Cg S.e.d M
  tabs : S.gc = true → (∀ a : UInt64, S.Hb a → ∀ j κ, CardIn (S.Y.env j κ).G M a) ∧ ∀ k, Mvmproof.read64 M (S.Y.fs k + selfA) = 0 ∨ Mvmproof.read64 M (S.Y.fs k + ssSize) = 0
  fns : ∃ cl L, (∀ j κ, Cell (S.Y.env j κ) (S.W j) (S.gp j) (S.Y.fs j) M 3487 705815946 cl ∧ Wd (S.Y.env j κ) (S.W j) (S.Y.fs j) M (cl + 7) 8 S.e.vf ∧ Vc (S.Y.env j κ) (S.W j) S.e.ob (S.Y.fs j) M S.e.vf L) ∧
    L &&& 255 = 50 ∧ ∀ k, (S.id k).toNat < L.toNat / 256 * 2
/-- Everyone's invariant. -/
def Sys.All (M : Nat → UInt8) (va vl : UInt64) : Prop := (∀ k i κ, GA (S.Y.env i κ) S.gc (S.W k) S.G (S.gp k) (S.sb k) M va) ∧ S.Room M va vl
def Sys.live (M : Nat → UInt8) (k : ι) : Prop := readZ M (S.G.state (S.id k)) 8 = 1 ∨ readZ M (S.G.state (S.id k)) 8 = 2
/-- `k`'s entry in the table the collector scans the waiting stacks by: whether it waits, the word of its stack pointer, and that of its stack's top. -/
def Sys.fl (k : ι) : UInt64 := shrW (S.G.scan (S.id k)) 1
def Sys.ss (k : ι) : UInt64 := shrW (S.G.scan (S.id k) + 16) 1
def Sys.tp (k : ι) : UInt64 := shrW (S.G.scan (S.id k) + 32) 1
def Sys.Sw (k : ι) (a : UInt64) : Prop := a = S.fl k ∨ a = S.ss k ∨ a = S.tp k

/-- That table while `j` runs: each of its 64 entries is free, or that of another that waits: the collector finds its stack pointer there, and the entry has its window, and 0 for a region of its own. -/
def Sys.Tab (j : ι) (M : Nat → UInt8) : Prop := ∀ x, IdOk x → readZ M (shrW (S.G.scan x) 1) 8 = 0 ∨
  ∃ k, k ≠ j ∧ S.id k = x ∧ (∃ s, S.Y.par k M = some s) ∧ readZ M (shrW (S.G.scan x + 48) 1) 8 = S.Y.fs k ∧ readZ M (shrW (S.G.scan x + 64) 1) 8 = 0
/-- `j` runs: the control page says so, the thread's word for its stack's top is that of `j`'s, and the collector's table is right. -/
def Sys.Cur (j : ι) (M : Nat → UInt8) : Prop := readZ M S.G.cur 8 = shrW (S.id j) 1 ∧ readZ M S.G.rtop 8 = shrW (shlW (S.G.top (S.id j)) 1) 1 ∧ S.Tab j M

/-- What the collector finds of a waiting stack that starts at `lo`: its entry's word at `f` says it waits, that at `s` its stack pointer; that at `t` must be its top, `tp`. -/
def parOf (f s t : UInt64) (lo : Nat) (tp : UInt64) (M : Nat → UInt8) : Option Nat :=
  if readZ M f 8 = 1 ∧ (readZ M s 8).toNat % 8 = 0 ∧ lo ≤ (readZ M s 8).toNat ∧ readZ M t 8 = tp then some (readZ M s 8).toNat else none

structure Sys.Ok : Prop where
  id : ∀ j, IdOk (S.id j)
  inj : ∀ {j k}, S.id j = S.id k → j = k
  fs : ∀ j, S.Y.fs j = sarW (S.G.dlt (S.id j)) 1
  O0 : ∀ {y}, S.V0 y → S.Y.O y ∧ ∀ k, ¬ CcW (S.Y.fs k) y
  sw0 : WSw (fun y => S.V0 y ∧ ¬ S.Ch y) S.G
  /-- the words that say how deep a binding stack is: none of a switch's, and the collector leaves them -/
  sz : WSw (fun y => ∀ k, ¬ S.Bz k y) S.G
  bz : ∀ {k y}, S.Bz k y → S.Y.O y ∧ (∀ k', ¬ CcW (S.Y.fs k') y) ∧ ¬ S.Hb y ∧ ¬ S.Ch y
  bd : ∀ {k} {M M' : Nat → UInt8}, (∀ y : UInt64, S.Bz k y → M' y.toNat = M y.toNat) → S.Bd k M → S.Bd k M'
  ctl : S.G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ S.G.c.toNat ∧ S.G.c.toNat < 2 ^ 48
  cfg0 : ∀ a ∈ cfgWords, ∀ i : Nat, i < 8 → S.Y.O (a + i.toUInt64) ∧ (∀ k, ¬ CcW (S.Y.fs k) (a + i.toUInt64)) ∧ ¬ S.V0 (a + i.toUInt64)
  chc : ∀ a ∈ cfgWords, ∀ i : Nat, i < 8 → ¬ S.Ch (a + i.toUInt64)
  /-- where the program's fixed words are, no objects live, and the collector does not write -/
  st : ∀ k, Stl S.Hb S.Ch S.G (S.md k) (S.wf k) (S.Y.fs k) S.gs
  /-- the words that say whether a window has semispaces of its own -/
  gw : ∀ k, ∀ a ∈ guardWords, ∀ i : Nat, i < 8 → S.Y.O (S.Y.fs k + a + i.toUInt64) ∧ (∀ k', ¬ CcW (S.Y.fs k') (S.Y.fs k + a + i.toUInt64)) ∧ ¬ S.V0 (S.Y.fs k + a + i.toUInt64) ∧ ¬ S.Hb (S.Y.fs k + a + i.toUInt64) ∧
    ¬ S.Ch (S.Y.fs k + a + i.toUInt64)
  /-- the words that point to objects, and those of region 0 -/
  rt : ∀ b ∈ Rts ++ [268435520, 268435536], ∀ i : Nat, i < 8 → S.Y.O (b + i.toUInt64) ∧ (∀ k, ¬ CcW (S.Y.fs k) (b + i.toUInt64)) ∧ ¬ S.V0 (b + i.toUInt64) ∧ ¬ S.Hb (b + i.toUInt64)
  /-- the bitmaps: away from the collector's own words; anyone may write there, and the collector; they have a bit for each place an object may be -/
  bm : S.G.bm.Sep ∧ ∀ y, S.Bb y → S.V0 y ∧ S.Ch y
  hbm : ∀ y, S.Hb y → S.G.bm.pb ≤ y.toNat ∧ y.toNat < S.G.bm.pe ∧ ¬ Gcp.Low y.toNat
  /-- the collector's words are none that a switch writes, or the program; objects live where they say -/
  cg : ∀ {d : Gcp.Dm} {M M' : Nat → UInt8}, S.Cg d M → (∀ y : UInt64, S.Y.O y → (∀ k, ¬ CcW (S.Y.fs k) y) → ¬ S.V0 y → ¬ S.Hb y → M' y.toNat = M y.toNat) → S.Cg d M'
  cgh : ∀ {d : Gcp.Dm} {M : Nat → UInt8}, S.Cg d M → ∀ y : UInt64, d.In y.toNat → S.Hb y
  /-- what is counted on of a collection: if the marks and the collector's words are right at it, they are after it -/
  col : ∀ {j r M b a}, S.Y.col j (.gc r M b) a → ∃ h1, Moved S.Y S.Hb S.Mk S.Ch r M a h1 ∧ ((∃ n m d, S.Cg d M ∧ Gcp.Mks S.G.bm d M n m) → ∃ d, S.Cg d (a.oput M) ∧ Gcp.Mks S.G.bm d (a.oput M) (a.reg 12).toNat h1)
  full : ∀ {κ n r M h1}, Moved S.Y S.Hb S.Mk S.Ch r M (κ n) h1 → slt ((κ n).reg 12 + 32) ((κ n).reg 14) = false → S.Full κ
  /-- objects are away from all the rest, and from the two pages the code takes for something else -/
  hb : ∀ {y}, S.Hb y → S.Y.O y ∧ (∀ k, ¬ CcW (S.Y.fs k) y) ∧ ¬ S.V0 y ∧ (∀ c ∈ cfgWords, 8 ≤ (y - c).toNat) ∧ y ≠ 0xDEAD0000 ∧ y ≠ 0xDEAD1000
  clr0 : ∀ c, In8 S.Hb (c + 7) → Clr S.G c
  /-- of this epoch: new objects and what switches write are where objects live, the latter not among the former, nor the value in flight an element of `*co-fns*` -/
  new : ∀ {y}, S.Hp y → S.Hb y
  ob : ∀ {k y}, S.e.ob k y → S.Hb y
  old : ∀ {y}, S.Vo y → S.Hb y ∧ ¬ S.Hp y
  ne : ∀ k, ∀ i : Nat, i < 8 → ∀ i' : Nat, i' < 8 → S.c2 + 7 + i.toUInt64 ≠ S.el k + i'.toUInt64
  /-- the collector finds a waiting stack by its entry -/
  par : ∀ k M, S.Y.par k M = parOf (S.fl k) (S.ss k) (S.tp k) (S.Y.lo k) (S.G.top (S.id k)) M
  al : ∀ k, S.Y.hi k % 8 = 0
  /-- a collection leaves NIL alone, and a word with neither tag of a pointer -/
  ra : ∀ w : UInt64, w &&& 7 ≠ 1 ∨ w = nilWord → S.Y.ra w
  Q : ∀ {M M' : Nat → UInt8}, (∀ x, S.Y.O x → M x.toNat = M' x.toNat) → ∀ e j va, S.Q e j M va → S.Q e j M' va
  /-- what is said of the objects below the allocation pointer stays said when it moves up -/
  Qup : ∀ {e j M} {va va' : UInt64}, va.toNat ≤ va'.toNat → S.Q e j M va → S.Q e j M va'
  /-- and when more objects are known -/
  Qob : ∀ {e : Ep} {j M va} {o : Obj}, (∀ k y, e.ob k y → o k y) → S.Q e j M va → S.Q { e with ob := o } j M va

/-- A word a computation may hand over: not the mark of an unbound special, and nothing that looks like the mark of a copied object. -/
def Sys.Vg (v : UInt64) : Prop := v ≠ 195932341 ∧ Gcp.Nf S.G.bm v

/-- What memory, the allocation pointer and its limit are when `j` is entered. -/
structure Sys.In (j : ι) (M : Nat → UInt8) (va vl : UInt64) : Prop where
  ok : S.Ok
  all : S.All M va vl
  cur : S.Cur j M
  val : S.Vg (readZ M (S.c2 + 7) 8)
  q : S.Q S.e j M va
  bd : ∀ k, S.Bd k M

/-- What is so when `j` calls the collector, `r` what it knows of the registers. -/
def Sys.Chk (j : ι) (r : Roots) (M : Nat → UInt8) : Prop := ∃ e va vl, (S.at e).Ok ∧ (S.at e).All M va vl ∧ S.Cur j M ∧ (∀ k, S.Bd k M) ∧
  r.reg 12 = some va ∧ r.reg 14 = some vl ∧ r.reg 15 = some nilWord

def Sys.P : Proto ι where
  sv j := S.G.save (S.id j)
  sb := S.sb
  live := S.live
  I j M va vl := ∃ e, (S.at e).In j M va vl
  G := S.Chk

variable {S}

/-- An epoch later. -/
theorem Sys.Ok.at (h : S.Ok) {e : Ep} (h1 : ∀ {y}, (S.at e).Hp y → S.Hb y) (h2 : ∀ {y}, (S.at e).Vo y → S.Hb y ∧ ¬ (S.at e).Hp y)
    (h3 : ∀ k, ∀ i : Nat, i < 8 → ∀ i' : Nat, i' < 8 → e.c2 + 7 + i.toUInt64 ≠ (S.at e).el k + i'.toUInt64) (h4 : ∀ {k y}, e.ob k y → S.Hb y) : (S.at e).Ok :=
  { h with new := h1, old := h2, ne := h3, ob := h4 }
theorem Sys.Vo.c2 {i : Nat} (hi : i < 8) : S.Vo (S.c2 + 7 + i.toUInt64) := ⟨i, hi, .inl rfl⟩
theorem Sys.Vo.el {k : ι} {i : Nat} (hi : i < 8) : S.Vo (S.el k + i.toUInt64) := ⟨i, hi, .inr ⟨k, rfl⟩⟩

theorem _root_.Mvmproof.Co.WSw.mono {W W' : UInt64 → Prop} {G : Gc} (h : WSw W G) (m : ∀ y, W y → W' y) : WSw W' G where
  cur i hi := m _ (h.cur i hi)
  last x hx i hi := m _ (h.last x hx i hi)
  save x hx o ho i hi := m _ (h.save x hx o ho i hi)
  state x hx i hi := m _ (h.state x hx i hi)
  scan x hx := ⟨fun i hi => m _ ((h.scan x hx).1 i hi), fun o ho i hi => m _ ((h.scan x hx).2 o ho i hi)⟩
  rtop i hi := m _ (h.rtop i hi)
  rwin i hi := m _ (h.rwin i hi)
  mtop i hi := m _ (h.mtop i hi)
  lock i hi := m _ (h.lock i hi)

theorem Sys.Ok.O (h : S.Ok) {y : UInt64} (v : S.V y) : S.Y.O y ∧ ∀ k, ¬ CcW (S.Y.fs k) y := by
  rcases v with v | v | v
  · exact h.O0 v
  · have := h.hb (h.old v).1; exact ⟨this.1, this.2.1⟩
  · have := h.hb (h.new v); exact ⟨this.1, this.2.1⟩
theorem Sys.Ok.sw (h : S.Ok) : WSw S.V S.G := h.sw0.mono fun _ v => .inl v.1
theorem Sys.Ok.clr (h : S.Ok) : Clr S.G S.c2 := h.clr0 _ fun i hi => (h.old (Sys.Vo.c2 hi)).1
theorem Sys.Ok.hb_cfg (h : S.Ok) {a : UInt64} (ha : a ∈ cfgWords) {i : Nat} (hi : i < 8) : ¬ S.Hb (a + i.toUInt64) := fun b => by
  have := (h.hb b).2.2.2.1 a ha
  rw [show a + i.toUInt64 - a = i.toUInt64 by rw [UInt64.add_comm]; exact UInt64.add_sub_cancel _ _] at this
  have : i.toUInt64.toNat = i := toU hi
  omega
theorem Sys.Ok.cfg (h : S.Ok) : ∀ a ∈ cfgWords, ∀ i : Nat, i < 8 → S.Y.O (a + i.toUInt64) ∧ (∀ k, ¬ CcW (S.Y.fs k) (a + i.toUInt64)) ∧ ¬ S.V (a + i.toUInt64) := fun a ha i hi => by
  obtain ⟨h1, h2, h3⟩ := h.cfg0 a ha i hi
  refine ⟨h1, h2, fun v => ?_⟩
  rcases v with v | v | v
  · exact h3 v
  · exact h.hb_cfg ha hi (h.old v).1
  · exact h.hb_cfg ha hi (h.new v)
/-- No byte of the bitmaps is an object's, nor one the calling convention writes. -/
theorem Sys.Ok.bb (h : S.Ok) {y : UInt64} (hy : S.Bb y) : S.V0 y ∧ S.Ch y ∧ ¬ S.Hb y ∧ (S.Y.O y ∧ ∀ k, ¬ CcW (S.Y.fs k) y) :=
  have v := h.bm.2 y hy
  ⟨v.1, v.2, fun q => (h.hb q).2.2.1 v.1, h.O0 v.1⟩
/-- What a switch writes is none of those. -/
theorem Sys.Ok.swb (h : S.Ok) : WSw (fun y => S.V y ∧ ¬ S.Bb y) S.G := h.sw0.mono fun y v => ⟨.inl v.1, fun q => v.2 (h.bm.2 y q).2⟩
theorem Sys.Ok.v2b (h : S.Ok) : In8 (fun y => S.V y ∧ ¬ S.Bb y) (S.c2 + 7) := fun i hi => ⟨.inr (.inl (Sys.Vo.c2 hi)), fun q => (h.bb q).2.2.1 (h.old (Sys.Vo.c2 hi)).1⟩
/-- Those words are none of the calling convention's: what leaves them leaves what is said of them. -/
theorem Sys.Ok.bdk (h : S.Ok) {k : ι} {M M' : Nat → UInt8} (b : S.Bd k M) (hm : ∀ y : UInt64, S.Bz k y → (∀ k, ¬ CcW (S.Y.fs k) y) → M' y.toNat = M y.toNat) : S.Bd k M' :=
  h.bd (fun y q => hm y q (h.bz q).2.1) b
/-- Nor are they objects'. -/
theorem Sys.Ok.bzh (h : S.Ok) {k : ι} {y : UInt64} (b : S.Bz k y) : ¬ S.Hb y := (h.bz b).2.2.1
theorem Sys.Ok.v2z (h : S.Ok) : In8 (fun y => ∀ k, ¬ S.Bz k y) (S.c2 + 7) := fun _ hi _ q => h.bzh q (h.old (Sys.Vo.c2 hi)).1
theorem Sys.Ok.v2 (_ : S.Ok) : In8 S.V (S.c2 + 7) := fun i hi => .inr (.inl (Sys.Vo.c2 hi))
theorem Sys.Ok.hp (_ : S.Ok) {y : UInt64} (h : S.Hp y) : S.V y := .inr (.inr h)
theorem Sys.Ok.c2 (_ : S.Ok) (j : ι) : (S.gp j).c2 = S.c2 := rfl

/-- What the collections in a run leave alone. -/
theorem Sys.Ok.fix (hS : S.Ok) {j : ι} {κ : Nat → Ans} (hκ : ∀ n, S.Y.Good j (κ n)) {P : Prog} {gc : Bool} {f pc z : Nat} {A : Act} {K : Nat → Bool} {ρ : UInt64 → UInt64} {R : Ends}
    (h : Runs (S.Y.env j κ) P gc f pc z A K (.moved ρ R)) {w : UInt64} (hw : w &&& 7 ≠ 1 ∨ w = nilWord) : ρ w = w := h.keeps (.inr fun i => (hκ i).ra w (hS.ra w hw))
theorem IdOk.nm {x : UInt64} (h : IdOk x) : x &&& 15 ≠ 15 := fun e => by
  have := congrArg UInt64.toNat e
  rw [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
  have := h.1; have : (2 ^ 4 - 1 : Nat) = 15 := rfl; omega
theorem IdOk.ra {x : UInt64} (h : IdOk x) : x &&& 7 ≠ 1 := fun e => by
  have := congrArg UInt64.toNat e
  rw [UInt64.toNat_and, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
  have := h.1; have : (1 : UInt64).toNat = 1 := rfl; omega
theorem Sys.Ok.pass (_ : S.Ok) (j k : ι) : Pass (S.W j) (S.Y.fs j) (S.W k) (S.Y.fs k) := fun y h => by
  by_cases hk : CcW (S.Y.fs k) y
  · exact .inr hk
  · refine .inl ⟨?_, hk⟩
    rcases h with h | h
    · exact h.1
    · exact .inr ⟨j, h⟩
theorem Sys.Ok.VW (hS : S.Ok) {j : ι} {y : UInt64} (h : S.V y) : S.W j y := ⟨.inl h, (hS.O h).2 j⟩

theorem In8.rd {W : UInt64 → Prop} {a : UInt64} {M M' : Nat → UInt8} (h : In8 W a) (hM : ∀ y, W y → M y.toNat = M' y.toNat) : readZ M a 8 = readZ M' a 8 :=
  readZ_congr fun i hi => hM _ (h i hi)

/-- What everyone counts on, kept: `hM`, what may change; `mk`, the marks are right still. -/
theorem Sys.All.keepM (h : S.All M va vl) (hS : S.Ok) (j : ι) (mk : S.gc = true → (∀ b ∈ cfgWords, Mvmproof.read64 M' b = Mvmproof.read64 M b) → Gcp.Mkd S.G.bm S.e.d S.e.ob M' va.toNat S.h1) (hM : ∀ y : UInt64, S.Y.O y → (∀ k, ¬ CcW (S.Y.fs k) y) → (∀ k, ¬ S.W k y) → M' y.toNat = M y.toNat) : S.All M' va vl := by
  refine ⟨fun k i κ => (h.1 k i κ).keepO fun y h0 h1 h2 => hM y (Lay.env_O.mp h0)
    (fun j hj => (hS.pass j k y (.inr hj)).elim h2 h1) (fun j hj => (hS.pass j k y (.inl hj)).elim h2 h1), ?_⟩
  obtain ⟨-, f, s, hf, hs, -⟩ := (h.1 j j fun _ => ⟨0, fun _ => none, fun _ => none, fun _ => 0, 0, 0, _root_.id, 0⟩).reg
  have e : ∀ {a v : UInt64}, Wd (S.Y.env j fun _ => ⟨0, fun _ => none, fun _ => none, fun _ => 0, 0, 0, _root_.id, 0⟩) (S.W j) (S.sb j).fs M a 8 v → readZ M' a 8 = readZ M a 8 := fun w =>
    readZ_congr fun i hi => by
      obtain ⟨h0, h1, h2⟩ := w.1 i hi
      exact hM _ (Lay.env_O.mp h0) (fun k hk => (hS.pass k j _ (.inr hk)).elim h2 h1) (fun k hk => (hS.pass k j _ (.inl hk)).elim h2 h1)
  have cg : ∀ b ∈ cfgWords, Mvmproof.read64 M' b = Mvmproof.read64 M b := fun b hb => by
    rw [← readZ_8, ← readZ_8]
    refine readZ_congr fun i hi => ?_
    obtain ⟨h0, h1, h2⟩ := hS.cfg b hb i hi
    exact hM _ h0 h1 fun k hk => hk.1.elim h2 fun ⟨k', h'⟩ => h1 k' h'
  refine ⟨h.2.lo, h.2.al, h.2.l8, h.2.nz, h.2.hi, by rw [e hf, e hs]; exact h.2.reg, fun g => mk g cg, fun g => hS.cg (h.2.cg g) fun y o c v0 nh => hM y o c fun k w => w.1.elim (fun v => v.elim v0 fun v => nh (v.elim (fun v => (hS.old v).1) hS.new)) fun ⟨k', q⟩ => c k' q, fun g => ⟨fun a ha i κ => ((h.2.tabs g).1 a ha i κ).congr cg, fun k => ?_⟩, ?_⟩
  · have r : ∀ a ∈ guardWords, Mvmproof.read64 M' (S.Y.fs k + a) = Mvmproof.read64 M (S.Y.fs k + a) := fun a ha => by
      rw [← readZ_8, ← readZ_8]
      refine readZ_congr fun i hi => ?_
      obtain ⟨h0, h1, h2, h3, -⟩ := hS.gw k a ha i hi
      refine hM _ h0 h1 fun k hk => hk.1.elim (fun v => ?_) fun ⟨k', h'⟩ => h1 k' h'
      rcases v with v | v | v
      · exact h2 v
      · exact h3 (hS.old v).1
      · exact h3 (hS.new v)
    rw [r _ (by simp [guardWords]), r _ (by simp [guardWords])]; exact (h.2.tabs g).2 k
  · obtain ⟨cl, L, h1, h2⟩ := h.2.fns
    refine ⟨cl, L, fun i κ => ?_, h2⟩
    obtain ⟨a, b, c⟩ := h1 i κ
    have k : ∀ {a n v}, Wd (S.Y.env i κ) (S.W i) (S.Y.fs i) M a n v → Wd (S.Y.env i κ) (S.W i) (S.Y.fs i) M' a n v := fun w => w.keepO fun y h0 h1 h2 =>
      hM y (Lay.env_O.mp h0) (fun j hj => (hS.pass j i y (.inr hj)).elim h2 h1) (fun j hj => (hS.pass j i y (.inl hj)).elim h2 h1)
    exact ⟨⟨k a.at_, a.nn, a.tag, k a.car, a.hp⟩, k b, ⟨c.tag, k c.hdr, c.bx, c.hp⟩⟩

/-- The bytes the marks go by: the bitmaps, and the objects' first words. -/
def Sys.Nb (S : Sys ι) (M : Nat → UInt8) (y : UInt64) : Prop := S.Bb y ∨ (S.gc = true ∧ Gcp.Fst S.G.bm M y.toNat)
theorem Sys.All.nbo (h : S.All M va vl) (hS : S.Ok) {y : UInt64} (hy : S.Nb M y) : S.Bb y ∨ S.Hb y := hy.imp (fun q => q) fun ⟨g, q⟩ => hS.cgh (h.2.cg g) y ((h.2.mks g).mks.fst q)
theorem Sys.All.nbc (h : S.All M va vl) (hS : S.Ok) {y : UInt64} (hy : S.Nb M y) (k : ι) : ¬ CcW (S.Y.fs k) y := (h.nbo hS hy).elim (fun q => (hS.bb q).2.2.2.2 k) fun q => (hS.hb q).2.1 k

/-- The same where neither the bitmaps are written nor an object's first word. -/
theorem Sys.All.keep (h : S.All M va vl) (hS : S.Ok) (j : ι) (hb : ∀ y : UInt64, S.Nb M y → M' y.toNat = M y.toNat)
    (hM : ∀ y : UInt64, S.Y.O y → (∀ k, ¬ CcW (S.Y.fs k) y) → (∀ k, ¬ S.W k y) → M' y.toNat = M y.toNat) : S.All M' va vl :=
  h.keepM hS j (fun g cg => (h.2.mks g).sameU hS.bm.1.ok cg (fun y hy => hb y (.inl hy)) fun y hy => hb y (.inr ⟨g, hy⟩)) hM

/-- Words of objects that a switch writes are no first words: the CDR of a cons, an element of a vector. -/
theorem Sys.All.vof (h : S.All M va vl) (hS : S.Ok) (j : ι) {y : UInt64} (hy : S.Vo y) (g : S.gc = true) : ¬ Gcp.Fst S.G.bm M y.toNat := by
  let κ : Nat → Ans := fun _ => ⟨0, fun _ => none, fun _ => none, fun _ => 0, 0, 0, _root_.id, 0⟩
  have mk := h.2.mks g
  have m16 : ∀ {w t : UInt64}, w &&& 15 = t → w.toNat % 16 = t.toNat := fun {w t} e => by
    have := congrArg UInt64.toNat e
    rwa [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
  rintro ⟨x, k, m, h1, h2⟩
  have x16 := m.1.1
  obtain ⟨i, hi, rfl | ⟨k', rfl⟩⟩ := hy
  · have t : S.c2.toNat % 16 = 1 := m16 (h.1 j j κ).gi.s2.tag
    have := toNat_lt64 S.c2
    rw [UInt64.toNat_add, UInt64.toNat_add, toU32 (by omega)] at h1 h2
    have : (7 : UInt64).toNat = 7 := rfl
    omega
  · obtain ⟨cl, L, q, l50, hl⟩ := h.2.fns
    obtain ⟨-, -, vc⟩ := q j κ
    have t : S.e.vf.toNat % 16 = 9 := m16 vc.tag
    have ob := mk.ob _ _ vc.hp
    have e9 : (S.e.vf - 9).toNat = S.e.vf.toNat - 9 := by
      have := toNat_lt64 S.e.vf; rw [UInt64.toNat_sub]; show (2 ^ 64 - 9 + _) % _ = _; omega
    rw [e9] at ob
    have hd : Mvmproof.read64 M (UInt64.ofNat (S.e.vf.toNat - 9)) = L := by
      rw [← e9, UInt64.ofNat_toNat, ← readZ_8]; exact vc.hdr.2
    have sz : 16 + 8 * (L.toNat / 256) ≤ Gcp.szs M (S.e.vf.toNat - 9) false := by
      have L64 := toNat_lt64 L
      have e : Gcp.szs M (S.e.vf.toNat - 9) false = ((((L >>> 8) + 2) <<< 3) + 15 &&& 0xFFFFFFFFFFFFFFF0).toNat := by
        unfold Gcp.szs Gcp.osz; rw [hd, l50]; rfl
      have a16 := Gcp.szs16 M (S.e.vf.toNat - 9) false
      have s8 : (L >>> 8).toNat = L.toNat / 256 := by rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
      have v : ((((L >>> 8) + 2) <<< 3) + 15).toNat = 8 * (L.toNat / 256 + 2) + 15 := by
        have e1 : (L >>> 8 + 2).toNat = L.toNat / 256 + 2 := by rw [UInt64.toNat_add, s8]; show (_ + 2) % _ = _; omega
        have e2 : ((L >>> 8 + 2) <<< 3).toNat = 8 * (L.toNat / 256 + 2) := by
          rw [UInt64.toNat_shiftLeft, e1, Nat.shiftLeft_eq, show 2 ^ ((3 : UInt64).toNat % 64) = 8 from rfl]; omega
        rw [UInt64.toNat_add, e2]; show (_ + 15) % _ = _; omega
      rw [e, and_m16, v]; omega
    have bd := mk.mks.obj _ _ ob
    have rg := mk.mks.rng
    have ix := hl k'; have i0 := (hS.id k').1
    have ey : (S.el k' + i.toUInt64).toNat = S.e.vf.toNat - 9 + (16 + 4 * (S.id k').toNat + i) := by
      have s2 : (shlW (S.id k') 2).toNat = 4 * (S.id k').toNat := by
        have i2 := (hS.id k').2
        show (S.id k' <<< 2).toNat = _; rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ ((2 : UInt64).toNat % 64) = 4 from rfl]; omega
      unfold Sys.el
      rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, s2, toU32 (by omega)]
      have : (7 : UInt64).toNat = 7 := rfl
      omega
    rw [ey] at h1 h2
    by_cases c : x = S.e.vf.toNat - 9
    · omega
    · have := mk.mks.dj _ _ _ _ m ob c
      have s0 := mk.mks.obj _ _ m; have := Gcp.szs16 M x k
      omega

/-- What a switch writes: none of the bytes the marks go by. -/
theorem Sys.All.swb (R : S.All M va vl) (h : S.Ok) (j : ι) : WSw (fun y => S.V y ∧ ¬ S.Nb M y) S.G := h.sw0.mono fun y v => ⟨.inl v.1, fun q => (R.nbo h q).elim (fun q => v.2 (h.bm.2 y q).2) fun q => (h.hb q).2.2.1 v.1⟩
theorem Sys.All.vob (R : S.All M va vl) (h : S.Ok) (j : ι) {y : UInt64} (v : S.Vo y) : S.V y ∧ ¬ S.Nb M y := ⟨.inr (.inl v), fun q => q.elim (fun q => (h.bb q).2.2.1 (h.old v).1) fun q => R.vof h j v q.1 q.2⟩
theorem Sys.All.v2b (R : S.All M va vl) (h : S.Ok) (j : ι) : In8 (fun y => S.V y ∧ ¬ S.Nb M y) (S.c2 + 7) := fun _ hi => R.vob h j (Sys.Vo.c2 hi)

/-- The objects known are marked. -/
theorem Sys.Room.ob (h : S.Room M va vl) (hS : S.Ok) : ∀ k y, S.e.ob k y → S.Mk M k y := fun k y q => ⟨hS.ob q, fun g => (h.mks g).ob k y q⟩

/-- The entry's words are ones a switch writes. -/
theorem Sys.Ok.scan (hS : S.Ok) (k : ι) {a : UInt64} (h : S.Sw k a) : In8 S.V a := by
  rcases h with rfl | rfl | rfl
  · exact (hS.sw.scan _ (hS.id k)).1
  · exact (hS.sw.scan _ (hS.id k)).2 16 (by simp)
  · exact (hS.sw.scan _ (hS.id k)).2 32 (by simp)
theorem Sys.Ok.par_eq (hS : S.Ok) {k : ι} {M M' : Nat → UInt8} (h : ∀ {a}, S.Sw k a → readZ M a 8 = readZ M' a 8) : S.Y.par k M = S.Y.par k M' := by
  rw [hS.par, hS.par]; unfold parOf; rw [h (.inl rfl), h (.inr (.inl rfl)), h (.inr (.inr rfl))]
theorem Sys.tw (S : Sys ι) {k : ι} {a : UInt64} (h : S.Sw k a) : S.G.Tw (S.id k) a := h.elim .inl fun h => .inr (h.elim (fun h => ⟨16, by simp, h⟩) fun h => ⟨32, by simp, h⟩)
theorem Sys.Ok.twV (hS : S.Ok) {x a : UInt64} (hx : IdOk x) (h : S.G.Tw x a) : In8 S.V a := by
  rcases h with rfl | ⟨o, ho, rfl⟩
  · exact (hS.sw.scan _ hx).1
  · exact (hS.sw.scan _ hx).2 o ho
/-- While `j` runs its own entry is free. -/
theorem Sys.Tab.own (hS : S.Ok) {j : ι} {M : Nat → UInt8} (h : S.Tab j M) : readZ M (S.fl j) 8 = 0 := (h _ (hS.id j)).elim (fun h => h) fun ⟨_, n, e, _⟩ => absurd (hS.inj e) n
/-- The table is right still, if its words are the same but for `j`'s own entry, and that is free. -/
theorem Sys.Tab.keep' (hS : S.Ok) {j : ι} {M M' : Nat → UInt8} (h : S.Tab j M) (h0 : readZ M' (S.fl j) 8 = 0) (e : ∀ {x a}, IdOk x → x ≠ S.id j → S.G.Tw x a → readZ M' a 8 = readZ M a 8) : S.Tab j M' := fun x hx => by
  by_cases n : x = S.id j
  · subst n; exact .inl h0
  rcases h x hx with q | ⟨i, i1, rfl, ⟨s, q⟩, q1, q2⟩
  · exact .inl ((e hx n (.inl rfl)).trans q)
  · exact .inr ⟨i, i1, rfl, ⟨s, (hS.par_eq fun ht => e hx n (S.tw ht)).trans q⟩, (e hx n (.inr ⟨48, by simp, rfl⟩)).trans q1, (e hx n (.inr ⟨64, by simp, rfl⟩)).trans q2⟩
theorem Sys.Tab.keep (hS : S.Ok) {j : ι} {M M' : Nat → UInt8} (h : S.Tab j M) (e : ∀ {x a}, IdOk x → S.G.Tw x a → readZ M' a 8 = readZ M a 8) : S.Tab j M' :=
  h.keep' hS ((e (hS.id j) (.inl rfl)).trans (h.own hS)) fun hx _ => e hx
/-- The word for a window is where it is. -/
theorem Sys.All.dlt (h : S.All M va vl) (hS : S.Ok) (j : ι) : shrW (S.G.dlt (S.id j)) 1 = S.Y.fs j := by
  obtain ⟨-, w1, w2⟩ := (h.1 j j fun _ => ⟨0, fun _ => none, fun _ => none, fun _ => 0, 0, 0, _root_.id, 0⟩).gi.win
  have ix := hS.id j
  have : (S.G.dlt (S.id j)).toNat < 2 ^ 63 := by
    unfold Gc.dlt
    split
    · decide
    · have i1 := ix.1; have i2 := ix.2
      have m : (mulW (S.id j) 65536).toNat = (S.id j).toNat / 2 * 65536 := nt_mulW (a := S.id j) (b := 65536) (by omega) (by show _ * 65536 < _; omega)
      have w : (shlW S.G.win 1).toNat = 2 * S.G.win.toNat := nt_shl1 (by omega)
      have q : (shlW S.G.win 1 + mulW (S.id j) 65536).toNat = 2 * S.G.win.toNat + (S.id j).toNat / 2 * 65536 := by rw [nt_add (by omega), w, m]
      rw [UInt64.toNat_sub, q]
      show (2 ^ 64 - 536870912 + _) % 2 ^ 64 < _; omega
  rw [hS.fs j]
  exact u64_eq (by rw [nt_shr1, nt_sar1 this])

theorem Sys.Ok.proto (hS : S.Ok) : S.P.Ok S.Y where
  sv j o ho i hi := (hS.O (hS.sw.save _ (hS.id j) o ho i hi)).1
  live {M M'} h j hl := by
    have e : readZ M (S.G.state (S.id j)) 8 = readZ M' (S.G.state (S.id j)) 8 := In8.rd (hS.sw.state _ (hS.id j)) fun y hy => h y (hS.O hy).1
    show _ ∨ _; rw [← e]; exact hl
  I {M M'} h j va vl hI := by
    obtain ⟨e, ok, a, b, c, d, bd⟩ := hI
    refine ⟨e, ok, a.keep ok j (fun y hy => (h y ((a.nbo ok hy).elim (fun q => (ok.bb q).2.2.2.1) fun q => (ok.hb q).1)).symm) fun y h0 _ _ => (h y h0).symm, ?_, ?_, ok.Q h e j va d, fun k => ok.bdk (bd k) fun y q _ => (h y (ok.bz q).1).symm⟩
    · refine ⟨(In8.rd ok.sw.cur fun y hy => h y (ok.O hy).1).symm.trans b.1, (In8.rd ok.sw.rtop fun y hy => h y (ok.O hy).1).symm.trans b.2.1, b.2.2.keep ok fun hx ht => (In8.rd (ok.twV hx ht) fun y hy => h y (ok.O hy).1).symm⟩
    · rw [← In8.rd ok.v2 fun y hy => h y (ok.O hy).1]; exact c

/-- `j` runs, and since it was entered, with memory `M0`, it left the others' save areas alone, and what the collector finds of their stacks. -/
structure Sys.Runs1 (S : Sys ι) (j : ι) (M0 M : Nat → UInt8) (va vl : UInt64) : Prop where
  all : S.All M va vl
  cur : S.Cur j M
  oth : ∀ k, k ≠ j → (S.live M k → S.live M0 k) ∧ SameW (S.G.save (S.id k)) M M0 ∧ S.Y.par k M = S.Y.par k M0
  /-- and what the collector goes by of their bindings is right -/
  bd : ∀ k, k ≠ j → S.Bd k M

/-- A switch writes the words it may. -/
theorem trs_in {W : UInt64 → Prop} {G : Gc} {p : Gp} {x y v sp bp ip : UInt64} (wj : WSw W G) (h2 : In8 W (p.c2 + 7)) (ix : IdOk x) (iy : IdOk y) : ∀ q ∈ trA G p x y v sp bp ip ++ trB G y, In8 W q.1 := by
  obtain ⟨x0, x1⟩ := wj.scan _ ix
  have y0 := (wj.scan _ iy).1
  have w := wj.save _ ix
  have w0 := w 0 (by simp); rw [UInt64.add_zero] at w0
  simp only [trA, trB, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨h2, wj.last _ iy, w0, w _ (by simp), w _ (by simp), w _ (by simp), x1 _ (by simp), x1 _ (by simp), x1 _ (by simp), x1 _ (by simp), x0,
    wj.rtop, wj.mtop, wj.rwin, wj.cur, y0, wj.lock⟩

/-- **A call of `coroutine-transfer` from `j` to a live `k`.**  `M0` is memory when `j` was entered last. -/
theorem transfer_keeps (hS : S.Ok) {P : Prog} (H : Fns P) {j k : ι} {κ : Nat → Ans} (hκ : ∀ n, S.Y.Good j (κ n))
    {A : Act} {K : Nat → Bool} {z : Nat} {v va sp bp ip : UInt64} {M0 : Nat → UInt8} {s : Stt}
    (h0 : A.stack = []) (hh : A.hd = A.hd0) (hz : 6400 ≤ z) (hsb : A.sb = S.sb j) (hy : K 0 = false ∧ A.s.reg 0 = S.id k) (hv : K 1 = false ∧ A.s.reg 1 = v)
    (h17 : K 17 = false ∧ A.s.reg 17 = va) (h18 : K 18 = false) (h19 : K 19 = false ∧ A.s.reg 19 = nilWord)
    (hna : readZ A.s.mem (A.sb.fs + nargsA) 4 = 2) (R0 : S.Runs1 j M0 A.s.mem va (A.s.reg 18)) (bj : S.Bd j A.s.mem) (hjk : k ≠ j) (lv : S.live A.s.mem k) (vn : S.Vg v)
    (lb : P.lab ip = some (coTransfer, 169)) (hbp : bp.toNat + 8 = S.Y.lo j + z) (hsp : sp.toNat + 160 = bp.toNat) (hs : bp.toNat < S.Y.hi j ∧ S.Y.hi j < 2 ^ 61) (al : (S.Y.lo j + z) % 8 = 0)
    (hQ : ∀ M', (∀ q : UInt64, ¬ CcW (S.Y.fs j) q → ¬ CcW (S.Y.fs k) q → M' q.toNat = left S.G (S.gp j) (S.id j) (S.id k) v sp bp ip A.s.mem q.toNat) → S.Q S.e k M' va) :
    ∃ c M1, Runs (S.Y.env j κ) P S.gc coTransfer 0 z A K (.off (.call c M1 :: A.w)) ∨
      ∃ a r M b, Leaves S.Y S.P j M0 (.away a r M b) ∧ (let w := .away a r M b :: .call c M1 :: A.w
        Runs (S.Y.env j κ) P S.gc coTransfer 0 z A K (.off w) ∧
        (Entered S.P j κ s w → ∃ s' K' e, (S.at e).In j (memAt κ s w) (s'.reg 17) (s'.reg 18) ∧
          Runs (S.Y.env j κ) P S.gc coTransfer 0 z A K (.moved (κ (A.w.length + 1)).mv (.ret s' K' A.sb w)) ∧
          (K' 16 = false ∧ s'.reg 16 = readZ (memAt κ s w) (e.c2 + 7) 8) ∧ K' 17 = false ∧ (S.at e).Runs1 j (memAt κ s w) s'.mem (s'.reg 17) (s'.reg 18) ∧ K' 18 = false ∧
          (K' 19 = false ∧ s'.reg 19 = nilWord) ∧ ∀ q : UInt64, ¬ CcW A.sb.fs q → s'.mem q.toNat = writeN (memAt κ s w) (e.c2 + 7) nilWord 8 q.toNat)) := by
  have ix := hS.id j; have iy := hS.id k
  have e2 : (S.gp j).c2 = S.c2 := rfl
  have hne : S.id k ≠ S.id j := fun h => hjk (hS.inj h)
  have fsb : A.sb.fs = S.Y.fs j := by rw [hsb]; rfl
  have ek : (⟨sarW (S.G.dlt (S.id k)) 1, A.sb.gs⟩ : Bases) = S.sb k := by rw [hsb]; unfold Sys.sb; rw [hS.fs k]
  have hcl : Clr S.G (S.gp j).c2 := by rw [e2]; exact hS.clr
  obtain ⟨M1, n1, alt⟩ := transfer_run (E := S.Y.env j κ) (W := S.W j) (W' := S.W k) (p := S.gp j) (p' := S.gp k) (x := S.id j) (y := S.id k) (sp := sp) (bp := bp) (ip := ip)
    H h0 hh hz hy hv h17 h18 h19 hna (by rw [hsb]; exact R0.all.1 j j κ) ⟨ix, iy, R0.cur.1, hne, lv⟩
    (by rw [ek]; exact R0.all.1 k j κ)
    (by rw [fsb, ← hS.fs k]; exact hS.pass j k) lb hbp hsp (by omega) (fun y hy => by
      obtain ⟨a, h1, h2⟩ := (hκ _).1 y hy
      exact ⟨a, Lay.env_O.mpr h1, h2⟩) (fun h => (hκ _).held h ⟨hS.al j, by omega⟩)
  refine ⟨S.G.call (S.id k), M1, ?_⟩
  rcases alt with ⟨_, a2⟩ | ⟨M2, n2, a1, a2⟩
  · exact .inl a2
  have hct := hS.ctl
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := cpAt hct iy
  have k2 := iy.2; have c3 := hct.2.2
  have lk : ∀ o ∈ [(0 : UInt64), 0x18, 0x38, 0x28], Dj schedLock (S.G.save (S.id k) + o) := fun o ho => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · rw [UInt64.add_zero]; exact hcl.at c3 (by simp) b1 (by omega)
    · exact hcl.at c3 (by simp) b2 (by omega)
    · exact hcl.at c3 (by simp) b3 (by omega)
    · exact hcl.at c3 (by simp) b4 (by omega)
  let Me := Mvmproof.write64 M2 schedLock 0
  let Ml := left S.G (S.gp j) (S.id j) (S.id k) v sp bp ip A.s.mem
  have me : ∀ q : UInt64, ¬ CcW (S.Y.fs j) q → ¬ CcW (S.Y.fs k) q → Me q.toNat = Ml q.toNat := fun q h1 h2 => by
    show Mvmproof.write64 M2 schedLock 0 q.toNat = left _ _ _ _ _ _ _ _ _ _
    rw [left_eq]; exact writeN_pt (n2 q (by rw [fsb]; exact h1) (by rw [← hS.fs k]; exact h2))
  have rw8 : ∀ {a : UInt64}, In8 S.V a → readZ Me a 8 = readZ Ml a 8 := fun h => In8.rd h fun y hy => me y ((hS.O hy).2 j) ((hS.O hy).2 k)
  have sv : ∀ i, ∀ o ∈ [(0 : UInt64), 0x18, 0x38, 0x28], Mvmproof.read64 Me (S.G.save (S.id i) + o) = readZ Ml (S.G.save (S.id i) + o) 8 := fun i o ho => by
    rw [← readZ_8]; exact rw8 (hS.sw.save _ (hS.id i) o ho)
  have s0 : Mvmproof.read64 Me (S.G.save (S.id j) + 0) = sp := by rw [sv j 0 (by simp), UInt64.add_zero]; exact left_sp hct hcl ix iy
  have s5 : Mvmproof.read64 Me (S.G.save (S.id j) + 0x38) = bp := (sv j _ (by simp)).trans (left_bp hct hcl ix iy)
  have si : Mvmproof.read64 Me (S.G.save (S.id j) + 0x28) = ip := (sv j _ (by simp)).trans (left_ip hct hcl ix iy)
  have lv' : ∀ i, S.live Me i ↔ S.live A.s.mem i := fun i => by
    have e : readZ Me (S.G.state (S.id i)) 8 = readZ A.s.mem (S.G.state (S.id i)) 8 := (rw8 (hS.sw.state _ (hS.id i))).trans (left_st hct hcl ix iy _ (hS.id i))
    unfold Sys.live; rw [e]
  have pj : S.Y.par j Me = some sp.toNat := by
    rw [hS.par]; unfold parOf; rw [show readZ Me (S.fl j) 8 = 1 from (rw8 (hS.scan j (.inl rfl))).trans (left_fl hct hcl ix iy hne), show readZ Me (S.ss j) 8 = sp from (rw8 (hS.scan j (.inr (.inl rfl)))).trans (left_ss hct hcl ix iy hne)]
    exact if_pos ⟨rfl, by omega, by omega, (rw8 (hS.scan j (.inr (.inr rfl)))).trans (left_tp hct hcl ix iy hne)⟩
  have po : ∀ i, i ≠ j → i ≠ k → S.Y.par i Me = S.Y.par i A.s.mem := fun i h1 h2 =>
    have ni := fun e => h1 (hS.inj e); have nk := fun e => h2 (hS.inj e)
    hS.par_eq fun ht => (rw8 (hS.scan i ht)).trans (left_scan hct hcl ix iy (hS.id i) ni nk (S.tw ht))
  have wj := hS.sw
  have inB : ∀ q ∈ trA S.G (S.gp j) (S.id j) (S.id k) v sp bp ip ++ trB S.G (S.id k), In8 (fun y => S.V y ∧ ¬ S.Nb A.s.mem y) q.1 := trs_in (R0.all.swb hS j) (by rw [e2]; exact R0.all.v2b hS j) ix iy
  have inW : ∀ q ∈ trA S.G (S.gp j) (S.id j) (S.id k) v sp bp ip ++ trB S.G (S.id k), In8 S.V q.1 := fun q hq i hi => (inB q hq i hi).1
  have all' : S.All Me va (A.s.reg 18) := R0.all.keep hS j (fun y hy => (me y (R0.all.nbc hS hy j) (R0.all.nbc hS hy k)).trans (wrs_in (fun h => h.2 hy) inB)) fun y _ h1 h2 => (me y (h1 j) (h1 k)).trans (wrs_in (fun h => h2 j (hS.VW h)) inW)
  have bd' : ∀ i, S.Bd i Me := fun i => hS.bdk (M := A.s.mem) (if e : i = j then e ▸ bj else R0.bd i e) fun y q h => (me y (h j) (h k)).trans
    (wrs_in (fun h => h i q) (trs_in hS.sz (by rw [e2]; exact hS.v2z) ix iy))
  have ld : ∀ o ∈ [(0 : UInt64), 0x18, 0x38, 0x28], Mvmproof.read64 M2 (S.G.save (S.id k) + o) = Mvmproof.read64 Me (S.G.save (S.id k) + o) := fun o ho =>
    (read64_write64_dj _ _ (lk o ho)).symm
  refine .inr ⟨_, _, Me, _, ⟨k, va, A.s.reg 18, hjk, (lv' k).mpr lv, ⟨?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, ek, ⟨S.e, hS, all', ?_, ?_, hQ Me me, bd'⟩, ?_, fun i hi => ⟨fun h => (R0.oth i hi).1 ((lv' i).mp h), fun o ho => ?_, fun hk => (po i hi hk).trans (R0.oth i hi).2.2⟩⟩, a1, fun h => ?_⟩
  · show some (Mvmproof.read64 M2 (S.G.save (S.id k))) = some (Mvmproof.read64 Me (S.G.save (S.id k) + 0))
    rw [← ld 0 (by simp), UInt64.add_zero]
  · exact congrArg some (ld _ (by simp))
  · exact congrArg some (ld _ (by simp))
  · exact congrArg some (ld _ (by simp))
  · refine ⟨(rw8 wj.cur).trans (left_cur hct hcl ix iy), (rw8 wj.rtop).trans (left_rtop hct hcl iy), fun x hx => ?_⟩
    by_cases e : x = S.id k
    · subst e; exact .inl ((rw8 (hS.twV iy (.inl rfl))).trans (left_fl0 hct hcl iy))
    by_cases e' : x = S.id j
    · subst e'
      exact .inr ⟨j, hjk.symm, rfl, ⟨_, pj⟩, ((rw8 (hS.twV ix (.inr ⟨48, by simp, rfl⟩))).trans (left_wn hct hcl ix iy hne)).trans (R0.all.dlt hS j), (rw8 (hS.twV ix (.inr ⟨64, by simp, rfl⟩))).trans (left_rg hct hcl ix iy hne)⟩
    have same : ∀ {a}, S.G.Tw x a → readZ Me a 8 = readZ A.s.mem a 8 := fun ht => (rw8 (hS.twV hx ht)).trans (left_scan hct hcl ix iy hx e' e ht)
    rcases R0.cur.2.2 x hx with q | ⟨i, -, rfl, ⟨s, q⟩, q1, q2⟩
    · exact .inl ((same (.inl rfl)).trans q)
    · exact .inr ⟨i, fun h => e (by rw [h]), rfl, ⟨s, (hS.par_eq fun ht => same (S.tw ht)).trans q⟩, (same (.inr ⟨48, by simp, rfl⟩)).trans q1, (same (.inr ⟨64, by simp, rfl⟩)).trans q2⟩
  · rw [rw8 (hS.v2), ← e2]; rw [show readZ Ml _ 8 = v from left_v hct hcl ix iy]; exact vn
  · intro _; show S.Y.stk j (Mvmproof.read64 Me (S.G.save (S.id j) + 0)) ∧ ∃ s, _ ∧ s ≤ (Mvmproof.read64 Me (S.G.save (S.id j) + 0)).toNat
    rw [s0]; exact ⟨by unfold Lay.stk; omega, _, pj, Nat.le_refl _⟩
  · refine (?_ : Mvmproof.read64 Me (S.G.save (S.id i) + o) = _).trans ((R0.oth i hi).2.1 o ho)
    rw [sv i o ho, ← readZ_8]; exact left_oth hct hcl ix iy _ (hS.id i) (fun e => hi (hS.inj e)) o ho
  · obtain ⟨⟨r4, r3, r5, r0⟩, ⟨e, I⟩, i5, i6⟩ := h
    have hT := I.ok
    have hclT : Clr S.G ((S.at e).gp j).c2 := hT.clr
    obtain ⟨s', K', run, c16, c17, c18, c19, cm⟩ := a2 ((S.at e).W j) ((S.at e).gp j) ⟨(congrArg P.lab (r0.trans si)).trans lb,
      (congrArg (fun a : UInt64 => a.toNat + 8) (r5.trans s5)).trans hbp,
      ((congrArg (fun a : UInt64 => a.toNat + 160) (r4.trans s0)).trans hsp).trans (congrArg UInt64.toNat (r5.trans s5)).symm,
      by rw [hsb]; exact i5, i6, by rw [hsb]; exact I.all.1 j j κ, I.val.1⟩
    refine ⟨s', K', e, ?_, run, c16, c17.1, ?_, c18.1, c19, cm⟩
    · rw [c17.2, c18.2]; exact I
    rw [c17.2, c18.2]
    have wd0 : ∀ {a : UInt64}, In8 (S.at e).V a → Dj (((S.at e).gp j).c2 + 7) a →
        readZ s'.mem a 8 = readZ (memAt κ s (.away (S.G.save (S.id k)) (loadR S.G (S.id k) M2 va (A.s.reg 18)) Me ⟨sarW (S.G.dlt (S.id k)) 1, A.sb.gs⟩ :: .call (S.G.call (S.id k)) M1 :: A.w)) a 8 := fun h1 h2 => by
      rw [In8.rd h1 fun y hy => cm y (by rw [fsb]; exact (hT.O hy).2 j), readZ_8, readZ_8]
      exact read64_write64_dj _ _ h2
    have wd : ∀ {a : UInt64} {m : Nat}, In8 (S.at e).V a → IsAt a m → S.G.c.toNat / 2 ≤ m ∧ m + 8 ≤ S.G.c.toNat / 2 + 11264 →
        readZ s'.mem a 8 = readZ (memAt κ s (.away (S.G.save (S.id k)) (loadR S.G (S.id k) M2 va (A.s.reg 18)) Me ⟨sarW (S.G.dlt (S.id k)) 1, A.sb.gs⟩ :: .call (S.G.call (S.id k)) M1 :: A.w)) a 8 := fun h1 h2 h3 => wd0 h1 (hclT.at c3 (by simp) h2 h3)
    refine ⟨I.all.keep hT j (fun y hy => (cm y (by rw [fsb]; exact I.all.nbc hT hy j)).trans (writeN_in (I.all.v2b hT j) fun h => h.2 hy)) fun y _ h1 h2 => (cm y (by rw [fsb]; exact h1 j)).trans (writeN_in hT.v2 (fun h => h2 j (hT.VW h))), ⟨(wd hT.sw.cur b7 (by omega)).trans I.cur.1, (wd0 hT.sw.rtop (hclT.djv S.G.rtop (List.mem_cons_self ..)).symm).trans I.cur.2.1, I.cur.2.2.keep hT fun hx ht => by
      obtain ⟨t, c, t2⟩ := ht.at hct hx
      have := hx.2
      exact wd (hT.twV hx ht) c (by omega)⟩, fun i hi => ?_, fun i _ => hT.bdk (I.bd i) fun y q h => (cm y (by rw [fsb]; exact h j)).trans (writeN_in hT.v2z fun h => h i q)⟩
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, -⟩ := cpAt hct (hS.id i)
    have i2 := (hS.id i).2
    refine ⟨fun h => ?_, fun o ho => ?_, hT.par_eq fun ht => ?_⟩
    · have q := wd (hT.sw.state _ (hS.id i)) d6 (by omega)
      unfold Sys.live at h; rw [q] at h; exact h
    · rw [← readZ_8, ← readZ_8]
      have ho : o ∈ [(0 : UInt64), 0x18, 0x38, 0x28] := ho
      have w := hT.sw.save _ (hS.id i) o ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl
      · exact wd w ⟨(congrArg UInt64.toNat (UInt64.add_zero (S.G.save (S.id i)))).trans d1.eq⟩ (by omega)
      · exact wd w d2 (by omega)
      · exact wd w d3 (by omega)
      · exact wd w d4 (by omega)
    · have w := hT.scan i ht
      rcases ht with rfl | rfl | rfl
      · exact wd w d8 (by omega)
      · exact wd w d9 (by omega)
      · exact wd w d10 (by omega)
end Mvmproof.Co
