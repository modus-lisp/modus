import Mvmproof.Proofs.Others
import Mvmproof.Proofs.Hosted

/-!
# A whole run of the machine, and what each stack sees of it

`Mv` is one step of the machine with nothing left outside but the kernel, the clock and the collector: `jmp rax` goes where
RAX says.  A collection is one step; `Lay.Coll` is what is asked of it.  `Exe` is a run, any run: `run n` the state after `n` steps.

A stack's theorem (`function_returns`) takes the answers from outside as settled in advance.  Here they are
read off the run: `WS.next` keeps, step by step, which stack is running, where each of the others left, and
what each has been answered; `kap` is all the answers one stack gets, `bgn` the machine when it was first
entered.  `seg` follows one stack's `ReachesK` along the run to its end, its next switch away or its next collection.
-/
namespace Mvmproof
variable [Gca] [Hosted]

variable {code : List UInt8} {base : Nat} {κ : Nat → Ans} {m : X} {l : List KEv}

/-! ## Following a `ReachesK` -/

theorem StepK.suffix {m' : X} {l' : List KEv} (h : StepK κ code base m l m' l') : l <:+ l' := by
  cases h <;> first | exact List.suffix_rfl | exact List.suffix_cons ..

theorem ReachesK.ex {P : X → List KEv → Prop} (h : ReachesK κ code base P m l) : ∃ m' l', P m' l' ∧ l <:+ l' := by
  induction h with
  | done hp => exact ⟨_, _, hp, List.suffix_rfl⟩
  | step he _ ih =>
    obtain ⟨m', l', hs⟩ := he
    obtain ⟨m2, l2, hp, h2⟩ := ih _ _ hs
    exact ⟨_, _, hp, hs.suffix.trans h2⟩
  | @away m l _ _ ih =>
    obtain ⟨m2, l2, hp, h2⟩ := ih m
    exact ⟨_, _, hp, (List.suffix_cons ..).trans h2⟩
  | @gc m l _ _ ih =>
    obtain ⟨m2, l2, hp, h2⟩ := ih m
    exact ⟨_, _, hp, (List.suffix_cons ..).trans h2⟩

theorem JmpAt.no_step (hj : JmpAt code base m) {m' : X} {l' : List KEv} : ¬ StepK κ code base m l m' l' := by
  intro h
  cases h with
  | step h =>
    obtain ⟨i, len, _, hf, hx⟩ := h
    rw [hj.2] at hf; cases hf; cases hx; rename_i h; exact h rfl
  | sys h | sse h => have := hj.2.symm.trans h.2; cases this
  | @cpu _ q _ h => have := hj.2.symm.trans h.2.1; cases q <;> cases this

theorem CallAt.no_step (hj : CallAt code base m) {m' : X} {l' : List KEv} : ¬ StepK κ code base m l m' l' := by
  obtain ⟨_, t, hf, ht⟩ := hj
  intro h
  cases h with
  | step h =>
    obtain ⟨i, len, _, hf', hx⟩ := h
    rw [hf] at hf'; cases hf'; cases hx; rename_i h; exact h ht
  | sys h | sse h => have := hf.symm.trans h.2; cases this
  | @cpu _ q _ h => have := hf.symm.trans h.2.1; cases q <;> cases this

theorem CallAt.no_jmp (hj : CallAt code base m) : ¬ JmpAt code base m := fun h => by
  obtain ⟨_, t, hf, ht⟩ := hj
  have := hf.symm.trans h.2; cases this

/-! ## The machine -/

/-- One step: an instruction; a switch's `jmp rax`; a system call that comes back, the kernel writing bytes of
`O` only (after a `clone`, as the parent); a question to the CPU; a collection, `C m a` saying that the collector, called at `m`,
may answer `a`. -/
inductive Mv (O : UInt64 → Prop) (C : X → Ans → Prop) (code : List UInt8) (base : Nat) : X → X → Prop
  | step {m m' : X} : Step code base m m' → Mv O C code base m m'
  | jmp {m : X} : JmpAt code base m → Mv O C code base m { m with rip := (m.reg 0).toNat }
  | sys {m : X} {len : Nat} {a : Ans} {r11 : UInt64} {zf sf cf of : Bool} : SysAt code base m len → m.kcall.comes a.ret = true →
      (∀ x, a.wr x ≠ none → ∃ y, O y ∧ y.toNat = x) → Mv O C code base m (m.back len a r11 zf sf cf of)
  | cpu {m : X} {a : Ans} {aux : UInt64} {q : CpuQ} : CpuAt code base m q → Mv O C code base m (m.told a aux q)
  | sse {m : X} {i : FI} {len : Nat} : SseAt code base m i len → Mv O C code base m (i.exec (m.rip + len) m)
  | gc {m : X} {a : Ans} {j : X} : CallAt code base m → C m a → Mv O C code base m (m.swept a j)

/-- A run: whenever the machine has a step, it takes one. -/
def Exe (O : UInt64 → Prop) (C : X → Ans → Prop) (code : List UInt8) (base : Nat) (run : Nat → X) : Prop :=
  ∀ n, (∃ m', Mv O C code base (run n) m') → Mv O C code base (run n) (run (n + 1))

open Classical in
/-- There is one, whatever the start. -/
theorem Exe.any (O : UInt64 → Prop) (C : X → Ans → Prop) (code : List UInt8) (base : Nat) (m : X) : ∃ run, run 0 = m ∧ Exe O C code base run := by
  let next := fun m => if h : ∃ m', Mv O C code base m m' then h.choose else m
  have ok : ∀ m, (∃ m', Mv O C code base m m') → Mv O C code base m (next m) := fun m h => by
    show Mv O C code base m (dite _ _ _); rw [dif_pos h]; exact h.choose_spec
  exact ⟨fun n => n.rec m fun _ => next, rfl, fun n h => ok _ h⟩

/-! ## The stacks -/

/-- Where everything is: each stack's bytes `[lo, hi)` and its window `fs`, and the collector's tables.  What the collector goes by:
`par j M`, the RSP it finds for the waiting stack `j` in the memory `M` (all of the stack, if nothing else is said); `ra`, the
code addresses, that it leaves alone; `col`, what more stack `j`'s program is promised of the heap.  From `tp j` up there is in `j`'s stack only what
was there at the start, words of `ra` (none, if nothing else is said). -/
structure Lay (ι : Type) where
  lo : ι → Nat
  hi : ι → Nat
  fs : ι → UInt64
  tab : UInt64 → Prop
  par : ι → (Nat → UInt8) → Option Nat := fun j _ => some (lo j)
  ra : UInt64 → Prop := fun _ => False
  col : ι → Ev → Ans → Prop := fun _ _ _ => True
  tp : ι → Nat := hi

namespace Lay
variable {ι : Type} (Y : Lay ι)

def stk (j : ι) (x : UInt64) : Prop := Y.lo j ≤ x.toNat ∧ x.toNat < Y.hi j
/-- a byte of `j`'s handler frames -/
def win (j : ι) (x : UInt64) : Prop := hByte (x - Y.fs j).toNat
/-- those but the frames' saved RBX -/
def hk (j : ι) (x : UInt64) : Prop := Y.win j x ∧ ¬ hRbx (x - Y.fs j).toNat
/-- `j`'s own bytes -/
def own (j : ι) (x : UInt64) : Prop := Y.stk j x ∨ Y.win j x
/-- not the program's -/
def T (x : UInt64) : Prop := Y.tab x ∨ ∃ j, Y.own j x
/-- the program's -/
def O (x : UInt64) : Prop := ¬ Y.T x
/-- a word of `j`'s stack from `tp` up; and in `M` all are as they should be -/
def tw (j : ι) (a : UInt64) : Prop := a.toNat % 8 = 0 ∧ Y.tp j ≤ a.toNat ∧ a.toNat + 8 ≤ Y.hi j
def V (j : ι) (M : Nat → UInt8) : Prop := ∀ a, Y.tw j a → Y.ra (read64 M a)

/-- All apart. -/
structure Ok : Prop where
  stk : ∀ {j k x}, j ≠ k → Y.stk j x → ¬ Y.stk k x
  win : ∀ {j k x}, j ≠ k → Y.win j x → ¬ Y.win k x
  sw : ∀ {j k x}, Y.stk j x → ¬ Y.win k x
  ts : ∀ {j x}, Y.tab x → ¬ Y.own j x
  al : ∀ j, Y.hi j % 8 = 0
  par : ∀ {j M M'}, (∀ x, Y.O x → M x.toNat = M' x.toNat) → Y.par j M = Y.par j M'
  pal : ∀ {j M s}, Y.par j M = some s → s % 8 = 0 ∧ Y.lo j ≤ s

/-- What stack `j`'s run is told. -/
def env (j : ι) (κ : Nat → Ans) : Env :=
  { lo := Y.lo j, hi := Y.hi j, T := fun x => Y.T x ∧ ¬ Y.stk j x, fs := Y.fs j, kern := κ, tab := Y.tab, col := Y.col j, tw := Y.tw j, ra := Y.ra }

/-- The same, the other stacks' bytes counted as the program's. -/
def env1 (j : ι) (κ : Nat → Ans) : Env := { Y.env j κ with T := fun x => Y.tab x ∨ Y.win j x }

variable {Y} {j k : ι}

theorem env_O {x : UInt64} : (Y.env j κ).O x ↔ Y.O x :=
  ⟨fun h hx => h.2 ⟨hx, fun hs => by
    rcases h.1 with h | h
    · exact absurd hs.1 (Nat.not_le.mpr h)
    · exact absurd hs.2 (Nat.not_lt.mpr h)⟩,
    fun h => ⟨by
      by_cases a : x.toNat < Y.lo j
      · exact .inl a
      · exact .inr (Nat.not_lt.mp fun b => h (.inr ⟨j, .inl ⟨Nat.not_lt.mp a, b⟩⟩)), fun hx => h hx.1⟩⟩

theorem nstk {x : UInt64} (h : ¬ Y.stk j x) : x.toNat < Y.lo j ∨ Y.hi j ≤ x.toNat := by unfold stk at h; omega

theorem env1_O (hY : Y.Ok) {x : UInt64} (h : Y.O x ∨ ∃ k, k ≠ j ∧ Y.own k x) : (Y.env1 j κ).O x := by
  rcases h with h | ⟨k, hjk, h⟩
  · have := (env_O (j := j) (κ := κ)).mpr h
    exact ⟨this.1, fun hx => h (hx.elim .inl fun hx => .inr ⟨j, .inr hx⟩)⟩
  · refine ⟨nstk fun hs => ?_, fun hx => ?_⟩
    · rcases h with h | h
      · exact hY.stk hjk h hs
      · exact hY.sw hs h
    · rcases hx with hx | hx
      · exact hY.ts hx h
      · rcases h with h | h
        · exact hY.sw h hx
        · exact hY.win hjk h hx

theorem env1_O' {x : UInt64} (h : (Y.env1 j κ).O x) (h' : ∀ k, k ≠ j → ¬ Y.own k x) : Y.O x := by
  rintro (hx | ⟨k, hk⟩)
  · exact h.2 (.inl hx)
  · by_cases e : k = j
    · subst e
      rcases hk with hk | hk
      · rcases h.1 with q | q
        · exact absurd hk.1 (Nat.not_le.mpr q)
        · exact absurd hk.2 (Nat.not_lt.mpr q)
      · exact h.2 (.inr hk)
    · exact h' k e hk

theorem env_H (hY : Y.Ok) {x : UInt64} : (Y.env j κ).H x ↔ Y.win j x :=
  ⟨fun h => h.2.1, fun h => ⟨⟨.inr ⟨j, .inr h⟩, fun hs => hY.sw hs h⟩, h, nstk fun hs => hY.sw hs h⟩⟩

theorem env_apart : (Y.env j κ).Apart := fun _ h => nstk h.2
theorem env1_apart (hY : Y.Ok) : (Y.env1 j κ).Apart := fun _ h => nstk fun hs => h.elim (fun h => hY.ts h (.inl hs)) (hY.sw hs)
theorem env1_H (hY : Y.Ok) {x : UInt64} : (Y.env1 j κ).H x ↔ Y.win j x :=
  ⟨fun h => h.2.1, fun h => ⟨.inr h, h, nstk fun hs => hY.sw hs h⟩⟩

theorem win_at {o : Nat} (ho : hByte o) : Y.win j (Y.fs j + UInt64.ofNat o) := by
  unfold win
  have : (Y.fs j + UInt64.ofNat o - Y.fs j).toNat = o := by
    rw [UInt64.add_comm, UInt64.add_sub_cancel, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    have := hFr_or; unfold hByte at ho; omega
  rwa [this]

theorem env_hw (hY : Y.Ok) : (Y.env j κ).Hw := ⟨fun h => absurd (h.symm.trans Hosted.no) (by decide), fun _ ho => (env_H hY).mpr (win_at ho)⟩
theorem env1_hw (hY : Y.Ok) : (Y.env1 j κ).Hw := ⟨fun h => absurd (h.symm.trans Hosted.no) (by decide), fun _ ho => (env1_H hY).mpr (win_at ho)⟩

/-- What stack `j`'s program does, it does with the other stacks' bytes counted as its own. -/
theorem runs1 (hY : Y.Ok) {P : Prog} {gc : Bool} {f pc z : Nat} {A : Act} {K : Nat → Bool} {R : Ends}
    (h : Runs (Y.env j κ) P gc f pc z A K R) : Runs (Y.env1 j κ) P gc f pc z A K R :=
  h.mono_T (T' := fun x => Y.tab x ∨ Y.win j x)
    (fun x hx => hx.elim (fun h => ⟨.inl h, fun hs => hY.ts h (.inl hs)⟩) fun h => ⟨.inr ⟨j, .inr h⟩, fun hs => hY.sw hs h⟩)
    (fun _ h _ => .inl h) (fun _ h => .inr ((env_H hY).mp h))

/-- What is asked of the collector, called at `m` by stack `i`, and what it answers: it scans the running stack from RSP to its top (`X.swept`);
each other stack from the RSP it finds for it; it moves the saved RBX of the others' handler frames, no other byte of a handler frame;
stack addresses and the code's it leaves alone, and the words above the others' outermost frames too, if they are as they should be. -/
structure Coll (Y : Lay ι) (i : ι) (m : X) (a : Ans) : Prop where
  wr : ∀ x, a.wr x = none
  top : a.top = Y.hi i
  own : ∀ j w, Y.stk j w → a.mv w = w
  ra : ∀ w, Y.ra w → a.mv w = w
  win : ∀ x, a.oth x ≠ none → ∀ y : UInt64, y.toNat = x → ¬ Y.win i y ∧ ∀ j, ¬ Y.hk j y
  par : ∀ j, j ≠ i → ∀ s, Y.par j m.mem = some s → ∀ x, s ≤ x → x < Y.hi j → a.oput m.mem x = mvMem a.mv s (Y.hi j) m.mem m.mem x
  tw : ∀ j, j ≠ i → ∀ q, Y.tw j q → Y.ra (read64 m.mem q) → Y.ra (read64 (a.oput m.mem) q)
  col : ∀ r M b, EvOk Y.O (Y.stk i) (Y.fs i) (Y.V i) (.gc r M b) (.gc m) → Y.col i (.gc r M b) a

/-- The answers `j` may get: a kernel that writes the program's bytes; others that write none of `j`'s handler frames but the saved RBX
words; collections that leave `j`'s stack addresses and the code's alone. -/
structure Good (Y : Lay ι) (j : ι) (a : Ans) : Prop where
  wr : ∀ x, a.wr x ≠ none → ∃ y, Y.O y ∧ y.toNat = x
  oth : ∀ x, a.oth x ≠ none → ∀ y : UInt64, y.toNat = x → ¬ Y.hk j y
  own : ∀ w, Y.stk j w → a.mv w = w
  ra : ∀ w, Y.ra w → a.mv w = w
  top : a.top = Y.hi j

/-- The answer that says nothing. -/
def nilA (Y : Lay ι) (j : ι) : Ans := { ret := 0, top := Y.hi j }

theorem Good.nil : Y.Good j (Y.nilA j) := ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem Good.held {a : Ans} (h : Y.Good j a) {z : Nat} (low : Y.lo j ≤ (a.reg 4).toNat) (al : Y.hi j % 8 = 0 ∧ (Y.lo j + z) % 8 = 0) :
    (Y.env j κ).Held z a :=
  ⟨h.top, low, al, fun w h1 h2 => h.own w ⟨h1, h2⟩, fun x hx y hy hh => h.oth x hx y hy ⟨hh.1.2.1, hh.2⟩⟩

theorem Coll.good {m : X} {a : Ans} (h : Y.Coll j m a) : Y.Good j a :=
  ⟨fun x hx => absurd (h.wr x) hx, fun x hx y hy hh => (h.win x hx y hy).1 hh.1, h.own j, h.ra, h.top⟩

/-- Such a collection is as the program is promised. -/
theorem Coll.swept {m : X} {a : Ans} (h : Y.Coll j m a) {z : Nat} (al : Y.hi j % 8 = 0 ∧ (Y.lo j + z) % 8 = 0) : (Y.env j κ).Swept z a :=
  ⟨h.top, al, fun w h1 h2 => h.own j w ⟨h1, h2⟩, fun x hx y hy hh => (h.win x hx y hy).1 hh.2.1⟩
end Lay

/-! ## The answers, read off the run -/

/-- `f` with `v` at `i`. -/
def put1 {ι α : Type} [DecidableEq ι] (f : ι → α) (i : ι) (v : α) : ι → α := fun j => if j = i then v else f j

theorem put1_eq {ι α : Type} [DecidableEq ι] {f : ι → α} {i : ι} {v : α} : put1 f i v i = v := if_pos rfl
theorem put1_ne {ι α : Type} [DecidableEq ι] {f : ι → α} {i j : ι} {v : α} (h : j ≠ i) : put1 f i v j = f j := if_neg h

/-- The stack running; the machine when each was first entered (none yet: `none`), and when each last left;
each one's log and answers, the last first; and what the collections since each last left made of a word. -/
structure WS (ι : Type) where
  cur : ι
  beg : ι → Option X
  left : ι → X
  log : ι → List KEv
  ans : ι → List Ans
  mv : ι → UInt64 → UInt64

/-- `a` is the kernel's answer that takes `m` to `m'`. -/
def IsSys (O : UInt64 → Prop) (code : List UInt8) (base : Nat) (m m' : X) (a : Ans) : Prop :=
  (∀ x, a.wr x ≠ none → ∃ y, O y ∧ y.toNat = x) ∧ (∀ x, a.oth x = none) ∧
    m.kcall.comes a.ret = true ∧ ∃ len r11 zf sf cf of, SysAt code base m len ∧ m' = m.back len a r11 zf sf cf of

def IsCpu (q : CpuQ) (m m' : X) (a : Ans) : Prop := (∀ x, a.wr x = none) ∧ (∀ x, a.oth x = none) ∧ ∃ aux, m' = m.told a aux q

/-- `a` is the collector's answer that takes `m` to `m'`. -/
def IsGc (C : X → Ans → Prop) (m m' : X) (a : Ans) : Prop := C m a ∧ ∃ j, m' = m.swept a j

/-- The answer to a switch away at `p` that comes back at `m'`, `ρ` what the collections meanwhile made of a word, `hi` the stack's top. -/
def backA (ρ : UInt64 → UInt64) (hi : Nat) (p m' : X) : Ans :=
  { ret := 0, oth := fun x => if m'.mem x = p.mem x then none else some (m'.mem x), reg := m'.reg, fs := m'.fs, gs := m'.gs, mv := ρ, top := hi }

theorem mvMem_in {ρ : UInt64 → UInt64} {lo hi lo' : Nat} {M N N' : Nat → UInt8} {x : Nat} (h1 : lo ≤ x) (h2 : x < hi) (h3 : lo' ≤ x) :
    mvMem ρ lo hi M N x = mvMem ρ lo' hi M N' x := by unfold mvMem; rw [if_pos ⟨h1, h2⟩, if_pos ⟨h3, h2⟩]

theorem backA_oput {ρ : UInt64 → UInt64} {hi : Nat} {p m' : X} : (backA ρ hi p m').oput p.mem = m'.mem := by
  funext x; unfold Ans.oput backA; dsimp only; split <;> simp_all

theorem backA_landed {ρ : UInt64 → UInt64} {hi : Nat} {p m' : X} (h : m'.rip = (m'.reg 0).toNat)
    (hs : ∀ x, (m'.reg 4).toNat ≤ x → x < hi → m'.mem x = mvMem ρ (m'.reg 4).toNat hi p.mem p.mem x) : p.landed (backA ρ hi p m') m' = m' := by
  have : mvMem ρ (m'.reg 4).toNat hi p.mem m'.mem = m'.mem := by
    funext x
    by_cases hx : (m'.reg 4).toNat ≤ x ∧ x < hi
    · rw [hs x hx.1 hx.2]; exact mvMem_in hx.1 hx.2 hx.1
    · exact if_neg hx
  unfold X.landed
  rw [backA_oput]; show ({ m' with rip := _, reg := m'.reg, mem := mvMem ρ (m'.reg 4).toNat hi p.mem m'.mem, fs := m'.fs, gs := m'.gs } : X) = m'
  rw [this, show ((backA ρ hi p m').reg 0).toNat = m'.rip from h.symm]

section
variable {ι : Type} [DecidableEq ι] (Y : Lay ι) (C : X → Ans → Prop) (code : List UInt8) (base : Nat)

open Classical in
/-- The choice, if there is one, that is good for `j`. -/
noncomputable def pick (j : ι) (p : Ans → Prop) : Ans := if h : ∃ a, p a then h.choose else Y.nilA j

open Classical in
/-- The stack a switch goes to: the one RSP is in. -/
noncomputable def goes (m : X) (cur : ι) : ι := if h : ∃ j, Y.stk j (m.reg 4) then h.choose else cur

open Classical in
/-- The bookkeeping of the step from `m` to `m'`. -/
noncomputable def WS.next (m m' : X) (w : WS ι) : WS ι :=
  if ∃ len, SysAt code base m len then
    { w with log := put1 w.log w.cur (.sys m.kcall m.mem :: w.log w.cur)
             ans := put1 w.ans w.cur (pick Y w.cur (fun a => Y.Good w.cur a ∧ IsSys Y.O code base m m' a) :: w.ans w.cur) }
  else if h : ∃ q, CpuAt code base m q then
    { w with log := put1 w.log w.cur (.cpu h.choose :: w.log w.cur)
             ans := put1 w.ans w.cur (pick Y w.cur (fun a => Y.Good w.cur a ∧ IsCpu h.choose m m' a) :: w.ans w.cur) }
  else if JmpAt code base m then
    let j := goes Y m w.cur
    let left := put1 w.left w.cur m
    let mv := put1 w.mv w.cur _root_.id
    if (w.beg j).isSome then
      { cur := j, beg := w.beg, left := left, log := put1 w.log j (.away (left j) :: w.log j)
        ans := put1 w.ans j (pick Y j (fun a => Y.Good j a ∧ a = backA (mv j) (Y.hi j) (left j) m') :: w.ans j), mv := mv }
    else { w with cur := j, beg := put1 w.beg j (some m'), left := left, mv := mv }
  else if CallAt code base m then
    let a := pick Y w.cur (fun a => Y.Good w.cur a ∧ IsGc C m m' a)
    { w with log := put1 w.log w.cur (.gc m :: w.log w.cur), ans := put1 w.ans w.cur (a :: w.ans w.cur), mv := fun k v => a.mv (w.mv k v) }
  else w

variable (run : Nat → X) (i0 : ι)

/-- After `n` steps, stack `i0` running first. -/
noncomputable def ws : Nat → WS ι
  | 0 => ⟨i0, put1 (fun _ => none) i0 (some (run 0)), fun _ => run 0, fun _ => [], fun _ => [], fun _ => _root_.id⟩
  | n + 1 => (ws n).next Y C code base (run n) (run (n + 1))

open Classical in
/-- All the answers `j` gets, its `k`-th. -/
noncomputable def kap (j : ι) (k : Nat) : Ans :=
  if h : ∃ a n, ((ws Y C code base run i0 n).ans j).reverse[k]? = some a then h.choose else Y.nilA j

open Classical in
/-- The machine when `j` was first entered. -/
noncomputable def bgn (j : ι) : X := if h : ∃ m n, (ws Y C code base run i0 n).beg j = some m then h.choose else run 0

variable {Y C code base run i0}

theorem pick_good {j : ι} {p : Ans → Prop} : Y.Good j (pick Y j fun a => Y.Good j a ∧ p a) := by
  unfold pick; split
  · rename_i h; exact h.choose_spec.1
  · exact .nil

theorem pick_spec {j : ι} {p : Ans → Prop} {a : Ans} (h : p a) : p (pick Y j p) := by
  unfold pick; rw [dif_pos ⟨a, h⟩]; exact (⟨a, h⟩ : ∃ a, p a).choose_spec

theorem next_ans (m m' : X) (w : WS ι) (j : ι) : (w.next Y C code base m m').ans j = w.ans j ∨
    ∃ a, Y.Good j a ∧ (w.next Y C code base m m').ans j = a :: w.ans j := by
  unfold WS.next
  split
  · by_cases e : j = w.cur
    · subst e; exact .inr ⟨_, pick_good, put1_eq⟩
    · exact .inl (put1_ne e)
  split
  · by_cases e : j = w.cur
    · subst e; exact .inr ⟨_, pick_good, put1_eq⟩
    · exact .inl (put1_ne e)
  split
  · dsimp only
    generalize goes Y m w.cur = t
    split
    · by_cases e : j = t
      · subst e; exact .inr ⟨_, pick_good, put1_eq⟩
      · exact .inl (put1_ne e)
    · exact .inl rfl
  split
  · by_cases e : j = w.cur
    · subst e; exact .inr ⟨_, pick_good, put1_eq⟩
    · exact .inl (put1_ne e)
  · exact .inl rfl

theorem next_len (m m' : X) {w : WS ι} (h : ∀ j, (w.ans j).length = (w.log j).length) (j : ι) :
    ((w.next Y C code base m m').ans j).length = ((w.next Y C code base m m').log j).length := by
  unfold WS.next
  split
  · dsimp only; unfold put1; split <;> simp [h]
  split
  · dsimp only; unfold put1; split <;> simp [h]
  split
  · dsimp only
    split
    · dsimp only; unfold put1; split <;> simp [h]
    · exact h j
  split
  · dsimp only; unfold put1; split <;> simp [h]
  · exact h j

theorem ws_len (n : Nat) (j : ι) : ((ws Y C code base run i0 n).ans j).length = ((ws Y C code base run i0 n).log j).length := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => exact next_len _ _ ih j

theorem ws_ans_mono {n n' : Nat} (h : n ≤ n') (j : ι) : (ws Y C code base run i0 n).ans j <:+ (ws Y C code base run i0 n').ans j := by
  induction h with
  | refl => exact List.suffix_rfl
  | step _ ih =>
    refine ih.trans ?_
    rcases next_ans (Y := Y) (code := code) (base := base) (run _) (run _) (ws Y C code base run i0 _) j with e | ⟨a, _, e⟩
    · exact (show (ws Y C code base run i0 (_ + 1)).ans j = _ from e) ▸ List.suffix_rfl
    · exact (show (ws Y C code base run i0 (_ + 1)).ans j = _ from e) ▸ List.suffix_cons ..

theorem ws_good (n : Nat) (j : ι) : ∀ a ∈ (ws Y C code base run i0 n).ans j, Y.Good j a := by
  induction n with
  | zero => intro a h; cases h
  | succ n ih =>
    intro a ha
    rcases next_ans (Y := Y) (code := code) (base := base) (run n) (run (n + 1)) (ws Y C code base run i0 n) j with e | ⟨b, hb, e⟩
    · exact ih a ((show (ws Y C code base run i0 (n + 1)).ans j = _ from e) ▸ ha)
    · rw [show (ws Y C code base run i0 (n + 1)).ans j = _ from e] at ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact hb
      · exact ih a h

/-- Whatever the run, the answers are good ones. -/
theorem kap_good (j : ι) (k : Nat) : Y.Good j (kap Y C code base run i0 j k) := by
  unfold kap; split
  · rename_i h
    obtain ⟨n, hn⟩ := h.choose_spec
    exact ws_good n j _ (List.mem_reverse.mp (List.mem_of_getElem? hn))
  · exact .nil

theorem get_mono {n n' k : Nat} {j : ι} {a : Ans} (h : n ≤ n') (ha : ((ws Y C code base run i0 n).ans j).reverse[k]? = some a) :
    ((ws Y C code base run i0 n').ans j).reverse[k]? = some a := by
  obtain ⟨t, ht⟩ := ws_ans_mono (Y := Y) (code := code) (base := base) (run := run) (i0 := i0) h j
  rw [← ht, List.reverse_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]; exact ha

/-- The answer just given is the one `kap` has at its place. -/
theorem kap_eq {n : Nat} {j : ι} {a : Ans} {t : List Ans} (h : (ws Y C code base run i0 n).ans j = a :: t) :
    kap Y C code base run i0 j t.length = a := by
  have ha : ((ws Y C code base run i0 n).ans j).reverse[t.length]? = some a := by
    rw [h, List.reverse_cons, ← List.length_reverse (as := t), List.getElem?_concat_length]
  have hx : ∃ a n, ((ws Y C code base run i0 n).ans j).reverse[t.length]? = some a := ⟨a, n, ha⟩
  unfold kap; rw [dif_pos hx]
  obtain ⟨n', hn⟩ := hx.choose_spec
  have h1 := get_mono (Nat.le_max_left n n') ha
  have h2 := get_mono (Nat.le_max_right n n') hn
  exact Option.some.inj (h2.symm.trans h1)

theorem next_beg {m m' : X} {w : WS ι} {j : ι} {x : X} (h : w.beg j = some x) : (w.next Y C code base m m').beg j = some x := by
  unfold WS.next
  split; · exact h
  split; · exact h
  split
  · dsimp only
    generalize goes Y m w.cur = t
    split
    · exact h
    · rename_i hn
      by_cases e : j = t
      · subst e; rw [h] at hn; exact absurd rfl hn
      · exact (put1_ne e).trans h
  split; · exact h
  · exact h

theorem beg_mono {n n' : Nat} {j : ι} {x : X} (h : n ≤ n') (hx : (ws Y C code base run i0 n).beg j = some x) :
    (ws Y C code base run i0 n').beg j = some x := by
  induction h with
  | refl => exact hx
  | step _ ih => exact next_beg ih

theorem bgn_eq {n : Nat} {j : ι} {x : X} (h : (ws Y C code base run i0 n).beg j = some x) : bgn Y C code base run i0 j = x := by
  have hx : ∃ m n, (ws Y C code base run i0 n).beg j = some m := ⟨x, n, h⟩
  unfold bgn; rw [dif_pos hx]
  obtain ⟨n', hn⟩ := hx.choose_spec
  exact Option.some.inj ((beg_mono (Nat.le_max_right n n') hn).symm.trans (beg_mono (Nat.le_max_left n n') h))

/-! ## One stack's run, along the machine's -/

def KEv.isAway : KEv → Prop
  | .away _ => True
  | _ => False

/-- While `i` runs, from step `n` to step `n'`: only `i`'s log grew, by `es`, none of them switches or collections. -/
structure Along (Y : Lay ι) (C : X → Ans → Prop) (code : List UInt8) (base : Nat) (run : Nat → X) (i0 i : ι) (n n' : Nat) (es : List KEv) : Prop where
  cur : (ws Y C code base run i0 n').cur = i
  beg : (ws Y C code base run i0 n').beg = (ws Y C code base run i0 n).beg
  left : (ws Y C code base run i0 n').left = (ws Y C code base run i0 n).left
  oth : ∀ k, k ≠ i → (ws Y C code base run i0 n').log k = (ws Y C code base run i0 n).log k
  log : (ws Y C code base run i0 n').log i = es ++ (ws Y C code base run i0 n).log i
  no : ∀ e ∈ es, ¬ e.isAway ∧ ¬ e.isGc
  mv : (ws Y C code base run i0 n').mv = (ws Y C code base run i0 n).mv
  /-- the answer to each system call is what the machine came back with -/
  sys : ∀ a c M b, es = a ++ .sys c M :: b → ∃ k, (run k).kcall = c ∧ (run k).mem = M ∧
    IsSys Y.O code base (run k) (run (k + 1)) (kap Y C code base run i0 i (b.length + ((ws Y C code base run i0 n).log i).length))

theorem sysAt_no {m : X} {i : Instr} {len len' : Nat} (hf : fetch m.rip (code.drop (m.rip - base)) = some (i, len))
    (hi : i ≠ .syscall) : ¬ ∃ len, SysAt code base m len := fun ⟨_, h⟩ => by
  have := hf.symm.trans h.2; cases this; exact hi rfl
theorem cpuAt_no {m : X} {i : Instr} {len : Nat} (hf : fetch m.rip (code.drop (m.rip - base)) = some (i, len))
    (hi : i ≠ .rdtscp) (h0 : i ≠ .rdtsc) (hi' : i ≠ .cpuid) : ¬ ∃ q, CpuAt code base m q := fun ⟨q, h⟩ => by
  have := hf.symm.trans h.2.1; cases q <;> cases this
  · exact hi rfl
  · exact h0 rfl
  · exact hi' rfl
theorem jmpAt_no {m : X} {i : Instr} {len : Nat} (hf : fetch m.rip (code.drop (m.rip - base)) = some (i, len))
    (hi : i ≠ .jmpReg 0) : ¬ JmpAt code base m := fun h => by
  have := hf.symm.trans h.2; cases this; exact hi rfl
theorem callAt_no {m : X} {i : Instr} {len : Nat} (hf : fetch m.rip (code.drop (m.rip - base)) = some (i, len))
    (hi : ∀ t : Int, i = .call t → t.toNat ≠ gcA) : ¬ CallAt code base m := fun ⟨_, t, h, h'⟩ => by
  have := hf.symm.trans h; cases this; exact hi _ rfl h'

theorem seg (hx : Exe Y.O C code base run) {i : ι} {P : X → List KEv → Prop} {m : X} {l : List KEv}
    (h : ReachesK (kap Y C code base run i0 i) code base P m l) : ∀ n, run n = m → (ws Y C code base run i0 n).cur = i →
      (ws Y C code base run i0 n).log i = l → ∃ n' es, Along Y C code base run i0 i n n' es ∧
        (P (run n') ((ws Y C code base run i0 n').log i) ∨ (JmpAt code base (run n') ∧
          ∀ f, ReachesK (kap Y C code base run i0 i) code base P
            ((run n').landed (kap Y C code base run i0 i ((ws Y C code base run i0 n').log i).length) f)
            (.away (run n') :: (ws Y C code base run i0 n').log i)) ∨ (CallAt code base (run n') ∧
          ∀ f, ReachesK (kap Y C code base run i0 i) code base P
            ((run n').swept (kap Y C code base run i0 i ((ws Y C code base run i0 n').log i).length) f)
            (.gc (run n') :: (ws Y C code base run i0 n').log i))) := by
  have here : ∀ n, (ws Y C code base run i0 n).cur = i → Along Y C code base run i0 i n n [] := fun n hc =>
    ⟨hc, rfl, rfl, fun _ _ => rfl, rfl, (fun _ h => nomatch h), rfl, fun a _ _ _ h => by cases a <;> cases h⟩
  induction h with
  | done hp => intro n e hc hl; exact ⟨n, [], here n hc, .inl (by rw [e, hl]; exact hp)⟩
  | gc hj ht _ => intro n e hc hl; exact ⟨n, [], here n hc, .inr (.inr ⟨by rw [e]; exact hj, by rw [e, hl]; exact ht⟩)⟩
  | away hj ht _ => intro n e hc hl; exact ⟨n, [], here n hc, .inr (.inl ⟨by rw [e]; exact hj, by rw [e, hl]; exact ht⟩)⟩
  | @step m l he _ ih =>
    intro n e hc hl
    -- the machine has a step, and takes it
    have mv : Mv Y.O C code base m (run (n + 1)) := e ▸ hx n (by
      rw [e]; obtain ⟨m', l', hs⟩ := he
      cases hs with
      | step h => exact ⟨_, .step h⟩
      | sys h1 h2 => exact ⟨_, .sys (a := { ret := (kap Y C code base run i0 i l.length).ret }) (r11 := 0) (zf := false) (sf := false) (cf := false) (of := false) h1 h2 fun _ h => absurd rfl h⟩
      | cpu h => exact ⟨_, .cpu (a := { ret := 0 }) (aux := 0) h⟩
      | sse h => exact ⟨_, .sse h⟩)
    have wsE : ws Y C code base run i0 (n + 1) = (ws Y C code base run i0 n).next Y C code base m (run (n + 1)) := by rw [← e]; rfl
    suffices key : ∃ es, Along Y C code base run i0 i n (n + 1) es ∧
        StepK (kap Y C code base run i0 i) code base m l (run (n + 1)) ((ws Y C code base run i0 (n + 1)).log i) by
      obtain ⟨es, a, hs⟩ := key
      obtain ⟨n', es', b, hb⟩ := ih _ _ hs (n + 1) rfl a.cur rfl
      refine ⟨n', es' ++ es, ⟨b.cur, b.beg.trans a.beg, b.left.trans a.left, fun k hk => (b.oth k hk).trans (a.oth k hk),
        by rw [b.log, a.log, List.append_assoc], fun e he => ?_, b.mv.trans a.mv, fun u c M v h => ?_⟩, hb⟩
      · rcases List.mem_append.mp he with h | h
        · exact b.no e h
        · exact a.no e h
      · rcases List.append_eq_append_iff.mp h with ⟨t, h1, h2⟩ | ⟨t, h1, h2⟩
        · exact a.sys t c M v h2
        · cases t with
          | nil => exact a.sys [] c M v h2.symm
          | cons s t =>
            cases h2
            have := b.sys u c M t h1
            rwa [a.log, List.length_append, ← Nat.add_assoc, ← List.length_append] at this
    have quiet : (¬ ∃ len, SysAt code base m len) → (¬ ∃ q, CpuAt code base m q) → ¬ JmpAt code base m → ¬ CallAt code base m →
        ws Y C code base run i0 (n + 1) = ws Y C code base run i0 n := fun h1 h2 h3 h4 => by
      rw [wsE]; unfold WS.next; rw [if_neg h1, dif_neg h2, if_neg h3, if_neg h4]
    obtain ⟨m2, hm2⟩ : ∃ m2, m2 = run (n + 1) := ⟨_, rfl⟩
    rw [← hm2] at mv
    cases mv with
    | step hs =>
      obtain ⟨i', len, hb, hf, hexec⟩ := hs
      have q := quiet (sysAt_no (len' := 0) hf (by rintro rfl; cases hexec)) (cpuAt_no hf (by rintro rfl; cases hexec) (by rintro rfl; cases hexec) (by rintro rfl; cases hexec))
        (jmpAt_no hf (by rintro rfl; cases hexec; rename_i h; exact h rfl)) (callAt_no hf (by rintro t rfl; cases hexec; rename_i h; exact h))
      exact ⟨[], ⟨by rw [q]; exact hc, by rw [q], by rw [q], fun _ _ => by rw [q], by rw [q]; rfl, (fun _ h => nomatch h), by rw [q], fun a _ _ _ h => by cases a <;> cases h⟩,
        by rw [q, hl, ← hm2]; exact .step ⟨i', len, hb, hf, hexec⟩⟩
    | jmp hj => obtain ⟨_, _, h⟩ := he; exact absurd h hj.no_step
    | gc hj => obtain ⟨_, _, h⟩ := he; exact absurd h hj.no_step
    | sse hs =>
      have q := quiet (sysAt_no (len' := 0) hs.2 nofun) (cpuAt_no hs.2 nofun nofun nofun) (jmpAt_no hs.2 nofun) (callAt_no hs.2 nofun)
      exact ⟨[], ⟨by rw [q]; exact hc, by rw [q], by rw [q], fun _ _ => by rw [q], by rw [q]; rfl, (fun _ h => nomatch h), by rw [q], fun a _ _ _ h => by cases a <;> cases h⟩,
        by rw [q, hl, ← hm2]; exact .sse hs⟩
    | @sys len a r11 zf sf cf of hs hok hwr =>
      have ha : Y.Good i { a with oth := fun _ => none, mv := id, top := Y.hi i } ∧ IsSys Y.O code base m (run (n + 1)) { a with oth := fun _ => none, mv := id, top := Y.hi i } := by
        refine ⟨⟨hwr, fun _ h => absurd rfl h, fun _ _ => rfl, fun _ _ => rfl, rfl⟩, hwr, fun _ => rfl, hok, len, r11, zf, sf, cf, of, hs, ?_⟩
        rw [← hm2]; unfold X.back Ans.on Ans.put; split <;> rfl
      have hw : ws Y C code base run i0 (n + 1) = { ws Y C code base run i0 n with
          log := put1 (ws Y C code base run i0 n).log i (.sys m.kcall m.mem :: l)
          ans := put1 (ws Y C code base run i0 n).ans i
            (pick Y i (fun a => Y.Good i a ∧ IsSys Y.O code base m (run (n + 1)) a) :: (ws Y C code base run i0 n).ans i) } := by
        rw [wsE]; unfold WS.next; rw [if_pos ⟨len, hs⟩, hc, hl]; dsimp only; rw [hc]
      have hk := kap_eq (Y := Y) (code := code) (base := base) (run := run) (i0 := i0) (n := n + 1) (j := i) (by rw [hw]; exact put1_eq)
      rw [ws_len, hl] at hk
      have isS := (pick_spec (Y := Y) (j := i) (p := fun a => Y.Good i a ∧ IsSys Y.O code base m (run (n + 1)) a) ha).2
      rw [← hk] at isS
      obtain ⟨_, _, hok', len', r', z', s', c', o', hs', e'⟩ := id isS
      refine ⟨[.sys m.kcall m.mem], ⟨by rw [hw]; exact hc, by rw [hw], by rw [hw], fun k hk => by rw [hw]; exact put1_ne hk,
        by rw [hw, hl]; exact put1_eq, fun e h => by rw [List.mem_singleton.mp h]; exact ⟨id, id⟩, by rw [hw], fun u c M v h => ?_⟩, ?_⟩
      · cases u with
        | cons _ u => cases u <;> cases h
        | nil => cases h; exact ⟨n, by rw [e], by rw [e], by rw [e, hl]; simpa using isS⟩
      rw [show (ws Y C code base run i0 (n + 1)).log i = .sys m.kcall m.mem :: l by rw [hw]; exact put1_eq, e']
      exact .sys hs' hok'
    | @cpu a aux q hs =>
      have hq : ∃ q, CpuAt code base m q := ⟨q, hs⟩
      have eq : hq.choose = q := hs.uniq hq.choose_spec
      have ha : Y.Good i { a with wr := fun _ => none, oth := fun _ => none, mv := id, top := Y.hi i } ∧
          IsCpu q m (run (n + 1)) { a with wr := fun _ => none, oth := fun _ => none, mv := id, top := Y.hi i } :=
        ⟨⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h, fun _ _ => rfl, fun _ _ => rfl, rfl⟩, fun _ => rfl, fun _ => rfl, aux, by rw [← hm2]; cases q <;> rfl⟩
      have hw : ws Y C code base run i0 (n + 1) = { ws Y C code base run i0 n with
          log := put1 (ws Y C code base run i0 n).log i (.cpu q :: l)
          ans := put1 (ws Y C code base run i0 n).ans i
            (pick Y i (fun a => Y.Good i a ∧ IsCpu q m (run (n + 1)) a) :: (ws Y C code base run i0 n).ans i) } := by
        rw [wsE]; unfold WS.next; rw [if_neg (sysAt_no (len' := 0) hs.2.1 (by cases q <;> nofun)), dif_pos hq, hc, hl]; dsimp only; rw [hc, eq]
      have hk := kap_eq (Y := Y) (code := code) (base := base) (run := run) (i0 := i0) (n := n + 1) (j := i) (by rw [hw]; exact put1_eq)
      rw [ws_len, hl] at hk
      obtain ⟨_, _, aux', e'⟩ := (pick_spec (Y := Y) (j := i) (p := fun a => Y.Good i a ∧ IsCpu q m (run (n + 1)) a) ha).2
      refine ⟨[.cpu q], ⟨by rw [hw]; exact hc, by rw [hw], by rw [hw], fun k hk => by rw [hw]; exact put1_ne hk,
        by rw [hw, hl]; exact put1_eq, fun e h => by rw [List.mem_singleton.mp h]; exact ⟨id, id⟩, by rw [hw], fun u _ _ _ h => by cases u with | nil => cases h | cons _ u => cases u <;> cases h⟩, ?_⟩
      rw [show (ws Y C code base run i0 (n + 1)).log i = .cpu q :: l by rw [hw]; exact put1_eq, e', ← hk]
      exact .cpu hs

end

end Mvmproof
