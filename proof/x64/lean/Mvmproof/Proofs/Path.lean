import Mvmproof.Proofs.Others

/-!
# A whole run of the machine, and what each stack sees of it

`Mv` is one step of the machine with nothing left outside but the kernel and the clock: `jmp rax` goes where
RAX says.  `Exe` is a run, any run: `run n` the state after `n` steps.

A stack's theorem (`function_returns`) takes the answers from outside as settled in advance.  Here they are
read off the run: `WS.next` keeps, step by step, which stack is running, where each of the others left, and
what each has been answered; `kap` is all the answers one stack gets, `bgn` the machine when it was first
entered.  `seg` follows one stack's `ReachesK` along the run to its end or its next switch away.
-/
namespace Mvmproof
variable [Gca]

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

/-- No collection at a `call`, if there is none in the log at the end. -/
theorem ReachesK.no_gc {P : X → List KEv → Prop} (hP : ∀ m l, P m l → ∀ e ∈ l, ¬ e.isGc) {m1 : X}
    (h : ReachesK κ code base P m1 (.gc m :: l)) : False := by
  obtain ⟨_, _, hp, h2⟩ := h.ex
  exact hP _ _ hp _ (h2.subset (List.mem_cons_self ..)) trivial

theorem JmpAt.no_step (hj : JmpAt code base m) {m' : X} {l' : List KEv} : ¬ StepK κ code base m l m' l' := by
  intro h
  cases h with
  | step h =>
    obtain ⟨i, len, _, hf, hx⟩ := h
    rw [hj.2] at hf; cases hf; cases hx; rename_i h; exact h rfl
  | sys h | sse h => have := hj.2.symm.trans h.2; cases this
  | @cpu _ q _ h => have := hj.2.symm.trans h.2.1; cases q <;> cases this

/-- A run that says `P` at its end and, seen another way, `D k`: both, the log's length telling the end.  Without collections:
at a `call` one way may be past the collector, the other in it. -/
theorem ReachesK.all {σ : Type} {P : X → List KEv → Prop} {D : σ → List KEv → Prop} {N : Nat}
    (hP : ∀ m l, P m l → l.length = N) (hD : ∀ k l, D k l → l.length = N)
    (gP : ∀ m l, P m l → ∀ e ∈ l, ¬ e.isGc) (gD : ∀ k l, D k l → ∀ e ∈ l, ¬ e.isGc) (h : ReachesK κ code base P m l) :
    (∀ k, ReachesK κ code base (fun _ l => D k l) m l) → ReachesK κ code base (fun m l => P m l ∧ ∀ k, D k l) m l := by
  induction h with
  | done hp =>
    refine fun hk => .done ⟨hp, fun k => ?_⟩
    obtain ⟨_, l', h1, h2⟩ := (hk k).ex
    exact h2.eq_of_length (by rw [hP _ _ hp, hD _ _ h1]) ▸ h1
  | step he hs ih =>
    refine fun hk => .step he fun m' l' h' => ih m' l' h' fun k => ?_
    cases hk k with
    | done hd =>
      obtain ⟨_, l2, h1, h2⟩ := (hs m' l' h').ex
      have a := h'.suffix.length_le; have b := h2.length_le
      rw [hP _ _ h1, ← hD _ _ hd] at b
      exact .done (h'.suffix.eq_of_length (by omega) ▸ hd)
    | step _ h => exact h _ _ h'
    | away hj _ => exact absurd h' hj.no_step
    | gc _ h => exact (ReachesK.no_gc (fun _ => gD k) (h m')).elim
  | away hj hs ih =>
    refine fun hk => .away hj fun f => ih f fun k => ?_
    cases hk k with
    | done hd =>
      obtain ⟨_, l2, h1, h2⟩ := (hs f).ex
      have b := h2.length_le
      rw [hP _ _ h1, ← hD _ _ hd, List.length_cons] at b; omega
    | step he _ => obtain ⟨_, _, h⟩ := he; exact absurd h hj.no_step
    | away _ h => exact h f
    | gc _ h => exact (ReachesK.no_gc (fun _ => gD k) (h f)).elim
  | @gc m _ _ hs _ => exact fun _ => (ReachesK.no_gc gP (hs m)).elim

/-! ## The machine -/

/-- One step: an instruction; a switch's `jmp rax`; a system call that comes back, the kernel writing bytes of
`O` only (after a `clone`, as the parent); a question to the CPU. -/
inductive Mv (O : UInt64 → Prop) (code : List UInt8) (base : Nat) : X → X → Prop
  | step {m m' : X} : Step code base m m' → Mv O code base m m'
  | jmp {m : X} : JmpAt code base m → Mv O code base m { m with rip := (m.reg 0).toNat }
  | sys {m : X} {len : Nat} {a : Ans} {r11 : UInt64} {zf sf cf of : Bool} : SysAt code base m len → m.kcall.comes a.ret = true →
      (∀ x, a.wr x ≠ none → ∃ y, O y ∧ y.toNat = x) → Mv O code base m (m.back len a r11 zf sf cf of)
  | cpu {m : X} {a : Ans} {aux : UInt64} {q : CpuQ} : CpuAt code base m q → Mv O code base m (m.told a aux q)
  | sse {m : X} {i : FI} {len : Nat} : SseAt code base m i len → Mv O code base m (i.exec (m.rip + len) m)

/-- A run: whenever the machine has a step, it takes one. -/
def Exe (O : UInt64 → Prop) (code : List UInt8) (base : Nat) (run : Nat → X) : Prop :=
  ∀ n, (∃ m', Mv O code base (run n) m') → Mv O code base (run n) (run (n + 1))

open Classical in
/-- There is one, whatever the start. -/
theorem Exe.any (O : UInt64 → Prop) (code : List UInt8) (base : Nat) (m : X) : ∃ run, run 0 = m ∧ Exe O code base run := by
  let next := fun m => if h : ∃ m', Mv O code base m m' then h.choose else m
  have ok : ∀ m, (∃ m', Mv O code base m m') → Mv O code base m (next m) := fun m h => by
    show Mv O code base m (dite _ _ _); rw [dif_pos h]; exact h.choose_spec
  exact ⟨fun n => n.rec m fun _ => next, rfl, fun n h => ok _ h⟩

/-! ## The stacks -/

/-- Where everything is: each stack's bytes `[lo, hi)` and its window `fs`, and the collector's tables. -/
structure Lay (ι : Type) where
  lo : ι → Nat
  hi : ι → Nat
  fs : ι → UInt64
  tab : UInt64 → Prop

namespace Lay
variable {ι : Type} (Y : Lay ι)

def stk (j : ι) (x : UInt64) : Prop := Y.lo j ≤ x.toNat ∧ x.toNat < Y.hi j
/-- a byte of `j`'s handler frames -/
def win (j : ι) (x : UInt64) : Prop := hByte (x - Y.fs j).toNat
/-- `j`'s own bytes -/
def own (j : ι) (x : UInt64) : Prop := Y.stk j x ∨ Y.win j x
/-- not the program's -/
def T (x : UInt64) : Prop := Y.tab x ∨ ∃ j, Y.own j x
/-- the program's -/
def O (x : UInt64) : Prop := ¬ Y.T x

/-- All apart. -/
structure Ok : Prop where
  stk : ∀ {j k x}, j ≠ k → Y.stk j x → ¬ Y.stk k x
  win : ∀ {j k x}, j ≠ k → Y.win j x → ¬ Y.win k x
  sw : ∀ {j k x}, Y.stk j x → ¬ Y.win k x
  ts : ∀ {j x}, Y.tab x → ¬ Y.own j x

/-- What stack `j`'s run is told. -/
def env (j : ι) (κ : Nat → Ans) : Env :=
  { lo := Y.lo j, hi := Y.hi j, T := fun x => Y.T x ∧ ¬ Y.stk j x, fs := Y.fs j, kern := κ, tab := Y.tab }

/-- The same, `k`'s bytes counted as the program's. -/
def env2 (j k : ι) (κ : Nat → Ans) : Env := { Y.env j κ with T := fun x => (Y.T x ∧ ¬ Y.stk j x) ∧ ¬ Y.own k x }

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

theorem env2_O (hY : Y.Ok) (hjk : k ≠ j) {x : UInt64} (h : Y.O x ∨ Y.own k x) : (Y.env2 j k κ).O x := by
  rcases h with h | h
  · have := (env_O (j := j) (κ := κ)).mpr h; exact ⟨this.1, fun hx => this.2 hx.1⟩
  · refine ⟨nstk fun hs => ?_, fun hx => hx.2 h⟩
    rcases h with h | h
    · exact hY.stk hjk h hs
    · exact hY.sw hs h

theorem env_H (hY : Y.Ok) {x : UInt64} : (Y.env j κ).H x ↔ Y.win j x :=
  ⟨fun h => h.2.1, fun h => ⟨⟨.inr ⟨j, .inr h⟩, fun hs => hY.sw hs h⟩, h, nstk fun hs => hY.sw hs h⟩⟩

theorem env_apart : (Y.env j κ).Apart := fun _ h => nstk h.2
theorem env2_apart : (Y.env2 j k κ).Apart := fun _ h => nstk h.1.2

theorem win_at {o : Nat} (ho : hByte o) : Y.win j (Y.fs j + UInt64.ofNat o) := by
  unfold win
  have : (Y.fs j + UInt64.ofNat o - Y.fs j).toNat = o := by
    rw [UInt64.add_comm, UInt64.add_sub_cancel, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    unfold hByte at ho; omega
  rwa [this]

theorem env_hw (hY : Y.Ok) : (Y.env j κ).Hw := fun _ ho => (env_H hY).mpr (win_at ho)
theorem env2_hw (hY : Y.Ok) (hjk : k ≠ j) : (Y.env2 j k κ).Hw := fun o ho => by
  have h : Y.win j _ := win_at (j := j) ho
  have := (env_H (κ := κ) hY).mpr h
  exact ⟨⟨this.1, fun hk => by
    rcases hk with hk | hk
    · exact hY.sw hk h
    · exact hY.win hjk hk h⟩, this.2⟩

/-- The answers `j` may get: a kernel that writes the program's bytes, others that write none of `j`'s; and no
collections, for now. -/
def Good (Y : Lay ι) (j : ι) (a : Ans) : Prop :=
  (∀ x, a.wr x ≠ none → ∃ y, Y.O y ∧ y.toNat = x) ∧ (Y.env j fun _ => { ret := 0 }).aside a ∧ a.mv = id ∧ a.top = 0

theorem Good.nil : Y.Good j { ret := 0 } := ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h, rfl, rfl⟩
end Lay

/-! ## The answers, read off the run -/

/-- `f` with `v` at `i`. -/
def put1 {ι α : Type} [DecidableEq ι] (f : ι → α) (i : ι) (v : α) : ι → α := fun j => if j = i then v else f j

theorem put1_eq {ι α : Type} [DecidableEq ι] {f : ι → α} {i : ι} {v : α} : put1 f i v i = v := if_pos rfl
theorem put1_ne {ι α : Type} [DecidableEq ι] {f : ι → α} {i j : ι} {v : α} (h : j ≠ i) : put1 f i v j = f j := if_neg h

/-- The stack running; the machine when each was first entered (none yet: `none`), and when each last left;
each one's log and answers, the last first. -/
structure WS (ι : Type) where
  cur : ι
  beg : ι → Option X
  left : ι → X
  log : ι → List KEv
  ans : ι → List Ans

/-- `a` is the kernel's answer that takes `m` to `m'`. -/
def IsSys (O : UInt64 → Prop) (code : List UInt8) (base : Nat) (m m' : X) (a : Ans) : Prop :=
  (∀ x, a.wr x ≠ none → ∃ y, O y ∧ y.toNat = x) ∧ (∀ x, a.oth x = none) ∧
    m.kcall.comes a.ret = true ∧ ∃ len r11 zf sf cf of, SysAt code base m len ∧ m' = m.back len a r11 zf sf cf of

def IsCpu (q : CpuQ) (m m' : X) (a : Ans) : Prop := (∀ x, a.wr x = none) ∧ (∀ x, a.oth x = none) ∧ ∃ aux, m' = m.told a aux q

/-- The answer to a switch away at `p` that comes back at `m'`. -/
def backA (p m' : X) : Ans :=
  { ret := 0, oth := fun x => if m'.mem x = p.mem x then none else some (m'.mem x), reg := m'.reg, fs := m'.fs, gs := m'.gs }

theorem backA_landed {p m' : X} (h : m'.rip = (m'.reg 0).toNat) : p.landed (backA p m') m' = m' := by
  have : (backA p m').oput p.mem = m'.mem := by
    funext x; unfold Ans.oput backA; dsimp only; split <;> simp_all
  unfold X.landed
  rw [this]; show ({ m' with rip := _, reg := m'.reg, mem := m'.mem, fs := m'.fs, gs := m'.gs } : X) = m'
  rw [show ((backA p m').reg 0).toNat = m'.rip from h.symm]

section
variable {ι : Type} [DecidableEq ι] (Y : Lay ι) (code : List UInt8) (base : Nat)

open Classical in
/-- The choice, if there is one, that is good for `j`. -/
noncomputable def pick (p : Ans → Prop) : Ans := if h : ∃ a, p a then h.choose else { ret := 0 }

open Classical in
/-- The stack a switch goes to: the one RSP is in. -/
noncomputable def goes (m : X) (cur : ι) : ι := if h : ∃ j, Y.stk j (m.reg 4) then h.choose else cur

open Classical in
/-- The bookkeeping of the step from `m` to `m'`. -/
noncomputable def WS.next (m m' : X) (w : WS ι) : WS ι :=
  if ∃ len, SysAt code base m len then
    { w with log := put1 w.log w.cur (.sys m.kcall m.mem :: w.log w.cur)
             ans := put1 w.ans w.cur (pick (fun a => Y.Good w.cur a ∧ IsSys Y.O code base m m' a) :: w.ans w.cur) }
  else if h : ∃ q, CpuAt code base m q then
    { w with log := put1 w.log w.cur (.cpu h.choose :: w.log w.cur)
             ans := put1 w.ans w.cur (pick (fun a => Y.Good w.cur a ∧ IsCpu h.choose m m' a) :: w.ans w.cur) }
  else if JmpAt code base m then
    let j := goes Y m w.cur
    let left := put1 w.left w.cur m
    if (w.beg j).isSome then
      { cur := j, beg := w.beg, left := left, log := put1 w.log j (.away (left j) :: w.log j)
        ans := put1 w.ans j (pick (fun a => Y.Good j a ∧ a = backA (left j) m') :: w.ans j) }
    else { w with cur := j, beg := put1 w.beg j (some m'), left := left }
  else w

variable (run : Nat → X) (i0 : ι)

/-- After `n` steps, stack `i0` running first. -/
noncomputable def ws : Nat → WS ι
  | 0 => ⟨i0, put1 (fun _ => none) i0 (some (run 0)), fun _ => run 0, fun _ => [], fun _ => []⟩
  | n + 1 => (ws n).next Y code base (run n) (run (n + 1))

open Classical in
/-- All the answers `j` gets, its `k`-th. -/
noncomputable def kap (j : ι) (k : Nat) : Ans :=
  if h : ∃ a n, ((ws Y code base run i0 n).ans j).reverse[k]? = some a then h.choose else { ret := 0 }

open Classical in
/-- The machine when `j` was first entered. -/
noncomputable def bgn (j : ι) : X := if h : ∃ m n, (ws Y code base run i0 n).beg j = some m then h.choose else run 0

variable {Y code base run i0}

theorem pick_good {j : ι} {p : Ans → Prop} : Y.Good j (pick fun a => Y.Good j a ∧ p a) := by
  unfold pick; split
  · rename_i h; exact h.choose_spec.1
  · exact .nil

theorem pick_spec {p : Ans → Prop} {a : Ans} (h : p a) : p (pick p) := by
  unfold pick; rw [dif_pos ⟨a, h⟩]; exact (⟨a, h⟩ : ∃ a, p a).choose_spec

theorem next_ans (m m' : X) (w : WS ι) (j : ι) : (w.next Y code base m m').ans j = w.ans j ∨
    ∃ a, Y.Good j a ∧ (w.next Y code base m m').ans j = a :: w.ans j := by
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
  · exact .inl rfl

theorem next_len (m m' : X) {w : WS ι} (h : ∀ j, (w.ans j).length = (w.log j).length) (j : ι) :
    ((w.next Y code base m m').ans j).length = ((w.next Y code base m m').log j).length := by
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
  · exact h j

theorem ws_len (n : Nat) (j : ι) : ((ws Y code base run i0 n).ans j).length = ((ws Y code base run i0 n).log j).length := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => exact next_len _ _ ih j

theorem ws_ans_mono {n n' : Nat} (h : n ≤ n') (j : ι) : (ws Y code base run i0 n).ans j <:+ (ws Y code base run i0 n').ans j := by
  induction h with
  | refl => exact List.suffix_rfl
  | step _ ih =>
    refine ih.trans ?_
    rcases next_ans (Y := Y) (code := code) (base := base) (run _) (run _) (ws Y code base run i0 _) j with e | ⟨a, _, e⟩
    · exact (show (ws Y code base run i0 (_ + 1)).ans j = _ from e) ▸ List.suffix_rfl
    · exact (show (ws Y code base run i0 (_ + 1)).ans j = _ from e) ▸ List.suffix_cons ..

theorem ws_good (n : Nat) (j : ι) : ∀ a ∈ (ws Y code base run i0 n).ans j, Y.Good j a := by
  induction n with
  | zero => intro a h; cases h
  | succ n ih =>
    intro a ha
    rcases next_ans (Y := Y) (code := code) (base := base) (run n) (run (n + 1)) (ws Y code base run i0 n) j with e | ⟨b, hb, e⟩
    · exact ih a ((show (ws Y code base run i0 (n + 1)).ans j = _ from e) ▸ ha)
    · rw [show (ws Y code base run i0 (n + 1)).ans j = _ from e] at ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact hb
      · exact ih a h

/-- Whatever the run, the answers are good ones. -/
theorem kap_good (j : ι) (k : Nat) : Y.Good j (kap Y code base run i0 j k) := by
  unfold kap; split
  · rename_i h
    obtain ⟨n, hn⟩ := h.choose_spec
    exact ws_good n j _ (List.mem_reverse.mp (List.mem_of_getElem? hn))
  · exact .nil

theorem get_mono {n n' k : Nat} {j : ι} {a : Ans} (h : n ≤ n') (ha : ((ws Y code base run i0 n).ans j).reverse[k]? = some a) :
    ((ws Y code base run i0 n').ans j).reverse[k]? = some a := by
  obtain ⟨t, ht⟩ := ws_ans_mono (Y := Y) (code := code) (base := base) (run := run) (i0 := i0) h j
  rw [← ht, List.reverse_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]; exact ha

/-- The answer just given is the one `kap` has at its place. -/
theorem kap_eq {n : Nat} {j : ι} {a : Ans} {t : List Ans} (h : (ws Y code base run i0 n).ans j = a :: t) :
    kap Y code base run i0 j t.length = a := by
  have ha : ((ws Y code base run i0 n).ans j).reverse[t.length]? = some a := by
    rw [h, List.reverse_cons, ← List.length_reverse (as := t), List.getElem?_concat_length]
  have hx : ∃ a n, ((ws Y code base run i0 n).ans j).reverse[t.length]? = some a := ⟨a, n, ha⟩
  unfold kap; rw [dif_pos hx]
  obtain ⟨n', hn⟩ := hx.choose_spec
  have h1 := get_mono (Nat.le_max_left n n') ha
  have h2 := get_mono (Nat.le_max_right n n') hn
  exact Option.some.inj (h2.symm.trans h1)

theorem next_beg {m m' : X} {w : WS ι} {j : ι} {x : X} (h : w.beg j = some x) : (w.next Y code base m m').beg j = some x := by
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
  · exact h

theorem beg_mono {n n' : Nat} {j : ι} {x : X} (h : n ≤ n') (hx : (ws Y code base run i0 n).beg j = some x) :
    (ws Y code base run i0 n').beg j = some x := by
  induction h with
  | refl => exact hx
  | step _ ih => exact next_beg ih

theorem bgn_eq {n : Nat} {j : ι} {x : X} (h : (ws Y code base run i0 n).beg j = some x) : bgn Y code base run i0 j = x := by
  have hx : ∃ m n, (ws Y code base run i0 n).beg j = some m := ⟨x, n, h⟩
  unfold bgn; rw [dif_pos hx]
  obtain ⟨n', hn⟩ := hx.choose_spec
  exact Option.some.inj ((beg_mono (Nat.le_max_right n n') hn).symm.trans (beg_mono (Nat.le_max_left n n') h))

/-! ## One stack's run, along the machine's -/

def KEv.isAway : KEv → Prop
  | .away _ => True
  | _ => False

/-- While `i` runs, from step `n` to step `n'`: only `i`'s log grew, by `es`, none of them switches. -/
structure Along (Y : Lay ι) (code : List UInt8) (base : Nat) (run : Nat → X) (i0 i : ι) (n n' : Nat) (es : List KEv) : Prop where
  cur : (ws Y code base run i0 n').cur = i
  beg : (ws Y code base run i0 n').beg = (ws Y code base run i0 n).beg
  left : (ws Y code base run i0 n').left = (ws Y code base run i0 n).left
  oth : ∀ k, k ≠ i → (ws Y code base run i0 n').log k = (ws Y code base run i0 n).log k
  log : (ws Y code base run i0 n').log i = es ++ (ws Y code base run i0 n).log i
  no : ∀ e ∈ es, ¬ e.isAway
  /-- the answer to each system call is what the machine came back with -/
  sys : ∀ a c M b, es = a ++ .sys c M :: b → ∃ k, (run k).kcall = c ∧ (run k).mem = M ∧
    IsSys Y.O code base (run k) (run (k + 1)) (kap Y code base run i0 i (b.length + ((ws Y code base run i0 n).log i).length))

theorem sysAt_no {m : X} {i : Instr} {len len' : Nat} (hf : fetch m.rip (code.drop (m.rip - base)) = some (i, len))
    (hi : i ≠ .syscall) : ¬ ∃ len, SysAt code base m len := fun ⟨_, h⟩ => by
  have := hf.symm.trans h.2; cases this; exact hi rfl
theorem cpuAt_no {m : X} {i : Instr} {len : Nat} (hf : fetch m.rip (code.drop (m.rip - base)) = some (i, len))
    (hi : i ≠ .rdtscp) (hi' : i ≠ .cpuid) : ¬ ∃ q, CpuAt code base m q := fun ⟨q, h⟩ => by
  have := hf.symm.trans h.2.1; cases q <;> cases this
  · exact hi rfl
  · exact hi' rfl
theorem jmpAt_no {m : X} {i : Instr} {len : Nat} (hf : fetch m.rip (code.drop (m.rip - base)) = some (i, len))
    (hi : i ≠ .jmpReg 0) : ¬ JmpAt code base m := fun h => by
  have := hf.symm.trans h.2; cases this; exact hi rfl

theorem seg (hx : Exe Y.O code base run) {i : ι} {P : X → List KEv → Prop} {m : X} {l : List KEv} (gP : ∀ m l, P m l → ∀ e ∈ l, ¬ e.isGc)
    (h : ReachesK (kap Y code base run i0 i) code base P m l) : ∀ n, run n = m → (ws Y code base run i0 n).cur = i →
      (ws Y code base run i0 n).log i = l → ∃ n' es, Along Y code base run i0 i n n' es ∧
        (P (run n') ((ws Y code base run i0 n').log i) ∨ (JmpAt code base (run n') ∧
          ∀ f, ReachesK (kap Y code base run i0 i) code base P
            ((run n').landed (kap Y code base run i0 i ((ws Y code base run i0 n').log i).length) f)
            (.away (run n') :: (ws Y code base run i0 n').log i))) := by
  have here : ∀ n, (ws Y code base run i0 n).cur = i → Along Y code base run i0 i n n [] := fun n hc =>
    ⟨hc, rfl, rfl, fun _ _ => rfl, rfl, (fun _ h => nomatch h), fun a _ _ _ h => by cases a <;> cases h⟩
  induction h with
  | done hp => intro n e hc hl; exact ⟨n, [], here n hc, .inl (by rw [e, hl]; exact hp)⟩
  | @gc m _ _ hs _ => exact (ReachesK.no_gc gP (hs m)).elim
  | away hj ht _ => intro n e hc hl; exact ⟨n, [], here n hc, .inr ⟨by rw [e]; exact hj, by rw [e, hl]; exact ht⟩⟩
  | @step m l he _ ih =>
    intro n e hc hl
    -- the machine has a step, and takes it
    have mv : Mv Y.O code base m (run (n + 1)) := e ▸ hx n (by
      rw [e]; obtain ⟨m', l', hs⟩ := he
      cases hs with
      | step h => exact ⟨_, .step h⟩
      | sys h1 h2 => exact ⟨_, .sys (a := { ret := (kap Y code base run i0 i l.length).ret }) (r11 := 0) (zf := false) (sf := false) (cf := false) (of := false) h1 h2 fun _ h => absurd rfl h⟩
      | cpu h => exact ⟨_, .cpu (a := { ret := 0 }) (aux := 0) h⟩
      | sse h => exact ⟨_, .sse h⟩)
    have wsE : ws Y code base run i0 (n + 1) = (ws Y code base run i0 n).next Y code base m (run (n + 1)) := by rw [← e]; rfl
    suffices key : ∃ es, Along Y code base run i0 i n (n + 1) es ∧
        StepK (kap Y code base run i0 i) code base m l (run (n + 1)) ((ws Y code base run i0 (n + 1)).log i) by
      obtain ⟨es, a, hs⟩ := key
      obtain ⟨n', es', b, hb⟩ := ih _ _ hs (n + 1) rfl a.cur rfl
      refine ⟨n', es' ++ es, ⟨b.cur, b.beg.trans a.beg, b.left.trans a.left, fun k hk => (b.oth k hk).trans (a.oth k hk),
        by rw [b.log, a.log, List.append_assoc], fun e he => ?_, fun u c M v h => ?_⟩, hb⟩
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
    have quiet : (¬ ∃ len, SysAt code base m len) → (¬ ∃ q, CpuAt code base m q) → ¬ JmpAt code base m →
        ws Y code base run i0 (n + 1) = ws Y code base run i0 n := fun h1 h2 h3 => by
      rw [wsE]; unfold WS.next; rw [if_neg h1, dif_neg h2, if_neg h3]
    obtain ⟨m2, hm2⟩ : ∃ m2, m2 = run (n + 1) := ⟨_, rfl⟩
    rw [← hm2] at mv
    cases mv with
    | step hs =>
      obtain ⟨i', len, hb, hf, hexec⟩ := hs
      have q := quiet (sysAt_no (len' := 0) hf (by rintro rfl; cases hexec)) (cpuAt_no hf (by rintro rfl; cases hexec) (by rintro rfl; cases hexec))
        (jmpAt_no hf (by rintro rfl; cases hexec; rename_i h; exact h rfl))
      exact ⟨[], ⟨by rw [q]; exact hc, by rw [q], by rw [q], fun _ _ => by rw [q], by rw [q]; rfl, (fun _ h => nomatch h), fun a _ _ _ h => by cases a <;> cases h⟩,
        by rw [q, hl, ← hm2]; exact .step ⟨i', len, hb, hf, hexec⟩⟩
    | jmp hj => obtain ⟨_, _, h⟩ := he; exact absurd h hj.no_step
    | sse hs =>
      have q := quiet (sysAt_no (len' := 0) hs.2 nofun) (cpuAt_no hs.2 nofun nofun) (jmpAt_no hs.2 nofun)
      exact ⟨[], ⟨by rw [q]; exact hc, by rw [q], by rw [q], fun _ _ => by rw [q], by rw [q]; rfl, (fun _ h => nomatch h), fun a _ _ _ h => by cases a <;> cases h⟩,
        by rw [q, hl, ← hm2]; exact .sse hs⟩
    | @sys len a r11 zf sf cf of hs hok hwr =>
      have ha : Y.Good i { a with oth := fun _ => none, mv := id, top := 0 } ∧ IsSys Y.O code base m (run (n + 1)) { a with oth := fun _ => none, mv := id, top := 0 } := by
        refine ⟨⟨hwr, fun _ h => absurd rfl h, rfl, rfl⟩, hwr, fun _ => rfl, hok, len, r11, zf, sf, cf, of, hs, ?_⟩
        rw [← hm2]; unfold X.back Ans.on Ans.put; split <;> rfl
      have hw : ws Y code base run i0 (n + 1) = { ws Y code base run i0 n with
          log := put1 (ws Y code base run i0 n).log i (.sys m.kcall m.mem :: l)
          ans := put1 (ws Y code base run i0 n).ans i
            (pick (fun a => Y.Good i a ∧ IsSys Y.O code base m (run (n + 1)) a) :: (ws Y code base run i0 n).ans i) } := by
        rw [wsE]; unfold WS.next; rw [if_pos ⟨len, hs⟩, hc, hl]; dsimp only; rw [hc]
      have hk := kap_eq (Y := Y) (code := code) (base := base) (run := run) (i0 := i0) (n := n + 1) (j := i) (by rw [hw]; exact put1_eq)
      rw [ws_len, hl] at hk
      have isS := (pick_spec (p := fun a => Y.Good i a ∧ IsSys Y.O code base m (run (n + 1)) a) ha).2
      rw [← hk] at isS
      obtain ⟨_, _, hok', len', r', z', s', c', o', hs', e'⟩ := id isS
      refine ⟨[.sys m.kcall m.mem], ⟨by rw [hw]; exact hc, by rw [hw], by rw [hw], fun k hk => by rw [hw]; exact put1_ne hk,
        by rw [hw, hl]; exact put1_eq, fun e h => by rw [List.mem_singleton.mp h]; exact id, fun u c M v h => ?_⟩, ?_⟩
      · cases u with
        | cons _ u => cases u <;> cases h
        | nil => cases h; exact ⟨n, by rw [e], by rw [e], by rw [e, hl]; simpa using isS⟩
      rw [show (ws Y code base run i0 (n + 1)).log i = .sys m.kcall m.mem :: l by rw [hw]; exact put1_eq, e']
      exact .sys hs' hok'
    | @cpu a aux q hs =>
      have hq : ∃ q, CpuAt code base m q := ⟨q, hs⟩
      have eq : hq.choose = q := hs.uniq hq.choose_spec
      have ha : Y.Good i { a with wr := fun _ => none, oth := fun _ => none, mv := id, top := 0 } ∧
          IsCpu q m (run (n + 1)) { a with wr := fun _ => none, oth := fun _ => none, mv := id, top := 0 } :=
        ⟨⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h, rfl, rfl⟩, fun _ => rfl, fun _ => rfl, aux, by rw [← hm2]; cases q <;> rfl⟩
      have hw : ws Y code base run i0 (n + 1) = { ws Y code base run i0 n with
          log := put1 (ws Y code base run i0 n).log i (.cpu q :: l)
          ans := put1 (ws Y code base run i0 n).ans i
            (pick (fun a => Y.Good i a ∧ IsCpu q m (run (n + 1)) a) :: (ws Y code base run i0 n).ans i) } := by
        rw [wsE]; unfold WS.next; rw [if_neg (sysAt_no (len' := 0) hs.2.1 (by cases q <;> nofun)), dif_pos hq, hc, hl]; dsimp only; rw [hc, eq]
      have hk := kap_eq (Y := Y) (code := code) (base := base) (run := run) (i0 := i0) (n := n + 1) (j := i) (by rw [hw]; exact put1_eq)
      rw [ws_len, hl] at hk
      obtain ⟨_, _, aux', e'⟩ := (pick_spec (p := fun a => Y.Good i a ∧ IsCpu q m (run (n + 1)) a) ha).2
      refine ⟨[.cpu q], ⟨by rw [hw]; exact hc, by rw [hw], by rw [hw], fun k hk => by rw [hw]; exact put1_ne hk,
        by rw [hw, hl]; exact put1_eq, fun e h => by rw [List.mem_singleton.mp h]; exact id, fun u _ _ _ h => by cases u with | nil => cases h | cons _ u => cases u <;> cases h⟩, ?_⟩
      rw [show (ws Y code base run i0 (n + 1)).log i = .cpu q :: l by rw [hw]; exact put1_eq, e', ← hk]
      exact .cpu hs

end

end Mvmproof
