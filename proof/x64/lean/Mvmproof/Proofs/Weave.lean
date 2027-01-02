import Mvmproof.Proofs.Opt
import Mvmproof.Proofs.Path

/-!
# Several stacks, one machine

`function_returns` is about one stack: what runs between a switch away and the switch back is an answer from
outside, assumed to leave this stack alone.  `weave` is about them all.  The machine's run is any run
(`Exe`: a `jmp rax` goes where RAX says), and each stack's answers are what the others really did in it.

What is asked is about the specs only (`Weave`).  `Chain` is where the specs' own switches can lead.  Each
stack's function has a run from any start it can be given there (`runs`), a switch goes to a stack that is
there (`to`), and that one goes on from it (`stays`).  That the others wrote no byte of a stack while it was away is
not asked: it is proved, from their runs (`Runs.kept`).

A collection by one stack moves the words of the others that wait (`Lay.Coll`, what is asked of the collector): that it finds their RSPs, as
they were when they left, is asked of the specs (`scan`).  So a run may also end at a call of the collector that has no answer (`Starved`).

The stacks are fixed before the start: their windows made, no handler armed that is not in `Strand.L`.
-/
namespace Mvmproof
variable [Gca] [Hosted]

def Ev.isAway : Ev → Prop
  | .away .. => True
  | _ => False

/-- The next switch away after `l0` in the log `w` is `e`, `l` the log before it. -/
def Next (w l0 : List Ev) (e : Ev) (l : List Ev) : Prop :=
  ∃ es, l = es ++ l0 ∧ (e :: l) <:+ w ∧ ∀ e ∈ es, ¬ e.isAway

/-- What a stack starts from: the machine when it is first entered. -/
structure Stt where
  reg : Nat → UInt64
  mem : Nat → UInt8
  sb : Bases

def X.stt (m : X) : Stt := ⟨m.reg, m.mem, m.sb⟩

/-- The registers all known, the spilled vregs not (`spilled`). -/
def Stt.s (s : Stt) : S := ⟨fun v => match phys v with | some p => s.reg p | none => 0, none, none, s.mem⟩

def Stt.act (s : Stt) (h : Nat) : Act := ⟨s.s.clobber, [], fun _ => none, [], none, h, h, [], fun _ => none, s.sb⟩

/-- A stack: the function it begins with, the bytes free below the return address then, and the handlers
armed then, `h` of them, their frames `L`. -/
structure Strand where
  f : Nat
  z : Nat
  h : Nat
  L : List Hfr

section
variable {ι : Type} [DecidableEq ι]

/-- How the specs' switches can go: `hh j` is `j`'s log when it was last entered (`none`: not yet), and the
stack given is the one entered.  `κ` is what each stack is answered, `st` what each starts from.  A switch goes
to the stack its RSP is in, and hands it the registers, the program's memory and the bases the leaving stack
left. -/
inductive Chain (Y : Lay ι) (ent obj : Nat → Nat) (D : ι → Strand) (R : ι → Ends) (κ : ι → Nat → Ans) (st : ι → Stt) (i0 : ι) : (ι → Option (List Ev)) → ι → Prop
  | start : Chain Y ent obj D R κ st i0 (put1 (fun _ => none) i0 (some [])) i0
  | back {hh i j li lj a r M b l a' r' M' b' l' sp} : Chain Y ent obj D R κ st i0 hh i → hh i = some li → Next (R i).log li (.away a r M b) l →
      r 4 = some sp → Y.stk j sp → hh j = some lj → Next (R j).log lj (.away a' r' M' b') l' →
      (∀ p w, r p = some w → (κ j l'.length).reg p = w) →
      (∀ x, Y.O x → (κ j l'.length).oput M' x.toNat = M x.toNat) →
      (⟨(κ j l'.length).fs, (κ j l'.length).gs⟩ : Bases) = b →
      Chain Y ent obj D R κ st i0 (put1 hh j (some (.away a' r' M' b' :: l'))) j
  | first {hh i j li a r M b l sp ip} : Chain Y ent obj D R κ st i0 hh i → hh i = some li → Next (R i).log li (.away a r M b) l →
      r 4 = some sp → sp.toNat = Y.lo j + (D j).z → r 0 = some ip → (ip.toNat = ent (D j).f ∨ ip.toNat = obj (D j).f) → hh j = none →
      (∀ p w, r p = some w → (st j).reg p = w) → (∀ x, Y.O x → (st j).mem x.toNat = M x.toNat) → (st j).sb = b →
      Chain Y ent obj D R κ st i0 (put1 hh j (some [])) j

/-- What is asked of the stacks `D` in the layout `Y`, the machine starting at `m0` in `i0`.  (`to`: the RSP the collector finds for the stack
entered is not above the one it is entered with.) -/
structure Weave (Y : Lay ι) (P : Prog) (gc : Bool) (ent obj : Nat → Nat) (D : ι → Strand)
    (R : ι → (Nat → Ans) → Stt → Ends) (i0 : ι) (m0 : X) : Prop where
  ok : Y.Ok
  cfg : gc = true → ∀ a ∈ cfgWords, ∀ i : Nat, i < 8 → Y.O (a + i.toUInt64)
  size : ∀ j, Y.lo j + (D j).z + 8 ≤ Y.hi j ∧ Y.hi j < 2 ^ 64
  al : ∀ j, (Y.lo j + (D j).z) % 8 = 0
  win : ∀ j, (D j).L.length = (D j).h + 1 ∧ (D j).h ≤ 512 ∧ Win (Y.fs j) (D j).L m0.mem
  /-- the words above the outermost frames are as they should be -/
  tw : ∀ j, Y.lo j + (D j).z ≤ Y.tp j ∧ Y.V j m0.mem
  sp0 : (m0.reg 4).toNat = Y.lo i0 + (D i0).z
  ip0 : m0.rip = ent (D i0).f ∨ m0.rip = obj (D i0).f
  runs : ∀ κ st, (∀ j k, Y.Good j (κ j k)) → st i0 = m0.stt → ∀ {hh j},
    Chain Y ent obj D (fun j => R j (κ j) (st j)) κ st i0 hh j → hh j = some [] → ((st j).reg 4).toNat = Y.lo j + (D j).z →
    Runs (Y.env j (κ j)) P gc (D j).f 0 (D j).z ((st j).act (D j).h) spilled (R j (κ j) (st j))
  /-- a switch's RSP and address are those of a stack not yet begun, or it is into one that is away -/
  to : ∀ κ st, (∀ j k, Y.Good j (κ j k)) → st i0 = m0.stt → ∀ {hh i li a r M b l},
    Chain Y ent obj D (fun j => R j (κ j) (st j)) κ st i0 hh i → hh i = some li → Next (R i (κ i) (st i)).log li (.away a r M b) l →
    ∃ sp ip j, r 4 = some sp ∧ r 0 = some ip ∧
      ((hh j = none ∧ sp.toNat = Y.lo j + (D j).z ∧ (ip.toNat = ent (D j).f ∨ ip.toNat = obj (D j).f)) ∨ (hh j ≠ none ∧ Y.stk j sp ∧
        ∀ {lj a' r' M' b' l'}, hh j = some lj → Next (R j (κ j) (st j)).log lj (.away a' r' M' b') l' → ∃ s, Y.par j M' = some s ∧ s ≤ sp.toNat))
  /-- at a collection FS is the running stack's, and the collector finds the RSP of each stack that waits as it was when that left -/
  scan : ∀ κ st, (∀ j k, Y.Good j (κ j k)) → st i0 = m0.stt → ∀ {hh i li r M b l},
    Chain Y ent obj D (fun j => R j (κ j) (st j)) κ st i0 hh i → hh i = some li → Next (R i (κ i) (st i)).log li (.gc r M b) l →
    b.fs = Y.fs i ∧ ∀ {k lk a' r' M' b' l' s}, k ≠ i → hh k = some lk → Next (R k (κ k) (st k)).log lk (.away a' r' M' b') l' →
      Y.par k M' = some s → Y.par k M = some s
  /-- and the stack entered goes on -/
  stays : ∀ κ st, (∀ j k, Y.Good j (κ j k)) → st i0 = m0.stt → ∀ {hh i l},
    Chain Y ent obj D (fun j => R j (κ j) (st j)) κ st i0 hh i → hh i = some l → R i (κ i) (st i) ≠ .off l

/-- The stacks' runs are of the bytecode's program: the code is what the translator makes of it. -/
theorem Weave.opt {Y : Lay ι} {P : Prog} {gc : Bool} {ent obj : Nat → Nat} {D : ι → Strand} {R : ι → (Nat → Ans) → Stt → Ends}
    {i0 : ι} {m0 : X} (h : Weave Y P gc ent obj D R i0 m0) : Weave Y (optP P) gc ent obj D R i0 m0 :=
  { h with runs := fun κ st h1 h2 _ _ hc h3 h4 => (h.runs κ st h1 h2 hc h3 h4).opt }

/-! ## Lists -/

theorem suffix_unique {α : Type} {a b w : List α} (ha : a <:+ w) (hb : b <:+ w) (h : a.length = b.length) : a = b :=
  (List.suffix_of_suffix_length_le ha hb (Nat.le_of_eq h)).eq_of_length h

theorem LogOk.split {O S : UInt64 → Prop} {fs : UInt64} {V : (Nat → UInt8) → Prop} : ∀ {a : List KEv} {w : List Ev} {b : List KEv}, LogOk O S fs V w (a ++ b) →
    LogOk O S fs V (w.take a.length) a ∧ LogOk O S fs V (w.drop a.length) b
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, _, h => ⟨⟨h.1, (LogOk.split h.2).1⟩, (LogOk.split h.2).2⟩

theorem LogOk.quiet {O S : UInt64 → Prop} {fs : UInt64} {V : (Nat → UInt8) → Prop} : ∀ {w : List Ev} {l : List KEv}, LogOk O S fs V w l → (∀ e ∈ l, ¬ e.isAway ∧ ¬ e.isGc) →
    ∀ e ∈ w, ¬ e.isAway ∧ ¬ e.isGc
  | [], _, _, _ => fun _ h => nomatch h
  | v :: w, e :: l, h, hn => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · have := hn e (List.mem_cons_self ..)
      have h1 := h.1
      cases x <;> first | exact ⟨id, id⟩ | skip
      · cases e <;> first | exact h1.elim | exact absurd trivial this.1
      · cases e <;> first | exact h1.elim | exact absurd trivial this.2
    · exact LogOk.quiet h.2 (fun e he => hn e (List.mem_cons_of_mem _ he)) x hx

theorem KeptL.tail {O : UInt64 → Prop} {κ : Nat → Ans} {M0 : Nat → UInt8} : ∀ {a b : List Ev}, KeptL O κ M0 (a ++ b) → KeptL O κ M0 b
  | [], _, h => h
  | e :: a, _, h => KeptL.tail (a := a) (by cases e <;> first | exact h.2 | exact h)

theorem lastM_skip {κ : Nat → Ans} {M0 : Nat → UInt8} : ∀ {a b : List Ev}, (∀ e ∈ a, ¬ e.isAway ∧ ¬ e.isGc) → lastM κ M0 (a ++ b) = lastM κ M0 b
  | [], _, _ => rfl
  | e :: a, b, h => by
    obtain ⟨h1, g1⟩ := h e (List.mem_cons_self ..)
    have h2 := lastM_skip (κ := κ) (M0 := M0) (a := a) (b := b) fun e he => h e (List.mem_cons_of_mem _ he)
    cases e <;> first | exact h2 | exact absurd trivial h1 | exact absurd trivial g1

theorem sum_le {α : Type} {f g : α → Nat} : ∀ {js : List α}, (∀ j, f j ≤ g j) → (js.map f).sum ≤ (js.map g).sum
  | [], _ => Nat.le_refl _
  | j :: js, h => by simp only [List.map_cons, List.sum_cons]; have := h j; have := sum_le (js := js) h; omega

theorem sum_lt {α : Type} {f g : α → Nat} {i : α} : ∀ {js : List α}, (∀ j, f j ≤ g j) → i ∈ js → f i < g i → (js.map f).sum < (js.map g).sum
  | j :: js, h, hm, hl => by
    simp only [List.map_cons, List.sum_cons]
    have := h j
    rcases List.mem_cons.mp hm with rfl | hm
    · have := sum_le (js := js) h; omega
    · have := sum_lt h hm hl; omega

theorem Mv.jmp_eq {O : UInt64 → Prop} {C : X → Ans → Prop} {code : List UInt8} {base : Nat} {m m' : X} (hj : JmpAt code base m) (h : Mv O C code base m m') :
    m' = { m with rip := (m.reg 0).toNat } := by
  cases h with
  | step h => exact absurd (StepK.step (κ := fun _ => { ret := 0 }) (l := []) h) hj.no_step
  | jmp => rfl
  | sys h | sse h => have := hj.2.symm.trans h.2; cases this
  | @cpu _ _ q h => have := hj.2.symm.trans h.2.1; cases q <;> cases this
  | gc h => exact absurd hj h.no_jmp

theorem Mv.gc_eq {O : UInt64 → Prop} {C : X → Ans → Prop} {code : List UInt8} {base : Nat} {m m' : X} (hj : CallAt code base m) (h : Mv O C code base m m') :
    ∃ a, IsGc C m m' a := by
  have hj' := hj
  obtain ⟨_, t, hf, _⟩ := hj'
  cases h with
  | step h => exact absurd (StepK.step (κ := fun _ => { ret := 0 }) (l := []) h) hj.no_step
  | jmp h => exact absurd h hj.no_jmp
  | sys h | sse h => have := hf.symm.trans h.2; cases this
  | @cpu _ _ q h => have := hf.symm.trans h.2.1; cases q <;> cases this
  | gc _ h => exact ⟨_, h, _, rfl⟩

/-- Two collections one after the other. -/
theorem mvMem_comp {ρ ρ' : UInt64 → UInt64} {s hi : Nat} {M M1 : Nat → UInt8} (hs : s % 8 = 0) (hh : hi % 8 = 0) (hi64 : hi < 2 ^ 64)
    (h : ∀ x, s ≤ x → x < hi → M1 x = mvMem ρ s hi M M x) {x : Nat} (h1 : s ≤ x) (h2 : x < hi) :
    mvMem ρ' s hi M1 M1 x = mvMem (fun w => ρ' (ρ w)) s hi M M x := by
  rw [mvMem_congr (lo' := 0) (N' := mvMem ρ 0 hi M M) hs hh hi64 (M' := mvMem ρ 0 hi M M) (fun y g1 g2 => (h y g1 g2).trans (mvMem_in g1 g2 (Nat.zero_le _)))
    (Nat.le_refl _) (Nat.zero_le _) h1 h2, mvMem_mvMem hh hi64]
  exact mvMem_in (Nat.zero_le _) h2 h1

/-! ## The proof -/

variable {Y : Lay ι} {P : Prog} {gc : Bool} {ent obj : Nat → Nat} {adr : Nat → Nat → Nat} {D : ι → Strand}
  {R : ι → (Nat → Ans) → Stt → Ends} {i0 : ι} {m0 : X} {C : X → Ans → Prop} {code : List UInt8} {base : Nat} {run : Nat → X}

variable (code base) in
/-- What stack `j`'s run reaches, seen with the other stacks' bytes counted as the program's too. -/
def Q (Y : Lay ι) (D : ι → Strand) (j : ι) (κ : Nat → Ans) (mj : X) (e : Ends) (m' : X) (l' : List KEv) : Prop :=
  LogOk (Y.env1 j κ).O (Y.stk j) (Y.fs j) (Y.V j) e.log l' ∧ Post code base (Y.env1 j κ) (D j).L mj e m'

/-- A stack begun at `m`. -/
theorem start_tree (H : Weave Y P gc ent obj D R i0 m0) (hP : Placed P gc code base ent obj adr) (hra : ∀ f pc, Y.ra (.ofNat (adr f pc)))
    {j : ι} {κ : Nat → Ans} (gk : ∀ k, Y.Good j (κ k)) {m : X}
    (hR : Runs (Y.env j κ) P gc (D j).f 0 (D j).z (m.stt.act (D j).h) spilled (R j κ m.stt)) (h4 : (m.reg 4).toNat = Y.lo j + (D j).z) (hr : m.rip = ent (D j).f ∨ m.rip = obj (D j).f)
    (hW : Win (Y.fs j) (D j).L m.mem) (hV : Y.V j m.mem) :
    ReachesK κ code base (Q code base Y D j κ m (R j κ m.stt)) m [] := by
  obtain ⟨F, hF, hfit⟩ := hR.fits
  have hfit : frameBytes F.n + 8 + 8 * 0 + 40 ≤ (D j).z := hfit
  obtain ⟨sz, sh⟩ := H.size j
  obtain ⟨w1, w2, -⟩ := H.win j
  have ent' : Entry (Y.env1 j κ) F.n spilled m.stt.s [] m.sb m :=
    { regs := fun v hv hk => by
        cases hp : phys v with
        | some p => rw [vget_phys hp]; show _ = (match phys v with | some p => m.reg p | none => 0); rw [hp]
        | none => rw [phys_none hv hp] at hk; cases hk
      kspill := fun v h => h
      room := by rw [show (Y.env1 j κ).lo = Y.lo j from rfl]; omega
      top := by show (m.reg 4).toNat + 8 + 8 * 0 ≤ Y.hi j; omega
      big := sh
      heap := fun x _ _ => rfl
      args := fun j w h => by simp at h
      fs := rfl
      gs := rfl }
  have hg : gc = true → (Y.env1 j κ).Cfg := fun g a ha i hi => Lay.env1_O H.ok (.inl (H.cfg g a ha i hi))
  exact function_returns hP (Lay.env1_apart H.ok) (Lay.env1_hw H.ok) hg (fun i f pc => (gk i).ra _ (hra f pc)) (fun i => (gk i).ra) hF (Lay.runs1 H.ok hR) hr ent' nofun h4 w1 w2 hW
    ⟨fun a ha => ⟨ha.1, by have := (H.tw j).1; have := ha.2.1; omega, ha.2.2⟩, hV⟩ (l := []) trivial

/-- At its next switch away or collection, `v0` in its log: the spec's event `v` there, `l` its log before; `lc` was the spec's log when the machine's was `lg`.
The other stacks' bytes are what they were when it last got its memory back. -/
theorem pend_of (hY : Y.Ok) {j : ι} {κ : Nat → Ans} {mj : X} {e : Ends} {m' p : X} {v0 : KEv} (hv0 : v0 = .away p ∨ v0 = .gc p) {es lg : List KEv} {lc : List Ev}
    (h : ReachesK κ code base (Q code base Y D j κ mj e) m' (v0 :: (es ++ lg))) (hk : KeptL Y.O κ mj.mem e.log)
    (h0 : lc <:+ e.log) (hl : lc.length = lg.length) (hn : ∀ e ∈ es, ¬ e.isAway ∧ ¬ e.isGc) :
    ∃ v l, (v :: l) <:+ e.log ∧ (∃ es', l = es' ++ lc ∧ ∀ e ∈ es', ¬ e.isAway ∧ ¬ e.isGc) ∧ l.length = (es ++ lg).length ∧
      EvOk (Y.env1 j κ).O (Y.stk j) (Y.fs j) (Y.V j) v v0 ∧ ∀ k, k ≠ j → ∀ x, Y.own k x → p.mem x.toNat = lastM κ mj.mem lc x.toNat := by
  obtain ⟨m2, lf, ⟨h1, _⟩, pre, rfl⟩ := h.ex
  have s1 := h1.split.2
  have sfx : e.log.drop pre.length <:+ e.log := List.drop_suffix ..
  cases hd : e.log.drop pre.length with
  | nil => rw [hd] at s1; exact s1.elim
  | cons v l =>
    rw [hd] at s1 sfx
    have t := s1.2.split
    have e0 : l.drop es.length = lc := suffix_unique ((List.drop_suffix ..).trans ((List.suffix_cons ..).trans sfx)) h0 (by
      rw [hl, t.2.length])
    have na := t.1.quiet hn
    have el : l = l.take es.length ++ lc := by rw [← e0, List.take_append_drop]
    refine ⟨v, l, sfx, ⟨_, el, na⟩, s1.2.length.symm, s1.1, fun k hkj x hx => ?_⟩
    have ka := s1.1
    have nO : ¬ Y.O x := fun h => h (.inr ⟨k, hx⟩)
    have oO : (Y.env1 j κ).O x := Lay.env1_O hY (.inr ⟨k, hkj, hx⟩)
    obtain ⟨q, hq⟩ := sfx
    rw [← hq] at hk
    have hk := hk.tail
    rcases hv0 with rfl | rfl
    · cases v with
      | away a r M b => rw [ka.2.2.1 x oO, hk.1 x nO]; conv => lhs; rw [el]
                        rw [lastM_skip na]
      | _ => exact ka.elim
    · cases v with
      | gc r M b => rw [ka.2.1 x oO, hk.1 x nO]; conv => lhs; rw [el]
                    rw [lastM_skip na]
      | _ => exact ka.elim

theorem kept_of {j : ι} {κ : Nat → Ans} {m : X} {e : Ends}
    (hR : Runs (Y.env j κ) P gc (D j).f 0 (D j).z (m.stt.act (D j).h) spilled e) : KeptL Y.O κ m.mem e.log := by
  have := (hR.kept (M0 := m.mem) ⟨fun _ _ => rfl, trivial⟩).log
  rwa [show (Y.env j κ).O = Y.O from funext fun x => propext Lay.env_O] at this

theorem back_put {ρ : UInt64 → UInt64} {hi : Nat} {p m2 : X} {M : Nat → UInt8} {x : Nat} (h : p.mem x = M x) : (backA ρ hi p m2).oput M x = m2.mem x := by
  unfold Ans.oput backA; dsimp only
  by_cases h2 : m2.mem x = p.mem x
  · rw [if_pos h2, h2, h]; rfl
  · rw [if_neg h2]; rfl

/-- The step of a switch into `j`, in the bookkeeping. -/
theorem ws_jmp {n : Nat} {j : ι} (hj : JmpAt code base (run n)) (hg : goes Y (run n) (ws Y C code base run i0 n).cur = j) :
    ws Y C code base run i0 (n + 1) =
      let w := ws Y C code base run i0 n
      let left := put1 w.left w.cur (run n)
      let mv := put1 w.mv w.cur _root_.id
      if (w.beg j).isSome then
        { cur := j, beg := w.beg, left := left, log := put1 w.log j (.away (left j) :: w.log j)
          ans := put1 w.ans j (pick Y j (fun a => Y.Good j a ∧ a = backA (mv j) (Y.hi j) (left j) (run (n + 1))) :: w.ans j), mv := mv }
      else { w with cur := j, beg := put1 w.beg j (some (run (n + 1))), left := left, mv := mv } := by
  show (ws Y C code base run i0 n).next Y C code base (run n) (run (n + 1)) = _
  unfold WS.next
  rw [if_neg (sysAt_no (len' := 0) hj.2 nofun), dif_neg (cpuAt_no hj.2 nofun nofun nofun), if_pos hj, hg]

/-- The step of a collection. -/
theorem ws_gc {n : Nat} (hj : CallAt code base (run n)) :
    ws Y C code base run i0 (n + 1) =
      let w := ws Y C code base run i0 n
      let a := pick Y w.cur (fun a => Y.Good w.cur a ∧ IsGc C (run n) (run (n + 1)) a)
      { w with log := put1 w.log w.cur (.gc (run n) :: w.log w.cur), ans := put1 w.ans w.cur (a :: w.ans w.cur), mv := fun k v => a.mv (w.mv k v) } := by
  show (ws Y C code base run i0 n).next Y C code base (run n) (run (n + 1)) = _
  have hj' := hj
  obtain ⟨_, t, hf, _⟩ := hj'
  unfold WS.next
  rw [if_neg (sysAt_no (len' := 0) hf nofun), dif_neg (cpuAt_no hf nofun nofun nofun), if_neg hj.no_jmp, if_pos hj]

theorem goes_eq (hY : Y.Ok) {m : X} {i j : ι} (h : Y.stk j (m.reg 4)) : goes Y m i = j := by
  unfold goes
  rw [dif_pos ⟨j, h⟩]
  exact Classical.byContradiction fun hn => hY.stk hn (⟨j, h⟩ : ∃ j, Y.stk j (m.reg 4)).choose_spec h

local notation "W" => ws Y C code base run i0
local notation "κs" => kap Y C code base run i0
local notation "bs" => bgn Y C code base run i0
local notation "Rs" j:max => R j (kap Y C code base run i0 j) (X.stt (bgn Y C code base run i0 j))

variable (Y D R i0 C code base run) in
/-- Stack `j` waits, `p` the machine when it left, `lg` its log then, `l0` the spec's when it was last entered; `ρ` is what the collections since
made of a word, `mem` the memory now. -/
structure Parked (j : ι) (p : X) (ρ : UInt64 → UInt64) (lg : List KEv) (l0 : List Ev) (mem : Nat → UInt8) : Prop where
  tree : ∀ f, ReachesK (κs j) code base (Q code base Y D j (κs j) (bs j) (Rs j)) (p.landed (κs j lg.length) f) (.away p :: lg)
  pnd : ∃ a r M b l, Next (Rs j).log l0 (.away a r M b) l ∧ l.length = lg.length ∧ EvOk Y.O (Y.stk j) (Y.fs j) (Y.V j) (.away a r M b) (.away p) ∧
    ∀ k, k ≠ j → ∀ x, Y.own k x → p.mem x.toNat = M x.toNat
  own : ∀ w, Y.stk j w → ρ w = w
  ra : ∀ w, Y.ra w → ρ w = w
  hk : ∀ x, Y.hk j x → mem x.toNat = p.mem x.toNat
  stk : ∀ s, Y.par j p.mem = some s → ∀ x, s ≤ x → x < Y.hi j → mem x = mvMem ρ s (Y.hi j) p.mem p.mem x

variable (Y P gc ent obj D R i0 m0 C code base run) in
/-- The whole at step `n`, just after a switch or a collection (or at the start); `lc` is the running stack's log in its spec. -/
structure Inv (n : Nat) (hh : ι → Option (List Ev)) (lc : List Ev) : Prop where
  chain : Chain Y ent obj D (fun j => Rs j) κs (fun j => (bs j).stt) i0 hh (W n).cur
  dom : ∀ j, (W n).beg j = none ↔ hh j = none
  suf : ∀ j l, hh j = some l → l <:+ (Rs j).log
  now : ∃ es l, hh (W n).cur = some l ∧ lc = es ++ l ∧ (∀ e ∈ es, ¬ e.isAway) ∧ (es = [] ∨ ∃ r M b t, es = .gc r M b :: t)
  sfx : lc <:+ (Rs (W n).cur).log
  len : lc.length = ((W n).log (W n).cur).length
  /-- the last collection, if nothing came after it, did what is asked of one -/
  col : ∀ r M b w, lc = .gc r M b :: w → (∀ z, Y.hi (W n).cur % 8 = 0 ∧ (Y.lo (W n).cur + z) % 8 = 0 →
    (Y.env (W n).cur (κs (W n).cur)).Swept z (κs (W n).cur w.length)) ∧ Y.col (W n).cur (.gc r M b) (κs (W n).cur w.length)
  nil : ∀ j, hh j = none → (W n).log j = []
  runs : ∀ j, hh j ≠ none → Runs (Y.env j (κs j)) P gc (D j).f 0 (D j).z ((bs j).stt.act (D j).h) spilled (Rs j)
  tree : ReachesK (κs (W n).cur) code base (Q code base Y D (W n).cur (κs (W n).cur) (bs (W n).cur) (Rs (W n).cur)) (run n) ((W n).log (W n).cur)
  same : ∀ k, k ≠ (W n).cur → ∀ x, Y.own k x → (run n).mem x.toNat = lastM (κs (W n).cur) (bs (W n).cur).mem lc x.toNat
  park : ∀ j l, j ≠ (W n).cur → hh j = some l → Parked Y D R i0 C code base run j ((W n).left j) ((W n).mv j) ((W n).log j) l (run n).mem
  fresh : ∀ j, hh j = none → ∀ x, Y.hk j x → (run n).mem x.toNat = m0.mem x.toNat
  /-- above the others' outermost frames nothing has changed that matters -/
  tops : ∀ j, j ≠ (W n).cur → Y.V j (run n).mem

theorem Inv.on {n : Nat} {hh : ι → Option (List Ev)} {lc : List Ev} (I : Inv Y P gc ent obj D R i0 m0 C code base run n hh lc) : hh (W n).cur ≠ none := by
  obtain ⟨_, _, h, _⟩ := I.now; rw [h]; nofun

variable (code base) in
/-- What `weave` says of a run: at some step a stack's run is at its end, and that end is the spec's, for
the answers `κ` and starts `st` this run gave the stacks; `Chain` says how the switches got there. -/
def Woven (Y : Lay ι) (ent obj : Nat → Nat) (D : ι → Strand) (R : ι → (Nat → Ans) → Stt → Ends) (i0 : ι) (m0 : X) (run : Nat → X) : Prop :=
  ∃ (κ : ι → Nat → Ans) (st : ι → X) (n : Nat) (i : ι) (hh : ι → Option (List Ev)) (l es : List Ev),
    (∀ j k, Y.Good j (κ j k)) ∧ st i0 = m0 ∧
    Chain Y ent obj D (fun j => R j (κ j) (st j).stt) κ (fun j => (st j).stt) i0 hh i ∧ hh i = some l ∧
    (R i (κ i) (st i).stt).log = es ++ l ∧ (∀ e ∈ es, ¬ e.isAway) ∧ (∀ w, R i (κ i) (st i).stt ≠ .off w) ∧
    Post code base (Y.env1 i (κ i)) (D i).L (st i) (R i (κ i) (st i).stt) (run n)

/-- No other stack than `i` has more handler frames than there is room for, and above its outermost frame each has what it should. -/
def Lay.Low (Y : Lay ι) (i : ι) (M : Nat → UInt8) : Prop := ∀ k, k ≠ i → (read64 M (Y.fs k + 0x10000400)).toNat ≤ 512 ∧ Y.V k M

omit [DecidableEq ι] in
/-- How many it has is among the bytes a window keeps. -/
theorem Lay.dep_eq {k : ι} {M M' : Nat → UInt8} (h : ∀ x, Y.hk k x → M x.toNat = M' x.toNat) : read64 M (Y.fs k + 0x10000400) = read64 M' (Y.fs k + 0x10000400) :=
  read64_agree fun i hi => by
    rw [show (0x10000400 : UInt64) = UInt64.ofNat 0x10000400 from rfl, ofNat_add']
    refine h _ ⟨Lay.win_at (.inr (.inl ⟨by omega, by omega⟩)), ?_⟩
    rw [UInt64.add_comm, UInt64.add_sub_cancel, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [hRbx_h]; omega

omit [DecidableEq ι] in
/-- What is above is on the stack. -/
theorem Lay.V.of {k : ι} {M M' : Nat → UInt8} (h : Y.V k M) (hl : Y.lo k ≤ Y.tp k) (hh : Y.hi k < 2 ^ 64) (e : ∀ x, Y.stk k x → M' x.toNat = M x.toNat) : Y.V k M' := fun a ⟨a1, a2, a3⟩ => by
  rw [rd_congr (M' := M) (by omega) fun x h1 h2 => ?_]
  · exact h a ⟨a1, a2, a3⟩
  · have nx := ofNat_nat' (x := x) (n := Y.hi k) (by omega) hh
    have := e (UInt64.ofNat x) ⟨by rw [nx]; omega, by rw [nx]; omega⟩
    rwa [nx] at this

variable (C code base) in
/-- Or the machine is at a call of the collector, where a stack's spec has it, and the collector has no answer. -/
def Starved (Y : Lay ι) (ent obj : Nat → Nat) (D : ι → Strand) (R : ι → (Nat → Ans) → Stt → Ends) (i0 : ι) (m0 : X) (run : Nat → X) : Prop :=
  ∃ (κ : ι → Nat → Ans) (st : ι → X) (n : Nat) (i : ι) (hh : ι → Option (List Ev)) (li l : List Ev) (r : Roots) (M : Nat → UInt8) (b : Bases),
    (∀ j k, Y.Good j (κ j k)) ∧ st i0 = m0 ∧
    Chain Y ent obj D (fun j => R j (κ j) (st j).stt) κ (fun j => (st j).stt) i0 hh i ∧ hh i = some li ∧
    Next (R i (κ i) (st i).stt).log li (.gc r M b) l ∧ EvOk Y.O (Y.stk i) (Y.fs i) (Y.V i) (.gc r M b) (.gc (run n)) ∧
    Y.Low i (run n).mem ∧ CallAt code base (run n) ∧ ∀ a, ¬ C (run n) a

variable (Y R i0 C code base run) in
/-- The switches into `j` and collections in it still to come, at most. -/
noncomputable def togo (n : Nat) (j : ι) : Nat :=
  match (W n).beg j with
  | none => (Rs j).log.length + 1
  | some _ => (Rs j).log.length - ((W n).log j).length

theorem togo_none {n : Nat} {j : ι} (h : (W n).beg j = none) : togo Y R i0 C code base run n j = (Rs j).log.length + 1 := by
  unfold togo; rw [h]
theorem togo_some {n : Nat} {j : ι} (h : (W n).beg j ≠ none) : togo Y R i0 C code base run n j = (Rs j).log.length - ((W n).log j).length := by
  unfold togo; cases e : (W n).beg j with
  | none => exact absurd e h
  | some => rfl

theorem ofNat_nat {x n : Nat} (h : x < n) (hn : n < 2 ^ 64) : (UInt64.ofNat x).toNat = x := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- From one collection on. -/
theorem sweep (H : Weave Y P gc ent obj D R i0 m0)
    (hC : ∀ {i m a}, CallAt code base m → m.fs = Y.fs i → Y.stk i (m.reg 4) → C m a → Y.Coll i m a)
    (hx : Exe Y.O C code base run) (hb : bs i0 = m0) {n n' : Nat} {hh : ι → Option (List Ev)} {lc : List Ev} (I : Inv Y P gc ent obj D R i0 m0 C code base run n hh lc)
    {es : List KEv} (A : Along Y C code base run i0 (W n).cur n n' es) (hj : CallAt code base (run n'))
    (T : ∀ f, ReachesK (κs (W n).cur) code base (Q code base Y D (W n).cur (κs (W n).cur) (bs (W n).cur) (Rs (W n).cur))
      ((run n').swept (κs (W n).cur ((W n').log (W n).cur).length) f) (.gc (run n') :: (W n').log (W n).cur)) :
    Starved C code base Y ent obj D R i0 m0 run ∨ ∃ lc', Inv Y P gc ent obj D R i0 m0 C code base run (n' + 1) hh lc' ∧
      (∀ j, togo Y R i0 C code base run (n' + 1) j ≤ togo Y R i0 C code base run n j) ∧
      togo Y R i0 C code base run (n' + 1) (W (n' + 1)).cur < togo Y R i0 C code base run n (W (n' + 1)).cur := by
  have gd : ∀ j k, Y.Good j (κs j k) := fun j k => kap_good j k
  have hs0 : (bs i0).stt = m0.stt := by rw [hb]
  obtain ⟨i, hi⟩ : ∃ i, i = (W n).cur := ⟨_, rfl⟩
  obtain ⟨es0, li, hli, elc, na0, _⟩ := I.now
  have Ic := I.chain; have Ilen := I.len; have Isfx := I.sfx; have Isame := I.same; have Ipark := I.park
  have A := A
  rw [← hi] at A T Ic Ilen Isfx Isame Ipark hli
  obtain ⟨v, l, sfx, ⟨es', el, na⟩, hll, hev, hown⟩ := pend_of (p := run n') H.ok (.inr rfl) (by have := T (run n'); rwa [A.log] at this)
    (kept_of (I.runs i (by rw [hli]; nofun))) Isfx Ilen A.no
  have hll' : l.length = ((W n').log i).length := by rw [A.log]; exact hll
  cases v with
  | gc r M b =>
    have hN : Next (Rs i).log li (.gc r M b) l := ⟨es' ++ es0, by rw [el, elc, List.append_assoc], sfx, fun e he => by
      rcases List.mem_append.mp he with h | h
      · exact (na e h).1
      · exact na0 e h⟩
    obtain ⟨ev1, ev2, ev3, ev4⟩ := hev
    have evO : EvOk Y.O (Y.stk i) (Y.fs i) (Y.V i) (.gc r M b) (.gc (run n')) := ⟨ev1, fun x hx => ev2 x (Lay.env1_O H.ok (.inl hx)), ev3, ev4⟩
    have oth : ∀ k, k ≠ i → ∀ x, Y.own k x → (run n').mem x.toNat = (run n).mem x.toNat := fun k hk x hxk => by
      rw [hown k hk x hxk, Isame k hk x hxk]
    have vk : ∀ k, k ≠ i → Y.V k (run n').mem := fun k hk =>
      (I.tops k (hi ▸ hk)).of (by have := (H.tw k).1; omega) (H.size k).2 fun x hx => oth k hk x (.inl hx)
    have low : Y.Low i (run n').mem := fun k hk => by
      refine ⟨?_, vk k hk⟩
      have go : ∀ {M' : Nat → UInt8}, (∀ x, Y.hk k x → (run n).mem x.toNat = M' x.toNat) → (read64 M' (Y.fs k + 0x10000400)).toNat ≤ 512 →
          (read64 (run n').mem (Y.fs k + 0x10000400)).toNat ≤ 512 := fun e h => by
        rw [Lay.dep_eq fun x hx => ((hown k hk x (.inr hx.1)).trans (Isame k hk x (.inr hx.1)).symm).trans (e x hx)]; exact h
      cases hlk : hh k with
      | none => exact go (fun x hx => I.fresh k hlk x hx) (Win.dep (H.win k).2.2 (by have := H.win k; omega))
      | some lk =>
        have q := Ipark k lk hk hlk
        obtain ⟨_, _, _, _, _, _, _, e', _⟩ := q.pnd
        exact go q.hk e'.2.2.2.2.1
    by_cases hs : ∃ a, C (run n') a
    case neg => exact .inl ⟨κs, bs, n', i, hh, li, l, r, M, b, gd, hb, Ic, hli, hN, evO, low, hj, fun a h => hs ⟨a, h⟩⟩
    refine .inr ?_
    obtain ⟨sfs, sc⟩ := H.scan κs (fun j => (bs j).stt) gd hs0 Ic hli hN
    have cl : ∀ {a}, C (run n') a → Y.Coll i (run n') a := hC hj ((X.sb_eq ev3).1.trans sfs) ev4.1
    obtain ⟨a0, ha0⟩ := Mv.gc_eq hj (hx n' (by obtain ⟨a, h⟩ := hs; exact ⟨_, .gc (j := run n') hj h⟩))
    have w1 := ws_gc (Y := Y) (C := C) (i0 := i0) hj
    dsimp only at w1
    rw [A.cur] at w1
    obtain ⟨a, ha⟩ : ∃ a, a = pick Y i (fun a => Y.Good i a ∧ IsGc C (run n') (run (n' + 1)) a) := ⟨_, rfl⟩
    rw [← ha] at w1
    obtain ⟨-, hCa, f, hf⟩ : Y.Good i a ∧ IsGc C (run n') (run (n' + 1)) a := by
      rw [ha]; exact pick_spec (Y := Y) (j := i) (p := fun a => Y.Good i a ∧ IsGc C (run n') (run (n' + 1)) a) ⟨(cl ha0.1).good, ha0⟩
    have CL := cl hCa
    have hk : κs i l.length = a := by
      have := kap_eq (Y := Y) (C := C) (code := code) (base := base) (run := run) (i0 := i0) (n := n' + 1) (j := i) (by rw [w1]; exact put1_eq)
      rw [ws_len] at this; rw [hll']; exact this
    have hc : (W (n' + 1)).cur = i := by rw [w1]
    have lgi : (W (n' + 1)).log i = .gc (run n') :: (W n').log i := by rw [w1]; exact put1_eq
    have lgo : ∀ k, k ≠ i → (W (n' + 1)).log k = (W n).log k := fun k hk => by rw [w1]; exact (put1_ne hk).trans (A.oth k hk)
    have hbg : (W (n' + 1)).beg = (W n).beg := by rw [w1]; exact A.beg
    have hlf : (W (n' + 1)).left = (W n).left := by rw [w1]; exact A.left
    -- the others' bytes
    have mem1 : ∀ k, k ≠ i → ∀ x, Y.own k x → (run (n' + 1)).mem x.toNat = a.oput (run n').mem x.toNat := fun k hk x hxk => by
      rw [hf]; show mvMem _ _ _ _ _ _ = _
      refine if_neg fun h => ?_
      rw [CL.top] at h
      have : Y.stk i x := ⟨Nat.le_trans ev4.1.1 h.1, h.2⟩
      rcases hxk with hx | hx
      · exact H.ok.stk hk hx this
      · exact H.ok.sw this hx
    have hkk : ∀ k, k ≠ i → ∀ x, Y.hk k x → (run (n' + 1)).mem x.toNat = (run n).mem x.toNat := fun k hk x hxk => by
      rw [mem1 k hk x (.inr hxk.1), ← oth k hk x (.inr hxk.1)]
      have : a.oth x.toNat = none := Classical.byContradiction fun hn => (CL.win _ hn x rfl).2 k hxk
      unfold Ans.oput; rw [this]; rfl
    refine ⟨.gc r M b :: l, ?_, fun k => ?_, ?_⟩
    · refine
        { chain := by rw [hc]; exact Ic, dom := fun k => by rw [hbg]; exact I.dom k, suf := I.suf
          now := ⟨.gc r M b :: (es' ++ es0), li, by rw [hc]; exact hli, by rw [el, elc, List.cons_append, List.append_assoc], fun e he => ?_, .inr ⟨_, _, _, _, rfl⟩⟩
          sfx := by rw [hc]; exact sfx, len := by rw [hc, lgi, List.length_cons, List.length_cons, hll']
          col := fun r' M' b' w h => ?_, nil := fun k hk => ?_, runs := I.runs, tree := ?_, same := fun k hk x hxk => ?_
          park := fun k lk hk hlk => ?_, fresh := fun k hk x hxk => ?_
          tops := fun k hk => by
            rw [hc] at hk
            exact (show Y.V k (a.oput (run n').mem) from fun q hq => CL.tw k hk q hq (vk k hk q hq)).of (by have := (H.tw k).1; omega) (H.size k).2 fun x hx => mem1 k hk x (.inl hx) }
      · rcases List.mem_cons.mp he with rfl | h
        · exact id
        rcases List.mem_append.mp h with h | h
        · exact (na e h).1
        · exact na0 e h
      · cases h; rw [hc, hk]; exact ⟨fun z hz => CL.swept hz, CL.col _ _ _ evO⟩
      · rw [lgo k fun e => by rw [e, hli] at hk; cases hk]; exact I.nil k hk
      · rw [hc, lgi, hf]; have := T f; rwa [← hll', hk] at this
      · rw [hc] at hk ⊢
        rw [mem1 k hk x hxk]; show _ = (κs i l.length).oput M x.toNat
        have : (run n').mem x.toNat = M x.toNat := ev2 x (Lay.env1_O H.ok (.inr ⟨k, hk, hxk⟩))
        rw [‹κs i l.length = a›]; unfold Ans.oput; rw [this]
      · rw [hc] at hk
        have p := Ipark k lk hk hlk
        have hmv : (W (n' + 1)).mv k = fun v => a.mv ((W n).mv k v) := by rw [w1]; dsimp only; rw [A.mv]
        rw [hlf, lgo k hk, hmv]
        refine ⟨p.tree, p.pnd, fun w hw => ?_, fun w hw => ?_, fun x hxk => (hkk k hk x hxk).trans (p.hk x hxk), fun s hs x h1 h2 => ?_⟩
        · rw [p.own w hw]; exact CL.own k w hw
        · rw [p.ra w hw]; exact CL.ra w hw
        · obtain ⟨a', r', M', b', l', hN', -, e', -⟩ := p.pnd
          have ps : Y.par k (run n').mem = some s := by
            rw [H.ok.par evO.2.1]
            exact sc hk hlk hN' ((H.ok.par e'.2.2.1).symm.trans hs)
          have sz := (H.size k).2
          have s8 := (H.ok.pal hs).1
          have nx : (UInt64.ofNat x).toNat = x := ofNat_nat h2 sz
          have hl : ∀ {y}, s ≤ y → Y.lo k ≤ y := fun h => Nat.le_trans (H.ok.pal hs).2 h
          have m1 := mem1 k hk (UInt64.ofNat x) (.inl ⟨by rw [nx]; exact hl h1, by rw [nx]; exact h2⟩)
          rw [nx] at m1
          rw [m1, CL.par k hk s ps x h1 h2]
          refine mvMem_comp s8 (H.ok.al k) sz (fun y g1 g2 => ?_) h1 h2
          have ny : (UInt64.ofNat y).toNat = y := ofNat_nat g2 sz
          have q := oth k hk (UInt64.ofNat y) (.inl ⟨by rw [ny]; exact hl g1, by rw [ny]; exact g2⟩)
          rw [ny] at q
          rw [q]; exact p.stk s hs y g1 g2
      · have hki : k ≠ i := fun e => by rw [e, hli] at hk; cases hk
        rw [hkk k hki x hxk]; exact I.fresh k hk x hxk
    · by_cases h : (W n).beg k = none
      · rw [togo_none h, togo_none (by rw [hbg]; exact h)]; exact Nat.le_refl _
      · rw [togo_some h, togo_some (by rw [hbg]; exact h)]
        by_cases e : k = i
        · subst e; rw [lgi, A.log, List.length_cons, List.length_append]; omega
        · rw [lgo k e]; exact Nat.le_refl _
    · have h : (W n).beg i ≠ none := fun h => by rw [(I.dom i).mp h] at hli; cases hli
      rw [hc, togo_some h, togo_some (by rw [hbg]; exact h), lgi, List.length_cons, ← hll']
      have := sfx.length_le; rw [List.length_cons] at this
      have : ((W n).log i).length ≤ l.length := by rw [hll', A.log, List.length_append]; omega
      omega
  | _ => exact hev.elim

/-- From one switch to the next. -/
theorem land (H : Weave Y P gc ent obj D R i0 m0) (hP : Placed P gc code base ent obj adr) (hra : ∀ f pc, Y.ra (.ofNat (adr f pc)))
    (hx : Exe Y.O C code base run) (hb : bs i0 = m0) {n n' : Nat} {hh : ι → Option (List Ev)} {lc : List Ev} (I : Inv Y P gc ent obj D R i0 m0 C code base run n hh lc)
    {es : List KEv} (A : Along Y C code base run i0 (W n).cur n n' es) (hj : JmpAt code base (run n'))
    (T : ∀ f, ReachesK (κs (W n).cur) code base (Q code base Y D (W n).cur (κs (W n).cur) (bs (W n).cur) (Rs (W n).cur))
      ((run n').landed (κs (W n).cur ((W n').log (W n).cur).length) f) (.away (run n') :: (W n').log (W n).cur)) :
    ∃ hh' lc', Inv Y P gc ent obj D R i0 m0 C code base run (n' + 1) hh' lc' ∧
      (∀ j, togo Y R i0 C code base run (n' + 1) j ≤ togo Y R i0 C code base run n j) ∧
      togo Y R i0 C code base run (n' + 1) (W (n' + 1)).cur < togo Y R i0 C code base run n (W (n' + 1)).cur := by
  have gd : ∀ j k, Y.Good j (κs j k) := fun j k => kap_good j k
  have hs0 : (bs i0).stt = m0.stt := by rw [hb]
  obtain ⟨i, hi⟩ : ∃ i, i = (W n).cur := ⟨_, rfl⟩
  obtain ⟨es0, li, hli, elc, na0, _⟩ := I.now
  have Ic := I.chain; have Ilen := I.len; have Isfx := I.sfx; have Isame := I.same; have Ipark := I.park
  have A := A
  rw [← hi] at A T Ic Ilen Isfx Isame Ipark hli
  -- the machine jumps
  have m1 : run (n' + 1) = { run n' with rip := ((run n').reg 0).toNat } := Mv.jmp_eq hj (hx n' ⟨_, .jmp hj⟩)
  have mem1 : (run (n' + 1)).mem = (run n').mem := by rw [m1]
  have reg1 : (run (n' + 1)).reg = (run n').reg := by rw [m1]
  have sb1 : (run (n' + 1)).sb = (run n').sb := by rw [m1]; rfl
  -- where the leaving stack is
  obtain ⟨v, l, sfx, ⟨es', el, na⟩, hll, hev, hown⟩ := pend_of (p := run n') H.ok (.inl rfl) (by have := T (run n'); rwa [A.log] at this)
    (kept_of (I.runs i (by rw [hli]; nofun))) Isfx Ilen A.no
  cases v with
  | away a r M b =>
    have hN : Next (Rs i).log li (.away a r M b) l := ⟨es' ++ es0, by rw [el, elc, List.append_assoc], sfx, fun e he => by
      rcases List.mem_append.mp he with h | h
      · exact (na e h).1
      · exact na0 e h⟩
    have hoM : ∀ k, k ≠ i → ∀ x, Y.own k x → (run n').mem x.toNat = M x.toNat := fun k hk x hxk => hev.2.2.1 x (Lay.env1_O H.ok (.inr ⟨k, hk, hxk⟩))
    have hev : EvOk Y.O (Y.stk i) (Y.fs i) (Y.V i) (.away a r M b) (.away (run n')) := ⟨hev.1, hev.2.1, fun x hx => hev.2.2.1 x (Lay.env1_O H.ok (.inl hx)), hev.2.2.2⟩
    have lc_l : lc.length ≤ l.length := by rw [el, List.length_append]; omega
    -- the others' bytes are as they were
    have oth : ∀ k, k ≠ i → ∀ x, Y.own k x → (run n').mem x.toNat = (run n).mem x.toNat := fun k hk x hxk => by
      rw [hown k hk x hxk, Isame k hk x hxk]
    have fresh' : ∀ k, hh k = none → ∀ x, Y.hk k x → (run (n' + 1)).mem x.toNat = m0.mem x.toNat := fun k hk x hxk => by
      rw [mem1, oth k (fun e => by rw [e, hli] at hk; cases hk) x (.inr hxk.1), I.fresh k hk x hxk]
    have tops' : ∀ k, Y.V k (run (n' + 1)).mem := fun k => by
      rw [mem1]
      by_cases e : k = i
      · subst e; exact hev.2.2.2.2.2
      · exact (I.tops k (hi ▸ e)).of (by have := (H.tw k).1; omega) (H.size k).2 fun x hx => oth k e x (.inl hx)
    -- every stack begun waits
    have pk : ∀ k lk, hh k = some lk → Parked Y D R i0 C code base run k (put1 (W n').left i (run n') k) (put1 (W n').mv i _root_.id k) ((W n').log k) lk (run (n' + 1)).mem := by
      intro k lk hk
      by_cases e : k = i
      · subst e
        rw [put1_eq, put1_eq]
        rw [hli] at hk; cases hk
        exact ⟨T, ⟨a, r, M, b, l, hN, by rw [A.log]; exact hll, hev, hoM⟩, fun _ _ => rfl, fun _ _ => rfl, fun x _ => by rw [mem1], fun s _ x _ _ => by rw [mem1, mvMem_id]⟩
      · rw [put1_ne e, put1_ne e, A.left, A.mv, A.oth k e]
        have q := Ipark k lk e hk
        refine ⟨q.tree, q.pnd, q.own, q.ra, fun x hxk => by rw [mem1, oth k e x (.inr hxk.1)]; exact q.hk x hxk, fun s hs x h1 h2 => ?_⟩
        have nx : (UInt64.ofNat x).toNat = x := ofNat_nat h2 (H.size k).2
        have := oth k e (UInt64.ofNat x) (.inl ⟨by rw [nx]; exact Nat.le_trans (H.ok.pal hs).2 h1, by rw [nx]; exact h2⟩)
        rw [nx] at this
        rw [mem1, this]; exact q.stk s hs x h1 h2
    have le_i : ∀ k, ((W n).log k).length ≤ ((W n').log k).length := fun k => by
      by_cases e : k = i
      · subst e; rw [A.log, List.length_append]; omega
      · rw [A.oth k e]; exact Nat.le_refl _
    obtain ⟨sp, ip, j, h4, h0, hto⟩ := H.to κs (fun j => (bs j).stt) gd hs0 Ic hli hN
    have p4 : (run n').reg 4 = sp := hev.2.1 4 sp h4
    have p0 : (run n').reg 0 = ip := hev.2.1 0 ip h0
    rcases hto with ⟨hn, hsp, hip⟩ | ⟨hn, hst, hpar⟩
    · -- a stack not yet begun
      obtain ⟨sz, sh⟩ := H.size j
      have hg : goes Y (run n') (W n').cur = j := goes_eq H.ok (by rw [p4]; exact ⟨by omega, by omega⟩)
      have hbn : (W n').beg j = none := by rw [A.beg]; exact (I.dom j).mpr hn
      have w1 := ws_jmp hj hg
      dsimp only at w1
      rw [hbn, A.cur] at w1
      replace w1 : W (n' + 1) = { W n' with cur := j, beg := put1 (W n').beg j (some (run (n' + 1))), left := put1 (W n').left i (run n'), mv := put1 (W n').mv i _root_.id } := w1
      have hbj : bs j = run (n' + 1) := bgn_eq (n := n' + 1) (by rw [w1]; exact put1_eq)
      have hji : j ≠ i := fun e => by rw [e, hli] at hn; cases hn
      have lj : (W n').log j = [] := by rw [A.oth j hji]; exact I.nil j hn
      have hc : (W (n' + 1)).cur = j := by rw [w1]
      have lgo : (W (n' + 1)).log = (W n').log := by rw [w1]
      have sp1 : ((run (n' + 1)).reg 4).toNat = Y.lo j + (D j).z := by rw [reg1, p4, hsp]
      have ch := Ic.first hli hN h4 hsp h0 hip hn (fun p w hw => by show (bs j).reg p = w; rw [hbj, reg1]; exact hev.2.1 p w hw)
        (fun x hxo => by show (bs j).mem _ = _; rw [hbj, mem1]; exact hev.2.2.1 x hxo)
        (by show (bs j).sb = b; rw [hbj, sb1]; exact hev.2.2.2.1)
      have rj := H.runs κs (fun j => (bs j).stt) gd hs0 ch put1_eq (by show ((bs j).reg 4).toNat = _; rw [hbj]; exact sp1)
      refine ⟨put1 hh j (some []), [], ?_, fun k => ?_, ?_⟩
      · refine
          { chain := by rw [hc]; exact ch, dom := fun k => ?_, suf := fun k lk hk => ?_
            now := ⟨[], [], by rw [hc]; exact put1_eq, rfl, (fun _ h => nomatch h), .inl rfl⟩, sfx := List.nil_suffix
            len := by rw [hc, lgo, lj]; rfl, col := (fun _ _ _ _ h => nomatch h), nil := fun k hk => ?_, runs := fun k hk => ?_, tree := ?_
            same := fun k hkj x hxk => by rw [hc, hbj]; rfl, park := fun k lk hkj hk => ?_, fresh := fun k hk => ?_, tops := fun k _ => tops' k }
        · rw [w1]; dsimp only
          by_cases e : k = j
          · subst e; rw [put1_eq, put1_eq]; exact ⟨nofun, nofun⟩
          · rw [put1_ne e, put1_ne e, A.beg]; exact I.dom k
        · by_cases e : k = j
          · subst e; rw [put1_eq] at hk; cases hk; exact List.nil_suffix
          · rw [put1_ne e] at hk; exact I.suf k lk hk
        · rw [lgo]
          by_cases e : k = j
          · subst e; exact lj
          · rw [put1_ne e] at hk; rw [A.oth k fun e => by rw [e, hli] at hk; cases hk]; exact I.nil k hk
        · by_cases e : k = j
          · subst e; exact rj
          · rw [put1_ne e] at hk; exact I.runs k hk
        · rw [hc, lgo, lj]
          have hW : Win (Y.fs j) (D j).L (run (n' + 1)).mem := by
            obtain ⟨g1, g2, g3⟩ := H.win j
            exact Win.congr (E := Y.env j (κs j)) (Lay.env_hw H.ok) (by omega)
              (fun x hxw => (fresh' j hn x ⟨(Lay.env_H H.ok).mp hxw.1, hxw.2⟩).symm) g3
          have := start_tree H hP hra (gd j) (by rw [← hbj]; exact rj) sp1 (by rw [m1]; dsimp only; rw [p0]; exact hip) hW (tops' j)
          rw [← hbj] at this ⊢
          exact this
        · rw [hc] at hkj; rw [put1_ne hkj] at hk
          have := pk k lk hk
          rw [w1]; exact this
        · by_cases e : k = j
          · subst e; rw [put1_eq] at hk; cases hk
          · rw [put1_ne e] at hk; exact fresh' k hk
      · by_cases e : k = j
        · subst e
          rw [togo_none (n := n) ((I.dom k).mpr hn), togo_some (by rw [w1]; dsimp only; rw [put1_eq]; nofun)]; omega
        · have hbk : (W (n' + 1)).beg k = (W n).beg k := by rw [w1]; dsimp only; rw [put1_ne e, A.beg]
          by_cases h : (W n).beg k = none
          · rw [togo_none h, togo_none (hbk.trans h)]; exact Nat.le_refl _
          · rw [togo_some h, togo_some (by rw [hbk]; exact h), lgo]; have := le_i k; omega
      · rw [hc]
        rw [togo_none (n := n) ((I.dom j).mpr hn), togo_some (by rw [w1]; dsimp only; rw [put1_eq]; nofun)]; omega
    · -- back into one that waits
      obtain ⟨lj, hlj⟩ := Option.ne_none_iff_exists'.mp hn
      have hg : goes Y (run n') (W n').cur = j := goes_eq H.ok (by rw [p4]; exact hst)
      have hbj : ((W n').beg j).isSome = true := by
        rw [A.beg]; cases e : (W n).beg j with
        | none => exact absurd ((I.dom j).mp e) hn
        | some => rfl
      have w1 := ws_jmp hj hg
      dsimp only at w1
      rw [if_pos hbj, A.cur] at w1
      have PJ := pk j lj hlj
      obtain ⟨p, hp⟩ : ∃ p, p = put1 (W n').left i (run n') j := ⟨_, rfl⟩
      obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = put1 (W n').mv i _root_.id j := ⟨_, rfl⟩
      rw [← hp, ← hρ] at w1 PJ
      have hc : (W (n' + 1)).cur = j := by rw [w1]
      obtain ⟨a', r', M', b', l', hN', hll', hev', hoM'⟩ := PJ.pnd
      obtain ⟨s, hs, hsle⟩ := hpar hlj hN'
      have hs : Y.par j p.mem = some s := (H.ok.par hev'.2.2.1).trans hs
      -- what it is answered
      have ga : Y.Good j (backA ρ (Y.hi j) p (run (n' + 1))) := by
        refine ⟨fun _ h => absurd rfl h, fun x hxn y hy hh => ?_, PJ.own, PJ.ra, rfl⟩
        have hne : (run (n' + 1)).mem x ≠ p.mem x := fun e => hxn (if_pos e)
        have := PJ.hk y hh
        rw [hy] at this; exact hne this
      have hk : κs j ((W n').log j).length = backA ρ (Y.hi j) p (run (n' + 1)) := by
        have := kap_eq (Y := Y) (C := C) (code := code) (base := base) (run := run) (i0 := i0) (n := n' + 1) (j := j) (by rw [w1]; exact put1_eq)
        rw [ws_len] at this
        rw [this]
        exact (pick_spec (Y := Y) (j := j) (p := fun a => Y.Good j a ∧ a = backA ρ (Y.hi j) p (run (n' + 1))) ⟨ga, rfl⟩).2
      have hk' : κs j l'.length = backA ρ (Y.hi j) p (run (n' + 1)) := by rw [hll']; exact hk
      have lg1 : (W (n' + 1)).log j = .away p :: (W n').log j := by rw [w1]; exact put1_eq
      obtain ⟨-, -, sf, -⟩ := id hN'
      refine ⟨put1 hh j (some (.away a' r' M' b' :: l')), .away a' r' M' b' :: l', ?_, fun k => ?_, ?_⟩
      · refine
          { chain := ?_, dom := fun k => ?_, suf := fun k lk hk => ?_
            now := ⟨[], _, by rw [hc]; exact put1_eq, rfl, (fun _ h => nomatch h), .inl rfl⟩, sfx := by rw [hc]; exact sf
            len := by rw [hc, lg1, List.length_cons, List.length_cons, hll'], col := (fun _ _ _ _ h => nomatch h), nil := fun k hk => ?_, runs := fun k hk => ?_, tree := ?_
            same := fun k hkj x hxk => ?_, park := fun k lk hkj hk => ?_, fresh := fun k hk => ?_, tops := fun k _ => tops' k }
        · rw [hc]
          refine Ic.back hli hN h4 hst hlj hN' (fun p w hw => ?_) (fun x hxo => ?_) ?_
          · rw [hk']; show (run (n' + 1)).reg p = w; rw [reg1]; exact hev.2.1 p w hw
          · rw [hk', back_put (hev'.2.2.1 x hxo), mem1]; exact hev.2.2.1 x hxo
          · rw [hk']; show (run (n' + 1)).sb = b; rw [sb1]; exact hev.2.2.2.1
        · rw [w1]; dsimp only; rw [A.beg]
          by_cases e : k = j
          · subst e; rw [put1_eq, I.dom k]; exact ⟨fun h => absurd h hn, nofun⟩
          · rw [put1_ne e]; exact I.dom k
        · by_cases e : k = j
          · subst e; rw [put1_eq] at hk; cases hk; exact sf
          · rw [put1_ne e] at hk; exact I.suf k lk hk
        · by_cases e : k = j
          · subst e; rw [put1_eq] at hk; cases hk
          · rw [put1_ne e] at hk; rw [w1]; dsimp only
            rw [put1_ne e, A.oth k fun e => by rw [e, hli] at hk; cases hk]; exact I.nil k hk
        · by_cases e : k = j
          · subst e; exact I.runs k hn
          · rw [put1_ne e] at hk; exact I.runs k hk
        · rw [hc, lg1]
          have := PJ.tree (run (n' + 1))
          rwa [hk, backA_landed (by rw [m1]) fun x h1 h2 => ?_] at this
          rw [reg1, p4] at h1 ⊢
          rw [PJ.stk s hs x (Nat.le_trans hsle h1) h2]; exact mvMem_in (Nat.le_trans hsle h1) h2 h1
        · rw [hc] at hkj ⊢
          show _ = (κs j l'.length).oput M' x.toNat
          rw [hk', back_put (hoM' k hkj x hxk)]
        · rw [hc] at hkj; rw [put1_ne hkj] at hk
          have := pk k lk hk
          rw [w1]; dsimp only; rw [put1_ne hkj]; exact this
        · by_cases e : k = j
          · subst e; rw [put1_eq] at hk; cases hk
          · rw [put1_ne e] at hk; exact fresh' k hk
      · have hbk : (W (n' + 1)).beg k = (W n).beg k := by rw [w1]; dsimp only; rw [A.beg]
        have hlk : ((W n').log k).length ≤ ((W (n' + 1)).log k).length := by
          by_cases e : k = j
          · subst e; rw [lg1, List.length_cons]; omega
          · rw [w1]; dsimp only; rw [put1_ne e]; exact Nat.le_refl _
        by_cases h : (W n).beg k = none
        · rw [togo_none h, togo_none (hbk.trans h)]; exact Nat.le_refl _
        · rw [togo_some h, togo_some (by rw [hbk]; exact h)]; have := le_i k; omega
      · have hb0 : (W n).beg j ≠ none := fun e => hn ((I.dom j).mp e)
        have hb1 : (W (n' + 1)).beg j ≠ none := by rw [w1]; dsimp only; rw [A.beg]; exact hb0
        rw [hc, togo_some hb0, togo_some hb1, lg1, List.length_cons]
        have := le_i j; have := sf.length_le; rw [List.length_cons, hll'] at this; omega
  | _ => exact hev.elim

/-- **The kernel moves the segment base when it is asked to**, and does nothing else then: what a run of coroutines
wants of it. -/
def Grants (code : List UInt8) (base : Nat) (run : Nat → X) : Prop :=
  ∀ n len, SysAt code base (run n) len → (run n).kcall.nr = 158 → (run (n + 1)).reg 0 = 0 ∧ (run (n + 1)).mem = (run n).mem

/-- Then no answer is a refusal. -/
theorem Grants.no {O : UInt64 → Prop} (hg : Grants code base run) {k : Nat} {a : Ans} (h : IsSys O code base (run k) (run (k + 1)) a) {c : KCall} {M : Nat → UInt8}
    (hc : (run k).kcall = c) (hM : ∀ x, O x → (run k).mem x.toNat = M x.toNat) : ¬ Refused a c M := by
  rintro ⟨h1, h2⟩
  obtain ⟨hw, _, _, len, r, z, s, f, o, hs, e⟩ := h
  obtain ⟨g1, g2⟩ := hg k len hs (by rw [hc]; exact h1)
  rw [e] at g1 g2
  refine h2 ⟨g1, fun x => ?_⟩
  cases hx : a.wr x with
  | none => unfold Ans.put; rw [hx]; rfl
  | some b =>
    obtain ⟨y, hy, rfl⟩ := hw x (by rw [hx]; nofun)
    have : ((a.on (run k).kcall).put (run k).mem) y.toNat = (run k).mem y.toNat := congrFun g2 _
    rw [Ans.on, if_neg (by rw [hc, h1]; decide)] at this
    rw [← hM y hy, ← this]; unfold Ans.put; rw [hx]; rfl

theorem weave_aux (H : Weave Y P gc ent obj D R i0 m0) (hP : Placed P gc code base ent obj adr) (hra : ∀ f pc, Y.ra (.ofNat (adr f pc)))
    (hC : ∀ {i m a}, CallAt code base m → m.fs = Y.fs i → Y.stk i (m.reg 4) → C m a → Y.Coll i m a)
    (hx : Exe Y.O C code base run) (hk : Grants code base run ∨ ∀ j κ s c M w, R j κ s ≠ .off (.call c M :: w)) (hb : bs i0 = m0) {js : List ι} (hjs : ∀ j, j ∈ js) :
    ∀ c n hh lc, Inv Y P gc ent obj D R i0 m0 C code base run n hh lc → (js.map (togo Y R i0 C code base run n)).sum < c →
      Woven code base Y ent obj D R i0 m0 run ∨ Starved C code base Y ent obj D R i0 m0 run := by
  intro c
  induction c with
  | zero => intro _ _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ c ih =>
    intro n hh lc I hc
    have gd : ∀ j k, Y.Good j (κs j k) := fun j k => kap_good j k
    obtain ⟨n', es, A, alt⟩ := seg hx I.tree n rfl rfl rfl
    rcases alt with hq | ⟨hj, T⟩ | ⟨hj, T⟩
    · -- the end
      obtain ⟨es0, l, hl, elc, na0, hg0⟩ := I.now
      obtain ⟨h1, h2⟩ := hq
      rw [A.log] at h1
      have s := h1.split
      have e0 := suffix_unique (List.drop_suffix ..) I.sfx (by rw [I.len, s.2.length])
      have nq := s.1.quiet A.no
      have el := (List.take_append_drop es.length (Rs (W n).cur).log).symm
      rw [e0] at el
      have el2 : (Rs (W n).cur).log = ((Rs (W n).cur).log.take es.length ++ es0) ++ l := by rw [List.append_assoc, ← elc]; exact el
      have na : ∀ e ∈ (Rs (W n).cur).log.take es.length ++ es0, ¬ e.isAway := fun e he => by
        rcases List.mem_append.mp he with h | h
        · exact (nq e h).1
        · exact na0 e h
      refine .inl ⟨κs, bs, n', _, hh, l, _, gd, hb, I.chain, hl, el2, na, fun w hw => ?_, h2⟩
      have hlw : (Rs (W n).cur).log = w := by rw [hw]; rfl
      have hs := H.stays κs (fun j => (bs j).stt) gd (by show (bs i0).stt = _; rw [hb]) I.chain hl
      have hd := (I.runs _ I.on).off_head hw
      -- nothing came after the last switch or collection
      by_cases he : es = []
      · subst he
        have elw : lc = w := by rw [← hlw, el]; rfl
        rcases hg0 with h0 | ⟨r, M, b, t, h0⟩
        · subst h0; exact hs (hw.trans (by rw [← elw, elc]; rfl))
        · have elw' : w = .gc r M b :: (t ++ l) := by rw [← elw, elc, h0]; rfl
          rcases hd with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, e, _⟩ | ⟨r', M', b', w', z', e, hz, hn⟩
          · rw [e] at elw'; cases elw'
          · rw [e] at elw'; cases elw'
          · obtain ⟨g1, g2⟩ := I.col _ _ _ _ (elw.trans e)
            exact hn ⟨g1 _ hz, g2⟩
      · obtain ⟨v, t, rfl⟩ := List.exists_cons_of_ne_nil he
        have h1' := h1
        rw [hlw] at h1'
        rcases hd with ⟨a, r, M, b, w', e⟩ | ⟨c, M, w', e, hr⟩ | ⟨r', M', b', w', z', e, _, _⟩
        · rw [e] at h1'
          cases v <;> first | exact absurd trivial (A.no _ (List.mem_cons_self ..)).1 | exact h1'.1.elim
        · rw [e] at h1'
          have h1' : EvOk _ _ _ _ _ _ ∧ LogOk _ _ _ _ _ _ := h1'
          obtain ⟨h3, h4⟩ := h1'
          cases v with
          | sys c' M' =>
            obtain ⟨rfl, h3⟩ : c' = c ∧ _ := h3
            obtain ⟨k, k1, k2, k3⟩ := A.sys [] c' M' t rfl
            have h5 : (t ++ (W n).log (W n).cur).length = w'.length := h4.length
            rw [← List.length_append, h5] at k3
            rcases hk with hk | hk
            · exact hk.no k3 k1 (fun x hx => by rw [k2]; exact h3 x (Lay.env1_O H.ok (.inl hx))) hr
            · exact hk _ _ _ _ _ _ (hw.trans (by rw [e]))
          | _ => exact h3.elim
        · rw [e] at h1'
          cases v <;> first | exact absurd trivial (A.no _ (List.mem_cons_self ..)).2 | exact h1'.1.elim
    · obtain ⟨hh', lc', I', h1, h2⟩ := land H hP hra hx hb I A hj T
      exact ih _ _ _ I' (Nat.lt_of_lt_of_le (sum_lt (js := js) h1 (hjs _) h2) (Nat.le_of_lt_succ hc))
    · rcases sweep H hC hx hb I A hj T with h | ⟨lc', I', h1, h2⟩
      · exact .inr h
      · exact ih _ _ _ I' (Nat.lt_of_lt_of_le (sum_lt (js := js) h1 (hjs _) h2) (Nat.le_of_lt_succ hc))

/-- **Several stacks on one machine.**  Any run of the machine from `i0`'s entry gets to the end one of the
stacks' specs gives, the answers to each stack being what the machine and the other stacks did; or it is at a call of the
collector that has no answer.  `hC`: the collector does what is asked of it (`Lay.Coll`).  `hk`: the kernel
moves the segment base when asked, or no spec asks. -/
theorem weave (H : Weave Y P gc ent obj D R i0 m0) (hP : Placed P gc code base ent obj adr) (hra : ∀ f pc, Y.ra (.ofNat (adr f pc)))
    (hC : ∀ {i m a}, CallAt code base m → m.fs = Y.fs i → Y.stk i (m.reg 4) → C m a → Y.Coll i m a)
    (hx : Exe Y.O C code base run) (hk : Grants code base run ∨ ∀ j κ s c M w, R j κ s ≠ .off (.call c M :: w)) (h0 : run 0 = m0) {js : List ι} (hjs : ∀ j, j ∈ js) :
    Woven code base Y ent obj D R i0 m0 run ∨ Starved C code base Y ent obj D R i0 m0 run := by
  have hb0 : (W 0).beg = put1 (fun _ => none) i0 (some (run 0)) := rfl
  have hb : bs i0 = m0 := bgn_eq (n := 0) (by rw [hb0, put1_eq, h0])
  have gd : ∀ j k, Y.Good j (κs j k) := fun j k => kap_good j k
  refine weave_aux H hP hra hC hx hk hb hjs _ 0 (put1 (fun _ => none) i0 (some [])) [] ?_ (Nat.lt_succ_self _)
  have hc : (W 0).cur = i0 := rfl
  have r0 := H.runs κs (fun j => (bs j).stt) gd (by show (bs i0).stt = _; rw [hb]) .start put1_eq (by show ((bs i0).reg 4).toNat = _; rw [hb]; exact H.sp0)
  refine
    { chain := .start, dom := fun k => ?_, suf := fun k lk hk => ?_, now := ⟨[], [], put1_eq, rfl, (fun _ h => nomatch h), .inl rfl⟩, sfx := List.nil_suffix
      len := rfl, col := (fun _ _ _ _ h => nomatch h), nil := fun _ _ => rfl, runs := fun k hk => ?_, tree := ?_, same := fun k hkj x hxk => by rw [hc, hb, h0]; rfl
      park := fun k lk hkj hk => ?_, fresh := fun k hk x _ => by rw [h0], tops := fun k _ => by rw [h0]; exact (H.tw k).2 }
  · rw [hb0]
    by_cases e : k = i0
    · subst e; rw [put1_eq, put1_eq]; exact ⟨nofun, nofun⟩
    · rw [put1_ne e, put1_ne e]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · by_cases e : k = i0
    · subst e; rw [put1_eq] at hk; cases hk; exact List.nil_suffix
    · rw [put1_ne e] at hk; cases hk
  · by_cases e : k = i0
    · subst e; exact r0
    · exact absurd (put1_ne e) hk
  · rw [hc, h0]
    have := start_tree H hP hra (gd i0) (by rw [← hb]; exact r0) H.sp0 H.ip0 (H.win i0).2.2 (H.tw i0).2
    rw [← hb] at this ⊢; exact this
  · rw [hc] at hkj; rw [put1_ne hkj] at hk; cases hk

end

end Mvmproof
