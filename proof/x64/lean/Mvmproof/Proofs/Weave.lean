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

The stacks are fixed before the start: their windows made, no handler armed that is not in `Strand.L`.
-/
namespace Mvmproof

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

/-- The end of a stack's run, `m` the machine at its start (`function_returns`). -/
def Post (code : List UInt8) (base : Nat) (E : Env) (L : List Hfr) (m : X) : Ends → X → Prop
  | .ret r Kr b _, m' =>
    m'.rip = (read64 m.mem (m.reg 4)).toNat ∧ m'.reg 4 = m.reg 4 + 8 ∧
    m'.reg 5 = m.reg 5 ∧ m'.reg 3 = m.reg 3 ∧
    (∀ v p, phys v = some p → v ≠ 4 → Kr v = false → m'.reg p = r.reg v) ∧
    (∀ x, E.O x → m'.mem x.toNat = r.mem x.toNat) ∧
    (∀ x : Nat, (m.reg 4).toNat ≤ x → x < E.hi → m'.mem x = m.mem x) ∧
    Win E.fs L m'.mem ∧ m'.sb = b
  | .thr d s g Kt _ _ _, m' =>
    (∃ fr, L[d]? = some fr ∧ m'.rip = fr.ip.toNat ∧ m'.reg 4 = fr.rsp ∧ m'.reg 5 = fr.rbp ∧ m'.reg 3 = fr.rbx) ∧
    m'.reg 0 = tWord ∧ Win E.fs (L.take d) m'.mem ∧
    (∀ x, E.O x → m'.mem x.toNat = s.mem x.toNat) ∧
    (∀ v p, phys v = some p → 17 ≤ v → Kt v = false → m'.reg p = s.reg v) ∧
    (∀ x : Nat, (m.reg 4).toNat ≤ x → x < E.hi → m'.mem x = m.mem x) ∧ m'.sb = ⟨E.fs, g⟩
  | .away _ _ _ r M b _ _ _, m' =>
    m'.rip = (r 0).toNat ∧ m'.reg = r ∧ m'.sb = b ∧ (∀ x, E.O x → m'.mem x.toNat = M x.toNat) ∧
    (∀ x : Nat, (m.reg 4).toNat ≤ x → x < E.hi → m'.mem x = m.mem x)
  | .exit cd s _, m' =>
    SysAt code base m' 2 ∧ m'.reg 0 = 231 ∧ m'.reg 7 = cd ∧ (∀ x, E.O x → m'.mem x.toNat = s.mem x.toNat)
  | .stop o s K _, m' =>
    StopAt code base o m' ∧ (∀ v p, phys v = some p → K v = false → m'.reg p = s.reg v) ∧ (∀ x, E.O x → m'.mem x.toNat = s.mem x.toNat)
  | .off _, _ => True

/-- `function_returns`, its conclusion by name. -/
theorem returns_post {code : List UInt8} {base : Nat} {E : Env} {P : Prog} {gc : Bool} {ent obj : Nat → Nat}
    {adr : Nat → Nat → Nat} (hP : Placed P gc code base ent obj adr) (hap : E.Apart) (hw : E.Hw) (hg : gc = true → E.Cfg)
    {f z : Nat} {F : Fn} (hf : P.fn f = some F) {s : Stt} {h : Nat} {K : Nat → Bool} {R : Ends} (hR : Runs E P gc f 0 z (s.act h) K R)
    {m : X} {L : List Hfr} (hr : m.rip = ent f ∨ m.rip = obj f) (hE : Entry E F.n K s.s [] s.sb m) (hz : (m.reg 4).toNat = E.lo + z)
    (hL : L.length = h + 1) (hc : h ≤ 512) (hW : Win E.fs L m.mem) :
    ReachesK E.kern code base (fun m' l' => LogOk E.O R.log l' ∧ Post code base E L m R m') m [] :=
  (function_returns hP hap hw hg hf hR hr hE nofun hz hL hc hW (l := []) trivial).mono fun _ _ h => by
    cases R <;> exact h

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

/-- What is asked of the stacks `D` in the layout `Y`, the machine starting at `m0` in `i0`. -/
structure Weave (Y : Lay ι) (P : Prog) (gc : Bool) (ent obj : Nat → Nat) (D : ι → Strand)
    (R : ι → (Nat → Ans) → Stt → Ends) (i0 : ι) (m0 : X) : Prop where
  ok : Y.Ok
  cfg : gc = true → ∀ a ∈ cfgWords, ∀ i : Nat, i < 8 → Y.O (a + i.toUInt64)
  size : ∀ j, Y.lo j + (D j).z + 8 ≤ Y.hi j ∧ Y.hi j < 2 ^ 64
  win : ∀ j, (D j).L.length = (D j).h + 1 ∧ (D j).h ≤ 512 ∧ Win (Y.fs j) (D j).L m0.mem
  sp0 : (m0.reg 4).toNat = Y.lo i0 + (D i0).z
  ip0 : m0.rip = ent (D i0).f ∨ m0.rip = obj (D i0).f
  runs : ∀ κ st, (∀ j k, Y.Good j (κ j k)) → st i0 = m0.stt → ∀ {hh j},
    Chain Y ent obj D (fun j => R j (κ j) (st j)) κ st i0 hh j → hh j = some [] → ((st j).reg 4).toNat = Y.lo j + (D j).z →
    Runs (Y.env j (κ j)) P gc (D j).f 0 (D j).z ((st j).act (D j).h) spilled (R j (κ j) (st j))
  /-- a switch's RSP and address are those of a stack not yet begun, or it is into one that is away -/
  to : ∀ κ st, (∀ j k, Y.Good j (κ j k)) → st i0 = m0.stt → ∀ {hh i li a r M b l},
    Chain Y ent obj D (fun j => R j (κ j) (st j)) κ st i0 hh i → hh i = some li → Next (R i (κ i) (st i)).log li (.away a r M b) l →
    ∃ sp ip j, r 4 = some sp ∧ r 0 = some ip ∧
      ((hh j = none ∧ sp.toNat = Y.lo j + (D j).z ∧ (ip.toNat = ent (D j).f ∨ ip.toNat = obj (D j).f)) ∨ (hh j ≠ none ∧ Y.stk j sp))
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

theorem LogOk.split {O : UInt64 → Prop} : ∀ {a : List KEv} {w : List Ev} {b : List KEv}, LogOk O w (a ++ b) →
    LogOk O (w.take a.length) a ∧ LogOk O (w.drop a.length) b
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, _, h => ⟨⟨h.1, (LogOk.split h.2).1⟩, (LogOk.split h.2).2⟩

theorem LogOk.no_away {O : UInt64 → Prop} : ∀ {w : List Ev} {l : List KEv}, LogOk O w l → (∀ e ∈ l, ¬ e.isAway) → ∀ e ∈ w, ¬ e.isAway
  | [], _, _, _ => fun _ h => nomatch h
  | v :: w, e :: l, h, hn => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · intro ha
      have := hn e (List.mem_cons_self ..)
      have h1 := h.1
      cases x <;> try exact ha
      cases e <;> first | exact h1 | exact this trivial
    · exact LogOk.no_away h.2 (fun e he => hn e (List.mem_cons_of_mem _ he)) x hx

theorem KeptL.tail {O : UInt64 → Prop} {κ : Nat → Ans} {M0 : Nat → UInt8} : ∀ {a b : List Ev}, KeptL O κ M0 (a ++ b) → KeptL O κ M0 b
  | [], _, h => h
  | e :: a, _, h => KeptL.tail (a := a) (by cases e <;> first | exact h.2 | exact h)

theorem lastM_skip {κ : Nat → Ans} {M0 : Nat → UInt8} : ∀ {a b : List Ev}, (∀ e ∈ a, ¬ e.isAway) → lastM κ M0 (a ++ b) = lastM κ M0 b
  | [], _, _ => rfl
  | e :: a, b, h => by
    have h1 := h e (List.mem_cons_self ..)
    have h2 := lastM_skip (κ := κ) (M0 := M0) (a := a) (b := b) fun e he => h e (List.mem_cons_of_mem _ he)
    cases e <;> first | exact h2 | exact absurd trivial h1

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

theorem Mv.jmp_eq {O : UInt64 → Prop} {code : List UInt8} {base : Nat} {m m' : X} (hj : JmpAt code base m) (h : Mv O code base m m') :
    m' = { m with rip := (m.reg 0).toNat } := by
  cases h with
  | step h => exact absurd (StepK.step (κ := fun _ => { ret := 0 }) (l := []) h) hj.no_step
  | jmp => rfl
  | sys h | sse h => have := hj.2.symm.trans h.2; cases this
  | @cpu _ _ q h => have := hj.2.symm.trans h.2.1; cases q <;> cases this

/-! ## The proof -/

variable {Y : Lay ι} {P : Prog} {gc : Bool} {ent obj : Nat → Nat} {adr : Nat → Nat → Nat} {D : ι → Strand}
  {R : ι → (Nat → Ans) → Stt → Ends} {i0 : ι} {m0 : X} {code : List UInt8} {base : Nat} {run : Nat → X}

variable (code base) in
/-- What stack `j`'s run reaches, seen with every other stack's bytes counted as the program's too. -/
def Q (Y : Lay ι) (D : ι → Strand) (j : ι) (κ : Nat → Ans) (mj : X) (e : Ends) (m' : X) (l' : List KEv) : Prop :=
  (LogOk (Y.env j κ).O e.log l' ∧ Post code base (Y.env j κ) (D j).L mj e m') ∧ ∀ k : { k // k ≠ j }, LogOk (Y.env2 j k κ).O e.log l'

/-- A stack begun at `m`. -/
theorem start_tree (H : Weave Y P gc ent obj D R i0 m0) (hP : Placed P gc code base ent obj adr) {j : ι} {κ : Nat → Ans} {m : X}
    (hR : Runs (Y.env j κ) P gc (D j).f 0 (D j).z (m.stt.act (D j).h) spilled (R j κ m.stt)) (h4 : (m.reg 4).toNat = Y.lo j + (D j).z) (hr : m.rip = ent (D j).f ∨ m.rip = obj (D j).f)
    (hW : Win (Y.fs j) (D j).L m.mem) :
    ReachesK κ code base (Q code base Y D j κ m (R j κ m.stt)) m [] := by
  obtain ⟨F, hF, hfit⟩ := hR.fits
  have hfit : frameBytes F.n + 8 + 8 * 0 + 40 ≤ (D j).z := hfit
  obtain ⟨sz, sh⟩ := H.size j
  obtain ⟨w1, w2, -⟩ := H.win j
  have ent' : ∀ {E : Env}, E.lo = Y.lo j → E.hi = Y.hi j → Entry E F.n spilled m.stt.s [] m.sb m := fun e1 e2 =>
    { regs := fun v hv hk => by
        cases hp : phys v with
        | some p => rw [vget_phys hp]; show _ = (match phys v with | some p => m.reg p | none => 0); rw [hp]
        | none => rw [phys_none hv hp] at hk; cases hk
      kspill := fun v h => h
      room := by rw [e1]; omega
      top := by rw [e2]; show (m.reg 4).toNat + 8 + 8 * 0 ≤ _; omega
      big := by rw [e2]; exact sh
      heap := fun x _ _ => rfl
      args := fun j w h => by simp at h
      fs := rfl
      gs := rfl }
  have hg : gc = true → (Y.env j κ).Cfg := fun g a ha i hi => Lay.env_O.mpr (H.cfg g a ha i hi)
  have T := returns_post hP Lay.env_apart (Lay.env_hw H.ok) hg hF hR hr (ent' rfl rfl) h4 w1 w2 hW
  refine ReachesK.all (N := (R j κ m.stt).log.length) (fun _ _ h => h.1.length) (fun _ _ h => h.length)
    T fun k => ?_
  · have hR2 := hR.mono_T (T' := fun x => (Y.T x ∧ ¬ Y.stk j x) ∧ ¬ Y.own k x) (fun _ h => h.1)
      fun x hx h => ⟨h, H.ok.ts hx⟩
    have hg2 : gc = true → (Y.env2 j k κ).Cfg := fun g a ha i hi => Lay.env2_O H.ok k.2 (.inl (H.cfg g a ha i hi))
    exact (returns_post (E := Y.env2 j k κ) hP Lay.env2_apart (Lay.env2_hw H.ok k.2) hg2 hF hR2 hr (ent' rfl rfl) h4 w1 w2 hW).mono
      fun _ _ h => h.1

/-- Stack `j` is at its jump away, the machine at `p`, `lg` its log, `l0` the spec's when it was last entered. -/
def Pnd (Y : Lay ι) (j : ι) (κ : Nat → Ans) (M0 : Nat → UInt8) (w : List Ev) (lg : List KEv) (p : X) (l0 : List Ev) : Prop :=
  ∃ a r M b l, Next w l0 (.away a r M b) l ∧ l.length = lg.length ∧ EvOk Y.O (.away a r M b) (.away p) ∧
    (∀ k, k ≠ j → ∀ x, Y.own k x → p.mem x.toNat = M x.toNat) ∧ ∀ x, ¬ Y.O x → M x.toNat = lastM κ M0 l0 x.toNat

theorem pend_of (hY : Y.Ok) {j : ι} {κ : Nat → Ans} {mj : X} {e : Ends} {m' p : X} {es lg : List KEv} {l0 : List Ev}
    (h : ReachesK κ code base (Q code base Y D j κ mj e) m' (.away p :: (es ++ lg))) (hk : KeptL Y.O κ mj.mem e.log)
    (h0 : l0 <:+ e.log) (hl : l0.length = lg.length) (hn : ∀ e ∈ es, ¬ e.isAway) : Pnd Y j κ mj.mem e.log (es ++ lg) p l0 := by
  obtain ⟨m2, lf, ⟨⟨h1, _⟩, h2⟩, pre, rfl⟩ := h.ex
  have s1 := h1.split.2
  have sfx : e.log.drop pre.length <:+ e.log := List.drop_suffix ..
  cases hd : e.log.drop pre.length with
  | nil => rw [hd] at s1; exact s1.elim
  | cons v l =>
    rw [hd] at s1 sfx
    have t := s1.2.split
    have e0 : l.drop es.length = l0 := suffix_unique ((List.drop_suffix ..).trans ((List.suffix_cons ..).trans sfx)) h0 (by
      rw [hl, t.2.length])
    have na := t.1.no_away hn
    have el : l = l.take es.length ++ l0 := by rw [← e0, List.take_append_drop]
    have ka := s1.1
    cases v with
    | away a r M b =>
      refine ⟨a, r, M, b, l, ⟨_, el, sfx, na⟩, s1.2.length.symm, ⟨ka.1, ka.2.1, fun x hx => ka.2.2.1 x (Lay.env_O.mpr hx), ka.2.2.2⟩,
        fun k hkj x hx => ?_, fun x hx => ?_⟩
      · have s2 := (h2 ⟨k, hkj⟩).split.2
        rw [hd] at s2
        exact s2.1.2.2.1 x (Lay.env2_O hY hkj (.inr hx))
      · obtain ⟨q, hq⟩ := sfx
        rw [← hq] at hk
        have := hk.tail.1 x hx
        rw [this, el, lastM_skip na]
    | _ => exact ka.elim

theorem kept_of {j : ι} {κ : Nat → Ans} {m : X} {e : Ends}
    (hR : Runs (Y.env j κ) P gc (D j).f 0 (D j).z (m.stt.act (D j).h) spilled e) : KeptL Y.O κ m.mem e.log := by
  have := (hR.kept (M0 := m.mem) ⟨fun _ _ => rfl, trivial⟩).log
  rwa [show (Y.env j κ).O = Y.O from funext fun x => propext Lay.env_O] at this

theorem back_put {p m2 : X} {M : Nat → UInt8} {x : Nat} (h : p.mem x = M x) : (backA p m2).oput M x = m2.mem x := by
  unfold Ans.oput backA; dsimp only
  by_cases h2 : m2.mem x = p.mem x
  · rw [if_pos h2, h2, h]; rfl
  · rw [if_neg h2]; rfl

/-- The step of a switch into `j`, in the bookkeeping. -/
theorem ws_jmp {n : Nat} {j : ι} (hj : JmpAt code base (run n)) (hg : goes Y (run n) (ws Y code base run i0 n).cur = j) :
    ws Y code base run i0 (n + 1) =
      let w := ws Y code base run i0 n
      let left := put1 w.left w.cur (run n)
      if (w.beg j).isSome then
        { cur := j, beg := w.beg, left := left, log := put1 w.log j (.away (left j) :: w.log j)
          ans := put1 w.ans j (pick (fun a => Y.Good j a ∧ a = backA (left j) (run (n + 1))) :: w.ans j) }
      else { w with cur := j, beg := put1 w.beg j (some (run (n + 1))), left := left } := by
  show (ws Y code base run i0 n).next Y code base (run n) (run (n + 1)) = _
  unfold WS.next
  rw [if_neg (sysAt_no (len' := 0) hj.2 nofun), dif_neg (cpuAt_no hj.2 nofun nofun), if_pos hj, hg]

theorem goes_eq (hY : Y.Ok) {m : X} {i j : ι} (h : Y.stk j (m.reg 4)) : goes Y m i = j := by
  unfold goes
  rw [dif_pos ⟨j, h⟩]
  exact Classical.byContradiction fun hn => hY.stk hn (⟨j, h⟩ : ∃ j, Y.stk j (m.reg 4)).choose_spec h

local notation "W" => ws Y code base run i0
local notation "κs" => kap Y code base run i0
local notation "bs" => bgn Y code base run i0
local notation "Rs" j:max => R j (kap Y code base run i0 j) (X.stt (bgn Y code base run i0 j))

variable (Y D R i0 code base run) in
/-- Stack `j` is away, at step `n`, its registers and log `p`, `lg`; `l0` is the spec's log when it was last entered. -/
structure Parked (j : ι) (p : X) (lg : List KEv) (l0 : List Ev) (mem : Nat → UInt8) : Prop where
  tree : ∀ f, ReachesK (κs j) code base (Q code base Y D j (κs j) (bs j) (Rs j)) (p.landed (κs j lg.length) f) (.away p :: lg)
  pnd : Pnd Y j (κs j) (bs j).mem (Rs j).log lg p l0
  own : ∀ x, Y.own j x → mem x.toNat = p.mem x.toNat

variable (Y P gc ent obj D R i0 m0 code base run) in
/-- The whole at step `n`, just after a switch (or at the start). -/
structure Inv (n : Nat) (hh : ι → Option (List Ev)) : Prop where
  chain : Chain Y ent obj D (fun j => Rs j) κs (fun j => (bs j).stt) i0 hh (W n).cur
  on : hh (W n).cur ≠ none
  dom : ∀ j, (W n).beg j = none ↔ hh j = none
  suf : ∀ j l, hh j = some l → l <:+ (Rs j).log
  len : ∀ l, hh (W n).cur = some l → l.length = ((W n).log (W n).cur).length
  nil : ∀ j, hh j = none → (W n).log j = []
  runs : ∀ j, hh j ≠ none → Runs (Y.env j (κs j)) P gc (D j).f 0 (D j).z ((bs j).stt.act (D j).h) spilled (Rs j)
  tree : ReachesK (κs (W n).cur) code base (Q code base Y D (W n).cur (κs (W n).cur) (bs (W n).cur) (Rs (W n).cur)) (run n) ((W n).log (W n).cur)
  same : ∀ l, hh (W n).cur = some l → ∀ k, k ≠ (W n).cur → ∀ x, Y.own k x →
    (run n).mem x.toNat = lastM (κs (W n).cur) (bs (W n).cur).mem l x.toNat
  park : ∀ j l, j ≠ (W n).cur → hh j = some l → Parked Y D R i0 code base run j ((W n).left j) ((W n).log j) l (run n).mem
  fresh : ∀ j, hh j = none → ∀ x, Y.own j x → (run n).mem x.toNat = m0.mem x.toNat

variable (code base) in
/-- What `weave` says of a run: at some step a stack's run is at its end, and that end is the spec's, for
the answers `κ` and starts `st` this run gave the stacks; `Chain` says how the switches got there. -/
def Woven (Y : Lay ι) (ent obj : Nat → Nat) (D : ι → Strand) (R : ι → (Nat → Ans) → Stt → Ends) (i0 : ι) (m0 : X) (run : Nat → X) : Prop :=
  ∃ (κ : ι → Nat → Ans) (st : ι → X) (n : Nat) (i : ι) (hh : ι → Option (List Ev)) (l es : List Ev),
    (∀ j k, Y.Good j (κ j k)) ∧ st i0 = m0 ∧
    Chain Y ent obj D (fun j => R j (κ j) (st j).stt) κ (fun j => (st j).stt) i0 hh i ∧ hh i = some l ∧
    (R i (κ i) (st i).stt).log = es ++ l ∧ (∀ e ∈ es, ¬ e.isAway) ∧ (∀ w, R i (κ i) (st i).stt ≠ .off w) ∧
    Post code base (Y.env i (κ i)) (D i).L (st i) (R i (κ i) (st i).stt) (run n)

variable (Y R i0 code base run) in
/-- The switches into `j` still to come, at most. -/
noncomputable def togo (n : Nat) (j : ι) : Nat :=
  match (W n).beg j with
  | none => (Rs j).log.length + 1
  | some _ => (Rs j).log.length - ((W n).log j).length

theorem togo_none {n : Nat} {j : ι} (h : (W n).beg j = none) : togo Y R i0 code base run n j = (Rs j).log.length + 1 := by
  unfold togo; rw [h]
theorem togo_some {n : Nat} {j : ι} (h : (W n).beg j ≠ none) : togo Y R i0 code base run n j = (Rs j).log.length - ((W n).log j).length := by
  unfold togo; cases e : (W n).beg j with
  | none => exact absurd e h
  | some => rfl

/-- From one switch to the next. -/
theorem land (H : Weave Y P gc ent obj D R i0 m0) (hP : Placed P gc code base ent obj adr)
    (hx : Exe Y.O code base run) (hb : bs i0 = m0) {n n' : Nat} {hh : ι → Option (List Ev)} (I : Inv Y P gc ent obj D R i0 m0 code base run n hh)
    {es : List KEv} (A : Along Y code base run i0 (W n).cur n n' es) (hj : JmpAt code base (run n'))
    (T : ∀ f, ReachesK (κs (W n).cur) code base (Q code base Y D (W n).cur (κs (W n).cur) (bs (W n).cur) (Rs (W n).cur))
      ((run n').landed (κs (W n).cur ((W n').log (W n).cur).length) f) (.away (run n') :: (W n').log (W n).cur)) :
    ∃ hh', Inv Y P gc ent obj D R i0 m0 code base run (n' + 1) hh' ∧
      (∀ j, togo Y R i0 code base run (n' + 1) j ≤ togo Y R i0 code base run n j) ∧
      togo Y R i0 code base run (n' + 1) (W (n' + 1)).cur < togo Y R i0 code base run n (W (n' + 1)).cur := by
  have gd : ∀ j k, Y.Good j (κs j k) := fun j k => kap_good j k
  have hs0 : (bs i0).stt = m0.stt := by rw [hb]
  obtain ⟨i, hi⟩ : ∃ i, i = (W n).cur := ⟨_, rfl⟩
  obtain ⟨li, hli⟩ : ∃ l, hh i = some l := by rw [hi]; exact Option.ne_none_iff_exists'.mp I.on
  have Ic := I.chain; have Ilen := I.len; have Isame := I.same; have Ipark := I.park
  have A := A
  rw [← hi] at A T Ic Ilen Isame Ipark
  -- the machine jumps
  have m1 : run (n' + 1) = { run n' with rip := ((run n').reg 0).toNat } := Mv.jmp_eq hj (hx n' ⟨_, .jmp hj⟩)
  have mem1 : (run (n' + 1)).mem = (run n').mem := by rw [m1]
  have reg1 : (run (n' + 1)).reg = (run n').reg := by rw [m1]
  have sb1 : (run (n' + 1)).sb = (run n').sb := by rw [m1]; rfl
  -- where the leaving stack is
  have PI : Pnd Y i (κs i) (bs i).mem (Rs i).log (es ++ (W n).log i) (run n') li := by
    have := T (run n')
    rw [A.log] at this
    exact pend_of H.ok this (kept_of (I.runs i (by rw [hli]; nofun))) (I.suf i _ hli) (Ilen _ hli) A.no
  obtain ⟨a, r, M, b, l, hN, hll, hev, hM1, hM2⟩ := id PI
  -- the others' bytes are as they were
  have oth : ∀ k, k ≠ i → ∀ x, Y.own k x → (run n').mem x.toNat = (run n).mem x.toNat := fun k hk x hxk => by
    rw [hM1 k hk x hxk, hM2 x fun h => h (.inr ⟨k, hxk⟩), Isame _ hli k hk x hxk]
  have fresh' : ∀ k, hh k = none → ∀ x, Y.own k x → (run (n' + 1)).mem x.toNat = m0.mem x.toNat := fun k hk x hxk => by
    rw [mem1, oth k (fun e => by rw [e, hli] at hk; cases hk) x hxk, I.fresh k hk x hxk]
  -- every stack begun is away
  have pk : ∀ k lk, hh k = some lk → Parked Y D R i0 code base run k (put1 (W n').left i (run n') k) ((W n').log k) lk (run (n' + 1)).mem := by
    intro k lk hk
    by_cases e : k = i
    · subst e
      rw [put1_eq]
      rw [hli] at hk; cases hk
      exact ⟨T, by rw [A.log]; exact PI, fun x _ => by rw [mem1]⟩
    · rw [put1_ne e, A.left, A.oth k e]
      have q := Ipark k lk e hk
      exact ⟨q.tree, q.pnd, fun x hxk => by rw [mem1, oth k e x hxk]; exact q.own x hxk⟩
  have le_i : ∀ k, ((W n).log k).length ≤ ((W n').log k).length := fun k => by
    by_cases e : k = i
    · subst e; rw [A.log, List.length_append]; omega
    · rw [A.oth k e]; exact Nat.le_refl _
  obtain ⟨sp, ip, j, h4, h0, hto⟩ := H.to κs (fun j => (bs j).stt) gd hs0 Ic hli hN
  have p4 : (run n').reg 4 = sp := hev.2.1 4 sp h4
  have p0 : (run n').reg 0 = ip := hev.2.1 0 ip h0
  rcases hto with ⟨hn, hsp, hip⟩ | ⟨hn, hst⟩
  · -- a stack not yet begun
    obtain ⟨sz, sh⟩ := H.size j
    have hg : goes Y (run n') (W n').cur = j := goes_eq H.ok (by rw [p4]; exact ⟨by omega, by omega⟩)
    have hbn : (W n').beg j = none := by rw [A.beg]; exact (I.dom j).mpr hn
    have w1 := ws_jmp hj hg
    dsimp only at w1
    rw [hbn, A.cur] at w1
    replace w1 : W (n' + 1) = { W n' with cur := j, beg := put1 (W n').beg j (some (run (n' + 1))), left := put1 (W n').left i (run n') } := w1
    have hbj : bs j = run (n' + 1) := bgn_eq (n := n' + 1) (by rw [w1]; exact put1_eq)
    have hji : j ≠ i := fun e => by rw [e, hli] at hn; cases hn
    have lj : (W n').log j = [] := by rw [A.oth j hji]; exact I.nil j hn
    have sp1 : ((run (n' + 1)).reg 4).toNat = Y.lo j + (D j).z := by rw [reg1, p4, hsp]
    have ch := Ic.first hli hN h4 hsp h0 hip hn (fun p w hw => by show (bs j).reg p = w; rw [hbj, reg1]; exact hev.2.1 p w hw)
      (fun x hxo => by show (bs j).mem _ = _; rw [hbj, mem1]; exact hev.2.2.1 x hxo)
      (by show (bs j).sb = b; rw [hbj, sb1]; exact hev.2.2.2)
    have rj := H.runs κs (fun j => (bs j).stt) gd hs0 ch put1_eq (by show ((bs j).reg 4).toNat = _; rw [hbj]; exact sp1)
    refine ⟨put1 hh j (some []), ?_, fun k => ?_, ?_⟩
    · refine
        { chain := ?_, on := by rw [w1]; dsimp only; rw [put1_eq]; nofun, dom := fun k => ?_, suf := fun k lk hk => ?_
          len := fun lk hk => ?_, nil := fun k hk => ?_, runs := fun k hk => ?_, tree := ?_, same := fun lk hk k hkj x hxk => ?_
          park := fun k lk hkj hk => ?_, fresh := fun k hk => ?_ }
      · rw [w1]; exact ch
      · rw [w1]; dsimp only
        by_cases e : k = j
        · subst e; rw [put1_eq, put1_eq]; exact ⟨nofun, nofun⟩
        · rw [put1_ne e, put1_ne e, A.beg]; exact I.dom k
      · by_cases e : k = j
        · subst e; rw [put1_eq] at hk; cases hk; exact List.nil_suffix
        · rw [put1_ne e] at hk; exact I.suf k lk hk
      · rw [w1] at hk ⊢; dsimp only at hk ⊢; rw [put1_eq] at hk; cases hk; rw [lj]; rfl
      · rw [w1]; dsimp only
        by_cases e : k = j
        · subst e; exact lj
        · rw [put1_ne e] at hk; rw [A.oth k fun e => by rw [e, hli] at hk; cases hk]; exact I.nil k hk
      · by_cases e : k = j
        · subst e; exact rj
        · rw [put1_ne e] at hk; exact I.runs k hk
      · rw [w1]; dsimp only; rw [lj]
        have hW : Win (Y.fs j) (D j).L (run (n' + 1)).mem := by
          obtain ⟨g1, g2, g3⟩ := H.win j
          exact Win.congr (E := Y.env j (κs j)) (Lay.env_hw H.ok) (by omega)
            (fun x hxw => (fresh' j hn x (.inr ((Lay.env_H H.ok).mp hxw))).symm) g3
        have := start_tree H hP (by rw [← hbj]; exact rj) sp1 (by rw [m1]; dsimp only; rw [p0]; exact hip) hW
        rw [← hbj] at this ⊢
        exact this
      · rw [w1] at hk hkj ⊢; dsimp only at hk hkj ⊢; rw [put1_eq] at hk; cases hk; rw [hbj]; rfl
      · rw [w1] at hkj ⊢; dsimp only at hkj ⊢; rw [put1_ne hkj] at hk
        exact pk k lk hk
      · by_cases e : k = j
        · subst e; rw [put1_eq] at hk; cases hk
        · rw [put1_ne e] at hk; exact fresh' k hk
    · by_cases e : k = j
      · subst e
        rw [togo_none (n := n) ((I.dom k).mpr hn), togo_some (by rw [w1]; dsimp only; rw [put1_eq]; nofun)]; omega
      · have hbk : (W (n' + 1)).beg k = (W n).beg k := by rw [w1]; dsimp only; rw [put1_ne e, A.beg]
        have hlk : (W (n' + 1)).log k = (W n').log k := by rw [w1]
        by_cases h : (W n).beg k = none
        · rw [togo_none h, togo_none (hbk.trans h)]; exact Nat.le_refl _
        · rw [togo_some h, togo_some (by rw [hbk]; exact h), hlk]; have := le_i k; omega
    · rw [w1]; dsimp only
      rw [togo_none (n := n) ((I.dom j).mpr hn), togo_some (by rw [w1]; dsimp only; rw [put1_eq]; nofun)]; omega
  · -- back into one that is away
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
    rw [← hp] at w1 PJ
    obtain ⟨a', r', M', b', l', hN', hll', hev', hM1', hM2'⟩ := PJ.pnd
    -- what it is answered
    have ga : Y.Good j (backA p (run (n' + 1))) := by
      refine ⟨fun _ h => absurd rfl h, fun x hxn => ?_⟩
      have hne : (run (n' + 1)).mem x ≠ p.mem x := fun e => hxn (if_pos e)
      have h64 := (H.size j).2
      refine ⟨Classical.byContradiction fun hc => ?_, fun y hy hH => ?_⟩
      · have hc : Y.lo j ≤ x ∧ x < Y.hi j := by
          constructor
          · exact Nat.not_lt.mp fun h => hc (.inl h)
          · exact Nat.not_le.mp fun h => hc (.inr h)
        have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have := PJ.own (UInt64.ofNat x) (.inl ⟨by rw [e]; exact hc.1, by rw [e]; exact hc.2⟩)
        rw [e] at this; exact hne this
      · have := PJ.own y (.inr ((Lay.env_H H.ok).mp hH))
        rw [hy] at this; exact hne this
    have hk : κs j ((W n').log j).length = backA p (run (n' + 1)) := by
      have := kap_eq (Y := Y) (code := code) (base := base) (run := run) (i0 := i0) (n := n' + 1) (j := j) (by rw [w1]; exact put1_eq)
      rw [ws_len] at this
      rw [this]
      exact (pick_spec (p := fun a => Y.Good j a ∧ a = backA p (run (n' + 1))) ⟨ga, rfl⟩).2
    have hk' : κs j l'.length = backA p (run (n' + 1)) := by rw [hll']; exact hk
    have lg1 : (W (n' + 1)).log j = .away p :: (W n').log j := by rw [w1]; exact put1_eq
    obtain ⟨-, -, sf, -⟩ := id hN'
    refine ⟨put1 hh j (some (.away a' r' M' b' :: l')), ?_, fun k => ?_, ?_⟩
    · refine
        { chain := ?_, on := by rw [w1]; dsimp only; rw [put1_eq]; nofun, dom := fun k => ?_, suf := fun k lk hk => ?_
          len := fun lk hk => ?_, nil := fun k hk => ?_, runs := fun k hk => ?_, tree := ?_, same := fun lk hk k hkj x hxk => ?_
          park := fun k lk hkj hk => ?_, fresh := fun k hk => ?_ }
      · rw [w1]
        refine Ic.back hli hN h4 hst hlj hN' (fun p w hw => ?_) (fun x hxo => ?_) ?_
        · rw [hk']; show (run (n' + 1)).reg p = w; rw [reg1]; exact hev.2.1 p w hw
        · rw [hk', back_put (hev'.2.2.1 x hxo), mem1]; exact hev.2.2.1 x hxo
        · rw [hk']; show (run (n' + 1)).sb = b; rw [sb1]; exact hev.2.2.2
      · rw [w1]; dsimp only; rw [A.beg]
        by_cases e : k = j
        · subst e; rw [put1_eq, I.dom k]; exact ⟨fun h => absurd h hn, nofun⟩
        · rw [put1_ne e]; exact I.dom k
      · by_cases e : k = j
        · subst e; rw [put1_eq] at hk; cases hk; exact sf
        · rw [put1_ne e] at hk; exact I.suf k lk hk
      · have hc : (W (n' + 1)).cur = j := by rw [w1]
        rw [hc] at hk ⊢; rw [put1_eq] at hk; cases hk; rw [lg1, List.length_cons, List.length_cons, hll']
      · by_cases e : k = j
        · subst e; rw [put1_eq] at hk; cases hk
        · rw [put1_ne e] at hk; rw [w1]; dsimp only
          rw [put1_ne e, A.oth k fun e => by rw [e, hli] at hk; cases hk]; exact I.nil k hk
      · by_cases e : k = j
        · subst e; exact I.runs k hn
        · rw [put1_ne e] at hk; exact I.runs k hk
      · have hc : (W (n' + 1)).cur = j := by rw [w1]
        rw [hc, lg1]
        have := PJ.tree (run (n' + 1))
        rwa [hk, backA_landed (by rw [m1])] at this
      · have hc : (W (n' + 1)).cur = j := by rw [w1]
        rw [hc] at hk hkj ⊢; rw [put1_eq] at hk; cases hk
        show _ = (κs j l'.length).oput M' x.toNat
        rw [hk', back_put (hM1' k hkj x hxk)]
      · have hc : (W (n' + 1)).cur = j := by rw [w1]
        rw [hc] at hkj; rw [put1_ne hkj] at hk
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
    · have hc : (W (n' + 1)).cur = j := by rw [w1]
      have hb0 : (W n).beg j ≠ none := fun e => hn ((I.dom j).mp e)
      have hb1 : (W (n' + 1)).beg j ≠ none := by rw [w1]; dsimp only; rw [A.beg]; exact hb0
      rw [hc, togo_some hb0, togo_some hb1, lg1, List.length_cons]
      have := le_i j; have := sf.length_le; rw [List.length_cons, hll'] at this; omega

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

theorem weave_aux (H : Weave Y P gc ent obj D R i0 m0) (hP : Placed P gc code base ent obj adr)
    (hx : Exe Y.O code base run) (hk : Grants code base run ∨ ∀ j κ s c M w, R j κ s ≠ .off (.call c M :: w)) (hb : bs i0 = m0) {js : List ι} (hjs : ∀ j, j ∈ js) :
    ∀ c n hh, Inv Y P gc ent obj D R i0 m0 code base run n hh → (js.map (togo Y R i0 code base run n)).sum < c → Woven code base Y ent obj D R i0 m0 run := by
  intro c
  induction c with
  | zero => intro _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ c ih =>
    intro n hh I hc
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp I.on
    obtain ⟨n', es, A, alt⟩ := seg hx I.tree n rfl rfl rfl
    have gd : ∀ j k, Y.Good j (κs j k) := fun j k => kap_good j k
    rcases alt with hq | ⟨hj, T⟩
    · -- the end
      obtain ⟨⟨h1, h2⟩, -⟩ := hq
      rw [A.log] at h1
      have s := h1.split
      have e0 := suffix_unique (List.drop_suffix ..) (I.suf _ _ hl) (by rw [I.len _ hl, s.2.length])
      have na := s.1.no_away A.no
      have el := (List.take_append_drop es.length (Rs (W n).cur).log).symm
      rw [e0] at el
      refine ⟨κs, bs, n', _, hh, l, _, gd, hb, I.chain, hl, el, na, fun w hw => ?_, h2⟩
      have hlw : (Rs (W n).cur).log = w := by rw [hw]; rfl
      have hd : (∃ a r M b w', w = Ev.away a r M b :: w') ∨ ∃ (c : KCall) (M : Nat → UInt8) (w' : List Ev) (_ : w = .call c M :: w'), Refused (κs (W n).cur w'.length) c M := by
        rcases (I.runs _ I.on).off_head hw with h | ⟨c, M, w', h1, h2⟩
        · exact .inl h
        · exact .inr ⟨c, M, w', h1, h2⟩
      have hs := H.stays κs (fun j => (bs j).stt) gd (by show (bs i0).stt = _; rw [hb]) I.chain hl
      rcases hd with ⟨a, r, M, b, w', e⟩ | ⟨c, M, w', e, hr⟩
      case inr =>
        cases es with
        | nil => exact hs (hw.trans (by rw [← hlw, el]; rfl))
        | cons v t =>
          have h1' := h1
          rw [hlw, e] at h1'
          have h1' : EvOk _ _ _ ∧ LogOk _ _ _ := h1'
          obtain ⟨h3, h4⟩ := h1'
          cases v with
          | sys c' M' =>
            obtain ⟨rfl, h3⟩ : c' = c ∧ _ := h3
            obtain ⟨k, k1, k2, k3⟩ := A.sys [] c' M' t rfl
            have h5 : (t ++ (W n).log (W n).cur).length = w'.length := h4.length
            rw [← List.length_append, h5] at k3
            rcases hk with hk | hk
            · exact hk.no k3 k1 (fun x hx => by rw [k2]; exact h3 x (Lay.env_O.mpr hx)) hr
            · exact hk _ _ _ _ _ _ (hw.trans (by rw [e]))
          | _ => exact h3.elim
      cases ht : (Rs (W n).cur).log.take es.length with
      | nil =>
        rw [ht] at el
        exact H.stays κs (fun j => (bs j).stt) gd (by show (bs i0).stt = _; rw [hb]) I.chain hl (hw.trans (by rw [← hlw, el]; rfl))
      | cons v t =>
        rw [ht] at el na
        rw [hlw, e] at el
        exact na v (List.mem_cons_self ..) (by rw [← (List.cons.inj el).1]; trivial)
    · obtain ⟨hh', I', h1, h2⟩ := land H hP hx hb I A hj T
      exact ih _ _ I' (by have := sum_lt h1 (hjs _) h2; omega)

/-- **Several stacks on one machine.**  Any run of the machine from `i0`'s entry gets to the end one of the
stacks' specs gives, the answers to each stack being what the machine and the other stacks did.  `hk`: the kernel
moves the segment base when asked, or no spec asks. -/
theorem weave (H : Weave Y P gc ent obj D R i0 m0) (hP : Placed P gc code base ent obj adr)
    (hx : Exe Y.O code base run) (hk : Grants code base run ∨ ∀ j κ s c M w, R j κ s ≠ .off (.call c M :: w)) (h0 : run 0 = m0) {js : List ι} (hjs : ∀ j, j ∈ js) : Woven code base Y ent obj D R i0 m0 run := by
  have hb0 : (W 0).beg = put1 (fun _ => none) i0 (some (run 0)) := rfl
  have hb : bs i0 = m0 := bgn_eq (n := 0) (by rw [hb0, put1_eq, h0])
  have gd : ∀ j k, Y.Good j (κs j k) := fun j k => kap_good j k
  refine weave_aux H hP hx hk hb hjs _ 0 (put1 (fun _ => none) i0 (some [])) ?_ (Nat.lt_succ_self _)
  have hc : (W 0).cur = i0 := rfl
  have r0 := H.runs κs (fun j => (bs j).stt) gd (by show (bs i0).stt = _; rw [hb]) .start put1_eq (by show ((bs i0).reg 4).toNat = _; rw [hb]; exact H.sp0)
  refine
    { chain := .start, on := by rw [hc, put1_eq]; nofun, dom := fun k => ?_, suf := fun k lk hk => ?_
      len := fun lk hk => ?_, nil := fun _ _ => rfl, runs := fun k hk => ?_, tree := ?_, same := fun lk hk k hkj x hxk => ?_
      park := fun k lk hkj hk => ?_, fresh := fun k hk x _ => by rw [h0] }
  · rw [hb0]
    by_cases e : k = i0
    · subst e; rw [put1_eq, put1_eq]; exact ⟨nofun, nofun⟩
    · rw [put1_ne e, put1_ne e]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · by_cases e : k = i0
    · subst e; rw [put1_eq] at hk; cases hk; exact List.nil_suffix
    · rw [put1_ne e] at hk; cases hk
  · rw [hc, put1_eq] at hk; cases hk; rfl
  · by_cases e : k = i0
    · subst e; exact r0
    · exact absurd (put1_ne e) hk
  · rw [hc, h0]
    have := start_tree H hP (by rw [← hb]; exact r0) H.sp0 H.ip0 (H.win i0).2.2
    rw [← hb] at this ⊢; exact this
  · rw [hc, put1_eq] at hk; cases hk; rw [hc, hb, h0]; rfl
  · rw [hc] at hkj; rw [put1_ne hkj] at hk; cases hk

end

end Mvmproof
