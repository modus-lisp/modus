import Mvmproof.Entry
import Mvmproof.Proofs.Take

/-!
# The collector's entry, and the handshake's model

`En.At p m`: thread and memory are where the model's thread is at `p` (`Stw.lean`): `run`, `pSnap`, one of `park`'s places, `rCnt`, `rFr`, or `run` again.  `En.start`, `En.did`, `En.At.oth`, `En.At.goes`, `En.next_ok` as for the other routines; `En.At.done`: how things are at the end, 0x101 or 0x161.
-/
namespace Mvmproof.Thr
open Mvmproof

set_option maxRecDepth 100000 in
theorem ent_chk : ∀ r0, entChk r0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ent_nr : ∀ r0, ((entL r0).all fun k => !k.atRet (entE r0)) = true := by decide +kernel

/-- A thread that comes to the collector's entry: where the code is, the segment bases and the vector registers; the thread table's page, the CPU's number (twice it), the block of the active region, the word that says whether there are regions; the registers. -/
structure En where
  code : List UInt8
  base : Nat
  A : Nat
  fs : UInt64
  gs : UInt64
  xm : Nat → XV
  da : UInt64
  cpu : UInt64
  rb : UInt64
  gate : UInt64
  R0 : Nat → UInt64

namespace En
/-- The thread's region is region 0. -/
def r0 (C : En) : Bool := C.rb == 0x10000040
def v (C : En) : Vl := ⟨fun i => if i < 16 then C.R0 i else if i = 20 then C.da else if i = 21 then C.cpu else if i = 22 then C.rb else if i = 23 then C.gate else if i = 40 then UInt64.ofNat C.A else if i = 41 then C.fs else 0, fun _ _ => 0, (C.gs, C.xm, fun p => C.R0 (p + 15))⟩
abbrev E (C : En) : Env := entE C.r0
/-- The words' addresses (`entW`). -/
def w (C : En) (i : Nat) : UInt64 := C.E.w C.v i
/-- How many they are. -/
abbrev n (C : En) : Nat := (entW C.r0).length

/-- Which place of the model it is. -/
def pl : Nat → Stw.Pc
  | 1 => .pSnap | 2 => .pPub false | 3 => .p1 false | 4 => .pWait false | 5 => .p3 false | 6 => .pChk false | 7 => .pBack false | 8 => .pOut false | 9 => .rCnt false | 10 => .rFr false | _ => .run

variable [Gca]
structure Ok (C : En) : Prop where
  at_ : RtAt C.code C.base C.A enT
  park : RtAt C.code C.base (C.A + 9889) parkT
  ln : ∀ i, i < C.n → (C.w i).toNat + 8 ≤ 2 ^ 64
  ap : ∀ i, i < C.n → ∀ j, j < C.n → i ≠ j → Ap (C.w i) (C.w j)
  da0 : C.da ≠ 0
  rb0 : C.rb ≠ 0
  gate : C.gate &&& 0xFFFFFFFF ≠ 0

/-- At the first byte.  The thread says RUNNING, and there are other threads. -/
structure Start (C : En) (m : X) : Prop where
  rip : m.rip = C.A
  sg : (m.fs, m.gs, m.xmm) = (C.fs, C.gs, C.xm)
  reg : ∀ i, i < 16 → m.reg i = C.R0 i
  st : read64 m.mem (C.w 19) = 3
  tab : read64 m.mem (C.w 21) = C.da
  gate : read64 m.mem (C.w 22) = C.gate
  num : read64 m.mem (C.w 23) = C.cpu
  blk : Rg C.rb (read64 m.mem (C.w 24))
  arm : read64 m.mem (C.w 25) ≠ 0

/-- **The thread is at the model's place `p`.** -/
def At (C : En) (p : Stw.Pc) (m : X) : Prop := ∃ t, pl t = p ∧ On C.E C.v C.A (entL C.r0) t m

/-- The end: at 0x101 with the frontier and the limit that it came with; or at 0x161, and R12 and R14 are what region 0's block has now, and its count is noted.  The twelve registers are on the stack. -/
structure Done (C : En) (m : X) : Prop where
  rsp : m.reg 4 = C.R0 4 - 96
  rbp : m.reg 5 = C.R0 4 - 96
  sg : (m.fs, m.gs, m.xmm) = (C.fs, C.gs, C.xm)
  kept : ∀ i ∈ [3, 13, 15], m.reg i = C.R0 i
  fr : (m.rip = C.A + 0x101 ∧ m.reg 12 = C.R0 12 ∧ m.reg 14 = C.R0 14) ∨
    (m.rip = C.A + 0x161 ∧ C.rb = 0x10000040 ∧ m.reg 12 = read64 m.mem 0x10000070 ∧ m.reg 14 = read64 m.mem 0x10000078 ∧ read64 m.mem (C.fs + 0x10005010) = read64 m.mem 0x10000060)

/-- Published before it says PARKED: its SP, the registers it has pushed, and the frontier, unless that is region 0's. -/
structure Pub (C : En) (M : Nat → UInt8) : Prop where
  sp : read64 M (C.w 20) = C.R0 4 - 136
  pu : ∀ p ∈ entPu, read64 M (C.w p.1) = C.R0 p.2
  fr : C.rb ≠ 0x10000040 → read64 M (C.rb + 0x30) = C.R0 12

/-- `FUTEX_WAKE` of one, on the word on which the collector sleeps. -/
def Wake (C : En) (c : KCall) : Prop := c.nr = 202 ∧ c.a1 = C.da + 0x130C0 ∧ c.a2 = 129 ∧ c.a3 = 1
/-- `FUTEX_WAIT` on the flag, which was not 0, for 20 ms. -/
def Wait (C : En) (c : KCall) (M : Nat → UInt8) : Prop := c.nr = 202 ∧ c.a1 = 0x10000FC8 ∧ c.a2 = 128 ∧ c.a3 ≠ 0 ∧ c.a4 = C.w 18 ∧ read64 M (C.w 18) = 0 ∧ read64 M (C.w 17) = 20000000

/-- The model's steps, and what memory had to be. -/
inductive Mv (C : En) (M : Nat → UInt8) : Stw.Pc → Stw.Pc → Prop
  | park : Mv C M .run .pSnap
  | snap : Mv C M .pSnap (.pPub false)
  | in_ {p p' : Stw.Pc} : Pk.Mv false (read64 M (C.w 28)) p p' → Mv C M p p'
  | back : Mv C M (.pOut false) (.rCnt false)
  | same : (C.r0 = true → read64 M (C.w 26) = read64 M (C.w 27)) → Mv C M (.rCnt false) .run
  | newer : C.r0 = true → read64 M (C.w 26) ≠ read64 M (C.w 27) → Mv C M (.rCnt false) (.rFr false)
  | took : C.r0 = true → Mv C M (.rFr false) .run

/-- What one step does. -/
structure Did (C : En) (p : Stw.Pc) (m : X) (l : List KEv) (m' : X) (l' : List KEv) : Prop where
  kept : ∃ t, pl t = p ∧ Keeps C.E C.v (entMay t) m.mem m'.mem
  log : l' = l ∨ (l' = .sys m.kcall m.mem :: l ∧ p = .pWait false ∧ (C.Wake m.kcall ∨ C.Wait m.kcall m.mem))
  to : C.At p m' ∨ ∃ p', Mv C m.mem p p' ∧ C.At p' m' ∧ (p = .p1 false → C.Pub m.mem) ∧ (p = .pSnap ∨ p = .rFr false → read64 m'.mem (C.w 26) = read64 m'.mem (C.w 27))

section
variable {C : En} {p : Stw.Pc} {m m' : X} {M' : Nat → UInt8} {l l' : List KEv} {κ : Nat → Ans} {k : Nd} {t : Nat}

theorem Ok.env (ok : C.Ok) : C.E.Ok C.v C.code C.base C.A where
  at_ s hs := by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ok.at_
    · cases List.mem_singleton.mp hs; exact ok.park
  a40 _ := rfl
  fa q hq := by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact beq_eq_false_iff_ne.mpr ok.da0
    rcases List.mem_cons.mp hq with rfl | hq
    · exact beq_eq_false_iff_ne.mpr ok.gate
    cases r : C.r0 with
    | true => rw [r] at hq; cases hq
    | false =>
      rw [r] at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact beq_eq_false_iff_ne.mpr ok.rb0
      · cases List.mem_singleton.mp hq; exact r
  ln := ok.ln
  ap := ok.ap
theorem chk (C : En) : C.E.chk entOwn (entMv C.r0) (entEn C.r0) (entL C.r0) = true := (Bool.and_eq_true_iff.mp (ent_chk C.r0)).1

theorem n34 (C : En) {i : Nat} (h : i < 34) : i < C.n := by show i < (entW C.r0).length; cases C.r0 <;> exact Nat.lt_of_lt_of_le h (by decide)
theorem bl (C : En) : (safeBl C.r0).w C.v = C.rb := by
  cases r : C.r0
  · rfl
  · exact (beq_iff_eq.mp r).symm
theorem wE (C : En) {i : Nat} (h : i < 33) : C.w i = ((entW true).getD i (.k 0)).w C.v := by
  show ((entW C.r0).getD i (.k 0)).w C.v = _
  cases C.r0
  · refine congrArg (Ex.w C.v) ?_
    have : ∀ i, i < 33 → (entW false).getD i (.k 0) = (entW true).getD i (.k 0) := by decide
    exact this i h
  · rfl
/-- The frontier in its region's block. -/
theorem wF (C : En) : C.w 33 = C.rb + 0x30 := by
  have : ∀ r, (entW r).getD 33 (.k 0) = (safeBl r).add' (.k 0x30) := by decide
  show ((entW C.r0).getD 33 (.k 0)).w C.v = _
  rw [this, Ex.w_add', bl]; rfl

/-- **At the first byte** the thread is where the model's is when it runs. -/
theorem start (h : C.Start m) : C.At .run m := by
  obtain ⟨z, hz⟩ := Rg.x h.blk C.v rfl
  obtain ⟨k, hk, q⟩ := List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (ent_chk C.r0)).2 z (by cases z <;> decide))
  obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.mp q
  refine ⟨0, rfl, k, hk, beq_iff_eq.mp q2, Nd.le_ok q1 (fun i hi => ((chk_nd C.chk hk).1 i hi).1) ⟨h.rip, h.sg, rfl, fun i hi => ?_, nofun, nofun, fun p hp => ?_⟩⟩
  · have e : ∀ i, i < 16 → ((List.range 16).map fun i => Av.e (.x i)).getD i .any = .e (.x i) := by decide
    show (((List.range 16).map fun i => Av.e (.x i)).getD i .any).is _ _ _ _
    rw [e i hi]; show m.reg i = if i < 16 then C.R0 i else _; rw [ite_eq_left hi]; exact h.reg i hi
  · simp only [entS, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨n34 C (i := 19) (by decide), h.st⟩
    · exact ⟨n34 C (i := 21) (by decide), h.tab⟩
    · exact ⟨n34 C (i := 22) (by decide), h.gate⟩
    · exact ⟨n34 C (i := 23) (by decide), h.num⟩
    · exact ⟨n34 C (i := 24) (by decide), hz⟩
    · exact ⟨n34 C (i := 25) (by decide), h.arm⟩

/-- `entEn`'s parts. -/
theorem enParts {a b c d e f g h i o p : Bool} (H : (a && (!b || c) && (!d || e) && (!f || g) && (!h || i) && !o && (!p || q)) = true) :
    a = true ∧ (b = true → c = true) ∧ (d = true → e = true) ∧ (f = true → g = true) ∧ (h = true → i = true) ∧ (p = true → q = true) := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at H
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, h6⟩ := H
  refine ⟨h1, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · exact h2.resolve_left (by rw [x]; decide)
  · exact h3.resolve_left (by rw [x]; decide)
  · exact h4.resolve_left (by rw [x]; decide)
  · exact h5.resolve_left (by rw [x]; decide)
  · exact h6.resolve_left (by rw [x]; decide)
def en (hk : k ∈ entL C.r0) := enParts (chk_nd C.chk hk).2.1

theorem st_pl : ∀ t, entSt t = UInt64.ofNat (pl t).st | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
/-- **Its record says so.** -/
theorem At.st (h : C.At p m) : read64 m.mem (C.w 19) = UInt64.ofNat p.st := by
  obtain ⟨_, rfl, k, hk, rfl, H⟩ := h
  refine (Sat.lk H (en hk).1).trans ?_
  rw [← st_pl]; rfl
theorem pl_inv : ∀ t, (pl t = .pSnap → t = 1) ∧ (pl t = .pPub false → t = 2) ∧ (pl t = .p1 false → t = 3) ∧ (pl t = .pWait false → t = 4) ∧ (pl t = .rFr false → t = 10)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => by simp [pl]
theorem pl_park : ∀ t, pl t = .pWait false ∨ pl t = .p3 false ∨ pl t = .pChk false ∨ pl t = .pBack false → (decide (3 ≤ t) && decide (t ≤ 7)) = true
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => by simp [pl]
/-- **And has its SP** while it is parked. -/
theorem At.sp (h : C.At p m) (hp : p = .pWait false ∨ p = .p3 false ∨ p = .pChk false ∨ p = .pBack false) : read64 m.mem (C.w 20) = C.R0 4 - 136 := by
  obtain ⟨t, rfl, k, hk, rfl, H⟩ := h
  refine (Sat.lk H ((en hk).2.1 (pl_park _ hp))).trans ?_
  show C.R0 4 + (0 - 136) = _; rw [UInt64.zero_sub, UInt64.sub_eq_add_neg]

/-- **Others write**, but not to the words that are the thread's own there. -/
theorem At.oth (ok : C.Ok) (h : C.At p m) (a : ∀ t, pl t = p → ∀ i ∈ entOwn t, i < C.n → ∀ y, Bw (C.w i) y → M' y = m.mem y) : C.At p { m with mem := M' } := by
  obtain ⟨t, e, h⟩ := h
  exact ⟨t, e, h.oth ok.env (fun k hk => (chk_nd C.chk hk).1) (a t e)⟩

theorem ne_stop (ne : m.rip ≠ C.A + 0x101 ∧ m.rip ≠ C.A + 0x161) : ∀ s ∈ C.E.stop, m.rip ≠ C.A + s := fun s hs => by
  rcases List.mem_cons.mp hs with rfl | hs
  · exact ne.1
  · cases List.mem_singleton.mp hs; exact ne.2
/-- **It is never stuck** before the end. -/
theorem At.goes (ok : C.Ok) (h : C.At p m) (ne : m.rip ≠ C.A + 0x101 ∧ m.rip ≠ C.A + 0x161) : ∃ m' l', StepK κ C.code C.base m l m' l' := by
  obtain ⟨_, -, h⟩ := h
  exact h.goes ok.env C.chk (ne_stop ne)

theorem w34 (C : En) (r : C.r0 = true) : C.w 34 = 0x10000078 := by unfold w Env.w E; rw [r]; rfl
theorem neg (C : En) (x : UInt64) : C.R0 4 + (0 - x) = C.R0 4 - x := by rw [UInt64.zero_sub, UInt64.sub_eq_add_neg]
theorem Sat.rgW' (H : Sat C.E C.v C.A k m) {i j : Nat} (h : (k.g i == .wd j) = true) (hi : i < 16) : m.reg i = read64 m.mem (C.w j) := by
  have := H.reg i hi; rw [beq_iff_eq.mp h] at this; exact this.2

/-- **At the end.** -/
theorem At.done (h : C.At p m) (r : m.rip = C.A + 0x101 ∨ m.rip = C.A + 0x161) : p = .run ∧ C.Done m := by
  obtain ⟨_, e, k, hk, rfl, H⟩ := h
  have hr := H.rip
  have pc : k.pc = 0x101 ∨ k.pc = 0x161 := by omega
  have E := (en hk).2.2.2.2.2 (by rcases pc with q | q <;> (rw [q]; rfl))
  obtain ⟨E, ef⟩ := Bool.and_eq_true_iff.mp E
  obtain ⟨E, ek⟩ := Bool.and_eq_true_iff.mp E
  obtain ⟨E, e5⟩ := Bool.and_eq_true_iff.mp E
  obtain ⟨et, e4⟩ := Bool.and_eq_true_iff.mp E
  have a4 := (Sat.rgE H e4 (by decide)).trans (C.neg 96)
  have a5 := (Sat.rgE H e5 (by decide)).trans (C.neg 96)
  have t : (k.pc = 0x101 ∧ (k.tag = 0 ∨ k.tag = 11)) ∨ (k.pc = 0x161 ∧ k.tag = 12) := by
    rcases pc with q | q
    · rw [ite_eq_left (by rw [q]; rfl)] at et
      exact .inl ⟨q, (Bool.or_eq_true_iff.mp et).imp beq_iff_eq.mp beq_iff_eq.mp⟩
    · rw [ite_eq_right (by rw [q]; decide)] at et
      exact .inr ⟨q, beq_iff_eq.mp et⟩
  refine ⟨?_, a4, a5, H.sg, fun i hi => ?_, ?_⟩
  · rw [← e]; rcases t with ⟨-, t | t⟩ | ⟨-, t⟩ <;> (rw [t]; rfl)
  · have q : ∀ i ∈ [3, 13, 15], i < 16 := by decide
    exact (Sat.rgE H (List.all_eq_true.mp ek i hi) (q i hi)).trans (ite_eq_left (q i hi))
  · rcases t with ⟨q, t⟩ | ⟨q, t⟩
    · rw [ite_eq_right (by rcases t with t | t <;> (rw [t]; decide))] at ef
      obtain ⟨f, g⟩ := Bool.and_eq_true_iff.mp ef
      have b := Sat.rgE H f (by decide)
      have c := Sat.rgE H g (by decide)
      exact .inl ⟨by rw [hr, q], b, c⟩
    · rw [ite_eq_left (by rw [t]; rfl)] at ef
      obtain ⟨f, g⟩ := Bool.and_eq_true_iff.mp ef
      have r34 : 34 < C.n := by have := H.reg 14 (by decide); rw [beq_iff_eq.mp g] at this; exact this.1
      have r : C.r0 = true := by
        cases r : C.r0 with
        | true => rfl
        | false => unfold n at r34; rw [r] at r34; exact absurd r34 (by decide)
      have rb : C.rb = 0x10000040 := beq_iff_eq.mp r
      have b := Sat.rgW' H f (by decide)
      have c := Sat.rgW' H g (by decide)
      have d := Sat.lkW H ((en hk).2.2.2.1 (by rw [t]; rfl))
      rw [wF, rb] at b; rw [w34 C r] at c
      have w26 : C.E.w C.v 26 = C.fs + 0x10005010 := wE C (i := 26) (by decide)
      have w27 : C.E.w C.v 27 = 0x10000060 := wE C (i := 27) (by decide)
      rw [w26, w27] at d
      exact .inr ⟨by rw [hr, q], rb, b, c, d⟩

/-- What it has published when it says PARKED. -/
theorem pub (hk : k ∈ entL C.r0) (ht : k.tag = 3) (H : Sat C.E C.v C.A k m) : C.Pub m.mem := by
  obtain ⟨e, f⟩ := Bool.and_eq_true_iff.mp ((en hk).2.2.1 (by rw [ht]; rfl))
  refine ⟨(Sat.lk H ((en hk).2.1 (by rw [ht]; rfl))).trans (C.neg 136), fun p hp => ?_, fun hr => ?_⟩
  · have q : ∀ p ∈ entPu, p.2 < 16 := by decide
    exact (Sat.lk H (List.all_eq_true.mp e p hp)).trans (ite_eq_left (q p hp))
  · have r : C.r0 = false := beq_eq_false_iff_ne.mpr hr
    rw [← wF C]
    exact Sat.lk H ((Bool.or_eq_true_iff.mp f).resolve_left (by rw [r]; decide))

/-- The kernel is asked for one of two things, and only where it waits. -/
theorem asked (hk : k ∈ entL C.r0) (hs : k.atSys C.E = true) (H : Sat C.E C.v C.A k m) (h0 : m.reg 0 = 202) : pl k.tag = .pWait false ∧ (C.Wake m.kcall ∨ C.Wait m.kcall m.mem) := by
  obtain ⟨t, e⟩ := Bool.and_eq_true_iff.mp ((en hk).2.2.2.2.1 hs)
  refine ⟨by rw [beq_iff_eq.mp t]; rfl, (Bool.or_eq_true_iff.mp e).imp (fun e => ?_) fun e => ?_⟩
  · simp only [takeWake, Bool.and_eq_true] at e
    have a1 := Sat.rgE H e.1.1 (by decide)
    have a2 := Sat.rgE H e.1.2 (by decide)
    have a3 := Sat.rgE H e.2 (by decide)
    exact ⟨h0, a1, a2, a3⟩
  · simp only [entWait, Bool.and_eq_true] at e
    obtain ⟨⟨⟨⟨⟨e7, e6⟩, e2⟩, e10⟩, k0⟩, k1⟩ := e
    have a1 := Sat.rgE H e7 (by decide)
    have a2 := Sat.rgE H e6 (by decide)
    have a4 := (Sat.rgE H e10 (by decide)).trans (wE C (i := 18) (by decide)).symm
    have w0 := Sat.lk H k0
    have w1 := Sat.lk H k1
    exact ⟨h0, a1, a2, Sat.rgZ H e2 (by decide), a4, w0, w1⟩

/-- The table's steps are the model's. -/
theorem mv_ok {M : Nat → UInt8} {t u : Nat} {ev : List Ev} (h : entMv C.r0 t u ev = true) (hf : ∀ e ∈ ev, e.So C.E C.v M) : u = t ∨ Mv C M (pl t) (pl u) := by
  have h := (Bool.and_eq_true_iff.mp h).2
  have so : ∀ {e l}, (ev == e :: l) = true → e.So C.E C.v M := fun q => hf _ (by rw [beq_iff_eq.mp q]; exact List.mem_cons_self)
  split at h
  · exact .inr .park
  · exact .inr .snap
  · exact .inr (.in_ .pub)
  · exact .inr (.in_ .park)
  · exact .inr (.in_ .run)
  · exact .inr (.in_ .again)
  · exact .inr (.in_ (.free (beq_iff_eq.mp (so h))))
  · exact .inr (.in_ (.out (beq_iff_eq.mp (so h))))
  · exact .inr (.in_ (.back (beq_eq_false_iff_ne.mp (so h))))
  · exact .inr .back
  · refine .inr (.same fun r => ?_)
    rw [ite_eq_left r] at h; exact beq_iff_eq.mp (so h)
  · obtain ⟨r, h⟩ := Bool.and_eq_true_iff.mp h
    exact .inr (.newer r (beq_eq_false_iff_ne.mp (so h)))
  · exact .inr (.took h)
  · exact .inl (beq_iff_eq.mp h).symm

theorem mv10 {r : Bool} {ev : List Ev} : ∀ {u : Nat}, entMv r 10 u ev = true → u = 12 ∨ u = 10
  | 12, _ => .inl rfl
  | 10, _ => .inr rfl
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h | 11, h | _ + 13, h => by
    have := (Bool.and_eq_true_iff.mp h).2
    first | cases this | exact absurd (beq_iff_eq.mp this) (by omega)
theorem mv1 {r : Bool} {ev : List Ev} : ∀ {u : Nat}, entMv r 1 u ev = true → u = 2 ∨ u = 1
  | 2, _ => .inl rfl
  | 1, _ => .inr rfl
  | 0, h | _ + 3, h => by
    have := (Bool.and_eq_true_iff.mp h).2
    first | cases this | exact absurd (beq_iff_eq.mp this) (by omega)

/-- **Whatever the thread does next**, in any state of the kernel's: nothing that the model sees, or a step of the model.  (`hκ`: the kernel writes nothing for these calls.) -/
theorem did (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) (h : C.At p m) (ne : m.rip ≠ C.A + 0x101 ∧ m.rip ≠ C.A + 0x161) (o : StepK κ C.code C.base m l m' l') : C.Did p m l m' l' := by
  obtain ⟨t, rfl, h⟩ := h
  have hp : pl t = .p1 false → C.Pub m.mem := fun q => by obtain ⟨k, hk, e, H⟩ := h; exact pub hk (e.trans ((pl_inv t).2.2.1 q)) H
  obtain ⟨u, ev, mv, a, so, kp, as⟩ := h.did ok.env hκ C.chk (ent_nr C.r0) (ne_stop ne) o
  refine ⟨⟨t, rfl, fun y hy => kp y fun i hi => hy i (List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp mv).1 _ hi))⟩, ?_, ?_⟩
  · rcases as with as | ⟨g, h0, k, hk, e, hs, H⟩
    · exact .inl as
    have := asked hk hs H h0; rw [e] at this; exact .inr ⟨g, this⟩
  · by_cases e : u = t
    · subst e; exact .inl ⟨u, rfl, a⟩
    refine .inr ⟨_, (mv_ok mv so).resolve_left e, ⟨u, rfl, a⟩, hp, fun q => ?_⟩
    have u2 : u = 2 ∨ u = 12 := by
      rcases q with q | q
      · have t1 := (pl_inv t).1 q; subst t1; exact .inl ((mv1 mv).resolve_right e)
      · have t1 := (pl_inv t).2.2.2.2 q; subst t1; exact .inr ((mv10 mv).resolve_right e)
    obtain ⟨k, hk, e, H⟩ := a
    exact Sat.lkW H ((en hk).2.2.2.1 (by rw [e]; rcases u2 with q | q <;> (rw [q]; rfl)))

/-! ## And the model -/

/-- What the model's count and the words say of each other, once the thread has noted the count: whether the count is the one that it noted. -/
def Ct (C : En) (i : Nat) (s : Stw.S) (M : Nat → UInt8) : Stw.Pc → Prop
  | .run | .pSnap => True
  | .rFr _ => s.count = (s.th i).snap
  | _ => s.count = (s.th i).snap ↔ read64 M (C.w 26) = read64 M (C.w 27)
/-- Thread `i` of the model is at `p`; the flag is set there if it is here; the first thread is the one whose region is region 0; and for it the count is another there if it is here. -/
structure Lk (C : En) (i : Nat) (p : Stw.Pc) (s : Stw.S) (m : X) : Prop where
  pc : (s.th i).pc = p
  fl : s.flag = none ↔ read64 m.mem (C.w 28) = 0
  i0 : C.r0 = true ↔ i = 0
  ct : C.r0 = true → C.Ct i s m.mem p

theorem mayN : ∀ t j, j = 27 ∨ j = 28 ∨ (j = 26 ∧ t ≠ 1 ∧ t ≠ 10) → ((entMay t).all fun i => decide (i < 34) && i != j) = true
  | 0, _, h | 2, _, h | 3, _, h | 4, _, h | 5, _, h | 6, _, h | 7, _, h | 8, _, h | 9, _, h => by rcases h with rfl | rfl | ⟨rfl, -⟩ <;> decide
  | 1, _, h | 10, _, h => by
    rcases h with rfl | rfl | ⟨-, a, b⟩
    · decide
    · decide
    · first | exact absurd rfl a | exact absurd rfl b
  | _ + 11, _, _ => rfl
/-- What a step does not write. -/
theorem word_kept (ok : C.Ok) (h : ∃ t, pl t = p ∧ Keeps C.E C.v (entMay t) m.mem m'.mem) {j : Nat} (hj : j = 27 ∨ j = 28 ∨ (j = 26 ∧ p ≠ .pSnap ∧ p ≠ .rFr false)) : read64 m'.mem (C.w j) = read64 m.mem (C.w j) := by
  obtain ⟨t, rfl, h⟩ := h
  refine Keeps.rd ok.env h (n34 C (by omega)) (List.all_eq_true.mpr fun i hi => ?_)
  have := List.all_eq_true.mp (mayN t j (hj.imp_right (.imp_right fun ⟨a, b, c⟩ => ⟨a, fun q => b (by rw [q]; rfl), fun q => c (by rw [q]; rfl)⟩))) i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this ⊢
  exact ⟨n34 C this.1, this.2⟩

/-- **The code's step is the model's**: `next now`, `.park` where it is to park and `.go` from there on, which is there to be taken; or the model stays as it is.  (That the first thread's frontier is in the block when it looks there is so in every state that the model can come to.) -/
theorem next_ok (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) {n i : Nat} {s : Stw.S} (hi : i < n) (rs : Stw.Reach Stw.now n s) (h : C.At p m) (k : C.Lk i p s m) (ne : m.rip ≠ C.A + 0x101 ∧ m.rip ≠ C.A + 0x161) (o : StepK κ C.code C.base m l m' l') :
    (C.At p m' ∧ C.Lk i p s m') ∨ ∃ p' s', Mv C m.mem p p' ∧ Stw.next Stw.now n s i (if p = .run then .park else .go) = some s' ∧ C.At p' m' ∧ C.Lk i p' s' m' := by
  have d := did ok hκ h ne o
  have fl : read64 m'.mem (C.w 28) = read64 m.mem (C.w 28) := word_kept ok d.kept (.inr (.inl rfl))
  have w27 : read64 m'.mem (C.w 27) = read64 m.mem (C.w 27) := word_kept ok d.kept (.inl rfl)
  have w26 : p ≠ .pSnap ∧ p ≠ .rFr false → read64 m'.mem (C.w 26) = read64 m.mem (C.w 26) := fun q => word_kept ok d.kept (.inr (.inr ⟨rfl, q⟩))
  have k2 : s.flag = none ↔ read64 m'.mem (C.w 28) = 0 := by rw [fl]; exact k.fl
  have hn : ¬ n ≤ i := by omega
  rcases d.to with a | ⟨p', mv, a, -, t⟩
  · refine .inl ⟨a, k.pc, k2, k.i0, fun r => ?_⟩
    have c := k.ct r
    cases p <;> first | exact c | (simp only [Ct] at c ⊢; rw [w26 (by simp), w27]; exact c)
  · have e := k.pc
    have ct := k.ct
    have ⟨s', h1, h2, h3, h4⟩ : ∃ s', Stw.next Stw.now n s i (if p = .run then .park else .go) = some s' ∧ (s'.th i).pc = p' ∧ s'.flag = s.flag ∧ (C.r0 = true → C.Ct i s' m'.mem p') := by
      cases mv with
      | park => simp [Stw.next, e, hn, Stw.S.put, Stw.upd, Ct]
      | snap => simp [Stw.next, e, hn, Stw.S.put, Stw.upd, Ct, t (.inl rfl)]
      | back => simpa [Stw.next, e, hn, Stw.S.put, Stw.upd, Ct, w27, w26 (by simp)] using ct
      | in_ q =>
        cases q with
        | pub | park | run | again => simpa [Stw.next, e, hn, Stw.S.put, Stw.upd, Ct, Stw.now, w27, w26 (by simp)] using ct
        | back z =>
          have z : s.flag ≠ none := fun q => z (k.fl.mp q)
          simpa [Stw.next, e, hn, Stw.S.put, Stw.upd, Ct, z, w27, w26 (by simp)] using ct
        | out z | free z =>
          have z := k.fl.mpr z
          simpa [Stw.next, e, hn, Stw.S.put, Stw.upd, Ct, z, w27, w26 (by simp)] using ct
      | same z =>
        have q : i ≠ 0 ∨ s.count = (s.th i).snap := by
          cases r : C.r0 with
          | true => exact .inr ((ct r).mpr (z r))
          | false => exact .inl fun q => by rw [k.i0.mpr q] at r; cases r
        simp [Stw.next, e, hn, Stw.S.put, Stw.upd, Ct, q, Stw.Th.looked, Stw.Th.runs]
      | newer r z =>
        have q : ¬ (i ≠ 0 ∨ s.count = (s.th i).snap) := fun q => q.elim (fun q => q (k.i0.mp r)) fun q => z ((ct r).mp q)
        simp [Stw.next, e, hn, q, Stw.S.put, Stw.upd, Ct]
      | took r =>
        cases f : s.front with
        | none =>
          have := (Stw.now_good (rs.step i .go (by simp only [Stw.next, e, hn, f, ↓reduceIte]; rfl))).flt
          cases this
        | some g => simp [Stw.next, e, hn, f, Stw.S.put, Stw.upd, Ct, Stw.Th.looked, Stw.Th.runs]
    exact .inr ⟨p', s', mv, h1, a, h2, by rw [h3]; exact k2, k.i0, h4⟩
end
end En
end Mvmproof.Thr
