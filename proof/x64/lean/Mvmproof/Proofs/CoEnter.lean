import Mvmproof.Proofs.CoSeg

/-!
# `%co-enter`

The leaving computation's code runs up to the system call that moves the window, and the entered one's from there on
to the switch: the invariant is asked of both.
-/
namespace Mvmproof.Co
open Mvmproof

/-- The eight bytes at `a` are in `W`. -/
def In8 (W : UInt64 → Prop) (a : UInt64) : Prop := ∀ i : Nat, i < 8 → W (a + i.toUInt64)
/-- A coroutine's word: a fixnum from 0 to 63. -/
def IdOk (x : UInt64) : Prop := x.toNat % 2 = 0 ∧ x.toNat < 128

/-- The words a switch writes. -/
def Gc.save (G : Gc) (x : UInt64) : UInt64 := shrW (G.c + (mulW x 128 + 512)) 1
def Gc.scan (G : Gc) (x : UInt64) : UInt64 := G.c + (mulW x 96 + 10240)
def Gc.cur (G : Gc) : UInt64 := shrW (G.c + 16) 1
def Gc.last (G : Gc) (x : UInt64) : UInt64 := shrW (G.c + (mulW x 16 + 21504)) 1
def Gc.rtop (G : Gc) : UInt64 := shrW (G.pg + 156160 + 240) 1
def Gc.rwin (G : Gc) : UInt64 := shrW (G.pg + 156160 + 112) 1
def Gc.state (G : Gc) (x : UInt64) : UInt64 := shrW (G.c + (mulW x 16 + 20480)) 1
/-- Region 0's word for the stack's top. -/
def mtop : UInt64 := 268435544

structure WSw (W : UInt64 → Prop) (G : Gc) : Prop where
  cur : In8 W G.cur
  last : ∀ x, IdOk x → In8 W (G.last x)
  save : ∀ x, IdOk x → ∀ o ∈ [(0 : UInt64), 0x18, 0x38, 0x28], In8 W (G.save x + o)
  state : ∀ x, IdOk x → In8 W (G.state x)
  scan : ∀ x, IdOk x → In8 W (shrW (G.scan x) 1) ∧ ∀ o ∈ [(16 : UInt64), 32, 48, 64], In8 W (shrW (G.scan x + o) 1)
  rtop : In8 W G.rtop
  rwin : In8 W G.rwin
  mtop : In8 W mtop
  lock : In8 W schedLock

/-- What a computation rests on: `GI`, CPU 0, region 0 the active one. -/
structure GA (E : Env) (gc : Bool) (W : UInt64 → Prop) (G : Gc) (p : Gp) (b : Bases) (M : Nat → UInt8) (va : UInt64) : Prop where
  gi : GI E gc W G p b.fs M
  cpu : GCpu E W b.fs M b.gs
  reg : GReg E W b.fs M va
  sw : WSw W G
  cc : ∀ y, CcW b.fs y → E.O y

/-- What one computation writes is not another's to rest on. -/
def Pass (W : UInt64 → Prop) (fs : UInt64) (W' : UInt64 → Prop) (fs' : UInt64) : Prop := ∀ y, W y ∨ CcW fs y → W' y ∨ CcW fs' y

section
variable {E : Env} {gc : Bool} {W W' : UInt64 → Prop} {G : Gc} {p p' : Gp} {b b' : Bases} {fs : UInt64} {M M' : Nat → UInt8} {va : UInt64} {P : Prog}

theorem GA.keepO (g : GA E gc W G p b M va) (hM : ∀ y : UInt64, E.O y → ¬ CcW b.fs y → ¬ W y → M' y.toNat = M y.toNat) : GA E gc W G p b M' va where
  gi := g.gi.keepO hM
  cpu := ⟨g.cpu.1.imp fun _ h => ⟨h.1, h.2.keepO hM⟩, g.cpu.2.keepO hM⟩
  reg := ⟨g.reg.1.keepO hM, by obtain ⟨f, s, a, b, c⟩ := g.reg.2; exact ⟨f, s, a.keepO hM, b.keepO hM, c⟩⟩
  sw := g.sw
  cc := g.cc

theorem GA.keep (g : GA E gc W G p b M va) (hM : ∀ y : UInt64, ¬ CcW b.fs y → ¬ W y → M' y.toNat = M y.toNat) : GA E gc W G p b M' va :=
  g.keepO fun y _ => hM y

/-- After the other wrote what it may. -/
theorem GA.pass (g : GA E gc W' G p' b' M va) (hp : Pass W b.fs W' b'.fs) (hM : ∀ y : UInt64, ¬ CcW b.fs y → ¬ W y → M' y.toNat = M y.toNat) :
    GA E gc W' G p' b' M' va :=
  g.keep fun y h1 h2 => hM y (fun h => (hp y (.inr h)).elim h2 h1) fun h => (hp y (.inl h)).elim h2 h1

theorem writeN_in (h : In8 W a) {v : UInt64} {y : UInt64} (hy : ¬ W y) : writeN M a v 8 y.toNat = M y.toNat :=
  writeN_other _ _ _ _ _ (Nat.le_of_not_lt fun hl => by
    obtain ⟨i, hi, e⟩ := byte_of hl
    exact hy (e ▸ h i hi))
theorem writeN_pt {a v : UInt64} {n : Nat} {x : Nat} (h : M x = M' x) : writeN M a v n x = writeN M' a v n x := by
  unfold writeN; split <;> simp_all

/-- Variables for a stretch: `x` the first 19, the memory `m`. -/
def Λv (Λ : Amb) (b : Bases) (x : Nat → UInt64) (m : Nat → UInt8) : Val where
  x := fun i => (if i < 19 then x i else if i = gsV then b.gs else if i = fsV then b.fs else Λ.X i, fun _ => 0)
  m := fun _ => (0, m)
  I := Λ.I
  F := Λ.F
theorem Λv.ok {Λ : Amb} {b : Bases} {x : Nat → UInt64} {m : Nat → UInt8} : Λ.Ok (Λv Λ b x m) b where
  I := rfl
  F := rfl
  X := fun i h1 h2 h3 => by simp only [Λv]; rw [ite_eq_right (by omega), ite_eq_right h2, ite_eq_right h3]
  gs := rfl
  fs := rfl

/-- Memory after a coroutine is entered. -/
def enter1 (G : Gc) (x : UInt64) (M : Nat → UInt8) : Nat → UInt8 := writeN (writeN M G.rtop (shrW (shlW (G.top x) 1) 1) 8) mtop (shrW (shlW (G.top x) 1) 1) 8
def enter2 (G : Gc) (x : UInt64) (M : Nat → UInt8) : Nat → UInt8 :=
  writeN (writeN (writeN M G.rwin (shrW (G.dlt x) 1) 8) G.cur (shrW x 1) 8) (shrW (G.scan x) 1) 0 8

def eg1 := seg_lit% Sy.run [] s8 coEnterF 3000 0 (Sy.enter coEnterF 1) [false]
def eg2 := seg_lit% Sy.run [] s8 coEnterF 3000 63 (syAt coEnterF [(0, .k 0), (16, .k 0)] 1) [false]

/-- The conditions of a stretch, in words. -/
macro "seg_prep" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [$ls,*, Λv, Lam, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
    Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, gsV, fsV, Nat.reduceLT, Nat.reduceEqDiff])

theorem id0 {x : UInt64} (h : IdOk x) : x &&& 1 = 0 ∧ shrW x 7 = 0 := ⟨ev0 h.1, lt0 (by decide) (by have := h.2; omega)⟩

/-- The thread record's word. -/
theorem GI.recw (g : GI E gc W G p fs M) : (G.pg + 156160).toNat % 2 = 0 ∧ (G.pg + 156160).toNat < 2 ^ 60 := by
  obtain ⟨_, a, b, c⟩ := g.pg
  have k : (156160 : UInt64).toNat = 156160 := rfl
  have := nt_add (a := G.pg) (b := 156160) (by omega)
  omega
theorem GI.tops (g : GI E gc W G p fs M) {x : UInt64} (h : IdOk x) : shlW (G.top x) 1 &&& 1 = 0 ∧ shrW (shlW (G.top x) 1) 62 = 0 := by
  obtain ⟨_, q⟩ := g.top _ h.1 h.2
  have q' := nt_shl1 (a := G.top x) (by omega)
  exact ⟨ev0 (by omega), lt0 (by decide) (by omega)⟩

theorem eg1_cs {x : Nat → UInt64} (g : GA E gc W G p b M (x 17)) (hi : IdOk (x 0)) : ∀ c ∈ eg1.2.2.1, c.holds (Λv (Lam E gc W G p) b x M) E gc b.fs := by
  seg_prep [eg1]
  obtain ⟨i1, i2⟩ := id0 hi
  obtain ⟨r1, r2⟩ := g.gi.recw
  obtain ⟨a1, a2, a3, a4⟩ := offs (d := 240) r1 r2 (by decide) (by decide)
  obtain ⟨t1, t2⟩ := g.gi.tops hi
  exact ⟨g.gi, i1, i2, g.cpu, g.reg, g.gi, trivial, a1, a2, (g.gi.wr g.sw.rtop).1, a3, a4, t1, t2, (g.gi.wr g.sw.mtop).1, trivial, trivial, trivial, t1, t2,
    (g.gi.put g.sw.rtop _).put g.sw.mtop _, i1, i2⟩

theorem eg2_cs {x : Nat → UInt64} (g : GA E gc W G p b M (x 17)) (hi : IdOk (x 0)) : ∀ c ∈ eg2.2.2.1, c.holds (Λv (Lam E gc W G p) b x M) E gc b.fs := by
  seg_prep [eg2]
  obtain ⟨i1, i2⟩ := id0 hi
  obtain ⟨r1, r2⟩ := g.gi.recw
  obtain ⟨a1, a2, a3, a4⟩ := offs (d := 112) r1 r2 (by decide) (by decide)
  obtain ⟨d1, d2, _⟩ := g.gi.dlt hi.1 hi.2
  have g1 := g.gi.put g.sw.rwin (shrW (G.dlt (x 0)) 1)
  have g2 := g1.put g.sw.cur (shrW (x 0) 1)
  have i3 : shrW (x 0) 62 = 0 := lt0 (by decide) (by have := hi.2; omega)
  exact ⟨g.gi, trivial, a1, a2, g.gi, i1, i2, (g.gi.wr g.sw.rwin).1, a3, a4, ev0 d1, lt0 (by decide) (by omega), g1, g.sw.cur, trivial, trivial, i1, i3,
    g2, (g.sw.scan _ hi).1, i1, i2, g2.put (g.sw.scan _ hi).1 _, i1, i2⟩

/-- The call that moves the window to `x`'s. -/
def Gc.call (G : Gc) (x : UInt64) : KCall := ⟨158, 0x1002, sarW (G.dlt x) 1, 0, 0, 0, 0⟩

/-- What a switch into `x` takes from `x`'s save area, VA, VL and NIL going along. -/
def loadR (G : Gc) (x : UInt64) (M : Nat → UInt8) (va vl : UInt64) : Nat → Option UInt64
  | 0 => some (Mvmproof.read64 M (G.save x + 0x28)) | 3 => some (Mvmproof.read64 M (G.save x + 0x18))
  | 4 => some (Mvmproof.read64 M (G.save x)) | 5 => some (Mvmproof.read64 M (G.save x + 0x38))
  | 12 => some va | 14 => some vl | 15 => some nilWord
  | _ => none

/-- A computation `x` entered: the window moved, and off to what its save area says.  `n`: how much was asked of the outside before. -/
theorem enter_run (H : Fns P) {A : Act} {K : Nat → Bool} {z : Nat} {x va : UInt64} (h0 : A.stack = []) (hz : 6000 ≤ z)
    (hx : K 0 = false ∧ A.s.reg 0 = x) (hi : IdOk x) (h17 : K 17 = false ∧ A.s.reg 17 = va) (h18 : K 18 = false) (h19 : K 19 = false ∧ A.s.reg 19 = nilWord)
    (hna : readZ A.s.mem (A.sb.fs + nargsA) 4 = 1) (g : GA E gc W G p A.sb A.s.mem va)
    (g' : GA E gc W' G p' ⟨sarW (G.dlt x) 1, A.sb.gs⟩ A.s.mem va) (hp : Pass W A.sb.fs W' (sarW (G.dlt x) 1))
    (hk : ∀ y, (E.kern A.w.length).wr y ≠ none → ∃ a, E.O a ∧ a.toNat = y) (has : E.aside (E.kern (A.w.length + 1))) :
    ∃ M1, (∀ y : UInt64, ¬ CcW A.sb.fs y → M1 y.toNat = enter1 G x A.s.mem y.toNat) ∧
      (Refused (E.kern A.w.length) (G.call x) M1 ∧ Runs E P gc coEnter 0 z A K (.off (.call (G.call x) M1 :: A.w)) ∨
      ∃ M2 B KB, (∀ y : UInt64, ¬ CcW A.sb.fs y → ¬ CcW (sarW (G.dlt x) 1) y → M2 y.toNat = enter2 G x (enter1 G x A.s.mem) y.toNat) ∧
        let w := .away (G.save x) (loadR G x M2 va (A.s.reg 18)) (Mvmproof.write64 M2 schedLock 0) ⟨sarW (G.dlt x) 1, A.sb.gs⟩ :: .call (G.call x) M1 :: A.w
        let a := E.kern (A.w.length + 1)
        Runs E P gc coEnter 0 z A K (.off w) ∧
        Runs E P gc coEnter 0 z A K (.away 8 A.hd A.hd a.reg (a.oput (Mvmproof.write64 M2 schedLock 0)) ⟨a.fs, a.gs⟩ B KB w)) := by
  have hF : P.fn coEnter = some coEnterF := H (coEnter, coEnterF) (by simp [Co.all])
  let ρ := Λv (Lam E gc W G p) A.sb A.s.reg A.s.mem
  have r0 : Rep1 ρ A coEnterF.n (Sy.enter coEnterF 1) A K := Rep1.enter (by decide) h0
    (fun i hi => by
      have hi' : i = 0 ∨ i = 17 ∨ i = 18 := by omega
      rcases hi' with rfl | rfl | rfl
      · exact ⟨hx.1, rfl⟩
      · exact ⟨h17.1, rfl⟩
      · exact ⟨h18, rfl⟩) h19.1 h19.2 hna fun _ _ => rfl
  obtain ⟨A1, K1, R1, f1, r1⟩ := seg_goes hF (s8_ok H) Λv.ok g.cc r0 (r := eg1) (pc := 0) (fuel := 3000) (or := [false]) (by kernel_rfl)
    (by show 4224 ≤ z; omega) (eg1_cs (by rw [h17.2]; exact g) (by rw [hx.2]; exact hi))
  have e0 := R1.r 0 _ rfl; have e1 := R1.r 1 _ rfl; have e2 := R1.r 2 _ rfl; have e3 := R1.r 3 _ rfl
  have e17 := R1.r 17 _ rfl; have e18 := R1.r 18 _ rfl; have e19 := R1.r 19 _ rfl
  have s0 := R1.sl 0 _ rfl
  have st1 : A1.stack = [] := List.length_eq_zero_iff.mp R1.st.len
  have cl : SysK.three.call A1.s.reg = G.call x := by
    unfold SysK.call Gc.call
    rw [e0.2, e1.2, e2.2, e3.2]
    simp only [T.w, T.ev, Λv, Lam, ite_true, hx.2, Nat.reduceLT]
    rfl
  have mm1 : ∀ y : UInt64, ¬ CcW A.sb.fs y → A1.s.mem y.toNat = enter1 G x A.s.mem y.toNat := fun y hy => by
    rw [R1.m y hy, ← hx.2]; rfl
  refine ⟨A1.s.mem, mm1, ?_⟩
  have fs3 : Fits coEnterF.n (A1.stack.length + 3) z := by unfold Fits at f1 ⊢; rw [st1]; show 160 + 8 + 8 * (0 + 3) + 40 ≤ z; omega
  have us3 : ∀ v, v < SysK.three.nargs → K1 v = false := fun v hv => by
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simp only [SysK.nargs] at hv; omega
    rcases this with rfl | rfl | rfl | rfl
    · exact e0.1
    · exact e1.1
    · exact e2.1
    · exact e3.1
  by_cases hr : Refused (E.kern A.w.length) (G.call x) A1.s.mem
  · refine .inl ⟨hr, r1 _ ?_⟩
    have := Runs.sysOff (E := E) (P := P) (gc := gc) (pc := 62) hF f1 rfl fs3 us3 (by rw [cl]; rfl) (by rw [R1.w]; exact hk) (by rw [cl, R1.w]; exact hr)
    rwa [cl, R1.w] at this
  have hr' : (E.kern A.w.length).ret = 0 ∧ ∀ y, (E.kern A.w.length).put A1.s.mem y = A1.s.mem y :=
    Classical.byContradiction fun h => hr ⟨rfl, h⟩
  obtain ⟨a0, am⟩ := hr'
  let b' : Bases := ⟨sarW (G.dlt x) 1, A.sb.gs⟩
  let A2 := A1.sysd .three (E.kern A1.w.length)
  let K2 : Nat → Bool := fun v => K1 v && v != 0 && v != 16
  have m2 : A2.s.mem = A1.s.mem := by
    show ((E.kern A1.w.length).on (SysK.three.call A1.s.reg)).put A1.s.mem = _
    rw [cl, R1.w, Ans.on, ite_eq_right (show ¬ (G.call x).nr = 1 from (by decide : ¬ (158 : UInt64) = 1))]; exact funext am
  have b2 : A2.sb = b' := by
    show A1.sb.after (SysK.three.call A1.s.reg) _ = _
    rw [cl, R1.w, a0, R1.sb]; rfl
  have w2 : A2.w = .call (G.call x) A1.s.mem :: A.w := by
    show Ev.call (SysK.three.call A1.s.reg) A1.s.mem :: A1.w = _
    rw [cl, R1.w]
  have g2 : GA E gc W' G p' b' A1.s.mem va := g'.pass hp fun y h1 h2 => by
    rw [mm1 y h1, enter1, writeN_in g.sw.mtop h2, writeN_in g.sw.rtop h2]
  let x2 : Nat → UInt64 := fun i => if i = 0 then x else A.s.reg i
  have r2 : Rep1 (Λv (Lam E gc W' G p') b' x2 A1.s.mem) A2 coEnterF.n (syAt coEnterF [(0, .k 0), (16, .k 0)] 1) A2 K2 := by
    refine Rep1.mid st1 ?_ ⟨⟨?_, e17.2⟩, ⟨?_, e18.2⟩, ?_, e19.2⟩ ?_ fun y _ => by rw [m2]; rfl
    · intro q hq
      have ev : ∀ v, v = 0 ∨ v = 16 → A2.s.reg v = 0 := fun v hv => by
        show (if v = 0 ∨ v = 16 then SysK.three.res (E.kern A1.w.length).ret else _) = _
        rw [ite_eq_left hv, R1.w, a0]; rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by simp [K2], ev _ (.inl rfl)⟩
      · exact ⟨by simp [K2], ev _ (.inr rfl)⟩
    · simp [K2, e17.1]
    · simp [K2, e18.1]
    · simp [K2, e19.1]
    · intro i hi
      have : i = 0 := by omega
      subst this
      show A1.slot 0 = _
      rw [s0]; exact congrArg some hx.2
  obtain ⟨A3, K3, R3, f3, r3⟩ := seg_goes hF (s8_ok H) (Λ := Lam E gc W' G p') (gc := gc) (by rw [b2]; exact Λv.ok) (by rw [b2]; exact g2.cc) r2 (r := eg2) (pc := 63) (fuel := 3000) (or := [false]) (by kernel_rfl)
    (by show 4216 ≤ z; omega) (by rw [b2]; exact eg2_cs (x := x2) (by rw [show x2 17 = va from h17.2]; exact g2) hi)
  have e16 := R3.r 16 _ rfl
  have a17 := R3.r 17 _ rfl; have a18 := R3.r 18 _ rfl; have a19 := R3.r 19 _ rfl
  have a16 : A3.s.reg 16 = G.save x := e16.2
  have ew : A3.leave K3 16 :: A3.w = .away (G.save x) (loadR G x A3.s.mem va (A.s.reg 18)) (Mvmproof.write64 A3.s.mem schedLock 0) b' :: .call (G.call x) A1.s.mem :: A.w := by
    have kn : ∀ v w, K3 v = false ∧ A3.s.reg v = w → known K3 A3.s v = some w := fun v w h => by unfold known; rw [h.1, h.2]; rfl
    have k17 := (kn _ _ a17).trans (congrArg some (show _ = va from h17.2))
    have k18 := (kn _ _ a18).trans (congrArg some (show _ = A.s.reg 18 from rfl))
    have k19 := kn _ _ a19
    unfold Act.leave
    rw [a16, R3.sb, R3.w, w2, b2]
    congr 2
    funext n
    unfold leftR loadR
    split <;> first | rfl | exact k17 | exact k18 | exact k19 | (split <;> first | rfl | simp_all)
  have oA : ∀ o ∈ [(0 : UInt64), 0x18, 0x38, 0x28], ∀ i : Nat, i < 8 → E.O (A3.s.reg 16 + o + i.toUInt64) := fun o ho i hi' => by
    rw [a16]; exact (g'.gi.w _ (g'.sw.save x hi o ho i hi')).1
  have oL : ∀ i : Nat, i < 8 → E.O (schedLock + i.toUInt64) := fun i hi' => (g'.gi.w _ (g'.sw.lock i hi')).1
  have l3 : A3.w.length = A.w.length + 1 := by rw [R3.w, w2]; rfl
  have hd3 : A3.hd = A.hd := by rw [R3.hd]; exact R1.hd
  have go : ∀ R, Runs E P gc coEnter 92 z A3 K3 R → Runs E P gc coEnter 0 z A K R := fun R hR =>
    r1 R (.sys hF f1 rfl fs3 us3 (by rw [cl]; rfl) (by rw [R1.w]; exact hk) (r3 R hR))
  refine .inr ⟨A3.s.mem, A3, K3, fun y h1 h2 => ?_, go _ (ew ▸ .restoreOff hF f3 rfl (by decide) e16.1 oA oL), ?_⟩
  · rw [R3.m y (by rw [b2]; exact h2)]
    show writeN (writeN (writeN A1.s.mem _ _ 8) _ _ 8) _ _ 8 y.toNat = _
    exact writeN_pt (writeN_pt (writeN_pt (mm1 y h1)))
  · have := go _ (.restoreCtx hF f3 rfl (by decide) e16.1 oA oL (by rw [l3]; exact has))
    rw [ew, hd3, l3] at this
    exact this
end
end Mvmproof.Co
