import Mvmproof.Park
import Mvmproof.Stw
import Mvmproof.Proofs.ThrStep

/-!
# `park` and the handshake's model

`Pk.At b p m`: thread and memory are where the model's thread is at `p` (`Stw.lean`), `b` saying which way it came.
* `Pk.start`: at the first byte it is at `pPub`.
* `Pk.did`: whatever the thread does next, it is still at `p`, or has made a step of the model from there, or has returned; and what it has written and asked the kernel for.
* `Pk.At.oth`: it stays at `p` when others write, if they leave the thread's own words (`own`) alone.
* `Pk.At.goes`: it is never stuck.
* `Pk.next_ok`: the steps are those of `Stw.next now`.
-/
namespace Mvmproof.Thr
open Mvmproof

set_option maxRecDepth 100000 in
theorem park_chk : ∀ r0, parkChk r0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem parkB_ok : parkB = parkT.bytes ∧ parkB.length = 378 := by decide +kernel
/-- The 378 bytes at `A` are all that is asked of the code. -/
theorem park_at [Gca] {code rest : List UInt8} {base A : Nat} (h1 : base ≤ A) (h2 : code.drop (A - base) = parkB ++ rest) (h3 : A + 378 < 2 ^ 64) (h4 : ∀ u, u ≠ 0 → A + u ≠ gcA) : RtAt code base A parkT :=
  ⟨h1, ⟨rest, by rw [h2, parkB_ok.1]⟩, parkT_ok, by rw [← parkB_ok.1, parkB_ok.2]; exact h3, h4⟩

/-- A call of `park`: where the code is, the segment bases and the vector registers; the thread table's page, the CPU's number, the block of the active region, the word that says whether there are regions; the registers. -/
structure Pk where
  code : List UInt8
  base : Nat
  P : Nat
  fs : UInt64
  gs : UInt64
  xm : Nat → XV
  da : UInt64
  cpu : UInt64
  rb : UInt64
  gate : UInt64
  R0 : Nat → UInt64

namespace Pk
/-- The thread's region is region 0. -/
def r0 (C : Pk) : Bool := C.rb == 0x10000040
def v (C : Pk) : Vl := ⟨fun i => if i < 16 then C.R0 i else if i = 20 then C.da else if i = 21 then C.cpu else if i = 22 then C.rb else if i = 23 then C.gate else if i = 41 then C.fs else 0, fun _ _ => 0, (C.gs, C.xm, fun p => C.R0 (p + 15))⟩
abbrev E (C : Pk) : Env := parkE C.r0
/-- The words' addresses (`parkW`). -/
def w (C : Pk) (i : Nat) : UInt64 := C.E.w C.v i
/-- How many they are. -/
abbrev n (C : Pk) : Nat := (parkW C.r0).length

/-- Which place of the model it is. -/
def pl (b : Bool) : Nat → Stw.Pc | 0 => .pPub b | 1 => .p1 b | 2 => .pWait b | 3 => .p3 b | 4 => .pChk b | 5 => .pBack b | _ => .pOut b
/-- The words that others leave alone while the thread is there. -/
def own : Stw.Pc → List Nat | .pPub _ | .p1 _ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18] | .pOut _ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] | _ => [0, 1, 2, 3, 4]
/-- The words that it may write there. -/
def may : Stw.Pc → List Nat | .pPub _ => [3, 5, 6, 7, 8, 18] | .p1 _ | .pBack _ => [2] | .pWait _ => [0, 1, 14, 15, 16, 17] | .p3 _ => [2, 15] | _ => []

variable [Gca]
structure Ok (C : Pk) : Prop where
  at_ : RtAt C.code C.base C.P parkT
  ln : ∀ i, i < C.n → (C.w i).toNat + 8 ≤ 2 ^ 64
  ap : ∀ i, i < C.n → ∀ j, j < C.n → i ≠ j → Ap (C.w i) (C.w j)
  rb0 : C.rb ≠ 0
  gate : C.gate &&& 0xFFFFFFFF ≠ 0

/-- At the first byte.  The thread says RUNNING. -/
structure Start (C : Pk) (m : X) : Prop where
  rip : m.rip = C.P
  sg : (m.fs, m.gs, m.xmm) = (C.fs, C.gs, C.xm)
  reg : ∀ i, i < 16 → m.reg i = C.R0 i
  st : read64 m.mem (C.w 2) = 3
  tab : read64 m.mem (C.w 4) = C.da
  gate : read64 m.mem (C.w 10) = C.gate
  num : read64 m.mem (C.w 11) = C.cpu
  blk : read64 m.mem (C.w 12) = C.rb

/-- **The thread is at the model's place `p`.** -/
def At (C : Pk) (b : Bool) (p : Stw.Pc) (m : X) : Prop := ∃ k ∈ parkL C.r0, pl b k.tag = p ∧ Sat C.E C.v C.P k m

/-- Back at the caller: RDI, RSI, RDX and R10 are what is in the pushed words now, which the collector may have changed; so is the way back. -/
structure Out (C : Pk) (m : X) : Prop where
  rip : m.rip = (read64 m.mem (C.w 9)).toNat
  rsp : m.reg 4 = C.R0 4 + 8
  kept : ∀ i ∈ [3, 5, 9, 12, 13, 14, 15], m.reg i = C.R0 i
  r10 : m.reg 10 = read64 m.mem (C.w 5)
  rdx : m.reg 2 = read64 m.mem (C.w 6)
  rsi : m.reg 6 = read64 m.mem (C.w 7)
  rdi : m.reg 7 = read64 m.mem (C.w 8)
  sg : (m.fs, m.gs, m.xmm) = (C.fs, C.gs, C.xm)

/-- Published before it says PARKED: its SP, the registers it has pushed, and the frontier, unless that is region 0's. -/
structure Pub (C : Pk) (M : Nat → UInt8) : Prop where
  sp : read64 M (C.w 3) = C.R0 4 - 32
  r10 : read64 M (C.w 5) = C.R0 10
  rdx : read64 M (C.w 6) = C.R0 2
  rsi : read64 M (C.w 7) = C.R0 6
  rdi : read64 M (C.w 8) = C.R0 7
  fr : C.rb ≠ 0x10000040 → read64 M (C.rb + 0x30) = C.R0 12

/-- `FUTEX_WAKE` of one, on the word on which the collector sleeps. -/
def Wake (C : Pk) (c : KCall) : Prop := c.nr = 202 ∧ c.a1 = C.w 14 ∧ c.a2 = 129 ∧ c.a3 = 1
/-- `FUTEX_WAIT` on the flag, which was not 0, for 20 ms. -/
def Wait (C : Pk) (c : KCall) (M : Nat → UInt8) : Prop := c.nr = 202 ∧ c.a1 = 0x10000FC8 ∧ c.a2 = 128 ∧ c.a3 ≠ 0 ∧ c.a4 = C.w 0 ∧ read64 M (C.w 0) = 0 ∧ read64 M (C.w 1) = 20000000

/-- The model's steps, and what the flag was. -/
inductive Mv (b : Bool) (f : UInt64) : Stw.Pc → Stw.Pc → Prop
  | pub : Mv b f (.pPub b) (.p1 b)
  | park : Mv b f (.p1 b) (.pWait b)
  | free : f = 0 → Mv b f (.pWait b) (.p3 b)
  | run : Mv b f (.p3 b) (.pChk b)
  | out : f = 0 → Mv b f (.pChk b) (.pOut b)
  | back : f ≠ 0 → Mv b f (.pChk b) (.pBack b)
  | again : Mv b f (.pBack b) (.pWait b)

/-- Only these words have changed. -/
def Kept (C : Pk) (l : List Nat) (M M' : Nat → UInt8) : Prop := ∀ y, (∀ i ∈ l, ¬ Bw (C.w i) y) → M' y = M y

/-- What one step does. -/
structure Did (C : Pk) (b : Bool) (p : Stw.Pc) (m : X) (l : List KEv) (m' : X) (l' : List KEv) : Prop where
  kept : C.Kept (may p) m.mem m'.mem
  log : l' = l ∨ (p = .pWait b ∧ l' = .sys m.kcall m.mem :: l ∧ (C.Wake m.kcall ∨ C.Wait m.kcall m.mem))
  to : C.At b p m' ∨ (∃ p', Mv b (read64 m.mem (C.w 13)) p p' ∧ C.At b p' m' ∧ (p = .p1 b → C.Pub m.mem)) ∨ (p = .pOut b ∧ C.Out m')

section
variable {C : Pk} {b : Bool} {p : Stw.Pc} {m m' : X} {M' : Nat → UInt8} {l l' : List KEv} {κ : Nat → Ans} {k : Nd}

theorem Ok.env (ok : C.Ok) : C.E.Ok C.v C.code C.base C.P where
  at_ := ok.at_
  fa q hq := by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact beq_eq_false_iff_ne.mpr ok.gate
    rcases List.mem_cons.mp hq with rfl | hq
    · exact beq_eq_false_iff_ne.mpr ok.rb0
    · cases List.mem_singleton.mp hq; rfl
  ln := ok.ln
  ap := ok.ap

theorem chk (C : Pk) : C.E.chk parkOwn parkMv (parkEn C.r0) (parkL C.r0) = true := (Bool.and_eq_true_iff.mp (park_chk C.r0)).1

/-- The words that have no `.x 22` in their address are the same whichever region it is. -/
theorem wE (C : Pk) {i : Nat} (h : i < 18) : C.w i = ((parkW true).getD i (.k 0)).w C.v := by
  show ((parkW C.r0).getD i (.k 0)).w C.v = _
  cases C.r0
  · refine congrArg (Ex.w C.v) ?_
    have : ∀ i, i < 18 → (parkW false).getD i (.k 0) = (parkW true).getD i (.k 0) := by decide
    exact this i h
  · rfl
theorem wF (C : Pk) (h : C.r0 = false) : C.w 18 = C.rb + 0x30 := by unfold Pk.w Env.w Pk.E; rw [h]; rfl

/-- **At the call** the thread is where the model's is when it is to publish. -/
theorem start (ok : C.Ok) (h : C.Start m) (b : Bool) : C.At b (.pPub b) m := by
  obtain ⟨k, hk, q⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp (park_chk C.r0)).2
  obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.mp q
  refine ⟨k, hk, by rw [beq_iff_eq.mp q2]; rfl, Nd.le_ok q1 (fun i hi => ((chk_nd C.chk hk).1 i hi).1) ⟨h.rip, h.sg, by decide, fun i hi => ?_, nofun, fun p hp => ?_⟩⟩
  · have e : ∀ i, i < 16 → parkS.g i = .e (.x i) := by decide
    rw [e i hi]; show m.reg i = if i < 16 then C.R0 i else _; rw [ite_eq_left hi]; exact h.reg i hi
  · have n18 : ∀ i, i < 18 → i < C.E.W.length := by intro i hi; show i < (parkW C.r0).length; cases C.r0 <;> exact Nat.lt_of_lt_of_le hi (by decide)
    simp only [parkS, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨n18 _ (by decide), h.st⟩
    · exact ⟨n18 _ (by decide), h.tab⟩
    · exact ⟨n18 _ (by decide), h.gate⟩
    · exact ⟨n18 _ (by decide), h.num⟩
    · exact ⟨n18 _ (by decide), h.blk⟩

theorem en (hk : k ∈ parkL C.r0) : parkEn C.r0 k = true := (chk_nd C.chk hk).2.1
theorem Sat.lk (H : Sat C.E C.v C.P k m) {i : Nat} {x : Ex} (h : (look i k.kn == some (.e x)) = true) : read64 m.mem (C.w i) = x.w C.v := (H.kn _ (look_mem (beq_iff_eq.mp h))).2
theorem Sat.rgE (H : Sat C.E C.v C.P k m) {i : Nat} {x : Ex} (h : (k.g i == .e x) = true) (hi : i < 16) : m.reg i = x.w C.v := by
  have := H.reg i hi; rw [beq_iff_eq.mp h] at this; exact this
theorem Sat.rgW (H : Sat C.E C.v C.P k m) {i j : Nat} (h : (k.g i == .wd j) = true) (hi : i < 16) : m.reg i = read64 m.mem (C.w j) := by
  have := H.reg i hi; rw [beq_iff_eq.mp h] at this; exact this.2

theorem st_pl (b : Bool) : ∀ t, parkSt t = UInt64.ofNat (pl b t).st | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
/-- **Its record says so.** -/
theorem At.st (h : C.At b p m) : read64 m.mem (C.w 2) = UInt64.ofNat p.st := by
  obtain ⟨k, hk, rfl, H⟩ := h
  have e := en hk
  simp only [parkEn, Bool.and_eq_true] at e
  rw [Sat.lk H e.1.1.1.1, ← st_pl]; rfl
/-- **And has its SP**, once that is published. -/
theorem At.sp (h : C.At b p m) (hp : p ≠ .pPub b) : read64 m.mem (C.w 3) = C.R0 4 - 32 := by
  obtain ⟨k, hk, rfl, H⟩ := h
  have e := en hk
  simp only [parkEn, Bool.and_eq_true] at e
  rcases Bool.or_eq_true_iff.mp e.1.1.1.2 with q | q
  · rw [beq_iff_eq.mp q] at hp; exact absurd rfl hp
  · rw [Sat.lk H q]; show C.R0 4 + (0 - 32) = _; rw [UInt64.zero_sub, UInt64.sub_eq_add_neg]

theorem own_pl (b : Bool) : ∀ t, parkOwn t = own (pl b t) | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
theorem may_pl (b : Bool) : ∀ t, parkMay t = may (pl b t) | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
/-- **Others write**, but not to the words that are the thread's own there. -/
theorem At.oth (ok : C.Ok) (h : C.At b p m) (a : ∀ i ∈ own p, i < C.n → ∀ y, Bw (C.w i) y → M' y = m.mem y) : C.At b p { m with mem := M' } := by
  obtain ⟨k, hk, rfl, H⟩ := h
  refine ⟨k, hk, rfl, H.oth fun i hi => ?_⟩
  obtain ⟨q1, q2⟩ := (chk_nd C.chk hk).1 i hi
  rw [own_pl b] at q2
  exact read64_agree fun j hj => a i q2 q1 _ (Bw.of (ok.ln i q1) hj)

/-- **It is never stuck.** -/
theorem At.goes (ok : C.Ok) (h : C.At b p m) : ∃ m' l', StepK κ C.code C.base m l m' l' := by
  obtain ⟨k, hk, -, H⟩ := h
  exact goes_ok ok.env H ((chk_nd C.chk hk).2.2 nofun)

/-- What it has published when it says PARKED. -/
theorem pub (hk : k ∈ parkL C.r0) (ht : k.tag = 1) (H : Sat C.E C.v C.P k m) : C.Pub m.mem := by
  have e := en hk
  simp only [parkEn, Bool.and_eq_true, ht] at e
  obtain ⟨⟨⟨⟨-, s⟩, e⟩, -⟩, -⟩ := e
  have s : (look 3 k.kn == some (.e (.add (.x 4) (.k (0 - 32))))) = true := s
  have e := (Bool.or_eq_true_iff.mp e).resolve_left (by decide)
  simp only [Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨e5, e6⟩, e7⟩, e8⟩, e9⟩ := e
  refine ⟨?_, Sat.lk H e5, Sat.lk H e6, Sat.lk H e7, Sat.lk H e8, fun hr => ?_⟩
  · rw [Sat.lk H s]; show C.R0 4 + (0 - 32) = _; rw [UInt64.zero_sub, UInt64.sub_eq_add_neg]
  · have r : C.r0 = false := beq_eq_false_iff_ne.mpr hr
    rw [← wF C r]
    exact Sat.lk H ((Bool.or_eq_true_iff.mp e9).resolve_left (by rw [r]; decide))

/-- The kernel is asked for one of two things. -/
theorem asked (hk : k ∈ parkL C.r0) (hs : k.atSys C.E = true) (H : Sat C.E C.v C.P k m) (h0 : m.reg 0 = 202) : k.tag = 2 ∧ (C.Wake m.kcall ∨ C.Wait m.kcall m.mem) := by
  have e := en hk
  simp only [parkEn, Bool.and_eq_true] at e
  obtain ⟨⟨-, e⟩, -⟩ := e
  have e := (Bool.or_eq_true_iff.mp e).resolve_left (by rw [show k.atSys (parkE C.r0) = true from hs]; decide)
  obtain ⟨t, e⟩ := Bool.and_eq_true_iff.mp e
  refine ⟨beq_iff_eq.mp t, (Bool.or_eq_true_iff.mp e).imp (fun e => ?_) fun e => ?_⟩
  · simp only [parkWake, Bool.and_eq_true] at e
    exact ⟨h0, (Sat.rgE H e.1.1 (by decide)).trans (wE C (i := 14) (by decide)).symm, Sat.rgE H e.1.2 (by decide), Sat.rgE H e.2 (by decide)⟩
  · simp only [parkWait, Bool.and_eq_true] at e
    obtain ⟨⟨⟨⟨⟨e7, e6⟩, e2⟩, e10⟩, k0⟩, k1⟩ := e
    refine ⟨h0, Sat.rgE H e7 (by decide), Sat.rgE H e6 (by decide), ?_, (Sat.rgE H e10 (by decide)).trans (wE C (i := 0) (by decide)).symm, Sat.lk H k0, Sat.lk H k1⟩
    have := H.reg 2 (by decide); rw [beq_iff_eq.mp e2] at this; exact this

/-- The return. -/
theorem ret (hk : k ∈ parkL C.r0) (hs : k.atRet C.E = true) (H : Sat C.E C.v C.P k m) : k.tag = 6 ∧ C.Out (retd m) := by
  have e := en hk
  simp only [parkEn, Bool.and_eq_true] at e
  obtain ⟨-, e⟩ := e
  have e := (Bool.or_eq_true_iff.mp e).resolve_left (by rw [show k.atRet (parkE C.r0) = true from hs]; decide)
  simp only [Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨⟨⟨t, e4⟩, e10⟩, e2⟩, e6⟩, e7⟩, ek⟩ := e
  have r4 : m.reg 4 = C.R0 4 := Sat.rgE H e4 (by decide)
  have u : ∀ i, i ≠ 4 → (retd m).reg i = m.reg i := fun i hi => ite_eq_right hi
  refine ⟨beq_iff_eq.mp t, ?_, ?_, fun i hi => ?_, (u _ (by decide)).trans (Sat.rgW H e10 (by decide)), (u _ (by decide)).trans (Sat.rgW H e2 (by decide)), (u _ (by decide)).trans (Sat.rgW H e6 (by decide)), (u _ (by decide)).trans (Sat.rgW H e7 (by decide)), H.sg⟩
  · show (read64 m.mem (m.reg 4)).toNat = _; rw [r4, wE C (by decide)]; rfl
  · show m.reg 4 + 8 = _; rw [r4]
  · have q : ∀ i ∈ [3, 5, 9, 12, 13, 14, 15], i < 16 ∧ i ≠ 4 := by decide
    rw [u i (q i hi).2, Sat.rgE H (List.all_eq_true.mp ek i hi) (q i hi).1]
    show (if i < 16 then _ else _) = _; exact ite_eq_left (q i hi).1

/-- The table's steps are the model's. -/
theorem mv_ok {f : UInt64} (b : Bool) {t u : Nat} {ev : List Ev} (h : parkMv t u ev = true) (hf : ∀ z, .rd 13 z ∈ ev → (f == 0) = z) : (pl b u = pl b t) ∨ Mv b f (pl b t) (pl b u) := by
  have h := (Bool.and_eq_true_iff.mp h).2
  split at h
  · exact .inr .pub
  · exact .inr .park
  · exact .inr .run
  · exact .inr .again
  · exact .inr (.free (beq_iff_eq.mp (hf true (by rw [beq_iff_eq.mp h]; exact List.mem_cons_self))))
  · exact .inr (.out (beq_iff_eq.mp (hf true (by rw [beq_iff_eq.mp h]; exact List.mem_cons_self))))
  · exact .inr (.back (beq_eq_false_iff_ne.mp (hf false (by rw [beq_iff_eq.mp h]; exact List.mem_cons_self))))
  · rw [beq_iff_eq.mp h]; exact .inl rfl

/-- **Whatever the thread does next**, in any state of the kernel's: nothing that the model sees, or a step of the model, or it returns.  (`hκ`: the kernel writes nothing for these calls.) -/
theorem did (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) (h : C.At b p m) (o : StepK κ C.code C.base m l m' l') : C.Did b p m l m' l' := by
  obtain ⟨k, hk, rfl, H⟩ := h
  rcases chk_ok ok.env hκ C.chk hk nofun H o with ⟨r, rfl, rfl⟩ | ⟨k', hk', ev, mv, d, g⟩
  · obtain ⟨t, q⟩ := ret hk r H
    exact ⟨fun _ _ => rfl, .inl rfl, .inr (.inr ⟨by rw [t]; rfl, q⟩)⟩
  · refine ⟨fun y hy => d.kept y fun i hi => hy i ?_, ?_, ?_⟩
    · have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp mv).1 _ hi
      rw [← may_pl]; exact List.contains_iff_mem.mp this
    · rcases g with ⟨g, -⟩ | ⟨g, -, hs⟩
      · exact .inl g
      · have h0 : m.reg 0 = 202 := by
          have q := ((chk_nd C.chk hk).2.2 nofun)
          unfold Nd.atSys at hs; unfold Nd.step at q
          split at hs
          · rename_i hT; rw [hT] at q; dsimp only [Nd.ins] at q
            split at q
            · rename_i ft; have := H.reg 0 (by decide); rw [beq_iff_eq.mp ft] at this; exact this
            · exact absurd rfl q
          · cases hs
        obtain ⟨t, q⟩ := asked hk hs H h0
        exact .inr ⟨by rw [t]; rfl, g, q⟩
    · rcases mv_ok b mv (fun _ h => d.so _ h) with e | e
      · exact .inl ⟨k', hk', e, d.sat⟩
      · refine .inr (.inl ⟨_, e, ⟨k', hk', rfl, d.sat⟩, fun q => pub hk ?_ H⟩)
        generalize k.tag = t at q
        match t, q with
        | 1, _ => rfl
        | 0, q | 2, q | 3, q | 4, q | 5, q | _ + 6, q => cases q

/-! ## And the model -/

/-- Thread `i` of the model is at `p`, and the flag is set there if it is here. -/
def Lk (C : Pk) (i : Nat) (p : Stw.Pc) (s : Stw.S) (m : X) : Prop := (s.th i).pc = p ∧ (s.flag = none ↔ read64 m.mem (C.w 13) = 0)

theorem nx {n i : Nat} {s : Stw.S} {p' : Stw.Pc} {f : UInt64} (hi : i < n) (e : (s.th i).pc = p) (v : Mv b f p p') (hf : s.flag = none ↔ f = 0) : ∃ s', Stw.next Stw.now n s i .go = some s' ∧ (s'.th i).pc = p' ∧ s'.flag = s.flag := by
  have hn : ¬ n ≤ i := by omega
  cases v with
  | free h | out h => have h := hf.mpr h; simp [Stw.next, e, hn, Stw.S.put, Stw.upd, h]
  | back h => have h : s.flag ≠ none := fun q => h (hf.mp q); simp [Stw.next, e, hn, Stw.S.put, Stw.upd, h]
  | _ => simp [Stw.next, e, hn, Stw.S.put, Stw.upd, Stw.now]
theorem nx_out {n i : Nat} {s : Stw.S} (hi : i < n) (e : (s.th i).pc = .pOut b) : ∃ s', Stw.next Stw.now n s i .go = some s' ∧ (s'.th i).pc = (if b then .cas else .rCnt false) ∧ s'.flag = s.flag := by
  have hn : ¬ n ≤ i := by omega
  cases b <;> simp [Stw.next, e, hn, Stw.S.put, Stw.upd]

/-- `park` does not write the flag. -/
theorem flag_kept (ok : C.Ok) (h : C.Kept (may p) m.mem m'.mem) : read64 m'.mem (C.w 13) = read64 m.mem (C.w 13) := by
  have l : 13 < C.n := by show 13 < (parkW C.r0).length; cases C.r0 <;> decide
  refine read64_agree fun j hj => h _ fun i hi hb => ?_
  have q : ∀ i ∈ may p, i ≠ 13 := by cases p <;> simp [may]
  have b1 := Bw.of (ok.ln 13 l) hj
  by_cases li : i < C.n
  · have a := ok.ap i li 13 l (q i hi)
    unfold Ap at a; unfold Bw at hb b1; omega
  · -- there is no word 18 when the region is region 0
    have e0 : C.w i = 0 := by show ((parkW C.r0).getD i (.k 0)).w C.v = 0; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt li)]; rfl
    rw [e0] at hb
    have e1 : C.w 13 = 0x10000FC8 := wE C (by decide)
    rw [e1] at b1 hb
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have h1 : (0x10000FC8 : UInt64).toNat = 0x10000FC8 := rfl
    unfold Bw at hb b1; omega

/-- **The code's step is the model's**: `next now … .go`, which is there to be taken; or the model stays as it is.  When `park` returns, the model goes on to where its caller does. -/
theorem next_ok (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) {n i : Nat} {s : Stw.S} (hi : i < n) (h : C.At b p m) (k : C.Lk i p s m) (o : StepK κ C.code C.base m l m' l') :
    (C.At b p m' ∧ C.Lk i p s m') ∨ ∃ s', Stw.next Stw.now n s i .go = some s' ∧
      ((∃ p', Mv b (read64 m.mem (C.w 13)) p p' ∧ C.At b p' m' ∧ C.Lk i p' s' m') ∨ (p = .pOut b ∧ C.Out m' ∧ C.Lk i (if b then .cas else .rCnt false) s' m')) := by
  have d := did ok hκ h o
  have fl := flag_kept ok d.kept
  have k2 : s.flag = none ↔ read64 m'.mem (C.w 13) = 0 := by rw [fl]; exact k.2
  rcases d.to with a | ⟨p', mv, a, -⟩ | ⟨rfl, a⟩
  · exact .inl ⟨a, k.1, k2⟩
  · obtain ⟨s', h1, h2, h3⟩ := nx (n := n) hi k.1 mv k.2
    exact .inr ⟨s', h1, .inl ⟨p', mv, a, h2, by rw [h3]; exact k2⟩⟩
  · obtain ⟨s', h1, h2, h3⟩ := nx_out (n := n) hi k.1
    exact .inr ⟨s', h1, .inr ⟨rfl, a, h2, by rw [h3]; exact k2⟩⟩
end
end Pk
end Mvmproof.Thr
