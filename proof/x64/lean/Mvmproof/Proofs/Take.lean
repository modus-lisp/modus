import Mvmproof.Take
import Mvmproof.Proofs.Stw
import Mvmproof.Proofs.ThrOn

/-!
# Taking the flag, and the handshake's model

`Tk.At p m`: thread and memory are where the model's thread is at `p` (`Stw.lean`): `cas`, one of `park`'s places, or `wait 0`.  `Tk.start`, `Tk.did`, `Tk.At.oth`, `Tk.At.goes`, `Tk.next_ok` as for `park`; `Tk.At.done`: how things are when the flag has been taken.
-/
namespace Mvmproof.Thr
open Mvmproof

set_option maxRecDepth 100000 in
theorem take_chk : takeChk = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem take_nr : (takeL.all fun k => !k.atRet takeE) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tags : (takeL.all fun k => decide (k.tag ≤ 8)) = true := by decide +kernel

/-- A collector that wants region 0's flag: where the code is, the segment bases and the vector registers; the thread table's page, the CPU's number (twice it), the word that says whether there are regions; the registers. -/
structure Tk where
  code : List UInt8
  base : Nat
  A : Nat
  fs : UInt64
  gs : UInt64
  xm : Nat → XV
  da : UInt64
  cpu : UInt64
  gate : UInt64
  R0 : Nat → UInt64

namespace Tk
def v (C : Tk) : Vl := ⟨fun i => if i < 16 then C.R0 i else if i = 20 then C.da else if i = 21 then C.cpu else if i = 23 then C.gate else if i = 40 then UInt64.ofNat C.A else if i = 41 then C.fs else 0, fun _ _ => 0, (C.gs, C.xm, fun p => C.R0 (p + 15))⟩
/-- The words' addresses (`takeW`). -/
def w (C : Tk) (i : Nat) : UInt64 := takeE.w C.v i
/-- What it puts into the flag. -/
def tok (C : Tk) : UInt64 := C.cpu + 2

/-- Which place of the model it is. -/
def pl : Nat → Stw.Pc | 0 => .cas | 1 => .pPub true | 2 => .p1 true | 3 => .pWait true | 4 => .p3 true | 5 => .pChk true | 6 => .pBack true | 7 => .pOut true | _ => .wait 0

variable [Gca]
structure Ok (C : Tk) : Prop where
  at_ : RtAt C.code C.base C.A enT
  park : RtAt C.code C.base (C.A + 9855) parkT
  ln : ∀ i, i < takeW.length → (C.w i).toNat + 8 ≤ 2 ^ 64
  ap : ∀ i, i < takeW.length → ∀ j, j < takeW.length → i ≠ j → Ap (C.w i) (C.w j)
  gate : C.gate &&& 0xFFFFFFFF ≠ 0
  tok : C.tok ≠ 0

/-- At 0x4b6.  The thread says RUNNING, its region is region 0, and there are other threads (RAX is the thread table). -/
structure Start (C : Tk) (m : X) : Prop where
  rip : m.rip = C.A + 0x4b6
  sg : (m.fs, m.gs, m.xmm) = (C.fs, C.gs, C.xm)
  rax : C.R0 0 = C.da + 0x13000
  rsp : C.R0 4 = C.R0 5 - 0x40
  reg : ∀ i, i < 16 → m.reg i = C.R0 i
  took : read64 m.mem (C.w 2) = 0
  st : read64 m.mem (C.w 4) = 3
  tab : read64 m.mem (C.w 6) = C.da
  gate : read64 m.mem (C.w 14) = C.gate
  num : read64 m.mem (C.w 15) = C.cpu
  blk : Rg 0x10000040 (read64 m.mem (C.w 16))

/-- **The thread is at the model's place `p`.** -/
def At (C : Tk) (p : Stw.Pc) (m : X) : Prop := ∃ t, pl t = p ∧ On takeE C.v C.A takeL t m

/-- `FUTEX_WAKE` of one, on the word on which the collector sleeps. -/
def Wake (C : Tk) (c : KCall) : Prop := c.nr = 202 ∧ c.a1 = C.da + 0x130C0 ∧ c.a2 = 129 ∧ c.a3 = 1
/-- `FUTEX_WAIT` on the flag, which was not 0, for 20 ms. -/
def Wait (C : Tk) (c : KCall) (M : Nat → UInt8) : Prop := c.nr = 202 ∧ c.a1 = 0x10000FC8 ∧ c.a2 = 128 ∧ c.a3 ≠ 0 ∧ c.a4 = C.w 13 ∧ read64 M (C.w 13) = 0 ∧ read64 M (C.w 12) = 20000000

/-- The flag is taken: it has the token.  The frame has where the table, the token and the record are. -/
structure Taken (C : Tk) (m : X) : Prop where
  flag : read64 m.mem 0x10000FC8 = C.tok
  tab : read64 m.mem (C.R0 5 - 8) = C.da + 0x13000
  tk : read64 m.mem (C.R0 5 - 16) = C.tok
  recd : read64 m.mem (C.R0 5 - 48) = (C.cpu <<< 6) + C.da + 0x13100
  rsp : m.reg 4 = C.R0 5 - 0x40
  sg : (m.fs, m.gs, m.xmm) = (C.fs, C.gs, C.xm)
  kept : ∀ i ∈ [3, 5, 12, 13, 14, 15], m.reg i = C.R0 i

/-- The model's steps, and what the flag was: it was free or not; those of `park`; back from there. -/
inductive Mv (f : UInt64) : Stw.Pc → Stw.Pc → Prop
  | got : f = 0 → Mv f .cas (.wait 0)
  | busy : f ≠ 0 → Mv f .cas (.pPub true)
  | park {p p' : Stw.Pc} : Pk.Mv true f p p' → Mv f p p'
  | back : Mv f (.pOut true) .cas

section
variable {C : Tk} {p : Stw.Pc} {m m' : X} {M' : Nat → UInt8} {l l' : List KEv} {κ : Nat → Ans} {k : Nd} {t : Nat}

theorem Ok.env (ok : C.Ok) : takeE.Ok C.v C.code C.base C.A where
  at_ s hs := by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ok.at_
    · cases List.mem_singleton.mp hs; exact ok.park
  a40 _ := rfl
  fa q hq := by cases List.mem_singleton.mp hq; exact beq_eq_false_iff_ne.mpr ok.gate
  ln := ok.ln
  ap := ok.ap
theorem chk : takeE.chk takeOwn takeMv takeEn takeL = true := (Bool.and_eq_true_iff.mp take_chk).1

/-- **At 0x4b6** the thread is where the model's is when it is to take the flag. -/
theorem start (h : C.Start m) : C.At .cas m := by
  obtain ⟨z, hz⟩ := Rg.x h.blk { C.v with x := fun _ => 0x10000040 } rfl
  obtain ⟨k, hk, q⟩ := List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp take_chk).2 z (by cases z <;> decide))
  obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.mp q
  refine ⟨0, rfl, k, hk, beq_iff_eq.mp q2, Nd.le_ok q1 (fun i hi => ((chk_nd chk hk).1 i hi).1) ⟨h.rip, h.sg, rfl, fun i hi => ?_, nofun, nofun, fun p hp => ?_⟩⟩
  · have e : ∀ i, i < 16 → (takeS z).g i = if i = 0 then .e (.add (.x 20) (.k 0x13000)) else if i = 4 then .e (.add (.x 5) (.k (0 - 0x40))) else .e (.x i) := by cases z <;> decide
    rw [e i hi, h.reg i hi]
    by_cases h0 : i = 0
    · subst h0; exact h.rax
    by_cases h4 : i = 4
    · subst h4; rw [h.rsp]; show _ = C.R0 5 + (0 - 0x40); rw [UInt64.zero_sub, UInt64.sub_eq_add_neg]
    · rw [ite_eq_right h0, ite_eq_right h4]; show _ = if i < 16 then C.R0 i else _; rw [ite_eq_left hi]
  · simp only [takeS, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, h.took⟩
    · exact ⟨by decide, h.st⟩
    · exact ⟨by decide, h.tab⟩
    · exact ⟨by decide, h.gate⟩
    · exact ⟨by decide, h.num⟩
    · exact ⟨(by decide : 16 < takeE.W.length), hz⟩

/-- `takeEn`'s parts. -/
theorem enParts {a b c d e f g h i j k l o p q r : Bool} (H : (a && (b || c || d) && (!e || (f && (g || h))) && !i && (!c || (j && k && l && o && p && q)) && (!r || c)) = true) :
    a = true ∧ (b = false → c = false → d = true) ∧ (e = true → f = true ∧ (g = true ∨ h = true)) ∧ (c = true → j = true ∧ k = true ∧ l = true ∧ o = true ∧ p = true ∧ q = true) ∧ (r = true → c = true) := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at H
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h4⟩, h5⟩ := H
  refine ⟨h1, fun x y => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · subst x y; simpa using h2
  · subst x; simpa using h3
  · subst x; simpa [and_assoc] using h4
  · subst x; simpa using h5
def en (hk : k ∈ takeL) := enParts (chk_nd chk hk).2.1

theorem st_pl : ∀ t, takeSt t = UInt64.ofNat (pl t).st | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl
/-- **Its record says so.** -/
theorem At.st (h : C.At p m) : read64 m.mem (C.w 4) = UInt64.ofNat p.st := by
  obtain ⟨_, rfl, k, hk, rfl, H⟩ := h
  refine (Sat.lk H (en hk).1).trans ?_
  rw [← st_pl]; rfl
theorem pl3 : ∀ t, pl t = .pWait true → t = 3
  | 3, _ => rfl
  | 0, h | 1, h | 2, h | 4, h | 5, h | 6, h | 7, h | _ + 8, h => by cases h
/-- **And has its SP** while it is parked: the word below the last that `park` pushed. -/
theorem At.sp (h : C.At p m) (hp : p = .pWait true) : read64 m.mem (C.w 5) = C.R0 5 - 0x68 := by
  obtain ⟨t, e, k, hk, rfl, H⟩ := h
  have t3 : k.tag = 3 := pl3 _ (e.trans hp)
  refine (Sat.lk H ((en hk).2.1 (by rw [t3]; rfl) (by rw [t3]; rfl))).trans ?_
  show C.R0 5 + (0 - 0x68) = _; rw [UInt64.zero_sub, UInt64.sub_eq_add_neg]

/-- **Others write**, but not to the words that are the thread's own there. -/
theorem At.oth (ok : C.Ok) (h : C.At p m) (a : ∀ t, pl t = p → ∀ i ∈ takeOwn t, i < takeW.length → ∀ y, Bw (C.w i) y → M' y = m.mem y) : C.At p { m with mem := M' } := by
  obtain ⟨t, e, h⟩ := h
  exact ⟨t, e, h.oth ok.env (fun k hk => (chk_nd chk hk).1) (a t e)⟩

/-- **It is never stuck** until the flag is taken. -/
theorem At.goes (ok : C.Ok) (h : C.At p m) (ne : m.rip ≠ C.A + 0x50c) : ∃ m' l', StepK κ C.code C.base m l m' l' := by
  obtain ⟨_, -, h⟩ := h
  exact h.goes ok.env chk fun s hs => by cases List.mem_singleton.mp hs; exact ne

/-- **When it has taken the flag.** -/
theorem taken (hk : k ∈ takeL) (e : k.tag = 8) (H : Sat takeE C.v C.A k m) : C.Taken m := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := (en hk).2.2.2.1 (by rw [e]; rfl)
  have neg : ∀ x : UInt64, C.R0 5 + (0 - x) = C.R0 5 - x := fun x => by rw [UInt64.zero_sub, UInt64.sub_eq_add_neg]
  have a0 := Sat.lk H e2
  have a1 := Sat.lk H e3
  have a3 := Sat.lk H e4
  have a4 := (Sat.rgE H e5 (by decide)).trans (neg 0x40)
  have w0 : takeE.w C.v 0 = C.R0 5 - 8 := neg 8
  have w1 : takeE.w C.v 1 = C.R0 5 - 16 := neg 16
  have w3 : takeE.w C.v 3 = C.R0 5 - 48 := neg 48
  rw [w0] at a0; rw [w1] at a1; rw [w3] at a3
  have a17 := Sat.lk H e1
  refine { flag := a17, tab := a0, tk := a1, recd := a3, rsp := a4, sg := H.sg, kept := fun i hi => ?_ }
  have q : ∀ i ∈ [3, 5, 12, 13, 14, 15], i < 16 := by decide
  exact (Sat.rgE H (List.all_eq_true.mp e6 i hi) (q i hi)).trans (ite_eq_left (q i hi))

/-- **At 0x50c** the flag is taken; there is no other way to get there. -/
theorem At.done (h : C.At p m) (r : m.rip = C.A + 0x50c) : p = .wait 0 ∧ C.Taken m := by
  obtain ⟨_, e, k, hk, rfl, H⟩ := h
  have pc : k.pc = 0x50c := by have := H.rip; omega
  have t8 := beq_iff_eq.mp ((en hk).2.2.2.2 (by rw [pc]; rfl))
  exact ⟨by rw [← e, t8]; rfl, taken hk t8 H⟩

/-- The table's steps are the model's. -/
theorem mv_ok {M : Nat → UInt8} {t u : Nat} {ev : List Ev} (h : takeMv t u ev = true) (hf : ∀ e ∈ ev, e.So takeE C.v M) : u = t ∨ Mv (read64 M (C.w 17)) (pl t) (pl u) := by
  have h := (Bool.and_eq_true_iff.mp h).2
  have so : ∀ {e l}, (ev == e :: l) = true → e.So takeE C.v M := fun q => hf _ (by rw [beq_iff_eq.mp q]; exact List.mem_cons_self)
  split at h
  · exact .inr (.got (beq_iff_eq.mp (so h)))
  · exact .inr (.busy (beq_eq_false_iff_ne.mp (so h)))
  · exact .inr (.park .pub)
  · exact .inr (.park .park)
  · exact .inr (.park .run)
  · exact .inr (.park .again)
  · exact .inr (.park (.free (beq_iff_eq.mp (so h))))
  · exact .inr (.park (.out (beq_iff_eq.mp (so h))))
  · exact .inr (.park (.back (beq_eq_false_iff_ne.mp (so h))))
  · exact .inr .back
  · exact .inl (beq_iff_eq.mp h).symm

/-- The kernel is asked for one of two things, and only in `park`'s wait. -/
theorem asked (hk : k ∈ takeL) (hs : k.atSys takeE = true) (H : Sat takeE C.v C.A k m) (h0 : m.reg 0 = 202) : pl k.tag = .pWait true ∧ (C.Wake m.kcall ∨ C.Wait m.kcall m.mem) := by
  obtain ⟨t, e⟩ := (en hk).2.2.1 hs
  have t := beq_iff_eq.mp t
  refine ⟨by rw [t]; rfl, e.imp (fun e => ?_) fun e => ?_⟩
  · simp only [takeWake, Bool.and_eq_true] at e
    have a1 := Sat.rgE H e.1.1 (by decide)
    have a2 := Sat.rgE H e.1.2 (by decide)
    have a3 := Sat.rgE H e.2 (by decide)
    exact ⟨h0, a1, a2, a3⟩
  · simp only [takeWait, Bool.and_eq_true] at e
    obtain ⟨⟨⟨⟨⟨e7, e6⟩, e2⟩, e10⟩, k0⟩, k1⟩ := e
    have a1 := Sat.rgE H e7 (by decide)
    have a2 := Sat.rgE H e6 (by decide)
    have a4 := Sat.rgE H e10 (by decide)
    have w0 := Sat.lk H k0
    have w1 := Sat.lk H k1
    exact ⟨h0, a1, a2, Sat.rgZ H e2 (by decide), a4, w0, w1⟩

/-- What one step does. -/
structure Did (C : Tk) (p : Stw.Pc) (m : X) (l : List KEv) (m' : X) (l' : List KEv) : Prop where
  kept : ∃ t, pl t = p ∧ Keeps takeE C.v (17 :: takeMay t) m.mem m'.mem
  log : l' = l ∨ (l' = .sys m.kcall m.mem :: l ∧ p = .pWait true ∧ (C.Wake m.kcall ∨ C.Wait m.kcall m.mem))
  to : (C.At p m' ∧ read64 m'.mem (C.w 17) = read64 m.mem (C.w 17)) ∨
    ∃ p', Mv (read64 m.mem (C.w 17)) p p' ∧ C.At p' m' ∧ ((p' = .wait 0 ∧ C.Taken m') ∨ (p' ≠ .wait 0 ∧ read64 m'.mem (C.w 17) = read64 m.mem (C.w 17)))

theorem may17 : ∀ t, ((takeMay t).all fun i => decide (i < takeE.W.length) && i != 17) = true
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => by decide
  | _ + 7 => rfl
theorem pl8 : ∀ t, pl t = .wait 0 → 8 ≤ t
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h => by cases h
  | t + 8, _ => by omega

/-- **Whatever the thread does next**, in any state of the kernel's: nothing that the model sees, or a step of the model.  (`hκ`: the kernel writes nothing for these calls.) -/
theorem did (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) (h : C.At p m) (ne : m.rip ≠ C.A + 0x50c) (o : StepK κ C.code C.base m l m' l') : C.Did p m l m' l' := by
  obtain ⟨t, rfl, h⟩ := h
  obtain ⟨u, ev, mv, a, so, kp, as⟩ := h.did ok.env hκ chk take_nr (fun s hs => by cases List.mem_singleton.mp hs; exact ne) o
  have may : ∀ i, .wr i ∈ ev → i ∈ takeMay t ∨ (i = 17 ∧ t = 0 ∧ u = 8) := fun i hi => by
    have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp mv).1 _ hi
    simpa [Bool.or_eq_true, Bool.and_eq_true, and_assoc] using this
  -- the flag changes only when it is taken
  have fl : ¬ (t = 0 ∧ u = 8) → read64 m'.mem (C.w 17) = read64 m.mem (C.w 17) := fun q =>
    Keeps.rd ok.env (l := takeMay t) (fun y hy => kp y fun i hi => hy i ((may i hi).resolve_right fun c => q c.2)) (by decide) (may17 t)
  refine ⟨⟨t, rfl, fun y hy => kp y fun i hi => hy i ((may i hi).elim (List.mem_cons_of_mem _) fun c => c.1 ▸ List.mem_cons_self)⟩, ?_, ?_⟩
  · rcases as with as | ⟨g, h0, k, hk, e, hs, H⟩
    · exact .inl as
    refine .inr ?_
    have := asked hk hs H h0; rw [e] at this; exact ⟨g, this⟩
  · rcases mv_ok mv so with e | e
    · subst e; exact .inl ⟨⟨u, rfl, a⟩, fl fun c => by omega⟩
    · refine .inr ⟨_, e, ⟨u, rfl, a⟩, ?_⟩
      by_cases c : pl u = .wait 0
      · have u8 : u = 8 := by
          have := pl8 u c
          by_cases h : u = 8
          · exact h
          · obtain ⟨k, hk, e, -⟩ := a
            have := List.all_eq_true.mp tags k hk
            have := of_decide_eq_true this; omega
        obtain ⟨k, hk, e, H⟩ := a
        exact .inl ⟨c, taken hk (e.trans u8) H⟩
      · exact .inr ⟨c, fl fun q => c (by rw [q.2]; rfl)⟩

/-! ## And the model -/

/-- Thread `i` of the model is at `p`, and the flag is set there if it is here. -/
def Lk (C : Tk) (i : Nat) (p : Stw.Pc) (s : Stw.S) (m : X) : Prop := (s.th i).pc = p ∧ (s.flag = none ↔ read64 m.mem (C.w 17) = 0)

/-- **The code's step is the model's**: `next now … .go`, which is there to be taken; or the model stays as it is. -/
theorem next_ok (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) {n i : Nat} {s : Stw.S} (hi : i < n) (h : C.At p m) (k : C.Lk i p s m) (ne : m.rip ≠ C.A + 0x50c) (o : StepK κ C.code C.base m l m' l') :
    (C.At p m' ∧ C.Lk i p s m') ∨ ∃ p' s', Mv (read64 m.mem (C.w 17)) p p' ∧ Stw.next Stw.now n s i .go = some s' ∧ C.At p' m' ∧ C.Lk i p' s' m' ∧ (p' = .wait 0 → C.Taken m') := by
  have hn : ¬ n ≤ i := by omega
  rcases (did ok hκ h ne o).to with ⟨a, f⟩ | ⟨p', mv, a, q⟩
  · exact .inl ⟨a, k.1, by rw [f]; exact k.2⟩
  · have T : p' = .wait 0 → C.Taken m' := fun e => (q.resolve_right fun c => c.1 e).2
    have keep : p' ≠ .wait 0 → read64 m'.mem (C.w 17) = read64 m.mem (C.w 17) := fun e => (q.resolve_left fun c => e c.1).2
    refine .inr ⟨p', ?_⟩
    have e := k.1
    cases mv with
    | got z =>
      have z := k.2.mpr z
      have nz : ¬ read64 m'.mem (C.w 17) = 0 := fun q => ok.tok ((T rfl).flag.symm.trans q)
      refine ⟨_, .got ‹_›, by simp only [Stw.next, e, hn, z, ↓reduceIte]; rfl, a, ⟨by simp [Stw.S.put, Stw.upd], ?_⟩, T⟩
      simp [Stw.S.put, nz]
    | busy z =>
      have z' : s.flag ≠ none := fun q => z (k.2.mp q)
      exact ⟨_, .busy z, by simp only [Stw.next, e, hn, z', ↓reduceIte]; rfl, a, ⟨by simp [Stw.S.put, Stw.upd], by rw [keep nofun]; exact k.2⟩, T⟩
    | back => exact ⟨_, .back, by simp only [Stw.next, e, hn, ↓reduceIte]; rfl, a, ⟨by simp [Stw.S.put, Stw.upd], by rw [keep nofun]; exact k.2⟩, T⟩
    | park v =>
      have w0 : p' ≠ .wait 0 := by cases v <;> nofun
      obtain ⟨s', h1, h2, h3⟩ := Pk.nx (n := n) hi e v k.2
      exact ⟨s', .park v, h1, a, ⟨h2, by rw [h3, keep w0]; exact k.2⟩, T⟩
end
end Tk
end Mvmproof.Thr
