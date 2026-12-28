import Mvmproof.Ask
import Mvmproof.Proofs.BlkRep
import Mvmproof.Proofs.Traps

/-!
# Tools for code that asks

`HK`: a triple over a piece of code at a place, the log of the calls in it.  `KSt`: the machine in
the middle of a line, as `SAt` has it, with what the program's state is by then: memory after the
answers so far, and what was asked.
-/
namespace Mvmproof
variable [Gca]

variable {κ : Nat → Ans}

def HK (κ : Nat → Ans) (a : Nat) (l : List UInt8) (P Q : X → List KEv → Prop) : Prop :=
  ∀ (code rest : List UInt8) (base : Nat), base ≤ a → code.drop (a - base) = l ++ rest →
    ∀ (m : X) (L : List KEv), m.rip = a → P m L → ReachesK κ code base (fun m' L' => m'.rip = a + l.length ∧ Q m' L') m L

theorem HK.seq {a : Nat} {l1 l2 : List UInt8} {P Q R : X → List KEv → Prop} (h1 : HK κ a l1 P Q) (h2 : HK κ (a + l1.length) l2 Q R) :
    HK κ a (l1 ++ l2) P R := by
  intro code rest base hb hd m L hm hp
  rw [List.append_assoc] at hd
  refine (h1 code _ base hb hd m L hm hp).trans fun m1 L1 ⟨r1, q1⟩ => ?_
  refine (h2 code rest base (by omega) (drop_at hb hd) m1 L1 r1 q1).mono fun m2 L2 ⟨r2, q2⟩ => ⟨?_, q2⟩
  rw [r2, List.length_append]; omega

theorem HK.conseq {a : Nat} {l : List UInt8} {P P' Q Q' : X → List KEv → Prop} (h : HK κ a l P Q) (hp : ∀ m L, P' m L → P m L)
    (hq : ∀ m L, Q m L → Q' m L) : HK κ a l P' Q' :=
  fun code rest base hb hd m L hm p => (h code rest base hb hd m L hm (hp m L p)).mono fun _ _ ⟨r, q⟩ => ⟨r, hq _ _ q⟩

theorem HK.ex {α : Type} {a : Nat} {l : List UInt8} {P : α → X → List KEv → Prop} {Q : X → List KEv → Prop} (h : ∀ x, HK κ a l (P x) Q) :
    HK κ a l (fun m L => ∃ x, P x m L) Q := fun code rest base hb hd m L hm ⟨x, p⟩ => h x code rest base hb hd m L hm p

/-- What holds of the machine, the bases and the log as they were. -/
def Kp (b : Bases) (L0 : List KEv) (P : X → Prop) : X → List KEv → Prop := fun m L => P m ∧ m.sb = b ∧ L = L0

theorem Hoare.hk {l : List UInt8} {P Q : X → Prop} (h : Hoare l P Q) {a : Nat} {b : Bases} {L0 : List KEv} : HK κ a l (Kp b L0 P) (Kp b L0 Q) :=
  fun code rest base hb hd m _ hm ⟨p, hs, hL⟩ => (h code rest base a hb hd m hm p).keepX.monoK fun _ ⟨⟨r, q⟩, s⟩ => ⟨r, q, s.sb.trans hs, hL⟩

/-! ## More of single steps -/

section
variable {sp : UInt64} {M : Nat → UInt8} {cap : Nat} {st : List UInt64} {R : Nat → UInt64}

theorem Hoare.one {c : List UInt8} {i : Instr} {P Q : X → Prop} (hf : ∀ h r, fetch h (c ++ r) = some (i, c.length))
    (h : ∀ m next, P m → (∃ m', Exec next i m m') ∧ ∀ m', Exec next i m m' → m'.rip = next ∧ Q m') : Hoare c P Q :=
  fun _ _ _ _ hb hd m hm hp => step1 hm hb hd hf (h m _ hp).1 fun m' h' => .done ((h m _ hp).2 m' h')

/-- Bytes jumped over. -/
theorem Hoare.skip {P : X → Prop} (hP : ∀ (m : X) (n : Nat), P m → P { m with rip := n }) {T : List UInt8} {n : Nat} (hn : T.length = n) (h31 : n < 2 ^ 31) :
    Hoare (eJmpTo n ++ T) P P := by
  intro code rest base a hb hd m hm hp
  rw [List.append_assoc] at hd
  refine (reach_jmp (by omega) (by omega) hb hd hm).mono fun m' h => ?_
  subst h
  refine ⟨?_, hP _ _ hp⟩
  show (((a + 5 : Nat) : Int) + n).toNat = _
  rw [List.length_append, show (eJmpTo n).length = 5 from rfl]; omega

/-- `test r, r ; je`, not taken. -/
theorem Hoare.tst_ne {c : List UInt8} {r : Nat} {off : Int} (hf : ∀ h rest, fetch h (c ++ rest) = some (.test r r, c.length)) (h1 : -2^31 ≤ off) (h2 : off < 2^31)
    (h4 : r ≠ 4) (hr : R r ≠ 0) : Hoare (c ++ eJccTo 4 off) (SAt sp M cap (R, st)) (SAt sp M cap (R, st)) := by
  intro code rest base a hb hd m hm hp
  rw [List.append_assoc] at hd
  refine step1 hm hb hd hf ⟨_, .test⟩ fun m1 h => ?_
  have hz : m1.zf = false := by
    cases h
    show (Alu.flags .and (m.reg r) (m.reg r)).1 = false
    simp only [Alu.flags, Alu.val, UInt64.and_self]
    rw [hp.regs r h4]; exact beq_eq_false_iff_ne.mpr hr
  have hs := hp.same (m' := m1) (by cases h; rfl) (by cases h; rfl)
  have r1 : m1.rip = a + c.length := by cases h; rfl
  clear h
  refine (reach_jcc .e h1 h2 (by omega) (drop_at hb hd) r1).mono fun m2 h => ?_
  subst h
  refine ⟨?_, hs.same rfl rfl⟩
  show jccTo _ _ _ _ = _
  unfold jccTo
  rw [if_neg (by show ¬ m1.zf = true; rw [hz]; decide), List.length_append]; rfl

theorem sub_beq (a b : UInt64) : (a - b == 0) = decide (a = b) := by
  by_cases h : a = b
  · subst h; rw [UInt64.sub_self]; simp
  · rw [decide_eq_false h]
    refine beq_eq_false_iff_ne.mpr fun e => h ?_
    rw [← UInt64.sub_add_cancel a b, e, UInt64.zero_add]

/-- `cmp r8, k ; cmove r9d, s`. -/
theorem Hoare.sel {c1 c2 : List UInt8} {k : UInt64} {s : Nat} (h1 : ∀ h r, fetch h (c1 ++ r) = some (.aluImm .cmp 8 k, c1.length))
    (h2 : ∀ h r, fetch h (c2 ++ r) = some (.cmove32 9 s, c2.length)) (hs : s ≠ 4) :
    Hoare (c1 ++ c2) (SAt sp M cap (R, st)) (SAt sp M cap (upd R 9 ((if R 8 = k then R s else R 9) &&& 0xFFFFFFFF), st)) := by
  intro code rest base a hb hd m hm hp
  rw [List.append_assoc] at hd
  refine step1 hm hb hd h1 ⟨_, .cmpImm⟩ fun m1 h => ?_
  have e : m1 = { m with rip := a + c1.length }.setFlags (Alu.flags .cmp (m.reg 8) k) := by
    cases h with
    | cmpImm => rfl
    | aluImm h => exact absurd rfl h
  clear h
  have hz : m1.zf = decide (R 8 = k) := by
    rw [e]
    show (Alu.flags .cmp (m.reg 8) k).1 = _
    simp only [Alu.flags]
    rw [hp.regs 8 (by decide)]; exact sub_beq _ _
  have h' := hp.same (m' := m1) (by rw [e]; rfl) (by rw [e]; rfl)
  refine step1 (by rw [e]; rfl) (by omega) (drop_at hb hd) h2 ⟨_, .cmove32⟩ fun m2 h => .done ?_
  cases h
  refine ⟨by show a + c1.length + c2.length = a + (c1 ++ c2).length; rw [List.length_append]; omega, h'.reg (by decide) ?_ rfl⟩
  show upd m1.reg 9 ((if m1.zf then m1.reg s else m1.reg 9) &&& 0xFFFFFFFF) = _
  rw [hz, h'.regs s hs, h'.regs 9 (by decide)]
  by_cases hk : R 8 = k <;> simp [hk]

theorem Hoare.loadA {c : List UInt8} {d : Nat} {w : UInt64} (hf : ∀ h r, fetch h (c ++ r) = some (.loadAbs d w, c.length)) (hd : d ≠ 4) (hw : WOut sp cap w) :
    Hoare c (SAt sp M cap (R, st)) (SAt sp M cap (upd R d (read64 M w), st)) :=
  Hoare.one hf fun m next h => ⟨⟨_, .loadAbs⟩, fun m' h' => by
    cases h'
    exact ⟨rfl, h.reg hd (by rw [← h.rd hw]) rfl⟩⟩

theorem Hoare.or32 {c : List UInt8} {d : Nat} {w : UInt32} (hf : ∀ h r, fetch h (c ++ r) = some (.or32 d w, c.length)) (hd : d ≠ 4) :
    Hoare c (SAt sp M cap (R, st)) (SAt sp M cap (upd R d ((R d).toUInt32 ||| w).toUInt64, st)) :=
  Hoare.one hf fun m next h => ⟨⟨_, .or32⟩, fun m' h' => by
    cases h'
    exact ⟨rfl, h.reg hd (by rw [← show m.reg d = R d from h.regs d hd]; rfl) rfl⟩⟩

theorem Hoare.sub32 {c : List UInt8} (hf : ∀ h r, fetch h (c ++ r) = some (.aluImm .sub 4 32, c.length)) (hc : 8 * cap ≤ sp.toNat) (hl : st.length + 4 ≤ cap) :
    Hoare c (SAt sp M cap (R, st)) (fun m => ∃ w0 w1 w2 w3, SAt sp M cap (R, w0 :: w1 :: w2 :: w3 :: st) m) :=
  Hoare.one hf fun m next h => ⟨⟨_, .aluImm (by decide)⟩, fun m' h' => by
    cases h' with
    | aluImm _ => exact ⟨rfl, SAt.sub32 hc h hl rfl rfl⟩⟩

theorem Words.drop {M : Nat → UInt8} {sp : UInt64} : ∀ {xs ys : List UInt64}, Words M sp (xs ++ ys) → Words M sp ys
  | [], _, h => h
  | _ :: _, _, h => Words.drop h.2

end

/-! ## The program's state in a line -/

/-- What a line that asks starts from: the program's bytes `O`, the machine's memory and the program's, the bases, the stack. -/
structure KEnv where
  O : UInt64 → Prop
  Sk : UInt64 → Prop
  fs : UInt64
  V : (Nat → UInt8) → Prop
  M0 : Nat → UInt8
  Mp : Nat → UInt8
  sb : Bases
  sp : UInt64
  cap : Nat
  hc : 8 * cap ≤ sp.toNat
  off : ∀ a, O a → Off sp cap a.toNat
  ag : ∀ a, O a → M0 a.toNat = Mp a.toNat

/-- The kernel writes the program's bytes only. -/
def Wr (O : UInt64 → Prop) (an : Ans) : Prop := ∀ x, an.wr x ≠ none → ∃ a, O a ∧ a.toNat = x

/-- The line at `x`; the program's memory and its log by then `y`. -/
def KSt (E : KEnv) (x : SL) (y : (Nat → UInt8) × List Ev) (m : X) (L : List KEv) : Prop :=
  ∃ an : Ans, Wr E.O an ∧ y.1 = an.put E.Mp ∧ SAt E.sp (an.put E.M0) E.cap x m ∧ m.sb = E.sb ∧ LogOk E.O E.Sk E.fs E.V y.2 L

theorem Hoare.kst {E : KEnv} {l : List UInt8} {x x' : SL} (h : ∀ M, Hoare l (SAt E.sp M E.cap x) (SAt E.sp M E.cap x')) {a : Nat} {y : (Nat → UInt8) × List Ev} :
    HK κ a l (KSt E x y) (KSt E x' y) := fun code rest base hb hd m L hm ⟨an, h1, h2, h3, h4, h5⟩ =>
  (h _ code rest base a hb hd m hm h3).keepX.monoK fun _ ⟨⟨r, q⟩, s⟩ => ⟨r, an, h1, h2, q, s.sb.trans h4, h5⟩

theorem KSt.line {E : KEnv} {l : List UInt8} {is : List Instr} {x x' : SL} (hd : Dec l is) (hx : slRun E.sp E.cap is x = some x') {a : Nat}
    {y : (Nat → UInt8) × List Ev} : HK κ a l (KSt E x y) (KSt E x' y) := Hoare.kst fun _ => sl_hoare hd E.hc hx

theorem KSt.regEq {E : KEnv} {R R' : Nat → UInt64} {st : List UInt64} {y : (Nat → UInt8) × List Ev} {m : X} {L : List KEv}
    (h : KSt E (R, st) y m L) (e : ∀ p, p ≠ 4 → R' p = R p) : KSt E (R', st) y m L :=
  let ⟨an, h1, h2, h3, h4, h5⟩ := h; ⟨an, h1, h2, h3.regEq e, h4, h5⟩

/-- One answer after another. -/
def Ans.seq (a b : Ans) : Ans := { ret := b.ret, wr := fun x => (b.wr x).or (a.wr x) }

theorem Ans.seq_put (a b : Ans) (M : Nat → UInt8) : (a.seq b).put M = b.put (a.put M) := by
  funext x; unfold Ans.seq Ans.put; dsimp only; cases b.wr x <;> rfl

theorem Wr.seq {O : UInt64 → Prop} {a b : Ans} (ha : Wr O a) (hb : Wr O b) : Wr O (a.seq b) := fun x hx => by
  unfold Ans.seq at hx; dsimp only at hx
  cases h : b.wr x with
  | none => rw [h] at hx; exact ha x hx
  | some v => exact hb x (by rw [h]; exact fun e => nomatch e)

/-- What the arguments say of the registers and the words pushed. -/
def Args (sp : UInt64) (x : SL) (args : List Arg) : Prop :=
  (∀ i v, args[i]? = some (.val v) → (kcallR x.1).arg i = v) ∧
  ∀ i ws, args[i]? = some (.ptr ws) → ∃ pre post, x.2 = pre ++ (ws ++ post) ∧ (kcallR x.1).arg i = sp - UInt64.ofNat (8 * (ws ++ post).length)

/-- A call. -/
theorem KSt.ask {E : KEnv} {R : Nat → UInt64} {st : List UInt64} {y : (Nat → UInt8) × List Ev} {nr : UInt64} {args : List Arg} {a : Nat}
    (hn : R 0 = nr) (h1 : nr ≠ 1) (h2 : nr ≠ 158) (hc : (kcallR R).comes (κ y.2.length).ret = true) (ha : Args E.sp (R, st) args)
    (hw : Wr E.O (κ y.2.length)) :
    HK κ a syscallT (KSt E (R, st) y) (fun m L => ∃ c, ∃ r11, KSt E (upd (upd (upd R 1 c) 11 r11) 0 (κ y.2.length).ret, st) (askS κ y nr args) m L) := by
  intro code rest base hb hd m L hm ⟨an, w1, w2, hs, hb', hl⟩
  have ll := hl.length
  have kc : m.kcall = kcallR R := by
    simp only [X.kcall, kcallR, KCall.mk.injEq]
    exact ⟨hs.regs 0 (by decide), hs.regs 7 (by decide), hs.regs 6 (by decide), hs.regs 2 (by decide),
      hs.regs 10 (by decide), hs.regs 8 (by decide), hs.regs 9 (by decide)⟩
  have kn : m.kcall.nr = nr := by rw [kc]; exact hn
  refine ReachesK.sys ⟨by omega, by rw [hm, hd]; exact fetch_syscall _ _⟩ (by rw [kc, ll]; exact hc) fun r11 zf sf cf of => .done ?_
  have on : (κ L.length).on m.kcall = κ y.2.length := by unfold Ans.on; rw [if_neg (by rw [kn]; exact h1), ll]
  have s2 := hs.call E.hc (A := κ y.2.length) (fun x h1 h2 => Classical.byContradiction fun h => by
      obtain ⟨b, hb, rfl⟩ := hw x h
      have := E.off b hb; unfold Off at this; omega) (c := UInt64.ofNat (m.rip + 2)) (r11 := r11)
    (m' := m.back 2 (κ L.length) r11 zf sf cf of) (by rw [ll]; rfl) (by show ((κ L.length).on m.kcall).put m.mem = _; rw [on])
  refine ⟨by show m.rip + 2 = _; rw [hm]; rfl, UInt64.ofNat (m.rip + 2), r11, an.seq (κ y.2.length), w1.seq hw, ?_, by rw [Ans.seq_put]; exact s2, ?_, ?_, hl⟩
  · show (κ y.2.length).put y.1 = _; rw [Ans.seq_put, w2]
  · show m.sb.after m.kcall _ = _
    rw [Bases.after, if_neg (by rw [kn]; exact fun h => h2 h.1), hb']
  · refine ⟨kn, fun i v h => by rw [kc]; exact ha.1 i v h, fun i ws h j w hj => ?_, fun x hx => ?_⟩
    · obtain ⟨pre, post, e1, e2⟩ := ha.2 i ws h
      dsimp only at e1 e2
      have hw2 := hs.words
      have hl2 := hs.len
      have := E.hc
      dsimp only at hw2 hl2
      rw [e1] at hw2 hl2
      rw [List.length_append] at hl2
      rw [kc, e2]
      exact hw2.drop.get (by omega) (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]; exact hj)
    · rw [hs.oth _ (E.off x hx), w2]; unfold Ans.put; rw [E.ag x hx]

/-- A call, RCX and R11 kept. -/
theorem KSt.askKeep {E : KEnv} {R : Nat → UInt64} {st : List UInt64} {y : (Nat → UInt8) × List Ev} {nr : UInt64} {args : List Arg} {a : Nat}
    (hl : st.length + 2 ≤ E.cap) (hn : R 0 = nr) (h1 : nr ≠ 1) (h2 : nr ≠ 158) (hc : (kcallR R).comes (κ y.2.length).ret = true)
    (ha : Args E.sp (R, st) args) (hw : Wr E.O (κ y.2.length)) :
    HK κ a callKeepT (KSt E (R, st) y) (KSt E (upd R 0 (κ y.2.length).ret, st) (askS κ y nr args)) := by
  refine (HK.seq (l1 := [0x51, 0x41, 0x53]) (Q := KSt E (R, R 11 :: R 1 :: st) y)
    (KSt.line (is := [.push 1, .push 11]) (by dec) ?_) (HK.seq (l1 := syscallT) (l2 := [0x41, 0x5B, 0x59]) (KSt.ask hn h1 h2 hc ⟨ha.1, fun i ws h => ?_⟩ hw)
      (HK.ex fun c => HK.ex fun r11 => HK.conseq (KSt.line (is := [.pop 11, .pop 1]) (by dec) (x' := (upd (upd (upd (upd (upd R 1 c) 11 r11) 0 (κ y.2.length).ret) 11 (R 11)) 1 (R 1), st)) ?_)
        (fun _ _ h => h) fun m L h => h.regEq fun p _ => ?_)))
  · have h3 : st.length < E.cap := by omega
    have h4 : st.length + 1 < E.cap := by omega
    simp [slRun, slStep, h3, h4]
  · obtain ⟨pre, post, e1, e2⟩ := ha.2 i ws h
    exact ⟨R 11 :: R 1 :: pre, post, by dsimp only at e1 ⊢; rw [e1]; rfl, e2⟩
  · simp [slRun, slStep]
  · by_cases p0 : p = 0
    · subst p0; rfl
    by_cases p1 : p = 1
    · subst p1; rfl
    by_cases p11 : p = 11
    · subst p11; rfl
    simp only [upd, p0, p1, p11, ↓reduceIte]

end Mvmproof
