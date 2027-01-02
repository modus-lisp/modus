import Mvmproof.Proofs.Weave

/-!
# A protocol for several stacks

What `Weave` asks is about all the stacks at once.  Here it comes from a contract each keeps by itself (`Obeys`).  A
stack that leaves enters a live one, at the words in that one's save area; it leaves the other live
ones' save areas as they were, and what the collector finds of the others' stack pointers (`Lay.par`), at a collection too; and it leaves memory as the entered one wants it (`I`).  In return it finds its own save
area's words in the registers when it is entered again (`Entered`).
-/
namespace Mvmproof
variable [Gca] [Hosted]

/-- The next switch away after `l0` is one only. -/
theorem Next.uniq {w l0 l l' : List Ev} {e e' : Ev} (h : Next w l0 e l) (h' : Next w l0 e' l') (ha : e.isAway) (ha' : e'.isAway) : e = e' ∧ l = l' := by
  have key : ∀ {e1 e2 : Ev} {l1 l2 : List Ev}, Next w l0 e1 l1 → Next w l0 e2 l2 → e1.isAway → ¬ l1.length < l2.length := by
    intro e1 e2 l1 l2 h1 h2 a1 hl
    obtain ⟨es1, p1, q1, _⟩ := h1
    obtain ⟨es2, p2, q2, n2⟩ := h2
    have s : e1 :: l1 <:+ l2 := List.suffix_of_suffix_length_le q1 ((List.suffix_cons e2 l2).trans q2) (by rw [List.length_cons]; exact hl)
    obtain ⟨t, ht⟩ := s
    rw [p1, p2, show t ++ e1 :: (es1 ++ l0) = (t ++ e1 :: es1) ++ l0 by simp] at ht
    exact n2 e1 (by rw [← List.append_cancel_right ht]; simp) a1
  have hl : l.length = l'.length := Nat.le_antisymm (Nat.le_of_not_lt (key h' h ha')) (Nat.le_of_not_lt (key h h' ha))
  obtain ⟨_, _, q, _⟩ := h
  obtain ⟨_, _, q', _⟩ := h'
  have := suffix_unique q q' (by simp [hl])
  exact ⟨(List.cons.inj this).1, (List.cons.inj this).2⟩

/-- Where a context's words are in its save area. -/
def ctxOffs : List UInt64 := [0, 0x18, 0x38, 0x28]

/-- `a`'s four words are the same. -/
def SameW (a : UInt64) (M M' : Nat → UInt8) : Prop := ∀ o ∈ ctxOffs, read64 M (a + o) = read64 M' (a + o)

section
variable {ι : Type} [DecidableEq ι]

/-- The save areas `sv`, the bases of each stack, which of them can be entered, and what memory (and the
allocation pointer and its limit) must be when `j` is; and what is so when `j` calls the collector (`G`). -/
structure Proto (ι : Type) where
  sv : ι → UInt64
  sb : ι → Bases
  live : (Nat → UInt8) → ι → Prop
  I : ι → (Nat → UInt8) → UInt64 → UInt64 → Prop
  G : ι → Roots → (Nat → UInt8) → Prop := fun _ _ _ => True

/-- They are about the program's bytes. -/
structure Proto.Ok (T : Proto ι) (Y : Lay ι) : Prop where
  sv : ∀ j, ∀ o ∈ ctxOffs, ∀ i : Nat, i < 8 → Y.O (T.sv j + o + i.toUInt64)
  live : ∀ {M M' : Nat → UInt8}, (∀ x, Y.O x → M x.toNat = M' x.toNat) → ∀ j, T.live M j → T.live M' j
  I : ∀ {M M' : Nat → UInt8}, (∀ x, Y.O x → M x.toNat = M' x.toNat) → ∀ j va vl, T.I j M va vl → T.I j M' va vl

/-- Memory when a stack was last entered, `l` its log then. -/
def memAt (κ : Nat → Ans) (s : Stt) : List Ev → Nat → UInt8
  | .away _ _ M _ :: l => (κ l.length).oput M
  | _ => s.mem

/-- `j` is entered, for the first time or again. -/
def Entered (T : Proto ι) (j : ι) (κ : Nat → Ans) (s : Stt) : List Ev → Prop
  | [] => T.I j s.mem (s.reg 12) (s.reg 14) ∧ s.sb = T.sb j ∧ s.reg 15 = nilWord
  | .away _ _ M _ :: l =>
    let a := κ l.length
    (a.reg 4 = read64 M (T.sv j + 0) ∧ a.reg 3 = read64 M (T.sv j + 0x18) ∧ a.reg 5 = read64 M (T.sv j + 0x38) ∧ a.reg 0 = read64 M (T.sv j + 0x28)) ∧
    T.I j (a.oput M) (a.reg 12) (a.reg 14) ∧ (⟨a.fs, a.gs⟩ : Bases) = T.sb j ∧ a.reg 15 = nilWord
  | _ => False

/-- Each time it left, `j` could be entered again. -/
def Lives (T : Proto ι) (j : ι) (l : List Ev) : Prop := ∀ a r M b, Ev.away a r M b ∈ l → T.live M j

/-- `j`, in which memory was `M0` when it was entered, leaves by the event, or calls the collector. -/
def Leaves (Y : Lay ι) (T : Proto ι) (j : ι) (M0 : Nat → UInt8) : Ev → Prop
  | .away _ r M b => ∃ k va vl, k ≠ j ∧ T.live M k ∧
    (r 4 = some (read64 M (T.sv k + 0)) ∧ r 3 = some (read64 M (T.sv k + 0x18)) ∧ r 5 = some (read64 M (T.sv k + 0x38)) ∧ r 0 = some (read64 M (T.sv k + 0x28))) ∧
    r 12 = some va ∧ r 14 = some vl ∧ r 15 = some nilWord ∧ b = T.sb k ∧ T.I k M va vl ∧ (T.live M j → Y.stk j (read64 M (T.sv j + 0)) ∧ ∃ s, Y.par j M = some s ∧ s ≤ (read64 M (T.sv j + 0)).toNat) ∧
    ∀ k', k' ≠ j → (T.live M k' → T.live M0 k') ∧ SameW (T.sv k') M M0 ∧ (k' ≠ k → Y.par k' M = Y.par k' M0)
  | .gc r M b => (b.fs = Y.fs j ∧ ∀ k, k ≠ j → Y.par k M = Y.par k M0) ∧ T.G j r M ∧ b = T.sb j
  | _ => True

/-- What more is known of the state `s` in which `j` begins: the first stack's is `s0`, any other's stack pointer is the word in its save area. -/
def Starts (T : Proto ι) (i0 : ι) (s0 : Stt) (j : ι) (s : Stt) : Prop := (j = i0 → s = s0) ∧ (j ≠ i0 → s.reg 4 = read64 s.mem (T.sv j + 0))

/-- The contract.  A stack that left for good (its `live` is false then) is not entered again, and owes nothing for it.  The first stack, `i0`,
begins in the state `s0`. -/
structure Obeys (Y : Lay ι) (T : Proto ι) (P : Prog) (gc : Bool) (D : ι → Strand) (R : ι → (Nat → Ans) → Stt → Ends) (i0 : ι) (s0 : Stt) (j : ι) : Prop where
  runs : ∀ κ s, (∀ k, Y.Good j (κ k)) → Entered T j κ s [] → (s.reg 4).toNat = Y.lo j + (D j).z → Starts T i0 s0 j s →
    Runs (Y.env j κ) P gc (D j).f 0 (D j).z (s.act (D j).h) spilled (R j κ s)
  /-- `l` is the log at some entry, and `e` the next switch away, or an event before it -/
  next : ∀ κ s l e l1, (∀ k, Y.Good j (κ k)) → Entered T j κ s [] → (s.reg 4).toNat = Y.lo j + (D j).z → Starts T i0 s0 j s → Entered T j κ s l → Lives T j l → Next (R j κ s).log l e l1 →
    Leaves Y T j (memAt κ s l) e
  stays : ∀ κ s l, (∀ k, Y.Good j (κ k)) → Entered T j κ s [] → (s.reg 4).toNat = Y.lo j + (D j).z → Starts T i0 s0 j s → Entered T j κ s l → Lives T j l → R j κ s ≠ .off l

/-- A run with one switch away in it, a system call before that. -/
structure Once (Y : Lay ι) (T : Proto ι) (P : Prog) (gc : Bool) (d : Strand) (j : ι) (κ : Nat → Ans) (s : Stt) (e : Ends) : Prop where
  runs : Runs (Y.env j κ) P gc d.f 0 d.z (s.act d.h) spilled e
  ev : (∃ c M1, e = .off [.call c M1]) ∨ ∃ a r M b c M1, e.log = [.away a r M b, .call c M1] ∧ Leaves Y T j s.mem (.away a r M b) ∧
    (e = .off [.away a r M b, .call c M1] → Entered T j κ s [.away a r M b, .call c M1] → ¬ T.live M j)

theorem obeys_once {Y : Lay ι} {T : Proto ι} {P : Prog} {gc : Bool} {D : ι → Strand} {R : ι → (Nat → Ans) → Stt → Ends} {i0 : ι} {s0 : Stt} {j : ι}
    (h : ∀ κ s, (∀ k, Y.Good j (κ k)) → Entered T j κ s [] → (s.reg 4).toNat = Y.lo j + (D j).z → Starts T i0 s0 j s → Once Y T P gc (D j) j κ s (R j κ s)) :
    Obeys Y T P gc D R i0 s0 j where
  runs κ s h1 h2 h3 h4 := (h κ s h1 h2 h3 h4).runs
  next κ s l e l1 h1 h2 h3 h4 hE _ hN := by
    obtain ⟨es, p1, p2, _⟩ := hN
    rcases (h κ s h1 h2 h3 h4).ev with ⟨c, M1, q⟩ | ⟨a, r, M, b, c, M1, q, lv, -⟩
    · rw [q] at p2
      have p2 : e :: l1 <:+ [.call c M1] := p2
      have := p2.length_le
      have hl : l1 = [] := List.length_eq_zero_iff.mp (by simpa using this)
      subst hl
      have := p2.eq_of_length rfl
      cases this; trivial
    · rw [q] at p2
      rcases List.suffix_cons_iff.mp p2 with p2 | p2
      · cases p2
        match es, l, p1, hE with
        | [], _, p1, hE => cases p1; exact absurd hE id
        | [_], [], _, _ => exact lv
        | _ :: _ :: _, _, p1, _ => simp at p1
        | [_], _ :: _, p1, _ => simp at p1
      · have := p2.length_le
        have hl : l1 = [] := List.length_eq_zero_iff.mp (by simpa using this)
        subst hl
        have := p2.eq_of_length rfl
        cases this; trivial
  stays κ s l h1 h2 h3 h4 hE hK hR := by
    rcases (h κ s h1 h2 h3 h4).ev with ⟨c, M1, q⟩ | ⟨a, r, M, b, c, M1, q, lv, hn⟩
    · rw [q] at hR; cases hR; exact hE
    · have hl : l = [.away a r M b, .call c M1] := by rw [hR] at q; exact q
      subst hl
      exact hn hR hE (hK _ _ _ _ (List.mem_cons_self ..))

/-- A stack not yet begun: its save area's words are its first ones. -/
def Fresh (Y : Lay ι) (T : Proto ι) (ent obj : Nat → Nat) (D : ι → Strand) (j : ι) (M : Nat → UInt8) : Prop :=
  (read64 M (T.sv j + 0)).toNat = Y.lo j + (D j).z ∧
    ((read64 M (T.sv j + 0x28)).toNat = ent (D j).f ∨ (read64 M (T.sv j + 0x28)).toNat = obj (D j).f)

/-- What is so along a `Chain`. -/
structure AtE (Y : Lay ι) (T : Proto ι) (ent obj : Nat → Nat) (D : ι → Strand) (R : ι → Ends) (i0 : ι) (s0 : Stt) (κ : ι → Nat → Ans) (st : ι → Stt) (hh : ι → Option (List Ev)) (i : ι) (li : List Ev) : Prop where
  on : hh i = some li
  here : Entered T i (κ i) (st i) li
  kept : Lives T i li
  one : ∀ k lk, hh k = some lk → Entered T k (κ k) (st k) [] ∧ ((st k).reg 4).toNat = Y.lo k + (D k).z ∧ Starts T i0 s0 k (st k)
  new : ∀ k, k ≠ i → T.live (memAt (κ i) (st i) li) k → hh k = none → Fresh Y T ent obj D k (memAt (κ i) (st i) li)
  old : ∀ k, k ≠ i → ∀ lk, T.live (memAt (κ i) (st i) li) k → hh k = some lk → ∃ a r M b l, Next (R k).log lk (.away a r M b) l ∧ Lives T k (.away a r M b :: l) ∧
    SameW (T.sv k) M (memAt (κ i) (st i) li) ∧ Y.stk k (read64 M (T.sv k + 0)) ∧ ∃ s, Y.par k M = some s ∧ s ≤ (read64 M (T.sv k + 0)).toNat
  /-- the collector finds the others' stack pointers as they were when they left -/
  wait : ∀ k, k ≠ i → ∀ {lk a r M b l s}, hh k = some lk → Next (R k).log lk (.away a r M b) l → Y.par k M = some s → Y.par k (memAt (κ i) (st i) li) = some s

variable {Y : Lay ι} {T : Proto ι} {P : Prog} {gc : Bool} {ent obj : Nat → Nat} {D : ι → Strand} {R : ι → (Nat → Ans) → Stt → Ends} {i0 : ι} {m0 : X}

theorem SameW.of (h : ∀ x, Y.O x → M x.toNat = M' x.toNat) (hT : T.Ok Y) (j : ι) : SameW (T.sv j) M M' := fun o ho =>
  read64_agree fun i hi => h _ (hT.sv j o ho i hi)

theorem Lives.next {T : Proto ι} {j : ι} {w l0 l : List Ev} {a : UInt64} {r : Nat → Option UInt64} {M : Nat → UInt8} {b : Bases} (h : Lives T j l0)
    (hN : Next w l0 (.away a r M b) l) (lv : T.live M j) : Lives T j (.away a r M b :: l) := by
  obtain ⟨es, p1, _, n1⟩ := hN
  intro a' r' M' b' hm
  rw [p1] at hm
  rcases List.mem_cons.mp hm with e | hm
  · cases e; exact lv
  · rcases List.mem_append.mp hm with hm | hm
    · exact absurd trivial (n1 _ hm)
    · exact h _ _ _ _ hm

theorem protoAt (hY : Y.Ok) (hT : T.Ok Y) (size : ∀ j, Y.lo j + (D j).z + 8 ≤ Y.hi j ∧ Y.hi j < 2 ^ 64) (K : ∀ j, Obeys Y T P gc D R i0 m0.stt j)
    (e0 : Entered T i0 (fun _ => ⟨0, fun _ => none, fun _ => none, fun _ => 0, 0, 0, _root_.id, 0⟩) m0.stt []) (z0 : (m0.reg 4).toNat = Y.lo i0 + (D i0).z)
    (fr : ∀ k, k ≠ i0 → T.live m0.mem k → Fresh Y T ent obj D k m0.mem)
    {κ : ι → Nat → Ans} {st : ι → Stt} (hκ : ∀ j k, Y.Good j (κ j k)) (h0 : st i0 = m0.stt)
    {hh : ι → Option (List Ev)} {i : ι} (h : Chain Y ent obj D (fun j => R j (κ j) (st j)) κ st i0 hh i) :
    ∃ li, AtE Y T ent obj D (fun j => R j (κ j) (st j)) i0 m0.stt κ st hh i li := by
  have p1 : ∀ {f : ι → Option (List Ev)} {i k : ι} {v}, k ≠ i → put1 f i v k = f k := fun h => by simp [put1, h]
  -- the one entered is the one the leaving stack meant
  have tgt : ∀ {hh : ι → Option (List Ev)} {i j k : ι} {li : List Ev} {M : Nat → UInt8}, AtE Y T ent obj D (fun j => R j (κ j) (st j)) i0 m0.stt κ st hh i li →
      k ≠ i → T.live M k → ((T.live M k → T.live (memAt (κ i) (st i) li) k) ∧ SameW (T.sv k) M (memAt (κ i) (st i) li)) → Y.stk j (read64 M (T.sv k + 0)) → j = k := by
    intro hh i j k li M A hk lv ⟨s1, s2⟩ hs
    refine Classical.byContradiction fun hn => hY.stk hn hs ?_
    have e := s2 0 (by simp [ctxOffs])
    cases hq : hh k with
    | none =>
      have := (A.new k hk (s1 lv) hq).1
      have := size k
      unfold Lay.stk; rw [e]; omega
    | some lk =>
      obtain ⟨_, _, Mk, _, _, _, _, q1, q2, -⟩ := A.old k hk lk (s1 lv) hq
      rw [e, ← q1 0 (by simp [ctxOffs])]; exact q2
  -- who else there is, afterwards
  have oth : ∀ {hh : ι → Option (List Ev)} {i j : ι} {li lj' : List Ev} {a r M b l}, AtE Y T ent obj D (fun j => R j (κ j) (st j)) i0 m0.stt κ st hh i li → j ≠ i →
      Next (R i (κ i) (st i)).log li (.away a r M b) l → (T.live M i → Y.stk i (read64 M (T.sv i + 0)) ∧ ∃ s, Y.par i M = some s ∧ s ≤ (read64 M (T.sv i + 0)).toNat) →
      (∀ k', k' ≠ i → (T.live M k' → T.live (memAt (κ i) (st i) li) k') ∧ SameW (T.sv k') M (memAt (κ i) (st i) li) ∧ (k' ≠ j → Y.par k' M = Y.par k' (memAt (κ i) (st i) li))) →
      (∀ x, Y.O x → memAt (κ j) (st j) lj' x.toNat = M x.toNat) → Entered T j (κ j) (st j) lj' → Lives T j lj' →
      (Entered T j (κ j) (st j) [] ∧ ((st j).reg 4).toNat = Y.lo j + (D j).z ∧ Starts T i0 m0.stt j (st j)) →
      AtE Y T ent obj D (fun j => R j (κ j) (st j)) i0 m0.stt κ st (put1 hh j (some lj')) j lj' := by
    intro hh i j li lj' a r M b l A hji hN hsi hs hM hE hP hE0
    have hM' : ∀ x, Y.O x → M x.toNat = memAt (κ j) (st j) lj' x.toNat := fun x h => (hM x h).symm
    refine ⟨put1_eq, hE, hP, fun k lk hk => ?_, fun k hk lv hq => ?_, fun k hk lk lv hq => ?_, fun k hk {lk a' r' M' b' l' s} hq hN' hp => ?_⟩
    · by_cases e : k = j
      · subst e; exact hE0
      · rw [p1 e] at hk; exact A.one k lk hk
    · rw [p1 hk] at hq
      have ki : k ≠ i := fun e => by subst e; rw [A.on] at hq; cases hq
      have lM := hT.live hM k lv
      have := A.new k ki ((hs k ki).1 lM) hq
      have sw : SameW (T.sv k) (memAt (κ i) (st i) li) (memAt (κ j) (st j) lj') := fun o ho => ((hs k ki).2.1 o ho).symm.trans (SameW.of hM' hT k o ho)
      unfold Fresh at this ⊢
      rw [← sw 0 (by simp [ctxOffs]), ← sw 0x28 (by simp [ctxOffs])]; exact this
    · rw [p1 hk] at hq
      by_cases ki : k = i
      · subst ki; rw [A.on] at hq; cases hq
        have lM := hT.live hM _ lv
        exact ⟨a, r, M, b, l, hN, A.kept.next hN lM, SameW.of hM' hT _, hsi lM⟩
      · obtain ⟨a', r', Mk, b', l', q0, qk, q1, q2⟩ := A.old k ki lk ((hs k ki).1 (hT.live hM k lv)) hq
        exact ⟨a', r', Mk, b', l', q0, qk, fun o ho => (q1 o ho).trans (((hs k ki).2.1 o ho).symm.trans (SameW.of hM' hT k o ho)), q2⟩
    · rw [p1 hk] at hq
      rw [← hY.par hM']
      by_cases ki : k = i
      · subst ki; rw [A.on] at hq; cases hq
        cases (hN.uniq hN' trivial trivial).1; exact hp
      · rw [(hs k ki).2.2 hk]; exact A.wait k ki hq hN' hp
  induction h with
  | start =>
    have em : ∀ κ' : Nat → Ans, Entered T i0 κ' (st i0) [] := fun _ => by rw [h0]; exact e0
    refine ⟨[], put1_eq, em _, (fun _ _ _ _ h => nomatch h), fun k lk hk => ?_, fun k hk lv _ => ?_, fun k hk lk _ hq => ?_, fun k hk _ _ _ _ _ _ _ hq => ?_⟩
    · by_cases e : k = i0
      · subst e; exact ⟨em _, by rw [h0]; exact z0, fun _ => h0, fun h => absurd rfl h⟩
      · rw [p1 e] at hk; cases hk
    · show Fresh Y T ent obj D k (st i0).mem
      rw [h0]; exact fr k hk (by have : T.live (st i0).mem k := lv; rwa [h0] at this)
    · rw [p1 hk] at hq; cases hq
    · rw [p1 hk] at hq; cases hq
  | @back hh i j li lj a r M b l a' r' M' b' l' sp _ hi hN hsp hst hj hN' hr hM hb ih =>
    obtain ⟨li', A⟩ := ih
    have := A.on.symm.trans hi; cases this
    obtain ⟨a0, a1, a2⟩ := A.one i li hi
    obtain ⟨k, va, vl, ki, lv, ⟨r4, r3, r5, r0⟩, r12, r14, r15, eb, Ik, si, ot⟩ := (K i).next (κ i) (st i) li _ l (hκ i) a0 a1 a2 A.here A.kept hN
    rw [r4] at hsp; cases hsp
    have := tgt A ki lv ⟨(ot k ki).1, (ot k ki).2.1⟩ hst; subst this
    obtain ⟨_, _, Mk, _, _, q0, qk, q1, _⟩ := A.old j ki lj ((ot j ki).1 lv) hj
    obtain ⟨e1, e2⟩ := hN'.uniq q0 trivial trivial
    cases e1
    have w : ∀ o ∈ ctxOffs, read64 M (T.sv j + o) = read64 M' (T.sv j + o) := fun o ho => ((ot j ki).2.1 o ho).trans (q1 o ho).symm
    refine ⟨_, oth A ki hN si ot (by exact hM) ⟨⟨?_, ?_, ?_, ?_⟩, ?_, hb.trans eb, hr _ _ r15⟩ (by rw [e2]; exact qk) (A.one j lj hj)⟩
    · exact (hr _ _ r4).trans (w _ (by simp [ctxOffs]))
    · exact (hr _ _ r3).trans (w _ (by simp [ctxOffs]))
    · exact (hr _ _ r5).trans (w _ (by simp [ctxOffs]))
    · exact (hr _ _ r0).trans (w _ (by simp [ctxOffs]))
    · rw [hr _ _ r12, hr _ _ r14]; exact hT.I (fun x h => (hM x h).symm) j va vl Ik
  | @first hh i j li a r M b l sp ip _ hi hN hsp hs4 hip hent hj hr hM hb ih =>
    obtain ⟨li', A⟩ := ih
    have := A.on.symm.trans hi; cases this
    obtain ⟨a0, a1, a2⟩ := A.one i li hi
    obtain ⟨k, va, vl, ki, lv, ⟨r4, r3, r5, r0⟩, r12, r14, r15, eb, Ik, si, ot⟩ := (K i).next (κ i) (st i) li _ l (hκ i) a0 a1 a2 A.here A.kept hN
    have hh4 := hr _ _ hsp
    rw [r4] at hsp; cases hsp
    have := tgt (j := j) A ki lv ⟨(ot k ki).1, (ot k ki).2.1⟩ (by have := size j; unfold Lay.stk; omega); subst this
    have E0 : Entered T j (κ j) (st j) [] := ⟨by rw [hr _ _ r12, hr _ _ r14]; exact hT.I (fun x h => (hM x h).symm) j va vl Ik, hb.trans eb, hr _ _ r15⟩
    exact ⟨_, oth A ki hN si ot (by exact hM) E0 (fun _ _ _ _ h => nomatch h) ⟨E0, by rw [hh4]; exact hs4, fun e => e ▸ h0, fun _ => hh4.trans (read64_agree fun y hy => (hM _ (hT.sv j 0 (by simp [ctxOffs]) y hy)).symm)⟩⟩

/-- What is so at a call of the collector, along a `Chain`. -/
theorem protoGc (hY : Y.Ok) (hT : T.Ok Y) (size : ∀ j, Y.lo j + (D j).z + 8 ≤ Y.hi j ∧ Y.hi j < 2 ^ 64) (K : ∀ j, Obeys Y T P gc D R i0 m0.stt j)
    (e0 : Entered T i0 (fun _ => ⟨0, fun _ => none, fun _ => none, fun _ => 0, 0, 0, _root_.id, 0⟩) m0.stt []) (z0 : (m0.reg 4).toNat = Y.lo i0 + (D i0).z)
    (fr : ∀ k, k ≠ i0 → T.live m0.mem k → Fresh Y T ent obj D k m0.mem)
    {κ : ι → Nat → Ans} {st : ι → Stt} (hκ : ∀ j k, Y.Good j (κ j k)) (h0 : st i0 = m0.stt)
    {hh : ι → Option (List Ev)} {i : ι} (h : Chain Y ent obj D (fun j => R j (κ j) (st j)) κ st i0 hh i) {li l : List Ev} {r : Roots} {M : Nat → UInt8} {b : Bases}
    (hi : hh i = some li) (hN : Next (R i (κ i) (st i)).log li (.gc r M b) l) : b.fs = Y.fs i ∧ T.G i r M ∧ b = T.sb i := by
  obtain ⟨li', A⟩ := protoAt hY hT size K e0 z0 fr hκ h0 h
  have := A.on.symm.trans hi; cases this
  obtain ⟨a0, a1, a2⟩ := A.one i li hi
  obtain ⟨⟨q, -⟩, g⟩ := (K i).next (κ i) (st i) li _ l (hκ i) a0 a1 a2 A.here A.kept hN
  exact ⟨q, g⟩

/-- **The contracts give `Weave`.** -/
theorem protoWeave (hY : Y.Ok) (hT : T.Ok Y) (cfg : gc = true → ∀ a ∈ cfgWords, ∀ i : Nat, i < 8 → Y.O (a + i.toUInt64))
    (size : ∀ j, Y.lo j + (D j).z + 8 ≤ Y.hi j ∧ Y.hi j < 2 ^ 64) (al : ∀ j, (Y.lo j + (D j).z) % 8 = 0) (win : ∀ j, (D j).L.length = (D j).h + 1 ∧ (D j).h ≤ 512 ∧ Win (Y.fs j) (D j).L m0.mem)
    (tw : ∀ j, Y.lo j + (D j).z ≤ Y.tp j ∧ Y.V j m0.mem)
    (K : ∀ j, Obeys Y T P gc D R i0 m0.stt j)
    (e0 : Entered T i0 (fun _ => ⟨0, fun _ => none, fun _ => none, fun _ => 0, 0, 0, _root_.id, 0⟩) m0.stt []) (z0 : (m0.reg 4).toNat = Y.lo i0 + (D i0).z)
    (ip0 : m0.rip = ent (D i0).f ∨ m0.rip = obj (D i0).f)
    (fr : ∀ k, k ≠ i0 → T.live m0.mem k → Fresh Y T ent obj D k m0.mem) : Weave Y P gc ent obj D R i0 m0 where
  ok := hY
  cfg := cfg
  size := size
  al := al
  win := win
  tw := tw
  sp0 := z0
  ip0 := ip0
  runs κ st hκ h0 hh j hc hj _ := by
    obtain ⟨li, A⟩ := protoAt hY hT size K e0 z0 fr hκ h0 hc
    obtain ⟨a0, a1, a2⟩ := A.one j _ hj
    exact (K j).runs _ _ (hκ j) a0 a1 a2
  to κ st hκ h0 hh i li a r M b l hc hi hN := by
    obtain ⟨li', A⟩ := protoAt hY hT size K e0 z0 fr hκ h0 hc
    have := A.on.symm.trans hi; cases this
    obtain ⟨a0, a1, a2⟩ := A.one i li hi
    obtain ⟨k, va, vl, ki, lv, ⟨r4, r3, r5, r0⟩, r12, r14, r15, eb, Ik, si, ot⟩ := (K i).next (κ i) (st i) li _ l (hκ i) a0 a1 a2 A.here A.kept hN
    obtain ⟨s1, s2, -⟩ := ot k ki
    refine ⟨_, _, k, r4, r0, ?_⟩
    rw [s2 0 (by simp [ctxOffs]), s2 0x28 (by simp [ctxOffs])]
    cases hq : hh k with
    | none => exact .inl ⟨rfl, A.new k ki (s1 lv) hq⟩
    | some lk =>
      obtain ⟨_, _, Mk, _, _, q0, _, q1, q2, q3⟩ := A.old k ki lk (s1 lv) hq
      rw [← q1 0 (by simp [ctxOffs])]
      refine .inr ⟨nofun, q2, fun {lj a' r' M' b' l'} e hN' => ?_⟩
      cases e
      cases (q0.uniq hN' trivial trivial).1; exact q3
  scan κ st hκ h0 hh i li r M b l hc hi hN := by
    obtain ⟨li', A⟩ := protoAt hY hT size K e0 z0 fr hκ h0 hc
    have := A.on.symm.trans hi; cases this
    obtain ⟨a0, a1, a2⟩ := A.one i li hi
    obtain ⟨⟨q1, q2⟩, -⟩ := (K i).next (κ i) (st i) li _ l (hκ i) a0 a1 a2 A.here A.kept hN
    exact ⟨q1, fun {k lk a' r' M' b' l' s} ki hk hN' hp => (q2 k ki).trans (A.wait k ki hk hN' hp)⟩
  stays κ st hκ h0 hh i l hc hi := by
    obtain ⟨li, A⟩ := protoAt hY hT size K e0 z0 fr hκ h0 hc
    have := A.on.symm.trans hi; cases this
    obtain ⟨a0, a1, a2⟩ := A.one i _ hi
    exact (K i).stays _ _ _ (hκ i) a0 a1 a2 A.here A.kept
end
end Mvmproof
