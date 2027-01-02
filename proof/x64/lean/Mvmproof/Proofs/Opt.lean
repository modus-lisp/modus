import Mvmproof.Opt

/-!
# What the translator leaves out changes no run

`opt_runs`: a run of `P` is one of `optP P`, from the same state to the same end.  So the theorems about
the code of `optP P` (`function_returns`, `weave`) are about the runs of `P`, the program as the bytecode has it.
-/
namespace Mvmproof
variable [Gca]

/-! ## What is known is so -/

def TestOk (k : Known) (t w n : UInt64) : Prop :=
  match k with
  | .none => True
  | .tagged => t = (w &&& 0xF) <<< 1
  | .object => isObj w n = false → t = 0

structure Fs.ok (x : Fs) (s : S) (K : Nat → Bool) : Prop where
  fact : ∀ r k, x.fact = some (r, k) → K r = false → K 19 = false → k.holds (s.reg r) (s.reg 19)
  test : ∀ t o k, x.test = some (t, o, k) → K t = false → K o = false → K 19 = false → TestOk k (s.reg t) (s.reg o) (s.reg 19)
  armed : ∀ o k c, x.armed = some (o, k) → s.cc = some c → c.eq = true → K o = false → K 19 = false → k.holds (s.reg o) (s.reg 19)

variable {s s' : S} {K K' : Nat → Bool} {x : Fs}

theorem Fs.ok_nil {s : S} {K : Nat → Bool} {i : Option Nat} : Fs.ok { idle := i } s K := ⟨nofun, nofun, nofun⟩

theorem Fs.ok.keep (h : x.ok s K) (hk : ∀ v, K' v = false → K v = false) (hr : s'.reg = s.reg) :
    ∀ i, Fs.ok { x with armed := none, idle := i } s' K' := fun i =>
  ⟨fun r k e a b => by rw [hr]; exact h.fact r k e (hk _ a) (hk _ b),
    fun t o k e a b c => by rw [hr]; exact h.test t o k e (hk _ a) (hk _ b) (hk _ c), nofun⟩

theorem Fs.ok.wr (h : x.ok s K) {d : Nat} (hk : ∀ v, v ≠ d → K' v = false → K v = false ∧ s'.reg v = s.reg v) :
    (x.wr d).ok s' K' := by
  unfold Fs.wr
  split
  · exact Fs.ok_nil
  · rename_i h19
    refine ⟨fun r k e a b => ?_, fun t o k e a b c => ?_, nofun⟩
    · obtain ⟨e, n⟩ := Option.filter_eq_some_iff.mp e
      have n : r ≠ d := by simpa using n
      obtain ⟨a, ra⟩ := hk _ n a
      obtain ⟨b, rb⟩ := hk _ (Ne.symm h19) b
      rw [ra, rb]; exact h.fact r k e a b
    · obtain ⟨e, n⟩ := Option.filter_eq_some_iff.mp e
      have n : t ≠ d ∧ o ≠ d := by simpa using n
      obtain ⟨a, ra⟩ := hk _ n.1 a
      obtain ⟨b, rb⟩ := hk _ n.2 b
      obtain ⟨c, rc⟩ := hk _ (Ne.symm h19) c
      rw [ra, rb, rc]; exact h.test t o k e a b c

theorem Fs.ok.tst (h : x.ok s K) {d r : Nat} {k : Known} (hk : ∀ v, v ≠ d → K' v = false → K v = false ∧ s'.reg v = s.reg v)
    (ht : TestOk k (s'.reg d) (s.reg r) (s.reg 19)) : (x.tst d r k).ok s' K' := by
  have hw := h.wr hk
  unfold Fs.tst
  split
  · exact hw
  · rename_i hn
    simp only [not_or] at hn
    refine ⟨hw.fact, fun t o k' e a b c => ?_, hw.armed⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rw [(hk _ (Ne.symm hn.1) b).2, (hk _ (Ne.symm hn.2) c).2]; exact ht

theorem Fs.ok.about (h : x.ok s K) {r : Nat} (h1 : K r = false) (h2 : K 19 = false) :
    (x.about r).holds (s.reg r) (s.reg 19) := by
  unfold Fs.about
  split
  · rename_i r' k e
    split
    · rename_i e'; subst e'; exact h.fact _ _ e h1 h2
    · trivial
  · trivial

theorem tag18 (w : UInt64) (h : (w &&& 0xF) <<< 1 = 18) : (w &&& 0xF == 9) = true := by
  have e : ∀ n : Nat, n < 16 → UInt64.ofNat n <<< 1 = 18 → UInt64.ofNat n = 9 := by decide
  have b : (w &&& 0xF).toNat < 16 := by
    rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have := e _ b (by rw [UInt64.ofNat_toNat]; exact h)
  rw [UInt64.ofNat_toNat] at this
  exact beq_iff_eq.mpr this

/-- A test that says "equal" says what is known. -/
theorem TestOk.holds {k : Known} {w n : UInt64} {i : UInt32} (h : TestOk k (sx32 i) w n)
    (hi : if k = .tagged then i = 18 else sx32 i ≠ 0) : k.holds w n := by
  cases k with
  | none => trivial
  | tagged => simp only [↓reduceIte] at hi; subst hi; exact tag18 w h.symm
  | object =>
    simp only [reduceCtorEq, ↓reduceIte] at hi
    show isObj w n = true
    cases e : isObj w n with
    | true => rfl
    | false => exact absurd (h e) hi

theorem cmp_eq {a b : UInt64} (h : (CC.cmp a b).eq = true) : a = b := by
  simpa [CC.cmp] using h

theorem kAfter_of {o : Op} {v : Nat} (h : kAfter o K v = false) (hd : v ∉ defs o) : K v = false := by
  simp only [kAfter, kdef, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
  rcases h.1 with h | h
  · exact h
  · simp [hd] at h

/-! ## Where the passes are -/

/-- Does a branch land there? -/
def labOf (F : Fn) (t : Nat) : Bool := (labs F.body)[t]?.getD true

/-- What the translator knows at instruction `pc` is `x`. -/
def At (F : Fn) (pc : Nat) (x : Fs) : Prop := (optB F.body).drop pc = optGo (labOf F) pc x (F.body.drop pc)

theorem At.zero (F : Fn) : At F 0 {} := rfl

theorem drop_cons {α : Type _} {l : List α} {n : Nat} {a : α} (h : l[n]? = some a) : l.drop n = a :: l.drop (n + 1) := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.drop_eq_getElem_cons hn

theorem At.step {F : Fn} {pc : Nat} {x : Fs} {i : Ins} (h : At F pc x) (hi : F.body[pc]? = some i) :
    (optB F.body)[pc]? = some (optIns (labOf F) pc (x.at (labOf F) pc) (F.body.drop (pc + 1)) i) ∧
      At F (pc + 1) (nextFs (labOf F) pc (x.at (labOf F) pc) (F.body.drop (pc + 1)) i) := by
  unfold At at h
  rw [drop_cons hi] at h
  have h0 : ((optB F.body).drop pc)[0]? = (optB F.body)[pc]? := by rw [List.getElem?_drop]; rfl
  have h1 : (optB F.body).drop (pc + 1) = ((optB F.body).drop pc).drop 1 := by rw [List.drop_drop]
  refine ⟨by rw [← h0, h]; rfl, ?_⟩
  unfold At; rw [h1, h]; rfl

theorem optGo_nil {lab : Nat → Bool} : ∀ (l : List Ins) (pc : Nat) (x : Fs), (optGo lab pc x l).length = l.length
  | [], _, _ => rfl
  | _ :: r, pc, x => congrArg (· + 1) (optGo_nil r (pc + 1) _)

theorem At.ex (F : Fn) : ∀ pc, ∃ x, At F pc x
  | 0 => ⟨_, At.zero F⟩
  | pc + 1 => by
    obtain ⟨x, h⟩ := At.ex F pc
    cases hi : F.body[pc]? with
    | some i => exact ⟨_, (h.step hi).2⟩
    | none =>
      have l : F.body.length ≤ pc := List.getElem?_eq_none_iff.mp hi
      have l' : (optB F.body).length = F.body.length := optGo_nil _ _ _
      exact ⟨{}, by unfold At; rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]; rfl⟩

/-- Where a branch lands nothing is known. -/
theorem At.lab {F : Fn} {t : Nat} (h : labOf F t = true) : At F t {} := by
  obtain ⟨x, hx⟩ := At.ex F t
  unfold At at *
  rw [hx]
  cases F.body.drop t with
  | nil => rfl
  | cons i r => simp only [optGo, Fs.at, h, ↓reduceIte]

theorem labs_true : ∀ (l : List Ins) (a : Array Bool) (t : Nat), (a[t]?.getD true = true ∨ ∃ o, Ins.br o t ∈ l) →
    (l.foldl (fun a i => match i with | .br _ t => a.setIfInBounds t true | _ => a) a)[t]?.getD true = true
  | [], a, t, h => by rcases h with h | ⟨_, h⟩; · exact h
                      · cases h
  | i :: l, a, t, h => by
    refine labs_true l _ t ?_
    have set : ∀ u, a[t]?.getD true = true → (a.setIfInBounds u true)[t]?.getD true = true := fun u h => by
      rw [Array.getElem?_setIfInBounds]; split <;> (try split) <;> first | rfl | exact h
    rcases h with h | ⟨o, h⟩
    · left; dsimp only; split
      · exact set _ h
      · exact h
    · rcases List.mem_cons.mp h with rfl | h
      · left
        show (a.setIfInBounds t true)[t]?.getD true = true
        rw [Array.getElem?_setIfInBounds]; simp only [↓reduceIte]; split <;> rfl
      · exact .inr ⟨o, h⟩

theorem lab_br {F : Fn} {pc t : Nat} {o : Op} (h : F.body[pc]? = some (.br o t)) : labOf F t = true :=
  labs_true _ _ _ (.inr ⟨o, List.mem_of_getElem? h⟩)

/-! ## The two runs side by side -/

/-- `A'` is the activation of the run of `optP P` where `A` is `P`'s: the same, but for the word of an idle push. -/
structure Side2 (F : Fn) (pc : Nat) (x : Fs) (A A' : Act) (K : Nat → Bool) : Prop where
  ok : (x.at (labOf F) pc).ok A.s K
  idle : match x.idle with
    | none => A' = A
    | some v => ∃ k rest, idleOk (labOf F) v k pc (F.body.drop pc) = true ∧ (phys v).isSome = true ∧
        A.stack = known K A.s v :: rest ∧ A' = { A with stack := rest }

theorem Side2.nil {F : Fn} {pc : Nat} {A : Act} {K : Nat → Bool} : Side2 F pc {} A A K :=
  ⟨by unfold Fs.at; split <;> exact Fs.ok_nil, rfl⟩

theorem Fs.ok.at {F : Fn} {pc : Nat} (h : x.ok s K) : (x.at (labOf F) pc).ok s K := by
  unfold Fs.at; split
  · exact Fs.ok_nil
  · exact h

theorem at_idle {lab : Nat → Bool} {pc : Nat} (h : x.idle = none) : (x.at lab pc).idle = none := by
  unfold Fs.at; split
  · rfl
  · exact h

/-- In an idle push's reach, before the pop: a load into another register. -/
theorem idle_load {lab : Nat → Bool} {v k pc : Nat} {i : Ins} {r : List Ins} (h : idleOk lab v k pc (i :: r) = true)
    (hi : ∀ d, i ≠ .fr (.pop d)) :
    lab pc = false ∧ ∃ d k', loadOf i = some d ∧ spilled d = false ∧ d ≠ v ∧ idleOk lab v k' (pc + 1) r = true := by
  unfold idleOk at h
  rw [Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, ?_⟩
  have h := h.2
  split at h
  · exact absurd rfl (hi _)
  · cases h
  · split at h
    · rename_i d hd
      simp only [Bool.and_eq_true, bne_iff_ne] at h
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h.1.1
      exact ⟨d, _, hd, phys_some_not_spilled hp, h.1.2, h.2⟩
    · cases h

theorem idle_pop {lab : Nat → Bool} {v k pc d : Nat} {r : List Ins} (h : idleOk lab v k pc (.fr (.pop d) :: r) = true) :
    lab pc = false ∧ d = v := by
  unfold idleOk at h
  simpa using h

/-- An instruction the passes do not know. -/
def Ins.plain : Ins → Bool
  | .op _ | .var _ _ | .br _ _ | .fr _ => false
  | _ => true

theorem Side2.plain {F : Fn} {pc : Nat} {A A' : Act} {i : Ins} (h : Side2 F pc x A A' K) (hA : At F pc x)
    (hi : F.body[pc]? = some i) (hp : i.plain = true) : A' = A ∧ (optB F.body)[pc]? = some i ∧ At F (pc + 1) {} := by
  obtain ⟨a, b⟩ := hA.step hi
  refine ⟨?_, ?_, ?_⟩
  · have := h.idle
    split at this
    · exact this
    · obtain ⟨k, rest, ok, -⟩ := this
      rw [drop_cons hi] at ok
      obtain ⟨-, d, k', hd, -⟩ := idle_load ok (fun d e => by subst e; cases hp)
      cases i <;> first | (cases hp; done) | (cases hd; done)
  · rw [a]; cases i <;> first | (cases hp; done) | rfl
  · cases i <;> first | (cases hp; done) | exact b

theorem At.plain {F : Fn} {pc : Nat} {i : Ins} (hi : F.body[pc]? = some i) (hp : i.plain = true) :
    (optB F.body)[pc]? = some i ∧ At F (pc + 1) {} := by
  obtain ⟨x, hx⟩ := At.ex F pc
  obtain ⟨a, b⟩ := hx.step hi
  refine ⟨?_, ?_⟩
  · rw [a]; cases i <;> first | (cases hp; done) | rfl
  · cases i <;> first | (cases hp; done) | exact b

theorem Fits.less {n l z : Nat} (h : Fits n (l + 1) z) : Fits n l z := by unfold Fits at *; omega

/-- What the two activations share. -/
theorem Side2.same {F : Fn} {pc : Nat} {A A' : Act} (h : Side2 F pc x A A' K) :
    A'.hd = A.hd ∧ A'.hd0 = A.hd0 ∧ ∀ {n z}, Fits n A.stack.length z → Fits n A'.stack.length z := by
  have := h.idle
  split at this
  · subst this; exact ⟨rfl, rfl, id⟩
  · obtain ⟨_, rest, _, _, e, rfl⟩ := this
    exact ⟨rfl, rfl, fun h => by rw [e] at h; exact Fits.less h⟩

/-! ## An instruction with a spec of its own -/

theorem next_op {lab : Nat → Bool} {pc : Nat} {r : List Ins} {o : Op} (h : x.ok s K) (hu : ∀ v ∈ uses o, K v = false)
    (hst : step s o = .next s') :
    (nextFs lab pc x r (.op o)).ok (outS o s') (kAfter o K) := by
  have wr : ∀ {d w} {s2 : S}, defs o = [d] → s2.reg = (s.set d w).reg → (x.wr d).ok s2 (kAfter o K) := fun {d w s2} hd hr =>
    h.wr fun v hv hk => ⟨kAfter_of hk (by rw [hd]; simpa using hv), by rw [hr]; simp [S.set, upd, hv]⟩
  have tst : ∀ {d q w k} {s2 : S}, defs o = [d] → s2.reg = (s.set d w).reg → TestOk k w (s.reg q) (s.reg 19) →
      (x.tst d q k).ok s2 (kAfter o K) := fun {d q w k s2} hd hr ht =>
    h.tst (fun v hv hk => ⟨kAfter_of hk (by rw [hd]; simpa using hv), by rw [hr]; simp [S.set, upd, hv]⟩)
      (by rw [hr]; simpa [S.set, upd] using ht)
  have keep : ∀ {s2 : S}, defs o = [] → s2.reg = s.reg → ∀ i, Fs.ok { x with armed := none, idle := i } s2 (kAfter o K) :=
    fun hd hr => h.keep (fun v hk => kAfter_of hk (by rw [hd]; exact List.not_mem_nil)) hr
  cases o <;> first
    | exact Fs.ok_nil
    | (simp only [step, Res.next.injEq] at hst; subst hst
       first
         | exact wr rfl rfl
         | exact keep rfl rfl _
         | exact tst rfl rfl rfl
         | exact tst rfl rfl (fun e => by rw [e]; rfl)
         | skip)
  case cmp a b => exact keep (s2 := outS _ _) rfl rfl x.idle
  case test a b => exact keep (s2 := outS _ _) rfl rfl x.idle
  case testImm a b => exact keep (s2 := outS _ _) rfl rfl x.idle
  case cmpImm a i =>
    refine ⟨(keep rfl rfl x.idle).fact, (keep rfl rfl x.idle).test, fun o k c e hc he h1 h2 => ?_⟩
    simp only [nextFs] at e
    split at e
    · rename_i t o' k' ht
      by_cases hi : a = t ∧ (if k' = .tagged then i = 18 else sx32 i ≠ 0)
      · rw [ite_eq_left hi] at e
        cases e
        obtain ⟨rfl, hi⟩ := hi
        cases hc
        have k1 := kAfter_of (K := K) (o := .cmpImm a i) h1 List.not_mem_nil
        have k2 := kAfter_of (K := K) (o := .cmpImm a i) h2 List.not_mem_nil
        have T := h.test _ _ _ ht (hu _ (by simp [uses])) k1 k2
        rw [cmp_eq he] at T
        exact T.holds hi
      · rw [ite_eq_right hi] at e; cases e
    · cases e

theorem opt_op {lab : Nat → Bool} {pc : Nat} {r : List Ins} {o : Op} (h : x.ok s K) (hu : ∀ v ∈ uses o, K v = false) :
    optIns lab pc x r (.op o) = .op o ∨ ∃ k, optIns lab pc x r (.op o) = .var k o ∧ o.marked = false ∧ o.varOk k s := by
  cases o <;> first
    | exact .inl rfl
    | (have ab := h.about (hu _ (.head _)) (hu 19 (by simp [uses]))
       simp only [optIns]
       split
       · exact .inl rfl
       · exact .inr ⟨_, rfl, rfl, ab⟩)

theorem next_idle {lab : Nat → Bool} {pc : Nat} {r : List Ins} {i : Ins} {d : Nat} (h : loadOf i = some d) :
    (nextFs lab pc x r i).idle = x.idle := by
  have w : ∀ d, (x.wr d).idle = x.idle := fun d => by unfold Fs.wr; split <;> rfl
  unfold loadOf at h
  split at h <;> first | (cases h; done) | (simp only [nextFs]; done) | (simp only [nextFs]; exact w _)

theorem next_none {lab : Nat → Bool} {pc : Nat} {r : List Ins} {i : Ins} (h : x.idle = none) (hi : ∀ v, i ≠ .fr (.push v)) :
    (nextFs lab pc x r i).idle = none := by
  have w : ∀ d, (x.wr d).idle = none := fun d => by unfold Fs.wr; split <;> exact h
  have t : ∀ d s k, (x.tst d s k).idle = none := fun d s k => by unfold Fs.tst; split <;> exact w d
  unfold nextFs
  split <;> first | exact absurd rfl (hi _) | exact w _ | exact t _ _ _ | exact h | rfl

theorem opt_fn {P : Prog} {f : Nat} {F : Fn} (h : P.fn f = some F) : (optP P).fn f = some ⟨F.n, optB F.body⟩ := by
  show (P.fn f).map _ = _; rw [h]; rfl

/-- **What the translator leaves out changes no run.** -/
theorem opt_runs {E : Env} {P : Prog} {gc : Bool} {f pc z : Nat} {A : Act} {K : Nat → Bool} {R : Ends}
    (h : Runs E P gc f pc z A K R) : ∀ {F x A'}, P.fn f = some F → At F pc x → Side2 F pc x A A' K →
      Runs E (optP P) gc f pc z A' K R := by
  -- a callee's run, from its start
  have start : ∀ {g z B K R}, Runs E P gc g 0 z B K R → (∀ {F x A'}, P.fn g = some F → At F 0 x → Side2 F 0 x B A' K →
      Runs E (optP P) gc g 0 z A' K R) → Runs E (optP P) gc g 0 z B K R := fun h ih => by
    obtain ⟨G, hG, -⟩ := h.fits; exact ih hG (At.zero G) .nil
  induction h with
  | @op f pc z A K R F0 o s' hf hfit hi hbr hc hq hst _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨a, b⟩ := hA.step hi
    have nx := next_op (lab := labOf F0) (pc := pc) (r := F0.body.drop (pc + 1)) hR.ok hc.uses hst
    have hid := hR.idle
    split at hid
    · rename_i hx
      subst hid
      have IH := ih hf b ⟨nx.at, by rw [next_none (at_idle hx) (by simp)]⟩
      rcases opt_op (lab := labOf F0) (pc := pc) (r := F0.body.drop (pc + 1)) hR.ok hc.uses with e | ⟨k, e, hm, hv⟩
      · exact .op (opt_fn hf) hfit (a.trans (congrArg _ e)) hbr hc hq hst IH
      · have : outS o s' = s' := by unfold outS; rw [hm]; rfl
        rw [this] at IH
        exact .var (opt_fn hf) hfit (a.trans (congrArg _ e)) hv hc hst IH
    · rename_i v hx
      obtain ⟨k, rest, ok, hv, est, rfl⟩ := hid
      rw [drop_cons hi] at ok
      obtain ⟨hl, d, k', hd, hs, hdv, ok'⟩ := idle_load ok (by simp)
      have ex : x.at (labOf F0) pc = x := by unfold Fs.at; rw [hl]; rfl
      have hv16 : kAfter o K v = K v ∧ s'.reg v = A.s.reg v ∧ optIns (labOf F0) pc (x.at (labOf F0) pc) (F0.body.drop (pc + 1)) (.op o) = .op o ∧ outS o s' = s' ∧ o.asks = none := by
        cases o <;> first
          | (cases hd; done)
          | (cases hd; simp only [step, Res.next.injEq] at hst; subst hst
             refine ⟨?_, ?_, rfl, rfl, rfl⟩
             · simp [kAfter, kdef, defs, kO, clob, hs, Ne.symm hdv]
             · simp [S.set, upd, Ne.symm hdv])
      obtain ⟨e1, e2, e3, e4, e5⟩ := hv16
      refine .op (opt_fn hf) (hR.same.2.2 hfit) (a.trans (congrArg _ e3)) hbr hc (fun _ _ t v h => by rw [e5] at h; cases h) hst (ih hf b ⟨nx.at, ?_⟩)
      rw [next_idle hd, ex, hx]
      exact ⟨k', rest, ok', hv, by rw [est]; unfold known; simp only [e1, e2, e4], rfl⟩
  | @opM f pc z A K R F0 o s' hf hfit hi hgc ho hc hst _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨a, b⟩ := hA.step hi
    have nx0 := next_op (lab := labOf F0) (pc := pc) (r := F0.body.drop (pc + 1)) hR.ok hc.uses hst
    have mk : o.marked = true := by cases o <;> first | rfl | cases ho
    have nx : (nextFs (labOf F0) pc (x.at (labOf F0) pc) (F0.body.drop (pc + 1)) (.op o)).ok (outM o A.s s') (kAfter o K) :=
      ⟨fun r k => by have := nx0.fact r k; unfold outS at this; rwa [mk] at this, fun t o' k => by have := nx0.test t o' k; unfold outS at this; rwa [mk] at this,
        fun _ _ _ _ h => nomatch h⟩
    have hid := hR.idle
    split at hid
    · rename_i hx
      subst hid
      rcases opt_op (lab := labOf F0) (pc := pc) (r := F0.body.drop (pc + 1)) hR.ok hc.uses with e | ⟨k, e, hm, hv⟩
      · exact .opM (opt_fn hf) hfit (a.trans (congrArg _ e)) hgc ho hc hst (ih hf b ⟨nx.at, by rw [next_none (at_idle hx) (by simp)]⟩)
      · rw [mk] at hm; cases hm
    · rename_i v hx
      obtain ⟨k, rest, ok, hv, est, rfl⟩ := hid
      rw [drop_cons hi] at ok
      obtain ⟨hl, d, k', hd, -⟩ := idle_load ok (by simp)
      cases o <;> first | (cases ho; done) | (cases hd; done)
  | @var f pc z A K R F0 k o s' hf hfit hi hv hc hst _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨a, b⟩ := hA.step hi
    have nx : (nextFs (labOf F0) pc (x.at (labOf F0) pc) (F0.body.drop (pc + 1)) (.var k o)).ok s' (kAfter o K) := by
      cases o <;> exact Fs.ok_nil
    have hid := hR.idle
    split at hid
    · rename_i hx
      subst hid
      exact .var (opt_fn hf) hfit a hv hc hst (ih hf b ⟨nx.at, by rw [next_none (at_idle hx) (by simp)]⟩)
    · rename_i v hx
      obtain ⟨k0, rest, ok, hv', est, rfl⟩ := hid
      rw [drop_cons hi] at ok
      obtain ⟨hl, d, k', hd, hs, hdv, ok'⟩ := idle_load ok (by simp)
      have ex : x.at (labOf F0) pc = x := by unfold Fs.at; rw [hl]; rfl
      have hv16 : kAfter o K v = K v ∧ s'.reg v = A.s.reg v := by
        cases o <;> first
          | (cases hd; done)
          | (cases hd; simp only [step, Res.next.injEq] at hst; subst hst
             refine ⟨?_, ?_⟩
             · simp [kAfter, kdef, defs, kO, clob, hs, Ne.symm hdv]
             · simp [S.set, upd, Ne.symm hdv])
      obtain ⟨e1, e2⟩ := hv16
      refine .var (opt_fn hf) (hR.same.2.2 hfit) a hv hc hst (ih hf b ⟨nx.at, ?_⟩)
      rw [next_idle hd, ex, hx]
      exact ⟨k', rest, ok', hv', by rw [est]; unfold known; simp only [e1, e2], rfl⟩
  | @brNext f pc z A K R F0 o t s' hf hfit hi hbr ho hu hst _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨a, b⟩ := hA.step hi
    have hx : x.idle = none ∧ A' = A := by
      have hid := hR.idle
      split at hid
      · rename_i hx; exact ⟨hx, hid⟩
      · obtain ⟨k0, rest, ok, -⟩ := hid
        rw [drop_cons hi] at ok
        obtain ⟨-, d, k', hd, -⟩ := idle_load ok (by simp)
        cases hd
    obtain ⟨hx, rfl⟩ := hx
    have nx : (nextFs (labOf F0) pc (x.at (labOf F0) pc) (F0.body.drop (pc + 1)) (.br o t)).ok s' (kAfter o K) := by
      have hr : ∀ {c : Option Bool} {s0 : S}, branch s0 c = .next s' → s' = s0 ∧ c = some false := fun {c s0} h => by
        match c, h with
        | some false, h => cases h; exact ⟨rfl, rfl⟩
      have kk : ∀ v, kdef [] K v = false → K v = false := fun v h => kdef0 h
      cases o <;> first
        | exact Fs.ok_nil
        | (obtain ⟨rfl, -⟩ := hr hst
           exact hR.ok.keep (fun v h => kAfter_of h List.not_mem_nil) rfl _)
        | skip
      obtain ⟨rfl, hc⟩ := hr hst
      have kp := hR.ok.keep (K' := kAfter .bne K) (s' := A'.s) (fun v h => kAfter_of h List.not_mem_nil) rfl (x.at (labOf F0) pc).idle
      refine ⟨fun r k e h1 h2 => ?_, kp.test, nofun⟩
      simp only [nextFs] at e
      split at e
      · rename_i o k' ha
        split at e
        · exact kp.fact r k e h1 h2
        · cases e
          obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp hc
          exact hR.ok.armed r k c ha hc (by simpa using he) (kAfter_of h1 List.not_mem_nil) (kAfter_of h2 List.not_mem_nil)
      · exact kp.fact r k e h1 h2
    exact .brNext (opt_fn hf) hfit a hbr ho hu hst (ih hf b ⟨nx.at, by rw [next_none (at_idle hx) (by simp)]⟩)
  | @brJump f pc z A K R F0 o t s' hf hfit hi hbr ho hu hst _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨a, b⟩ := hA.step hi
    have hx : A' = A := by
      have hid := hR.idle
      split at hid
      · exact hid
      · obtain ⟨k0, rest, ok, -⟩ := hid
        rw [drop_cons hi] at ok
        obtain ⟨-, d, k', hd, -⟩ := idle_load ok (by simp)
        cases hd
    subst hx
    exact .brJump (opt_fn hf) hfit a hbr ho hu hst (ih hf (At.lab (lab_br hi)) .nil)
  | @fr f pc z A K R F0 o A1 hf hfit hi hok hu hst _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨a, b⟩ := hA.step hi
    have hid := hR.idle
    split at hid
    · rename_i hx
      subst hid
      by_cases hp : ∃ v, o = .push v ∧ idleAt (labOf F0) v pc (F0.body.drop (pc + 1)) = true
      · -- the push is left out
        obtain ⟨v, rfl, hv⟩ := hp
        have hv0 := hv
        unfold idleAt at hv0
        simp only [Bool.and_eq_true] at hv0
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hv0.1.1
        have hs := phys_some_not_spilled hp
        have eK : kF K A' (.push v) = K := by funext u; simp [kF, hs]
        simp only [stepF, Option.some.injEq] at hst; subst hst
        rw [eK] at ih
        refine .skip (one := false) (opt_fn hf) hfit (a.trans (by simp only [optIns, hv, ↓reduceIte])) (ih hf b ⟨?_, ?_⟩)
        · refine Fs.ok.at ?_
          simp only [nextFs, hv, ↓reduceIte]
          exact hR.ok.keep (fun _ h => h) rfl _
        · simp only [nextFs, hv, ↓reduceIte]
          exact ⟨3, _, hv0.2, hv0.1.1, rfl, rfl⟩
      · have e : optIns (labOf F0) pc (x.at (labOf F0) pc) (F0.body.drop (pc + 1)) (.fr o) = .fr o := by
          cases o <;> first
            | rfl
            | (simp only [optIns, at_idle hx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; done)
            | (simp only [optIns]; split
               · rename_i h; exact absurd ⟨_, rfl, h⟩ hp
               · rfl)
        refine .fr (opt_fn hf) hfit (a.trans (congrArg _ e)) hok hu hst (ih hf b ⟨Fs.ok.at ?_, ?_⟩)
        · cases o <;> try exact Fs.ok_nil
          case push v h1 =>
            have hn : ¬ idleAt (labOf F0) v pc (F0.body.drop (pc + 1)) = true := fun h => hp ⟨v, rfl, h⟩
            simp only [nextFs, hn, Bool.false_eq_true, ↓reduceIte]
            simp only [stepF, Option.some.injEq] at hst; subst hst
            exact hR.ok.keep (fun u h => by simp only [kF, Bool.or_eq_false_iff] at h; exact h.1) rfl _
          case frameAddr d h1 =>
            simp only [stepF, Option.some.injEq] at hst; subst hst
            exact hR.ok.wr fun u _ h => by simp only [kF, Bool.or_eq_false_iff] at h; exact ⟨h.1, rfl⟩
        · have : (nextFs (labOf F0) pc (x.at (labOf F0) pc) (F0.body.drop (pc + 1)) (.fr o)).idle = none := by
            cases o <;> try (refine next_none (at_idle hx) ?_; simp; done)
            case push v h1 =>
              have hn : ¬ idleAt (labOf F0) v pc (F0.body.drop (pc + 1)) = true := fun h => hp ⟨v, rfl, h⟩
              simp only [nextFs, hn, Bool.false_eq_true, ↓reduceIte]; exact at_idle hx
          rw [this]
    · rename_i v hx
      obtain ⟨k0, rest, ok, hv', est, rfl⟩ := hid
      rw [drop_cons hi] at ok
      have hs : spilled v = false := by
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hv'; exact phys_some_not_spilled hp
      by_cases hp : ∃ d, o = .pop d
      · -- the pop is left out
        obtain ⟨d, rfl⟩ := hp
        obtain ⟨hl, rfl⟩ := idle_pop ok
        have ex : x.at (labOf F0) pc = x := by unfold Fs.at; rw [hl]; rfl
        have hA1 : A1 = { A with stack := rest } ∧ kF K A (.pop d) = K := by
          simp only [stepF, est, known] at hst
          by_cases hK : K d = true
          · simp only [hK, ↓reduceIte, Option.some.injEq] at hst
            refine ⟨hst.symm, funext fun u => ?_⟩
            simp only [kF, est, known, hK, ↓reduceIte, hs, Bool.false_and, Bool.or_false, List.head?_cons, beq_self_eq_true, Bool.true_and]
            by_cases hu : u = d
            · subst hu; simp [hK]
            · rw [show (u != d) = true from bne_iff_ne.mpr hu, show (u == d) = false from beq_false_of_ne hu, Bool.and_true, Bool.or_false]
          · have hK : K d = false := by simpa using hK
            simp only [hK, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst
            refine ⟨by rw [← hst]; unfold Act.set S.set; simp only [show upd A.s.reg d (A.s.reg d) = A.s.reg from funext fun u => by unfold upd; split <;> simp_all], funext fun u => ?_⟩
            simp only [kF, est, known, hK, Bool.false_eq_true, ↓reduceIte, hs, Bool.false_and, Bool.or_false, List.head?_cons]
            by_cases hu : u = d
            · subst hu; simp [hK]
            · simp [hu]
        obtain ⟨rfl, eK⟩ := hA1
        rw [eK] at ih
        exact .skip (one := false) (opt_fn hf) (hR.same.2.2 hfit) (a.trans (by simp only [optIns, ex, hx, Option.isSome_some, ↓reduceIte])) (ih hf b .nil)
      · obtain ⟨hl, d, k', hd, hsd, hdv, ok'⟩ := idle_load ok (fun d e => hp ⟨d, by cases e; rfl⟩)
        have ex : x.at (labOf F0) pc = x := by unfold Fs.at; rw [hl]; rfl
        have hn := next_idle (lab := labOf F0) (pc := pc) (r := F0.body.drop (pc + 1)) (x := x.at (labOf F0) pc) hd
        rw [ex, hx] at hn
        cases o <;> first | (cases hd; done) | skip
        · cases hd
          simp only [stepF] at hst
          split at hst
          · rename_i i hin
            obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hst
            refine .fr (opt_fn hf) (hR.same.2.2 hfit) a hok hu (A' := Act.set { A with stack := rest } d w)
              (by simp only [stepF, hin, ↓reduceIte, hw]; rfl) (ih hf b ⟨Fs.ok_nil.at, ?_⟩)
            rw [ex, hn]
            refine ⟨k', rest, ok', hv', ?_, rfl⟩
            show A.stack = _
            rw [est]; simp [known, kF, hsd, Act.set, S.set, upd, Ne.symm hdv]
          · cases hst
        · cases hd
          simp only [stepF, Option.some.injEq] at hst; subst hst
          refine .fr (opt_fn hf) (hR.same.2.2 hfit) a hok hu rfl (ih hf b ⟨Fs.ok.at ?_, ?_⟩)
          · exact hR.ok.wr fun u _ h => by simp only [kF, Bool.or_eq_false_iff] at h; exact ⟨h.1, rfl⟩
          · rw [ex, hn]
            refine ⟨k', rest, ok', hv', ?_, rfl⟩
            rw [est]; simp [known, kF, Ne.symm hdv]
  | call hf hfit hi h1 _ ih1 ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .call (opt_fn hf) hfit a (start h1 ih1) (ih hf b .nil)
  | callInd hf hfit hi a1 a2 a3 h1 _ ih1 ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .callInd (opt_fn hf) hfit a a1 a2 a3 (start h1 ih1) (ih hf b .nil)
  | callT hf hfit hi h1 ih1 =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .callT (opt_fn hf) hfit a (start h1 ih1)
  | callIndT hf hfit hi a1 a2 a3 h1 ih1 =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .callIndT (opt_fn hf) hfit a a1 a2 a3 (start h1 ih1)
  | callG hf hfit hi h1 _ ih1 ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .callG (opt_fn hf) hfit a (start h1 ih1) (ih hf b .nil)
  | callIndG hf hfit hi a1 a2 a3 h1 _ ih1 ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .callIndG (opt_fn hf) hfit a a1 a2 a3 (start h1 ih1) (ih hf b .nil)
  | callGT hf hfit hi h1 ih1 =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .callGT (opt_fn hf) hfit a (start h1 ih1)
  | callIndGT hf hfit hi a1 a2 a3 h1 ih1 =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .callIndGT (opt_fn hf) hfit a a1 a2 a3 (start h1 ih1)
  | callA hf hfit hi h1 ih1 =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    have := Runs.callA (E := E) (gc := gc) (opt_fn hf) hfit a (start h1 ih1)
    exact this
  | callIndA hf hfit hi a1 a2 a3 h1 ih1 =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    have := Runs.callIndA (E := E) (gc := gc) (opt_fn hf) hfit a a1 a2 a3 (start h1 ih1)
    exact this
  | callX hf hfit hi h1 hq ih1 =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .callX (opt_fn hf) hfit a (start h1 ih1) hq
  | callIndX hf hfit hi a1 a2 a3 h1 hq ih1 =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .callIndX (opt_fn hf) hfit a a1 a2 a3 (start h1 ih1) hq
  | ret hf hfit hi a1 =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .ret (opt_fn hf) hfit a a1
  | tail hf hfit hi a1 h1 ih1 =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .tail (opt_fn hf) hfit a a1 (start h1 ih1)
  | skip hf hfit hi _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .skip (opt_fn hf) hfit a (ih hf b .nil)
  | tls hf hfit hi a1 a2 a3 a4 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .tls (opt_fn hf) hfit a a1 a2 a3 a4 (ih hf b .nil)
  | blk hf hfit hi a1 a2 a3 a4 a5 a6 a7 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .blk (opt_fn hf) hfit a a1 a2 a3 a4 a5 a6 a7 (ih hf b .nil)
  | crypt hf hfit hi a1 a2 a3 a4 a5 a6 a7 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .crypt (opt_fn hf) hfit a a1 a2 a3 a4 a5 a6 a7 (ih hf b .nil)
  | fnAddr hf hfit hi a1 a2 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .fnAddr (opt_fn hf) hfit a a1 a2 (ih hf b .nil)
  | yield hf hfit hi a1 a2 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .yield (opt_fn hf) hfit a a1 a2 (ih hf b .nil)
  | chk hf hfit hi a1 a2 a3 a4 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .chk (opt_fn hf) hfit a a1 a2 a3 a4 (ih hf b .nil)
  | setCenv hf hfit hi a1 a2 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .setCenv (opt_fn hf) hfit a a1 a2 (ih hf b .nil)
  | getCenv hf hfit hi a1 a2 a3 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .getCenv (opt_fn hf) hfit a a1 a2 a3 (ih hf b .nil)
  | copyArgs hf hfit hi a1 a2 a3 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .copyArgs (opt_fn hf) hfit a a1 a2 a3 (ih hf b .nil)
  | saveCtx hf hfit hi a1 a2 a3 a4 a5 a6 a7 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .saveCtx (opt_fn hf) hfit a a1 a2 a3 a4 a5 a6 a7 (ih hf b .nil)
  | sys hf hfit hi a1 a2 a3 a4 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .sys (opt_fn hf) hfit a a1 a2 a3 a4 (ih hf b .nil)
  | serial hf hfit hi a1 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .serial (opt_fn hf) hfit a a1 (ih hf b .nil)
  | trap hf hfit hi a1 a2 a3 a4 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .trap (opt_fn hf) hfit a a1 a2 a3 a4 (ih hf b .nil)
  | cpu hf hfit hi a1 a2 a3 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .cpu (opt_fn hf) hfit a a1 a2 a3 (ih hf b .nil)
  | clone hf hfit hi a1 a2 a3 a4 a5 a6 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .clone (opt_fn hf) hfit a a1 a2 a3 a4 a5 a6 (ih hf b .nil)
  | signals hf hfit hi a1 a2 a3 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .signals (opt_fn hf) hfit a a1 a2 a3 (ih hf b .nil)
  | fpM hf hfit hi a1 a2 a3 a4 a5 a6 a7 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .fpM (opt_fn hf) hfit a a1 a2 a3 a4 a5 a6 a7 (ih hf b .nil)
  | fp hf hfit hi a1 a2 a3 a4 a5 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .fp (opt_fn hf) hfit a a1 a2 a3 a4 a5 (ih hf b .nil)
  | setjmp hf hfit hi a1 a2 _ hn ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .setjmp (opt_fn hf) hfit a a1 a2 (ih hf b .nil) hn
  | caught hf hfit hi a1 a2 _ a3 _ ih1 ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .caught (opt_fn hf) hfit a a1 a2 (ih1 hf b .nil) a3 (ih hf b .nil)
  | caughtG hf hfit hi a1 a2 _ a3 _ ih1 ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .caughtG (opt_fn hf) hfit a a1 a2 (ih1 hf b .nil) a3 (ih hf b .nil)
  | clearH hf hfit hi a1 a2 _ e ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .clearH (opt_fn hf) hfit a a1 a2 (ih hf b .nil) e
  | restoreCtx hf hfit hi a1 a2 a3 a4 a5 =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    have := Runs.restoreCtx (E := E) (P := optP P) (gc := gc) (opt_fn hf) hfit a a1 a2 a3 a4 a5
    exact this
  | restoreOff hf hfit hi a1 a2 a3 a4 =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .restoreOff (opt_fn hf) hfit a a1 a2 a3 a4
  | longjmp hf hfit hi a1 a2 =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .longjmp (opt_fn hf) hfit a a1 a2
  | sysX hf hfit hi a1 a2 a3 =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .sysX (opt_fn hf) hfit a a1 a2 a3
  | sysOff hf hfit hi a1 a2 a3 a4 a5 =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .sysOff (opt_fn hf) hfit a a1 a2 a3 a4 a5
  | stop hf hfit hi =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .stop (opt_fn hf) hfit a
  | @gcEnd f pc z A K F0 o s' hf hfit hi ho hu hst =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨a, b⟩ := hA.step hi
    have hx : A' = A := by
      have hid := hR.idle
      split at hid
      · exact hid
      · obtain ⟨k0, rest, ok, -⟩ := hid
        rw [drop_cons hi] at ok
        obtain ⟨-, d, k', hd, -⟩ := idle_load ok (by simp)
        cases o <;> first | (cases hd; done) | (cases hd; cases hst)
    subst hx
    have e : optIns (labOf F0) pc (x.at (labOf F0) pc) (F0.body.drop (pc + 1)) (.op o) = .op o := by
      cases o <;> first | rfl | (simp only [step, branch] at hst; (try split at hst) <;> cases hst)
    exact .gcEnd (opt_fn hf) hfit (a.trans (congrArg _ e)) ho hu hst
  | @gcOff f pc z A K F0 o s' hf hfit hi ho hu hst a1 a2 =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨a, b⟩ := hA.step hi
    have hx : A' = A := by
      have hid := hR.idle
      split at hid
      · exact hid
      · obtain ⟨k0, rest, ok, -⟩ := hid
        rw [drop_cons hi] at ok
        obtain ⟨-, d, k', hd, -⟩ := idle_load ok (by simp)
        cases o <;> first | (cases hd; done) | (cases hd; cases hst)
    subst hx
    have e : optIns (labOf F0) pc (x.at (labOf F0) pc) (F0.body.drop (pc + 1)) (.op o) = .op o := by
      cases o <;> first | rfl | (simp only [step, branch] at hst; (try split at hst) <;> cases hst)
    exact .gcOff (F := ⟨F0.n, optB F0.body⟩) (opt_fn hf) hfit (a.trans (congrArg _ e)) ho hu hst a1 a2
  | @gcGo f pc z A K R F0 o s' s2 hf hfit hi ho hu hst sw hst2 _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨a, b⟩ := hA.step hi
    have hx : A' = A := by
      have hid := hR.idle
      split at hid
      · exact hid
      · obtain ⟨k0, rest, ok, -⟩ := hid
        rw [drop_cons hi] at ok
        obtain ⟨-, d, k', hd, -⟩ := idle_load ok (by simp)
        cases o <;> first | (cases hd; done) | (cases hd; cases hst)
    subst hx
    have e : optIns (labOf F0) pc (x.at (labOf F0) pc) (F0.body.drop (pc + 1)) (.op o) = .op o := by
      cases o <;> first | rfl | (simp only [step, branch] at hst; (try split at hst) <;> cases hst)
    have e2 : nextFs (labOf F0) pc (x.at (labOf F0) pc) (F0.body.drop (pc + 1)) (.op o) = {} := by
      cases o <;> first | rfl | (simp only [step, branch] at hst; (try split at hst) <;> cases hst)
    rw [e2] at b
    exact .gcGo (F := ⟨F0.n, optB F0.body⟩) (opt_fn hf) hfit (a.trans (congrArg _ e)) ho hu hst sw hst2 (ih hf b .nil)
  | still hf hfit al _ ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    exact .still (opt_fn hf) (hR.same.2.2 hfit) al (ih hf hA hR)
  | exit hf hfit hi a1 =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨rfl, a, b⟩ := hR.plain hA hi rfl
    exact .exit (opt_fn hf) hfit a a1
  | resume hf hfit _ a1 a2 hi a3 a4 a5 a6 a7 _ a8 ih1 ih =>
    intro F x A' hF hA hR
    rw [hf] at hF; cases hF
    obtain ⟨e1, e2, e3⟩ := hR.same
    obtain ⟨a, b⟩ := At.plain hi rfl
    exact .resume (opt_fn hf) (e3 hfit) (ih1 hf hA hR) (e1 ▸ a1) (e2 ▸ a2) a a3 a4 a5 a6 a7 (ih hf b .nil) (e1 ▸ a8)

/-- The same from a function's entry. -/
theorem Runs.opt {E : Env} {P : Prog} {gc : Bool} {f z : Nat} {A : Act} {K : Nat → Bool} {R : Ends}
    (h : Runs E P gc f 0 z A K R) : Runs E (optP P) gc f 0 z A K R := by
  obtain ⟨F, hF, -⟩ := h.fits
  exact opt_runs h hF (At.zero F) .nil

end Mvmproof
