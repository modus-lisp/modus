import A64proof.Proofs.Homes

/-!
# The induction: every run of `P` is one of `P'`

(`Homes.lean` says what `P'` is.)  One case for each rule of `Runs`.
-/

namespace A64proof
open Mvmproof

variable {hs : Nat → List (Nat × Nat)} {C : Nat → Nat → Cache} {P P' : Prog} {E : Env}

/-- The other program's function and its instruction. -/
theorem HomesOk.at (h : HomesOk hs C P P') {f pc : Nat} {F : Fn} {i : Ins} (hf : P.fn f = some F) (hi : F.body[pc]? = some i) :
    ∃ b i', P'.fn f = some ⟨F.n, b⟩ ∧ b[pc]? = some i' ∧ IRel (hs f) (C f pc) i i' := by
  obtain ⟨⟨n, b⟩, a, e, c⟩ := h.fn f F hf
  obtain ⟨i', x, y⟩ := c pc i hi
  subst e; exact ⟨b, i', a, x, y⟩

theorem Rel.eqOf {h : List (Nat × Nat)} (e : h = []) {B B' : Act} {K K' : Nat → Bool} (hR : Rel h B K B' K') : B' = B ∧ K' = K := by subst e; exact hR.eq

theorem J.go {h : List (Nat × Nat)} {C0 C1 C2 : Cache} {B B1 : Act} {K K1 : Nat → Bool} (hJ : J h C0 B K) (f : CInv C0 B K → CInv C1 B1 K1) (s : h ≠ [] → ∀ e ∈ C2, e ∈ C1) : J h C2 B1 K1 := by
  by_cases e : h = []
  · exact .inl e
  · exact .inr ((f (hJ.resolve_left e)).sub (s e))

theorem J.nil {h : List (Nat × Nat)} {C : Cache} {B : Act} {K : Nat → Bool} (s : h ≠ [] → C = []) : J h C B K := by
  by_cases e : h = []
  · exact .inl e
  · exact .inr (by rw [s e]; exact .nil)

theorem act_s {H : Nat → Bool} {r : Nat → UInt64} {sl : Nat → Option UInt64} {B : Act} {X Y : S} (e : X = ov H r Y) : { ovB H r sl B with s := X } = ovB H r sl { B with s := Y } := by
  rw [e]; rfl

theorem thru_ov {P P' : Prog} {t w : UInt64} {M N : Nat → UInt8} {g : Nat} (hp : P'.ptr = P.ptr) (ht : P'.thk = P.thk) (h : Thru E P t M w g N) : Thru E P' t M w g N := by
  induction h with
  | fn h => exact .fn (by rw [hp]; exact h)
  | hit h a b c _ ih => exact .hit (by rw [ht]; exact h) a b c ih
  | miss h a b => exact .miss (by rw [ht]; exact h) a b

theorem withM_ov {H : Nat → Bool} {r : Nat → UInt64} {sl : Nat → Option UInt64} {B : Act} {N : Nat → UInt8} : (ovB H r sl B).withM N = ovB H r sl (B.withM N) := rfl

theorem red_ov {P P' : Prog} {H : Nat → Bool} {r : Nat → UInt64} {t : UInt64} {s : S} {g0 g : Nat} {N : Nat → UInt8} (hp : P'.ptr = P.ptr) (ht : P'.thk = P.thk) (hd : P'.pad = P.pad)
    (h : Red E P t s g0 g N) : Red E P' t (ov H r s) g0 g N := by
  obtain ⟨c, h1, h2, h3⟩ := h; exact ⟨c, by rw [hd]; exact h1, h2, thru_ov hp ht h3⟩

theorem calls_ov {H : Nat → Bool} {r : Nat → UInt64} {t : UInt64} {s : S} {ce : Callee} {g : Nat} {N : Nat → UInt8} (hp : P'.ptr = P.ptr) (ht : P'.thk = P.thk) (hd : P'.pad = P.pad) (h : Calls E P t s ce g N) : Calls E P' t (ov H r s) ce g N := by
  cases ce with
  | fn _ => exact h.imp (fun h => ⟨by rw [hd]; exact h.1, h.2⟩) (red_ov hp ht hd)
  | cell a => exact ⟨h.1, thru_ov hp ht h.2⟩

/-- A run that ends with a state of the caller's. -/
theorem RE.ret {h : List (Nat × Nat)} {s : S} {K : Nat → Bool} {w : List Ev} {gs : List Nat} {R' : End} (hR : RE h (.ret s K w gs) R') : ∃ s' K', R' = .ret s' K' w gs ∧ Alike s K s' K' := by
  cases R' <;> first | cases hR; done | (obtain ⟨a, rfl, rfl⟩ := hR; exact ⟨_, _, rfl, a⟩)
theorem RE.thr {h : List (Nat × Nat)} {d : Nat} {s : S} {Kt KB : Nat → Bool} {B : Act} {w : List Ev} {gs : List Nat} {R' : End} (hR : RE h (.thr d s Kt B KB w gs) R') :
    ∃ B' KB', R' = .thr d s Kt B' KB' w gs ∧ Rel h B KB B' KB' := by
  cases R' <;> first | cases hR; done | (obtain ⟨rfl, rfl, rfl, rfl, rfl, a⟩ := hR; exact ⟨_, _, rfl, a⟩)
theorem RE.away {h : List (Nat × Nat)} {a : Ans} {M : Nat → UInt8} {KB : Nat → Bool} {B : Act} {w : List Ev} {gs : List Nat} {R' : End} (hR : RE h (.away a M B KB w gs) R') :
    ∃ B' KB', R' = .away a M B' KB' w gs ∧ Rel h B KB B' KB' := by
  cases R' <;> first | cases hR; done | (obtain ⟨rfl, rfl, rfl, rfl, a⟩ := hR; exact ⟨_, _, rfl, a⟩)

theorem kX_at {o : XOp} {K K' : Nat → Bool} {v : Nat} (h : K' v = K v) : kX o K' v = kX o K v := by
  unfold kX; cases o.dst with
  | none => exact h
  | some d => exact kill_at h
theorem kX_off {l : List (Nat × Nat)} {o : XOp} {K : Nat → Bool} {v : Nat} (ho : okHs l) (hd : ∀ d, o.dst = some d → HV l d = false) (hv : HV l v = true) : kX o K v = K v := by
  unfold kX; cases e : o.dst with
  | none => rfl
  | some d => exact kill_off ho (hd d e) hv
theorem kFp_at {o : FpOp} {K K' : Nat → Bool} {v : Nat} (h : K' v = K v) : kFp o K' v = kFp o K v := by
  unfold kFp; cases dstF o with
  | none => exact h
  | some d => exact kill_at h
theorem kFp_off {l : List (Nat × Nat)} {o : FpOp} {K : Nat → Bool} {v : Nat} (ho : okHs l) (hd : ∀ d, dstF o = some d → HV l d = false) (hv : HV l v = true) : kFp o K v = K v := by
  unfold kFp; cases e : dstF o with
  | none => rfl
  | some d => exact kill_off ho (hd d e) hv
theorem gen_regs {o : XOp} {k : Gen} {d a b : Nat} (h : o.gen = some (k, d, a, b)) : a ∈ o.uses ∧ b ∈ o.uses ∧ o.dst = some d := by
  cases o <;> simp only [XOp.gen, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨-, rfl, rfl, rfl⟩ := h; simp [XOp.uses, XOp.dst]

theorem stepFpA_slot {B B2 : Act} {o : FpOp} (h : stepFpA B o = some B2) : B2.slot = B.slot := by
  cases o <;> simp only [stepFpA, Option.map_eq_some_iff] at h
  all_goals (repeat' split at h)
  all_goals first
    | (cases h; done)
    | (cases h; rfl)
    | (obtain ⟨_, _, rfl⟩ := h; rfl)

theorem stepBox_slot {B B2 : Act} {o : BOp} (h : stepB B o = some B2) : B2.slot = B.slot := by
  unfold stepB at h; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

theorem stepBoxM_slot {g : Nat → UInt8} {B B2 : Act} {o : BOp} (h : stepBM g B o = some B2) : B2.slot = B.slot := by
  unfold stepBM at h; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

theorem stepLane_slot {B B2 : Act} {o : LaneOp} (h : stepLane B o = some B2) : B2.slot = B.slot := by
  cases o <;> simp only [stepLane, Option.map_eq_some_iff] at h
  all_goals first
    | (cases h; rfl)
    | (obtain ⟨_, _, rfl⟩ := h; rfl)

theorem late_ov {P P' : Prog} {H : Nat → Bool} {r : Nat → UInt64} {t : UInt64} {s : S} {K K' : Nat → Bool} {i : Ins} {g : Nat} {N : Nat → UInt8} (hp : P'.ptr = P.ptr) (ht : P'.thk = P.thk) (hd : P'.pad = P.pad) (hk : ∀ v, H v = false → K' v = K v)
    (hq : ∀ q, i = .callInd q → H q = false) (h : Late E P t s K i g N) : Late E P' t (ov H r s) K' i g N := by
  cases i with
  | callInd q => exact ⟨h.1, (hk q (hq q rfl)).trans h.2.1, by rw [ov_reg (hq q rfl)]; exact thru_ov hp ht h.2.2⟩
  | callC a => exact ⟨h.1, thru_ov hp ht h.2⟩
  | call _ => exact red_ov hp ht hd h
  | _ => exact h.elim

/-- What the one has the other has, too, a slot's word maybe in the slot's register. -/
theorem Held.rel {hs : List (Nat × Nat)} (ho : okHs hs) {B B' : Act} {K K' : Nat → Bool} (hR : Rel hs B K B' K') {n : Nat} {call : Bool} {x : UInt64} (h : Held n K B call false x) :
    ∃ h, Held n K' B' call h x := by
  obtain ⟨r, sl, rfl, h1, h2, h3⟩ := hR
  rcases h with ⟨i, hi, e⟩ | e | e | e | ⟨v, k1, k2, k3, k4, k5, k6, k7⟩
  · cases hl : hs.lookup i with
    | none => exact ⟨false, .inl ⟨i, hi, (h2 i hl).trans e⟩⟩
    | some q =>
      obtain ⟨a, b⟩ := h3 i q x hl e
      have hv := HV_lookup hl
      have := HV_range ho hv
      exact ⟨true, .inr (.inr (.inr (.inr ⟨q, by unfold okReg; omega, by omega, by omega, a, (ov_home hv).trans b, fun _ => by omega, fun _ => rfl⟩)))⟩
  · exact ⟨false, .inr (.inl e)⟩
  · exact ⟨false, .inr (.inr (.inl e))⟩
  · exact ⟨false, .inr (.inr (.inr (.inl e)))⟩
  · have hv : HV hs v = false := by
      cases c : HV hs v with
      | false => rfl
      | true => exact absurd (k7 (HV_range ho c)) (by decide)
    exact ⟨false, .inr (.inr (.inr (.inr ⟨v, k1, k2, k3, (h1 v hv).trans k4, (ov_reg hv).trans k5, k6, k7⟩)))⟩

theorem RE.under {hs hs' : List (Nat × Nat)} {R R' : End} (h : RE hs' R R') (ho : okHs hs) {B B' : Act} {K K' : Nat → Bool} (hR : Rel hs B K B' K') {gc : Nat → Gc} {n : Nat} :
    RE hs' (R.under gc n K B) (R'.under gc n K' B') := by
  cases R <;> cases R' <;> first | exact h | (cases h; done) | skip
  obtain ⟨a, b, rfl, d⟩ := h
  refine ⟨a, b, rfl, fun x hx => ?_⟩
  rcases hx with hx | hx
  · obtain ⟨h, y⟩ := d x hx; exact ⟨h, .inl y⟩
  · obtain ⟨h, y⟩ := Held.rel ho (Rel.mvs ho _ hR) hx; exact ⟨h, .inr y⟩

theorem runs_homes (H : HomesOk hs C P P') {f pc z : Nat} {B : Act} {K : Nat → Bool} {R : End} (h : Runs E P f pc z B K R) :
    J (hs f) (C f pc) B K → ∀ B' K', Rel (hs f) B K B' K' → ∃ R', Runs E P' f pc z B' K' R' ∧ RE (hs f) R R' := by
  induction h with
  | @op f pc z B K R F o s2 hf hfit hi hc hst hL _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨q1, q2⟩ := q
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have ho := H.ok f
      have h17 := HV_off ho (v := 17) (by omega); have h18 := HV_off ho (v := 18) (by omega)
      obtain ⟨R', a, c⟩ := ih (hJ.go (fun h => (h.op (.inl hst)).outS) fun hne e he => (Cache.next_op (H.cchN _ _ _ _ hf hne hi e he)).1) _ _ (Rel.step (K1' := kAfter o K') h2 h3 rfl
        (fun x hx => kAfter_at (h1 x hx)) fun x hx => kAfter_off ho q2 hx)
      refine ⟨R', .op (s' := ov (HV (hs f)) r s2) hf' hfit hi' (can_ov hc q1 (fun v hv => h1 v (q1 v hv)) h17 h18) ((step_ov q1 q2).trans (by rw [hst]; rfl))
        (by rw [show pairOf (ovB (HV (hs f)) r sl B).s.reg o = _ from pairOf_ov q1]; exact hL) ?_, c⟩
      exact (congrArg (fun b => Runs E P' f (pc + 1) z b _ R') (act_s (B := B) (sl := sl) (outS_ov q1 h17))).mpr a
  | @opM f pc z B K R F o s2 hf hfit hi hin hO hc hst _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨q1, q2⟩ := q
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have ho := H.ok f
      have h17 := HV_off ho (v := 17) (by omega); have h18 := HV_off ho (v := 18) (by omega)
      have e17 : (ovB (HV (hs f)) r sl B).s.reg 17 = B.s.reg 17 := ov_reg h17
      obtain ⟨R', a, c⟩ := ih (hJ.go (fun h => (h.op (.inl hst)).outM) fun hne e he => (Cache.next_op (H.cchN _ _ _ _ hf hne hi e he)).1) _ _ (Rel.step (K1' := kAfter o K') h2 h3 rfl
        (fun x hx => kAfter_at (h1 x hx)) fun x hx => kAfter_off ho q2 hx)
      refine ⟨R', .opM (s' := ov (HV (hs f)) r s2) hf' hfit hi' hin (by rw [e17]; exact hO) (by rw [e17]; exact can_ov hc q1 (fun v hv => h1 v (q1 v hv)) h17 h18)
        ((step_ov q1 q2).trans (by rw [hst]; rfl)) ?_, c⟩
      exact (congrArg (fun b => Runs E P' f (pc + 1) z b _ R') (act_s (B := B) (sl := sl) (outM_ov q1 h17))).mpr a
  | @opR f pc z B K F o p hf hfit hi hb ho hu hp hr =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨q1, q2⟩ := q
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      refine ⟨_, .opR (p := p) hf' hfit hi' hb ho (fun v hv => (h1 v (q1 v hv)).trans (hu v hv)) ((pairOf_ov q1).trans hp) hr, rfl, ?_, rfl⟩
      rw [H.site]; exact Alike.ov (s := { B.s with mem := _ }) (H.ok f) h1
  | @movU f pc z B K R F d s hf hfit hi hd hs hk _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨q1, q2⟩ := q
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have q1 := q1 s (.head _); have q2 := q2 d (.head _)
      obtain ⟨R', a, c⟩ := ih (hJ.go (fun h => h.movU s) fun hne => H.cchN _ _ _ _ hf hne hi) _ _ (Rel.step (K1' := kU K' d) h2 h3 rfl
        (fun x hx => kU_at (h1 x hx)) fun x hx => kU_off (H.ok f) q2 hx)
      exact ⟨R', .movU hf' hfit hi' hd hs ((h1 _ q1).trans hk) a, c⟩
  | @brNext f pc z B K R F o t s2 hf hfit hi hb ho hu hst _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨q1, q2⟩ := q
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      obtain ⟨R', a, c⟩ := ih (hJ.go (fun h => h.op (.inl hst)) fun hne => H.cchN _ _ _ _ hf hne hi) _ _ (Rel.step (K1' := kAfter o K') h2 h3 rfl
        (fun x hx => kAfter_at (h1 x hx)) fun x hx => kAfter_off (H.ok f) q2 hx)
      exact ⟨R', .brNext (s' := ov (HV (hs f)) r s2) hf' hfit hi' hb ho (fun v hv => (h1 v (q1 v hv)).trans (hu v hv)) ((step_ov q1 q2).trans (by rw [hst]; rfl)) a, c⟩
  | @brJump f pc z B K R F o t s2 hf hfit hi hb ho hu hst _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨q1, q2⟩ := q
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      obtain ⟨R', a, c⟩ := ih (J.nil fun hne => H.cchB _ _ _ _ _ hf hne hi (.inl ⟨_, rfl⟩)) _ _ (Rel.step (K1' := kAfter o K') h2 h3 rfl
        (fun x hx => kAfter_at (h1 x hx)) fun x hx => kAfter_off (H.ok f) q2 hx)
      exact ⟨R', .brJump (s' := ov (HV (hs f)) r s2) hf' hfit hi' hb ho (fun v hv => (h1 v (q1 v hv)).trans (hu v hv)) ((step_ov q1 q2).trans (by rw [hst]; rfl)) a, c⟩
  | @bchkOn f pc z B K R F x d v t s2 hf hfit hi hx hxd hk hc hst hoo _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨qx, qd, qa⟩ := q
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have ho := H.ok f
      have q1 : ∀ w ∈ uses (.arrayLen d v), HV (hs f) w = false := fun w hw => by rw [List.mem_singleton.mp hw]; exact qa
      have q2 : ∀ w ∈ defs (.arrayLen d v), HV (hs f) w = false := fun w hw => by rw [List.mem_singleton.mp hw]; exact qd
      obtain ⟨R', a, c⟩ := ih (hJ.go (fun h => h.op (.inl hst)) fun hne => H.cchN _ _ _ _ hf hne hi) _ _ (Rel.step (K1' := kAfter (.arrayLen d v) K') h2 h3 rfl
        (fun x hx => kAfter_at (h1 x hx)) fun x hx => kAfter_off ho q2 hx)
      exact ⟨R', .bchkOn (s' := ov (HV (hs f)) r s2) hf' hfit hi' hx hxd ((h1 x qx).trans hk)
        (can_ov hc q1 (fun v hv => h1 v (q1 v hv)) (HV_off ho (by omega)) (HV_off ho (by omega))) ((step_ov q1 q2).trans (by rw [hst]; rfl))
        (by rw [show (ovB (HV (hs f)) r sl B).s.reg x = _ from ov_reg qx, ov_reg qd]; exact hoo) a, c⟩
  | @bchkBad f pc z B K R F x d v t s2 hf hfit hi hx hxd hk hc hst hoo _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨qx, qd, qa⟩ := q
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have ho := H.ok f
      have q1 : ∀ w ∈ uses (.arrayLen d v), HV (hs f) w = false := fun w hw => by rw [List.mem_singleton.mp hw]; exact qa
      have q2 : ∀ w ∈ defs (.arrayLen d v), HV (hs f) w = false := fun w hw => by rw [List.mem_singleton.mp hw]; exact qd
      obtain ⟨R', a, c⟩ := ih (J.nil fun hne => H.cchB _ _ _ _ _ hf hne hi (.inr (.inl ⟨_, _, _, rfl⟩))) _ _ (Rel.step (K1' := kAfter (.arrayLen d v) K') h2 h3 rfl
        (fun x hx => kAfter_at (h1 x hx)) fun x hx => kAfter_off ho q2 hx)
      exact ⟨R', .bchkBad (s' := ov (HV (hs f)) r s2) hf' hfit hi' hx hxd ((h1 x qx).trans hk)
        (can_ov hc q1 (fun v hv => h1 v (q1 v hv)) (HV_off ho (by omega)) (HV_off ho (by omega))) ((step_ov q1 q2).trans (by rw [hst]; rfl))
        (by rw [show (ovB (HV (hs f)) r sl B).s.reg x = _ from ov_reg qx, ov_reg qd]; exact hoo) a, c⟩
  | @fr f pc z B K R F o B2 hf hfit hi hok hu hst _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      have hJ' := hJ.go (fun h => h.fr hst) fun hne => H.cchN _ _ _ _ hf hne hi
      cases o with
      | push x =>
        obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
        cases hst
        obtain ⟨R', a, c⟩ := ih hJ' _ _ (Rel.step (K1' := K') h2 h3 rfl h1 fun _ _ => rfl)
        refine ⟨R', .fr hf' hfit hi' hok (fun _ h => nomatch h) rfl ?_, c⟩
        rw [show known K' (ovB (HV (hs f)) r sl B).s x = _ from known_ov q (h1 _ q)]; exact a
      | pop d =>
        obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
        obtain ⟨R', a, c⟩ := ih hJ' _ _ (Rel.step (K1' := kF K' (ovB (HV (hs f)) r sl B) (.pop d)) h2 h3 (stepF_pop_slot hst)
          (fun x hx => kPop_at (h1 x hx)) fun x hx => kPop_off (H.ok f) q hx)
        exact ⟨R', .fr hf' hfit hi' hok (fun _ h => nomatch h) (by rw [pop_ov (K := K) q, hst]; rfl) a, c⟩
      | slotRef d i =>
        obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
        obtain ⟨q1, q2⟩ := q
        simp only [stepF] at hst
        split at hst
        · rename_i hn
          cases hsl : B.slot i with
          | none => rw [hsl] at hst; cases hst
          | some w =>
            rw [hsl] at hst; cases hst
            obtain ⟨R', a, c⟩ := ih hJ' _ _ (Rel.step (B1 := B.set d w) (K1' := kill K' d) h2 h3 rfl
              (fun x hx => kill_at (h1 x hx)) fun x hx => kill_off (H.ok f) q1 hx)
            refine ⟨R', .fr (o := .slotRef d i) (B' := ovB (HV (hs f)) r sl (B.set d w)) hf' hfit hi' hok (fun _ h => nomatch h) ?_ a, c⟩
            simp only [stepF, if_pos hn, show (ovB (HV (hs f)) r sl B).slot i = _ from (h2 i q2).trans hsl, Option.map_some]
            unfold Act.set ovB; simp only [ov_set q1]
        · cases hst
      | slotSet i x =>
        obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
        obtain ⟨q1, q2⟩ := q
        simp only [stepF] at hst
        split at hst
        · rename_i hn
          cases hst
          obtain ⟨R', a, c⟩ := ih hJ' _ _ (rel_putN q2 h1 h2 h3)
          refine ⟨R', .fr (o := .slotSet i x) hf' hfit hi' hok (fun _ h => nomatch h) (by simp only [stepF, if_pos hn]; rfl) ?_, c⟩
          rw [show known K' (ovB (HV (hs f)) r sl B).s x = _ from known_ov q1 (h1 _ q1)]; exact a
        · cases hst
      | slotAref d i =>
        obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
        obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
        exact ⟨R', .fr hf' hfit hi' hok hu hst a, c⟩
      | enter np =>
        obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
        obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
        exact ⟨R', .fr hf' hfit hi' hok hu hst a, c⟩
    | @ref d i h v hl qd hv =>
      have hJ' := hJ.go (fun h => h.fr hst) fun hne => H.cchN _ _ _ _ hf hne hi
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      obtain ⟨k1, k2, k3⟩ := rel_ref (H.ok f) h1 h2 h3 hJ hl qd hv hst
      obtain ⟨R', a, c⟩ := ih hJ' _ _ k3
      exact ⟨R', .movH hf' hfit hi' hok k1 k2 (.inl rfl) a, c⟩
    | @set i x h hl qx =>
      have hJ' := hJ.go (fun h => h.fr hst) fun hne => H.cchN _ _ _ _ hf hne hi
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have hh := HV_range (H.ok f) (HV_lookup hl)
      have hor : okReg h := by unfold okReg; omega
      simp only [stepF] at hst
      split at hst
      · cases hst
        have key := rel_put (B := B) (H.ok f) (H.inj f) hl h1 h2 h3
        cases hk : K x with
        | false =>
          have := key.1 (B.s.reg x)
          rw [show known K B.s x = some (B.s.reg x) by simp [known, hk]] at ih hJ'
          obtain ⟨R', a, c⟩ := ih hJ' _ _ this
          refine ⟨R', .movH hf' hfit hi' hor hok ((h1 x qx).trans hk) (.inr rfl) ?_, c⟩
          rw [show (ovB (HV (hs f)) r sl B).s.reg x = _ from ov_reg qx]; exact a
        | true =>
          rw [show known K B.s x = none by simp [known, hk]] at ih hJ'
          obtain ⟨R', a, c⟩ := ih hJ' _ _ key.2
          exact ⟨R', .movHU hf' hfit hi' hor hok ((h1 x qx).trans hk) (.inr rfl) a, c⟩
      · cases hst
    | @enter np =>
      have hJ' := hJ.go (fun h => h.fr hst) fun hne => H.cchN _ _ _ _ hf hne hi
      have hup : B'.up = B.up := by obtain ⟨_, _, rfl, _⟩ := hR; rfl
      have hst' : B'.stack = B.stack := by obtain ⟨_, _, rfl, _⟩ := hR; rfl
      simp only [stepF] at hst
      split at hst
      · rename_i hn
        cases hst
        obtain ⟨R', a, c⟩ := ih hJ' _ _ (rel_enter (H.ok f) (H.inj f) hR (np - 4))
        exact ⟨R', .enterH hf' (by rw [hst']; exact hfit) hi' (H.ok f) (by rw [hup]; exact hn.1) hn.2 a, c⟩
      · cases hst
  | @call f pc z B K R F g s1 K1 w gs hf hfit hi hpd _ _ ih1 ih2 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have ho := H.ok f
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      obtain ⟨s2, K2, rfl, al⟩ := c1.ret
      obtain ⟨R', a, c⟩ := ih2 (hJ.go (fun _ => .nil) fun hne => H.cchN _ _ _ _ hf hne hi) _ _ (Rel.back ho (Rel.mvs ho gs ⟨r, sl, rfl, h1, h2, h3⟩) al)
      exact ⟨R'.afts gs, .call hf' hfit hi' (by rw [H.pad]; exact hpd) (by rw [goIn_ov ho, kIn_ov ho h1]; exact a1) a, c.afts gs⟩
  | @callT f pc z B K F g d s Kt B2 KB w gs hf hfit hi hpd _ ih1 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have ho := H.ok f
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      obtain ⟨B3, K3, rfl, al⟩ := c1.thr
      exact ⟨_, .callT hf' hfit hi' (by rw [H.pad]; exact hpd) (by rw [goIn_ov ho, kIn_ov ho h1]; exact a1), rfl, rfl, rfl, rfl, rfl, Rel.mvs ho gs ⟨r, sl, rfl, h1, h2, h3⟩⟩
  | @callX f pc z B K F g R hf hfit hi hpd _ hov ih1 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have ho := H.ok f
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      obtain ⟨c2, o2⟩ := c1.over (hs' := hs f) hov
      exact ⟨_, .callX hf' hfit hi' (by rw [H.pad]; exact hpd) (by rw [goIn_ov ho, kIn_ov ho h1]; exact a1) o2, c2.under ho ⟨r, sl, rfl, h1, h2, h3⟩⟩
  | @callA f pc z B K F g x M B2 KB w gs hf hfit hi hpd hhd _ ih1 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have ho := H.ok f
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      obtain ⟨B3, K3, rfl, al⟩ := c1.away
      exact ⟨_, .callA hf' hfit hi' (by rw [H.pad]; exact hpd) hhd (by rw [goIn_ov ho, kIn_ov ho h1]; exact a1), rfl, rfl, rfl, rfl, Rel.mvs ho gs ⟨r, sl, rfl, h1, h2, h3⟩⟩
  | @callInd f pc z B K R F i0 g s1 K1 w N gs hf hfit hi hl0 _ _ ih1 ih2 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have ho := H.ok f
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      obtain ⟨s2, K2, rfl, al⟩ := c1.ret
      obtain ⟨R', a, c⟩ := ih2 (hJ.go (fun _ => by rw [hl0.next]; exact .nil) fun hne => H.cchN _ _ _ _ hf hne hi) _ _ (Rel.back ho (Rel.mvs ho gs ⟨r, sl, rfl, h1, h2, h3⟩) al)
      exact ⟨R'.afts gs, .callInd hf' hfit hi' (late_ov H.ptr H.thk H.pad h1 (by rintro _ rfl; exact q) hl0) (by rw [withM_ov, goIn_ov ho, kIn_ov ho h1]; exact a1) a, c.afts gs⟩
    | _ => exact hl0.elim
  | @callIndT f pc z B K F i0 g d s Kt B2 KB w N gs hf hfit hi hl0 _ ih1 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have ho := H.ok f
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      obtain ⟨B3, K3, rfl, al⟩ := c1.thr
      exact ⟨_, .callIndT hf' hfit hi' (late_ov H.ptr H.thk H.pad h1 (by rintro _ rfl; exact q) hl0) (by rw [withM_ov, goIn_ov ho, kIn_ov ho h1]; exact a1), rfl, rfl, rfl, rfl, rfl, Rel.mvs (B := B.withM N) ho gs ⟨r, sl, rfl, h1, h2, h3⟩⟩
    | _ => exact hl0.elim
  | @callIndX f pc z B K F i0 g R N hf hfit hi hl0 _ hov ih1 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have ho := H.ok f
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      obtain ⟨c2, o2⟩ := c1.over (hs' := hs f) hov
      exact ⟨_, .callIndX hf' hfit hi' (late_ov H.ptr H.thk H.pad h1 (by rintro _ rfl; exact q) hl0) (by rw [withM_ov, goIn_ov ho, kIn_ov ho h1]; exact a1) o2, c2.under (B := B.withM N) ho ⟨r, sl, rfl, h1, h2, h3⟩⟩
    | _ => exact hl0.elim
  | @callIndA f pc z B K F i0 g x M B2 KB w N gs hf hfit hi hl0 hhd _ ih1 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have ho := H.ok f
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      obtain ⟨B3, K3, rfl, al⟩ := c1.away
      exact ⟨_, .callIndA hf' hfit hi' (late_ov H.ptr H.thk H.pad h1 (by rintro _ rfl; exact q) hl0) hhd (by rw [withM_ov, goIn_ov ho, kIn_ov ho h1]; exact a1), rfl, rfl, rfl, rfl, Rel.mvs (B := B.withM N) ho gs ⟨r, sl, rfl, h1, h2, h3⟩⟩
    | _ => exact hl0.elim
  | @x f pc z B K R F o hf hfit hi ho hw hu hO hO2 hp _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨q1, q2⟩ := q
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      obtain ⟨R', a, c⟩ := ih (hJ.go (fun h => h.x ho _) fun hne => H.cchN _ _ _ _ hf hne hi) _ _ (Rel.step (K1' := kX o K') h2 h3 rfl
        (fun x hx => kX_at (h1 x hx))
        fun x hx => kX_off (H.ok f) q2 hx)
      refine ⟨R', .x hf' hfit hi' ho hw (fun v hv => (h1 v (q1 v hv)).trans (hu v hv))
        (by rw [show o.span E.fs (ovB (HV (hs f)) r sl B).s = _ from span_ov q1]; exact hO) hO2
        (by rw [show o.pre (ovB (HV (hs f)) r sl B).s = _ from preX_ov q1]; exact hp) ?_, c⟩
      exact (congrArg (fun b => Runs E P' f (pc + 1) z b _ R') (act_s (B := B) (sl := sl) (stepX_ov q1 q2))).mpr a
  | @f f pc z B K R F o B2 hf hfit hi ho hu hO hst _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨q1, q2⟩ := q
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have hsl : B2.slot = B.slot := stepFpA_slot hst
      obtain ⟨R', a, c⟩ := ih (hJ.go (fun h => letI := Loc.of 1 (by decide); h.f hst) fun hne => H.cchN _ _ _ _ hf hne hi) _ _ (Rel.step (K1' := kFp o K') h2 h3 hsl
        (fun x hx => kFp_at (h1 x hx))
        fun x hx => kFp_off (H.ok f) q2 hx)
      exact ⟨R', .f hf' hfit hi' ho (fun v hv => (h1 v (q1 v hv)).trans (hu v hv))
        (by rw [show o.reads (ovB (HV (hs f)) r sl B).s = _ from readsF_ov q1]; exact hO) (by rw [stepFpA_ov q1 q2, hst]; rfl) a, c⟩
  | @b f pc z B K R F o B2 hf hfit hi ho hu hO hH hn hst _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨q1, q2⟩ := q
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have hsl : B2.slot = B.slot := stepBox_slot hst
      have h17 : HV (hs f) 17 = false := HV_off (H.ok f) (by omega)
      obtain ⟨R', a, c⟩ := ih (hJ.go (fun h => letI := Loc.of 1 (by decide); h.b hst) fun hne => H.cchN _ _ _ _ hf hne hi) _ _ (Rel.step (K1' := kB o K') h2 h3 hsl
        (fun x hx => kill_at (h1 x hx)) fun x hx => kill_off (H.ok f) q2 hx)
      exact ⟨R', .b hf' hfit hi' ho (fun v hv => (h1 v (q1 v hv)).trans (hu v hv))
        (by rw [show o.reads (ovB (HV (hs f)) r sl B).s = _ from readsB_ov q1]; exact hO)
        (by rw [show (ovB (HV (hs f)) r sl B).s.reg 17 = _ from ov_reg h17]; exact hH)
        (by rw [show (ovB (HV (hs f)) r sl B).s.reg 17 = _ from ov_reg h17]; exact hn) (by rw [stepBox_ov q1 q2, hst]; rfl) a, c⟩
  | @bM f pc z B K R F o B2 hf hfit hi ho hu hb0 hO hn hst _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨q1, q2⟩ := q
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have hsl : B2.slot = B.slot := stepBoxM_slot hst
      have h17 : HV (hs f) 17 = false := HV_off (H.ok f) (by omega)
      obtain ⟨R', a, c⟩ := ih (hJ.go (fun h => letI := Loc.of 1 (by decide); h.bM hst) fun hne => H.cchN _ _ _ _ hf hne hi) _ _ (Rel.step (K1' := kB o K') h2 h3 hsl
        (fun x hx => kill_at (h1 x hx)) fun x hx => kill_off (H.ok f) q2 hx)
      exact ⟨R', .bM hf' hfit hi' ho (fun v hv => (h1 v (q1 v hv)).trans (hu v hv))
        (by rw [show (ovB (HV (hs f)) r sl B).s.reg 17 = _ from ov_reg h17]; exact hb0)
        (by rw [show o.reads (ovB (HV (hs f)) r sl B).s = _ from readsB_ov q1, show (ovB (HV (hs f)) r sl B).s.reg 17 = _ from ov_reg h17]; exact hO)
        (by rw [show (ovB (HV (hs f)) r sl B).s.reg 17 = _ from ov_reg h17]; exact hn) (by rw [stepBoxM_ov q1 q2, hst]; rfl) a, c⟩
  | @lane f pc z B K R F o B2 hf hfit hi ho hu hO hst _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have hsl : B2.slot = B.slot := stepLane_slot hst
      obtain ⟨R', a, c⟩ := ih (hJ.go (fun h => letI := Loc.of 1 (by decide); h.lane hst) fun hne => H.cchN _ _ _ _ hf hne hi) _ _ (Rel.step (K1' := K') h2 h3 hsl h1 fun _ _ => rfl)
      exact ⟨R', .lane hf' hfit hi' ho (fun v hv => (h1 v (q v hv)).trans (hu v hv))
        (by rw [show o.spans (ovB (HV (hs f)) r sl B).s = _ from spansL_ov q]; exact hO) (by rw [stepLane_ov q, hst]; rfl) a, c⟩
  | @blk f pc z B K R F o hf hfit hi ho hu hfn hw hr hz hL _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have h0 := blk_ov (r := r) (s := B.s) ho q
      have e1 : o.wr (ovB (HV (hs f)) r sl B).s.reg = o.wr B.s.reg := h0.1
      have e2 : o.rd (ovB (HV (hs f)) r sl B).s.reg = o.rd B.s.reg := h0.2.1
      have e3 : o.fine (ovB (HV (hs f)) r sl B).s.reg ↔ o.fine B.s.reg := h0.2.2.1
      have e4 : blkPairs (ovB (HV (hs f)) r sl B).s.reg (ovB (HV (hs f)) r sl B).s.mem o = blkPairs B.s.reg B.s.mem o := h0.2.2.2
      obtain ⟨R', a, c⟩ := ih (hJ.go (fun h => letI := Loc.of 1 (by decide); h.blk ho) fun hne => H.cchN _ _ _ _ hf hne hi) _ _ (Rel.step (K1' := K') h2 h3 rfl h1 fun _ _ => rfl)
      refine ⟨R', .blk hf' hfit hi' ho (fun v hv => (h1 v (q v hv)).trans (hu v hv)) (e3.mpr hfn) ?_ ?_ hz ?_ ?_, c⟩
      · rw [e1]; exact hw
      · rw [e2]; exact hr
      · rw [e4]; exact hL
      · exact (congrArg (fun b => Runs E P' f (pc + 1) z b _ R') (act_s (B := B) (sl := sl) (stepBlk_ov ho q))).mpr a
  | @blkR f pc z B K F o j hf hfit hi ho hu hfn hr hz hj hL hR2 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have h0 := blk_ov (r := r) (s := B.s) ho q
      have e1 : o.wr (ovB (HV (hs f)) r sl B).s.reg = o.wr B.s.reg := h0.1
      have e2 : o.rd (ovB (HV (hs f)) r sl B).s.reg = o.rd B.s.reg := h0.2.1
      have e3 : o.fine (ovB (HV (hs f)) r sl B).s.reg ↔ o.fine B.s.reg := h0.2.2.1
      have e4 : blkPairs (ovB (HV (hs f)) r sl B).s.reg (ovB (HV (hs f)) r sl B).s.mem o = blkPairs B.s.reg B.s.mem o := h0.2.2.2
      refine ⟨_, .blkR (J := j) hf' hfit hi' ho (fun v hv => (h1 v (q v hv)).trans (hu v hv)) (e3.mpr hfn) ?_ hz ?_ ?_ ?_, rfl, ?_, rfl⟩
      · rw [e2]; exact hr
      · rw [e4]; exact hj
      · rw [e4]; exact hL
      · rw [e4]; exact hR2
      · rw [H.site]; exact Alike.ov (s := { B.s with mem := _ }) (H.ok f) h1
  | @setCenv f pc z B K R F x hf hfit hi hx hk _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      obtain ⟨R', a, c⟩ := ih (hJ.go (fun h => (show CInv _ _ _ from h)) fun hne => H.cchN _ _ _ _ hf hne hi) _ _ (Rel.step (K1' := K') h2 h3 rfl h1 fun _ _ => rfl)
      refine ⟨R', .setCenv hf' hfit hi' hx ((h1 _ q).trans hk) ?_, c⟩
      rw [show (ovB (HV (hs f)) r sl B).s.reg x = _ from ov_reg q]; exact a
  | @getCenv f pc z B K R F d w hf hfit hi hd hw _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      obtain ⟨R', a, c⟩ := ih (hJ.go (fun h => h.set) fun hne => H.cchN _ _ _ _ hf hne hi) _ _ (Rel.step (B1 := B.set d w) (K1' := kill K' d) h2 h3 rfl
        (fun x hx => kill_at (h1 x hx)) fun x hx => kill_off (H.ok f) q hx)
      refine ⟨R', .getCenv hf' hfit hi' hd hw ?_, c⟩
      exact (congrArg (fun b => Runs E P' f (pc + 1) z b _ R') (act_s (B := B) (sl := sl) (ov_set q w))).mpr a
  | @cold f pc z B K R F pre ce g post t D B1 K1 s1 K2 B2 K3 w N gs hf hfit hi hfD hl1 hcl _ hl2 hst _ ih1 ih2 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨q1, q2⟩ := q
      have ho := H.ok f
      have hB0 : Rel (hs f) { B with stack := [] } K { B' with stack := [] } K' := by
        obtain ⟨r, sl, rfl, h⟩ := hR; exact ⟨r, sl, rfl, h⟩
      have es' : (B'.mvs E.gc gs).stack = (B.mvs E.gc gs).stack := (Rel.mvs ho gs hR).stack
      have es : B'.stack = B.stack := by obtain ⟨r, sl, rfl, h⟩ := hR; rfl
      obtain ⟨B1', K1', l1, r1⟩ := line_homes ho hl1 q1 _ _ hB0
      obtain ⟨r, sl, e, h1, h2, h3⟩ := r1; subst e
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      obtain ⟨s2, K2', rfl, al⟩ := c1.ret
      obtain ⟨B2', K3', l2, r2⟩ := line_homes ho hl2 q2 _ _ (Rel.back ho (Rel.mvs ho gs ⟨r, sl, rfl, h1, h2, h3⟩) al)
      obtain ⟨r', sl', e, i1, i2, i3⟩ := r2; subst e
      obtain ⟨R', a, c⟩ := ih2 (J.nil fun hne => H.cchB _ _ _ _ _ hf hne hi (.inr (.inr ⟨_, _, _, rfl⟩))) _ _ ⟨r', sl', rfl, i1, i2, i3⟩
      exact ⟨R'.afts gs, .cold hf' (by rw [es]; exact hfit) hi' (by rw [es]; exact hfD) l1 (calls_ov H.ptr H.thk H.pad hcl) (by rw [withM_ov, goIn_ov ho, kIn_ov ho h1, es]; exact a1) l2 hst (by rw [es']; exact a), c.afts gs⟩
  | @coldT f pc z B K F pre ce g post t D B1 K1 d s Kt B2 KB w N gs hf hfit hi hfD hl1 hcl _ ih1 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨q1, q2⟩ := q
      have ho := H.ok f
      have hB0 : Rel (hs f) { B with stack := [] } K { B' with stack := [] } K' := by
        obtain ⟨r, sl, rfl, h⟩ := hR; exact ⟨r, sl, rfl, h⟩
      have es : B'.stack = B.stack := by obtain ⟨r, sl, rfl, h⟩ := hR; rfl
      obtain ⟨B1', K1', l1, r1⟩ := line_homes ho hl1 q1 _ _ hB0
      obtain ⟨r, sl, e, h1, h2, h3⟩ := r1; subst e
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      obtain ⟨B3, K3, rfl, al⟩ := c1.thr
      exact ⟨_, .coldT hf' (by rw [es]; exact hfit) hi' (by rw [es]; exact hfD) l1 (calls_ov H.ptr H.thk H.pad hcl) (by rw [withM_ov, goIn_ov ho, kIn_ov ho h1, es]; exact a1), rfl, rfl, rfl, rfl, rfl, Rel.mvs (B := { B1.withM N with stack := B1.stack ++ none :: B.stack }) ho gs ⟨r, sl, by rw [es]; rfl, h1, h2, h3⟩⟩
  | @coldX f pc z B K F pre ce g post t D B1 K1 R N hf hfit hi hfD hl1 hcl _ hov ih1 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨q1, q2⟩ := q
      have ho := H.ok f
      have hB0 : Rel (hs f) { B with stack := [] } K { B' with stack := [] } K' := by
        obtain ⟨r, sl, rfl, h⟩ := hR; exact ⟨r, sl, rfl, h⟩
      have es : B'.stack = B.stack := by obtain ⟨r, sl, rfl, h⟩ := hR; rfl
      obtain ⟨B1', K1', l1, r1⟩ := line_homes ho hl1 q1 _ _ hB0
      obtain ⟨r, sl, e, h1, h2, h3⟩ := r1; subst e
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      obtain ⟨c2, o2⟩ := c1.over (hs' := hs f) hov
      exact ⟨_, .coldX hf' (by rw [es]; exact hfit) hi' (by rw [es]; exact hfD) l1 (calls_ov H.ptr H.thk H.pad hcl) (by rw [withM_ov, goIn_ov ho, kIn_ov ho h1, es]; exact a1) o2, c2.under (B := { B1.withM N with stack := B1.stack ++ none :: B.stack }) ho ⟨r, sl, by rw [es]; rfl, h1, h2, h3⟩⟩
  | @coldA f pc z B K F pre ce g post t D B1 K1 x M B2 KB w N gs hf hfit hi hfD hhd hl1 hcl _ ih1 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨q1, q2⟩ := q
      have ho := H.ok f
      have hB0 : Rel (hs f) { B with stack := [] } K { B' with stack := [] } K' := by
        obtain ⟨r, sl, rfl, h⟩ := hR; exact ⟨r, sl, rfl, h⟩
      have es : B'.stack = B.stack := by obtain ⟨r, sl, rfl, h⟩ := hR; rfl
      obtain ⟨B1', K1', l1, r1⟩ := line_homes ho hl1 q1 _ _ hB0
      obtain ⟨r, sl, e, h1, h2, h3⟩ := r1; subst e
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      obtain ⟨B3, K3, rfl, al⟩ := c1.away
      have eh : B'.hd = B'.hd0 := by obtain ⟨r, sl, rfl, h⟩ := hR; exact hhd
      exact ⟨_, .coldA hf' (by rw [es]; exact hfit) hi' (by rw [es]; exact hfD) eh l1 (calls_ov H.ptr H.thk H.pad hcl) (by rw [withM_ov, goIn_ov ho, kIn_ov ho h1, es]; exact a1), rfl, rfl, rfl, rfl, Rel.mvs (B := { B1.withM N with stack := B1.stack ++ none :: B.stack }) ho gs ⟨r, sl, by rw [es]; rfl, h1, h2, h3⟩⟩
  | @ret f pc z B K F hf hfit hi hhd =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      exact ⟨_, .ret hf' hfit hi' hhd, Alike.ov (H.ok f) h1, rfl, rfl⟩
  | @gc f pc z B K F o s2 hf hfit hi hin hc hst =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨q1, q2⟩ := q
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have ho := H.ok f
      exact ⟨_, .gc (s' := ov (HV (hs f)) r s2) hf' hfit hi' hin (can_ov hc q1 (fun v hv => h1 v (q1 v hv)) (HV_off ho (v := 17) (by omega)) (HV_off ho (v := 18) (by omega)))
        ((step_ov q1 q2).trans (by rw [hst]; rfl)), Alike.ov ho h1, rfl, rfl, fun x hx => Held.rel ho ⟨r, sl, rfl, h1, h2, h3⟩ hx⟩
  | @gcOn f pc z B K R F o s2 hf hfit hi hin hc hst k17 kv0 hz8 hp _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨q1, q2⟩ := q
      have ho := H.ok f
      obtain ⟨R', a, c⟩ := ih ((Classical.em (hs f = [])).elim .inl fun hne => .inr ((hJ.resolve_left hne).gcd (H.cchN _ _ _ _ hf hne hi) hin)) _ _ (hR.gcd ho _)
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have h17 := HV_off ho (v := 17) (by omega)
      exact ⟨R'.aft B.w.length, .gcOn (s' := ov (HV (hs f)) r s2) hf' hfit hi' hin (can_ov hc q1 (fun v hv => h1 v (q1 v hv)) h17 (HV_off ho (v := 18) (by omega)))
        ((step_ov q1 q2).trans (by rw [hst]; rfl)) ((h1 17 h17).trans k17) (by rw [show (ovB (HV (hs f)) r sl B).s.reg 18 = _ from ov_reg (HV_off ho (v := 18) (by omega))]; exact kv0) hz8 (by rw [show (ovB (HV (hs f)) r sl B).s.reg 17 = _ from ov_reg h17]; exact hp) a, c.aft _⟩
  | @trap f pc z B K R F out hf hfit hi k19 htr _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      have ho := H.ok f
      obtain ⟨R', a, c⟩ := ih ((Classical.em (hs f = [])).elim .inl fun hne => .inr ((hJ.resolve_left hne).trapd (H.cchN _ _ _ _ hf hne hi))) _ _ (hR.trapd ho _)
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have h19 := HV_off ho (v := 19) (by omega)
      exact ⟨R'.aft B.w.length, .trap hf' hfit hi' ((h1 19 h19).trans k19) htr a, c.aft _⟩
  | @wake f pc z B K R F hf hfit hi k19 htr _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
      exact ⟨R'.aft B'.w.length, .wake hf' hfit hi' k19 htr a, c.aft _⟩
  | @gcW f pc z B K R F o s2 hf hfit hi hin hc hst k17 hz8 hp _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨q1, q2⟩ := q
      have ho := H.ok f
      obtain ⟨R', a, c⟩ := ih ((Classical.em (hs f = [])).elim .inl fun hne => .inr ((hJ.resolve_left hne).gcd (H.cchN _ _ _ _ hf hne hi) hin)) _ _ (hR.gcd ho _)
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have h17 := HV_off ho (v := 17) (by omega)
      exact ⟨R'.aft B.w.length, .gcW (s' := ov (HV (hs f)) r s2) hf' hfit hi' hin (can_ov hc q1 (fun v hv => h1 v (q1 v hv)) h17 (HV_off ho (v := 18) (by omega)))
        ((step_ov q1 q2).trans (by rw [hst]; rfl)) ((h1 17 h17).trans k17) hz8 hp a, c.aft _⟩
  | @look0 f pc z B K R F off hf hfit hi ho hlk _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      obtain ⟨R', a, c⟩ := ih (hJ.go (C1 := (C f pc).next (.look off)) (fun h => (CInv.look h fun _ e => e).1) fun hne => H.cchN _ _ _ _ hf hne hi) _ _
        (Rel.step (B1 := B.looked (E.gc B.w.length)) (K1' := K') h2 h3 rfl h1 fun _ _ => rfl)
      exact ⟨R', .look0 hf' hfit hi' ho hlk a, c⟩
  | @lookS f pc z B K R F off v hf hfit hi ho hlk hv hfs h18 hcl _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have q18 : HV (hs f) 18 = false := HV_off (H.ok f) (by omega)
      obtain ⟨R', a, c⟩ := ih (hJ.go (C1 := (C f pc).next (.look off)) (fun h => CInv.clamp (CInv.look h fun _ e => e).1 (CInv.look h fun _ e => e).2) fun hne => H.cchN _ _ _ _ hf hne hi) _ _
        (Rel.step (B1 := { B.looked (E.gc B.w.length) with s := clampS E.fs B.s }) (K1' := K') h2 h3 rfl h1 fun _ _ => rfl)
      refine ⟨R', .lookS hf' hfit hi' ho hlk hv hfs ((h1 18 q18).trans h18)
        (by rw [show (ovB (HV (hs f)) r sl B).s.reg 18 = _ from ov_reg q18]; exact hcl) ?_, c⟩
      refine (congrArg (fun s => Runs E P' f (pc + 1) z { (ovB (HV (hs f)) r sl B).looked (E.gc B.w.length) with s := s } _ R') (clamp_ov q18)).mpr a
  | @stop f pc z B K F o hf hfit hi =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      exact ⟨_, .stop hf' hfit hi', rfl, Alike.ov (H.ok f) h1, rfl⟩
  | @slow f pc z B K R F o g d a b s1 K1 w gs hf hfit hq _ h16 _ ih1 ih2 =>
    intro hJ B' K' hR
    have hi := hq.ins
    obtain ⟨b', i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      obtain ⟨-, ⟨k, hg, hPg⟩, hok, hfit2, htp, hcnt, hka, hkb, hov⟩ := id hq
      obtain ⟨q1, q2⟩ := q
      have ho := H.ok f
      have ga := gen_regs hg
      have qa : HV (hs f) a = false := q1 a ga.1
      have qb : HV (hs f) b = false := q1 b ga.2.1
      have qd : HV (hs f) d = false := q2 d ga.2.2
      have hq' : GenAt E P' ⟨F.n, b'⟩ pc z (ovB (HV (hs f)) r sl B) K' o g d a b := ⟨hi', ⟨k, hg, by rw [H.gen]; exact hPg⟩, hok, hfit2, htp, hcnt, (h1 a qa).trans hka, (h1 b qb).trans hkb,
        by rw [show o.pre (ovB (HV (hs f)) r sl B).s = _ from preX_ov q1]; exact hov⟩
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      have a1 : Runs E P' g 0 (down F.n (2 + (ovB (HV (hs f)) r sl B).stack.length) z) ((genU E (ovB (HV (hs f)) r sl B) a b).goIn (none :: none :: (ovB (HV (hs f)) r sl B).stack)) (kIn (kGen K')) R1 := by
        rw [gen_ov ho qa qb, goIn_ov ho, kIn_ov (K := kGen K) (K' := kGen K') ho fun v hv => by unfold kGen; rw [h1 v hv]]; exact a1
      obtain ⟨s2, K2, rfl, al⟩ := c1.ret
      have hJ' : J (hs f) (C f (pc + 1)) (gotA (B.mvs E.gc gs) d s1 w) (kGot K K1 d) := by
        rcases Classical.em (hs f = []) with hne | hne
        · exact .inl hne
        · have hC := hJ.resolve_left hne
          have hn := H.cchN _ _ _ _ hf hne hi
          simp only [Cache.next, ga.2.2] at hn
          exact .inr (hC.got gs hn (H.cchG _ _ _ _ hf hne hi (.inl ⟨_, _, _, _, _, hg, hPg⟩)))
      obtain ⟨R', x, c⟩ := ih2 hJ' _ _ (Rel.got ho qd (Rel.mvs ho gs ⟨r, sl, rfl, h1, h2, h3⟩) al)
      exact ⟨R'.afts gs, .slow hf' hfit hq' a1 ((al.2 16 (by omega)).2.trans h16) x, c.afts gs⟩
  | @slowT f pc z B K F o g d a b d2 s Kt B2 KB w gs hf hfit hq _ ih1 =>
    intro hJ B' K' hR
    have hi := hq.ins
    obtain ⟨b', i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      obtain ⟨-, ⟨k, hg, hPg⟩, hok, hfit2, htp, hcnt, hka, hkb, hov⟩ := id hq
      obtain ⟨q1, q2⟩ := q
      have ho := H.ok f
      have ga := gen_regs hg
      have qa : HV (hs f) a = false := q1 a ga.1
      have qb : HV (hs f) b = false := q1 b ga.2.1
      have qd : HV (hs f) d = false := q2 d ga.2.2
      have hq' : GenAt E P' ⟨F.n, b'⟩ pc z (ovB (HV (hs f)) r sl B) K' o g d a b := ⟨hi', ⟨k, hg, by rw [H.gen]; exact hPg⟩, hok, hfit2, htp, hcnt, (h1 a qa).trans hka, (h1 b qb).trans hkb,
        by rw [show o.pre (ovB (HV (hs f)) r sl B).s = _ from preX_ov q1]; exact hov⟩
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      have a1 : Runs E P' g 0 (down F.n (2 + (ovB (HV (hs f)) r sl B).stack.length) z) ((genU E (ovB (HV (hs f)) r sl B) a b).goIn (none :: none :: (ovB (HV (hs f)) r sl B).stack)) (kIn (kGen K')) R1 := by
        rw [gen_ov ho qa qb, goIn_ov ho, kIn_ov (K := kGen K) (K' := kGen K') ho fun v hv => by unfold kGen; rw [h1 v hv]]; exact a1
      obtain ⟨B3, K3, rfl, al⟩ := c1.thr
      exact ⟨_, .slowT hf' hfit hq' a1, rfl, rfl, rfl, rfl, rfl, Rel.mvs ho gs (rel_gen ho qa qb h1 h2 h3)⟩
  | @slowX f pc z B K F o g d a b R hf hfit hq _ hov2 ih1 =>
    intro hJ B' K' hR
    have hi := hq.ins
    obtain ⟨b', i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      obtain ⟨-, ⟨k, hg, hPg⟩, hok, hfit2, htp, hcnt, hka, hkb, hov⟩ := id hq
      obtain ⟨q1, q2⟩ := q
      have ho := H.ok f
      have ga := gen_regs hg
      have qa : HV (hs f) a = false := q1 a ga.1
      have qb : HV (hs f) b = false := q1 b ga.2.1
      have qd : HV (hs f) d = false := q2 d ga.2.2
      have hq' : GenAt E P' ⟨F.n, b'⟩ pc z (ovB (HV (hs f)) r sl B) K' o g d a b := ⟨hi', ⟨k, hg, by rw [H.gen]; exact hPg⟩, hok, hfit2, htp, hcnt, (h1 a qa).trans hka, (h1 b qb).trans hkb,
        by rw [show o.pre (ovB (HV (hs f)) r sl B).s = _ from preX_ov q1]; exact hov⟩
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      have a1 : Runs E P' g 0 (down F.n (2 + (ovB (HV (hs f)) r sl B).stack.length) z) ((genU E (ovB (HV (hs f)) r sl B) a b).goIn (none :: none :: (ovB (HV (hs f)) r sl B).stack)) (kIn (kGen K')) R1 := by
        rw [gen_ov ho qa qb, goIn_ov ho, kIn_ov (K := kGen K) (K' := kGen K') ho fun v hv => by unfold kGen; rw [h1 v hv]]; exact a1
      obtain ⟨c2, o2⟩ := c1.over (hs' := hs f) hov2
      exact ⟨_, .slowX hf' hfit hq' a1 o2, c2.under ho (rel_gen ho qa qb h1 h2 h3)⟩
  | @slowA f pc z B K F o g d a b x M B2 KB w gs hf hfit hq hhd _ ih1 =>
    intro hJ B' K' hR
    have hi := hq.ins
    obtain ⟨b', i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      obtain ⟨-, ⟨k, hg, hPg⟩, hok, hfit2, htp, hcnt, hka, hkb, hov⟩ := id hq
      obtain ⟨q1, q2⟩ := q
      have ho := H.ok f
      have ga := gen_regs hg
      have qa : HV (hs f) a = false := q1 a ga.1
      have qb : HV (hs f) b = false := q1 b ga.2.1
      have qd : HV (hs f) d = false := q2 d ga.2.2
      have hq' : GenAt E P' ⟨F.n, b'⟩ pc z (ovB (HV (hs f)) r sl B) K' o g d a b := ⟨hi', ⟨k, hg, by rw [H.gen]; exact hPg⟩, hok, hfit2, htp, hcnt, (h1 a qa).trans hka, (h1 b qb).trans hkb,
        by rw [show o.pre (ovB (HV (hs f)) r sl B).s = _ from preX_ov q1]; exact hov⟩
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      have a1 : Runs E P' g 0 (down F.n (2 + (ovB (HV (hs f)) r sl B).stack.length) z) ((genU E (ovB (HV (hs f)) r sl B) a b).goIn (none :: none :: (ovB (HV (hs f)) r sl B).stack)) (kIn (kGen K')) R1 := by
        rw [gen_ov ho qa qb, goIn_ov ho, kIn_ov (K := kGen K) (K' := kGen K') ho fun v hv => by unfold kGen; rw [h1 v hv]]; exact a1
      obtain ⟨B3, K3, rfl, al⟩ := c1.away
      exact ⟨_, .slowA hf' hfit hq' hhd a1, rfl, rfl, rfl, rfl, Rel.mvs ho gs (rel_gen ho qa qb h1 h2 h3)⟩
  | @pollS f pc z B K R F off hf hfit hi ho hw hfs h18 hO hst hcl _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have q18 : HV (hs f) 18 = false := HV_off (H.ok f) (by omega)
      have hJ' : J (hs f) (C f (pc + 1)) { B with s := clampS E.fs B.s } K := by
        rcases Classical.em (hs f = []) with hne | hne
        · exact .inl hne
        · exact .inr (CInv.clamp ((hJ.resolve_left hne).sub (H.cchN _ _ _ _ hf hne hi)) (H.cchG _ _ _ _ hf hne hi (.inr ⟨_, _, rfl, hw⟩)))
      obtain ⟨R', a, c⟩ := ih hJ' _ _ (Rel.step (K1' := K') h2 h3 rfl h1 fun _ _ => rfl)
      refine ⟨R', .pollS hf' hfit hi' ho (by rw [H.stw]; exact hw) hfs ((h1 18 q18).trans h18) hO hst
        (by rw [show (ovB (HV (hs f)) r sl B).s.reg 18 = _ from ov_reg q18]; exact hcl) ?_, c⟩
      exact (congrArg (fun b => Runs E P' f (pc + 1) z b _ R') (act_s (B := B) (sl := sl) (clamp_ov q18))).mpr a
  | @pollP f pc z B K F off hf hfit hi ho hw hfs h18 hO hst hcl =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨r, sl, e, h1, h2, h3⟩ := hR; subst e
      have q18 : HV (hs f) 18 = false := HV_off (H.ok f) (by omega)
      refine ⟨_, .pollP hf' hfit hi' ho (by rw [H.stw]; exact hw) hfs ((h1 18 q18).trans h18) hO hst
        (by rw [show (ovB (HV (hs f)) r sl B).s.reg 18 = _ from ov_reg q18]; exact hcl), rfl, ?_, rfl⟩
      rw [show clampS E.fs (ovB (HV (hs f)) r sl B).s = _ from clamp_ov q18]
      exact Alike.ov (H.ok f) h1
  | @clearH f pc z B K R F v hf hfit hi hv h1 h2 _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
      exact ⟨R', .clearH hf' hfit hi' hv h1 h2 a, c⟩
  | @copyArgs f pc z B K R F hf hfit hi h1 h2 h3 h4 _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
      exact ⟨R', .copyArgs hf' hfit hi' h1 h2 h3 h4 a, c⟩
  | @sys f pc z B K R F k hf hfit hi h1 h2 h3 h4 h5 _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
      exact ⟨R', .sys hf' hfit hi' h1 h2 h3 h4 h5 a, c⟩
  | @sysA f pc z B K R F k hf hfit hi h1 h2 h3 h4 h5 _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
      exact ⟨R', .sysA hf' hfit hi' h1 h2 h3 h4 h5 a, c⟩
  | @clock f pc z B K R F x hf hfit hi _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
      exact ⟨R', .clock hf' hfit hi'  a, c⟩
  | @pageBump f pc z B K R F hf hfit hi h1 h2 h3 h4 _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
      exact ⟨R', .pageBump hf' hfit hi' h1 h2 h3 h4 a, c⟩
  | @pageMap f pc z B K R F hf hfit hi h1 h2 h3 h4 h5 _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
      exact ⟨R', .pageMap hf' hfit hi' h1 h2 h3 h4 h5 a, c⟩
  | @serial f pc z B K R F hf hfit hi h1 h2 h3 _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
      exact ⟨R', .serial hf' hfit hi' h1 h2 h3 a, c⟩
  | @setTp f pc z B K R F hf hfit hi h1 h2 _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
      exact ⟨R', .setTp hf' hfit hi' h1 h2 a, c⟩
  | @clone f pc z B K R F hf hfit hi h1 h2 h3 h4 h5 _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
      exact ⟨R', .clone hf' hfit hi' h1 h2 h3 h4 h5 a, c⟩
  | @signals f pc z B K R F hf hfit hi h1 h2 _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
      exact ⟨R', .signals hf' hfit hi' h1 h2 (by rw [H.sig]; exact a), c⟩
  | @saveCtx f pc z B K R F x sp bp cx ip hf hfit hi h1 h2 h3 h4 h5 h6 h7 h8 _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
      exact ⟨R', .saveCtx hf' hfit hi' h1 h2 h3 h4 h5 (by rw [H.lab]; exact h6) h7 h8 a, c⟩
  | @movH f pc z B K R F d s K2 hf hfit hi h1 h2 h3 h4 _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
      exact ⟨R', .movH hf' hfit hi' h1 h2 h3 h4 a, c⟩
  | @movHU f pc z B K R F d s K2 hf hfit hi h1 h2 h3 h4 _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
      exact ⟨R', .movHU hf' hfit hi' h1 h2 h3 h4 a, c⟩
  | @enterH f pc z B K R F np l hf hfit hi h1 h2 h3 _ ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
      exact ⟨R', .enterH hf' hfit hi' h1 h2 h3 a, c⟩
  | @setjmp f pc z B K R F v hf hfit hi hv h1 h2 h3 _ hne ih =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R', a, c⟩ := ih (.inl q) _ _ (Rel.refl (.inl q))
      refine ⟨R', .setjmp hf' hfit hi' hv h1 h2 h3 a (fun s Kt B2 KB w gs e => ?_), c⟩
      subst e
      cases R with
      | thr d s' Kt' B3 KB3 w' gs' => obtain ⟨e, -⟩ := c; exact hne s' Kt' B3 KB3 w' gs' (by rw [e])
      | _ => cases c
  | @caught f pc z B K R F v s Kt B2 KB w gs hf hfit hi hv h1 h2 h3 _ hle _ ih1 ih2 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R1, a1, c1⟩ := ih1 (.inl q) _ _ (Rel.refl (.inl q))
      obtain ⟨B3, K3, rfl, al⟩ := c1.thr
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q al
      obtain ⟨R', a, c⟩ := ih2 (.inl q) _ _ (Rel.refl (.inl q))
      exact ⟨R'.afts gs, .caught hf' hfit hi' hv h1 h2 h3 a1 hle a, c.afts gs⟩
  | @longjmp f pc z B K F v hf hfit hi hv h1 h2 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      exact ⟨_, .longjmp hf' hfit hi' hv h1 h2, rfl, rfl, rfl, rfl, rfl, Rel.refl (.inl q)⟩
  | @jit f pc z B K R F g s1 K1 w N gs hf hfit hi h1 h2 h3 _ _ ih1 ih2 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      obtain ⟨s2, K2, rfl, al⟩ := c1.ret
      have e := Rel.back (w := w) (H.ok f) (Rel.mvs (gc := E.gc) (H.ok f) gs (Rel.refl (B := B') (K := K') (.inl q))) al
      obtain ⟨R', a, c⟩ := ih2 (.inl q) _ _ e
      exact ⟨R'.afts gs, .jit hf' hfit hi' h1 h2 (thru_ov H.ptr H.thk h3) a1 a, c.afts gs⟩
  | @jitTh f pc z B K F g d s Kt B2 KB w N gs hf hfit hi h1 h2 h3 _ ih1 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      obtain ⟨B3, K3, rfl, al⟩ := c1.thr
      exact ⟨_, .jitTh hf' hfit hi' h1 h2 (thru_ov H.ptr H.thk h3) a1, rfl, rfl, rfl, rfl, rfl, Rel.refl (.inl q)⟩
  | @jitX f pc z B K F g R N hf hfit hi h1 h2 h3 _ hov ih1 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      obtain ⟨c2, o2⟩ := c1.over (hs' := hs f) hov
      exact ⟨_, .jitX hf' hfit hi' h1 h2 (thru_ov H.ptr H.thk h3) a1 o2, c2.under (H.ok f) (Rel.refl (.inl q))⟩
  | @jitA f pc z B K F g x M B2 KB w N gs hf hfit hi h1 h2 h3 h4 _ ih1 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R1, a1, c1⟩ := ih1 (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
      obtain ⟨B3, K3, rfl, al⟩ := c1.away
      exact ⟨_, .jitA hf' hfit hi' h1 h2 (thru_ov H.ptr H.thk h3) h4 a1, rfl, rfl, rfl, rfl, Rel.refl (.inl q)⟩
  | @sysX f pc z B K F k hf hfit hi h1 h2 h3 h4 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      exact ⟨_, .sysX hf' hfit hi' h1 h2 h3 h4, rfl, rfl, rfl⟩
  | @exit f pc z B K F hf hfit hi h1 h2 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      exact ⟨_, .exit hf' hfit hi' h1 h2, rfl, rfl, rfl⟩
  | @restoreCtx f pc z B K F x hf hfit hi h1 h2 h3 h4 h5 h6 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      exact ⟨_, .restoreCtx hf' hfit hi' h1 h2 h3 h4 h5 h6, rfl, rfl, rfl, rfl, Rel.refl (.inl q)⟩
  | @restoreOff f pc z B K F x hf hfit hi h1 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      exact ⟨_, .restoreOff hf' hfit hi' h1, rfl, ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩, rfl⟩
  | @resume f pc z B K R F p x len a M B2 KB w gs hf hfit hhd _ hi h1 h2 h3 h4 h5 _ ih1 ih2 =>
    intro hJ B' K' hR
    obtain ⟨b, i', hf', hi', hr⟩ := H.at hf hi
    cases hr with
    | same q =>
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q hR
      obtain ⟨R1, a1, c1⟩ := ih1 (.inl q) _ _ (Rel.refl (.inl q))
      obtain ⟨B3, K3, rfl, al⟩ := c1.away
      obtain ⟨rfl, rfl⟩ := Rel.eqOf q al
      obtain ⟨R', y, c⟩ := ih2 (.inl q) _ _ (Rel.refl (.inl q))
      exact ⟨R'.afts gs, .resume hf' hfit hhd a1 hi' h1 (by rw [H.lab]; exact h2) h3 h4 h5 y, c.afts gs⟩

/-! ## In the machine -/

variable {code : List UInt32} {base : Nat} {ent obj : Nat → Nat} {adr : Nat → Nat → Nat} {cch : Nat → Nat → Cache}

/-- **A function's run in the machine, its slots in registers.**  `P'` is what is in memory, `P` the program the run is of. -/
theorem function_runs_homes (H : HomesOk hs C P P') (hP : Placed P' code base ent obj adr cch) {f z : Nat} {F : Fn} (hf : P'.fn f = some F) {s : S} {R : End}
    {up : List (Option UInt64)} {ce : Option UInt64} {hd : Nat} {L : List Hfr} {w : List Ev} {l : List KEv} {K : Nat → Bool} (h : Runs E P f 0 z (start s up ce hd hd w) K R) {m : A}
    (hp : P'.pad f = none ∧ m.pc.toNat = base + 4 * ent f ∨ m.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m) (hz : m.sp.toNat = E.lo + z) (htp : m.tp = tpOf E w) (hW : Win E.fs L m.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l)
    (hc : E.Gcs code base m l := by exact .none rfl) :
    ∃ R', RE (hs f) R R' ∧ GoesK E.kern code base m l (fun m' l' => @Fin (Loc.of F.n (hP.size f F hf)) E m L hd R' m' ∧ Asked code base E.O R' m' l') := by
  obtain ⟨R', a, c⟩ := runs_homes H h (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
  exact ⟨R', c, function_runs hP hf a hp hE hz htp hW hL hlog hc⟩

/-- **It returns** as the program without says (`function_returns`). -/
theorem function_returns_homes (H : HomesOk hs C P P') (hP : Placed P' code base ent obj adr cch) {f z : Nat} {F : Fn} (hf : P'.fn f = some F) {s r : S}
    {up : List (Option UInt64)} {ce : Option UInt64} {hd : Nat} {L : List Hfr} {w w' : List Ev} {l : List KEv} {K Kr : Nat → Bool} {gs : List Nat}
    (h : Runs E P f 0 z (start s up ce hd hd w) K (.ret r Kr w' gs)) {m : A}
    (hp : P'.pad f = none ∧ m.pc.toNat = base + 4 * ent f ∨ m.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m) (hz : m.sp.toNat = E.lo + z) (htp : m.tp = tpOf E w) (hW : Win E.fs L m.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l)
    (hc : E.Gcs code base m l := by exact .none rfl) :
    GoesK E.kern code base m l (fun m' l' =>
      m'.pc = E.gcw gs (m.reg 30) ∧ m'.sp = m.sp ∧
      (∀ q, q ∈ [19, 20, 21, 22, 23, 6, 7, 4, 5, 8, 27, 28, 29, 30] → m'.reg q = (E.machs gs m).reg q) ∧
      (∀ v p, phys v = some p → 16 ≤ v → Kr v = false → m'.reg p = r.reg v) ∧
      (∀ x : UInt64, E.O x → m'.mem x.toNat = r.mem x.toNat) ∧
      (∀ x : Nat, m.sp.toNat ≤ x → x < E.hi → m'.mem x = (E.machs gs m).mem x) ∧
      Win E.fs L m'.mem ∧ LogOkA E.O w' l') := by
  obtain ⟨R', a, c⟩ := runs_homes H h (J.nil fun _ => H.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
  obtain ⟨r', Kr', rfl, hm, al⟩ := c.ret
  refine (function_returns hP hf a hp hE hz htp hW hL hlog hc).mono fun m' l' ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, fun v p e hv hk => ?_, fun x hx => ?_, h6, h7, h8⟩
  · exact (h4 v p e hv ((al v (by omega)).2.trans hk)).trans (al v (by omega)).1
  · rw [h5 x hx, hm]

end A64proof
