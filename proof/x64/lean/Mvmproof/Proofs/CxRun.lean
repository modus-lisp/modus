import Mvmproof.Proofs.CxTame

/-! # A computed run -/
namespace Mvmproof
variable [Gca] [Oth]

/-- The routine `T` is at `A`. -/
structure RtAt (code : List UInt8) (base A : Nat) (T : Rt) : Prop where
  ge : base ≤ A
  at_ : ∃ rest, code.drop (A - base) = T.bytes ++ rest
  ok : T.Ok 0
  top : A + T.bytes.length < 2 ^ 64
  /-- the collector's entry is not one of the routine's own subroutines -/
  gca : ∀ u, u ≠ 0 → A + u ≠ gcA

/-- How a run goes on. -/
def Cs.cont (T : Rt) (cap : Nat) (stop : List Nat) (n pc : Nat) (t : Option Rt) (s : Cs) (or : List Bool) (cs : List Cn) : Nat × Cs × List Cn :=
  match t with
  | none => (pc, s, cs)
  | some t => if stop.contains pc then (pc, s, cs) else
    let (q, s', cs') := Cs.run T cap stop n pc t s or
    (q, s', cs ++ cs')

section
variable {code : List UInt8} {base A : Nat} {T : Rt} {ρ : Vl} {sp : UInt64} {cap : Nat}

/-- `t` is `T` from offset `o` on. -/
def Tail (T : Rt) (o : Nat) (t : Rt) : Prop := t.Ok o ∧ T.bytes.drop o = t.bytes ∧ o + t.bytes.length = T.bytes.length

theorem Tail.start (h : T.Ok 0) : Tail T 0 T := ⟨h, rfl, Nat.zero_add _⟩

theorem Tail.next {b : List UInt8} {i : Ri} {t : Rt} {o : Nat} (h : Tail T o ((b, i) :: t)) : Tail T (o + b.length) t := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : Rt.bytes ((b, i) :: t) = b ++ t.bytes := rfl
  refine ⟨h1.2, ?_, ?_⟩
  · rw [← List.drop_drop, h2, e, List.drop_left']; rfl
  · rw [e, List.length_append] at h3; omega

theorem from_tail : ∀ {t : Rt} {o k : Nat} {t' : Rt}, Tail T o t → Rt.from t k = some t' → Tail T (o + k) t'
  | [], o, 0, _, h, e => by cases e; exact h
  | [], _, _ + 1, _, _, e => by cases e
  | _ :: _, o, 0, _, h, e => by cases e; exact h
  | (b, i) :: t, o, k + 1, t', h, e => by
    unfold Rt.from at e
    split at e
    · rename_i c
      have := from_tail h.next e
      rwa [show o + b.length + (k + 1 - b.length) = o + (k + 1) by omega] at this
    · cases e

theorem Tail.fetch (hT : RtAt code base A T) {b : List UInt8} {i : Ri} {t : Rt} {o : Nat} (h : Tail T o ((b, i) :: t)) (hi : i ≠ .raw := by nofun) :
    fetch (A + o) (code.drop (A + o - base)) = some (i.at A, b.length) := by
  obtain ⟨rest, hr⟩ := hT.at_
  have hb := hT.ge
  have hl : o ≤ T.bytes.length := by have := h.2.2; omega
  rw [show A + o - base = (A - base) + o by omega, ← List.drop_drop, hr, List.drop_append_of_le_length hl, h.2.1]
  show Mvmproof.fetch _ ((b ++ t.bytes) ++ rest) = _
  rw [List.append_assoc]; exact h.1.1 hi A _

/-- **A computed run is a run.** -/
theorem run_ok (hT : RtAt code base A T) (hF : Fit sp cap) (h4 : ρ.x 4 = sp) (hA : ∀ k, ρ.x (4096 + k) = UInt64.ofNat (A + k)) {stop : List Nat} :
    ∀ (n pc : Nat) (t : Rt) (s : Cs) (or : List Bool) (m : X), Tail T pc t → m.rip = A + pc → CxAt ρ sp cap s m →
      (∀ c ∈ (Cs.run T cap stop n pc t s or).2.2, c.holds ρ sp cap) →
      Rch code base (fun m' => m'.rip = A + (Cs.run T cap stop n pc t s or).1 ∧ CxAt ρ sp cap (Cs.run T cap stop n pc t s or).2.1 m') m
  | 0, pc, t, s, or, m, _, hm, H, _ => by unfold Cs.run; exact .done ⟨hm, H⟩
  | n + 1, pc, [], s, or, m, _, hm, H, _ => by unfold Cs.run; exact .done ⟨hm, H⟩
  | n + 1, pc, (b, i) :: t, s, or, m, ht, hm, H, hcs => by
    have hf := fun hi => ht.fetch hT hi
    have hge := hT.ge
    have hc := hF.le
    -- going on at `pc'`
    have go : ∀ (pc' : Nat) (t' : Option Rt) (s' : Cs) (or' : List Bool) (cs : List Cn) (m' : X), (∀ t'', t' = some t'' → Tail T pc' t'') → m'.rip = A + pc' → CxAt ρ sp cap s' m' →
        ∀ r, r = Cs.cont T cap stop n pc' t' s' or' cs → (∀ c ∈ r.2.2, c.holds ρ sp cap) → Rch code base (fun m' => m'.rip = A + r.1 ∧ CxAt ρ sp cap r.2.1 m') m' := by
      intro pc' t' s' or' cs m' h1 h2 h3 r hr hh
      subst hr
      unfold Cs.cont at hh ⊢
      cases t' with
      | none => exact .done ⟨h2, h3⟩
      | some t' =>
        dsimp only at hh ⊢
        split at hh
        · rename_i e; rw [ite_eq_left e]; exact .done ⟨h2, h3⟩
        · rename_i e; rw [ite_eq_right e]
          exact run_ok hT hF h4 hA n pc' t' s' or' m' (h1 _ rfl) h2 h3 fun c hc => hh c (List.mem_append_right _ hc)
    have cs_in : ∀ (pc' : Nat) (t' : Option Rt) (s' : Cs) (or' : List Bool) (cs : List Cn),
        ∀ r, r = Cs.cont T cap stop n pc' t' s' or' cs → (∀ c ∈ r.2.2, c.holds ρ sp cap) → ∀ c ∈ cs, c.holds ρ sp cap := by
      intro pc' t' s' or' cs r hr hh c hc
      subst hr
      unfold Cs.cont at hh
      cases t' with
      | none => exact hh c hc
      | some t' =>
        dsimp only at hh
        split at hh
        · exact hh c hc
        · exact hh c (List.mem_append_left _ hc)
    generalize hR : Cs.run T cap stop (n + 1) pc ((b, i) :: t) s or = r at hcs ⊢
    unfold Cs.run at hR
    have jm : ∀ u t'', Rt.from T u = some t'' → Tail T u t'' := fun u t'' e => by have := from_tail (Tail.start hT.ok) e; rwa [Nat.zero_add] at this
    have nx : ∀ t'', some t = some t'' → Tail T (pc + b.length) t'' := fun t'' e => by cases e; exact ht.next
    cases i with
    | raw => dsimp only at hR; subst hR; exact .done ⟨hm, H⟩
    | i x =>
      dsimp only at hR
      cases hx : s.ins cap x with
      | none => rw [hx] at hR; subst hR; exact .done ⟨hm, H⟩
      | some y =>
        obtain ⟨s', cs⟩ := y
        rw [hx] at hR
        obtain ⟨e1, e2⟩ := ins_ok H hc h4 hx (cs_in (pc + b.length) (some t) s' or cs _ hR.symm hcs) (A + pc + b.length)
        refine Rch.atF hm (by omega) (hf nofun) (ins_tame hF H hx (cs_in (pc + b.length) (some t) s' or cs _ hR.symm hcs)) e1 fun m' h' => ?_
        obtain ⟨r1, h1⟩ := e2 m' h'
        exact go (pc + b.length) (some t) s' or cs m' nx (by rw [r1]; omega) h1 _ hR.symm hcs
    | jmp u =>
      dsimp only at hR
      refine Rch.atF hm (by omega) (hf nofun) (tame0 rfl) ⟨_, .jmp⟩ fun m' h' => ?_
      cases h'
      exact go u (T.from u) s or [] { m with rip := ((A + u : Nat) : Int).toNat } (jm u) (Int.toNat_natCast _) (H.flags rfl rfl rfl (H.fl.same rfl)) _ hR.symm hcs
    | call u =>
      dsimp only at hR
      split at hR
      · rename_i hu
        have hgc : ((A + u : Nat) : Int).toNat ≠ gcA := by rw [Int.toNat_natCast]; exact hT.gca u hu.1
        refine Rch.atF hm (by omega) (hf nofun) (tameW (q := (m.reg 4 - 8, 8)) rfl (H.below hF hu.2)) ⟨_, .call hgc⟩ fun m' h' => ?_
        cases h'
        refine go u (T.from u) { s with st := .x (4096 + (pc + b.length)) :: s.st } or [] _ (jm u) (Int.toNat_natCast _) ?_ _ hR.symm hcs
        have Q := SAt.pushW (w := UInt64.ofNat (A + pc + b.length))
          (m' := { m with rip := ((A + u : Nat) : Int).toNat, reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (UInt64.ofNat (A + pc + b.length)) }) hc H.stk (by rw [List.length_map]; exact hu.2) rfl rfl
        refine ⟨?_, fun p h1 h2 => ?_, H.len, H.fl.same rfl, (Sgs.upd (m := m) rfl (by up15)).trans H.fs⟩
        · show SAt sp _ cap (upd m.reg 4 (m.reg 4 - 8), ρ.x (4096 + (pc + b.length)) :: _) _
          rw [show ρ.x (4096 + (pc + b.length)) = UInt64.ofNat (A + pc + b.length) by rw [hA, Nat.add_assoc]]
          exact Q.regEq fun p hp => upd_ne hp _
        · show upd _ _ _ _ = _
          rw [upd_ne h2]; exact H.reg p h1 h2
      · subst hR; exact .done ⟨hm, H⟩
    | ret =>
      dsimp only at hR
      split at hR
      · rename_i w st hs
        split at hR
        · subst hR; exact .done ⟨hm, H⟩
        rename_i hw4
        split at hR
        case h_2 => subst hR; exact .done ⟨hm, H⟩
        rename_i t' ht'
        have ht2 := jm _ _ ht'
        have hw := ht2.2.2
        have htop := hT.top
        refine Rch.atF hm (by omega) (hf nofun) (tameR (q := (m.reg 4, 8)) rfl fun k hk => (H.top hF hs k hk).1) ⟨_, .ret⟩ fun m' h' => ?_
        cases h'
        have K := H.stk
        rw [hs, List.map_cons] at K
        have rsp := K.rsp
        have w1 : read64 m.mem (m.reg 4) = UInt64.ofNat (A + (w - 4096)) := by rw [rsp, ← hA, show 4096 + (w - 4096) = w by omega]; exact K.words.1
        refine go (w - 4096) (some t') { s with st := st } or [] _ (fun t'' e => by cases e; exact ht2) ?_ ?_ _ hR.symm hcs
        · show (read64 m.mem (m.reg 4)).toNat = _
          rw [w1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        · refine ⟨⟨fun _ _ => rfl, ?_, K.words.2, Nat.le_of_succ_le K.len, K.oth⟩, fun p h1 h2 => ?_, H.len, H.fl.same rfl, (Sgs.upd (m := m) rfl (by up15)).trans H.fs⟩
          · show upd m.reg 4 (m.reg 4 + 8) 4 = _
            rw [upd_eq, rsp]
            show _ - UInt64.ofNat (8 * ((st.map (·.w ρ)).length + 1)) + 8 = _
            rw [Nat.mul_succ, UInt64.ofNat_add, ← sub_sub']
            exact UInt64.sub_add_cancel _ _
          · show upd _ _ _ _ = _
            rw [upd_ne h2]; exact H.reg p h1 h2
      · subst hR; exact .done ⟨hm, H⟩
    | jcc cc u =>
      dsimp only at hR
      cases ha : s.fl.bind (·.ask cc) with
      | none => rw [ha] at hR; subst hR; exact .done ⟨hm, H⟩
      | some qp =>
        obtain ⟨q, p⟩ := qp
        rw [ha] at hR
        obtain ⟨g, hg, hq⟩ := Option.bind_eq_some_iff.mp ha
        have hh := H.fl g hg cc q p hq
        have J : ∀ m' : X, Exec (A + pc + b.length) (.jcc cc ((A + u : Nat) : Int)) m m' → m' = { m with rip := if q.val ρ = p then A + u else A + pc + b.length } := fun m' h' => by
          cases h'
          rw [hh]
          congr 1
          by_cases e : q.val ρ = p
          · rw [ite_eq_left e, ite_eq_left (by rw [e]; simp)]; omega
          · rw [ite_eq_right e, ite_eq_right (by simpa using e)]
        by_cases hst : q.now = none ∧ or = []
        · dsimp only at hR; rw [hst.1, hst.2] at hR; subst hR; exact .done ⟨hm, H⟩
        refine Rch.atF hm (by omega) (hf nofun) (tame0 rfl) ⟨_, .jcc⟩ fun m' h' => ?_
        rw [J m' h']
        have H' : ∀ k, CxAt ρ sp cap s { m with rip := k } := fun k => H.flags rfl rfl rfl (H.fl.same rfl)
        dsimp only at hR
        cases hn : q.now with
        | some a =>
          rw [hn] at hR
          rw [Qn.now_ok (ρ := ρ) hn]
          dsimp only at hR
          by_cases e : a = p
          · rw [ite_eq_left e] at hR ⊢
            exact go u (T.from u) s or [] _ (jm u) rfl (H' _) _ hR.symm hcs
          · rw [ite_eq_right e] at hR ⊢
            exact go (pc + b.length) (some t) s or [] _ nx (Nat.add_assoc _ _ _) (H' _) _ hR.symm hcs
        | none =>
          rw [hn] at hR
          cases or with
          | nil => exact absurd ⟨hn, rfl⟩ hst
          | cons g or =>
            dsimp only at hR
            cases g with
            | true =>
              have e : q.val ρ = p := cs_in u (T.from u) s or [.q q p] _ hR.symm hcs _ (List.mem_singleton.mpr rfl)
              rw [ite_eq_left e]
              exact go u (T.from u) s or [.q q p] _ (jm u) rfl (H' _) _ hR.symm hcs
            | false =>
              have e : q.val ρ = !p := cs_in (pc + b.length) (some t) s or [.q q (!p)] _ hR.symm hcs _ (List.mem_singleton.mpr rfl)
              rw [ite_eq_right (by rw [e]; cases p <;> decide)]
              exact go (pc + b.length) (some t) s or [.q q (!p)] _ nx (Nat.add_assoc _ _ _) (H' _) _ hR.symm hcs
end
end Mvmproof
