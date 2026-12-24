import Mvmproof.Proofs.Ask
import Mvmproof.Proofs.Lift

/-!
# A GC check that finds no room

`gcEnd_ok`: the machine comes to the check's call of the collector, the program's memory and the registers the spec knows as the spec has them.
There the run ends (`Runs.gcEnd`): the collector is not in the spec.
-/
namespace Mvmproof

/-- The bytes of a check end in the call: `p` bytes in, an `E8` and four more. -/
theorem checksT_call {pre g : List UInt8} {ge : Option (List UInt8)} : ∃ l r, checksT pre (0xE8 :: g) ge = l ++ (0xE8 :: g ++ r) ∧ l.length = pre.length + 9 := by
  cases ge with
  | none => exact ⟨pre ++ (eAlu Alu.cmp.opc 0 14 ++ eJccTo 12 5), [], by simp only [checksT, checkT, List.append_assoc, List.append_nil]; rfl, by simp [eAlu, eJccTo]; rfl⟩
  | some e => exact ⟨pre ++ (eAlu Alu.cmp.opc 0 14 ++ eJccTo 12 _), checkT pre 0 5 e, by simp only [checksT, checkT, List.append_assoc]; rfl, by simp [eAlu, eJccTo]; rfl⟩

theorem fetch_callE (h : Nat) {g : List UInt8} (hg : g.length = 4) (r : List UInt8) : ∃ t, fetch h (0xE8 :: g ++ r) = some (.call t, 5) := by
  match g, hg with
  | [p, q, r, s], _ => exact ⟨_, rfl⟩

/-- **A GC check that finds no room comes to its call of the collector.** -/
theorem gcEnd_ok {code : List UInt8} {base : Nat} {gc : Bool} {ent obj adr : Nat → Nat} {a b : Nat} {o : Op}
    (hI : InsAt code base gc ent obj adr a b (.op o)) {c : Ctx} {K : Nat → Bool} {A : Act} {s' : S}
    {m : X} (hm : m.rip = a) (hA : ARep c K A m) (hz : c.room m 40) (hok : o.ok) (hu : ∀ v ∈ uses o, K v = false) (hst : step A.s o = .gc s') :
    Reaches code base (fun m' => StopAt code base .collect m' ∧ (∀ v p, phys v = some p → (K v || v == 16) = false → m'.reg p = s'.reg v) ∧
      ∀ x, c.O x → m'.mem x.toNat = s'.mem x.toNat) m := by
  have at_ : ∀ {n : Nat} {g r : List UInt8} {m' : X}, g.length = 4 → base ≤ a → code.drop (a + n - base) = 0xE8 :: g ++ r → m'.rip = a + n → StopAt code base .collect m' :=
    fun hg hb hd h => by
      obtain ⟨t, ht⟩ := fetch_callE _ hg _
      exact ⟨by omega, ⟨_, _, by rw [h, hd]; exact ht, _, rfl⟩, fun _ e => nomatch e⟩
  cases o <;> first | (simp only [step, branch] at hst; (try split at hst) <;> cases hst; done) | skip
  case gcCheck =>
    obtain ⟨g, hg, hb, he, rest, hd⟩ := hI
    refine (lift_gcEnd (gcCheck_impl hb hd) hm hA hz hok hu rfl hst ⟨rfl, by intro v; simp [kO, kvr]⟩).mono fun m' ⟨r, h⟩ => ⟨at_ hg hb (r := rest) ?_ r, h⟩
    exact drop_at (pre := eAlu Alu.cmp.opc 12 14 ++ eJccTo 12 5) hb (by rw [hd]; simp only [gcCheckT, checkT, List.append_assoc, List.nil_append]; rfl)
  case gcCheckN n ex =>
    obtain ⟨g, ge, hg, hge, hb, he, rest, hd⟩ := hI
    obtain ⟨l, r', e, hl⟩ := checksT_call (pre := eLea 0 12 n) (g := g) (ge := ge)
    refine (lift_gcEnd (gcCheckN_impl hok.1 hok.2 (congrArg (· + 1) hg) hge hb hd).1 hm hA hz hok hu rfl hst ⟨rfl, by intro v; simp [kO, kvr]⟩).mono fun m' ⟨r, h⟩ => ⟨at_ hg hb (r := r' ++ rest) ?_ r, h⟩
    rw [← hl]
    exact drop_at hb (by rw [hd, show gcCheckNT n (0xE8 :: g) ge = _ from e]; simp only [List.append_assoc])
  case gcCheckR r kind ex =>
    obtain ⟨g, ge, hg, hge, hb, he, rest, hd⟩ := hI
    obtain ⟨l, r', e, hl⟩ := checksT_call (pre := checkEndT r kind) (g := g) (ge := ge)
    by_cases h16 : r = 16
    · subst h16
      have hd' := hd
      rw [show gcCheckRT 16 kind (0xE8 :: g) ge = ePush 0 ++ checksT (checkEndT 16 kind) (0xE8 :: g) ge ++ ePop 0 from rfl, e] at hd'
      have hl' := step_local hA.agree hok hu (by intro p hp; cases hp)
      rw [hst] at hl'
      cases h0 : step (full A.s m) (.gcCheckR 16 kind ex) with
      | gc s0' =>
        have G := ((gcCheckR_vr (congrArg (· + 1) hg) hge hb hd).1 m (full A.s m) hm hA.full_rep (hA.stackOk hz)).2 _ h0
        refine G.mono ?_
        rintro m' ⟨r, V, _, ⟨w, hr⟩, hM⟩
        refine ⟨at_ (n := 1 + ((checkEndT 16 kind).length + 9)) hg hb (r := r' ++ (ePop 0 ++ rest)) ?_ r, ?_, fun x hx => ?_⟩
        · rw [← hl, ← show (ePush 0 ++ l).length = 1 + l.length by rw [List.length_append]; rfl]
          exact drop_at hb (by rw [hd']; simp only [List.append_assoc])
        · intro v p hp hk
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hk
          have ok : okReg v := by unfold phys at hp; unfold okReg; split at hp <;> first | omega | cases hp
          rw [← vget_phys hp, step_gc hst]
          refine (V v ok (by simp [kvr, hk.2])).trans ?_
          rw [step_gc h0]; exact hA.regs v ok hk.1
        · rw [hM, step_gc hst]
          have := hA.out hz hx.1
          have h1 := hA.geo; have h2 := hA.top
          rw [wr_byte _ _ (by have := toNat_lt64 (m.reg 4); unfold Env.room at hz; have := sub8_toNat (r := m.reg 4) (by omega); omega) (by
            unfold Env.room at hz; have := sub8_toNat (r := m.reg 4) (by omega); have := hx.1; omega)]
          exact hA.heap x hx.1 hx.2
      | next _ => rw [h0] at hl'; exact hl'.elim
      | jump _ => rw [h0] at hl'; exact hl'.elim
      | undef => rw [h0] at hl'; exact hl'.elim
    · have e' : kO (.gcCheckR r kind ex) = kvr := by funext v; simp [kO, kvr, h16]
      have G := (lift_gcEnd (o := .gcCheckR r kind ex) (call := a + ((checkEndT r kind).length + 9)) (by rw [e']; exact (gcCheckR_impl hok h16 (congrArg (· + 1) hg) hge hb hd).1) hm hA hz hok hu rfl hst ⟨rfl, by intro v; simp [kO, kvr]⟩)
      refine G.mono ?_
      rintro m' ⟨rp, h⟩
      refine ⟨at_ hg hb (r := r' ++ rest) ?_ rp, h⟩
      rw [← hl]
      have hr0 : phys r ≠ some 0 := fun h => h16 (phys_zero h)
      exact drop_at hb (by rw [hd, show gcCheckRT r kind (0xE8 :: g) ge = checksT (checkEndT r kind) (0xE8 :: g) ge by unfold gcCheckRT; rw [if_neg hr0, if_neg hr0, List.nil_append, List.append_nil], e]; simp only [List.append_assoc])

end Mvmproof
