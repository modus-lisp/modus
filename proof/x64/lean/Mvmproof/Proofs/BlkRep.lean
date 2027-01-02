import Mvmproof.Proofs.BlkAgree
import Mvmproof.Proofs.Lift
import Mvmproof.Proofs.GcStore

/-! # A block operation from the program's state to the program's state -/
namespace Mvmproof
variable [Gca]

/-- The store of a kernel's result, its last instruction. -/
def BOp.last : BOp → List UInt8
  | .kern d .. => storeV d 0
  | _ => []
/-- The registers before it. -/
def BOp.regs (o : BOp) (m : X) : Nat → UInt64 :=
  match o with
  | .kern .. => upd m.reg 0 (kernVal (vget m) m.mem o)
  | _ => m.reg

/-- The code, on the machine: memory is the operation's but for the marks (`C`). -/
theorem blk_core {C : UInt64 → Prop} {gc : Bool} {o : BOp} {m0 : X} {g r : Int} {code rest : List UInt8} {base a : Nat} (ho : o.ok)
    (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) (hcl : o.Clear m0) (hf : o.fine (vget m0))
    (hM : gc = true → o.barrier = true → Marks C m0 o ∧ rel32 r ∧ ∃ T : Nat, ((a + (o.pre true g).length + 5 : Nat) : Int) + r = T ∧ RangeAt code base T ∧
      (bareM = false → rel32 g ∧ ∃ T' : Nat, ((a + guardAt o + 4 : Nat) : Int) + g = T' ∧ GuardAt code base T'))
    (hb : base ≤ a) (hd : code.drop (a - base) = emitB gc g r o ++ rest) (ha : a + (emitB gc g r o).length < 2 ^ 64) (hm : m0.rip = a) :
    ∃ l, emitB gc g r o = l ++ o.last ∧ Reaches code base (fun m' => m'.rip = a + l.length ∧
      ∃ M2, SAt (m0.reg 4) M2 12 (o.regs m0, []) m' ∧ SameC C (o.mem (vget m0) m0.mem) M2) m0 := by
  have hS : SAt (m0.reg 4) m0.mem 12 (m0.reg, []) m0 := ⟨fun _ _ => rfl, by simp, trivial, by simp, fun _ _ => rfl⟩
  have run : ∀ {l : List UInt8} {R M2}, code.drop (a - base) = l ++ (o.last ++ rest) → Hoare l (SAt (m0.reg 4) m0.mem 12 (m0.reg, [])) (SAt (m0.reg 4) M2 12 (R, [])) →
      R = o.regs m0 → M2 = o.mem (vget m0) m0.mem → Reaches code base (fun m' => m'.rip = a + l.length ∧
        ∃ M2, SAt (m0.reg 4) M2 12 (o.regs m0, []) m' ∧ SameC C (o.mem (vget m0) m0.mem) M2) m0 := fun hd h e1 e2 => by
    subst e1; subst e2
    exact (h code _ base a hb hd m0 hm hS).mono fun m' ⟨r', s'⟩ => ⟨r', _, s', .refl⟩
  cases o with
  | move d di s si n k =>
    obtain ⟨h1, h2, h3, h4, h5, hk⟩ := ho
    have hv : ∀ v ∈ [d, di, s, si, n], okReg v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨h1, h2, h3, h4, h5⟩
    refine ⟨emitB gc g r (.move d di s si n k), (List.append_nil _).symm, ?_⟩
    match k, hk with
    | 0, _ =>
      cases gc with
      | false => exact run hd (move0_h hc hs hv hcl (hf.2.2.1 rfl)) rfl rfl
      | true =>
        obtain ⟨hM, hr, T, hT, hR, hg⟩ := hM rfl rfl
        exact move0_gc hc hs hv hcl (hf.2.2.1 rfl) hM hr.1 hr.2 hb hd hT hR hg ha hm hS
    | 1, _ => exact run hd (move1_h hc hs hv hcl) rfl rfl
    | 2, _ => exact run hd (move2_h hc hs hv hcl) rfl rfl
    | 3, _ => exact run hd (move3_h hc hs hv hcl (hf.2.2.2 rfl)) rfl rfl
    | 4, _ => exact run hd (move4_h hc hs hv hcl) rfl rfl
  | fill x i n v k =>
    obtain ⟨h1, h2, h3, h4, hk⟩ := ho
    have hv : ∀ u ∈ [x, i, n, v], okReg u := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨h1, h2, h3, h4⟩
    refine ⟨emitB gc g r (.fill x i n v k), (List.append_nil _).symm, ?_⟩
    by_cases h0 : k = 0
    · subst h0
      cases gc with
      | false => exact run hd (fill0_h hc hs hv hcl) rfl rfl
      | true =>
        obtain ⟨hM, hr, T, hT, hR, hg⟩ := hM rfl rfl
        exact fill0_gc hc hs hv hcl hM hr.1 hr.2 hb hd hT hR hg ha hm hS
    · exact run hd (fill1_h hc hs h0 hv hcl) rfl rfl
  | kern d s i v n k =>
    obtain ⟨_, h1, h2, h3, h4, hk⟩ := ho
    have hv : ∀ u ∈ [s, i, v, n], okReg u := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨h1, h2, h3, h4⟩
    have fin : (∃ l, emitB gc g r (.kern d s i v n k) = l ++ storeV d 0 ∧ Hoare l (SAt (m0.reg 4) m0.mem 12 (m0.reg, []))
        (SAt (m0.reg 4) ((BOp.kern d s i v n k).mem (vget m0) m0.mem) 12 (upd m0.reg 0 (kernVal (vget m0) m0.mem (.kern d s i v n k)), []))) →
        ∃ l, emitB gc g r (.kern d s i v n k) = l ++ (BOp.kern d s i v n k).last ∧ Reaches code base (fun m' => m'.rip = a + l.length ∧
          ∃ M2, SAt (m0.reg 4) M2 12 ((BOp.kern d s i v n k).regs m0, []) m' ∧ SameC C ((BOp.kern d s i v n k).mem (vget m0) m0.mem) M2) m0 := fun ⟨l, e, h⟩ =>
      ⟨l, e, run (by rw [hd, e, List.append_assoc]; rfl) h rfl rfl⟩
    match k, hk with
    | 0, _ => exact fin (kern0_h hc hs hv hcl)
    | 1, _ => exact fin (kern1_h hc hs hv hcl)
    | 2, _ => exact fin (kern2_h hc hs hv hcl)

theorem BOp.ok.uses {o : BOp} (ho : o.ok) : ∀ v ∈ o.uses, okReg v := by
  cases o with
  | move d di s si n k =>
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := ho
    simp only [BOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨h1, h2, h3, h4, h5⟩
  | fill x i n v k =>
    obtain ⟨h1, h2, h3, h4, _⟩ := ho
    simp only [BOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨h1, h2, h3, h4⟩
  | kern d s i v n k =>
    obtain ⟨_, h1, h2, h3, h4, _⟩ := ho
    simp only [BOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨h1, h2, h3, h4⟩

theorem guardLets_agree {O : UInt64 → Prop} {M M' : Nat → UInt8} {fs t v : UInt64} (hh : AgreeOn O M M') (hw : ∀ a ∈ guardWords, ∀ i : Nat, i < 8 → O (fs + a + i.toUInt64)) :
    guardLets M fs t v = guardLets M' fs t v := by
  have e : ∀ a ∈ guardWords, read64 M (fs + a) = read64 M' (fs + a) := fun a ha => read64_agree fun i hi => hh _ (hw a ha i hi)
  unfold guardLets inOwn
  rw [e selfA (by simp [guardWords]), e ssA (by simp [guardWords]), e ssB (by simp [guardWords]), e ssSize (by simp [guardWords])]

/-- What the guard lets through depends on the program's memory only. -/
theorem BOp.lets_agree {O : UInt64 → Prop} {M M' : Nat → UInt8} {fs : UInt64} {r r' : Nat → UInt64} {o : BOp} (ho : o.ok) (hr : ∀ v ∈ o.uses, r v = r' v)
    (hh : AgreeOn O M M') (hrd : InO O (o.rd r').1 (o.rd r').2) (hw : ∀ a ∈ guardWords, ∀ i : Nat, i < 8 → O (fs + a + i.toUInt64))
    (h : o.lets M' fs r') : o.lets M fs r := by
  cases o with
  | move d di s si n k =>
    match k, h with
    | 0, h =>
      simp only [BOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
      obtain ⟨h1, h2, h3, h4, h5⟩ := hr
      intro i hi
      rw [h5] at hi
      rw [h1, h3, h4, guardLets_agree hh hw, read64_agree (m := M) (m' := M') fun j hj => hh _ ?_]
      · exact h i hi
      · have := hrd (8 * i + j) (show _ < 8 * (sarW (r' n) 1).toNat by omega)
        show O (_ + UInt64.ofNat (8 * i) + UInt64.ofNat j)
        rw [UInt64.add_assoc, ← UInt64.ofNat_add]; exact this
    | _ + 1, _ => trivial
  | fill a i n v k =>
    simp only [BOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
    obtain ⟨h1, h2, h3, h4⟩ := hr
    show guardLets M fs (r a) (r v) = true
    rw [h1, h4, guardLets_agree hh hw]; exact h
  | kern => trivial

/-- It ends with a result in RAX. -/
def BOp.kn : BOp → Bool
  | .kern .. => true
  | _ => false

section
variable {c : Ctx} {K : Nat → Bool} {A : Act} {m m' : X}

theorem ARep.offO (h : ARep c K A m) (hz : c.room m 96) {y : UInt64} (hy : y.toNat < c.lo ∨ c.hi ≤ y.toNat) : Off (m.reg 4) 12 y.toNat := by
  have := h.geo; have := h.top; unfold Env.room at hz; unfold Off; omega

theorem ARep.span (h : ARep c K A m) (hz : c.room m 96) {a : UInt64} {n : Nat} (ht : a.toNat + n < 2 ^ 64) (hO : InO c.O a n) : Span (m.reg 4) 12 a n :=
  ⟨ht, fun x h1 h2 => by
    have e : (a + (x - a.toNat).toUInt64).toNat = a.toNat + (x - a.toNat) := add_nat (by omega)
    have := h.offO hz (hO (x - a.toNat) (by omega)).1
    rwa [e, Nat.add_sub_cancel' h1] at this⟩

/-- From the registers and memory a block operation leaves, but for the store of a kernel's result. -/
theorem ARep.block (h : ARep c K A m) (hz : c.room m 96) (hap : c.Apart) {o : BOp} (ho : o.ok) (hu : ∀ v ∈ o.uses, K v = false)
    (hw : InO c.O (o.wr A.s.reg).1 (o.wr A.s.reg).2) (hrd : InO c.O (o.rd A.s.reg).1 (o.rd A.s.reg).2)
    {M2 : Nat → UInt8} (hS : SAt (m.reg 4) M2 12 (o.regs m, []) m') (hC : SameC c.G (o.mem (vget m) m.mem) M2) :
    ARep c (fun v => K v || (o.kn && v == 16)) { A with s := ⟨A.s.reg, none, none, o.mem A.s.reg A.s.mem⟩ } m' := by
  obtain ⟨ew, er, em, _, _⟩ := BOp.congr (o := o) (r := vget m) (r' := A.s.reg) fun v hv => h.regs v (ho.uses v hv) (hu v hv)
  have hh : AgreeOn c.O m.mem A.s.mem := fun y hy => h.heap y hy.1 hy.2
  have r4 : m'.reg 4 = m.reg 4 := by have := hS.rsp; simpa using this
  have rg : ∀ p, p ≠ 4 → (o.kn = true → p ≠ 0) → m'.reg p = m.reg p := fun p p4 p0 => (hS.regs p p4).trans (by
    unfold BOp.regs; cases o <;> first | rfl | exact upd_ne (p0 rfl) _)
  -- what is not the program's is as it was
  have out : ∀ x : UInt64, ¬ c.O x → ¬ c.G x → Off (m.reg 4) 12 x.toNat → m'.mem x.toNat = m.mem x.toNat := fun x hO hG hoff => by
    rw [hS.oth _ hoff, hC x.toNat (fun y hy e => hG (by rw [← u64_eq e]; exact hy))]
    exact BOp.mem_out ho (toNat_lt64 x) (by rw [ew]; exact fun i hi e => hO (by rw [← u64_eq e]; exact hw i hi))
  have stack : ∀ x : UInt64, (m.reg 4).toNat ≤ x.toNat → x.toNat < c.hi → m'.mem x.toNat = m.mem x.toNat := fun x h1 h2 => by
    have hl := h.low
    exact out x (fun ho => by have := ho.1; omega) (fun hg => by have := hap x hg.1; omega) (.inr h1)
  have h1 : ARep c (fun v => K v || (o.kn && v == 16)) A m := h.mono fun v _ hv => by simp only [Bool.or_eq_false_iff] at hv; exact hv.1
  have r5 := rg 5 (by decide) (fun _ => by decide)
  refine (h1.finish (m' := m') (s' := ⟨A.s.reg, none, none, o.mem A.s.reg A.s.mem⟩) (ds := []) (s0' := ⟨vget m', none, none, m'.mem⟩)
    (k := fun _ => false) ⟨fun v hv hk' => ?_, fun x hx => ?_, rfl, rfl⟩ (fun _ _ _ => rfl) ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
    r4 r5 (rg 13 (by decide) (fun _ => by decide))
    (fun _ _ => rfl) (fun x hx => stack x hx.1 hx.2.1) fun x hx => out x (fun ho => ho.2 hx.1) (fun hg => hg.2.1 hx) (h.offO hz (hap x hx.1))).mono fun v _ hv => ?_
  · have k' : K v = false ∧ (o.kn = true → v ≠ 16) := by simpa [kdef] using hk'
    show vget m' v = A.s.reg v
    cases hp : phys v with
    | some p =>
      rw [vget_phys hp, rg p (phys_ne hp).1 (fun e e0 => k'.2 e (phys_zero (e0 ▸ hp))), ← vget_phys (m := m) hp]; exact h.regs v hv k'.1
    | none =>
      have hs := phys_none hv hp
      rw [← h.regs v hv k'.1, vget_spill hp, vget_spill hp, vslot_regs r5]
      refine read64_agree fun i hi => ?_
      have ⟨l, u⟩ := h.slotIn hs hi
      exact stack _ l u
  · show m'.mem _ = o.mem A.s.reg A.s.mem _
    rw [hS.oth _ (h.offO hz hx.1), hC x.toNat (fun y hy e => hx.2 (by rw [← u64_eq e]; exact hy.1)), em]
    exact BOp.mem_agree ho hh hrd x hx
  · simpa [kdef] using hv

/-- A block operation, from the program's state to the program's state. -/
theorem blk_ok {gc : Bool} {o : BOp} {g r : Int} {code : List UInt8} {base a b : Nat} (ho : o.ok)
    (hA : ARep c K A m) (hz : c.room m 96) (hap : c.Apart) (hcf : gc = true → c.Cfg) (hu : ∀ v ∈ o.uses, K v = false) (hf : o.fine A.s.reg)
    (hw : InO c.O (o.wr A.s.reg).1 (o.wr A.s.reg).2) (hrd : InO c.O (o.rd A.s.reg).1 (o.rd A.s.reg).2)
    (hF : m.fs = A.sb.fs)
    (hM : gc = true → o.barrier = true → (bareM = false → (read64 A.s.mem livesA).toUInt32 = 0 ∨ (∀ a ∈ guardWords, ∀ i : Nat, i < 8 → c.O (A.sb.fs + a + i.toUInt64)) ∧
      o.lets A.s.mem A.sb.fs A.s.reg) ∧ ∀ i : Nat, i < (o.wr A.s.reg).2 → CardIn c.G A.s.mem ((o.wr A.s.reg).1 + UInt64.ofNat i))
    (hT : gc = true → o.barrier = true → rel32 r ∧ ∃ T : Nat, ((a + (o.pre true g).length + 5 : Nat) : Int) + r = T ∧ RangeAt code base T ∧
      (bareM = false → rel32 g ∧ ∃ T' : Nat, ((a + guardAt o + 4 : Nat) : Int) + g = T' ∧ GuardAt code base T'))
    (hc : HasAt code base a (emitB gc g r o) b) (ha : b < 2 ^ 64) (hm : m.rip = a) :
    Reaches code base (fun m' => m'.rip = b ∧ ARep c (kB o K) { A with s := stepB A.s o } m') m := by
  obtain ⟨hb, rfl, rest, hd⟩ := hc
  have hr : ∀ v ∈ o.uses, vget m v = A.s.reg v := fun v hv => hA.regs v (ho.uses v hv) (hu v hv)
  obtain ⟨ew, er, em, ev, _⟩ := BOp.congr (o := o) (r := vget m) (r' := A.s.reg) hr
  have hf' : o.fine (vget m) := (BOp.congr (o := o) (r := A.s.reg) (r' := vget m) fun v hv => (hr v hv).symm).2.2.2.2 hf
  have hh : AgreeOn c.O m.mem A.s.mem := fun y hy => hA.heap y hy.1 hy.2
  have hcl : o.Clear m := by
    unfold BOp.Clear; rw [ew, er]
    exact ⟨hA.span hz hf.1 hw, hA.span hz hf.2.1 hrd⟩
  have hrsp : 8 * 12 ≤ (m.reg 4).toNat := by unfold Env.room at hz; omega
  have marks : gc = true → o.barrier = true → Marks c.G m o := fun hg hba => by
    obtain ⟨h1, h2⟩ := hM hg hba
    have cf := hcf hg
    refine ⟨fun x hx => hA.offO hz (hap x hx.1), fun w hw' i hi => hA.offO hz (cf w ?_ i hi).1, fun hB => ?_, fun i hi => ?_, fun i hi y hy e => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl <;> simp [cfgWords]
    · rw [hA.cfgRead cf (by simp [cfgWords]), hF]
      refine (h1 hB).imp id fun h => ⟨fun w hw' i hi => hA.offO hz (h.1 w hw' i hi).1, ?_⟩
      exact BOp.lets_agree ho hr hh hrd h.1 h.2
    · rw [ew] at hi ⊢; exact (h2 i hi).congr fun w hw' => hA.cfgRead cf hw'
    · rw [er] at hi e
      have e2 : ((o.rd A.s.reg).1 + i.toUInt64).toNat = (o.rd A.s.reg).1.toNat + i := add_nat (by have := hf.2.1; omega)
      exact (hrd i hi).2 (by rw [← u64_eq (e.trans e2.symm)]; exact hy.1)
  obtain ⟨l, el, hR⟩ := blk_core (C := c.G) (g := g) (r := r) ho hrsp hA.slotsUp hcl hf' (fun h1 h2 => ⟨marks h1 h2, hT h1 h2⟩) hb hd ha hm
  refine hR.trans fun m1 ⟨p1, M2, hS, hC⟩ => ?_
  have hB := hA.block hz hap ho hu hw hrd hS hC
  cases o with
  | move | fill => rw [el]; exact .done ⟨by simpa [BOp.last] using p1, hB.mono fun v _ hv => by simpa [BOp.kn, kB] using hv⟩
  | kern d s i v n k =>
    have hdv : okReg d := ho.1
    rw [el] at hd ⊢
    have r0 : m1.reg 0 = kernVal A.s.reg A.s.mem (.kern d s i v n k) := by
      rw [hS.regs 0 (by decide)]
      show upd m.reg 0 (kernVal (vget m) m.mem (.kern d s i v n k)) 0 = _
      rw [upd_eq, ev]; exact BOp.val_agree hh hrd
    have hd' : code.drop (a + l.length - base) = storeV d 0 ++ rest := by
      rw [show a + l.length - base = (a - base) + l.length by omega, ← List.drop_drop, hd, List.append_assoc, List.drop_left]; rfl
    have fin : ∀ {m'}, ARep c (fun u => (K u || (true && u == 16)) && u != d)
        { A with s := (S.set ⟨A.s.reg, none, none, (BOp.kern d s i v n k).mem A.s.reg A.s.mem⟩ d (kernVal A.s.reg A.s.mem (.kern d s i v n k))).clobber } m' →
        ARep c (kB (.kern d s i v n k) K) { A with s := stepB A.s (.kern d s i v n k) } m' := fun h => h
    have done : ∀ {R : X → X → Prop}, Seg (storeV d 0) R → (∀ m', R m1 m' → ARep c (kB (.kern d s i v n k) K) { A with s := stepB A.s (.kern d s i v n k) } m') →
        Reaches code base (fun m' => m'.rip = a + (l ++ (BOp.kern d s i v n k).last).length ∧ ARep c (kB (.kern d s i v n k) K) { A with s := stepB A.s (.kern d s i v n k) } m') m1 := fun h1 h2 =>
      (h1 code rest base _ (by omega) hd' m1 p1).mono fun m' ⟨q1, q2⟩ => ⟨by rw [q1, List.length_append]; simp only [BOp.last]; omega, h2 m' q2⟩
    cases hpd : phys d with
    | some p =>
      by_cases p0 : p = 0
      · subst p0
        refine done (R := fun m m' => m' = m) (by rw [show storeV d 0 = [] by simp [storeV, hpd]]; exact Seg.nil) fun m' e => fin ?_
        subst e
        exact hB.setRegF hpd (by rw [← r0, upd_self]) rfl
      · refine done (by rw [show storeV d 0 = eMovRR p 0 by simp [storeV, hpd, p0]]; exact seg_movRR (phys_lt hpd) (by decide)) fun m' e => fin ?_
        exact hB.setRegF hpd (by rw [e, ← r0]) (by rw [e])
    | none =>
      refine done (seg_storeScratch_spilled hdv hpd) fun m' e => fin ?_
      exact hB.setSlot (phys_none hdv hpd) (by rw [e]) (by rw [e, r0]) (by rw [e]; rfl)

end
end Mvmproof
