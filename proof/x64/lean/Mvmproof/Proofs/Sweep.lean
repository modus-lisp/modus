import Mvmproof.Proofs.GcEnd

/-!
# A collection and the stack

`mvMem`, read back; the frame `c` after a collection (`Ctx.mv`); `ARep.mvd`: the machine whose stack words are `ρ` of what they
were represents the activation moved (`Act.mv`).  `sweep_ok`: a GC check that finds no room, the collection, and the check
again.
-/
namespace Mvmproof
variable [Gca]

variable {ρ : UInt64 → UInt64} {lo hi : Nat} {M N : Nat → UInt8}

theorem mvMem_out {x : Nat} (h : x < lo ∨ hi ≤ x) : mvMem ρ lo hi M N x = N x := by
  unfold mvMem; rw [if_neg (by omega)]

theorem word_at {a : UInt64} (ha : a.toNat % 8 = 0) {x : Nat} (h1 : a.toNat ≤ x) (h2 : x < a.toNat + 8) : UInt64.ofNat (x / 8 * 8) = a := by
  rw [show x / 8 * 8 = a.toNat by omega]; exact UInt64.ofNat_toNat

/-- A byte of the word at `a`. -/
theorem mvMem_byte {a : UInt64} (ha : a.toNat % 8 = 0) {x : Nat} (h1 : a.toNat ≤ x) (h2 : x < a.toNat + 8) (hl : lo ≤ x) (hh : x < hi) :
    mvMem ρ lo hi M N x = write64 M a (ρ (read64 M a)) x := by
  unfold mvMem; rw [if_pos ⟨hl, hh⟩, word_at ha h1 h2]

theorem mvMem_read {a : UInt64} (ha : a.toNat % 8 = 0) (hl : lo ≤ a.toNat) (hh : a.toNat + 8 ≤ hi) (hb : hi < 2 ^ 64) :
    read64 (mvMem ρ lo hi M N) a = ρ (read64 M a) := by
  rw [rd_congr (M' := write64 M a (ρ (read64 M a))) (by omega) fun x h1 h2 => mvMem_byte ha h1 h2 (by omega) (by omega), read64_write64]

/-- The word that byte `x` is in. -/
theorem word_in {x : Nat} (hx : x < 2 ^ 64) : (UInt64.ofNat (x / 8 * 8)).toNat = x / 8 * 8 := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem write64_in (M M' : Nat → UInt8) {a v : UInt64} {x : Nat} (ha : a.toNat + 8 ≤ 2 ^ 64) (h1 : a.toNat ≤ x) (h2 : x < a.toNat + 8) :
    write64 M a v x = write64 M' a v x := by
  unfold write64
  have : (UInt64.ofNat x - a).toNat < 8 ∧ x < 2 ^ 64 := by
    refine ⟨?_, by omega⟩
    simp only [UInt64.toNat_sub, UInt64.toNat_ofNat', Nat.reducePow] at *; omega
  rw [if_pos this, if_pos this]

/-- Its bytes from `b` up are the old ones' from `b` up. -/
theorem mvMem_congr {lo' b : Nat} {M' N' : Nat → UInt8} (hb : b % 8 = 0) (hh : hi % 8 = 0) (hi64 : hi < 2 ^ 64)
    (h : ∀ x, b ≤ x → x < hi → M x = M' x) (hl : lo ≤ b) (hl' : lo' ≤ b) {x : Nat} (h1 : b ≤ x) (h2 : x < hi) :
    mvMem ρ lo hi M N x = mvMem ρ lo' hi M' N' x := by
  have w := word_in (x := x) (by omega)
  have a0 : (UInt64.ofNat (x / 8 * 8)).toNat % 8 = 0 := by omega
  rw [mvMem_byte a0 (by omega) (by omega) (by omega) h2, mvMem_byte a0 (by omega) (by omega) (by omega) h2,
    rd_congr (M' := M') (by omega) fun y g1 g2 => h y (by omega) (by omega)]
  exact write64_in _ _ (by omega) (by omega) (by omega)

/-- A byte, from the word it is in. -/
theorem mvMem_eq {lo' : Nat} {M' N' : Nat → UInt8} (hh : hi % 8 = 0) (hi64 : hi < 2 ^ 64) {x : Nat}
    (h : ∀ y, x < y + 8 → y < x + 8 → y < hi → M y = M' y) (hl : lo ≤ x) (hl' : lo' ≤ x) (h2 : x < hi) :
    mvMem ρ lo hi M N x = mvMem ρ lo' hi M' N' x := by
  have w := word_in (x := x) (by omega)
  have a0 : (UInt64.ofNat (x / 8 * 8)).toNat % 8 = 0 := by omega
  rw [mvMem_byte a0 (by omega) (by omega) hl h2, mvMem_byte a0 (by omega) (by omega) hl' h2,
    rd_congr (M' := M') (by omega) fun y g1 g2 => h y (by omega) (by omega) (by omega)]
  exact write64_in _ _ (by omega) (by omega) (by omega)

theorem mvMem_mvMem {ρ' : UInt64 → UInt64} (hh : hi % 8 = 0) (hi64 : hi < 2 ^ 64) :
    mvMem ρ' 0 hi (mvMem ρ 0 hi M M) (mvMem ρ 0 hi M M) = mvMem (fun w => ρ' (ρ w)) 0 hi M M := by
  funext x
  by_cases h2 : x < hi
  · have w := word_in (x := x) (by omega)
    have a0 : (UInt64.ofNat (x / 8 * 8)).toNat % 8 = 0 := by omega
    rw [mvMem_byte a0 (by omega) (by omega) (by omega) h2, mvMem_byte a0 (by omega) (by omega) (by omega) h2,
      mvMem_read a0 (by omega) (by omega) hi64]
    exact write64_in _ _ (by omega) (by omega) (by omega)
  · rw [mvMem_out (.inr (by omega)), mvMem_out (.inr (by omega)), mvMem_out (.inr (by omega))]

/-! ## The frame -/

/-- What `c` says of the frame's callers, after a collection. -/
def Ctx.mv (ρ : UInt64 → UInt64) (c : Ctx) : Ctx := { c with rbx := ρ c.rbx, M0 := mvMem ρ 0 c.hi c.M0 c.M0 }

/-- The frame is at a multiple of 8, and so is the stack's end. -/
def Ctx.Al (c : Ctx) : Prop := c.hi % 8 = 0 ∧ c.bp.toNat % 8 = 0 ∧ c.hi < 2 ^ 64

theorem Ctx.Al.mv {c : Ctx} (h : c.Al) : (c.mv ρ).Al := h

theorem Ctx.mv_mv {c : Ctx} {ρ' : UInt64 → UInt64} (h : c.Al) : (c.mv ρ).mv ρ' = c.mv (fun w => ρ' (ρ w)) := by
  unfold Ctx.mv; dsimp only; rw [mvMem_mvMem h.1 h.2.2]

/-- The frame moved, the watched words are still as they should be. -/
theorem Ctx.Tw.mv {c : Ctx} (h : c.Tw) (hh : c.hi < 2 ^ 64) (k : ∀ w, c.ra w → ρ w = w) : (c.mv ρ).Tw :=
  ⟨h.1, fun a ha => by
    obtain ⟨h1, _, h2⟩ := h.1 a ha
    show c.ra (read64 (mvMem ρ 0 c.hi c.M0 c.M0) a)
    rw [mvMem_read h1 (Nat.zero_le _) h2 hh, k _ (h.2 a ha)]; exact h.2 a ha⟩

theorem ARep.tws {c : Ctx} {K : Nat → Bool} {A : Act} {m : X} (h : ARep c K A m) (t : c.Tw) : c.Tws (c.bp.toNat + 8) m.mem :=
  Env.Tws.of t h.hi (Nat.le_refl _) fun x h1 h2 => h.up x (by omega) h2

theorem getElem?_mv {l : List (Option UInt64)} {j : Nat} {w : UInt64} (h : (l.map (Option.map ρ))[j]? = some (some w)) :
    ∃ w', l[j]? = some (some w') ∧ w = ρ w' := by
  rw [List.getElem?_map] at h
  cases e : l[j]? with
  | none => rw [e] at h; cases h
  | some o =>
    rw [e] at h
    cases o with
    | none => cases h
    | some w' => cases h; exact ⟨w', rfl, rfl⟩

/-- The machine whose stack words are `ρ` of what they were, the registers `s'`'s. -/
theorem ARep.mvd {c : Ctx} {K K' : Nat → Bool} {A : Act} {m m' : X} {s' : S} {HM : Nat → UInt8} (h : ARep c K A m) (al : c.Al)
    (r4 : m'.reg 4 = m.reg 4) (r5 : m'.reg 5 = m.reg 5) (r13 : ∀ w, A.cenv = some w → m'.reg 13 = ρ w)
    (regs : ∀ v p, phys v = some p → K' v = false → m'.reg p = s'.reg v)
    (spill : ∀ v, spilled v = true → K' v = false → K v = false ∧ s'.reg v = ρ (A.s.reg v)) (hf : FlagsOk s' m')
    (heap : ∀ x, c.O x → m'.mem x.toNat = s'.mem x.toNat)
    (mem : ∀ x, (m.reg 4).toNat ≤ x → x < c.hi → m'.mem x = mvMem ρ (m.reg 4).toNat c.hi m.mem m.mem x)
    (hw : ∀ x, c.H x → m'.mem x.toNat = HM x.toNat) :
    ARep { c.mv ρ with HM := HM } K' { A.mv ρ with s := s' } m' := by
  obtain ⟨a1, a2, a3⟩ := al
  have hg := h.geo; have hb := h.bp_big; have ht := h.top; have hl := h.low
  unfold frameBytes at hg hb
  have rd : ∀ a : UInt64, a.toNat % 8 = 0 → (m.reg 4).toNat ≤ a.toNat → a.toNat + 8 ≤ c.hi → read64 m'.mem a = ρ (read64 m.mem a) :=
    fun a h0 h1 h2 => by
      rw [rd_congr (M' := mvMem ρ (m.reg 4).toNat c.hi m.mem m.mem) (by omega) fun x hx1 hx2 => mem x (by omega) (by omega)]
      exact mvMem_read h0 h1 h2 a3
  refine ⟨fun v hv hk => ?_, hf, by rw [r5]; exact h.bp, ?_, by rw [r4]; exact hl, ?_, a3, fun x hx hT => heap x ⟨hx, hT⟩,
    fun j w hj a e => ?_, fun i w hi hw a e => ?_, fun a e => ?_, fun x h1 h2 => ?_, fun j w hj a e => ?_, fun w hw => ?_, hw⟩
  · cases hp : phys v with
    | some p => rw [vget_phys hp]; exact regs v p hp hk
    | none =>
      have hs := phys_none hv hp
      obtain ⟨k, e⟩ := spill v hs hk
      have ⟨l, _⟩ := h.slotIn hs (i := 0) (by decide)
      have ⟨_, u7⟩ := h.slotIn hs (i := 7) (by decide)
      have sl := slot_toNat (m := m) hs (by rw [h.bp]; omega)
      have := spilled_range hs
      rw [h.bp] at sl
      rw [show vslot m v + (0 : Nat).toUInt64 = vslot m v from UInt64.add_zero _] at l
      rw [vget_spill hp, vslot_regs r5, rd _ (by omega) l (by omega), ← vget_spill hp, h.regs v hv k]; exact e.symm
  · show _ + frameBytes c.n + 8 * (A.stack.map _).length = c.bp.toNat
    rw [List.length_map, r4]; exact h.geo
  · show c.bp.toNat + 16 + 8 * (A.up.map _).length ≤ c.hi
    rw [List.length_map]; exact ht
  · obtain ⟨w', hj', rfl⟩ := getElem?_mv hj
    have hlt := (List.getElem?_eq_some_iff.mp hj').1
    rw [r4] at e
    rw [rd a (by omega) (by omega) (by omega), h.stk j w' hj' a e]
  · obtain ⟨w', hj', rfl⟩ := Option.map_eq_some_iff.mp hw
    have hi : i < c.n := hi
    have e : a.toNat + 96 + 8 * i = c.bp.toNat := e
    rw [rd a (by omega) (by omega) (by omega), h.slots i w' hi hj' a e]
  · have e : a.toNat + 8 = c.bp.toNat := e
    rw [rd a (by omega) (by omega) (by omega), h.rbx a e]; rfl
  · have h1 : c.bp.toNat ≤ x := h1
    have h2 : x < c.hi := h2
    rw [mem x (by omega) h2]
    exact mvMem_congr a2 a1 a3 h.up (by omega) (by omega) h1 h2
  · obtain ⟨w', hj', rfl⟩ := getElem?_mv hj
    have hlt := (List.getElem?_eq_some_iff.mp hj').1
    have e : a.toNat = c.bp.toNat + 16 + 8 * j := e
    show read64 (mvMem ρ 0 c.hi c.M0 c.M0) a = _
    rw [mvMem_read (by omega) (by omega) (by omega) a3, h.args j w' hj' a e]
  · obtain ⟨w', hj', rfl⟩ := Option.map_eq_some_iff.mp hw
    exact r13 w' hj'

/-- The machine `m`, the stack under it and its registers after a collection that made `ρ w` of each word `w`; RSP, R12, R14 and R15
are not scanned. -/
def X.mv (ρ : UInt64 → UInt64) (hi : Nat) (m : X) : X :=
  { m with reg := fun p => if p = 4 ∨ p = 12 ∨ p = 14 ∨ 15 ≤ p then m.reg p else ρ (m.reg p), mem := mvMem ρ (m.reg 4).toNat hi m.mem m.mem }

theorem ARep.mv {c : Ctx} {K : Nat → Bool} {A : Act} {m : X} (h : ARep c K A m) (al : c.Al) (r5 : ρ c.bp = c.bp) :
    ARep (c.mv ρ) K (A.mv ρ) (m.mv ρ c.hi) := by
  have hl := h.low
  refine h.mvd (HM := c.HM) (s' := (A.mv ρ).s) al rfl (show ρ (m.reg 5) = _ by rw [h.bp, r5]) (fun w hw => ?_) (fun v p hp hk => ?_)
    (fun v hs hk => ⟨hk, ?_⟩) h.flags (fun x hx => ?_) (fun x h1 h2 => rfl) fun x hx => ?_
  · show ρ (m.reg 13) = _; rw [h.cenv w hw]
  · have e : m.reg p = A.s.reg v := by
      rw [← vget_phys hp]; exact h.regs v (by unfold phys at hp; unfold okReg; split at hp <;> first | omega | cases hp) hk
    unfold phys at hp
    split at hp <;> first
      | (cases hp; done)
      | (cases hp; show ρ (m.reg _) = _; rw [e]; rfl)
      | (cases hp; exact e)
  · have := spilled_range hs
    show (if 17 ≤ v then _ else _) = _
    rw [if_neg (by omega)]
  · show mvMem _ _ _ _ _ _ = _
    rw [mvMem_out (by have := hx.1; omega)]; exact h.heap x hx.1 hx.2
  · show mvMem _ _ _ _ _ _ = _
    rw [mvMem_out (by have := hx.2.2; omega)]; exact h.hw x hx

/-! ## The collection -/

/-- The machine right after a collection. -/
theorem ARep.swept {c : Ctx} {K : Nat → Bool} {A : Act} {m : X} {z : Nat} {a : Ans} {j : X} (h : ARep c K A m)
    (hz : c.bp.toNat + 8 = c.lo + z) (sw : c.toEnv.Swept z a) :
    ARep (c.mv a.mv) K { A.mv a.mv with s := ⟨fun v => if v = 17 then a.reg 12 else if v = 18 then a.reg 14 else if 17 ≤ v then A.s.reg v else a.mv (A.s.reg v), none, none, a.oput A.s.mem⟩ }
      (m.swept a j) := by
  have hg := h.geo; have hl := h.low; have ht := h.top; have hb := h.bp_big
  unfold frameBytes at hg hb
  obtain ⟨t, ⟨a1, a2⟩, own, oth⟩ := sw
  have rr : ∀ p, p ≠ 4 → p ≠ 12 → p ≠ 14 → p < 15 → (m.swept a j).reg p = a.mv (m.reg p) := fun p h1 h2 h3 h4 => by
    show (if p = 4 ∨ 15 ≤ p then _ else if p = 12 ∨ p = 14 then _ else _) = _
    rw [if_neg (by omega), if_neg (by omega)]
  have mm : (m.swept a j).mem = mvMem a.mv (m.reg 4).toNat c.hi m.mem (a.oput m.mem) := by show mvMem _ _ a.top _ _ = _; rw [t]
  have far : ∀ x, x < (m.reg 4).toNat ∨ c.hi ≤ x → (m.swept a j).mem x = a.oput m.mem x := fun x hx => by rw [mm]; exact mvMem_out hx
  refine h.mvd (HM := c.HM) ⟨a1, by omega, h.hi⟩ rfl ?_ (fun w hw => ?_) (fun v p hp hk => ?_) (fun v hs hk => ⟨hk, ?_⟩)
    ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩ (fun x hx => ?_) (fun x h1 h2 => ?_) fun x hx => ?_
  · rw [rr 5 (by decide) (by decide) (by decide) (by decide), h.bp]
    exact own _ (by omega) (by omega)
  · rw [rr 13 (by decide) (by decide) (by decide) (by decide), h.cenv w hw]
  · have e : m.reg p = A.s.reg v := by
      rw [← vget_phys hp]; exact h.regs v (by unfold phys at hp; unfold okReg; split at hp <;> first | omega | cases hp) hk
    unfold phys at hp
    split at hp <;> first
      | (cases hp; done)
      | (cases hp; rw [rr _ (by decide) (by decide) (by decide) (by decide), e]; rfl)
      | (cases hp; rfl)
      | (cases hp; exact e)
  · have := spilled_range hs
    show (if v = 17 then _ else if v = 18 then _ else if 17 ≤ v then _ else _) = _
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rw [far _ (by have := hx.1; omega)]
    show (a.oth _).getD _ = (a.oth _).getD _
    rw [h.heap x hx.1 hx.2]
  · rw [mm]; unfold mvMem; rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1, h2⟩]
  · rw [far _ (by have := hx.2.2; omega)]
    show (a.oth _).getD _ = _
    have : a.oth x.toNat = none := Classical.byContradiction fun hn => oth _ hn x rfl hx
    rw [this]; exact h.hw x hx

theorem ARep.onStack {c : Ctx} {K : Nat → Bool} {A : Act} {m : X} (h : ARep c K A m) : c.Sk (m.reg 4) := by
  have := h.geo; have := h.low; have := h.top; unfold Env.Sk; omega

theorem mvMem_id {lo hi : Nat} {M : Nat → UInt8} : mvMem _root_.id lo hi M M = M := by
  funext x; unfold mvMem; split
  · exact congrFun (write64_same M _) x
  · rfl

theorem Ctx.mv_id {c : Ctx} : c.mv _root_.id = c := by
  show ({ c with rbx := c.rbx, M0 := mvMem _root_.id 0 c.hi c.M0 c.M0 } : Ctx) = c
  rw [mvMem_id]

/-- What the program knows of the registers at the call. -/
theorem ARep.gcG {c : Ctx} {K K1 : Nat → Bool} {A A1 : Act} {m : X} (h : ARep c K1 A1 m) (hr : A1.s.reg = A.s.reg) (hc : A1.cenv = A.cenv)
    (hk : ∀ v, v ≠ 16 → K v = false → K1 v = false) : ∀ p w, gcG K A p = some w → p < 16 ∧ m.reg p = w := by
  have kn : ∀ v p w, phys v = some p → v ≠ 16 → okReg v → known K A.s v = some w → p < 16 ∧ m.reg p = w := fun v p w hp h16 hv hw => by
    refine ⟨by unfold phys at hp; split at hp <;> cases hp <;> decide, ?_⟩
    unfold known at hw
    split at hw
    · cases hw
    · rename_i hn; cases hw; rw [← hr, ← h.regs v hv (hk v h16 (by simpa using hn)), vget_phys hp]
  intro p w hw
  unfold Mvmproof.gcG at hw
  split at hw
  all_goals first
    | (cases hw; done)
    | exact ⟨by decide, h.cenv w (hc.trans hw)⟩
    | exact kn 0 _ w rfl (by decide) (by decide) hw
    | exact kn 1 _ w rfl (by decide) (by decide) hw
    | exact kn 2 _ w rfl (by decide) (by decide) hw
    | exact kn 3 _ w rfl (by decide) (by decide) hw
    | exact kn 4 _ w rfl (by decide) (by decide) hw
    | exact kn 5 _ w rfl (by decide) (by decide) hw
    | exact kn 6 _ w rfl (by decide) (by decide) hw
    | exact kn 7 _ w rfl (by decide) (by decide) hw
    | exact kn 8 _ w rfl (by decide) (by decide) hw
    | exact kn 17 _ w rfl (by decide) (by decide) hw
    | exact kn 18 _ w rfl (by decide) (by decide) hw
    | exact kn 19 _ w rfl (by decide) (by decide) hw

/-- What the program knows of the registers and the stack at the call, `A1` the frame there: `A` with other words pushed. -/
theorem ARep.gcR {c : Ctx} {K K1 : Nat → Bool} {A A1 : Act} {m : X} {z : Nat} (h : ARep c K1 A1 m) (hr : A1.s.reg = A.s.reg) (hc : A1.cenv = A.cenv)
    (hk : ∀ v, v ≠ 16 → K v = false → K1 v = false) (hp : c.bp.toNat + 8 = c.lo + z) (al : (c.lo + z) % 8 = 0)
    (he : ∀ w, some w ∈ A.ups c.n → some w ∈ A1.ups c.n) :
    (∀ p w, (gcR c.n K A).reg p = some w → p < 16 ∧ m.reg p = w) ∧
    (∀ w, (gcR c.n K A).stk w → ∃ a : UInt64, a.toNat % 8 = 0 ∧ (m.reg 4).toNat ≤ a.toNat ∧ c.Sk (a + 7) ∧ read64 m.mem a = w) ∧ (m.reg 4).toNat % 8 = 0 := by
  refine ⟨h.gcG hr hc hk, fun w hw => ?_, by have hg := h.geo; unfold frameBytes at hg; omega⟩
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (he w hw)
  have hl := (List.getElem?_eq_some_iff.mp hj).1
  have ht := h.ups_top; have hg := h.geo; have hh := h.hi; have hlo := h.low
  unfold frameBytes at hg
  have ea : (UInt64.ofNat ((m.reg 4).toNat + 8 * j)).toNat = (m.reg 4).toNat + 8 * j := by rw [UInt64.toNat_ofNat']; omega
  refine ⟨_, by rw [ea]; omega, by rw [ea]; omega, ?_, h.ups hj ea⟩
  unfold Env.Sk
  rw [UInt64.toNat_add, ea, show (7 : UInt64).toNat = 7 from rfl]; omega

/-- A check that finds no room: at the call of the collector, the frame as it was. -/
theorem lift_gcAt {o : Op} {code : List UInt8} {base start call fin : Nat}
    (hC : CheckFrom o (kO o) code base start call fin) {m : X} (hm : m.rip = start)
    {c : Ctx} {K : Nat → Bool} {A : Act} {s' : S} (hA : ARep c K A m) (hz : c.room m 40) (ho : o.ok)
    (hu : ∀ v ∈ uses o, K v = false) (hr : reads A.s o = []) (hs : step A.s o = .gc s') (hd : defs o = []) :
    Reaches code base (fun m' => m'.rip = call ∧ ARep c (kAfter o K) { A with s := A.s.clobber } m') m := by
  have hl := step_local hA.agree ho hu (by rw [hr]; intro p hp; cases hp)
  rw [hs] at hl
  cases h0 : step (full A.s m) o with
  | gc s0' =>
    refine ((hC m (full A.s m) hm fun v _ _ => rfl).2 _ h0).mono fun m' ⟨r, V, F, Fr⟩ => ⟨r, ?_⟩
    have ag : Agree (kdef (defs o) K) c.O A.s.clobber (full A.s m).clobber :=
      ⟨fun v hv hk => hA.agree.reg v hv (by simpa [kdef, hd] using hk), hA.agree.mem, rfl, rfl⟩
    rw [step_gc h0] at V F
    exact hA.frame hz ag rfl V F Fr
  | next _ => rw [h0] at hl; exact hl.elim
  | jump _ => rw [h0] at hl; exact hl.elim
  | undef => rw [h0] at hl; exact hl.elim

theorem ARep.act {c : Ctx} {K : Nat → Bool} {A A' : Act} {m : X} (h : ARep c K A m) (e1 : A'.s = A.s) (e2 : A'.stack = A.stack)
    (e3 : A'.slot = A.slot) (e4 : A'.up = A.up) (e5 : A'.cenv = A.cenv) : ARep c K A' m := by
  obtain ⟨s, st, sl, up, cv, a1, a2, a3, a4, a5⟩ := A
  obtain ⟨s', st', sl', up', cv', b1, b2, b3, b4, b5⟩ := A'
  dsimp only at e1 e2 e3 e4 e5
  subst e1 e2 e3 e4 e5
  exact ⟨h.regs, h.flags, h.bp, h.geo, h.low, h.top, h.hi, h.heap, h.stk, h.slots, h.rbx, h.up, h.args, h.cenv, h.hw⟩

section
variable {κ : Nat → Ans} {code : List UInt8} {base : Nat} {c : Ctx} {K : Nat → Bool} {A : Act} {m : X} {l : List KEv} {z : Nat}

/-- From the call of the collector to after it, the frame at the call being `A1`: `A` with other words pushed. -/
theorem call_swept {Q : X → List KEv → Prop} {K1 : Nat → Bool} {A1 : Act} (h : ARep c K1 A1 m) (hz : c.bp.toNat + 8 = c.lo + z)
    (hc : CallAt code base m) (sw : c.toEnv.Swept z (κ A.w.length)) (e1 : A1.s = A.s.clobber) (e2 : A1.cenv = A.cenv)
    (he : ∀ w, some w ∈ A.ups c.n → some w ∈ A1.ups c.n) (hk : ∀ v, v ≠ 16 → K v = false → K1 v = false) (hsb : m.sb = A.sb) (tw : c.Tw) (hlg : LogOk c.O c.Sk c.fs c.V A.w l)
    (next : ∀ m2 l2, m2.rip = m.rip + 5 → m2.sb = A.sb → LogOk c.O c.Sk c.fs c.V (A.swept c.n K (κ A.w.length)).w l2 →
      ARep (c.mv (κ A.w.length).mv) K1 { A1.mv (κ A.w.length).mv with s := (A.swept c.n K (κ A.w.length)).s } m2 → ReachesK κ code base Q m2 l2) :
    ReachesK κ code base Q m l := by
  refine .gc hc fun j => ?_
  rw [hlg.length]
  have g := h.gcR (by rw [e1]; rfl) e2 hk hz sw.al.2 he
  refine next _ _ rfl hsb ⟨⟨g.1, fun x hx => ?_, hsb, h.onStack, g.2.1, g.2.2, (h.tws tw).2⟩, hlg⟩ ?_
  · rw [h.heap x hx.1 hx.2, e1]; rfl
  · have := h.swept (j := j) hz sw
    rw [e1] at this; exact this

/-- One check through RAX, or none, and the check again after the collection if the code has one. -/
theorem sweep_rax {o : Op} {call fin : Nat} {again : Bool} (hn : o.isStore = false) (C1 : CheckFrom o (kO o) code base m.rip call fin)
    (C2 : again = true → ∃ c2, CheckFrom o (kO o) code base (call + 5) c2 fin) (C0 : again = false → call + 5 = fin)
    (hcall : ∀ m1 : X, m1.rip = call → CallAt code base m1) (hA : ARep c K A m) (hz : c.room m 40) (hp : c.bp.toNat + 8 = c.lo + z)
    (hok : o.ok) (hu : ∀ v ∈ uses o, K v = false) (hr : ∀ s, reads s o = []) (hd : defs o = [])
    (hk : ∀ v, v ≠ 16 → K v = false → kAfter o K v = false) (hk2 : ∀ v, kAfter o K v = false → kAfter o (kAfter o K) v = false)
    (hu2 : ∀ v ∈ uses o, kAfter o K v = false) {s' s2 : S} (hst : step A.s o = .gc s') (sw : c.toEnv.Swept z (κ A.w.length))
    (hst2 : step (A.swept c.n K (κ A.w.length)).s o = .next s2) (hs2 : s2 = (A.swept c.n K (κ A.w.length)).s)
    (hsb : m.sb = A.sb) (tw : c.Tw) (hlg : LogOk c.O c.Sk c.fs c.V A.w l) :
    ReachesK κ code base (fun m' l' => m'.rip = fin ∧ m'.sb = A.sb ∧ LogOk c.O c.Sk c.fs c.V (A.swept c.n K (κ A.w.length)).w l' ∧
      ARep (c.mv (κ A.w.length).mv) (kAfter o K) { A.swept c.n K (κ A.w.length) with s := s2 } m') m l := by
  refine (lift_gcAt C1 rfl hA hz hok hu (hr _) hst hd).keepX.transK fun m1 ⟨⟨r1, h1⟩, e⟩ => ?_
  refine call_swept (A := A) (K := K) h1 hp (hcall m1 r1) sw rfl rfl (fun _ h => h) hk (e.sb.trans hsb) tw hlg fun m2 l2 r2 sb2 lg2 h2 => ?_
  cases again with
  | false => exact .done ⟨by rw [r2, r1]; exact C0 rfl, sb2, lg2, h2.act hs2 rfl rfl rfl rfl⟩
  | true =>
    obtain ⟨c2, C2⟩ := C2 rfl
    have hz2 : (c.mv (κ A.w.length).mv).room m2 40 := by
      have g1 := hA.geo; have g2 := h2.geo
      have g2 : (m2.reg 4).toNat + frameBytes c.n + 8 * (A.stack.map _).length = c.bp.toNat := g2
      rw [List.length_map] at g2
      unfold Env.room at hz ⊢; show c.lo + 40 ≤ _; omega
    refine (lift_check hn C2 (r2.trans (by rw [r1])) h2 hz2 hok hu2 (hr _) hst2).keepX.monoK fun m3 ⟨⟨r3, h3⟩, e3⟩ => ?_
    exact ⟨r3, e3.sb.trans sb2, lg2, (h3.mono fun v _ hv => hk2 v hv).act rfl rfl rfl rfl rfl⟩

/-- The count popped back into RAX. -/
theorem ARep.popVR {K1 : Nat → Bool} {A2 : Act} {m2 m3 : X} {w : UInt64} {st : List (Option UInt64)} (h : ARep c K1 A2 m2)
    (hs : A2.stack = some w :: st) (hr : m3.reg = upd (upd m2.reg 4 (m2.reg 4 + 8)) 0 w) (hm : m3.mem = m2.mem) (hw : A2.s.reg 16 = w)
    (hf : FlagsOk A2.s m3) (hk : ∀ v, v ≠ 16 → K v = false → K1 v = false) : ARep c K { A2 with stack := st } m3 := by
  have h' := h.drop (m' := { m2 with reg := upd m2.reg 4 (m2.reg 4 + 8) }) hs rfl rfl rfl
  refine h'.regw (p := 0) (by decide) hr hm (fun v hv hk' => ?_) hf rfl
  by_cases h16 : v = 16
  · subst h16; rw [vget_phys (show phys 16 = some 0 from rfl), hr, upd_eq]; exact hw.symm
  · rw [vget_of_reg (m := { m2 with reg := upd m2.reg 4 (m2.reg 4 + 8) }) (p := 0) (by decide) hr hm v, if_neg fun h0 => h16 (phys_zero h0)]
    exact h'.regs v hv (hk v h16 hk')

/-- **A GC check that finds no room, and the collection**: on after the check, everything the frame holds moved. -/
theorem sweep_ok {gc : Bool} {ent obj adr : Nat → Nat} {a b : Nat} {o : Op} {s' s2 : S}
    (hI : InsAt code base gc ent obj adr a b (.op o)) (hm : m.rip = a) (hA : ARep c K A m) (hz : c.room m 40)
    (hp : c.bp.toNat + 8 = c.lo + z) (hok : o.ok) (hu : ∀ v ∈ uses o, K v = false) (hst : step A.s o = .gc s')
    (sw : c.toEnv.Swept z (κ A.w.length)) (hst2 : step (A.swept c.n K (κ A.w.length)).s o = .next s2) (hsb : m.sb = A.sb) (tw : c.Tw) (hlg : LogOk c.O c.Sk c.fs c.V A.w l) :
    ReachesK κ code base (fun m' l' => m'.rip = b ∧ m'.sb = A.sb ∧ LogOk c.O c.Sk c.fs c.V (A.swept c.n K (κ A.w.length)).w l' ∧
      ARep (c.mv (κ A.w.length).mv) (kAfter o K) { A.swept c.n K (κ A.w.length) with s := s2 } m') m l := by
  subst hm
  have at_ : ∀ {n : Nat} {g r : List UInt8} {m' : X}, CallsGc (m.rip + n) g → base ≤ m.rip → code.drop (m.rip + n - base) = 0xE8 :: g ++ r →
      m'.rip = m.rip + n → CallAt code base m' := fun hg hb hd h => by
    obtain ⟨t, ht, hA⟩ := hg
    exact ⟨by omega, _, by rw [h, hd]; exact ht _, hA⟩
  cases o <;> first | (simp only [step, branch] at hst; (try split at hst) <;> cases hst; done) | skip
  case gcCheck =>
    obtain ⟨g, ⟨hg, hgc⟩, hb, he, rest, hd⟩ := hI
    have l14 : (gcCheckT (0xE8 :: g)).length = 14 := by
      rw [show gcCheckT (0xE8 :: g) = checkT [] 12 5 (0xE8 :: g) from rfl, checkT_length, List.length_cons, hg]; rfl
    have hs2 := (check_next (e := (A.swept c.n K (κ A.w.length)).s.reg 17) hst2).2
    refine sweep_rax (again := false) (call := m.rip + 9) rfl (by rw [he, l14]; exact gcCheck_impl hb hd) (fun h => nomatch h) (fun _ => by rw [he, l14])
      (fun m1 r1 => at_ hgc hb (r := rest) ?_ r1) hA hz hp hok hu (fun _ => rfl) rfl (fun v _ h => ?_) (fun v h => ?_) (fun v h => ?_) hst sw hst2 hs2 hsb tw hlg
    · exact drop_at (pre := eAlu Alu.cmp.opc 12 14 ++ eJccTo 12 5) hb (by rw [hd]; simp only [gcCheckT, checkT, List.append_assoc, List.nil_append]; rfl)
    · simpa [kAfter, kdef, kO, defs] using h
    · simpa [kAfter, kdef, kO, defs] using h
    · simpa [kAfter, kdef, kO, defs] using hu v h
  case gcCheckN n ex =>
    obtain ⟨g, ge, ⟨hg, hgc⟩, hge, hb, he, rest, hd⟩ := hI
    obtain ⟨l1, r', e, hl⟩ := checksT_call (pre := eLea 0 12 n) (g := g) (ge := ge)
    have hs2 := (check_next (e := (A.swept c.n K (κ A.w.length)).s.reg 17 + UInt64.ofNat n) hst2).2
    have C := gcCheckN_impl (ex := ex) hok.1 hok.2 (congrArg (· + 1) hg) hge hb hd
    refine sweep_rax (again := ge.isSome) rfl (by rw [he]; exact C.1) (fun h => ⟨_, by rw [he]; exact C.2 (by rintro rfl; cases h)⟩) (fun h => ?_)
      (fun m1 r1 => at_ hgc hb (r := r' ++ rest) ?_ r1) hA hz hp hok hu (fun _ => rfl) rfl (fun v h16 h => ?_) (fun v h => ?_) (fun v h => ?_) hst sw hst2 hs2 hsb tw hlg
    · cases ge with
      | some _ => cases h
      | none => rw [he]; show _ = m.rip + (checkT _ _ _ _).length; rw [checkT_length, List.length_cons, hg]; omega
    · rw [← hl]
      exact drop_at hb (by rw [hd, show gcCheckNT n (0xE8 :: g) ge = _ from e]; simp only [List.append_assoc])
    · simpa [kAfter, kdef, kO, kvr, defs, h16] using h
    · simpa [kAfter, kdef, kO, kvr, defs] using h
    · have := hu v h
      simp only [uses, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simpa [kAfter, kdef, kO, kvr, defs] using this
  case gcCheckR r kind ex =>
    obtain ⟨g, ge, ⟨hg, hgc⟩, hge, hb, he, rest, hd⟩ := hI
    obtain ⟨l1, r', e, hl⟩ := checksT_call (pre := checkEndT r kind) (g := g) (ge := ge)
    have hs2 := (check_next (e := checkEnd ((A.swept c.n K (κ A.w.length)).s.reg 17) ((A.swept c.n K (κ A.w.length)).s.reg r) kind) hst2).2
    by_cases h16 : r = 16
    · subst h16
      have k16 := hu 16 (by simp [uses]); have k17 := hu 17 (by simp [uses]); have k18 := hu 18 (by simp [uses])
      have eT : gcCheckRT 16 kind (0xE8 :: g) ge = ePush 0 ++ checksT (checkEndT 16 kind) (0xE8 :: g) ge ++ ePop 0 := rfl
      have C := gcCheckR_vr (ex := ex) (congrArg (· + 1) hg) hge hb hd
      have hd' := hd
      rw [eT, e] at hd'
      have v16 : vget m 16 = A.s.reg 16 := hA.regs 16 (by decide) k16
      have hl' := step_local hA.agree hok hu (by intro p hp; cases hp)
      rw [hst] at hl'
      cases h0 : step (full A.s m) (.gcCheckR 16 kind ex) with
      | next _ => rw [h0] at hl'; exact hl'.elim
      | jump _ => rw [h0] at hl'; exact hl'.elim
      | undef => rw [h0] at hl'; exact hl'.elim
      | gc s0' =>
        refine ((C.1 m (full A.s m) rfl hA.full_rep (hA.stackOk hz)).2 _ h0).keepX.transK ?_
        rintro m1 ⟨⟨r1, V, _, ⟨w, hr⟩, hM⟩, e1⟩
        have h1 : ARep c (fun v => K v || v == 16) { A with stack := some (A.s.reg 16) :: A.stack, s := A.s.clobber } m1 := by
          have := hA.push (m' := { m with reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (vget m 16) })
            (o := some (A.s.reg 16)) (fun x hx => by cases hx; exact v16.symm) (by unfold Env.room at hz ⊢; omega) rfl rfl rfl
          refine (this.regw (k' := fun v => K v || v == 16) (s' := A.s.clobber) (p := 0) (w := w) (by decide) hr hM (fun v hv hk => ?_) (flags_clobber _ _) rfl).act rfl rfl rfl rfl rfl
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hk
          refine (V v hv (by simp [kvr, hk.2])).trans ?_
          rw [step_gc h0]; exact hA.regs v hv hk.1
        refine call_swept (A := A) (K := K) h1 hp (at_ (by rwa [if_pos rfl] at hgc) hb (r := r' ++ (ePop 0 ++ rest)) ?_ r1) sw rfl rfl (fun w h => by rw [Act.ups_push (A := A) (A1 := { A with stack := some (A.s.reg 16) :: A.stack, s := A.s.clobber }) rfl rfl rfl]; exact .tail _ h)
          (fun v h h' => by simp [h, h']) (e1.sb.trans hsb) tw hlg fun m2 l2 r2 sb2 lg2 h2 => ?_
        · rw [← hl, ← show (ePush 0 ++ l1).length = 1 + l1.length by rw [List.length_append]; rfl]
          exact drop_at hb (by rw [hd']; simp only [List.append_assoc])
        have hk1 : ∀ v, v ≠ 16 → K v = false → (K v || v == 16) = false := fun v h h' => by simp [h, h']
        have kA : ∀ v, kAfter (.gcCheckR 16 kind ex) K v = false → K v = false := fun v h => by simpa [kAfter, kdef, kO, defs] using h
        have fin : ∀ m3 : X, m3.reg = upd (upd m2.reg 4 (m2.reg 4 + 8)) 0 ((κ A.w.length).mv (A.s.reg 16)) → m3.mem = m2.mem →
            ARep (c.mv (κ A.w.length).mv) (kAfter (.gcCheckR 16 kind ex) K) { A.swept c.n K (κ A.w.length) with s := s2 } m3 := fun m3 e1 e2 =>
          ((h2.popVR (K := K) (st := A.stack.map (Option.map (κ A.w.length).mv)) rfl e1 e2 rfl ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩ hk1).mono
            fun v _ h => kA v h).act hs2 rfl rfl rfl rfl
        have top := h2.peek (w := (κ A.w.length).mv (A.s.reg 16)) (st := A.stack.map (Option.map (κ A.w.length).mv)) rfl
        have L2 := checkEndT_length 16 kind
        cases ge with
        | none =>
          have dd : code.drop (m2.rip - base) = ePop 0 ++ rest := by
            rw [r2, r1]
            have := drop_at (tl := ePop 0 ++ rest) (pre := ePush 0 ++ checksT (checkEndT 16 kind) (0xE8 :: g) none) hb (by rw [hd, eT]; simp only [List.append_assoc])
            rw [← this]; congr 1
            rw [List.length_append, show checksT (checkEndT 16 kind) (0xE8 :: g) none = checkT (checkEndT 16 kind) 0 5 (0xE8 :: g) from rfl, checkT_length,
              List.length_cons, hg, show (ePush 0).length = 1 from rfl]; omega
          refine (seg_pop (r := 0) (by decide) (by decide) code rest base _ (by omega) dd m2 rfl).keepX.monoK fun m3 ⟨⟨r3, h3⟩, e3⟩ => ⟨?_, e3.sb.trans sb2, lg2, fin m3 (by rw [h3, top]) (by rw [h3])⟩
          rw [r3, r2, r1, he, eT, List.length_append, List.length_append, show checksT (checkEndT 16 kind) (0xE8 :: g) none = checkT (checkEndT 16 kind) 0 5 (0xE8 :: g) from rfl, checkT_length,
              List.length_cons, hg, show (ePush 0).length = 1 from rfl]; omega
        | some cc =>
          have s17 : vget m2 17 = (A.swept c.n K (κ A.w.length)).s.reg 17 := h2.regs 17 (by decide) (hk1 17 (by decide) k17)
          have s18 : vget m2 18 = (A.swept c.n K (κ A.w.length)).s.reg 18 := h2.regs 18 (by decide) (hk1 18 (by decide) k18)
          have hlt := (check_next (e := checkEnd ((A.swept c.n K (κ A.w.length)).s.reg 17) ((A.swept c.n K (κ A.w.length)).s.reg 16) kind) hst2).1
          let sm : S := ⟨fun v => if v = 16 then (κ A.w.length).mv (A.s.reg 16) else vget m2 v, none, none, m2.mem⟩
          have hs : step sm (.gcCheckR 16 kind ex) = .next sm.clobber := by
            show check sm (checkEnd (vget m2 17) ((κ A.w.length).mv (A.s.reg 16)) kind) = _
            unfold check
            rw [if_pos]
            show slt _ (vget m2 18) = true
            rw [s17, s18]; exact hlt
          refine (((C.2 (by simp)) m2 sm (by rw [r2, r1]) (fun v hv hk => ?_) top).1 _ hs).keepX.monoK fun m3 ⟨⟨r3, _, _, h3, h4⟩, e3⟩ =>
            ⟨r3.trans he.symm, e3.sb.trans sb2, lg2, fin m3 h3 h4⟩
          show _ = if v = 16 then _ else _
          rw [if_neg (by simpa [kvr] using hk)]
    · have e' : kO (.gcCheckR r kind ex) = kvr := by funext v; simp [kO, kvr, h16]
      have C := gcCheckR_impl (kind := kind) (ex := ex) hok h16 (congrArg (· + 1) hg) hge hb hd
      have hT : gcCheckRT r kind (0xE8 :: g) ge = checksT (checkEndT r kind) (0xE8 :: g) ge := by
        have hr0 : phys r ≠ some 0 := fun h => h16 (phys_zero h)
        unfold gcCheckRT; rw [if_neg hr0, if_neg hr0, List.nil_append, List.append_nil]
      have kr : ∀ (K' : Nat → Bool) v, kAfter (.gcCheckR r kind ex) K' v = (K' v || v == 16) := fun K' v => by
        simp only [kAfter, e']; simp [kdef, kvr, defs]
      refine sweep_rax (again := ge.isSome) rfl (by rw [he, e']; exact C.1) (fun h => ⟨_, by rw [he, e']; exact C.2 (by rintro rfl; cases h)⟩) (fun h => ?_)
        (fun m1 r1 => at_ (by rwa [if_neg h16, Nat.zero_add] at hgc) hb (r := r' ++ rest) ?_ r1) hA hz hp hok hu (fun _ => rfl) rfl (fun v h16 h => ?_) (fun v h => ?_) (fun v h => ?_) hst sw hst2 hs2 hsb tw hlg
      · cases ge with
        | some _ => cases h
        | none => rw [he, hT]; show _ = m.rip + (checkT _ _ _ _).length; rw [checkT_length, List.length_cons, hg]; omega
      · rw [← hl]
        exact drop_at hb (by rw [hd, hT, e]; simp only [List.append_assoc])
      · rw [kr]; simp [h, h16]
      · rw [kr] at h ⊢; rw [kr]; simpa using h
      · have := hu v h
        simp only [uses, List.mem_cons, List.not_mem_nil, or_false] at h
        rw [kr]
        rcases h with rfl | rfl | rfl <;> simp [this, h16]

/-- A check that finds no room comes to its call of the collector, the frame `A` there but for words pushed on it. -/
theorem gcCall_ok {gc : Bool} {ent obj adr : Nat → Nat} {a b : Nat} {o : Op} {s' : S}
    (hI : InsAt code base gc ent obj adr a b (.op o)) (hm : m.rip = a) (hA : ARep c K A m) (hz : c.room m 40)
    (hok : o.ok) (hu : ∀ v ∈ uses o, K v = false) (hst : step A.s o = .gc s') :
    Reaches code base (fun m' => CallAt code base m' ∧ ∃ K1 A1, ARep c K1 A1 m' ∧ A1.s = A.s.clobber ∧ A1.cenv = A.cenv ∧
      (∀ w, some w ∈ A.ups c.n → some w ∈ A1.ups c.n) ∧ ∀ v, v ≠ 16 → K v = false → K1 v = false) m := by
  subst hm
  have at_ : ∀ {n : Nat} {g r : List UInt8} {m' : X}, CallsGc (m.rip + n) g → base ≤ m.rip → code.drop (m.rip + n - base) = 0xE8 :: g ++ r →
      m'.rip = m.rip + n → CallAt code base m' := fun hg hb hd h => by
    obtain ⟨t, ht, hA⟩ := hg
    exact ⟨by omega, _, by rw [h, hd]; exact ht _, hA⟩
  cases o <;> first | (simp only [step, branch] at hst; (try split at hst) <;> cases hst; done) | skip
  case gcCheck =>
    obtain ⟨g, ⟨hg, hgc⟩, hb, he, rest, hd⟩ := hI
    refine (lift_gcAt (gcCheck_impl hb hd) rfl hA hz hok hu rfl hst rfl).mono fun m' ⟨r, h⟩ =>
      ⟨at_ hgc hb (r := rest) ?_ r, _, _, h, rfl, rfl, fun _ h => h, fun v _ hk => by simpa [kAfter, kdef, kO, defs] using hk⟩
    exact drop_at (pre := eAlu Alu.cmp.opc 12 14 ++ eJccTo 12 5) hb (by rw [hd]; simp only [gcCheckT, checkT, List.append_assoc, List.nil_append]; rfl)
  case gcCheckN n ex =>
    obtain ⟨g, ge, ⟨hg, hgc⟩, hge, hb, he, rest, hd⟩ := hI
    obtain ⟨l1, r', e, hl⟩ := checksT_call (pre := eLea 0 12 n) (g := g) (ge := ge)
    refine (lift_gcAt (gcCheckN_impl (ex := ex) hok.1 hok.2 (congrArg (· + 1) hg) hge hb hd).1 rfl hA hz hok hu rfl hst rfl).mono fun m' ⟨r, h⟩ =>
      ⟨at_ hgc hb (r := r' ++ rest) ?_ r, _, _, h, rfl, rfl, fun _ h => h, fun v h16 hk => by simpa [kAfter, kdef, kO, kvr, defs, h16] using hk⟩
    rw [← hl]
    exact drop_at hb (by rw [hd, show gcCheckNT n (0xE8 :: g) ge = _ from e]; simp only [List.append_assoc])
  case gcCheckR r kind ex =>
    obtain ⟨g, ge, ⟨hg, hgc⟩, hge, hb, he, rest, hd⟩ := hI
    obtain ⟨l1, r', e, hl⟩ := checksT_call (pre := checkEndT r kind) (g := g) (ge := ge)
    by_cases h16 : r = 16
    · subst h16
      have k16 := hu 16 (by simp [uses])
      have hd' := hd
      rw [show gcCheckRT 16 kind (0xE8 :: g) ge = ePush 0 ++ checksT (checkEndT 16 kind) (0xE8 :: g) ge ++ ePop 0 from rfl, e] at hd'
      have v16 : vget m 16 = A.s.reg 16 := hA.regs 16 (by decide) k16
      have hl' := step_local hA.agree hok hu (by intro p hp; cases hp)
      rw [hst] at hl'
      cases h0 : step (full A.s m) (.gcCheckR 16 kind ex) with
      | next _ => rw [h0] at hl'; exact hl'.elim
      | jump _ => rw [h0] at hl'; exact hl'.elim
      | undef => rw [h0] at hl'; exact hl'.elim
      | gc s0' =>
        refine (((gcCheckR_vr (ex := ex) (congrArg (· + 1) hg) hge hb hd).1 m (full A.s m) rfl hA.full_rep (hA.stackOk hz)).2 _ h0).mono ?_
        rintro m1 ⟨r1, V, _, ⟨w, hr⟩, hM⟩
        have h1 : ARep c (fun v => K v || v == 16) { A with stack := some (A.s.reg 16) :: A.stack, s := A.s.clobber } m1 := by
          have := hA.push (m' := { m with reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (vget m 16) })
            (o := some (A.s.reg 16)) (fun x hx => by cases hx; exact v16.symm) (by unfold Env.room at hz ⊢; omega) rfl rfl rfl
          refine (this.regw (k' := fun v => K v || v == 16) (s' := A.s.clobber) (p := 0) (w := w) (by decide) hr hM (fun v hv hk => ?_) (flags_clobber _ _) rfl).act rfl rfl rfl rfl rfl
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hk
          refine (V v hv (by simp [kvr, hk.2])).trans ?_
          rw [step_gc h0]; exact hA.regs v hv hk.1
        refine ⟨at_ (by rwa [if_pos rfl] at hgc) hb (r := r' ++ (ePop 0 ++ rest)) ?_ r1, _, _, h1, rfl, rfl, fun w h => by rw [Act.ups_push (A := A) (A1 := { A with stack := some (A.s.reg 16) :: A.stack, s := A.s.clobber }) rfl rfl rfl]; exact .tail _ h, fun v h h' => by simp [h, h']⟩
        rw [← hl, ← show (ePush 0 ++ l1).length = 1 + l1.length by rw [List.length_append]; rfl]
        exact drop_at hb (by rw [hd']; simp only [List.append_assoc])
    · have e' : kO (.gcCheckR r kind ex) = kvr := by funext v; simp [kO, kvr, h16]
      have C := gcCheckR_impl (kind := kind) (ex := ex) hok h16 (congrArg (· + 1) hg) hge hb hd
      have hr0 : phys r ≠ some 0 := fun h => h16 (phys_zero h)
      refine (lift_gcAt (o := .gcCheckR r kind ex) (call := m.rip + ((checkEndT r kind).length + 9)) (by rw [e']; exact C.1) rfl hA hz hok hu rfl hst rfl).mono fun m' ⟨rp, h⟩ =>
        ⟨at_ (by rwa [if_neg h16, Nat.zero_add] at hgc) hb (r := r' ++ rest) ?_ rp, _, _, h, rfl, rfl, fun _ h => h,
          fun v h h' => by simp only [kAfter, e']; simp [kdef, kvr, defs, h, h']⟩
      rw [← hl]
      exact drop_at hb (by rw [hd, show gcCheckRT r kind (0xE8 :: g) ge = checksT (checkEndT r kind) (0xE8 :: g) ge by
        unfold gcCheckRT; rw [if_neg hr0, if_neg hr0, List.nil_append, List.append_nil], e]; simp only [List.append_assoc])

/-- The same, and the collection, whatever it did: the event is in the log. -/
theorem sweepOff_ok {Q : X → List KEv → Prop} {gc : Bool} {ent obj adr : Nat → Nat} {a b : Nat} {o : Op} {s' : S}
    (hI : InsAt code base gc ent obj adr a b (.op o)) (hm : m.rip = a) (hA : ARep c K A m) (hz : c.room m 40)
    (hok : o.ok) (hu : ∀ v ∈ uses o, K v = false) (hst : step A.s o = .gc s') (hsb : m.sb = A.sb) (tw : c.Tw) (hlg : LogOk c.O c.Sk c.fs c.V A.w l)
    (hp : c.bp.toNat + 8 = c.lo + z) (al : (c.lo + z) % 8 = 0) (hQ : ∀ m' l', LogOk c.O c.Sk c.fs c.V (.gc (Mvmproof.gcR c.n K A) A.s.mem A.sb :: A.w) l' → Q m' l') : ReachesK κ code base Q m l :=
  (gcCall_ok hI hm hA hz hok hu hst).keepX.transK fun m1 ⟨⟨hc, K1, A1, h, e1, e2, he, hk⟩, e⟩ => .gc hc fun j => .done (hQ _ _
    ⟨⟨(h.gcR (by rw [e1]; rfl) e2 hk hp al he).1, fun x hx => by rw [h.heap x hx.1 hx.2, e1]; rfl, e.sb.trans hsb, h.onStack, (h.gcR (by rw [e1]; rfl) e2 hk hp al he).2.1, (h.gcR (by rw [e1]; rfl) e2 hk hp al he).2.2, (h.tws tw).2⟩, hlg⟩)
end

end Mvmproof
