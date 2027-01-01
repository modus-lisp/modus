import Mvmproof.Proofs.Stack
import Mvmproof.Proofs.Local
import Mvmproof.Proofs.GcCheck
import Mvmproof.Proofs.U8
import Mvmproof.Proofs.ShVar

/-!
# The earlier theorems, inside an activation

`lift_plain`, `lift_gc`, `lift_branch`: every instruction proved so far, run from a machine
state that represents an activation (`ARep`), ends in one that represents the activation after
it: the pushed words, the frame slots, the saved registers and the return address are as they
were.  No template is proved again: the theorems of slices 1-5 are applied to the spec state
that knows everything (its registers are `vget m`, its memory is the machine's), and
`step_local` carries the result to the program's state, which knows less.
-/
namespace Mvmproof
variable [Gca]

/-- A byte of the program's own memory: not in the stack, not in the collector's tables. -/
def Env.O (c : Env) (x : UInt64) : Prop := (x.toNat < c.lo ∨ c.hi ≤ x.toNat) ∧ ¬ c.T x

/-- The collector's own tables: the handler stack's bytes are not the collector's. -/
def Env.G (c : Env) (x : UInt64) : Prop := c.T x ∧ ¬ c.H x ∧ c.tab x

/-- The collector's tables are outside the stack. -/
def Env.Apart (c : Env) : Prop := ∀ x, c.T x → x.toNat < c.lo ∨ c.hi ≤ x.toNat

/-- The words that say where the tables are, are the program's own (they are in its memory). -/
def Env.Cfg (c : Env) : Prop := ∀ a ∈ cfgWords, ∀ i : Nat, i < 8 → c.O (a + i.toUInt64)

/-- The vregs a template loses. -/
def kO : Op → Nat → Bool
  | .mov d _ | .li d _ | .add d _ _ | .sub d _ _ | .adds d _ _ | .subs d _ _ | .band d _ _
  | .bor d _ _ | .bxor d _ _ | .mul d _ _ | .neg d _ | .inc d | .dec d
  | .shl d _ _ | .shr d _ _ | .sar d _ _ | .shlv d _ _ | .sarv d _ _ | .car d _ | .cdr d _ | .objRef d _ _
  | .objTag d _ | .consp d _ | .atom d _ | .objSubtag d _ | .arrayLen d _ => clob d
  | .div d _ _ | .mod d _ _ => kdiv d
  | .load d a _ => kload d a
  | .aref d o _ => karef d o
  | .aset o _ v => kaset o v
  | .u8ref d _ _ => fun v => v == 16 && v != d
  | .u8set .. => fun v => v == 16
  | .cons d a b => kalloc (spilled a || spilled b) d
  | .allocCons d => kalloc false d
  | .allocObj d _ _ | .sapNew d _ | .allocVec _ d _ => kalloc true d
  | .gcCheckN .. => kvr
  | .gcCheckR r _ _ => fun v => r != 16 && v == 16
  | _ => fun _ => false

/-- The vregs not known after `o`. -/
def kAfter (o : Op) (K : Nat → Bool) : Nat → Bool := fun v => kdef (defs o) K v || kO o v

/-- The ops whose templates differ with the collector on. -/
def Op.marked : Op → Bool
  | .setcar .. | .setcdr .. | .objSet .. | .aset .. | .cons .. | .allocCons _ | .allocObj .. | .sapNew .. | .allocVec .. => true
  | _ => false

/-- The state after `o`: with the collector on a store loses the flags, so none of the builds
promises them after one. -/
def outS (o : Op) (s : S) : S := if o.marked then s.clobber else s

/-- `o` may run in `s`: what it reads is known, and the memory it touches is the program's. With
the collector on, its marks land in the tables. -/
structure Can (gc : Bool) (c : Env) (K : Nat → Bool) (s : S) (o : Op) : Prop where
  ok : o.ok
  uses : ∀ v ∈ uses o, K v = false
  rd : ∀ p ∈ reads s o, ∀ i : Nat, i < p.2 → c.O (p.1 + i.toUInt64)
  wr : ∀ p ∈ writes s o, ∀ i : Nat, i < p.2 → c.O (p.1 + i.toUInt64)
  cfg : gc = true → ∀ p ∈ writes s o, ∀ i : Nat, i < p.2 → ∀ a ∈ cfgWords, 8 ≤ (p.1 + i.toUInt64 - a).toNat
  marks : gc = true → MarksIn c.G s s.mem o

/-- The bits `o` sets: a new object's start bit, and a cons's kind bit too. -/
def Op.kinds : Op → List Bool
  | .cons .. | .allocCons _ => [false, true]
  | .allocObj .. | .sapNew .. | .allocVec .. => [false]
  | _ => []

/-- The byte is in a bitmap word that `o` sets a bit in. -/
def MarkAt (o : Op) (s : S) (M : Nat → UInt8) (x : UInt64) : Prop := ∃ k ∈ o.kinds, (x - bitWord k M (s.reg 17)).toNat < 8

/-- `Can`, of an allocation whose marks land in bytes the program follows: they are not where the object goes, nor in the words
that say where the bitmaps are. -/
structure CanM (c : Env) (K : Nat → Bool) (s : S) (o : Op) : Prop where
  ok : o.ok
  uses : ∀ v ∈ uses o, K v = false
  wr : ∀ p ∈ writes s o, ∀ i : Nat, i < p.2 → c.O (p.1 + i.toUInt64)
  cfg : ∀ p ∈ writes s o, ∀ i : Nat, i < p.2 → ∀ a ∈ cfgWords, 8 ≤ (p.1 + i.toUInt64 - a).toNat
  marks : ∀ x, MarkAt o s s.mem x → c.O x ∧ (∀ a ∈ cfgWords, 8 ≤ (x - a).toNat) ∧ ∀ p ∈ writes s o, p.2 ≤ (x - p.1).toNat

/-- The state after it: the bits are set. -/
def outM (o : Op) (s s' : S) : S := { s'.clobber with mem := markM o s s'.mem }

/-! ## What an instruction leaves alone -/

/-- A byte outside `writes s o` is unchanged. -/
theorem step_writes {s s' : S} {o : Op} (h : step s o = .next s') {x : UInt64}
    (hx : ∀ p ∈ writes s o, p.2 ≤ (x - p.1).toNat) : s'.mem x.toNat = s.mem x.toNat := by
  by_cases hn : o.isStore = false
  · rw [step_mem hn h]
  · cases o with
    | allocVec k d r =>
      simp only [writes, List.mem_singleton, forall_eq] at hx
      simp only [step] at h
      split at h
      · rename_i hc; cases h
        show k.mem s.mem (s.reg 17) _ _ = _
        obtain ⟨b1, b2, b3⟩ := k.bytes_bounds hc.1
        unfold Vec.mem
        by_cases hk : k = .string
        · simp only [hk, ite_true] at hx ⊢; exact write64_other _ _ _ x hx
        · simp only [hk, ite_false] at hx ⊢
          rw [zeroW_other _ x _ _ (far_add (by omega)), write64_other _ _ _ x (by omega)]
      · cases h
    | setcar a b | setcdr a b | objSet a i b | aset a i b =>
      simp only [writes, List.mem_singleton, forall_eq] at hx
      cases h; exact write64_other _ _ _ x hx
    | store a r w =>
      simp only [writes, List.mem_singleton, forall_eq] at hx
      cases h; exact writeN_other _ _ _ _ x hx
    | u8set a i r =>
      simp only [writes, List.mem_singleton, forall_eq] at hx
      cases h; exact writeN_other _ _ _ _ x hx
    | cons d a b =>
      simp only [writes, List.mem_singleton, forall_eq] at hx
      cases h
      show write64 (write64 _ _ _) _ _ _ = _
      rw [write64_other _ _ _ x (far_add (by omega)), write64_other _ _ _ x (by omega)]
    | sapNew d a =>
      simp only [writes, List.mem_singleton, forall_eq] at hx
      cases h
      have f : ∀ c : UInt64, c.toNat ≤ 24 → 8 ≤ (x - (s.reg 17 + c)).toNat := by
        intro c hc; have := hx; have := UInt64.toNat_lt x; have := UInt64.toNat_lt (s.reg 17)
        simp only [UInt64.toNat_sub, UInt64.toNat_add] at *; omega
      show write64 (write64 (write64 (write64 _ _ _) _ _) _ _) _ _ _ = _
      rw [write64_other _ _ _ x (f 24 (by decide)), write64_other _ _ _ x (f 16 (by decide)), write64_other _ _ _ x (f 8 (by decide)), write64_other _ _ _ x (by omega)]
    | allocObj d n st =>
      simp only [writes, List.mem_singleton, forall_eq] at hx
      cases h
      show zeroW (write64 _ _ _) _ _ _ = _
      rw [zeroW_other _ x _ _ (far_add (by omega)), write64_other _ _ _ x (by omega)]
    | _ => exact absurd rfl hn

/-- A byte far from `x` in the sense of the stores, from one in another region. -/
theorem outside {a x : UInt64} {w : Nat} (h : ∀ i : Nat, i < w → a + i.toUInt64 ≠ x) : w ≤ (x - a).toNat := by
  refine Classical.byContradiction fun hc => h (x - a).toNat (by omega) ?_
  rw [show (x - a).toNat.toUInt64 = x - a from UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel]

/-! ## The state that knows everything -/

def full (s : S) (m : X) : S := ⟨vget m, s.cc, s.v, m.mem⟩

section
variable {c : Ctx} {K : Nat → Bool} {A : Act} {m : X}

theorem ARep.full_rep (h : ARep c K A m) : Rep (full A.s m) m := ⟨fun _ _ _ => rfl, h.flags⟩

theorem ARep.agree (h : ARep c K A m) : Agree K c.O A.s (full A.s m) :=
  ⟨fun v hv hk => h.regs v hv hk, fun x hx => h.heap x hx.1 hx.2, rfl, rfl⟩

/-- A byte at or above RSP and below `hi`, not in a spill slot: the stack's own. -/
def Held (c : Ctx) (m : X) (x : UInt64) : Prop :=
  (m.reg 4).toNat ≤ x.toNat ∧ x.toNat < c.hi ∧ ∀ v, spilled v = true → 8 ≤ (x - vslot m v).toNat

theorem ARep.slotFar (h : ARep c K A m) {x : UInt64} (hx : x.toNat + 88 < c.bp.toNat ∨ c.bp.toNat ≤ x.toNat + 32)
    (v : Nat) (hv : spilled v = true) : 8 ≤ (x - vslot m v).toNat := by
  have hb := h.bp_big; unfold frameBytes at hb
  have sl := slot_toNat (m := m) hv (by rw [h.bp]; omega)
  have := spilled_range hv
  rw [h.bp] at sl
  have := toNat_lt64 x; have := toNat_lt64 c.bp
  rw [UInt64.toNat_sub]; omega

/-- The end of a step: `s0'` is what the machine holds, `s'` what the program knows of it. -/
theorem ARep.finish (h : ARep c K A m) {m' : X} {s' s0' : S} {ds : List Nat} {k : Nat → Bool}
    (ha : Agree (kdef ds K) c.O s' s0') (hv : VRep k s0' m') (hf : FlagsOk s' m')
    (h4 : m'.reg 4 = m.reg 4) (h5 : m'.reg 5 = m.reg 5) (h13 : m'.reg 13 = m.reg 13)
    (hO : ∀ x, c.O x → m'.mem x.toNat = s0'.mem x.toNat) (hH : ∀ x, Held c m x → m'.mem x.toNat = m.mem x.toNat)
    (hW : ∀ x, c.H x → m'.mem x.toNat = m.mem x.toNat) :
    ARep c (fun v => kdef ds K v || k v) { A with s := s' } m' := by
  have hg := h.geo; have hb := h.bp_big; have ht := h.top; have hh := h.hi; have hl := h.low
  unfold frameBytes at hg hb
  -- a stack word clear of the spill slots reads the same
  have rd : ∀ a : UInt64, (m.reg 4).toNat ≤ a.toNat → a.toNat + 8 ≤ c.hi →
      a.toNat + 96 ≤ c.bp.toNat ∨ c.bp.toNat ≤ a.toNat + 32 → read64 m'.mem a = read64 m.mem a := by
    intro a h1 h2 h3
    refine read64_agree fun i hi => hH _ ?_
    have e : (a + i.toUInt64).toNat = a.toNat + i := by rw [UInt64.toNat_add, toU hi]; omega
    exact ⟨by omega, by omega, h.slotFar (by omega)⟩
  refine ⟨fun v hv' hk => ?_, hf, by rw [h5]; exact h.bp, by rw [h4]; exact h.geo, by rw [h4]; exact hl, ht, hh,
    fun x hx hT => by rw [hO x ⟨hx, hT⟩, ha.mem x ⟨hx, hT⟩], fun j w hj a e => ?_, fun i w hi hw a e => ?_,
    fun a e => ?_, fun x h1 h2 => ?_, h.args, fun w hw => by rw [h13]; exact h.cenv w hw,
    fun x hx => (hW x hx).trans (h.hw x hx)⟩
  · simp only [Bool.or_eq_false_iff] at hk
    rw [hv v hv' hk.2, ha.reg v hv' hk.1]
  · have hj' := (List.getElem?_eq_some_iff.mp hj).1
    simp only at hj'
    rw [h4] at e
    rw [rd a (by omega) (by omega) (by omega)]; exact h.stk j w hj a e
  · rw [rd a (by omega) (by omega) (by omega)]; exact h.slots i w hi hw a e
  · rw [rd a (by omega) (by omega) (by omega)]; exact h.rbx a e
  · have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
    have := hH (UInt64.ofNat x) ⟨by omega, by omega, h.slotFar (by omega)⟩
    rw [e] at this; rw [this]; exact h.up x h1 h2

/-- The spill slots and the red zone are in the stack. -/
theorem ARep.out (h : ARep c K A m) (hz : c.room m 40) {x : UInt64} (hx : x.toNat < c.lo ∨ c.hi ≤ x.toNat) :
    (∀ v, spilled v = true → 8 ≤ (x - vslot m v).toNat) ∧ 40 ≤ (x - (m.reg 4 - 40)).toNat := by
  have hg := h.geo; have hb := h.bp_big; have ht := h.top; have hh := h.hi
  unfold frameBytes at hg hb; unfold Env.room at hz
  have := toNat_lt64 x
  refine ⟨h.slotFar (by omega), ?_⟩
  simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow]; omega

theorem Held.red (h : ARep c K A m) (hz : c.room m 40) {x : UInt64} (hx : Held c m x) :
    40 ≤ (x - (m.reg 4 - 40)).toNat := by
  have hg := h.geo; have ht := h.top; have hh := h.hi; have := hx.1; have := hx.2.1
  unfold Env.room at hz
  simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow]; omega

theorem red16 {r x : UInt64} (h : 40 ≤ (x - (r - 40)).toNat) : 16 ≤ (x - (r - 16)).toNat := by
  have := toNat_lt64 x; have := toNat_lt64 r
  simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow] at *; omega

/-- Where the spill slots are in the stack. -/
theorem ARep.slotIn (h : ARep c K A m) {v : Nat} (hv : spilled v = true) {i : Nat} (hi : i < 8) :
    (m.reg 4).toNat ≤ (vslot m v + i.toUInt64).toNat ∧ (vslot m v + i.toUInt64).toNat < c.hi := by
  have hg := h.geo; have hb := h.bp_big; have ht := h.top; have hh := h.hi
  unfold frameBytes at hg hb
  have sl := slot_toNat (m := m) hv (by rw [h.bp]; omega)
  have := spilled_range hv
  rw [h.bp] at sl
  rw [UInt64.toNat_add, toU hi]; omega

theorem ARep.stackOk (h : ARep c K A m) (hz : c.room m 40) : StackOk m := by
  have hg := h.geo; have hb := h.bp_big; have ht := h.top; have hh := h.hi
  unfold frameBytes at hg hb; unfold Env.room at hz
  intro v hv
  have sl := slot_toNat (m := m) hv (by rw [h.bp]; omega)
  have := spilled_range hv
  rw [h.bp] at sl
  have e8 := sub8_toNat (r := m.reg 4) (by omega)
  have e16 : (m.reg 4 - 16).toNat = (m.reg 4).toNat - 16 := by
    simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow]; omega
  exact ⟨dj_nat (by omega) (by omega) (by omega), dj_nat (by omega) (by omega) (by omega)⟩
end

/-! ## Every template but the branches and the checks -/

def Op.straight : Op → Bool
  | .br | .beq | .bne | .blt | .bge | .ble | .bgt | .bvs | .bnull _ | .bnnull _
  | .gcCheck | .gcCheckN .. | .gcCheckR .. => false
  | _ => true

theorem emit_implWP {o : Op} (ho : o.ok) (hs : o.straight = true) : ImplWP (kO o) o := by
  have M : ∀ {k : Nat → Bool}, o.isStore = false → Impl k o → ImplWP k o := fun h i => (i.toM h).toW.toP
  have P : ∀ {k : Nat → Bool}, o.isStore = false → ImplP k o → ImplWP k o := fun {k} hn i => by
    refine (SegP.pre i fun m ⟨s, s', h1, h2, h3, h4, h5⟩ => ⟨s, s', h1, h2, h4⟩).mono
      fun m m' _ h s s' hst hr hm hso hrd => ?_
    obtain ⟨a, b, f⟩ := h s s' hst hr hso
    exact ⟨a, b, ⟨f.1, f.2.1, f.2.2.1⟩, hm.frame f (step_mem hn hst)⟩
  cases o with
  | mov d a => exact M rfl (mov_impl ho.1 ho.2)
  | li d i => exact M rfl (li_impl ho i)
  | add d a b => exact M rfl (add_impl ho.1 ho.2.1 ho.2.2)
  | sub d a b => exact M rfl (sub_impl ho.1 ho.2.1 ho.2.2)
  | adds d a b => exact M rfl (adds_impl ho.1 ho.2.1 ho.2.2)
  | subs d a b => exact M rfl (subs_impl ho.1 ho.2.1 ho.2.2)
  | band d a b => exact M rfl (band_impl ho.1 ho.2.1 ho.2.2)
  | bor d a b => exact M rfl (bor_impl ho.1 ho.2.1 ho.2.2)
  | bxor d a b => exact M rfl (bxor_impl ho.1 ho.2.1 ho.2.2)
  | mul d a b => exact M rfl (mul_impl ho.1 ho.2.1 ho.2.2)
  | div d a b => exact P rfl (div_implP ho.1 ho.2.1 ho.2.2)
  | mod d a b => exact P rfl (mod_implP ho.1 ho.2.1 ho.2.2)
  | neg d a => exact M rfl (neg_impl ho.1 ho.2)
  | inc d => exact M rfl (inc_impl ho)
  | dec d => exact M rfl (dec_impl ho)
  | shl d a n => exact M rfl (shl_impl ho.1 ho.2)
  | shr d a n => exact M rfl (shr_impl ho.1 ho.2)
  | sar d a n => exact M rfl (sar_impl ho.1 ho.2)
  | shlv d a c => exact M rfl (shlv_impl ho.1 ho.2.1 ho.2.2)
  | sarv d a c => exact M rfl (sarv_impl ho.1 ho.2.1 ho.2.2)
  | cmp a b => exact M rfl (cmp_impl ho.1 ho.2)
  | test a b => exact M rfl (test_impl ho.1 ho.2)
  | cmpImm a i => exact M rfl (cmpImm_impl ho i)
  | testImm a i => exact M rfl (testImm_impl ho i)
  | car d a => exact (car_impl ho.1 ho.2).toW.toP
  | cdr d a => exact (cdr_impl ho.1 ho.2).toW.toP
  | objRef d a i => exact (objRef_impl ho.1 ho.2.1 ho.2.2).toW.toP
  | aref d a i => exact (aref_impl ho.1 ho.2.1 ho.2.2).toW.toP
  | load d a w => exact (load_impl ho.1 ho.2.1 ho.2.2).toW.toP
  | objTag d a => exact M rfl (objTag_impl ho.1 ho.2)
  | consp d a => exact M rfl (consp_impl ho.1 ho.2.1 ho.2.2)
  | atom d a => exact M rfl (atom_impl ho.1 ho.2.1 ho.2.2)
  | objSubtag d a => exact (objSubtag_impl ho.1 ho.2.1 ho.2.2.1 ho.2.2.2.1 ho.2.2.2.2).toW.toP
  | arrayLen d a => exact (arrayLen_impl ho.1 ho.2.1 ho.2.2.1 ho.2.2.2.1 ho.2.2.2.2).toW.toP
  | setcar a b => exact (setcar_impl ho.1 ho.2).toP
  | setcdr a b => exact (setcdr_impl ho.1 ho.2).toP
  | objSet a i b => exact (objSet_impl ho.1 ho.2.1 ho.2.2).toP
  | aset a i b => exact (aset_impl ho.1 ho.2.1 ho.2.2).toP
  | u8ref d a i => exact (u8ref_impl ho.1 ho.2.1 ho.2.2).toW.toP
  | u8set a i b => exact (u8set_impl ho.1 ho.2.1 ho.2.2).toP
  | store a b w => exact (store_impl ho.1 ho.2.1 ho.2.2).toP
  | cons d a b => exact (cons_impl ho.1 ho.2.1 ho.2.2.1 ho.2.2.2).toP
  | allocCons d => exact (allocCons_impl ho.1 ho.2).toP
  | allocObj d n st => exact (allocObj_impl ho.1 ho.2.1 ho.2.2.1).toP
  | sapNew d a => exact (sapNew_impl ho.1 ho.2.1 ho.2.2).toP
  | allocVec k d n => exact allocVec_impl ho.1 ho.2.1 ho.2.2
  | _ => cases hs

/-- What a template does to an activation. -/
def Lifted (gc : Bool) (o : Op) (c : Ctx) (m m' : X) : Prop :=
  ∀ K A s', ARep c K A m → c.room m 40 → c.Apart → (gc = true → c.Cfg) → Can gc c.toEnv K A.s o →
    step A.s o = .next s' → ARep c (kAfter o K) { A with s := outS o s' } m'

/-- Some activation is there to run `o` in. -/
def LiftPre (gc : Bool) (o : Op) (m : X) : Prop :=
  ∃ c K A s', ARep c K A m ∧ c.room m 40 ∧ c.Apart ∧ (gc = true → c.Cfg) ∧ Can gc c.toEnv K A.s o ∧ step A.s o = .next s'

theorem FlagsOk.sub {s s0 : S} {m : X} (h : FlagsOk s0 m) (hc : s0.cc = s.cc) (hv : s0.v = s.v) : FlagsOk s m :=
  ⟨fun c h' => h.1 c (hc.trans h'), fun b h' => h.2 b (hv.trans h')⟩

theorem FlagsOk.out {o : Op} {s : S} {m : X} (h : FlagsOk s m) : FlagsOk (outS o s) m := by
  unfold outS; split
  · exact clobbered _ _
  · exact h

theorem Agree.out {K : Nat → Bool} {O : UInt64 → Prop} {s s0 : S} (h : Agree K O s s0) (o : Op) :
    Agree K O (outS o s) (outS o s0) := by
  unfold outS; split
  · exact h.clobber
  · exact h

theorem outS_reg (o : Op) (s : S) : (outS o s).reg = s.reg := by unfold outS; split <;> rfl
theorem outS_mem (o : Op) (s : S) : (outS o s).mem = s.mem := by unfold outS; split <;> rfl

/-- The full state's step, and that it does not touch the stack. -/
theorem full_step {gc : Bool} {o : Op} {c : Ctx} {K : Nat → Bool} {A : Act} {m : X} {s' : S} (hA : ARep c K A m)
    (hc : Can gc c.toEnv K A.s o) (hs : step A.s o = .next s') :
    ∃ s0', step (full A.s m) o = .next s0' ∧ Agree (kdef (defs o) K) c.O s' s0' ∧
      reads (full A.s m) o = reads A.s o ∧ writes (full A.s m) o = writes A.s o ∧
      (∀ x, Held c m x → s0'.mem x.toNat = m.mem x.toNat) ∧ ∀ x, c.T x → s0'.mem x.toNat = m.mem x.toNat := by
  have hl := step_local hA.agree hc.ok hc.uses hc.rd
  obtain ⟨r1, r2⟩ := reads_local hA.agree hc.ok hc.uses
  rw [hs] at hl
  cases h0 : step (full A.s m) o with
  | next s0' =>
    rw [h0] at hl
    refine ⟨s0', rfl, hl, r1, r2, fun x hx => ?_, fun x hx => ?_⟩
    · refine step_writes h0 fun p hp => outside fun i hi e => ?_
      have := hc.wr p (r2 ▸ hp) i hi
      rw [e] at this
      have h1 := hx.1; have h2 := hx.2.1; have hl := hA.low
      have := this.1; omega
    · refine step_writes h0 fun p hp => outside fun i hi e => ?_
      have := hc.wr p (r2 ▸ hp) i hi
      rw [e] at this
      exact this.2 hx
  | jump _ => rw [h0] at hl; exact hl.elim
  | gc _ => rw [h0] at hl; exact hl.elim
  | undef => rw [h0] at hl; exact hl.elim

theorem lift_plain {o : Op} (ho : o.ok) (hs : o.straight = true) :
    SegP (LiftPre false o) (emit o) (fun m m' => ∀ c, Lifted false o c m m') := by
  have key : ∀ {m : X} {c K A s'}, ARep c K A m → c.room m 40 → Can false c.toEnv K A.s o → step A.s o = .next s' →
      ∃ s0', step (full A.s m) o = .next s0' ∧ Rep (full A.s m) m ∧ MemRep (full A.s m) m ∧ StackOk m ∧
        ∀ p ∈ reads (full A.s m) o ++ writes (full A.s m) o, Readable m p.1 p.2 := by
    intro m c K A s' hA hz hc hst
    obtain ⟨s0', h0, _, r1, r2, _⟩ := full_step hA hc hst
    refine ⟨s0', h0, hA.full_rep, fun _ _ => rfl, hA.stackOk hz, fun p hp i hi => ?_⟩
    rw [r1, r2] at hp
    have : c.O (p.1 + i.toUInt64) := (List.mem_append.mp hp).elim (fun h => hc.rd p h i hi) (fun h => hc.wr p h i hi)
    have := hA.out hz this.1
    exact ⟨this.1, red16 this.2⟩
  have I := SegP.pre (P' := LiftPre false o) (emit_implWP ho hs) fun m ⟨c, K, A, s', hA, hz, _, _, hc, hst⟩ => by
    obtain ⟨s0', h0, a, b, d, e⟩ := key hA hz hc hst
    exact ⟨_, _, h0, a, b, d, e⟩
  refine I.mono fun m m' _ H c K A s' hA hz _ _ hc hst => ?_
  · obtain ⟨s0', h0, a, b, d, e⟩ := key hA hz hc hst
    obtain ⟨s1, h1, ag, _, _, held, hT⟩ := full_step hA hc hst
    rw [h0] at h1; cases h1
    obtain ⟨V, F, Ke, M⟩ := H _ _ h0 a b d e
    have out : ∀ x, ((∀ v, spilled v = true → 8 ≤ (x - vslot m v).toNat) ∧ 40 ≤ (x - (m.reg 4 - 40)).toNat) →
        m'.mem x.toNat = s0'.mem x.toNat := fun x hx =>
      M x ⟨fun v hv => by rw [vslot_regs Ke.2.1]; exact hx.1 v hv, by rw [Ke.1]; exact red16 hx.2⟩
    exact hA.finish (ag.out o) (fun v hv hk => by rw [outS_reg]; exact V v hv hk) (F.sub ag.cc ag.v).out Ke.1 Ke.2.1 Ke.2.2
      (fun x hx => by rw [outS_mem]; exact out x (hA.out hz hx.1))
      (fun x hx => by rw [out x ⟨hx.2.2, hx.red hA hz⟩]; exact held x hx)
      (fun x hx => by rw [out x (hA.out hz hx.2.2)]; exact hT x hx.1)

/-! ## With the collector on -/

section
variable {c : Ctx} {K : Nat → Bool} {A : Act} {m : X}

theorem ARep.cfgRead (h : ARep c K A m) (hg : c.Cfg) {a : UInt64} (ha : a ∈ cfgWords) :
    read64 m.mem a = read64 A.s.mem a :=
  read64_agree fun i hi => h.heap _ (hg a ha i hi).1 (hg a ha i hi).2

theorem ARep.coll_of {C : UInt64 → Prop} (h : ARep c K A m) (hz : c.room m 40) (ha : ∀ x, C x → x.toNat < c.lo ∨ c.hi ≤ x.toNat) (hg : c.Cfg)
    (hn : ∀ a ∈ cfgWords, ∀ i : Nat, i < 8 → ¬ C (a + i.toUInt64)) : Coll C m := by
  refine ⟨fun a h1 i hi => ?_, fun v hv i hi => ?_, fun a h1 v hv => ?_, fun x hx => (h.out hz (ha x hx)).2⟩
  · have := hg a h1 i hi
    exact ⟨(h.out hz this.1).2, hn a h1 i hi⟩
  · have ⟨l, u⟩ := h.slotIn hv hi
    have hh := h.hi; have hl := h.low
    refine ⟨?_, fun ht => ?_⟩
    · unfold Env.room at hz
      simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow]; omega
    · have := ha _ ht; omega
  · constructor
    · -- the config word's first byte in the slot, or the slot's in the word
      refine Classical.byContradiction fun hc => ?_
      obtain ⟨i, hi, e⟩ := byte_of (x := a) (b := vslot m v) (by omega)
      have ⟨l, u⟩ := h.slotIn hv hi
      have := (hg a h1 0 (by decide)).1
      rw [show a + (0 : Nat).toUInt64 = a from UInt64.add_zero a, e] at this
      have hl := h.low; omega
    · refine Classical.byContradiction fun hc => ?_
      obtain ⟨i, hi, e⟩ := byte_of (x := vslot m v) (b := a) (by omega)
      have ⟨l, u⟩ := h.slotIn hv (i := 0) (by decide)
      rw [show vslot m v + (0 : Nat).toUInt64 = vslot m v from UInt64.add_zero _] at l u
      have := (hg a h1 i hi).1
      rw [← e] at this
      have hl := h.low; omega

theorem ARep.coll (h : ARep c K A m) (hz : c.room m 40) (ha : c.Apart) (hg : c.Cfg) : Coll c.G m :=
  h.coll_of hz (fun x hx => ha x hx.1) hg fun a h1 i hi g => (hg a h1 i hi).2 g.1

theorem ARep.gcPre (h : ARep c K A m) (hz : c.room m 40) (ha : c.Apart) (hg : c.Cfg) {o : Op}
    (hc : Can true c.toEnv K A.s o) (hm : o.marked = true) : GcPre c.G o (full A.s m) m := by
  have hr : reads A.s o = [] := by cases o <;> first | rfl | cases hm
  obtain ⟨r1, r2⟩ := reads_local h.agree hc.ok hc.uses
  have cr : ∀ b ∈ cfgWords, read64 m.mem b = read64 A.s.mem b := fun b hb => h.cfgRead hg hb
  refine ⟨h.full_rep, fun _ _ _ => rfl, h.coll hz ha hg, fun p hp i hi => ?_, ?_⟩
  · rw [r1, r2, hr, List.nil_append] at hp
    have w := hc.wr p hp i hi
    have := h.out hz w.1
    exact ⟨⟨this.2, fun g => w.2 g.1⟩, this.1, hc.cfg rfl p hp i hi⟩
  · have mk := hc.marks rfl
    have e : ∀ v, v ∈ uses o → okReg v → vget m v = A.s.reg v := fun v hv ho => h.regs v ho (hc.uses v hv)
    have ok := hc.ok
    cases o <;> first | cases hm | skip
    all_goals simp only [MarksIn, full] at mk ⊢
    · rw [e _ (by simp [uses]) ok.1]; exact mk.congr cr
    · rw [e _ (by simp [uses]) ok.1]; exact mk.congr cr
    · rw [e _ (by simp [uses]) ok.1]; exact mk.congr cr
    · rw [e _ (by simp [uses]) ok.1, e _ (List.mem_cons_of_mem _ (.head _)) ok.2.1]; exact mk.congr cr
    · rw [e 17 (by simp [uses]) (by decide)]; exact ⟨mk.1.congr cr, mk.2.congr cr⟩
    · rw [e 17 (by simp [uses]) (by decide)]; exact ⟨mk.1.congr cr, mk.2.congr cr⟩
    · rw [e 17 (by simp [uses]) (by decide)]; exact mk.congr cr
    · rw [e 17 (by simp [uses]) (by decide)]; exact mk.congr cr
    · rw [e 17 (by simp [uses]) (by decide)]; exact mk.congr cr

theorem ARep.gcPost (h : ARep c K A m) (hz : c.room m 40) (ha : c.Apart) {o : Op} {s' s0' : S} {m' : X}
    (hm : o.marked = true) (ag : Agree (kdef (defs o) K) c.O s' s0')
    (held : ∀ x, Held c m x → s0'.mem x.toNat = m.mem x.toNat) (hT : ∀ x, c.T x → s0'.mem x.toNat = m.mem x.toNat)
    (hp : GcPost c.G (kO o) s0' m m') :
    ARep c (kAfter o K) { A with s := outS o s' } m' := by
  have out : ∀ x, ((∀ v, spilled v = true → 8 ≤ (x - vslot m v).toNat) ∧ 40 ≤ (x - (m.reg 4 - 40)).toNat) →
      ¬ c.G x → m'.mem x.toNat = s0'.mem x.toNat := fun x hx hT =>
    hp.mem x ⟨by rw [hp.keeps.1]; exact hx.2, hT⟩ fun v hv => by rw [vslot_regs hp.keeps.2.1]; exact hx.1 v hv
  refine h.finish (ag.out o) (fun v hv hk => by rw [outS_reg]; exact hp.regs v hv hk) ?_ hp.keeps.1 hp.keeps.2.1 hp.keeps.2.2
    (fun x hx => by rw [outS_mem]; exact out x (h.out hz hx.1) fun g => hx.2 g.1)
    (fun x hx => ?_) (fun x hx => by rw [out x (h.out hz hx.2.2) fun g => g.2.1 hx]; exact hT x hx.1)
  · unfold outS; rw [hm]; exact clobbered _ _
  · have hl := h.low
    rw [out x ⟨hx.2.2, hx.red h hz⟩ fun ht => by have := ha x ht.1; have := hx.1; have := hx.2.1; omega]
    exact held x hx
end

theorem lift_gc {o : Op} {code : List UInt8} (hm : o.marked = true) (hI : ImplG (kO o) o code) :
    SegP (LiftPre true o) code (fun m m' => ∀ c, Lifted true o c m m') := by
  have I := SegP.pre (P' := LiftPre true o) hI fun m ⟨c, K, A, s', hA, hz, ha, hg, hc, hst⟩ => by
    obtain ⟨s0', h0, _⟩ := full_step hA hc hst
    exact ⟨c.G, _, _, h0, hA.gcPre hz ha (hg rfl) hc hm⟩
  refine I.mono fun m m' _ H c K A s' hA hz ha hg hc hst => ?_
  obtain ⟨s0', h0, ag, _, _, held, hT⟩ := full_step hA hc hst
  exact hA.gcPost hz ha hm ag held hT (H _ _ _ h0 (hA.gcPre hz ha (hg rfl) hc hm)).1

theorem lift_gcK {o : Op} {pre post : List UInt8} (hm : o.marked = true) (hI : ImplK (kO o) o pre post)
    {off : Int} {code rest rest' : List UInt8} {base a T : Nat} (h1 : -2^31 ≤ off) (h2 : off < 2^31) (hb : base ≤ a)
    (hd : code.drop (a - base) = pre ++ eCallTo off ++ post ++ rest)
    (hT : ((a + pre.length + 5 : Nat) : Int) + off = T) (hnT : T ≠ gcA) (hbT : base ≤ T)
    (hdT : code.drop (T - base) = markT true 12 ++ ([0xC3] ++ rest')) (ha : a + pre.length + 5 < 2 ^ 64)
    {m : X} (hr : m.rip = a) {c : Ctx} {K : Nat → Bool} {A : Act} {s' : S} (hA : ARep c K A m) (hz : c.room m 40)
    (hap : c.Apart) (hg : c.Cfg) (hc : Can true c.toEnv K A.s o) (hst : step A.s o = .next s') :
    Reaches code base (fun m' => m'.rip = a + (pre ++ eCallTo off ++ post).length ∧
      ARep c (kAfter o K) { A with s := outS o s' } m') m := by
  obtain ⟨s0', h0, ag, _, _, held, hT'⟩ := full_step hA hc hst
  exact (hI off code rest rest' base a T h1 h2 hb hd hT hnT hbT hdT ha m c.G _ s0' hr h0 (hA.gcPre hz hap hg hc hm)).mono
    fun m' ⟨r, H⟩ => ⟨r, hA.gcPost hz hap hm ag held hT' H.1⟩

/-! ## With the bitmaps followed -/

/-- An allocation's marks are in the bitmap words they are in. -/
theorem marksAt {o : Op} (h : o.allocs = true) (s : S) (M : Nat → UInt8) : MarksIn (MarkAt o s M) s M o := by
  have b : ∀ {k}, k ∈ o.kinds → BitIn (MarkAt o s M) k M (s.reg 17) := fun hk i hi => ⟨_, hk, by rw [add_sub_left', toU hi]; exact hi⟩
  cases o <;> first
    | (cases h; done)
    | exact ⟨b (by simp [Op.kinds]), b (by simp [Op.kinds])⟩
    | exact b (by simp [Op.kinds])

theorem MarkAt.congr {o : Op} {s s0 : S} {M M' : Nat → UInt8} (h : ∀ b ∈ cfgWords, read64 M' b = read64 M b) (h17 : s0.reg 17 = s.reg 17) :
    MarkAt o s0 M' = MarkAt o s M := by
  funext x
  unfold MarkAt bitWord granule
  rw [h _ (by simp [cfgWords]), h _ (by simp [cfgWords]), h _ (by simp [cfgWords]), h17]

theorem markM_reg {o : Op} {s s0 : S} (h : s0.reg 17 = s.reg 17) (M : Nat → UInt8) : markM o s0 M = markM o s M := by
  unfold markM; cases o <;> simp only [h]

/-- A byte in none of the words stays. -/
theorem markM_out {o : Op} {s : S} {M : Nat → UInt8} (hc : ∀ x, MarkAt o s M x → ∀ a ∈ cfgWords, 8 ≤ (x - a).toNat) {x : UInt64} (hx : ¬ MarkAt o s M x) :
    markM o s M x.toNat = M x.toNat := by
  by_cases h : o.allocs = true
  · have m := marksAt h s M
    have two : BitIn (MarkAt o s M) false M (s.reg 17) → BitIn (MarkAt o s M) true M (s.reg 17) →
        setBit true (setBit false M (s.reg 17)) (s.reg 17) x.toNat = M x.toNat := fun h1 h2 => by
      have q : ∀ b ∈ cfgWords, read64 (setBit false M (s.reg 17)) b = read64 M b := fun b hb => read64_agree fun i hi => setBit_out h1 fun g => by
        have := hc _ g b hb
        rw [add_sub_left', toU hi] at this; omega
      rw [setBit_out (h2.congr q) hx, setBit_out h1 hx]
    cases o with
    | cons | allocCons => exact two m.1 m.2
    | allocObj | sapNew | allocVec => exact setBit_out m hx
    | _ => rfl
  · cases o <;> first | rfl | exact absurd rfl h

/-- What `o` writes is neither the words about the bitmaps nor in the words it marks. -/
theorem CanM.cfgEq {c : Env} {K : Nat → Bool} {s s' : S} {o : Op} (hc : CanM c K s o) (h : step s o = .next s') : ∀ b ∈ cfgWords, read64 s'.mem b = read64 s.mem b := fun b hb =>
  read64_agree fun i hi => step_writes h fun p hp => by
    refine Classical.byContradiction fun q => ?_
    have := hc.cfg p hp (b + i.toUInt64 - p.1).toNat (by omega) b hb
    rw [show (b + i.toUInt64 - p.1).toNat.toUInt64 = b + i.toUInt64 - p.1 from UInt64.ofNat_toNat, UInt64.add_comm p.1, UInt64.sub_add_cancel, add_sub_left', toU hi] at this
    omega

/-- A byte in none of the words it marks: what the op without its marks made of it. -/
theorem markM_after {c : Env} {K : Nat → Bool} {s s' : S} {o : Op} (hc : CanM c K s o) (h : step s o = .next s') {x : UInt64} (hx : ¬ MarkAt o s s.mem x) :
    markM o s s'.mem x.toNat = s'.mem x.toNat := by
  have q : MarkAt o s s'.mem = MarkAt o s s.mem := MarkAt.congr (hc.cfgEq h) rfl
  exact markM_out (fun y hy => (hc.marks y (q ▸ hy)).2.1) fun g => hx (q ▸ g)

theorem allocs_reads {o : Op} (h : o.allocs = true) (s : S) : reads s o = [] := by cases o <;> first | rfl | cases h
theorem allocs_uses {o : Op} (h : o.allocs = true) : 17 ∈ uses o := by cases o <;> first | (cases h; done) | simp [uses]

section
variable {c : Ctx} {K : Nat → Bool} {A : Act} {m : X} {o : Op} {s' : S}

theorem CanM.can (hc : CanM c.toEnv K A.s o) (ho : o.allocs = true) : Can false c.toEnv K A.s o :=
  ⟨hc.ok, hc.uses, fun p hp => (by rw [allocs_reads ho] at hp; cases hp), hc.wr, nofun, nofun⟩

theorem ARep.gcPreM (h : ARep c K A m) (hz : c.room m 40) (hg : c.Cfg) (hc : CanM c.toEnv K A.s o) (ho : o.allocs = true) :
    GcPre (MarkAt o A.s A.s.mem) o (full A.s m) m := by
  obtain ⟨r1, r2⟩ := reads_local h.agree hc.ok hc.uses
  have cr : ∀ b ∈ cfgWords, read64 m.mem b = read64 A.s.mem b := fun b hb => h.cfgRead hg hb
  have h17 : (full A.s m).reg 17 = A.s.reg 17 := h.regs 17 (by decide) (hc.uses 17 (allocs_uses ho))
  refine ⟨h.full_rep, fun _ _ _ => rfl, h.coll_of hz (fun x hx => (hc.marks x hx).1.1) hg (fun a ha i hi g => ?_), fun p hp i hi => ?_, ?_⟩
  · have := (hc.marks _ g).2.1 a ha
    rw [add_sub_left', toU hi] at this; omega
  · rw [r1, r2, allocs_reads ho, List.nil_append] at hp
    have w := hc.wr p hp i hi
    have := h.out hz w.1
    refine ⟨⟨this.2, fun g => ?_⟩, this.1, hc.cfg p hp i hi⟩
    have q := (hc.marks _ g).2.2 p hp
    have : (p.1 + i.toUInt64 - p.1).toNat ≤ i := by rw [add_sub_left']; show (UInt64.ofNat i).toNat ≤ i; rw [UInt64.toNat_ofNat']; exact Nat.mod_le _ _
    omega
  · have q := marksAt ho (full A.s m) m.mem
    rwa [MarkAt.congr cr h17] at q

theorem ARep.gcPostM (h : ARep c K A m) (hz : c.room m 40) (hg : c.Cfg) (hc : CanM c.toEnv K A.s o) (ho : o.allocs = true) {s0' : S} {m' : X}
    (h0 : step (full A.s m) o = .next s0') (ag : Agree (kdef (defs o) K) c.O s' s0')
    (held : ∀ x, Held c m x → s0'.mem x.toNat = m.mem x.toNat) (hT : ∀ x, c.T x → s0'.mem x.toNat = m.mem x.toNat)
    (hp : GcPost (MarkAt o A.s A.s.mem) (kO o) s0' m m' ∧ Exact (MarkAt o A.s A.s.mem) o (full A.s m) m m') :
    ARep c (kAfter o K) { A with s := outM o A.s s' } m' := by
  have pre := h.gcPreM hz hg hc ho
  have cl := pre.coll
  have cr : ∀ b ∈ cfgWords, read64 m.mem b = read64 A.s.mem b := fun b hb => h.cfgRead hg hb
  have h17 : (full A.s m).reg 17 = A.s.reg 17 := h.regs 17 (by decide) (hc.uses 17 (allocs_uses ho))
  obtain ⟨-, r2⟩ := reads_local h.agree hc.ok hc.uses
  -- the object is in none of the bitmap words, nor in the words about them
  have eC : ∀ x, MarkAt o A.s A.s.mem x → s0'.mem x.toNat = m.mem x.toNat := fun x hx =>
    step_writes h0 fun p hp => (hc.marks x hx).2.2 p (r2 ▸ hp)
  have e0 : ∀ b ∈ cfgWords, read64 s0'.mem b = read64 m.mem b := fun b hb => read64_agree fun i hi => step_writes h0 fun p hp => by
    refine Classical.byContradiction fun q => ?_
    have := hc.cfg p (r2 ▸ hp) (b + i.toUInt64 - p.1).toNat (by omega) b hb
    rw [show (b + i.toUInt64 - p.1).toNat.toUInt64 = b + i.toUInt64 - p.1 from UInt64.ofNat_toNat, UInt64.add_comm p.1, UInt64.sub_add_cancel, add_sub_left', toU hi] at this
    omega
  have e1 : ∀ b ∈ cfgWords, read64 s'.mem b = read64 s0'.mem b := fun b hb => read64_agree fun i hi => (ag.mem _ (hg b hb i hi)).symm
  have mk0 : MarksIn (MarkAt o A.s A.s.mem) A.s s0'.mem o := by
    have q := marksAt ho A.s s0'.mem
    rwa [MarkAt.congr (fun b hb => (e0 b hb).trans (cr b hb)) rfl] at q
  have mkm : MarksIn (MarkAt o A.s A.s.mem) A.s m.mem o := by
    have q := marksAt ho A.s m.mem
    rwa [MarkAt.congr cr rfl] at q
  have oth : ∀ x, ¬ MarkAt o A.s A.s.mem x → markM o A.s s0'.mem x.toNat = s0'.mem x.toNat := fun x hx => by
    have q : MarkAt o A.s s0'.mem = MarkAt o A.s A.s.mem := MarkAt.congr (fun b hb => (e0 b hb).trans (cr b hb)) rfl
    exact markM_out (fun y hy => (hc.marks y (q ▸ hy)).2.1) fun g => hx (q ▸ g)
  have out : ∀ x, ((∀ v, spilled v = true → 8 ≤ (x - vslot m v).toNat) ∧ 40 ≤ (x - (m.reg 4 - 40)).toNat) →
      ¬ MarkAt o A.s A.s.mem x → m'.mem x.toNat = s0'.mem x.toNat := fun x hx hT =>
    hp.1.mem x ⟨by rw [hp.1.keeps.1]; exact hx.2, hT⟩ fun v hv => by rw [vslot_regs hp.1.keeps.2.1]; exact hx.1 v hv
  refine h.finish (s' := outM o A.s s') (s0' := { s0' with cc := none, v := none, mem := markM o A.s s0'.mem }) ⟨ag.reg, fun x hx => ?_, rfl, rfl⟩ (fun v hv hk => hp.1.regs v hv hk)
    ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩ hp.1.keeps.1 hp.1.keeps.2.1 hp.1.keeps.2.2 (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · exact (markM_congr e1 cl mk0 (fun y hy => (ag.mem y (hc.marks y hy).1).symm) x (ag.mem x hx).symm).symm
  · by_cases q : MarkAt o A.s A.s.mem x
    · rw [hp.2 ho x q, markM_reg h17]
      exact (markM_congr e0 cl mkm eC x (eC x q)).symm
    · rw [out x (h.out hz hx.1) q]; exact (oth x q).symm
  · have hl := h.low
    rw [out x ⟨hx.2.2, hx.red h hz⟩ fun ht => by have := (hc.marks x ht).1.1; have := hx.1; have := hx.2.1; omega]
    exact held x hx
  · rw [out x (h.out hz hx.2.2) fun g => (hc.marks x g).1.2 hx.1]; exact hT x hx.1

/-- The code of an allocation whose marks the program follows. -/
theorem lift_gcM {code bytes rest : List UInt8} {base a : Nat} (ho : o.allocs = true) (hI : ImplG (kO o) o bytes) (hb : base ≤ a)
    (hd : code.drop (a - base) = bytes ++ rest) (hm : m.rip = a)
    (h : ARep c K A m) (hz : c.room m 40) (hg : c.Cfg) (hc : CanM c.toEnv K A.s o) (hst : step A.s o = .next s') :
    Reaches code base (fun m' => m'.rip = a + bytes.length ∧ ARep c (kAfter o K) { A with s := outM o A.s s' } m') m := by
  obtain ⟨s0', h0, ag, _, _, held, hT⟩ := full_step h (hc.can ho) hst
  have pre := h.gcPreM hz hg hc ho
  exact (hI code rest base a hb hd m hm ⟨_, _, _, h0, pre⟩).mono fun m' ⟨r, H⟩ => ⟨r, h.gcPostM hz hg hc ho h0 ag held hT (H _ _ _ h0 pre)⟩

theorem lift_gcKM {pre post : List UInt8} (ho : o.allocs = true) (hI : ImplK (kO o) o pre post)
    {off : Int} {code rest rest' : List UInt8} {base a T : Nat} (h1 : -2^31 ≤ off) (h2 : off < 2^31) (hb : base ≤ a)
    (hd : code.drop (a - base) = pre ++ eCallTo off ++ post ++ rest)
    (hT : ((a + pre.length + 5 : Nat) : Int) + off = T) (hnT : T ≠ gcA) (hbT : base ≤ T)
    (hdT : code.drop (T - base) = markT true 12 ++ ([0xC3] ++ rest')) (ha : a + pre.length + 5 < 2 ^ 64) (hr : m.rip = a)
    (h : ARep c K A m) (hz : c.room m 40) (hg : c.Cfg) (hc : CanM c.toEnv K A.s o) (hst : step A.s o = .next s') :
    Reaches code base (fun m' => m'.rip = a + (pre ++ eCallTo off ++ post).length ∧
      ARep c (kAfter o K) { A with s := outM o A.s s' } m') m := by
  obtain ⟨s0', h0, ag, _, _, held, hT'⟩ := full_step h (hc.can ho) hst
  exact (hI off code rest rest' base a T h1 h2 hb hd hT hnT hbT hdT ha m _ _ s0' hr h0 (h.gcPreM hz hg hc ho)).mono
    fun m' ⟨r, H⟩ => ⟨r, h.gcPostM hz hg hc ho h0 ag held hT' H⟩
end

/-! ## Branches and checks -/

/-- An instruction that changes no register or memory of the program. -/
theorem ARep.frame {c : Ctx} {K : Nat → Bool} {A : Act} {m m' : X} {s' s0' : S} {ds : List Nat} {k : Nat → Bool}
    (h : ARep c K A m) (hz : c.room m 40) (ag : Agree (kdef ds K) c.O s' s0') (hm : s0'.mem = m.mem)
    (hv : VRep k s0' m') (hf : FlagsOk s0' m') (hfr : Frame m m') :
    ARep c (fun v => kdef ds K v || k v) { A with s := s' } m' :=
  h.finish ag hv (hf.sub ag.cc ag.v) hfr.1 hfr.2.1 hfr.2.2.1
    (fun x hx => by have := h.out hz hx.1; rw [hm]; exact hfr.2.2.2 x this.1 (red16 this.2))
    (fun x hx => hfr.2.2.2 x hx.2.2 (red16 (hx.red h hz)))
    (fun x hx => by have := h.out hz hx.2.2; exact hfr.2.2.2 x this.1 (red16 this.2))

theorem branch_mem {s s' : S} {o : Op} (hn : o.isStore = false) (h : step s o = .next s' ∨ step s o = .jump s') :
    s'.mem = s.mem := by
  rcases h with h | h
  · exact step_mem hn h
  · cases o <;> simp only [step, branch, check] at h <;> (try split at h) <;> cases h <;> rfl

/-- A branch at `a` whose offset is `off`: on, or to the target, with the activation after it. -/
theorem lift_branch {o : Op} {pre : List UInt8} {cc : Cc} (hn : o.isStore = false) (hk : kO o = fun _ => false)
    (hB : BrImpl o pre cc) {off : Int} (h1 : -2^31 ≤ off) (h2 : off < 2^31) {code rest : List UInt8} {base a : Nat}
    (hb : base ≤ a) (hd : code.drop (a - base) = pre ++ eJccTo cc.nibble off ++ rest) {m : X} (hm : m.rip = a)
    {c : Ctx} {K : Nat → Bool} {A : Act} (hA : ARep c K A m) (hz : c.room m 40) (ho : o.ok)
    (hu : ∀ v ∈ uses o, K v = false) (hr : reads A.s o = []) :
    (∀ s', step A.s o = .next s' → Reaches code base (fun m' => m'.rip = a + pre.length + 6 ∧
      ARep c (kAfter o K) { A with s := s' } m') m) ∧
    (∀ s', step A.s o = .jump s' → Reaches code base (fun m' =>
      m'.rip = (((a + pre.length + 6 : Nat) : Int) + off).toNat ∧ ARep c (kAfter o K) { A with s := s' } m') m) := by
  have hl := step_local hA.agree ho hu (by rw [hr]; intro p hp; cases hp)
  have H := hB.2 off h1 h2 code rest base a hb hd m (full A.s m) hm hA.full_rep (hA.stackOk hz)
  refine ⟨fun s' hs => ?_, fun s' hs => ?_⟩ <;> rw [hs] at hl <;> cases h0 : step (full A.s m) o with
  | next s0' =>
    rw [h0] at hl
    first
    | exact hl.elim
    | exact (H.1 _ h0).mono fun m' ⟨r, R, F⟩ => ⟨r, by
        have := hA.frame hz hl (branch_mem hn (.inl h0)) R.1 R.2 F
        unfold kAfter; rw [hk]; exact this⟩
  | jump s0' =>
    rw [h0] at hl
    first
    | exact hl.elim
    | exact (H.2 _ h0).mono fun m' ⟨r, R, F⟩ => ⟨r, by
        have := hA.frame hz hl (branch_mem hn (.inr h0)) R.1 R.2 F
        unfold kAfter; rw [hk]; exact this⟩
  | gc s0' => rw [h0] at hl; exact hl.elim
  | undef => rw [h0] at hl; exact hl.elim

/-- The run of an op that only has to keep the program's memory, from what it does to the full state. -/
theorem lift_next {o : Op} {code : List UInt8} {base fin : Nat} (hn : o.isStore = false) {m : X}
    {c : Ctx} {K : Nat → Bool} {A : Act} {s' : S} (hA : ARep c K A m) (hz : c.room m 40) (ho : o.ok)
    (hu : ∀ v ∈ uses o, K v = false) (hr : reads A.s o = []) (hs : step A.s o = .next s')
    (H : ∀ s0', step (full A.s m) o = .next s0' → Reaches code base (fun m' => m'.rip = fin ∧
      VRep (kO o) s0' m' ∧ FlagsOk s0' m' ∧ Frame m m') m) :
    Reaches code base (fun m' => m'.rip = fin ∧ ARep c (kAfter o K) { A with s := s' } m') m := by
  have hl := step_local hA.agree ho hu (by rw [hr]; intro p hp; cases hp)
  rw [hs] at hl
  cases h0 : step (full A.s m) o with
  | next s0' =>
    rw [h0] at hl
    exact (H _ h0).mono fun m' ⟨r, V, F, Fr⟩ => ⟨r, hA.frame hz hl (step_mem hn h0) V F Fr⟩
  | jump _ => rw [h0] at hl; exact hl.elim
  | gc _ => rw [h0] at hl; exact hl.elim
  | undef => rw [h0] at hl; exact hl.elim

theorem step_gc {s s' : S} {o : Op} (h : step s o = .gc s') : s' = s.clobber := by
  cases o <;> simp only [step, branch, check] at h <;> (try split at h) <;> cases h <;> rfl

/-- A check that finds no room: at the call, nothing changed but what the check loses. -/
theorem lift_gcEnd {o : Op} {code : List UInt8} {base start call fin : Nat}
    (hC : CheckFrom o (kO o) code base start call fin) {m : X} (hm : m.rip = start)
    {c : Ctx} {K : Nat → Bool} {A : Act} {s' : S} (hA : ARep c K A m) (hz : c.room m 40) (ho : o.ok)
    (hu : ∀ v ∈ uses o, K v = false) (hr : reads A.s o = []) (hs : step A.s o = .gc s') (hd : defs o = [] ∧ ∀ v, kO o v = true → v = 16) :
    Reaches code base (fun m' => m'.rip = call ∧ (∀ v p, phys v = some p → (K v || v == 16) = false → m'.reg p = s'.reg v) ∧
      ∀ x, c.O x → m'.mem x.toNat = s'.mem x.toNat) m := by
  have hl := step_local hA.agree ho hu (by rw [hr]; intro p hp; cases hp)
  rw [hs] at hl
  cases h0 : step (full A.s m) o with
  | gc s0' =>
    refine ((hC m (full A.s m) hm fun v _ _ => rfl).2 _ h0).mono fun m' ⟨r, V, F, Fr⟩ => ⟨r, ?_⟩
    have ag : Agree (kdef [] K) c.O A.s.clobber (full A.s m).clobber := ⟨fun v hv hk => hA.agree.reg v hv (by simpa [kdef] using hk), hA.agree.mem, rfl, rfl⟩
    rw [step_gc h0] at V F
    have R := hA.frame (ds := []) hz ag rfl V F Fr
    rw [step_gc hs]
    refine ⟨fun v p hp hk => ?_, fun x hx => R.heap x hx.1 hx.2⟩
    rw [← vget_phys hp]
    exact R.regs v (by unfold phys at hp; unfold okReg; split at hp <;> first | omega | cases hp) (by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hk ⊢
      refine ⟨by simp [kdef, hk.1], ?_⟩
      cases h : kO o v
      · rfl
      · exact absurd (hd.2 v h) hk.2)
  | next _ => rw [h0] at hl; exact hl.elim
  | jump _ => rw [h0] at hl; exact hl.elim
  | undef => rw [h0] at hl; exact hl.elim

/-- A check that goes on. -/
theorem lift_check {o : Op} {code : List UInt8} {base start call fin : Nat} (hn : o.isStore = false)
    (hC : CheckFrom o (kO o) code base start call fin) {m : X} (hm : m.rip = start)
    {c : Ctx} {K : Nat → Bool} {A : Act} {s' : S} (hA : ARep c K A m) (hz : c.room m 40) (ho : o.ok)
    (hu : ∀ v ∈ uses o, K v = false) (hr : reads A.s o = []) (hs : step A.s o = .next s') :
    Reaches code base (fun m' => m'.rip = fin ∧ ARep c (kAfter o K) { A with s := s' } m') m :=
  lift_next hn hA hz ho hu hr hs fun s0' h0 => (hC m (full A.s m) hm fun v _ _ => rfl).1 _ h0

theorem Can.plain {gc : Bool} {E : Env} {K : Nat → Bool} {s : S} {o : Op} (h : Can gc E K s o) : Can false E K s o :=
  ⟨h.ok, h.uses, h.rd, h.wr, nofun, nofun⟩

end Mvmproof
