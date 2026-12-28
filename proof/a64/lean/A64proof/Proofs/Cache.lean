import A64proof.Proofs.Lift

/-!
# Code a function has that single templates do not

The translator does three things across instructions, and here each is proved:

* **the slot cache** (`*a64-slot-cache*`).  Inside a basic block it knows which register holds a
  frame slot, and reads the slot with a `MOV`, or nothing.  `CInv C B K`: for each `(i, v)` in `C`,
  if slot `i` holds a word the program knows, vreg `v` is known and holds the same word.  It is about
  the spec's states only; `slotC_ok` is the read, and `cNext` is what is known after an instruction;
* **the merged bounds check** (`a64-bounds-check-match`): `cmp-imm x 0; blt bad; array-len d a;
  cmp x d; bge bad` becomes the length load, one unsigned compare and `B.HS bad` (`bchk_ok`);
* **NOPs** before the head of a loop (`nops_ok`).
-/

namespace A64proof
open Mvmproof

/-! ## What the cache knows -/

/-- `(slot, vreg)` pairs. -/
abbrev Cache := List (Nat × Nat)

def CInv (C : Cache) (B : Act) (K : Nat → Bool) : Prop :=
  ∀ e ∈ C, ∀ w, B.slot e.1 = some w → K e.2 = false ∧ B.s.reg e.2 = w

/-- Vd written. -/
def Cache.kill (C : Cache) (d : Nat) : Cache := C.filter fun e => e.2 != d && e.2 != other d

def Cache.op (C : Cache) (o : Op) : Cache := (defs o).foldl Cache.kill C

def Cache.fr (C : Cache) : FOp → Cache
  | .push _ => C
  | .pop d | .slotAref d _ => C.kill d
  | .slotRef d i => (i, d) :: C.kill d
  | .slotSet i r => (i, r) :: C.filter fun e => e.1 != i
  | .enter _ => []

theorem CInv.nil {B : Act} {K : Nat → Bool} : CInv [] B K := fun _ h => nomatch h

theorem CInv.sub {C C' : Cache} {B : Act} {K : Nat → Bool} (h : CInv C B K) (hs : ∀ e ∈ C', e ∈ C) : CInv C' B K :=
  fun e he => h e (hs e he)

theorem Cache.mem_kill {C : Cache} {d : Nat} {e : Nat × Nat} : e ∈ C.kill d ↔ e ∈ C ∧ e.2 ≠ d ∧ e.2 ≠ other d := by
  simp [Cache.kill]

theorem Cache.mem_foldl {ds : List Nat} : ∀ {C : Cache} {e : Nat × Nat}, e ∈ ds.foldl Cache.kill C →
    e ∈ C ∧ ∀ d ∈ ds, e.2 ≠ d ∧ e.2 ≠ other d := by
  induction ds with
  | nil => intro C e h; exact ⟨h, fun _ h => nomatch h⟩
  | cons d ds ih =>
    intro C e h
    obtain ⟨h1, h2⟩ := ih h
    obtain ⟨h3, h4⟩ := Cache.mem_kill.mp h1
    exact ⟨h3, fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact h4; exact h2 x hx⟩

/-- An instruction changes the vregs in `defs` only. -/
theorem step_reg {o : Op} {s s' : S} (h : step s o = .next s' ∨ step s o = .jump s') {v : Nat} (hv : v ∉ defs o) :
    s'.reg v = s.reg v := by
  rcases h with h | h <;> cases o <;> simp only [defs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  all_goals simp only [step, branch, check] at h
  all_goals (repeat' split at h)
  all_goals first
    | cases h
    | skip
  all_goals simp_all [S.set, S.clobber, S.alloc, upd]

theorem kAfter_keep {o : Op} {K : Nat → Bool} {v : Nat} (hk : K v = false) (h : ∀ d ∈ defs o, v ≠ d ∧ v ≠ other d) :
    kAfter o K v = false := by
  unfold kAfter kO kdef
  rw [hk]
  cases hd : defs o with
  | nil => rfl
  | cons d ds =>
    have := h d (by rw [hd]; exact .head _)
    split <;> simp [A64proof.kill, this.1, this.2]

theorem CInv.op {C : Cache} {B : Act} {K : Nat → Bool} {o : Op} {s' : S} (h : CInv C B K)
    (hs : step B.s o = .next s' ∨ step B.s o = .jump s') : CInv (C.op o) { B with s := s' } (kAfter o K) := fun e he w hw => by
  obtain ⟨h1, h2⟩ := Cache.mem_foldl he
  obtain ⟨h3, h4⟩ := h e h1 w hw
  exact ⟨kAfter_keep h3 h2, (step_reg hs fun hd => (h2 _ hd).1 rfl).trans h4⟩

theorem outS_reg (o : Op) (s s' : S) : (outS o s s').reg = s'.reg := by
  unfold outS; split; rfl; split <;> rfl

theorem CInv.outS {C : Cache} {B : Act} {K : Nat → Bool} {o : Op} {s' : S} (h : CInv C { B with s := s' } K) :
    CInv C { B with s := outS o B.s s' } K := fun e he w hw => by
  obtain ⟨a, b⟩ := h e he w hw
  exact ⟨a, by show (A64proof.outS o B.s s').reg _ = _; rw [outS_reg]; exact b⟩

theorem CInv.outM {C : Cache} {B : Act} {K : Nat → Bool} {g : Nat → UInt8} {o : Op} {s' : S} (h : CInv C { B with s := s' } K) :
    CInv C { B with s := outM g o B.s s' } K := h

theorem kill_keep {K : Nat → Bool} {d v : Nat} (hk : K v = false) (h1 : v ≠ d) (h2 : v ≠ other d) : A64proof.kill K d v = false := by
  simp [A64proof.kill, h1, h2, hk]

theorem CInv.set {C : Cache} {B : Act} {K : Nat → Bool} {d : Nat} {w : UInt64} (h : CInv C B K) :
    CInv (C.kill d) (B.set d w) (A64proof.kill K d) := fun e he x hx => by
  obtain ⟨h1, h2, h3⟩ := Cache.mem_kill.mp he
  obtain ⟨h4, h5⟩ := h e h1 x hx
  exact ⟨kill_keep h4 h2 h3, by simp [Act.set, S.set, upd, h2, h5]⟩

theorem CInv.fr {C : Cache} {B B' : Act} {K : Nat → Bool} {n : Nat} {o : FOp} (h : CInv C B K) (hs : stepF n K B o = some B') :
    CInv (C.fr o) B' (kF K B o) := by
  cases o with
  | push r => simp only [stepF] at hs; cases hs; exact h
  | enter np => exact .nil
  | pop d =>
    simp only [stepF] at hs
    split at hs
    · rename_i w st hst
      cases hs; intro e he x hx
      have := h.set (d := d) (w := w) e he x hx
      simp only [kF, hst, List.head?]; rw [if_neg (by simp)]; exact this
    · rename_i st hst
      cases hs; intro e he x hx
      obtain ⟨h1, h2, h3⟩ := Cache.mem_kill.mp he
      obtain ⟨h4, h5⟩ := h e h1 x hx
      simp only [kF, hst, List.head?]; rw [if_pos trivial]
      exact ⟨by simp [kU, h2, h3, h4], h5⟩
    · cases hs
  | slotRef d i =>
    simp only [stepF] at hs
    split at hs
    · cases hsl : B.slot i with
      | none => rw [hsl] at hs; cases hs
      | some w =>
        rw [hsl] at hs; cases hs
        intro e he x hx
        rcases List.mem_cons.mp he with rfl | he
        · have : B.slot i = some x := hx
          rw [hsl] at this; cases this
          exact ⟨by simp [kF, A64proof.kill], by simp [Act.set, S.set, upd]⟩
        · exact h.set e he x hx
    · cases hs
  | slotSet i r =>
    simp only [stepF] at hs
    split at hs
    · cases hs
      intro e he x hx
      rcases List.mem_cons.mp he with rfl | he
      · simp only [if_true] at hx
        unfold known at hx; split at hx
        · cases hx
        · rename_i hk; cases hx; exact ⟨Bool.eq_false_iff.mpr hk, rfl⟩
      · simp only [List.mem_filter, bne_iff_ne] at he
        simp only [if_neg he.2] at hx
        exact h e he.1 x hx
    · cases hs
  | slotAref d r =>
    simp only [stepF] at hs
    split at hs
    · rename_i hc
      cases hsl : B.slot ((B.s.reg r).toNat / 2) with
      | none => rw [hsl] at hs; cases hs
      | some w => rw [hsl] at hs; cases hs; exact h.set (d := d) (w := w)
    · cases hs

/-! ## The read that is a move, or nothing -/

variable [Loc] {c : Ctx} {K : Nat → Bool} {B B' : Act} {m : A}

theorem Wr.toH {d : Nat} {w : UInt64} {m m' : A} (hd : okReg d) (h : Wr d w m m') : WrH d w m m' :=
  ⟨fun r hf hp => h.1 r (fun e => hf (by subst e; unfold free; omega)) (fun e => hf (by subst e; unfold free; omega)) fun e => by
    unfold dreg at e
    cases hq : phys d with
    | some q => rw [hq] at e; exact hp (by rw [hq, e]; rfl)
    | none => rw [hq] at e; exact hf (by subst e; simp only [Option.getD]; unfold free; omega), h.2⟩

/-- `obj-ref Vd VFP i` when `Vv` holds the slot. -/
def slotCT (d v : Nat) : List UInt32 := if dreg d = dreg v then [] else [eMovReg (dreg d) (dreg v)]

theorem slotC_ok {C : Cache} (h : CInv C B K) {i v d : Nat} (he : (i, v) ∈ C) (hv : okReg v) (hd : okReg d)
    (pv : (phys v).isSome) (pd : (phys d).isSome) : Seg (slotCT d v) (fun m m' => ARep c K B m →
      stepF nslots K B (.slotRef d i) = some B' → ARep c (kF K B (.slotRef d i)) B' m') := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp pv
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp pd
  have dp : dreg v = p := by simp [dreg, hp]
  have dq : dreg d = q := by simp [dreg, hq]
  have lp := (phys_ok hp).1; have lq := (phys_ok hq).1
  have key : ∀ {m m' : A}, ARep c K B m → stepF nslots K B (.slotRef d i) = some B' →
      (∀ w, m.reg p = w → Wr d w m m') → m'.fl = m.fl → ARep c (kF K B (.slotRef d i)) B' m' := fun {m m'} hA hs hw hf => by
    simp only [stepF] at hs
    split at hs
    · cases hsl : B.slot i with
      | none => rw [hsl] at hs; cases hs
      | some w =>
        rw [hsl] at hs; cases hs
        obtain ⟨k1, k2⟩ := h _ he w hsl
        have e : m.reg p = w := by
          have := hA.regs v hv k1; unfold vget at this; rw [hp] at this; rw [← k2]; exact this
        exact hA.wrh hd (Wr.toH hd (hw w e)) (flagsOk_keep rfl rfl hf hA.flags) rfl rfl
    · cases hs
  unfold slotCT; rw [dp, dq]
  split
  · rename_i e; subst e
    exact seg_nil.mono fun m m' e hA hs => by
      subst e
      exact key hA hs (fun w hw => ⟨fun _ _ _ _ => rfl, rfl, fun p' h' => by rw [hq] at h'; cases h'; exact ⟨hw, rfl⟩, fun h' => by rw [hq] at h'; cases h'⟩) rfl
  · exact (seg_w (dec_orrReg (d := q) (n := 31) (m := p) (by omega) (by decide) (by omega))).mono fun m m' e hA hs => by
      rw [ex_mov (by omega) (by omega)] at e
      subst e
      refine key hA hs (fun w hw => ⟨fun r _ _ h3 => ?_, rfl, fun p' h' => ?_, fun h' => by rw [hq] at h'; cases h'⟩) rfl
      · rw [dq] at h3; simp [A.put, upd, h3]
      · rw [hq] at h'; cases h'; exact ⟨by simp [A.put, upd, hw], rfl⟩

/-! ## NOPs -/

def eNop : UInt32 := 0xD503201F
theorem dec_nop : decode eNop.toNat = some .nop := by decide

/-- `k` NOPs change nothing but the pc. -/
theorem seg_nops : ∀ k : Nat, Seg (List.replicate k eNop) (fun m m' => m' = { m with pc := m'.pc })
  | 0 => seg_nil.mono fun m m' e => by subst e; rfl
  | k + 1 => (seg_cons dec_nop (seg_nops k)).mono fun m m' e => by rw [e]; rfl

theorem ARep.pc (h : ARep c K B m) (pc : UInt64) : ARep c K B { m with pc := pc } :=
  ⟨h.env, h.regs, h.flags, h.r18, h.r28, h.fp, h.geo, h.low, h.top, h.heap, h.cfg, h.stk, h.slots, h.save, h.up, h.args, h.cenv, h.win, h.park⟩

/-- What the FP vregs hold is `Here`'s to say (`Call.lean`). -/
theorem ARep.fpv (h : ARep c K B m) (fp : Nat → Option UInt64) : ARep c K { B with fp := fp } m :=
  ⟨h.env, h.regs, h.flags, h.r18, h.r28, h.fp, h.geo, h.low, h.top, h.heap, h.cfg, h.stk, h.slots, h.save, h.up, h.args, h.cenv, h.win, h.park⟩

/-- An instruction that writes a V register. -/
theorem ARep.pcq (h : ARep c K B m) (pc : UInt64) (q : Nat → XV) : ARep c K B { m with pc := pc, q := q } :=
  ⟨h.env, h.regs, h.flags, h.r18, h.r28, h.fp, h.geo, h.low, h.top, h.heap, h.cfg, h.stk, h.slots, h.save, h.up, h.args, h.cenv, h.win, h.park⟩

/-! ## The merged bounds check -/

/-- `x` is no index below the length `l`. -/
def oob (x l : UInt64) : Bool := slt x 0 || !slt x l

theorem oob_eq {x l : UInt64} (h : l.toNat < 2 ^ 63) : decide (l.toNat ≤ x.toNat) = oob x l := by
  have hx := x.toNat_lt
  unfold oob
  rw [slt_ival, slt_ival, ival_eq x, ival_eq l, if_pos h, show ival 0 = 0 from rfl]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  split <;> omega

/-- `array-len Vd Va`, `cmp Vx Vd`, `b.hs` by `off`. -/
def bchkT (x d a : Nat) (off : Int) : List UInt32 := emit (.arrayLen d a) ++ (emit (.cmp x d) ++ [eBcondOff 2 off])

variable {code : List UInt32} {base i j : Nat}

theorem bchk_ok {x d a t : Nat} {off : Int} (hI : HasAt code i (bchkT x d a off) j) (ht : (j : Int) - 1 + off = t)
    (h1 : -2 ^ 18 ≤ off) (h2 : off < 2 ^ 18) (hb : base + 4 * j < 2 ^ 64) (hbt : base + 4 * t < 2 ^ 64)
    (hA : ARep c K B m) (hx : okReg x) (hxd : x ≠ d ∧ x ≠ other d) (hkx : K x = false) (hc : Can c.toEnv K B.s (.arrayLen d a)) {s' : S}
    (hst : step B.s (.arrayLen d a) = .next s') (hp : m.pc.toNat = base + 4 * i) :
    Reach code base (if oob (B.s.reg x) (s'.reg d) then t else j) m (ARep c (kAfter (.arrayLen d a) K) { B with s := s' }) := by
  obtain ⟨rfl, hI⟩ := hI
  have hl : (bchkT x d a off).length = (emit (.arrayLen d a)).length + (emit (.cmp x d)).length + 1 := by simp [bchkT]; omega
  rw [hl] at hb ht ⊢
  rw [show i + ((emit (.arrayLen d a)).length + (emit (.cmp x d)).length + 1) = i + (emit (.arrayLen d a)).length + (emit (.cmp x d)).length + 1 by omega]
  unfold bchkT at hI
  refine (plain_ok rfl hA hc hst ⟨rfl, (List.prefix_append _ _).trans hI⟩ (by omega) hp).trans fun m1 hp1 h1' => ?_
  have c1 := prefix_right hI
  refine ((seg_ff op_cmp hx hc.ok.1).reach hp1 (by
    show _ + 4 * (_ + (emit (.cmp x d)).length) < _; omega) ((List.prefix_append (emit (.cmp x d)) _).trans c1)).trans fun m2 hp2 ⟨sm, fl⟩ => ?_
  change _ = base + 4 * (i + (emit (.arrayLen d a)).length + (emit (.cmp x d)).length) at hp2
  have kx : kAfter (.arrayLen d a) K x = false := kAfter_keep hkx fun e he => by
    simp only [defs, List.mem_singleton] at he; subst he; exact hxd
  have kd : kAfter (.arrayLen d a) K d = false := by
    simp [kAfter, kdef, defs, kO, aliasMov, A64proof.kill]
  have ex : vget m1 x = B.s.reg x := (h1'.regs x hx kx).trans (step_reg (.inl hst) (by simp [defs, hxd.1]))
  have ed : vget m1 d = s'.reg d := h1'.regs d hc.ok.1 kd
  have hlen : (s'.reg d).toNat < 2 ^ 63 := by
    simp only [step, Res.next.injEq] at hst; subst hst
    simp only [S.clobber, S.set, upd, if_true]
    split
    · generalize header B.s.mem (B.s.reg a) = h
      have := h.toNat_lt
      rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight]
      simp only [show (8 : UInt64).toNat % 64 = 8 from rfl, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      omega
    · decide
  have hcc : m2.cond 2 = oob (B.s.reg x) (s'.reg d) := by
    rw [ex, ed] at fl
    have := congrArg (fun f => f.2.2.1) fl
    rw [subF_c, oob_eq hlen] at this
    exact this
  have c2 := prefix_right c1
  refine (reach_bcond (j := if oob (B.s.reg x) (s'.reg d) then t else i + (emit (.arrayLen d a)).length + (emit (.cmp x d)).length + 1)
    (dec_bcondOff (by decide) h1 h2) hp2 c2 (by rw [hcc]; split <;> simp <;> omega) (by split <;> omega)).mono fun m3 e => ?_
  have hn : s'.cc = none ∧ s'.v = none := by simp only [step, Res.next.injEq] at hst; subst hst; exact ⟨rfl, rfl⟩
  have R : ARep c (kAfter (.arrayLen d a) K) { B with s := s' } m2 :=
    h1'.finish (fun v hv hk => by rw [sm.vget]; exact h1'.regs v hv hk) (flagsOk_none _ hn.1 hn.2)
      (fun r hr => sm.1 r (by omega) (by omega)) sm.2.2 (fun x hx => by rw [sm.2.1]; exact h1'.heap x hx)
      (fun x _ _ _ => by rw [sm.2.1]) (fun x _ => by rw [sm.2.1])
  rw [e]; exact R.pc _

/-- The five instructions the check stands for come to the same place: to `bad` from the first test
or the second, or on.  On the way on the state is the check's but for the flags; at `bad` Vd may be
the length where the five would have left it alone. -/
theorem bchk_five {s s1 s2 s3 : S} {x d a : Nat} (hxd : x ≠ d) (h1 : step s (.cmpImm x 0) = .next s1)
    (h2 : step s1 (.arrayLen d a) = .next s2) (h3 : step s2 (.cmp x d) = .next s3) :
    ∃ s', step s (.arrayLen d a) = .next s' ∧ s3.reg = s'.reg ∧ s3.mem = s'.mem ∧
      (step s1 .blt = .jump s1 ∨ (step s1 .blt = .next s1 ∧ step s3 .bge = .jump s3) ↔ oob (s.reg x) (s'.reg d) = true) ∧
      (step s1 .blt = .next s1 ∧ step s3 .bge = .next s3 ↔ oob (s.reg x) (s'.reg d) = false) := by
  simp only [step, Res.next.injEq] at h1 h2 h3
  subst h1; subst h2; subst h3
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  have z' : sx32 0 = 0 := by decide
  simp only [step, branch, z', S.clobber, S.set, upd, if_true, if_neg hxd, oob, CC.cmp, Option.map]
  cases h : slt (s.reg x) 0 <;> cases h' : slt (s.reg x) (if isObj (s.reg a) = true then (header s.mem (s.reg a) >>> 8) <<< 1 else 0) <;> simp_all
end A64proof
