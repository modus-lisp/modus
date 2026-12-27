import Snpfw.Fwl.Compile
import Snpfw.Mod

/-!
# The compiler is correct

`compile_ok`: run from the start of an expression's code, in a frame that holds the values of
the variables in scope, every run of the machine reaches the end of that code with the
expression's value in RAX and the firmware state the semantics gives, RBP and RSP as they were,
and the stack at and above RSP unchanged except the slots the expression's own `let`s use.
-/

namespace Snpfw.Fwl

set_option linter.deprecated false
set_option linter.unusedVariables false
-- the mutual proof is one declaration, so one heartbeat budget
set_option maxHeartbeats 4000000

variable [AddrMap]

/-! ## Code in place -/

/-- `l` is the code at `pc` in `c`. -/
def Seg (c : Array Instr) (pc : Nat) (l : List Instr) : Prop :=
  ∀ i (h : i < l.length), c[pc + i]? = some l[i]

theorem Seg.append {c : Array Instr} {pc : Nat} {l1 l2 : List Instr} (h : Seg c pc (l1 ++ l2)) :
    Seg c pc l1 ∧ Seg c (pc + l1.length) l2 := by
  constructor
  · intro i hi
    have := h i (by simp; omega)
    rwa [List.getElem_append_left hi] at this
  · intro i hi
    have := h (l1.length + i) (by simp; omega)
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at this
    rwa [← Nat.add_assoc] at this

theorem Seg.at {c : Array Instr} {pc pc' : Nat} {l : List Instr} (h : Seg c pc l) (e : pc = pc') :
    Seg c pc' l := e ▸ h

theorem Seg.cons {c : Array Instr} {pc : Nat} {i : Instr} {l : List Instr} (h : Seg c pc (i :: l)) :
    c[pc]? = some i ∧ Seg c (pc + 1) l := by
  refine ⟨by have := h 0 (by simp); simpa only [Nat.add_zero, List.getElem_cons_zero] using this,
    fun j hj => ?_⟩
  have := h (j + 1) (by simp; omega)
  simp only [List.getElem_cons_succ] at this
  rwa [Nat.add_assoc, Nat.add_comm 1 j]

/-! ## One instruction at a time -/

section
variable {c : Array Instr} {P : X → Prop} {x : X}

theorem r_movImm {d : Reg} {n : UInt64} (hc : c[x.pc]? = some (.movImm d n))
    (h : Reaches c P { x with pc := x.pc + 1, reg := upd x.reg d n }) : Reaches c P x :=
  Reaches.one hc ⟨_, .movImm⟩ fun y hy => by cases hy; exact h

theorem r_mov {d s : Reg} (hc : c[x.pc]? = some (.mov d s))
    (h : Reaches c P { x with pc := x.pc + 1, reg := upd x.reg d (x.reg s) }) : Reaches c P x :=
  Reaches.one hc ⟨_, .mov⟩ fun y hy => by cases hy; exact h

theorem r_load {d : Reg} {disp : UInt64} (hc : c[x.pc]? = some (.load d disp)) (hs : InStk (x.reg .rbp + disp))
    (h : Reaches c P { x with pc := x.pc + 1, reg := upd x.reg d (x.stk (x.reg .rbp + disp)) }) :
    Reaches c P x :=
  Reaches.one hc ⟨_, .load hs⟩ fun y hy => by cases hy; exact h

theorem r_store {disp : UInt64} {s : Reg} (hc : c[x.pc]? = some (.store disp s)) (hs : InStk (x.reg .rbp + disp))
    (h : Reaches c P { x with pc := x.pc + 1, stk := updS x.stk (x.reg .rbp + disp) (x.reg s) }) :
    Reaches c P x :=
  Reaches.one hc ⟨_, .store hs⟩ fun y hy => by cases hy; exact h

theorem r_push {s : Reg} (hc : c[x.pc]? = some (.push s)) (hs : s ≠ .rsp) (hk : InStk (x.reg .rsp - 8))
    (h : Reaches c P { x with pc := x.pc + 1, reg := upd x.reg .rsp (x.reg .rsp - 8),
                              stk := updS x.stk (x.reg .rsp - 8) (x.reg s) }) : Reaches c P x :=
  Reaches.one hc ⟨_, .push hs hk⟩ fun y hy => by cases hy; exact h

theorem r_pop {d : Reg} (hc : c[x.pc]? = some (.pop d)) (hd : d ≠ .rsp) (hk : InStk (x.reg .rsp))
    (h : Reaches c P { x with pc := x.pc + 1,
                              reg := upd (upd x.reg .rsp (x.reg .rsp + 8)) d (x.stk (x.reg .rsp)) }) :
    Reaches c P x :=
  Reaches.one hc ⟨_, .pop hd hk⟩ fun y hy => by cases hy; exact h

theorem r_alu {op : BinOp} (hc : c[x.pc]? = some (.alu op))
    (h : ∀ zf cf, Reaches c P
      { x with pc := x.pc + 1, reg := upd x.reg .rax (op.eval (x.reg .rax) (x.reg .rcx)),
               zf := zf, cf := cf }) :
    Reaches c P x :=
  Reaches.one hc ⟨_, .alu (zf := false) (cf := false)⟩ fun y hy => by cases hy; exact h _ _

theorem r_subRsp {n : UInt64} (hc : c[x.pc]? = some (.subRsp n))
    (h : ∀ zf cf, Reaches c P
      { x with pc := x.pc + 1, reg := upd x.reg .rsp (x.reg .rsp - n), zf := zf, cf := cf }) :
    Reaches c P x :=
  Reaches.one hc ⟨_, .subRsp (zf := false) (cf := false)⟩ fun y hy => by cases hy; exact h _ _

theorem r_addRsp {n : UInt64} (hc : c[x.pc]? = some (.addRsp n))
    (h : ∀ zf cf, Reaches c P
      { x with pc := x.pc + 1, reg := upd x.reg .rsp (x.reg .rsp + n), zf := zf, cf := cf }) :
    Reaches c P x :=
  Reaches.one hc ⟨_, .addRsp (zf := false) (cf := false)⟩ fun y hy => by cases hy; exact h _ _

theorem r_cmp (hc : c[x.pc]? = some .cmp)
    (h : Reaches c P { x with pc := x.pc + 1, zf := x.reg .rax == x.reg .rcx,
                              cf := decide (x.reg .rax < x.reg .rcx) }) : Reaches c P x :=
  Reaches.one hc ⟨_, .cmp⟩ fun y hy => by cases hy; exact h

theorem r_setcc {cc : CmpOp} (hc : c[x.pc]? = some (.setcc cc))
    (h : Reaches c P { x with pc := x.pc + 1,
                              reg := upd x.reg .rax (if cc.flags x.zf x.cf then 1 else 0) }) :
    Reaches c P x :=
  Reaches.one hc ⟨_, .setcc⟩ fun y hy => by cases hy; exact h

theorem r_xor1 (hc : c[x.pc]? = some .xor1)
    (h : ∀ zf cf, Reaches c P
      { x with pc := x.pc + 1, reg := upd x.reg .rax ((x.reg .rax &&& 0xffffffff) ^^^ 1),
               zf := zf, cf := cf }) : Reaches c P x :=
  Reaches.one hc ⟨_, .xor1 (zf := false) (cf := false)⟩ fun y hy => by cases hy; exact h _ _

theorem r_test (hc : c[x.pc]? = some .test)
    (h : Reaches c P { x with pc := x.pc + 1, zf := (x.reg .rax &&& 0xffffffff) == 0, cf := false }) :
    Reaches c P x :=
  Reaches.one hc ⟨_, .test⟩ fun y hy => by cases hy; exact h

theorem r_jz {off : Int} (hc : c[x.pc]? = some (.jz off))
    (h1 : x.zf = true → Reaches c P { x with pc := jumpTo x.pc off })
    (h2 : x.zf = false → Reaches c P { x with pc := x.pc + 1 }) : Reaches c P x :=
  Reaches.one hc ⟨_, .jz⟩ fun y hy => by
    cases hy
    cases hz : x.zf
    · have := h2 hz; simp only [hz, Bool.false_eq_true, ↓reduceIte] at this ⊢; exact this
    · have := h1 hz; simp only [hz, ↓reduceIte] at this ⊢; exact this

theorem r_jnz {off : Int} (hc : c[x.pc]? = some (.jnz off))
    (h1 : x.zf = false → Reaches c P { x with pc := jumpTo x.pc off })
    (h2 : x.zf = true → Reaches c P { x with pc := x.pc + 1 }) : Reaches c P x :=
  Reaches.one hc ⟨_, .jnz⟩ fun y hy => by
    cases hy
    cases hz : x.zf
    · have := h1 hz; simp only [hz, Bool.false_eq_true, ↓reduceIte] at this ⊢; exact this
    · have := h2 hz; simp only [hz, ↓reduceIte] at this ⊢; exact this

theorem r_jmp {off : Int} (hc : c[x.pc]? = some (.jmp off))
    (h : Reaches c P { x with pc := jumpTo x.pc off }) : Reaches c P x :=
  Reaches.one hc ⟨_, .jmp⟩ fun y hy => by cases hy; exact h

theorem r_jae {off : Int} (hc : c[x.pc]? = some (.jae off))
    (h1 : x.cf = false → Reaches c P { x with pc := jumpTo x.pc off })
    (h2 : x.cf = true → Reaches c P { x with pc := x.pc + 1 }) : Reaches c P x :=
  Reaches.one hc ⟨_, .jae⟩ fun y hy => by
    cases hy
    cases hz : x.cf
    · have := h1 hz; simp only [hz, Bool.false_eq_true, ↓reduceIte] at this ⊢; exact this
    · have := h2 hz; simp only [hz, ↓reduceIte] at this ⊢; exact this

theorem r_cmpMem {disp : UInt64} (hc : c[x.pc]? = some (.cmpMem disp)) (hs : InStk (x.reg .rbp + disp))
    (h : Reaches c P { x with pc := x.pc + 1, zf := x.reg .rax == x.stk (x.reg .rbp + disp),
                              cf := decide (x.reg .rax < x.stk (x.reg .rbp + disp)) }) :
    Reaches c P x :=
  Reaches.one hc ⟨_, .cmpMem hs⟩ fun y hy => by cases hy; exact h

theorem r_incMem {disp : UInt64} (hc : c[x.pc]? = some (.incMem disp)) (hs : InStk (x.reg .rbp + disp))
    (h : ∀ zf cf, Reaches c P
      { x with pc := x.pc + 1, stk := updS x.stk (x.reg .rbp + disp) (x.stk (x.reg .rbp + disp) + 1),
               zf := zf, cf := cf }) : Reaches c P x :=
  Reaches.one hc ⟨_, .incMem (zf := false) (cf := false) hs⟩ fun y hy => by cases hy; exact h _ _

theorem r_callPrim {p : PrimOp} {v : UInt64} {s' : St} (hc : c[x.pc]? = some (.callPrim p))
    (h8 : Room 1 (x.reg .rsp)) (hrun : p.run (argRegs.map x.reg) x.st = .ok v s')
    (h : ∀ reg' stk' zf cf, (∀ r, r.calleeSaved = true → reg' r = x.reg r) →
      (p.hasValue = true → reg' .rax = v) →
      (∀ a, (x.reg .rsp).toNat ≤ a.toNat → stk' a = x.stk a) →
      Reaches c P { pc := x.pc + 1, reg := reg', zf := zf, cf := cf, stk := stk', st := s' }) :
    Reaches c P x := by
  refine Reaches.one hc ⟨_, .callPrim (reg' := upd x.reg .rax v) (stk' := x.stk) (zf := false)
    (cf := false) h8 hrun (fun r hr => ?_) (fun _ => by simp [upd]) (fun _ _ => rfl)⟩ ?_
  · cases r <;> simp_all [upd, Reg.calleeSaved]
  · intro y hy
    cases hy with
    | callPrim _ hrun' h1 h2 h3 =>
      rw [hrun] at hrun'; cases hrun'
      exact h _ _ _ _ h1 h2 h3

theorem r_callProc {t : Nat} (hc : c[x.pc]? = some (.callProc t)) (hk : InStk (x.reg .rsp - 8))
    (h : Reaches c P { x with pc := t, reg := upd x.reg .rsp (x.reg .rsp - 8),
                              stk := updS x.stk (x.reg .rsp - 8) (AddrMap.ra (x.pc + 1)) }) :
    Reaches c P x :=
  Reaches.one hc ⟨_, .callProc hk⟩ fun y hy => by cases hy; exact h

theorem r_cmpImm {n : UInt64} (hc : c[x.pc]? = some (.cmpImm n))
    (h : Reaches c P { x with pc := x.pc + 1, zf := x.reg .rax == n, cf := decide (x.reg .rax < n) }) :
    Reaches c P x :=
  Reaches.one hc ⟨_, .cmpImm⟩ fun y hy => by cases hy; exact h

theorem r_loadTab {name : String} {t : List UInt64} (hc : c[x.pc]? = some (.loadTab name t))
    (hr : (x.reg .rax).toNat < t.length)
    (h : ∀ w, Reaches c P
      { x with pc := x.pc + 1, reg := upd (upd x.reg .rcx w) .rax (t.getD (x.reg .rax).toNat 0) }) :
    Reaches c P x :=
  Reaches.one hc ⟨_, .loadTab (w := 0) hr⟩ fun y hy => by cases hy; exact h _

theorem r_ret (hc : c[x.pc]? = some .ret) (hk : InStk (x.reg .rsp))
    (h : Reaches c P { x with pc := AddrMap.dec (x.stk (x.reg .rsp)), reg := upd x.reg .rsp (x.reg .rsp + 8) }) :
    Reaches c P x :=
  Reaches.one hc ⟨_, .ret hk⟩ fun y hy => by cases hy; exact h
end

/-! ## Addresses on the stack -/

theorem sub_toNat (R : UInt64) (m : Nat) (h : m ≤ R.toNat) : (R - UInt64.ofNat m).toNat = R.toNat - m := by
  have hm : (UInt64.ofNat m).toNat = m := UInt64.toNat_ofNat_of_lt' (by have := R.toNat_lt; simp only [UInt64.size] at *; omega)
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hm]; exact h), hm]

/-- Slot `k` of the frame at `bp`. -/
def slotAddr (bp : UInt64) (k : Nat) : UInt64 := bp - UInt64.ofNat (8 * k)

theorem slotDisp_add (bp : UInt64) (k : Nat) : bp + slotDisp k = slotAddr bp k := by
  unfold slotDisp slotAddr
  rw [UInt64.ofNat_mul]; grind

theorem ne_of_toNat {a b : UInt64} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (e ▸ rfl)

theorem sub8 (R : UInt64) (m : Nat) : R - UInt64.ofNat m - 8 = R - UInt64.ofNat (m + 8) := by
  rw [UInt64.ofNat_add]; grind

theorem add8 (R : UInt64) (m : Nat) : R - UInt64.ofNat (m + 8) + 8 = R - UInt64.ofNat m := by
  rw [UInt64.ofNat_add]; grind

/-- `R` is an aligned address in the stack's pages with `k` words of them below it. -/
abbrev StkTop (k : Nat) (R : UInt64) : Prop := 0x808000 + 8 * k ≤ R.toNat ∧ R.toNat ≤ 0x810000 ∧ R.toNat % 8 = 0

theorem stk_sub {k m : Nat} {R : UInt64} (h : StkTop k R) (hm : 1 ≤ m) (hmk : m ≤ k) :
    InStk (R - UInt64.ofNat (8 * m)) := by
  rw [InStk, sub_toNat _ _ (by omega)]; omega

theorem stk_sub8 {k : Nat} {R : UInt64} (h : StkTop k R) (hk : 1 ≤ k) : InStk (R - 8) := by
  have := stk_sub h (Nat.le_refl 1) hk; simpa using this

theorem StkTop.down {k : Nat} {R : UInt64} (h : StkTop (k + 1) R) : StkTop k (R - 8) := by
  have e : (R - 8).toNat = R.toNat - 8 := sub_toNat R 8 (by omega)
  unfold StkTop; rw [e]; omega

theorem StkTop.mono {k j : Nat} {R : UInt64} (h : StkTop k R) (hj : j ≤ k) : StkTop j R := by
  unfold StkTop at *; omega

theorem room_top {k : Nat} {R : UInt64} (h : Room k R) : StkTop k R := by
  unfold Room at h; unfold StkTop; omega

theorem room_sub8 {R : UInt64} (h : Room 1 R) : InStk (R - 8) := stk_sub8 (room_top h) (Nat.le_refl 1)

theorem room_sub16 {R : UInt64} (h : Room 1 R) : InStk (R - 8 - 8) := by
  unfold Room at h
  have e : (R - 8).toNat = R.toNat - 8 := sub_toNat R 8 (by omega)
  have e2 : (R - 8 - 8).toNat = R.toNat - 16 := by
    show (R - 8 - UInt64.ofNat 8).toNat = _
    rw [sub_toNat (R - 8) 8 (by omega), e]; omega
  rw [InStk, e2]; omega

/-! ## The frame -/

/-- The machine holds the frame at `bp` for the variables `ctx` (slots up to `n` of `F`), with
the values `ρ`; RSP is below the frame. -/
structure Inv (ctx : Ctx) (n F : Nat) (ρ : Env) (bp : UInt64) (x : X) : Prop where
  rbp : x.reg .rbp = bp
  slots : ∀ y k, ctx.lookup y = some k → 1 ≤ k ∧ k ≤ n ∧ x.stk (slotAddr bp k) = ρ y
  unbound : ∀ y, ctx.lookup y = none → ρ y = 0
  geom : (x.reg .rsp).toNat + 8 * F ≤ bp.toNat
  nF : n ≤ F
  /-- the frame is in the ROM's stack pages, its slots aligned -/
  frame : 0x808000 + 8 * F ≤ bp.toNat ∧ bp.toNat ≤ 0x810000 ∧ bp.toNat % 8 = 0

/-- From `x` to `y`, the stack at and above `x`'s RSP is unchanged, but for the slots above
`n`. -/
def Keep (n F : Nat) (bp : UInt64) (x y : X) : Prop :=
  ∀ a, (x.reg .rsp).toNat ≤ a.toNat → (∀ k, n < k → k ≤ F → a ≠ slotAddr bp k) → y.stk a = x.stk a

theorem Keep.refl {n F bp} (x : X) : Keep n F bp x x := fun _ _ _ => rfl

/-- Halted by `fail`: at the call of `fw_prim_fail`, with the code in RDI and the state the
semantics fails with; the call's return address goes to a word of the stack. -/
def Halted (c : Array Instr) (e : UInt64) (s : St) (y : X) : Prop :=
  c[y.pc]? = some .callFail ∧ y.reg .rdi = e ∧ y.st = s ∧ InStk (y.reg .rsp - 8)

/-- ... and of arguments put in slots `n+1`, .... -/
def PostS (c : Array Instr) (r : EStateM.Result UInt64 St (List UInt64)) (len n F : Nat) (bp : UInt64) (x y : X) : Prop :=
  match r with
  | .ok vs s' => y.pc = x.pc + len ∧ y.st = s' ∧ y.reg .rbp = bp ∧ y.reg .rsp = x.reg .rsp ∧
      (∀ j, j < vs.length → y.stk (slotAddr bp (n + 1 + j)) = vs.getD j 0) ∧ Keep n F bp x y
  | .error e s' => Halted c e s' y

/-- What a run of an expression's code (`len` instructions) has done when it ends. -/
def Post (c : Array Instr) (r : EStateM.Result UInt64 St UInt64) (len n F : Nat) (bp : UInt64) (x y : X) : Prop :=
  match r with
  | .ok v s' => y.pc = x.pc + len ∧ y.st = s' ∧ y.reg .rax = v ∧ y.reg .rbp = bp ∧
      y.reg .rsp = x.reg .rsp ∧ Keep n F bp x y
  | .error e s' => Halted c e s' y

/-- ... and of arguments' code: each value pushed, the first highest. -/
def PostA (c : Array Instr) (r : EStateM.Result UInt64 St (List UInt64)) (len n F : Nat) (bp : UInt64) (x y : X) : Prop :=
  match r with
  | .ok vs s' => y.pc = x.pc + len ∧ y.st = s' ∧ y.reg .rbp = bp ∧
      y.reg .rsp = x.reg .rsp - UInt64.ofNat (8 * vs.length) ∧
      (∀ i, i < vs.length → y.stk (x.reg .rsp - UInt64.ofNat (8 * (i + 1))) = vs.getD i 0) ∧
      Keep n F bp x y
  | .error e s' => Halted c e s' y

/-- ... and of a condition's code: 1 in RAX if it holds, else 0. -/
def PostC (c : Array Instr) (r : EStateM.Result UInt64 St Bool) (len n F : Nat) (bp : UInt64) (x y : X) : Prop :=
  match r with
  | .ok b s' => y.pc = x.pc + len ∧ y.st = s' ∧ y.reg .rax = (if b then 1 else 0) ∧
      y.reg .rbp = bp ∧ y.reg .rsp = x.reg .rsp ∧ Keep n F bp x y
  | .error e s' => Halted c e s' y

mutual
/-- Well-formed for the code `code`: each primitive and procedure gets as many arguments as it
takes, each called procedure's code is at its address, and the code is addressable. -/
def Expr.wf (code : Array Instr) : Expr → Prop
  | .lit _ | .var _ => True
  | .bin _ a b => a.wf code ∧ b.wf code
  | .letE _ e b => e.wf code ∧ b.wf code
  | .seq a b => a.wf code ∧ b.wf code
  | .prim p args => args.length = p.arity ∧ args.wf code
  | .ite c a b => c.wf code ∧ a.wf code ∧ b.wf code
  | .when c b => c.wf code ∧ b.wf code
  | .forE _ lo hi b => lo.wf code ∧ hi.wf code ∧ b.wf code
  | .foldE _ lo hi xs inits step rest =>
      lo.wf code ∧ hi.wf code ∧ inits.length = xs.length ∧ inits.wf code ∧ step.wf code xs.length ∧
        rest.wf code
  | .call _ params body hv addr args =>
      params.length = args.length ∧ Seg code addr (compileProc params body hv) ∧
        AddrMap.Ok code.size ∧ body.wf code ∧ args.wf code
  | .tref _ t idx => t.length < 2 ^ 31 ∧ idx.wf code
  | .fail _ => True
def Args.wf (code : Array Instr) : Args → Prop
  | .nil => True
  | .cons e r => e.wf code ∧ r.wf code
def Cond.wf (code : Array Instr) : Cond → Prop
  | .cmp _ a b => a.wf code ∧ b.wf code
  | .not c => c.wf code
  | .and a b | .or a b => a.wf code ∧ b.wf code
/-- ... and every `next` gives the `m` carried values. -/
def FStep.wf (code : Array Instr) (m : Nat) : FStep → Prop
  | .next args => args.length = m ∧ args.wf code
  | .seq e s => e.wf code ∧ s.wf code m
  | .letS _ e s => e.wf code ∧ s.wf code m
  | .ite c a b => c.wf code ∧ a.wf code m ∧ b.wf code m
  | .foldS _ lo hi xs inits step rest =>
      lo.wf code ∧ hi.wf code ∧ inits.length = xs.length ∧ inits.wf code ∧ step.wf code xs.length ∧
        rest.wf code m
end

theorem flags_cmp (op : CmpOp) (a b : UInt64) : op.flags (a == b) (decide (a < b)) = op.eval a b := by
  have e : (a = b) ↔ a.toNat = b.toNat := UInt64.toNat_inj.symm
  cases op <;> simp only [CmpOp.flags, CmpOp.eval] <;> rw [Bool.eq_iff_iff] <;>
    simp [bne, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, e] <;> omega

theorem test_val (b : Bool) : (((if b then (1 : UInt64) else 0) &&& 0xffffffff) == 0) = !b := by
  cases b <;> decide

theorem xor1_val (b : Bool) :
    ((if b then (1 : UInt64) else 0) &&& 0xffffffff) ^^^ 1 = if !b then 1 else 0 := by
  cases b <;> decide

theorem jumpTo_fwd (pc k : Nat) : jumpTo pc (k : Int) = pc + 1 + k := by unfold jumpTo; omega

theorem jumpTo_fwd1 (pc k : Nat) : jumpTo pc ((k : Int) + 1) = pc + 2 + k := by unfold jumpTo; omega

/-! ## Primitives -/

theorem PrimOp.run_congr (p : PrimOp) {l l' : List UInt64}
    (h : ∀ i, i < p.arity → l.getD i 0 = l'.getD i 0) : p.run l = p.run l' := by
  cases p <;> simp only [PrimOp.run, PrimOp.arity] at h ⊢ <;>
    (try rw [h 0 (by omega)]) <;> (try rw [h 1 (by omega)]) <;> (try rw [h 2 (by omega)])

theorem PrimOp.run_ok (p : PrimOp) (l : List UInt64) (s : St) : ∃ v s', p.run l s = .ok v s' := by
  cases p <;> simp only [PrimOp.run, Prim.vmgexitMsr, Prim.load8, Prim.load64, Prim.ioIn] <;>
    first
    | exact ⟨_, _, rfl⟩
    | (unfold Prim.pvalidate; dsimp only; (repeat' split) <;> exact ⟨_, _, rfl⟩)

theorem PrimOp.run_noValue {p : PrimOp} {l : List UInt64} {s s' : St} {v : UInt64}
    (hp : p.hasValue = false) (e : p.run l s = .ok v s') : v = 0 := by
  cases p <;> simp only [PrimOp.hasValue, Bool.true_eq_false] at hp <;> cases e <;> rfl

/-! ## Popping the arguments into registers -/

theorem popArgs_succ {k : Nat} (hk : k < 6) :
    popArgs (k + 1) = .pop (argRegs.getD k .rax) :: popArgs k := by
  obtain _|_|_|_|_|_|k := k <;> first | rfl | omega

theorem argReg_fresh {k : Nat} (hk : k < 6) : argRegs.getD k .rax ∉ argRegs.take k ∧
    argRegs.getD k .rax ≠ .rsp := by
  obtain _|_|_|_|_|_|k := k <;> first | decide | omega

theorem take_succ_mem {k : Nat} (hk : k < 6) {r : Reg} (h : r ∉ argRegs.take (k + 1)) :
    r ∉ argRegs.take k ∧ r ≠ argRegs.getD k .rax := by
  obtain _|_|_|_|_|_|k := k <;> (try omega) <;> cases r <;> simp_all [argRegs]

theorem pops_ok {c : Array Instr} {P : X → Prop} (vs : List UInt64) (R : UInt64) :
    ∀ (k : Nat) (x : X), k ≤ 6 → Seg c x.pc (popArgs k) →
    x.reg .rsp = R - UInt64.ofNat (8 * k) → 8 * k ≤ R.toNat → StkTop k R →
    (∀ i, i < k → x.stk (R - UInt64.ofNat (8 * (i + 1))) = vs.getD i 0) →
    (∀ y : X, y.pc = x.pc + k → y.reg .rsp = R → (∀ i, i < k → y.reg (argRegs.getD i .rax) = vs.getD i 0) →
      (∀ r, r ∉ argRegs.take k → r ≠ .rsp → y.reg r = x.reg r) → y.stk = x.stk → y.st = x.st →
      Reaches c P y) →
    Reaches c P x := by
  intro k
  induction k with
  | zero =>
    intro x _ _ hrsp _ _ _ h
    refine h x rfl ?_ (fun i hi => by omega) (fun _ _ _ => rfl) rfl rfl
    rw [hrsp]; simp
  | succ k ih =>
    intro x hk hseg hrsp hR hS hstk h
    rw [popArgs_succ (by omega)] at hseg
    obtain ⟨hc, hseg⟩ := hseg.cons
    obtain ⟨hfresh, hnr⟩ := argReg_fresh (k := k) (by omega)
    refine r_pop hc hnr (by rw [hrsp]; exact stk_sub hS (by omega) (Nat.le_refl _)) ?_
    refine ih _ (by omega) hseg ?_ (by omega) (hS.mono (by omega)) (fun i hi => hstk i (by omega)) ?_
    · simp only [upd, hnr.symm, ↓reduceIte, hrsp]
      rw [show 8 * (k + 1) = 8 * k + 8 by omega, add8]
    · intro y hpc hry hargs hother hstk' hst
      refine h y (by rw [hpc]; simp; omega) hry (fun i hi => ?_) (fun r hr hrs => ?_) hstk' hst
      · by_cases hik : i < k
        · exact hargs i hik
        · have : i = k := by omega
          subst this
          rw [hother _ hfresh hnr]
          simp only [upd, ite_true, hrsp]
          exact hstk i (by omega)
      · obtain ⟨h1, h2⟩ := take_succ_mem (by omega) hr
        rw [hother r h1 hrs]
        simp only [upd, h2, hrs, ↓reduceIte]

/-! ## Carrying the frame -/

theorem slot_toNat {bp : UInt64} {k : Nat} (h : 8 * k ≤ bp.toNat) :
    (slotAddr bp k).toNat = bp.toNat - 8 * k := sub_toNat bp _ h

theorem rsp8_toNat {R : UInt64} (h : 8 ≤ R.toNat) : (R - 8).toNat = R.toNat - 8 := sub_toNat R 8 h

theorem Keep.trans {n F : Nat} {bp : UInt64} {x y z : X} (h1 : Keep n F bp x y) (h2 : Keep n F bp y z)
    (hr : (y.reg .rsp).toNat ≤ (x.reg .rsp).toNat) : Keep n F bp x z :=
  fun a ha hs => (h2 a (Nat.le_trans hr ha) hs).trans (h1 a ha hs)

theorem Keep.succ {n F : Nat} {bp : UInt64} {x y : X} (h : Keep (n + 1) F bp x y) : Keep n F bp x y :=
  fun a ha hs => h a ha fun k hk hkF => hs k (by omega) hkF

/-- A slot in use is at or above RSP, and is none of the free slots. -/
theorem Inv.slot_facts {ctx : Ctx} {n F : Nat} {ρ : Env} {bp : UInt64} {x : X}
    (hi : Inv ctx n F ρ bp x) {k : Nat} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (x.reg .rsp).toNat ≤ (slotAddr bp k).toNat ∧ ∀ j, n < j → j ≤ F → slotAddr bp k ≠ slotAddr bp j := by
  have := hi.geom; have := hi.nF
  refine ⟨by rw [slot_toNat (by omega)]; omega, fun j hj hjF => ne_of_toNat ?_⟩
  rw [slot_toNat (by omega), slot_toNat (by omega)]; omega

/-- Each slot of the frame is a word of the stack. -/
theorem Inv.slot_stk {ctx : Ctx} {n F : Nat} {ρ : Env} {bp : UInt64} {x : X}
    (hi : Inv ctx n F ρ bp x) {k : Nat} (hk : 1 ≤ k) (hkF : k ≤ F) : InStk (slotAddr bp k) := by
  have := hi.frame
  rw [InStk, slot_toNat (by omega)]; omega

theorem Inv.slot_stk' {ctx : Ctx} {n F : Nat} {ρ : Env} {bp : UInt64} {x : X}
    (hi : Inv ctx n F ρ bp x) {k : Nat} (hk : 1 ≤ k) (hkF : k ≤ F) : InStk (bp + slotDisp k) := by
  rw [slotDisp_add]; exact hi.slot_stk hk hkF

theorem Inv.keep {ctx : Ctx} {n F : Nat} {ρ : Env} {bp : UInt64} {x y : X}
    (hi : Inv ctx n F ρ bp x) (hk : Keep n F bp x y) (hb : y.reg .rbp = bp)
    (hr : (y.reg .rsp).toNat ≤ (x.reg .rsp).toNat) : Inv ctx n F ρ bp y where
  rbp := hb
  slots := fun v k hl => by
    obtain ⟨h1, h2, h3⟩ := hi.slots v k hl
    obtain ⟨f1, f2⟩ := hi.slot_facts h1 h2
    exact ⟨h1, h2, (hk _ f1 f2).trans h3⟩
  unbound := hi.unbound
  geom := by have := hi.geom; omega
  nF := hi.nF
  frame := hi.frame

theorem Inv.congr {ctx : Ctx} {n F : Nat} {ρ : Env} {bp : UInt64} {x y : X}
    (h : Inv ctx n F ρ bp x) (hr : y.reg = x.reg) (hs : y.stk = x.stk) : Inv ctx n F ρ bp y where
  rbp := by rw [hr]; exact h.rbp
  slots := by rw [hs]; exact h.slots
  unbound := h.unbound
  geom := by rw [hr]; exact h.geom
  nF := h.nF
  frame := h.frame

/-! ## The semantics, a step at a time -/

theorem bind_apply {α β : Type} (m : M α) (f : α → M β) (s : St) :
    (m >>= f) s = match m s with | .ok a s' => f a s' | .error e s' => .error e s' := by
  show EStateM.bind m f s = _
  cases h : m s <;> simp [EStateM.bind, h]

/-- The error branch after a part's code: the part failed, so the whole fails the same way,
halted where the part's code left the machine.  `hs`: the part's result and the earlier ones. -/
syntax "err_out " ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| err_out $hp [$hs,*]) => `(tactic| (
      refine .done ?_
      simp only [Post, PostA, PostC, PostS, $hs,*] at $hp:ident
      try simp only [Post, PostA, PostC, PostS, Expr.eval, Args.eval, Cond.eval, FStep.eval,
        bind_apply, $hs,*]
      exact $hp))

theorem eval_bind {α β : Type} {m : M α} {f : α → M β} {s s1 : St} {a : α} (h : m s = .ok a s1) :
    (m >>= f) s = f a s1 := bind_ok h

theorem argRegs_getD_map (f : Reg → UInt64) {i : Nat} (hi : i < 6) :
    (argRegs.map f).getD i 0 = f (argRegs.getD i .rax) := by
  obtain _|_|_|_|_|_|i := i <;> first | rfl | omega

theorem args_eval_length (ρ : Env) : ∀ (args : Args) (s s' : St) (vs : List UInt64),
    args.eval ρ s = .ok vs s' → vs.length = args.length
  | .nil, s, s', vs, e => by simp only [Args.eval] at e; cases e; rfl
  | .cons a r, s, s', vs, e => by
    simp only [Args.eval] at e
    obtain ⟨v, s1, e1, e⟩ := bind_ok_inv e
    obtain ⟨vs', s2, e2, e⟩ := bind_ok_inv e
    cases e
    simp only [List.length_cons, Args.length, args_eval_length ρ r _ _ vs' e2]

theorem Args.length_le_need : ∀ a : Args, a.length ≤ a.need
  | .nil => by simp [Args.length, Args.need]
  | .cons e r => by have := Args.length_le_need r; simp only [Args.length, Args.need]; omega

theorem FStep.need_ge {code : Array Instr} : ∀ (s : FStep) (m : Nat), s.wf code m → m ≤ s.need
  | .next a, m, h => by
    simp only [FStep.wf] at h; simp only [FStep.need]; have := a.length_le_need; omega
  | .seq e s, m, h => by
    simp only [FStep.wf] at h; simp only [FStep.need]; have := FStep.need_ge s m h.2; omega
  | .letS _ e s, m, h => by
    simp only [FStep.wf] at h; simp only [FStep.need]; have := FStep.need_ge s m h.2; omega
  | .ite c a b, m, h => by
    simp only [FStep.wf] at h; simp only [FStep.need]; have := FStep.need_ge a m h.2.1; omega
  | .foldS _ lo hi xs inits step rest, m, h => by
    simp only [FStep.wf] at h; simp only [FStep.need]; have := FStep.need_ge rest m h.2.2.2.2.2; omega

theorem FStep.eval_length {code : Array Instr} : ∀ (s : FStep) (m : Nat) (ρ : Env) (σ σ' : St) (vs : List UInt64),
    s.wf code m → s.eval ρ σ = .ok vs σ' → vs.length = m
  | .next a, m, ρ, σ, σ', vs, h, e => by
    simp only [FStep.wf] at h; simp only [FStep.eval] at e
    rw [args_eval_length ρ a _ _ _ e, h.1]
  | .seq e s, m, ρ, σ, σ', vs, h, ev => by
    simp only [FStep.wf] at h; simp only [FStep.eval] at ev
    obtain ⟨_, _, _, ev⟩ := bind_ok_inv ev
    exact FStep.eval_length s m ρ _ _ _ h.2 ev
  | .letS _ e s, m, ρ, σ, σ', vs, h, ev => by
    simp only [FStep.wf] at h; simp only [FStep.eval] at ev
    obtain ⟨_, _, _, ev⟩ := bind_ok_inv ev
    exact FStep.eval_length s m _ _ _ _ h.2 ev
  | .ite c a b, m, ρ, σ, σ', vs, h, ev => by
    simp only [FStep.wf] at h; simp only [FStep.eval] at ev
    obtain ⟨bc, _, _, ev⟩ := bind_ok_inv ev
    cases bc
    · exact FStep.eval_length b m ρ _ _ _ h.2.2 ev
    · exact FStep.eval_length a m ρ _ _ _ h.2.1 ev
  | .foldS _ lo hi xs inits step rest, m, ρ, σ, σ', vs, h, ev => by
    simp only [FStep.wf] at h; simp only [FStep.eval] at ev
    obtain ⟨_, _, _, ev⟩ := bind_ok_inv ev
    obtain ⟨_, _, _, ev⟩ := bind_ok_inv ev
    obtain ⟨_, _, _, ev⟩ := bind_ok_inv ev
    obtain ⟨_, _, _, ev⟩ := bind_ok_inv ev
    exact FStep.eval_length rest m _ _ _ _ h.2.2.2.2.2 ev

theorem argRegs_upd_rsp (f : Reg → UInt64) (v : UInt64) : argRegs.map (upd f .rsp v) = argRegs.map f := by
  simp [argRegs, upd]

/-- A primitive call, aligned or not. -/
theorem call_ok {c : Array Instr} {P : X → Prop} {y : X} {dep : Nat} {p : PrimOp} {v : UInt64} {s' : St}
    (hseg : Seg c y.pc (alignedCall dep (.callPrim p)))
    (hrun : p.run (argRegs.map y.reg) y.st = .ok v s') (h16 : Room 2 (y.reg .rsp))
    (h : ∀ z : X, z.pc = y.pc + (alignedCall dep (.callPrim p)).length → z.st = s' →
      (∀ r, r.calleeSaved = true → z.reg r = y.reg r) → (p.hasValue = true → z.reg .rax = v) →
      (∀ a, (y.reg .rsp).toNat ≤ a.toNat → z.stk a = y.stk a) → Reaches c P z) :
    Reaches c P y := by
  unfold alignedCall at hseg h
  split at hseg
  · rename_i hodd
    simp only [hodd, ↓reduceIte] at h
    obtain ⟨hc1, hseg⟩ := hseg.cons
    obtain ⟨hc2, hseg⟩ := hseg.cons
    obtain ⟨hc3, -⟩ := hseg.cons
    refine r_subRsp hc1 fun zf cf => ?_
    have h8 : 8 ≤ (y.reg .rsp).toNat := by omega
    refine r_callPrim hc2 (by simp only [upd, ↓reduceIte]; unfold Room; rw [rsp8_toNat h8]; omega)
      (by simpa only [argRegs_upd_rsp] using hrun) fun reg' stk' zf' cf' hcs hv hstk => ?_
    refine r_addRsp hc3 fun zf'' cf'' => h _ (by simp <;> omega) rfl (fun r hr => ?_) (fun hp => ?_) (fun a ha => ?_)
    · simp only [upd]
      split
      · rename_i hrs; subst hrs
        rw [hcs .rsp rfl]; simp [upd]
      · rw [hcs r hr]; simp [upd, *]
    · simp only [upd, reduceCtorEq, ↓reduceIte]; exact hv hp
    · refine hstk a ?_
      simp only [upd, ↓reduceIte]; rw [rsp8_toNat h8]; omega
  · rename_i hodd
    simp only [hodd, ↓reduceIte] at h
    obtain ⟨hc2, -⟩ := hseg.cons
    exact r_callPrim hc2 (by omega) hrun fun reg' stk' zf' cf' hcs hv hstk =>
      h _ (by simp) rfl hcs hv hstk

/-! ## More frame lemmas, for `fold` -/

theorem Keep.le {n n' F : Nat} {bp : UInt64} {x y : X} (h : Keep n' F bp x y) (hn : n ≤ n') :
    Keep n F bp x y :=
  fun a ha hs => h a ha fun k hk hkF => hs k (by omega) hkF

theorem Inv.mono {ctx : Ctx} {n n' F : Nat} {ρ : Env} {bp : UInt64} {y : X}
    (h : Inv ctx n F ρ bp y) (h1 : n ≤ n') (h2 : n' ≤ F) : Inv ctx n' F ρ bp y where
  rbp := h.rbp
  slots := fun y' k hl => let ⟨a, b, c⟩ := h.slots y' k hl; ⟨a, by omega, c⟩
  unbound := h.unbound
  geom := h.geom
  nF := h2
  frame := h.frame

/-- Bind a name to a slot that holds its value (the slot need not be fresh). -/
theorem Inv.bind {ctx : Ctx} {n F : Nat} {ρ : Env} {bp : UInt64} {y : X}
    (h : Inv ctx n F ρ bp y) {x : String} {k : Nat} {w : UInt64}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hw : y.stk (slotAddr bp k) = w) :
    Inv ((x, k) :: ctx) n F (ρ.set x w) bp y where
  rbp := h.rbp
  slots := fun y' k' hl => by
    simp only [List.lookup] at hl
    split at hl
    · cases hl
      rename_i hyv
      have : y' = x := by simpa using hyv
      exact ⟨hk1, hkn, by rw [hw]; simp [Env.set, this]⟩
    · rename_i hyv
      have hyv : y' ≠ x := by simpa using hyv
      obtain ⟨a1, a2, a3⟩ := h.slots y' k' hl
      exact ⟨a1, a2, by rw [a3]; simp [Env.set, hyv]⟩
  unbound := fun y' hl => by
    simp only [List.lookup] at hl
    split at hl
    · cases hl
    · rename_i hyv
      have hyv : y' ≠ x := by simpa using hyv
      simp [Env.set, hyv, h.unbound y' hl]
  geom := h.geom
  nF := h.nF
  frame := h.frame

theorem Inv.bindMany {F : Nat} {bp : UInt64} {y : X} :
    ∀ (xs : List String) (ctx : Ctx) (n b : Nat) (ρ : Env) (vs : List UInt64),
    Inv ctx n F ρ bp y → b + xs.length ≤ n →
    (∀ j, j < xs.length → y.stk (slotAddr bp (b + 1 + j)) = vs.getD j 0) →
    Inv (bindCtx xs (b + 1) ctx) n F (ρ.setMany xs vs) bp y
  | [], _, _, _, _, _, h, _, _ => h
  | x :: xs, ctx, n, b, ρ, vs, h, hb, hv => by
    simp only [bindCtx, Env.setMany]
    simp only [List.length_cons] at hb hv
    have h1 := h.bind (x := x) (k := b + 1) (w := vs.headD 0) (by omega) (by omega)
      (by have := hv 0 (by omega); rw [Nat.add_zero] at this; rw [this]; cases vs <;> rfl)
    exact Inv.bindMany xs _ n (b + 1) _ vs.tail h1 (by omega) fun j hj => by
      have := hv (j + 1) (by omega)
      rw [show b + 1 + 1 + j = b + 1 + (j + 1) by omega, this]; cases vs <;> simp

/-- A store of RAX to a slot. -/
theorem r_storeSlot {c : Array Instr} {P : X → Prop} {y : X} {k : Nat} {bp : UInt64} {s : Reg}
    (hc : c[y.pc]? = some (.store (slotDisp k) s)) (hrbp : y.reg .rbp = bp) (hs : InStk (slotAddr bp k))
    (h : ∀ z : X, z.pc = y.pc + 1 → z.reg = y.reg → z.st = y.st →
      (∀ a, z.stk a = if a = slotAddr bp k then y.reg s else y.stk a) → Reaches c P z) :
    Reaches c P y :=
  r_store hc (by rw [hrbp, slotDisp_add]; exact hs) (h _ rfl rfl rfl fun a => by simp [updS, hrbp, slotDisp_add])

@[simp] theorem popSlots_length (n k : Nat) : (popSlots n k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [popSlots, List.length_append, ih, List.length_cons, List.length_nil]; omega

/-- Popping `k` pushed values into their slots. -/
theorem popSlots_ok {c : Array Instr} {P : X → Prop} (vs : List UInt64) (R bp : UInt64) (n : Nat) :
    ∀ (k : Nat) (y : X), Seg c y.pc (popSlots n k) → y.reg .rsp = R - UInt64.ofNat (8 * k) →
    y.reg .rbp = bp → 8 * k ≤ R.toNat → R.toNat + 8 * (n + k) ≤ bp.toNat → StkTop k R →
    (∀ j, j < k → InStk (slotAddr bp (n + 1 + j))) →
    (∀ j, j < k → y.stk (R - UInt64.ofNat (8 * (j + 1))) = vs.getD j 0) →
    (∀ z : X, z.pc = y.pc + 2 * k → z.reg .rsp = R → z.reg .rbp = bp → z.st = y.st →
      (∀ j, j < k → z.stk (slotAddr bp (n + 1 + j)) = vs.getD j 0) →
      (∀ a, (∀ j, j < k → a ≠ slotAddr bp (n + 1 + j)) → z.stk a = y.stk a) → Reaches c P z) →
    Reaches c P y := by
  intro k
  induction k with
  | zero =>
    intro y _ hrsp hrbp _ _ _ _ _ h
    exact h y rfl (by rw [hrsp]; simp) hrbp rfl (fun j hj => by omega) fun _ _ => rfl
  | succ k ih =>
    intro y hseg hrsp hrbp hR hbp hS hT hv h
    simp only [popSlots] at hseg
    obtain ⟨h12, hseg⟩ := hseg.append
    obtain ⟨hc1, h12⟩ := h12.cons
    obtain ⟨hc2, -⟩ := h12.cons
    have sne : ∀ j, j < k → slotAddr bp (n + 1 + k) ≠ slotAddr bp (n + 1 + j) := fun j hj =>
      ne_of_toNat (by rw [slot_toNat (by omega), slot_toNat (by omega)]; omega)
    have pne : ∀ j, j < k → R - UInt64.ofNat (8 * (j + 1)) ≠ slotAddr bp (n + 1 + k) := fun j hj =>
      ne_of_toNat (by rw [sub_toNat _ _ (by omega), slot_toNat (by omega)]; omega)
    refine r_pop hc1 (by decide) (by rw [hrsp]; exact stk_sub hS (by omega) (Nat.le_refl _)) ?_
    refine r_storeSlot (bp := bp) hc2 (by simp [upd, hrbp]) (hT k (by omega)) fun y2 p2 r2 s2 k2 => ?_
    refine ih y2 (by rw [p2]; exact hseg) ?_ (by rw [r2]; simp [upd, hrbp]) (by omega) (by omega)
      (hS.mono (by omega)) (fun j hj => hT j (by omega)) (fun j hj => ?_) fun z pz rz bz sz vz kz => ?_
    · rw [r2]; simp only [upd, ↓reduceIte, reduceCtorEq, hrsp]
      rw [show 8 * (k + 1) = 8 * k + 8 by omega, add8]
    · rw [k2, if_neg (pne j hj)]; exact hv j (by omega)
    · refine h z (by simp only [pz, p2]; omega) rz bz (by rw [sz, s2]) (fun j hj => ?_) fun a ha => ?_
      · by_cases hjk : j < k
        · exact vz j hjk
        · have : j = k := by omega
          subst this
          rw [kz _ fun j' hj' => sne j' hj', k2, if_pos rfl]
          simp only [upd, ↓reduceIte, hrsp]
          exact hv j (by omega)
      · rw [kz a fun j hj => ha j (by omega), k2, if_neg (ha k (by omega))]

/-! ## Calls -/

theorem off_toNat (R : UInt64) (m : Nat) (h : R.toNat + 8 + 8 * m < 2 ^ 64) :
    (R + (8 + 8 * UInt64.ofNat m)).toNat = R.toNat + 8 + 8 * m := by
  have e : (8 : UInt64) + 8 * UInt64.ofNat m = UInt64.ofNat (8 + 8 * m) := by
    rw [UInt64.ofNat_add, UInt64.ofNat_mul]; rfl
  rw [e, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := 8 + 8 * m) (by omega)]
  rw [← Nat.add_assoc]; exact Nat.mod_eq_of_lt h

@[simp] theorem pushSlots_length (n b j : Nat) : (pushSlots n b j).length = 2 * j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [pushSlots, List.length_append, ih, List.length_cons, List.length_nil]; omega

@[simp] theorem loadRegs_length (n i m : Nat) : (loadRegs n i m).length = m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => simp only [loadRegs, List.length_append, ih, List.length_cons, List.length_nil]; omega

theorem argRegs_inj : ∀ t, t < 6 → ∀ t', t' < 6 →
    argRegs.getD t .rax = argRegs.getD t' .rax → t = t' := by decide

theorem argRegs_ne : ∀ t, t < 6 → argRegs.getD t .rax ≠ .rbp ∧ argRegs.getD t .rax ≠ .rsp ∧
    argRegs.getD t .rax ≠ .rax := by decide

/-- A load from a slot. -/
theorem r_loadSlot {c : Array Instr} {P : X → Prop} {y : X} {d : Reg} {k : Nat} {bp : UInt64}
    (hc : c[y.pc]? = some (.load d (slotDisp k))) (hrbp : y.reg .rbp = bp) (hs : InStk (slotAddr bp k))
    (h : ∀ z : X, z.pc = y.pc + 1 → z.reg = upd y.reg d (y.stk (slotAddr bp k)) → z.stk = y.stk →
      z.st = y.st → Reaches c P z) : Reaches c P y :=
  r_load hc (by rw [hrbp, slotDisp_add]; exact hs) (h _ rfl (by simp [hrbp, slotDisp_add]) rfl rfl)

/-- A slot pushed. -/
theorem r_pushSlot {c : Array Instr} {P : X → Prop} {y : X} {k : Nat} {bp : UInt64}
    (hc1 : c[y.pc]? = some (.load .rax (slotDisp k))) (hc2 : c[y.pc + 1]? = some (.push .rax))
    (hrbp : y.reg .rbp = bp) (hs : InStk (slotAddr bp k)) (hk : InStk (y.reg .rsp - 8))
    (h : ∀ z : X, z.pc = y.pc + 2 → z.reg .rsp = y.reg .rsp - 8 → z.reg .rbp = bp → z.st = y.st →
      (∀ a, z.stk a = if a = y.reg .rsp - 8 then y.stk (slotAddr bp k) else y.stk a) → Reaches c P z) :
    Reaches c P y :=
  r_load hc1 (by rw [hrbp, slotDisp_add]; exact hs) (r_push hc2 (by decide) (by simpa [upd] using hk) (h _ rfl (by simp [upd]) (by simp [upd, hrbp]) rfl
    (fun a => by simp [updS, upd, hrbp, slotDisp_add])))

theorem pushSlots_ok {c : Array Instr} {P : X → Prop} (bp : UInt64) (n b : Nat) :
    ∀ (j : Nat) (y : X) (R : UInt64), Seg c y.pc (pushSlots n b j) → y.reg .rbp = bp →
    y.reg .rsp = R → 8 * j ≤ R.toNat → (∀ i, i < j → R.toNat ≤ (slotAddr bp (n + 1 + b + i)).toNat) →
    StkTop j R → (∀ i, i < j → InStk (slotAddr bp (n + 1 + b + i))) →
    (∀ z : X, z.pc = y.pc + 2 * j → z.reg .rsp = R - UInt64.ofNat (8 * j) → z.reg .rbp = bp →
      z.st = y.st →
      (∀ i, i < j → z.stk (R - UInt64.ofNat (8 * (j - i))) = y.stk (slotAddr bp (n + 1 + b + i))) →
      (∀ a, R.toNat ≤ a.toNat → z.stk a = y.stk a) → Reaches c P z) →
    Reaches c P y := by
  intro j
  induction j with
  | zero =>
    intro y R _ hrbp hrsp _ _ _ _ h
    exact h y rfl (by rw [hrsp]; simp) hrbp rfl (fun i hi => by omega) fun _ _ => rfl
  | succ j ih =>
    intro y R hseg hrbp hrsp hR hsl hS hT h
    simp only [pushSlots] at hseg
    obtain ⟨h12, hseg⟩ := hseg.append
    obtain ⟨hc1, h12⟩ := h12.cons
    obtain ⟨hc2, -⟩ := h12.cons
    have hR8 : (R - 8).toNat = R.toNat - 8 := rsp8_toNat (by omega)
    refine r_pushSlot hc1 hc2 hrbp (hT j (by omega)) (by rw [hrsp]; exact stk_sub8 hS (by omega)) fun y2 p2 r2 b2 t2 k2 => ?_
    rw [hrsp] at r2 k2
    refine ih y2 (R - 8) (by rw [p2]; exact hseg) b2 r2 (by omega)
      (fun i hi => by have := hsl i (by omega); omega) hS.down (fun i hi => hT i (by omega)) fun z pz rz bz sz vz fz => ?_
    refine h z (by omega) ?_ bz (by rw [sz, t2]) (fun i hi => ?_) (fun a ha => ?_)
    · rw [rz, show 8 * (j + 1) = 8 * j + 8 by omega, UInt64.ofNat_add]; grind
    · by_cases hij : i < j
      · have := vz i hij
        rw [show 8 * (j + 1 - i) = 8 * (j - i) + 8 by omega, UInt64.ofNat_add,
          show R - (UInt64.ofNat (8 * (j - i)) + UInt64.ofNat 8) = R - 8 - UInt64.ofNat (8 * (j - i)) by grind,
          this, k2, if_neg (ne_of_toNat (by have := hsl i (by omega); omega))]
      · have : i = j := by omega
        subst this
        rw [show 8 * (i + 1 - i) = 8 by omega, show R - UInt64.ofNat 8 = R - 8 from rfl,
          fz _ (Nat.le_refl _), k2, if_pos rfl]
    · rw [fz a (by omega), k2, if_neg (ne_of_toNat (by omega))]

theorem loadRegs_ok {c : Array Instr} {P : X → Prop} (bp : UInt64) (n : Nat) :
    ∀ (m i : Nat) (y : X), Seg c y.pc (loadRegs n i m) → i + m ≤ 6 → y.reg .rbp = bp →
    (∀ t, i ≤ t → t < i + m → InStk (slotAddr bp (n + 1 + t))) →
    (∀ z : X, z.pc = y.pc + m → z.st = y.st → z.stk = y.stk →
      (∀ t, i ≤ t → t < i + m → z.reg (argRegs.getD t .rax) = y.stk (slotAddr bp (n + 1 + t))) →
      (∀ r, (∀ t, i ≤ t → t < i + m → r ≠ argRegs.getD t .rax) → z.reg r = y.reg r) →
      Reaches c P z) → Reaches c P y := by
  intro m
  induction m with
  | zero =>
    intro i y _ _ _ _ h
    exact h y rfl rfl rfl (fun t h1 h2 => by omega) fun _ _ => rfl
  | succ m ih =>
    intro i y hseg him hrbp hT h
    simp only [loadRegs] at hseg
    obtain ⟨h1, hseg⟩ := hseg.append
    obtain ⟨hc1, -⟩ := h1.cons
    obtain ⟨n1, n2, n3⟩ := argRegs_ne i (by omega)
    refine r_loadSlot hc1 hrbp (hT i (Nat.le_refl _) (by omega)) fun y2 p2 r2 s2 t2 => ?_
    refine ih (i + 1) y2 (by rw [p2]; exact hseg) (by omega) (by rw [r2]; simp only [upd]; rw [if_neg (fun e => n1 e.symm), hrbp])
      (fun t h1 h2 => hT t (by omega) (by omega)) fun z pz tz sz vz fz => ?_
    refine h z (by omega) (by rw [tz, t2]) (by rw [sz, s2]) (fun t h1 h2 => ?_) (fun r hr => ?_)
    · by_cases hti : t = i
      · subst hti
        rw [fz _ fun t' h1' h2' e => by have := argRegs_inj _ (by omega) _ (by omega) e; omega, r2]
        simp [upd]
      · rw [vz t (by omega) (by omega), s2]
    · rw [fz r fun t h1 h2 => hr t (by omega) (by omega), r2]
      simp only [upd]; rw [if_neg (hr i (Nat.le_refl _) (by omega))]

theorem storeParam_length (i : Nat) : (storeParam i).length = if i < 6 then 1 else 2 := by
  unfold storeParam; split <;> rfl

theorem storeParams_ok {c : Array Instr} {P : X → Prop} (bp : UInt64) (arg : Nat → UInt64) :
    ∀ (m i : Nat) (y : X), Seg c y.pc (storeParams i m) → y.reg .rbp = bp →
    8 * (i + m) ≤ bp.toNat → (∀ t, i ≤ t → t < i + m → InStk (slotAddr bp (t + 1))) →
    (∀ t, i ≤ t → t < i + m → t < 6 → y.reg (argRegs.getD t .rax) = arg t) →
    (∀ t, i ≤ t → t < i + m → 6 ≤ t → y.stk (bp + (16 + 8 * UInt64.ofNat (t - 6))) = arg t ∧
        bp.toNat < (bp + (16 + 8 * UInt64.ofNat (t - 6))).toNat ∧ InStk (bp + (16 + 8 * UInt64.ofNat (t - 6)))) →
    (∀ z : X, z.pc = y.pc + (storeParams i m).length → z.st = y.st → z.reg .rbp = bp →
      z.reg .rsp = y.reg .rsp →
      (∀ t, i ≤ t → t < i + m → z.stk (slotAddr bp (t + 1)) = arg t) →
      (∀ a, (∀ t, i ≤ t → t < i + m → a ≠ slotAddr bp (t + 1)) → z.stk a = y.stk a) →
      Reaches c P z) → Reaches c P y := by
  intro m
  induction m with
  | zero =>
    intro i y _ hrbp _ _ _ _ h
    exact h y (by simp [storeParams]) rfl hrbp rfl (fun t h1 h2 => by omega) fun _ _ => rfl
  | succ m ih =>
    intro i y hseg hrbp hbp hT hreg hstk h
    simp only [storeParams] at hseg h
    obtain ⟨h1, hseg⟩ := hseg.append
    have sne : ∀ t, i < t → t < i + (m + 1) → slotAddr bp (i + 1) ≠ slotAddr bp (t + 1) := fun t h1 h2 =>
      ne_of_toNat (by rw [slot_toNat (by omega), slot_toNat (by omega)]; omega)
    -- what is left, after parameter i is in its slot
    have rest : ∀ y2 : X, y2.pc = y.pc + (storeParam i).length → y2.st = y.st → y2.reg .rbp = bp →
        y2.reg .rsp = y.reg .rsp → (∀ r, r ≠ .rax → y2.reg r = y.reg r) →
        (∀ a, y2.stk a = if a = slotAddr bp (i + 1) then arg i else y.stk a) → Reaches c P y2 := by
      intro y2 p2 t2 b2 r2 g2 k2
      refine ih (i + 1) y2 (by rw [p2]; exact hseg) b2 (by omega) (fun t h1 h2 => hT t (by omega) (by omega))
        (fun t h1 h2 h3 => by rw [g2 _ (argRegs_ne t h3).2.2]; exact hreg t (by omega) (by omega) h3)
        (fun t h1 h2 h3 => ?_) fun z pz tz bz rz vz fz => ?_
      · obtain ⟨e1, e2, e3⟩ := hstk t (by omega) (by omega) h3
        refine ⟨?_, e2, e3⟩
        rw [k2, if_neg (ne_of_toNat (by rw [slot_toNat (by omega)]; omega)), e1]
      · refine h z (by rw [pz, p2, List.length_append]; omega) (by rw [tz, t2]) bz (by rw [rz, r2])
          (fun t h1 h2 => ?_) fun a ha => ?_
        · by_cases hti : t = i
          · subst hti
            rw [fz _ fun t' h1' h2' => sne t' (by omega) (by omega), k2, if_pos rfl]
          · exact vz t (by omega) (by omega)
        · rw [fz a fun t h1 h2 => ha t (by omega) (by omega), k2, if_neg (ha i (Nat.le_refl _) (by omega))]
    unfold storeParam at h1
    split at h1
    · rename_i hi6
      obtain ⟨hc, -⟩ := h1.cons
      refine r_storeSlot hc hrbp (hT i (Nat.le_refl _) (by omega)) fun y2 p2 r2 t2 k2 => rest y2 (by rw [p2, storeParam_length, if_pos hi6])
        t2 (by rw [r2, hrbp]) (by rw [r2]) (fun r _ => by rw [r2]) fun a => ?_
      rw [k2, hreg i (Nat.le_refl _) (by omega) hi6]
    · rename_i hi6
      obtain ⟨hc1, h1⟩ := h1.cons
      obtain ⟨hc2, -⟩ := h1.cons
      refine r_load hc1 (by rw [hrbp]; exact (hstk i (Nat.le_refl _) (by omega) (by omega)).2.2)
        (r_storeSlot (bp := bp) hc2 (by simp [upd, hrbp]) (hT i (Nat.le_refl _) (by omega)) fun y2 p2 r2 t2 k2 => ?_)
      refine rest y2 (by rw [p2, storeParam_length, if_neg hi6]) t2 (by rw [r2]; simp [upd, hrbp])
        (by rw [r2]; simp [upd]) (fun r hr => by rw [r2]; simp [upd, hr]) fun a => ?_
      rw [k2]
      simp only [upd, ↓reduceIte, hrbp]
      rw [(hstk i (Nat.le_refl _) (by omega) (by omega)).1]

/-- A procedure's code, entered by a call: the frame, the parameters into their slots, the body
(given), and the return.  `Rc` holds the return address. -/
theorem proc_ok {c : Array Instr} (params : List String) (body : Expr) (hv : Bool)
    (vs : List UInt64) (y : X) (hseg : Seg c y.pc (compileProc params body hv))
    (hlen : vs.length = params.length)
    (hR : Room (2 + frameSize params body + body.need) (y.reg .rsp)) (htop : (y.reg .rsp).toNat + 8 ≤ 0x810000)
    (hregs : ∀ t, t < params.length → t < 6 → y.reg (argRegs.getD t .rax) = vs.getD t 0)
    (hstk : ∀ t, t < params.length → 6 ≤ t →
      y.stk (y.reg .rsp + (8 + 8 * UInt64.ofNat (t - 6))) = vs.getD t 0 ∧
      (y.reg .rsp + (8 + 8 * UInt64.ofNat (t - 6))).toNat = (y.reg .rsp).toNat + 8 + 8 * (t - 6) ∧
      (y.reg .rsp).toNat + 8 + 8 * (t - 6) < 0x810000)
    (hbody : ∀ z : X, Seg c z.pc (compile (bindCtx params 1 []) params.length 0 body) →
      Inv (bindCtx params 1 []) params.length (frameSize params body)
        (Env.setMany (fun _ => 0) params vs) (y.reg .rsp - 8) z →
      Room body.need (z.reg .rsp) →
      Reaches c (Post c (body.eval (Env.setMany (fun _ => 0) params vs) z.st)
        (compile (bindCtx params 1 []) params.length 0 body).length params.length
        (frameSize params body) (y.reg .rsp - 8) z) z) :
    Reaches c (fun z => match body.eval (Env.setMany (fun _ => 0) params vs) y.st with
      | .ok v s' => z.pc = AddrMap.dec (y.stk (y.reg .rsp)) ∧ z.st = s' ∧ z.reg .rax = (if hv then v else 0) ∧
          z.reg .rbp = y.reg .rbp ∧ z.reg .rsp = y.reg .rsp + 8 ∧
          ∀ a, (y.reg .rsp).toNat ≤ a.toNat → z.stk a = y.stk a
      | .error e s' => Halted c e s' z) y := by
  obtain ⟨Rc, hRc⟩ : ∃ R, R = y.reg .rsp := ⟨_, rfl⟩
  rw [← hRc] at hR htop hstk hbody ⊢
  generalize hk : params.length = k at hlen hR hregs hstk hbody ⊢
  generalize hFr : frameSize params body = Fr at hR hbody ⊢
  generalize hρ : Env.setMany (fun _ => 0) params vs = ρ' at hbody ⊢
  have hkF : k ≤ Fr := by rw [← hFr, ← hk, frameSize]; omega
  have hFk : params.length + body.lets ≤ Fr := by rw [← hFr, frameSize]; omega
  simp only [compileProc, hk, hFr] at hseg
  obtain ⟨g3, s5⟩ := hseg.append
  obtain ⟨g2, s4⟩ := g3.append
  obtain ⟨g1, s3⟩ := g2.append
  obtain ⟨s1, s2⟩ := g1.append
  obtain ⟨c1, s1⟩ := s1.cons
  obtain ⟨c2, s1⟩ := s1.cons
  obtain ⟨c3, -⟩ := s1.cons
  have bp8 : (Rc - 8).toNat = Rc.toNat - 8 := rsp8_toNat (by omega)
  have hF8 : (8 : UInt64) * UInt64.ofNat Fr = UInt64.ofNat (8 * Fr) := by rw [UInt64.ofNat_mul]; rfl
  have rsp0 : (Rc - 8 - UInt64.ofNat (8 * Fr)).toNat = Rc.toNat - 8 - 8 * Fr := by
    rw [sub_toNat _ _ (by omega), bp8]
  have hRcS : InStk (Rc - 8) := by rw [InStk, bp8]; unfold Room at hR; omega
  refine r_push c1 (by decide) (by rw [← hRc]; exact hRcS) (r_mov c2 (r_subRsp c3 fun zf cf => ?_))
  refine storeParams_ok (Rc - 8) (fun t => vs.getD t 0) k 0 _
    (s2.at (by simp only [List.length_cons, List.length_nil]))
    (by simp [upd, hRc]) (by omega)
    (fun t _ ht => by rw [InStk, slot_toNat (by omega), bp8]; unfold Room at hR; omega)
    (fun t _ h2 h3 => by
      obtain ⟨n1, n2, -⟩ := argRegs_ne t h3
      simp only [upd, n1, n2, if_false]; exact hregs t (by omega) h3)
    (fun t _ h2 h3 => ?_) fun z pz tz bz rz vz fz => ?_
  · obtain ⟨e1, e2, e3⟩ := hstk t (by omega) h3
    have ea : Rc - 8 + (16 + 8 * UInt64.ofNat (t - 6)) = Rc + (8 + 8 * UInt64.ofNat (t - 6)) := by grind
    rw [ea]
    refine ⟨?_, by rw [e2]; omega, by rw [InStk, e2]; unfold Room at hR; omega⟩
    simp only [updS, upd, ↓reduceIte, ← hRc]
    rw [if_neg (ne_of_toNat (by rw [e2, bp8]; omega)), e1]
  -- the body
  have zrsp : z.reg .rsp = Rc - 8 - UInt64.ofNat (8 * Fr) := by
    rw [rz]; simp only [upd, ↓reduceIte, reduceCtorEq]; rw [← hRc, hF8]
  have inv0 : Inv [] k Fr (fun _ => 0) (Rc - 8) z :=
    { rbp := bz, slots := fun _ _ h => by simp at h, unbound := fun _ _ => rfl,
      geom := by rw [zrsp, rsp0]; omega, nF := hkF, frame := by rw [bp8]; omega }
  have inv1 : Inv (bindCtx params 1 []) k Fr ρ' (Rc - 8) z := by
    rw [← hρ]
    exact Inv.bindMany params [] k 0 _ vs inv0 (by omega) fun j hj => by
      rw [show 0 + 1 + j = j + 1 by omega]; exact vz j (by omega) (by omega)
  refine (hbody z (s3.at (by rw [pz]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)) inv1 (by unfold Room; rw [zrsp, rsp0]; omega)).trans fun w hw => ?_
  have tz' : z.st = y.st := by rw [tz]
  rw [tz'] at hw
  cases hb : body.eval ρ' y.st with
  | error => err_out hw [hb]
  | ok v s' =>
  simp only [Post, hb] at hw
  obtain ⟨pw, tw, aw, bw, rw', kw⟩ := hw
  -- the frame at and above RBP is as the call left it
  have hfr : ∀ a, (Rc - 8).toNat ≤ a.toNat → w.stk a = if a = Rc - 8 then y.reg .rbp else y.stk a := by
    intro a ha
    rw [kw a (by rw [zrsp, rsp0]; omega) fun j hj hjF => ne_of_toNat (by rw [slot_toNat (by omega)]; omega),
      fz a fun t _ ht => ne_of_toNat (by rw [slot_toNat (by omega)]; omega)]
    simp [updS, upd, ← hRc]
  have epi : ∀ u : X, u.pc = w.pc + (if hv then [] else [Instr.movImm .rax 0]).length → u.st = s' →
      u.reg .rax = (if hv then v else 0) → u.reg .rbp = Rc - 8 → u.stk = w.stk →
      Reaches c (fun z => z.pc = AddrMap.dec (y.stk Rc) ∧ z.st = s' ∧ z.reg .rax = (if hv then v else 0) ∧
          z.reg .rbp = y.reg .rbp ∧ z.reg .rsp = Rc + 8 ∧
          ∀ a, Rc.toNat ≤ a.toNat → z.stk a = y.stk a) u := by
    intro u pu tu au bu su
    have s5u := s5.at (pc' := u.pc) (by rw [pu, pw, pz]; simp only [List.length_append,
      List.length_cons, List.length_nil]; omega)
    obtain ⟨d1, s5u⟩ := s5u.cons
    obtain ⟨d2, s5u⟩ := s5u.cons
    obtain ⟨d3, -⟩ := s5u.cons
    have e8 : Rc - 8 + 8 = Rc := by grind
    have hRc8 : (Rc - 8).toNat < Rc.toNat := by omega
    refine r_mov d1 (r_pop d2 (by decide) (by simp only [upd, ↓reduceIte, bu]; exact hRcS)
      (r_ret d3 (by simp only [upd, ↓reduceIte, reduceCtorEq, bu, e8]; rw [InStk]; unfold Room at hR; omega)
      (.done ⟨?_, tu, ?_, ?_, ?_, ?_⟩)))
    · simp only [upd, ↓reduceIte, reduceCtorEq, bu, e8, su]
      rw [hfr _ (Nat.le_of_lt hRc8), if_neg (ne_of_toNat (by omega))]
    · simp [upd, au]
    · simp only [upd, ↓reduceIte, reduceCtorEq, bu, su]
      rw [hfr _ (Nat.le_refl _), if_pos rfl]
    · simp [upd, bu, e8]
    · intro a ha
      simp only [su]
      rw [hfr _ (by omega), if_neg (ne_of_toNat (by omega))]
  cases hv with
  | true =>
    exact epi w (by simp) tw (by simp [aw]) bw rfl
  | false =>
    have s4w := s4.at (pc' := w.pc) (by rw [pw, pz]; simp only [List.length_append,
      List.length_cons, List.length_nil]; omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at s4w
    exact r_movImm s4w.cons.1 (epi _ (by simp) tw (by simp [upd]) (by simp [upd, bw]) rfl)

/-! ## The theorem -/

variable (c : Array Instr)

mutual
theorem compile_ok : ∀ (e : Expr) (ctx : Ctx) (n dep F : Nat) (ρ : Env) (bp : UInt64) (x : X),
    e.wf c → Seg c x.pc (compile ctx n dep e) → Inv ctx n F ρ bp x → n + e.lets ≤ F →
    Room e.need (x.reg .rsp) →
    Reaches c (Post c (e.eval ρ x.st) (compile ctx n dep e).length n F bp x) x
  | .lit v, ctx, n, dep, F, ρ, bp, x, _, hseg, hi, _, _ => by
    obtain ⟨hc, -⟩ := hseg.cons
    refine r_movImm hc (.done ?_)
    show Post c (.ok v x.st) _ _ _ _ _ _
    refine ⟨rfl, rfl, by simp [upd], by simp [upd, hi.rbp], by simp [upd], Keep.refl _⟩
  | .var y, ctx, n, dep, F, ρ, bp, x, _, hseg, hi, _, _ => by
    simp only [compile] at hseg ⊢
    split
    · rename_i k hk
      simp only [hk] at hseg
      obtain ⟨hc, -⟩ := hseg.cons
      refine r_load hc (by rw [hi.rbp]; exact hi.slot_stk' (hi.slots y k hk).1 (by have := (hi.slots y k hk).2.1; have := hi.nF; omega)) (.done ?_)
      show Post c (.ok (ρ y) x.st) _ _ _ _ _ _
      refine ⟨rfl, rfl, ?_, by simp [upd, hi.rbp], by simp [upd], Keep.refl _⟩
      simp only [upd, ↓reduceIte, hi.rbp, slotDisp_add]
      exact (hi.slots y k hk).2.2
    · rename_i hk
      simp only [hk] at hseg
      obtain ⟨hc, -⟩ := hseg.cons
      refine r_movImm hc (.done ?_)
      show Post c (.ok (ρ y) x.st) _ _ _ _ _ _
      refine ⟨rfl, rfl, ?_, by simp [upd, hi.rbp], by simp [upd], Keep.refl _⟩
      simp only [upd, ↓reduceIte, hi.unbound y hk]
  | .bin op a b, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compile] at hseg ⊢
    obtain ⟨h123, h4⟩ := hseg.append
    obtain ⟨h12, h3⟩ := h123.append
    obtain ⟨h1, h2⟩ := h12.append
    simp only [Expr.lets, Expr.need] at hF hneed
    refine (compile_ok a ctx n dep F ρ bp x hwf.1 h1 hi (by omega) (by omega)).trans fun y1 hp1 => ?_
    cases ha : a.eval ρ x.st with
    | error => err_out hp1 [ha]
    | ok va s1 =>
    simp only [Post, ha] at hp1
    obtain ⟨p1, st1, rax1, rbp1, rsp1, k1⟩ := hp1
    have hx8 : 8 ≤ (x.reg .rsp).toNat := by omega
    have hc2 := (h2.cons).1
    rw [← p1] at hc2
    have hs8 : InStk (x.reg .rsp - 8) := stk_sub8 (room_top hneed) (by omega)
    refine r_push hc2 (by decide) (by rw [rsp1]; exact hs8) ?_
    generalize hy2 : ({ y1 with pc := y1.pc + 1, reg := upd y1.reg .rsp (y1.reg .rsp - 8), stk := updS y1.stk (y1.reg .rsp - 8) (y1.reg .rax) } : X) = y2
    have rsp2 : y2.reg .rsp = x.reg .rsp - 8 := by rw [← hy2]; simp [upd, rsp1]
    have rsp2n : (y2.reg .rsp).toNat = (x.reg .rsp).toNat - 8 := by rw [rsp2, rsp8_toNat hx8]
    have k12 : Keep n F bp x y2 := fun a' ha' hs => by
      rw [← hy2]; simp only [updS]
      rw [if_neg (ne_of_toNat (by rw [rsp1, rsp8_toNat hx8]; omega))]
      exact k1 a' ha' hs
    have hi2 : Inv ctx n F ρ bp y2 := hi.keep k12 (by rw [← hy2]; simp [upd, rbp1]) (by omega)
    have hpc2 : y2.pc = x.pc + (compile ctx n dep a ++ [Instr.push .rax]).length := by
      rw [← hy2]; simp [p1, Nat.add_assoc]
    rw [← hpc2] at h3
    have hst2 : y2.st = s1 := by rw [← hy2]; exact st1
    refine (compile_ok b ctx n (dep + 1) F ρ bp y2 hwf.2 h3 hi2 (by omega) (by omega)).trans
      fun y3 hp3 => ?_
    rw [hst2] at hp3
    cases hb : b.eval ρ s1 with
    | error => err_out hp3 [hb, ha]
    | ok vb s2 =>
    simp only [Post, hb] at hp3
    obtain ⟨p3, st3, rax3, rbp3, rsp3, k3⟩ := hp3
    have hpc3 : y3.pc = x.pc + (compile ctx n dep a ++ [Instr.push .rax] ++ compile ctx n (dep + 1) b).length := by
      rw [p3, hpc2]; simp; omega
    rw [← hpc3] at h4
    obtain ⟨hc4, h4⟩ := h4.cons
    obtain ⟨hc5, h4⟩ := h4.cons
    obtain ⟨hc6, -⟩ := h4.cons
    refine r_mov hc4 (r_pop hc5 (by decide) (by simp only [upd, reduceCtorEq, ↓reduceIte]; rw [rsp3, rsp2]; exact hs8) (r_alu hc6 fun zf cf => .done ?_))
    have e : (Expr.bin op a b).eval ρ x.st = .ok (op.eval va vb) s2 := by
      simp only [Expr.eval]; rw [eval_bind ha, eval_bind hb]; rfl
    rw [e]
    have hva : y3.stk (y3.reg .rsp) = va := by
      rw [rsp3, k3 _ (Nat.le_refl _) fun k hk hkF => ne_of_toNat ?_]
      · rw [← hy2]; simp [updS, upd, rsp1, rax1]
      · rw [slot_toNat (by have := hi.geom; omega), rsp2n]; have := hi.geom; omega
    refine ⟨?_, st3, ?_, ?_, ?_, ?_⟩
    · simp only [hpc3, List.length_append, List.length_cons, List.length_nil]; omega
    · simp [upd, hva, rax3]
    · simp [upd, rbp3]
    · simp only [upd, ↓reduceIte, reduceCtorEq, rsp3, rsp2]; grind
    · exact k12.trans k3 (by omega)
  | .letE v e b, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compile] at hseg ⊢
    obtain ⟨h12, h3⟩ := hseg.append
    obtain ⟨h1, h2⟩ := h12.append
    simp only [Expr.lets, Expr.need] at hF hneed
    refine (compile_ok e ctx n dep F ρ bp x hwf.1 h1 hi (by omega) (by omega)).trans fun y1 hp1 => ?_
    cases he : e.eval ρ x.st with
    | error => err_out hp1 [he]
    | ok ve s1 =>
    simp only [Post, he] at hp1
    obtain ⟨p1, st1, rax1, rbp1, rsp1, k1⟩ := hp1
    have hc2 := (h2.cons).1
    rw [← p1] at hc2
    refine r_store hc2 (by rw [rbp1]; exact hi.slot_stk' (by omega) (by omega)) ?_
    generalize hy2 : ({ y1 with pc := y1.pc + 1, stk := updS y1.stk (y1.reg .rbp + slotDisp (n + 1)) (y1.reg .rax) } : X) = y2
    have hgeom := hi.geom
    have stk2 : ∀ a', y2.stk a' = if a' = slotAddr bp (n + 1) then ve else y1.stk a' := by
      intro a'; rw [← hy2]; simp [updS, rbp1, slotDisp_add, rax1]
    have hi2 : Inv ((v, n + 1) :: ctx) (n + 1) F (ρ.set v ve) bp y2 := {
      rbp := by rw [← hy2]; exact rbp1,
      slots := fun y k hl => by
        simp only [List.lookup] at hl
        split at hl
        · cases hl
          rename_i hyv
          have : y = v := by simpa using hyv
          refine ⟨by omega, by omega, ?_⟩
          rw [stk2]; simp [Env.set, this]
        · rename_i hyv
          have hyv : y ≠ v := by simpa using hyv
          obtain ⟨k1', k2', k3'⟩ := hi.slots y k hl
          obtain ⟨f1, f2⟩ := hi.slot_facts k1' k2'
          refine ⟨k1', by omega, ?_⟩
          rw [stk2, if_neg (f2 _ (by omega) (by omega)), k1 _ f1 f2, k3']
          simp [Env.set, hyv],
      unbound := fun y hl => by
        simp only [List.lookup] at hl
        split at hl
        · cases hl
        · rename_i hyv
          have hyv : y ≠ v := by simpa using hyv
          simp [Env.set, hyv, hi.unbound y hl],
      geom := by rw [← hy2, rsp1]; exact hgeom,
      nF := by omega, frame := hi.frame }
    have hpc2 : y2.pc = x.pc + (compile ctx n dep e ++ [Instr.store (slotDisp (n + 1)) .rax]).length := by
      rw [← hy2]; simp [p1, Nat.add_assoc]
    rw [← hpc2] at h3
    have hst2 : y2.st = s1 := by rw [← hy2]; exact st1
    have rsp2 : y2.reg .rsp = x.reg .rsp := by rw [← hy2]; exact rsp1
    refine (compile_ok b ((v, n + 1) :: ctx) (n + 1) dep F (ρ.set v ve) bp y2 hwf.2 h3 hi2
      (by omega) (by rw [rsp2]; omega)).trans fun y3 hp3 => ?_
    rw [hst2] at hp3
    have e1 : (Expr.letE v e b).eval ρ x.st = b.eval (ρ.set v ve) s1 := by
      simp only [Expr.eval]; rw [eval_bind he]
    rw [e1]
    cases hb : b.eval (ρ.set v ve) s1 with
    | error => err_out hp3 [hb, he]
    | ok vb s2 =>
    simp only [Post, hb] at hp3
    obtain ⟨p3, st3, rax3, rbp3, rsp3, k3⟩ := hp3
    refine .done ⟨?_, st3, rax3, rbp3, by rw [rsp3, rsp2], fun a' ha' hs => ?_⟩
    · rw [p3, hpc2]; simp; omega
    · rw [k3.succ a' (by rw [rsp2]; exact ha') hs, stk2, if_neg (hs _ (by omega) (by omega))]
      exact k1 a' ha' hs
  | .seq a b, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compile] at hseg ⊢
    obtain ⟨h1, h2⟩ := hseg.append
    simp only [Expr.lets, Expr.need] at hF hneed
    refine (compile_ok a ctx n dep F ρ bp x hwf.1 h1 hi (by omega) (by omega)).trans fun y1 hp1 => ?_
    cases ha : a.eval ρ x.st with
    | error => err_out hp1 [ha]
    | ok va s1 =>
    simp only [Post, ha] at hp1
    obtain ⟨p1, st1, rax1, rbp1, rsp1, k1⟩ := hp1
    rw [← p1] at h2
    have hi1 := hi.keep k1 rbp1 (Nat.le_of_eq (by rw [rsp1]))
    refine (compile_ok b ctx n dep F ρ bp y1 hwf.2 h2 hi1 (by omega) (by rw [rsp1]; omega)).trans
      fun y2 hp2 => ?_
    rw [st1] at hp2
    have e1 : (Expr.seq a b).eval ρ x.st = b.eval ρ s1 := by
      simp only [Expr.eval]; rw [eval_bind ha]
    rw [e1]
    cases hb : b.eval ρ s1 with
    | error => err_out hp2 [hb, ha]
    | ok vb s2 =>
    simp only [Post, hb] at hp2
    obtain ⟨p2, st2, rax2, rbp2, rsp2, k2⟩ := hp2
    refine .done ⟨?_, st2, rax2, rbp2, by rw [rsp2, rsp1], k1.trans k2 (Nat.le_of_eq (by rw [rsp1]))⟩
    rw [p2, p1]; simp; omega
  | .prim p args, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compile] at hseg ⊢
    obtain ⟨h123, h4⟩ := hseg.append
    obtain ⟨h12, h3⟩ := h123.append
    obtain ⟨h1, h2⟩ := h12.append
    simp only [Expr.lets, Expr.need, Expr.wf] at hF hneed hwf
    have har : p.arity ≤ 3 := by cases p <;> decide
    refine (compileArgs_ok args ctx n dep F ρ bp x hwf.2 h1 hi hF (by omega)).trans fun y1 hp1 => ?_
    cases ha : args.eval ρ x.st with
    | error => err_out hp1 [ha]
    | ok vs s1 =>
    simp only [PostA, ha] at hp1
    obtain ⟨p1, st1, rbp1, rsp1, stk1, k1⟩ := hp1
    have hlen := args_eval_length ρ args _ _ _ ha
    rw [hlen] at rsp1 stk1
    rw [← p1] at h2
    refine pops_ok vs (x.reg .rsp) args.length y1 (by omega) h2 rsp1 (by omega) ((room_top hneed).mono (by omega)) stk1
      fun y2 p2 rsp2 args2 other2 stk2 st2 => ?_
    obtain ⟨v, s', hrun⟩ := p.run_ok vs s1
    have e1 : (Expr.prim p args).eval ρ x.st = .ok v s' := by
      simp only [Expr.eval]; rw [eval_bind ha]; exact hrun
    rw [e1]
    have hrun2 : p.run (argRegs.map y2.reg) y2.st = .ok v s' := by
      rw [st2, st1, p.run_congr (l' := vs) fun i hi => ?_]
      · exact hrun
      · rw [argRegs_getD_map _ (by omega), args2 i (by omega)]
    have hpc2 : y2.pc = x.pc + (compileArgs ctx n dep args ++ popArgs args.length).length := by
      rw [p2, p1]; simp [popArgs, argRegs]; omega
    rw [← hpc2] at h3
    have rbp2 : y2.reg .rbp = bp := by
      rw [other2 .rbp (fun h => by have := List.mem_of_mem_take h; simp [argRegs] at this) (by decide), rbp1]
    have har1 : 1 ≤ p.arity := by cases p <;> decide
    refine call_ok h3 hrun2 (by rw [rsp2]; omega) fun z pz stz csz vz stkz => ?_
    have keepz : Keep n F bp x z := fun a ha hs => by
      rw [stkz a (by rw [rsp2]; exact ha), stk2]; exact k1 a ha hs
    have rbpz : z.reg .rbp = bp := by rw [csz .rbp rfl, rbp2]
    have rspz : z.reg .rsp = x.reg .rsp := by rw [csz .rsp rfl, rsp2]
    have hpcz : z.pc = x.pc + (compileArgs ctx n dep args ++ popArgs args.length ++
        alignedCall dep (.callPrim p)).length := by
      rw [pz, hpc2]; simp; omega
    cases hv : p.hasValue
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h4 ⊢
      rw [← hpcz] at h4
      obtain ⟨hc, -⟩ := h4.cons
      have hv0 := PrimOp.run_noValue hv hrun
      refine r_movImm hc (.done ⟨?_, stz, ?_, ?_, ?_, keepz⟩)
      · simp only [hpcz, List.length_append, List.length_cons, List.length_nil]; omega
      · simp [upd, hv0]
      · simp [upd, rbpz]
      · simp [upd, rspz]
    · simp only [hv, ↓reduceIte, List.append_nil] at h4 ⊢
      exact .done ⟨hpcz, stz, vz hv, rbpz, rspz, keepz⟩

  | .ite cnd a b, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compile] at hseg ⊢
    obtain ⟨h1234, h5⟩ := hseg.append
    obtain ⟨h123, h4⟩ := h1234.append
    obtain ⟨h12, h3⟩ := h123.append
    obtain ⟨h1, h2⟩ := h12.append
    simp only [Expr.lets, Expr.need, Expr.wf] at hF hneed hwf
    refine (compileCond_ok cnd ctx n dep F ρ bp x hwf.1 h1 hi (by omega) (by omega)).trans
      fun y1 hp1 => ?_
    cases hc : cnd.eval ρ x.st with
    | error => err_out hp1 [hc]
    | ok bc s1 =>
    simp only [PostC, hc] at hp1
    obtain ⟨p1, st1, rax1, rbp1, rsp1, k1⟩ := hp1
    rw [← p1] at h2
    obtain ⟨hct, h2⟩ := h2.cons
    obtain ⟨hcj, -⟩ := h2.cons
    have hi1 := hi.keep k1 rbp1 (Nat.le_of_eq (by rw [rsp1]))
    have e1 : (Expr.ite cnd a b).eval ρ x.st = (if bc then a.eval ρ else b.eval ρ) s1 := by
      simp only [Expr.eval]; rw [eval_bind hc]
    rw [e1]
    refine r_test hct (r_jz hcj (fun hz => ?_) (fun hz => ?_))
    · -- the condition is false: to the else branch
      have hbc : bc = false := by simpa [rax1, test_val] using hz
      subst hbc
      simp only [Bool.false_eq_true, ↓reduceIte]
      generalize hz : ({ pc := jumpTo (y1.pc + 1) (((compile ctx n dep a).length : Int) + 1), reg := y1.reg, zf := (y1.reg .rax &&& 0xffffffff) == 0, cf := false, stk := y1.stk, st := y1.st } : X) = z
      have zpc : z.pc = x.pc + (compileCond ctx n dep cnd ++ [Instr.test, .jz ((compile ctx n dep a).length + 1)] ++
          compile ctx n dep a ++ [Instr.jmp (compile ctx n dep b).length]).length := by
        rw [← hz]; simp only [jumpTo_fwd1, p1, List.length_append, List.length_cons, List.length_nil]; omega
      rw [← zpc] at h5
      have hiz : Inv ctx n F ρ bp z := hi1.congr (by rw [← hz]) (by rw [← hz])
      have hrz : z.reg = y1.reg := by rw [← hz]
      have hsz : z.st = s1 := by rw [← hz, st1]
      refine (compile_ok b ctx n dep F ρ bp z hwf.2.2 h5 hiz (by omega)
        (by rw [hrz, rsp1]; omega)).trans fun y3 hp3 => ?_
      rw [hsz] at hp3
      cases hb : b.eval ρ s1 with
      | error => err_out hp3 [hb, hc]
      | ok vb s2 =>
      simp only [Post, hb] at hp3
      obtain ⟨p3, st3, rax3, rbp3, rsp3, k3⟩ := hp3
      refine .done ⟨?_, st3, rax3, rbp3, by rw [rsp3, hrz, rsp1], ?_⟩
      · rw [p3, zpc]; simp; omega
      · have hsz' : z.stk = y1.stk := by rw [← hz]
        exact k1.trans (fun a' ha' hs => by rw [← hsz']; exact k3 a' (by rw [hrz]; exact ha') hs)
          (Nat.le_of_eq (by rw [rsp1]))
    · -- the condition holds: the then branch, then jump past the else branch
      have hbc : bc = true := by simpa [rax1, test_val] using hz
      subst hbc
      simp only [↓reduceIte]
      generalize hz : ({ pc := y1.pc + 1 + 1, reg := y1.reg, zf := (y1.reg .rax &&& 0xffffffff) == 0, cf := false, stk := y1.stk, st := y1.st } : X) = z
      have zpc : z.pc = x.pc + (compileCond ctx n dep cnd ++ [Instr.test, .jz ((compile ctx n dep a).length + 1)]).length := by
        rw [← hz]; simp [p1]; omega
      rw [← zpc] at h3
      have hiz : Inv ctx n F ρ bp z := hi1.congr (by rw [← hz]) (by rw [← hz])
      have hrz : z.reg = y1.reg := by rw [← hz]
      have hsz : z.st = s1 := by rw [← hz, st1]
      refine (compile_ok a ctx n dep F ρ bp z hwf.2.1 h3 hiz (by omega)
        (by rw [hrz, rsp1]; omega)).trans fun y3 hp3 => ?_
      rw [hsz] at hp3
      cases ha : a.eval ρ s1 with
      | error => err_out hp3 [ha, hc]
      | ok va s2 =>
      simp only [Post, ha] at hp3
      obtain ⟨p3, st3, rax3, rbp3, rsp3, k3⟩ := hp3
      have p3' : y3.pc = x.pc + (compileCond ctx n dep cnd ++ [Instr.test, .jz ((compile ctx n dep a).length + 1)] ++
          compile ctx n dep a).length := by rw [p3, zpc]; simp; omega
      rw [← p3'] at h4
      obtain ⟨hjmp, -⟩ := h4.cons
      refine r_jmp hjmp (.done ⟨?_, st3, rax3, rbp3, by simp only; rw [rsp3, hrz, rsp1], ?_⟩)
      · simp only [jumpTo_fwd, p3', List.length_append, List.length_cons, List.length_nil]; omega
      · have hsz' : z.stk = y1.stk := by rw [← hz]
        exact k1.trans (fun a' ha' hs => by rw [← hsz']; exact k3 a' (by rw [hrz]; exact ha') hs)
          (Nat.le_of_eq (by rw [rsp1]))
  | .when cnd body, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compile] at hseg ⊢
    obtain ⟨h123, h4⟩ := hseg.append
    obtain ⟨h12, h3⟩ := h123.append
    obtain ⟨h1, h2⟩ := h12.append
    simp only [Expr.lets, Expr.need, Expr.wf] at hF hneed hwf
    refine (compileCond_ok cnd ctx n dep F ρ bp x hwf.1 h1 hi (by omega) (by omega)).trans
      fun y1 hp1 => ?_
    cases hc : cnd.eval ρ x.st with
    | error => err_out hp1 [hc]
    | ok bc s1 =>
    simp only [PostC, hc] at hp1
    obtain ⟨p1, st1, rax1, rbp1, rsp1, k1⟩ := hp1
    rw [← p1] at h2
    obtain ⟨hct, h2⟩ := h2.cons
    obtain ⟨hcj, -⟩ := h2.cons
    have hi1 := hi.keep k1 rbp1 (Nat.le_of_eq (by rw [rsp1]))
    have e1 : (Expr.when cnd body).eval ρ x.st =
        (if bc then (do let _ ← body.eval ρ; pure 0) else pure 0) s1 := by
      simp only [Expr.eval]; rw [eval_bind hc]
    rw [e1]
    have endpc : (compileCond ctx n dep cnd ++ [Instr.test, .jz (compile ctx n dep body).length] ++
        compile ctx n dep body).length = (compileCond ctx n dep cnd).length + 2 + (compile ctx n dep body).length := by
      simp; omega
    refine r_test hct (r_jz hcj (fun hz => ?_) (fun hz => ?_))
    · have hbc : bc = false := by simpa [rax1, test_val] using hz
      subst hbc
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hc4 := (h4.cons).1
      rw [endpc] at hc4
      refine r_movImm (by simp only [jumpTo_fwd, p1] at hc4 ⊢; rw [← hc4]; congr 1; omega) (.done ?_)
      refine ⟨?_, st1, by simp [upd], by simp [upd, rbp1], by simp [upd, rsp1], k1⟩
      simp only [jumpTo_fwd, p1, List.length_append, List.length_cons, List.length_nil]; omega
    · have hbc : bc = true := by simpa [rax1, test_val] using hz
      subst hbc
      simp only [↓reduceIte]
      generalize hz : ({ pc := y1.pc + 1 + 1, reg := y1.reg, zf := (y1.reg .rax &&& 0xffffffff) == 0, cf := false, stk := y1.stk, st := y1.st } : X) = z
      have zpc : z.pc = x.pc + (compileCond ctx n dep cnd ++ [Instr.test, .jz (compile ctx n dep body).length]).length := by
        rw [← hz]; simp [p1]; omega
      rw [← zpc] at h3
      have hiz : Inv ctx n F ρ bp z := hi1.congr (by rw [← hz]) (by rw [← hz])
      have hrz : z.reg = y1.reg := by rw [← hz]
      have hsz : z.st = s1 := by rw [← hz, st1]
      refine (compile_ok body ctx n dep F ρ bp z hwf.2 h3 hiz (by omega)
        (by rw [hrz, rsp1]; omega)).trans fun y3 hp3 => ?_
      rw [hsz] at hp3
      cases hb : body.eval ρ s1 with
      | error => err_out hp3 [hb, hc]
      | ok vb s2 =>
      simp only [Post, hb] at hp3
      obtain ⟨p3, st3, rax3, rbp3, rsp3, k3⟩ := hp3
      rw [eval_bind hb]
      have hc4 := (h4.cons).1
      rw [endpc] at hc4
      refine r_movImm (by rw [p3, zpc, ← hc4]; congr 1; simp; omega) (.done ?_)
      refine ⟨?_, st3, by simp [upd], by simp [upd, rbp3], by simp [upd, rsp3, hrz, rsp1], ?_⟩
      · simp only [p3, zpc, List.length_append, List.length_cons, List.length_nil]; omega
      · have hsz' : z.stk = y1.stk := by rw [← hz]
        exact k1.trans (fun a' ha' hs => by rw [← hsz']; exact k3 a' (by rw [hrz]; exact ha') hs)
          (Nat.le_of_eq (by rw [rsp1]))

  | .forE v lo hiE body, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compile] at hseg ⊢
    obtain ⟨h7, s8⟩ := hseg.append
    obtain ⟨h6, s7⟩ := h7.append
    obtain ⟨h5, s6⟩ := h6.append
    obtain ⟨h4, s5⟩ := h5.append
    obtain ⟨h3, s4⟩ := h4.append
    obtain ⟨h2, s3⟩ := h3.append
    obtain ⟨s1, s2⟩ := h2.append
    simp only [Expr.lets, Expr.need, Expr.wf] at hF hneed hwf
    have hgeom := hi.geom
    -- the start, then the index into slot n+1
    refine (compile_ok lo ctx n dep F ρ bp x hwf.1 s1 hi (by omega) (by omega)).trans fun y1 hp1 => ?_
    cases ha : lo.eval ρ x.st with
    | error => err_out hp1 [ha]
    | ok va s1' =>
    simp only [Post, ha] at hp1
    obtain ⟨p1, st1, rax1, rbp1, rsp1, k1⟩ := hp1
    rw [← p1] at s2
    refine r_store (s2.cons).1 (by rw [rbp1]; exact hi.slot_stk' (by omega) (by omega)) ?_
    generalize hy2 : ({ y1 with pc := y1.pc + 1, stk := updS y1.stk (y1.reg .rbp + slotDisp (n + 1)) (y1.reg .rax) } : X) = y2
    have stk2 : ∀ a', y2.stk a' = if a' = slotAddr bp (n + 1) then va else y1.stk a' := by
      intro a'; rw [← hy2]; simp [updS, rbp1, slotDisp_add, rax1]
    have hi1 := hi.keep k1 rbp1 (Nat.le_of_eq (by rw [rsp1]))
    have hi2 : Inv ctx (n + 1) F ρ bp y2 := {
      rbp := by rw [← hy2]; exact rbp1,
      slots := fun yv k hl => by
        obtain ⟨k1', k2', k3'⟩ := hi1.slots yv k hl
        obtain ⟨-, f2⟩ := hi1.slot_facts k1' k2'
        exact ⟨k1', by omega, by rw [stk2, if_neg (f2 _ (by omega) (by omega)), k3']⟩,
      unbound := hi.unbound,
      geom := by rw [← hy2, rsp1]; exact hgeom,
      nF := by omega, frame := hi.frame }
    have hpc2 : y2.pc = x.pc + (compile ctx n dep lo ++ [Instr.store (slotDisp (n + 1)) .rax]).length := by
      rw [← hy2]; simp [p1, Nat.add_assoc]
    rw [← hpc2] at s3
    have hst2 : y2.st = s1' := by rw [← hy2]; exact st1
    have rsp2 : y2.reg .rsp = x.reg .rsp := by rw [← hy2]; exact rsp1
    -- the bound, into slot n+2
    refine (compile_ok hiE ctx (n + 1) dep F ρ bp y2 hwf.2.1 s3 hi2 (by omega)
      (by rw [rsp2]; omega)).trans fun y3 hp3 => ?_
    rw [hst2] at hp3
    cases hb : hiE.eval ρ s1' with
    | error => err_out hp3 [hb, ha]
    | ok vb s2' =>
    simp only [Post, hb] at hp3
    obtain ⟨p3, st3, rax3, rbp3, rsp3, k3⟩ := hp3
    have hpc3 : y3.pc = x.pc + (compile ctx n dep lo ++ [Instr.store (slotDisp (n + 1)) .rax] ++
        compile ctx (n + 1) dep hiE).length := by rw [p3, hpc2]; simp; omega
    rw [← hpc3] at s4
    refine r_store (s4.cons).1 (by rw [rbp3]; exact hi.slot_stk' (by omega) (by omega)) ?_
    generalize hy4 : ({ y3 with pc := y3.pc + 1, stk := updS y3.stk (y3.reg .rbp + slotDisp (n + 2)) (y3.reg .rax) } : X) = y4
    have stk4 : ∀ a', y4.stk a' = if a' = slotAddr bp (n + 2) then vb else y3.stk a' := by
      intro a'; rw [← hy4]; simp [updS, rbp3, slotDisp_add, rax3]
    have slot_ne : slotAddr bp (n + 1) ≠ slotAddr bp (n + 2) := ne_of_toNat (by
      rw [slot_toNat (by omega), slot_toNat (by omega)]; omega)
    have slot_ge : ∀ j, j ≤ F → (x.reg .rsp).toNat ≤ (slotAddr bp j).toNat := fun j hj => by
      rw [slot_toNat (by omega)]; omega
    -- the loop
    generalize hBd : compile ((v, n + 1) :: ctx) (n + 2) dep body = Bd at s5 s6 s7 s8 ⊢
    obtain ⟨T, hT⟩ : ∃ T, T = x.pc + (compile ctx n dep lo ++ [Instr.store (slotDisp (n + 1)) .rax] ++
        compile ctx (n + 1) dep hiE ++ [Instr.store (slotDisp (n + 2)) .rax]).length := ⟨_, rfl⟩
    rw [← hT] at s5
    obtain ⟨f, hf⟩ : ∃ f : UInt64 → M Unit, f = (fun i => do let _ ← body.eval (ρ.set v i); pure ()) := ⟨_, rfl⟩
    have sne : ∀ j k, j ≤ F → k ≤ F → j ≠ k → slotAddr bp j ≠ slotAddr bp k := fun j k hj hk hjk =>
      ne_of_toNat (by rw [slot_toNat (by omega), slot_toNat (by omega)]; omega)
    have loop : ∀ (k : Nat) (y : X) (i : UInt64) (s : St), k = vb.toNat - i.toNat → y.st = s → y.pc = T →
        y.reg .rbp = bp → y.reg .rsp = x.reg .rsp → y.stk (slotAddr bp (n + 1)) = i →
        y.stk (slotAddr bp (n + 2)) = vb → Keep n F bp x y →
        Reaches c (fun z => match forRange.loop f k i s with
          | .ok _ s' => z.pc = T + 3 + Bd.length + 2 ∧ z.st = s' ∧ z.reg .rbp = bp ∧
              z.reg .rsp = x.reg .rsp ∧ Keep n F bp x z
          | .error e s' => Halted c e s' z) y := by
      intro k
      induction k with
      | zero =>
        intro y i s hk yst ypc yrbp yrsp yi yb ykeep
        subst yst
        have s5y : Seg c y.pc [Instr.load .rax (slotDisp (n + 1)), .cmpMem (slotDisp (n + 2)),
            .jae ((Bd.length : Int) + 2)] := by rw [ypc]; exact s5
        obtain ⟨c1, s5'⟩ := s5y.cons
        obtain ⟨c2, s5'⟩ := s5'.cons
        obtain ⟨c3, -⟩ := s5'.cons
        refine r_load c1 (by rw [yrbp]; exact hi.slot_stk' (by omega) (by omega)) (r_cmpMem c2 (by simp only [upd, reduceCtorEq, ↓reduceIte]; rw [yrbp]; exact hi.slot_stk' (by omega) (by omega)) (r_jae c3 (fun _ => .done ?_) (fun hcf => ?_)))
        · simp only [forRange.loop]
          refine ⟨?_, rfl, by simp [upd, yrbp], by simp [upd, yrsp], ykeep⟩
          simp only [jumpTo, ypc]; omega
        · exfalso
          simp only [upd, ↓reduceIte, reduceCtorEq, yrbp, slotDisp_add, yi, yb, decide_eq_true_eq,
            UInt64.lt_iff_toNat_lt] at hcf
          omega
      | succ k ih =>
        intro y i s hk yst ypc yrbp yrsp yi yb ykeep
        subst yst
        have hlt : i.toNat < vb.toNat := by omega
        have s5y : Seg c y.pc [Instr.load .rax (slotDisp (n + 1)), .cmpMem (slotDisp (n + 2)),
            .jae ((Bd.length : Int) + 2)] := by rw [ypc]; exact s5
        obtain ⟨c1, s5'⟩ := s5y.cons
        obtain ⟨c2, s5'⟩ := s5'.cons
        obtain ⟨c3, -⟩ := s5'.cons
        refine r_load c1 (by rw [yrbp]; exact hi.slot_stk' (by omega) (by omega)) (r_cmpMem c2 (by simp only [upd, reduceCtorEq, ↓reduceIte]; rw [yrbp]; exact hi.slot_stk' (by omega) (by omega)) (r_jae c3 (fun hcf => ?_) (fun _ => ?_)))
        · exfalso
          simp only [upd, ↓reduceIte, reduceCtorEq, yrbp, slotDisp_add, yi, yb, decide_eq_false_iff_not,
            UInt64.lt_iff_toNat_lt] at hcf
          omega
        -- the body, with the index bound to v
        generalize hz : ({ pc := y.pc + 1 + 1 + 1, reg := upd y.reg .rax (y.stk (y.reg .rbp + slotDisp (n + 1))), zf := _, cf := _, stk := y.stk, st := y.st } : X) = z
        have zpc : z.pc = T + 3 := by rw [← hz, ypc]
        have zrbp : z.reg .rbp = bp := by rw [← hz]; simp [upd, yrbp]
        have zrsp : z.reg .rsp = x.reg .rsp := by rw [← hz]; simp [upd, yrsp]
        have zstk : z.stk = y.stk := by rw [← hz]
        have zst : z.st = y.st := by rw [← hz]
        have hiy := hi.keep ykeep yrbp (Nat.le_of_eq (by rw [yrsp]))
        have hiz : Inv ((v, n + 1) :: ctx) (n + 2) F (ρ.set v i) bp z := {
          rbp := zrbp,
          slots := fun y' k hl => by
            simp only [List.lookup] at hl
            split at hl
            · cases hl
              rename_i hyv
              have : y' = v := by simpa using hyv
              refine ⟨by omega, by omega, ?_⟩
              rw [zstk, yi]; simp [Env.set, this]
            · rename_i hyv
              have hyv : y' ≠ v := by simpa using hyv
              obtain ⟨k1', k2', k3'⟩ := hiy.slots y' k hl
              refine ⟨k1', by omega, ?_⟩
              rw [zstk, k3']; simp [Env.set, hyv],
          unbound := fun y' hl => by
            simp only [List.lookup] at hl
            split at hl
            · cases hl
            · rename_i hyv
              have hyv : y' ≠ v := by simpa using hyv
              simp [Env.set, hyv, hi.unbound y' hl],
          geom := by rw [zrsp]; exact hgeom,
          nF := by omega, frame := hi.frame }
        have s6z : Seg c z.pc (compile ((v, n + 1) :: ctx) (n + 2) dep body) := by
          rw [hBd]; refine s6.at ?_; rw [zpc, hT]; simp; omega
        refine (compile_ok body ((v, n + 1) :: ctx) (n + 2) dep F (ρ.set v i) bp z hwf.2.2 s6z hiz
          (by omega) (by rw [zrsp]; omega)).trans fun y3 hp3 => ?_
        rw [zst, hBd] at hp3
        cases hbd : body.eval (ρ.set v i) y.st with
        | error e s'' =>
          simp only [Post, hbd] at hp3
          refine .done ?_
          have : forRange.loop f (k + 1) i y.st = .error e s'' := by
            simp only [forRange.loop, bind_apply, hf, hbd]
          simp only [this]; exact hp3
        | ok w s2 =>
        simp only [Post, hbd] at hp3
        obtain ⟨p3, st3, rax3, rbp3, rsp3, k3⟩ := hp3
        have hfi : f i y.st = .ok () s2 := by
          rw [hf]; show (body.eval (ρ.set v i) >>= fun _ => pure ()) y.st = _
          rw [eval_bind hbd]; rfl
        have e1 : forRange.loop f (k + 1) i y.st = forRange.loop f k (i + 1) s2 := by
          simp only [forRange.loop]; rw [eval_bind hfi]
        rw [e1]
        have s7y : Seg c y3.pc [Instr.incMem (slotDisp (n + 1)), .jmp (-((Bd.length : Int) + 5))] := by
          refine s7.at ?_; rw [p3, zpc, hT]; simp; omega
        obtain ⟨c4, s7'⟩ := s7y.cons
        obtain ⟨c5, -⟩ := s7'.cons
        have z3 : ∀ a, (x.reg .rsp).toNat ≤ a.toNat → (∀ k, n + 2 < k → k ≤ F → a ≠ slotAddr bp k) →
            y3.stk a = y.stk a := fun a ha hs => by rw [← zstk]; exact k3 a (by rw [zrsp]; exact ha) hs
        have yi3 : y3.stk (slotAddr bp (n + 1)) = i := by
          rw [z3 _ (slot_ge _ (by omega)) (fun j hj hjF => sne _ _ (by omega) hjF (by omega)), yi]
        have yb3 : y3.stk (slotAddr bp (n + 2)) = vb := by
          rw [z3 _ (slot_ge _ (by omega)) (fun j hj hjF => sne _ _ (by omega) hjF (by omega)), yb]
        have hi1 : (i + 1).toNat = i.toNat + 1 := by
          have := vb.toNat_lt; rw [UInt64.toNat_add, UInt64.toNat_one]
          exact Nat.mod_eq_of_lt (by simp only [UInt64.size] at *; omega)
        refine r_incMem c4 (by rw [rbp3]; exact hi.slot_stk' (by omega) (by omega)) fun zf' cf' => r_jmp c5 ?_
        refine ih _ (i + 1) s2 (by omega) st3 ?_ rbp3 (by rw [rsp3, zrsp]) ?_ ?_ ?_
        · simp only [jumpTo, p3, zpc]; omega
        · simp [updS, rbp3, slotDisp_add, yi3]
        · simp [updS, rbp3, slotDisp_add, (sne (n + 2) (n + 1) (by omega) (by omega) (by omega)), yb3]
        · intro a ha hs
          have hne : a ≠ slotAddr bp (n + 1) := hs _ (by omega) (by omega)
          simp only [updS, rbp3, slotDisp_add, hne, ↓reduceIte]
          rw [z3 a ha (fun j hj hjF => hs j (by omega) hjF)]
          exact ykeep a ha hs
    -- run the loop from its start, then 0 into RAX
    have hy4pc : y4.pc = T := by rw [← hy4, hT]; simp [hpc3]; omega
    have k4 : Keep n F bp x y4 := fun a ha hs => by
      rw [stk4, if_neg (hs _ (by omega) (by omega)), k3 a (by rw [rsp2]; exact ha)
        (fun j hj hjF => hs j (by omega) hjF), stk2, if_neg (hs _ (by omega) (by omega))]
      exact k1 a ha hs
    have vi4 : y4.stk (slotAddr bp (n + 1)) = va := by
      rw [stk4, if_neg slot_ne, k3 _ (by rw [rsp2]; exact slot_ge _ (by omega))
        (fun j hj hjF => sne _ _ (by omega) hjF (by omega)), stk2, if_pos rfl]
    have vb4 : y4.stk (slotAddr bp (n + 2)) = vb := by rw [stk4, if_pos rfl]
    have rbp4 : y4.reg .rbp = bp := by rw [← hy4]; exact rbp3
    have rsp4 : y4.reg .rsp = x.reg .rsp := by rw [← hy4]; simp only; rw [rsp3, rsp2]
    have st4 : y4.st = s2' := by rw [← hy4]; exact st3
    refine (loop _ y4 va s2' rfl st4 hy4pc rbp4 rsp4 vi4 vb4 k4).trans fun y5 hp5 => ?_
    cases hl : forRange.loop f (vb.toNat - va.toNat) va s2' with
    | error e s'' =>
      simp only [hl] at hp5
      refine .done ?_
      have : (Expr.forE v lo hiE body).eval ρ x.st = .error e s'' := by
        simp only [Expr.eval]; rw [eval_bind ha, eval_bind hb, ← hf, bind_apply]
        simp only [forRange, hl]
      rw [this]; exact hp5
    | ok u s3 =>
    simp only [hl] at hp5
    obtain ⟨p5, st5, rbp5, rsp5, k5⟩ := hp5
    have e1 : (Expr.forE v lo hiE body).eval ρ x.st = .ok 0 s3 := by
      simp only [Expr.eval]; rw [eval_bind ha, eval_bind hb, ← hf]
      rw [eval_bind (show forRange va vb f s2' = .ok () s3 from hl)]; rfl
    rw [e1]
    have s8y : Seg c y5.pc [Instr.movImm .rax 0] := by
      refine s8.at ?_; rw [p5, hT]; simp; omega
    refine r_movImm (s8y.cons).1 (.done ⟨?_, st5, by simp [upd], by simp [upd, rbp5],
      by simp [upd, rsp5], k5⟩)
    simp only [p5, hT, List.length_append, List.length_cons, List.length_nil]; omega

  | .call fn params body hv addr args, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compile] at hseg ⊢
    simp only [Expr.lets, Expr.need, Expr.wf] at hF hneed hwf
    obtain ⟨wlen, wseg, wsize, wbody, wargs⟩ := hwf
    have hA := args.length_le_need
    generalize hk : args.length = k at hseg hF hneed wlen hA ⊢
    generalize hFr : frameSize params body = Fr at hneed
    generalize hpad : (dep + (k - 6)) % 2 = pad at hseg ⊢
    generalize hns : k - 6 = ns at hseg ⊢
    have hpad1 : pad ≤ 1 := by omega
    have hnsk : ns ≤ k := by omega
    obtain ⟨g4, s5⟩ := hseg.append
    obtain ⟨g3, s4⟩ := g4.append
    obtain ⟨g2, s3⟩ := g3.append
    obtain ⟨s1, s2⟩ := g2.append
    have hgeom := hi.geom
    have hnF := hi.nF
    have hx := (x.reg .rsp).toNat_lt
    have slot_ge : ∀ j, j ≤ F → (x.reg .rsp).toNat ≤ (slotAddr bp j).toNat := fun j hj => by
      rw [slot_toNat (by omega)]; omega
    -- the arguments into slots n+1..n+k
    refine (compileArgSlots_ok args ctx n dep F ρ bp x wargs s1 hi (by omega) (by omega)).trans
      fun y1 hp1 => ?_
    cases ha : args.eval ρ x.st with
    | error => err_out hp1 [ha]
    | ok vs s1' =>
    simp only [PostS, ha] at hp1
    obtain ⟨p1, t1, b1, r1, v1, k1⟩ := hp1
    have hvl : vs.length = k := by rw [args_eval_length ρ args _ _ _ ha, hk]
    -- the alignment word
    obtain ⟨R1, hR1⟩ : ∃ R, R = x.reg .rsp - UInt64.ofNat (8 * pad) := ⟨_, rfl⟩
    have R1n : R1.toNat = (x.reg .rsp).toNat - 8 * pad := by rw [hR1, sub_toNat _ _ (by omega)]
    have padk : ∀ Q : X → Prop, (∀ y2 : X, y2.pc = y1.pc + pad → y2.reg .rsp = R1 → y2.reg .rbp = bp →
        y2.st = y1.st → y2.stk = y1.stk → Reaches c Q y2) → Reaches c Q y1 := by
      intro Q h
      have s2' := s2.at (pc' := y1.pc) (by omega)
      rcases (by omega : pad = 0 ∨ pad = 1) with h0 | h0 <;> subst h0
      · exact h y1 rfl (by rw [r1, hR1]; simp) b1 rfl rfl
      · simp only [↓reduceIte] at s2'
        exact r_subRsp s2'.cons.1 fun zf cf => h _ rfl (by simp [upd, r1, hR1])
          (by simp [upd, b1]) rfl rfl
    refine padk _ fun y2 p2 r2 b2 t2 s2e => ?_
    have padlen : (if pad = 1 then [Instr.subRsp 8] else []).length = pad := by
      rcases (by omega : pad = 0 ∨ pad = 1) with h0 | h0 <;> subst h0 <;> rfl
    -- the 7th argument on, pushed, last first
    refine pushSlots_ok bp n 6 ns y2 R1 (s3.at (pc' := y2.pc) (by simp only [List.length_append, padlen]; omega))
      b2 r2 (by omega) (fun i hi' => by rw [R1n, slot_toNat (by omega)]; omega)
      (by unfold StkTop; rw [R1n]; unfold Room at hneed; omega) (fun i hi' => hi.slot_stk (by omega) (by omega))
      fun y3 p3 r3 b3 t3 v3 f3 => ?_
    have stk3 : ∀ j, j < k → y3.stk (slotAddr bp (n + 1 + j)) = vs.getD j 0 := fun j hj => by
      rw [f3 _ (by rw [R1n, slot_toNat (by omega)]; omega), s2e]; exact v1 j (by omega)
    -- the first six into registers
    refine loadRegs_ok bp n (min k 6) 0 y3 (s4.at (pc' := y3.pc)
      (by simp only [List.length_append, pushSlots_length, padlen]; omega)) (by omega) b3
      (fun t _ _ => hi.slot_stk (by omega) (by omega))
      fun y4 p4 t4 s4e vr4 fr4 => ?_
    have rsp4 : y4.reg .rsp = R1 - UInt64.ofNat (8 * ns) := by
      rw [fr4 _ fun t _ ht => (argRegs_ne t (by omega)).2.1.symm, r3]
    have rbp4 : y4.reg .rbp = bp := by
      rw [fr4 _ fun t _ ht => (argRegs_ne t (by omega)).1.symm, b3]
    have R4n : (y4.reg .rsp).toNat = R1.toNat - 8 * ns := by rw [rsp4, sub_toNat _ _ (by omega)]
    obtain ⟨c5, s5'⟩ := (s5.at (pc' := y4.pc) (by simp only [List.length_append, pushSlots_length, loadRegs_length, padlen]; omega)).cons
    obtain ⟨c6, -⟩ := s5'.cons
    have hpc : y4.pc + 1 ≤ c.size := by
      have := (Array.getElem?_eq_some_iff.mp c6).1; omega
    -- the call
    obtain ⟨Rc, hRc⟩ : ∃ R, R = y4.reg .rsp - 8 := ⟨_, rfl⟩
    have Rcn : Rc.toNat = R1.toNat - 8 * ns - 8 := by rw [hRc, rsp8_toNat (by omega), R4n]
    refine r_callProc c5 (by rw [← hRc, InStk, Rcn]; unfold Room at hneed; omega) ((proc_ok params body hv vs _ wseg (by rw [hvl, wlen])
      (by unfold Room; simp only [upd, ↓reduceIte]; rw [← hRc, Rcn, hFr]; omega)
      (by simp only [upd, ↓reduceIte]; rw [← hRc, Rcn]; unfold Room at hneed; omega) (fun t ht h6 => ?_)
      (fun t ht h6 => ?_) (fun z hz hiz hnz => compile_ok body _ _ 0 _ _ _ z wbody hz hiz
        (by unfold frameSize; omega) hnz)).trans fun y6 hp6 => ?_)
    · obtain ⟨n1, n2, -⟩ := argRegs_ne t h6
      simp only [upd, n2, if_false]
      rw [vr4 t (by omega) (by omega)]; exact stk3 t (by omega)
    · simp only [upd, ↓reduceIte, ← hRc]
      have off := off_toNat Rc (t - 6) (by omega)
      refine ⟨?_, off, by rw [Rcn]; unfold Room at hneed; omega⟩
      have ea : Rc + (8 + 8 * UInt64.ofNat (t - 6)) = R1 - UInt64.ofNat (8 * (ns - (t - 6))) :=
        UInt64.toNat_inj.mp (by rw [off, sub_toNat _ _ (by omega)]; omega)
      simp only [updS]
      rw [if_neg (ne_of_toNat (by rw [off]; omega)), s4e, ea, v3 (t - 6) (by omega), s2e,
        show n + 1 + 6 + (t - 6) = n + 1 + t by omega]
      exact v1 t (by omega)
    -- back in the caller: drop the stack arguments and the alignment word
    simp only [t4, t3, t2, t1] at hp6
    cases hb : body.eval (Env.setMany (fun _ => 0) params vs) s1' with
    | error e s'' =>
      simp only [hb] at hp6
      refine .done ?_
      have : (Expr.call fn params body hv addr args).eval ρ x.st = .error e s'' := by
        simp only [Expr.eval]; rw [eval_bind ha, bind_apply, hb]
      rw [this]; exact hp6
    | ok v s' =>
    simp only [hb] at hp6
    obtain ⟨p6, t6, a6, b6, r6, f6⟩ := hp6
    have e1 : (Expr.call fn params body hv addr args).eval ρ x.st = .ok (if hv then v else 0) s' := by
      simp only [Expr.eval]; rw [eval_bind ha, eval_bind hb]; rfl
    rw [e1]
    have p6' : y6.pc = y4.pc + 1 := by
      rw [p6]; simp only [upd, updS, ↓reduceIte]; exact wsize _ hpc
    refine r_addRsp (by rw [p6']; exact c6) fun zf cf => .done ⟨?_, t6, by simp [upd, a6],
      by simp [upd, b6, rbp4], ?_, fun a ha hs => ?_⟩
    · simp only [p6', p4, p3, p2, p1, List.length_append, List.length_cons, List.length_nil,
        pushSlots_length, loadRegs_length, padlen]
      omega
    · simp only [upd, ↓reduceIte, r6]
      rw [rsp4, hR1]
      have : (8 : UInt64) * UInt64.ofNat (ns + pad) = UInt64.ofNat (8 * ns) + UInt64.ofNat (8 * pad) := by
        rw [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_mul]; grind
      rw [this]; grind
    · simp only
      have haR : Rc.toNat < a.toNat := by omega
      rw [f6 a (by simp only [upd, ↓reduceIte]; rw [← hRc]; omega)]
      simp only [updS, upd, ↓reduceIte, ← hRc]
      rw [if_neg (ne_of_toNat (by omega)), s4e, f3 a (by omega), s2e]
      exact k1 a ha hs
  | .tref name t idx, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compile] at hseg ⊢
    simp only [Expr.lets, Expr.need, Expr.wf] at hF hneed hwf
    obtain ⟨g1, s2⟩ := hseg.append
    refine (compile_ok idx ctx n dep F ρ bp x hwf.2 g1 hi hF hneed).trans fun y1 hp1 => ?_
    cases ha : idx.eval ρ x.st with
    | error => err_out hp1 [ha]
    | ok i s1 =>
    simp only [Post, ha] at hp1
    obtain ⟨p1, t1, a1, b1, r1, k1⟩ := hp1
    have e1 : (Expr.tref name t idx).eval ρ x.st = .ok (t.getD i.toNat 0) s1 := by
      simp only [Expr.eval]; rw [eval_bind ha]; rfl
    rw [e1]
    have s2' := s2.at (pc' := y1.pc) (by omega)
    obtain ⟨c1, s2'⟩ := s2'.cons
    obtain ⟨c2, s2'⟩ := s2'.cons
    obtain ⟨c3, s2'⟩ := s2'.cons
    obtain ⟨c4, s2'⟩ := s2'.cons
    obtain ⟨c5, -⟩ := s2'.cons
    have hlen : (UInt64.ofNat t.length).toNat = t.length := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    refine r_cmpImm c1 (r_jae c2 (fun hcf => ?_) (fun hcf => ?_))
    · -- out of range: 0
      simp only [a1, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, hlen] at hcf
      refine r_movImm (by simp only [jumpTo_fwd]; exact c5) (.done ⟨?_, t1, ?_, by simp [upd, b1],
        by simp [upd, r1], k1⟩)
      · simp only [jumpTo, p1, List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [upd, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    · -- in range: the entry
      simp only [a1, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hlen] at hcf
      refine r_loadTab c3 (by simp only [a1]; exact hcf) fun w => r_jmp c4 (.done ⟨?_, t1, ?_,
        by simp [upd, b1], by simp [upd, r1], k1⟩)
      · simp only [jumpTo, p1, List.length_append, List.length_cons, List.length_nil]; omega
      · simp [upd, a1]
  | .fail code, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compile] at hseg ⊢
    obtain ⟨c1, s2⟩ := hseg.cons
    have e1 : (Expr.fail code).eval ρ x.st = .error code x.st := rfl
    rw [e1]
    refine r_movImm c1 ?_
    unfold alignedCall at s2
    split at s2
    · obtain ⟨c2, s2⟩ := s2.cons
      obtain ⟨c3, -⟩ := s2.cons
      simp only [Expr.need] at hneed
      exact r_subRsp c2 fun zf cf => .done ⟨c3, by simp [upd], rfl, by
        simp only [upd, ↓reduceIte, reduceCtorEq]; exact room_sub16 hneed⟩
    · simp only [Expr.need] at hneed
      exact .done ⟨s2.cons.1, by simp [upd], rfl, by simp only [upd, ↓reduceIte, reduceCtorEq]; exact room_sub8 hneed⟩
  | .foldE v lo hiE xs inits stp rest, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compile] at hseg ⊢
    simp only [Expr.lets, Expr.need, Expr.wf] at hF hneed hwf
    obtain ⟨wlo, whi, wlen, winits, wstp, wrest⟩ := hwf
    generalize hm : xs.length = m at hseg hF wlen wstp ⊢
    generalize hSd : compileStep (bindCtx xs (n + 1) ((v, n + m + 1) :: ctx)) (n + m + 2) dep stp = Sd at hseg ⊢
    obtain ⟨g10, s11⟩ := hseg.append
    obtain ⟨g9, s10⟩ := g10.append
    obtain ⟨g8, s9⟩ := g9.append
    obtain ⟨g7, s8⟩ := g8.append
    obtain ⟨g6, s7⟩ := g7.append
    obtain ⟨g5, s6⟩ := g6.append
    obtain ⟨g4, s5⟩ := g5.append
    obtain ⟨g3, s4⟩ := g4.append
    obtain ⟨g2, s3⟩ := g3.append
    obtain ⟨s1, s2⟩ := g2.append
    have hgeom := hi.geom
    have hnF := hi.nF
    have sne : ∀ j k, j ≤ F → k ≤ F → j ≠ k → slotAddr bp j ≠ slotAddr bp k := fun j k hj hk hjk =>
      ne_of_toNat (by rw [slot_toNat (by omega), slot_toNat (by omega)]; omega)
    have slot_ge : ∀ j, j ≤ F → (x.reg .rsp).toNat ≤ (slotAddr bp j).toNat := fun j hj => by
      rw [slot_toNat (by omega)]; omega
    have m8 : Room m (x.reg .rsp) := by have := inits.length_le_need; omega
    -- the start, into the index slot n+m+1
    refine (compile_ok lo ctx n dep F ρ bp x wlo s1 hi (by omega) (by omega)).trans fun y1 hp1 => ?_
    cases ha : lo.eval ρ x.st with
    | error => err_out hp1 [ha]
    | ok va s1' =>
    simp only [Post, ha] at hp1
    obtain ⟨p1, st1, rax1, rbp1, rsp1, k1⟩ := hp1
    refine r_storeSlot (s2.at (pc' := y1.pc) (by omega)).cons.1 rbp1 (hi.slot_stk (by omega) (by omega))
      fun y2 p2 r2 t2 k2 => ?_
    have rsp2 : y2.reg .rsp = x.reg .rsp := by rw [r2, rsp1]
    have rbp2 : y2.reg .rbp = bp := by rw [r2, rbp1]
    have k12 : Keep n F bp x y2 := fun a ha hs => by
      rw [k2, if_neg (hs _ (by omega) (by omega))]; exact k1 a ha hs
    have hi2 : Inv ctx (n + m + 1) F ρ bp y2 :=
      (hi.keep k12 rbp2 (Nat.le_of_eq (by rw [rsp2]))).mono (by omega) (by omega)
    -- the bound, into slot n+m+2
    refine (compile_ok hiE ctx (n + m + 1) dep F ρ bp y2 whi
      (s3.at (pc' := y2.pc) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)) hi2
      (by omega) (by rw [rsp2]; omega)).trans fun y3 hp3 => ?_
    rw [t2, st1] at hp3
    cases hb : hiE.eval ρ s1' with
    | error => err_out hp3 [hb, ha]
    | ok vb s2' =>
    simp only [Post, hb] at hp3
    obtain ⟨p3, st3, rax3, rbp3, rsp3, k3⟩ := hp3
    refine r_storeSlot (s4.at (pc' := y3.pc) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)).cons.1
      rbp3 (hi.slot_stk (by omega) (by omega)) fun y4 p4 r4 t4 k4 => ?_
    have rsp4 : y4.reg .rsp = x.reg .rsp := by rw [r4, rsp3, rsp2]
    have rbp4 : y4.reg .rbp = bp := by rw [r4, rbp3]
    have k24 : Keep (n + m + 1) F bp y2 y4 := fun a ha hs => by
      rw [k4, if_neg (hs _ (by omega) (by omega))]; exact k3 a ha hs
    have k14 : Keep n F bp x y4 := k12.trans (k24.le (by omega)) (Nat.le_of_eq (by rw [rsp2]))
    have idx4 : y4.stk (slotAddr bp (n + m + 1)) = va := by
      rw [k4, if_neg (sne _ _ (by omega) (by omega) (by omega)),
        k3 _ (by rw [rsp2]; exact slot_ge _ (by omega)) (fun j hj hjF => sne _ _ (by omega) hjF (by omega)),
        k2, if_pos rfl, rax1]
    have bnd4 : y4.stk (slotAddr bp (n + m + 2)) = vb := by rw [k4, if_pos rfl, rax3]
    have hi4 : Inv ctx (n + m + 2) F ρ bp y4 :=
      (hi.keep k14 rbp4 (Nat.le_of_eq (by rw [rsp4]))).mono (by omega) (by omega)
    -- the initial values, pushed, then popped into slots n+1..n+m
    refine (compileArgs_ok inits ctx (n + m + 2) dep F ρ bp y4 winits
      (s5.at (pc' := y4.pc) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)) hi4
      (by omega) (by rw [rsp4]; omega)).trans fun y5 hp5 => ?_
    rw [t4, st3] at hp5
    cases hin : inits.eval ρ s2' with
    | error => err_out hp5 [hin, ha, hb]
    | ok vs0 s3' =>
    simp only [PostA, hin] at hp5
    obtain ⟨p5, st5, rbp5, rsp5, stk5, k5⟩ := hp5
    have len0 : vs0.length = m := by rw [args_eval_length ρ inits _ _ _ hin, wlen]
    refine popSlots_ok vs0 (x.reg .rsp) bp n m y5
      (s6.at (pc' := y5.pc) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega))
      (by rw [rsp5, rsp4, len0]) rbp5 (by omega) (by omega) (room_top m8) (fun j hj => hi.slot_stk (by omega) (by omega))
      (fun j hj => by rw [← rsp4]; exact stk5 j (by omega)) fun y6 p6 r6 b6 t6 v6 f6 => ?_
    have k16 : Keep n F bp x y6 := fun a ha hs => by
      rw [f6 a (fun j hj => hs _ (by omega) (by omega)),
        k5 a (by rw [rsp4]; exact ha) (fun j hj hjF => hs j (by omega) hjF)]
      exact k14 a ha hs
    have idx6 : y6.stk (slotAddr bp (n + m + 1)) = va := by
      rw [f6 _ (fun j hj => sne _ _ (by omega) (by omega) (by omega)),
        k5 _ (by rw [rsp4]; exact slot_ge _ (by omega)) (fun j hj hjF => sne _ _ (by omega) hjF (by omega)), idx4]
    have bnd6 : y6.stk (slotAddr bp (n + m + 2)) = vb := by
      rw [f6 _ (fun j hj => sne _ _ (by omega) (by omega) (by omega)),
        k5 _ (by rw [rsp4]; exact slot_ge _ (by omega)) (fun j hj hjF => sne _ _ (by omega) hjF (by omega)), bnd4]
    -- the loop
    obtain ⟨T, hT⟩ : ∃ T, T = y6.pc := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g : UInt64 → List UInt64 → M (List UInt64),
      g = (fun i vs => stp.eval ((ρ.set v i).setMany xs vs)) := ⟨_, rfl⟩
    have loop : ∀ (k : Nat) (y : X) (i : UInt64) (vs : List UInt64) (s : St),
        k = vb.toNat - i.toNat → y.st = s → y.pc = T → y.reg .rbp = bp → y.reg .rsp = x.reg .rsp →
        y.stk (slotAddr bp (n + m + 1)) = i → y.stk (slotAddr bp (n + m + 2)) = vb → vs.length = m →
        (∀ j, j < m → y.stk (slotAddr bp (n + 1 + j)) = vs.getD j 0) → Keep n F bp x y →
        Reaches c (fun z => match forFold.loop g k i vs s with
          | .ok vs' s' => z.pc = T + 3 + Sd.length + 2 * m + 2 ∧ z.st = s' ∧ z.reg .rbp = bp ∧
              z.reg .rsp = x.reg .rsp ∧ Keep n F bp x z ∧ vs'.length = m ∧
              (∀ j, j < m → z.stk (slotAddr bp (n + 1 + j)) = vs'.getD j 0)
          | .error e s' => Halted c e s' z) y := by
      intro k
      induction k with
      | zero =>
        intro y i vs s hk yst ypc yrbp yrsp yi yb ylen yv ykeep
        subst yst
        have s7y := s7.at (pc' := y.pc)
          (by simp only [List.length_append, List.length_cons, List.length_nil, popSlots_length]; omega)
        obtain ⟨c1, s7'⟩ := s7y.cons
        obtain ⟨c2, s7'⟩ := s7'.cons
        obtain ⟨c3, -⟩ := s7'.cons
        refine r_load c1 (by rw [yrbp]; exact hi.slot_stk' (by omega) (by omega)) (r_cmpMem c2 (by simp only [upd, reduceCtorEq, ↓reduceIte]; rw [yrbp]; exact hi.slot_stk' (by omega) (by omega)) (r_jae c3 (fun _ => .done ?_) (fun hcf => ?_)))
        · simp only [forFold.loop]
          refine ⟨?_, rfl, by simp [upd, yrbp], by simp [upd, yrsp], ykeep, ylen, yv⟩
          simp only [jumpTo, ypc]; omega
        · exfalso
          simp only [upd, ↓reduceIte, reduceCtorEq, yrbp, slotDisp_add, yi, yb, decide_eq_true_eq,
            UInt64.lt_iff_toNat_lt] at hcf
          omega
      | succ k ih =>
        intro y i vs s hk yst ypc yrbp yrsp yi yb ylen yv ykeep
        subst yst
        have hlt : i.toNat < vb.toNat := by omega
        have s7y := s7.at (pc' := y.pc)
          (by simp only [List.length_append, List.length_cons, List.length_nil, popSlots_length]; omega)
        obtain ⟨c1, s7'⟩ := s7y.cons
        obtain ⟨c2, s7'⟩ := s7'.cons
        obtain ⟨c3, -⟩ := s7'.cons
        refine r_load c1 (by rw [yrbp]; exact hi.slot_stk' (by omega) (by omega)) (r_cmpMem c2 (by simp only [upd, reduceCtorEq, ↓reduceIte]; rw [yrbp]; exact hi.slot_stk' (by omega) (by omega)) (r_jae c3 (fun hcf => ?_) (fun _ => ?_)))
        · exfalso
          simp only [upd, ↓reduceIte, reduceCtorEq, yrbp, slotDisp_add, yi, yb, decide_eq_false_iff_not,
            UInt64.lt_iff_toNat_lt] at hcf
          omega
        -- the step, with the index and the carried values bound
        generalize hz : ({ pc := y.pc + 1 + 1 + 1, reg := upd y.reg .rax (y.stk (y.reg .rbp + slotDisp (n + m + 1))), zf := _, cf := _, stk := y.stk, st := y.st } : X) = z
        have zpc : z.pc = T + 3 := by rw [← hz, ypc]
        have zrbp : z.reg .rbp = bp := by rw [← hz]; simp [upd, yrbp]
        have zrsp : z.reg .rsp = x.reg .rsp := by rw [← hz]; simp [upd, yrsp]
        have zstk : z.stk = y.stk := by rw [← hz]
        have zst : z.st = y.st := by rw [← hz]
        have hiy : Inv ctx n F ρ bp z :=
          hi.keep (fun a ha hs => by rw [zstk]; exact ykeep a ha hs) zrbp (Nat.le_of_eq (by rw [zrsp]))
        have hiz : Inv (bindCtx xs (n + 1) ((v, n + m + 1) :: ctx)) (n + m + 2) F
            ((ρ.set v i).setMany xs vs) bp z :=
          Inv.bindMany xs _ (n + m + 2) n _ vs
            ((hiy.mono (by omega) (by omega)).bind (by omega) (by omega) (by rw [zstk, yi]))
            (by omega) (fun j hj => by rw [zstk]; exact yv j (by omega))
        have s8z : Seg c z.pc (compileStep (bindCtx xs (n + 1) ((v, n + m + 1) :: ctx)) (n + m + 2) dep stp) := by
          rw [hSd]
          exact s8.at (pc' := z.pc) (by simp only [List.length_append, List.length_cons, List.length_nil, popSlots_length]; omega)
        refine (compileStep_ok stp m _ (n + m + 2) dep F _ bp z wstp s8z hiz (by omega)
          (by rw [zrsp]; omega)).trans fun y3 hq3 => ?_
        rw [zst, hSd] at hq3
        cases hst : stp.eval ((ρ.set v i).setMany xs vs) y.st with
        | error e s'' =>
          simp only [PostA, hst] at hq3
          refine .done ?_
          have : forFold.loop g (k + 1) i vs y.st = .error e s'' := by
            simp only [forFold.loop, bind_apply, hg, hst]
          simp only [this]; exact hq3
        | ok vs1 s2 =>
        simp only [PostA, hst] at hq3
        obtain ⟨q3, qt3, qb3, qr3, qs3, qk3⟩ := hq3
        have len1 : vs1.length = m := FStep.eval_length stp m _ _ _ _ wstp hst
        have e1 : forFold.loop g (k + 1) i vs y.st = forFold.loop g k (i + 1) vs1 s2 := by
          simp only [forFold.loop]; rw [eval_bind (show g i vs y.st = .ok vs1 s2 by rw [hg]; exact hst)]
        rw [e1]
        -- the new values into their slots
        refine popSlots_ok vs1 (x.reg .rsp) bp n m y3
          (s9.at (pc' := y3.pc) (by simp only [List.length_append, List.length_cons, List.length_nil, popSlots_length]; omega))
          (by rw [qr3, zrsp, len1]) qb3 (by omega) (by omega) (room_top m8) (fun j hj => hi.slot_stk (by omega) (by omega))
          (fun j hj => by rw [← zrsp]; exact qs3 j (by omega)) fun y4 q4 r4 b4 t4 v4 f4 => ?_
        have s10y := s10.at (pc' := y4.pc)
          (by simp only [List.length_append, List.length_cons, List.length_nil, popSlots_length]; omega)
        obtain ⟨c4, s10'⟩ := s10y.cons
        obtain ⟨c5, -⟩ := s10'.cons
        have fr : ∀ a, (x.reg .rsp).toNat ≤ a.toNat → (∀ j, j < m → a ≠ slotAddr bp (n + 1 + j)) →
            (∀ k, n + m + 2 < k → k ≤ F → a ≠ slotAddr bp k) → y4.stk a = y.stk a := fun a ha h1 h2 => by
          rw [f4 a h1, ← zstk]; exact qk3 a (by rw [zrsp]; exact ha) h2
        have yi4 : y4.stk (slotAddr bp (n + m + 1)) = i := by
          rw [fr _ (slot_ge _ (by omega)) (fun j hj => sne _ _ (by omega) (by omega) (by omega))
            (fun j hj hjF => sne _ _ (by omega) hjF (by omega)), yi]
        have yb4 : y4.stk (slotAddr bp (n + m + 2)) = vb := by
          rw [fr _ (slot_ge _ (by omega)) (fun j hj => sne _ _ (by omega) (by omega) (by omega))
            (fun j hj hjF => sne _ _ (by omega) hjF (by omega)), yb]
        have hi1 : (i + 1).toNat = i.toNat + 1 := by
          have := vb.toNat_lt; rw [UInt64.toNat_add, UInt64.toNat_one]
          exact Nat.mod_eq_of_lt (by omega)
        refine r_incMem c4 (by rw [b4]; exact hi.slot_stk' (by omega) (by omega)) fun zf' cf' => r_jmp c5 ?_
        refine ih _ (i + 1) vs1 s2 (by omega) (t4.trans qt3) ?_ b4 r4 ?_ ?_ len1 ?_ ?_
        · simp only [jumpTo, q4, q3, zpc]; omega
        · simp [updS, b4, slotDisp_add, yi4]
        · simp [updS, b4, slotDisp_add, sne (n + m + 2) (n + m + 1) (by omega) (by omega) (by omega), yb4]
        · intro j hj
          simp only [updS, b4, slotDisp_add, sne (n + 1 + j) (n + m + 1) (by omega) (by omega) (by omega),
            ↓reduceIte]
          exact v4 j hj
        · intro a ha hs
          have hne : a ≠ slotAddr bp (n + m + 1) := hs _ (by omega) (by omega)
          simp only [updS, b4, slotDisp_add, hne, ↓reduceIte]
          rw [fr a ha (fun j hj => hs _ (by omega) (by omega)) (fun j hj hjF => hs j (by omega) hjF)]
          exact ykeep a ha hs
    refine (loop _ y6 va vs0 s3' rfl (t6.trans st5) hT.symm b6 r6 idx6 bnd6 len0 v6 k16).trans
      fun y7 hp7 => ?_
    cases hl : forFold.loop g (vb.toNat - va.toNat) va vs0 s3' with
    | error e s'' =>
      simp only [hl] at hp7
      refine .done ?_
      have : (Expr.foldE v lo hiE xs inits stp rest).eval ρ x.st = .error e s'' := by
        simp only [Expr.eval]; rw [eval_bind ha, eval_bind hb, eval_bind hin, ← hg, bind_apply]
        simp only [forFold, hl]
      rw [this]; exact hp7
    | ok vs' s4' =>
    simp only [hl] at hp7
    obtain ⟨p7, st7, rbp7, rsp7, k7, len7, v7⟩ := hp7
    -- the rest, with the carried names bound to their final values
    have hi7 : Inv (bindCtx xs (n + 1) ctx) (n + m) F (ρ.setMany xs vs') bp y7 :=
      Inv.bindMany xs ctx (n + m) n ρ vs'
        ((hi.keep k7 rbp7 (Nat.le_of_eq (by rw [rsp7]))).mono (by omega) (by omega)) (by omega)
        (fun j hj => v7 j (by omega))
    refine (compile_ok rest (bindCtx xs (n + 1) ctx) (n + m) dep F (ρ.setMany xs vs') bp y7 wrest
      (s11.at (pc' := y7.pc) (by simp only [List.length_append, List.length_cons, List.length_nil, popSlots_length]; omega))
      hi7 (by omega) (by rw [rsp7]; omega)).trans fun y8 hp8 => ?_
    rw [st7] at hp8
    have e1 : (Expr.foldE v lo hiE xs inits stp rest).eval ρ x.st = rest.eval (ρ.setMany xs vs') s4' := by
      simp only [Expr.eval]; rw [eval_bind ha, eval_bind hb, eval_bind hin, ← hg]
      rw [eval_bind (show forFold va vb vs0 g s3' = .ok vs' s4' from hl)]
    rw [e1]
    cases hr : rest.eval (ρ.setMany xs vs') s4' with
    | error => err_out hp8 [hr]
    | ok w s5' =>
    simp only [Post, hr] at hp8
    obtain ⟨p8, st8, rax8, rbp8, rsp8, k8⟩ := hp8
    refine .done ⟨?_, st8, rax8, rbp8, by rw [rsp8, rsp7],
      k7.trans (k8.le (by omega)) (Nat.le_of_eq (by rw [rsp7]))⟩
    rw [p8, p7]; simp only [List.length_append, List.length_cons, List.length_nil, popSlots_length]; omega

theorem compileArgs_ok : ∀ (args : Args) (ctx : Ctx) (n dep F : Nat) (ρ : Env) (bp : UInt64) (x : X),
    args.wf c → Seg c x.pc (compileArgs ctx n dep args) → Inv ctx n F ρ bp x → n + args.lets ≤ F →
    Room args.need (x.reg .rsp) →
    Reaches c (PostA c (args.eval ρ x.st) (compileArgs ctx n dep args).length n F bp x) x
  | .nil, ctx, n, dep, F, ρ, bp, x, _, _, hi, _, _ => by
    refine .done ?_
    show PostA c (.ok [] x.st) _ _ _ _ _ _
    exact ⟨by simp [compileArgs], rfl, hi.rbp, by simp, fun i hi => by simp at hi, Keep.refl _⟩
  | .cons e r, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compileArgs] at hseg ⊢
    obtain ⟨h12, h3⟩ := hseg.append
    obtain ⟨h1, h2⟩ := h12.append
    simp only [Args.lets, Args.need, Args.wf] at hF hneed hwf
    refine (compile_ok e ctx n dep F ρ bp x hwf.1 h1 hi (by omega) (by omega)).trans fun y1 hp1 => ?_
    cases he : e.eval ρ x.st with
    | error => err_out hp1 [he]
    | ok ve s1 =>
    simp only [Post, he] at hp1
    obtain ⟨p1, st1, rax1, rbp1, rsp1, k1⟩ := hp1
    have hx8 : 8 ≤ (x.reg .rsp).toNat := by omega
    have hc2 := (h2.cons).1
    rw [← p1] at hc2
    refine r_push hc2 (by decide) (by rw [rsp1]; exact stk_sub8 (room_top hneed) (by omega)) ?_
    generalize hy2 : ({ y1 with pc := y1.pc + 1, reg := upd y1.reg .rsp (y1.reg .rsp - 8), stk := updS y1.stk (y1.reg .rsp - 8) (y1.reg .rax) } : X) = y2
    have rsp2 : y2.reg .rsp = x.reg .rsp - 8 := by rw [← hy2]; simp [upd, rsp1]
    have rsp2n : (y2.reg .rsp).toNat = (x.reg .rsp).toNat - 8 := by rw [rsp2, rsp8_toNat hx8]
    have k12 : Keep n F bp x y2 := fun a' ha' hs => by
      rw [← hy2]; simp only [updS]
      rw [if_neg (ne_of_toNat (by rw [rsp1, rsp8_toNat hx8]; omega))]
      exact k1 a' ha' hs
    have hi2 : Inv ctx n F ρ bp y2 := hi.keep k12 (by rw [← hy2]; simp [upd, rbp1]) (by omega)
    have hpc2 : y2.pc = x.pc + (compile ctx n dep e ++ [Instr.push .rax]).length := by
      rw [← hy2]; simp [p1, Nat.add_assoc]
    rw [← hpc2] at h3
    have hst2 : y2.st = s1 := by rw [← hy2]; exact st1
    refine (compileArgs_ok r ctx n (dep + 1) F ρ bp y2 hwf.2 h3 hi2 (by omega) (by omega)).trans
      fun y3 hp3 => ?_
    rw [hst2] at hp3
    have e1 : (Args.cons e r).eval ρ x.st = (do let vs ← r.eval ρ; pure (ve :: vs)) s1 := by
      simp only [Args.eval]; rw [eval_bind he]
    rw [e1]
    cases hr : r.eval ρ s1 with
    | error => err_out hp3 [hr, he]
    | ok vs s2 =>
    simp only [PostA, hr] at hp3
    obtain ⟨p3, st3, rbp3, rsp3, stk3, k3⟩ := hp3
    rw [eval_bind hr]
    refine .done ?_
    show PostA c (EStateM.Result.ok (ve :: vs) s2) _ _ _ _ _ _
    have hv : y3.stk (y2.reg .rsp) = ve := by
      rw [k3 _ (Nat.le_refl _) fun k hk hkF => ne_of_toNat ?_]
      · rw [← hy2]; simp [updS, upd, rsp1, rax1]
      · rw [slot_toNat (by have := hi.geom; omega), rsp2n]; have := hi.geom; omega
    refine ⟨?_, st3, rbp3, ?_, fun i hi' => ?_, k12.trans k3 (by omega)⟩
    · rw [p3, hpc2]; simp; omega
    · rw [rsp3, rsp2, List.length_cons, show 8 * (vs.length + 1) = 8 * vs.length + 8 by omega,
        UInt64.ofNat_add]; grind
    · cases i with
      | zero => simpa [← rsp2] using hv
      | succ j =>
        have := stk3 j (by simp at hi'; omega)
        rw [rsp2] at this
        rw [show 8 * (j + 1 + 1) = 8 * (j + 1) + 8 by omega, UInt64.ofNat_add,
          show x.reg .rsp - (UInt64.ofNat (8 * (j + 1)) + UInt64.ofNat 8) =
            x.reg .rsp - 8 - UInt64.ofNat (8 * (j + 1)) by grind]
        simpa using this
theorem compileArgSlots_ok : ∀ (args : Args) (ctx : Ctx) (n dep F : Nat) (ρ : Env) (bp : UInt64) (x : X),
    args.wf c → Seg c x.pc (compileArgSlots ctx n dep args) → Inv ctx n F ρ bp x →
    n + args.length + args.lets ≤ F → Room args.need (x.reg .rsp) →
    Reaches c (PostS c (args.eval ρ x.st) (compileArgSlots ctx n dep args).length n F bp x) x
  | .nil, ctx, n, dep, F, ρ, bp, x, _, _, hi, _, _ => by
    refine .done ?_
    show PostS c (.ok [] x.st) _ _ _ _ _ _
    exact ⟨by simp [compileArgSlots], rfl, hi.rbp, rfl, fun j h => by simp at h, Keep.refl _⟩
  | .cons e r, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compileArgSlots] at hseg ⊢
    obtain ⟨h12, h3⟩ := hseg.append
    obtain ⟨h1, h2⟩ := h12.append
    simp only [Args.lets, Args.need, Args.wf, Args.length] at hF hneed hwf
    have hgeom := hi.geom
    have hnF := hi.nF
    refine (compile_ok e ctx n dep F ρ bp x hwf.1 h1 hi (by omega) (by omega)).trans fun y1 hp1 => ?_
    cases he : e.eval ρ x.st with
    | error => err_out hp1 [he]
    | ok ve s1 =>
    simp only [Post, he] at hp1
    obtain ⟨p1, st1, rax1, rbp1, rsp1, k1⟩ := hp1
    refine r_storeSlot (h2.at (pc' := y1.pc) (by omega)).cons.1 rbp1 (hi.slot_stk (by omega) (by omega)) fun y2 p2 r2 t2 k2 => ?_
    have rsp2 : y2.reg .rsp = x.reg .rsp := by rw [r2, rsp1]
    have k12 : Keep n F bp x y2 := fun a ha hs => by
      rw [k2, if_neg (hs _ (by omega) (by omega))]; exact k1 a ha hs
    have hi2 : Inv ctx (n + 1) F ρ bp y2 :=
      (hi.keep k12 (by rw [r2, rbp1]) (Nat.le_of_eq (by rw [rsp2]))).mono (by omega) (by omega)
    refine (compileArgSlots_ok r ctx (n + 1) dep F ρ bp y2 hwf.2
      (h3.at (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)) hi2
      (by omega) (by rw [rsp2]; omega)).trans fun y3 hp3 => ?_
    rw [t2, st1] at hp3
    have e1 : (Args.cons e r).eval ρ x.st = (do let vs ← r.eval ρ; pure (ve :: vs)) s1 := by
      simp only [Args.eval]; rw [eval_bind he]
    rw [e1]
    cases hr : r.eval ρ s1 with
    | error => err_out hp3 [hr, he]
    | ok vs s2 =>
    simp only [PostS, hr] at hp3
    obtain ⟨p3, st3, rbp3, rsp3, v3, k3⟩ := hp3
    rw [eval_bind hr]
    refine .done ?_
    show PostS c (EStateM.Result.ok (ve :: vs) s2) _ _ _ _ _ _
    refine ⟨?_, st3, rbp3, by rw [rsp3, rsp2], fun j hj => ?_, k12.trans k3.succ (Nat.le_of_eq (by rw [rsp2]))⟩
    · rw [p3, p2, p1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · cases j with
      | zero =>
        rw [k3 _ (by rw [rsp2, slot_toNat (by omega)]; omega) (fun j hj hjF => ne_of_toNat (by
          rw [slot_toNat (by omega), slot_toNat (by omega)]; omega)), k2, if_pos rfl, rax1]
        rfl
      | succ j =>
        have := v3 j (by simp only [List.length_cons] at hj; omega)
        rw [show n + 1 + (j + 1) = n + 1 + 1 + j by omega, this]; rfl
theorem compileCond_ok : ∀ (cnd : Cond) (ctx : Ctx) (n dep F : Nat) (ρ : Env) (bp : UInt64) (x : X),
    cnd.wf c → Seg c x.pc (compileCond ctx n dep cnd) → Inv ctx n F ρ bp x → n + cnd.lets ≤ F →
    Room cnd.need (x.reg .rsp) →
    Reaches c (PostC c (cnd.eval ρ x.st) (compileCond ctx n dep cnd).length n F bp x) x
  | .cmp op a b, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compileCond] at hseg ⊢
    obtain ⟨h123, h4⟩ := hseg.append
    obtain ⟨h12, h3⟩ := h123.append
    obtain ⟨h1, h2⟩ := h12.append
    simp only [Cond.lets, Cond.need, Cond.wf] at hF hneed hwf
    refine (compile_ok a ctx n dep F ρ bp x hwf.1 h1 hi (by omega) (by omega)).trans fun y1 hp1 => ?_
    cases ha : a.eval ρ x.st with
    | error => err_out hp1 [ha]
    | ok va s1 =>
    simp only [Post, ha] at hp1
    obtain ⟨p1, st1, rax1, rbp1, rsp1, k1⟩ := hp1
    have hx8 : 8 ≤ (x.reg .rsp).toNat := by omega
    have hc2 := (h2.cons).1
    rw [← p1] at hc2
    have hs8 : InStk (x.reg .rsp - 8) := stk_sub8 (room_top hneed) (by omega)
    refine r_push hc2 (by decide) (by rw [rsp1]; exact hs8) ?_
    generalize hy2 : ({ y1 with pc := y1.pc + 1, reg := upd y1.reg .rsp (y1.reg .rsp - 8), stk := updS y1.stk (y1.reg .rsp - 8) (y1.reg .rax) } : X) = y2
    have rsp2 : y2.reg .rsp = x.reg .rsp - 8 := by rw [← hy2]; simp [upd, rsp1]
    have rsp2n : (y2.reg .rsp).toNat = (x.reg .rsp).toNat - 8 := by rw [rsp2, rsp8_toNat hx8]
    have k12 : Keep n F bp x y2 := fun a' ha' hs => by
      rw [← hy2]; simp only [updS]
      rw [if_neg (ne_of_toNat (by rw [rsp1, rsp8_toNat hx8]; omega))]
      exact k1 a' ha' hs
    have hi2 : Inv ctx n F ρ bp y2 := hi.keep k12 (by rw [← hy2]; simp [upd, rbp1]) (by omega)
    have hpc2 : y2.pc = x.pc + (compile ctx n dep a ++ [Instr.push .rax]).length := by
      rw [← hy2]; simp [p1, Nat.add_assoc]
    rw [← hpc2] at h3
    have hst2 : y2.st = s1 := by rw [← hy2]; exact st1
    refine (compile_ok b ctx n (dep + 1) F ρ bp y2 hwf.2 h3 hi2 (by omega) (by omega)).trans
      fun y3 hp3 => ?_
    rw [hst2] at hp3
    cases hb : b.eval ρ s1 with
    | error => err_out hp3 [hb, ha]
    | ok vb s2 =>
    simp only [Post, hb] at hp3
    obtain ⟨p3, st3, rax3, rbp3, rsp3, k3⟩ := hp3
    have hpc3 : y3.pc = x.pc + (compile ctx n dep a ++ [Instr.push .rax] ++ compile ctx n (dep + 1) b).length := by
      rw [p3, hpc2]; simp; omega
    rw [← hpc3] at h4
    obtain ⟨hc4, h4⟩ := h4.cons
    obtain ⟨hc5, h4⟩ := h4.cons
    obtain ⟨hc6, h4⟩ := h4.cons
    obtain ⟨hc7, -⟩ := h4.cons
    have hva : y3.stk (y3.reg .rsp) = va := by
      rw [rsp3, k3 _ (Nat.le_refl _) fun k hk hkF => ne_of_toNat ?_]
      · rw [← hy2]; simp [updS, upd, rsp1, rax1]
      · rw [slot_toNat (by have := hi.geom; omega), rsp2n]; have := hi.geom; omega
    refine r_mov hc4 (r_pop hc5 (by decide) (by simp only [upd, reduceCtorEq, ↓reduceIte]; rw [rsp3, rsp2]; exact hs8) (r_cmp hc6 (r_setcc hc7 (.done ?_))))
    have e : (Cond.cmp op a b).eval ρ x.st = .ok (op.eval va vb) s2 := by
      simp only [Cond.eval]; rw [eval_bind ha, eval_bind hb]; rfl
    rw [e]
    refine ⟨?_, st3, ?_, ?_, ?_, k12.trans k3 (by omega)⟩
    · simp only [hpc3, List.length_append, List.length_cons, List.length_nil]; omega
    · simp only [upd, ↓reduceIte, reduceCtorEq, hva, rax3]; rw [flags_cmp]
    · simp [upd, rbp3]
    · simp only [upd, ↓reduceIte, reduceCtorEq, rsp3, rsp2]; grind
  | .not cnd, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compileCond] at hseg ⊢
    obtain ⟨h1, h2⟩ := hseg.append
    simp only [Cond.lets, Cond.need, Cond.wf] at hF hneed hwf
    refine (compileCond_ok cnd ctx n dep F ρ bp x hwf h1 hi hF hneed).trans fun y1 hp1 => ?_
    cases hc : cnd.eval ρ x.st with
    | error => err_out hp1 [hc]
    | ok bc s1 =>
    simp only [PostC, hc] at hp1
    obtain ⟨p1, st1, rax1, rbp1, rsp1, k1⟩ := hp1
    rw [← p1] at h2
    refine r_xor1 (h2.cons).1 fun zf cf => .done ?_
    have e : (Cond.not cnd).eval ρ x.st = .ok (!bc) s1 := by
      simp only [Cond.eval]; rw [eval_bind hc]; rfl
    rw [e]
    refine ⟨by simp [p1]; omega, st1, by simp [upd, rax1, xor1_val], by simp [upd, rbp1],
      by simp [upd, rsp1], k1⟩
  | .and a b, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compileCond] at hseg ⊢
    obtain ⟨h12, h3⟩ := hseg.append
    obtain ⟨h1, h2⟩ := h12.append
    simp only [Cond.lets, Cond.need, Cond.wf] at hF hneed hwf
    refine (compileCond_ok a ctx n dep F ρ bp x hwf.1 h1 hi (by omega) (by omega)).trans fun y1 hp1 => ?_
    cases ha : a.eval ρ x.st with
    | error => err_out hp1 [ha]
    | ok ba s1 =>
    simp only [PostC, ha] at hp1
    obtain ⟨p1, st1, rax1, rbp1, rsp1, k1⟩ := hp1
    rw [← p1] at h2
    obtain ⟨hct, h2⟩ := h2.cons
    obtain ⟨hcj, -⟩ := h2.cons
    have hi1 := hi.keep k1 rbp1 (Nat.le_of_eq (by rw [rsp1]))
    have e1 : (Cond.and a b).eval ρ x.st = (if ba then b.eval ρ else pure false) s1 := by
      simp only [Cond.eval]; rw [eval_bind ha]
    rw [e1]
    refine r_test hct (r_jz hcj (fun hz => ?_) (fun hz => ?_))
    · have hba : ba = false := by simpa [rax1, test_val] using hz
      subst hba
      refine .done ⟨?_, st1, by simp [rax1], rbp1, rsp1, k1⟩
      simp only [jumpTo_fwd, p1, List.length_append, List.length_cons, List.length_nil]; omega
    · have hba : ba = true := by simpa [rax1, test_val] using hz
      subst hba
      simp only [↓reduceIte]
      generalize hz : ({ pc := y1.pc + 1 + 1, reg := y1.reg, zf := (y1.reg .rax &&& 0xffffffff) == 0, cf := false, stk := y1.stk, st := y1.st } : X) = z
      have zpc : z.pc = x.pc + (compileCond ctx n dep a ++ [Instr.test, .jz (compileCond ctx n dep b).length]).length := by
        rw [← hz]; simp [p1]; omega
      rw [← zpc] at h3
      have hiz : Inv ctx n F ρ bp z := hi1.congr (by rw [← hz]) (by rw [← hz])
      have hrz : z.reg = y1.reg := by rw [← hz]
      have hsz : z.st = s1 := by rw [← hz, st1]
      refine (compileCond_ok b ctx n dep F ρ bp z hwf.2 h3 hiz (by omega)
        (by rw [hrz, rsp1]; omega)).trans fun y3 hp3 => ?_
      rw [hsz] at hp3
      cases hb : b.eval ρ s1 with
      | error => err_out hp3 [hb, ha]
      | ok bb s2 =>
      simp only [PostC, hb] at hp3
      obtain ⟨p3, st3, rax3, rbp3, rsp3, k3⟩ := hp3
      refine .done ⟨?_, st3, rax3, rbp3, by rw [rsp3, hrz, rsp1], ?_⟩
      · rw [p3, zpc]; simp; omega
      · have hsz' : z.stk = y1.stk := by rw [← hz]
        exact k1.trans (fun a' ha' hs => by rw [← hsz']; exact k3 a' (by rw [hrz]; exact ha') hs)
          (Nat.le_of_eq (by rw [rsp1]))
  | .or a b, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compileCond] at hseg ⊢
    obtain ⟨h12, h3⟩ := hseg.append
    obtain ⟨h1, h2⟩ := h12.append
    simp only [Cond.lets, Cond.need, Cond.wf] at hF hneed hwf
    refine (compileCond_ok a ctx n dep F ρ bp x hwf.1 h1 hi (by omega) (by omega)).trans fun y1 hp1 => ?_
    cases ha : a.eval ρ x.st with
    | error => err_out hp1 [ha]
    | ok ba s1 =>
    simp only [PostC, ha] at hp1
    obtain ⟨p1, st1, rax1, rbp1, rsp1, k1⟩ := hp1
    rw [← p1] at h2
    obtain ⟨hct, h2⟩ := h2.cons
    obtain ⟨hcj, -⟩ := h2.cons
    have hi1 := hi.keep k1 rbp1 (Nat.le_of_eq (by rw [rsp1]))
    have e1 : (Cond.or a b).eval ρ x.st = (if ba then pure true else b.eval ρ) s1 := by
      simp only [Cond.eval]; rw [eval_bind ha]
    rw [e1]
    refine r_test hct (r_jnz hcj (fun hz => ?_) (fun hz => ?_))
    · have hba : ba = true := by simpa [rax1, test_val] using hz
      subst hba
      refine .done ⟨?_, st1, by simp [rax1], rbp1, rsp1, k1⟩
      simp only [jumpTo_fwd, p1, List.length_append, List.length_cons, List.length_nil]; omega
    · have hba : ba = false := by simpa [rax1, test_val] using hz
      subst hba
      simp only [Bool.false_eq_true, ↓reduceIte]
      generalize hz : ({ pc := y1.pc + 1 + 1, reg := y1.reg, zf := (y1.reg .rax &&& 0xffffffff) == 0, cf := false, stk := y1.stk, st := y1.st } : X) = z
      have zpc : z.pc = x.pc + (compileCond ctx n dep a ++ [Instr.test, .jnz (compileCond ctx n dep b).length]).length := by
        rw [← hz]; simp [p1]; omega
      rw [← zpc] at h3
      have hiz : Inv ctx n F ρ bp z := hi1.congr (by rw [← hz]) (by rw [← hz])
      have hrz : z.reg = y1.reg := by rw [← hz]
      have hsz : z.st = s1 := by rw [← hz, st1]
      refine (compileCond_ok b ctx n dep F ρ bp z hwf.2 h3 hiz (by omega)
        (by rw [hrz, rsp1]; omega)).trans fun y3 hp3 => ?_
      rw [hsz] at hp3
      cases hb : b.eval ρ s1 with
      | error => err_out hp3 [hb, ha]
      | ok bb s2 =>
      simp only [PostC, hb] at hp3
      obtain ⟨p3, st3, rax3, rbp3, rsp3, k3⟩ := hp3
      refine .done ⟨?_, st3, rax3, rbp3, by rw [rsp3, hrz, rsp1], ?_⟩
      · rw [p3, zpc]; simp; omega
      · have hsz' : z.stk = y1.stk := by rw [← hz]
        exact k1.trans (fun a' ha' hs => by rw [← hsz']; exact k3 a' (by rw [hrz]; exact ha') hs)
          (Nat.le_of_eq (by rw [rsp1]))
theorem compileStep_ok : ∀ (stp : FStep) (m : Nat) (ctx : Ctx) (n dep F : Nat) (ρ : Env) (bp : UInt64) (x : X),
    stp.wf c m → Seg c x.pc (compileStep ctx n dep stp) → Inv ctx n F ρ bp x → n + stp.lets ≤ F →
    Room stp.need (x.reg .rsp) →
    Reaches c (PostA c (stp.eval ρ x.st) (compileStep ctx n dep stp).length n F bp x) x
  | .next args, m, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compileStep, FStep.eval, FStep.lets, FStep.need, FStep.wf] at hseg hF hneed hwf ⊢
    exact compileArgs_ok args ctx n dep F ρ bp x hwf.2 hseg hi hF hneed
  | .seq e s, m, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compileStep] at hseg ⊢
    obtain ⟨h1, h2⟩ := hseg.append
    simp only [FStep.lets, FStep.need, FStep.wf] at hF hneed hwf
    refine (compile_ok e ctx n dep F ρ bp x hwf.1 h1 hi (by omega) (by omega)).trans fun y1 hp1 => ?_
    cases he : e.eval ρ x.st with
    | error => err_out hp1 [he]
    | ok ve s1 =>
    simp only [Post, he] at hp1
    obtain ⟨p1, st1, rax1, rbp1, rsp1, k1⟩ := hp1
    rw [← p1] at h2
    have hi1 := hi.keep k1 rbp1 (Nat.le_of_eq (by rw [rsp1]))
    refine (compileStep_ok s m ctx n dep F ρ bp y1 hwf.2 h2 hi1 (by omega)
      (by rw [rsp1]; omega)).trans fun y3 hp3 => ?_
    have e1 : (FStep.seq e s).eval ρ x.st = s.eval ρ s1 := by
      simp only [FStep.eval]; rw [eval_bind he]
    rw [e1]; rw [st1] at hp3
    cases hs : s.eval ρ s1 with
    | error => err_out hp3 [hs, he]
    | ok vs s2 =>
    simp only [PostA, hs] at hp3
    obtain ⟨p3, st3, rbp3, rsp3, stk3, k3⟩ := hp3
    refine .done ⟨?_, st3, rbp3, by rw [rsp3, rsp1], fun i hi' => by rw [← rsp1]; exact stk3 i hi',
      k1.trans k3 (Nat.le_of_eq (by rw [rsp1]))⟩
    rw [p3, p1]; simp; omega
  | .letS v e s, m, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compileStep] at hseg ⊢
    obtain ⟨h12, h3⟩ := hseg.append
    obtain ⟨h1, h2⟩ := h12.append
    simp only [FStep.lets, FStep.need, FStep.wf] at hF hneed hwf
    have hgeom := hi.geom
    refine (compile_ok e ctx n dep F ρ bp x hwf.1 h1 hi (by omega) (by omega)).trans fun y1 hp1 => ?_
    cases he : e.eval ρ x.st with
    | error => err_out hp1 [he]
    | ok ve s1 =>
    simp only [Post, he] at hp1
    obtain ⟨p1, st1, rax1, rbp1, rsp1, k1⟩ := hp1
    rw [← p1] at h2
    refine r_storeSlot (h2.cons).1 rbp1 (hi.slot_stk (by omega) (by omega)) fun y2 p2 r2 s2 k2 => ?_
    have k12 : Keep n F bp x y2 := fun a ha hs => by
      rw [k2, if_neg (hs _ (by omega) (by omega))]; exact k1 a ha hs
    have rsp2 : y2.reg .rsp = x.reg .rsp := by rw [r2, rsp1]
    have hi2 : Inv ((v, n + 1) :: ctx) (n + 1) F (ρ.set v ve) bp y2 :=
      ((hi.keep k12 (by rw [r2, rbp1]) (Nat.le_of_eq (by rw [rsp2]))).mono (by omega) (by omega)).bind
        (by omega) (Nat.le_refl _) (by rw [k2, if_pos rfl, rax1])
    have hpc2 : y2.pc = x.pc + (compile ctx n dep e ++ [Instr.store (slotDisp (n + 1)) .rax]).length := by
      rw [p2, p1]; simp [Nat.add_assoc]
    rw [← hpc2] at h3
    refine (compileStep_ok s m ((v, n + 1) :: ctx) (n + 1) dep F (ρ.set v ve) bp y2 hwf.2 h3 hi2
      (by omega) (by rw [rsp2]; omega)).trans fun y3 hp3 => ?_
    rw [s2, st1] at hp3
    have e1 : (FStep.letS v e s).eval ρ x.st = s.eval (ρ.set v ve) s1 := by
      simp only [FStep.eval]; rw [eval_bind he]
    rw [e1]
    cases hs : s.eval (ρ.set v ve) s1 with
    | error => err_out hp3 [hs, he]
    | ok vs s3 =>
    simp only [PostA, hs] at hp3
    obtain ⟨p3, st3, rbp3, rsp3, stk3, k3⟩ := hp3
    refine .done ⟨?_, st3, rbp3, by rw [rsp3, rsp2], fun i hi' => by rw [← rsp2]; exact stk3 i hi',
      k12.trans k3.succ (Nat.le_of_eq (by rw [rsp2]))⟩
    rw [p3, hpc2]; simp; omega
  | .ite cnd a b, m, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compileStep] at hseg ⊢
    obtain ⟨h1234, h5⟩ := hseg.append
    obtain ⟨h123, h4⟩ := h1234.append
    obtain ⟨h12, h3⟩ := h123.append
    obtain ⟨h1, h2⟩ := h12.append
    simp only [FStep.lets, FStep.need, FStep.wf] at hF hneed hwf
    refine (compileCond_ok cnd ctx n dep F ρ bp x hwf.1 h1 hi (by omega) (by omega)).trans
      fun y1 hp1 => ?_
    cases hc : cnd.eval ρ x.st with
    | error => err_out hp1 [hc]
    | ok bc s1 =>
    simp only [PostC, hc] at hp1
    obtain ⟨p1, st1, rax1, rbp1, rsp1, k1⟩ := hp1
    rw [← p1] at h2
    obtain ⟨hct, h2⟩ := h2.cons
    obtain ⟨hcj, -⟩ := h2.cons
    have hi1 := hi.keep k1 rbp1 (Nat.le_of_eq (by rw [rsp1]))
    have e1 : (FStep.ite cnd a b).eval ρ x.st = (if bc then a.eval ρ else b.eval ρ) s1 := by
      simp only [FStep.eval]; rw [eval_bind hc]
    rw [e1]
    refine r_test hct (r_jz hcj (fun hz => ?_) (fun hz => ?_))
    · have hbc : bc = false := by simpa [rax1, test_val] using hz
      subst hbc
      simp only [Bool.false_eq_true, ↓reduceIte]
      generalize hz : ({ pc := jumpTo (y1.pc + 1) (((compileStep ctx n dep a).length : Int) + 1), reg := y1.reg, zf := (y1.reg .rax &&& 0xffffffff) == 0, cf := false, stk := y1.stk, st := y1.st } : X) = z
      have zpc : z.pc = x.pc + (compileCond ctx n dep cnd ++ [Instr.test, .jz ((compileStep ctx n dep a).length + 1)] ++
          compileStep ctx n dep a ++ [Instr.jmp (compileStep ctx n dep b).length]).length := by
        rw [← hz]; simp only [jumpTo_fwd1, p1, List.length_append, List.length_cons, List.length_nil]; omega
      rw [← zpc] at h5
      have hiz : Inv ctx n F ρ bp z := hi1.congr (by rw [← hz]) (by rw [← hz])
      have hrz : z.reg = y1.reg := by rw [← hz]
      have hsz : z.st = s1 := by rw [← hz, st1]
      refine (compileStep_ok b m ctx n dep F ρ bp z hwf.2.2 h5 hiz (by omega)
        (by rw [hrz, rsp1]; omega)).trans fun y3 hp3 => ?_
      rw [hsz] at hp3
      cases hb : b.eval ρ s1 with
      | error => err_out hp3 [hb, hc]
      | ok vb s2 =>
      simp only [PostA, hb] at hp3
      obtain ⟨p3, st3, rbp3, rsp3, stk3, k3⟩ := hp3
      have rz : z.reg .rsp = x.reg .rsp := by rw [hrz, rsp1]
      refine .done ⟨?_, st3, rbp3, by rw [rsp3, rz], fun i hi' => by rw [← rz]; exact stk3 i hi', ?_⟩
      · rw [p3, zpc]; simp; omega
      · have hsz' : z.stk = y1.stk := by rw [← hz]
        exact k1.trans (fun a' ha' hs => by rw [← hsz']; exact k3 a' (by rw [hrz]; exact ha') hs)
          (Nat.le_of_eq (by rw [rsp1]))
    · have hbc : bc = true := by simpa [rax1, test_val] using hz
      subst hbc
      simp only [↓reduceIte]
      generalize hz : ({ pc := y1.pc + 1 + 1, reg := y1.reg, zf := (y1.reg .rax &&& 0xffffffff) == 0, cf := false, stk := y1.stk, st := y1.st } : X) = z
      have zpc : z.pc = x.pc + (compileCond ctx n dep cnd ++ [Instr.test, .jz ((compileStep ctx n dep a).length + 1)]).length := by
        rw [← hz]; simp [p1]; omega
      rw [← zpc] at h3
      have hiz : Inv ctx n F ρ bp z := hi1.congr (by rw [← hz]) (by rw [← hz])
      have hrz : z.reg = y1.reg := by rw [← hz]
      have hsz : z.st = s1 := by rw [← hz, st1]
      refine (compileStep_ok a m ctx n dep F ρ bp z hwf.2.1 h3 hiz (by omega)
        (by rw [hrz, rsp1]; omega)).trans fun y3 hp3 => ?_
      rw [hsz] at hp3
      cases ha : a.eval ρ s1 with
      | error => err_out hp3 [ha, hc]
      | ok va s2 =>
      simp only [PostA, ha] at hp3
      obtain ⟨p3, st3, rbp3, rsp3, stk3, k3⟩ := hp3
      have p3' : y3.pc = x.pc + (compileCond ctx n dep cnd ++ [Instr.test, .jz ((compileStep ctx n dep a).length + 1)] ++
          compileStep ctx n dep a).length := by rw [p3, zpc]; simp; omega
      rw [← p3'] at h4
      obtain ⟨hjmp, -⟩ := h4.cons
      have rz : z.reg .rsp = x.reg .rsp := by rw [hrz, rsp1]
      refine r_jmp hjmp (.done ⟨?_, st3, rbp3, by simp only; rw [rsp3, rz],
        fun i hi' => by simp only; rw [← rz]; exact stk3 i hi', ?_⟩)
      · simp only [jumpTo_fwd, p3', List.length_append, List.length_cons, List.length_nil]; omega
      · have hsz' : z.stk = y1.stk := by rw [← hz]
        exact k1.trans (fun a' ha' hs => by rw [← hsz']; exact k3 a' (by rw [hrz]; exact ha') hs)
          (Nat.le_of_eq (by rw [rsp1]))
  | .foldS v lo hiE xs inits stp rest, mo, ctx, n, dep, F, ρ, bp, x, hwf, hseg, hi, hF, hneed => by
    simp only [compileStep] at hseg ⊢
    simp only [FStep.lets, FStep.need, FStep.wf] at hF hneed hwf
    obtain ⟨wlo, whi, wlen, winits, wstp, wrest⟩ := hwf
    generalize hm : xs.length = m at hseg hF wlen wstp ⊢
    generalize hSd : compileStep (bindCtx xs (n + 1) ((v, n + m + 1) :: ctx)) (n + m + 2) dep stp = Sd at hseg ⊢
    obtain ⟨g10, s11⟩ := hseg.append
    obtain ⟨g9, s10⟩ := g10.append
    obtain ⟨g8, s9⟩ := g9.append
    obtain ⟨g7, s8⟩ := g8.append
    obtain ⟨g6, s7⟩ := g7.append
    obtain ⟨g5, s6⟩ := g6.append
    obtain ⟨g4, s5⟩ := g5.append
    obtain ⟨g3, s4⟩ := g4.append
    obtain ⟨g2, s3⟩ := g3.append
    obtain ⟨s1, s2⟩ := g2.append
    have hgeom := hi.geom
    have hnF := hi.nF
    have sne : ∀ j k, j ≤ F → k ≤ F → j ≠ k → slotAddr bp j ≠ slotAddr bp k := fun j k hj hk hjk =>
      ne_of_toNat (by rw [slot_toNat (by omega), slot_toNat (by omega)]; omega)
    have slot_ge : ∀ j, j ≤ F → (x.reg .rsp).toNat ≤ (slotAddr bp j).toNat := fun j hj => by
      rw [slot_toNat (by omega)]; omega
    have m8 : Room m (x.reg .rsp) := by have := inits.length_le_need; omega
    -- the start, into the index slot n+m+1
    refine (compile_ok lo ctx n dep F ρ bp x wlo s1 hi (by omega) (by omega)).trans fun y1 hp1 => ?_
    cases ha : lo.eval ρ x.st with
    | error => err_out hp1 [ha]
    | ok va s1' =>
    simp only [Post, ha] at hp1
    obtain ⟨p1, st1, rax1, rbp1, rsp1, k1⟩ := hp1
    refine r_storeSlot (s2.at (pc' := y1.pc) (by omega)).cons.1 rbp1 (hi.slot_stk (by omega) (by omega))
      fun y2 p2 r2 t2 k2 => ?_
    have rsp2 : y2.reg .rsp = x.reg .rsp := by rw [r2, rsp1]
    have rbp2 : y2.reg .rbp = bp := by rw [r2, rbp1]
    have k12 : Keep n F bp x y2 := fun a ha hs => by
      rw [k2, if_neg (hs _ (by omega) (by omega))]; exact k1 a ha hs
    have hi2 : Inv ctx (n + m + 1) F ρ bp y2 :=
      (hi.keep k12 rbp2 (Nat.le_of_eq (by rw [rsp2]))).mono (by omega) (by omega)
    -- the bound, into slot n+m+2
    refine (compile_ok hiE ctx (n + m + 1) dep F ρ bp y2 whi
      (s3.at (pc' := y2.pc) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)) hi2
      (by omega) (by rw [rsp2]; omega)).trans fun y3 hp3 => ?_
    rw [t2, st1] at hp3
    cases hb : hiE.eval ρ s1' with
    | error => err_out hp3 [hb, ha]
    | ok vb s2' =>
    simp only [Post, hb] at hp3
    obtain ⟨p3, st3, rax3, rbp3, rsp3, k3⟩ := hp3
    refine r_storeSlot (s4.at (pc' := y3.pc) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)).cons.1
      rbp3 (hi.slot_stk (by omega) (by omega)) fun y4 p4 r4 t4 k4 => ?_
    have rsp4 : y4.reg .rsp = x.reg .rsp := by rw [r4, rsp3, rsp2]
    have rbp4 : y4.reg .rbp = bp := by rw [r4, rbp3]
    have k24 : Keep (n + m + 1) F bp y2 y4 := fun a ha hs => by
      rw [k4, if_neg (hs _ (by omega) (by omega))]; exact k3 a ha hs
    have k14 : Keep n F bp x y4 := k12.trans (k24.le (by omega)) (Nat.le_of_eq (by rw [rsp2]))
    have idx4 : y4.stk (slotAddr bp (n + m + 1)) = va := by
      rw [k4, if_neg (sne _ _ (by omega) (by omega) (by omega)),
        k3 _ (by rw [rsp2]; exact slot_ge _ (by omega)) (fun j hj hjF => sne _ _ (by omega) hjF (by omega)),
        k2, if_pos rfl, rax1]
    have bnd4 : y4.stk (slotAddr bp (n + m + 2)) = vb := by rw [k4, if_pos rfl, rax3]
    have hi4 : Inv ctx (n + m + 2) F ρ bp y4 :=
      (hi.keep k14 rbp4 (Nat.le_of_eq (by rw [rsp4]))).mono (by omega) (by omega)
    -- the initial values, pushed, then popped into slots n+1..n+m
    refine (compileArgs_ok inits ctx (n + m + 2) dep F ρ bp y4 winits
      (s5.at (pc' := y4.pc) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)) hi4
      (by omega) (by rw [rsp4]; omega)).trans fun y5 hp5 => ?_
    rw [t4, st3] at hp5
    cases hin : inits.eval ρ s2' with
    | error => err_out hp5 [hin, ha, hb]
    | ok vs0 s3' =>
    simp only [PostA, hin] at hp5
    obtain ⟨p5, st5, rbp5, rsp5, stk5, k5⟩ := hp5
    have len0 : vs0.length = m := by rw [args_eval_length ρ inits _ _ _ hin, wlen]
    refine popSlots_ok vs0 (x.reg .rsp) bp n m y5
      (s6.at (pc' := y5.pc) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega))
      (by rw [rsp5, rsp4, len0]) rbp5 (by omega) (by omega) (room_top m8) (fun j hj => hi.slot_stk (by omega) (by omega))
      (fun j hj => by rw [← rsp4]; exact stk5 j (by omega)) fun y6 p6 r6 b6 t6 v6 f6 => ?_
    have k16 : Keep n F bp x y6 := fun a ha hs => by
      rw [f6 a (fun j hj => hs _ (by omega) (by omega)),
        k5 a (by rw [rsp4]; exact ha) (fun j hj hjF => hs j (by omega) hjF)]
      exact k14 a ha hs
    have idx6 : y6.stk (slotAddr bp (n + m + 1)) = va := by
      rw [f6 _ (fun j hj => sne _ _ (by omega) (by omega) (by omega)),
        k5 _ (by rw [rsp4]; exact slot_ge _ (by omega)) (fun j hj hjF => sne _ _ (by omega) hjF (by omega)), idx4]
    have bnd6 : y6.stk (slotAddr bp (n + m + 2)) = vb := by
      rw [f6 _ (fun j hj => sne _ _ (by omega) (by omega) (by omega)),
        k5 _ (by rw [rsp4]; exact slot_ge _ (by omega)) (fun j hj hjF => sne _ _ (by omega) hjF (by omega)), bnd4]
    -- the loop
    obtain ⟨T, hT⟩ : ∃ T, T = y6.pc := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g : UInt64 → List UInt64 → M (List UInt64),
      g = (fun i vs => stp.eval ((ρ.set v i).setMany xs vs)) := ⟨_, rfl⟩
    have loop : ∀ (k : Nat) (y : X) (i : UInt64) (vs : List UInt64) (s : St),
        k = vb.toNat - i.toNat → y.st = s → y.pc = T → y.reg .rbp = bp → y.reg .rsp = x.reg .rsp →
        y.stk (slotAddr bp (n + m + 1)) = i → y.stk (slotAddr bp (n + m + 2)) = vb → vs.length = m →
        (∀ j, j < m → y.stk (slotAddr bp (n + 1 + j)) = vs.getD j 0) → Keep n F bp x y →
        Reaches c (fun z => match forFold.loop g k i vs s with
          | .ok vs' s' => z.pc = T + 3 + Sd.length + 2 * m + 2 ∧ z.st = s' ∧ z.reg .rbp = bp ∧
              z.reg .rsp = x.reg .rsp ∧ Keep n F bp x z ∧ vs'.length = m ∧
              (∀ j, j < m → z.stk (slotAddr bp (n + 1 + j)) = vs'.getD j 0)
          | .error e s' => Halted c e s' z) y := by
      intro k
      induction k with
      | zero =>
        intro y i vs s hk yst ypc yrbp yrsp yi yb ylen yv ykeep
        subst yst
        have s7y := s7.at (pc' := y.pc)
          (by simp only [List.length_append, List.length_cons, List.length_nil, popSlots_length]; omega)
        obtain ⟨c1, s7'⟩ := s7y.cons
        obtain ⟨c2, s7'⟩ := s7'.cons
        obtain ⟨c3, -⟩ := s7'.cons
        refine r_load c1 (by rw [yrbp]; exact hi.slot_stk' (by omega) (by omega)) (r_cmpMem c2 (by simp only [upd, reduceCtorEq, ↓reduceIte]; rw [yrbp]; exact hi.slot_stk' (by omega) (by omega)) (r_jae c3 (fun _ => .done ?_) (fun hcf => ?_)))
        · simp only [forFold.loop]
          refine ⟨?_, rfl, by simp [upd, yrbp], by simp [upd, yrsp], ykeep, ylen, yv⟩
          simp only [jumpTo, ypc]; omega
        · exfalso
          simp only [upd, ↓reduceIte, reduceCtorEq, yrbp, slotDisp_add, yi, yb, decide_eq_true_eq,
            UInt64.lt_iff_toNat_lt] at hcf
          omega
      | succ k ih =>
        intro y i vs s hk yst ypc yrbp yrsp yi yb ylen yv ykeep
        subst yst
        have hlt : i.toNat < vb.toNat := by omega
        have s7y := s7.at (pc' := y.pc)
          (by simp only [List.length_append, List.length_cons, List.length_nil, popSlots_length]; omega)
        obtain ⟨c1, s7'⟩ := s7y.cons
        obtain ⟨c2, s7'⟩ := s7'.cons
        obtain ⟨c3, -⟩ := s7'.cons
        refine r_load c1 (by rw [yrbp]; exact hi.slot_stk' (by omega) (by omega)) (r_cmpMem c2 (by simp only [upd, reduceCtorEq, ↓reduceIte]; rw [yrbp]; exact hi.slot_stk' (by omega) (by omega)) (r_jae c3 (fun hcf => ?_) (fun _ => ?_)))
        · exfalso
          simp only [upd, ↓reduceIte, reduceCtorEq, yrbp, slotDisp_add, yi, yb, decide_eq_false_iff_not,
            UInt64.lt_iff_toNat_lt] at hcf
          omega
        -- the step, with the index and the carried values bound
        generalize hz : ({ pc := y.pc + 1 + 1 + 1, reg := upd y.reg .rax (y.stk (y.reg .rbp + slotDisp (n + m + 1))), zf := _, cf := _, stk := y.stk, st := y.st } : X) = z
        have zpc : z.pc = T + 3 := by rw [← hz, ypc]
        have zrbp : z.reg .rbp = bp := by rw [← hz]; simp [upd, yrbp]
        have zrsp : z.reg .rsp = x.reg .rsp := by rw [← hz]; simp [upd, yrsp]
        have zstk : z.stk = y.stk := by rw [← hz]
        have zst : z.st = y.st := by rw [← hz]
        have hiy : Inv ctx n F ρ bp z :=
          hi.keep (fun a ha hs => by rw [zstk]; exact ykeep a ha hs) zrbp (Nat.le_of_eq (by rw [zrsp]))
        have hiz : Inv (bindCtx xs (n + 1) ((v, n + m + 1) :: ctx)) (n + m + 2) F
            ((ρ.set v i).setMany xs vs) bp z :=
          Inv.bindMany xs _ (n + m + 2) n _ vs
            ((hiy.mono (by omega) (by omega)).bind (by omega) (by omega) (by rw [zstk, yi]))
            (by omega) (fun j hj => by rw [zstk]; exact yv j (by omega))
        have s8z : Seg c z.pc (compileStep (bindCtx xs (n + 1) ((v, n + m + 1) :: ctx)) (n + m + 2) dep stp) := by
          rw [hSd]
          exact s8.at (pc' := z.pc) (by simp only [List.length_append, List.length_cons, List.length_nil, popSlots_length]; omega)
        refine (compileStep_ok stp m _ (n + m + 2) dep F _ bp z wstp s8z hiz (by omega)
          (by rw [zrsp]; omega)).trans fun y3 hq3 => ?_
        rw [zst, hSd] at hq3
        cases hst : stp.eval ((ρ.set v i).setMany xs vs) y.st with
        | error e s'' =>
          simp only [PostA, hst] at hq3
          refine .done ?_
          have : forFold.loop g (k + 1) i vs y.st = .error e s'' := by
            simp only [forFold.loop, bind_apply, hg, hst]
          simp only [this]; exact hq3
        | ok vs1 s2 =>
        simp only [PostA, hst] at hq3
        obtain ⟨q3, qt3, qb3, qr3, qs3, qk3⟩ := hq3
        have len1 : vs1.length = m := FStep.eval_length stp m _ _ _ _ wstp hst
        have e1 : forFold.loop g (k + 1) i vs y.st = forFold.loop g k (i + 1) vs1 s2 := by
          simp only [forFold.loop]; rw [eval_bind (show g i vs y.st = .ok vs1 s2 by rw [hg]; exact hst)]
        rw [e1]
        -- the new values into their slots
        refine popSlots_ok vs1 (x.reg .rsp) bp n m y3
          (s9.at (pc' := y3.pc) (by simp only [List.length_append, List.length_cons, List.length_nil, popSlots_length]; omega))
          (by rw [qr3, zrsp, len1]) qb3 (by omega) (by omega) (room_top m8) (fun j hj => hi.slot_stk (by omega) (by omega))
          (fun j hj => by rw [← zrsp]; exact qs3 j (by omega)) fun y4 q4 r4 b4 t4 v4 f4 => ?_
        have s10y := s10.at (pc' := y4.pc)
          (by simp only [List.length_append, List.length_cons, List.length_nil, popSlots_length]; omega)
        obtain ⟨c4, s10'⟩ := s10y.cons
        obtain ⟨c5, -⟩ := s10'.cons
        have fr : ∀ a, (x.reg .rsp).toNat ≤ a.toNat → (∀ j, j < m → a ≠ slotAddr bp (n + 1 + j)) →
            (∀ k, n + m + 2 < k → k ≤ F → a ≠ slotAddr bp k) → y4.stk a = y.stk a := fun a ha h1 h2 => by
          rw [f4 a h1, ← zstk]; exact qk3 a (by rw [zrsp]; exact ha) h2
        have yi4 : y4.stk (slotAddr bp (n + m + 1)) = i := by
          rw [fr _ (slot_ge _ (by omega)) (fun j hj => sne _ _ (by omega) (by omega) (by omega))
            (fun j hj hjF => sne _ _ (by omega) hjF (by omega)), yi]
        have yb4 : y4.stk (slotAddr bp (n + m + 2)) = vb := by
          rw [fr _ (slot_ge _ (by omega)) (fun j hj => sne _ _ (by omega) (by omega) (by omega))
            (fun j hj hjF => sne _ _ (by omega) hjF (by omega)), yb]
        have hi1 : (i + 1).toNat = i.toNat + 1 := by
          have := vb.toNat_lt; rw [UInt64.toNat_add, UInt64.toNat_one]
          exact Nat.mod_eq_of_lt (by omega)
        refine r_incMem c4 (by rw [b4]; exact hi.slot_stk' (by omega) (by omega)) fun zf' cf' => r_jmp c5 ?_
        refine ih _ (i + 1) vs1 s2 (by omega) (t4.trans qt3) ?_ b4 r4 ?_ ?_ len1 ?_ ?_
        · simp only [jumpTo, q4, q3, zpc]; omega
        · simp [updS, b4, slotDisp_add, yi4]
        · simp [updS, b4, slotDisp_add, sne (n + m + 2) (n + m + 1) (by omega) (by omega) (by omega), yb4]
        · intro j hj
          simp only [updS, b4, slotDisp_add, sne (n + 1 + j) (n + m + 1) (by omega) (by omega) (by omega),
            ↓reduceIte]
          exact v4 j hj
        · intro a ha hs
          have hne : a ≠ slotAddr bp (n + m + 1) := hs _ (by omega) (by omega)
          simp only [updS, b4, slotDisp_add, hne, ↓reduceIte]
          rw [fr a ha (fun j hj => hs _ (by omega) (by omega)) (fun j hj hjF => hs j (by omega) hjF)]
          exact ykeep a ha hs
    refine (loop _ y6 va vs0 s3' rfl (t6.trans st5) hT.symm b6 r6 idx6 bnd6 len0 v6 k16).trans
      fun y7 hp7 => ?_
    cases hl : forFold.loop g (vb.toNat - va.toNat) va vs0 s3' with
    | error e s'' =>
      simp only [hl] at hp7
      refine .done ?_
      have : (FStep.foldS v lo hiE xs inits stp rest).eval ρ x.st = .error e s'' := by
        simp only [FStep.eval]; rw [eval_bind ha, eval_bind hb, eval_bind hin, ← hg, bind_apply]
        simp only [forFold, hl]
      rw [this]; exact hp7
    | ok vs' s4' =>
    simp only [hl] at hp7
    obtain ⟨p7, st7, rbp7, rsp7, k7, len7, v7⟩ := hp7
    -- the rest, with the carried names bound to their final values
    have hi7 : Inv (bindCtx xs (n + 1) ctx) (n + m) F (ρ.setMany xs vs') bp y7 :=
      Inv.bindMany xs ctx (n + m) n ρ vs'
        ((hi.keep k7 rbp7 (Nat.le_of_eq (by rw [rsp7]))).mono (by omega) (by omega)) (by omega)
        (fun j hj => v7 j (by omega))
    refine (compileStep_ok rest mo (bindCtx xs (n + 1) ctx) (n + m) dep F (ρ.setMany xs vs') bp y7 wrest
      (s11.at (pc' := y7.pc) (by simp only [List.length_append, List.length_cons, List.length_nil, popSlots_length]; omega))
      hi7 (by omega) (by rw [rsp7]; omega)).trans fun y8 hp8 => ?_
    rw [st7] at hp8
    have e1 : (FStep.foldS v lo hiE xs inits stp rest).eval ρ x.st = rest.eval (ρ.setMany xs vs') s4' := by
      simp only [FStep.eval]; rw [eval_bind ha, eval_bind hb, eval_bind hin, ← hg]
      rw [eval_bind (show forFold va vb vs0 g s3' = .ok vs' s4' from hl)]
    rw [e1]
    cases hr : rest.eval (ρ.setMany xs vs') s4' with
    | error => err_out hp8 [hr]
    | ok w s5' =>
    simp only [PostA, hr] at hp8
    obtain ⟨p8, st8, rbp8, rsp8, stk8, k8⟩ := hp8
    refine .done ⟨?_, st8, rbp8, by rw [rsp8, rsp7], fun i hi' => by rw [← rsp7]; exact stk8 i hi',
      k7.trans (k8.le (by omega)) (Nat.le_of_eq (by rw [rsp7]))⟩
    rw [p8, p7]; simp only [List.length_append, List.length_cons, List.length_nil, popSlots_length]; omega
end

end Snpfw.Fwl
