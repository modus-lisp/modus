import A64proof.Proofs.Instance

/-!
# The same for threads, signals and context switches

One function that sets the thread's window, installs the signal handler, starts a thread, saves its context and switches away; the
kernel's list says that something switches back to it, and it returns.  `demo2_runs` has no hypothesis left, so `Runs`'s rules for these
can all be used, one after the other, in a program that is in memory.
-/
namespace A64proof
namespace Demo2
open Mvmproof Demo

/-- The context's area, and where the new thread's number goes. -/
def area : UInt64 := 0x50001000

def body : Array Ins := #[
  .op (.li 0 (2 * fs)), .setTp,
  .signals,
  .op (.li 0 0x800000), .op (.li 1 0x60000000), .op (.li 2 0xA0004000), .clone,
  .op (.li 4 99), .setCenv 4, .op (.li 1 area),
  .saveCtx 1,                    -- 0 on the way in, 2 on the way back
  .op (.cmpImm 16 0), .br .bne 15,
  .op (.li 1 area), .restoreCtx 1,
  .op (.add 16 16 4), .ret]

def words2 [Loc] (adr : Nat → Nat) (a : Nat) : Ins → List UInt32
  | .setTp => setTpT | .signals => sigT | .clone => cloneT | .setCenv r => setCenvT r | .saveCtx q => saveCtxT q | .restoreCtx q => restoreCtxT q
  | i => words (fun _ => 0) adr 0 0 a i

def starts2 [Loc] : Nat → List Ins → List Nat
  | a, [] => [a]
  | a, i :: l => a :: starts2 (a + (words2 (fun _ => 0) 0 i).length) l

def adr : Array Nat := letI := Loc.of 1 (by decide); (starts2 prologueT.length body.toList).toArray
def code : Array UInt32 := letI := Loc.of 1 (by decide)
  (prologueT ++ (List.range body.size).flatMap fun i => words2 (adr.getD · 0) (adr.getD i 0) (body.getD i .ret)).toArray
def img : Img := { code := code, base := base, fns := #[⟨1, 0, 0, body, adr, #[]⟩] }
theorem placed : Placed img.prog img.code.toList img.base img.ent img.obj img.adr img.cch := Img.placedB_sound (by decide +kernel)

/-- x29 in the function's frame: SP at the entry less the saved registers and the locals. -/
def bp : UInt64 := 0x40100000 - 200

/-- The kernel says 1 to everything; its ninth answer is the switch back, to the `save-ctx`. -/
def back2 : Ans := { ret := 0, wr := fun _ => none, pc := UInt64.ofNat (base + 4 * (adr.getD 10 0 + ctxBack)), sp := bp, tp := fs,
                     reg := fun r => if r = 29 then bp else if r = 19 then 99 else if r = 26 then nil else 0 }
def env2 : Env := { env with kern := fun i => if i = 8 then back2 else { ret := 1, wr := fun _ => none } }

theorem env2_ok : env2.Ok := ⟨env_ok.1, env_ok.2, env_ok.3, env_ok.4, env_ok.5, env_ok.6, env_ok.7⟩

theorem noWr (i x : Nat) : (env2.kern i).wr x = none := by
  show (if i = 8 then back2 else _).wr x = none; split <;> rfl
theorem wrO {i : Nat} : ∀ x, (env2.kern i).wr x ≠ none → ∃ a, env2.O a ∧ a.toNat = x := fun x h => absurd (noWr i x) h

/-- About to run it, called from `back`. -/
def m2 : A := { m0 with pc := UInt64.ofNat base }

theorem entry : @Entry (Loc.of 1 (by decide)) env2 K0 s0 [] none m2 := by
  letI := Loc.of 1 (by decide)
  refine ⟨env2_ok, fun v p hp hk => ?_, ⟨rfl, rfl⟩, rfl, by decide, by decide, fun _ _ => rfl, fun _ _ => rfl, fun j w h => ?_, fun w h => ?_⟩
  · have : v = 19 := by simpa [K0] using hk
    subst this; cases hp; rfl
  · simp at h
  · cases h

/-- A word outside the stack, the window and the configuration is the program's. -/
theorem own {x : UInt64} (h : 0x50000000 ≤ x.toNat ∧ x.toNat < 0x60000000 ∨ x.toNat < 0x10000000 ∨ 0x10001000 ≤ x.toNat ∧ x.toNat < 0x40000000) : env2.O x := by
  refine ⟨(by show x.toNat < 0x40000000 ∨ 0x40100000 ≤ x.toNat; omega), fun h' => ?_⟩
  rcases h' with h' | h'
  · have := cfg_lt h'; omega
  · have := win_lt h'; omega

theorem lock_own (i : Nat) (h : i < 8) : env2.O (lockA + i.toUInt64) := by
  have e : (lockA + i.toUInt64).toNat = 0x10000FC0 + i := by
    rw [toNat_add, show lockA.toNat = 0x10000FC0 from rfl, show i.toUInt64.toNat = i by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega]; omega
  refine ⟨.inl (by show _ < 0x40000000; omega), fun h' => ?_⟩
  rcases h' with h' | h'
  · rcases h' with h' | h' | h'
    · rw [toNat_sub, e, show hdr.toNat = 0x10000CE0 from rfl] at h'; omega
    · rw [toNat_sub, e, show thr.toNat = 0x10000DB8 from rfl] at h'; omega
    · refine h' fun cfg hc => ?_
      rw [toNat_sub, e]
      rcases hc with rfl | rfl | rfl
      · rw [show ((0x10000000 : UInt64) + UInt64.ofNat 0xE00).toNat = 0x10000E00 from rfl]; omega
      · rw [show ((0x10000000 : UInt64) + UInt64.ofNat 0xE18).toNat = 0x10000E18 from rfl]; omega
      · rw [show ((0x10000000 : UInt64) + UInt64.ofNat 0xE40).toNat = 0x10000E40 from rfl]; omega
  · have := win_lt h'; omega

theorem area_own : env2.area area := by
  intro o ho i hi
  have e : i.toUInt64.toNat = i := by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega
  have : (area + o).toNat = 0x50001000 + o.toNat ∧ o.toNat ≤ 0x28 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide
  exact own (by rw [toNat_add, this.1, e]; omega)

/-! ## The run -/

def F : Fn := ⟨1, body.toList⟩
def Z : Nat := 0x100000

/-- An instruction that touches no memory. -/
theorem can {K : Nat → Bool} {o : Op} {s : S} (h : o.ok) (h1 : Covered o = true) (h2 : ∀ v ∈ uses o, K v = false) (h3 : Mvmproof.reads s o = []) (h4 : Mvmproof.writes s o = [])
    (h5 : InAlloc o = false) (h6 : InCheck o = false) : Can env2 K s o :=
  ⟨h, h1, h2, by simp [h3], by simp [h4], by simp [h5], by simp [h6]⟩

variable {pc : Nat} {B : Act} {K : Nat → Bool} {Q : End → Prop}

/-- From instruction `pc` on it ends in an `R` of which `Q`. -/
def Ex (pc : Nat) (B : Act) (K : Nat → Bool) (Q : End → Prop) : Prop := ∃ R, Runs env2 img.prog 0 pc Z B K R ∧ Q R

theorem fits {k : Nat} (h : B.stack = []) (hk : k < 8) : Fits F.n (B.stack.length + k) Z := by
  rw [h]; show 112 + (80 + 8 * 1) + 16 * (0 + k) + 16 ≤ 0x100000; omega

theorem ex_op {o : Op} {s' : S} (h0 : B.stack = []) (hi : F.body[pc]? = some (.op o)) (hc : Can env2 K B.s o) (hs : step B.s o = .next s')
    (h : Ex (pc + 1) { B with s := outS o B.s s' } (kAfter o K) Q) (hb : pairOf B.s.reg o = none := by rfl) : Ex pc B K Q :=
  have ⟨R, r, q⟩ := h; ⟨R, .op (F := F) rfl (fits h0 (by decide : 0 < 8)) hi hc hs (by rw [hb]; nofun) r, q⟩

theorem ex_li {d : Nat} {w : UInt64} (h0 : B.stack = []) (hi : F.body[pc]? = some (.op (.li d w))) (hd : okReg d)
    (h : Ex (pc + 1) { B with s := outS (.li d w) B.s (B.s.set d w) } (kAfter (.li d w) K) Q) : Ex pc B K Q :=
  ex_op h0 hi (can hd rfl (by simp [uses]) rfl rfl rfl rfl) rfl h

/-- It returned, with 101 in VR, having asked nine things. -/
def Done : End → Prop
  | .ret r Kr w => r.reg 16 = 101 ∧ Kr 16 = false ∧ w.length = 9
  | _ => False

theorem last (h0 : B.stack = []) (h16 : B.s.reg 16 = 2) (h4 : B.s.reg 4 = 99) (k16 : K 16 = false) (k4 : K 4 = false) (hw : B.w.length = 9) (hd : B.hd = B.hd0) :
    Ex 15 B K Done := by
  refine ex_op h0 rfl (can (o := .add 16 16 4) (show okReg 16 ∧ okReg 16 ∧ okReg 4 by decide) rfl (by simp [uses, k16, k4]) rfl rfl rfl rfl) rfl ?_
  refine ⟨_, .ret (F := F) rfl (fits h0 (by decide : 0 < 8)) rfl hd, ?_, ?_, hw⟩
  · show B.s.reg 16 + B.s.reg 4 = 101; rw [h16, h4]; rfl
  · simp [kAfter, kdef, defs, kO, aliasMov, kill]

/-- From the way back on. -/
theorem tail (h0 : B.stack = []) (h16 : B.s.reg 16 = 2) (h4 : B.s.reg 4 = 99) (k16 : K 16 = false) (k4 : K 4 = false) (hw : B.w.length = 9) (hd : B.hd = B.hd0) :
    Ex 11 B K Done := by
  refine ex_op h0 rfl (can (o := .cmpImm 16 0) (show okReg 16 by decide) rfl (by simp [uses, k16]) rfl rfl rfl rfl) rfl ?_
  obtain ⟨R, r, q⟩ := last (B := { B with s := (outS (.cmpImm 16 0) B.s { B.s with cc := some (CC.cmp (B.s.reg 16) (sx32 0)), v := none }) }) (K := kAfter .bne (kAfter (.cmpImm 16 0) K)) h0 h16 h4
    (by simp [kAfter, kdef, defs, kO, k16]) (by simp [kAfter, kdef, defs, kO, k4]) hw hd
  exact ⟨R, .brJump (F := F) (o := .bne) rfl (fits h0 (by decide : 0 < 8)) rfl rfl trivial (by simp [uses]) (by show branch _ (some (!(CC.cmp (B.s.reg 16) (sx32 0)).eq)) = _; rw [h16]; rfl) r, q⟩

/-- From the `save-ctx` on, on the way in: to the switch, and back. -/
theorem switch (h0 : B.stack = []) (h16 : B.s.reg 16 = 0) (k16 : K 16 = false) (hw : B.w.length = 8) (hd : B.hd = B.hd0) : Ex 11 B K Done := by
  have ha : env2.kern B.w.length = back2 := by rw [hw]; rfl
  have on : ∃ M B' KB w', Runs env2 img.prog 0 11 Z B K (.away back2 M B' KB w') ∧ w'.length = 9 := by
    let B1 : Act := { B with s := (outS (.cmpImm 16 0) B.s { B.s with cc := some (CC.cmp (B.s.reg 16) (sx32 0)), v := none }) }
    let B2 : Act := { B1 with s := outS (.li 1 area) B1.s (B1.s.set 1 area) }
    have r := Runs.restoreCtx (E := env2) (P := img.prog) (f := 0) (pc := 14) (z := Z) (B := B2) (K := kAfter (.li 1 area) (kAfter .bne (kAfter (.cmpImm 16 0) K))) (F := F) (q := 1) rfl
      (fits (k := 0) h0 (by decide)) rfl (by decide) (by simp [kAfter, kdef, defs, kO, aliasMov, kill]) hd area_own lock_own wrO
    rw [show env2.kern B2.w.length = back2 from ha] at r
    refine ⟨_, _, _, _, .op (F := F) (o := .cmpImm 16 0) rfl (fits (k := 0) h0 (by decide)) rfl
      (can (show okReg 16 by decide) rfl (by simp [uses, k16]) rfl rfl rfl rfl) rfl nofun
      (.brNext (F := F) (o := .bne) (t := 15) (s' := B1.s) rfl (fits (k := 0) h0 (by decide)) rfl rfl trivial (by simp [uses])
        (by show branch B1.s (some (!(CC.cmp (B.s.reg 16) (sx32 0)).eq)) = _; rw [show (CC.cmp (B.s.reg 16) (sx32 0)).eq = true by rw [h16]; rfl]; rfl)
        (.op (F := F) (o := .li 1 area) rfl (fits (k := 0) h0 (by decide)) rfl (can (show okReg 1 by decide) rfl (by simp [uses]) rfl rfl rfl rfl) rfl nofun r)), ?_⟩
    show B.w.length + 1 = 9; rw [hw]
  obtain ⟨M, B', KB, w', r, hw'⟩ := on
  obtain ⟨R, r2, q⟩ := tail (B := backC B B' 1 0 back2 M w') (K := kCtx 1 (kBackC KB)) (by show B'.stack.drop (B'.stack.length - 0) = []; simp) rfl rfl rfl rfl hw' hd
  exact ⟨R, .resume (gs := []) (F := F) (p := 10) (q := 1) (len := 0) rfl (fits (k := 0) h0 (by decide)) hd r rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.zero_le _) r2, q⟩

theorem w_sig (B : Act) (h : B.w.length = 1) (a : UInt64) : (signalsA B env2.kern a).w.length = 7 := by
  letI := Loc.of 1 (by decide)
  have e := sigsRun_len env2.kern a sigNrs (B.s.mem, B.w)
  unfold signalsA; dsimp only
  generalize sigsRun env2.kern a sigNrs (B.s.mem, B.w) = x at *
  have e : x.2.length = 5 := by rw [e]; show B.w.length + 4 = 5; rw [h]
  unfold altRun; dsimp only
  rw [e, if_pos (by decide)]
  show x.2.length + 1 + 1 = 7; rw [e]

theorem ex_setTp (h0 : B.stack = []) (hi : F.body[pc]? = some .setTp) (k0 : K 0 = false) (h : Ex (pc + 1) (tpdA B) (kRes K) Q) : Ex pc B K Q :=
  have ⟨R, r, q⟩ := h; ⟨R, .setTp (F := F) rfl (fits (k := 0) h0 (by decide)) hi (fits (k := 1) h0 (by decide)) k0 r, q⟩

theorem ex_clone (h0 : B.stack = []) (hi : F.body[pc]? = some .clone) (hu : ∀ v, v < 3 → K v = false) (h1 : sarW (B.s.reg 1) 1 ≠ 0) (hr : (env2.kern B.w.length).ret ≠ 0)
    (h : Ex (pc + 1) (clonedA B (env2.kern B.w.length)) (kRes K) Q) : Ex pc B K Q :=
  have ⟨R, r, q⟩ := h; ⟨R, .clone (F := F) rfl (fits (k := 0) h0 (by decide)) hi (fits (k := 3) h0 (by decide)) hu h1 hr wrO r, q⟩

theorem ex_setCenv {x : Nat} (h0 : B.stack = []) (hi : F.body[pc]? = some (.setCenv x)) (hx : okReg x) (hk : K x = false) (h : Ex (pc + 1) { B with cenv := some (B.s.reg x) } K Q) :
    Ex pc B K Q :=
  have ⟨R, r, q⟩ := h; ⟨R, .setCenv (F := F) rfl (fits (k := 0) h0 (by decide)) hi hx hk r, q⟩

theorem start_ok : Ex 0 (start s0 [] none 0 0 []) K0 Done := by
  refine ex_li rfl rfl (by decide) ?_
  -- the window: where it was
  suffices h : ∀ B K, B.stack = [] → B.w.length = 1 → B.hd = B.hd0 → Ex 2 B K Done from
    ex_setTp rfl rfl (by simp [kAfter, kdef, defs, kO, aliasMov, kill]) (h _ _ rfl rfl rfl)
  intro B K h0 hw hd
  -- the signals
  suffices h : ∀ B K, B.stack = [] → B.w.length = 7 → B.hd = B.hd0 → Ex 3 B K Done by
    obtain ⟨R, r, q⟩ := h (signalsA B env2.kern (img.prog.sig 0 2)) (kSig K) h0 (w_sig B hw _) hd
    exact ⟨R, .signals (F := F) rfl (fits (k := 0) h0 (by decide)) rfl (fits (k := 3) h0 (by decide)) (fun _ _ => wrO) r, q⟩
  clear h0 hw hd B K
  intro B K h0 hw hd
  -- a thread
  refine ex_li h0 rfl (by decide) (ex_li h0 rfl (by decide) (ex_li h0 rfl (by decide) ?_))
  suffices h : ∀ B K, B.stack = [] → B.w.length = 8 → B.hd = B.hd0 → Ex 7 B K Done by
    refine ex_clone h0 rfl (fun v hv => ?_) (by show sarW 0x60000000 1 ≠ 0; decide +kernel) (by show (env2.kern B.w.length).ret ≠ 0; rw [hw]; decide)
      (h _ _ h0 (by show B.w.length + 1 = 8; rw [hw]) hd)
    have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [kAfter, kdef, defs, kO, aliasMov, kill, other]
  clear h0 hw hd B K
  intro B K h0 hw hd
  -- the context saved
  refine ex_li h0 rfl (by decide) ?_
  suffices h : ∀ B K, B.stack = [] → B.w.length = 8 → B.hd = B.hd0 → B.cenv = some 99 → K 4 = false → Ex 9 B K Done from
    ex_setCenv h0 rfl (by decide) (by simp [kAfter, kdef, defs, kO, aliasMov, kill]) (h _ _ h0 hw hd rfl (by simp [kAfter, kdef, defs, kO, aliasMov, kill]))
  clear h0 hw hd B K
  intro B K h0 hw hd hc k4
  refine ex_li h0 rfl (by decide) ?_
  obtain ⟨R, r, q⟩ := switch (B := savedA { B with s := outS (.li 1 area) B.s (B.s.set 1 area) } 1 (ctxMem B.s.mem area bp bp 99 (B.s.reg 4) back2.pc))
    (K := kCtx 1 (kAfter (.li 1 area) K)) h0 rfl rfl hw hd
  exact ⟨R, .saveCtx (F := F) rfl (fits (k := 0) h0 (by decide)) rfl (by decide) (by simp [kAfter, kdef, defs, kO, aliasMov, kill])
    (by simp [kAfter, kdef, defs, kO, aliasMov, kill, other, k4]) hc area_own (by decide +kernel) (by decide +kernel) (by rw [h0]; decide +kernel) r, q⟩

/-- **The run in the machine, with nothing assumed**: from `m2` back to `back`, 101 in x0, SP as it was, and nine things asked. -/
theorem demo2_runs : GoesK env2.kern img.code.toList img.base m2 [] (fun m' l' => m'.pc = back ∧ m'.sp = m2.sp ∧ m'.reg 0 = 101 ∧ l'.length = 9 ∧
    Win fs [⟨0, 0, 0⟩] m'.mem) := by
  obtain ⟨R, h, q⟩ := start_ok
  cases R with
  | ret r Kr w' gs =>
    cases gs with
    | cons => exact q.elim
    | nil =>
    obtain ⟨q1, q2, q3⟩ := q
    refine (function_returns placed (show img.prog.fn 0 = some F from rfl) h (.inl (by decide +kernel)) entry (by decide +kernel) (L := [⟨0, 0, 0⟩]) (l := []) rfl win0 rfl trivial).mono ?_
    intro m' l' h
    exact ⟨h.1, h.2.1, (h.2.2.2.1 16 0 rfl (by decide) q2).trans q1, h.2.2.2.2.2.2.2.length.trans q3, h.2.2.2.2.2.2.1⟩
  | thr => exact q.elim
  | exit => exact q.elim
  | stop => exact q.elim
  | away => exact q.elim
  | coll => exact q.elim

end Demo2
end A64proof
