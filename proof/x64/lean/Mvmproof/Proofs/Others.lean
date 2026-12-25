import Mvmproof.Proofs.Call
import Mvmproof.Proofs.BlkAgree

/-!
# What a run says of the bytes that are not the program's

`Runs.mono_T`: a run stays one when fewer bytes are kept from the program (`T` smaller), so the machine
theorem holds with other stacks' bytes counted as the program's, and then says what they are.
`Runs.kept`: they are as they were, but for what the others wrote while this stack was switched away.
Together: a run writes no byte of another stack.
-/
namespace Mvmproof
variable [Gca]

variable {E : Env} {P : Prog} {gc : Bool} {f pc z : Nat} {A : Act} {K : Nat → Bool} {R : Ends}

theorem BitIn.imp {C C' : UInt64 → Prop} {k : Bool} {M : Nat → UInt8} {a : UInt64} (h : ∀ x, C x → C' x) (hb : BitIn C k M a) :
    BitIn C' k M a := fun i hi => h _ (hb i hi)
theorem CardIn.imp {C C' : UInt64 → Prop} {M : Nat → UInt8} {a : UInt64} (h : ∀ x, C x → C' x) (hb : CardIn C M a) :
    CardIn C' M a := fun hi => h _ (hb hi)
theorem MarksIn.imp {C C' : UInt64 → Prop} {s : S} {M : Nat → UInt8} {o : Op} (h : ∀ x, C x → C' x) (hb : MarksIn C s M o) :
    MarksIn C' s M o := by
  cases o <;> first
    | trivial
    | exact CardIn.imp h hb
    | exact BitIn.imp h hb
    | exact ⟨BitIn.imp h hb.1, BitIn.imp h hb.2⟩

/-- Fewer bytes kept from the program, the collector's among them still. -/
theorem Runs.mono_T {T' : UInt64 → Prop} (h1 : ∀ x, T' x → E.T x) (h2 : ∀ x, E.tab x → E.T x → T' x)
    (h : Runs E P gc f pc z A K R) : Runs { E with T := T' } P gc f pc z A K R := by
  have hO : ∀ {x}, E.O x → ({ E with T := T' } : Env).O x := fun h => ⟨h.1, fun hx => h.2 (h1 _ hx)⟩
  have hH : ∀ {x}, ({ E with T := T' } : Env).H x → E.H x := fun h => ⟨h1 _ h.1, h.2⟩
  have hG : ∀ x, E.G x → ({ E with T := T' } : Env).G x := fun x h => ⟨h2 _ h.2.2 h.1, fun hx => h.2.1 (hH hx), h.2.2⟩
  have hC : ∀ {K s o}, Can gc E K s o → Can gc { E with T := T' } K s o := fun h =>
    ⟨h.ok, h.uses, fun p hp i hi => hO (h.rd p hp i hi), fun p hp i hi => hO (h.wr p hp i hi), h.cfg, fun g => (h.marks g).imp hG⟩
  have hGd : ∀ {M fs p}, Guarded E M fs p → Guarded { E with T := T' } M fs p := fun h => h.imp id fun h => ⟨fun a ha i hi => hO (h.1 a ha i hi), h.2⟩
  have hB : ∀ {s}, BoxOk gc E s → BoxOk gc { E with T := T' } s := fun h =>
    ⟨fun i hi => hO (h.1 i hi), fun g => ⟨(h.2 g).1, (h.2 g).2.imp hG⟩⟩
  have hA : ∀ {a}, E.aside a → ({ E with T := T' } : Env).aside a := fun h x hx => ⟨(h x hx).1, fun y hy hh => (h x hx).2 y hy (hH hh)⟩
  induction h with
  | op a1 a2 a3 a4 a5 a6 a7 _ ih => exact .op a1 a2 a3 a4 (hC a5) (fun g t v h => hGd (a6 g t v h)) a7 ih
  | var a1 a2 a3 a4 a5 a6 _ ih => exact .var a1 a2 a3 a4 (hC a5) a6 ih
  | brNext a1 a2 a3 a4 a5 a6 a7 _ ih => exact .brNext a1 a2 a3 a4 a5 a6 a7 ih
  | brJump a1 a2 a3 a4 a5 a6 a7 _ ih => exact .brJump a1 a2 a3 a4 a5 a6 a7 ih
  | fr a1 a2 a3 a4 a5 a6 _ ih => exact .fr a1 a2 a3 a4 a5 a6 ih
  | call a1 a2 a3 _ _ ih1 ih2 => exact .call a1 a2 a3 ih1 ih2
  | callInd a1 a2 a3 a4 a5 a6 _ _ ih1 ih2 => exact .callInd a1 a2 a3 a4 a5 a6 ih1 ih2
  | callT a1 a2 a3 _ ih => exact .callT a1 a2 a3 ih
  | callIndT a1 a2 a3 a4 a5 a6 _ ih => exact .callIndT a1 a2 a3 a4 a5 a6 ih
  | callA a1 a2 a3 _ ih => exact .callA a1 a2 a3 ih
  | callIndA a1 a2 a3 a4 a5 a6 _ ih => exact .callIndA a1 a2 a3 a4 a5 a6 ih
  | callG a1 a2 a3 _ _ ih1 ih2 => exact .callG a1 a2 a3 ih1 ih2
  | callIndG a1 a2 a3 a4 a5 a6 _ _ ih1 ih2 => exact .callIndG a1 a2 a3 a4 a5 a6 ih1 ih2
  | callGT a1 a2 a3 _ ih => exact .callGT a1 a2 a3 ih
  | callIndGT a1 a2 a3 a4 a5 a6 _ ih => exact .callIndGT a1 a2 a3 a4 a5 a6 ih
  | callGA a1 a2 a3 _ ih => exact .callGA a1 a2 a3 ih
  | callIndGA a1 a2 a3 a4 a5 a6 _ ih => exact .callIndGA a1 a2 a3 a4 a5 a6 ih
  | callX a1 a2 a3 _ hq ih => exact .callX a1 a2 a3 ih hq
  | callIndX a1 a2 a3 a4 a5 a6 _ hq ih => exact .callIndX a1 a2 a3 a4 a5 a6 ih hq
  | ret a1 a2 a3 a4 => exact .ret a1 a2 a3 a4
  | tail a1 a2 a3 a4 _ ih => exact .tail a1 a2 a3 a4 ih
  | skip a1 a2 a3 _ ih => exact .skip a1 a2 a3 ih
  | tls a1 a2 a3 a4 a5 a6 _ ih => exact .tls a1 a2 a3 a4 a5 (fun i hi => hO (a6 i hi)) ih
  | blk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 _ ih =>
    exact .blk a1 a2 a3 a4 a5 a6 a7 (fun i hi => hO (a8 i hi)) (fun i hi => hO (a9 i hi))
      (fun g b => ⟨hGd (a10 g b).1, fun i hi => ((a10 g b).2 i hi).imp hG⟩) ih
  | crypt a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 _ ih =>
    exact .crypt a1 a2 a3 a4 a5 a6 a7 (fun i hi => hO (a8 i hi)) (fun i hi => hO (a9 i hi)) (fun i hi => hO (a10 i hi)) ih
  | fnAddr a1 a2 a3 a4 a5 _ ih => exact .fnAddr a1 a2 a3 a4 a5 ih
  | yield a1 a2 a3 a4 a5 _ ih => exact .yield a1 a2 a3 a4 (fun i hi => hO (a5 i hi)) ih
  | chk a1 a2 a3 a4 a5 a6 a7 _ ih => exact .chk a1 a2 a3 a4 a5 a6 a7 ih
  | setCenv a1 a2 a3 a4 a5 _ ih => exact .setCenv a1 a2 a3 a4 a5 ih
  | getCenv a1 a2 a3 a4 a5 a6 _ ih => exact .getCenv a1 a2 a3 a4 a5 a6 ih
  | copyArgs a1 a2 a3 a4 a5 _ ih => exact .copyArgs a1 a2 a3 (fun i hi => hO (a4 i hi)) a5 ih
  | setjmp a1 a2 a3 a4 a5 _ hn ih => exact .setjmp a1 a2 a3 a4 a5 ih hn
  | caught a1 a2 a3 a4 a5 _ a6 _ ih1 ih2 => exact .caught a1 a2 a3 a4 a5 ih1 a6 ih2
  | caughtG a1 a2 a3 a4 a5 _ a6 _ ih1 ih2 => exact .caughtG a1 a2 a3 a4 a5 ih1 a6 ih2
  | clearH a1 a2 a3 a4 a5 _ a6 ih => exact .clearH a1 a2 a3 a4 a5 ih a6
  | saveCtx a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 _ ih => exact .saveCtx a1 a2 a3 a4 a5 a6 (fun o ho i hi => hO (a7 o ho i hi)) a8 a9 a10 ih
  | restoreCtx a1 a2 a3 a4 a5 a6 a7 a8 =>
    exact .restoreCtx a1 a2 a3 a4 a5 (fun o ho i hi => hO (a6 o ho i hi)) (fun i hi => hO (a7 i hi)) (hA a8)
  | restoreOff a1 a2 a3 a4 a5 a6 a7 =>
    exact .restoreOff a1 a2 a3 a4 a5 (fun o ho i hi => hO (a6 o ho i hi)) (fun i hi => hO (a7 i hi))
  | resume a1 a2 _ a3 a4 a5 a6 a7 a8 a9 a10 _ a11 ih1 ih2 => exact .resume a1 a2 ih1 a3 a4 a5 a6 a7 a8 a9 a10 ih2 a11
  | resumeG a1 a2 _ a3 a4 a5 a6 a7 a8 a9 a10 _ a11 ih1 ih2 => exact .resumeG a1 a2 ih1 a3 a4 a5 a6 a7 a8 a9 a10 ih2 a11
  | longjmp a1 a2 a3 a4 a5 => exact .longjmp a1 a2 a3 a4 a5
  | sys a1 a2 a3 a4 a5 a6 a7 _ ih =>
    exact .sys a1 a2 a3 a4 a5 a6 (fun x hx => let ⟨a, h, e⟩ := a7 x hx; ⟨a, hO h, e⟩) ih
  | sysX a1 a2 a3 a4 a5 a6 => exact .sysX a1 a2 a3 a4 a5 a6
  | sysOff a1 a2 a3 a4 a5 a6 a7 a8 => exact .sysOff a1 a2 a3 a4 a5 a6 (fun x hx => let ⟨a, h, e⟩ := a7 x hx; ⟨a, hO h, e⟩) a8
  | serial a1 a2 a3 a4 _ ih => exact .serial a1 a2 a3 a4 ih
  | trap a1 a2 a3 a4 a5 a6 a7 _ ih => exact .trap a1 a2 a3 a4 a5 a6 (fun a ha i hi => hO (a7 a ha i hi)) ih
  | cpu a1 a2 a3 a4 a5 a6 _ ih => exact .cpu a1 a2 a3 a4 a5 a6 ih
  | stop a1 a2 a3 => exact .stop a1 a2 a3
  | gcEnd a1 a2 a3 a4 a5 a6 => exact .gcEnd a1 a2 a3 a4 a5 a6
  | gcGo a1 a2 a3 a4 a5 a6 a7 a8 _ ih => exact .gcGo a1 a2 a3 a4 a5 a6 ⟨a7.top, a7.al, a7.own, fun x hx y hy hh => a7.oth x hx y hy (hH hh)⟩ a8 ih
  | clone a1 a2 a3 a4 a5 a6 a7 a8 a9 _ ih =>
    exact .clone a1 a2 a3 a4 a5 a6 a7 (fun i hi => hO (a8 i hi)) (fun x hx => let ⟨a, h, e⟩ := a9 x hx; ⟨a, hO h, e⟩) ih
  | signals a1 a2 a3 a4 a5 a6 _ ih => exact .signals a1 a2 a3 a4 a5 (fun i hi x hx => let ⟨a, h, e⟩ := a6 i hi x hx; ⟨a, hO h, e⟩) ih
  | exit a1 a2 a3 a4 => exact .exit a1 a2 a3 a4
  | fp a1 a2 a3 a4 a5 a6 a7 a8 _ ih => exact .fp a1 a2 a3 a4 a5 (fun p hp i hi => hO (a6 p hp i hi)) (fun b => hB (a7 b)) a8 ih

/-! ## The bytes a run does not write -/

/-- The memory the program last got back from the others or from the collector, `M0` if from none. -/
def lastM (κ : Nat → Ans) (M0 : Nat → UInt8) : List Ev → Nat → UInt8
  | [] => M0
  | .away _ _ M _ :: w | .gc _ M _ :: w => (κ w.length).oput M
  | _ :: w => lastM κ M0 w

/-- At each switch away and each collection the bytes outside `O` are as this stack last found them. -/
def KeptL (O : UInt64 → Prop) (κ : Nat → Ans) (M0 : Nat → UInt8) : List Ev → Prop
  | [] => True
  | .away _ _ M _ :: w | .gc _ M _ :: w => (∀ x, ¬ O x → M x.toNat = lastM κ M0 w x.toNat) ∧ KeptL O κ M0 w
  | _ :: w => KeptL O κ M0 w

/-- And in the memory `M` now. -/
def KeptM (O : UInt64 → Prop) (κ : Nat → Ans) (M0 M : Nat → UInt8) (w : List Ev) : Prop :=
  (∀ x : UInt64, ¬ O x → M x.toNat = lastM κ M0 w x.toNat) ∧ KeptL O κ M0 w

def KeptE (O : UInt64 → Prop) (κ : Nat → Ans) (M0 : Nat → UInt8) : Ends → Prop
  | .ret s _ _ w | .thr _ s _ _ _ _ w | .exit _ s w | .stop _ s _ w => KeptM O κ M0 s.mem w
  | .away _ _ _ _ M _ _ _ w => KeptM O κ M0 M w
  | .moved _ R => KeptE O κ M0 R
  | .off w => KeptL O κ M0 w

theorem KeptE.log {O : UInt64 → Prop} {κ : Nat → Ans} {M0 : Nat → UInt8} (h : KeptE O κ M0 R) : KeptL O κ M0 R.log := by
  induction R with
  | moved _ _ ih => exact ih h
  | off => exact h
  | _ => exact h.2

theorem KeptE.mv {O : UInt64 → Prop} {κ : Nat → Ans} {M0 : Nat → UInt8} {ρ : UInt64 → UInt64} (h : KeptE O κ M0 R) : KeptE O κ M0 (R.mv ρ) := by
  cases R <;> exact h
theorem KeptE.low {O : UInt64 → Prop} {κ : Nat → Ans} {M0 : Nat → UInt8} {d : Nat} (h : KeptE O κ M0 R) : KeptE O κ M0 (R.low d) := by
  induction R with
  | moved _ _ ih => exact ih h
  | _ => exact h

theorem KeptM.to {O : UInt64 → Prop} {κ : Nat → Ans} {M0 M M' : Nat → UInt8} {w : List Ev} (h : KeptM O κ M0 M w)
    (hm : ∀ x : UInt64, ¬ O x → M' x.toNat = M x.toNat) : KeptM O κ M0 M' w :=
  ⟨fun x hx => (hm x hx).trans (h.1 x hx), h.2⟩

theorem writeN_out {O : UInt64 → Prop} {M : Nat → UInt8} {a v : UInt64} {n : Nat} (hO : ∀ i : Nat, i < n → O (a + i.toUInt64))
    {x : UInt64} (hx : ¬ O x) : writeN M a v n x.toNat = M x.toNat :=
  writeN_other _ _ _ _ x (outside fun i hi e => hx (e ▸ hO i hi))
theorem write64_out {O : UInt64 → Prop} {M : Nat → UInt8} {a v : UInt64} (hO : ∀ i : Nat, i < 8 → O (a + i.toUInt64))
    {x : UInt64} (hx : ¬ O x) : write64 M a v x.toNat = M x.toNat :=
  write64_other _ _ _ x (outside fun i hi e => hx (e ▸ hO i hi))

theorem stepT_out {O : UInt64 → Prop} {fs gs : UInt64} {s : S} {o : TOp} (hO : ∀ i : Nat, i < (o.span fs gs s).2 → O ((o.span fs gs s).1 + i.toUInt64))
    {x : UInt64} (hx : ¬ O x) : (stepT fs gs s o).mem x.toNat = s.mem x.toNat := by
  cases o <;> first | rfl | exact writeN_out hO hx

theorem stepB_out {O : UInt64 → Prop} {s : S} {o : BOp} (ho : o.ok) (hO : ∀ i : Nat, i < (o.wr s.reg).2 → O ((o.wr s.reg).1 + i.toUInt64))
    {x : UInt64} (hx : ¬ O x) : (stepB s o).mem x.toNat = s.mem x.toNat := by
  have : (stepB s o).mem = o.mem s.reg s.mem := by unfold stepB; split <;> rfl
  rw [this]
  exact BOp.mem_out ho (toNat_lt64 x) fun i hi e => hx (by
    have := hO i hi; rwa [u64_eq (a := (o.wr s.reg).1 + i.toUInt64) (b := x) e] at this)

theorem stepCr_out {O : UInt64 → Prop} {s : S} {o : COp} (hO : ∀ i : Nat, i < (o.wr s.reg).2 → O ((o.wr s.reg).1 + i.toUInt64))
    {x : UInt64} (hx : ¬ O x) : (stepCr s o).mem x.toNat = s.mem x.toNat := by
  show (o.out s.reg s.mem x.toNat).getD _ = _
  unfold COp.out
  dsimp only
  split
  · rename_i h
    have := hO _ h.1
    rw [show ((UInt64.ofNat x.toNat - (o.wr s.reg).1).toNat).toUInt64 = UInt64.ofNat x.toNat - (o.wr s.reg).1 from UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel,
      UInt64.ofNat_toNat] at this
    exact absurd this hx
  · rfl

theorem stepTr_out {O : UInt64 → Prop} {s : S} {o : TrOp} (hO : ∀ a ∈ o.words s.mem, ∀ i : Nat, i < 8 → O (a + i.toUInt64))
    {x : UInt64} (hx : ¬ O x) : (stepTr s o).mem x.toNat = s.mem x.toNat := by
  cases o <;> first | rfl | exact write64_out (hO bumpA (by simp [TrOp.words])) hx

theorem stepFp_out {A A' : Act} {o : FpOp} (hO : ∀ p ∈ o.reads A.s, ∀ i : Nat, i < p.2 → E.O (p.1 + i.toUInt64))
    (hB : o.boxes = true → BoxOk gc E A.s) (h : stepFp A o = some A') {x : UInt64} (hx : ¬ E.O x) :
    A'.s.mem x.toNat = A.s.mem x.toNat := by
  have bx : ∀ {sg d w}, BoxOk gc E A.s → (A.box sg d w).s.mem x.toNat = A.s.mem x.toNat := fun hB =>
    boxMem_other _ _ _ (outside fun i hi e => hx (e ▸ hB.1 i hi))
  have wr : ∀ {a v n}, (a, n) ∈ o.reads A.s → writeN A.s.mem a v n x.toNat = A.s.mem x.toNat := fun h => writeN_out (hO _ h) hx
  clear hO
  cases o
  case laneSt four o i f =>
    cases four <;> simp only [stepFp] at h <;> obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h <;> cases h
    · exact wr (List.mem_singleton.mpr rfl)
    · exact wr (List.mem_singleton.mpr rfl)
  case setS => simp only [stepFp] at h; cases h; exact wr (List.mem_singleton.mpr rfl)
  case storeS => simp only [stepFp] at h; cases h; exact wr (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
  all_goals
    simp only [stepFp] at h
    (try rw [Option.map_eq_some_iff] at h)
    first
      | (cases h; exact bx (hB rfl))
      | (obtain ⟨_, _, h⟩ := h; cases h; exact bx (hB rfl))
      | (cases h; rfl)
      | (split at h <;> cases h <;> rfl)
      | (obtain ⟨_, _, h⟩ := h; cases h; rfl)

theorem stepF_mem {n : Nat} {A' : Act} {o : FOp} (h : stepF n K A o = some A') : A'.s.mem = A.s.mem := by
  cases o <;> simp only [stepF] at h
  · cases h; rfl
  · split at h <;> cases h <;> rfl
  · split at h
    · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · cases h
  · split at h <;> cases h; rfl
  · split at h
    · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · cases h
  · split at h <;> cases h; rfl
  · cases h; rfl

theorem br_mem {s s' : S} {o : Op} (ho : o.isBr = true) (h : step s o = .next s') : s'.mem = s.mem :=
  step_mem (by cases o <;> first | rfl | cases ho) h
theorem br_memJ {s s' : S} {o : Op} (ho : o.isBr = true) (h : step s o = .jump s') : s'.mem = s.mem := by
  have hb : ∀ {t c}, branch t c = .jump s' → s' = t := fun {t c} h => by
    match c, h with
    | some true, h => cases h; rfl
  cases o <;> first
    | (cases ho; done)
    | (simp only [step] at h; first | (rw [hb h]; done) | (rw [hb h]; rfl) | (cases h; rfl))
theorem gc_plain {s s' : S} {o : Op} (h : step s o = .gc s') : o.isStore = false := by
  cases o <;> first | rfl | (simp only [step] at h; (try split at h) <;> cases h)
theorem chk_plain (k : Chk) (d a b : Nat) : (chkOp k d a b).isStore = false := by cases k <;> rfl

theorem put_out {O : UInt64 → Prop} {a : Ans} (h : ∀ x, a.wr x ≠ none → ∃ y, O y ∧ y.toNat = x) {M : Nat → UInt8} {x : UInt64} (hx : ¬ O x) :
    a.put M x.toNat = M x.toNat := by
  unfold Ans.put
  rw [show a.wr x.toNat = none from Classical.byContradiction fun hn => by
    obtain ⟨y, h, e⟩ := h _ hn; exact hx (UInt64.toNat_inj.mp e ▸ h)]
  rfl

theorem askS_kept {O : UInt64 → Prop} {κ : Nat → Ans} {M0 : Nat → UInt8} {x : (Nat → UInt8) × List Ev} {nr : UInt64} {args : List Arg}
    (h : KeptM O κ M0 x.1 x.2) (hO : ∀ y, (κ x.2.length).wr y ≠ none → ∃ a, O a ∧ a.toNat = y) :
    KeptM O κ M0 (askS κ x nr args).1 (askS κ x nr args).2 := h.to fun _ hx => put_out hO hx

theorem sigS_kept {O : UInt64 → Prop} {κ : Nat → Ans} {M0 M : Nat → UInt8} {w : List Ev} {h r : UInt64}
    (hs : KeptM O κ M0 M w) (hO : ∀ i, i < 6 → ∀ x, (κ (w.length + i)).wr x ≠ none → ∃ a, O a ∧ a.toNat = x) :
    KeptM O κ M0 (sigS κ h r (M, w)).1 (sigS κ h r (M, w)).2 := by
  have h5 := askS_kept (nr := 9) (args := altMap) (askS_kept (nr := 13) (args := sigArgs h r 4) (askS_kept (nr := 13) (args := sigArgs h r 8)
    (askS_kept (nr := 13) (args := sigArgs h r 7) (askS_kept (x := (M, w)) (nr := 13) (args := sigArgs h r 11) hs (hO 0 (by decide)))
      (hO 1 (by decide))) (hO 2 (by decide))) (hO 3 (by decide))) (hO 4 (by decide))
  unfold sigS
  dsimp only
  split
  · exact askS_kept h5 (hO 5 (by decide))
  · exact h5

/-- **A run writes the program's bytes only.** -/
theorem Runs.kept (h : Runs E P gc f pc z A K R) {M0 : Nat → UInt8} (hs : KeptM E.O E.kern M0 A.s.mem A.w) :
    KeptE E.O E.kern M0 R := by
  induction h with
  | op a1 a2 a3 a4 a5 _ a6 _ ih =>
    exact ih (hs.to fun x hx => (show (outS _ _).mem _ = _ by unfold outS; split <;> rfl).trans
      (step_writes a6 fun p hp => outside fun i hi e => hx (e ▸ a5.wr p hp i hi)))
  | var a1 a2 a3 a4 a5 a6 _ ih =>
    exact ih (hs.to fun x hx => step_writes a6 fun p hp => outside fun i hi e => hx (e ▸ a5.wr p hp i hi))
  | brNext a1 a2 a3 a4 a5 a6 a7 _ ih => exact ih (hs.to fun x _ => by rw [br_mem a4 a7])
  | brJump a1 a2 a3 a4 a5 a6 a7 _ ih => exact ih (hs.to fun x _ => by rw [br_memJ a4 a7])
  | fr a1 a2 a3 a4 a5 a6 _ ih => exact ih (by rw [stepF_mem a6, stepF_w a6]; exact hs)
  | call a1 a2 a3 _ _ ih1 ih2 | callInd a1 a2 a3 a4 a5 a6 _ _ ih1 ih2 => exact ih2 (ih1 hs)
  | callG a1 a2 a3 _ _ ih1 ih2 | callIndG a1 a2 a3 a4 a5 a6 _ _ ih1 ih2 => exact (ih2 (ih1 hs)).mv
  | callT a1 a2 a3 _ ih | callIndT a1 a2 a3 a4 a5 a6 _ ih | callA a1 a2 a3 _ ih | callIndA a1 a2 a3 a4 a5 a6 _ ih
  | callGT a1 a2 a3 _ ih | callIndGT a1 a2 a3 a4 a5 a6 _ ih | callGA a1 a2 a3 _ ih | callIndGA a1 a2 a3 a4 a5 a6 _ ih
  | callX a1 a2 a3 _ _ ih | callIndX a1 a2 a3 a4 a5 a6 _ _ ih | tail a1 a2 a3 a4 _ ih | skip a1 a2 a3 _ ih
  | fnAddr a1 a2 a3 a4 a5 _ ih | yield a1 a2 a3 a4 a5 _ ih | setCenv a1 a2 a3 a4 a5 _ ih | copyArgs a1 a2 a3 a4 a5 _ ih
  | setjmp a1 a2 a3 a4 a5 _ hn ih | serial a1 a2 a3 a4 _ ih | cpu a1 a2 a3 a4 a5 a6 _ ih => exact ih hs
  | ret | longjmp | sysX | exit | stop => exact hs
  | gcEnd a1 a2 a3 a4 a5 a6 => exact hs.to fun x _ => by rw [step_gc a6]; rfl
  | gcGo a1 a2 a3 a4 a5 a6 a7 a8 _ ih =>
    exact (ih (KeptM.to ⟨fun _ _ => rfl, hs.1, hs.2⟩ fun x _ => by rw [step_mem (gc_plain a6) a8]; rfl)).mv
  | sysOff => exact hs.2
  | tls a1 a2 a3 a4 a5 a6 _ ih => exact ih (hs.to fun x hx => stepT_out a6 hx)
  | blk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 _ ih => exact ih (hs.to fun x hx => stepB_out a5 a8 hx)
  | crypt a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 _ ih => exact ih (hs.to fun x hx => stepCr_out a8 hx)
  | chk a1 a2 a3 a4 a5 a6 a7 _ ih => exact ih (hs.to fun x _ => by rw [step_mem (chk_plain _ _ _ _) a7])
  | getCenv a1 a2 a3 a4 a5 a6 _ ih => exact ih (hs.to fun x _ => by rw [step_mem rfl a6])
  | caught a1 a2 a3 a4 a5 _ a6 _ ih1 ih2 => exact ih2 (ih1 hs)
  | caughtG a1 a2 a3 a4 a5 _ a6 _ ih1 ih2 => exact (ih2 (ih1 hs)).mv
  | clearH a1 a2 a3 a4 a5 _ a6 ih => subst a6; exact (ih hs).low
  | saveCtx a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 _ ih =>
    refine ih (hs.to fun x hx => ?_)
    have o0 := a7 0 (by simp); simp only [UInt64.add_zero] at o0
    show ctxWords _ _ _ _ _ _ _ = _
    unfold ctxWords
    rw [write64_out (a7 _ (by simp)) hx, write64_out (a7 _ (by simp)) hx, write64_out (a7 _ (by simp)) hx, write64_out o0 hx]
  | restoreCtx a1 a2 a3 a4 a5 a6 a7 a8 =>
    have := hs.to fun x hx => write64_out (v := 0) a7 hx
    exact ⟨fun _ _ => rfl, this.1, this.2⟩
  | restoreOff a1 a2 a3 a4 a5 a6 a7 =>
    have := hs.to fun x hx => write64_out (v := 0) a7 hx
    exact ⟨this.1, this.2⟩
  | resume a1 a2 _ a3 a4 a5 a6 a7 a8 a9 a10 _ a11 ih1 ih2 => exact ih2 (ih1 hs)
  | resumeG a1 a2 _ a3 a4 a5 a6 a7 a8 a9 a10 _ a11 ih1 ih2 => exact (ih2 (ih1 hs)).mv
  | sys a1 a2 a3 a4 a5 a6 a7 _ ih =>
    refine ih (hs.to fun x hx => ?_)
    show (Ans.on _ _).put _ _ = _
    unfold Ans.put
    rw [Ans.on_wr]; · rfl
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨a, h, e⟩ := a7 _ hn
    exact hx (UInt64.toNat_inj.mp e ▸ h)
  | trap a1 a2 a3 a4 a5 a6 a7 _ ih => exact ih (hs.to fun x hx => stepTr_out a7 hx)
  | clone a1 a2 a3 a4 a5 a6 a7 a8 a9 _ ih => exact ih (hs.to fun x hx => put_out a9 hx)
  | signals a1 a2 a3 a4 a5 a6 _ ih => exact ih (sigS_kept hs a6)
  | fp a1 a2 a3 a4 a5 a6 a7 a8 _ ih =>
    exact ih (by rw [(stepFp_same a8).1]; exact hs.to fun x hx => stepFp_out a6 a7 a8 hx)

theorem Ends.mv_off {ρ : UInt64 → UInt64} {w : List Ev} (h : R.mv ρ = .off w) : R = .off w := by
  cases R <;> first | exact h | cases h

/-- A run is left only at a switch away, or at a refused call. -/
theorem Runs.off_head (h : Runs E P gc f pc z A K R) : ∀ {w}, R = .off w →
    (∃ a r M b w', w = .away a r M b :: w') ∨ ∃ c M w', w = .call c M :: w' ∧ Refused (E.kern w'.length) c M := by
  induction h with
  | restoreOff => intro w e; cases e; exact .inl ⟨_, _, _, _, _, rfl⟩
  | sysOff _ _ _ _ _ _ _ h => intro w e; cases e; exact .inr ⟨_, _, _, rfl, h⟩
  | @clearH _ _ _ _ _ _ R0 _ _ _ _ _ _ _ e0 ih =>
    intro w e; subst e
    exact ih (by cases R0 <;> first | exact e0.symm | cases e0)
  | ret | callT | callIndT | callA | callIndA | callGT | callIndGT | callGA | callIndGA | restoreCtx | longjmp | sysX | exit | stop | gcEnd => intro w e; cases e
  | callG _ _ _ _ _ _ ih | callIndG _ _ _ _ _ _ _ _ _ ih | caughtG _ _ _ _ _ _ _ _ _ ih | gcGo _ _ _ _ _ _ _ _ _ ih
  | resumeG _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact fun e => ih (Ends.mv_off e)
  | _ => first | (rename_i ih; exact ih) | (rename_i ih _; exact ih)

/-! ## No collections -/

def Ev.isGc : Ev → Prop
  | .gc .. => True
  | _ => False

def KEv.isGc : KEv → Prop
  | .gc _ => True
  | _ => False

theorem LogOk.no_gc {O : UInt64 → Prop} : ∀ {w : List Ev} {l : List KEv}, LogOk O w l → (∀ e ∈ w, ¬ e.isGc) → ∀ e ∈ l, ¬ e.isGc
  | [], [], _, _ => fun _ h => nomatch h
  | v :: w, e :: l, h, hn => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · intro ha
      have := hn v (List.mem_cons_self ..)
      have h1 := h.1
      cases x <;> try exact ha
      cases v <;> first | exact h1 | exact this trivial
    · exact LogOk.no_gc h.2 (fun e he => hn e (List.mem_cons_of_mem _ he)) x hx

theorem no_gc_cons {e : Ev} {w : List Ev} (he : ¬ e.isGc) (h : ∀ e ∈ w, ¬ e.isGc) : ∀ x ∈ e :: w, ¬ x.isGc := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact he
  · exact h x hx

theorem askS_gc {κ : Nat → Ans} {x : (Nat → UInt8) × List Ev} {nr : UInt64} {args : List Arg}
    (h : ∀ e ∈ x.2, ¬ e.isGc) : ∀ e ∈ (askS κ x nr args).2, ¬ e.isGc := no_gc_cons id h

theorem sigS_gc {κ : Nat → Ans} {M : Nat → UInt8} {w : List Ev} {h r : UInt64} (hs : ∀ e ∈ w, ¬ e.isGc) : ∀ e ∈ (sigS κ h r (M, w)).2, ¬ e.isGc := by
  have h5 := askS_gc (κ := κ) (nr := 9) (args := altMap) (askS_gc (κ := κ) (nr := 13) (args := sigArgs h r 4) (askS_gc (κ := κ) (nr := 13) (args := sigArgs h r 8)
    (askS_gc (κ := κ) (nr := 13) (args := sigArgs h r 7) (askS_gc (κ := κ) (x := (M, w)) (nr := 13) (args := sigArgs h r 11) hs))))
  unfold sigS
  dsimp only
  split
  · exact askS_gc h5
  · exact h5

/-- **No answer is a collection's, and no collection happens.** -/
theorem Runs.still (h : Runs E P gc f pc z A K R) (hk : ∀ i, (E.kern i).top ≠ E.hi) (hs : ∀ e ∈ A.w, ¬ e.isGc) :
    (∀ e ∈ R.log, ¬ e.isGc) ∧ ∀ ρ R', R ≠ .moved ρ R' := by
  induction h with
  | gcGo _ _ _ _ _ _ sw => exact absurd sw.top (hk _)
  | callG _ _ _ _ _ ih | callIndG _ _ _ _ _ _ _ _ ih | caughtG _ _ _ _ _ _ _ _ ih
  | resumeG _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact absurd rfl ((ih hs).2 _ _)
  | callGT _ _ _ _ ih | callIndGT _ _ _ _ _ _ _ ih | callGA _ _ _ _ ih | callIndGA _ _ _ _ _ _ _ ih => exact absurd rfl ((ih hs).2 _ _)
  | call _ _ _ _ _ ih1 ih2 | callInd _ _ _ _ _ _ _ _ ih1 ih2 | caught _ _ _ _ _ _ _ _ ih1 ih2 => exact ih2 (ih1 hs).1
  | resume _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 => exact ih2 (ih1 hs).1
  | callT _ _ _ _ ih | callIndT _ _ _ _ _ _ _ ih | callA _ _ _ _ ih | callIndA _ _ _ _ _ _ _ ih => exact ⟨(ih hs).1, nofun⟩
  | clearH _ _ _ _ _ _ e ih =>
    subst e
    refine ⟨by rw [Ends.low_log]; exact (ih hs).1, fun ρ R' e => ?_⟩
    rename_i R0 _ _ _ _ _ _ _
    cases R0 <;> first | exact (ih hs).2 _ _ rfl | cases e
  | ret | longjmp | exit | stop | gcEnd => exact ⟨hs, nofun⟩
  | sysX | sysOff | restoreCtx | restoreOff => first | exact ⟨hs, nofun⟩ | exact ⟨no_gc_cons id hs, nofun⟩
  | fr _ _ _ _ _ a _ ih => exact ih (by rw [stepF_w a]; exact hs)
  | fp _ _ _ _ _ _ _ a _ ih => exact ih (by rw [(stepFp_same a).1]; exact hs)
  | signals _ _ _ _ _ _ _ ih => exact ih (sigS_gc hs)
  | sys _ _ _ _ _ _ _ _ ih | serial _ _ _ _ _ ih | cpu _ _ _ _ _ _ _ ih | clone _ _ _ _ _ _ _ _ _ _ ih => exact ih (no_gc_cons id hs)
  | _ => first | (rename_i ih; exact ih hs) | (rename_i ih _; exact ih hs)

end Mvmproof
