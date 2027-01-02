import A64proof.Check
import A64proof.Proofs.HomeRuns

/-!
# Does a program with slots in registers do what the bytecode says?  A check, and its proof

`HImg` is an image made at run time: each function with its bytecode, which of its slots are in registers, and what the slot cache knows of the bytecode's
slots.  `img` is what should be in memory (`Img.placedB` looks), with the slot accesses rewritten (`homeIns`); `prog` is the bytecode.  When `homesB` says
`true`, `HomesOk` holds (`homesB_sound`).
-/

namespace A64proof
open Mvmproof

def SIns.quietB (H : Nat → Bool) : SIns → Bool
  | .push r => !H r
  | .pop d => !H d
  | .mov d s => !H d && !H s
  | .nargs _ => true

def offB (hs : List (Nat × Nat)) (l : List Nat) : Bool := l.all fun v => !HV hs v
def dstB (hs : List (Nat × Nat)) : Option Nat → Bool
  | some d => !HV hs d
  | none => true

def quietB (hs : List (Nat × Nat)) : Ins → Bool
  | .op o | .br o _ => offB hs (uses o) && offB hs (defs o)
  | .bchk x d a _ => offB hs [x, d, a]
  | .fr (.push r) => !HV hs r
  | .fr (.pop d) => !HV hs d
  | .fr (.slotRef d i) => !HV hs d && (hs.lookup i).isNone
  | .fr (.slotSet i q) => !HV hs q && (hs.lookup i).isNone
  | .call _ | .callC _ | .ret | .stop _ | .trap _ | .look _ | .other _ => true
  | .callInd q | .setCenv q | .getCenv q => !HV hs q
  | .x o => offB hs o.uses && dstB hs o.dst
  | .f o => offB hs o.uses && dstB hs (dstF o)
  | .b o => offB hs o.uses && !HV hs o.dst
  | .lane o => offB hs o.uses
  | .blk o => offB hs o.uses
  | .cold pre _ post _ => (pre.all (SIns.quietB (HV hs))) && post.all (SIns.quietB (HV hs))
  | _ => hs.isEmpty

theorem offB_sound {hs : List (Nat × Nat)} {l : List Nat} (h : offB hs l = true) : ∀ v ∈ l, HV hs v = false := fun v hv => by
  simpa using List.all_eq_true.mp h v hv
theorem dstB_sound {hs : List (Nat × Nat)} {o : Option Nat} (h : dstB hs o = true) : ∀ d, o = some d → HV hs d = false := fun d e => by
  subst e; simpa [dstB] using h
theorem quietS_sound {H : Nat → Bool} {l : List SIns} (h : l.all (SIns.quietB H) = true) : ∀ i ∈ l, i.quiet H := fun i hi => by
  have := List.all_eq_true.mp h i hi
  cases i <;> simpa [SIns.quietB, SIns.quiet] using this

theorem quietB_sound {hs : List (Nat × Nat)} {i : Ins} (h : quietB hs i = true) : quiet hs i := by
  cases i with
  | fr o => cases o <;> simpa [quietB, quiet] using h
  | cold p g q t => simp only [quietB, Bool.and_eq_true] at h; exact ⟨quietS_sound h.1, quietS_sound h.2⟩
  | op o | br o t => simp only [quietB, Bool.and_eq_true] at h; exact ⟨offB_sound h.1, offB_sound h.2⟩
  | x o => simp only [quietB, Bool.and_eq_true] at h; exact ⟨offB_sound h.1, dstB_sound h.2⟩
  | f o => simp only [quietB, Bool.and_eq_true] at h; exact ⟨offB_sound h.1, dstB_sound h.2⟩
  | b o => simp only [quietB, Bool.and_eq_true] at h; exact ⟨offB_sound h.1, by simpa using h.2⟩
  | lane o => exact offB_sound h
  | blk o => exact offB_sound h
  | bchk x d a t =>
    have := offB_sound h
    exact ⟨this x (by simp), this d (by simp), this a (by simp)⟩
  | _ => first
    | exact trivial
    | exact List.isEmpty_iff.mp h
    | (simpa [quietB, quiet] using h)

theorem quiet_nil (i : Ins) : quiet [] i := by
  cases i with
  | fr o => cases o <;> first | exact rfl | exact ⟨rfl, rfl⟩
  | cold p g q t => exact ⟨fun i _ => by cases i <;> first | exact trivial | exact rfl | exact ⟨rfl, rfl⟩, fun i _ => by cases i <;> first | exact trivial | exact rfl | exact ⟨rfl, rfl⟩⟩
  | bchk => exact ⟨rfl, rfl, rfl⟩
  | _ => first
    | exact trivial
    | exact rfl
    | exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    | exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
    | exact ⟨fun _ _ => rfl, rfl⟩
    | exact fun _ _ => rfl

/-- The instruction the translator makes words for.  `via`: the register the slot cache had for the slot. -/
def homeIns (hs : List (Nat × Nat)) (via : Option Nat) (i : Ins) : Ins :=
  match i with
  | .fr (.slotRef d s) => match hs.lookup s with
    | some h => .movH d (via.getD h)
    | none => i
  | .fr (.slotSet s q) => match hs.lookup s with
    | some h => .movH h q
    | none => i
  | .fr (.enter np) => if hs.isEmpty then i else .enterH np hs
  | i => i

def homeB (hs : List (Nat × Nat)) (C : Cache) (via : Option Nat) (i : Ins) : Bool :=
  match i with
  | .fr (.slotRef d s) => !HV hs d && match hs.lookup s, via with
    | some _, some v => C.contains (s, v) && decide (okReg v) && !HV hs v
    | _, _ => true
  | .fr (.slotSet _ q) => !HV hs q
  | .fr (.enter _) => true
  | i => quietB hs i

theorem homeB_sound {hs : List (Nat × Nat)} {C : Cache} {via : Option Nat} {i : Ins} (h : homeB hs C via i = true) : IRel hs C i (homeIns hs via i) := by
  cases i with
  | fr o =>
    cases o with
    | slotRef d s =>
      simp only [homeB, Bool.and_eq_true, Bool.not_eq_true'] at h
      unfold homeIns; dsimp only
      cases hl : hs.lookup s with
      | none => exact .same ⟨h.1, hl⟩
      | some x =>
        refine .ref hl h.1 ?_
        cases via with
        | none => exact .inl rfl
        | some v =>
          have h2 := h.2
          rw [hl] at h2
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, decide_eq_true_eq] at h2
          exact .inr ⟨h2.1.1, h2.1.2, h2.2⟩
    | slotSet s q =>
      simp only [homeB, Bool.not_eq_true'] at h
      unfold homeIns; dsimp only
      cases hl : hs.lookup s with
      | none => exact .same ⟨h, hl⟩
      | some x => exact .set hl h
    | enter np =>
      unfold homeIns; dsimp only
      split
      · rename_i e; exact .same (List.isEmpty_iff.mp e)
      · exact .enter
    | _ => exact .same (quietB_sound h)
  | _ => exact .same (quietB_sound h)

theorem homeIns_nil (via : Option Nat) (i : Ins) : homeIns [] via i = i := by
  cases i with
  | fr o => cases o <;> rfl
  | _ => rfl

/-! ## An image -/

/-- `f`: the bytecode, where the words are, and the slot cache of what is in memory.  `src` is the slot cache of the bytecode. -/
structure HomeF where
  f : FnI
  hs : List (Nat × Nat) := []
  src : Array Cache := #[]
  via : Array (Option Nat) := #[]
  deriving Inhabited

def HomeF.fn (h : HomeF) : FnI := { h.f with body := h.f.body.mapIdx fun pc i => homeIns h.hs (h.via.getD pc none) i }

structure HImg where
  code : Code
  base : Nat
  fns : Array HomeF
  gen : Gen → Option Nat := fun _ => none
  stw : Bool := false
  thks : Array (Nat × Thk) := #[]
  reds : Array Nat := #[]

namespace HImg

/-- What is in memory. -/
def img (I : HImg) : Img := { code := I.code, base := I.base, fns := I.fns.map HomeF.fn, gen := I.gen, stw := I.stw, thks := I.thks, reds := I.reds }
/-- The bytecode. -/
def prog (I : HImg) : Prog := { I.img.prog with fn := fun f => I.fns[f]?.map fun h => ⟨h.f.n, h.f.body.toList⟩ }
def hs (I : HImg) (f : Nat) : List (Nat × Nat) := (I.fns[f]?.map (·.hs)).getD []
def src (I : HImg) (f i : Nat) : Cache := ((I.fns[f]?.map (·.src)).getD #[]).getD i []

def genB (I : HImg) (C : Cache) : Ins → Bool
  | .x o => (match o.gen with
      | some (k, _) => (I.gen k).isNone
      | none => true) && (match o with | .poll _ _ => !I.stw | _ => true) || C.all fun e => decide (e.2 ≤ 16)
  | _ => true

def fnB (I : HImg) (h : HomeF) : Bool :=
  (h.src.getD 0 []).isEmpty && decide (okHs h.hs) && (h.hs.all fun p => h.hs.all fun q => p.2 != q.2 || p.1 == q.1) &&
    (h.hs.isEmpty || (List.range h.f.body.size).all fun pc => match h.f.body[pc]? with
      | some i => homeB h.hs (h.src.getD pc []) (h.via.getD pc none) i && ((h.src.getD (pc + 1) []).all fun e => ((h.src.getD pc []).next i).contains e) &&
          Img.tgtB (fun t => h.src.getD t []) i && I.genB (h.src.getD (pc + 1) []) i
      | none => true)

def homesB (I : HImg) : Bool := I.fns.all (I.fnB ·)

theorem homesB_sound {I : HImg} (h : I.homesB = true) : HomesOk I.hs I.src I.prog I.img.prog := by
  have key : ∀ {f : Nat} {H : HomeF}, I.fns[f]? = some H → I.fnB H = true := fun {f H} e => by
    obtain ⟨hl, e⟩ := Array.getElem?_eq_some_iff.mp e
    subst e; exact Array.all_eq_true.mp h f hl
  have ehs : ∀ {f : Nat} {H : HomeF}, I.fns[f]? = some H → I.hs f = H.hs := fun e => by unfold hs; rw [e]; rfl
  have esr : ∀ {f : Nat} {H : HomeF}, I.fns[f]? = some H → ∀ i, I.src f i = H.src.getD i [] := fun e i => by unfold src; rw [e]; rfl
  have none' : ∀ {f : Nat}, I.fns[f]? = none → I.hs f = [] ∧ ∀ i, I.src f i = [] := fun e => ⟨by unfold hs; rw [e]; rfl, fun i => by unfold src; rw [e]; simp⟩
  have fnE : ∀ {f : Nat} {F : Fn}, I.prog.fn f = some F → ∃ H, I.fns[f]? = some H ∧ F = ⟨H.f.n, H.f.body.toList⟩ := fun {f F} e => by
    obtain ⟨H, a, b⟩ := Option.map_eq_some_iff.mp e; exact ⟨H, a, b.symm⟩
  have parts : ∀ {f : Nat} {H : HomeF}, I.fns[f]? = some H → (H.src.getD 0 []) = [] ∧ okHs H.hs ∧ (∀ p ∈ H.hs, ∀ q ∈ H.hs, p.2 = q.2 → p.1 = q.1) ∧
      (H.hs ≠ [] → ∀ pc i, H.f.body[pc]? = some i → homeB H.hs (H.src.getD pc []) (H.via.getD pc none) i = true ∧
        (∀ e ∈ H.src.getD (pc + 1) [], e ∈ (H.src.getD pc []).next i) ∧ Img.tgtB (fun t => H.src.getD t []) i = true ∧ I.genB (H.src.getD (pc + 1) []) i = true) := by
    intro f H e
    have k := key e
    simp only [fnB, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at k
    obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := k
    refine ⟨k1, k2, fun p hp q hq e => ?_, fun hne pc i hi => ?_⟩
    · have := List.all_eq_true.mp (List.all_eq_true.mp k3 p hp) q hq
      simpa [e] using this
    · simp only [Bool.or_eq_true, List.isEmpty_iff, hne, false_or] at k4
      have := List.all_eq_true.mp k4 pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hi).1)
      rw [hi] at this
      simp only [Bool.and_eq_true] at this
      obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := this
      exact ⟨a, fun e he => by simpa using List.all_eq_true.mp b e he, c, d⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun f => ?_, fun f i j x a b => ?_, fun f F e => ?_, fun f => ?_, fun f F pc i e hne hi => ?_, fun f F pc i t e hne hi ht => ?_, fun f F pc o e hne hi hg => ?_⟩
  · cases e : I.fns[f]? with
    | none => rw [(none' e).1]; exact fun _ h => nomatch h
    | some H => rw [ehs e]; exact (parts e).2.1
  · cases e : I.fns[f]? with
    | none => rw [(none' e).1] at a; cases a
    | some H =>
      rw [ehs e] at a b
      exact (parts e).2.2.1 _ (lookup_mem a) _ (lookup_mem b) rfl
  · obtain ⟨H, eH, rfl⟩ := fnE e
    refine ⟨⟨H.f.n, H.fn.body.toList⟩, ?_, rfl, fun pc i hi => ?_⟩
    · show ((I.fns.map HomeF.fn)[f]?).map _ = _
      rw [Array.getElem?_map, eH]; rfl
    · have hi : H.f.body[pc]? = some i := by rw [← Array.getElem?_toList]; exact hi
      refine ⟨homeIns H.hs (H.via.getD pc none) i, ?_, ?_⟩
      · show H.fn.body.toList[pc]? = _
        rw [Array.getElem?_toList]; unfold HomeF.fn
        rw [Array.getElem?_mapIdx, hi]; rfl
      · rw [ehs eH, esr eH]
        by_cases hne : H.hs = []
        · rw [hne, homeIns_nil]; exact .same (quiet_nil i)
        · exact homeB_sound ((parts eH).2.2.2 hne pc i hi).1
  · cases e : I.fns[f]? with
    | none => exact (none' e).2 0
    | some H => rw [esr e]; exact (parts e).1
  all_goals
    obtain ⟨H, eH, rfl⟩ := fnE e
    rw [ehs eH] at hne
    change H.f.body.toList[pc]? = _ at hi
    rw [Array.getElem?_toList] at hi
    obtain ⟨p1, p2, p3, p4⟩ := (parts eH).2.2.2 hne pc _ hi
  · intro x; rw [esr eH, esr eH]; exact p2 x
  · rw [esr eH]
    rcases ht with ⟨o, rfl⟩ | ⟨x, d, a, rfl⟩ | ⟨p, g, q, rfl⟩ <;> exact List.isEmpty_iff.mp p3
  · intro x hx; rw [esr eH] at hx
    unfold genB at p4; dsimp only at p4
    rcases Bool.or_eq_true _ _ ▸ p4 with h | h
    · exfalso
      rw [Bool.and_eq_true] at h
      rcases hg with ⟨k, d, a, b, g, h1, h2⟩ | ⟨off, q, rfl, h2⟩
      · have h2 : I.gen k = some g := h2
        have := h.1; rw [h1] at this; simp [h2] at this
      · have h2 : I.stw = true := h2
        have := h.2; simp [h2] at this
    · exact of_decide_eq_true (List.all_eq_true.mp h x hx)

/-- A function with no slot in a register is in memory as it is. -/
theorem img_fn {I : HImg} {f : Nat} {H : HomeF} (e : I.fns[f]? = some H) (h : H.hs = []) : I.img.prog.fn f = some ⟨H.f.n, H.f.body.toList⟩ := by
  show ((I.fns.map HomeF.fn)[f]?).map _ = _
  rw [Array.getElem?_map, e]
  have : H.f.body.mapIdx (fun pc i => homeIns H.hs (H.via.getD pc none) i) = H.f.body := by
    apply Array.ext
    · simp
    · intro i h1 h2; simp [h, homeIns_nil]
  show some (Fn.mk H.f.n (H.f.body.mapIdx fun pc i => homeIns H.hs (H.via.getD pc none) i).toList) = _
  rw [this]

end HImg
end A64proof
