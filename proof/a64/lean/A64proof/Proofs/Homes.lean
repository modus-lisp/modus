import A64proof.Proofs.HomeOps

/-!
# A function with frame slots in registers runs as the one without

`HomesOk hs C P P'`: `P'` is `P`, but in each function `f` the slots of `hs f` are in the registers `hs f` says: a read or a write of one is a move
(`Ins.movH`), and the entry copies an argument to its register (`Ins.enterH`).  No instruction of `f` names such a register, and `f` has none that lets another frame or the
kernel see its registers (`quiet`).  `C f pc` is what the slot cache knows before instruction `pc`: a read may be from a register that is there.

`runs_homes`: to a run of `P` there is one of `P'` that ends alike.  Then what is proved of `P'` in the machine (`function_returns`) speaks of `P`.
-/

namespace A64proof
open Mvmproof

/-- The registers that stand for slots. -/
def HV (hs : List (Nat × Nat)) : Nat → Bool := fun v => hs.any fun p => p.2 == v

theorem HV_range {hs : List (Nat × Nat)} (h : okHs hs) {v : Nat} (hv : HV hs v = true) : 9 ≤ v ∧ v ≤ 13 := by
  obtain ⟨p, hp, e⟩ := List.any_eq_true.mp hv
  have := h p hp; rw [eq_of_beq e] at this; exact this

theorem HV_off {hs : List (Nat × Nat)} (h : okHs hs) {v : Nat} (hv : ¬ (9 ≤ v ∧ v ≤ 13)) : HV hs v = false :=
  Bool.eq_false_iff.mpr fun e => hv (HV_range h e)

theorem HV_lookup {hs : List (Nat × Nat)} {i h : Nat} (e : hs.lookup i = some h) : HV hs h = true :=
  List.any_eq_true.mpr ⟨_, lookup_mem e, beq_self_eq_true _⟩

def SIns.quiet (H : Nat → Bool) : SIns → Prop
  | .push r => H r = false
  | .pop d => H d = false
  | .mov d s => H d = false ∧ H s = false
  | .nargs _ => True

/-- The instruction names no register of `hs`; one that lets others see the registers is only in a function with none. -/
def quiet (hs : List (Nat × Nat)) : Ins → Prop
  | .op o | .br o _ => (∀ v ∈ uses o, HV hs v = false) ∧ ∀ v ∈ defs o, HV hs v = false
  | .bchk x d a _ => HV hs x = false ∧ HV hs d = false ∧ HV hs a = false
  | .fr (.push r) => HV hs r = false
  | .fr (.pop d) => HV hs d = false
  | .fr (.slotRef d i) => HV hs d = false ∧ hs.lookup i = none
  | .fr (.slotSet i q) => HV hs q = false ∧ hs.lookup i = none
  | .call _ | .callC _ | .ret | .stop _ | .trap _ | .look _ | .other _ => True
  | .callInd q | .setCenv q | .getCenv q => HV hs q = false
  | .x o => (∀ v ∈ o.uses, HV hs v = false) ∧ ∀ d, o.dst = some d → HV hs d = false
  | .f o => (∀ v ∈ o.uses, HV hs v = false) ∧ ∀ d, dstF o = some d → HV hs d = false
  | .b o => (∀ v ∈ o.uses, HV hs v = false) ∧ HV hs o.dst = false
  | .lane o => ∀ v ∈ o.uses, HV hs v = false
  | .blk o => ∀ v ∈ o.uses, HV hs v = false
  | .cold pre _ post _ => (∀ i ∈ pre, i.quiet (HV hs)) ∧ ∀ i ∈ post, i.quiet (HV hs)
  | _ => hs = []

/-- An instruction, and what is there for it. -/
inductive IRel (hs : List (Nat × Nat)) (C : Cache) : Ins → Ins → Prop
  | same {i} : quiet hs i → IRel hs C i i
  | ref {d i h v} : hs.lookup i = some h → HV hs d = false → v = h ∨ ((i, v) ∈ C ∧ okReg v ∧ HV hs v = false) → IRel hs C (.fr (.slotRef d i)) (.movH d v)
  | set {i q h} : hs.lookup i = some h → HV hs q = false → IRel hs C (.fr (.slotSet i q)) (.movH h q)
  | enter {np} : IRel hs C (.fr (.enter np)) (.enterH np hs)

structure HomesOk (hs : Nat → List (Nat × Nat)) (C : Nat → Nat → Cache) (P P' : Prog) : Prop where
  ptr : P'.ptr = P.ptr
  thk : P'.thk = P.thk
  pad : P'.pad = P.pad
  lab : P'.lab = P.lab
  sig : P'.sig = P.sig
  gen : P'.gen = P.gen
  stw : P'.stw = P.stw
  site : P'.site = P.site
  ok : ∀ f, okHs (hs f)
  inj : ∀ f i j h, (hs f).lookup i = some h → (hs f).lookup j = some h → i = j
  fn : ∀ f F, P.fn f = some F → ∃ F', P'.fn f = some F' ∧ F'.n = F.n ∧ ∀ pc i, F.body[pc]? = some i → ∃ i', F'.body[pc]? = some i' ∧ IRel (hs f) (C f pc) i i'
  cch0 : ∀ f, C f 0 = []
  cchN : ∀ f (F : Fn) (pc : Nat) (i : Ins), P.fn f = some F → hs f ≠ [] → F.body[pc]? = some i → ∀ e ∈ C f (pc + 1), e ∈ (C f pc).next i
  cchB : ∀ f (F : Fn) (pc : Nat) (i : Ins) (t : Nat), P.fn f = some F → hs f ≠ [] → F.body[pc]? = some i →
    (∃ o, i = Ins.br o t) ∨ (∃ x d a, i = Ins.bchk x d a t) ∨ (∃ p g q, i = Ins.cold p g q t) → C f t = []
  /-- where a call of the program's function behind an instruction may come: the cache holds no vreg it does not give back -/
  cchG : ∀ f (F : Fn) (pc : Nat) (o : XOp), P.fn f = some F → hs f ≠ [] → F.body[pc]? = some (.x o) →
    (∃ k d a b g, o.gen = some (k, d, a, b) ∧ P.gen k = some g) ∨ (∃ off q, o = .poll off q ∧ P.stw = true) → ∀ e ∈ C f (pc + 1), e.2 ≤ 16

/-! ## The two states -/

/-- `B'`, `K'` of the function with its slots in registers, and `B`, `K` of the one without. -/
def Rel (hs : List (Nat × Nat)) (B : Act) (K : Nat → Bool) (B' : Act) (K' : Nat → Bool) : Prop :=
  ∃ r sl, B' = ovB (HV hs) r sl B ∧ (∀ v, HV hs v = false → K' v = K v) ∧ (∀ i, hs.lookup i = none → sl i = B.slot i) ∧
    ∀ i h w, hs.lookup i = some h → B.slot i = some w → K' h = false ∧ r h = w

/-- With no slot in a register they are the same. -/
theorem Rel.eq {B B' : Act} {K K' : Nat → Bool} (h : Rel [] B K B' K') : B' = B ∧ K' = K := by
  obtain ⟨r, sl, rfl, h1, h2, -⟩ := h
  refine ⟨?_, funext fun v => h1 v rfl⟩
  have : sl = B.slot := funext fun i => h2 i rfl
  subst this; rfl

theorem Rel.refl {hs : List (Nat × Nat)} {B : Act} {K : Nat → Bool} (h : hs = [] ∨ ∀ i, B.slot i = none) : Rel hs B K B K :=
  ⟨B.s.reg, B.slot, by
    have : (fun v => if HV hs v then B.s.reg v else B.s.reg v) = B.s.reg := funext fun v => by split <;> rfl
    unfold ovB ov; rw [this], fun _ _ => rfl, fun _ _ => rfl, fun i q w e e' => by
    rcases h with rfl | h
    · cases e
    · rw [h] at e'; cases e'⟩

/-- Two states of a run that has ended: the same but in V9-V13. -/
def Alike (s : S) (K : Nat → Bool) (s' : S) (K' : Nat → Bool) : Prop :=
  s'.mem = s.mem ∧ ∀ v, ¬ (9 ≤ v ∧ v ≤ 13) → s'.reg v = s.reg v ∧ K' v = K v

/-- The two ends. -/
def RE (hs : List (Nat × Nat)) : End → End → Prop
  | .ret s K w gs, .ret s' K' w' gs' => Alike s K s' K' ∧ w' = w ∧ gs' = gs
  | .thr d s Kt B KB w gs, .thr d' s' Kt' B' KB' w' gs' => d' = d ∧ s' = s ∧ Kt' = Kt ∧ w' = w ∧ gs' = gs ∧ Rel hs B KB B' KB'
  | .exit c s w, .exit c' s' w' => c' = c ∧ s'.mem = s.mem ∧ w' = w
  | .stop i s K w, .stop i' s' K' w' => i' = i ∧ Alike s K s' K' ∧ w' = w
  | .away a M B KB w gs, .away a' M' B' KB' w' gs' => a' = a ∧ M' = M ∧ w' = w ∧ gs' = gs ∧ Rel hs B KB B' KB'
  | .coll s K w gs W, .coll s' K' w' gs' W' => Alike s K s' K' ∧ w' = w ∧ gs' = gs ∧ ∀ x, W false x → ∃ h, W' h x
  | _, _ => False

theorem RE.over {hs hs' : List (Nat × Nat)} {R R' : End} (h : RE hs R R') (ho : R.over = true) : RE hs' R R' ∧ R'.over = true := by
  cases R <;> cases ho <;> cases R' <;> first | exact ⟨h, rfl⟩ | cases h

/-- A collection before both. -/
theorem RE.aft {hs : List (Nat × Nat)} {R R' : End} (n : Nat) (h : RE hs R R') : RE hs (R.aft n) (R'.aft n) := by
  cases R <;> cases R' <;> first | exact h | cases h; done | skip
  · obtain ⟨a, b, c⟩ := h; exact ⟨a, b, by rw [c]⟩
  · obtain ⟨a, b, c, d, e, f⟩ := h; exact ⟨a, b, c, d, by rw [e], f⟩
  · obtain ⟨a, b, c, d, e⟩ := h; exact ⟨a, b, c, by rw [d], e⟩
  · obtain ⟨a, b, c, d⟩ := h; exact ⟨a, b, by rw [c], d⟩
theorem RE.afts {hs : List (Nat × Nat)} {R R' : End} (h : RE hs R R') : ∀ gs, RE hs (R.afts gs) (R'.afts gs)
  | [] => h
  | n :: gs => (RE.afts h gs).aft n

variable {hs : List (Nat × Nat)} {B B1 : Act} {K K' K1 K1' : Nat → Bool} {r : Nat → UInt64} {sl : Nat → Option UInt64}

theorem Alike.ov {s : S} (h : okHs hs) (hk : ∀ v, HV hs v = false → K' v = K v) : Alike s K (ov (HV hs) r s) K' :=
  ⟨rfl, fun v hv => ⟨ov_reg (HV_off h hv), hk v (HV_off h hv)⟩⟩

/-- An instruction that leaves the slots and the registers of `hs` as they are. -/
theorem Rel.step (h2 : ∀ i, hs.lookup i = none → sl i = B.slot i) (h3 : ∀ i h w, hs.lookup i = some h → B.slot i = some w → K' h = false ∧ r h = w)
    (e : B1.slot = B.slot) (k1 : ∀ v, HV hs v = false → K1' v = K1 v) (k2 : ∀ v, HV hs v = true → K1' v = K' v) : Rel hs B1 K1 (ovB (HV hs) r sl B1) K1' :=
  ⟨r, sl, rfl, k1, fun i hi => (h2 i hi).trans (by rw [e]), fun i q w e1 e2 => by
    rw [e] at e2; obtain ⟨a, b⟩ := h3 i q w e1 e2; exact ⟨(k2 q (HV_lookup e1)).trans a, b⟩⟩

/-- `kill` and its like look at one register at a time. -/
theorem kill_at {d v : Nat} (h : K' v = K v) : kill K' d v = kill K d v := by unfold kill; rw [h]
theorem kill_off {d v : Nat} (ho : okHs hs) (hd : HV hs d = false) (hv : HV hs v = true) : kill K d v = K v := by
  have h1 := HV_range ho hv
  have h2 : v ≠ d := fun e => by rw [e, hd] at hv; cases hv
  have h3 : v ≠ other d := by unfold other; split; omega; split <;> omega
  unfold kill; rw [if_neg h2, if_neg h3]
theorem kU_at {d v : Nat} (h : K' v = K v) : kU K' d v = kU K d v := by unfold kU; rw [h]
theorem kU_off {d v : Nat} (ho : okHs hs) (hd : HV hs d = false) (hv : HV hs v = true) : kU K d v = K v := by
  have h1 := HV_range ho hv
  have h2 : v ≠ d := fun e => by rw [e, hd] at hv; cases hv
  have h3 : v ≠ other d := by unfold other; split; omega; split <;> omega
  simp [kU, h2, h3]
theorem kAfter_at {o : Op} {v : Nat} (h : K' v = K v) : kAfter o K' v = kAfter o K v := by unfold kAfter kdef; rw [h]
theorem kAfter_off {o : Op} {v : Nat} (ho : okHs hs) (hd : ∀ d ∈ defs o, HV hs d = false) (hv : HV hs v = true) : kAfter o K v = K v := by
  have h1 : v ∉ defs o := fun e => by rw [hd v e] at hv; cases hv
  have h2 : kO o v = false := by
    unfold kO
    cases e : defs o with
    | nil => rfl
    | cons d ds =>
      dsimp only
      by_cases ha : aliasMov o = true
      · rw [if_pos ha]
      · rw [if_neg ha]; exact kill_off (K := fun _ => false) ho (hd d (by rw [e]; exact .head _)) hv
  simp [kAfter, kdef, h1, h2]

/-- What `Runs` keeps true of the slot cache, in a function that has slots in registers. -/
def J (hs : List (Nat × Nat)) (C : Cache) (B : Act) (K : Nat → Bool) : Prop := hs = [] ∨ CInv C B K

/-! ## A collection -/

/-- The registers that stand for slots are changed as the slots are. -/
theorem Rel.mv {B' : Act} (ho : okHs hs) (h : Rel hs B K B' K') (g : Gc) : Rel hs (B.mv g) K (B'.mv g) K' := by
  obtain ⟨r, sl, rfl, h1, h2, h3⟩ := h
  refine ⟨fun v => g.ρ (r v), fun i => (sl i).map g.ρ, ?_, h1, fun i hi => congrArg _ (h2 i hi), fun i q w e1 e2 => ?_⟩
  · have : g.reg (ov (HV hs) r B.s).reg = fun v => if HV hs v then g.ρ (r v) else g.reg B.s.reg v := funext fun v => by
      cases hv : HV hs v with
      | true => have := HV_range ho hv; unfold Gc.reg; rw [ite_eq_right (by omega), ite_eq_right (by omega), ov_home hv]; rfl
      | false => unfold Gc.reg; rw [ov_reg hv]; rfl
    unfold Act.mv; simp only [ovB, this]; rfl
  · obtain ⟨w', e, rfl⟩ := Option.map_eq_some_iff.mp e2
    obtain ⟨a, b⟩ := h3 i q w' e1 e
    exact ⟨a, congrArg g.ρ b⟩

theorem Rel.mvs {gc : Nat → Gc} (ho : okHs hs) : ∀ (gs : List Nat) {B B' : Act}, Rel hs B K B' K' → Rel hs (B.mvs gc gs) K (B'.mvs gc gs) K'
  | [], _, _, h => h
  | n :: gs, _, _, h => Rel.mvs ho gs (h.mv ho (gc n))

theorem Rel.gcd {B' : Act} (ho : okHs hs) (h : Rel hs B K B' K') (g : Gc) : Rel hs (B.gcd g) K (B'.gcd g) K' := by
  have hw : B'.w = B.w := by obtain ⟨_, _, rfl, _⟩ := h; rfl
  obtain ⟨r, sl, e, h⟩ := h.mv ho g
  exact ⟨r, sl, by unfold Act.gcd; rw [e, hw]; rfl, h⟩

theorem Rel.trapd {B' : Act} (ho : okHs hs) (h : Rel hs B K B' K') (g : Gc) : Rel hs (B.trapd g) (kill K 16) (B'.trapd g) (kill K' 16) := by
  have hw : B'.w = B.w := by obtain ⟨_, _, rfl, _⟩ := h; rfl
  obtain ⟨r, sl, e, h1, h2, h3⟩ := h.mv ho g
  have h16 := HV_off ho (v := 16) (by omega)
  have h19 := HV_off ho (v := 19) (by omega)
  refine ⟨r, sl, ?_, fun v hv => kill_at (h1 v hv), h2, fun i q w e1 e2 => ?_⟩
  · unfold Act.trapd
    rw [e, hw, show (ovB (HV hs) r sl (B.mv g)).s.reg 19 = _ from ov_reg h19]
    unfold ovB ov S.clobber S.set
    simp only [Act.mk.injEq, S.mk.injEq, and_true, true_and]
    funext v
    by_cases c : v = 16
    · subst c; simp [upd, h16]
    · simp only [upd, ite_eq_right c]
  · obtain ⟨a, b⟩ := h3 i q w e1 e2
    have q1 := HV_range ho (HV_lookup e1)
    exact ⟨kill_keep a (by omega) (by show q ≠ 0; omega), b⟩

theorem Rel.stack {B' : Act} (h : Rel hs B K B' K') : B'.stack = B.stack := by obtain ⟨_, _, rfl, _⟩ := h; rfl

/-! ## A frame instruction -/

/-- `slotRef` of a slot in a register: the move finds the word there. -/
theorem rel_ref {C : Cache} {n d i h v : Nat} {B2 : Act} (ho : okHs hs) (h1 : ∀ v, HV hs v = false → K' v = K v) (h2 : ∀ i, hs.lookup i = none → sl i = B.slot i)
    (h3 : ∀ i h w, hs.lookup i = some h → B.slot i = some w → K' h = false ∧ r h = w) (hC : J hs C B K)
    (hi : hs.lookup i = some h) (hd : HV hs d = false) (hv : v = h ∨ ((i, v) ∈ C ∧ okReg v ∧ HV hs v = false)) (hst : stepF n K B (.slotRef d i) = some B2) :
    okReg v ∧ K' v = false ∧ Rel hs B2 (kill K d) ((ovB (HV hs) r sl B).set d ((ovB (HV hs) r sl B).s.reg v)) (kill K' d) := by
  simp only [stepF] at hst
  split at hst
  · cases hsl : B.slot i with
    | none => rw [hsl] at hst; cases hst
    | some w =>
      rw [hsl] at hst; cases hst
      have key : okReg v ∧ K' v = false ∧ (ov (HV hs) r B.s).reg v = w := by
        rcases hv with rfl | ⟨a, b, c⟩
        · obtain ⟨a, b⟩ := h3 i v w hi hsl
          have := HV_range ho (HV_lookup hi)
          exact ⟨by unfold okReg; omega, a, (ov_home (HV_lookup hi)).trans b⟩
        · rcases hC with rfl | hC
          · cases hi
          · obtain ⟨x, y⟩ := hC _ a w hsl
            exact ⟨b, (h1 v c).trans x, (ov_reg c).trans y⟩
      refine ⟨key.1, key.2.1, ?_⟩
      rw [show (ovB (HV hs) r sl B).s.reg v = w from key.2.2]
      have e : (ovB (HV hs) r sl B).set d w = ovB (HV hs) r sl (B.set d w) := by
        unfold Act.set ovB; simp only [ov_set hd]
      rw [e]
      exact Rel.step (B1 := B.set d w) h2 h3 rfl (fun x hx => kill_at (h1 x hx)) fun x hx => kill_off ho hd hx
  · cases hst

/-- A write to a home leaves the other registers' marks. -/
theorem k99_ne {K2 : Nat → Bool} {h v : Nat} (hh : 9 ≤ h ∧ h ≤ 13) (hv : v ≠ h) (e : K2 = kill K' h ∨ K2 = kU K' h) : k99 h K' K2 v = K' v := by
  have ho : other h = 99 := by unfold other; rw [if_neg (by omega), if_neg (by omega)]
  unfold k99; split
  · rfl
  · rename_i h1
    have : v ≠ 99 := fun e => h1 ⟨e, hh⟩
    rcases e with rfl | rfl
    · unfold kill; rw [ho, if_neg hv, if_neg this]
    · simp [kU, ho, hv, this]

theorem ov_setH {H : Nat → Bool} {s : S} {h : Nat} (hh : H h = true) (w : UInt64) : (ov H r s).set h w = ov H (upd r h w) s := by
  unfold S.set ov upd; congr 1; funext v
  by_cases e : v = h
  · subst e; simp [hh]
  · simp [e]

/-- Slot `i`, which has the register `h`, gets a word. -/
theorem rel_put {i h : Nat} (ho : okHs hs) (inj : ∀ i j h, hs.lookup i = some h → hs.lookup j = some h → i = j) (hi : hs.lookup i = some h)
    (h1 : ∀ v, HV hs v = false → K' v = K v) (h2 : ∀ i, hs.lookup i = none → sl i = B.slot i)
    (h3 : ∀ i h w, hs.lookup i = some h → B.slot i = some w → K' h = false ∧ r h = w) :
    (∀ w, Rel hs { B with slot := fun j => if j = i then some w else B.slot j } K ((ovB (HV hs) r sl B).set h w) (k99 h K' (kill K' h))) ∧
      Rel hs { B with slot := fun j => if j = i then none else B.slot j } K (ovB (HV hs) r sl B) (k99 h K' (kU K' h)) := by
  have hh := HV_range ho (HV_lookup hi)
  have off : ∀ {x}, HV hs x = false → x ≠ h := fun hx e => by rw [e, HV_lookup hi] at hx; cases hx
  have hj : ∀ {j}, hs.lookup j = none → j ≠ i := fun e e' => by rw [e', hi] at e; cases e
  refine ⟨fun w => ⟨upd r h w, sl, ?_, fun x hx => (k99_ne hh (off hx) (.inl rfl)).trans (h1 x hx), fun j e => by
      show sl j = if j = i then _ else _
      rw [if_neg (hj e)]; exact h2 j e, fun j q x e e' => ?_⟩,
    ⟨r, sl, rfl, fun x hx => (k99_ne hh (off hx) (.inr rfl)).trans (h1 x hx), fun j e => by
      show sl j = if j = i then _ else _
      rw [if_neg (hj e)]; exact h2 j e, fun j q x e e' => ?_⟩⟩
  · unfold Act.set ovB; simp only [ov_setH (HV_lookup hi)]
  · change (if j = i then _ else _) = _ at e'
    split at e'
    · rename_i ej; subst ej; cases e'; rw [hi] at e; cases e
      refine ⟨?_, by simp [upd]⟩
      unfold k99; rw [if_neg (by omega)]; simp [kill]
    · rename_i ej
      have hq : q ≠ h := fun eq => ej (inj j i h (eq ▸ e) hi)
      obtain ⟨a, b⟩ := h3 j q x e e'
      exact ⟨(k99_ne hh hq (.inl rfl)).trans a, by simp [upd, hq, b]⟩
  · change (if j = i then _ else _) = _ at e'
    split at e'
    · cases e'
    · rename_i ej
      have hq : q ≠ h := fun eq => ej (inj j i h (eq ▸ e) hi)
      obtain ⟨a, b⟩ := h3 j q x e e'
      exact ⟨(k99_ne hh hq (.inr rfl)).trans a, b⟩

/-- A slot that has none. -/
theorem rel_putN {i : Nat} {o : Option UInt64} (hi : hs.lookup i = none)
    (h1 : ∀ v, HV hs v = false → K' v = K v) (h2 : ∀ i, hs.lookup i = none → sl i = B.slot i)
    (h3 : ∀ i h w, hs.lookup i = some h → B.slot i = some w → K' h = false ∧ r h = w) :
    Rel hs { B with slot := fun j => if j = i then o else B.slot j } K { ovB (HV hs) r sl B with slot := fun j => if j = i then o else sl j } K' :=
  ⟨r, fun j => if j = i then o else sl j, rfl, h1, fun j e => by
    show (if j = i then _ else _) = if j = i then _ else _
    split; rfl; exact h2 j e, fun j q x e e' => by
    change (if j = i then _ else _) = _ at e'
    split at e'
    · rename_i ej; rw [ej, hi] at e; cases e
    · exact h3 j q x e e'⟩

/-- The entry's copies. -/
theorem rel_enter {B' : Act} (ho : okHs hs) (inj : ∀ i j h, hs.lookup i = some h → hs.lookup j = some h → i = j) (hR : Rel hs B K B' K') : ∀ k,
    Rel hs { B with slot := enterSlots B.up B.slot k } K (enterHS hs B' K' k).1 (enterHS hs B' K' k).2
  | 0 => hR
  | k + 1 => by
    have hup : B'.up = B.up := by obtain ⟨_, _, rfl, _⟩ := hR; rfl
    obtain ⟨r, sl, e, h1, h2, h3⟩ := rel_enter ho inj hR k
    unfold enterHS; rw [e, hup]
    cases hl : hs.lookup (4 + k) with
    | none => exact rel_putN (B := { B with slot := enterSlots B.up B.slot k }) hl h1 h2 h3
    | some h =>
      have := rel_put (B := { B with slot := enterSlots B.up B.slot k }) ho inj hl h1 h2 h3
      cases hw : B.up[k]?.join with
      | none => simp only [enterSlots, hw]; exact this.2
      | some w => simp only [enterSlots, hw]; exact this.1 w

/-! ## Pushes and pops -/

theorem known_ov {H : Nat → Bool} {s : S} {q : Nat} (hq : H q = false) (hk : K' q = K q) : known K' (ov H r s) q = known K s q := by
  unfold known; rw [hk, ov_reg hq]

theorem pop_ov {H : Nat → Bool} {n d : Nat} (hd : H d = false) : stepF n K' (ovB H r sl B) (.pop d) = (stepF n K B (.pop d)).map (ovB H r sl) := by
  obtain ⟨s, st, _, _, _, _, _, _, _⟩ := B
  cases st with
  | nil => rfl
  | cons w st => cases w with
    | none => rfl
    | some w => simp only [stepF, ovB, Act.set, ov_set hd, Option.map_some]

theorem stepF_pop_slot {n d : Nat} (h : stepF n K B (.pop d) = some B1) : B1.slot = B.slot := by
  obtain ⟨s, st, _, _, _, _, _, _, _⟩ := B
  cases st with
  | nil => cases h
  | cons w st => cases w <;> cases h <;> rfl

theorem kPop_at {d v : Nat} (h : K' v = K v) : kF K' (ovB (HV hs) r sl B) (.pop d) v = kF K B (.pop d) v := by
  simp only [kF, show (ovB (HV hs) r sl B).stack = B.stack from rfl]; split
  · exact kU_at h
  · exact kill_at h
theorem kPop_off {d v : Nat} (ho : okHs hs) (hd : HV hs d = false) (hv : HV hs v = true) : kF K B (.pop d) v = K v := by
  simp only [kF]; split
  · exact kU_off ho hd hv
  · exact kill_off ho hd hv

theorem line_homes {E : Env} {D : Nat} {l : List SIns} (ho : okHs hs) (h : Line E D l B K B1 K1) : (∀ i ∈ l, i.quiet (HV hs)) → ∀ B' K', Rel hs B K B' K' →
    ∃ B1' K1', Line E D l B' K' B1' K1' ∧ Rel hs B1 K1 B1' K1' := by
  induction h with
  | nil => intro _ B' K' hR; exact ⟨_, _, .nil, hR⟩
  | push hr hs' _ ih =>
    intro hq B' K' ⟨r, sl, e, h1, h2, h3⟩; subst e
    have q := hq _ (.head _)
    obtain ⟨B2, K2, a, b⟩ := ih (fun i hi => hq i (.tail _ hi)) _ _ (Rel.step (K1' := K') h2 h3 rfl h1 fun _ _ => rfl)
    refine ⟨B2, K2, .push hr hs' ?_, b⟩
    rw [show known K' (ovB (HV hs) r sl _).s _ = _ from known_ov q (h1 _ q)]; exact a
  | pop hr hst _ ih =>
    intro hq B' K' ⟨r, sl, e, h1, h2, h3⟩; subst e
    have q := hq _ (.head _)
    obtain ⟨B2, K2, a, b⟩ := ih (fun i hi => hq i (.tail _ hi)) _ _ (Rel.step (K1' := kF K' (ovB (HV hs) r sl _) (.pop _)) h2 h3 (stepF_pop_slot hst)
      (fun x hx => kPop_at (h1 x hx)) fun x hx => kPop_off ho q hx)
    exact ⟨B2, K2, .pop hr (by rw [pop_ov q, hst]; rfl) a, b⟩
  | @mov B K d s l B2 K2 hd hs' hk _ ih =>
    intro hq B' K' ⟨r, sl, e, h1, h2, h3⟩; subst e
    obtain ⟨q1, q2⟩ := hq _ (.head _)
    obtain ⟨B2, K2, a, b⟩ := ih (fun i hi => hq i (.tail _ hi)) _ _ (Rel.step (K1' := kAfter (.mov d s) K') h2 h3 rfl
      (fun x hx => kAfter_at (h1 x hx)) fun x hx => kAfter_off ho (fun y hy => by rw [List.mem_singleton.mp hy]; exact q1) hx)
    refine ⟨B2, K2, .mov hd hs' ((h1 _ q2).trans hk) ?_, b⟩
    simp only [ovB, ov_reg q2, ov_set q1]; exact a
  | @movU B K d s l B2 K2 hd hs' hk _ ih =>
    intro hq B' K' ⟨r, sl, e, h1, h2, h3⟩; subst e
    obtain ⟨q1, q2⟩ := hq _ (.head _)
    obtain ⟨B2, K2, a, b⟩ := ih (fun i hi => hq i (.tail _ hi)) _ _ (Rel.step (K1' := kU K' d) h2 h3 rfl
      (fun x hx => kU_at (h1 x hx)) fun x hx => kU_off ho q1 hx)
    exact ⟨B2, K2, .movU hd hs' ((h1 _ q2).trans hk) a, b⟩
  | nargs hn ht hO _ ih =>
    intro hq B' K' ⟨r, sl, e, h1, h2, h3⟩; subst e
    obtain ⟨B2, K2, a, b⟩ := ih (fun i hi => hq i (.tail _ hi)) _ _ (Rel.step (K1' := K') h2 h3 rfl h1 fun _ _ => rfl)
    exact ⟨B2, K2, .nargs hn ht hO a, b⟩

/-! ## Calls -/

theorem goIn_ov (ho : okHs hs) (up : List (Option UInt64)) : (ovB (HV hs) r sl B).goIn up = B.goIn up := by
  have : inReg (ov (HV hs) r B.s).reg = inReg B.s.reg := funext fun v => by
    unfold inReg; split
    · rfl
    · exact ov_reg (HV_off ho (by omega))
  simp only [Act.goIn, inS, ovB]; rw [this]; rfl

theorem kIn_ov (ho : okHs hs) (h1 : ∀ v, HV hs v = false → K' v = K v) : kIn K' = kIn K := funext fun v => by
  unfold kIn
  by_cases hv : 9 ≤ v ∧ v ≤ 15
  · simp [hv]
  · rw [h1 v (HV_off ho (by omega))]

theorem back_ov {s s' : S} {w : List Ev} {Kr Kr' : Nat → Bool} (ho : okHs hs) (h : Alike s Kr s' Kr') : backA (ovB (HV hs) r sl B) s' w = ovB (HV hs) r sl (backA B s w) := by
  obtain ⟨hm, h⟩ := h
  have : (fun v => if 4 ≤ v ∧ v ≤ 15 then (ov (HV hs) r B.s).reg v else s'.reg v) = fun v => if HV hs v then r v else if 4 ≤ v ∧ v ≤ 15 then B.s.reg v else s.reg v := funext fun v => by
    cases hv : HV hs v with
    | true => have := HV_range ho hv; rw [if_pos (by omega), ov_home hv]; rfl
    | false =>
      rw [ov_reg hv]; split
      · rfl
      · exact (h v (by omega)).1
  unfold backA; rw [hm]; simp only [ovB, this]; rfl

theorem rel_back {s s' : S} {w : List Ev} {Kr Kr' : Nat → Bool} (ho : okHs hs) (h1 : ∀ v, HV hs v = false → K' v = K v) (h2 : ∀ i, hs.lookup i = none → sl i = B.slot i)
    (h3 : ∀ i h w, hs.lookup i = some h → B.slot i = some w → K' h = false ∧ r h = w) (h : Alike s Kr s' Kr') :
    Rel hs (backA B s w) (kBack K Kr) (backA (ovB (HV hs) r sl B) s' w) (kBack K' Kr') := by
  rw [back_ov ho h]
  refine Rel.step h2 h3 rfl (fun x hx => ?_) fun x hx => ?_
  · unfold kBack; split
    · exact h1 x hx
    · split
      · exact (h.2 x (by omega)).2
      · rfl
  · have := HV_range ho hx
    unfold kBack; rw [if_pos (by omega)]

theorem gen_ov {E : Env} {a b : Nat} (ho : okHs hs) (ha : HV hs a = false) (hb : HV hs b = false) : genU E (ovB (HV hs) r sl B) a b = ovB (HV hs) r sl (genU E B a b) := by
  have : (fun v => if v = 0 then (ov (HV hs) r B.s).reg a else if v = 1 then (ov (HV hs) r B.s).reg b else (ov (HV hs) r B.s).reg v) =
      fun v => if HV hs v then r v else if v = 0 then B.s.reg a else if v = 1 then B.s.reg b else B.s.reg v := funext fun v => by
    rw [ov_reg ha, ov_reg hb]
    cases hv : HV hs v with
    | true => have := HV_range ho hv; rw [if_neg (by omega), if_neg (by omega), ov_home hv]; rfl
    | false => rw [ov_reg hv]; rfl
  unfold genU genB; simp only [ovB, this]; rfl

theorem rel_gen {E : Env} {a b : Nat} (ho : okHs hs) (ha : HV hs a = false) (hb : HV hs b = false) (h1 : ∀ v, HV hs v = false → K' v = K v) (h2 : ∀ i, hs.lookup i = none → sl i = B.slot i)
    (h3 : ∀ i h w, hs.lookup i = some h → B.slot i = some w → K' h = false ∧ r h = w) : Rel hs (genU E B a b) (kGen K) (genU E (ovB (HV hs) r sl B) a b) (kGen K') := by
  rw [gen_ov ho ha hb]
  refine Rel.step h2 h3 rfl (fun x hx => by unfold kGen; rw [h1 x hx]) fun x hx => ?_
  have := HV_range ho hx
  unfold kGen; rw [if_neg (by omega), if_neg (by omega)]

theorem rel_got {d : Nat} {s s' : S} {w : List Ev} {Kr Kr' : Nat → Bool} (ho : okHs hs) (hd : HV hs d = false) (h1 : ∀ v, HV hs v = false → K' v = K v)
    (h2 : ∀ i, hs.lookup i = none → sl i = B.slot i) (h3 : ∀ i h w, hs.lookup i = some h → B.slot i = some w → K' h = false ∧ r h = w) (h : Alike s Kr s' Kr') :
    Rel hs (gotA B d s w) (kGot K Kr d) (gotA (ovB (HV hs) r sl B) d s' w) (kGot K' Kr' d) := by
  obtain ⟨hm, h⟩ := h
  have e : (upd (fun v => if v ≤ 16 then (ov (HV hs) r B.s).reg v else s'.reg v) d (s'.reg 16)) =
      fun v => if HV hs v then r v else upd (fun v => if v ≤ 16 then B.s.reg v else s.reg v) d (s.reg 16) v := funext fun v => by
    rw [(h 16 (by omega)).1]
    cases hv : HV hs v with
    | true =>
      have := HV_range ho hv
      have hne : v ≠ d := fun e => by rw [e, hd] at hv; cases hv
      simp only [upd, if_neg hne, if_pos (show v ≤ 16 by omega), ov_home hv, if_true]
    | false =>
      simp only [upd, ov_reg hv]
      by_cases hvd : v = d
      · simp [hvd]
      · by_cases h16 : v ≤ 16
        · simp [hvd, h16]
        · simp [hvd, h16, (h v (by omega)).1]
  have e' : gotA (ovB (HV hs) r sl B) d s' w = ovB (HV hs) r sl (gotA B d s w) := by unfold gotA; rw [hm]; simp only [ovB, e]; rfl
  rw [e']
  refine Rel.step h2 h3 rfl (fun x hx => ?_) fun x hx => ?_
  · refine kill_at ?_
    show (if _ then _ else _) = if _ then _ else _
    split
    · exact h1 x hx
    · exact (h x (by omega)).2
  · have := HV_range ho hx
    refine (kill_off ho hd hx).trans ?_
    show (if _ then _ else _) = _
    rw [if_pos (by omega)]

/-- The same three, of two states. -/
theorem Rel.back {B' : Act} {s s' : S} {w : List Ev} {Kr Kr' : Nat → Bool} (ho : okHs hs) (hR : Rel hs B K B' K') (h : Alike s Kr s' Kr') :
    Rel hs (backA B s w) (kBack K Kr) (backA B' s' w) (kBack K' Kr') := by
  obtain ⟨r, sl, rfl, h1, h2, h3⟩ := hR; exact rel_back ho h1 h2 h3 h
theorem Rel.got {B' : Act} {d : Nat} {s s' : S} {w : List Ev} {Kr Kr' : Nat → Bool} (ho : okHs hs) (hd : HV hs d = false) (hR : Rel hs B K B' K') (h : Alike s Kr s' Kr') :
    Rel hs (gotA B d s w) (kGot K Kr d) (gotA B' d s' w) (kGot K' Kr' d) := by
  obtain ⟨r, sl, rfl, h1, h2, h3⟩ := hR; exact rel_got ho hd h1 h2 h3 h

end A64proof
