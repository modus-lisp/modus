import A64proof.Cx
import A64proof.Own
import A64proof.Proofs.Signal
import A64proof.Proofs.BlkLoops

/-!
# A computed run is a run

`run_ok`: from a machine that is as the symbols say (`At`), if what `Cs.run` says must be so is so (`Cn.holds`), the machine goes where it says and is there as it says.
-/
namespace A64proof.Gcr
open Mvmproof A64proof

/-- The lemmas about the templates suppose a layout of the frame; these here have nothing to do with it. -/
abbrev anyLoc : Loc := ⟨80, by decide, by decide, by decide⟩
attribute [local instance] anyLoc

/-! ## The simplified expressions -/

section
variable {ρ : Vl}
@[simp] theorem Ex.w_x (i : Nat) : (Ex.x i).w ρ = ρ.x i := rfl
@[simp] theorem Ex.w_k (c : UInt64) : (Ex.k c).w ρ = c := rfl
@[simp] theorem Ex.w_add (a b : Ex) : (Ex.add a b).w ρ = a.w ρ + b.w ρ := rfl
@[simp] theorem Ex.w_sub (a b : Ex) : (Ex.sub a b).w ρ = a.w ρ - b.w ρ := rfl
@[simp] theorem Ex.w_and (a b : Ex) : (Ex.and a b).w ρ = a.w ρ &&& b.w ρ := rfl
@[simp] theorem Ex.w_or (a b : Ex) : (Ex.or a b).w ρ = a.w ρ ||| b.w ρ := rfl
@[simp] theorem Ex.w_shl (a : Ex) (n : Nat) : (Ex.shl a n).w ρ = a.w ρ <<< n.toUInt64 := rfl
@[simp] theorem Ex.w_shr (a : Ex) (n : Nat) : (Ex.shr a n).w ρ = a.w ρ >>> n.toUInt64 := rfl
@[simp] theorem Ex.w_sar (a : Ex) (n : Nat) : (Ex.sar a n).w ρ = sarW (a.w ρ) n := rfl
@[simp] theorem Ex.w_shv (a b : Ex) : (Ex.shv a b).w ρ = a.w ρ <<< (b.w ρ &&& 63) := rfl
@[simp] theorem Ex.w_ld (m a : Ex) (n : Nat) : (Ex.ld m a n).w ρ = readZ (m.mm ρ) (a.w ρ) n := rfl
@[simp] theorem Ex.mm_mem (i : Nat) : (Ex.mem i).mm ρ = ρ.m i := rfl
@[simp] theorem Ex.mm_wr (m a v : Ex) (n : Nat) : (Ex.wr m a v n).mm ρ = writeN (m.mm ρ) (a.w ρ) (v.w ρ) n := rfl

@[simp] theorem Ex.w_add' (a b : Ex) : (Ex.add' a b).w ρ = a.w ρ + b.w ρ := by
  unfold Ex.add'
  split
  · rfl
  · split
    · rename_i a c b h; show a.w ρ = a.w ρ + c + b; rw [UInt64.add_assoc, h, UInt64.add_zero]
    · rename_i a c b h; show a.w ρ + (c + b) = a.w ρ + c + b; rw [UInt64.add_assoc]
  · split
    · rename_i h; subst h; exact (UInt64.add_zero _).symm
    · rfl
  · rfl

@[simp] theorem Ex.w_sub' (a b : Ex) : (Ex.sub' a b).w ρ = a.w ρ - b.w ρ := by
  unfold Ex.sub'
  split
  · rename_i b; rw [Ex.w_add']; show a.w ρ + (0 - b) = a.w ρ - b; rw [UInt64.zero_sub, UInt64.sub_eq_add_neg]
  · rfl

@[simp] theorem Ex.w_and' (a b : Ex) : (Ex.and' a b).w ρ = a.w ρ &&& b.w ρ := by unfold Ex.and'; split <;> rfl
@[simp] theorem Ex.w_or' (a b : Ex) : (Ex.or' a b).w ρ = a.w ρ ||| b.w ρ := by
  unfold Ex.or'; split
  · split
    · rename_i h; subst h; exact UInt64.zero_or.symm
    · rfl
  · rfl

theorem Qn.now_ok {q : Qn} {b : Bool} (h : q.now = some b) : q.val ρ = b := by
  unfold Qn.now at h
  split at h <;> cases h
  · rfl
  · rfl
  · rfl
  · show decide (_ < (0 : UInt64)) = false; simp
end

/-! ## What must be so -/

def Cn.holds (ρ : Vl) : Cn → Prop
  | .q a b => a.val ρ = b
  | .dj a n b m => ∀ i : Nat, i < n → m ≤ (a.w ρ + i.toUInt64 - b.w ρ).toNat

theorem nat_u64 {i : Nat} (h : i < 2 ^ 64) : i.toUInt64.toNat = i := by
  show (UInt64.ofNat i).toNat = i
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem far_ok {c d u : UInt64} {n m : Nat} (h : Ex.apart.far n m c d = true) (hn : n ≤ 8) : ∀ i : Nat, i < n → m ≤ (u + c + i.toUInt64 - (u + d)).toNat := by
  intro i hi
  have h := of_decide_eq_true h
  have hi' : i.toUInt64.toNat = i := nat_u64 (by omega)
  have := u.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  simp only [UInt64.toNat_sub, UInt64.toNat_add, Nat.reducePow, hi'] at *; omega

theorem Ex.apart_ok {ρ : Vl} {a b : Ex} {n m : Nat} (h : a.apart n m b = true) (hn : n ≤ 8) : ∀ i : Nat, i < n → m ≤ (a.w ρ + i.toUInt64 - b.w ρ).toNat := by
  unfold Ex.apart at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, h⟩ := h; exact far_ok h hn
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, h⟩ := h
    intro i hi; have k := fun u => far_ok (u := u) h hn i hi; simp only [UInt64.add_zero] at k; exact k _
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, h⟩ := h
    intro i hi; have k := fun u => far_ok (u := u) h hn i hi; simp only [UInt64.add_zero] at k; exact k _
  · intro i hi; have := far_ok (u := 0) h hn i hi; rwa [UInt64.zero_add, UInt64.zero_add] at this
  · cases h

theorem wN_other (m : Nat → UInt8) (a v : UInt64) (w : Nat) (x : UInt64) (h : w ≤ (x - a).toNat) : writeN m a v w x.toNat = m x.toNat := writeN_out m h

theorem rZ_congr {M M' : Nat → UInt8} {a : UInt64} {w : Nat} (h : ∀ i : Nat, i < w → M (a + i.toUInt64).toNat = M' (a + i.toUInt64).toNat) : readZ M a w = readZ M' a w := by
  unfold readZ
  have : ∀ l : List Nat, (∀ i ∈ l, i < w) →
      l.foldr (fun i acc => (M (a + i.toUInt64).toNat).toNat + 256 * acc) 0 = l.foldr (fun i acc => (M' (a + i.toUInt64).toNat).toNat + 256 * acc) 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.foldr_cons]; rw [ih fun j hj => hl j (List.mem_cons_of_mem _ hj), h i (hl i List.mem_cons_self)]
  rw [this _ fun i hi => List.mem_range.mp hi]

theorem Ex.look_wr {a m b v : Ex} {n u : Nat} : a.look (.wr m b v u) n = if a = b ∧ n = 8 ∧ u = 8 then (v, []) else
    ((a.look m n).1, if a.apart n u b then (a.look m n).2 else .dj a n b u :: (a.look m n).2) := rfl

theorem Ex.look_ok {ρ : Vl} {a : Ex} {n : Nat} (hn : n ≤ 8) (m : Ex) (h : ∀ c ∈ (a.look m n).2, c.holds ρ) :
    readZ (m.mm ρ) (a.w ρ) n = (a.look m n).1.w ρ := by
  induction m with
  | wr m b v u ih =>
    rw [Ex.look_wr] at h ⊢
    by_cases c : a = b ∧ n = 8 ∧ u = 8
    · rw [if_pos c]
      obtain ⟨rfl, rfl, rfl⟩ := c
      rw [Ex.mm_wr, writeN_8, readZ_8, read64_write64]
    · rw [if_neg c] at h ⊢
      have hd : ∀ i : Nat, i < n → u ≤ (a.w ρ + i.toUInt64 - b.w ρ).toNat := by
        by_cases e : a.apart n u b = true
        · exact Ex.apart_ok e hn
        · exact h (.dj a n b u) (by dsimp only; rw [if_neg e]; exact List.mem_cons_self)
      have hr := ih fun c hc => h c (by dsimp only; split <;> simp [hc])
      dsimp only
      rw [← hr, Ex.mm_wr]
      exact rZ_congr fun i hi => wN_other _ _ _ _ _ (hd i hi)
  | _ => rfl

/-! ## The machine as the symbols say -/

def FgOk (ρ : Vl) (f : Option Fg) (m : A) : Prop := ∀ g, f = some g → ∀ c q p, g.ask c = some (q, p) → m.cond c = (q.val ρ == p)

structure At (ρ : Vl) (s : Cs) (m : A) : Prop where
  reg : ∀ i, i < 31 → m.reg i = (s.gs i).w ρ
  sp : m.sp = (s.gs 31).w ρ
  len : s.r.length = 32
  mem : m.mem = s.m.mm ρ
  tp : m.tp = ρ.x 41
  q : m.q = ρ.q
  fl : FgOk ρ s.fl m

section
variable {ρ : Vl} {s : Cs} {m : A}

theorem At.pc (h : At ρ s m) (p : UInt64) : At ρ s { m with pc := p } := ⟨h.reg, h.sp, h.len, h.mem, h.tp, h.q, h.fl⟩

theorem At.rs (h : At ρ s m) {r : Nat} (hr : r < 32) : m.rs r = (s.gs r).w ρ := by
  unfold A.rs; split
  · rename_i e; subst e; exact h.sp
  · exact h.reg r (by omega)
theorem At.rz (h : At ρ s m) {r : Nat} (hr : r < 32) : m.rz r = (s.gz r).w ρ := by
  unfold A.rz Cs.gz; split
  · rfl
  · exact h.reg r (by omega)

theorem gs_ss {i d : Nat} {e : Ex} (hl : s.r.length = 32) (hd : d < 32) : (s.ss d e).gs i = if i = d then e else s.gs i := by
  unfold Cs.gs Cs.ss
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases c : d = i
  · subst c; rw [if_pos rfl, if_pos (by omega), if_pos rfl]; rfl
  · rw [if_neg c, if_neg (fun e => c e.symm)]

theorem At.ws (h : At ρ s m) {d : Nat} {e : Ex} {w : UInt64} (hd : d < 32) (he : w = e.w ρ) : At ρ (s.ss d e) (m.ws d w) := by
  have hl : (s.ss d e).r.length = 32 := by unfold Cs.ss; rw [List.length_set]; exact h.len
  unfold A.ws; split
  · rename_i c; subst c
    exact ⟨fun i hi => by rw [gs_ss h.len hd, if_neg (by omega)]; exact h.reg i hi, by rw [gs_ss h.len hd, if_pos rfl]; exact he, hl, h.mem, h.tp, h.q, h.fl⟩
  · refine ⟨fun i hi => ?_, by rw [gs_ss h.len hd, if_neg (by omega)]; exact h.sp, hl, h.mem, h.tp, h.q, h.fl⟩
    rw [gs_ss h.len hd]; show (if i = d then w else m.reg i) = _
    split
    · exact he
    · exact h.reg i hi

theorem At.wz (h : At ρ s m) {d : Nat} {e : Ex} {w : UInt64} (hd : d < 32) (he : w = e.w ρ) : At ρ (s.sz d e) (m.wz d w) := by
  unfold Cs.sz A.wz
  by_cases c : d = 31
  · rw [if_pos c, if_pos c]; exact h
  · rw [if_neg c, if_neg c]; have := h.ws hd he; unfold A.ws at this; rwa [if_neg c] at this

theorem At.st (h : At ρ s m) {M : Ex} {g : Nat → UInt8} (he : g = M.mm ρ) : At ρ { s with m := M } { m with mem := g } :=
  ⟨h.reg, h.sp, h.len, he, h.tp, h.q, h.fl⟩

theorem At.nzcv (h : At ρ s m) {f : Fg} {F : Bool × Bool × Bool × Bool} (hf : FgOk ρ (some f) (m.setNZCV F)) : At ρ { s with fl := some f } (m.setNZCV F) :=
  ⟨h.reg, h.sp, h.len, h.mem, h.tp, h.q, hf⟩

theorem sub_flags (m : A) (x y : UInt64) : (m.setNZCV (addWithCarry x (~~~ y) true).2).z = (x == y) ∧
    (m.setNZCV (addWithCarry x (~~~ y) true).2).c = decide (y ≤ x) ∧
    ((m.setNZCV (addWithCarry x (~~~ y) true).2).n != (m.setNZCV (addWithCarry x (~~~ y) true).2).v) = slt x y := by
  refine ⟨(subF_cc x y _ rfl).1, ?_, (subF_cc x y _ rfl).2⟩
  show (addWithCarry x (~~~ y) true).2.2.2.1 = _
  rw [awc_sub]
  show decide _ = decide _
  refine decide_eq_decide.mpr ?_
  rw [toNat_not, UInt64.le_iff_toNat_le]; have := y.toNat_lt; omega

theorem fg_cmp {a b : Ex} {x y : UInt64} (ha : x = a.w ρ) (hb : y = b.w ρ) : FgOk ρ (some (.cmp a b)) (m.setNZCV (addWithCarry x (~~~ y) true).2) := by
  intro g hg c q p hq
  cases hg
  obtain ⟨h1, h2, h3⟩ := sub_flags m x y
  generalize m.setNZCV (addWithCarry x (~~~ y) true).2 = m' at h1 h2 h3
  have h3' : (m'.n == m'.v) = !slt x y := by rw [← h3]; cases m'.n <;> cases m'.v <;> rfl
  have lt1 : decide (y ≤ x) = !decide (x < y) := by
    by_cases e : y ≤ x
    · rw [decide_eq_true e, decide_eq_false (UInt64.not_lt.mpr e)]; rfl
    · rw [decide_eq_false e, decide_eq_true (UInt64.not_le.mp e)]; rfl
  have hi : (decide (y ≤ x) && !(x == y)) = decide (y < x) := by
    by_cases e : x = y
    · subst e; simp
    · have e' : x.toNat ≠ y.toNat := fun h => e (UInt64.toNat_inj.mp h)
      rw [beq_false_of_ne e, Bool.not_false, Bool.and_true]
      exact decide_eq_decide.mpr (by rw [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]; omega)
  have gt : (!slt x y && !(x == y)) = slt y x := by
    rw [slt_ival, slt_ival]
    by_cases e : x = y
    · subst e; simp
    · have e' : ival x ≠ ival y := fun h => e (ival_inj h)
      rw [beq_false_of_ne e]
      by_cases k : ival x < ival y
      · rw [decide_eq_true k, decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false k, decide_eq_true (by omega)]; rfl
  rw [lt1] at hi
  subst ha hb
  unfold Fg.ask at hq
  split at hq <;> first
    | (cases hq <;> done)
    | (rename_i e; cases e <;> cases hq <;> simp only [A.cond, h1, h2, h3', Qn.val, Nat.reduceDiv, Nat.reduceMod, hi, gt, lt1] <;> simp)

theorem fg_res {a : Ex} {x : UInt64} (ha : x = a.w ρ) {n c v : Bool} : FgOk ρ (some (.res a)) (m.setNZCV (n, x == 0, c, v)) := by
  intro g hg c q p hq
  cases hg; subst ha
  unfold Fg.ask at hq
  split at hq <;> first
    | (cases hq <;> done)
    | (rename_i e; cases e <;> cases hq <;> simp [A.cond, A.setNZCV, Qn.val])

theorem At.lod (h : At ρ s m) {t n : Nat} {a : Ex} {w p : UInt64} (ht : t < 32) (hn : n ≤ 8) (ha : w = a.w ρ) (hc : ∀ c ∈ (s.lod t a n).2, c.holds ρ) :
    At ρ (s.lod t a n).1 (({ m with pc := p } : A).wz t (readZ m.mem w n)) := by
  subst ha
  exact (h.pc p).wz ht (by rw [h.mem]; exact Ex.look_ok hn _ hc)
theorem At.sto (h : At ρ s m) {t n : Nat} {a : Ex} {w p : UInt64} (ht : t < 32) (ha : w = a.w ρ) :
    At ρ (s.sto t a n) { m with pc := p, mem := writeN m.mem w (m.rz t) n } := by
  subst ha
  exact (h.pc p).st (by rw [Ex.mm_wr, h.mem, h.rz ht])
theorem At.lod2 (h : At ρ s m) {t t2 : Nat} {a : Ex} {w p : UInt64} (ht : t < 32) (ht2 : t2 < 32) (ha : w = a.w ρ) (hc : ∀ c ∈ (s.lod2 t t2 a).2, c.holds ρ) :
    At ρ (s.lod2 t t2 a).1 ((({ m with pc := p } : A).wz t (read64 m.mem w)).wz t2 (read64 m.mem (w + 8))) := by
  subst ha
  refine ((h.pc p).wz ht ?_).wz ht2 ?_
  · rw [h.mem, ← readZ_8]; exact Ex.look_ok (Nat.le_refl _) _ fun c hc' => hc c (List.mem_append_left _ hc')
  · rw [h.mem, ← readZ_8]
    have := Ex.look_ok (ρ := ρ) (a := a.add' (.k 8)) (Nat.le_refl 8) s.m fun c hc' => hc c (List.mem_append_right _ hc')
    rwa [Ex.w_add'] at this
theorem At.sto2 (h : At ρ s m) {t t2 : Nat} {a : Ex} {w p : UInt64} (ht : t < 32) (ht2 : t2 < 32) (ha : w = a.w ρ) :
    At ρ (s.sto2 t t2 a) { m with pc := p, mem := write64 (write64 m.mem w (m.rz t)) (w + 8) (m.rz t2) } := by
  subst ha
  refine (h.pc p).st ?_
  rw [Ex.mm_wr, Ex.mm_wr, h.mem, h.rz ht, h.rz ht2, Ex.w_add']; rfl

theorem op_ok (h : At ρ s m) {o : Op2} (ho : ∀ r, o = .reg r → r < 32) : o.val m = (s.op o).w ρ := by
  cases o with
  | reg r => exact h.rz (ho r rfl)
  | imm w => rfl

theorem A.pc_wz (m : A) (d : Nat) (w : UInt64) : (m.wz d w).pc = m.pc := by unfold A.wz; split <;> rfl
theorem A.pc_ws (m : A) (d : Nat) (w : UInt64) : (m.ws d w).pc = m.pc := by unfold A.ws; split <;> rfl

theorem ex_sub {fl : Bool} {d n : Nat} {o : Op2} : exec (.addsub true fl d n o) m =
    let x := match o with | .reg _ => m.rz n | .imm _ => m.rs n
    let F := addWithCarry x (~~~ o.val m) true
    if fl then (({ m with pc := m.pc + 4 } : A).setNZCV F.2).wz d F.1 else match o with
      | .reg _ => ({ m with pc := m.pc + 4 } : A).wz d F.1 | .imm _ => ({ m with pc := m.pc + 4 } : A).ws d F.1 := by
  cases fl <;> cases o <;> rfl
theorem ex_add {d n : Nat} {o : Op2} : exec (.addsub false false d n o) m =
    let x := match o with | .reg _ => m.rz n | .imm _ => m.rs n
    let F := addWithCarry x (o.val m) false
    match o with | .reg _ => ({ m with pc := m.pc + 4 } : A).wz d F.1 | .imm _ => ({ m with pc := m.pc + 4 } : A).ws d F.1 := by
  cases o <;> rfl

theorem a1_ok (h : At ρ s m) {o : Op2} {n : Nat} (hn : n < 32) : (match o with | .reg _ => m.rz n | .imm _ => m.rs n) = (s.a1 n o).w ρ := by
  cases o with
  | reg r => exact h.rz hn
  | imm w => exact h.rs hn
theorem At.pt (h : At ρ s m) {o : Op2} {d : Nat} {e : Ex} {w : UInt64} (hd : d < 32) (he : w = e.w ρ) :
    At ρ (s.pt d e o) (match o with | .reg _ => m.wz d w | .imm _ => m.ws d w) := by
  cases o with
  | reg r => exact h.wz hd he
  | imm _ => exact h.ws hd he

theorem ofN (n : Nat) : UInt64.ofNat n = n.toUInt64 := rfl

/-- One instruction. -/
theorem ins_ok (h : At ρ s m) {i : I} (hi : rok i = true) {s' : Cs} {cs : List Cn} (e : s.ins i = some (s', cs)) (hc : ∀ c ∈ cs, c.holds ρ) :
    At ρ s' (exec i m) ∧ (exec i m).pc = m.pc + 4 := by
  have H := h.pc (m.pc + 4)
  have two : ∀ {d n : Nat} {o : Op2} {e : Ex} {w : UInt64}, d < 32 → w = e.w ρ →
      At ρ (s.pt d e o) (match o with | .reg _ => ({ m with pc := m.pc + 4 } : A).wz d w | .imm _ => ({ m with pc := m.pc + 4 } : A).ws d w) ∧
      (match o with | .reg _ => ({ m with pc := m.pc + 4 } : A).wz d w | .imm _ => ({ m with pc := m.pc + 4 } : A).ws d w : A).pc = m.pc + 4 := by
    intro d n o e w hd he
    refine ⟨H.pt hd he, ?_⟩
    cases o
    · exact A.pc_wz _ _ _
    · exact A.pc_ws _ _ _
  unfold Cs.ins at e
  split at e
  case h_1 d n o =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨⟨hd, hn⟩, ho⟩ := hi
    have hy := op_ok h (o := o) (fun r hr => by subst hr; simpa using ho)
    cases e
    rw [ex_sub]; simp only [if_true]
    exact ⟨(H.nzcv (fg_cmp (a1_ok h hn) hy)).wz hd (by rw [awc_sub, Ex.w_sub', ← a1_ok h hn, ← hy]), A.pc_wz _ _ _⟩
  case h_2 d n o =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨⟨hd, hn⟩, ho⟩ := hi
    have hy := op_ok h (o := o) (fun r hr => by subst hr; simpa using ho)
    cases e
    rw [ex_sub]; simp only [Bool.false_eq_true, if_false]
    exact two (n := n) hd (by rw [awc_sub, Ex.w_sub', ← a1_ok h hn, ← hy])
  case h_3 d n o =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨⟨hd, hn⟩, ho⟩ := hi
    have hy := op_ok h (o := o) (fun r hr => by subst hr; simpa using ho)
    cases e
    rw [ex_add]
    exact two (n := n) hd (by rw [awc_add, Ex.w_add', ← a1_ok h hn, ← hy])
  case h_4 d n o =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨⟨hd, hn⟩, ho⟩ := hi
    have hy := op_ok h (o := o) (fun r hr => by subst hr; simpa using ho)
    cases e
    have := two (n := n) (o := o) (w := m.rz n &&& o.val m) (e := (s.gz n).and' (s.op o)) hd (by rw [Ex.w_and', h.rz hn, hy])
    cases o <;> exact this
  case h_5 d n o =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨⟨hd, hn⟩, ho⟩ := hi
    have hy := op_ok h (o := o) (fun r hr => by subst hr; simpa using ho)
    cases e
    have := two (n := n) (o := o) (w := m.rz n ||| o.val m) (e := (s.gz n).or' (s.op o)) hd (by rw [Ex.w_or', h.rz hn, hy])
    cases o <;> exact this
  case h_6 d n o =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨⟨hd, hn⟩, ho⟩ := hi
    have hy := op_ok h (o := o) (fun r hr => by subst hr; simpa using ho)
    cases e
    have k : m.rz n &&& o.val m = ((s.gz n).and' (s.op o)).w ρ := by rw [Ex.w_and', h.rz hn, hy]
    have : exec (.logic .ands d n o) m = (({ m with pc := m.pc + 4 } : A).setNZCV (sgn (m.rz n &&& o.val m), (m.rz n &&& o.val m) == 0, false, false)).wz d (m.rz n &&& o.val m) := by cases o <;> rfl
    rw [this]
    exact ⟨(H.nzcv (fg_res k)).wz hd k, A.pc_wz _ _ _⟩
  case h_7 d n k =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨hd, hn⟩ := hi
    cases e; exact ⟨H.wz hd (by rw [Ex.w_shl, h.rz hn]), A.pc_wz _ _ _⟩
  case h_8 d n k =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨hd, hn⟩ := hi
    cases e; exact ⟨H.wz hd (by rw [Ex.w_shr, h.rz hn]), A.pc_wz _ _ _⟩
  case h_9 d n k =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨hd, hn⟩ := hi
    cases e; exact ⟨H.wz hd (by rw [Ex.w_sar, h.rz hn]), A.pc_wz _ _ _⟩
  case h_10 d n r =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨hd, hn, hr⟩ := hi
    cases e; exact ⟨H.wz hd (by rw [Ex.w_shv, h.rz hn, h.rz hr]), A.pc_wz _ _ _⟩
  case h_11 d i k =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    cases e; exact ⟨H.wz hi rfl, A.pc_wz _ _ _⟩
  case h_12 d i k =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    cases e; exact ⟨H.wz hi rfl, A.pc_wz _ _ _⟩
  case h_13 d i k =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    split at e
    · rename_i w hw
      cases e; exact ⟨H.wz hi (by rw [h.rz hi, hw]; rfl), A.pc_wz _ _ _⟩
    · cases e
  case h_14 t n o =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨ht, hn⟩ := hi
    cases e
    have := h.lod (p := m.pc + 4) ht (n := 8) (by decide) (a := (s.gs n).add' (.k (UInt64.ofNat o))) (w := m.rs n + UInt64.ofNat o) (by rw [Ex.w_add', h.rs hn]; rfl) hc
    rw [readZ_8] at this
    exact ⟨this, A.pc_wz _ _ _⟩
  case h_15 t n o =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨ht, hn⟩ := hi
    cases e
    exact ⟨h.sto (p := m.pc + 4) ht (n := 8) (a := (s.gs n).add' (.k (UInt64.ofNat o))) (w := m.rs n + UInt64.ofNat o) (by rw [Ex.w_add', h.rs hn]; rfl), rfl⟩
  case h_16 t n o =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨ht, hn⟩ := hi
    cases e
    have := h.lod (p := m.pc + 4) ht (n := 1) (by decide) (a := (s.gs n).add' (.k (UInt64.ofNat o))) (w := m.rs n + UInt64.ofNat o) (by rw [Ex.w_add', h.rs hn]; rfl) hc
    skip
    exact ⟨this, A.pc_wz _ _ _⟩
  case h_17 t n o =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨ht, hn⟩ := hi
    cases e
    exact ⟨h.sto (p := m.pc + 4) ht (n := 1) (a := (s.gs n).add' (.k (UInt64.ofNat o))) (w := m.rs n + UInt64.ofNat o) (by rw [Ex.w_add', h.rs hn]; rfl), rfl⟩
  case h_18 t n o =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨ht, hn⟩ := hi
    cases e
    have := h.lod (p := m.pc + 4) ht (n := 4) (by decide) (a := (s.gs n).add' (.k (UInt64.ofNat o))) (w := m.rs n + UInt64.ofNat o) (by rw [Ex.w_add', h.rs hn]; rfl) hc
    skip
    exact ⟨this, A.pc_wz _ _ _⟩
  case h_19 t n o =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨ht, hn⟩ := hi
    cases e
    exact ⟨h.sto (p := m.pc + 4) ht (n := 4) (a := (s.gs n).add' (.k (UInt64.ofNat o))) (w := m.rs n + UInt64.ofNat o) (by rw [Ex.w_add', h.rs hn]; rfl), rfl⟩
  case h_20 z t n o =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨ht, hn⟩ := hi
    split at e
    · rename_i hz
      cases e
      exact ⟨h.lod (p := m.pc + 4) ht (n := 2 ^ z) (by have := Nat.pow_le_pow_right (n := 2) (by decide) hz; omega) (a := (s.gs n).add' (.k (UInt64.ofInt o))) (w := m.rs n + UInt64.ofInt o) (by rw [Ex.w_add', h.rs hn]; rfl) hc, A.pc_wz _ _ _⟩
    · cases e
  case h_21 t t2 n o =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨ht, hn, ht2⟩ := hi
    cases e
    exact ⟨h.lod2 (p := m.pc + 4) ht ht2 (a := (s.gs n).add' (.k (UInt64.ofInt o))) (w := m.rs n + UInt64.ofInt o) (by rw [Ex.w_add', h.rs hn]; rfl) hc, by show ((A.wz _ _ _).wz _ _).pc = _; rw [A.pc_wz, A.pc_wz]⟩
  case h_22 t t2 n o =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨ht, hn, ht2⟩ := hi
    cases e
    exact ⟨h.sto2 (p := m.pc + 4) ht ht2 (a := (s.gs n).add' (.k (UInt64.ofInt o))) (w := m.rs n + UInt64.ofInt o) (by rw [Ex.w_add', h.rs hn]; rfl), rfl⟩
  case h_23 t t2 n o =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨ht, hn, ht2⟩ := hi
    cases e
    exact ⟨(h.sto2 (p := m.pc + 4) ht ht2 (a := (s.gs n).add' (.k (UInt64.ofInt o))) (w := m.rs n + UInt64.ofInt o) (by rw [Ex.w_add', h.rs hn]; rfl)).ws hn (by rw [Ex.w_add', h.rs hn]; rfl), A.pc_ws _ _ _⟩
  case h_24 t t2 n o =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨ht, hn, ht2⟩ := hi
    cases e
    exact ⟨(h.sto2 (p := m.pc + 4) ht ht2 (h.rs hn)).ws hn (by rw [Ex.w_add', h.rs hn]; rfl), A.pc_ws _ _ _⟩
  case h_25 t t2 n o =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨ht, hn, ht2⟩ := hi
    cases e
    exact ⟨(h.lod2 (p := m.pc + 4) ht ht2 (h.rs hn) hc).ws hn (by rw [Ex.w_add', h.rs hn]; rfl), by show (A.ws _ _ _).pc = _; rw [A.pc_ws, A.pc_wz, A.pc_wz]⟩
  case h_26 t n =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨ht, hn⟩ := hi
    cases e
    have := h.lod (p := m.pc + 4) ht (n := 8) (by decide) (h.rs hn) hc
    rw [readZ_8] at this
    exact ⟨this, A.pc_wz _ _ _⟩
  case h_27 r t n =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨ht, hn, hr⟩ := hi
    cases e
    exact ⟨(h.sto (p := m.pc + 4) ht (n := 8) (h.rs hn)).wz hr rfl, A.pc_wz _ _ _⟩
  case h_28 t =>
    simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    cases e; exact ⟨H.wz hi h.tp, A.pc_wz _ _ _⟩
  · cases e; exact ⟨H, rfl⟩
  · cases e; exact ⟨H, rfl⟩
  · cases e

/-! ## Steps -/

/-- The routine's words are at `A`, and `T` is what they say. -/
structure RtAx (code : List UInt32) (base A : Nat) (W : List UInt32) (T : List I) : Prop where
  ge : base ≤ A
  al : (A - base) % 4 = 0
  at_ : ∀ i, i < W.length → code[(A - base) / 4 + i]? = W[i]?
  top : A + 4 * W.length < 2 ^ 64
  dec : decAll W = some T
/-- And there is no LDAXR or STLXR in it. -/
structure RtAt (code : List UInt32) (base A : Nat) (W : List UInt32) (T : List I) : Prop extends RtAx code base A W T where
  nx : T.any isEx = false
instance {code : List UInt32} {base A : Nat} {W : List UInt32} {T : List I} : CoeOut (RtAt code base A W T) (RtAx code base A W T) := ⟨RtAt.toRtAx⟩

/-- `m'` is `m` some steps later. -/
def Go (code : List UInt32) (base : Nat) (m m' : A) : Prop := ∃ k, A64proof.run code base k m = some m'
theorem Go.refl {code : List UInt32} {base : Nat} (m : A) : Go code base m m := ⟨0, rfl⟩
theorem Go.trans {code : List UInt32} {base : Nat} {a b c : A} : Go code base a b → Go code base b c → Go code base a c
  | ⟨k, h⟩, ⟨l, g⟩ => ⟨k + l, by rw [run_add, h]; exact g⟩
theorem Go.one {code : List UInt32} {base : Nat} {a b : A} (h : mstep code base a = some b) : Go code base a b := ⟨1, by simp only [A64proof.run, h, Option.bind_some]⟩

theorem decAll_get : ∀ {W : List UInt32} {T : List I}, decAll W = some T → ∀ {i : Nat} {x : I}, T[i]? = some x → ∃ w, W[i]? = some w ∧ decode w.toNat = some x
  | [], T, h, i, x, hx => by
    have : T = [] := by simpa [decAll] using h.symm
    subst this; simp at hx
  | w :: W, T, h, i, x, hx => by
    simp only [decAll, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, T', hT, rfl⟩ := h
    cases i with
    | zero => cases hx; exact ⟨w, rfl, hy⟩
    | succ i => exact decAll_get (W := W) hT hx

section
variable {code : List UInt32} {base A : Nat} {W : List UInt32} {T : List I}

theorem RtAx.step (hT : RtAx code base A W T) {m : A64proof.A} {pc : Nat} {i : I} (hi : T[pc]? = some i) (hp : m.pc = UInt64.ofNat (A + 4 * pc)) :
    mstep code base m = some (exec i m) := by
  obtain ⟨w, hw, hd⟩ := decAll_get hT.dec hi
  have hl : pc < W.length := (List.getElem?_eq_some_iff.mp hw).1
  have hge := hT.ge; have hal := hT.al; have htop := hT.top
  have e : m.pc.toNat = A + 4 * pc := by rw [hp, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have f : fetch code base m.pc.toNat = some w := by
    unfold fetch; rw [e, if_pos ⟨by omega, by omega⟩, show (A + 4 * pc - base) / 4 = (A - base) / 4 + pc by omega, hT.at_ pc hl, hw]
  unfold mstep; rw [f]; simp only [hd]

theorem pc_next (pc : Nat) : UInt64.ofNat (A + 4 * pc) + 4 = UInt64.ofNat (A + 4 * (pc + 1)) := by
  rw [show A + 4 * (pc + 1) = A + 4 * pc + 4 by omega, UInt64.ofNat_add (A + 4 * pc)]; rfl

theorem pc_tgt {pc u : Nat} {off : Int} (h : tgt pc off = some u) : UInt64.ofNat (A + 4 * pc) + UInt64.ofInt (4 * off) = UInt64.ofNat (A + 4 * u) := by
  unfold tgt at h; split at h
  · rename_i hp
    cases h
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.ofInt, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    omega
  · cases h

theorem go_ok {q : Qn} {p g : Bool} {or or' : List Bool} {cs : List Cn} (h : q.go p or = some (g, or', cs)) (hc : ∀ c ∈ cs, c.holds ρ) : (q.val ρ == p) = g := by
  unfold Qn.go at h
  split at h
  · rename_i a ha; cases h; rw [Qn.now_ok ha]
  · split at h
    · cases h
    · cases h
      have : q.val ρ = (g == p) := hc _ (List.mem_singleton.mpr rfl)
      rw [this]; cases g <;> cases p <;> rfl

/-- A word of a routine that is not followed: no instruction of `Cs.step`'s. -/
abbrev hole : I := .brr 0
/-- One step, of a routine of which only this instruction need be known. -/
theorem step_ok1 (hA : ρ.x 40 = UInt64.ofNat A) {pc pc' : Nat} {s s' : Cs} {or or' : List Bool} {cs : List Cn} {m : A64proof.A}
    (hT : ∀ {i : I}, T[pc]? = some i → i ≠ hole → mstep code base m = some (exec i m)) (hp : m.pc = UInt64.ofNat (A + 4 * pc)) (H : At ρ s m) (e : Cs.step T pc s or = some (pc', s', or', cs)) (hc : ∀ c ∈ cs, c.holds ρ) :
    ∃ m', mstep code base m = some m' ∧ m'.pc = UInt64.ofNat (A + 4 * pc') ∧ At ρ s' m' := by
  unfold Cs.step at e
  split at e
  · cases e
  · rename_i off hi
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨u, hu, rfl, rfl, rfl, rfl⟩ := e
    exact ⟨_, hT hi nofun, by show m.pc + _ = _; rw [hp]; exact pc_tgt hu, H.pc _⟩
  · rename_i off hi
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨u, hu, rfl, rfl, rfl, rfl⟩ := e
    refine ⟨_, hT hi nofun, by show m.pc + _ = _; rw [hp]; exact pc_tgt hu, ?_⟩
    have := (H.pc (m.pc + UInt64.ofInt (4 * off))).ws (d := 30) (e := wayTo (pc + 1)) (w := m.pc + 4) (by decide)
      (by rw [hp, pc_next]; show _ = ρ.x 40 + UInt64.ofNat (4 * (pc + 1)); rw [hA, ← UInt64.ofNat_add])
    exact this
  · rename_i n hi
    split at e
    · cases e
    rename_i hn
    have hn : n < 32 := Decidable.not_not.mp hn
    split at e
    · rename_i w hw
      split at e
      · rename_i h4
        cases e
        refine ⟨_, hT hi nofun, ?_, H.pc _⟩
        show m.rz n = _
        rw [H.rz hn, hw]
        show ρ.x 40 + w = _
        rw [hA, show A + 4 * (w.toNat / 4) = A + w.toNat by omega, UInt64.ofNat_add, UInt64.ofNat_toNat]
      · cases e
    · cases e
  · rename_i c off hi
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨q, p⟩, ⟨f, hf, ha⟩, ⟨g, or2, cs2⟩, hg, e⟩ := e
    have k := H.fl f hf c q p ha
    dsimp only at e
    split at e
    · rename_i gt
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨u, hu, rfl, rfl, rfl, rfl⟩ := e
      refine ⟨_, hT hi nofun, ?_, ?_⟩
      all_goals simp only [exec]; rw [if_pos (by rw [k, go_ok hg hc, gt])]
      · show m.pc + _ = _; rw [hp]; exact pc_tgt hu
      · exact H.pc _
    · rename_i gf
      cases e
      refine ⟨_, hT hi nofun, ?_, ?_⟩
      all_goals simp only [exec]; rw [if_neg (by rw [k, go_ok hg hc]; exact gf)]
      · show m.pc + 4 = _; rw [hp]; exact pc_next pc
      · exact H.pc _
  · rename_i t off hi
    split at e
    · cases e
    rename_i hn
    have hn : t < 32 := Decidable.not_not.mp hn
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨g, or2, cs2⟩, hg, e⟩ := e
    dsimp only at e
    have k : (m.rz t = 0) ↔ g = true := by
      have cc : ∀ c ∈ cs2, c.holds ρ := by
        split at e
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e; obtain ⟨u, hu, rfl, rfl, rfl, rfl⟩ := e; exact hc
        · cases e; exact hc
      rw [← go_ok hg cc, H.rz hn]
      show _ ↔ (((s.gz t).w ρ == 0) == true) = true
      simp
    split at e
    · rename_i gt
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨u, hu, rfl, rfl, rfl, rfl⟩ := e
      refine ⟨_, hT hi nofun, ?_, ?_⟩
      all_goals simp only [exec]; rw [if_pos (k.mpr gt)]
      · show m.pc + _ = _; rw [hp]; exact pc_tgt hu
      · exact H.pc _
    · rename_i gf
      cases e
      refine ⟨_, hT hi nofun, ?_, ?_⟩
      all_goals simp only [exec]; rw [if_neg fun q => gf (k.mp q)]
      · show m.pc + 4 = _; rw [hp]; exact pc_next pc
      · exact H.pc _
  · rename_i t off hi
    split at e
    · cases e
    rename_i hn
    have hn : t < 32 := Decidable.not_not.mp hn
    split at e
    · rename_i w hw
      have ew : m.rz t = w := by rw [H.rz hn, hw]; rfl
      split at e
      · rename_i h4
        cases e
        refine ⟨_, hT hi nofun, ?_, ?_⟩
        all_goals simp only [exec]; rw [if_pos (by rw [ew]; exact h4)]
        · show m.pc + 4 = _; rw [hp]; exact pc_next pc
        · exact H.pc _
      · rename_i h4
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
        obtain ⟨u, hu, rfl, rfl, rfl, rfl⟩ := e
        refine ⟨_, hT hi nofun, ?_, ?_⟩
        all_goals simp only [exec]; rw [if_neg (by rw [ew]; exact h4)]
        · show m.pc + _ = _; rw [hp]; exact pc_tgt hu
        · exact H.pc _
    · cases e
  · rename_i i _ _ _ _ _ _ hi
    split at e
    · rename_i hr
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨⟨s2, cs2⟩, h2, rfl, rfl, rfl, rfl⟩ := e
      obtain ⟨h1, h3⟩ := ins_ok H hr h2 hc
      exact ⟨_, hT hi (fun q => by subst q; cases hr), by rw [h3, hp]; exact pc_next pc, h1⟩
    · cases e
theorem step_ok (hT : RtAx code base A W T) (hA : ρ.x 40 = UInt64.ofNat A) {pc pc' : Nat} {s s' : Cs} {or or' : List Bool} {cs : List Cn} {m : A64proof.A}
    (hp : m.pc = UInt64.ofNat (A + 4 * pc)) (H : At ρ s m) (e : Cs.step T pc s or = some (pc', s', or', cs)) (hc : ∀ c ∈ cs, c.holds ρ) :
    ∃ m', mstep code base m = some m' ∧ m'.pc = UInt64.ofNat (A + 4 * pc') ∧ At ρ s' m' := step_ok1 hA (fun hi _ => hT.step hi hp) hp H e hc

/-- **A computed run is a run.** -/
theorem run_ok (hT : RtAx code base A W T) (hA : ρ.x 40 = UInt64.ofNat A) {stop : List Nat} : ∀ (n pc : Nat) (s : Cs) (or : List Bool) (m : A64proof.A),
    m.pc = UInt64.ofNat (A + 4 * pc) → At ρ s m → (∀ c ∈ (Cs.run T stop n pc s or).2.2, c.holds ρ) →
    ∃ m', Go code base m m' ∧ m'.pc = UInt64.ofNat (A + 4 * (Cs.run T stop n pc s or).1) ∧ At ρ (Cs.run T stop n pc s or).2.1 m'
  | 0, pc, s, or, m, hp, H, _ => ⟨m, .refl m, hp, H⟩
  | n + 1, pc, s, or, m, hp, H, hc => by
    unfold Cs.run at hc ⊢
    cases e : Cs.step T pc s or with
    | none => exact ⟨m, .refl m, hp, H⟩
    | some r =>
      obtain ⟨pc', s', or', cs⟩ := r
      rw [e] at hc
      dsimp only at hc ⊢
      by_cases st : stop.contains pc' = true
      · rw [if_pos st] at hc ⊢
        obtain ⟨m', h1, h2, h3⟩ := step_ok hT hA hp H e hc
        exact ⟨m', .one h1, h2, h3⟩
      · rw [if_neg st] at hc ⊢
        obtain ⟨m', h1, h2, h3⟩ := step_ok hT hA hp H e fun c h => hc c (List.mem_append_left _ h)
        obtain ⟨m2, g1, g2, g3⟩ := run_ok hT hA n pc' s' or' m' h2 h3 fun c h => hc c (List.mem_append_right _ h)
        exact ⟨m2, .trans (.one h1) g1, g2, g3⟩

/-- The same with the run's value. -/
theorem goes_ok (hT : RtAx code base A W T) (hA : ρ.x 40 = UInt64.ofNat A) {stop : List Nat} {pc : Nat} {s : Cs} {or : List Bool} {m : A64proof.A} {pc' : Nat} {s' : Cs} {cs : List Cn}
    (e : Cs.goes T stop pc s or = (pc', s', cs)) (hp : m.pc = UInt64.ofNat (A + 4 * pc)) (H : At ρ s m) (hc : ∀ c ∈ cs, c.holds ρ) :
    ∃ m', Go code base m m' ∧ m'.pc = UInt64.ofNat (A + 4 * pc') ∧ At ρ s' m' := by
  have := run_ok (stop := stop) hT hA 2000 pc s or m hp H
  rw [show Cs.run T stop 2000 pc s or = _ from e] at this
  exact this hc
end
end
end A64proof.Gcr
