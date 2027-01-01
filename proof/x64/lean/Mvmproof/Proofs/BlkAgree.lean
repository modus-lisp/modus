import Mvmproof.Proofs.BlkGc

/-! # The block operations on two memories, and outside their span -/
namespace Mvmproof
variable [Gca]

/-- The memories agree on `O`. -/
def AgreeOn (O : UInt64 → Prop) (N N' : Nat → UInt8) : Prop := ∀ y, O y → N y.toNat = N' y.toNat
/-- `n` bytes from `a` on are in `O`. -/
def InO (O : UInt64 → Prop) (a : UInt64) (n : Nat) : Prop := ∀ i : Nat, i < n → O (a + i.toUInt64)
/-- Address `x` is none of the `n` from `a` on. -/
def OutOf (a : UInt64) (n : Nat) (x : Nat) : Prop := ∀ i : Nat, i < n → (a + i.toUInt64).toNat ≠ x

section
variable {O : UInt64 → Prop} {N N' : Nat → UInt8} {a s v : UInt64} {w n x : Nat}

theorem InO.head (h : InO O a (w * (n + 1))) : InO O a w := fun i hi => h i (by
  rw [Nat.mul_succ]; omega)
theorem InO.tail (h : InO O a (w * (n + 1))) : InO O (a + UInt64.ofNat w) (w * n) := fun i hi => by
  have := h (w + i) (by rw [Nat.mul_succ]; omega)
  rw [UInt64.add_assoc]
  rwa [show (w + i).toUInt64 = UInt64.ofNat w + i.toUInt64 from UInt64.ofNat_add _ _] at this
theorem OutOf.head (h : OutOf a (w * (n + 1)) x) : OutOf a w x := fun i hi => h i (by rw [Nat.mul_succ]; omega)
theorem OutOf.tail (h : OutOf a (w * (n + 1)) x) : OutOf (a + UInt64.ofNat w) (w * n) x := fun i hi => by
  have := h (w + i) (by rw [Nat.mul_succ]; omega)
  rw [UInt64.add_assoc]
  rwa [show (w + i).toUInt64 = UInt64.ofNat w + i.toUInt64 from UInt64.ofNat_add _ _] at this

theorem AgreeOn.readZ (h : AgreeOn O N N') (hs : InO O a w) : readZ N a w = readZ N' a w := readZ_congr fun i hi => h _ (hs i hi)
theorem AgreeOn.write (h : AgreeOn O N N') : AgreeOn O (writeN N a v w) (writeN N' a v w) := fun y hy => writeN_eq _ _ _ (h y hy)

theorem AgreeOn.stos (h : AgreeOn O N N') : AgreeOn O (stosUp N a v w n) (stosUp N' a v w n) := by
  induction n generalizing N N' a with
  | zero => exact h
  | succ n ih => exact ih h.write
theorem stos_out (hx : x < 2 ^ 64) (h : OutOf a (w * n) x) : stosUp N a v w n x = N x := by
  induction n generalizing N a with
  | zero => rfl
  | succ n ih => exact (ih h.tail).trans (writeN_iff _ _ _ _ _ hx h.head)

theorem AgreeOn.lanes (h : AgreeOn O N N') (hs : InO O s (4 * n)) : AgreeOn O (lanesUp N a s n) (lanesUp N' a s n) := by
  induction n generalizing N N' a s with
  | zero => exact h
  | succ n ih => unfold lanesUp; rw [h.readZ hs.head]; exact ih h.write hs.tail
theorem lanes_out (hx : x < 2 ^ 64) (h : OutOf a (4 * n) x) : lanesUp N a s n x = N x := by
  induction n generalizing N a s with
  | zero => rfl
  | succ n ih => exact (ih h.tail).trans (writeN_iff _ _ _ _ _ hx h.head)

theorem AgreeOn.pix (h : AgreeOn O N N') (hs : InO O s (4 * n)) : AgreeOn O (pixUp N a s n) (pixUp N' a s n) := by
  induction n generalizing N N' a s with
  | zero => exact h
  | succ n ih => unfold pixUp; rw [h.readZ hs.head]; exact ih h.write hs.tail
theorem pix_out (hx : x < 2 ^ 64) (h : OutOf a (3 * n) x) : pixUp N a s n x = N x := by
  induction n generalizing N a s with
  | zero => rfl
  | succ n ih => exact (ih h.tail).trans (writeN_iff _ _ _ _ _ hx h.head)

theorem AgreeOn.rebase (h : AgreeOn O N N') (hs : InO O a (8 * n)) : AgreeOn O (rebase N v a n) (rebase N' v a n) := by
  induction n generalizing N N' a with
  | zero => exact h
  | succ n ih => unfold Mvmproof.rebase; dsimp only; rw [h.readZ hs.head]; exact ih h.write hs.tail
theorem rebase_out (hx : x < 2 ^ 64) (h : OutOf a (8 * n) x) : rebase N v a n x = N x := by
  induction n generalizing N a with
  | zero => rfl
  | succ n ih => exact (ih h.tail).trans (writeN_iff _ _ _ _ _ hx h.head)

theorem AgreeOn.move (h : AgreeOn O N N') (hs : InO O s n) : AgreeOn O (moveB N a s n) (moveB N' a s n) := fun y hy => by
  unfold moveB
  split
  · rename_i hc
    have := hs _ hc.1
    rw [show (UInt64.ofNat y.toNat - a).toNat.toUInt64 = UInt64.ofNat y.toNat - a from UInt64.ofNat_toNat] at this
    exact h _ this
  · exact h y hy
theorem move_out (h : OutOf a n x) : moveB N a s n x = N x := by
  unfold moveB
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  refine h _ h1 ?_
  rw [show (UInt64.ofNat x - a).toNat.toUInt64 = UInt64.ofNat x - a from UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt h2

theorem AgreeOn.run {l : UInt32} (h : AgreeOn O N N') (hs : InO O a (4 * n)) : runLen N l a n = runLen N' l a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold runLen
    rw [h.readZ hs.head, show runLen N l (a + 4) n = runLen N' l (a + 4) n from ih hs.tail]
theorem AgreeOn.adler {p q : Nat} (h : AgreeOn O N N') (hs : InO O a (1 * n)) : adler N a p q n = adler N' a p q n := by
  induction n generalizing a p q with
  | zero => rfl
  | succ n ih =>
    unfold Mvmproof.adler; dsimp only
    have := h a (by have := hs.head 0 (by decide); rwa [show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero] at this)
    rw [this]; exact ih hs.tail
end

/-! ## The operations -/

theorem BOp.mem_agree {O : UInt64 → Prop} {N N' : Nat → UInt8} {o : BOp} {r : Nat → UInt64} (ho : o.ok) (h : AgreeOn O N N') (hs : InO O (o.rd r).1 (o.rd r).2) :
    AgreeOn O (o.mem r N) (o.mem r N') := by
  cases o with
  | move d di s si n k =>
    have hk : k < 5 := ho.2.2.2.2.2
    match k, hk with
    | 0, _ => simp only [BOp.mem, BOp.rd, BOp.wr] at hs ⊢; exact h.move hs
    | 1, _ => simp only [BOp.mem, BOp.rd, BOp.wr] at hs ⊢; exact h.move hs
    | 2, _ => simp only [BOp.mem, BOp.rd, BOp.wr] at hs ⊢; exact h.lanes hs
    | 3, _ => simp only [BOp.mem, BOp.rd, BOp.wr] at hs ⊢; exact h.move hs
    | 4, _ => simp only [BOp.mem, BOp.rd, BOp.wr] at hs ⊢; exact h.pix hs
  | fill a i n v k => unfold BOp.mem; dsimp only; split <;> exact h.stos
  | kern d s i v n k =>
    unfold BOp.mem; dsimp only; split
    · rename_i e; subst e; simp only [BOp.rd, BOp.wr] at hs ⊢; exact h.rebase hs
    · exact h

theorem BOp.mem_out {N : Nat → UInt8} {o : BOp} {r : Nat → UInt64} (ho : o.ok) {x : Nat} (hx : x < 2 ^ 64) (h : OutOf (o.wr r).1 (o.wr r).2 x) :
    o.mem r N x = N x := by
  cases o with
  | move d di s si n k =>
    have hk : k < 5 := ho.2.2.2.2.2
    match k, hk with
    | 0, _ => simp only [BOp.mem, BOp.rd, BOp.wr] at h ⊢; exact move_out h
    | 1, _ => simp only [BOp.mem, BOp.rd, BOp.wr] at h ⊢; exact move_out h
    | 2, _ => simp only [BOp.mem, BOp.rd, BOp.wr] at h ⊢; exact lanes_out hx h
    | 3, _ => simp only [BOp.mem, BOp.rd, BOp.wr] at h ⊢; exact move_out h
    | 4, _ => simp only [BOp.mem, BOp.rd, BOp.wr] at h ⊢; exact pix_out hx h
  | fill a i n v k =>
    unfold BOp.mem; dsimp only
    unfold BOp.wr at h ⊢; dsimp only at h ⊢
    split
    · rename_i e; simp only [e, ↓reduceIte] at h ⊢; exact stos_out hx h
    · rename_i e; simp only [e, ↓reduceIte] at h ⊢; exact stos_out hx (by rw [Nat.one_mul]; exact h)
  | kern d s i v n k =>
    unfold BOp.mem; dsimp only; split
    · rename_i e; subst e; simp only [BOp.wr] at h ⊢; exact rebase_out hx h
    · rfl

theorem BOp.val_agree {O : UInt64 → Prop} {N N' : Nat → UInt8} {o : BOp} {r : Nat → UInt64} (h : AgreeOn O N N') (hs : InO O (o.rd r).1 (o.rd r).2) :
    kernVal r N o = kernVal r N' o := by
  cases o with
  | kern d s i v n k =>
    match k with
    | 0 => simp only [kernVal]; rw [h.run hs]
    | 1 => simp only [kernVal]; rw [h.adler (by rw [Nat.one_mul]; exact hs)]
    | _ + 2 => rfl
  | _ => rfl

/-- It reads its operands only. -/
theorem BOp.congr {o : BOp} {r r' : Nat → UInt64} (h : ∀ v ∈ o.uses, r v = r' v) :
    o.wr r = o.wr r' ∧ o.rd r = o.rd r' ∧ (∀ N, o.mem r N = o.mem r' N) ∧ (∀ N, kernVal r N o = kernVal r' N o) ∧ (o.fine r → o.fine r') := by
  cases o with
  | move d di s si n k =>
    simp only [BOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have w : (BOp.move d di s si n k).wr r = (BOp.move d di s si n k).wr r' := by simp only [BOp.wr, h1, h2, h5]
    have rr : (BOp.move d di s si n k).rd r = (BOp.move d di s si n k).rd r' := by simp only [BOp.rd, h3, h4, h5]
    refine ⟨w, rr, fun N => by simp only [BOp.mem, w, rr, h5], fun _ => rfl, fun hf => ?_⟩
    exact ⟨by rw [← w]; exact hf.1, by rw [← rr]; exact hf.2.1, fun h0 => by rw [← h5]; exact hf.2.2.1 h0, fun h3 => by rw [← w, ← rr]; exact hf.2.2.2 h3⟩
  | fill a i n v k =>
    simp only [BOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have w : (BOp.fill a i n v k).wr r = (BOp.fill a i n v k).wr r' := by simp only [BOp.wr, h1, h2, h3]
    refine ⟨w, rfl, fun N => by simp only [BOp.mem, w, h3, h4], fun _ => rfl, fun hf => ?_⟩
    exact ⟨by rw [← w]; exact hf.1, hf.2.1, trivial⟩
  | kern d s i v n k =>
    simp only [BOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have w : (BOp.kern d s i v n k).wr r = (BOp.kern d s i v n k).wr r' := by simp only [BOp.wr, h1, h2, h4]
    have rr : (BOp.kern d s i v n k).rd r = (BOp.kern d s i v n k).rd r' := by simp only [BOp.rd, h1, h2, h4]
    refine ⟨w, rr, fun N => by simp only [BOp.mem, w, h3, h4], fun N => ?_, fun hf => ?_⟩
    · match k with
      | 0 => simp only [kernVal, rr, h3, h4]
      | 1 => simp only [kernVal, rr, h3, h4]
      | _ + 2 => simp only [kernVal]
    · exact ⟨by rw [← w]; exact hf.1, by rw [← rr]; exact hf.2.1, trivial⟩
end Mvmproof
