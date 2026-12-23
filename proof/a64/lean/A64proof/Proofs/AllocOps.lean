import A64proof.Proofs.Vec

/-!
# Slice 5: each allocator, and `alloc_impl`

The collector's memory is a set `C` of addresses (its bitmaps), outside the frame's spill slots and
the config words.  The MVM's memory is the machine's outside `C` and the slots.  A new object has to
lie outside all three.

The spec and the templates leave some words of a new object different (`Loose`): the templates zero
an `:alloc-cons`'s two words and a string's elements, which the spec leaves as they were, and they
leave the alignment word after an odd count of slots, which the spec zeroes.
-/

namespace A64proof
open Mvmproof

variable [Loc]

variable {code : List UInt32} {base i j : Nat} {m : A}

/-! ## What each one does -/

def InAlloc : Op → Bool
  | .cons .. | .allocCons .. | .allocObj .. | .allocVec .. => true
  | _ => false

def dstA : Op → Nat
  | .cons d _ _ | .allocCons d | .allocObj d _ _ | .allocVec _ d _ => d
  | _ => 0
def srcsA : Op → List Nat
  | .cons _ a b => [a, b]
  | .allocVec _ _ r => [r]
  | _ => []
def tagA : Op → Nat
  | .cons .. | .allocCons .. => 1
  | _ => 9
/-- The object's bytes. -/
def sizeA (s : S) : Op → Nat
  | .cons .. | .allocCons .. => 16
  | .allocObj _ n _ => objSize n
  | .allocVec k _ r => k.bytes (k.count (s.reg r))
  | _ => 0
/-- The bitmaps an op marks. -/
def isConsA : Op → Bool
  | .cons .. | .allocCons .. => true
  | _ => false
/-- The collector's marks for an object at `a`. -/
def marksA (o : Op) (g : Nat → UInt8) (a : UInt64) : Nat → UInt8 :=
  if isConsA o then mark 0xE40 (mark 0xE18 g a) a else mark 0xE18 g a
/-- What the template then writes. -/
def objA (s : S) (g : Nat → UInt8) : Op → Nat → UInt8
  | .cons _ a b => write64 (write64 g (s.reg 17) (s.reg a)) (s.reg 17 + 8) (s.reg b)
  | .allocCons _ => write64 (write64 g (s.reg 17) 0) (s.reg 17 + 8) 0
  | .allocObj _ n st => zeroW (write64 g (s.reg 17) (objHeader n st)) (s.reg 17 + 8) (n + 1)
  | .allocVec k _ r => vecM g (s.reg 17) (k.count (s.reg r)) k.subtag k.esize
  | _ => g

/-- The offsets in a new object where the spec and the template may differ. -/
def looseA (s : S) : Op → Nat
  | .allocCons _ => 0
  | .allocObj _ n _ => 8 * n + 16
  | .allocVec k _ r => if k = .string then 8 else 16 + 8 * ((k.esize * k.count (s.reg r) + 7) / 8)
  | _ => 16
def Loose (s : S) (o : Op) (x : UInt64) : Prop :=
  looseA s o ≤ (x - s.reg 17).toNat ∧ (x - s.reg 17).toNat < sizeA s o

/-- The step, for an op of the slice. -/
theorem step_alloc {o : Op} {s s' : S} (hin : InAlloc o = true) (hn : o.ok) (h : Mvmproof.step s o = .next s') :
    s'.reg = upd (upd s.reg (dstA o) (s.reg 17 + UInt64.ofNat (tagA o))) 17 (s.reg 17 + UInt64.ofNat (sizeA s o)) ∨
    (∃ d, o = .allocCons d ∧ s'.reg = upd (upd s.reg d (s.reg 17 ||| 1)) 17 (s.reg 17 + 16)) := by
  cases o with
  | cons d a b => cases h; exact .inl rfl
  | allocCons d => cases h; exact .inr ⟨d, rfl, rfl⟩
  | allocObj d n st =>
    cases h; left
    show upd (upd s.reg d _) 17 (s.reg 17 + UInt64.ofNat (8 * objWords n + 8)) = _
    rw [show 8 * objWords n + 8 = objSize n by unfold objWords objSize; omega]; rfl
  | allocVec k d r =>
    simp only [Mvmproof.step] at h
    split at h
    · cases h; exact .inl rfl
    · cases h
  | _ => cases hin

theorem step_flags {o : Op} {s s' : S} (hin : InAlloc o = true) (h : Mvmproof.step s o = .next s') : s'.cc = none ∧ s'.v = none := by
  cases o with
  | cons d a b => cases h; exact ⟨rfl, rfl⟩
  | allocCons d => cases h; exact ⟨rfl, rfl⟩
  | allocObj d n st => cases h; exact ⟨rfl, rfl⟩
  | allocVec k d r =>
    simp only [Mvmproof.step] at h
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  | _ => cases hin

theorem write64_agree {f g : Nat → UInt8} (a v : UInt64) {x : UInt64} (h : f x.toNat = g x.toNat) :
    write64 f a v x.toNat = write64 g a v x.toNat := by
  rw [← writeN_8, ← writeN_8]; exact writeN_agree _ _ _ h

/-- The spec's memory and the template's agree at a byte where they agreed before, unless it is loose. -/
theorem step_mem_alloc {o : Op} {s s' : S} {g : Nat → UInt8} {x : UInt64} (hin : InAlloc o = true) (hok : o.ok)
    (h : Mvmproof.step s o = .next s') (hg : g x.toNat = s.mem x.toNat) (hl : ¬ Loose s o x) :
    objA s g o x.toNat = s'.mem x.toNat := by
  have e8 : (x - (s.reg 17 + 8)).toNat = if 8 ≤ (x - s.reg 17).toNat then (x - s.reg 17).toNat - 8 else (x - s.reg 17).toNat + 2 ^ 64 - 8 := by
    simp only [toNat_sub, toNat_add]
    rw [show (8 : UInt64).toNat = 8 from rfl]
    have := x.toNat_lt; have := (s.reg 17).toNat_lt; split <;> omega
  have hx := (x - s.reg 17).toNat_lt
  cases o with
  | cons d a b => cases h; exact write64_agree _ _ (write64_agree _ _ hg)
  | allocCons d =>
    cases h
    show write64 (write64 g _ 0) _ 0 _ = s.mem _
    unfold Loose at hl; simp only [looseA, sizeA] at hl
    rw [write64_val, write64_val, if_neg (by rw [e8]; split <;> omega), if_neg (by omega), hg]
  | allocObj d n st =>
    cases h
    have hn : n < 65536 := hok.2.2.1
    show zeroW (write64 g _ _) _ _ _ = zeroW (write64 s.mem _ _) _ _ _
    unfold Loose at hl; simp only [looseA, sizeA, objSize] at hl
    have e : objWords n = 2 * ((n + 3) / 2) - 1 := rfl
    rw [zeroW_val _ _ _ _ (by omega), zeroW_val _ _ _ _ (by omega), write64_agree _ _ hg, e8]
    by_cases h1 : 8 ≤ (x - s.reg 17).toNat
    · rw [if_pos h1]
      by_cases h2 : (x - s.reg 17).toNat < 8 * n + 16
      · rw [if_pos (by omega), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_neg h1, if_neg (by omega), if_neg (by omega)]
  | allocVec k d r =>
    simp only [Mvmproof.step] at h
    split at h
    case isFalse => cases h
    case isTrue hc =>
    cases h
    show vecM g _ _ _ _ _ = Vec.mem k s.mem _ _ _
    obtain ⟨hc1, hc2⟩ := hc
    unfold Loose at hl; simp only [looseA, sizeA] at hl
    unfold vecM Vec.mem
    unfold Vec.bytes at hc2 hl ⊢
    have h4 : k.esize ≤ 8 := by cases k <;> decide
    have h5 := Nat.mul_le_mul_right (k.count (s.reg r)) h4
    have h6 : k = .string → k.esize = 8 := fun h => by subst h; rfl
    generalize k.count (s.reg r) = n at *
    generalize k.esize * n = en at *
    have hl' : ¬ ((if k = .string then 8 else 16 + 8 * ((en + 7) / 8)) ≤ (x - s.reg 17).toNat ∧ (x - s.reg 17).toNat < 16 * ((en + 31) / 16)) := hl
    rw [zeroW_val _ _ _ _ (by omega), write64_agree _ _ hg, e8]
    by_cases hs : k = .string
    · simp only [hs, if_true] at hl' ⊢
      split <;> split <;> first | rfl | omega
    · simp only [if_neg hs] at hl' ⊢
      rw [zeroW_val _ _ _ _ (by omega), e8]
      by_cases h1 : 8 ≤ (x - s.reg 17).toNat
      · rw [if_pos h1]
        by_cases h2 : (x - s.reg 17).toNat < 16 + 8 * ((en + 7) / 8)
        · rw [if_pos (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega)]
      · rw [if_neg h1, if_neg (by omega), if_neg (by omega)]
  | _ => cases hin

/-- Outside the object nothing is written. -/
theorem objA_out {o : Op} {s : S} {g : Nat → UInt8} {x : UInt64} (hin : InAlloc o = true) (hok : o.ok)
    (hv : ∀ k d r, o = .allocVec k d r → (s.reg 17).toNat + sizeA s o < 2 ^ 64)
    (h : sizeA s o ≤ (x - s.reg 17).toNat) : objA s g o x.toNat = g x.toNat := by
  have e8 : 8 ≤ (x - s.reg 17).toNat → (x - (s.reg 17 + 8)).toNat = (x - s.reg 17).toNat - 8 := by
    simp only [toNat_sub, toNat_add]
    rw [show (8 : UInt64).toNat = 8 from rfl]
    have := x.toNat_lt; have := (s.reg 17).toNat_lt; omega
  cases o with
  | cons d a b =>
    have h : 16 ≤ (x - s.reg 17).toNat := h
    show write64 (write64 g _ _) _ _ _ = _
    rw [write64_other _ _ _ x (by rw [e8 (by omega)]; omega), write64_other _ _ _ x (by omega)]
  | allocCons d =>
    have h : 16 ≤ (x - s.reg 17).toNat := h
    show write64 (write64 g _ _) _ _ _ = _
    rw [write64_other _ _ _ x (by rw [e8 (by omega)]; omega), write64_other _ _ _ x (by omega)]
  | allocObj d n st =>
    have h : objSize n ≤ (x - s.reg 17).toNat := h
    have hn : n < 65536 := hok.2.2.1
    unfold objSize at h
    show zeroW (write64 g _ _) _ _ _ = _
    rw [zeroW_val _ _ _ _ (by omega), if_neg (by rw [e8 (by omega)]; omega), write64_other _ _ _ x (by omega)]
  | allocVec k d r =>
    have hv := hv k d r rfl
    simp only [sizeA, Vec.bytes] at h hv
    show zeroW (write64 g _ _) _ _ _ = _
    generalize k.esize * k.count (s.reg r) = en at *
    rw [zeroW_val _ _ _ _ (by omega), if_neg (by rw [e8 (by omega)]; omega), write64_other _ _ _ x (by omega)]
  | _ => cases hin

/-! ## The run -/

/-- The sites go to the routines. -/
def LinkedA (code : List UInt32) (base i : Nat) (ms mc : Int) (o : Op) : Prop :=
  LinkedB code base (i + siteAt o + 1) 0xE18 ms ∧ (isConsA o = true → LinkedB code base (i + siteAt o + 3) 0xE40 mc)

/-- The operands, the marks, then `t`. -/
theorem emitA_run {o : Op} (hin : InAlloc o = true) (hok : o.ok) (ms mc : Int) {k : Nat → Bool} {s : S}
    (hk : ∀ r ∈ srcsA o, k r = false) (h17 : k 17 = false) (hv : VRep k s m) (h18 : m.reg 18 = 0x10000000)
    (hvec : ∀ vk d r, o = .allocVec vk d r → vk.count (s.reg r) < 2 ^ 56 ∧ (s.reg 17).toNat + sizeA s o < 2 ^ 64)
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + (emitA ms mc o).length) < 2 ^ 64) (hc : emitA ms mc o <+: code.drop i)
    (hl : LinkedA code base i ms mc o) :
    Reach code base (i + (emitA ms mc o).length) m
      (AllocR (dstA o) (tagA o) (UInt64.ofNat (sizeA s o)) (objA s (marksA o m.mem (s.reg 17)) o) m) := by
  have e17 : m.reg 24 = s.reg 17 := hv 17 (by decide) h17
  obtain ⟨hl1, hl2⟩ := hl
  -- the two sites of a cons
  have two : ∀ (t : List UInt32) (i1 : Nat) (m1 : A), m1.pc.toNat = base + 4 * i1 → base + 4 * (i1 + 4) < 2 ^ 64 →
      (siteT ms ++ (siteT mc ++ t)) <+: code.drop i1 → m1.reg 18 = 0x10000000 → LinkedB code base (i1 + 1) 0xE18 ms →
      LinkedB code base (i1 + 3) 0xE40 mc → Reach code base (i1 + 4) m1 (fun m2 =>
        (∀ r, ¬ (9 ≤ r ∧ r ≤ 13) → r ≠ 15 → m2.reg r = m1.reg r) ∧ m2.sp = m1.sp ∧
        m2.mem = mark 0xE40 (mark 0xE18 m1.mem (m1.reg 24)) (m1.reg 24)) := by
    intro t i1 m1 hp1 hb1 hc1 h181 l1 l2
    refine (reach_site (by decide) l1 hp1 (by omega) ((List.prefix_append _ _).trans hc1) h181).trans fun m2 hp2 ⟨a1, a2, a3⟩ => ?_
    refine (reach_site (i := i1 + 2) (by decide) l2 hp2 hb1 ((List.prefix_append _ _).trans (prefix_right hc1))
      (by rw [a1 18 (by decide) (by decide), h181])).mono fun m3 ⟨b1, b2, b3⟩ => ?_
    exact ⟨fun r r1 r2 => by rw [b1 r r1 r2, a1 r r1 r2], by rw [b2, a2], by rw [b3, a3, a1 24 (by decide) (by decide)]⟩
  cases o with
  | cons d a b =>
    obtain ⟨hd, hd17, ha, hb'⟩ := hok
    have ea := hv a ha (hk a (by simp [srcsA])); have eb := hv b hb' (hk b (by simp [srcsA]))
    have pa := ens_lt a (Or.inl rfl); have pb := ens_lt b (Or.inr rfl)
    have oa := ens_out a (Or.inl rfl); have ob := ens_out b (Or.inr rfl)
    have hform : emitA ms mc (.cons d a b) = ((ensureSrc a 16).1 ++ (ensureSrc b 17).1) ++ (siteT ms ++ (siteT mc ++
      (eStp0 (ensureSrc a 16).2 (ensureSrc b 17).2 24 :: allocEnd d 1 [eAddImm 24 24 16]))) := by simp [emitA]
    rw [hform] at hb hc ⊢
    have hlen : siteAt (.cons d a b) = ((ensureSrc a 16).1 ++ (ensureSrc b 17).1).length := by simp [siteAt]
    rw [hlen] at hl1 hl2
    have hc1 := prefix_right hc
    have hc3 := prefix_right (prefix_right hc1)
    rw [List.length_append, List.length_append (as := siteT ms), List.length_append (as := siteT mc), ← Nat.add_assoc, ← Nat.add_assoc,
      ← Nat.add_assoc] at hb ⊢
    have ls : ∀ c, (siteT c).length = 2 := fun _ => rfl
    rw [ls, ls] at hb hc3 ⊢
    refine ((seg_two ha hb' (Or.inl ⟨rfl, rfl⟩)).reach hp (by omega) ((List.prefix_append _ _).trans hc)).trans
      fun m1 hp1 ⟨a1, a2, a3, a4, a5, a6⟩ => ?_
    refine (two _ _ m1 hp1 (by omega) hc1 (by rw [a3 18 (by decide) (by decide), h18]) hl1 (hl2 rfl)).trans fun m2 hp2 ⟨b1, b2, b3⟩ => ?_
    refine ((seg_consT pa pb hd hd17).reach hp2 hb hc3).mono fun m3 h => ?_
    have e24 : m2.reg 24 = s.reg 17 := by rw [b1 24 (by decide) (by decide), a3 24 (by decide) (by decide), e17]
    rw [b3, a3 24 (by decide) (by decide), a4, e17, e24, b1 _ (by omega) (by omega), b1 _ (by omega) (by omega), a1, a2, ea, eb] at h
    exact h.after (fun r hr => by rw [b1 r (by omega) (by omega), a3 r (by omega) (by omega)]) (by rw [b2, a5])
  | allocCons d =>
    obtain ⟨hd, hd17⟩ := hok
    have hc3 := prefix_right (prefix_right hc)
    have hlen : (emitA ms mc (.allocCons d)).length = 4 + (eStur 3 31 24 0 :: eStur 3 31 24 8 :: allocEnd d 1 [eAddImm 24 24 16]).length := by
      simp only [emitA, siteT, List.length_append, List.length_cons, List.length_nil]; omega
    rw [hlen, ← Nat.add_assoc] at hb ⊢
    refine (two _ _ m hp (by omega) hc h18 hl1 (hl2 rfl)).trans fun m2 hp2 ⟨b1, b2, b3⟩ => ?_
    refine ((seg_allocConsT hd hd17).reach hp2 hb hc3).mono fun m3 h => ?_
    rw [b3, b1 24 (by decide) (by decide), e17] at h
    exact h.after (fun r hr => b1 r (by omega) (by omega)) b2
  | allocObj d n st =>
    obtain ⟨hd, hd17, hn, hst⟩ := hok
    have hc2 := prefix_right (t := siteT ms) hc
    have hl1 : LinkedB code base (i + 1) 0xE18 ms := hl1
    have hlen : (emitA ms mc (.allocObj d n st)).length = 2 + (loadImm 16 (256 * n + st) ++ (eStur 3 16 24 0 :: (objZeros n ++ allocEnd d 9 (objMove n)))).length := by
      simp only [emitA]; rw [List.length_append]; rfl
    rw [hlen, ← Nat.add_assoc] at hb ⊢
    refine (reach_site (by decide) hl1 hp (by omega) ((List.prefix_append _ _).trans hc) h18).trans fun m2 hp2 ⟨b1, b2, b3⟩ => ?_
    refine ((seg_objT hn hst hd hd17).reach hp2 hb hc2).mono fun m3 h => ?_
    rw [b3, b1 24 (by decide) (by decide), e17] at h
    exact h.after (fun r hr => b1 r (by omega) (by omega)) b2
  | allocVec vk d r =>
    obtain ⟨hd, hd17, hr⟩ := hok
    obtain ⟨hv1, hv2⟩ := hvec vk d r rfl
    have er := hv r hr (hk r (by simp [srcsA]))
    have pr := ens_lt r (Or.inr rfl); have or' := ens_out r (Or.inr rfl)
    have p16 : (ensureSrc r 17).2 ≠ 16 := by
      rcases ensure_reg r 17 with e | e
      · omega
      · exact (phys_ok e).2.1
    have hform : emitA ms mc (.allocVec vk d r) = (ensureSrc r 17).1 ++ (siteT ms ++ vecT vk (ensureSrc r 17).2 d) := by cases vk <;> rfl
    rw [hform] at hb hc ⊢
    have hc1 := prefix_right hc
    have hc2 := prefix_right hc1
    rw [List.length_append, List.length_append (as := siteT ms), ← Nat.add_assoc, ← Nat.add_assoc] at hb ⊢
    have ls : (siteT ms).length = 2 := rfl
    have hl1 : LinkedB code base (i + (ensureSrc r 17).1.length + 1) 0xE18 ms := hl1
    rw [ls] at hb hc2 ⊢
    refine ((seg_ensure hr (Or.inr rfl)).reach hp (by omega) ((List.prefix_append _ _).trans hc)).trans
      fun m1 hp1 ⟨a1, a2, a3, a4, _⟩ => ?_
    refine (reach_site (by decide) hl1 hp1 (by omega) ((List.prefix_append _ _).trans hc1) (by rw [a2 18 (by decide), h18])).trans
      fun m2 hp2 ⟨b1, b2, b3⟩ => ?_
    have e24 : m2.reg 24 = s.reg 17 := by rw [b1 24 (by decide) (by decide), a2 24 (by decide), e17]
    have ecr : m2.reg (ensureSrc r 17).2 = s.reg r := by rw [b1 _ (by omega) (by omega), a1, er]
    refine (reach_vecT (k := vk) pr p16 (by omega) hd hd17 (by rw [ecr]; exact hv1) (by rw [ecr, e24]; exact hv2) hp2 hb hc2).mono fun m3 h => ?_
    rw [ecr, e24, b3, a2 24 (by decide), a3, e17] at h
    exact h.after (fun q hq => by rw [b1 q (by omega) (by omega), a2 q (by omega)]) (by rw [b2, a4])
  | _ => cases hin

/-! ## In the spec's terms -/

/-- What the allocators need of the collector, and keep: x18; its bitmaps' bytes in `C`; `C`, the config
words and this frame's spill slots all apart.  `H` is the set of places where an object may start. -/
def GcOk (C H : UInt64 → Prop) (m : A) : Prop :=
  m.reg 18 = 0x10000000 ∧ (∀ x, C x → Out m x ∧ NotCfg x) ∧ (∀ x, ¬ NotCfg x → Out m x) ∧
  ∀ cfg, cfg = 0xE18 ∨ cfg = 0xE40 → cw m.mem cfg ≠ 0 → ∀ a, H a → C (bitAt m.mem cfg a)

/-- The MVM's memory is the machine's outside the spill slots and the collector's addresses. -/
def MemRepC (C : UInt64 → Prop) (s : S) (m : A) : Prop := ∀ x : UInt64, Out m x → ¬ C x → m.mem x.toNat = s.mem x.toNat

theorem mark_cw {cfg : Nat} {g : Nat → UInt8} {a : UInt64} (h : cw g cfg ≠ 0 → NotCfg (bitAt g cfg a)) {c : Nat}
    (hc : c = 0xE00 ∨ c = 0xE18 ∨ c = 0xE40) : cw (mark cfg g a) c = cw g c :=
  cw_eq (fun x hx => mark_out fun h0 e => hx (e ▸ h h0)) hc

/-- The marks change only bytes of `C`. -/
theorem marksA_out {C H : UInt64 → Prop} {o : Op} {a x : UInt64} (hG : GcOk C H m) (ha : H a) (hx : ¬ C x) :
    marksA o m.mem a x.toNat = m.mem x.toNat := by
  have h1 : ∀ y, ¬ C y → mark 0xE18 m.mem a y.toNat = m.mem y.toNat := fun y hy =>
    mark_out fun h0 e => hy (e ▸ hG.2.2.2 _ (.inl rfl) h0 a ha)
  unfold marksA; split
  · have c : ∀ c, c = 0xE00 ∨ c = 0xE18 ∨ c = 0xE40 → cw (mark 0xE18 m.mem a) c = cw m.mem c := fun c hc =>
      mark_cw (fun h0 => (hG.2.1 _ (hG.2.2.2 _ (.inl rfl) h0 a ha)).2) hc
    have e : bitAt (mark 0xE18 m.mem a) 0xE40 a = bitAt m.mem 0xE40 a := by
      unfold bitAt; rw [c _ (.inr (.inr rfl)), c _ (.inl rfl)]
    rw [mark_out (fun h0 e' => ?_), h1 x hx]
    rw [c _ (.inr (.inr rfl))] at h0
    rw [e] at e'
    exact hx (e' ▸ hG.2.2.2 _ (.inr rfl) h0 a ha)
  · exact h1 x hx

/-- The slice's claim for one allocator: the template at word `i`, its sites at offsets `ms` and `mc`. -/
theorem alloc_impl {o : Op} (hin : InAlloc o = true) (hok : o.ok) (ms mc : Int) {C H : UInt64 → Prop} {k : Nat → Bool} {s s' : S}
    (hst : Mvmproof.step s o = .next s') (hk : ∀ r ∈ srcsA o, k r = false) (h17 : k 17 = false)
    (hv : VRep k s m) (hm : MemRepC C s m) (hG : GcOk C H m)
    -- the allocation pointer: where an object may start, in 16 bytes, with room outside what is not the program's
    (hH : H (s.reg 17)) (hal : (s.reg 17).toNat % 16 = 0)
    (ho : ∀ j : Nat, j < sizeA s o → Out m (s.reg 17 + j.toUInt64) ∧ ¬ C (s.reg 17 + j.toUInt64) ∧ NotCfg (s.reg 17 + j.toUInt64))
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + (emitA ms mc o).length) < 2 ^ 64) (hc : emitA ms mc o <+: code.drop i)
    (hl : LinkedA code base i ms mc o) :
    Reach code base (i + (emitA ms mc o).length) m (fun m' =>
      VRep (kill k (dstA o)) s' m' ∧ FlagsOk s' m' ∧ GcOk C H m' ∧
      -- the program's memory, but the object's loose bytes
      (∀ x : UInt64, Out m' x → ¬ C x → ¬ Loose s o x → m'.mem x.toNat = s'.mem x.toNat) ∧
      -- the other registers, but x9-x17
      (∀ r, r = 18 ∨ (27 ≤ r ∧ r ≤ 30) → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧
      -- all of memory: the marks, the object, nothing else
      (∀ x : UInt64, Out m x → m'.mem x.toNat = objA s (marksA o m.mem (s.reg 17)) o x.toNat)) := by
  have hvec : ∀ vk d r, o = .allocVec vk d r → vk.count (s.reg r) < 2 ^ 56 ∧ (s.reg 17).toNat + sizeA s o < 2 ^ 64 := by
    rintro vk d r rfl
    simp only [Mvmproof.step] at hst
    split at hst
    · assumption
    · cases hst
  refine (emitA_run hin hok ms mc hk h17 hv hG.1 hvec hp hb hc hl).mono fun m' ⟨a1, a2, a3, a4, a5⟩ => ?_
  have e17 : m.reg 24 = s.reg 17 := hv 17 (by decide) h17
  rw [e17] at a3 a4 a5
  have hd : okReg (dstA o) ∧ dstA o ≠ 17 := by
    cases o with
    | cons => exact ⟨hok.1, hok.2.1⟩
    | allocCons => exact hok
    | allocObj => exact ⟨hok.1, hok.2.1⟩
    | allocVec => exact ⟨hok.1, hok.2.1⟩
    | _ => cases hin
  have hdr := dreg_ok (dstA o)
  have nk : ∀ r, r = 18 ∨ (27 ≤ r ∧ r ≤ 30) → m'.reg r = m.reg r := fun r hr =>
    a1 r (by omega) (by omega) fun e => hdr.2.2 (e ▸ by unfold keep; omega)
  have e29 := nk 29 (by decide)
  have eO : ∀ x, Out m' x ↔ Out m x := fun x => by unfold Out; rw [vslot_eq e29, vslot_eq e29]
  generalize hM : objA s (marksA o m.mem (s.reg 17)) o = M at *
  -- `M` outside the object and `C`
  have hMo : ∀ x, sizeA s o ≤ (x - s.reg 17).toNat → ¬ C x → M x.toNat = m.mem x.toNat := fun x h1 h2 => by
    rw [← hM, objA_out hin hok (fun k d r e => (hvec k d r e).2) h1, marksA_out hG hH h2]
  -- memory outside the slots is `M`
  have hmm : ∀ x, Out m x → m'.mem x.toNat = M x.toNat := fun x hx => by
    cases hq : phys (dstA o) with
    | some p => rw [(a4 p hq).2]
    | none =>
      rw [a5 hq]
      rcases phys_none hd.1 hq with e | e <;> rw [e]
      · exact write64_other _ _ _ x hx.1
      · exact write64_other _ _ _ x hx.2
  -- the slots and the config words
  have hslot : ∀ x, ¬ Out m x → M x.toNat = m.mem x.toNat := fun x hx =>
    hMo x (miss (S := fun y => ¬ Out m y) (fun q hq h => h (ho q hq).1) hx) fun h => hx (hG.2.1 x h).1
  have hcfg : ∀ x, ¬ NotCfg x → m'.mem x.toNat = m.mem x.toNat := fun x hx => by
    rw [hmm x (hG.2.2.1 x hx)]
    exact hMo x (miss (S := fun y => ¬ NotCfg y) (fun q hq h => h (ho q hq).2.2) hx) fun h => hx (hG.2.1 x h).2
  have hs' := step_alloc hin hok hst
  have hor : s.reg 17 ||| 1 = s.reg 17 + 1 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_or, toNat_add]
    show (s.reg 17).toNat ||| 1 = ((s.reg 17).toNat + 1) % 2 ^ 64
    have h1 := (s.reg 17).toNat_lt
    have := Nat.shiftLeft_add_eq_or_of_lt (b := 1) (i := 4) (by decide) ((s.reg 17).toNat / 16)
    rw [Nat.shiftLeft_eq, show (s.reg 17).toNat / 16 * 2 ^ 4 = (s.reg 17).toNat by omega] at this
    rw [← this]; omega
  have hreg : s'.reg = upd (upd s.reg (dstA o) (s.reg 17 + UInt64.ofNat (tagA o))) 17 (s.reg 17 + UInt64.ofNat (sizeA s o)) := by
    rcases hs' with h | ⟨d, rfl, h⟩
    · exact h
    · rw [h, hor]; rfl
  refine ⟨fun v hv' hkv => ?_, flagsOk_none _ (step_flags hin hst).1 (step_flags hin hst).2, ⟨by rw [nk 18 (by decide)]; exact hG.1, ?_, fun x hx => (eO x).mpr (hG.2.2.1 x hx), ?_⟩,
    fun x hx hC hL => ?_, nk, a2, hmm⟩
  · rw [hreg]
    by_cases h1 : v = 17
    · subst h1; show m'.reg 24 = _; rw [a3]; simp [upd]
    by_cases h2 : v = dstA o
    · subst h2
      simp only [upd, if_neg h1, if_true]
      unfold vget
      cases hq : phys (dstA o) with
      | some p => exact (a4 p hq).1
      | none => simp only; rw [vslot_eq e29, a5 hq]; exact read64_write64 _ _ _
    · simp only [upd, if_neg h1, if_neg h2]
      unfold kill at hkv; rw [if_neg h2] at hkv
      by_cases h3 : v = other (dstA o)
      · rw [if_pos h3] at hkv; cases hkv
      rw [if_neg h3] at hkv
      rw [← hv v hv' hkv]
      unfold vget
      cases hph : phys v with
      | some p =>
        have q := phys_ok hph; have q2 := q.2.2.2; unfold keep at q2
        refine a1 p (by omega) ?_ ?_
        · intro e; subst e
          rcases phys_inj (show phys 17 = some 24 from rfl) hph with e | e
          · exact h1 e.symm
          · have : other 17 = 99 := rfl
            unfold okReg at hv'; omega
        · intro e
          unfold dreg at e
          cases hq : phys (dstA o) with
          | none => rw [hq] at e; exact q.2.1 e
          | some p' =>
            rw [hq] at e; simp only [Option.getD_some] at e; subst e
            rcases phys_inj hq hph with e | e
            · exact h2 e.symm
            · exact h3 e
      | none =>
        simp only
        rw [vslot_eq e29]
        have h14 := phys_none hv' hph
        have rM : read64 M (vslot m v) = read64 m.mem (vslot m v) := read64_agree fun j hj => hslot _ fun h => by
          have e : (vslot m v + j.toUInt64 - vslot m v).toNat = j := by
            rw [add_sub_left']; show (UInt64.ofNat j).toNat = j; rw [UInt64.toNat_ofNat']; omega
          rcases h14 with rfl | rfl
          · have := h.1; omega
          · have := h.2; omega
        cases hq : phys (dstA o) with
        | some p => rw [(a4 p hq).2, rM]
        | none =>
          rw [a5 hq, read64_write64_dj _ _ ?_, rM]
          have hd14 := phys_none hd.1 hq
          rcases h14 with rfl | rfl <;> rcases hd14 with e | e <;> rw [e]
          · exact absurd e.symm h2
          · exact (slot_dj m).symm
          · exact slot_dj m
          · exact absurd e.symm h2
  · exact fun x hx => ⟨(eO x).mpr (hG.2.1 x hx).1, (hG.2.1 x hx).2⟩
  · intro cfg hcf h0 a ha
    have hcf' : cfg = 0xE00 ∨ cfg = 0xE18 ∨ cfg = 0xE40 := by omega
    rw [cw_eq hcfg hcf'] at h0
    have := hG.2.2.2 cfg hcf h0 a ha
    unfold bitAt at this ⊢
    rwa [cw_eq hcfg hcf', cw_eq hcfg (.inl rfl)]
  · rw [eO] at hx
    rw [hmm x hx, ← hM]
    exact step_mem_alloc hin hok hst (by rw [marksA_out hG hH hC]; exact hm x hx hC) hL

/-! ## The bits are set -/

/-- After an allocation, the object's bit is set in the start bitmap, when there is one. -/
theorem start_bit_set {o : Op} {s : S} {C H : UInt64 → Prop} {m' : A} (hin : InAlloc o = true) (hok : o.ok) (hG : GcOk C H m)
    (hH : H (s.reg 17)) (h0 : cw m.mem 0xE18 ≠ 0)
    (hv : ∀ k d r, o = .allocVec k d r → (s.reg 17).toNat + sizeA s o < 2 ^ 64)
    (ho : ∀ j : Nat, j < sizeA s o → ¬ C (s.reg 17 + j.toUInt64))
    -- the cons bitmap is another one
    (hne : isConsA o = true → cw m.mem 0xE40 ≠ 0 → bitAt m.mem 0xE18 (s.reg 17) ≠ bitAt m.mem 0xE40 (s.reg 17))
    (hm : ∀ x : UInt64, Out m x → m'.mem x.toNat = objA s (marksA o m.mem (s.reg 17)) o x.toNat) :
    m'.mem (bitAt m.mem 0xE18 (s.reg 17)).toNat =
      m.mem (bitAt m.mem 0xE18 (s.reg 17)).toNat ||| (bitMask m.mem (s.reg 17)).toUInt8 := by
  have hC := hG.2.2.2 _ (.inl rfl) h0 _ hH
  rw [hm _ (hG.2.1 _ hC).1, objA_out hin hok hv (miss (S := C) ho hC)]
  have c : ∀ c, c = 0xE00 ∨ c = 0xE18 ∨ c = 0xE40 → cw (mark 0xE18 m.mem (s.reg 17)) c = cw m.mem c := fun c hc =>
    mark_cw (fun _ => (hG.2.1 _ hC).2) hc
  unfold marksA; split
  · rename_i hco
    rw [mark_out (fun h1 e => ?_), mark_byte h0]
    rw [c _ (.inr (.inr rfl))] at h1
    refine hne hco h1 (e.trans ?_)
    unfold bitAt; rw [c _ (.inr (.inr rfl)), c _ (.inl rfl)]
  · exact mark_byte h0

/-- After a cons, its bit is set in the cons-kind bitmap, when there is one. -/
theorem cons_bit_set {o : Op} {s : S} {C H : UInt64 → Prop} {m' : A} (hin : InAlloc o = true) (hok : o.ok) (hG : GcOk C H m)
    (hco : isConsA o = true) (hH : H (s.reg 17)) (h0 : cw m.mem 0xE40 ≠ 0)
    (ho : ∀ j : Nat, j < sizeA s o → ¬ C (s.reg 17 + j.toUInt64))
    (hne : cw m.mem 0xE18 ≠ 0 → bitAt m.mem 0xE18 (s.reg 17) ≠ bitAt m.mem 0xE40 (s.reg 17))
    (hm : ∀ x : UInt64, Out m x → m'.mem x.toNat = objA s (marksA o m.mem (s.reg 17)) o x.toNat) :
    m'.mem (bitAt m.mem 0xE40 (s.reg 17)).toNat =
      m.mem (bitAt m.mem 0xE40 (s.reg 17)).toNat ||| (bitMask m.mem (s.reg 17)).toUInt8 := by
  have hC := hG.2.2.2 _ (.inr rfl) h0 _ hH
  rw [hm _ (hG.2.1 _ hC).1, objA_out hin hok (fun k d r e => by subst e; cases hco) (miss (S := C) ho hC)]
  have c : ∀ c, c = 0xE00 ∨ c = 0xE18 ∨ c = 0xE40 → cw (mark 0xE18 m.mem (s.reg 17)) c = cw m.mem c := fun c hc =>
    mark_cw (fun h1 => (hG.2.1 _ (hG.2.2.2 _ (.inl rfl) h1 _ hH)).2) hc
  have e : bitAt (mark 0xE18 m.mem (s.reg 17)) 0xE40 (s.reg 17) = bitAt m.mem 0xE40 (s.reg 17) := by
    unfold bitAt; rw [c _ (.inr (.inr rfl)), c _ (.inl rfl)]
  unfold marksA; rw [if_pos hco, ← e, mark_byte (by rw [c _ (.inr (.inr rfl))]; exact h0), e,
    mark_out fun h1 e' => hne h1 e'.symm]
  unfold bitMask; rw [c _ (.inl rfl)]

end A64proof
