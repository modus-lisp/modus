import A64proof.Proofs.CollCopy

/-!
# `copy_object`, the whole
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- **An object of `n` bytes at `x` has been copied to `p`.**  `k`: it is a cons. -/
structure Cpd (G : Geo) (M M' : Nat → UInt8) (x p n : Nat) (k : Bool) : Prop where
  fwd : read64 M' (UInt64.ofNat x) = UInt64.ofNat (p + 15)
  wd : ∀ i, 8 * i < n → read64 M' (UInt64.ofNat (p + 8 * i)) = read64 M (UInt64.ofNat (x + 8 * i))
  bit : ∀ k' z, G.pb ≤ z → z < G.pe → bitAt M' (G.base k') G.pb z = (bitAt M (G.base k') G.pb z || ((!k' || k) && decide (gr G.pb p = gr G.pb z)))
  oth : ∀ a, ¬ (x ≤ a ∧ a < x + 8) → ¬ (p ≤ a ∧ a < p + n) → ¬ G.In a → M' a = M a

/-- The marks of the copy. -/
def marked (G : Geo) (k : Bool) (M : Nat → UInt8) (p : Nat) : Nat → UInt8 := if k then setB (setB M G.b G.pb p) G.c G.pb p else setB M G.b G.pb p

/-- Memory when the object at `x` has been copied to `p`. -/
def cpM (G : Geo) (k : Bool) (M : Nat → UInt8) (x p n : Nat) : Nat → UInt8 := marked G k (write64 (cpB M p x n) (UInt64.ofNat x) (UInt64.ofNat (p + 15))) p

/-- The same bytes at two places. -/
theorem rd_two {M M' : Nat → UInt8} {a b : Nat} (ha : a + 8 ≤ 2 ^ 64) (hb : b + 8 ≤ 2 ^ 64) (h : ∀ j, j < 8 → M' (a + j) = M (b + j)) : read64 M' (UInt64.ofNat a) = read64 M (UInt64.ofNat b) := by
  rw [← readZ_8, ← readZ_8]
  unfold readZ
  congr 1
  exact foldr_agree _ fun i hi => by have := List.mem_range.mp hi; rw [an (by omega), an (by omega), h i this]

/-- What must be so of the object and of the place. -/
structure Plc (G : Geo) (x p n : Nat) : Prop where
  x16 : x % 16 = 0
  p16 : p % 16 = 0
  n16 : n % 16 = 0
  n0 : 0 < n
  src : (G.lo ≤ x ∧ x + n ≤ G.hi) ∨ (G.la ≤ x ∧ x + n ≤ G.lb)
  dst : G.ts ≤ p ∧ p + n ≤ G.te

section
variable {G : Geo} {M : Nat → UInt8} {x p n : Nat}

theorem Plc.xH (h : Plc G x p n) : ∀ i, i < n → G.H (x + i) := fun i hi => h.src.elim (fun q => .inl ⟨by omega, by omega⟩) fun q => .inr (.inr ⟨by omega, by omega⟩)
theorem Plc.pH (h : Plc G x p n) : ∀ i, i < n → G.H (p + i) := fun i hi => .inr (.inl ⟨by have := h.dst; omega, by have := h.dst; omega⟩)
theorem Plc.apart (ho : G.Ok) (h : Plc G x p n) : p + n ≤ x ∨ x + n ≤ p := by
  have := h.dst; have := ho.ft; have := ho.tl; have := h.src; omega
theorem Plc.top (ho : G.Ok) (h : Plc G x p n) : x + n < 2 ^ 64 ∧ p + n < 2 ^ 64 := by
  have a := ho.cov _ (h.xH (n - 1) (by have := h.n0; omega)); have b := ho.cov _ (h.pH (n - 1) (by have := h.n0; omega))
  have := ho.bm.pe; have := h.n0; have := h.n16; have := h.x16; have := h.p16; omega
theorem Plc.cov (ho : G.Ok) (h : Plc G x p n) : G.pb ≤ p ∧ p < G.pe := ho.cov _ (h.pH 0 h.n0)

theorem marked_off (k : Bool) {y a : Nat} (h1 : G.pb ≤ y) (h2 : y < G.pe) (hn : ¬ G.In a) : marked G k M y a = M a := by
  have a1 := fun M => setB_off (B := G.toBm) (M := M) false h1 h2 hn
  have a2 := fun M => setB_off (B := G.toBm) (M := M) true h1 h2 hn
  unfold marked; split
  · exact (a2 _).trans (a1 _)
  · exact a1 _

theorem marked_bit (ho : G.Ok) (k k' : Bool) {y z : Nat} (h1 : G.pb ≤ y) (h2 : y < G.pe) (h3 : G.pb ≤ z) (h4 : z < G.pe) :
    bitAt (marked G k M y) (G.base k') G.pb z = (bitAt M (G.base k') G.pb z || ((!k' || k) && decide (gr G.pb y = gr G.pb z))) := by
  have a := fun M => setB_bit (M := M) ho.bm false k' h1 h2 h3 h4
  have b := fun M => setB_bit (M := M) ho.bm true k' h1 h2 h3 h4
  cases k
  · refine (a M).trans ?_
    cases k' <;> simp
  · refine (b _).trans ?_
    rw [show bitAt (setB M G.b G.pb y) (G.base k') G.pb z = _ from a M]
    cases k' <;> simp

theorem cpM_ok (ho : G.Ok) (h : Plc G x p n) (k : Bool) : Cpd G M (cpM G k M x p n) x p n k := by
  have ⟨t1, t2⟩ := h.top ho
  have ap := h.apart ho
  have n0 := h.n0; have n16 := h.n16
  have cp := h.cov ho
  have hx : ∀ a, x ≤ a → a < x + n → ¬ G.In a := fun a h1 h2 => (ho.heap a (by have := h.xH (a - x) (by omega); rwa [show x + (a - x) = a by omega] at this)).2
  have hp : ∀ a, p ≤ a → a < p + n → ¬ G.In a := fun a h1 h2 => (ho.heap a (by have := h.pH (a - p) (by omega); rwa [show p + (a - p) = a by omega] at this)).2
  have out : ∀ a, ¬ (x ≤ a ∧ a < x + 8) → ¬ (p ≤ a ∧ a < p + n) → write64 (cpB M p x n) (UInt64.ofNat x) (UInt64.ofNat (p + 15)) a = M a := fun a h2 h3 => by
    rw [wr_other (by omega) (by omega)]; exact ite_eq_right h3
  refine ⟨?_, fun i hi => ?_, fun k' z h1 h2 => ?_, fun a h2 h3 h4 => ?_⟩
  · have e : read64 (cpM G k M x p n) (UInt64.ofNat x) = read64 (write64 (cpB M p x n) (UInt64.ofNat x) (UInt64.ofNat (p + 15))) (UInt64.ofNat x) :=
      rd_agree (by omega) fun b h1 h2 => marked_off k cp.1 cp.2 (hx b h1 (by omega))
    exact e.trans (read64_write64 _ _ _)
  · refine rd_two (by omega) (by omega) fun j hj => ?_
    refine (marked_off k cp.1 cp.2 (hp _ (by omega) (by omega))).trans ?_
    rw [wr_other (by omega) (by omega)]
    unfold cpB; rw [ite_eq_left (by omega)]; congr 1; omega
  · refine (marked_bit ho k k' cp.1 cp.2 h1 h2).trans ?_
    congr 1
    exact bitAt_agree (B := G.toBm) k' h1 h2 fun a ha => out a (fun q => hx a q.1 (by omega) ha) fun q => hp a q.1 q.2 ha
  · exact (marked_off k cp.1 cp.2 h4).trans (out a h2 h3)
end

section
variable {code : List UInt32} {base A : Nat} {z : Fx} {M : Nat → UInt8} {R : Nat → UInt64} {m : A64proof.A} {G : Geo}

variable [Oth]

omit [Oth] in
theorem Pt.of {pc : Nat} {M' : Nat → UInt8} (h : Pt A z pc M R m) (e : M = M') : Pt A z pc M' R m := e ▸ h

/-- **The forward, the marks.** -/
theorem cp_marks (hT : RtAt code base A scanW scanT) (ho : G.Ok) (hr : Rg G R) (H : Pt A z 156 M R m) {x p : Nat} {k : Bool} (h11 : (R 11).toNat = x) (h12 : (R 12).toNat = p) (h14 : (R 14).toNat = tg k)
    (p16 : p % 16 = 0) (hp : G.H p) (hx : ∀ i, i < 8 → G.H (x + i)) (tp : p + 16 ≤ 2 ^ 64)
    (dH : ∀ y, G.H y → ¬ Oth.W y) (dI : ∀ k y, G.H y → ¬ Oth.W (G.base k + gr G.pb y / 8)) :
    Rch code base (fun m' => ∃ R', Sm R R' [21, 30, 31] ∧ (R' 10).toNat = p + tg k ∧ Pt A z 192 (marked G k (write64 M (UInt64.ofNat x) (UInt64.ofNat (p + 15))) p) R' m') m := by
  have cp := ho.cov p hp
  have ga := gr_lt (B := G.toBm) cp.1 cp.2
  have ba := ho.bm.b; have bc := ho.bm.c; have dj := ho.bm.dj
  have ib := in_byte (B := G.toBm) false cp.1 cp.2
  have ic := in_byte (B := G.toBm) true cp.1 cp.2
  have xt := (ho.cov _ (hx 7 (by decide))).2
  have pe := ho.bm.pe
  have ne : ∀ a, G.In a → a + 1 ≤ x ∨ x + 8 ≤ a := fun a ha => by
    apply Classical.byContradiction; intro q
    have := (ho.heap _ (hx (a - x) (by omega))).2
    rw [show x + (a - x) = a by omega] at this; exact this ha
  have nb : G.b + gr G.pb p / 8 + 1 ≤ x ∨ x + 8 ≤ G.b + gr G.pb p / 8 := ne _ ib
  have nc : G.c + gr G.pb p / 8 + 1 ≤ x ∨ x + 8 ≤ G.c + gr G.pb p / 8 := ne _ ic
  have tk := tg_lt k
  have Eb : (R 28 + (R 12 - R 27) >>> (7 : UInt64)).toNat = G.b + gr G.pb p / 8 := by rw [gb_addr h12 hr.pb hr.b cp.1 (by omega), on (by omega)]
  have Ec : (R 7 + (R 12 - R 27) >>> (7 : UInt64)).toNat = G.c + gr G.pb p / 8 := by rw [gb_addr h12 hr.pb hr.c cp.1 (by omega), on (by omega)]
  have e10 : (R 12 + R 14).toNat = p + tg k := addN h12 h14 (by omega)
  have l15 : ((R 12 + R 14) - ((R 12 + R 14) >>> (4 : UInt64)) <<< (4 : UInt64)).toNat = tg k := by rw [lo4, e10]; omega
  have p15 : R 12 + 15 = UInt64.ofNat (p + 15) := of_n (addN (b := 15) h12 rfl (by omega))
  have d1 : (Cn.dj (.add (.x 28) (.shr (.sub (.x 12) (.x 27)) 7)) 1 (.x 11) 8).holds (Vl.at A z M R) := c_dj Eb h11 (by omega) (by omega) nb
  have m1 : ∀ N : Nat → UInt8, (∀ a, ¬ (x ≤ a ∧ a < x + 8) → N a = M a) → writeN N (R 28 + (R 12 - R 27) >>> (7 : UInt64)) (readZ M (R 28 + (R 12 - R 27) >>> (7 : UInt64)) 1 ||| (1 : UInt64) <<< ((R 12 - R 27) >>> (4 : UInt64) &&& 7 &&& 63)) 1 = setB N G.b G.pb p := fun N hN => by
    rw [← gb_set (M := N) h12 hr.pb hr.b cp.1 (by omega)]
    congr 2
    apply UInt64.toNat_inj.mp
    rw [of_n Eb, rd1 (by omega), rd1 (by omega), hN _ (by omega)]
  have o0 : OffE Oth.W (Vl.at A z M R) [(.x 11, 8), (.add (.x 28) (.shr (.sub (.x 12) (.x 27)) 7), 1), (.add (.x 28) (.shr (.sub (.x 12) (.x 27)) 7), 1)] := by
    have b1 : ∀ y, G.b + gr G.pb p / 8 ≤ y → y < G.b + gr G.pb p / 8 + 1 → ¬ Oth.W y := fun y a b => by rw [show y = G.b + gr G.pb p / 8 by omega]; exact dI false p hp
    exact off_in h11 (by omega) (fun y a b => dH y (by have := hx (y - x) (by omega); rwa [show x + (y - x) = y by omega] at this)) (off_in Eb (by omega) b1 (off_in Eb (by omega) b1 off_nil))
  have o1 : OffE Oth.W (Vl.at A z M R) [(.x 11, 8), (.add (.x 28) (.shr (.sub (.x 12) (.x 27)) 7), 1), (.add (.x 28) (.shr (.sub (.x 12) (.x 27)) 7), 1), (.add (.x 7) (.shr (.sub (.x 12) (.x 27)) 7), 1), (.add (.x 7) (.shr (.sub (.x 12) (.x 27)) 7), 1)] := by
    have c1 : ∀ y, G.c + gr G.pb p / 8 ≤ y → y < G.c + gr G.pb p / 8 + 1 → ¬ Oth.W y := fun y a b => by rw [show y = G.c + gr G.pb p / 8 by omega]; exact dI true p hp
    exact off_app (l := [_, _, _]) o0 (off_in Ec (by omega) c1 (off_in Ec (by omega) c1 off_nil))
  have hN : ∀ a, ¬ (x ≤ a ∧ a < x + 8) → write64 M (UInt64.ofNat x) (UInt64.ofNat (p + 15)) a = M a := fun a ha => wr_other (by omega) (by omega)
  have l1 : ((Ex.k 1).w (Vl.at A z M R)).toNat = 1 := rfl
  cases k with
  | false =>
    refine (seg0w cpM0 cpM0T hT hr H (al_mem d1 (al_mem (q_eq l15 l1 (by decide)) nofun)) o0).mono fun m' h' =>
      ⟨_, sm_ok hr _ ?_, ?_, h'.of ?_⟩
    · decide
    · exact e10
    · show writeN (writeN M (R 11) (R 12 + 15) 8) (R 28 + (R 12 - R 27) >>> (7 : UInt64)) (readZ M (R 28 + (R 12 - R 27) >>> (7 : UInt64)) 1 ||| (1 : UInt64) <<< ((R 12 - R 27) >>> (4 : UInt64) &&& 7 &&& 63)) 1 = _
      rw [p15, of_n h11, writeN_8, m1 _ hN]; rfl
  | true =>
    have d2 : (Cn.dj (.add (.x 7) (.shr (.sub (.x 12) (.x 27)) 7)) 1 (.add (.x 28) (.shr (.sub (.x 12) (.x 27)) 7)) 1).holds (Vl.at A z M R) := c_dj Ec Eb (by omega) (by omega) (by omega)
    have d3 : (Cn.dj (.add (.x 7) (.shr (.sub (.x 12) (.x 27)) 7)) 1 (.x 11) 8).holds (Vl.at A z M R) := c_dj Ec h11 (by omega) (by omega) nc
    refine (seg0w cpM1 cpM1T hT hr H (al_mem d1 (al_mem (q_eq l15 l1 (by decide)) (al_mem d2 (al_mem d3 nofun)))) o1).mono fun m' h' =>
      ⟨_, sm_ok hr _ ?_, ?_, h'.of ?_⟩
    · decide
    · exact e10
    · show writeN (writeN (writeN M (R 11) (R 12 + 15) 8) (R 28 + (R 12 - R 27) >>> (7 : UInt64)) (readZ M (R 28 + (R 12 - R 27) >>> (7 : UInt64)) 1 ||| (1 : UInt64) <<< ((R 12 - R 27) >>> (4 : UInt64) &&& 7 &&& 63)) 1)
        (R 7 + (R 12 - R 27) >>> (7 : UInt64)) (readZ M (R 7 + (R 12 - R 27) >>> (7 : UInt64)) 1 ||| (1 : UInt64) <<< ((R 12 - R 27) >>> (4 : UInt64) &&& 7 &&& 63)) 1 = _
      rw [p15, of_n h11, writeN_8, m1 _ hN]
      show _ = setB (setB _ G.b G.pb p) G.c G.pb p
      rw [← gb_set (M := setB _ G.b G.pb p) h12 hr.pb hr.c cp.1 (by omega)]
      congr 2
      apply UInt64.toNat_inj.mp
      rw [of_n Ec, rd1 (by omega), rd1 (by omega)]
      unfold setB; rw [ite_eq_right (by omega), hN _ (by omega)]

/-- **An object is copied.**  At the start x11 is its address, x12 its tag, x13 its first word. -/
theorem cp_ok (hT : RtAt code base A scanW scanT) (ho : G.Ok) (hr : Rg G R) (H : Pt A z 87 M R m) {x p n : Nat} {k : Bool} (hP : Plc G x p n) (h11 : (R 11).toNat = x) (h12 : (R 12).toNat = tg k)
    (h21 : (R 21).toNat = p) (hn : osz k (R 13).toNat = n)
    (dH : ∀ y, G.H y → ¬ Oth.W y) (dI : ∀ k y, G.H y → ¬ Oth.W (G.base k + gr G.pb y / 8)) :
    Rch code base (fun m' => ∃ R', Sm R R' [30, 31] ∧ (R' 10).toNat = p + tg k ∧ (R' 21).toNat = p + n ∧ Pt A z 192 (cpM G k M x p n) R' m') m := by
  have ⟨t1, t2⟩ := hP.top ho
  have ap := hP.apart ho
  have n0 := hP.n0; have n16 := hP.n16; have x16 := hP.x16; have p16 := hP.p16
  have dst := hP.dst
  refine (cp_size hT hr H h12).trans fun m1 ⟨R1, k1, a14, a15, H1⟩ => ?_
  have r1 := hr.kp k1.kp
  refine (cp_place hT r1 H1 (x := x) (p := p) (n := n) (by rw [k1.sm 11 (by decide)]; exact h11) (a15.trans hn) (by rw [k1.sm 21 (by decide)]; exact h21) dst.2 t1).trans
    fun m2 ⟨R2, k2, b9, b12, b13, b16, b21, H2⟩ => ?_
  have r2 := r1.kp k2.kp
  have e0 : M = cpB M p x 0 := by funext a; unfold cpB; rw [ite_eq_right (by omega)]
  refine (cp_loop hT t2 t1 ap (fun y a b => dH y (by have := hP.xH (y - x) (by omega); rwa [show x + (y - x) = y by omega] at this))
    (fun y a b => dH y (by have := hP.pH (y - p) (by omega); rwa [show p + (y - p) = y by omega] at this)) (n / 16) 0 R2 m2 (by omega) r2 b9 b13 b16 (H2.of e0)).trans fun m3 ⟨R3, k3, H3⟩ => ?_
  have r3 := r2.kp k3.kp
  refine (cp_marks (k := k) hT ho r3 H3 (x := x) (p := p) ?_ ?_ ?_ p16 (hP.pH 0 n0) (fun i hi => hP.xH i (by omega)) (by omega) dH dI).mono fun m4 ⟨R4, k4, c10, H4⟩ => ?_
  · rw [k3.sm 11 (by decide), k2.sm 11 (by decide), k1.sm 11 (by decide)]; exact h11
  · rw [k3.sm 12 (by decide)]; exact b12
  · rw [k3.sm 14 (by decide), k2.sm 14 (by decide), a14]; exact h12
  · refine ⟨R4, ⟨((k1.kp.trans k2.kp).trans k3.kp).trans k4.kp, fun q hq => ?_⟩, c10, ?_, H4⟩
    · have m : q = 30 ∨ q = 31 := by simpa using hq
      rcases m with rfl | rfl
      · rw [k4.sm 30 (by decide), k3.sm 30 (by decide), k2.sm 30 (by decide), k1.sm 30 (by decide)]
      · rw [k4.sm 31 (by decide), k3.sm 31 (by decide), k2.sm 31 (by decide), k1.sm 31 (by decide)]
    · rw [k4.sm 21 (by decide), k3.sm 21 (by decide)]; exact b21
end
end A64proof.Gcr
