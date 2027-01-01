import Mvmproof.Proofs.CollCpd

/-!
# `copy_object`, the whole
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Oth]

section
variable {ρ : Vl} {sp : UInt64} {cap : Nat}
theorem c_off {e : Ex} {a n : Nat} (he : e.w ρ = UInt64.ofNat a) (h : a + n ≤ 2 ^ 64) (ho : ∀ i, i < n → Ofr sp cap (a + i)) : (Cn.off e n).holds ρ sp cap := fun i hi => by
  rw [he, an (by omega)]; exact ho i hi
theorem c_offw {e : Ex} {a n : Nat} (he : e.w ρ = UInt64.ofNat a) (h : a + n ≤ 2 ^ 64) (ho : ∀ i, i < n → Ofw sp cap (a + i)) : (Cn.offw e n).holds ρ sp cap := fun i hi => by
  rw [he, an (by omega)]; exact ho i hi
/-- What may be written may be read. -/
theorem rW {e : Ex} {n : Nat} (h : (Cn.offw e n).holds ρ sp cap) : (Cn.off e n).holds ρ sp cap := fun i hi => (h i hi).r
theorem c_offs {e c : Ex} {a n : Nat} (he : e.w ρ = UInt64.ofNat a) (hc : (c.w ρ).toNat = n) (h : a + 8 * n ≤ 2 ^ 64) (ho : ∀ i, i < 8 * n → Ofw sp cap (a + i)) : (Cn.offs e c).holds ρ sp cap := fun i hi => by
  rw [hc] at hi
  rw [he, an (by omega)]; exact ho i hi
theorem c_dj {e f : Ex} {a b n k : Nat} (he : e.w ρ = UInt64.ofNat a) (hf : f.w ρ = UInt64.ofNat b) (h1 : a + n ≤ 2 ^ 64) (h2 : b + k < 2 ^ 64) (h : a + n ≤ b ∨ b + k ≤ a) :
    (Cn.dj e n f k).holds ρ sp cap := fun i hi => by
  rw [he, hf, UInt64.toNat_sub, an (by omega), on (by omega)]; omega
end

section
variable {code : List UInt8} {base A : Nat} {sp : UInt64} {M : Nat → UInt8} {R : Nat → UInt64} {r0 r1 r2 r3 : UInt64} {m : X} {z : Sgt} {G : Geo}

omit [Gca] [Oth] in
theorem tag_or {p t : Nat} (h1 : p % 16 = 0) (h2 : t < 16) (h3 : p + t < 2 ^ 64) : UInt64.ofNat p ||| UInt64.ofNat t = UInt64.ofNat (p + t) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, on (by omega), on (by omega), on h3]
  have := Nat.two_pow_add_eq_or_of_lt (i := 4) (b := t) (by omega) (p / 16)
  rw [show 2 ^ 4 * (p / 16) = p by omega] at this
  exact this.symm

theorem Pt.of {cap pc : Nat} {M' : Nat → UInt8} {st : List UInt64} (h : Pt A sp cap z pc M R st m) (e : M = M') : Pt A sp cap z pc M' R st m := e ▸ h

theorem Pt.st {cap pc : Nat} {st st' : List UInt64} (h : Pt A sp cap z pc M R st m) (e : st = st') : Pt A sp cap z pc M R st' m := e ▸ h

/-- The word of the bitmap that has the bit of `p`. -/
theorem bw_ok (hA : G.toBm.At M) (ho : G.Ok) (k : Bool) {p : Nat} (h1 : G.pb ≤ p) (h2 : p < G.pe) :
    ∃ w, bitWord k M (UInt64.ofNat p) = UInt64.ofNat w ∧ w + 8 < 2 ^ 64 ∧ (∀ i, i < 8 → G.In (w + i)) ∧ G.base k ≤ w ∧ w + 8 ≤ G.base k + G.len := by
  have h := (gr_lt (B := G.toBm) h1 h2).2
  have hk := ho.bm.bk k
  refine ⟨_, bitWord_eq hA ho.bm k h1 h2, by omega, fun i hi => ?_, by omega, by omega⟩
  cases k
  · exact .inl ⟨by show G.b ≤ G.b + _ + _; omega, by show G.b + _ + _ < _; omega⟩
  · exact .inr ⟨by show G.c ≤ G.c + _ + _; omega, by show G.c + _ + _ < _; omega⟩

/-- The marks of a cons, as two words written. -/
theorem marked_cons (hA : G.toBm.At M) (ho : G.Ok) {p wa wb : Nat} (h1 : G.pb ≤ p) (h2 : p < G.pe) (ea : bitWord false M (UInt64.ofNat p) = UInt64.ofNat wa) (eb : bitWord true M (UInt64.ofNat p) = UInt64.ofNat wb)
    (wa1 : wa + 8 < 2 ^ 64) (wb1 : wb + 8 < 2 ^ 64) (wab : wa + 8 ≤ wb ∨ wb + 8 ≤ wa) :
    marked true M (UInt64.ofNat p) = write64 (write64 M (UInt64.ofNat wa) (read64 M (UInt64.ofNat wa) ||| 1 <<< (granule M (UInt64.ofNat p) &&& 63))) (UInt64.ofNat wb)
      (read64 M (UInt64.ofNat wb) ||| 1 <<< (granule M (UInt64.ofNat p) &&& 63)) := by
  have hA' := setBit_At hA ho false h1 h2
  have eb' : bitWord true (setBit false M (UInt64.ofNat p)) (UInt64.ofNat p) = UInt64.ofNat wb := by
    rw [← eb, bitWord_eq hA ho.bm true h1 h2, bitWord_eq hA' ho.bm true h1 h2]
  have eg : granule (setBit false M (UInt64.ofNat p)) (UInt64.ofNat p) = granule M (UInt64.ofNat p) := by
    apply UInt64.toNat_inj.mp; rw [granule_eq hA ho.bm h1 h2, granule_eq hA' ho.bm h1 h2]
  have e1 : setBit false M (UInt64.ofNat p) = write64 M (UInt64.ofNat wa) (read64 M (UInt64.ofNat wa) ||| 1 <<< (granule M (UInt64.ofNat p) &&& 63)) := by
    unfold setBit; rw [ea]
  show setBit true (setBit false M (UInt64.ofNat p)) (UInt64.ofNat p) = _
  have : ∀ N : Nat → UInt8, setBit true N (UInt64.ofNat p) = write64 N (bitWord true N (UInt64.ofNat p)) (read64 N (bitWord true N (UInt64.ofNat p)) ||| 1 <<< (granule N (UInt64.ofNat p) &&& 63)) := fun _ => rfl
  rw [this, eb', eg, e1, rd_wr (by omega) (by omega) (by omega)]

/-- **The marks, the words, the forward.** -/
theorem cp_words (hx : Cpx code base A G sp 8 M R) (H : Pt A sp 8 z 887 M R [r0, r1, r2, r3] m) {x p n : Nat} {k : Bool} (h : Plc G x p n) (h9 : R 9 = UInt64.ofNat p) (h6 : R 6 = UInt64.ofNat x)
    (h8 : R 8 = UInt64.ofNat n) (h2 : R 2 &&& 0xFFFFFFFFFFFFFFF0 = UInt64.ofNat x) (ht : k = true ↔ R 2 &&& 15 = 1) (hn : k = true → n = 16) :
    Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ R' 0 = UInt64.ofNat (p + if k then 1 else 9) ∧
      (if k then Pt A sp 8 z 1057 (cpM k M x p n) R' [UInt64.ofNat (p + 1), r0, r1, r2, r3] m' else Pt A sp 8 z 1631 (cpM k M x p n) R' [r0, r1, r2, r3] m')) m := by
  have ho := hx.ok
  have ⟨tx, tp⟩ := h.top ho
  have ap := h.apart ho
  have n0 := h.n0; have n16 := h.n16
  have cp := ho.cov _ (h.pH 0 n0); rw [Nat.add_zero] at cp
  obtain ⟨wa, ea, wa1, wa2, wa3, wa4⟩ := bw_ok hx.mem.bm ho false cp.1 cp.2
  obtain ⟨wb, eb, wb1, wb2, wb3, wb4⟩ := bw_ok hx.mem.bm ho true cp.1 cp.2
  have dj := ho.bm.dj
  have wab : wa + 8 ≤ wb ∨ wb + 8 ≤ wa := by simp only [Bm.base] at wa3 wa4 wb3 wb4; simp at wa3 wa4 wb3 wb4; omega
  have lx : ∀ i, i < n → Ofw sp 8 (x + i) := fun i hi => hx.stk.heapW (h.xH i hi)
  have lp : ∀ i, i < n → Ofw sp 8 (p + i) := fun i hi => hx.stk.heapW (h.pH i hi)
  have la : ∀ i, i < 8 → Ofw sp 8 (wa + i) := fun i hi => hx.stk.bmW (wa2 i hi)
  have lb : ∀ i, i < 8 → Ofw sp 8 (wb + i) := fun i hi => hx.stk.bmW (wb2 i hi)
  have ll : ∀ a, 0x10000000 ≤ a → a + 8 ≤ 0x10001000 → ∀ i, i < 8 → Ofr sp 8 (a + i) := fun a h1 h2 i hi => hx.stk.lowR ⟨by omega, by omega⟩
  -- a word of low memory and a word of a bitmap
  have lw : ∀ a w, 0x10000000 ≤ a → a + 8 ≤ 0x10001000 → (∀ i, i < 8 → G.In (w + i)) → a + 8 ≤ w ∨ w + 8 ≤ a := fun a w h1 h2 h3 => by
    have q0 := ho.low _ (h3 0 (by decide)); have q7 := ho.low _ (h3 7 (by decide)); unfold Low at q0 q7; omega
  have xw : ∀ a w, (∀ i, i < 8 → G.H (a + i)) → (∀ i, i < 8 → G.In (w + i)) → a + 8 ≤ w ∨ w + 8 ≤ a := fun a w h1 h2 => by
    apply Classical.byContradiction; intro q
    by_cases c : a ≤ w
    · have := (ho.heap _ (h1 (w - a) (by omega))).2; rw [show a + (w - a) = w + 0 by omega] at this; exact this (h2 0 (by decide))
    · have := (ho.heap _ (h1 0 (by decide))).2; rw [show a + 0 = w + (a - w) by omega] at this; exact this (h2 _ (by omega))
  have Ea : (Ex.add (.ld (.mem 0) (.k 268439064) 8) (.shl (.shr (.shr (.sub (.x 9) (.ld (.mem 0) (.k 268439040) 8)) 4) 6) 3)).w (Vl.at A sp M R [r0, r1, r2, r3] m) = UInt64.ofNat wa := by
    rw [← ea]; show readZ M _ 8 + ((R 9 - readZ M _ 8) >>> 4 >>> 6) <<< 3 = _
    rw [readZ_8, readZ_8, h9]; unfold bitWord granule; rw [ite_eq_right (by decide), UInt64.add_zero]; rfl
  have Eb : (Ex.add (.add (.ld (.mem 0) (.k 268439064) 8) (.ld (.mem 0) (.k 268439448) 8)) (.shl (.shr (.shr (.sub (.x 9) (.ld (.mem 0) (.k 268439040) 8)) 4) 6) 3)).w (Vl.at A sp M R [r0, r1, r2, r3] m) = UInt64.ofNat wb := by
    rw [← eb]; show readZ M _ 8 + readZ M _ 8 + ((R 9 - readZ M _ 8) >>> 4 >>> 6) <<< 3 = _
    rw [readZ_8, readZ_8, readZ_8, h9]; unfold bitWord granule; rw [ite_eq_left rfl]; rfl
  have E6 : (Ex.x 6).w (Vl.at A sp M R [r0, r1, r2, r3] m) = UInt64.ofNat x := h6
  have E9 : (Ex.x 9).w (Vl.at A sp M R [r0, r1, r2, r3] m) = UInt64.ofNat p := h9
  have E68 : (Ex.add (.x 6) (.k 8)).w (Vl.at A sp M R [r0, r1, r2, r3] m) = UInt64.ofNat (x + 8) := by rw [UInt64.ofNat_add, ← h6]; rfl
  have E98 : (Ex.add (.x 9) (.k 8)).w (Vl.at A sp M R [r0, r1, r2, r3] m) = UInt64.ofNat (p + 8) := by rw [UInt64.ofNat_add, ← h9]; rfl
  have E2 : (Ex.and (.x 2) (.k 18446744073709551600)).w (Vl.at A sp M R [r0, r1, r2, r3] m) = UInt64.ofNat x := h2
  have l2 : (Ex.and (.x 2) (.k 15)).w (Vl.at A sp M R [r0, r1, r2, r3] m) = R 2 &&& 15 := rfl
  have opb := c_off (ρ := Vl.at A sp M R [r0, r1, r2, r3] m) (e := .k 268439040) (a := 268439040) (n := 8) rfl (by decide) (ll _ (by decide) (by decide))
  have obm := c_off (ρ := Vl.at A sp M R [r0, r1, r2, r3] m) (e := .k 268439064) (a := 268439064) (n := 8) rfl (by decide) (ll _ (by decide) (by decide))
  have okd := c_off (ρ := Vl.at A sp M R [r0, r1, r2, r3] m) (e := .k 268439448) (a := 268439448) (n := 8) rfl (by decide) (ll _ (by decide) (by decide))
  have p15 : UInt64.ofNat p ||| 15 = UInt64.ofNat (p + 15) := tag_or (t := 15) h.p16 (by decide) (by omega)
  cases k with
  | false =>
    have ht : ¬ R 2 &&& 15 = 1 := fun q => Bool.noConfusion (ht.mpr q)
    have e3 : ((Ex.shr (.x 8) 3).w (Vl.at A sp M R [r0, r1, r2, r3] m)).toNat = n / 8 := by
      show (R 8 >>> 3).toNat = _
      rw [h8, UInt64.toNat_shiftRight, on (by omega), show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftRight_eq_div_pow]
    refine (seg0 cpO hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem opb (al_mem obm (al_mem (rW (c_offw Ea (by omega) la)) (al_mem (c_offw Ea (by omega) la) (al_mem (q_eq l2 rfl _ (f1 ht))
      (al_mem (c_offs E9 e3 (by omega) fun i hi => lp i (by omega)) (al_mem (c_offs E6 e3 (by omega) fun i hi => lx i (by omega)) (al_mem (c_offw E2 (by omega) fun i hi => lx i (by omega)) nofun))))))))).mono
      fun m' h' => ⟨_, ?_, ?_, ?_, h'.of ?_⟩
    · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
    · show R 9 ||| 9 = _
      rw [h9]; exact tag_or (t := 9) h.p16 (by decide) (by omega)
    · show writeN (movsqUp (writeN M (readZ M 268439064 8 + (((R 9 - readZ M 268439040 8) >>> 4) >>> 6) <<< 3) (readZ M (readZ M 268439064 8 + (((R 9 - readZ M 268439040 8) >>> 4) >>> 6) <<< 3) 8 ||| (1 : UInt64) <<< (((R 9 - readZ M 268439040 8) >>> 4) &&& 63)) 8) (R 9) (R 6) (R 8 >>> 3).toNat) (R 2 &&& 18446744073709551600) (R 9 ||| 15) 8 = _
      rw [show readZ M 268439064 8 + (((R 9 - readZ M 268439040 8) >>> 4) >>> 6) <<< 3 = UInt64.ofNat wa from Ea, show (R 8 >>> 3).toNat = n / 8 from e3, h2, h9, h6, p15, readZ_8, readZ_8]
      unfold cpM marked
      rw [ite_eq_right (by decide)]; unfold setBit granule; rw [ea]; rfl
  | true =>
    have ht : R 2 &&& 15 = 1 := ht.mp rfl
    have hn := hn rfl
    subst hn
    have hxw := xw x wa (fun i hi => h.xH i (by omega)) wa2
    have hxw' := xw x wb (fun i hi => h.xH i (by omega)) wb2
    have hyw := xw (x + 8) wa (fun i hi => by rw [Nat.add_assoc]; exact h.xH _ (by omega)) wa2
    have hyw' := xw (x + 8) wb (fun i hi => by rw [Nat.add_assoc]; exact h.xH _ (by omega)) wb2
    have q1 := c_offw (sp := sp) (cap := 8) (n := 8) Ea (by omega) la
    have q2 := c_offw (sp := sp) (cap := 8) (n := 8) Eb (by omega) lb
    have q3 := c_offw (sp := sp) (cap := 8) (n := 8) E6 (by omega) fun i hi => lx i (by omega)
    have q4 := c_offw (sp := sp) (cap := 8) (n := 8) E68 (by omega) fun i hi => by rw [Nat.add_assoc]; exact lx _ (by omega)
    have q5 := c_offw (sp := sp) (cap := 8) (n := 8) E9 (by omega) fun i hi => lp i (by omega)
    have q6 := c_offw (sp := sp) (cap := 8) (n := 8) E98 (by omega) fun i hi => by rw [Nat.add_assoc]; exact lp _ (by omega)
    have d1 := c_dj (sp := sp) (cap := 8) (ρ := Vl.at A sp M R [r0, r1, r2, r3] m) (e := .k 268439040) (a := 268439040) (n := 8) (k := 8) rfl Ea (by decide) (by omega) (lw _ _ (by decide) (by decide) wa2)
    have d2 := c_dj (sp := sp) (cap := 8) (ρ := Vl.at A sp M R [r0, r1, r2, r3] m) (e := .k 268439064) (a := 268439064) (n := 8) (k := 8) rfl Ea (by decide) (by omega) (lw _ _ (by decide) (by decide) wa2)
    have d3 := c_dj (sp := sp) (cap := 8) (ρ := Vl.at A sp M R [r0, r1, r2, r3] m) (e := .k 268439448) (a := 268439448) (n := 8) (k := 8) rfl Ea (by decide) (by omega) (lw _ _ (by decide) (by decide) wa2)
    have d4 := c_dj (sp := sp) (cap := 8) (n := 8) (k := 8) Eb Ea (by omega) (by omega) (by omega)
    have d5 := c_dj (sp := sp) (cap := 8) (n := 8) (k := 8) E6 Eb (by omega) (by omega) hxw'
    have d6 := c_dj (sp := sp) (cap := 8) (n := 8) (k := 8) E6 Ea (by omega) (by omega) hxw
    have d7 := c_dj (sp := sp) (cap := 8) (n := 8) (k := 8) E68 E9 (by omega) (by omega) (by omega)
    have d8 := c_dj (sp := sp) (cap := 8) (n := 8) (k := 8) E68 Eb (by omega) (by omega) hyw'
    have d9 := c_dj (sp := sp) (cap := 8) (n := 8) (k := 8) E68 Ea (by omega) (by omega) hyw
    have p1 : R 9 ||| 1 = UInt64.ofNat (p + 1) := by rw [h9]; exact tag_or (t := 1) h.p16 (by decide) (by omega)
    refine (seg0 cpC hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem opb (al_mem obm (al_mem (rW q1) (al_mem q1 (al_mem (q_eq l2 rfl _ (t1 ht)) (al_mem opb (al_mem d1 (al_mem obm (al_mem d2 (al_mem okd (al_mem d3
      (al_mem (rW q2) (al_mem d4 (al_mem q2 (al_mem (rW q3) (al_mem d5 (al_mem d6 (al_mem q5 (al_mem (rW q4) (al_mem d7 (al_mem d8 (al_mem d9 (al_mem q6 (al_mem q3 nofun))))))))))))))))))))))))).mono
      fun m' h' => ⟨_, ?_, ?_, p1, (h'.of ?_).st ?_⟩
    · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
    · rw [cpM_cons hx.mem.bm ho h]
      show writeN (writeN (writeN (writeN (writeN M (readZ M 268439064 8 + (((R 9 - readZ M 268439040 8) >>> 4) >>> 6) <<< 3) (readZ M (readZ M 268439064 8 + (((R 9 - readZ M 268439040 8) >>> 4) >>> 6) <<< 3) 8 ||| (1 : UInt64) <<< (((R 9 - readZ M 268439040 8) >>> 4) &&& 63)) 8) (readZ M 268439064 8 + readZ M 268439448 8 + (((R 9 - readZ M 268439040 8) >>> 4) >>> 6) <<< 3) (readZ M (readZ M 268439064 8 + readZ M 268439448 8 + (((R 9 - readZ M 268439040 8) >>> 4) >>> 6) <<< 3) 8 ||| (1 : UInt64) <<< (((R 9 - readZ M 268439040 8) >>> 4) &&& 63)) 8)
        (R 9) (readZ M (R 6) 8) 8) (R 9 + 8) (readZ M (R 6 + 8) 8) 8) (R 6) (R 9 ||| 15) 8 = _
      rw [show readZ M 268439064 8 + (((R 9 - readZ M 268439040 8) >>> 4) >>> 6) <<< 3 = UInt64.ofNat wa from Ea,
        show readZ M 268439064 8 + readZ M 268439448 8 + (((R 9 - readZ M 268439040 8) >>> 4) >>> 6) <<< 3 = UInt64.ofNat wb from Eb, show R 6 + 8 = _ from E68, show R 9 + 8 = _ from E98, h9, h6, p15]
      rw [readZ_8, readZ_8, readZ_8, readZ_8, readZ_8]
      rw [marked_cons hx.mem.bm ho cp.1 cp.2 ea eb wa1 wb1 wab]
      have eg' : (UInt64.ofNat p - read64 M 268439040) >>> 4 = granule M (UInt64.ofNat p) := rfl
      rw [eg']
      simp only [writeN8]
    · exact congrArg (· :: [r0, r1, r2, r3]) p1
end
end Mvmproof.Gcp
