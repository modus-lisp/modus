import Mvmproof.Proofs.CollLoopRun

/-!
# One round of the scan loop, the rest: over an object of plain bytes, or to the call
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca]

section
variable {code : List UInt8} {base A : Nat} {sp : UInt64} {M : Nat → UInt8} {R : Nat → UInt64} {m : X} {z : UInt64 × UInt64 × (Nat → XV)} {G : Geo} {L c p : Nat}

/-- The registers when it is one of plain bytes. -/
def rL : List Ex := [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5, .ld (.mem 0) (.x 10) 8, .x 7, .and (.ld (.mem 0) (.x 10) 8) (.k 255), .x 9, .x 10, .x 11, .k 0, .x 13, .k 0, .x 15]

theorem lp_yes (h : Lpx code base A L G sp M R c p) {R1 : Nat → UInt64} (k : Kp R R1) (k13 : R1 13 = R 13) (H : Pt L sp 7 z 73 M R1 [] m) {w : UInt64}
    (hw : (Ex.ld (.mem 0) (.x 10) 8).w (Vl.at L sp M R1 [] m) = w) {or : List Bool} {s' : Cs} {cs : List Cn} (hg : Cs.goes loopT 7 [384, 231] 73 (Cs.at0 0) or = some (231, s', cs))
    (e1 : s'.r = rL) (e2 : s'.st = []) (e3 : s'.m = .mem 0) (hc : ∀ c ∈ cs, c.holds (Vl.at L sp M R1 [] m) sp 7) :
    Reaches code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ (R' 6 = w ∧ R' 8 = w &&& 255) ∧ Pt L sp 7 z 231 M R' [] m') m := by
  have hx := h.cx.kp k
  obtain ⟨r, st, fl, mm⟩ := s'
  subst e1 e2 e3
  refine (seg0 hg h.tab hx.stk.fit rfl hx.r12 hx.r14 H hc).mono fun _ h' => ⟨_, k.trans ?_, ?_, ?_, h'⟩
  · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact k13
  · exact ⟨hw, congrArg (· &&& (255 : UInt64)) hw⟩

/-- Are they plain bytes? -/
theorem lp_kind (h : Lpx code base A L G sp M R c p) (hl : c < p) {R1 : Nat → UInt64} (k : Kp R R1) (k13 : R1 13 = R 13) (H : Pt L sp 7 z 73 M R1 [] m) :
    Reaches code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ (read64 M (UInt64.ofNat c) &&& 255 ∈ leafs → R' 6 = read64 M (UInt64.ofNat c) ∧ R' 8 = read64 M (UInt64.ofNat c) &&& 255) ∧
      Pt L sp 7 z (if read64 M (UInt64.ofNat c) &&& 255 ∈ leafs then 231 else 384) M R' [] m') m := by
  have hx := h.cx.kp k
  have h1 := h.hi; have h2 := h.ne; have h3 := h.lo; have h4 := h.c8; have h5 := hx.ok.al.2.2.2.1
  have hH : ∀ i, i < 8 → G.H (c + i) := fun i hi => .inr (.inl ⟨by omega, by omega⟩)
  have c10 : R1 10 = UInt64.ofNat c := (k 10 (by decide)).trans h.cur
  have o1 : (Cn.off (.x 10) 8).holds (Vl.at L sp M R1 [] m) sp 7 := by
    show ∀ i : Nat, i < 8 → Off sp 7 (R1 10 + i.toUInt64).toNat
    rw [c10]; exact hx.offH hH
  have hw : (Ex.ld (.mem 0) (.x 10) 8).w (Vl.at L sp M R1 [] m) = read64 M (UInt64.ofNat c) := by
    show readZ M (R1 10) 8 = _; rw [c10, readZ_8]
  have hb : (Ex.and (.ld (.mem 0) (.x 10) 8) (.k 255)).w (Vl.at L sp M R1 [] m) = read64 M (UInt64.ofNat c) &&& 255 := congrArg (· &&& (255 : UInt64)) hw
  generalize read64 M (UInt64.ofNat c) = w at hw hb ⊢
  have q : ∀ v : UInt64, ∀ t : Bool, (t = true) = (w &&& 255 = v) → (Cn.q (.eq (.and (.ld (.mem 0) (.x 10) 8) (.k 255)) (.k v)) t).holds (Vl.at L sp M R1 [] m) sp 7 := fun v t e => q_eq hb rfl t e
  have yes : ∀ {v : UInt64}, w &&& 255 = v → v ∈ leafs → Reaches code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ (R' 6 = w ∧ R' 8 = w &&& 255) ∧ Pt L sp 7 z 231 M R' [] m') m →
      Reaches code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ (w &&& 255 ∈ leafs → R' 6 = w ∧ R' 8 = w &&& 255) ∧ Pt L sp 7 z (if w &&& 255 ∈ leafs then 231 else 384) M R' [] m') m := fun e hv hh => by
    rw [ite_eq_left (by rw [e]; exact hv)]
    exact hh.mono fun _ ⟨R', a1, a2, a3, a4⟩ => ⟨R', a1, a2, fun _ => a3, a4⟩
  by_cases h16 : w &&& 255 = 16
  · exact yes h16 (by decide) (lp_yes h k k13 H hw lpL16 rfl rfl rfl (al_mem o1 (al_mem (q _ _ (t1 h16)) nofun)))
  by_cases h17 : w &&& 255 = 17
  · exact yes h17 (by decide) (lp_yes h k k13 H hw lpL17 rfl rfl rfl (al_mem o1 (al_mem (q _ _ (f1 h16)) (al_mem (q _ _ (t1 h17)) nofun))))
  by_cases h18 : w &&& 255 = 18
  · exact yes h18 (by decide) (lp_yes h k k13 H hw lpL18 rfl rfl rfl (al_mem o1 (al_mem (q _ _ (f1 h16)) (al_mem (q _ _ (f1 h17)) (al_mem (q _ _ (t1 h18)) nofun)))))
  by_cases h19 : w &&& 255 = 19
  · exact yes h19 (by decide) (lp_yes h k k13 H hw lpL19 rfl rfl rfl (al_mem o1 (al_mem (q _ _ (f1 h16)) (al_mem (q _ _ (f1 h17)) (al_mem (q _ _ (f1 h18)) (al_mem (q _ _ (t1 h19)) nofun))))))
  by_cases h20 : w &&& 255 = 20
  · exact yes h20 (by decide) (lp_yes h k k13 H hw lpL20 rfl rfl rfl (al_mem o1 (al_mem (q _ _ (f1 h16)) (al_mem (q _ _ (f1 h17)) (al_mem (q _ _ (f1 h18)) (al_mem (q _ _ (f1 h19)) (al_mem (q _ _ (t1 h20)) nofun)))))))
  by_cases h21 : w &&& 255 = 21
  · exact yes h21 (by decide) (lp_yes h k k13 H hw lpL21 rfl rfl rfl (al_mem o1 (al_mem (q _ _ (f1 h16)) (al_mem (q _ _ (f1 h17)) (al_mem (q _ _ (f1 h18)) (al_mem (q _ _ (f1 h19)) (al_mem (q _ _ (f1 h20)) (al_mem (q _ _ (t1 h21)) nofun))))))))
  by_cases h22 : w &&& 255 = 22
  · exact yes h22 (by decide) (lp_yes h k k13 H hw lpL22 rfl rfl rfl (al_mem o1 (al_mem (q _ _ (f1 h16)) (al_mem (q _ _ (f1 h17)) (al_mem (q _ _ (f1 h18)) (al_mem (q _ _ (f1 h19)) (al_mem (q _ _ (f1 h20)) (al_mem (q _ _ (f1 h21)) (al_mem (q _ _ (t1 h22)) nofun)))))))))
  by_cases h23 : w &&& 255 = 23
  · exact yes h23 (by decide) (lp_yes h k k13 H hw lpL23 rfl rfl rfl (al_mem o1 (al_mem (q _ _ (f1 h16)) (al_mem (q _ _ (f1 h17)) (al_mem (q _ _ (f1 h18)) (al_mem (q _ _ (f1 h19)) (al_mem (q _ _ (f1 h20)) (al_mem (q _ _ (f1 h21)) (al_mem (q _ _ (f1 h22)) (al_mem (q _ _ (t1 h23)) nofun))))))))))
  by_cases h24 : w &&& 255 = 24
  · exact yes h24 (by decide) (lp_yes h k k13 H hw lpL24 rfl rfl rfl (al_mem o1 (al_mem (q _ _ (f1 h16)) (al_mem (q _ _ (f1 h17)) (al_mem (q _ _ (f1 h18)) (al_mem (q _ _ (f1 h19)) (al_mem (q _ _ (f1 h20)) (al_mem (q _ _ (f1 h21)) (al_mem (q _ _ (f1 h22)) (al_mem (q _ _ (f1 h23)) (al_mem (q _ _ (t1 h24)) nofun)))))))))))
  by_cases h49 : w &&& 255 = 49
  · exact yes h49 (by decide) (lp_yes h k k13 H hw lpL49 rfl rfl rfl (al_mem o1 (al_mem (q _ _ (f1 h16)) (al_mem (q _ _ (f1 h17)) (al_mem (q _ _ (f1 h18)) (al_mem (q _ _ (f1 h19)) (al_mem (q _ _ (f1 h20)) (al_mem (q _ _ (f1 h21)) (al_mem (q _ _ (f1 h22)) (al_mem (q _ _ (f1 h23)) (al_mem (q _ _ (f1 h24)) (al_mem (q _ _ (t1 h49)) nofun))))))))))))
  by_cases h96 : w &&& 255 = 96
  · exact yes h96 (by decide) (lp_yes h k k13 H hw lpL96 rfl rfl rfl (al_mem o1 (al_mem (q _ _ (f1 h16)) (al_mem (q _ _ (f1 h17)) (al_mem (q _ _ (f1 h18)) (al_mem (q _ _ (f1 h19)) (al_mem (q _ _ (f1 h20)) (al_mem (q _ _ (f1 h21)) (al_mem (q _ _ (f1 h22)) (al_mem (q _ _ (f1 h23)) (al_mem (q _ _ (f1 h24)) (al_mem (q _ _ (f1 h49)) (al_mem (q _ _ (t1 h96)) nofun)))))))))))))
  by_cases h100 : w &&& 255 = 100
  · exact yes h100 (by decide) (lp_yes h k k13 H hw lpL100 rfl rfl rfl (al_mem o1 (al_mem (q _ _ (f1 h16)) (al_mem (q _ _ (f1 h17)) (al_mem (q _ _ (f1 h18)) (al_mem (q _ _ (f1 h19)) (al_mem (q _ _ (f1 h20)) (al_mem (q _ _ (f1 h21)) (al_mem (q _ _ (f1 h22)) (al_mem (q _ _ (f1 h23)) (al_mem (q _ _ (f1 h24)) (al_mem (q _ _ (f1 h49)) (al_mem (q _ _ (f1 h96)) (al_mem (q _ _ (t1 h100)) nofun))))))))))))))
  by_cases h101 : w &&& 255 = 101
  · exact yes h101 (by decide) (lp_yes h k k13 H hw lpL101 rfl rfl rfl (al_mem o1 (al_mem (q _ _ (f1 h16)) (al_mem (q _ _ (f1 h17)) (al_mem (q _ _ (f1 h18)) (al_mem (q _ _ (f1 h19)) (al_mem (q _ _ (f1 h20)) (al_mem (q _ _ (f1 h21)) (al_mem (q _ _ (f1 h22)) (al_mem (q _ _ (f1 h23)) (al_mem (q _ _ (f1 h24)) (al_mem (q _ _ (f1 h49)) (al_mem (q _ _ (f1 h96)) (al_mem (q _ _ (f1 h100)) (al_mem (q _ _ (t1 h101)) nofun)))))))))))))))
  by_cases h102 : w &&& 255 = 102
  · exact yes h102 (by decide) (lp_yes h k k13 H hw lpL102 rfl rfl rfl (al_mem o1 (al_mem (q _ _ (f1 h16)) (al_mem (q _ _ (f1 h17)) (al_mem (q _ _ (f1 h18)) (al_mem (q _ _ (f1 h19)) (al_mem (q _ _ (f1 h20)) (al_mem (q _ _ (f1 h21)) (al_mem (q _ _ (f1 h22)) (al_mem (q _ _ (f1 h23)) (al_mem (q _ _ (f1 h24)) (al_mem (q _ _ (f1 h49)) (al_mem (q _ _ (f1 h96)) (al_mem (q _ _ (f1 h100)) (al_mem (q _ _ (f1 h101)) (al_mem (q _ _ (t1 h102)) nofun))))))))))))))))
  have no : ¬ w &&& 255 ∈ leafs := by
    simp only [leafs, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h16, h17, h18, h19, h20, h21, h22, h23, h24, h49, h96, h100, h101, h102⟩
  rw [ite_eq_right no]
  refine (seg0 lpN h.tab hx.stk.fit rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q _ _ (f1 h16)) (al_mem (q _ _ (f1 h17)) (al_mem (q _ _ (f1 h18)) (al_mem (q _ _ (f1 h19)) (al_mem (q _ _ (f1 h20)) (al_mem (q _ _ (f1 h21)) (al_mem (q _ _ (f1 h22)) (al_mem (q _ _ (f1 h23)) (al_mem (q _ _ (f1 h24)) (al_mem (q _ _ (f1 h49)) (al_mem (q _ _ (f1 h96)) (al_mem (q _ _ (f1 h100)) (al_mem (q _ _ (f1 h101)) (al_mem (q _ _ (f1 h102)) nofun)))))))))))))))).mono fun _ h' => ⟨_, k.trans ?_, ?_, fun q => absurd q no, h'⟩
  · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact k13

/-- The size, as `copy_object` has it. -/
theorem lp_size (h : Lpx code base A L G sp M R c p) {R1 : Nat → UInt64} {w : UInt64} (k : Kp R R1) (k13 : R1 13 = R 13) (h6 : R1 6 = w) (h8 : R1 8 = w &&& 255) (H : Pt L sp 7 z 231 M R1 [] m) :
    Reaches code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ R' 9 = osz false w ∧ Pt L sp 7 z 325 M R' [] m') m := by
  have hx := h.cx.kp k
  have q : ∀ v : UInt64, ∀ t : Bool, (t = true) = (w &&& 255 = v) → (Cn.q (.eq (.x 8) (.k v)) t).holds (Vl.at L sp M R1 [] m) sp 7 := fun v t e => q_eq (ρ := Vl.at L sp M R1 [] m) (a := .x 8) (u := w &&& 255) (b := .k v) h8 rfl t e
  by_cases h17 : w &&& 255 = 17
  · refine (seg0 lpZ17 h.tab hx.stk.fit rfl hx.r12 hx.r14 H (al_mem (q _ _ (t1 h17)) nofun)).mono fun _ h' => ⟨_, k.trans ?_, ?_, ?_, h'⟩
    · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · exact k13
    · subst h6; unfold osz; rw [ite_eq_right (by decide)]; simp only [h17]; rfl
  by_cases h19 : w &&& 255 = 19
  · refine (seg0 lpZ19 h.tab hx.stk.fit rfl hx.r12 hx.r14 H (al_mem (q _ _ (f1 h17)) (al_mem (q _ _ (t1 h19)) nofun))).mono fun _ h' => ⟨_, k.trans ?_, ?_, ?_, h'⟩
    · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · exact k13
    · subst h6; unfold osz; rw [ite_eq_right (by decide)]; simp only [h19]; rfl
  by_cases h18 : w &&& 255 = 18
  · refine (seg0 lpZ18 h.tab hx.stk.fit rfl hx.r12 hx.r14 H (al_mem (q _ _ (f1 h17)) (al_mem (q _ _ (f1 h19)) (al_mem (q _ _ (t1 h18)) nofun)))).mono fun _ h' => ⟨_, k.trans ?_, ?_, ?_, h'⟩
    · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · exact k13
    · subst h6; unfold osz; rw [ite_eq_right (by decide)]; simp only [h18]; rfl
  by_cases h21 : w &&& 255 = 21
  · refine (seg0 lpZ21 h.tab hx.stk.fit rfl hx.r12 hx.r14 H (al_mem (q _ _ (f1 h17)) (al_mem (q _ _ (f1 h19)) (al_mem (q _ _ (f1 h18)) (al_mem (q _ _ (t1 h21)) nofun))))).mono fun _ h' => ⟨_, k.trans ?_, ?_, ?_, h'⟩
    · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · exact k13
    · subst h6; unfold osz; rw [ite_eq_right (by decide)]; simp only [h21]; rfl
  by_cases h23 : w &&& 255 = 23
  · refine (seg0 lpZ23 h.tab hx.stk.fit rfl hx.r12 hx.r14 H (al_mem (q _ _ (f1 h17)) (al_mem (q _ _ (f1 h19)) (al_mem (q _ _ (f1 h18)) (al_mem (q _ _ (f1 h21)) (al_mem (q _ _ (t1 h23)) nofun)))))).mono fun _ h' => ⟨_, k.trans ?_, ?_, ?_, h'⟩
    · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · exact k13
    · subst h6; unfold osz; rw [ite_eq_right (by decide)]; simp only [h23]; rfl
  refine (seg0 lpZ h.tab hx.stk.fit rfl hx.r12 hx.r14 H (al_mem (q _ _ (f1 h17)) (al_mem (q _ _ (f1 h19)) (al_mem (q _ _ (f1 h18)) (al_mem (q _ _ (f1 h21)) (al_mem (q _ _ (f1 h23)) nofun)))))).mono fun _ h' => ⟨_, k.trans ?_, ?_, ?_, h'⟩
  · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact k13
  · subst h6; unfold osz; rw [ite_eq_right (by decide), ite_eq_right (fun q => q.elim h17 h19), ite_eq_right (fun q => q.elim h18 fun q => q.elim h21 h23)]; rfl

/-- Over it. -/
theorem lp_over (h : Lpx code base A L G sp M R c p) {R1 : Nat → UInt64} {n : Nat} (k : Kp R R1) (k13 : R1 13 = R 13) (h9 : R1 9 = UInt64.ofNat n) (H : Pt L sp 7 z 325 M R1 [] m)
    (hn : c + n = p ∨ (c + n < p ∧ bitAt M G.b G.pb (c + n) = true)) :
    Reaches code base (fun m' => ∃ R', Kl R R' ∧ R' 13 = R 13 ∧ R' 10 = UInt64.ofNat (c + n) ∧ Pt L sp 7 z 0 M R' [] m') m := by
  have hx := h.cx.kp k
  have h1 := h.hi; have h2 := h.ne; have h3 := h.lo
  have ea : (Ex.add (.x 10) (.x 9)).w (Vl.at L sp M R1 [] m) = UInt64.ofNat (c + n) := by
    show R1 10 + R1 9 = _; rw [k 10 (by decide), h.cur, h9, UInt64.ofNat_add]
  have e13 : (Ex.x 13).w (Vl.at L sp M R1 [] m) = UInt64.ofNat p := k13.trans h.fr
  have kl : ∀ {R2 : Nat → UInt64}, R2 1 = R1 1 → R2 3 = R1 3 → R2 5 = R1 5 → R2 7 = R1 7 → R2 11 = R1 11 → R2 15 = R1 15 → R2 12 = 0 → R2 14 = 0 → Kl R R2 := fun a1 a2 a3 a4 a5 a6 a7 a8 => k.kl.trans fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a1
    · exact a2
    · exact a3
    · exact a4
    · exact a5
    · exact a7.trans hx.r12.symm
    · exact a8.trans hx.r14.symm
    · exact a6
  rcases hn with e | ⟨l, s⟩
  · refine (seg0 lpO h.tab hx.stk.fit rfl hx.r12 hx.r14 H (al_mem (q_eq ea e13 _ (t1 (by rw [e]))) nofun)).mono fun _ h' => ⟨_, ?_, ?_, ?_, h'⟩
    · exact kl rfl rfl rfl rfl rfl rfl rfl rfl
    · exact k13
    · exact ea
  · have cov := hx.ok.cov (c + n) (.inr (.inl ⟨by omega, by omega⟩))
    obtain ⟨oa, qa, -, -⟩ := bit_q (ρ := Vl.at L sp M R1 [] m) (cap := 7) (a := .add (.x 10) (.x 9)) hx.mem.bm hx.ok hx.stk.bm rfl ea cov.1 cov.2
    have o1 : (Cn.off (.k 268439040) 8).holds (Vl.at L sp M R1 [] m) sp 7 := hx.offLow (a := 268439040) (by decide) (by decide)
    have o2 : (Cn.off (.k 268439064) 8).holds (Vl.at L sp M R1 [] m) sp 7 := hx.offLow (a := 268439064) (by decide) (by decide)
    have q1 := q_eq (sp := sp) (cap := 7) ea e13 false (f1 fun q => by have := congrArg UInt64.toNat q; rw [on (by omega), on (by omega)] at this; omega)
    have q2 : (Cn.q (.le (Ex.add (.x 10) (.x 9)) (.x 13)) true).holds (Vl.at L sp M R1 [] m) sp 7 := by
      show decide ((Ex.add (.x 10) (.x 9)).w (Vl.at L sp M R1 [] m) ≤ (Ex.x 13).w (Vl.at L sp M R1 [] m)) = true
      rw [ea, e13]; exact decide_eq_true (by rw [UInt64.le_iff_toNat_le, on (by omega), on (by omega)]; omega)
    refine (seg0 lpM h.tab hx.stk.fit rfl hx.r12 hx.r14 H (al_mem q1 (al_mem q2 (al_mem o1 (al_mem o2 (al_mem oa (al_mem (qa _ s) nofun))))))).mono fun _ h' => ⟨_, ?_, ?_, ?_, h'⟩
    · exact kl rfl rfl rfl rfl rfl rfl rfl rfl
    · exact k13
    · exact ea

/-- **A round, over an object of plain bytes.** -/
theorem lp_leaf (h : Lpx code base A L G sp M R c p) (hl : c < p) (hf : Lfa G M c) {n : Nat} (hz : osz false (read64 M (UInt64.ofNat c)) = UInt64.ofNat n)
    (hn : c + n = p ∨ (c + n < p ∧ bitAt M G.b G.pb (c + n) = true)) (H : Pt L sp 7 z 0 M R [] m) :
    Reaches code base (fun m' => ∃ R', Kl R R' ∧ R' 13 = R 13 ∧ R' 10 = UInt64.ofNat (c + n) ∧ Pt L sp 7 z 0 M R' [] m') m :=
  (lp_top h hl H).trans fun _ ⟨_, k1, a1, H1⟩ => by
    rw [ite_eq_left ⟨hf.al, hf.start, hf.kind⟩] at H1
    refine (lp_kind h hl k1 a1 H1).trans fun _ ⟨_, k2, a2, q, H2⟩ => ?_
    rw [ite_eq_left hf.leaf] at H2
    exact (lp_size h k2 a2 (q hf.leaf).1 (q hf.leaf).2 H2).trans fun _ ⟨_, k3, a3, a9, H3⟩ => lp_over h k3 a3 (a9.trans hz) H3 hn

/-- **A round, up to the call**: any other word. -/
theorem lp_word (h : Lpx code base A L G sp M R c p) (hl : c < p) (hf : ¬ Lfa G M c) (H : Pt L sp 7 z 0 M R [] m) :
    Reaches code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ R' 0 = UInt64.ofNat c ∧ Pt A sp 7 z 0 M R' [UInt64.ofNat (L + 392)] m') m :=
  (lp_top h hl H).trans fun _ ⟨_, k1, a1, H1⟩ => by
    split at H1
    · rename_i t
      refine (lp_kind h hl k1 a1 H1).trans fun _ ⟨_, k2, a2, _, H2⟩ => ?_
      rw [ite_eq_right fun q => hf ⟨t.1, t.2.1, t.2.2, q⟩] at H2
      exact lp_call h k2 a2 H2
    · exact lp_call h k1 a1 H1
end
end Mvmproof.Gcp
