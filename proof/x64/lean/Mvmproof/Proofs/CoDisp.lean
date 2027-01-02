import Mvmproof.Proofs.CoRunP

/-!
# `%co-run` looks at its function

What is in the element of `*co-fns*` may be a closure, a function's address, a cons (a closure the interpreter made), a generic function, or a symbol.  A symbol goes to `%NATIVE-SYM-RESOLVE` first, and what that
returns is looked at the same way.  Each of the others has a call of its own (`Site`).
-/
namespace Mvmproof.Co.Catch
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Entry Mvmproof.Co.Progv

section
variable {E : Env} {gc : Bool} {W W' : UInt64 → Prop} {G : Gc} {p : Gp} {c : Bc} {P : Prog} {A : Act} {K : Nat → Bool} {z : Nat} {sg : Nat → UInt64} {va vl : UInt64}

/-- `(%funcall-ic-1 f x)`, for a closure the interpreter made; `(%funcall-gf-1 f x)`, for a generic function. -/
def funcallIC : Nat := 1889
def funcallGF : Nat := 1900
/-- `(%native-sym-resolve s)`: the function the symbol names. -/
def symResolve : Nat := 1736

/-- `w` is something `%co-run` calls with the program's function `g`, the words `pre` before the value: a closure with the environment `e`, a function's address, a cons, a generic function. -/
inductive FnC (E : Env) (P : Prog) (W : UInt64 → Prop) (o : Obj) (fs : UInt64) (M : Nat → UInt8) (w : UInt64) : Nat → List UInt64 → Option UInt64 → Prop
  | clo {g : Nat} {hd code e : UInt64} : isObj w nilWord = true → w &&& 15 = 9 → Wd E W fs M (w - 9) 8 hd → hd &&& 255 = 82 → Wd E W fs M (w + 7) 8 code → Wd E W fs M (w + 15) 8 e → P.ptr code = some g → o false (w - 9) → 2 ≤ hd.toNat / 256 → code &&& 7 ≠ 1 →
      FnC E P W o fs M w g [] (some e)
  | adr {g : Nat} : w &&& 15 ≠ 9 → w &&& 15 ≠ 1 → P.ptr w = some g → FnC E P W o fs M w g [] none
  | icl : w &&& 15 = 1 → o true (w - 1) → FnC E P W o fs M w funcallIC [w] none
  | gen {hd : UInt64} : isObj w nilWord = true → w &&& 15 = 9 → Wd E W fs M (w - 9) 8 hd → hd &&& 255 = 50 → o false (w - 9) → FnC E P W o fs M w funcallGF [w] none
theorem FnC.keep {o : Obj} {M M' : Nat → UInt8} {fs w : UInt64} {g : Nat} {ar : List UInt64} {ce : Option UInt64} (h : FnC E P W o fs M w g ar ce) (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) :
    FnC E P W o fs M' w g ar ce := by
  cases h with
  | clo a b c d e f g h i k => exact .clo a b (c.keep hM) d (e.keep hM) (f.keep hM) g h i k
  | adr a b c => exact .adr a b c
  | icl a b => exact .icl a b
  | gen a b c d e => exact .gen a b (c.keep hM) d e
theorem Wd.weak {fs a v : UInt64} {n : Nat} {M : Nat → UInt8} (h : Wd E W fs M a n v) (hW : ∀ y, W' y → W y) : Wd E W' fs M a n v := ⟨fun i hi => ⟨(h.1 i hi).1, (h.1 i hi).2.1, fun q => (h.1 i hi).2.2 (hW _ q)⟩, h.2⟩
/-- Counted on over more changes, so over fewer. -/
theorem FnC.weak {o : Obj} {M : Nat → UInt8} {fs w : UInt64} {g : Nat} {ar : List UInt64} {ce : Option UInt64} (h : FnC E P W o fs M w g ar ce) (hW : ∀ y, W' y → W y) : FnC E P W' o fs M w g ar ce := by
  cases h with
  | clo a b c d e f g h i k => exact .clo a b (Wd.weak c hW) d (Wd.weak e hW) (Wd.weak f hW) g h i k
  | adr a b c => exact .adr a b c
  | icl a b => exact .icl a b
  | gen a b c d e => exact .gen a b (Wd.weak c hW) d e
/-- What the look at the tag and the subtag before the resolver sees. -/
def NoSym (E : Env) (W : UInt64 → Prop) (fs : UInt64) (M : Nat → UInt8) (w : UInt64) : Prop :=
  w &&& 15 ≠ 9 ∨ isObj w nilWord = true ∧ w &&& 15 = 9 ∧ ∃ hd, Wd E W fs M (w - 9) 8 hd ∧ hd &&& 255 ≠ 80
/-- And a symbol. -/
def IsSym (E : Env) (W : UInt64 → Prop) (o : Obj) (fs : UInt64) (M : Nat → UInt8) (w : UInt64) : Prop :=
  isObj w nilWord = true ∧ w &&& 15 = 9 ∧ o false (w - 9) ∧ ∃ hd, Wd E W fs M (w - 9) 8 hd ∧ hd &&& 255 = 80
theorem FnC.noSym {o : Obj} {M : Nat → UInt8} {fs w : UInt64} {g : Nat} {ar : List UInt64} {ce : Option UInt64} (h : FnC E P W o fs M w g ar ce) : NoSym E W fs M w := by
  cases h with
  | clo a b c d => exact .inr ⟨a, b, _, c, by rw [d]; decide⟩
  | adr a b c => exact .inl a
  | icl a _ => exact .inl (by rw [a]; decide)
  | gen a b c d => exact .inr ⟨a, b, _, c, by rw [d]; decide⟩

/-! ## The runs on symbols -/
def crO : Run := seg_lit% Sy.run [] cfS coRunF 53 23 (syG 8 [(16, .k nilWord)] 3 0) [false, true, false, false, false, false, false, false, true]
def crN : Run := seg_lit% Sy.run [] cfS coRunF 50 23 (syG 8 [(16, .k nilWord)] 3 0) [false, true, false, false, false, false, false, true]
def crS : Run := seg_lit% Sy.run [] cfS coRunF 59 23 (syG 8 [(16, .k nilWord)] 3 0) [false, true, false, false, false, false, false, false, false]
def crR : Run := seg_lit% Sy.run [] (sumOf []) coRunF 5 120 (syG 8 [(16, .x 16)] 3 4) []
def s125 : Sy := syG 8 [(0, .x 0), (1, .x 1), (2, .x 2), (3, .x 3), (4, .x 4)] 3 0
def crC : Run := seg_lit% Sy.run [] (sumOf []) coRunF 8 125 s125 [false, false]
def crA : Run := seg_lit% Sy.run [] (sumOf []) coRunF 10 125 s125 [true, true, true]
def crI : Run := seg_lit% Sy.run [] (sumOf []) coRunF 10 125 s125 [true, false]
def crG : Run := seg_lit% Sy.run [] (sumOf []) coRunF 19 125 s125 [false, true, true, false, false]
/-- The tag and the subtag of `t` compared with. -/
def tgC (t : T) (k : UInt64) (b : Bool) : C := .jc .bne true (.shl (.and t (.k 15)) 1) (.k k) b
def sbC (t : T) (k : UInt64) (b : Bool) : List C := [tgC t 18 false, .rd (.sub t (.k 9)) 8, .ob t, .jc .bne true (.shl (.and (.ld (.mem 0) (.sub t (.k 9)) 8) (.k 255)) 1) (.k k) b]
/-- The value in V0, NIL in V1 to V3, the function's word in V4. -/
def arg4 (t : Run) : Prop := gr t.2.1.r 0 = some (.x 101) ∧ gr t.2.1.r 1 = some (.k nilWord) ∧ gr t.2.1.r 2 = some (.k nilWord) ∧ gr t.2.1.r 3 = some (.k nilWord) ∧ gr t.2.1.r 4 = some fnG
instance : Decidable (arg4 t) := by unfold arg4; infer_instance
/-- What every run here leaves alone. -/
def Qt (t : Run) (pc : Nat) : Prop := t.1 = pc ∧ t.2.1.m = .mem 0 ∧ t.2.2.2 ≤ 4000 ∧ Kp t ∧ Sl t 3
instance : Decidable (Qt t pc) := by unfold Qt; infer_instance
def rg (t : Run) (l : List T) : Prop := ∀ i, i < 4 → gr t.2.1.r i = some (l.getD i (.k 0))
instance : Decidable (rg t l) := by unfold rg; infer_instance
theorem crO_ : Qt crO 125 ∧ crO.2.2.1 = csE ++ sbC fnG 160 true ∧ crO.2.1.st = [] ∧ arg4 crO := by decide +kernel
theorem crN_ : Qt crN 125 ∧ crN.2.2.1 = csE ++ [tgC fnG 18 true] ∧ crN.2.1.st = [] ∧ arg4 crN := by decide +kernel
theorem crS_ : Qt crS 119 ∧ crS.2.2.1 = csE ++ sbC fnG 160 false ∧ crS.2.1.st = [some (.k nilWord), some (.k nilWord), some (.k nilWord), some (.x 101)] ∧ rg crS [fnG, .k nilWord, .k nilWord, .k nilWord] ∧ crS.2.1.na = some (.k 1) := by decide +kernel
theorem crR_ : Qt crR 125 ∧ crR.2.2.1 = [] ∧ crR.2.1.st = [] ∧ rg crR [.x 403, .x 402, .x 401, .x 400] ∧ gr crR.2.1.r 4 = some (.x 16) := by decide +kernel
theorem crC_ : Qt crC 133 ∧ crC.2.2.1 = sbC (.x 4) 164 false ++ [.rd (.add (.x 4) (.k 15)) 8, .rd (.add (.x 4) (.k 7)) 8] ∧ crC.2.1.st = [] ∧ rg crC [.x 0, .x 1, .x 2, .x 3] ∧
    gr crC.2.1.r 4 = some (.ld (.mem 0) (.add (.x 4) (.k 7)) 8) ∧ gr crC.2.1.r 5 = some (.ld (.mem 0) (.add (.x 4) (.k 15)) 8) := by decide +kernel
theorem crA_ : Qt crA 159 ∧ crA.2.2.1 = [tgC (.x 4) 18 true, tgC (.x 4) 2 true, tgC (.x 4) 18 true] ∧ crA.2.1.st = [] ∧ rg crA [.x 0, .x 1, .x 2, .x 3] ∧ gr crA.2.1.r 4 = some (.x 4) ∧ crA.2.1.na = some (.k 1) := by decide +kernel
theorem crI_ : Qt crI 144 ∧ crI.2.2.1 = [tgC (.x 4) 18 true, tgC (.x 4) 2 false] ∧ crI.2.1.st = [] ∧ rg crI [.x 4, .x 0, .x 2, .x 3] ∧ crI.2.1.na = some (.k 2) := by decide +kernel
theorem crG_ : Qt crG 156 ∧ crG.2.2.1 = sbC (.x 4) 164 true ++ (tgC (.x 4) 2 true :: sbC (.x 4) 100 false) ∧ crG.2.1.st = [] ∧ rg crG [.x 4, .x 0, .x 2, .x 3] ∧ crG.2.1.na = some (.k 2) := by decide +kernel
def cr5a : Run := seg_lit% Sy.run [] (sumOf []) coRunF 1 136 (syG 8 [(16, .x 16)] 3 0) []
def cr5b : Run := seg_lit% Sy.run [] (sumOf []) coRunF 1 145 (syG 8 [(16, .x 16)] 3 0) []
def cr5c : Run := seg_lit% Sy.run [] (sumOf []) coRunF 1 157 (syG 8 [(16, .x 16)] 3 0) []
def J (t : Run) : Prop := Qt t 160 ∧ t.2.2.1 = [] ∧ t.2.1.st = [] ∧ gr t.2.1.r 16 = some (.x 16)
instance : Decidable (J t) := by unfold J; infer_instance
theorem cr5a_ : J cr5a := by decide +kernel
theorem cr5b_ : J cr5b := by decide +kernel
theorem cr5c_ : J cr5c := by decide +kernel

/-! ## The stretches -/
/-- The value in V0, NIL in V1 to V3, the function's word in V4. -/
structure Ag (A : Act) (K : Nat → Bool) (x w : UInt64) : Prop where
  r : ∀ i, i < 4 → K i = false ∧ A.s.reg i = [x].getD i nilWord
  r4 : K 4 = false ∧ A.s.reg 4 = w

theorem tn {w t : UInt64} (h : w &&& 15 ≠ t) (ht : t.toNat < 16) : (!(CC.cmp (shlW (w &&& 15) 1) (shlW t 1)).eq) = true := by
  have a := and_le w 15
  have n : (15 : UInt64).toNat = 15 := rfl
  have : shlW (w &&& 15) 1 ≠ shlW t 1 := fun e => h (u64_eq (by have := congrArg UInt64.toNat e; rw [nt_shl1 (by omega), nt_shl1 (by omega)] at this; omega))
  rw [CC.cmp_eq]; simp [this]
theorem sn {w t : UInt64} (h : w &&& 255 ≠ t) (ht : t.toNat < 256) : (!(CC.cmp (shlW (w &&& 255) 1) (shlW t 1)).eq) = true := by
  have a := and_le w 255
  have n : (255 : UInt64).toNat = 255 := rfl
  have : shlW (w &&& 255) 1 ≠ shlW t 1 := fun e => h (u64_eq (by have := congrArg UInt64.toNat e; rw [nt_shl1 (by omega), nt_shl1 (by omega)] at this; omega))
  rw [CC.cmp_eq]; simp [this]
theorem tgC_t {ρ : Val} {t : T} {k k' : UInt64} {fs : UInt64} (hk : shlW k' 1 = k) (h : t.w ρ &&& 15 ≠ k') (l : k'.toNat < 16) : C.holds ρ E gc fs (tgC t k true) := by
  subst hk
  show some (!(CC.cmp (shlW (t.w ρ &&& 15) 1) (shlW k' 1)).eq) = some true
  rw [tn h l]
theorem tgC_f {ρ : Val} {t : T} {k k' : UInt64} {fs : UInt64} (hk : shlW k' 1 = k) (h : t.w ρ &&& 15 = k') : C.holds ρ E gc fs (tgC t k false) := by
  subst hk
  show some (!(CC.cmp (shlW (t.w ρ &&& 15) 1) (shlW k' 1)).eq) = some false
  rw [h, CC.cmp_eq]; simp
/-- The conditions of a look at the subtag. -/
theorem sbC_ok {ρ : Val} {t : T} {k k' : UInt64} {fs hd : UInt64} {M : Nat → UInt8} {b : Bool} (hm : (ρ.m 0).2 = M) (hk : shlW k' 1 = k) (l : k'.toNat < 256) (o : isObj (t.w ρ) nilWord = true) (tg : t.w ρ &&& 15 = 9)
    (h : Wd E W fs M (t.w ρ - 9) 8 hd) (hb : if b then hd &&& 255 ≠ k' else hd &&& 255 = k') : ∀ q ∈ sbC t k b, C.holds ρ E gc fs q := by
  simp only [sbC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨tgC_f (by decide) tg, h.rd, o, ?_⟩
  subst hk
  show some (!(CC.cmp (shlW (readZ (ρ.m 0).2 (t.w ρ - 9) 8 &&& 255) 1) (shlW k' 1)).eq) = some b
  rw [hm, h.eq]
  cases b
  · rw [show hd &&& 255 = k' from hb, CC.cmp_eq]; simp
  · rw [sn (show hd &&& 255 ≠ k' from hb) l]

variable (hF : P.fn Progv.coRun = some coRunF) (hz : 4000 ≤ z)
include hF hz

/-- What the stretch from the `setjmp` on starts from: the element's word is `w`. -/
structure Elt (E : Env) (gc : Bool) (W : UInt64 → Prop) (G : Gc) (p : Gp) (c : Bc) (A : Act) (K : Nat → Bool) (sg : Nat → UInt64) (va vl cl v L w : UInt64) : Prop where
  cx : Cx keys E gc W G p c A.sb.fs A.s.mem
  fv : Fv E gc W p A.sb.fs A.s.mem (sg 0) cl v L
  id : IdOk (sg 0)
  fr : Fr A K 3 0 sg va vl
  rd : readZ A.s.mem (v + shlW (sg 0) 2 + 7) 8 = w
  nn : w ≠ nilWord
  arm : (∀ q ∈ armC, C.holds (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm) E gc A.sb.fs q) ∧ (∀ q ∈ refC kf 870 3487, C.holds (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm) E gc A.sb.fs q) ∧
      vw.w (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm) = v

omit hF hz in
theorem Elt.of {ks : List UInt64} {cl v L w : UInt64} (cx : Cx keys E gc W G p c A.sb.fs A.s.mem) (st : Bind.Stk keys c A.s.mem ks) (h0 : cnt kf ks = 0) (hv : Fv E gc W p A.sb.fs A.s.mem (sg 0) cl v L)
    (hx : IdOk (sg 0)) (h : Fr A K 3 0 sg va vl) (hw : readZ A.s.mem (v + shlW (sg 0) 2 + 7) 8 = w) (wn : w ≠ nilWord) : Elt E gc W G p c A K sg va vl cl v L w :=
  ⟨cx, hv, hx, h, hw, wn, ref_holds (A := A.arm) (sg := sg) (s := 870) cx st h0 k_kf hv.gv⟩

omit hF hz in
theorem Elt.csE {cl v L w : UInt64} (h : Elt E gc W G p c A K sg va vl cl v L w) :
    (∀ q ∈ csE, C.holds (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm) E gc A.arm.sb.fs q) ∧ fnG.w (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm) = w := by
  obtain ⟨c1, c2, c3⟩ := h.arm
  have hv := h.fv
  have X : ∀ i, (Ls E gc W G p ⟨kf, cl, v, sg⟩).X (100 + i) = sg i := Ls.slot
  have x0 := rv_slot (A := A.arm) (i := 0) X
  rw [show 100 + 0 = 100 from rfl] at x0
  have m0 : ((rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm).m 0).2 = A.s.mem := rfl
  have x1 := h.id.2; have l1 := hv.len
  have e2 : (shlW (shrW L 8) 1).toNat = L.toNat / 256 * 2 := by
    have := toNat_lt64 L
    have e : (shrW L 8).toNat = L.toNat / 256 := nt_shr (by decide)
    rw [nt_shl1 (by omega), e]; omega
  have := toNat_lt64 L
  have c3' : (vw.ev (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm)).1 = v := c3
  have fg : (fnG.ev (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm)).1 = w := by
    simp only [fnG, eltG, T.ev, x0, m0, c3']; exact h.rd
  refine ⟨fun q hq => ?_, fg⟩
  unfold Catch.csE at hq
  rw [List.mem_append, List.mem_append] at hq
  rcases hq with hq | hq | hq
  · exact c1 q hq
  · exact c2 q hq
  · revert q
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, fg]
    simp only [eltG, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, x0, m0, c3', hv.hdr.eq, hv.tag, hv.sub]
    exact ⟨by decide, hv.hdr.rd, hv.ob, by decide, cmp_ge (by omega) (by decide) (Nat.zero_le _), hv.hdr.rd, hv.ob, by rw [cmp_lt (by omega) (by omega) (by omega)]; rfl, fun i hi => ⟨(hv.wr i hi).1, (hv.wr i hi).2.1⟩, beq_eq_false_iff_ne.mpr h.nn⟩

/-- A stretch from the `setjmp` on. -/
theorem seg_e (H : Fns P) {cl v L w : UInt64} (h : Elt E gc W G p c A K sg va vl cl v L w) {t : Run} {fuel pc' : Nat} {or : List Bool} (q : Qt t pc') (hs : Sy.run [] cfS coRunF fuel 23 (syG 8 [(16, .k nilWord)] 3 0) or = t)
    {l : List C} (hl : t.2.2.1 = Catch.csE ++ l) (hc : ∀ q ∈ l, C.holds (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm) E gc A.arm.sb.fs q) {m' : Nat} {sg' : Nat → UInt64} (h3 : ∀ i, i < 3 → sg' i = sg i)
    (hst : ∃ es : List T, t.2.1.st = es.map some ∧ es.map (·.w (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm)) = (List.range m').map fun i => sg' (300 + i)) :
    ∃ A' K', Fr A' K' 3 m' sg' va vl ∧ Entry.Same A.arm A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      (∀ R, Runs E P gc Progv.coRun pc' z A' K' R → Runs E P gc Progv.coRun 23 z A.arm (kArm K) R) ∧
      (∀ v' e, gr t.2.1.r v' = some e → K' v' = false ∧ A'.s.reg v' = e.w (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm)) ∧
      ∀ e, t.2.1.na = some e → readZ A'.s.mem (A.sb.fs + nargsA) 4 = e.w (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm) := by
  have X : ∀ i, (Ls E gc W G p ⟨kf, cl, v, sg⟩).X (100 + i) = sg i := Ls.slot
  have rp : Rep1 (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm) A.arm coRunF.n (syG coRunF.n [(16, .k nilWord)] 3 0) A.arm (kArm K) :=
    h.fr.arm.repG X (l := [(16, .k nilWord)]) fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨by simp [kArm], rfl⟩
  have SU := Ls.sum (E := E) (gc := gc) (W := W) (G := G) (p := p) (q := ⟨kf, cl, v, sg⟩) (s := 870) (off := 3487) H (by decide) (by decide)
  obtain ⟨q1, q2, q3, ⟨q4, q5, q6⟩, q7⟩ := q
  obtain ⟨A1, K1, f1, sm1, -, m1, r1, g1, n1⟩ := seg_G (z := z) (k' := 3) (m' := m') (sg' := sg') (A := A.arm) hF SU h.cx.cc rp h.fr.arm.r17.2 h.fr.arm.r18.2 hs (by omega) q4 q5 q6 (by
    rw [hl]; intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h.csE.1 q hq
    · exact hc q hq) (fun i hi => ⟨_, q7 i hi, by rw [h3 i hi]; show ((rv _ A.arm).x _).1 = _; rw [rv_slot X]⟩) hst
  rw [q1] at r1
  exact ⟨A1, K1, f1, sm1, fun y hy => (m1 y hy).trans (by rw [q2]; rfl), r1, g1, n1⟩

/-- **From the `setjmp` to the look at the function**, what the element holds being no symbol. -/
theorem run_n (H : Fns P) {cl v L w : UInt64} (h : Elt E gc W G p c A K sg va vl cl v L w) (ns : NoSym E W' A.sb.fs A.s.mem w) :
    ∃ A' K', Fr A' K' 3 0 sg va vl ∧ Entry.Same A.arm A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧ Ag A' K' (sg 1) w ∧
      ∀ R, Runs E P gc Progv.coRun 125 z A' K' R → Runs E P gc Progv.coRun 23 z A.arm (kArm K) R := by
  have fg := h.csE.2
  have X : ∀ i, (Ls E gc W G p ⟨kf, cl, v, sg⟩).X (100 + i) = sg i := Ls.slot
  have x1 : (T.x 101).w (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm) = sg 1 := by show ((rv _ A.arm).x (100 + 1)).1 = _; rw [rv_slot X]
  have fin : ∀ {t : Run}, arg4 t → ∀ {A' : Act} {K' : Nat → Bool}, (∀ v' e, gr t.2.1.r v' = some e → K' v' = false ∧ A'.s.reg v' = e.w (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm)) → Ag A' K' (sg 1) w := by
    intro t ⟨b0, b1, b2, b3, b4⟩ A' K' g
    refine ⟨fun i hi => ?_, ⟨(g 4 _ b4).1, (g 4 _ b4).2.trans fg⟩⟩
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact ⟨(g 0 _ b0).1, (g 0 _ b0).2.trans x1⟩
    · exact g 1 _ b1
    · exact g 2 _ b2
    · exact g 3 _ b3
  rcases ns with n9 | ⟨o, tg, hd, hh, ne⟩
  · obtain ⟨a1, a2, a3, a4⟩ := crN_
    obtain ⟨A1, K1, f1, sm1, m1, r1, g1, -⟩ := seg_e (E := E) (gc := gc) hF hz H h a1 (fuel := 50) (or := [false, true, false, false, false, false, false, true]) (by kernel_rfl) a2
      (by intro q hq; rw [List.mem_singleton.mp hq]; exact tgC_t (k' := 9) (by decide) (by rw [fg]; exact n9) (by decide)) (m' := 0) (fun _ _ => rfl) ⟨[], a3, rfl⟩
    exact ⟨A1, K1, f1, sm1, m1, fin a4 g1, r1⟩
  · obtain ⟨a1, a2, a3, a4⟩ := crO_
    obtain ⟨A1, K1, f1, sm1, m1, r1, g1, -⟩ := seg_e (E := E) (gc := gc) hF hz H h a1 (fuel := 53) (or := [false, true, false, false, false, false, false, false, true]) (by kernel_rfl) a2
      (sbC_ok (k' := 80) (M := A.s.mem) rfl (by decide) (by decide) (by rw [fg]; exact o) (by rw [fg]; exact tg) (by rw [fg]; exact hh) (by exact ne)) (m' := 0) (fun _ _ => rfl) ⟨[], a3, rfl⟩
    exact ⟨A1, K1, f1, sm1, m1, fin a4 g1, r1⟩

/-- **From the `setjmp` to the call of the resolver**, with a symbol: it is in V0, and the four arguments are pushed. -/
theorem run_y (H : Fns P) {cl v L w : UInt64} (h : Elt E gc W G p c A K sg va vl cl v L w) (sy : IsSym E W' p.ob A.sb.fs A.s.mem w) :
    ∃ A' K' sg', Fr A' K' 3 4 sg' va vl ∧ (∀ i, i < 3 → sg' i = sg i) ∧ (∀ i, i < 3 → sg' (300 + i) = nilWord) ∧ sg' 303 = sg 1 ∧ Entry.Same A.arm A' ∧
      (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧ (∀ i, i < 4 → K' i = false ∧ A'.s.reg i = [w].getD i nilWord) ∧ readZ A'.s.mem (A.sb.fs + nargsA) 4 = 1 ∧
      ∀ R, Runs E P gc Progv.coRun 119 z A' K' R → Runs E P gc Progv.coRun 23 z A.arm (kArm K) R := by
  have fg := h.csE.2
  have X : ∀ i, (Ls E gc W G p ⟨kf, cl, v, sg⟩).X (100 + i) = sg i := Ls.slot
  have x1 : (T.x 101).w (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm) = sg 1 := by show ((rv _ A.arm).x (100 + 1)).1 = _; rw [rv_slot X]
  obtain ⟨o, tg, -, hd, hh, eq⟩ := sy
  obtain ⟨a1, a2, a3, a4, a5⟩ := crS_
  obtain ⟨A1, K1, f1, sm1, m1, r1, g1, n1⟩ := seg_e (E := E) (gc := gc) hF hz H h a1 (fuel := 59) (or := [false, true, false, false, false, false, false, false, false]) (by kernel_rfl) a2
    (sbC_ok (k' := 80) (M := A.s.mem) rfl (by decide) (by decide) (by rw [fg]; exact o) (by rw [fg]; exact tg) (by rw [fg]; exact hh) (by exact eq)) (m' := 4)
    (sg' := fun i => if i = 303 then sg 1 else if 300 ≤ i then nilWord else sg i) (fun i hi => by rw [if_neg (by omega), if_neg (by omega)])
    ⟨[.k nilWord, .k nilWord, .k nilWord, .x 101], a3, by simp only [List.map_cons, List.map_nil, x1]; rfl⟩
  refine ⟨A1, K1, _, f1, fun i hi => ?_, fun i hi => ?_, rfl, sm1, m1, fun i hi => ?_, n1 _ a5, r1⟩
  · rw [if_neg (by omega), if_neg (by omega)]
  · rw [if_neg (by omega), if_pos (by omega)]
  · have g := g1 i _ (a4 i hi)
    refine ⟨g.1, g.2.trans ?_⟩
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact fg
    all_goals rfl

/-- A stretch that asks nothing of the globals, from a frame with `m` words pushed to one with none. -/
theorem seg_p {m : Nat} (cc : ∀ y, CcW A.sb.fs y → E.O y) (h : Fr A K 3 m sg va vl) {l : List (Nat × T)} (hl : ∀ q ∈ l, K q.1 = false ∧ A.s.reg q.1 = q.2.w (rv (Lp sg) A)) {t : Run} {fuel pc pc' : Nat} {or : List Bool} (q : Qt t pc')
    (hs : Sy.run [] (sumOf []) coRunF fuel pc (syG 8 l 3 m) or = t) (hst : t.2.1.st = []) (hc : ∀ q ∈ t.2.2.1, C.holds (rv (Lp sg) A) E gc A.sb.fs q) :
    ∃ A' K', Fr A' K' 3 0 sg va vl ∧ Entry.Same A A' ∧ Fits 8 0 z ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧ (∀ R, Runs E P gc Progv.coRun pc' z A' K' R → Runs E P gc Progv.coRun pc z A K R) ∧
      (∀ v' e, gr t.2.1.r v' = some e → K' v' = false ∧ A'.s.reg v' = e.w (rv (Lp sg) A)) ∧ ∀ e, t.2.1.na = some e → readZ A'.s.mem (A.sb.fs + nargsA) 4 = e.w (rv (Lp sg) A) := by
  obtain ⟨q1, q2, q3, ⟨q4, q5, q6⟩, q7⟩ := q
  obtain ⟨A1, K1, f1, sm1, ft, m1, r1, g1, n1⟩ := seg_G (z := z) (k' := 3) (m' := 0) (sg' := sg) hF nosum cc (h.repG (F := coRunF) (Λ := Lp sg) Lp.slot hl) h.r17.2 h.r18.2 hs (by omega) q4 q5 q6 hc
    (fun i hi => ⟨_, q7 i hi, by show ((rv _ A).x _).1 = _; rw [rv_slot Lp.slot]⟩) ⟨[], hst, rfl⟩
  rw [q1] at r1
  exact ⟨A1, K1, f1, sm1, ft, fun y hy => (m1 y hy).trans (by rw [q2]; rfl), r1, g1, n1⟩

/-- **Back from the resolver**: the four arguments again, the function's word in V4. -/
theorem run_r (cc : ∀ y, CcW A.sb.fs y → E.O y) (h : Fr A K 3 4 sg va vl) (k16 : K 16 = false) (n3 : ∀ i, i < 3 → sg (300 + i) = nilWord) :
    ∃ A' K', Fr A' K' 3 0 sg va vl ∧ Entry.Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧ Ag A' K' (sg 303) (A.s.reg 16) ∧
      ∀ R, Runs E P gc Progv.coRun 125 z A' K' R → Runs E P gc Progv.coRun 120 z A K R := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := crR_
  obtain ⟨A1, K1, f1, sm1, -, m1, r1, g1, -⟩ := seg_p (E := E) (gc := gc) hF hz cc h (l := [(16, .x 16)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨k16, rfl⟩) a1 (fuel := 5) (pc := 120) (or := []) (by kernel_rfl) a3
    (by rw [a2]; exact fun _ h => nomatch h)
  have e : ∀ i, (T.x (400 + i)).w (rv (Lp sg) A) = sg (300 + i) := fun i => by show ((rv _ A).x (400 + i)).1 = _; rw [show 400 + i = 100 + (300 + i) by omega, rv_slot Lp.slot]
  refine ⟨A1, K1, f1, sm1, m1, ⟨fun i hi => ?_, g1 4 _ a5⟩, r1⟩
  have g := g1 i _ (a4 i hi)
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  · exact ⟨g.1, g.2.trans (e 3)⟩
  · exact ⟨g.1, g.2.trans ((e 2).trans (n3 2 (by decide)))⟩
  · exact ⟨g.1, g.2.trans ((e 1).trans (n3 1 (by decide)))⟩
  · exact ⟨g.1, g.2.trans ((e 0).trans (n3 0 (by decide)))⟩

/-- `%co-run` calls `g` at `pc`; `Ki` is what the callee does not know. -/
structure Site (E : Env) (P : Prog) (gc : Bool) (z pc : Nat) (A : Act) (K Ki : Nat → Bool) (g : Nat) : Prop where
  at_ : pc = 135 ∨ pc = 144 ∨ pc = 156 ∨ pc = 159
  ki : ∀ v, v ≠ 4 → K v = false → Ki v = false
  quit : ∀ R, Runs E P gc g 0 (down 8 0 z) (A.sub 8) (fun v => Ki v || spilled v) R → R.quits → Runs E P gc Progv.coRun pc z A K R
  ret : ∀ ρ s1 K1 b w R, Runs E P gc g 0 (down 8 0 z) (A.sub 8) (fun v => Ki v || spilled v) (.moved ρ (.ret s1 K1 b w)) → Runs E P gc Progv.coRun (pc + 1) z ((A.mv ρ).back s1 b w) (kBack Ki K1) R →
    Runs E P gc Progv.coRun pc z A K (R.mv ρ)
  thr : ∀ ρ d s1 g' Kt B KB w, Runs E P gc g 0 (down 8 0 z) (A.sub 8) (fun v => Ki v || spilled v) (.moved ρ (.thr d s1 g' Kt B KB w)) → Runs E P gc Progv.coRun pc z A K (.moved ρ (.thr d s1 g' Kt (A.mv ρ) K w))

omit hz in
theorem Site.ind {pc g : Nat} (hst : A.stack = []) (ft : Fits 8 0 z) (hp : pc = 135 ∨ pc = 159) (k4 : K 4 = false) (h4 : P.ptr (A.s.reg 4) = some g) : Site E P gc z pc A K (indK 4 K) g := by
  have hi : coRunF.body[pc]? = some (.callInd false 4) := by rcases hp with rfl | rfl <;> rfl
  have l : A.stack.length = 0 := by rw [hst]; rfl
  have ft : Fits coRunF.n A.stack.length z := by rw [l]; exact ft
  have dn : down 8 0 z = down coRunF.n A.stack.length z := by rw [l]; rfl
  refine ⟨by omega, fun v h h' => by unfold indK; simp [h, h', spilled], fun R h q => ?_, fun ρ s1 K1 b w R h h' => ?_, fun ρ d s1 g' Kt B KB w h => ?_⟩
  · exact .callIndX hF ft hi (by decide) k4 h4 (by rw [← dn]; exact h) q
  · exact .callIndG hF ft hi (by decide) k4 h4 (by rw [← dn]; exact h) h'
  · exact .callIndGT hF ft hi (by decide) k4 h4 (by rw [← dn]; exact h)

omit hz in
theorem Site.dir {pc g : Nat} (hst : A.stack = []) (ft : Fits 8 0 z) (hp : pc = 144 ∧ g = funcallIC ∨ pc = 156 ∧ g = funcallGF) : Site E P gc z pc A K K g := by
  have hi : coRunF.body[pc]? = some (.call g) := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have l : A.stack.length = 0 := by rw [hst]; rfl
  have ft : Fits coRunF.n A.stack.length z := by rw [l]; exact ft
  have dn : down 8 0 z = down coRunF.n A.stack.length z := by rw [l]; rfl
  refine ⟨by omega, fun v _ h' => h', fun R h q => ?_, fun ρ s1 K1 b w R h h' => ?_, fun ρ d s1 g' Kt B KB w h => ?_⟩
  · exact .callX hF ft hi (by rw [← dn]; exact h) q
  · exact .callG hF ft hi (by rw [← dn]; exact h) h'
  · exact .callGT hF ft hi (by rw [← dn]; exact h)

/-- **From the look at the function to its call.** -/
theorem run_s (cc : ∀ y, CcW A.sb.fs y → E.O y) (h : Fr A K 3 0 sg va vl) {o : Obj} {x w : UInt64} (a : Ag A K x w) {g : Nat} {ar : List UInt64} {ce : Option UInt64} (f : FnC E P W' o A.sb.fs A.s.mem w g ar ce) :
    ∃ pc A' K' Ki, Site E P gc z pc A' K' Ki g ∧ Fr A' K' 3 0 sg va vl ∧ Entry.Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      (∀ i, i < 4 → K' i = false ∧ A'.s.reg i = (ar ++ [x]).getD i nilWord) ∧ (∀ e, ce = some e → A'.cenv = some e) ∧ readZ A'.s.mem (A.sb.fs + nargsA) 4 = UInt64.ofNat (ar ++ [x]).length ∧
      ∀ R, Runs E P gc Progv.coRun pc z A' K' R → Runs E P gc Progv.coRun 125 z A K R := by
  have hl : ∀ q ∈ [((0 : Nat), T.x 0), (1, .x 1), (2, .x 2), (3, .x 3), (4, .x 4)], K q.1 = false ∧ A.s.reg q.1 = q.2.w (rv (Lp sg) A) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨(a.r 0 (by decide)).1, rfl⟩, ⟨(a.r 1 (by decide)).1, rfl⟩, ⟨(a.r 2 (by decide)).1, rfl⟩, ⟨(a.r 3 (by decide)).1, rfl⟩, ⟨a.r4.1, rfl⟩⟩
  have x4 : (T.x 4).w (rv (Lp sg) A) = w := a.r4.2
  have r0 : A.s.reg 0 = x := (a.r 0 (by decide)).2
  have rn : A.s.reg 1 = nilWord ∧ A.s.reg 2 = nilWord ∧ A.s.reg 3 = nilWord := ⟨(a.r 1 (by decide)).2, (a.r 2 (by decide)).2, (a.r 3 (by decide)).2⟩
  -- the arguments as they were
  have same : ∀ {t : Run}, rg t [.x 0, .x 1, .x 2, .x 3] → ∀ {A' : Act} {K' : Nat → Bool}, (∀ v' e, gr t.2.1.r v' = some e → K' v' = false ∧ A'.s.reg v' = e.w (rv (Lp sg) A)) →
      ∀ i, i < 4 → K' i = false ∧ A'.s.reg i = ([] ++ [x]).getD i nilWord := by
    intro t b A' K' g i hi
    have g := g i _ (b i hi)
    refine ⟨g.1, g.2.trans ?_⟩
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact r0
    · exact rn.1
    · exact rn.2.1
    · exact rn.2.2
  -- and with the function before them
  have two : ∀ {t : Run}, rg t [.x 4, .x 0, .x 2, .x 3] → ∀ {A' : Act} {K' : Nat → Bool}, (∀ v' e, gr t.2.1.r v' = some e → K' v' = false ∧ A'.s.reg v' = e.w (rv (Lp sg) A)) →
      ∀ i, i < 4 → K' i = false ∧ A'.s.reg i = ([w] ++ [x]).getD i nilWord := by
    intro t b A' K' g i hi
    have g := g i _ (b i hi)
    refine ⟨g.1, g.2.trans ?_⟩
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact x4
    · exact r0
    · exact rn.2.1
    · exact rn.2.2
  cases f with
  | @clo _ hd cd e1 o tg hh sb hc he hp =>
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := crC_
    obtain ⟨A1, K1, f1, sm1, ft, m1, r1, g1, -⟩ := seg_p (E := E) (gc := gc) hF hz cc h hl a1 (fuel := 8) (pc := 125) (or := [false, false]) (by kernel_rfl) a3 (by
      rw [a2]; intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact sbC_ok (k' := 82) (M := A.s.mem) rfl (by decide) (by decide) (by rw [x4]; exact o) (by rw [x4]; exact tg) (by rw [x4]; exact hh) (by exact sb) q hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · show ∀ i : Nat, _ → E.O ((T.x 4).w (rv (Lp sg) A) + 15 + _) ∧ ¬ CcW _ ((T.x 4).w (rv (Lp sg) A) + 15 + _); rw [x4]; exact he.rd
        · show ∀ i : Nat, _ → E.O ((T.x 4).w (rv (Lp sg) A) + 7 + _) ∧ ¬ CcW _ ((T.x 4).w (rv (Lp sg) A) + 7 + _); rw [x4]; exact hc.rd)
    have g5 : K1 5 = false ∧ A1.s.reg 5 = _ := g1 5 _ a6
    have g4 : K1 4 = false ∧ A1.s.reg 4 = _ := g1 4 _ a5
    have e5 : A1.s.reg 5 = e1 := g5.2.trans (show readZ A.s.mem ((T.x 4).w (rv (Lp sg) A) + 15) 8 = _ by rw [x4]; exact he.eq)
    have e4 : A1.s.reg 4 = cd := g4.2.trans (show readZ A.s.mem ((T.x 4).w (rv (Lp sg) A) + 7) 8 = _ by rw [x4]; exact hc.eq)
    let A2 : Act := { A1 with cenv := some (A1.s.reg 5) }
    let K2 : Nat → Bool := fun v => K1 v || spilled 5 && v == 16
    have k2 : ∀ {v}, K1 v = false → K2 v = false := fun h => by simp [K2, h, spilled]
    have f2 : Fr A2 K2 3 0 sg va vl := ⟨f1.st, f1.sl, ⟨k2 f1.r17.1, f1.r17.2⟩, ⟨k2 f1.r18.1, f1.r18.2⟩, ⟨k2 f1.r19.1, f1.r19.2⟩⟩
    have r2 : ∀ R, Runs E P gc Progv.coRun 134 z A2 K2 R → Runs E P gc Progv.coRun 133 z A1 K1 R := fun R hR => .setCenv hF (by rw [f1.st]; exact ft) rfl (by decide) g5.1 hR
    have fs2 : A2.sb.fs = A.sb.fs := by show A1.sb.fs = _; rw [sm1.sb]
    obtain ⟨A3, f3, m3, sm3, e3, ec, na, r3⟩ := nargs_step (E := E) (P := P) (gc := gc) (a := 134) (n := 1) hF ft (by rw [fs2]; exact cc) (by decide) rfl f2
    rw [fs2] at m3 na
    refine ⟨135, A3, K2, _, .ind hF f3.st ft (.inl rfl) (k2 g4.1) (by rw [e3]; show P.ptr (A1.s.reg 4) = _; rw [e4]; exact hp), f3, sm1.trans ⟨sm3.sb, sm3.w, sm3.up, sm3.hd, sm3.hd0⟩, fun y hy => (m3 y hy).trans (m1 y hy),
      fun i hi => ⟨k2 (same a4 g1 i hi).1, by rw [e3]; exact (same a4 g1 i hi).2⟩, fun e' h' => ?_, na, fun R hR => r1 R (r2 R (r3 R hR))⟩
    cases h'; rw [ec]; exact congrArg some e5
  | adr n9 n1 hp =>
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := crA_
    have t9 : ∀ {fs}, C.holds (rv (Lp sg) A) E gc fs (tgC (.x 4) 18 true) := tgC_t (k' := 9) (by decide) (by rw [x4]; exact n9) (by decide)
    obtain ⟨A1, K1, f1, sm1, ft, m1, r1, g1, n1'⟩ := seg_p (E := E) (gc := gc) hF hz cc h hl a1 (fuel := 10) (pc := 125) (or := [true, true, true]) (by kernel_rfl) a3 (by
      rw [a2]; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨t9, tgC_t (k' := 1) (by decide) (by rw [x4]; exact n1) (by decide), t9⟩)
    exact ⟨159, A1, K1, _, .ind hF f1.st ft (.inr rfl) (g1 4 _ a5).1 (by rw [(g1 4 _ a5).2, x4]; exact hp), f1, sm1, m1, same a4 g1, (fun e h => nomatch h), n1' _ a6, r1⟩
  | icl t1 =>
    obtain ⟨a1, a2, a3, a4, a6⟩ := crI_
    obtain ⟨A1, K1, f1, sm1, ft, m1, r1, g1, n1'⟩ := seg_p (E := E) (gc := gc) hF hz cc h hl a1 (fuel := 10) (pc := 125) (or := [true, false]) (by kernel_rfl) a3 (by
      rw [a2]; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨tgC_t (k' := 9) (by decide) (by rw [x4, t1]; decide) (by decide), tgC_f (k' := 1) (by decide) (by rw [x4]; exact t1)⟩)
    exact ⟨144, A1, K1, _, .dir hF f1.st ft (.inl ⟨rfl, rfl⟩), f1, sm1, m1, two a4 g1, (fun e h => nomatch h), n1' _ a6, r1⟩
  | @gen hd o tg hh sb =>
    obtain ⟨a1, a2, a3, a4, a6⟩ := crG_
    have x : ∀ {k k' : UInt64} {b : Bool}, shlW k' 1 = k → k'.toNat < 256 → (if b then hd &&& 255 ≠ k' else hd &&& 255 = k') → ∀ q ∈ sbC (.x 4) k b, C.holds (rv (Lp sg) A) E gc A.sb.fs q := fun h1 h2 h3 =>
      sbC_ok (M := A.s.mem) rfl h1 h2 (by rw [x4]; exact o) (by rw [x4]; exact tg) (by rw [x4]; exact hh) h3
    obtain ⟨A1, K1, f1, sm1, ft, m1, r1, g1, n1'⟩ := seg_p (E := E) (gc := gc) hF hz cc h hl a1 (fuel := 19) (pc := 125) (or := [false, true, true, false, false]) (by kernel_rfl) a3 (by
      rw [a2]; intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact x (k' := 82) (b := true) (by decide) (by decide) (by show _ ≠ _; rw [sb]; decide) q hq
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact tgC_t (k' := 1) (by decide) (by rw [x4, tg]; decide) (by decide)
        · exact x (k' := 50) (b := false) (by decide) (by decide) (by exact sb) q hq)
    exact ⟨156, A1, K1, _, .dir hF f1.st ft (.inr ⟨rfl, rfl⟩), f1, sm1, m1, two a4 g1, (fun e h => nomatch h), n1' _ a6, r1⟩

/-- **Back from the function**, at the disarming. -/
theorem run_d (cc : ∀ y, CcW A.sb.fs y → E.O y) {pc : Nat} (hp : pc = 135 ∨ pc = 144 ∨ pc = 156 ∨ pc = 159) (h : Fr A K 3 0 sg va vl) (k16 : K 16 = false) :
    ∃ A' K', Fr A' K' 3 0 sg va vl ∧ (K' 16 = false ∧ A'.s.reg 16 = A.s.reg 16) ∧ Entry.Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc Progv.coRun 160 z A' K' R → Runs E P gc Progv.coRun (pc + 1) z A K R := by
  have go : ∀ {t : Run} {pc' : Nat}, J t → Sy.run [] (sumOf []) coRunF 1 pc' (syG 8 [(16, .x 16)] 3 0) [] = t →
      ∃ A' K', Fr A' K' 3 0 sg va vl ∧ (K' 16 = false ∧ A'.s.reg 16 = A.s.reg 16) ∧ Entry.Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
        ∀ R, Runs E P gc Progv.coRun 160 z A' K' R → Runs E P gc Progv.coRun pc' z A K R := by
    intro t pc' ⟨a1, a2, a3, a4⟩ hs
    obtain ⟨A1, K1, f1, sm1, -, m1, r1, g1, -⟩ := seg_p (E := E) (gc := gc) hF hz cc h (l := [(16, .x 16)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨k16, rfl⟩) a1 hs a3 (by rw [a2]; exact fun _ h => nomatch h)
    exact ⟨A1, K1, f1, g1 16 _ a4, sm1, m1, r1⟩
  rcases hp with rfl | rfl | rfl | rfl
  · exact go cr5a_ (by kernel_rfl)
  · exact go cr5b_ (by kernel_rfl)
  · exact go cr5c_ (by kernel_rfl)
  · exact ⟨A, K, h, ⟨k16, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ h => h⟩
end
end Mvmproof.Co.Catch
