import Mvmproof.Proofs.CoFrame

/-!
# The stretches of `%co-run`

`%co-run` puts `*handler-bind-stack*`'s list under a frame of its own, arms a handler, reads the function from its element of `*co-fns*`, calls it with the first value, disarms the handler
and puts the list back, the count of values kept over that.  Here each stretch between two calls is one lemma, for a frame with `k` slots and `m` pushed words known (`Fr`).
-/
namespace Mvmproof.Co.Catch
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Entry Mvmproof.Co.Progv

/-- What is known in a frame of `n` slots: the vregs of `l`, VA, VL and NIL, the first `k` slots (variables 100 on), `m` pushed words (variables 400 on). -/
def syG (n : Nat) (l : List (Nat × T)) (k m : Nat) : Sy where
  r := (syAt ⟨0, []⟩ l 0).r
  sl := (List.range n).map fun i => if i < k then some (.x (100 + i)) else none
  st := (List.range m).map fun i => some (.x (400 + i))
  cc := none
  na := none
  m := .mem 0

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {c : Bc} {P : Prog} {A : Act} {K : Nat → Bool} {F : Fn} {f z k m : Nat} {sg : Nat → UInt64} {va vl : UInt64} {Λ : Amb}

theorem _root_.Mvmproof.Co.Entry.Fr.repG (h : Fr A K k m sg va vl) (hX : ∀ i, Λ.X (100 + i) = sg i) {l : List (Nat × T)} (hl : ∀ p ∈ l, K p.1 = false ∧ A.s.reg p.1 = p.2.w (rv Λ A)) :
    Rep1 (rv Λ A) A F.n (syG F.n l k m) A K :=
  have r0 : Rep1 (rv Λ A) { A with stack := [] } 0 (syAt ⟨0, []⟩ l 0) { A with stack := [] } K :=
    Rep1.mid (F := ⟨0, []⟩) rfl hl ⟨⟨h.r17.1, rfl⟩, ⟨h.r18.1, rfl⟩, h.r19⟩ (fun i hi => absurd hi (Nat.not_lt_zero _)) fun _ _ => rfl
  { r := r0.r
    len := by simp [syG]
    sl := fun i e hv => by
      have h1 := (range_get (n := F.n) (f := fun i => if i < k then some (T.x (100 + i)) else none) hv).2
      split at h1
      · cases h1
        rw [h.sl i ‹_›]; show _ = some ((rv Λ A).x (100 + i)).1; rw [rv_slot hX]
      · cases h1
    st := by
      rw [h.st]
      refine symSt_range (f := fun i => T.x (400 + i)) (g := fun i => sg (300 + i)) (fun i => ?_) _
      show ((rv Λ A).x (400 + i)).1 = _
      rw [show 400 + i = 100 + (300 + i) by omega, rv_slot hX]
    cc := fun _ _ _ h => by cases h
    na := fun e h => by cases h
    m := fun _ _ => rfl
    up := rfl
    hd := rfl
    hd0 := rfl
    w := rfl
    sb := rfl }

/-- A stretch of `f`. -/
theorem seg_G (hF : P.fn f = some F) {sum : Nat → Option Summ} (SU : ∀ g S, sum g = some S → SumOk E P gc Λ g S)
    (CO : ∀ y, CcW A.sb.fs y → E.O y) {s0 : Sy} (h : Rep1 (rv Λ A) A F.n s0 A K) (h17 : A.s.reg 17 = va) (h18 : A.s.reg 18 = vl) {fuel pc : Nat} {or : List Bool} {t : Run}
    (hs : Sy.run [] sum F fuel pc s0 or = t) (h6 : t.2.2.2 ≤ z) (h7 : gr t.2.1.r 17 = some (.x 17)) (h8 : gr t.2.1.r 18 = some (.x 18)) (h9 : gr t.2.1.r 19 = some (.k nilWord))
    (hc : ∀ c ∈ t.2.2.1, c.holds (rv Λ A) E gc A.sb.fs)
    {k' m' : Nat} {sg' : Nat → UInt64} (hsl : ∀ i, i < k' → ∃ e, gr t.2.1.sl i = some e ∧ e.w (rv Λ A) = sg' i) (hst : ∃ es : List T, t.2.1.st = es.map some ∧ es.map (·.w (rv Λ A)) = (List.range m').map fun i => sg' (300 + i)) :
    ∃ A' K', Fr A' K' k' m' sg' va vl ∧ Entry.Same A A' ∧ Fits F.n m' z ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = t.2.1.m.mm (rv Λ A) y.toNat) ∧
      (∀ R, Runs E P gc f t.1 z A' K' R → Runs E P gc f pc z A K R) ∧ (∀ v e, gr t.2.1.r v = some e → K' v = false ∧ A'.s.reg v = e.w (rv Λ A)) ∧
      ∀ e, t.2.1.na = some e → readZ A'.s.mem (A.sb.fs + nargsA) 4 = e.w (rv Λ A) := by
  obtain ⟨A', K', R', fi, r⟩ := seg_goes (z := z) (gc := gc) (E := E) hF SU (Λv.ok (Λ := Λ) (b := A.sb) (x := A.s.reg) (m := A.s.mem)) CO h hs h6 hc
  have st' : A'.stack = (List.range m').map fun i => some (sg' (300 + i)) := by
    obtain ⟨es, e1, e2⟩ := hst
    have key : ∀ {es : List T} {m : List (Option UInt64)}, SymSt (rv Λ A) (es.map some) m → m = (es.map (·.w (rv Λ A))).map some := by
      intro es
      induction es with
      | nil => intro m h; cases m with | nil => rfl | cons => exact h.elim
      | cons a es ih =>
        intro m h
        cases m with
        | nil => exact h.elim
        | cons w m => rw [List.map_cons, List.map_cons, h.1 _ rfl, ih h.2]
    have := key (by have := R'.st; rw [e1] at this; exact this)
    rw [this, e2, List.map_map]; rfl
  refine ⟨A', K', ⟨st', fun i hi => ?_, ?_, ?_, R'.r 19 _ h9⟩, ⟨R'.sb, R'.w, R'.up, R'.hd, R'.hd0⟩, by rw [st', List.length_map, List.length_range] at fi; exact fi, R'.m, r, R'.r, R'.na⟩
  · obtain ⟨e, e1, e2⟩ := hsl i hi
    rw [R'.sl i e e1]; exact congrArg some e2
  · obtain ⟨a, b⟩ := R'.r 17 _ h7
    exact ⟨a, b.trans h17⟩
  · obtain ⟨a, b⟩ := R'.r 18 _ h8
    exact ⟨a, b.trans h18⟩

/-- The frame while a callee has it, and after the callee has come back. -/
theorem _root_.Mvmproof.Co.Entry.Fr.back (h : Fr A K k m sg va vl) {s1 : S} {K1 : Nat → Bool} {b : Bases} {w : List Ev} {va' vl' : UInt64} (k17 : K1 17 = false ∧ s1.reg 17 = va') (k18 : K1 18 = false ∧ s1.reg 18 = vl')
    (k19 : K1 19 = false ∧ s1.reg 19 = nilWord) : Fr (A.back s1 b w) (kBack K K1) k m sg va' vl' := ⟨h.st, h.sl, k17, k18, k19⟩

/-! ## The runs on symbols -/
def cr0 : Run := seg_lit% Sy.run [] (sumOf []) coRunF 200 0 (Sy.enter coRunF 2) []
def cr1 : Run := seg_lit% Sy.run [] (sumOf []) coRunF 200 18 (syG 8 [(0, .k 32668777)] 2 0) []
def cr2 : Run := seg_lit% Sy.run [] (sumOf []) coRunF 200 20 (syG 8 [(16, .x 16)] 2 0) []
def cfS := sumOf [(gvRefFill, refKS 798 3199)]
/-- The element is a closure. -/
def cr3c : Run := seg_lit% Sy.run [] cfS coRunF 200 23 (syG 8 [(16, .k nilWord)] 3 0) [false, true, false, false, false, false, false, false, true, false, false, false]
/-- The element is a function's address. -/
def cr3a : Run := seg_lit% Sy.run [] cfS coRunF 200 23 (syG 8 [(16, .k nilWord)] 3 0) [false, true, false, false, false, false, false, true, true, true, true, true, true]
def cr5 : Run := seg_lit% Sy.run [] (sumOf []) coRunF 200 136 (syG 8 [(16, .x 16)] 3 0) []
def cr6 : Run := seg_lit% Sy.run [] (sumOf []) coRunF 2 161 (syG 8 [(16, .x 16)] 3 0) []
def cr7 : Run := seg_lit% Sy.run [] (sumOf [(barrierPop, popS)]) coRunF 5 165 (syG 8 [] 3 2) []
def cr8 : Run := seg_lit% Sy.run [] (sumOf []) coRunF 200 171 (syG 8 [] 0 1) []
/-- The element's address, and what is in it. -/
def eltG : T := .add (.add vw (.shl (.x 100) 2)) (.k 7)
def fnG : T := .ld (.mem 0) eltG 8
theorem cr0_ : cr0.1 = 17 ∧ cr0.2.2.1 = [] ∧ cr0.2.1.st = [] ∧ cr0.2.1.m = .mem 0 ∧ cr0.2.2.2 = 208 := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem cr1_ : cr1.1 = 19 ∧ cr1.2.2.1 = [] ∧ cr1.2.1.st = [] ∧ cr1.2.1.m = .mem 0 ∧ cr1.2.2.2 = 208 := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem cr2_ : cr2.1 = 22 ∧ cr2.2.2.1 = [] ∧ cr2.2.1.st = [] ∧ cr2.2.1.m = .mem 0 ∧ cr2.2.2.2 = 208 := ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- The conditions up to the load of the element. -/
def csE : List C := armC ++ (refC kf 798 3199 ++ [.jc .bne true (.shl (.and vw (.k 15)) 1) (.k 18) false, .rd (.sub vw (.k 9)) 8, .ob vw,
  .jc .bne true (.shl (.and (.ld (.mem 0) (.sub vw (.k 9)) 8) (.k 255)) 1) (.k 100) false, .jc .blt true (.x 100) (.k 0) false, .rd (.sub vw (.k 9)) 8, .ob vw,
  .jc .bge true (.x 100) (.shl (.shr (.ld (.mem 0) (.sub vw (.k 9)) 8) 8) 1) false, .rd eltG 8, .nl fnG (.k nilWord) false])
/-- What is asked of the element when it is a closure, and when it is a function's address. -/
def csC : List C := [.jc .bne true (.shl (.and fnG (.k 15)) 1) (.k 18) false, .rd (.sub fnG (.k 9)) 8, .ob fnG, .jc .bne true (.shl (.and (.ld (.mem 0) (.sub fnG (.k 9)) 8) (.k 255)) 1) (.k 160) true,
  .jc .bne true (.shl (.and fnG (.k 15)) 1) (.k 18) false, .rd (.sub fnG (.k 9)) 8, .ob fnG, .jc .bne true (.shl (.and (.ld (.mem 0) (.sub fnG (.k 9)) 8) (.k 255)) 1) (.k 164) false,
  .rd (.add fnG (.k 15)) 8, .rd (.add fnG (.k 7)) 8]
def csA : List C := [.jc .bne true (.shl (.and fnG (.k 15)) 1) (.k 18) true, .jc .bne true (.shl (.and fnG (.k 15)) 1) (.k 18) true, .jc .bne true (.shl (.and fnG (.k 15)) 1) (.k 2) true,
  .jc .bne true (.shl (.and fnG (.k 15)) 1) (.k 18) true]
/-- VA, VL and NIL as they were. -/
def Kp (t : Run) : Prop := gr t.2.1.r 17 = some (.x 17) ∧ gr t.2.1.r 18 = some (.x 18) ∧ gr t.2.1.r 19 = some (.k nilWord)
instance : Decidable (Kp t) := by unfold Kp; infer_instance
/-- The first `k` slots as they were. -/
def Sl (t : Run) (k : Nat) : Prop := ∀ i, i < k → gr t.2.1.sl i = some (.x (100 + i))
instance : Decidable (Sl t k) := by unfold Sl; infer_instance
def args (t : Run) : Prop := gr t.2.1.r 0 = some (.x 101) ∧ gr t.2.1.r 1 = some (.k nilWord) ∧ gr t.2.1.r 2 = some (.k nilWord) ∧ gr t.2.1.r 3 = some (.k nilWord)
instance : Decidable (args t) := by unfold args; infer_instance
theorem cr3c_ : cr3c.1 = 133 ∧ cr3c.2.2.1 = csE ++ csC ∧ cr3c.2.1.st = [] ∧ cr3c.2.1.m = .mem 0 ∧ cr3c.2.2.2 ≤ 4000 ∧ Kp cr3c ∧ Sl cr3c 3 ∧ args cr3c ∧ gr cr3c.2.1.r 4 = some (.ld (.mem 0) (.add fnG (.k 7)) 8) ∧
    gr cr3c.2.1.r 5 = some (.ld (.mem 0) (.add fnG (.k 15)) 8) := by decide +kernel
theorem cr3a_ : cr3a.1 = 159 ∧ cr3a.2.2.1 = csE ++ csA ∧ cr3a.2.1.st = [] ∧ cr3a.2.1.m = .mem 0 ∧ cr3a.2.2.2 ≤ 4000 ∧ Kp cr3a ∧ Sl cr3a 3 ∧ args cr3a ∧ gr cr3a.2.1.r 4 = some fnG ∧ cr3a.2.1.na = some (.k 1) := by decide +kernel
theorem cr5_ : cr5.1 = 160 ∧ cr5.2.2.1 = [] ∧ cr5.2.1.st = [] ∧ cr5.2.1.m = .mem 0 ∧ cr5.2.2.2 ≤ 4000 ∧ Kp cr5 ∧ Sl cr5 3 ∧ gr cr5.2.1.r 16 = some (.x 16) := by decide +kernel
theorem cr6_ : cr6.1 = 163 ∧ cr6.2.2.1 = [] ∧ cr6.2.1.st = [some (.x 16)] ∧ cr6.2.1.m = .mem 0 ∧ cr6.2.2.2 ≤ 4000 ∧ Kp cr6 ∧ Sl cr6 3 ∧ gr cr6.2.1.r 4 = some (.k 268435600) := by decide +kernel
theorem cr7_ : cr7.1 = 170 ∧ cr7.2.2.1 = accC ∧ cr7.2.1.st = [some (.x 401)] ∧ cr7.2.1.m = .wr (.wr (.mem 0) (.shr (.x 33) 1) (.x 38) 2) (.shr (.x 37) 1) (.x 102) 8 ∧ cr7.2.2.2 ≤ 4000 ∧ Kp cr7 ∧ Sl cr7 3 ∧
    gr cr7.2.1.r 4 = some (.x 400) ∧ gr cr7.2.1.r 5 = some (.k 268435600) := by decide +kernel
theorem cr8_ : cr8.1 = 295 ∧ cr8.2.2.1 = [] ∧ cr8.2.1.st = [] ∧ cr8.2.1.m = .mem 0 ∧ cr8.2.2.2 ≤ 4000 ∧ Kp cr8 ∧ gr cr8.2.1.r 16 = some (.x 400) := by decide +kernel

/-! ## The count of values, kept and put back -/
theorem cntG_push {A1 : Act} {K1 : Nat → Bool} {s1 : Nat → UInt64} {a : Nat} (hk : k ≤ 300) (hF : P.fn f = some F) (fits : Fits F.n 1 z) (cc : ∀ y, CcW A1.sb.fs y → E.O y)
    (b1 : F.body[a]? = some (.tls (.load 4 4 3))) (b2 : F.body[a + 1]? = some (.fr (.push 4))) (f1 : Fr A1 K1 k 1 s1 va vl) (k4 : K1 4 = false) (e4 : A1.s.reg 4 = 268435600) :
    ∃ A3 K3 s3, Fr A3 K3 k 2 s3 va vl ∧ (∀ i, i < k → s3 i = s1 i) ∧ s3 301 = s1 300 ∧ A3.s.mem = A1.s.mem ∧ Entry.Same A1 A3 ∧
      ∀ R, Runs E P gc f (a + 2) z A3 K3 R → Runs E P gc f a z A1 K1 R := by
  have l1 : A1.stack.length = 1 := by rw [f1.st]; rfl
  let K2 := kT (.load 4 4 3) K1
  let A2 : Act := { A1 with s := stepT A1.sb.fs A1.sb.gs A1.s (.load 4 4 3) }
  have k2 : ∀ v, v ≠ 4 → K1 v = false → K2 v = false := fun v h h' => by show ((K1 v && v != 4) || ((spilled 4 || spilled 4) && v == 16 && v != 4)) = false; rw [h']; rfl
  have k24 : K2 4 = false := by show ((K1 4 && (4 : Nat) != 4) || ((spilled 4 || spilled 4) && (4 : Nat) == 16 && (4 : Nat) != 4)) = false; rw [k4]; rfl
  have k3 : ∀ v, K2 v = false → kF K2 A2 (.push 4) v = false := fun v h => by show (K2 v || (spilled 4 && v == 16)) = false; rw [h]; rfl
  have rg2 : ∀ v, v ≠ 4 → A2.s.reg v = A1.s.reg v := fun v h => if_neg h
  refine ⟨{ A2 with stack := known K2 A2.s 4 :: A2.stack }, kF K2 A2 (.push 4), fun i => if i = 300 then A2.s.reg 4 else if i = 301 then s1 300 else s1 i,
    ⟨?_, fun i hi => ?_, ⟨k3 _ (k2 _ (by decide) f1.r17.1), (rg2 17 (by decide)).trans f1.r17.2⟩, ⟨k3 _ (k2 _ (by decide) f1.r18.1), (rg2 18 (by decide)).trans f1.r18.2⟩,
      ⟨k3 _ (k2 _ (by decide) f1.r19.1), (rg2 19 (by decide)).trans f1.r19.2⟩⟩, fun i hi => ?_, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun R hR =>
    .tls hF (by rw [l1]; exact fits) b1 (by unfold TOp.ok; decide) (fun v hv => by rw [List.mem_singleton.mp hv]; exact k4)
      (fun i hi => by
        show E.O (A1.sb.fs + A1.s.reg 4 + i.toUInt64)
        rw [e4]; exact cc _ (mv_cc hi))
      (.fr hF (by show Fits F.n A1.stack.length z; rw [l1]; exact fits) b2 (by unfold FOp.ok; decide) (fun v hv => nomatch hv) rfl hR)⟩
  · show known K2 A2.s 4 :: A1.stack = _
    rw [known_f k24, f1.st]; rfl
  · refine (f1.sl i hi).trans (congrArg some ?_)
    rw [if_neg (by omega), if_neg (by omega)]
  · dsimp only; rw [if_neg (by omega), if_neg (by omega)]

theorem cntG_pop {a : Nat} (hF : P.fn f = some F) (fits : Fits F.n m z) (cc : ∀ y, CcW A.sb.fs y → E.O y)
    (b1 : F.body[a]? = some (.tls (.store 5 4 3))) (f1 : Fr A K k m sg va vl) (k4 : K 4 = false) (k5 : K 5 = false) (e5 : A.s.reg 5 = 268435600) :
    ∃ A', Fr A' K k m sg va vl ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧ Entry.Same A A' ∧
      ∀ R, Runs E P gc f (a + 1) z A' K R → Runs E P gc f a z A K R := by
  refine ⟨{ A with s := stepT A.sb.fs A.sb.gs A.s (.store 5 4 3) }, ⟨f1.st, f1.sl, f1.r17, f1.r18, f1.r19⟩, fun y hy => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun R hR =>
    .tls hF (by rw [f1.st, List.length_map, List.length_range]; exact fits) b1 (by unfold TOp.ok; decide) (fun v hv => by
        simp only [TOp.uses, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> assumption)
      (fun i hi => by
        show E.O (A.sb.fs + A.s.reg 5 + i.toUInt64)
        rw [e5]; exact cc _ (mv_cc hi)) hR⟩
  show writeN A.s.mem (A.sb.fs + A.s.reg 5) (A.s.reg 4) 8 y.toNat = _
  rw [e5]
  exact writeN_in (W := CcW A.sb.fs) (fun i hi => mv_cc hi) hy

/-- The count of arguments set. -/
theorem nargs_step {a n : Nat} (hF : P.fn f = some F) (fits : Fits F.n m z) (cc : ∀ y, CcW A.sb.fs y → E.O y) (hn : n < 256) (b1 : F.body[a]? = some (.tls (.setNargs n))) (f1 : Fr A K k m sg va vl) :
    ∃ A', Fr A' K k m sg va vl ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧ Entry.Same A A' ∧ A'.s.reg = A.s.reg ∧ A'.cenv = A.cenv ∧ readZ A'.s.mem (A.sb.fs + nargsA) 4 = UInt64.ofNat n ∧
      ∀ R, Runs E P gc f (a + 1) z A' K R → Runs E P gc f a z A K R := by
  have nc : ∀ i : Nat, i < 4 → CcW A.sb.fs (A.sb.fs + nargsA + i.toUInt64) := fun i hi => .inl (by
    have e : A.sb.fs + nargsA + i.toUInt64 - (A.sb.fs + nargsA) = i.toUInt64 := by rw [UInt64.add_comm]; exact UInt64.add_sub_cancel _ _
    rw [e, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega)
  refine ⟨{ A with s := stepT A.sb.fs A.sb.gs A.s (.setNargs n) }, ⟨f1.st, f1.sl, f1.r17, f1.r18, f1.r19⟩, fun y hy => writeN_other _ _ _ _ _ (Nat.le_of_not_lt fun hl => hy (.inl hl)), ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, readZ_writeN4 _ _ hn,
    fun R hR => .tls hF (by rw [f1.st, List.length_map, List.length_range]; exact fits) b1 hn (fun v hv => nomatch hv) (fun i hi => cc _ (nc i hi)) hR⟩
/-! ## The function -/
/-- `w` is a function whose code is the program's function `g`: a closure with the environment `e`, or a function's address. -/
inductive FnW (E : Env) (P : Prog) (W : UInt64 → Prop) (fs : UInt64) (M : Nat → UInt8) (w : UInt64) : Nat → Option UInt64 → Prop
  | clo {g : Nat} {hd code e : UInt64} : isObj w nilWord = true → w &&& 15 = 9 → Wd E W fs M (w - 9) 8 hd → hd &&& 255 = 82 → Wd E W fs M (w + 7) 8 code → Wd E W fs M (w + 15) 8 e → P.ptr code = some g →
      FnW E P W fs M w g (some e)
  | adr {g : Nat} : w &&& 15 ≠ 9 → w &&& 15 ≠ 1 → P.ptr w = some g → FnW E P W fs M w g none
theorem FnW.keep {M M' : Nat → UInt8} {fs w : UInt64} {g : Nat} {ce : Option UInt64} (h : FnW E P W fs M w g ce) (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) : FnW E P W fs M' w g ce := by
  cases h with
  | clo a b c d e f g => exact .clo a b (c.keep hM) d (e.keep hM) (f.keep hM) g
  | adr a b c => exact .adr a b c

/-! ## The stretches -/
theorem kli {w : UInt64} {v : Nat} (h : v ≠ 16 ∧ v ≠ 0) (kv : K v = false) : kAfter (.li 0 w) K v = false := by
  unfold kAfter kdef; simp [defs, kO, clob, h.1, h.2, kv]
section
variable (hF : P.fn Progv.coRun = some coRunF) (hz : 4000 ≤ z)
include hF hz

theorem fits8 {m : Nat} (hm : m ≤ 7) : Fits 8 m z := by unfold Fits; rw [show frameBytes 8 = 160 from by decide]; omega

/-- **Up to the first call**: the id in slot 0, the first value in slot 1, the frame's word in V0. -/
theorem run_a (cc : ∀ y, CcW A.sb.fs y → E.O y) (st : A.stack = []) {x v : UInt64} (r0 : K 0 = false ∧ A.s.reg 0 = x) (r1 : K 1 = false ∧ A.s.reg 1 = v) (r17 : K 17 = false ∧ A.s.reg 17 = va) (r18 : K 18 = false ∧ A.s.reg 18 = vl)
    (r19 : K 19 = false ∧ A.s.reg 19 = nilWord) (na : readZ A.s.mem (A.sb.fs + nargsA) 4 = 2) :
    ∃ A' K' sg, Fr A' K' 2 0 sg va vl ∧ sg 0 = x ∧ sg 1 = v ∧ Entry.Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧ K' 0 = false ∧
      readZ A'.s.mem (A.sb.fs + nargsA) 4 = 1 ∧ ∀ R, Runs E P gc Progv.coRun 19 z A' K' R → Runs E P gc Progv.coRun 0 z A K R := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := cr0_
  obtain ⟨A1, K1, f1, sm1, ft, m1, r1', -, -⟩ := seg_G (E := E) (gc := gc) (z := z) (Λ := Lp fun _ => 0) (k' := 2) (m' := 0) (sg' := fun i => if i = 0 then x else v) hF nosum cc (Rep1.enter (F := coRunF) (m := 2) (by decide) st (fun i hi => by
      rcases hi with hi | rfl | rfl
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact ⟨r0.1, rfl⟩
        · exact ⟨r1.1, rfl⟩
      · exact ⟨r17.1, rfl⟩
      · exact ⟨r18.1, rfl⟩) r19.1 r19.2 (k := 2) na fun _ _ => rfl) r17.2 r18.2 (t := cr0) (fuel := 200) (pc := 0) (or := []) (by kernel_rfl) (by rw [a5]; omega) rfl rfl rfl (by rw [a2]; exact fun _ h => nomatch h)
    (fun i hi => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact ⟨.x 0, rfl, r0.2⟩
      · exact ⟨.x 1, rfl, r1.2⟩) ⟨[], a3, rfl⟩
  rw [a1] at r1'
  -- the instruction that puts an object's word in V0
  let A2 : Act := { A1 with s := A1.s.set 0 32668777 }
  let K2 := kAfter (.li 0 32668777) K1
  have f2 : Fr A2 K2 2 0 (fun i => if i = 0 then x else v) va vl := ⟨f1.st, f1.sl, ⟨kli (by decide) f1.r17.1, f1.r17.2⟩,
    ⟨kli (by decide) f1.r18.1, f1.r18.2⟩, ⟨kli (by decide) f1.r19.1, f1.r19.2⟩⟩
  have r2 : ∀ R, Runs E P gc Progv.coRun 18 z A2 K2 R → Runs E P gc Progv.coRun 17 z A1 K1 R := fun R hR =>
    .var (o := .li 0 32668777) hF (by rw [f1.st]; exact ft) rfl trivial ⟨by show okReg 0; decide, fun v hv => by simp [uses] at hv, nofun, nofun, fun _ => nofun, fun _ => trivial⟩ rfl hR
  obtain ⟨b1, b2, b3, b4, b5⟩ := cr1_
  obtain ⟨A3, K3, f3, sm3, -, m3, r3, g3, n3⟩ := seg_G (E := E) (gc := gc) (z := z) (k' := 2) (m' := 0) (sg' := fun i => if i = 0 then x else v) hF nosum (A := A2) (by exact fun y hy => cc y (by rw [← sm1.sb]; exact hy))
    (f2.repG (F := coRunF) (Λ := Lp _) Lp.slot (l := [(0, .k 32668777)]) (fun q hq => by
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨by simp [K2, kAfter, kdef, defs, kO, clob], rfl⟩)) f2.r17.2 f2.r18.2 (t := cr1) (fuel := 200) (pc := 18) (or := []) (by kernel_rfl) (by rw [b5]; omega) rfl rfl rfl
    (by rw [b2]; exact fun _ h => nomatch h) (fun i hi => ⟨.x (100 + i), by obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
                                                                            all_goals rfl, by show ((rv _ A2).x _).1 = _; rw [rv_slot Lp.slot]⟩) ⟨[], b3, rfl⟩
  rw [b1] at r3
  have s13 : A2.sb.fs = A.sb.fs := by show A1.sb.fs = _; rw [sm1.sb]
  rw [s13] at m3 n3
  exact ⟨A3, K3, _, f3, rfl, rfl, ⟨sm3.sb.trans sm1.sb, sm3.w.trans sm1.w, sm3.up.trans sm1.up, sm3.hd.trans sm1.hd, sm3.hd0.trans sm1.hd0⟩,
    fun y hy => (m3 y hy).trans ((by rw [b4]; rfl : _ = A1.s.mem y.toNat).trans ((m1 y hy).trans (by rw [a4]; rfl))), (g3 0 _ rfl).1, n3 _ rfl, fun R hR => r1' R (r2 R (r3 R hR))⟩

/-- **The list that was**, in slot 2. -/
theorem run_b (cc : ∀ y, CcW A.sb.fs y → E.O y) (h : Fr A K 2 0 sg va vl) (k16 : K 16 = false) :
    ∃ A' K' sg', Fr A' K' 3 0 sg' va vl ∧ (∀ i, i < 2 → sg' i = sg i) ∧ sg' 2 = A.s.reg 16 ∧ Entry.Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc Progv.coRun 22 z A' K' R → Runs E P gc Progv.coRun 20 z A K R := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := cr2_
  obtain ⟨A3, K3, f3, sm3, -, m3, r3, -, -⟩ := seg_G (E := E) (gc := gc) (z := z) (k' := 3) (m' := 0) (sg' := upd sg 2 (A.s.reg 16)) hF nosum cc
    (h.repG (F := coRunF) (Λ := Lp _) Lp.slot (l := [(16, .x 16)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨k16, rfl⟩)) h.r17.2 h.r18.2 (t := cr2) (fuel := 200) (pc := 20) (or := []) (by kernel_rfl)
    (by rw [b5]; omega) rfl rfl rfl (by rw [b2]; exact fun _ h => nomatch h) (fun i hi => by
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · exact ⟨.x (100 + 0), rfl, by show ((rv _ A).x _).1 = _; rw [rv_slot Lp.slot]; rfl⟩
      · exact ⟨.x (100 + 1), rfl, by show ((rv _ A).x _).1 = _; rw [rv_slot Lp.slot]; rfl⟩
      · exact ⟨.x 16, rfl, rfl⟩) ⟨[], b3, rfl⟩
  rw [b1] at r3
  exact ⟨A3, K3, _, f3, fun i hi => if_neg (by omega), if_pos rfl, sm3, fun y hy => (m3 y hy).trans (by rw [b4]; rfl), r3⟩

/-- **From the `setjmp` to the call of the function**: the first value in V0, NIL in V1 to V3. -/
theorem run_c (H : Fns P) {ks : List UInt64} {cl v L w : UInt64} {g : Nat} {ce : Option UInt64} (cx : Cx keys E gc W G p c A.sb.fs A.s.mem) (st : Bind.Stk keys c A.s.mem ks) (h0 : cnt kf ks = 0)
    (hv : Fv E gc W p A.sb.fs A.s.mem (sg 0) cl v L) (hx : IdOk (sg 0)) (h : Fr A K 3 0 sg va vl) (hw : readZ A.s.mem (v + shlW (sg 0) 2 + 7) 8 = w) (wn : w ≠ nilWord) (fw : FnW E P W A.sb.fs A.s.mem w g ce) :
    ∃ pc A' K', (pc = 135 ∨ pc = 159) ∧ Fr A' K' 3 0 sg va vl ∧ Entry.Same A.arm A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧ (K' 0 = false ∧ A'.s.reg 0 = sg 1) ∧
      (∀ i, 1 ≤ i ∧ i ≤ 3 → K' i = false ∧ A'.s.reg i = nilWord) ∧ (K' 4 = false ∧ P.ptr (A'.s.reg 4) = some g) ∧ (∀ e, ce = some e → A'.cenv = some e) ∧ readZ A'.s.mem (A.sb.fs + nargsA) 4 = 1 ∧
      ∀ R, Runs E P gc Progv.coRun pc z A' K' R → Runs E P gc Progv.coRun 23 z A.arm (kArm K) R := by
  obtain ⟨c1, c2, c3⟩ := ref_holds (A := A.arm) (sg := sg) (s := 798) cx st h0 k_kf hv.gv
  have X : ∀ i, (Ls E gc W G p ⟨kf, cl, v, sg⟩).X (100 + i) = sg i := Ls.slot
  have x0 := rv_slot (A := A.arm) (i := 0) X
  rw [show 100 + 0 = 100 from rfl] at x0
  have m0 : ((rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm).m 0).2 = A.s.mem := rfl
  have x1 := hx.2; have l1 := hv.len
  have e2 : (shlW (shrW L 8) 1).toNat = L.toNat / 256 * 2 := by
    have := toNat_lt64 L
    have e : (shrW L 8).toNat = L.toNat / 256 := nt_shr (by decide)
    rw [nt_shl1 (by omega), e]; omega
  have := toNat_lt64 L
  have c3' : (vw.ev (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm)).1 = v := c3
  have fg : (fnG.ev (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm)).1 = w := by
    simp only [fnG, eltG, T.ev, x0, m0, c3']; exact hw
  have hE : ∀ q ∈ csE, C.holds (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm) E gc A.arm.sb.fs q := by
    intro q hq
    unfold csE at hq
    rw [List.mem_append, List.mem_append] at hq
    rcases hq with hq | hq | hq
    · exact c1 q hq
    · exact c2 q hq
    · revert q
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, fg]
      simp only [eltG, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, x0, m0, c3', hv.hdr.eq, hv.tag, hv.sub]
      exact ⟨by decide, hv.hdr.rd, hv.ob, by decide, cmp_ge (by omega) (by decide) (Nat.zero_le _), hv.hdr.rd, hv.ob, by rw [cmp_lt (by omega) (by omega) (by omega)]; rfl, fun i hi => ⟨(hv.wr i hi).1, (hv.wr i hi).2.1⟩, beq_eq_false_iff_ne.mpr wn⟩
  have sl : ∀ {t : Run}, Sl t 3 → ∀ i, i < 3 → ∃ e, gr t.2.1.sl i = some e ∧ e.w (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm) = sg i := fun h i hi => ⟨_, h i hi, by show ((rv _ A.arm).x _).1 = _; rw [rv_slot X]⟩
  have rp : Rep1 (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm) A.arm coRunF.n (syG coRunF.n [(16, .k nilWord)] 3 0) A.arm (kArm K) :=
    h.arm.repG X (l := [(16, .k nilWord)]) fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨by simp [kArm], rfl⟩
  have x1' : (T.x 101).w (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A.arm) = sg 1 := by show ((rv _ A.arm).x (100 + 1)).1 = _; rw [rv_slot X]
  have SU := Ls.sum (E := E) (gc := gc) (W := W) (G := G) (p := p) (q := ⟨kf, cl, v, sg⟩) (s := 798) (off := 3199) H (by decide) (by decide)
  cases fw with
  | clo o tg hh sb hc he hp =>
    obtain ⟨a1, a2, a3, a4, a5, ⟨a6, a7, a8⟩, a9, ⟨b0, b1, b2, b3⟩, b4, b5⟩ := cr3c_
    obtain ⟨A1, K1, f1, sm1, ft, m1, r1, g1, -⟩ := seg_G (z := z) (k' := 3) (m' := 0) (sg' := sg) (A := A.arm) hF SU cx.cc rp h.arm.r17.2 h.arm.r18.2 (t := cr3c) (fuel := 200) (pc := 23)
      (or := [false, true, false, false, false, false, false, false, true, false, false, false]) (by kernel_rfl) (by omega) a6 a7 a8 (by
        rw [a2]; intro q hq
        rw [List.mem_append] at hq
        rcases hq with hq | hq
        · exact hE q hq
        · revert q
          simp only [csC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, fg]
          simp only [T.ev, fg, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, m0, hh.eq, tg, sb]
          exact ⟨by decide, hh.rd, o, by decide, by decide, hh.rd, o, by decide, he.rd, hc.rd⟩) (sl a9) ⟨[], a3, rfl⟩
    rw [a1] at r1
    have g5 := g1 5 _ b5
    have g4 := g1 4 _ b4
    simp only [T.w, T.ev, fg, m0] at g4 g5
    let A2 : Act := { A1 with cenv := some (A1.s.reg 5) }
    let K2 : Nat → Bool := fun v => K1 v || spilled 5 && v == 16
    have k2 : ∀ {v}, K1 v = false → K2 v = false := fun h => by simp [K2, h, spilled]
    have f2 : Fr A2 K2 3 0 sg va vl := ⟨f1.st, f1.sl, ⟨k2 f1.r17.1, f1.r17.2⟩, ⟨k2 f1.r18.1, f1.r18.2⟩, ⟨k2 f1.r19.1, f1.r19.2⟩⟩
    have r2 : ∀ R, Runs E P gc Progv.coRun 134 z A2 K2 R → Runs E P gc Progv.coRun 133 z A1 K1 R := fun R hR => .setCenv hF (by rw [f1.st]; exact ft) rfl (by decide) g5.1 hR
    have fs2 : A2.sb.fs = A.sb.fs := by show A1.sb.fs = _; rw [sm1.sb]; rfl
    obtain ⟨A3, f3, m3, sm3, e3, ec, na, r3⟩ := nargs_step (E := E) (P := P) (gc := gc) (a := 134) (n := 1) hF ft (by rw [fs2]; exact cx.cc) (by decide) rfl f2
    rw [fs2] at m3 na
    refine ⟨135, A3, K2, .inl rfl, f3, sm1.trans ⟨sm3.sb, sm3.w, sm3.up, sm3.hd, sm3.hd0⟩, fun y hy => (m3 y hy).trans ((m1 y hy).trans (by rw [a4]; rfl)), ⟨k2 (g1 0 _ b0).1, by rw [e3]; exact (g1 0 _ b0).2.trans x1'⟩, fun i hi => ?_,
      ⟨k2 g4.1, by rw [e3]; show P.ptr (A1.s.reg 4) = _; rw [g4.2]; exact (congrArg P.ptr hc.eq).trans hp⟩, fun e' h' => ?_, na, fun R hR => r1 R (r2 R (r3 R hR))⟩
    · obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      · exact ⟨k2 (g1 1 _ b1).1, by rw [e3]; exact (g1 1 _ b1).2⟩
      · exact ⟨k2 (g1 2 _ b2).1, by rw [e3]; exact (g1 2 _ b2).2⟩
      · exact ⟨k2 (g1 3 _ b3).1, by rw [e3]; exact (g1 3 _ b3).2⟩
    · cases h'; rw [ec]; show some (A1.s.reg 5) = _; rw [g5.2]; exact congrArg some he.eq
  | adr n9 n1 hp =>
    obtain ⟨a1, a2, a3, a4, a5, ⟨a6, a7, a8⟩, a9, ⟨b0, b1, b2, b3⟩, b4, b5⟩ := cr3a_
    have tn : ∀ {t : UInt64}, w &&& 15 ≠ t → t.toNat < 16 → (!(CC.cmp (shlW (w &&& 15) 1) (shlW t 1)).eq) = true := fun {t} h ht => by
      have a := and_le w 15
      have n : (15 : UInt64).toNat = 15 := rfl
      have : shlW (w &&& 15) 1 ≠ shlW t 1 := fun e => h (u64_eq (by have := congrArg UInt64.toNat e; rw [nt_shl1 (by omega), nt_shl1 (by omega)] at this; omega))
      rw [CC.cmp_eq]; simp [this]
    have t9 := tn n9 (by decide)
    have t1 := tn n1 (by decide)
    obtain ⟨A1, K1, f1, sm1, ft, m1, r1, g1, n1'⟩ := seg_G (z := z) (k' := 3) (m' := 0) (sg' := sg) (A := A.arm) hF SU cx.cc rp h.arm.r17.2 h.arm.r18.2 (t := cr3a) (fuel := 200) (pc := 23)
      (or := [false, true, false, false, false, false, false, true, true, true, true, true, true]) (by kernel_rfl) (by omega) a6 a7 a8 (by
        rw [a2]; intro q hq
        rw [List.mem_append] at hq
        rcases hq with hq | hq
        · exact hE q hq
        · revert q
          simp only [csA, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w]
          simp only [T.ev, fg, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true]
          exact ⟨t9, t9, t1, t9⟩) (sl a9) ⟨[], a3, rfl⟩
    rw [a1] at r1
    refine ⟨159, A1, K1, .inr rfl, f1, sm1, fun y hy => (m1 y hy).trans (by rw [a4]; rfl), ⟨(g1 0 _ b0).1, (g1 0 _ b0).2.trans x1'⟩, fun i hi => ?_,
      ⟨(g1 4 _ b4).1, by rw [(g1 4 _ b4).2]; exact (congrArg P.ptr fg).trans hp⟩, (fun e h => nomatch h), n1' _ b5, r1⟩
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact g1 1 _ b1
    · exact g1 2 _ b2
    · exact g1 3 _ b3

/-- **Back from the function**, at the disarming. -/
theorem run_d (cc : ∀ y, CcW A.sb.fs y → E.O y) {pc : Nat} (hp : pc = 135 ∨ pc = 159) (h : Fr A K 3 0 sg va vl) (k16 : K 16 = false) :
    ∃ A' K', Fr A' K' 3 0 sg va vl ∧ (K' 16 = false ∧ A'.s.reg 16 = A.s.reg 16) ∧ Entry.Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc Progv.coRun 160 z A' K' R → Runs E P gc Progv.coRun (pc + 1) z A K R := by
  rcases hp with rfl | rfl
  · obtain ⟨b1, b2, b3, b4, b5, ⟨b6, b7, b8⟩, b9, c0⟩ := cr5_
    obtain ⟨A3, K3, f3, sm3, -, m3, r3, g3, -⟩ := seg_G (E := E) (gc := gc) (z := z) (k' := 3) (m' := 0) (sg' := sg) hF nosum cc
      (h.repG (F := coRunF) (Λ := Lp _) Lp.slot (l := [(16, .x 16)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨k16, rfl⟩)) h.r17.2 h.r18.2 (t := cr5) (fuel := 200) (pc := 136) (or := []) (by kernel_rfl)
      (by omega) b6 b7 b8 (by rw [b2]; exact fun _ h => nomatch h) (fun i hi => ⟨_, b9 i hi, by show ((rv _ A).x _).1 = _; rw [rv_slot Lp.slot]⟩) ⟨[], b3, rfl⟩
    rw [b1] at r3
    exact ⟨A3, K3, f3, g3 16 _ c0, sm3, fun y hy => (m3 y hy).trans (by rw [b4]; rfl), r3⟩
  · exact ⟨A, K, h, ⟨k16, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ h => h⟩

end
/-- The way out of the body `F`, from `p`, where the handler is disarmed, to `pe`, the `ret`: the value pushed, the count of values; the list in slot `q` put back; the count and the value.  `t6`, `t7`, `t8` are
the runs of the three stretches. -/
structure ExitF (F : Fn) (p pe k q : Nat) (t6 t7 t8 : Run) : Prop where
  n : F.n = 8
  k3 : k ≤ 3
  i0 : F.body[p]? = some .clearH
  i3 : F.body[p + 3]? = some (.tls (.load 4 4 3))
  i4 : F.body[p + 3 + 1]? = some (.fr (.push 4))
  i10 : F.body[p + 10]? = some (.tls (.store 5 4 3))
  ie : F.body[pe]? = some .ret
  h6 : Sy.run [] (sumOf []) F 2 (p + 1) (syG F.n [(16, .x 16)] k 0) [] = t6
  e6 : t6.1 = p + 3 ∧ t6.2.2.1 = [] ∧ t6.2.1.st = [some (.x 16)] ∧ t6.2.1.m = .mem 0 ∧ t6.2.2.2 ≤ 4000 ∧ Kp t6 ∧ Sl t6 k ∧ gr t6.2.1.r 4 = some (.k 268435600)
  h7 : Sy.run [] (sumOf [(barrierPop, popS)]) F 5 (p + 5) (syG F.n [] k 2) [] = t7
  e7 : t7.1 = p + 10 ∧ t7.2.2.1 = accC ∧ t7.2.1.st = [some (.x 401)] ∧ t7.2.1.m = .wr (.wr (.mem 0) (.shr (.x 33) 1) (.x 38) 2) (.shr (.x 37) 1) (.x (100 + q)) 8 ∧ t7.2.2.2 ≤ 4000 ∧ Kp t7 ∧ Sl t7 k ∧
    gr t7.2.1.r 4 = some (.x 400) ∧ gr t7.2.1.r 5 = some (.k 268435600)
  h8 : Sy.run [] (sumOf []) F 200 (p + 11) (syG F.n [] 0 1) [] = t8
  e8 : t8.1 = pe ∧ t8.2.2.1 = [] ∧ t8.2.1.st = [] ∧ t8.2.1.m = .mem 0 ∧ t8.2.2.2 ≤ 4000 ∧ Kp t8 ∧ gr t8.2.1.r 16 = some (.x 400)

/-- **The way out**: the handler disarmed, the list put back, the value returned. -/
theorem exitF_run {F : Fn} {f pd pe k q : Nat} {t6 t7 t8 : Run} (C : ExitF F pd pe k q t6 t7 t8) (hF : P.fn f = some F) (hz : 4000 ≤ z) (H : Fns P) (hb : BFns P) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2) {h0 h1 : Nat} {ks : List UInt64} {ix : Nat} (hh : Hb E gc W G p c h0 h1 ks A.sb.fs A.s.mem va vl) (o : Solo ks kb ix)
    (h : Fr A K k 0 sg va vl) (k16 : K 16 = false) (hfs : A.sb.fs = E.fs) (hd0 : A.hd = A.hd0 + 1) :
    ∃ s1 K1, Runs E P gc f pd z A K (.ret s1 K1 A.sb A.w) ∧ (K1 16 = false ∧ s1.reg 16 = A.s.reg 16) ∧ (K1 17 = false ∧ s1.reg 17 = va) ∧ (K1 18 = false ∧ s1.reg 18 = vl) ∧ (K1 19 = false ∧ s1.reg 19 = nilWord) ∧
      ∀ y : UInt64, ¬ CcW A.sb.fs y → ¬ Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y → ¬ Rg (c.ex.toNat / 2 + 16 * ix + 8) 8 y → s1.mem y.toNat = A.s.mem y.toNat := by
  have cc := hh.cx.cc
  have k3 := C.k3
  have ft0 : Fits F.n 0 z := by unfold Fits; rw [C.n, show frameBytes 8 = 160 from by decide]; omega
  let A1 : Act := { A with s := A.s.clobber, hd := A.hd - 1, fp := fun _ => none }
  have f1 : Fr A1 K k 0 sg va vl := ⟨h.st, h.sl, h.r17, h.r18, h.r19⟩
  -- the value pushed
  obtain ⟨b1, b2, b3, b4, b5, ⟨b6, b7, b8⟩, b9, c0⟩ := C.e6
  obtain ⟨A2, K2, f2, sm2, ft2, m2, r2, g2, -⟩ := seg_G (E := E) (gc := gc) (z := z) (k' := k) (m' := 1) (sg' := fun i => if i = 300 then A.s.reg 16 else sg i) hF nosum (A := A1) cc
    (f1.repG (F := F) (Λ := Lp _) Lp.slot (l := [(16, .x 16)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨k16, rfl⟩)) h.r17.2 h.r18.2 (t := t6) (fuel := 2) (pc := pd + 1) (or := []) C.h6
    (by omega) b6 b7 b8 (by rw [b2]; exact fun _ h => nomatch h) (fun i hi => ⟨_, b9 i hi, by show ((rv _ A1).x _).1 = _; rw [rv_slot Lp.slot]; exact (if_neg (by omega)).symm⟩) ⟨[.x 16], b3, rfl⟩
  rw [b1] at r2
  have fs2 : A2.sb.fs = A.sb.fs := by rw [sm2.sb]
  -- the count
  obtain ⟨A3, K3, s3, f3, t3, t3', m3, sm3, r3⟩ := cntG_push (E := E) (P := P) (gc := gc) (a := pd + 3) (Nat.le_trans C.k3 (by decide)) hF ft2 (by rw [fs2]; exact cc) C.i3 C.i4 f2 (g2 4 _ c0).1 (g2 4 _ c0).2
  have fs3 : A3.sb.fs = A.sb.fs := by rw [sm3.sb, fs2]
  have m23 : ∀ y : UInt64, ¬ CcW A.sb.fs y → A3.s.mem y.toNat = A.s.mem y.toNat := fun y hy => (congrFun m3 _).trans ((m2 y hy).trans (by rw [b4]; rfl))
  have hh3 : Hb E gc W G p c h0 h1 ks A3.sb.fs A3.s.mem va vl := by rw [fs3]; exact hh.put o.1 fun y y1 _ _ _ => m23 y y1
  -- the list
  let b' := c.lk ks kb s3 ix (c.vl A3.s.mem ix)
  have X : ∀ i, (Lb E gc W G p b').X (100 + i) = s3 i := Lb.slot
  obtain ⟨d1, d2, d3, d4, d5, ⟨d6, d7, d8⟩, d9, e0, e1⟩ := C.e7
  have SU : ∀ g S, sumOf [(barrierPop, popS)] g = some S → SumOk E P gc (Lb E gc W G p b') g S := one (popS_ok H hb hc b')
  obtain ⟨A4, K4, f4, sm4, ft4, m4, r4, g4, -⟩ := seg_G (E := E) (gc := gc) (z := z) (k' := k) (m' := 1) (sg' := fun i => if i = 300 then s3 301 else s3 i) hF SU (A := A3) hh3.cx.cc
    (f3.repG (F := F) (Λ := Lb E gc W G p b') X (l := []) (fun q hq => nomatch hq)) f3.r17.2 f3.r18.2 (t := t7) (fuel := 5) (pc := pd + 5) (or := []) C.h7
    (by omega) d6 d7 d8 (by rw [d2]; exact acc_holds hh3 o kb_in) (fun i hi => ⟨_, d9 i hi, by show ((rv _ A3).x _).1 = _; rw [rv_slot X]; exact (if_neg (by omega)).symm⟩) ⟨[.x 401], d3, by
      show [((rv _ A3).x (100 + 301)).1] = _; rw [rv_slot X]; rfl⟩
  rw [d1] at r4
  have fs4 : A4.sb.fs = A.sb.fs := by rw [sm4.sb, fs3]
  rw [fs3] at m4
  -- the count back
  obtain ⟨A5, f5, m5, sm5, r5⟩ := cntG_pop (E := E) (P := P) (gc := gc) (a := pd + 10) hF ft4 (by rw [fs4]; exact cc) C.i10 f4 (g4 4 _ e0).1 (g4 5 _ e1).1 (g4 5 _ e1).2
  rw [fs4] at m5
  have fs5 : A5.sb.fs = A.sb.fs := by rw [sm5.sb, fs4]
  -- the value
  obtain ⟨i1, i2, i3, i4, i5, ⟨i6, i7, i8⟩, i9⟩ := C.e8
  obtain ⟨A6, K6, f6, sm6, ft6, m6, r6, g6, -⟩ := seg_G (E := E) (gc := gc) (z := z) (k' := 0) (m' := 0) (sg' := sg) hF nosum (A := A5) (by rw [fs5]; exact cc)
    (((f5.mono (Nat.zero_le k)).repG (F := F) (Λ := Lp _) Lp.slot (l := []) (fun q hq => nomatch hq))) f5.r17.2 f5.r18.2 (t := t8) (fuel := 200) (pc := pd + 11) (or := []) C.h8
    (by omega) i6 i7 i8 (by rw [i2]; exact fun _ h => nomatch h) (fun i hi => absurd hi (Nat.not_lt_zero _)) ⟨[], i3, rfl⟩
  rw [i1] at r6
  rw [fs5] at m6
  have sq := (((sm2.trans sm3).trans sm4).trans sm5).trans sm6
  refine ⟨A6.s, K6, ?_, ⟨(g6 16 _ i9).1, (g6 16 _ i9).2.trans ?_⟩, f6.r17, f6.r18, f6.r19, fun y y1 y2 y3 => ?_⟩
  · have e1 : A6.sb = A.sb := sq.sb
    have e2 : A6.w = A.w := sq.w
    rw [← e1, ← e2]
    exact .clearH hF (by rw [h.st]; exact ft0) C.i0 hfs (by omega) (r2 _ (r3 _ (r4 _ (r5 _ (r6 _ (.ret hF (by rw [f6.st]; exact ft6) C.ie (by rw [sq.hd, sq.hd0]; show A.hd - 1 = A.hd0; omega))))))) rfl
  · show ((rv _ A5).x (100 + 300)).1 = _
    rw [rv_slot Lp.slot]
    exact t3'
  · refine (m6 y y1).trans (Eq.trans (by rw [i4]; rfl) ((m5 y y1).trans ((m4 y y1).trans (Eq.trans ?_ (m23 y y1)))))
    rw [d4]
    exact (hh3.touchV o y3).trans (hh3.touchC kb_in y2)
theorem coExit : ExitF coRunF 160 295 3 2 cr6 cr7 cr8 := ⟨rfl, by decide, rfl, rfl, rfl, rfl, rfl, by kernel_rfl, cr6_, by kernel_rfl, cr7_, by kernel_rfl, cr8_⟩
end
end Mvmproof.Co.Catch
