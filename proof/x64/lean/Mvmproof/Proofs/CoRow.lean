import Mvmproof.Proofs.CoRows

/-!
# What a row of `%co-entry`'s bindings does

`Fr`: the frame at a row, its first `k` slots `sg`, `m` words pushed.  A save puts the special's value into the next slot; a binding pushes the key on the binding stack; an
unbinding pops it.
-/
namespace Mvmproof.Co.Entry
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind

/-- `F` has the stretches `l`. -/
def Holds (F : Fn) (l : List (Nat × List Ins)) : Prop := ∀ q ∈ l, ∀ (k : Nat) (i : Ins), q.2[k]? = some i → F.body[q.1 + k]? = some i
theorem Holds.at_ {F : Fn} : ∀ {l : List (Nat × List Ins)}, Holds F l → ∀ pc i, partAt l pc = some i → F.body[pc]? = some i
  | [], _, _, _, h => by cases h
  | (a, is) :: l, H, pc, i, h => by
    unfold partAt at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
      have := H (a, is) (List.mem_cons_self ..) (pc - a) i h
      rwa [show a + (pc - a) = pc by omega] at this
    · exact Holds.at_ (fun q hq => H q (List.mem_cons_of_mem _ hq)) pc i h
theorem Holds.sub {F : Fn} {l l' : List (Nat × List Ins)} (H : Holds F l) (h : ∀ q ∈ l', q ∈ l) : Holds F l' := fun q hq => H q (h q hq)

/-- The frame at a row. -/
structure Fr (A : Act) (K : Nat → Bool) (k m : Nat) (sg : Nat → UInt64) (va vl : UInt64) : Prop where
  st : A.stack = (List.range m).map fun i => some (sg (300 + i))
  sl : ∀ i, i < k → A.slot i = some (sg i)
  r17 : K 17 = false ∧ A.s.reg 17 = va
  r18 : K 18 = false ∧ A.s.reg 18 = vl
  r19 : K 19 = false ∧ A.s.reg 19 = nilWord

/-- What the rows leave: who runs, the log, the handlers, the callers' words. -/
structure Same (A A' : Act) : Prop where
  sb : A'.sb = A.sb
  w : A'.w = A.w
  up : A'.up = A.up
  hd : A'.hd = A.hd
  hd0 : A'.hd0 = A.hd0
theorem Same.trans {A B C : Act} (h : Same A B) (h' : Same B C) : Same A C := ⟨h'.sb.trans h.sb, h'.w.trans h.w, h'.up.trans h.up, h'.hd.trans h.hd, h'.hd0.trans h.hd0⟩

section
variable {E : Env} {gc : Bool} {P : Prog} {Λ : Amb} {A : Act} {K : Nat → Bool} {F : Fn} {k m z : Nat} {sg : Nat → UInt64} {va vl : UInt64}

theorem symSt_range {ρ : Val} {f : Nat → T} {g : Nat → UInt64} (h : ∀ i, (f i).w ρ = g i) : ∀ l : List Nat, SymSt ρ (l.map fun i => some (f i)) (l.map fun i => some (g i))
  | [] => trivial
  | a :: l => ⟨fun t ht => by cases ht; rw [h], symSt_range h l⟩

theorem range_get {α : Type} {n v : Nat} {f : Nat → Option α} {e : α} (h : (((List.range n).map f)[v]?).join = some e) : v < n ∧ f v = some e := by
  by_cases hv : v < n
  · rw [List.getElem?_map, List.getElem?_range hv] at h; exact ⟨hv, h⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

/-- The variables at a row. -/
def rv (Λ : Amb) (A : Act) : Val := Λv Λ A.sb A.s.reg A.s.mem
theorem Fr.rep (h : Fr A K k m sg va vl) (hX : ∀ i, Λ.X (100 + i) = sg i) : Rep1 (rv Λ A) A coEntryN (syF k m) A K where
  r := fun v e hv => by
    have h1 := (range_get (n := 20) (f := fun v => if v = 17 ∨ v = 18 then some (T.x v) else if v = 19 then some (.k nilWord) else none) hv).2
    split at h1
    · rename_i hc; cases h1
      rcases hc with rfl | rfl
      · exact ⟨h.r17.1, rfl⟩
      · exact ⟨h.r18.1, rfl⟩
    · split at h1
      · cases h1; subst v; exact h.r19
      · cases h1
  len := by simp [syF]
  sl := fun i e hv => by
    have h1 := (range_get (n := coEntryN) (f := fun i => if i < k then some (T.x (100 + i)) else none) hv).2
    split at h1
    · cases h1
      rw [h.sl i ‹_›]
      show some (sg i) = some (if 100 + i < 19 then _ else if 100 + i = gsV then _ else if 100 + i = fsV then _ else Λ.X (100 + i))
      rw [ite_eq_right (by omega), ite_eq_right (by unfold gsV; omega), ite_eq_right (by unfold fsV; omega), hX]
    · cases h1
  st := by
    rw [h.st]
    refine symSt_range (f := fun i => .x (400 + i)) (g := fun i => sg (300 + i)) (fun i => ?_) (List.range m)
    show (if 400 + i < 19 then _ else if 400 + i = gsV then _ else if 400 + i = fsV then _ else Λ.X (400 + i)) = _
    rw [ite_eq_right (by omega), ite_eq_right (by unfold gsV; omega), ite_eq_right (by unfold fsV; omega), show 400 + i = 100 + (300 + i) by omega, hX]
  cc := fun _ _ _ h => by cases h
  na := fun _ h => by cases h
  m := fun _ _ => rfl
  up := rfl
  hd := rfl
  hd0 := rfl
  w := rfl
  sb := rfl

/-- A row, from what the run on symbols says.  `sl'` the slots after. -/
theorem row_goes (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) {l : List (Nat × List Ins)} (H : Holds F l) {sum : Nat → Option Summ} (SU : ∀ g S, sum g = some S → SumOk E P gc Λ g S)
    (CO : ∀ y, CcW A.sb.fs y → E.O y) (hz : 8000 ≤ z) (h : Fr A K k m sg va vl) (hX : ∀ i, Λ.X (100 + i) = sg i) {fuel pc pc' : Nat} {or : List Bool} {sl : List (Option T)} {Mt : T} {cs : List C}
    (hs : Says (Sy.runP sum coEntryN (partAt l) fuel pc (syF k m) or) m pc' sl Mt cs) (hc : ∀ c ∈ cs, c.holds (rv Λ A) E gc A.sb.fs)
    {k' : Nat} {sg' : Nat → UInt64} (hsl : ∀ i, i < k' → ∃ e, gr sl i = some e ∧ e.w (rv Λ A) = sg' i) (hst : ∀ i, sg' (300 + i) = sg (300 + i)) :
    ∃ A' K', Fr A' K' k' m sg' va vl ∧ Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = Mt.mm (rv Λ A) y.toNat) ∧
      ∀ R, Runs E P gc coEntry pc' z A' K' R → Runs E P gc coEntry pc z A K R := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hs
  generalize hq : Sy.runP sum coEntryN (partAt l) fuel pc (syF k m) or = t at *
  obtain ⟨A', K', R', -, r⟩ := segP_goes (z := z) (gc := gc) (E := E) hF H.at_ SU (Λv.ok (Λ := Λ) (b := A.sb) (x := A.s.reg) (m := A.s.mem)) CO (by rw [hn]; exact h.rep hX) (by rw [hn]; exact hq)
    (Nat.le_trans h6 hz) (by rw [h5]; exact hc)
  rw [hn] at R'
  rw [h1] at r
  refine ⟨A', K', ⟨?_, fun i hi => ?_, ?_, ?_, R'.r 19 _ h9⟩, ⟨R'.sb, R'.w, R'.up, R'.hd, R'.hd0⟩, fun y hy => by rw [R'.m y hy, h4]; rfl, r⟩
  · -- the pushed words are the ones known
    have key : ∀ {l : List Nat} {m : List (Option UInt64)}, SymSt (rv Λ A) (l.map fun i => some (.x (400 + i))) m → m = l.map fun i => some (sg' (300 + i)) := by
      intro l
      induction l with
      | nil => intro m h; cases m with | nil => rfl | cons => exact h.elim
      | cons a l ih =>
        intro m h
        cases m with
        | nil => exact h.elim
        | cons w m =>
          rw [List.map_cons, h.1 _ rfl, ih h.2]
          congr 2
          show (if 400 + a < 19 then _ else if 400 + a = gsV then _ else if 400 + a = fsV then _ else Λ.X (400 + a)) = _
          rw [ite_eq_right (by omega), ite_eq_right (by unfold gsV; omega), ite_eq_right (by unfold fsV; omega), show 400 + a = 100 + (300 + a) by omega, hX, hst]
    exact key (by have := R'.st; rw [h3] at this; exact this)
  · obtain ⟨e, e1, e2⟩ := hsl i hi
    rw [R'.sl i e (by rw [h2]; exact e1)]; exact congrArg some e2
  · obtain ⟨a, b⟩ := R'.r 17 _ h7
    exact ⟨a, b.trans h.r17.2⟩
  · obtain ⟨a, b⟩ := R'.r 18 _ h8
    exact ⟨a, b.trans h.r18.2⟩
end

/-- The bodies of the helpers of a binding are the program's. -/
def BFns (P : Prog) : Prop := ∀ x ∈ Bind.all, P.fn x.1 = some x.2

/-- What the rows find in memory, and none changes. -/
structure Cx (al : List UInt64) (E : Env) (gc : Bool) (W : UInt64 → Prop) (G : Gc) (p : Gp) (c : Bc) (fs : UInt64) (M : Nat → UInt8) : Prop where
  g : GI E gc W G p fs M
  co : GCo E W p fs M
  bs : BsF al E W p c fs M
  /-- the log of bindings is off -/
  lg : Wd E W fs M 268438880 1 0
  cc : ∀ y, CcW fs y → E.O y

/-- Each special's bucket in the globals table can be searched. -/
def Sks (al : List UInt64) (E : Env) (W : UInt64 → Prop) (o : Obj) (fs : UInt64) (M : Nat → UInt8) : Prop := ∀ k ∈ al, ∃ c v, Skok E W o ⟨k, c, v, fun _ => 0⟩ fs M

/-- The bytes a binding writes: the words `next` and `depth`, the stack itself with its cache, the counters; and the words that remember keys looked for in vain, which a reader writes. -/
def Zb (al : List UInt64) (c : Bc) (y : UInt64) : Prop := Rg (c.f0.toNat + 268438608) 16 y ∨ Rg (c.ex.toNat / 2) (8 * c.cw.toNat + 1024) y ∨ (∃ k ∈ al, y = c.fa k) ∨ Rg (c.f0.toNat + 268438656) 512 y

def upd (sg : Nat → UInt64) (i : Nat) (v : UInt64) : Nat → UInt64 := fun j => if j = i then v else sg j

section
variable {al : List UInt64} {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {c : Bc} {P : Prog} {A : Act} {K : Nat → Bool} {F : Fn} {z : Nat} {sg : Nat → UInt64} {va vl : UInt64} {M : Nat → UInt8} {fs : UInt64}

theorem Cx.keep {M' : Nat → UInt8} (h : Cx al E gc W G p c fs M) (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) : Cx al E gc W G p c fs M' where
  g := h.g.keep hM
  co := by
    have k : ∀ {a n v}, Wd E W fs M a n v → Wd E W fs M' a n v := fun h => h.keep hM
    exact ⟨h.co.md, h.co.lo, h.co.hi, k h.co.self, h.co.ext.imp fun _ h => ⟨h.1, k h.2⟩, k h.co.wide, h.co.wf, k h.co.f1, k h.co.f2⟩
  bs := h.bs.keep hM
  lg := h.lg.keep hM
  cc := h.cc
theorem Sks.keep {o : Obj} {M' : Nat → UInt8} (h : Sks al E W o fs M) (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) : Sks al E W o fs M' := fun k hk => by
  obtain ⟨c, v, h⟩ := h k hk
  exact ⟨c, v, h.keepO fun y _ => hM y⟩
theorem BsF.zw (h : BsF al E W p c fs M) {y : UInt64} : Zb al c y → W y := by
  rintro (h' | h' | ⟨k, hk, rfl⟩ | h')
  · exact h.w1 y h'
  · exact h.w2 y h'
  · exact h.w3 k hk
  · exact h.w4 y h'

/-- A special that is not bound is free. -/
theorem stk_free {ks : List UInt64} {k : UInt64} (s : Bind.Stk al c M ks) (h : Cx al E gc W G p c fs M) (hk : k ∈ al) (h0 : cnt k ks = 0) : Free E p fs M k := by
  obtain ⟨k0, k1⟩ := h.bs.ky k hk
  have a1 := and_le k 8190
  have n8 : (8190 : UInt64).toNat = 8190 := rfl
  have w2 := h.bs.wf2
  have e : shrW ((k &&& 8190) + p.wf) 1 = c.fa k := by
    rw [h.bs.wfe]; unfold Bc.fa
    exact u64_eq (by rw [nt_shr1, nt_add (by omega), ofN (by omega)])
  refine ⟨k0, k1, fun i hi => ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    rw [e, show c.fa k + (0 : Nat).toUInt64 = c.fa k from UInt64.add_zero _]
    exact ⟨(h.g.w _ (h.bs.w3 k hk)).1, (h.g.w _ (h.bs.w3 k hk)).2.1⟩
  · rw [e, s.cnt k hk, h0]; rfl

theorem syF_get {k m i : Nat} (h : i < k) (hk : k ≤ coEntryN) : gr (syF k m).sl i = some (.x (100 + i)) := by
  unfold gr syF
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  simp [h]

theorem Ls.slot {q : Sk} (i : Nat) : (Ls E gc W G p q).X (100 + i) = q.sg i := by
  unfold Ls; dsimp only
  split <;> first | (exfalso; omega) | rw [Nat.add_sub_cancel_left]

theorem rv_slot {Λ : Amb} {i : Nat} (hX : ∀ i, Λ.X (100 + i) = sg i) : (rv Λ A).x (100 + i) = (sg i, fun _ => 0) := by
  show ((if 100 + i < 19 then _ else if 100 + i = gsV then _ else if 100 + i = fsV then _ else Λ.X (100 + i)), _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by unfold gsV; omega), ite_eq_right (by unfold fsV; omega), hX]

/-- **A save.** -/
theorem save_row (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (H : Fns P) (hb : BFns P) {r : Row} (hr : r ∈ saves) (HF : Holds F (saveP r)) (hz : 8000 ≤ z)
    (cx : Cx al E gc W G p c A.sb.fs A.s.mem) (sk : Sks al E W p.ob A.sb.fs A.s.mem) (s : Bind.Stk al c A.s.mem []) (h : Fr A K r.val 0 sg va vl) (cn : sg r.cell = nilWord) (hk : r.key ∈ al) :
    ∃ v A' K', Fr A' K' (r.val + 1) 0 (upd sg r.val v) va vl ∧ Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc coEntry (r.p2 + 6) z A' K' R → Runs E P gc coEntry r.p0 z A K R := by
  obtain ⟨hs, hv, hc⟩ := rowS r hr
  obtain ⟨cl, v, sk⟩ := sk _ hk
  have fn : ∀ {g f}, (g, f) ∈ Co.all → P.fn g = some f := fun h => H _ h
  have SU : ∀ g S, sumOf [(gvSaveFill, saveFillS)] g = some S → SumOk E P gc (Ls E gc W G p ⟨r.key, cl, v, sg⟩) g S := sumOf_ok (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact saveFill_ok (save_ok (fn (by simp [Co.all])) (fn (by simp [Co.all])) (fn (by simp [Co.all])) (cx.bs.ky _ hk) (hb (gvSave, gvSaveF) (by simp [Bind.all]))) (hb (gvSaveFill, gvSaveFillF) (by simp [Bind.all])))
  obtain ⟨g1, g2, g3⟩ := cx.g.armed
  have X : ∀ i, (Ls E gc W G p ⟨r.key, cl, v, sg⟩).X (100 + i) = sg i := Ls.slot
  have xc := rv_slot (A := A) (i := r.cell) X
  have e51 : (rv (Ls E gc W G p ⟨r.key, cl, v, sg⟩) A).x 51 = (A.sb.fs, fun _ => 0) := rfl
  have m0 : ((rv (Ls E gc W G p ⟨r.key, cl, v, sg⟩) A).m 0).2 = A.s.mem := rfl
  have hc' : ∀ c ∈ csS r, C.holds (rv (Ls E gc W G p ⟨r.key, cl, v, sg⟩) A) E gc A.sb.fs c := by
    simp only [csS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, T.mm, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, xc, e51, m0, cn]
    refine ⟨rfl, g1, g2, cx.co.self.rd, ?_, rfl, cx.g, cx.co, stk_free s cx hk rfl, sk⟩
    rw [cx.co.self.eq]
    exact ne0 (by have := cx.co.lo; omega)
  obtain ⟨A', K', f, sm, m, run⟩ := row_goes (Λ := Ls E gc W G p ⟨r.key, cl, v, sg⟩) hF hn HF SU cx.cc hz h X (fuel := 18) (or := [true, false, true]) hs hc'
    (k' := r.val + 1) (sg' := upd sg r.val v) (fun i hi => by
      by_cases e : i = r.val
      · subst e
        refine ⟨.x 38, ?_, ?_⟩
        · unfold gr; rw [List.getElem?_set_self (by simp [syF, coEntryN]; omega)]; rfl
        · unfold upd; rw [if_pos rfl]; rfl
      · refine ⟨.x (100 + i), ?_, ?_⟩
        · unfold gr; rw [List.getElem?_set_ne (fun h => e h.symm)]; exact syF_get (by omega) (by unfold coEntryN; omega)
        · unfold upd; rw [if_neg e]; show ((rv _ A).x _).1 = _; rw [rv_slot X]) (fun i => by unfold upd; rw [if_neg (by omega)])
  exact ⟨v, A', K', f, sm, m, run⟩

/-! ## A binding and an unbinding -/

theorem put_out {a v : UInt64} {n : Nat} (hw : ∀ i : Nat, i < n → W (a + i.toUInt64)) (hn : n ≤ 8) {y : UInt64} (hy : ¬ W y) : writeN M a v n y.toNat = M y.toNat :=
  writeN_other _ _ _ _ _ (Nat.le_of_not_lt fun hl => by
    have := hw _ hl
    rw [show a + (y - a).toNat.toUInt64 = y from by
      have e : (y - a).toNat.toUInt64 = y - a := by simp
      rw [e]; rw [UInt64.add_comm]; exact UInt64.sub_add_cancel _ _] at this
    exact hy this)
theorem m4_out {Z : UInt64 → Prop} {b : Bp} {k v : UInt64} (h : Ins5 Z b) {y : UInt64} (hy : ¬ Z y) : m4 b M k v y.toNat = M y.toNat := by
  unfold m4 m3 m2 m1
  rw [put_out h.ca (by decide) hy, put_out h.fa (by decide) hy, put_out h.dp (by decide) hy, put_out h.nx (by decide) hy, put_out h.e2 (by decide) hy, put_out h.e1 (by decide) hy]
theorem u2_out {Z : UInt64 → Prop} {b : Bp} (h : Ins5 Z b) {y : UInt64} (hy : ¬ Z y) : u2 b M y.toNat = M y.toNat := by
  unfold u2 u1
  rw [put_out h.dp (by decide) hy, put_out h.nx (by decide) hy, put_out h.fa (by decide) hy]

/-- The stack is in bytes that are not the callers' words. -/
theorem stk_same {M' : Nat → UInt8} {ks : List UInt64} (s : Bind.Stk al c M ks) (h : BsF al E W p c fs M) (g : GI E gc W G p fs M) (hl : ks.length ≤ 100) (hM : ∀ y : UInt64, ¬ CcW fs y → M' y.toNat = M y.toNat) :
    Bind.Stk al c M' ks := by
  have k : ∀ {a : UInt64} {n : Nat}, (∀ i : Nat, i < n → W (a + i.toUInt64)) → readZ M' a n = readZ M a n := fun hw => readZ_congr fun i hi => hM _ (g.w _ (hw i hi)).2.1
  have x2 := h.ex2; have f2 := h.f2; have cw1 := h.cw1
  have e1 : (c.f0 + 268438608).toNat = c.f0.toNat + 268438608 := nt_add (by show _ + 268438608 < _; omega)
  have e2 : (c.f0 + 268438616).toNat = c.f0.toNat + 268438616 := nt_add (by show _ + 268438616 < _; omega)
  refine ⟨(k fun i hi => h.w1 _ (rg (n := 8) ?_ ?_ ?_ (by decide) i hi)).trans s.nx, (k fun i hi => h.w1 _ (rg (n := 8) ?_ ?_ ?_ (by decide) i hi)).trans s.dp, s.ents.keep fun i hi => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have e : (UInt64.ofNat (c.ex.toNat / 2 + 16 * i)).toNat = c.ex.toNat / 2 + 16 * i := ofN (by omega)
    exact k fun j hj => h.w2 _ (rg (n := 8) (by omega) (by omega) (by omega) (by decide) j hj)
  · refine (k fun i hi => ?_).trans (s.cnt a ha)
    obtain rfl : i = 0 := by omega
    rw [show c.fa a + (0 : Nat).toUInt64 = c.fa a from UInt64.add_zero _]; exact h.w3 a ha
  · obtain ⟨q1, q2, -⟩ := h.sl_ a
    obtain ⟨t1, t2⟩ := h.nk_ a
    have cw2 := h.cw2
    rw [k fun i hi => h.w2 _ (rg (n := 2) (by omega) (by omega) (by omega) (by decide) i hi), k fun i hi => h.w4 _ (rg (n := 8) (by omega) (by omega) (by omega) (by decide) i hi)]
    exact s.nm a ha

theorem Lb.slot {b : Bp} (i : Nat) : (Lb E gc W G p b).X (100 + i) = b.sg i := by
  unfold Lb; dsimp only
  split <;> first | (exfalso; omega) | rw [Nat.add_sub_cancel_left]

theorem bfn (hb : BFns P) (b : Bp) : SumOk E P gc (Lb E gc W G p b) dynbindC dynbindCS ∧ SumOk E P gc (Lb E gc W G p b) dynunbindC dynunbindCS := by
  have f := hb
  unfold BFns at f
  simp only [Bind.all, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at f
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20⟩ := f
  refine ⟨dynbindC_ok (dynbind_ok ?_ f2) f1, dynunbindC_ok (dynunbind_ok (lu2_ok f15 ?_ f19) f4) f3⟩ <;>
    (simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp only [*, and_self])
theorem m4T (k : UInt64) (v : Nat) : dynbindS.m.sub1 [.k k, .x v] (.mem 0) =
    .wr (.wr (.wr (.wr (.wr (.wr (.mem 0) (.shr (.x 28) 1) (.k k) 8) (.shr (.add (.x 28) (.k 16)) 1) (.x v) 8) (.x 35) (.add (.x 28) (.k 32)) 8) (.x 36) (.add (.x 27) (.k 2)) 8)
      (.x 32) (.add (.x 34) (.k 1)) 1) (.shr (.x 33) 1) (.sar (.add (.x 27) (.k 2)) 1) 2 := rfl

/-- **A binding.** -/
theorem bind_row (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (hb : BFns P) {r : Row} (hr : r ∈ binds) (HF : Holds F (bindP dynbindC r)) (hz : 8000 ≤ z) {ks : List UInt64} (hl : ks.length < 100)
    (cx : Cx al E gc W G p c A.sb.fs A.s.mem) (s : Bind.Stk al c A.s.mem ks) (h : Fr A K 208 0 sg va vl) (cn : sg r.cell = nilWord) (hk : r.key ∈ al) :
    ∃ A' K', Fr A' K' 208 0 sg va vl ∧ Same A A' ∧ Bind.Stk al c A'.s.mem (r.key :: ks) ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → ¬ Zb al c y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc coEntry (r.p2 + 5) z A' K' R → Runs E P gc coEntry r.p0 z A K R := by
  obtain ⟨hs, hv, hc⟩ := rowB r hr
  have B := cx.bs.bk (sg := sg) cx.g cx.co hk hl
  have zi : Ins5 (Zb al c) (c.bp ks r.key sg) := B.num.ins (fun _ => .inl) (fun _ h => .inr (.inl h)) (.inr (.inr (.inl ⟨_, hk, rfl⟩)))
  have SU : ∀ g S, sumOf [(dynbindC, dynbindCS)] g = some S → SumOk E P gc (Lb E gc W G p (c.bp ks r.key sg)) g S := sumOf_ok (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact (bfn hb _).1)
  obtain ⟨g1, g2, g3⟩ := cx.g.armed
  have X : ∀ i, (Lb E gc W G p (c.bp ks r.key sg)).X (100 + i) = sg i := Lb.slot
  have xc := rv_slot (A := A) (i := r.cell) X
  have xv := rv_slot (A := A) (i := r.val) X
  have m0 : ((rv (Lb E gc W G p (c.bp ks r.key sg)) A).m 0).2 = A.s.mem := rfl
  have e27 : (rv (Lb E gc W G p (c.bp ks r.key sg)) A).x 27 = ((c.bp ks r.key sg).D, fun _ => 0) := rfl
  have e28 : (rv (Lb E gc W G p (c.bp ks r.key sg)) A).x 28 = ((c.bp ks r.key sg).N, fun _ => 0) := rfl
  have e32 : (rv (Lb E gc W G p (c.bp ks r.key sg)) A).x 32 = ((c.bp ks r.key sg).fa, fun _ => 0) := rfl
  have e33 : (rv (Lb E gc W G p (c.bp ks r.key sg)) A).x 33 = ((c.bp ks r.key sg).ca, fun _ => 0) := rfl
  have e34 : (rv (Lb E gc W G p (c.bp ks r.key sg)) A).x 34 = ((c.bp ks r.key sg).v, fun _ => 0) := rfl
  have e35 : (rv (Lb E gc W G p (c.bp ks r.key sg)) A).x 35 = ((c.bp ks r.key sg).nx, fun _ => 0) := rfl
  have e36 : (rv (Lb E gc W G p (c.bp ks r.key sg)) A).x 36 = ((c.bp ks r.key sg).dp, fun _ => 0) := rfl
  have l1 : (CC.cmp (shlW (readZ A.s.mem 268438880 1) 1) 0).eq = true := by rw [cx.lg.eq]; decide
  have hc' : ∀ c' ∈ csB r [st0 (.mem 0), .inv 1 (.mem 0) (.k 0), .inv 2 (.mem 0) (.k 0)], C.holds (rv (Lb E gc W G p (c.bp ks r.key sg)) A) E gc A.sb.fs c' := by
    simp only [csB, st0, st4, st5, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, T.mm, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, xc, m0, cn]
    refine ⟨cx.lg.rd, by rw [l1]; rfl, rfl, g1, by rw [g3]; rfl, rfl, B, ?_⟩
    exact s.pre cx.bs hk hl
  obtain ⟨A', K', f, sm, m, run⟩ := row_goes (Λ := Lb E gc W G p (c.bp ks r.key sg)) hF hn HF SU cx.cc hz h X (fuel := 19) (or := [false, true, true]) hs hc'
    (k' := 208) (sg' := sg) (fun i hi => ⟨.x (100 + i), syF_get hi (by decide), by show ((rv _ A).x _).1 = _; rw [rv_slot X]⟩) (fun i => rfl)
  have me : ∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = m4 (c.bp ks r.key sg) A.s.mem r.key (sg r.val) y.toNat := fun y hy => (m y hy).trans (by
    rw [m4T]; simp only [T.mm, T.ev, T.w, xv, m0, e27, e28, e32, e33, e34, e35, e36, m4, m3, m2, m1])
  have B' := B.m4 r.key (sg r.val)
  refine ⟨A', K', f, sm, stk_same (s.push cx.bs cx.g cx.co hk hl) (cx.bs.keep fun y _ hy => m4_out B.ins hy) B'.g (by rw [List.length_cons]; omega) me, fun y h1 h2 => (me y h1).trans (m4_out zi h2), run⟩

/-- **An unbinding.** -/
theorem unbind_row (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (hb : BFns P) {r : Row} (hr : r ∈ unbinds) (HF : Holds F (bindP dynunbindC r)) (hz : 8000 ≤ z) {ks : List UInt64} (hl : ks.length < 100)
    (cx : Cx al E gc W G p c A.sb.fs A.s.mem) (s : Bind.Stk al c A.s.mem (r.key :: ks)) (h : Fr A K 208 1 sg va vl) (cn : sg r.cell = nilWord) (hk : r.key ∈ al) :
    ∃ A' K', Fr A' K' 208 1 sg va vl ∧ Same A A' ∧ Bind.Stk al c A'.s.mem ks ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → ¬ Zb al c y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc coEntry (r.p2 + 5) z A' K' R → Runs E P gc coEntry r.p0 z A K R := by
  obtain ⟨hs, hv, hc⟩ := rowU r hr
  have B := cx.bs.bk (sg := sg) cx.g cx.co hk hl
  have zi : Ins5 (Zb al c) (c.bp ks r.key sg) := B.num.ins (fun _ => .inl) (fun _ h => .inr (.inl h)) (.inr (.inr (.inl ⟨_, hk, rfl⟩)))
  have SU : ∀ g S, sumOf [(dynunbindC, dynunbindCS)] g = some S → SumOk E P gc (Lb E gc W G p (c.bp ks r.key sg)) g S := sumOf_ok (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact (bfn hb _).2)
  obtain ⟨g1, g2, g3⟩ := cx.g.armed
  have X : ∀ i, (Lb E gc W G p (c.bp ks r.key sg)).X (100 + i) = sg i := Lb.slot
  have xc := rv_slot (A := A) (i := r.cell) X
  have xv := rv_slot (A := A) (i := r.val) X
  have m0 : ((rv (Lb E gc W G p (c.bp ks r.key sg)) A).m 0).2 = A.s.mem := rfl
  have l1 : (CC.cmp (shlW (readZ A.s.mem 268438880 1) 1) 0).eq = true := by rw [cx.lg.eq]; decide
  have hc' : ∀ c' ∈ csB r [st0 (.mem 0), st4 (.mem 0), st5 (.mem 0)], C.holds (rv (Lb E gc W G p (c.bp ks r.key sg)) A) E gc A.sb.fs c' := by
    simp only [csB, st0, st4, st5, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, T.mm, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, xc, m0, cn]
    refine ⟨cx.lg.rd, by rw [l1]; rfl, rfl, g1, by rw [g3]; rfl, rfl, B, ?_⟩
    exact s.post cx.bs hk hl
  obtain ⟨A', K', f, sm, m, run⟩ := row_goes (Λ := Lb E gc W G p (c.bp ks r.key sg)) hF hn HF SU cx.cc hz h X (fuel := 19) (or := [false, true, true]) hs hc'
    (k' := 208) (sg' := sg) (fun i hi => ⟨.x (100 + i), syF_get hi (by decide), by show ((rv _ A).x _).1 = _; rw [rv_slot X]⟩) (fun i => rfl)
  have me : ∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = u2 (c.bp ks r.key sg) A.s.mem y.toNat := fun y hy => (m y hy).trans (by
    simp only [dynunbindS, unwindS, T.mm, T.ev]; rfl)
  have B' := B.u2
  refine ⟨A', K', f, sm, stk_same (s.pop cx.bs cx.g cx.co hk hl) (cx.bs.keep fun y _ hy => u2_out B.ins hy) B'.g (by omega) me, fun y h1 h2 => (me y h1).trans (u2_out zi h2), run⟩
end
end Mvmproof.Co.Entry
