import Mvmproof.Proofs.CoLoop
import Mvmproof.CoMidBody

/-!
# The stretches of `%co-entry`'s middle around the bindings

What a coroutine runs between the beginning and the end apart from the rows: the first values and the 56 shallow cells (`head_run`), the `setjmp`, the way out of the body
with the multiple values kept over the unbindings (`out_run`, `mvs_run`), and `*co-fns*`' slot set to NIL (`fns_run`).
-/
namespace Mvmproof.Co.Bind
variable [Gca]
open Mvmproof Mvmproof.Co
section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {q : Sk} {P : Prog}

/-- `(%gv-ref-fill k slot)` on a coroutine that has not bound the special: what its cell holds, the cell being in the slot (`off` the slot's offset). -/
def refKS (slot off : UInt64) : Summ where
  n := 2
  res := .ld (.mem 0) (.add (.x 37) (.k 7)) 8
  cs := [.eq (.x 0) (.x 29), .eq (.x 1) (.k slot), .inv 0 (.mem 0) (.k 0), .inv 4 (.mem 0) (.k 0), .inv 5 (.mem 0) (.x 0), .inv 7 (.mem 0) (.k off), .rd (.add (.x 37) (.k 7)) 8,
    .jc .bne true (.ld (.mem 0) (.add (.x 37) (.k 7)) 8) (.k 195932341) true]
  need := refA.need

theorem refK_ok (h : P.fn gvRefFill = some gvRefFillF) (h1 : P.fn dynbAddr = some dynbAddrF) {s off : UInt64} (hs : s.toNat ≤ 800) (ho : shlW s 2 + 7 = off) :
    SumOk E P gc (Ls E gc W G p q) gvRefFill (refKS s off) := by
  have raw : SumOk E P gc (Ls E gc W G p q) gvRefFill refA :=
    SumOk.of_run h (sum := gSum) (fun g S hS => by
      unfold gSum at hS; split at hS
      · rename_i hg; cases hS; subst hg; exact dynbK_ok h1
      · cases hS) (h := []) (m := 2) (fuel := 3000) (or := [true, true, false, false, false, false, false, false, false, false, false, true]) (by kernel_rfl)
  refine raw.of_eq rfl (Nat.le_refl _) fun ρ b ok hc => ?_
  have hI := ok.I; have hF := ok.fs
  have h29 : (ρ.x 29).1 = q.key := ok.X 29 (by decide) (by decide) (by decide)
  have h37 : (ρ.x 37).1 = q.c := ok.X 37 (by decide) (by decide) (by decide)
  obtain ⟨fs, gs⟩ := b
  dsimp only at hc hF ⊢
  simp only [refKS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, hI, h29, h37, ccOf, ccV, Option.map_some,
    Option.some.injEq, ite_true] at hc
  obtain ⟨x0, x1, h1, h2, h5, h7, h3, h4⟩ := hc
  have h1' : GI E gc W G p fs (ρ.m 0).2 := h1
  have cl : Cell E W G p fs (ρ.m 0).2 off q.key q.c := h7
  have e1 : p.cv + shlW s 2 + 7 = p.cv + off := by rw [UInt64.add_assoc, ho]
  obtain ⟨t1, t2, t3⟩ := cl.hit
  obtain ⟨l1, l2, l3⟩ := h1'.long hs
  obtain ⟨g1, g2, g3⟩ := h1'.armed
  simp only [refA, refKS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
    Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, x0, x1, h37, hI, h1'.cv.eq, e1, cl.at_.eq]
  rw [x0] at h5
  exact ⟨⟨h1'.cv.rd, g1, by rw [g3]; rfl, h5, h1, h2, by rw [test1, h1'.obj.2]; rfl, l3, l1, h1'.obj.1, l2, cl.at_.rd, t1, t2, t1, t2, cl.car.rd, t3, t1, t2, h3, h4⟩,
    trivial, fun _ _ => trivial⟩
end
end Mvmproof.Co.Bind

namespace Mvmproof.Co.Entry
variable [Gca]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind

/-! ## The runs on symbols -/

def armC : List C := [.rd (.k 268438968) 4, .jc .beq true (.ld (.mem 0) (.k 268438968) 4) (.k 0) false, .rd (.add (.x 51) (.k 268438576)) 8,
  .jc .bne true (.ld (.mem 0) (.add (.x 51) (.k 268438576)) 8) (.k 0) true]
/-- What a cell holds. -/
def vw : T := .ld (.mem 0) (.add (.x 37) (.k 7)) 8
def refC (k s off : UInt64) : List C := [.eq (.k k) (.x 29), .eq (.k s) (.k s), .inv 0 (.mem 0) (.k 0), .inv 4 (.mem 0) (.k 0), .inv 5 (.mem 0) (.k k), .inv 7 (.mem 0) (.k off),
  .rd (.add (.x 37) (.k 7)) 8, .jc .bne true vw (.k 195932341) true]

def runH := Sy.runP (sumOf [(gvRefFill, refKS 690 2767)]) coEntryN (partAt Mid.headP) 1000 107 (syF 3 0) [false, false, false, true, false]
def csH : List C := [.jc .bne false (.or (.x 100) (.k 160)) (.k 1) false, .nov .add (.x 100) (.k 160), .jc .bne false (.or (.add (.x 100) (.k 160)) (.k 2199023255552)) (.k 1) false,
  .nov .mul (.add (.x 100) (.k 160)) (.k 2199023255552)] ++ (armC ++ (refC kh 690 2767 ++ [.rd (.k 268438968) 4, .jc .beq true (.shl (.ld (.mem 0) (.k 268438968) 4) 1) (.k 0) false]))
theorem runH_ : Says runH 0 1021 runH.2.1.sl (.mem 0) csH ∧
    ∀ i, i < 116 → (gr runH.2.1.sl i).isSome ∧ (i < 3 → gr runH.2.1.sl i = some (.x (100 + i))) ∧ (60 ≤ i → gr runH.2.1.sl i = some (.k nilWord)) := by decide +kernel

/-- The address of an element. -/
def eltT : T := .add (.add vw (.shl (.x 100) 2)) (.k 7)
def runF := Sy.runP (sumOf [(gvRefFill, refKS 798 3199)]) coEntryN (partAt Mid.fnsP) 1000 29839 (syF 3 0) [false, true, false, false, false, false, false]
def csF : List C := armC ++ (refC kf 798 3199 ++ [.jc .bne true (.shl (.and vw (.k 15)) 1) (.k 18) false, .rd (.sub vw (.k 9)) 8, .ob vw,
  .jc .bne true (.shl (.and (.ld (.mem 0) (.sub vw (.k 9)) 8) (.k 255)) 1) (.k 100) false, .jc .blt true (.x 100) (.k 0) false, .rd (.sub vw (.k 9)) 8, .ob vw,
  .jc .bge true (.x 100) (.shl (.shr (.ld (.mem 0) (.sub vw (.k 9)) 8) 8) 1) false, .wr eltT 8, .st (.mem 0) eltT vw (.k nilWord)])
theorem runF_ : Says runF 0 29932 runF.2.1.sl (.wr (.mem 0) eltT (.k nilWord) 8) csF ∧ ∀ i, i < 3 → gr runF.2.1.sl i = some (.x (100 + i)) := by decide +kernel

/-- The window's words for the multiple values, the last pushed first; their count's is the calling convention's (`mvA`). -/
def mvO : List UInt64 := [268435632, 268435624, 268435616, 268435608]
def mvT (o : UInt64) : T := .add (.x 51) (.k o)
def outI : List Ins := match Mid.outP with | [(_, l)] => l | _ => []
def mvsI : List Ins := match Mid.mvsP with | [(_, l)] => l | _ => []
/-- The code that keeps the multiple values: the count and the four words pushed, a handler disarmed; and the code that puts them back. -/
def pushL : List Ins := (outI.drop 3).take 16
def popL : List Ins := mvsI.take 15
abbrev Run := Nat × Sy × List C × Nat
/-- VA, VL and NIL as they were, and stack enough. -/
def Kept (t : Run) : Prop := t.2.2.2 ≤ 8000 ∧ gr t.2.1.r 17 = some (.x 17) ∧ gr t.2.1.r 18 = some (.x 18) ∧ gr t.2.1.r 19 = some (.k nilWord)
instance : Decidable (Kept t) := by unfold Kept; infer_instance

/-- What the runs on symbols of the first say, at `a` with `k` slots known. -/
def runA (a k : Nat) : Run := Sy.runP (sumOf []) coEntryN (partAt [(a + 0, (pushL.drop 0).take 1)]) 1000 a (syF k 1) []
def runW (a k : Nat) : Run := Sy.runP (sumOf []) coEntryN (partAt [(a + 3, (pushL.drop 3).take 12)]) 1000 (a + 3) (syF k 2) []
def PushOk (a k : Nat) : Prop :=
  ((runA a k).1 = a + 1 ∧ (runA a k).2.1.sl = (syF k 0).sl ∧ (runA a k).2.1.st = [some (.x 400)] ∧ (runA a k).2.1.m = .mem 0 ∧ (runA a k).2.2.1 = [] ∧ Kept (runA a k) ∧
    gr (runA a k).2.1.r 4 = some (.k 268435600)) ∧
  (runW a k).1 = a + 15 ∧ (runW a k).2.1.sl = (syF k 0).sl ∧ (runW a k).2.1.st = (mvO.map (fun o => T.ld (.mem 0) (mvT o) 8) ++ [T.x 400, T.x 401]).map some ∧ (runW a k).2.1.m = .mem 0 ∧
    (runW a k).2.2.1 = mvO.reverse.map (fun o => .rd (mvT o) 8) ∧ Kept (runW a k)
instance : Decidable (PushOk a k) := by unfold PushOk; infer_instance

/-- And of the second. -/
def runM (a k : Nat) : Run := Sy.runP (sumOf []) coEntryN (partAt [(a + 0, (popL.drop 0).take 14)]) 1000 a (syF k 6) []
def PopOk (a k : Nat) : Prop :=
  (runM a k).1 = a + 14 ∧ (runM a k).2.1.sl = (syF k 0).sl ∧ (runM a k).2.1.st = [some (.x 405)] ∧
    (runM a k).2.1.m = .wr (.wr (.wr (.wr (.mem 0) (mvT 268435632) (.x 400) 8) (mvT 268435624) (.x 401) 8) (mvT 268435616) (.x 402) 8) (mvT 268435608) (.x 403) 8 ∧
    (runM a k).2.2.1 = mvO.map (fun o => .wr (mvT o) 8) ∧ Kept (runM a k) ∧ gr (runM a k).2.1.r 4 = some (.x 404) ∧ gr (runM a k).2.1.r 5 = some (.k 268435600)
instance : Decidable (PopOk a k) := by unfold PopOk; infer_instance

/-- A stretch that changes no slot and no memory. -/
def Idle (t : Run) (k pc : Nat) (st : List (Option T)) : Prop := t.1 = pc ∧ t.2.1.sl = (syF k 0).sl ∧ t.2.1.st = st ∧ t.2.1.m = .mem 0 ∧ t.2.2.1 = [] ∧ Kept t
instance : Decidable (Idle t k pc st) := by unfold Idle; infer_instance
theorem push_out : PushOk 14555 172 := by decide +kernel
theorem pop_out : PopOk 21884 172 := by decide +kernel
def runO : Run := Sy.runP (sumOf []) coEntryN (partAt [(14552 + 0, (outI.drop 0).take 3)]) 1000 14552 (syF 172 0) []
theorem runO_ : Idle runO 172 14555 [some (.k nilWord)] := by decide +kernel
def runM2 : Run := Sy.runP (sumOf []) coEntryN (partAt [(21884 + 15, (mvsI.drop 15).take 2)]) 1000 21899 (syF 172 1) []
theorem runM2_ : Idle runM2 172 29839 [] := by decide +kernel

/-- Part of a stretch. -/
theorem Holds.cut {F : Fn} {a : Nat} {is : List Ins} (H : Holds F [(a, is)]) (n m : Nat) : Holds F [(a + n, (is.drop n).take m)] := by
  intro q hq k i hk
  obtain rfl := List.mem_singleton.mp hq
  dsimp only at hk ⊢
  rw [List.getElem?_take] at hk
  split at hk
  · rw [List.getElem?_drop] at hk
    rw [Nat.add_assoc]; exact H (a, is) (List.mem_singleton_self _) (n + k) i hk
  · cases hk

section
variable {al : List UInt64} {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {c : Bc} {P : Prog} {A : Act} {K : Nat → Bool} {F : Fn} {z : Nat} {sg : Nat → UInt64} {va vl : UInt64} {M : Nat → UInt8} {fs : UInt64}

/-- What the special `k`'s cell `cl` holds, and that the cell is in the globals cache at `off`. -/
structure Gvc (E : Env) (W : UInt64 → Prop) (G : Gc) (p : Gp) (fs : UInt64) (M : Nat → UInt8) (off k cl v : UInt64) : Prop where
  cell : Cell E W G p fs M off k cl
  val : Wd E W fs M (cl + 7) 8 v
  nu : v ≠ 195932341

theorem Gvc.keep {M' : Nat → UInt8} {off k cl v : UInt64} (h : Gvc E W G p fs M off k cl v) (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) : Gvc E W G p fs M' off k cl v :=
  ⟨⟨h.cell.at_.keep hM, h.cell.nn, h.cell.tag, h.cell.car.keep hM, h.cell.hp⟩, h.val.keep hM, h.nu⟩

/-- The conditions of a coroutine's inline read, and of the read of a cached cell. -/
theorem ref_holds {k s off cl v : UInt64} {ks : List UInt64} (cx : Cx al E gc W G p c A.sb.fs A.s.mem) (st : Bind.Stk al c A.s.mem ks) (h0 : cnt k ks = 0) (hk : k ∈ al) (h : Gvc E W G p A.sb.fs A.s.mem off k cl v) :
    (∀ c ∈ armC, C.holds (rv (Ls E gc W G p ⟨k, cl, v, sg⟩) A) E gc A.sb.fs c) ∧ (∀ c ∈ refC k s off, C.holds (rv (Ls E gc W G p ⟨k, cl, v, sg⟩) A) E gc A.sb.fs c) ∧
      vw.w (rv (Ls E gc W G p ⟨k, cl, v, sg⟩) A) = v := by
  obtain ⟨g1, g2, g3⟩ := cx.g.armed
  have m0 : ((rv (Ls E gc W G p ⟨k, cl, v, sg⟩) A).m 0).2 = A.s.mem := rfl
  have e51 : (rv (Ls E gc W G p ⟨k, cl, v, sg⟩) A).x 51 = (A.sb.fs, fun _ => 0) := rfl
  have e37 : (rv (Ls E gc W G p ⟨k, cl, v, sg⟩) A).x 37 = (cl, fun _ => 0) := rfl
  refine ⟨?_, ?_, h.val.eq⟩
  · simp only [armC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, e51, m0]
    refine ⟨g1, g2, cx.co.self.rd, ?_⟩
    rw [cx.co.self.eq]; exact ne0 (by have := cx.co.lo; omega)
  · simp only [refC, vw, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, T.mm, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, e37, m0]
    refine ⟨rfl, trivial, cx.g, cx.co, stk_free st cx hk h0, h.cell, h.val.rd, ?_⟩
    rw [h.val.eq, CC.cmp_eq]; simp [h.nu]

theorem Ls.sum {q : Sk} {s off : UInt64} (H : Fns P) (hs : s.toNat ≤ 800) (ho : shlW s 2 + 7 = off) : ∀ g S, sumOf [(gvRefFill, refKS s off)] g = some S → SumOk E P gc (Ls E gc W G p q) g S := by
  have fn : ∀ {g f}, (g, f) ∈ Co.all → P.fn g = some f := fun h => H _ h
  exact sumOf_ok (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact refK_ok (fn (by simp [Co.all])) (fn (by simp [Co.all])) hs ho)

theorem id_num {x : UInt64} (h : IdOk x) : (!(CC.test (x ||| 160) 1).eq) = false ∧ addOv x 160 = false ∧ (!(CC.test ((x + 160) ||| 2199023255552) 1).eq) = false ∧
    mulOv (sarW (x + 160) 1) 2199023255552 = false := by
  obtain ⟨h1, h2⟩ := h
  have n1 : (160 : UInt64).toNat = 160 := rfl
  have n2 : (2199023255552 : UInt64).toNat = 2199023255552 := rfl
  have e : (x + 160).toNat = x.toNat + 160 := nt_add (by omega)
  exact ⟨even_bne (or_even h1 rfl), no_addOv (by omega), even_bne (or_even (by omega) rfl), no_mulOv (by omega) (by decide) (by rw [n2, e]; omega)⟩

/-- **The first values and the shallow cells.** -/
theorem head_run (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (H : Fns P) (HF : Holds F Mid.headP) (hz : 8000 ≤ z) {cl v : UInt64}
    (cx : Cx al E gc W G p c A.sb.fs A.s.mem) (st : Bind.Stk al c A.s.mem []) (hk : kh ∈ al) (hv : Gvc E W G p A.sb.fs A.s.mem 2767 kh cl v) (h : Fr A K 3 0 sg va vl) (hx : IdOk (sg 0)) :
    ∃ sg' A' K', Fr A' K' 116 0 sg' va vl ∧ (∀ i, i < 3 → sg' i = sg i) ∧ Nils sg' ∧ Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc coEntry 1021 z A' K' R → Runs E P gc coEntry 107 z A K R := by
  obtain ⟨hs, hsl⟩ := runH_
  obtain ⟨c1, c2, c3⟩ := ref_holds (sg := sg) (s := 690) cx st rfl hk hv
  obtain ⟨g1, g2, g3⟩ := cx.g.armed
  obtain ⟨i1, i2, i3, i4⟩ := id_num hx
  have X : ∀ i, (Ls E gc W G p ⟨kh, cl, v, sg⟩).X (100 + i) = sg i := Ls.slot
  have x0 := rv_slot (A := A) (i := 0) X
  rw [show 100 + 0 = 100 from rfl] at x0
  let ρ := rv (Ls E gc W G p ⟨kh, cl, v, sg⟩) A
  have m0 : ((rv (Ls E gc W G p ⟨kh, cl, v, sg⟩) A).m 0).2 = A.s.mem := rfl
  let sg' : Nat → UInt64 := fun i => if i < 116 then ((gr runH.2.1.sl i).getD (.k 0)).w ρ else sg i
  have e' : ∀ i, i < 116 → sg' i = ((gr runH.2.1.sl i).getD (.k 0)).w ρ := fun i h => ite_eq_left h
  obtain ⟨A', K', f, sm, m, run⟩ := row_goes (Λ := Ls E gc W G p ⟨kh, cl, v, sg⟩) hF hn HF (Ls.sum H (by decide) (by decide)) cx.cc hz h X (fuel := 1000) (or := [false, false, false, true, false]) (k' := 116) (sg' := sg') hs
    (by
      intro q hq
      unfold csH at hq
      rw [List.mem_append, List.mem_append, List.mem_append] at hq
      rcases hq with hq | hq | hq | hq
      · revert q
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_false, Bool.false_eq_true, chkOv, x0]
        exact ⟨i1, i2, i3, i4⟩
      · exact c1 q hq
      · exact c2 q hq
      · revert q
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, m0]
        exact ⟨g1, g3⟩)
    (fun i hi => by
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hsl i hi).1
      exact ⟨e, he, by rw [e' i hi, he]; rfl⟩) (fun i => ite_eq_right (by omega))
  refine ⟨sg', A', K', f, fun i hi => ?_, fun i h1 h2 => ?_, sm, m, run⟩
  · rw [e' i (by omega), (hsl i (by omega)).2.1 hi]; show (ρ.x (100 + i)).1 = _; rw [rv_slot X]
  · rw [e' i h2, (hsl i h2).2.2 h1]; rfl

/-- The vector `v` of the special `*co-fns*`, and that the program may write its element `x`: the address, that it is a vector long enough, the collector's conditions. -/
structure Fv (E : Env) (gc : Bool) (W : UInt64 → Prop) (G : Gc) (p : Gp) (fs : UInt64) (M : Nat → UInt8) (x cl v L : UInt64) : Prop where
  gv : Gvc E W G p fs M 3199 kf cl v
  ob : isObj v nilWord = true
  tag : v &&& 15 = 9
  hdr : Wd E W fs M (v - 9) 8 L
  sub : L &&& 255 = 50
  hp : G.hb (v - 9)
  len : x.toNat < L.toNat / 256 * 2
  wr : ∀ i : Nat, i < 8 → E.O (v + shlW x 2 + 7 + i.toUInt64) ∧ ¬ CcW fs (v + shlW x 2 + 7 + i.toUInt64) ∧ (gc = true → ∀ c ∈ cfgWords, 8 ≤ (v + shlW x 2 + 7 + i.toUInt64 - c).toNat)
  st : gc = true → ∀ M' : Nat → UInt8, (∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) → CardIn E.G M' (v + shlW x 2 + 7) ∧ Guarded E M' fs (guardLets M' fs v nilWord = true)

theorem Fv.keep {M' : Nat → UInt8} {x cl v L : UInt64} (h : Fv E gc W G p fs M x cl v L) (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) : Fv E gc W G p fs M' x cl v L :=
  { h with gv := h.gv.keep hM, hdr := h.hdr.keep hM, st := fun g M'' h' => h.st g M'' fun y h1 h2 => (h' y h1 h2).trans (hM y h1 h2) }

theorem Fr.mono {k k' m : Nat} (h : Fr A K k m sg va vl) (hk : k' ≤ k) : Fr A K k' m sg va vl := { h with sl := fun i hi => h.sl i (by omega) }

/-- **`(setf (svref *co-fns* id) nil)`.** -/
theorem fns_run (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (H : Fns P) (HF : Holds F Mid.fnsP) (hz : 8000 ≤ z) {cl v L : UInt64}
    (cx : Cx al E gc W G p c A.sb.fs A.s.mem) (st : Bind.Stk al c A.s.mem []) (hk : kf ∈ al) (hv : Fv E gc W G p A.sb.fs A.s.mem (sg 0) cl v L) (h : Fr A K 3 0 sg va vl) (hx : IdOk (sg 0)) :
    ∃ A' K', Fr A' K' 3 0 sg va vl ∧ Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = writeN A.s.mem (v + shlW (sg 0) 2 + 7) nilWord 8 y.toNat) ∧
      ∀ R, Runs E P gc coEntry 29932 z A' K' R → Runs E P gc coEntry 29839 z A K R := by
  obtain ⟨hs, hsl⟩ := runF_
  obtain ⟨c1, c2, c3⟩ := ref_holds (sg := sg) (s := 798) cx st rfl hk hv.gv
  have X : ∀ i, (Ls E gc W G p ⟨kf, cl, v, sg⟩).X (100 + i) = sg i := Ls.slot
  have x0 := rv_slot (A := A) (i := 0) X
  rw [show 100 + 0 = 100 from rfl] at x0
  have m0 : ((rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A).m 0).2 = A.s.mem := rfl
  have x1 := hx.2; have l1 := hv.len
  have e2 : (shlW (shrW L 8) 1).toNat = L.toNat / 256 * 2 := by
    have := toNat_lt64 L
    have e : (shrW L 8).toNat = L.toNat / 256 := nt_shr (by decide)
    rw [nt_shl1 (by omega), e]; omega
  have := toNat_lt64 L
  obtain ⟨A', K', f, sm, m, run⟩ := row_goes (Λ := Ls E gc W G p ⟨kf, cl, v, sg⟩) hF hn HF (Ls.sum H (by decide) (by decide)) cx.cc hz h X (fuel := 1000) (or := [false, true, false, false, false, false, false]) (k' := 3) (sg' := sg) hs
    (by
      intro q hq
      unfold csF at hq
      rw [List.mem_append, List.mem_append] at hq
      rcases hq with hq | hq | hq
      · exact c1 q hq
      · exact c2 q hq
      · revert q
        have c3' : (vw.ev (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A)).1 = v := c3
        simp only [eltT, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, T.mm, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, x0, m0, c3', hv.hdr.eq, hv.tag, hv.sub]
        exact ⟨by decide, hv.hdr.rd, hv.ob, by decide, cmp_ge (by omega) (by decide) (Nat.zero_le _), hv.hdr.rd, hv.ob, by rw [cmp_lt (by omega) (by omega) (by omega)]; rfl, hv.wr, fun g M' h => hv.st g M' fun y h1 _ => h y h1⟩)
    (fun i hi => ⟨_, hsl i hi, by show ((rv _ A).x (100 + i)).1 = _; rw [rv_slot X]⟩) (fun i => rfl)
  refine ⟨A', K', f, sm, fun y hy => (m y hy).trans ?_, run⟩
  have c3' : (vw.ev (rv (Ls E gc W G p ⟨kf, cl, v, sg⟩) A)).1 = v := c3
  simp only [eltT, T.mm, T.ev, x0, m0, c3']

/-- `row_goes` for any start, and a stack that changes. -/
theorem seg_fr (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) {Λ : Amb} {l : List (Nat × List Ins)} (H : Holds F l) {sum : Nat → Option Summ} (SU : ∀ g S, sum g = some S → SumOk E P gc Λ g S)
    (CO : ∀ y, CcW A.sb.fs y → E.O y) (hz : 8000 ≤ z) {s0 : Sy} (h : Rep1 (rv Λ A) A coEntryN s0 A K) (h17 : A.s.reg 17 = va) (h18 : A.s.reg 18 = vl) {fuel pc : Nat} {or : List Bool} {t : Nat × Sy × List C × Nat}
    (hs : Sy.runP sum coEntryN (partAt l) fuel pc s0 or = t) (h6 : t.2.2.2 ≤ 8000) (h7 : gr t.2.1.r 17 = some (.x 17)) (h8 : gr t.2.1.r 18 = some (.x 18)) (h9 : gr t.2.1.r 19 = some (.k nilWord))
    (hc : ∀ c ∈ t.2.2.1, c.holds (rv Λ A) E gc A.sb.fs)
    {k' m' : Nat} {sg' : Nat → UInt64} (hsl : ∀ i, i < k' → ∃ e, gr t.2.1.sl i = some e ∧ e.w (rv Λ A) = sg' i) (hst : ∃ es : List T, t.2.1.st = es.map some ∧ es.map (·.w (rv Λ A)) = (List.range m').map fun i => sg' (300 + i)) :
    ∃ A' K', Fr A' K' k' m' sg' va vl ∧ Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = t.2.1.m.mm (rv Λ A) y.toNat) ∧
      (∀ R, Runs E P gc coEntry t.1 z A' K' R → Runs E P gc coEntry pc z A K R) ∧ (∀ v e, gr t.2.1.r v = some e → K' v = false ∧ A'.s.reg v = e.w (rv Λ A)) ∧
      ∀ e, t.2.1.na = some e → readZ A'.s.mem (A.sb.fs + nargsA) 4 = e.w (rv Λ A) := by
  obtain ⟨A', K', R', -, r⟩ := segP_goes (z := z) (gc := gc) (E := E) hF H.at_ SU (Λv.ok (Λ := Λ) (b := A.sb) (x := A.s.reg) (m := A.s.mem)) CO (by rw [hn]; exact h) (by rw [hn]; exact hs) (Nat.le_trans h6 hz) hc
  rw [hn] at R'
  refine ⟨A', K', ⟨?_, fun i hi => ?_, ?_, ?_, R'.r 19 _ h9⟩, ⟨R'.sb, R'.w, R'.up, R'.hd, R'.hd0⟩, R'.m, r, R'.r, R'.na⟩
  · obtain ⟨es, e1, e2⟩ := hst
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
  · obtain ⟨e, e1, e2⟩ := hsl i hi
    rw [R'.sl i e e1]; exact congrArg some e2
  · obtain ⟨a, b⟩ := R'.r 17 _ h7
    exact ⟨a, b.trans h17⟩
  · obtain ⟨a, b⟩ := R'.r 18 _ h8
    exact ⟨a, b.trans h18⟩

/-- The slots' values as the only variables. -/
def Lp (sg : Nat → UInt64) : Amb := { X := fun i => sg (i - 100) }
theorem Lp.slot (i : Nat) : (Lp sg).X (100 + i) = sg i := by show sg (100 + i - 100) = _; rw [Nat.add_sub_cancel_left]
theorem nosum {Λ : Amb} : ∀ g S, sumOf [] g = some S → SumOk E P gc Λ g S := fun _ _ h => nomatch h

/-- The multiple-value words in the coroutine's window but the count: the program's, to read and write. -/
def MvOk (E : Env) (gc : Bool) (fs : UInt64) : Prop := ∀ o ∈ mvO, ∀ i : Nat, i < 8 → E.O (fs + o + i.toUInt64) ∧ ¬ CcW fs (fs + o + i.toUInt64) ∧ (gc = true → ∀ c ∈ cfgWords, 8 ≤ (fs + o + i.toUInt64 - c).toNat)

theorem set_same {s : S} {d : Nat} {w : UInt64} : (s.set d w).reg d = w := if_pos rfl
theorem known_f {K : Nat → Bool} {s : S} {r : Nat} (h : K r = false) : known K s r = some (s.reg r) := by unfold known; rw [h]; rfl
theorem mv_cc {fs : UInt64} {i : Nat} (hi : i < 8) : CcW fs (fs + 268435600 + i.toUInt64) := .inr (by
  have e : fs + 268435600 + i.toUInt64 - (fs + mvA) = i.toUInt64 := by unfold mvA; rw [UInt64.add_comm]; exact UInt64.add_sub_cancel _ _
  rw [e, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega)

/-- A stretch that is `Idle`. -/
theorem idle_run (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) {a fuel pc pc' k m m' : Nat} {l : List Ins} (HF : Holds F [(a, l)]) (hz : 8000 ≤ z) (cc : ∀ y, CcW A.sb.fs y → E.O y) (hk : k ≤ coEntryN)
    (h : Fr A K k m sg va vl) {t : Run} (ht : Sy.runP (sumOf []) coEntryN (partAt [(a, l)]) fuel pc (syF k m) [] = t) {st : List (Option T)} (hi : Idle t k pc' st) {sg' : Nat → UInt64} (hs : ∀ i, i < k → sg' i = sg i)
    (hst : ∃ es : List T, st = es.map some ∧ es.map (·.w (rv (Lp sg) A)) = (List.range m').map fun i => sg' (300 + i)) :
    ∃ A' K', Fr A' K' k m' sg' va vl ∧ Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      (∀ R, Runs E P gc coEntry pc' z A' K' R → Runs E P gc coEntry pc z A K R) ∧ ∀ v e, gr t.2.1.r v = some e → K' v = false ∧ A'.s.reg v = e.w (rv (Lp sg) A) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hi
  obtain ⟨A1, K1, f1, sm1, m1, r1, g1, -⟩ := seg_fr (E := E) (gc := gc) (m' := m') (sg' := sg') (k' := k) hF hn HF nosum cc hz (h.rep (Λ := Lp sg) Lp.slot) h.r17.2 h.r18.2 ht a6 a7 a8 a9 (by
      rw [a5]; exact fun _ h => nomatch h)
    (fun i hi => ⟨.x (100 + i), by rw [a2]; exact syF_get hi hk, by show ((rv _ A).x _).1 = _; rw [rv_slot Lp.slot]; exact (hs i hi).symm⟩) (by rw [a3]; exact hst)
  rw [a1] at r1
  exact ⟨A1, K1, f1, sm1, fun y hy => (m1 y hy).trans (by rw [a4]; rfl), r1, g1⟩

theorem fitsK (hz : 8000 ≤ z) {m : Nat} (hm : m ≤ 7) : Fits coEntryN m z := by unfold Fits; rw [show frameBytes coEntryN = 1504 from by decide]; omega

/-- The count loaded and pushed. -/
theorem cnt_push {A1 : Act} {K1 : Nat → Bool} {s1 : Nat → UInt64} {a k : Nat} (hk : k ≤ 300) (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (hz : 8000 ≤ z) (cc : ∀ y, CcW A1.sb.fs y → E.O y)
    (b1 : F.body[a]? = some (.tls (.load 4 4 3))) (b2 : F.body[a + 1]? = some (.fr (.push 4))) (f1 : Fr A1 K1 k 1 s1 va vl) (k4 : K1 4 = false) (e4 : A1.s.reg 4 = 268435600) :
    ∃ A3 K3 s3, Fr A3 K3 k 2 s3 va vl ∧ (∀ i, i < k → s3 i = s1 i) ∧ s3 301 = s1 300 ∧ s3 300 = readZ A1.s.mem (A1.sb.fs + 268435600) 8 ∧ A3.s.mem = A1.s.mem ∧ Same A1 A3 ∧
      ∀ R, Runs E P gc coEntry (a + 2) z A3 K3 R → Runs E P gc coEntry a z A1 K1 R := by
  have fits : Fits coEntryN 1 z := fitsK hz (by decide)
  have l1 : A1.stack.length = 1 := by rw [f1.st]; rfl
  let K2 := kT (.load 4 4 3) K1
  let A2 : Act := { A1 with s := stepT A1.sb.fs A1.sb.gs A1.s (.load 4 4 3) }
  have k2 : ∀ v, v ≠ 4 → K1 v = false → K2 v = false := fun v h h' => by show ((K1 v && v != 4) || ((spilled 4 || spilled 4) && v == 16 && v != 4)) = false; rw [h']; rfl
  have k24 : K2 4 = false := by show ((K1 4 && (4 : Nat) != 4) || ((spilled 4 || spilled 4) && (4 : Nat) == 16 && (4 : Nat) != 4)) = false; rw [k4]; rfl
  have k3 : ∀ v, K2 v = false → kF K2 A2 (.push 4) v = false := fun v h => by show (K2 v || (spilled 4 && v == 16)) = false; rw [h]; rfl
  have rg2 : ∀ v, v ≠ 4 → A2.s.reg v = A1.s.reg v := fun v h => if_neg h
  have v2 : A2.s.reg 4 = readZ A1.s.mem (A1.sb.fs + 268435600) 8 := by
    show (A1.s.set 4 (readZ A1.s.mem (A1.sb.fs + A1.s.reg 4) (2 ^ 3))).reg 4 = _
    rw [e4]; exact set_same
  generalize hN : readZ A1.s.mem (A1.sb.fs + 268435600) 8 = N at v2 ⊢
  refine ⟨{ A2 with stack := known K2 A2.s 4 :: A2.stack }, kF K2 A2 (.push 4), fun i => if i = 300 then N else if i = 301 then s1 300 else s1 i,
    ⟨?_, fun i hi => ?_, ⟨k3 _ (k2 _ (by decide) f1.r17.1), (rg2 17 (by decide)).trans f1.r17.2⟩, ⟨k3 _ (k2 _ (by decide) f1.r18.1), (rg2 18 (by decide)).trans f1.r18.2⟩,
      ⟨k3 _ (k2 _ (by decide) f1.r19.1), (rg2 19 (by decide)).trans f1.r19.2⟩⟩, fun i hi => ?_, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun R hR =>
    .tls hF (by rw [l1, hn]; exact fits) b1 (by unfold TOp.ok; decide) (fun v hv => by rw [List.mem_singleton.mp hv]; exact k4)
      (fun i hi => by
        show E.O (A1.sb.fs + A1.s.reg 4 + i.toUInt64)
        rw [e4]; exact cc _ (mv_cc hi))
      (.fr hF (by show Fits F.n A1.stack.length z; rw [l1, hn]; exact fits) b2 (by unfold FOp.ok; decide) (fun v hv => nomatch hv) rfl hR)⟩
  · show known K2 A2.s 4 :: A1.stack = _
    rw [known_f k24, v2, f1.st]; rfl
  · refine (f1.sl i hi).trans (congrArg some ?_)
    rw [if_neg (by omega), if_neg (by omega)]
  · dsimp only; rw [if_neg (by omega), if_neg (by omega)]

/-- **The multiple values kept**: the count and the four words pushed on the word there is, and a handler disarmed. -/
theorem push_run {a k : Nat} (hp : PushOk a k) (hk : k ≤ coEntryN) (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (HF : Holds F [(a, pushL)]) (hz : 8000 ≤ z) (cc : ∀ y, CcW A.sb.fs y → E.O y) (mv : MvOk E gc A.sb.fs)
    (hfs : A.sb.fs = E.fs) (hd : A.hd0 < A.hd) (h : Fr A K k 1 sg va vl) :
    ∃ sg' A' K', Fr A' K' k 6 sg' va vl ∧ (∀ i, i < k → sg' i = sg i) ∧ (∀ i, (hi : i < 4) → sg' (300 + i) = readZ A.s.mem (A.sb.fs + mvO[i]'(by simpa [mvO] using hi)) 8) ∧ sg' 305 = sg 300 ∧
      (A'.sb = A.sb ∧ A'.w = A.w ∧ A'.up = A.up ∧ A'.hd = A.hd - 1 ∧ A'.hd0 = A.hd0) ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, R.quits → Runs E P gc coEntry (a + 16) z A' K' R → Runs E P gc coEntry a z A K R := by
  have k176 : k ≤ 176 := hk
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a10⟩, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hp
  obtain ⟨A1, K1, f1, sm1, m1, r1, g1⟩ := idle_run (E := E) (P := P) (gc := gc) (m' := 1) (sg' := sg) hF hn (HF.cut 0 1) hz cc hk h (t := runA a k) rfl ⟨a1, a2, a3, a4, a5, a6⟩ (fun _ _ => rfl) ⟨[.x 400], rfl, by
    show [((rv (Lp sg) A).x (100 + 300)).1] = _
    rw [rv_slot Lp.slot]; rfl⟩
  obtain ⟨k4, e4⟩ := g1 4 _ a10
  have e4 : A1.s.reg 4 = 268435600 := e4
  have b3 : F.body[a + 15]? = some .clearH := HF (a, _) (List.mem_singleton_self _) 15 _ rfl
  have fs1 : A1.sb.fs = A.sb.fs := by rw [sm1.sb]
  obtain ⟨A3, K3, s3, f3, t0, t1, tn, ms, sm3, r2⟩ := cnt_push (E := E) (P := P) (gc := gc) (Nat.le_trans k176 (by decide)) hF hn hz (by rw [fs1]; exact cc) (HF (a, _) (List.mem_singleton_self _) 1 _ rfl)
    (HF (a, _) (List.mem_singleton_self _) 2 _ rfl) f1 k4 e4
  have fs3 : A3.sb.fs = A.sb.fs := by rw [sm3.sb, fs1]
  -- the four words
  let sg' : Nat → UInt64 := fun i => if h : 300 ≤ i ∧ i < 304 then readZ A3.s.mem (A3.sb.fs + mvO[i - 300]'(by simp [mvO]; omega)) 8 else if 304 ≤ i then s3 (i - 4) else sg i
  obtain ⟨A', K', f, sm, m, run, -⟩ := seg_fr (E := E) (gc := gc) (m' := 6) (sg' := sg') (k' := k) hF hn (HF.cut 3 12) nosum (by rw [fs3]; exact cc) hz (f3.rep (Λ := Lp s3) Lp.slot) f3.r17.2 f3.r18.2 (t := runW a k) rfl c6 c7 c8 c9 (by
      rw [c5]
      intro q hq
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
      have := mv o (List.mem_reverse.mp ho)
      rw [← fs3] at this
      exact fun i hi => ⟨(this i hi).1, (this i hi).2.1⟩)
    (fun i hi => ⟨.x (100 + i), by rw [c2]; exact syF_get hi hk, by
      show ((rv _ A3).x _).1 = _; rw [rv_slot Lp.slot]; show s3 i = sg' i; simp only [sg']; rw [dif_neg (by omega), if_neg (by omega), t0 i hi]⟩)
    ⟨mvO.map (fun o => .ld (.mem 0) (mvT o) 8) ++ [.x 400, .x 401], c3, rfl⟩
  rw [c1] at run
  have rdm : ∀ o ∈ mvO, readZ A3.s.mem (A3.sb.fs + o) 8 = readZ A.s.mem (A.sb.fs + o) 8 := fun o ho => by
    rw [fs3, ms]; exact readZ_congr fun i hi => m1 _ (mv o ho i hi).2.1
  have sq := (sm1.trans sm3).trans sm
  refine ⟨sg', { A' with s := A'.s.clobber, hd := A'.hd - 1, fp := fun _ => none }, K', ⟨f.st, f.sl, f.r17, f.r18, f.r19⟩, fun i hi => ?_, fun i hi => ?_, t1,
    ⟨sq.sb, sq.w, sq.up, by show A'.hd - 1 = _; rw [sq.hd], sq.hd0⟩,
    fun y hy => (m y (by rw [fs3]; exact hy)).trans (by rw [c4]; exact (congrFun ms _).trans (m1 y hy)), fun R q hR => r1 R (r2 R (run R (.clearH hF (by rw [f.st, hn, List.length_map, List.length_range]; exact fitsK hz (by decide)) b3
      (by rw [sm.sb]; exact fs3.trans hfs) (by rw [sq.hd, sq.hd0]; exact hd) hR ?_)))⟩
  · simp only [sg']; rw [dif_neg (by omega), if_neg (by omega)]
  · refine Eq.trans ?_ (rdm _ (List.getElem_mem (l := mvO) (n := i) (by simpa [mvO] using hi)))
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals rfl
  · cases R <;> first | rfl | exact q.elim

/-- **Out of the body**: NIL, the count and the four words pushed, the handler disarmed. -/
theorem out_run (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (HF : Holds F Mid.outP) (hz : 8000 ≤ z) (cc : ∀ y, CcW A.sb.fs y → E.O y) (mv : MvOk E gc A.sb.fs) (hfs : A.sb.fs = E.fs) (hd : A.hd0 < A.hd)
    (h : Fr A K 172 0 sg va vl) :
    ∃ sg' A' K', Fr A' K' 172 6 sg' va vl ∧ (∀ i, i < 172 → sg' i = sg i) ∧ (∀ i, (hi : i < 4) → sg' (300 + i) = readZ A.s.mem (A.sb.fs + mvO[i]'(by simpa [mvO] using hi)) 8) ∧
      (A'.sb = A.sb ∧ A'.w = A.w ∧ A'.up = A.up ∧ A'.hd = A.hd - 1 ∧ A'.hd0 = A.hd0) ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, R.quits → Runs E P gc coEntry 14571 z A' K' R → Runs E P gc coEntry 14552 z A K R := by
  have HF : Holds F [(14552, outI)] := HF
  obtain ⟨A1, K1, f1, sm1, m1, r1, -⟩ := idle_run (E := E) (P := P) (gc := gc) (m' := 1) (sg' := fun i => if i = 300 then nilWord else sg i) hF hn (HF.cut 0 3) hz cc (by decide) h (t := runO) rfl runO_ (fun i hi => if_neg (by omega))
    ⟨[.k nilWord], rfl, rfl⟩
  have fs1 : A1.sb.fs = A.sb.fs := by rw [sm1.sb]
  obtain ⟨sg', A2, K2, f2, t0, t1, -, ⟨e1, e2, e3, e4, e5⟩, m2, r2⟩ := push_run (E := E) (P := P) (gc := gc) push_out (by decide) hF hn (HF.cut 3 16) hz (by rw [fs1]; exact cc) (by rw [fs1]; exact mv) (by rw [fs1]; exact hfs)
    (by rw [sm1.hd, sm1.hd0]; exact hd) f1
  rw [fs1] at m2
  refine ⟨sg', A2, K2, f2, fun i hi => (t0 i hi).trans (if_neg (by omega)), fun i hi => (t1 i hi).trans ?_, ⟨e1.trans sm1.sb, e2.trans sm1.w, e3.trans sm1.up, by rw [e4, sm1.hd], e5.trans sm1.hd0⟩,
    fun y hy => (m2 y hy).trans (m1 y hy), fun R q hR => r1 R (r2 R q hR)⟩
  rw [fs1]
  exact readZ_congr fun q hq => m1 _ (mv _ (List.getElem_mem (l := mvO) (n := i) (by simpa [mvO] using hi)) q hq).2.1

/-- A word written where it already is. -/
theorem wr_same {a v : UInt64} {y : Nat} (h : readZ M a 8 = v) : writeN M a v 8 y = M y := by
  rw [← h, readZ_8]; exact congrFun (write64_same M a) y

/-- **The multiple values back**: the words they are, and the count; what was under them is left. -/
theorem pop_run {a k : Nat} (hp : PopOk a k) (hk : k ≤ coEntryN) (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (HF : Holds F [(a, popL)]) (hz : 8000 ≤ z) (cc : ∀ y, CcW A.sb.fs y → E.O y) (mv : MvOk E gc A.sb.fs)
    (h : Fr A K k 6 sg va vl) (hm : ∀ i, (hi : i < 4) → sg (300 + i) = readZ A.s.mem (A.sb.fs + mvO[i]'(by simpa [mvO] using hi)) 8) :
    ∃ sg' A' K', Fr A' K' k 1 sg' va vl ∧ (∀ i, i < k → sg' i = sg i) ∧ Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc coEntry (a + 15) z A' K' R → Runs E P gc coEntry a z A K R := by
  have k176 : k ≤ 176 := hk
  obtain ⟨h1, h2, h3, h4, h5, ⟨h6, h7, h8, h9⟩, h10, h11⟩ := hp
  have m0 : ((rv (Lp sg) A).m 0).2 = A.s.mem := rfl
  have e51 : (rv (Lp sg) A).x 51 = (A.sb.fs, fun _ => 0) := rfl
  let s1 : Nat → UInt64 := fun i => if i = 300 then sg 305 else sg i
  obtain ⟨A1, K1, f1, sm1, m1, r1, g1, -⟩ := seg_fr (E := E) (gc := gc) (m' := 1) (sg' := s1) (k' := k) hF hn (HF.cut 0 14) nosum cc hz (h.rep (Λ := Lp sg) Lp.slot) h.r17.2 h.r18.2 (t := runM a k) rfl h6 h7 h8 h9 (by
      rw [h5]
      intro q hq
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
      exact mv o ho)
    (fun i hi => ⟨.x (100 + i), by rw [h2]; exact syF_get hi hk, by show ((rv _ A).x _).1 = _; rw [rv_slot Lp.slot]; show _ = s1 i; simp only [s1]; rw [if_neg (by omega)]⟩)
    ⟨[.x 405], by rw [h3]; rfl, by
      show [((rv (Lp sg) A).x (100 + 305)).1] = _
      rw [rv_slot Lp.slot]; rfl⟩
  rw [h1] at r1
  have m1' : ∀ y : UInt64, ¬ CcW A.sb.fs y → A1.s.mem y.toNat = A.s.mem y.toNat := fun y hy => (m1 y hy).trans (by
    rw [h4]
    have xs : ∀ i, (rv (Lp sg) A).x (400 + i) = (sg (300 + i), fun _ => 0) := fun i => by rw [show 400 + i = 100 + (300 + i) by omega]; exact rv_slot Lp.slot
    have w : ∀ {M : Nat → UInt8} (i : Nat) (hi : i < 4), M = A.s.mem → writeN M (A.sb.fs + mvO[i]'(by simpa [mvO] using hi)) (sg (300 + i)) 8 = A.s.mem := fun i hi e => by
      subst e; funext y; exact wr_same (hm i hi).symm
    have x0 := xs 0; have x1 := xs 1; have x2 := xs 2; have x3 := xs 3
    simp only [Nat.add_zero, Nat.reduceAdd] at x0 x1 x2 x3
    simp only [mvT, T.mm, T.ev, e51, m0, x0, x1, x2, x3]
    exact congrFun (w 3 (by decide) (w 2 (by decide) (w 1 (by decide) (w 0 (by decide) rfl)))) _)
  -- the count
  obtain ⟨k4, -⟩ := g1 4 _ h10
  obtain ⟨k5, e5⟩ := g1 5 _ h11
  have e5 : A1.s.reg 5 = 268435600 := e5
  have fs1 : A1.sb.fs = A.sb.fs := by rw [sm1.sb]
  have l1 : A1.stack.length = 1 := by rw [f1.st]; rfl
  have b1 : F.body[a + 14]? = some (.tls (.store 5 4 3)) := HF (a, _) (List.mem_singleton_self _) 14 _ rfl
  refine ⟨s1, { A1 with s := stepT A1.sb.fs A1.sb.gs A1.s (.store 5 4 3) }, K1, ⟨f1.st, f1.sl, f1.r17, f1.r18, f1.r19⟩, fun i hi => if_neg (by omega), ⟨sm1.sb, sm1.w, sm1.up, sm1.hd, sm1.hd0⟩, fun y hy => ?_, fun R hR => r1 R
    (.tls hF (by rw [l1, hn]; exact fitsK hz (by decide)) b1 (by unfold TOp.ok; decide) (fun v hv => by
        simp only [TOp.uses, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> assumption)
      (fun i hi => by
        show E.O (A1.sb.fs + A1.s.reg 5 + i.toUInt64)
        rw [e5, fs1]; exact cc _ (mv_cc hi)) hR)⟩
  refine Eq.trans ?_ (m1' y hy)
  show writeN A1.s.mem (A1.sb.fs + A1.s.reg 5) (A1.s.reg 4) 8 y.toNat = _
  rw [e5, fs1]
  exact writeN_in (W := CcW A.sb.fs) (fun i hi => mv_cc hi) hy

theorem mvs_run (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (HF : Holds F Mid.mvsP) (hz : 8000 ≤ z) (cc : ∀ y, CcW A.sb.fs y → E.O y) (mv : MvOk E gc A.sb.fs)
    (h : Fr A K 172 6 sg va vl) (hm : ∀ i, (hi : i < 4) → sg (300 + i) = readZ A.s.mem (A.sb.fs + mvO[i]'(by simpa [mvO] using hi)) 8) :
    ∃ A' K', Fr A' K' 172 0 sg va vl ∧ Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc coEntry 29839 z A' K' R → Runs E P gc coEntry 21884 z A K R := by
  have HF : Holds F [(21884, mvsI)] := HF
  obtain ⟨s1, A1, K1, f1, t1, sm1, m1, r1⟩ := pop_run (E := E) (P := P) (gc := gc) pop_out (by decide) hF hn (HF.cut 0 15) hz cc mv h hm
  have fs1 : A1.sb.fs = A.sb.fs := by rw [sm1.sb]
  obtain ⟨A2, K2, f2, sm2, m2, r2, -⟩ := idle_run (E := E) (P := P) (gc := gc) (m' := 0) (sg' := sg) hF hn (HF.cut 15 2) hz (by rw [fs1]; exact cc) (by decide) f1 (t := runM2) rfl runM2_ (fun i hi => (t1 i hi).symm) ⟨[], rfl, rfl⟩
  rw [fs1] at m2
  exact ⟨A2, K2, f2, sm1.trans sm2, fun y hy => (m2 y hy).trans (m1 y hy), fun R hR => r1 R (r2 R hR)⟩

/-- With VR known. -/
def sy16 (k m : Nat) (e : T) : Sy := { syF k m with r := (syF k m).r.set 16 (some e) }
theorem Fr.rep16 {Λ : Amb} {k m : Nat} (h : Fr A K k m sg va vl) (hX : ∀ i, Λ.X (100 + i) = sg i) {e : T} (k16 : K 16 = false) (e16 : A.s.reg 16 = e.w (rv Λ A)) : Rep1 (rv Λ A) A coEntryN (sy16 k m e) A K :=
  { h.rep hX with
    r := fun v x hv => by
      rcases gr_set hv with ⟨rfl, h'⟩ | ⟨-, h'⟩
      · cases h'; exact ⟨k16, e16⟩
      · exact (h.rep hX).r v x h' }
/-- After a `setjmp`, on the way in. -/
def kArm (K : Nat → Bool) : Nat → Bool := fun v => K v && v != 16
theorem Fr.arm {k m : Nat} (h : Fr A K k m sg va vl) : Fr A.arm (kArm K) k m sg va vl :=
  ⟨h.st, h.sl, ⟨by simp [kArm, h.r17.1], h.r17.2⟩, ⟨by simp [kArm, h.r18.1], h.r18.2⟩, ⟨by simp [kArm, h.r19.1], h.r19.2⟩⟩

def runArm : Run := Sy.runP (sumOf []) coEntryN (partAt Mid.armP) 1000 6847 (sy16 172 0 (.k nilWord)) []
theorem runArm_ : Idle runArm 172 6849 [] := by decide +kernel
/-- In the body, once armed. -/
theorem arm_run (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (HF : Holds F Mid.armP) (hz : 8000 ≤ z) (cc : ∀ y, CcW A.sb.fs y → E.O y) (h : Fr A K 172 0 sg va vl) :
    ∃ A' K', Fr A' K' 172 0 sg va vl ∧ Same A.arm A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc coEntry 6849 z A' K' R → Runs E P gc coEntry 6847 z A.arm (kArm K) R := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := runArm_
  obtain ⟨A', K', f, sm, m, run, -⟩ := seg_fr (A := A.arm) (m' := 0) (sg' := sg) (k' := 172) (P := P) (E := E) (gc := gc) hF hn HF nosum cc hz (h.arm.rep16 (Λ := Lp sg) Lp.slot (e := .k nilWord) (by simp [kArm]) rfl)
    h.r17.2 h.r18.2 (t := runArm) rfl a6 a7 a8 a9 (by rw [a5]; exact fun _ h => nomatch h)
    (fun i hi => ⟨.x (100 + i), by rw [a2]; exact syF_get hi (by decide), by show ((rv _ A.arm).x _).1 = _; rw [rv_slot Lp.slot]⟩) ⟨[], a3, rfl⟩
  rw [a1] at run
  exact ⟨A', K', f, sm, fun y hy => (m y hy).trans (by rw [a4]; rfl), run⟩
end
end Mvmproof.Co.Entry
