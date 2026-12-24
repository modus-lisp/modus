import Mvmproof.Proofs.CoLoop
import Mvmproof.CoMidBody

/-!
# The stretches of `%co-entry`'s middle around the bindings

What a coroutine runs between the beginning and the end apart from the rows: the first values and the 56 shallow cells (`head_run`), the `setjmp`, the way out of the body
with the multiple values kept over the unbindings (`out_run`, `mvs_run`), and `*co-fns*`' slot set to NIL (`fns_run`).
-/
namespace Mvmproof.Co.Bind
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
  have cl : Cell E W p fs (ρ.m 0).2 off q.key q.c := h7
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
def runF := Sy.runP (sumOf [(gvRefFill, refKS 798 3199)]) coEntryN (partAt Mid.fnsP) 1000 30142 (syF 3 0) [false, true, false, false, false, false, false]
def csF : List C := armC ++ (refC kf 798 3199 ++ [.jc .bne true (.shl (.and vw (.k 15)) 1) (.k 18) false, .rd (.sub vw (.k 9)) 8, .ob vw,
  .jc .bne true (.shl (.and (.ld (.mem 0) (.sub vw (.k 9)) 8) (.k 255)) 1) (.k 100) false, .jc .blt true (.x 100) (.k 0) false, .rd (.sub vw (.k 9)) 8, .ob vw,
  .jc .bge true (.x 100) (.shl (.shr (.ld (.mem 0) (.sub vw (.k 9)) 8) 8) 1) false, .wr eltT 8, .st (.mem 0) eltT vw (.k nilWord)])
theorem runF_ : Says runF 0 30235 runF.2.1.sl (.wr (.mem 0) eltT (.k nilWord) 8) csF ∧ ∀ i, i < 3 → gr runF.2.1.sl i = some (.x (100 + i)) := by decide +kernel

/-- The window's words for the multiple values, the last pushed first. -/
def mvO : List UInt64 := [268435632, 268435624, 268435616, 268435608, 268435600]
def mvT (o : UInt64) : T := .add (.x 51) (.k o)
def runO := Sy.runP (sumOf []) coEntryN (partAt Mid.outP) 1000 14855 (syF 172 0) []
theorem runO_ : runO.1 = 14873 ∧ runO.2.1.sl = (syF 172 0).sl ∧ runO.2.1.st = mvO.map (fun o => some (.ld (.mem 0) (mvT o) 8)) ++ [some (.k nilWord)] ∧ runO.2.1.m = .mem 0 ∧
    runO.2.2.1 = mvO.reverse.map (fun o => .rd (mvT o) 8) ∧ runO.2.2.2 ≤ 8000 ∧ gr runO.2.1.r 17 = some (.x 17) ∧ gr runO.2.1.r 18 = some (.x 18) ∧ gr runO.2.1.r 19 = some (.k nilWord) := by decide +kernel
def runM := Sy.runP (sumOf []) coEntryN (partAt Mid.mvsP) 1000 22187 (syF 172 6) []
theorem runM_ : runM.1 = 30142 ∧ runM.2.1.sl = (syF 172 0).sl ∧ runM.2.1.st = [] ∧
    runM.2.1.m = .wr (.wr (.wr (.wr (.wr (.mem 0) (mvT 268435632) (.x 400) 8) (mvT 268435624) (.x 401) 8) (mvT 268435616) (.x 402) 8) (mvT 268435608) (.x 403) 8) (mvT 268435600) (.x 404) 8 ∧
    runM.2.2.1 = mvO.map (fun o => .wr (mvT o) 8) ∧ runM.2.2.2 ≤ 8000 ∧ gr runM.2.1.r 17 = some (.x 17) ∧ gr runM.2.1.r 18 = some (.x 18) ∧ gr runM.2.1.r 19 = some (.k nilWord) := by decide +kernel

section
variable {al : List UInt64} {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {c : Bc} {P : Prog} {A : Act} {K : Nat → Bool} {F : Fn} {z : Nat} {sg : Nat → UInt64} {va vl : UInt64} {M : Nat → UInt8} {fs : UInt64}

/-- What the special `k`'s cell `cl` holds, and that the cell is in the globals cache at `off`. -/
structure Gvc (E : Env) (W : UInt64 → Prop) (p : Gp) (fs : UInt64) (M : Nat → UInt8) (off k cl v : UInt64) : Prop where
  cell : Cell E W p fs M off k cl
  val : Wd E W fs M (cl + 7) 8 v
  nu : v ≠ 195932341

theorem Gvc.keep {M' : Nat → UInt8} {off k cl v : UInt64} (h : Gvc E W p fs M off k cl v) (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) : Gvc E W p fs M' off k cl v :=
  ⟨⟨h.cell.at_.keep hM, h.cell.nn, h.cell.tag, h.cell.car.keep hM⟩, h.val.keep hM, h.nu⟩

/-- The conditions of a coroutine's inline read, and of the read of a cached cell. -/
theorem ref_holds {k s off cl v : UInt64} (cx : Cx al E gc W G p c A.sb.fs A.s.mem) (st : Bind.Stk al c A.s.mem []) (hk : k ∈ al) (h : Gvc E W p A.sb.fs A.s.mem off k cl v) :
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
    refine ⟨rfl, trivial, cx.g, cx.co, stk_free st cx hk rfl, h.cell, h.val.rd, ?_⟩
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
    (cx : Cx al E gc W G p c A.sb.fs A.s.mem) (st : Bind.Stk al c A.s.mem []) (hk : kh ∈ al) (hv : Gvc E W p A.sb.fs A.s.mem 2767 kh cl v) (h : Fr A K 3 0 sg va vl) (hx : IdOk (sg 0)) :
    ∃ sg' A' K', Fr A' K' 116 0 sg' va vl ∧ (∀ i, i < 3 → sg' i = sg i) ∧ Nils sg' ∧ Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc coEntry 1021 z A' K' R → Runs E P gc coEntry 107 z A K R := by
  obtain ⟨hs, hsl⟩ := runH_
  obtain ⟨c1, c2, c3⟩ := ref_holds (sg := sg) (s := 690) cx st hk hv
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
structure Fv (E : Env) (gc : Bool) (W : UInt64 → Prop) (p : Gp) (fs : UInt64) (M : Nat → UInt8) (x cl v L : UInt64) : Prop where
  gv : Gvc E W p fs M 3199 kf cl v
  ob : isObj v nilWord = true
  tag : v &&& 15 = 9
  hdr : Wd E W fs M (v - 9) 8 L
  sub : L &&& 255 = 50
  len : x.toNat < L.toNat / 256 * 2
  wr : ∀ i : Nat, i < 8 → E.O (v + shlW x 2 + 7 + i.toUInt64) ∧ ¬ CcW fs (v + shlW x 2 + 7 + i.toUInt64) ∧ (gc = true → ∀ c ∈ cfgWords, 8 ≤ (v + shlW x 2 + 7 + i.toUInt64 - c).toNat)
  st : gc = true → ∀ M' : Nat → UInt8, (∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) → CardIn E.G M' (v + shlW x 2 + 7) ∧ Guarded E M' fs (guardLets M' fs v nilWord = true)

theorem Fv.keep {M' : Nat → UInt8} {x cl v L : UInt64} (h : Fv E gc W p fs M x cl v L) (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) : Fv E gc W p fs M' x cl v L :=
  { h with gv := h.gv.keep hM, hdr := h.hdr.keep hM, st := fun g M'' h' => h.st g M'' fun y h1 h2 => (h' y h1 h2).trans (hM y h1 h2) }

theorem Fr.mono {k k' m : Nat} (h : Fr A K k m sg va vl) (hk : k' ≤ k) : Fr A K k' m sg va vl := { h with sl := fun i hi => h.sl i (by omega) }

/-- **`(setf (svref *co-fns* id) nil)`.** -/
theorem fns_run (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (H : Fns P) (HF : Holds F Mid.fnsP) (hz : 8000 ≤ z) {cl v L : UInt64}
    (cx : Cx al E gc W G p c A.sb.fs A.s.mem) (st : Bind.Stk al c A.s.mem []) (hk : kf ∈ al) (hv : Fv E gc W p A.sb.fs A.s.mem (sg 0) cl v L) (h : Fr A K 3 0 sg va vl) (hx : IdOk (sg 0)) :
    ∃ A' K', Fr A' K' 3 0 sg va vl ∧ Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = writeN A.s.mem (v + shlW (sg 0) 2 + 7) nilWord 8 y.toNat) ∧
      ∀ R, Runs E P gc coEntry 30235 z A' K' R → Runs E P gc coEntry 30142 z A K R := by
  obtain ⟨hs, hsl⟩ := runF_
  obtain ⟨c1, c2, c3⟩ := ref_holds (sg := sg) (s := 798) cx st hk hv.gv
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
      ∀ R, Runs E P gc coEntry t.1 z A' K' R → Runs E P gc coEntry pc z A K R := by
  obtain ⟨A', K', R', -, r⟩ := segP_goes (z := z) (gc := gc) (E := E) hF H.at_ SU (Λv.ok (Λ := Λ) (b := A.sb) (x := A.s.reg) (m := A.s.mem)) CO (by rw [hn]; exact h) (by rw [hn]; exact hs) (Nat.le_trans h6 hz) hc
  rw [hn] at R'
  refine ⟨A', K', ⟨?_, fun i hi => ?_, ?_, ?_, R'.r 19 _ h9⟩, ⟨R'.sb, R'.w, R'.up, R'.hd, R'.hd0⟩, R'.m, r⟩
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

/-- The multiple-value words in the coroutine's window: the program's, to read and write. -/
def MvOk (E : Env) (gc : Bool) (fs : UInt64) : Prop := ∀ o ∈ mvO, ∀ i : Nat, i < 8 → E.O (fs + o + i.toUInt64) ∧ ¬ CcW fs (fs + o + i.toUInt64) ∧ (gc = true → ∀ c ∈ cfgWords, 8 ≤ (fs + o + i.toUInt64 - c).toNat)

/-- **Out of the body**: NIL and the five words pushed, the handler disarmed. -/
theorem out_run (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (HF : Holds F Mid.outP) (hz : 8000 ≤ z) (cc : ∀ y, CcW A.sb.fs y → E.O y) (mv : MvOk E gc A.sb.fs) (hfs : A.sb.fs = E.fs) (hd : A.hd0 < A.hd)
    (h : Fr A K 172 0 sg va vl) :
    ∃ sg' A' K', Fr A' K' 172 6 sg' va vl ∧ (∀ i, i < 172 → sg' i = sg i) ∧ (∀ i, (hi : i < 5) → sg' (300 + i) = readZ A.s.mem (A.sb.fs + mvO[i]'(by simpa [mvO] using hi)) 8) ∧
      (A'.sb = A.sb ∧ A'.w = A.w ∧ A'.up = A.up ∧ A'.hd = A.hd - 1 ∧ A'.hd0 = A.hd0) ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, R.quits → Runs E P gc coEntry 14874 z A' K' R → Runs E P gc coEntry 14855 z A K R := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := runO_
  let sg' : Nat → UInt64 := fun i => if h : 300 ≤ i ∧ i < 305 then readZ A.s.mem (A.sb.fs + mvO[i - 300]'(by simp [mvO]; omega)) 8 else if i = 305 then nilWord else sg i
  have m0 : ((rv (Lp sg) A).m 0).2 = A.s.mem := rfl
  have e51 : (rv (Lp sg) A).x 51 = (A.sb.fs, fun _ => 0) := rfl
  have X : ∀ i, (Lp sg).X (100 + i) = sg i := Lp.slot
  obtain ⟨A', K', f, sm, m, run⟩ := seg_fr (m' := 6) (sg' := sg') (k' := 172) hF hn HF nosum cc hz (h.rep (Λ := Lp sg) X) h.r17.2 h.r18.2 (t := runO) rfl h6 h7 h8 h9 (by
      rw [h5]
      intro q hq
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
      have := mv o (List.mem_reverse.mp ho)
      exact fun i hi => ⟨(this i hi).1, (this i hi).2.1⟩)
    (fun i hi => ⟨.x (100 + i), by rw [h2]; exact syF_get hi (by decide), by
      show ((rv _ A).x _).1 = _; rw [rv_slot X]; show _ = sg' i; simp only [sg']; rw [dif_neg (by omega), if_neg (by omega)]⟩)
    ⟨mvO.map (fun o => .ld (.mem 0) (mvT o) 8) ++ [.k nilWord], by rw [h3]; rfl, rfl⟩
  rw [h1] at run
  have hb : F.body[14873]? = some .clearH := HF (14855, _) (List.mem_singleton.mpr rfl) 18 _ rfl
  refine ⟨sg', { A' with s := A'.s.clobber, hd := A'.hd - 1, fp := fun _ => none }, K', ⟨f.st, f.sl, f.r17, f.r18, f.r19⟩, fun i hi => ?_, fun i hi => ?_, ⟨sm.sb, sm.w, sm.up, by show A'.hd - 1 = _; rw [sm.hd], sm.hd0⟩,
    fun y hy => (m y hy).trans (by rw [h4]; rfl), fun R q hR => run R (.clearH hF (by rw [f.st, hn, List.length_map, List.length_range]; unfold Fits; rw [show frameBytes coEntryN = 1568 from by decide]; omega) hb (by rw [sm.sb]; exact hfs) (by rw [sm.hd, sm.hd0]; exact hd) hR ?_)⟩
  · simp only [sg']; rw [dif_neg (by omega), if_neg (by omega)]
  · obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    all_goals rfl
  · cases R <;> first | rfl | exact q.elim

/-- A word written where it already is. -/
theorem wr_same {a v : UInt64} {y : Nat} (h : readZ M a 8 = v) : writeN M a v 8 y = M y := by
  rw [← h, readZ_8]; exact congrFun (write64_same M a) y

/-- **The multiple values back**: the words they are. -/
theorem mvs_run (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (HF : Holds F Mid.mvsP) (hz : 8000 ≤ z) (cc : ∀ y, CcW A.sb.fs y → E.O y) (mv : MvOk E gc A.sb.fs)
    (h : Fr A K 172 6 sg va vl) (hm : ∀ i, (hi : i < 5) → sg (300 + i) = readZ A.s.mem (A.sb.fs + mvO[i]'(by simpa [mvO] using hi)) 8) :
    ∃ A' K', Fr A' K' 172 0 sg va vl ∧ Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc coEntry 30142 z A' K' R → Runs E P gc coEntry 22187 z A K R := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := runM_
  have X : ∀ i, (Lp sg).X (100 + i) = sg i := Lp.slot
  have m0 : ((rv (Lp sg) A).m 0).2 = A.s.mem := rfl
  have e51 : (rv (Lp sg) A).x 51 = (A.sb.fs, fun _ => 0) := rfl
  obtain ⟨A', K', f, sm, m, run⟩ := seg_fr (m' := 0) (sg' := sg) (k' := 172) hF hn HF nosum cc hz (h.rep (Λ := Lp sg) X) h.r17.2 h.r18.2 (t := runM) rfl h6 h7 h8 h9 (by
      rw [h5]
      intro q hq
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
      exact mv o ho)
    (fun i hi => ⟨.x (100 + i), by rw [h2]; exact syF_get hi (by decide), by show ((rv _ A).x _).1 = _; rw [rv_slot X]⟩) ⟨[], by rw [h3]; rfl, rfl⟩
  rw [h1] at run
  refine ⟨A', K', f, sm, fun y hy => (m y hy).trans ?_, run⟩
  rw [h4]
  have xs : ∀ i, (rv (Lp sg) A).x (400 + i) = (sg (300 + i), fun _ => 0) := fun i => by rw [show 400 + i = 100 + (300 + i) by omega]; exact rv_slot X
  have w : ∀ {M : Nat → UInt8} (i : Nat) (hi : i < 5), M = A.s.mem → writeN M (A.sb.fs + mvO[i]'(by simpa [mvO] using hi)) (sg (300 + i)) 8 = A.s.mem := fun i hi e => by
    subst e; funext y; exact wr_same (hm i hi).symm
  have x0 := xs 0; have x1 := xs 1; have x2 := xs 2; have x3 := xs 3; have x4 := xs 4
  simp only [Nat.add_zero, Nat.reduceAdd] at x0 x1 x2 x3 x4
  simp only [mvT, T.mm, T.ev, e51, m0, x0, x1, x2, x3, x4]
  exact congrFun (w 4 (by decide) (w 3 (by decide) (w 2 (by decide) (w 1 (by decide) (w 0 (by decide) rfl))))) _

/-- In the body, once armed. -/
theorem arm_run (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (HF : Holds F Mid.armP) (hz : 8000 ≤ z) (cc : ∀ y, CcW A.sb.fs y → E.O y) (h : Fr A K 172 0 sg va vl) :
    ∃ A' K', Fr A' K' 172 0 sg va vl ∧ Same A.arm A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc coEntry 6849 z A' K' R → Runs E P gc coEntry 6847 z A.arm (fun v => K v && v != 16) R := by
  have X : ∀ i, (Lp sg).X (100 + i) = sg i := Lp.slot
  have ha : Fr A.arm (fun v => K v && v != 16) 172 0 sg va vl := ⟨h.st, h.sl, ⟨by simp [h.r17.1], h.r17.2⟩, ⟨by simp [h.r18.1], h.r18.2⟩, ⟨by simp [h.r19.1], h.r19.2⟩⟩
  have r0 := ha.rep (Λ := Lp sg) X
  have r1 : Rep1 (rv (Lp sg) A.arm) A.arm coEntryN { syF 172 0 with r := (syF 172 0).r.set 16 (some (.k nilWord)) } A.arm (fun v => K v && v != 16) := { r0 with
    r := fun v e hv => by
      rcases gr_set hv with ⟨rfl, h'⟩ | ⟨-, h'⟩
      · cases h'; exact ⟨by simp, rfl⟩
      · exact r0.r v e h' }
  obtain ⟨A', K', f, sm, m, run⟩ := seg_fr (A := A.arm) (m' := 0) (sg' := sg) (k' := 172) (P := P) (E := E) (gc := gc) hF hn HF nosum cc hz r1 h.r17.2 h.r18.2 (pc := 6847) (fuel := 1000) (or := [])
    (t := Sy.runP (sumOf []) coEntryN (partAt Mid.armP) 1000 6847 { syF 172 0 with r := (syF 172 0).r.set 16 (some (.k nilWord)) } []) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [show (Sy.runP (sumOf []) coEntryN (partAt Mid.armP) 1000 6847 { syF 172 0 with r := (syF 172 0).r.set 16 (some (.k nilWord)) } []).2.2.1 = [] from by decide +kernel]; exact fun _ h => nomatch h)
    (fun i hi => ⟨.x (100 + i), by
      rw [show (Sy.runP (sumOf []) coEntryN (partAt Mid.armP) 1000 6847 { syF 172 0 with r := (syF 172 0).r.set 16 (some (.k nilWord)) } []).2.1.sl = (syF 172 0).sl from by decide +kernel]
      exact syF_get hi (by decide), by show ((rv _ A.arm).x _).1 = _; rw [rv_slot X]⟩) ⟨[], by decide +kernel, rfl⟩
  refine ⟨A', K', f, sm, fun y hy => (m y hy).trans ?_, fun R hR => run R ?_⟩
  · rw [show (Sy.runP (sumOf []) coEntryN (partAt Mid.armP) 1000 6847 { syF 172 0 with r := (syF 172 0).r.set 16 (some (.k nilWord)) } []).2.1.m = .mem 0 from by decide +kernel]; rfl
  · rw [show (Sy.runP (sumOf []) coEntryN (partAt Mid.armP) 1000 6847 { syF 172 0 with r := (syF 172 0).r.set 16 (some (.k nilWord)) } []).1 = 6849 from by decide +kernel]; exact hR
end
end Mvmproof.Co.Entry
