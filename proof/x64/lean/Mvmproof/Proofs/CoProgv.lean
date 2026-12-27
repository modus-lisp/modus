import Mvmproof.Proofs.CoMid
import Mvmproof.CoProgvBody

/-!
# `progv` of no specials around the user's function

`%co-entry` binds what `*per-computation-specials*` names around the call of `%co-run`, with `length`, `make-list` and the three `%progv-` functions, and a handler of its own.
The list is NIL here: then the functions take the short way.  `body_ok`: what is asked of the middle (`BodyOk`) holds if `%co-run` does what `RunOk` says.
-/
namespace Mvmproof.Co.Entry
variable [Gca]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Progv

/-- `make-list` is called with its `&key` arguments as a list, NIL: 255 in the nargs word. -/
def makeR : Summ := sym_lit% Sy.summ [] nos makeListF 2 3000 [false, false, true, true, true, false, false] 255
def lenS : Summ := { n := 1, res := .k 0, cs := [.nl (.x 0) (.k nilWord) true], need := 208 }
/-- NIL to NIL. -/
def nilS (d : Nat) : Summ := { n := 1, res := .k nilWord, cs := [.nl (.x 0) (.k nilWord) true], need := d }
def saveR : Summ := sym_lit% Sy.summ [] (sumOf [(nrev, nilS 272)]) progvSaveF 1 3000 [true]
def setR : Summ := sym_lit% Sy.summ [] nos progvSetF 2 3000 [true]
def restR : Summ := sym_lit% Sy.summ [] (sumOf [(rev, nilS 272)]) progvRestoreF 1 3000 [true]

/-- What is called but `%co-run`, and that the bodies are the program's. -/
def pvs : List (Nat × Fn) := [(len, lenF), (makeList, makeListF), (progvSave, progvSaveF), (progvSet, progvSetF), (progvRestore, progvRestoreF), (nrev, nrevF), (rev, revF)]
def PFns (P : Prog) : Prop := ∀ x ∈ pvs, P.fn x.1 = some x.2
theorem PFns.at_ {P : Prog} (H : PFns P) {g : Nat} {F : Fn} (h : (g, F) ∈ pvs) : P.fn g = some F := H _ h

section
variable {E : Env} {gc : Bool} {P : Prog} {Λ : Amb}
theorem lenS_ok (H : PFns P) : SumOk E P gc Λ len lenS := .of_run (H.at_ (F := lenF) (by simp [pvs])) (sum := nos) nofun (h := []) (m := 1) (fuel := 3000) (or := [true]) (by kernel_rfl)
theorem nrev_ok (H : PFns P) : SumOk E P gc Λ nrev (nilS 272) := .of_run (H.at_ (F := nrevF) (by simp [pvs])) (sum := nos) nofun (h := []) (m := 1) (fuel := 3000) (or := [true]) (by kernel_rfl)
theorem rev_ok (H : PFns P) : SumOk E P gc Λ rev (nilS 272) := .of_run (H.at_ (F := revF) (by simp [pvs])) (sum := nos) nofun (h := []) (m := 1) (fuel := 3000) (or := [true]) (by kernel_rfl)
theorem make_ok (H : PFns P) : SumOk E P gc Λ makeList makeR := .of_runK (H.at_ (F := makeListF) (by simp [pvs])) (sum := nos) nofun (h := []) (m := 2) (fuel := 3000) (or := [false, false, true, true, true, false, false]) (k := 255) (by kernel_rfl)
theorem one {g : Nat} {S : Summ} (h : SumOk E P gc Λ g S) : ∀ g' S', sumOf [(g, S)] g' = some S' → SumOk E P gc Λ g' S' :=
  sumOf_ok (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact h)
theorem save_ok (H : PFns P) : SumOk E P gc Λ progvSave saveR := .of_run (H.at_ (F := progvSaveF) (by simp [pvs])) (one (nrev_ok H)) (h := []) (m := 1) (fuel := 3000) (or := [true]) (by kernel_rfl)
theorem set_ok (H : PFns P) : SumOk E P gc Λ progvSet setR := .of_run (H.at_ (F := progvSetF) (by simp [pvs])) (sum := nos) nofun (h := []) (m := 2) (fuel := 3000) (or := [true]) (by kernel_rfl)
theorem rest_ok (H : PFns P) : SumOk E P gc Λ progvRestore restR := .of_run (H.at_ (F := progvRestoreF) (by simp [pvs])) (one (rev_ok H)) (h := []) (m := 1) (fuel := 3000) (or := [true]) (by kernel_rfl)
end

def l1 : List (Nat × Summ) := [(gvRefFill, refKS 676 2711), (len, lenS), (makeList, makeR), (progvSave, saveR)]
/-- To the `setjmp`. -/
def runP1 : Run := Sy.runP (sumOf l1) coEntryN (partAt preP) 1000 13770 (syF 172 0) [false, true, false, true]
/-- From there to the call. -/
def runP2 : Run := Sy.runP (sumOf [(progvSet, setR)]) coEntryN (partAt preP) 1000 13876 (sy16 175 0 (.k nilWord)) []
/-- The value kept. -/
def runP3 : Run := Sy.runP (sumOf []) coEntryN (partAt postP) 2 13886 (sy16 175 0 (.x 16)) []
/-- The bindings undone. -/
def runP4 : Run := Sy.runP (sumOf [(progvRestore, restR)]) coEntryN (partAt postP) 3 13904 (syF 175 6) []
def runP5 : Run := Sy.runP (sumOf []) coEntryN (partAt postP) 2 13922 (syF 175 1) []

/-- Of the functions called: nothing of memory but that the list is NIL. -/
def csN : List C := [.nl vw (.k nilWord) true] ++ (makeR.cs.map (·.sub1 [.k 0, .k nilWord] (.mem 0)) ++ [.nl vw (.k nilWord) true, .nl (.k nilWord) (.k nilWord) true])
def cs1 : List C := armC ++ (refC kp 676 2711 ++ (armC ++ (refC kp 676 2711 ++ csN)))
def sl1 : List (Option T) := (((syF 172 0).sl.set 172 (some vw)).set 173 (some (.k nilWord))).set 174 (some (.k nilWord))
theorem sl1_ : (∀ i, i < 172 → gr sl1 i = some (.x (100 + i))) ∧ gr sl1 172 = some vw ∧ gr sl1 173 = some (.k nilWord) ∧ gr sl1 174 = some (.k nilWord) := by decide +kernel
theorem runP1_ : runP1.1 = 13875 ∧ runP1.2.1.sl = sl1 ∧ runP1.2.1.st = [] ∧ runP1.2.1.m = .mem 0 ∧ runP1.2.2.1 = cs1 ∧ Kept runP1 := by decide +kernel
theorem runP2_ : runP2.1 = 13885 ∧ runP2.2.1.sl = (syF 175 0).sl ∧ runP2.2.1.st = [] ∧ runP2.2.1.m = .mem 0 ∧ runP2.2.2.1 = [.nl (.x 272) (.k nilWord) true] ∧ Kept runP2 ∧ runP2.2.1.na = some (.k 2) ∧
    gr runP2.2.1.r 0 = some (.x 100) ∧ gr runP2.2.1.r 1 = some (.x 101) := by decide +kernel
theorem runP3_ : runP3.1 = 13888 ∧ runP3.2.1.sl = (syF 175 0).sl.set 2 (some (.x 16)) ∧ runP3.2.1.st = [some (.x 16)] ∧ runP3.2.1.m = .mem 0 ∧ runP3.2.2.1 = [] ∧ Kept runP3 := by decide +kernel
theorem runP4_ : runP4.1 = 13907 ∧ runP4.2.1.sl = (syF 175 0).sl ∧ runP4.2.1.st = ((List.range 6).map fun i => T.x (400 + i)).map some ∧ runP4.2.1.m = .mem 0 ∧ runP4.2.2.1 = [.nl (.x 274) (.k nilWord) true] ∧
    Kept runP4 := by decide +kernel
theorem push_in : PushOk 13888 175 := by decide +kernel
theorem pop_in : PopOk 13907 175 := by decide +kernel
theorem runP5_ : Idle runP5 175 14552 [] := by decide +kernel
/-- A condition on constants that holds, or that `vw` is NIL. -/
def plain : C → Bool
  | .nl a b g => (a == vw && b == .k nilWord && g) || (a == .k nilWord && b == .k nilWord && g)
  | .jc o cmp (.k a) (.k b) go => (ccOf o).map (fun f => f (ccV cmp a b)) == some go
  | _ => false
theorem plain_ok {ρ : Val} {E : Env} {gc : Bool} {fs : UInt64} (h : vw.w ρ = nilWord) : ∀ {c : C}, plain c = true → c.holds ρ E gc fs := by
  intro c t
  unfold plain at t
  split at t
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at t
    simp only [C.holds]
    rcases t with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ <;> rw [h1, h2, h3]
    · rw [h, T.k_w]; exact beq_self_eq_true _
    · exact beq_self_eq_true _
  · simp only [C.holds, T.k_w]; exact eq_of_beq t
  · cases t
theorem csN_ : csN.all plain = true := by decide +kernel
theorem bound_kp : cnt kp bound = 0 := by decide +kernel
theorem k_kp : kp ∈ keys := by decide +kernel

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {c : Bc} {P : Prog} {A : Act} {K : Nat → Bool} {F : Fn} {z : Nat} {sg : Nat → UInt64} {va vl : UInt64}

/-- **The list read, and what the functions make of NIL**, up to the `setjmp`. -/
theorem pre_run (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (H : Fns P) (hP : PFns P) (HF : Holds F preP) (hz : 8000 ≤ z) {cl : UInt64} {ks : List UInt64} (h0 : cnt kp ks = 0)
    (cx : Cx keys E gc W G p c A.sb.fs A.s.mem) (st : Bind.Stk keys c A.s.mem ks) (hv : Gvc E W G p A.sb.fs A.s.mem 2711 kp cl nilWord) (h : Fr A K 172 0 sg va vl) :
    ∃ sg' A' K', Fr A' K' 175 0 sg' va vl ∧ (∀ i, i < 172 → sg' i = sg i) ∧ sg' 172 = nilWord ∧ sg' 174 = nilWord ∧ Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc coEntry 13875 z A' K' R → Runs E P gc coEntry 13770 z A K R := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := runP1_
  obtain ⟨c1, c2, c3⟩ := ref_holds (sg := sg) (s := 676) cx st h0 k_kp hv
  have X : ∀ i, (Ls E gc W G p ⟨kp, cl, nilWord, sg⟩).X (100 + i) = sg i := Ls.slot
  have SU : ∀ g S, sumOf l1 g = some S → SumOk E P gc (Ls E gc W G p ⟨kp, cl, nilWord, sg⟩) g S := sumOf_ok (by
    simp only [l1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨refK_ok (H (gvRefFill, gvRefFillF) (by simp [Co.all])) (H (dynbAddr, dynbAddrF) (by simp [Co.all])) (by decide) (by decide), lenS_ok hP, make_ok hP, save_ok hP⟩)
  let sg' : Nat → UInt64 := fun i => if i < 172 then sg i else nilWord
  obtain ⟨A', K', f, sm, m, run, -⟩ := seg_fr (E := E) (gc := gc) (m' := 0) (sg' := sg') (k' := 175) hF hn HF SU cx.cc hz (h.rep X) h.r17.2 h.r18.2 (t := runP1) rfl a6 a7 a8 a9 (by
      rw [a5]
      intro q hq
      unfold cs1 at hq
      rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append] at hq
      rcases hq with hq | hq | hq | hq | hq
      · exact c1 q hq
      · exact c2 q hq
      · exact c1 q hq
      · exact c2 q hq
      · exact plain_ok c3 (List.all_eq_true.mp csN_ q hq))
    (fun i hi => by
      rw [a2]
      by_cases h1 : i < 172
      · exact ⟨.x (100 + i), sl1_.1 i h1, by show ((rv _ A).x _).1 = _; rw [rv_slot X]; exact (if_pos h1).symm⟩
      · obtain rfl | rfl | rfl : i = 172 ∨ i = 173 ∨ i = 174 := by omega
        · exact ⟨vw, sl1_.2.1, c3.trans (if_neg (by decide)).symm⟩
        · exact ⟨.k nilWord, sl1_.2.2.1, (if_neg (by decide)).symm⟩
        · exact ⟨.k nilWord, sl1_.2.2.2, (if_neg (by decide)).symm⟩) ⟨[], a3, rfl⟩
  rw [a1] at run
  exact ⟨sg', A', K', f, fun i hi => if_pos hi, if_neg (by decide), if_neg (by decide), sm, fun y hy => (m y hy).trans (by rw [a4]; rfl), run⟩

/-- **From the `setjmp` to the call**: the id and the first value in V0 and V1. -/
theorem call_run (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (hP : PFns P) (HF : Holds F preP) (hz : 8000 ≤ z) (cc : ∀ y, CcW A.sb.fs y → E.O y) (h : Fr A K 175 0 sg va vl) (h1 : sg 172 = nilWord) :
    ∃ A' K', Fr A' K' 175 0 sg va vl ∧ Same A.arm A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧ (K' 0 = false ∧ A'.s.reg 0 = sg 0) ∧ (K' 1 = false ∧ A'.s.reg 1 = sg 1) ∧
      readZ A'.s.mem (A.sb.fs + nargsA) 4 = 2 ∧ ∀ R, Runs E P gc coEntry 13885 z A' K' R → Runs E P gc coEntry 13876 z A.arm (kArm K) R := by
  obtain ⟨a1, a2, a3, a4, a5, ⟨a6, a7, a8, a9⟩, b1, b2, b3⟩ := runP2_
  have x : ∀ i, ((rv (Lp sg) A.arm).x (100 + i)).1 = sg i := fun i => by rw [rv_slot Lp.slot]
  obtain ⟨A', K', f, sm, m, run, g, na⟩ := seg_fr (A := A.arm) (m' := 0) (sg' := sg) (k' := 175) (P := P) (E := E) (gc := gc) hF hn HF (one (set_ok hP)) cc hz (h.arm.rep16 (Λ := Lp sg) Lp.slot (e := .k nilWord) (by simp [kArm]) rfl)
    h.r17.2 h.r18.2 (t := runP2) rfl a6 a7 a8 a9 (by
      rw [a5]; intro q hq; obtain rfl := List.mem_singleton.mp hq
      show (((rv (Lp sg) A.arm).x (100 + 172)).1 == nilWord) = true
      rw [x, h1]; rfl)
    (fun i hi => ⟨.x (100 + i), by rw [a2]; exact syF_get hi (by decide), x i⟩) ⟨[], a3, rfl⟩
  rw [a1] at run
  obtain ⟨g0, g0'⟩ := g 0 _ b2
  obtain ⟨g1, g1'⟩ := g 1 _ b3
  exact ⟨A', K', f, sm, fun y hy => (m y hy).trans (by rw [a4]; rfl), ⟨g0, g0'.trans (x 0)⟩, ⟨g1, g1'.trans (x 1)⟩, na _ b1, run⟩

/-- **After the call**: the value in slot 2, the handler disarmed, nothing to undo. -/
theorem post_run (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (hP : PFns P) (HF : Holds F postP) (hz : 8000 ≤ z) (cc : ∀ y, CcW A.sb.fs y → E.O y) (mv : MvOk E gc A.sb.fs) (hfs : A.sb.fs = E.fs) (hd : A.hd0 < A.hd)
    (h : Fr A K 175 0 sg va vl) (h1 : sg 174 = nilWord) (k16 : K 16 = false) :
    ∃ A' K', Fr A' K' 175 0 (upd sg 2 (A.s.reg 16)) va vl ∧ (A'.sb = A.sb ∧ A'.w = A.w ∧ A'.up = A.up ∧ A'.hd = A.hd - 1 ∧ A'.hd0 = A.hd0) ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, R.quits → Runs E P gc coEntry 14552 z A' K' R → Runs E P gc coEntry 13886 z A K R := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := runP3_
  let s1 : Nat → UInt64 := fun i => if i = 2 ∨ i = 300 then A.s.reg 16 else sg i
  have x16 : ((rv (Lp sg) A).x 16).1 = A.s.reg 16 := rfl
  obtain ⟨A1, K1, f1, sm1, m1, r1, -⟩ := seg_fr (m' := 1) (sg' := s1) (k' := 175) (P := P) (E := E) (gc := gc) hF hn HF nosum cc hz (h.rep16 (Λ := Lp sg) Lp.slot (e := .x 16) k16 rfl) h.r17.2 h.r18.2 (t := runP3) rfl a6 a7 a8 a9 (by
      rw [a5]; exact fun _ h => nomatch h)
    (fun i hi => by
      rw [a2]
      by_cases h2 : i = 2
      · subst h2; exact ⟨.x 16, by decide +kernel, rfl⟩
      · refine ⟨.x (100 + i), ?_, by show ((rv _ A).x _).1 = _; rw [rv_slot Lp.slot]; exact (if_neg (by omega)).symm⟩
        have := syF_get (m := 0) hi (by decide)
        unfold gr at *
        rw [List.getElem?_set_ne (by omega)]; exact this) ⟨[.x 16], a3, rfl⟩
  rw [a1] at r1
  have m1 : ∀ y : UInt64, ¬ CcW A.sb.fs y → A1.s.mem y.toNat = A.s.mem y.toNat := fun y hy => (m1 y hy).trans (by rw [a4]; rfl)
  have fs1 : A1.sb.fs = A.sb.fs := by rw [sm1.sb]
  have HF' : Holds F [(13886, match postP with | [(_, l)] => l | _ => [])] := HF
  obtain ⟨s2, A2, K2, f2, t0, t1, -, ⟨e1, e2, e3, e4, e5⟩, m2, r2⟩ := push_run (E := E) (P := P) (gc := gc) push_in (by decide) hF hn (HF'.cut 2 16) hz (by rw [fs1]; exact cc) (by rw [fs1]; exact mv) (by rw [fs1]; exact hfs)
    (by rw [sm1.hd, sm1.hd0]; exact hd) f1
  rw [fs1] at m2 t1
  have fs2 : A2.sb.fs = A.sb.fs := by rw [e1, fs1]
  -- the undoing of no bindings
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := runP4_
  have x : ∀ i, ((rv (Lp s2) A2).x (100 + i)).1 = s2 i := fun i => by rw [rv_slot Lp.slot]
  obtain ⟨A3, K3, f3, sm3, m3, r3, -⟩ := seg_fr (m' := 6) (sg' := s2) (k' := 175) (P := P) (E := E) (gc := gc) hF hn HF (one (rest_ok hP)) (by rw [fs2]; exact cc) hz (f2.rep (Λ := Lp s2) Lp.slot) f2.r17.2 f2.r18.2 (t := runP4) rfl b6 b7 b8 b9 (by
      rw [b5]; intro q hq; obtain rfl := List.mem_singleton.mp hq
      show (((rv (Lp s2) A2).x (100 + 174)).1 == nilWord) = true
      rw [x, t0 174 (by decide)]
      show (sg 174 == nilWord) = true
      rw [h1]; rfl)
    (fun i hi => ⟨.x (100 + i), by rw [b2]; exact syF_get hi (by decide), x i⟩) ⟨_, b3, by
      rw [List.map_map]
      refine List.map_congr_left fun i _ => ?_
      show ((rv (Lp s2) A2).x (400 + i)).1 = _
      rw [show 400 + i = 100 + (300 + i) by omega]; exact x _⟩
  rw [b1] at r3
  rw [fs2] at m3
  have m3 : ∀ y : UInt64, ¬ CcW A.sb.fs y → A3.s.mem y.toNat = A2.s.mem y.toNat := fun y hy => (m3 y hy).trans (by rw [b4]; rfl)
  have fs3 : A3.sb.fs = A.sb.fs := by rw [sm3.sb, fs2]
  -- the values back
  obtain ⟨s4, A4, K4, f4, t4, sm4, m4, r4⟩ := pop_run (E := E) (P := P) (gc := gc) pop_in (by decide) hF hn (HF'.cut 21 15) hz (by rw [fs3]; exact cc) (by rw [fs3]; exact mv) f3 (fun i hi => by
    rw [t1 i hi, fs3]
    refine readZ_congr fun q hq => ?_
    have h1 := (mv _ (List.getElem_mem (l := mvO) (n := i) (by simpa [mvO] using hi)) q hq).2.1
    exact ((m3 _ h1).trans (m2 _ h1)).symm)
  rw [fs3] at m4
  have fs4 : A4.sb.fs = A.sb.fs := by rw [sm4.sb, fs3]
  obtain ⟨A5, K5, f5, sm5, m5, r5, -⟩ := idle_run (E := E) (P := P) (gc := gc) (m' := 0) (sg' := upd sg 2 (A.s.reg 16)) hF hn HF' hz (by rw [fs4]; exact cc) (by decide) f4 (t := runP5) rfl runP5_ (fun i hi => by
    rw [t4 i hi, t0 i hi]
    simp only [s1, upd]
    by_cases h2 : i = 2
    · rw [if_pos h2, if_pos (.inl h2)]
    · rw [if_neg h2, if_neg (by omega)]) ⟨[], rfl, rfl⟩
  rw [fs4] at m5
  have sq := (sm3.trans sm4).trans sm5
  exact ⟨A5, K5, f5, ⟨sq.sb.trans (e1.trans sm1.sb), sq.w.trans (e2.trans sm1.w), sq.up.trans (e3.trans sm1.up), by rw [sq.hd, e4, sm1.hd], sq.hd0.trans (e5.trans sm1.hd0)⟩,
    fun y hy => (m5 y hy).trans ((m4 y hy).trans ((m3 y hy).trans ((m2 y hy).trans (m1 y hy)))), fun R q hR => r1 R (r2 R q (r3 R (r4 R (r5 R hR))))⟩
end

theorem Fr.mv {A : Act} {K : Nat → Bool} {k m : Nat} {sg : Nat → UInt64} {va vl : UInt64} (h : Fr A K k m sg va vl) (ρ : UInt64 → UInt64) : Fr (A.mv ρ) K k m (fun i => ρ (sg i)) va vl :=
  ⟨by show A.stack.map _ = _; rw [h.st, List.map_map]; rfl, fun i hi => congrArg (Option.map ρ) (h.sl i hi), h.r17, h.r18, h.r19⟩

variable {ι : Type} [DecidableEq ι] {S : Sys ι}

/-- What the others want of memory if the coroutine `j` returns `v` now: it is so when memory is `M` but for what the end of `%co-entry` writes. -/
def _root_.Mvmproof.Co.Sys.EndQ (S : Sys ι) (j : ι) (c : Bc) (v : UInt64) (M : Nat → UInt8) (va : UInt64) : Prop :=
  ∀ t M', t ≠ j → (∀ q : UInt64, ¬ CcW (S.Y.fs j) q → ¬ CcW (S.Y.fs t) q → ¬ Zb keys c q → ¬ (va.toNat ≤ q.toNat ∧ q.toNat < S.h1) → ¬ S.Bb q →
    M' q.toNat = Co.wrs (endW S.G S.c2 (S.id j) v ++ trB S.G (S.id t)) (writeN M (S.el j) nilWord 8) q.toNat) → S.Q S.e t M' va

/-- What the user's function leaves when it returns `v`: the memory `M`, the log `w`, the allocation pointer `va` and its limit `vl`.  Its bindings are undone, between its switches the others did what they may, and what the others want of memory does not speak of the free part of the heap, nor of the collector's bitmaps. -/
structure Past (S : Sys ι) (main j : ι) (c : Bc) (ks : List UInt64) (κ : Nat → Ans) (s : Stt) (M : Nat → UInt8) (w : List Ev) (va vl v : UInt64) : Prop where
  bs : Bs S j c κ M
  st : Bind.Stk keys c M ks
  ex : ∃ k l, S.Runs1 j (memAt κ s l) M va vl ∧ SwOk S.Y S.P j κ s w ∧ LastE w l ∧ Entered S.P j κ s l ∧
    Resumed S j k M ∧ S.live M main ∧ S.EndQ j c v M va

/-- How `f` is entered with the coroutine's id and its first value, in the body of the 56 bindings: `z` bytes of stack under `%co-entry`'s frame, `d` handlers armed. -/
structure At (S : Sys ι) (j : ι) (z d : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt) (A : Act) (K : Nat → Bool) : Prop where
  good : ∀ n, S.Y.Good j (κ n)
  ent : Entered S.P j κ s []
  inn : S.In j s.mem (s.reg 12) (s.reg 14)
  sp : (s.reg 4).toNat = S.Y.lo j + z
  sp0 : s.reg 4 = Mvmproof.read64 s.mem (S.G.save (S.id j) + 0)
  st : A.stack = []
  r0 : K 0 = false ∧ A.s.reg 0 = S.id j
  r1 : K 1 = false ∧ A.s.reg 1 = readZ s.mem (S.c2 + 7) 8
  r17 : K 17 = false
  r18 : K 18 = false
  r19 : K 19 = false ∧ A.s.reg 19 = nilWord
  na : readZ A.s.mem (S.Y.fs j + nargsA) 4 = 2
  sb : A.sb = S.sb j
  w : A.w = []
  hd : A.hd = d
  hd0 : A.hd0 = d
  /-- nothing has been allocated since the coroutine was entered -/
  va : A.s.reg 17 = s.reg 12
  runs : S.Runs1 j s.mem A.s.mem (A.s.reg 17) (A.s.reg 18)
  bs : Bs S j c κ A.s.mem
  bnd : Bind.Stk keys c A.s.mem bound
  m : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zb keys c y → A.s.mem y.toNat = Co.wrs (begW S.G S.c2 (S.id j)) s.mem y.toNat

/-- `%co-run` ends the run, or switches away for good, or returns a value, its bindings undone, `e` how things are then. -/
def RunRes (S : Sys ι) (P : Prog) (main j : ι) (z : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt) (A : Act) (K : Nat → Bool) : Prop :=
  (∃ R, Runs (S.Y.env j κ) P S.gc Progv.coRun 0 (down coEntryN 0 z) A K R ∧ R.quits ∧ SwOk S.Y S.P j κ s R.log ∧ (∀ l, Entered S.P j κ s l → Lives S.P j l → R ≠ .off l) ∧ ∀ s' K' w, R = .stop .collect s' K' w → S.Full κ) ∨
  ∃ e ρ s1 K1 w, (S.at e).Ok ∧ Runs (S.Y.env j κ) P S.gc Progv.coRun 0 (down coEntryN 0 z) A K (.moved ρ (.ret s1 K1 (S.sb j) w)) ∧ (∀ v, v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 → K1 v = false) ∧ s1.reg 19 = nilWord ∧
    s1.reg 16 ≠ 195932341 ∧ Past (S.at e) main j c bound κ s s1.mem w (s1.reg 17) (s1.reg 18) (s1.reg 16)

/-- **What is asked of `%co-run`**.  It has two handlers over it, and no exit may go to them. -/
def RunOk (S : Sys ι) (P : Prog) (main j : ι) (z h : Nat) (c : Bc) : Prop :=
  ∀ κ s A K, At S j z (h + 2) c κ s A K → RunRes S P main j z c κ s A K

/-- The instructions of the stretch. -/
structure ProgvFn (F : Fn) : Prop where
  pre : Holds F preP
  post : Holds F postP
  call : F.body[13885]? = some (.call Progv.coRun)

/-- **`progv` and its handler are transparent**: what is asked of the middle's instructions 13770 to 14551 holds if `%co-run` does what is asked of it. -/
theorem body_ok {P : Prog} {F : Fn} {main j : ι} {z h : Nat} {c : Bc} (hS : S.Ok) (H : Fns P) (hP : PFns P) (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (HF : ProgvFn F) (hz : 8000 ≤ z) (hh : h + 1 < 512)
    (md : (S.gp j).md = 2) (zz : ∀ e, (S.at e).Ok → Zok (S.at e) (Zb keys c)) (mv : ∀ κ, MvFix S j c κ)
    (fresh : ∀ (κ : Nat → Ans) (s : Stt), (∀ n, S.Y.Good j (κ n)) → S.In j s.mem (s.reg 12) (s.reg 14) → s.reg 4 = Mvmproof.read64 s.mem (S.G.save (S.id j) + 0) → Fresh S j c κ s.mem)
    (run : RunOk S P main j z h c) : BodyOk S P main j z h c := by
  intro κ s A K sg va vl hκ E I h4 h5 fr s0 s1 s2 ns sb w0 hd hd0 R0 b0 st0 hm hva
  have zT := zz
  have zz : Zok S (Zb keys c) := zz S.e hS
  have FR := fresh κ s hκ I h5
  have fsb : A.sb.fs = S.Y.fs j := by rw [sb]; rfl
  have bW : ∀ q ∈ begW S.G S.c2 (S.id j), SwW S q.1 := by
    simp only [begW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.inr (.inr ⟨j, .inl rfl⟩), .inr (.inl rfl)⟩
  have mw : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ S.W j y → A.s.mem y.toNat = s.mem y.toNat := fun y h1 h2 =>
    (hm y h1 fun h => h2 (hS.VW (zz.V y h))).trans (wrs_in (W := S.V) (fun h => h2 (hS.VW h)) fun q hq => (bW q hq).v hS)
  obtain ⟨cl, pv⟩ := FR.pv
  have pv := pv.keep mw
  have cx := b0.cx md R0
  have cc := cx.cc
  rw [← fsb] at cx pv
  -- to the setjmp
  obtain ⟨sg1, A1, K1, f1, g1, v2, v4, sm1, m1, r1⟩ := pre_run hF hn H hP HF.pre hz bound_kp cx st0 pv fr
  have fs1 : A1.sb.fs = S.Y.fs j := by rw [sm1.sb, fsb]
  -- to the call
  obtain ⟨A2, K2, f2, sm2, m2, ⟨k0, e0⟩, ⟨k1, e1⟩, na, r2⟩ := call_run (E := S.Y.env j κ) (gc := S.gc) hF hn hP HF.pre hz (by rw [fs1]; exact cc) f1 v2
  rw [fsb] at m1; rw [fs1] at m2 na
  have fs2 : A2.sb.fs = S.Y.fs j := by rw [sm2.sb]; exact fs1
  have m12 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A2.s.mem y.toNat = A.s.mem y.toNat := fun y hy => (m2 y hy).trans (m1 y hy)
  have hd1 : A1.hd = h + 1 := sm1.hd.trans hd
  have hd2 : A2.hd = h + 2 := by rw [sm2.hd]; show A1.hd + 1 = _; rw [hd1]
  have hd20 : A2.hd0 = h := by rw [sm2.hd0]; exact sm1.hd0.trans hd0
  have sb2 : A2.sb = S.sb j := by rw [sm2.sb]; exact sm1.sb.trans sb
  have w2 : A2.w = [] := by rw [sm2.w]; exact sm1.w.trans w0
  have st2 : A2.stack = [] := f2.st
  have fits : Fits F.n A2.stack.length z := by rw [st2, hn]; exact fitsK hz (by decide)
  have fits1 : Fits F.n A1.stack.length z := by rw [f1.st, hn]; exact fitsK hz (Nat.zero_le _)
  have b2 : Bs S j c κ A2.s.mem := b0.keep fun y h _ => m12 y h
  have ha : F.body[13875]? = some .setjmp := HF.pre.at_ 13875 _ rfl
  have go : ∀ {R}, (R.to ≠ some (h + 2)) → Runs (S.Y.env j κ) P S.gc coEntry 13885 z A2 K2 R → Runs (S.Y.env j κ) P S.gc coEntry 13770 z A K R := fun n hR =>
    r1 _ (.setjmp hF fits1 ha fs1 (by omega) (r2 _ hR) (by rw [hd1]; exact n))
  have qn : ∀ {R : Ends} {d : Nat}, R.quits → R.to ≠ some d := fun q => by rw [q.to]; nofun
  have dn : down F.n A2.stack.length z = down coEntryN 0 z := by rw [st2, hn]; rfl
  have ks : ∀ v, spilled v = false → K2 v = false → (K2 v || spilled v) = false := fun v h h' => by rw [h, h']; rfl
  have E2 : At S j z (h + 2) c κ s (A2.sub F.n) (fun v => K2 v || spilled v) :=
    { good := hκ, ent := E, inn := I, sp := h4, sp0 := h5, st := rfl
      r0 := ⟨ks 0 rfl k0, e0.trans ((g1 0 (by decide)).trans s0)⟩
      r1 := ⟨ks 1 rfl k1, e1.trans ((g1 1 (by decide)).trans s1)⟩
      r17 := ks 17 rfl f2.r17.1, r18 := ks 18 rfl f2.r18.1, r19 := ⟨ks 19 rfl f2.r19.1, f2.r19.2⟩
      na := na, sb := sb2, w := w2, hd := hd2, hd0 := hd2, va := f2.r17.2.trans hva
      runs := by
        show S.Runs1 j s.mem A2.s.mem (A2.s.reg 17) (A2.s.reg 18)
        rw [f2.r17.2, f2.r18.2]; exact R0.area hS zz fun y h _ => m12 y h
      bs := b2
      bnd := stk_off st0 b0.bs (by decide +kernel) fun y h => m12 y ((hS.O (zz.V y h)).2 j)
      m := fun y h1 h2 => (m12 y h1).trans (hm y h1 h2) }
  rcases run κ s _ _ E2 with ⟨R, q1, q2, q3, q4⟩ | ⟨e, ρ, s1', K3, w, hT, q1, q2, q3, q4, past⟩
  · refine .inl ⟨R, ⟨go (qn q2) (.callX hF fits HF.call (by rw [dn]; exact q1) q2), q3, q4⟩, qn q2⟩
  · -- the value
    have fx := fun {w} => hS.fix hκ q1 (w := w)
    have fn : ρ nilWord = nilWord := fx (.inr rfl)
    have f3 : Fr ((A2.mv ρ).back s1' (S.sb j) w) (kBack K2 K3) 175 0 (fun i => ρ (sg1 i)) (s1'.reg 17) (s1'.reg 18) := ⟨(f2.mv ρ).st, (f2.mv ρ).sl, ⟨q2 17 (by simp), rfl⟩, ⟨q2 18 (by simp), rfl⟩, ⟨q2 19 (by simp), q3⟩⟩
    obtain ⟨k, l, R1, ok, le, en, rs, lv, hQ⟩ := past.ex
    have cc3 : ∀ y, CcW ((A2.mv ρ).back s1' (S.sb j) w).sb.fs y → (S.Y.env j κ).O y := cc
    obtain ⟨A4, K4, f4, ⟨e1', e2', -, e4', e5'⟩, m4, r4⟩ := post_run (E := S.Y.env j κ) (gc := S.gc) (P := P) hF hn hP HF.post hz cc3 (mv κ).ok rfl (by show A2.hd0 < A2.hd; omega) f3 ((congrArg ρ v4).trans fn) (q2 16 (by simp))
    have m4 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A4.s.mem y.toNat = s1'.mem y.toNat := m4
    have u2 : ∀ i, i ≠ 2 → upd (fun i => ρ (sg1 i)) 2 (s1'.reg 16) i = ρ (sg1 i) := fun i h => if_neg h
    have T1 := fun {M'} => R1.area hT (zT e hT) (M' := M')
    refine .inr ⟨e, A4, K4, hT, fun R q hR => go (qn q) (by have := Runs.callG hF fits HF.call (by rw [dn]; exact q1) (r4 R q hR); rwa [q.mv] at this), ?_⟩
    · exact
        { hd := by rw [e4']; show A2.hd - 1 = _; rw [hd2]; rfl
          hd0 := by rw [e5']; exact hd20
          sb := e1'
          bs := past.bs.keep fun y h _ => m4 y h
          st := stk_off past.st past.bs.bs (by decide +kernel) fun y h => m4 y ((hS.O (zz.V y h)).2 j)
          ex := ⟨_, _, _, k, l, f4.mono (by decide), (u2 0 (by decide)).trans ((congrArg ρ ((g1 0 (by decide)).trans s0)).trans (fx (.inl (hS.id j).ra))), fun _ i h1 h2 => (u2 i (by omega)).trans ((congrArg ρ ((g1 i (by omega)).trans (ns i h1 h2))).trans fn), q4,
            T1 fun y h _ => m4 y h, by rw [e2']; exact ok, by rw [e2']; exact le, en, rs.area hT (zT e hT) fun y h _ => m4 y h, (zT e hT).live hT (fun y h _ => m4 y h) lv,
            fun t M' ht hM => hQ t M' ht fun q h1 h2 h3 _ _ => (hM q h1 h2 h3).trans (wrs_pt (writeN_pt (m4 q h1)))⟩ }
end Mvmproof.Co.Entry
