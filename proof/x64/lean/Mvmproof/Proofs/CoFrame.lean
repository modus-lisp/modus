import Mvmproof.Proofs.CoCons
import Mvmproof.Proofs.CoProgv

/-!
# `%hc-frame-push` and `%hc-barrier-pop`

A `handler-case` conses its frame on `*handler-bind-stack*`, which a coroutine has bound, and takes it off again.  `push_a`, `push_b`: up to the heap check, and from there: the special has the new
list and the old one is returned.  `popS_ok`: the special is set to the argument.
-/
namespace Mvmproof.Co.Catch
variable [Gca]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Entry

/-- `*handler-bind-stack*` -/
def kb : UInt64 := 185675312

def fp0 := seg_lit% Sy.run [] (sumOf [(gvRefFill, refVS)]) framePushF 200 0 (Sy.enter framePushF 1) [false, true]
def fp1 := seg_lit% Sy.run [] (sumOf [(gvSetC, setCVS)]) framePushF 200 66 (syAt framePushF [(16, .x 16)] 2) [false, true]
/-- The conditions of an inline access of the special `k` and of the call after it. -/
def accK (k : UInt64) : List C := [.rd (.k 268438968) 4, .jc .beq true (.ld (.mem 0) (.k 268438968) 4) (.k 0) false, .rd (.add (.x 51) (.k 268438576)) 8,
  .jc .bne true (.ld (.mem 0) (.add (.x 51) (.k 268438576)) 8) (.k 0) true, .eq (.k k) (.x 29), .inv 0 (.mem 0) (.k 0), .inv 1 (.mem 0) (.k 0), .inv 2 (.mem 0) (.k 0), .inv 8 (.mem 0) (.k 0)]
def accC : List C := accK kb
/-- `(%hc-barrier-pop l)`. -/
def popS : Summ := { n := 1, res := .k nilWord, m := .wr (.wr (.mem 0) (.shr (.x 33) 1) (.x 38) 2) (.shr (.x 37) 1) (.x 0) 8, cs := accC, need := 2008 }
theorem fp0_ : fp0.1 = 64 ∧ fp0.2.2.1 = accC ∧ fp0.2.2.2 = 1708 ∧ fp0.2.1.st = [] ∧ fp0.2.1.m = .wr (.mem 0) (.shr (.x 33) 1) (.x 38) 2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem fp1_ : fp1.1 = 114 ∧ fp1.2.2.1 = accC ∧ fp1.2.2.2 = 2008 ∧ fp1.2.1.st = [] ∧ fp1.2.1.m = .wr (.wr (.mem 0) (.shr (.x 33) 1) (.x 38) 2) (.shr (.x 37) 1) (.x 16) 8 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- What a coroutine that allocates and has the 56 specials bound (the keys `ks`) knows of memory. -/
structure Hb (E : Env) (gc : Bool) (W : UInt64 → Prop) (G : Gc) (p : Gp) (c : Bc) (h0 h1 : Nat) (D : Gcp.Dm) (ks : List UInt64) (fs : UInt64) (M : Nat → UInt8) (va vl : UInt64) : Prop where
  cx : Cx keys E gc W G p c fs M
  st : Bind.Stk keys c M ks
  rm : Rm h0 h1 G.bm D p.ob gc W fs M va vl
  /-- new objects do not go to the binding stack -/
  dis : ∀ y : UInt64, h0 ≤ y.toNat → y.toNat < h1 → ¬ Zb keys c y
  /-- nor are the collector's bitmaps there -/
  nb : ∀ y, Zb keys c y → ¬ G.bm.In y.toNat
  /-- nor any object -/
  vb : gc = true → ∀ y, Zb keys c y → ¬ D.In y.toNat
  fc : gc = true → ∀ y : UInt64, D.In y.toNat → ¬ CcW fs y
  len : ks.length < 100
  al : ∀ a ∈ ks, a ∈ keys

/-- What the code here changes: the binding stack and the new objects. -/
def Zh (c : Bc) (h0 h1 : Nat) (y : UInt64) : Prop := Zb keys c y ∨ h0 ≤ y.toNat ∧ y.toNat < h1

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {c : Bc} {h0 h1 : Nat} {D : Gcp.Dm} {ks : List UInt64} {fs : UInt64} {M M' : Nat → UInt8} {va vl : UInt64} {P : Prog}
  {k : UInt64} {ix : Nat} {sg : Nat → UInt64} {A : Act} {K : Nat → Bool} {z : Nat}

theorem Hb.zw (h : Hb E gc W G p c h0 h1 D ks fs M va vl) {y : UInt64} (hy : Zh c h0 h1 y) : W y := by
  rcases hy with hy | hy
  · exact Entry.BsF.zw h.cx.bs hy
  · exact h.rm.w y hy.1 hy.2
theorem Hb.lt (h : Hb E gc W G p c h0 h1 D ks fs M va vl) (o : Solo ks k ix) : ix < 100 := by have := o.1; have := h.len; omega

/-- A change of the cache, of the value of an entry, among the new objects, and of the bitmaps, the marks right still; the allocation pointer moved up to `va'`. -/
theorem Hb.putM {va' : UInt64} (h : Hb E gc W G p c h0 h1 D ks fs M va vl) (hi : ix < ks.length) (mk : gc = true → (∀ b ∈ cfgWords, Mvmproof.read64 M' b = Mvmproof.read64 M b) → Gcp.Mkd G.bm D p.ob M' va'.toNat h1)
    (lo : h0 ≤ va'.toNat) (al : va'.toNat % 16 = 0) (hv : va'.toNat < 2 ^ 61)
    (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y → ¬ Rg (c.ex.toNat / 2 + 16 * ix + 8) 8 y → ¬ (h0 ≤ y.toNat ∧ y.toNat < h1) → ¬ G.bm.In y.toNat → M' y.toNat = M y.toNat) (hc : Ck c M M') :
    Hb E gc W G p c h0 h1 D ks fs M' va' vl := by
  have cw1 := h.cx.bs.cw1; have ln := h.len
  have o : ∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat := fun y h1 h2 => hM y h1 (fun q => h2 (h.zw (.inl (.inr (.inl ⟨by unfold Rg at q; omega, by unfold Rg at q; omega⟩)))))
    (fun q => h2 (h.zw (.inl (.inr (.inl ⟨by unfold Rg at q; omega, by unfold Rg at q; omega⟩))))) (fun q => h2 (h.zw (.inr q))) fun q => h2 (h.rm.bm.w y q)
  exact { h with
    cx := h.cx.keep o
    st := h.st.put h.cx.bs h.len hi (fun y hz h1 h2 => hM y (h.cx.g.w y (Entry.BsF.zw h.cx.bs hz)).2.1 h1 h2 (fun q => h.dis y q.1 q.2 hz) (h.nb y hz)) hc
    rm := h.rm.keepM mk o lo al hv }
/-- The same where the bitmaps are not written. -/
theorem Hb.put (h : Hb E gc W G p c h0 h1 D ks fs M va vl) (hi : ix < ks.length)
    (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y → ¬ Rg (c.ex.toNat / 2 + 16 * ix + 8) 8 y → M' y.toNat = M y.toNat) (hc : Ck c M M') :
    Hb E gc W G p c h0 h1 D ks fs M' va vl := by
  have cw1 := h.cx.bs.cw1; have ln := h.len
  have z : ∀ {y : UInt64}, ¬ Zb keys c y → ¬ CcW fs y → M' y.toNat = M y.toNat := fun n hc => hM _ hc (fun q => n (.inr (.inl ⟨by unfold Rg at q; omega, by unfold Rg at q; omega⟩))) fun q => n (.inr (.inl ⟨by unfold Rg at q; omega, by unfold Rg at q; omega⟩))
  exact h.putM hi (fun g cg => (h.rm.mks g).sameU h.rm.bm.sep.ok cg (fun y hy => z (fun q => h.nb y q hy) (h.cx.g.w y (h.rm.bm.w y hy)).2.1) fun y hy => z (fun q => h.vb g y q ((h.rm.mks g).mks.fst hy)) (h.fc g y ((h.rm.mks g).mks.fst hy)))
    h.rm.lo h.rm.al h.rm.va_ (fun y h1 h2 h3 _ _ => hM y h1 h2 h3) hc

/-- The special is there to be read. -/
theorem Hb.acc (h : Hb E gc W G p c h0 h1 D ks fs M va vl) (hk : k ∈ keys) (o : Solo ks k ix) :
    Bk E gc W G p (c.lk ks k sg ix (c.vl M ix)) fs M ∧ Pre (c.lk ks k sg ix (c.vl M ix)) M ∧ Cnt (c.lk ks k sg ix (c.vl M ix)) M ∧ Ent (c.lk ks k sg ix (c.vl M ix)) M :=
  ⟨h.cx.bs.bkv h.cx.g h.cx.co hk h.len, h.st.ent h.cx.bs hk h.len h.al o⟩

theorem fns1 (H : Fns P) (hb : BFns P) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2) (b : Bp) :
    (∀ g S, sumOf [(gvRefFill, refVS)] g = some S → SumOk E P gc (Lb E gc W G p b) g S) ∧ ∀ g S, sumOf [(gvSetC, setCVS)] g = some S → SumOk E P gc (Lb E gc W G p b) g S := by
  have b1 : ∀ {g f}, (g, f) ∈ Bind.all → P.fn g = some f := fun h => hb _ h
  have c1 : ∀ {g f}, (g, f) ∈ Catch.all → P.fn g = some f := fun h => hc _ h
  have f1 : ∀ {g f}, (g, f) ∈ Co.all → P.fn g = some f := fun h => H _ h
  have e1 : P.fn extCap = some extCapF := b1 (by simp [Bind.all])
  have e2 : P.fn cacheSlot = some cacheSlotF := b1 (by simp [Bind.all])
  have L := lookup_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) (b := b) (ll_ok (b1 (by simp [Bind.all])) e1 e2 (b1 (by simp [Bind.all])) (b1 (by simp [Bind.all])) (c1 (by simp [Catch.all])) (c1 (by simp [Catch.all]))) (c1 (by simp [Catch.all]))
  have D := dynbV_ok (cacheSlot_ok e1 e2) L (f1 (by simp [Co.all]))
  exact ⟨one (refV_ok D (f1 (by simp [Co.all]))), one (setCV_ok (setV_ok D (f1 (by simp [Co.all]))) (f1 (by simp [Co.all])))⟩

theorem acc_holds (h : Hb E gc W G p c h0 h1 D ks A.sb.fs A.s.mem va vl) (o : Solo ks k ix) {x : Nat → UInt64} (kk : k ∈ keys) :
    ∀ q ∈ accK k, q.holds (Λv (Lb E gc W G p (c.lk ks k sg ix (c.vl A.s.mem ix))) A.sb x A.s.mem) E gc A.sb.fs := by
  obtain ⟨a1, a2, a3, a4⟩ := h.acc (sg := sg) kk o
  obtain ⟨g1, g2, g3⟩ := h.cx.g.armed
  have m0 : ((Λv (Lb E gc W G p (c.lk ks k sg ix (c.vl A.s.mem ix))) A.sb x A.s.mem).m 0).2 = A.s.mem := rfl
  have e51 : ((Λv (Lb E gc W G p (c.lk ks k sg ix (c.vl A.s.mem ix))) A.sb x A.s.mem).x 51) = (A.sb.fs, fun _ => 0) := rfl
  simp only [accK, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, T.mm, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, e51, m0]
  exact ⟨g1, g2, h.cx.co.self.rd, by rw [h.cx.co.self.eq]; exact ne0 (by have := h.cx.co.lo; omega), rfl, a1, a2, a3, a4⟩

theorem kb_in : kb ∈ keys := by decide +kernel

theorem popS_ok (H : Fns P) (hb : BFns P) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2) (b : Bp) : SumOk E P gc (Lb E gc W G p b) barrierPop popS :=
  SumOk.of_run (hc (barrierPop, barrierPopF) (by simp [Catch.all])) (fns1 H hb hc b).2 (h := []) (m := 1) (fuel := 3000) (or := [false, true]) (S := popS) (by kernel_rfl)

/-- What the index put in the cache changes, and the value put in the entry. -/
theorem Hb.touchC (h : Hb E gc W G p c h0 h1 D ks fs M va vl) (hk : k ∈ keys) {v u : UInt64} {y : UInt64} (n1 : ¬ Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y) :
    writeN M' (shrW (c.lk ks k sg ix v).ca 1) u 2 y.toNat = M' y.toNat := by
  obtain ⟨a, b⟩ := Bc.lk_ca (ks := ks) (sg := sg) (ix := ix) (v := v) h.cx.bs hk
  have x2 := h.cx.bs.ex2; have cw2 := h.cx.bs.cw2; have y1 := toNat_lt64 y
  refine writeN_other _ _ _ _ _ ?_
  unfold Rg at n1; rw [UInt64.toNat_sub, a]; omega
theorem Hb.touchV (h : Hb E gc W G p c h0 h1 D ks fs M va vl) (o : Solo ks k ix) {v w : UInt64} {y : UInt64} (n2 : ¬ Rg (c.ex.toNat / 2 + 16 * ix + 8) 8 y) :
    writeN M' (shrW (c.lk ks k sg ix v).va 1) w 8 y.toNat = M' y.toNat := by
  have x2 := h.cx.bs.ex2; have l := h.lt o; have y1 := toNat_lt64 y
  have e' : (UInt64.ofNat (c.ex.toNat / 2 + 16 * ix + 8)).toNat = c.ex.toNat / 2 + 16 * ix + 8 := ofN (by omega)
  rw [Bc.lk_va (ks := ks) (k := k) (sg := sg) (v := v) h.cx.bs l]
  refine writeN_other _ _ _ _ _ ?_
  unfold Rg at n2; rw [UInt64.toNat_sub, e']; omega

/-- The bytes of the stack's cache and values are its. -/
theorem Hb.zc (h : Hb E gc W G p c h0 h1 D ks fs M va vl) (o : Solo ks k ix) {y : UInt64} (hy : ¬ Zh c h0 h1 y) :
    ¬ Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y ∧ ¬ Rg (c.ex.toNat / 2 + 16 * ix + 8) 8 y ∧ ¬ (h0 ≤ y.toNat ∧ y.toNat < h1) := by
  have cw1 := h.cx.bs.cw1; have ln := h.lt o
  exact ⟨fun q => hy (.inl (.inr (.inl ⟨by unfold Rg at q; omega, by unfold Rg at q; omega⟩))), fun q => hy (.inl (.inr (.inl ⟨by unfold Rg at q; omega, by unfold Rg at q; omega⟩))), fun q => hy (.inr q)⟩

theorem Hb.zb (h : Hb E gc W G p c h0 h1 D ks fs M va vl) (o : Solo ks k ix) {y : UInt64} (hy : ¬ Zb keys c y) :
    ¬ Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y ∧ ¬ Rg (c.ex.toNat / 2 + 16 * ix + 8) 8 y := by
  have cw1 := h.cx.bs.cw1; have ln := h.lt o
  exact ⟨fun q => hy (.inr (.inl ⟨by unfold Rg at q; omega, by unfold Rg at q; omega⟩)), fun q => hy (.inr (.inl ⟨by unfold Rg at q; omega, by unfold Rg at q; omega⟩))⟩

/-- The cache's bytes are none of an entry's. -/
theorem Hb.nv (h : Hb E gc W G p c h0 h1 D ks fs M va vl) (o : Solo ks k ix) {y : UInt64} (hy : Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y) : ¬ Rg (c.ex.toNat / 2 + 16 * ix + 8) 8 y := fun q => by
  have cw1 := h.cx.bs.cw1; have ln := h.lt o
  unfold Rg at q hy; omega
theorem Hb.cz (h : Hb E gc W G p c h0 h1 D ks fs M va vl) {y : UInt64} (hy : Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y) : Zb keys c y := .inr (.inl ⟨by unfold Rg at hy; omega, by unfold Rg at hy; omega⟩)
/-- The cache as it was, or with the index of an entry. -/
theorem Hb.ck0 (h : Hb E gc W G p c h0 h1 D ks fs M va vl) (hM : ∀ y : UInt64, ¬ CcW fs y → Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y → M' y.toNat = M y.toNat) : Ck c M M' :=
  .same h.cx.bs fun y hy => hM y (h.cx.g.w y (Entry.BsF.zw h.cx.bs (h.cz hy))).2.1 hy
theorem Hb.ck1 (h : Hb E gc W G p c h0 h1 D ks fs M va vl) (_ : k ∈ keys) (o : Solo ks k ix) {v : UInt64}
    (hM : ∀ y : UInt64, ¬ CcW fs y → Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y → M' y.toNat = writeN M (shrW (c.lk ks k sg ix v).ca 1) (UInt64.ofNat (ix + 1)) 2 y.toNat) : Ck c M M' :=
  .wr h.cx.bs (h.lt o) fun y hy => hM y (h.cx.g.w y (Entry.BsF.zw h.cx.bs (h.cz hy))).2.1 hy

/-- A cons made: `M'` is `M` with its two words but for the bitmaps, where its marks are. -/
theorem Hb.cons (h : Hb E gc W G p c h0 h1 D ks fs M va vl) (hi : ix < ks.length) (lt : va.toNat < vl.toNat) {x y : UInt64}
    (m2 : (∀ q : UInt64, ¬ G.bm.In q.toNat → M' q.toNat = Mvmproof.write64 (Mvmproof.write64 M va x) (va + 8) y q.toNat) ∧ (gc = true → Gcp.Mkd G.bm D p.ob M' (va.toNat + 16) h1)) :
    Hb E gc W G p c h0 h1 D ks fs M' (va + 16) vl := by
  have lo := h.rm.lo; have hi' := h.rm.hi; have vl_ := h.rm.vl_; have al := h.rm.al
  have e : (va + 16).toNat = va.toNat + 16 := nt_add (by show _ + 16 < _; omega)
  refine h.putM hi (fun g _ => by rw [e]; exact m2.2 g) (by omega) (by omega) (by omega) (fun q _ _ _ h4 h5 => (m2.1 q h5).trans ((cons_mem h.rm.va_).2.2 q fun r => h4 (by unfold Rg at r; omega)))
    (h.ck0 fun q _ hq => (m2.1 q (h.nb q (h.cz hq))).trans ((cons_mem h.rm.va_).2.2 q fun r => h.dis q (by unfold Rg at r; omega) (by unfold Rg at r; omega) (h.cz hq)))

theorem un_ne (b : Bp) : b.un ≠ 195932341 := by
  unfold Bp.un; split
  · decide
  · assumption

/-- The memories of the two stretches. -/
theorem mm0 {b : Bp} {sb : Bases} {x : Nat → UInt64} : (T.wr (.mem 0) (.shr (.x 33) 1) (.x 38) 2).mm (Λv (Lb E gc W G p b) sb x M) = writeN M (shrW b.ca 1) (UInt64.ofNat (b.ix + 1)) 2 := rfl
theorem mm1 {b : Bp} {sb : Bases} {x : Nat → UInt64} : (T.wr (.wr (.mem 0) (.shr (.x 33) 1) (.x 38) 2) (.shr (.x 37) 1) (.x 16) 8).mm (Λv (Lb E gc W G p b) sb x M) =
    writeN (writeN M (shrW b.ca 1) (UInt64.ofNat (b.ix + 1)) 2) (shrW b.va 1) (x 16) 8 := rfl

theorem x40 {b : Bp} {sb : Bases} {x : Nat → UInt64} : (T.x 40).w (Λv (Lb E gc W G p b) sb x M) = b.un := rfl

/-- Values for the first two variables, the rest `r`'s. -/
theorem pick2 (x u : UInt64) (r : Nat → UInt64) : ∃ f : Nat → UInt64, f 0 = x ∧ f 1 = u ∧ ∀ i, 2 ≤ i → f i = r i :=
  ⟨fun i => if i = 0 then x else if i = 1 then u else r i, rfl, rfl, fun i h => by dsimp only; rw [if_neg (by omega), if_neg (by omega)]⟩
theorem xv {b : Bp} {sb : Bases} {x : Nat → UInt64} {i : Nat} (h : i < 19) : ((Λv (Lb E gc W G p b) sb x M).x i).1 = x i := if_pos h

/-- **`%hc-frame-push`, up to its heap check.** -/
theorem push_a (H : Fns P) (hb : BFns P) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2) (h : Hb E gc W G p c h0 h1 D ks A.sb.fs A.s.mem va vl) (o : Solo ks kb ix) (s0 : A.stack = [])
    (hz : 2100 ≤ z) {x : UInt64} (r0 : K 0 = false ∧ A.s.reg 0 = x) (k17 : K 17 = false ∧ A.s.reg 17 = va) (k18 : K 18 = false ∧ A.s.reg 18 = vl) (k19 : K 19 = false ∧ A.s.reg 19 = nilWord)
    (na : readZ A.s.mem (A.sb.fs + nargsA) 4 = 1) :
    ∃ A1 K1 u, A1.stack = [] ∧ Fits framePushF.n 0 z ∧ A1.slot 0 = some x ∧ A1.slot 1 = some u ∧ u ≠ 195932341 ∧ Entry.Same A A1 ∧ (K1 4 = false ∧ A1.s.reg 4 = x) ∧ K1 16 = false ∧ (K1 17 = false ∧ A1.s.reg 17 = va) ∧ (K1 18 = false ∧ A1.s.reg 18 = vl) ∧
      (K1 19 = false ∧ A1.s.reg 19 = nilWord) ∧ Hb E gc W G p c h0 h1 D ks A.sb.fs A1.s.mem va vl ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → ¬ Zb keys c y → A1.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc framePush 64 z A1 K1 R → Runs E P gc framePush 0 z A K R := by
  have hF : P.fn framePush = some framePushF := hc (framePush, framePushF) (by simp [Catch.all])
  let b := c.lk ks kb (fun _ => 0) ix (c.vl A.s.mem ix)
  obtain ⟨q1, q2, q3, q4, q5⟩ := fp0_
  obtain ⟨A1, K1, R1, f1, r1⟩ := seg_goes (z := z) (gc := gc) (E := E) (Λ := Lb E gc W G p b) (ρ := Λv (Lb E gc W G p b) A.sb A.s.reg A.s.mem) hF (fns1 H hb hc b).1 Λv.ok h.cx.cc
    (Rep1.enter (F := framePushF) (m := 1) (by decide) s0 (fun i hi => by
      rcases hi with hi | rfl | rfl
      · obtain rfl : i = 0 := by omega
        exact ⟨r0.1, rfl⟩
      · exact ⟨k17.1, rfl⟩
      · exact ⟨k18.1, rfl⟩) k19.1 k19.2 (k := 1) na fun _ _ => rfl) (r := fp0) (pc := 0) (fuel := 200) (or := [false, true]) (by kernel_rfl)
    (by rw [q3]; omega) (by rw [q2]; exact acc_holds h o kb_in)
  rw [q1] at r1
  have m1 : ∀ y : UInt64, ¬ CcW A.sb.fs y → A1.s.mem y.toNat = writeN A.s.mem (shrW b.ca 1) (UInt64.ofNat (b.ix + 1)) 2 y.toNat := fun y hy => (R1.m y hy).trans (by rw [q5, mm0])
  have hB1 : Hb E gc W G p c h0 h1 D ks A.sb.fs A1.s.mem va vl := h.put o.1 (fun y y1 y2 _ => (m1 y y1).trans (h.touchC kb_in y2)) (h.ck1 kb_in o fun y y1 _ => m1 y y1)
  have st1 : A1.stack = [] := List.length_eq_zero_iff.mp R1.st.len
  have b4 := R1.r 4 (.x 0) rfl; have b16 := R1.r 16 (.x 40) rfl; have b17 := R1.r 17 (.x 17) rfl; have b18 := R1.r 18 (.x 18) rfl; have b19 := R1.r 19 _ rfl
  have s1 := R1.sl 1 (.x 40) rfl; have s0' := R1.sl 0 (.x 0) rfl
  exact ⟨A1, K1, b.un, st1, by rw [st1] at f1; exact f1, s0'.trans (congrArg some r0.2), by rw [s1, x40], un_ne b, ⟨R1.sb, R1.w, R1.up, R1.hd, R1.hd0⟩, ⟨b4.1, b4.2.trans r0.2⟩, b16.1, ⟨b17.1, b17.2.trans k17.2⟩, ⟨b18.1, b18.2.trans k18.2⟩, b19, hB1,
    fun y y1 y2 => (m1 y y1).trans (h.touchC kb_in (h.zb o y2).1), r1⟩

/-- **From the check on**, there being room. -/
theorem push_b (H : Fns P) (hb : BFns P) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2) (h : Hb E gc W G p c h0 h1 D ks A.sb.fs A.s.mem va vl) (o : Solo ks kb ix) (st1 : A.stack = []) (hd : A.hd = A.hd0)
    (hz : 2100 ≤ z) (f1 : Fits framePushF.n 0 z) (lt : va.toNat < vl.toNat) {x u : UInt64} (s0 : A.slot 0 = some x) (s1 : A.slot 1 = some u) (k4 : K 4 = false ∧ (gc = true → Gcp.Nf G.bm (A.s.reg 4))) (k16 : K 16 = false)
    (k17 : K 17 = false ∧ A.s.reg 17 = va) (k18 : K 18 = false ∧ A.s.reg 18 = vl) (k19 : K 19 = false ∧ A.s.reg 19 = nilWord) :
    ∃ s1 K1, Runs E P gc framePush 65 z A K (.ret s1 K1 A.sb A.w) ∧ (K1 16 = false ∧ s1.reg 16 = u) ∧ (K1 17 = false ∧ s1.reg 17 = va + 16) ∧ (K1 18 = false ∧ s1.reg 18 = vl) ∧
      (K1 19 = false ∧ s1.reg 19 = nilWord) ∧ Hb E gc W G p c h0 h1 D ks A.sb.fs s1.mem (va + 16) vl ∧ ∀ y : UInt64, ¬ CcW A.sb.fs y → ¬ Zb keys c y → ¬ Rg va.toNat 16 y → ¬ G.bm.In y.toNat → s1.mem y.toNat = A.s.mem y.toNat := by
  have hF : P.fn framePush = some framePushF := hc (framePush, framePushF) (by simp [Catch.all])
  obtain ⟨A2, K2, st2, sl2, sm2, m2, c16, c17, kp, r2⟩ := cons_op (d := 16) (a := 4) (b := 16) (pc := 65) (A := A) (K := K) h.cx.g.w h.rm lt hF (by rw [st1]; exact f1) rfl (by decide) k17 k4.1 k16 k4.2
  have hB2 := h.cons o.1 lt ⟨m2.1, fun g => (m2.2 g).1⟩
  have m2' := (cons_mem (M := A.s.mem) (x := A.s.reg 4) (y := A.s.reg 16) h.rm.va_).2.2
  have fs2 : A2.sb = A.sb := sm2.sb
  have c18 := kp 18 (by decide) (by decide) (by decide) k18.1
  have c19 := kp 19 (by decide) (by decide) (by decide) k19.1
  let b' := c.lk ks kb (fun _ => 0) ix (c.vl A2.s.mem ix)
  obtain ⟨x2, X0, X1, X2⟩ := pick2 x u A2.s.reg
  obtain ⟨p1, p2, p3, p4, p5⟩ := fp1_
  have hB2' : Hb E gc W G p c h0 h1 D ks A2.sb.fs A2.s.mem (va + 16) vl := by rw [fs2]; exact hB2
  obtain ⟨A3, K3, R3, f3, r3⟩ := seg_goes (z := z) (gc := gc) (E := E) (Λ := Lb E gc W G p b') (ρ := Λv (Lb E gc W G p b') A2.sb x2 A2.s.mem) hF (fns1 H hb hc b').2 Λv.ok hB2'.cx.cc
    (Rep1.mid (F := framePushF) (l := [(16, .x 16)]) (k := 2) (st2.trans st1) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨c16.1, ((xv (by decide)).trans (X2 16 (by decide))).symm⟩)
      ⟨⟨c17.1, ((xv (by decide)).trans (X2 17 (by decide))).symm⟩, ⟨c18.1, ((xv (by decide)).trans (X2 18 (by decide))).symm⟩, c19.1, c19.2.trans k19.2⟩ (fun i hi => by
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · rw [sl2, s0, xv (by decide), X0]
        · rw [sl2, s1]; rw [xv (by decide), X1]) fun _ _ => rfl) (r := fp1) (pc := 66) (fuel := 200) (or := [false, true]) (by kernel_rfl)
    (by rw [p3]; omega) (by rw [p2]; exact acc_holds hB2' o kb_in)
  rw [p1] at r3
  have m3 : ∀ y : UInt64, ¬ CcW A.sb.fs y → A3.s.mem y.toNat = writeN (writeN A2.s.mem (shrW b'.ca 1) (UInt64.ofNat (b'.ix + 1)) 2) (shrW b'.va 1) (A2.s.reg 16) 8 y.toNat := fun y hy => (R3.m y (by rw [fs2]; exact hy)).trans (by rw [p5, mm1, X2 16 (by decide)])
  have m3' : ∀ y : UInt64, ¬ CcW A.sb.fs y → ¬ Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y → ¬ Rg (c.ex.toNat / 2 + 16 * ix + 8) 8 y → A3.s.mem y.toNat = A2.s.mem y.toNat := fun y y1 y2 y3 =>
    (m3 y y1).trans ((h.touchV o y3).trans (h.touchC kb_in y2))
  have sb3 : A3.sb = A.sb := R3.sb.trans fs2
  have w3 : A3.w = A.w := R3.w.trans sm2.w
  have e16 := R3.r 16 _ rfl; have e17 := R3.r 17 _ rfl; have e18 := R3.r 18 _ rfl
  refine ⟨A3.s, K3, ?_, ⟨e16.1, e16.2.trans ((xv (by decide)).trans X1)⟩, ⟨e17.1, e17.2.trans ((xv (by decide)).trans ((X2 17 (by decide)).trans c17.2))⟩, ⟨e18.1, e18.2.trans ((xv (by decide)).trans ((X2 18 (by decide)).trans (c18.2.trans k18.2)))⟩, R3.r 19 _ rfl,
    hB2.put o.1 (fun y y1 y2 y3 => m3' y y1 y2 y3) (hB2.ck1 kb_in o fun y y1 y2 => (m3 y y1).trans (h.touchV o (h.nv o y2))), fun y y1 y2 y3 y4 => ?_⟩
  · rw [← sb3, ← w3]
    exact r2 _ (r3 _ (.ret hF f3 rfl (by rw [R3.hd, R3.hd0, sm2.hd, sm2.hd0]; exact hd)))
  · obtain ⟨z1, z2⟩ := h.zb o y2
    exact (m3' y y1 z1 z2).trans ((m2.1 y y4).trans (m2' y y3))
end
end Mvmproof.Co.Catch
