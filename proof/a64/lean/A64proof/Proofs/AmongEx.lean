import A64proof.Proofs.AmongX
import A64proof.Proofs.TourExColl

/-!
# What a run among others asks can be had

* `okX'`, `vis0`: at the call of `TourEx.lean` the way leaves alone all that the program takes to be left alone (`Vis`), besides what the others need; and the others write none of it.  `gb0`: nor do they during the collection.
* `alone`: **a whole run of which all is so** (`Asks`, `Pth.Alone`): the first thread goes from the collector's first word to word 1278, calls, and makes the first step of the way; from then on the second one runs.  Of a run that comes back from a collection there is no instance: what is asked there is shown moment by moment (here, and in `TourEx.lean` and `TourExColl.lean`).
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoAm
open DemoSt (env s1 readyS1 TR trC at_n)
attribute [local instance] Gcr.anyLoc

/-! ## At the call -/

/-- What the way leaves alone. -/
def E' (y : Nat) : Prop := L.wE 0 y ∨ ∃ x : UInt64, Vis env 0x40080000 x ∧ x.toNat = y
/-- Where what the program sees is. -/
def VL : List (Nat × Nat) := (0x40080000, env.hi) :: TR.take 7
theorem inV {x : UInt64} (h : Vis env 0x40080000 x) : ∃ r ∈ VL, r.1 ≤ x.toNat ∧ x.toNat < r.2 := by
  rcases h with h | h | h | h
  · exact ⟨_, List.mem_cons_self, h⟩
  · obtain ⟨r, a, b⟩ := trC h; exact ⟨r, List.mem_cons_of_mem _ ((by decide : ∀ r ∈ TR.take 5, r ∈ TR.take 7) r a), b⟩
  · exact ⟨(0x10000180, 0x10000198), by decide +kernel, at_n h (by decide +kernel)⟩
  · exact ⟨(0x10010000, 0x10010FF8), by decide +kernel, at_n h (by decide +kernel)⟩
theorem inE' {y : Nat} (h : E' y) : ∃ r ∈ EL.map L.iv ++ VL, r.1 ≤ y ∧ y < r.2 := by
  rcases h with h | ⟨x, h, rfl⟩
  · obtain ⟨r, a, b⟩ := inE h; exact ⟨r, List.mem_append_left _ a, b⟩
  · obtain ⟨r, a, b⟩ := inV h; exact ⟨r, List.mem_append_right _ a, b⟩
/-- The call. -/
def X' : Cll := ⟨C, L.wS 0, E'⟩
theorem un' : ∀ i, i < 28 → ∀ j : Nat, j < 8 → ¬ E' (C.ea i + j.toUInt64).toNat := fun i hi _ hj => off_of inE' ((by decide +kernel : ∀ i, i < 28 → farw (EL.map L.iv ++ VL) (C.ea i) = true) i hi) hj
theorem okX' : X'.Ok L where
  code := okX.code
  base := okX.base
  da := okX.da
  tp := okX.tp
  cb := okX.cb
  cpu := okX.cpu
  rb := okX.rb
  a := okX.a
  lt := okX.lt
  lo := okX.lo
  hi := okX.hi
  top := okX.top
  kk := okX.kk
  tk := okX.tk
  fk := okX.fk
  ent := okX.ent
  bak := okX.bak
  i1 := ⟨i1.loc, i1.od, un', i1.ap⟩
  i2 := @Rcx.I2.mk ⟨L.wS 0, E'⟩ C (@Rcx.I2.ln ⟨X.D, X.E⟩ C okX.i2) (@Rcx.I2.ap ⟨X.D, X.E⟩ C okX.i2) (@Rcx.I2.od ⟨X.D, X.E⟩ C okX.i2) (fun i hi _ hj => off_of inE' ((by decide +kernel : ∀ i, i < 2 → farw (EL.map L.iv ++ VL) (C.i2 i) = true) i hi) hj) (@Rcx.I2.sh ⟨X.D, X.E⟩ C okX.i2)
  i4 := @Rcx.I4.mk ⟨L.wS 0, E'⟩ C (@Rcx.I4.loc ⟨X.D, X.E⟩ C okX.i4) (@Rcx.I4.od ⟨X.D, X.E⟩ C okX.i4) (un' 16 (by decide)) (@Rcx.I4.ol ⟨X.D, X.E⟩ C okX.i4) (@Rcx.I4.ap ⟨X.D, X.E⟩ C okX.i4)
  o3 := @Rcx.O3.mk ⟨L.wS 0, E'⟩ C (@Rcx.O3.loc ⟨X.D, X.E⟩ C okX.o3) (@Rcx.O3.f ⟨X.D, X.E⟩ C okX.o3) (@Rcx.O3.od ⟨X.D, X.E⟩ C okX.o3) (@Rcx.O3.sh ⟨X.D, X.E⟩ C okX.o3)
  aps := ⟨fun a ha n y h => ⟨(aps.s a ha n y h).1.imp id .inl, (aps.s a ha n y h).2⟩, aps.d, aps.sh⟩
  ex := okX.ex.imp fun _ => .inl
  od := okX.od
  apk := okX.apk
  apt := okX.apt
  apf := okX.apf
  aps' := okX.aps'
theorem here' : X'.Here (w0.m 0) := ⟨here.pc, here.sp, here.fx, here.fix, here.sn, here.r28, here.r18, here.r30⟩

/-- Two lists of places that have nothing in common. -/
def apl (l l' : List (Nat × Nat)) : Bool := l.all fun r => l'.all fun q => decide (r.2 ≤ q.1 ∨ q.2 ≤ r.1)
theorem apl_ok {l l' : List (Nat × Nat)} (h : apl l l' = true) {y : Nat} (h1 : ∃ r ∈ l, r.1 ≤ y ∧ y < r.2) (h2 : ∃ r ∈ l', r.1 ≤ y ∧ y < r.2) : False := by
  obtain ⟨r, a, b⟩ := h1; obtain ⟨q, c, d⟩ := h2
  have := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h r a) q c); omega
/-- **The way and the others leave alone what the program takes to be left alone.** -/
theorem vis0 {x : UInt64} (h : Vis env (w0.m 0).sp.toNat x) : X'.Kp x.toNat ∧ ¬ L.wS 0 x.toNat := by
  have h : Vis env 0x40080000 x := by rwa [show (w0.m 0).sp.toNat = 0x40080000 by decide +kernel] at h
  have v := inV h
  have nd : ¬ L.wS 0 x.toNat := fun q => apl_ok (by decide +kernel : apl VL DS = true) v (inS q)
  have bw : ∀ {a : UInt64}, farw VL a = true → ¬ Bw a x.toNat := fun {a} f b => by
    obtain ⟨-, h2⟩ := Bool.and_eq_true_iff.mp f
    obtain ⟨r, hr, a, c⟩ := v
    have := of_decide_eq_true (List.all_eq_true.mp h2 r hr); unfold Bw at b; omega
  have wk : ∀ i, Cll.Wk i ↔ (decide (i < 8 ∨ 14 ≤ i)) = true := fun i => by unfold Cll.Wk; exact decide_eq_true_iff.symm
  refine ⟨⟨nd, .inr ⟨x, h, rfl⟩, fun i hi w n => bw ?_, fun i hi w => bw ?_, fun i hi w => bw ?_⟩, nd⟩
  · exact (by decide +kernel : ∀ i, i < 26 → decide (i < 8 ∨ 14 ≤ i) = true → i ≠ 16 → farw VL ((X'.k fun _ => 0).w i) = true) i hi ((wk i).mp w) n
  · exact (by decide +kernel : ∀ i, i < 40 → (i < 10 ∨ 15 ≤ i) → farw VL ((X'.t fun _ => 0).w i) = true) i hi w
  · exact (by decide +kernel : ∀ i, i < 26 → decide (i < 8 ∨ 14 ≤ i) = true → farw VL ((X'.f fun _ => 0).w i) = true) i hi ((wk i).mp w)
theorem gb0 {x : UInt64} (h : Vis env (w0.m 0).sp.toNat x) : gb.E = env ∧ ¬ gb.D x.toNat := by
  have h : Vis env 0x40080000 x := by rwa [show (w0.m 0).sp.toNat = 0x40080000 by decide +kernel] at h
  exact ⟨rfl, fun q => apl_ok (by decide +kernel : apl VL DR = true) (inV h) (inD q)⟩
/-- What is asked when it has waited for all is so of this call, too. -/
theorem rd' : gb.Rd L X' mc.reg m1 := ⟨rd.coll, rd.low, rd.top, rd.al, rd.cfg, rd.r25, rd.rs, rd.ft, rd.aw, rd.oe, rd.os, rd.o5, rd.oF, rd.um, rd.hD, rd.fl, rd.st, rd.rp⟩

/-! ## A whole run -/

/-- The second thread, at a RET with its address in x30. -/
def t1 : A := { mc with pc := 0x4039F8, reg := fun i => if i = 30 then 0x4039F8 else 0 }
def ks (n : Nat) : Nat := if n < 2 then 0 else 1
def is_ (n : Nat) : I := if n = 0 then .b 1279 else if n = 1 then .stpPre 0 1 31 (-240) else .ret 30
def rs : Nat → Ws
  | 0 => ⟨s1.mem, fun i => if i = 0 then mc else t1, fun _ => 0, fun _ => []⟩
  | n + 1 => (rs n).put (ks n) ((exec (is_ n) ((rs n).m (ks n)), (rs n).lg (ks n)), (rs n).v (ks n))
theorem mem1 : (rs 1).mem = s1.mem := rfl
theorem t1_ : ∀ n, (rs n).m 1 = { t1 with mem := (rs n).mem }
  | 0 => rfl
  | n + 1 => by
    by_cases h : n < 2
    · have e : ks n = 0 := ite_eq_left h
      refine (Ws.put_ne (by rw [e]; decide)).1.trans ?_
      rw [t1_ n]; rfl
    · have e : ks n = 1 := ite_eq_right h
      have e2 : is_ n = .ret 30 := by unfold is_; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have : rs (n + 1) = (rs n).put 1 ((exec (.ret 30) ((rs n).m 1), (rs n).lg 1), (rs n).v 1) := by
        have q : rs (n + 1) = (rs n).put (ks n) ((exec (is_ n) ((rs n).m (ks n)), (rs n).lg (ks n)), (rs n).v (ks n)) := rfl
        rw [e, e2] at q; exact q
      rw [this, Ws.put_eq.1, t1_ n]; rfl
theorem mem2 {n : Nat} (h : 2 ≤ n) : (rs (n + 1)).mem = (rs n).mem := by
  have e : ks n = 1 := ite_eq_right (by omega)
  have e2 : is_ n = .ret 30 := by unfold is_; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  show (exec (is_ n) ((rs n).m (ks n))).mem = _
  rw [e, e2]; rfl
theorem mem2' : ∀ n, 2 ≤ n → (rs n).mem = (rs 2).mem
  | 0, h | 1, h => by omega
  | n + 2, h => by
    by_cases c : n = 0
    · subst c; rfl
    · exact (mem2 (by omega)).trans (mem2' (n + 1) (by omega))
theorem ins_ (n : Nat) : insAt L.code L.base ((rs n).m (ks n)) = some (is_ n) := by
  match n with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | n + 2 =>
    have e : ks (n + 2) = 1 := ite_eq_right (by omega)
    have e2 : is_ (n + 2) = .ret 30 := by unfold is_; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [e, e2, t1_]
    show insAt L.code L.base t1 = _
    decide +kernel
/-- **Each step is one of the machine's.** -/
theorem own_ {κ : Nat → Ans} (n : Nat) : (rs n).Own κ L (ks n) (rs (n + 1)) :=
  ⟨_, .other (stepK_m (mstep_ins (ins_ n))) fun i h => by
    rw [ins_ n] at h; cases h
    unfold is_; split
    · rfl
    · split <;> rfl, rfl⟩

/-- What the threads are about to do. -/
def Zr : Su := ⟨fun w k => if k = 0 ∧ (w.m 0).pc = P1 0x400400 then .call X' else .on, fun _ => gb⟩
theorem flag_ (n : Nat) : read64 (rs n).mem (L.ad (.sh 0)) = 0 := by
  match n with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | n + 2 => rw [mem2' _ (by omega)]; decide +kernel
section
variable {κ : Nat → Ans} {x y : Tst} {n : Nat}
theorem free_ (T : Tour L 0 κ x (rs n)) : x.s.flag = none := by
  refine (Tk.fv0 fun k h => ?_).mpr (T.all.flag.symm.trans (flag_ n))
  by_cases c : k < 16
  · exact c
  · have := (T.inv.hold k).mpr h
    rw [T.inv.far k (by omega)] at this; cases this
theorem calm_ (T : Tour L 0 κ x (rs n)) {k : Nat} (a : Stw.Act) : Stw.Calm x.s k a := fun h => absurd (free_ T) h.1
theorem stay {M : Nat → UInt8} {i : Nat} : L.Prg i M M := fun _ _ _ _ _ => rfl

/-- Before its second step it is in the program, or at the beginning of the way. -/
theorem not_look {X : Cll} {m0 : A} (e : X = X' ∧ m0 = (rs 1).m 0) (T : Tour L 0 κ x (rs 1)) : x.p ≠ .look X m0 := fun h => by
  have q := T.at_; rw [h] at q
  obtain ⟨-, -, f, -⟩ := q
  obtain ⟨rfl, rfl⟩ := e
  exact absurd f (by rw [mem1]; decide +kernel)
/-- So it is of `x`. -/
def J (n : Nat) (x : Tst) : Prop := x.p = .prog ∨ (n = 1 ∧ ∃ l, x.p = .p1 X' ((rs 1).m 0) l)
theorem J.nx (h : J n x) (hn : n < 2) (N : Nx Zr 0 x (rs n) y (rs n)) (T : Tour L 0 κ y (rs n)) : J n y := by
  rcases N.p with ⟨e, -⟩ | ⟨-, t⟩
  · unfold J; rw [e]; exact h
  · rcases h with h | ⟨rfl, l, h⟩
    · rw [h] at t
      generalize hp : y.p = p at t; generalize y.H = H at t; generalize x.H = H' at t
      cases t with
      | call q =>
        have q : (if (0 : Nat) = 0 ∧ ((rs n).m 0).pc = P1 0x400400 then What.call X' else .on) = .call _ := q
        split at q
        · rename_i c
          cases q
          have : n = 1 := by
            have : n = 0 ∨ n = 1 := by omega
            rcases this with rfl | rfl
            · exact absurd c.2 (by decide +kernel)
            · rfl
          subst this
          exact .inr ⟨rfl, _, hp⟩
        · cases q
    · rw [h] at t
      generalize hp : y.p = p at t; generalize y.H = H at t; generalize x.H = H' at t
      cases t with | look => exact absurd hp (not_look ⟨rfl, rfl⟩ T)
theorem J.tns (h : J n x) (hn : n < 2) (T : Tns L 0 κ Zr 0 (rs n) (rs (n + 1)) x y) : J n y := by
  induction T with
  | nil => exact h
  | cons _ N B _ ih => exact ih (h.nx hn N B)
def xs : Tst := x0
theorem startT : Tour L 0 κ xs (rs 0) where
  reach := reach0
  all := all_of wd0
  at_ := ⟨rfl, .inl ⟨_, rfl⟩⟩
  rest := tour0.rest (κ := κ)
  tal _ := ⟨by decide +kernel, 0, by decide +kernel⟩
  hist _ h := by cases h
theorem J.rea (hx : Rea L 0 κ Zr rs ks xs n x) : n < 2 → J n x := by
  induction hx with
  | start => exact fun _ => .inl rfl
  | @turn n x y _ N T ih =>
    intro hn
    have e : ks n = 0 := ite_eq_left hn
    rw [e] at N; exact (ih hn).nx hn N T
  | @go n x y _ N T _ ih =>
    intro hn
    obtain rfl : n = 0 := by omega
    rcases ih (by decide) with h | ⟨h, -⟩
    · rcases N.p with ⟨e, -⟩ | ⟨-, t⟩
      · exact .inl (e.trans h)
      · rw [h] at t
        generalize y.p = p at t; generalize y.H = H at t; generalize x.H = H' at t
        cases t with | call q => exact absurd q (by
          show (if (0 : Nat) = 0 ∧ ((rs 0).m 0).pc = P1 0x400400 then What.call X' else .on) ≠ _
          rw [ite_eq_right (by decide +kernel)]; nofun)
    · cases h

/-- **What is asked of each step holds.** -/
theorem asks_ (n : Nat) (x : Tst) (hx : Rea L 0 κ Zr rs ks xs n x) (T : Tour L 0 κ x (rs n)) : Asks L 0 Zr x (rs n) (ks n) (rs (n + 1)) := by
  have no : ∀ {k C}, Zr.act (rs n) k ≠ .enter C ∧ Zr.act (rs n) k ≠ .leave C ∧ Zr.act (rs n) k ≠ .look C := fun {k C} => by
    show (ite _ _ _) ≠ _ ∧ (ite _ _ _) ≠ _ ∧ (ite _ _ _) ≠ _
    split <;> exact ⟨nofun, nofun, nofun⟩
  by_cases h : n < 2
  · have e : ks n = 0 := ite_eq_left h
    have j := J.rea hx h
    rw [e]
    refine ⟨calm_ T, fun its _ _ q => ?_, fun _ _ _ _ q => absurd q no.1, fun _ _ _ _ q => absurd q no.2.1, fun _ _ _ _ q => absurd q no.2.2, fun its g X hr q => ?_, fun X m0 ρ _ hp => ?_⟩
    · have hn : n = 0 := by
        rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
        · rfl
        · exact absurd q (by
            show (if (0 : Nat) = 0 ∧ ((rs 1).m 0).pc = P1 0x400400 then What.call X' else .on) ≠ _
            rw [ite_eq_left (by decide +kernel)]; nofun)
      subst hn
      have z : x.μ 0 = 0 := by have q := T.at_; rw [its rfl] at q; exact q.1
      exact ⟨stay, ⟨0, by rw [z]; exact .same fun _ _ => rfl, fun _ => rfl⟩, fun q => absurd rfl q⟩
    · have q : (if (0 : Nat) = 0 ∧ ((rs n).m 0).pc = P1 0x400400 then What.call X' else .on) = .call X := q
      split at q
      case isFalse => cases q
      rename_i c
      cases q
      have hn : n = 1 := by
        rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
        · exact absurd c.2 (by decide +kernel)
        · rfl
      subst hn
      refine ⟨rfl, ?_, okX', ?_⟩
      · have i := T.all.is 0 (by decide)
        rw [hr] at i
        obtain ⟨a, b, -⟩ := i
        have b : read64 (rs 1).mem (L.ad (.st 0)) = _ := b
        rw [mem1, show read64 s1.mem (L.ad (.st 0)) = 3 by decide +kernel] at b
        rcases a with a | a | a
        · exact a
        · rw [a] at b; exact absurd b (by decide)
        · rw [a] at b; exact absurd b (by decide)
      · have e : (rs 1).m 0 = w0.m 0 := by
          show ({ mc with pc := mc.pc + UInt64.ofInt (4 * 1279) } : A) = { mc with pc := UInt64.ofNat (C.A + 4 * 1278) }
          rw [show mc.pc + UInt64.ofInt (4 * 1279) = UInt64.ofNat (C.A + 4 * 1278) by decide +kernel]
        rw [e]; exact here'
    · rcases j with j | ⟨-, l, j⟩ <;> rw [hp] at j <;> cases j
  · have e : ks n = 1 := ite_eq_right h
    have m := mem2 (n := n) (by omega)
    rw [e]
    refine ⟨calm_ T, fun _ g hr q => ⟨fun _ _ _ _ _ => by rw [m], ⟨x.μ 1, .same fun _ _ => by rw [m], fun c => ?_⟩, fun _ _ _ => by rw [m]⟩, fun _ _ _ _ q => absurd q no.1, fun _ _ _ _ q => absurd q no.2.1, fun _ _ _ _ q => absurd q no.2.2, fun _ _ X _ q => ?_, fun _ _ _ q => by cases q⟩
    · exact T.rest.z 1 (by decide) (by decide) (.inr (c.resolve_left (by decide)))
    · have q : (if (1 : Nat) = 0 ∧ ((rs n).m 0).pc = P1 0x400400 then What.call X' else .on) = .call X := q
      rw [ite_eq_right (fun c => absurd c.1 (by decide))] at q; cases q

/-- The code without the collector's way in. -/
def code' : List UInt32 := blanks L.code [256, 256 + 1279]
/-- No trap that is one step is there. -/
theorem no_tp {pc : UInt64} {out : Bool} (h : pc = 0x400400 ∨ pc = P1 0x400400) : ¬ Tp code' L.base pc out := fun ⟨i, e, t⟩ => by
  have q : i = 256 ∨ i = 1535 := by
    have a1 : (0x400400 : UInt64).toNat = 0x400000 + 4 * 256 := rfl
    have a2 : (P1 0x400400).toNat = 0x400000 + 4 * 1535 := by decide +kernel
    have b : L.base = 0x400000 := rfl
    rcases h with rfl | rfl <;> omega
  exact (by decide +kernel : ∀ out, ∀ i ∈ [256, 1535], ¬ trapT out <+: code'.drop i) out i (by rcases q with rfl | rfl <;> decide) t
theorem pcs {n : Nat} (h : n < 2) : ((rs n).m 0).pc = 0x400400 ∨ ((rs n).m 0).pc = P1 0x400400 := by
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · exact .inl (by decide +kernel)
  · exact .inr (by decide +kernel)
/-- With the collector's way in taken out it is what the program is said to run. -/
theorem cut_ : Cut L.code code' L.base 0x400400 := cut_blank (k := 256) (ks := []) (by decide) (by decide) (by decide +kernel)
/-- What others may write. -/
def Wr : Nat → Nat → Prop := fun _ => L.wS 0
theorem tch0 : tch L.code L.base ((rs 0).m 0) = [] := by decide +kernel
theorem tch1 : tch L.code L.base ((rs 1).m 0) = [(0x4007FF10, 8), (0x4007FF18, 8)] := by decide +kernel

/-- **All that is asked can be had**, of one run. -/
theorem alone (hκ : ∀ j M, (κ j).put M = M) : ∃ P : Pth L 0 κ Zr rs ks, P.X 0 = xs ∧ P.Alone code' Wr env 0x400400 := by
  obtain ⟨P, e⟩ := Tour.path ok hκ nshA startT (fun n => by unfold ks; split <;> decide) own_ asks_
  refine ⟨P, e, ?_⟩
  have lt : ∀ {n}, ks n = 0 → n < 2 := fun {n} h => by unfold ks at h; split at h; assumption; cases h
  have two : ∀ {n}, ks n = 0 → n = 0 ∨ n = 1 := fun h => by have := lt h; omega
  have rj : ∀ n y, ks n = 0 → P.Bt n y → J n y := fun n y k0 bt => by
    have X0 : J 0 (P.X 0) := by rw [e]; exact .inl rfl
    have t := bt.1
    rw [k0] at t
    rcases two k0 with rfl | rfl
    · exact X0.tns (by decide) t
    · refine J.tns ?_ (by decide) t
      have y0 := X0.tns (by decide) (P.tn 0)
      rcases y0 with h | ⟨h, -⟩
      · exact .inl ((P.sp 0).trans h)
      · cases h
  exact {
    env := DemoSt.ok
    tr := by decide +kernel
    off := fun n k0 _ => by
      rcases two k0 with rfl | rfl
      · rw [tch0]; intro _ h; cases h
      · rw [tch1]; intro p hp i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact off_of inS (by decide +kernel) hi
        · exact off_of inS (by decide +kernel) hi
    oth := fun n k0 _ z _ => by rw [mem2 (by unfold ks at k0; split at k0 <;> omega)]
    ex := fun n k0 _ i h => by
      have := ins_ n
      rw [k0, h] at this; cases this
      rcases two k0 with rfl | rfl <;> rfl
    clr := fun n k0 _ => by rcases two k0 with rfl | rfl <;> decide +kernel
    svc := fun n k0 _ h => by rcases two k0 with rfl | rfl <;> exact absurd h (by decide +kernel)
    on := fun n y _ _ _ h => ite_eq_right fun c => h.elim (fun q => absurd (q.symm.trans c.2) (by decide +kernel)) fun q => q.1 c.2
    trap := fun n y out k0 _ _ h => absurd h (no_tp (pcs (lt k0)))
    tvis := fun n y C out _ _ _ q => by
      have q : (if (0 : Nat) = 0 ∧ ((rs n).m 0).pc = P1 0x400400 then What.call X' else .on) = goW C out := q
      unfold goW at q; split at q <;> split at q <;> cases q
    toth := fun n C g k0 _ _ x _ => by rw [mem2 (by unfold ks at k0; split at k0 <;> omega)]
    call := fun n y _ _ _ h => ⟨X', ite_eq_left ⟨rfl, h⟩⟩
    vis := fun n y X k0 _ _ q x hx => by
      have q : (if (0 : Nat) = 0 ∧ ((rs n).m 0).pc = P1 0x400400 then What.call X' else .on) = .call X := q
      split at q
      case isFalse => cases q
      cases q
      rcases two k0 with rfl | rfl <;> exact vis0 hx
    gb := fun n y X m0 ρ k0 bt h => by
      rcases rj n y k0 bt with j | ⟨-, l, j⟩ <;> rw [h] at j <;> cases j }
end
end DemoAm
end A64proof
