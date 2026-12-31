import A64proof.Proofs.AmongEx

/-!
# What a run among others asks where the first thread goes into a safe region, or out of one, can be had

`aloneT`: **a whole run of which all is so** (`Asks`, `Pth.Alone`), one for either trap (`out`): the first thread, in the threads of `WayEx.lean`, is at the trap's first word and makes a step; it is in the trap, and from then on the second one runs.  On the way out both sleep when it begins.
The code is new, and has the two traps, and what `Alone` asks to be there of the collector.  Of a run that has come out of a trap there is no instance here: what it does then is what it did before, and of that `alone` is one.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoTr
open DemoAm (L w0 mc s0 R0 at0 inS DS off_of farw apl apl_ok VL inV wd0 reach0 all0 ok nshA reach_free gb t1)
open DemoSt (env s1)
attribute [local instance] Gcr.anyLoc

/-! ## The code, the traps -/

def code : List UInt32 := trampW :: (List.replicate 1299 0 ++ (safeInT ++ (safeOutT ++ [0xD65F03C0])))
def Lt : Wl := { L with code := code }
theorem okL : Lt.Ok := ⟨ok.sep, ok.ln, ok.rb⟩
/-- Where a trap begins. -/
def io (out : Bool) : Nat := if out then 1385 else 1300
def code' : List UInt32 := blanks code [0, 1279, 1300, 1385]
/-- The code without the collector's way in, and without the first words of the traps. -/
theorem cut_ : Cut Lt.code code' Lt.base 0x400000 := cut_blank (k := 0) (ks := [1300, 1385]) (by decide) (by decide) (by decide +kernel)

/-- The trap. -/
def Ct (out : Bool) : Sf := ⟨if out then 1 else 0, code, 0x400000, if out then 0x400000 + 4 * 1285 else 0x400000 + 4 * 1300, (0, mc.q), 0x23000000, 0x10000040, 0x21000000, 0x40080000, 0, mc.reg⟩
/-- Memory: on the way out the first thread's record says that it sleeps, with its SP. -/
def Mt (out : Bool) : Nat → UInt8 := if out then write64 (write64 s1.mem (L.ad (.st 0)) 2) (L.ad (.mi 0 1)) 0x40080000 else s1.mem
/-- The model's state: the second one sleeps, and on the way out both do. -/
def st (out : Bool) : Stw.S := if out then (Stw.steps Stw.old 16 (Stw.init 2) ((1, .sleep) :: Stw.go 1 3 ++ (0, .sleep) :: Stw.go 0 3)).getD (Stw.init 2) else s0
theorem reachT : ∀ out, Stw.Reach Stw.old 16 true (st out)
  | false => reach0
  | true => by
    have h : (Stw.steps Stw.old 16 (Stw.init 2) ((1, .sleep) :: Stw.go 1 3 ++ (0, .sleep) :: Stw.go 0 3)).isSome = true := by decide +kernel
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
    have e : st true = x := by unfold st; rw [ite_eq_left rfl, hx]; rfl
    rw [e]; exact reach_free (.init 2 (by decide) (by decide)) (by decide +kernel) hx

/-! ## The run -/

/-- The first thread, at the trap; and the second one, at a RET with its address in x30. -/
def m0 (out : Bool) : A := { mc with pc := UInt64.ofNat (0x400000 + 4 * io out) }
def t2 : A := { t1 with pc := 0x4018CC, reg := fun i => if i = 30 then 0x4018CC else 0 }
def ks (n : Nat) : Nat := if n = 0 then 0 else 1
def is_ (n : Nat) : I := if n = 0 then .movz 16 0xDA8 0 else .ret 30
def rs (out : Bool) : Nat → Ws
  | 0 => ⟨Mt out, fun i => if i = 0 then m0 out else t2, fun _ => 0, fun _ => []⟩
  | n + 1 => (rs out n).put (ks n) ((exec (is_ n) ((rs out n).m (ks n)), (rs out n).lg (ks n)), (rs out n).v (ks n))
section
variable {out : Bool} {κ : Nat → Ans} {x y : Tst} {n : Nat}
theorem mem_ : ∀ n, (rs out n).mem = Mt out
  | 0 => rfl
  | n + 1 => by
    have : (rs out (n + 1)).mem = (exec (is_ n) ((rs out n).m (ks n))).mem := rfl
    rw [this, ← mem_ n]
    unfold is_; split <;> rfl
theorem ks1 (h : n ≠ 0) : ks n = 1 := ite_eq_right h
theorem ks0 (h : ks n = 0) : n = 0 := by unfold ks at h; split at h; assumption; cases h
theorem is1 (h : n ≠ 0) : is_ n = .ret 30 := ite_eq_right h
theorem t2_ : ∀ n, (rs out n).m 1 = { t2 with mem := Mt out }
  | 0 => rfl
  | n + 1 => by
    by_cases h : n = 0
    · subst h
      refine (Ws.put_ne (by decide)).1.trans ?_
      show ({ (rs out 0).m 1 with mem := _ } : A) = _
      rw [t2_ 0]; rfl
    · have : rs out (n + 1) = (rs out n).put 1 ((exec (.ret 30) ((rs out n).m 1), (rs out n).lg 1), (rs out n).v 1) := by
        have q : rs out (n + 1) = (rs out n).put (ks n) ((exec (is_ n) ((rs out n).m (ks n)), (rs out n).lg (ks n)), (rs out n).v (ks n)) := rfl
        rw [ks1 h, is1 h] at q; exact q
      rw [this, Ws.put_eq.1, t2_ n]; rfl
theorem ins_ (n : Nat) : insAt Lt.code Lt.base ((rs out n).m (ks n)) = some (is_ n) := by
  by_cases h : n = 0
  · subst h; cases out <;> decide +kernel
  · rw [ks1 h, is1 h, t2_]
    show insAt Lt.code Lt.base t2 = _
    decide +kernel
/-- **Each step is one of the machine's.** -/
theorem own_ (n : Nat) : (rs out n).Own κ Lt (ks n) (rs out (n + 1)) :=
  ⟨_, .other (stepK_m (mstep_ins (ins_ n))) fun i h => by
    rw [ins_ n] at h; cases h
    unfold is_; split <;> rfl, rfl⟩

/-- What the threads are about to do. -/
def Zt (out : Bool) : Su := ⟨fun w k => if k = 0 ∧ (w.m 0).pc = UInt64.ofNat (0x400000 + 4 * io out) then goW (Ct out) out else .on, fun _ => gb⟩
theorem act0 : (Zt out).act (rs out 0) 0 = goW (Ct out) out := ite_eq_left ⟨rfl, rfl⟩
theorem act1 {w : Ws} : (Zt out).act w 1 = .on := by
  show (if (1 : Nat) = 0 ∧ (w.m 0).pc = UInt64.ofNat (0x400000 + 4 * io out) then goW (Ct out) out else What.on) = _
  exact ite_eq_right fun c => absurd c.1 (by decide)

/-! ## It begins in order -/

theorem at_ : ∀ out, ((st out).th 0).pc = (if out then .asleep else .run) ∧ ((st out).th 1).pc = .asleep ∧ (∀ j, j < 16 → j ≠ 0 → j ≠ 1 → ((st out).th j).pc = .out) ∧ (st out).flag = none ∧ ((st out).count = 0 ∧ ∀ i, i < 16 → ((st out).th i).snap = 0) := by decide +kernel
theorem wd : ∀ out, (∀ i, i < 16 → read64 (Mt out) (L.ad (.st i)) = UInt64.ofNat ((st out).th i).pc.st) ∧ read64 (Mt out) (L.ad (.sh 0)) = 0 ∧ read64 (Mt out) (L.ad (.r0 0)) = 0 ∧ read64 (Mt out) (L.ad (.mi 1 0)) = 0 ∧ read64 (Mt out) (L.ad (.mi 0 0)) = 0 := by decide +kernel
theorem all_ : All Lt 0 (st out) (rs out 0) R0 where
  flag := (wd out).2.1.trans (by rw [(at_ out).2.2.2.1]; rfl)
  cnt _ := (wd out).2.2.1.trans (by rw [(at_ out).2.2.2.2.1]; rfl)
  cntB := by rw [(at_ out).2.2.2.2.1]; decide
  snapB i hi := by rw [(at_ out).2.2.2.2.2 i hi]; decide
  is i hi := by
    refine ⟨?_, (wd out).1 i hi, fun e => ?_⟩
    · by_cases e : i = 0
      · subst e; rw [(at_ out).1]; cases out
        · exact .inl rfl
        · exact .inr (.inl rfl)
      · by_cases e' : i = 1
        · subst e'; exact .inr (.inl (at_ out).2.1)
        · exact .inr (.inr (by rw [(at_ out).2.2.1 i hi e e']; rfl))
    · by_cases e0 : i = 0
      · subst e0; exact (wd out).2.2.2.2
      · by_cases e' : i = 1
        · subst e'; exact (wd out).2.2.2.1
        · rw [(at_ out).2.2.1 i hi e0 e'] at e; cases e
  note i hi g h := by
    unfold R0 Rl.gh at h; dsimp only at h
    split at h
    · cases h; rw [(at_ out).2.2.2.2.2 i hi]; rfl
    · cases h
def xs (out : Bool) : Tst := ⟨.prog, st out, R0, fun _ => 0, []⟩
theorem start_ : Tour Lt 0 κ (xs out) (rs out 0) where
  reach := reachT out
  all := all_
  at_ := ⟨rfl, .inl ⟨_, rfl⟩⟩
  rest := ⟨fun _ _ _ => trivial, fun _ _ _ _ => rfl⟩
  tal _ := by cases out <;> exact ⟨by decide +kernel, 0, by decide +kernel⟩
  hist _ h := by cases h

/-! ## What is asked of the trap -/

theorem okC : (Ct out).Ok := by
  have h : ∀ out, ∀ j, j < (Sf.wds (Ct out).u).length → fetch (Ct out).code (Ct out).base ((Ct out).P + 4 * (Sf.be (Ct out).u + j)) = (Sf.wds (Ct out).u)[j]? := by decide +kernel
  obtain ⟨a, b⟩ := Sf.lies_of (C := Ct out) (by cases out <;> decide) (by cases out <;> decide) (h out)
  exact ⟨a, b, by show 0 < 16; decide, (by decide +kernel : ∀ out, ∀ i, i < 26 → ((Ct out).w i).toNat + 8 ≤ 2 ^ 64) out,
    fun i hi j hj hn => by revert i j; unfold Ap; cases out <;> decide +kernel, by show (0x10000040 : UInt64) ≠ 0; decide, by show (0x23000000 : UInt64) ≠ 0; decide⟩
theorem ofC : (Ct out).Of Lt 0 := by cases out <;> exact ⟨rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem fixC : (Ct out).Fix (Mt out) := by cases out <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem startC (v : UInt64) : (Ct out).Start ⟨v, mc.reg 24, mc.reg 25⟩ (if out then 100 else 0) (if out then 2 else 3) ((rs out 0).m 0) := by
  cases out <;> exact ⟨by decide +kernel, rfl, by decide +kernel, fun _ _ => rfl, ⟨rfl, rfl⟩, by decide +kernel⟩

/-- **What the program takes to be left alone is left alone** by the trap, and by the others. -/
theorem visC {v : UInt64} (h : Vis env (Ct out).sp.toNat v) : (Ct out).Kp v.toNat ∧ ¬ L.wS 0 v.toNat := by
  have h : Vis env 0x40080000 v := h
  have q := inV h
  refine ⟨fun i hi w n b => ?_, fun p => apl_ok (by decide +kernel : apl VL DS = true) q (DemoAm.inS p)⟩
  have wk : decide (i < 8 ∨ 14 ≤ i) = true := decide_eq_true w
  have f := (by decide +kernel : ∀ out, ∀ i, i < 26 → decide (i < 8 ∨ 14 ≤ i) = true → i ≠ 16 → farw VL ((Ct out).w i) = true) out i hi wk n
  obtain ⟨-, h2⟩ := Bool.and_eq_true_iff.mp f
  obtain ⟨r, hr, a, c⟩ := q
  have := of_decide_eq_true (List.all_eq_true.mp h2 r hr); unfold Bw at b; omega

theorem free_ (T : Tour Lt 0 κ x (rs out n)) : x.s.flag = none := by
  refine (Tk.fv0 fun k h => ?_).mpr (T.all.flag.symm.trans (by rw [mem_]; exact (wd out).2.1))
  by_cases c : k < 16
  · exact c
  · have := (T.inv.hold k).mpr h
    rw [T.inv.far k (by omega)] at this; cases this
theorem calm_ (T : Tour Lt 0 κ x (rs out n)) {k : Nat} (a : Stw.Act) : Stw.Calm x.s k a := fun h => absurd (free_ T) h.1
theorem goW_eq {out' : Bool} {C : Sf} (h : goW (Ct out) out = goW C out') : C = Ct out ∧ out' = out := by
  cases out <;> cases out' <;> unfold goW at h <;> cases h <;> exact ⟨rfl, rfl⟩
/-- As long as it makes no step the first thread is in its program: it is not about to call. -/
theorem J.nx (h : x.p = .prog) (N : Nx (Zt out) 0 x (rs out 0) y (rs out 0)) : y.p = .prog := by
  rcases N.p with ⟨e, -⟩ | ⟨-, t⟩
  · exact e.trans h
  · rw [h] at t
    generalize y.p = p at t ⊢; generalize y.H = H at t; generalize x.H = H' at t
    cases t with | call q => rw [act0] at q; unfold goW at q; split at q <;> cases q
theorem J.tns (h : x.p = .prog) {w' : Ws} (T : Tns Lt 0 κ (Zt out) 0 (rs out 0) w' x y) : y.p = .prog := by
  induction T with
  | nil => exact h
  | cons _ N _ _ ih => exact ih (J.nx h N)
theorem J.rea (hx : Rea Lt 0 κ (Zt out) (rs out) ks (xs out) n x) : n = 0 → x.p = .prog := by
  induction hx with
  | start => exact fun _ => rfl
  | @turn n x y _ N T ih => intro hn; subst hn; exact J.nx (ih rfl) N
  | @go n x y _ N T ih => exact fun h => by cases h

/-- **What is asked of each step holds.** -/
theorem asks_ (n : Nat) (x : Tst) (hx : Rea Lt 0 κ (Zt out) (rs out) ks (xs out) n x) (T : Tour Lt 0 κ x (rs out n)) : Asks Lt 0 (Zt out) x (rs out n) (ks n) (rs out (n + 1)) := by
  by_cases h : n = 0
  · subst h
    have z : x.p = .prog := J.rea hx rfl
    show Asks Lt 0 (Zt out) x (rs out 0) 0 _
    have a0 := act0 (out := out)
    have i := T.all.is 0 (by decide)
    have μ0 : x.μ 0 = 0 := by have q := T.at_; rw [z] at q; exact q.1
    refine ⟨calm_ T, fun _ _ _ q => ?_, fun _ g C hr q => ?_, fun _ g C hr q => ?_, fun _ _ _ _ q => ?_, fun _ _ _ _ q => ?_, fun _ _ _ _ q => ?_⟩
    · rw [a0] at q; unfold goW at q; split at q <;> cases q
    · obtain ⟨rfl, rfl⟩ := goW_eq (out' := false) (a0.symm.trans q)
      rw [hr] at i
      obtain ⟨a, b, -⟩ := i
      have b : read64 (Mt false) (L.ad (.st 0)) = _ := b
      rw [(wd false).1 0 (by decide), (at_ false).1] at b
      refine ⟨?_, μ0, okC, ofC, rfl, fixC, _, _, fun v => startC (out := false) v⟩
      rcases a with a | a | a
      · exact a
      · rw [a] at b; exact absurd b (by decide)
      · rw [a] at b; exact absurd b (by decide)
    · obtain ⟨rfl, rfl⟩ := goW_eq (out' := true) (a0.symm.trans q)
      rw [hr] at i
      obtain ⟨a, b, -⟩ := i
      have b : read64 (Mt true) (L.ad (.st 0)) = _ := b
      rw [(wd true).1 0 (by decide), (at_ true).1] at b
      refine ⟨?_, .inl (free_ T), okC, ofC, rfl, fixC, ⟨_, _, startC (out := true) g.n⟩, by show (Ct true).sp.toNat ≤ (read64 (Mt true) (L.ad (.mi 0 1))).toNat; decide +kernel⟩
      rcases a with a | a | a
      · rw [a] at b; exact absurd b (by decide)
      · exact a
      · rw [a] at b; exact absurd b (by decide)
    · rw [a0] at q; unfold goW at q; split at q <;> cases q
    · rw [a0] at q; unfold goW at q; split at q <;> cases q
    · rw [z] at q; cases q
  · rw [ks1 h]
    have m : (rs out (n + 1)).mem = (rs out n).mem := (mem_ _).trans (mem_ n).symm
    refine ⟨calm_ T, fun _ g hr q => ⟨fun _ _ _ _ _ => by rw [m], ⟨x.μ 1, .same fun _ _ => by rw [m], fun c => ?_⟩, fun _ _ _ => by rw [m]⟩, fun _ _ _ _ q => ?_, fun _ _ _ _ q => ?_, fun _ _ _ _ q => ?_, fun _ _ _ _ q => ?_, fun _ _ _ q => by cases q⟩
    · exact T.rest.z 1 (by decide) (by decide) (.inr (c.resolve_left (by decide)))
    all_goals rw [act1] at q; cases q

/-! ## All of it -/

theorem tp_ (out : Bool) : Tp code' Lt.base ((rs out 0).m 0).pc out := ⟨io out, by cases out <;> decide +kernel, (by decide +kernel : ∀ out, trapT out <+: code'.drop (io out)) out⟩
theorem tp_eq {out' : Bool} (h : Tp code' Lt.base ((rs out 0).m 0).pc out') : out' = out := by
  obtain ⟨i, e, t⟩ := h
  have q : i = io out := by
    have a : ((rs out 0).m 0).pc.toNat = 0x400000 + 4 * io out := by cases out <;> decide +kernel
    have b : Lt.base = 0x400000 := rfl
    omega
  subst q
  exact (by decide +kernel : ∀ out out', trapT out' <+: code'.drop (io out) → out' = out) out out' t
theorem tch_ : tch Lt.code Lt.base ((rs out 0).m 0) = [] := by cases out <;> decide +kernel
theorem w_ : fetch Lt.code Lt.base ((rs out 0).m 0).pc.toNat = some 0xD281B510 := by cases out <;> decide +kernel
/-- What others may write. -/
def Wr : Nat → Nat → Prop := fun _ => L.wS 0

/-- **All that is asked can be had**, of a run in which the first thread goes into a trap, of either kind, and others go on. -/
theorem aloneT (hκ : ∀ j M, (κ j).put M = M) : ∃ P : Pth Lt 0 κ (Zt out) (rs out) ks, P.X 0 = xs out ∧ P.Alone code' Wr env 0x400000 := by
  obtain ⟨P, e⟩ := Tour.path okL hκ nshA start_ (fun n => by unfold ks; split <;> decide) own_ asks_
  refine ⟨P, e, ?_⟩
  exact {
    env := DemoSt.ok
    tr := by decide +kernel
    off := fun n k0 _ => by obtain rfl := ks0 k0; rw [tch_]; intro _ h; cases h
    oth := fun n _ _ z _ => by rw [mem_, mem_]
    ex := fun n k0 _ i h => by
      obtain rfl := ks0 k0
      have := ins_ (out := out) 0
      rw [show ks 0 = 0 from rfl, h] at this; cases this; rfl
    clr := fun n k0 _ => by obtain rfl := ks0 k0; rw [w_]; decide
    svc := fun n k0 _ h => by obtain rfl := ks0 k0; rw [w_] at h; exact absurd h (by decide)
    on := fun n y k0 _ _ h => by
      obtain rfl := ks0 k0
      rcases h with h | ⟨-, h⟩
      · exact absurd h ((by decide +kernel : ∀ out, ((rs out 0).m 0).pc ≠ 0x400000) out)
      · exact absurd (tp_ out) (h out)
    call := fun n y k0 _ _ h => by obtain rfl := ks0 k0; exact absurd h ((by decide +kernel : ∀ out, ((rs out 0).m 0).pc ≠ P1 0x400000) out)
    trap := fun n y out' k0 _ _ h => by obtain rfl := ks0 k0; obtain rfl := tp_eq h; exact ⟨Ct out', act0⟩
    vis := fun n y X k0 _ _ q => by obtain rfl := ks0 k0; rw [act0] at q; unfold goW at q; split at q <;> cases q
    gb := fun n y X m0 ρ k0 bt h => by
      obtain rfl := ks0 k0
      have := J.tns (by rw [e]; rfl) bt.1
      rw [h] at this; cases this
    tvis := fun n y C out' k0 _ _ q v hv => by
      obtain rfl := ks0 k0
      obtain ⟨rfl, rfl⟩ := goW_eq (act0.symm.trans q)
      exact visC hv
    toth := fun n C g _ _ _ x _ => by rw [mem_, mem_] }
end
end DemoTr
end A64proof
