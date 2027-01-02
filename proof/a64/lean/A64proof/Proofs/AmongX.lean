import A64proof.Proofs.Among
import A64proof.Proofs.Settled

/-!
# One thread's own run, and the others: compiled code

The run that a compiled function makes alone, by its bytecode's run (`Runs`), it makes among the others too: `Pth.goesX`, `Pth.returnsX`.  The bytecode's run is one in which the collections did what those of this run have done, and the kernel answered what it has answered here (`Pth.env`); the machine comes to where it comes, but for the others' bytes, or makes from some moment on no more steps in its program.  A trap into a safe region or out of one, others being there, is one step of the bytecode's run (`Runs.trap`), which does what it has done here.
-/
namespace A64proof.Gcr
open Mvmproof A64proof

theorem entry_env {i : Loc} {E : Env} {g : Nat → Gc} {κ : Nat → Ans} {K : Nat → Bool} {s : S} {up : List (Option UInt64)} {ce : Option UInt64} {m : A64proof.A} (h : Entry E K s up ce m) : Entry { E with gc := g, kern := κ } K s up ce m :=
  ⟨⟨h.env.hi, h.env.cfg, h.env.apart, h.env.tab, h.env.bitsT, h.env.hT, h.env.bits⟩, h.regs, h.spill, h.r18, h.room, h.top, h.heap, h.cfg, h.args, h.cenv⟩
attribute [local instance] anyLoc

section
variable {L : Wl} {c0 : Nat} {κ : Nat → Ans} {Z : Su} {r : Nat → Ws} {k : Nat → Nat} {j : Nat} {w w' : Ws} {x y : Tst} {W : Nat → Nat → Prop} {E : Env} {a : UInt64} {code' : List UInt32} {c : Nat}

/-- What is known of a collection that began. -/
def Kg (L : Wl) (E : Env) (X : Cll) (ρ : Nat → UInt64) (g : Gb) (m1 : A64proof.A) : Prop := X.Ok L ∧ g.Kn L X ρ m1 ∧ g.E = E
def Pl.Kg (L : Wl) (E : Env) : Pl → Prop
  | .coll X _ ρ g m1 _ _ | .give X _ ρ g m1 _ _ | .p3 X _ ρ g m1 _ _ _ _ => Gcr.Kg L E X ρ g m1
  | _ => True
def Ev.Kg (L : Wl) (E : Env) : Ev → Prop | .gc X ρ g _ m1 _ _ _ => Gcr.Kg L E X ρ g m1 | _ => True
/-- It is so of all that have begun. -/
def Tst.Kg (L : Wl) (E : Env) (x : Tst) : Prop := x.p.Kg L E ∧ ∀ e ∈ x.H, e.Kg L E

theorem Nx.kg (N : Nx Z j y w x w') (h : y.Kg L E) (T : Tour L c0 κ x w') (hm : w'.m 0 = w.m 0 ∨ x.p = y.p) (hD : j = 0 → ∀ X m0 ρ, y.p = .flag X m0 ρ → (Z.gb w).E = E) : x.Kg L E := by
  rcases N.p with ⟨e, e'⟩ | ⟨j0, t⟩
  · unfold Tst.Kg; rw [e, e']; exact h
  · have at_ := T.at_
    have hD := hD j0
    unfold Tst.Kg at h ⊢
    generalize y.p = p at t h hD hm
    generalize x.p = p' at t at_ hm ⊢
    generalize y.H = H at t h; generalize x.H = H' at t ⊢
    cases t with
    | call | look | back | wants | flag => exact ⟨trivial, h.2⟩
    | give | out => exact h
    | coll =>
      rcases hm with hm | hm
      · exact ⟨⟨at_.1.2.1, ⟨at_.2.1.1, at_.2.1.2.1⟩, hD _ _ _ rfl⟩, h.2⟩
      · cases hm
    | home => exact ⟨trivial, fun e he => (List.mem_append.mp he).elim (h.2 e) fun he => by rw [List.mem_singleton.mp he]; exact h.1⟩
    | none => exact ⟨trivial, fun e he => (List.mem_append.mp he).elim (h.2 e) fun he => by rw [List.mem_singleton.mp he]; trivial⟩
theorem Tns.kg (T : Tns L c0 κ Z j w w' x y) (h : x.Kg L E) (hD : j = 0 → ∀ z X m0 ρ, Tns L c0 κ Z j w w' x z → Tns L c0 κ Z j w w' z y → z.p = .flag X m0 ρ → (Z.gb w).E = E) : y.Kg L E := by
  induction T with
  | nil => exact h
  | cons a N B T ih => exact ih (N.kg h B (.inl rfl) fun j0 X m0 ρ e => hD j0 _ X m0 ρ .nil (.cons a N B T) e) fun j0 z X m0 ρ t => hD j0 z X m0 ρ (.cons a N B t)

namespace Pth
variable {P : Pth L c0 κ Z r k}

theorem kg (A : P.Alone code' W E a) (h0 : (P.X 0).Kg L E) (n : Nat) : (P.Y n).Kg L E := by
  have y : ∀ n, (P.X n).Kg L E → (P.Y n).Kg L E := fun n h => (P.tn n).kg h fun k0 z X m0 ρ T1 T2 e => (A.gb n z X m0 ρ k0 ⟨T1, T2⟩ e).1
  suffices ∀ n, (P.X n).Kg L E from y n (this n)
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => have q := y n ih; unfold Tst.Kg at q ⊢; rw [P.sp, P.sH]; exact q

/-- `E` with what the collections of this run did, and what the kernel answered. -/
noncomputable def env (P : Pth L c0 κ Z r k) (E : Env) (c : Nat) : Env := { E with gc := P.gc c, kern := P.ans c }
/-- They leave addresses alone. -/
theorem env_ok (A : P.Alone code' W E a) (h0 : (P.X 0).Kg L E) : (P.env E c).GcOk L.base := by
  have key : ∀ l (w : UInt64), ((E.lo ≤ w.toNat ∧ w.toNat ≤ E.hi) ∨ ∃ b, w.toNat = L.base + 4 * b) → (P.gc c l).ρ w = w := fun l w hw => by
    rcases P.gc_cases c l with ⟨n, i, v, rt, e⟩ | e
    · rw [e]
      have mem := List.mem_of_getElem? rt.2
      have ok := (P.tY n).hist v mem
      have kg := (kg A h0 n).2 v mem
      cases v with
      | none X m0 m2 => rfl
      | gc X ρ g m0 m1 m m5 m2 =>
        obtain ⟨oX, K, rfl⟩ := kg
        exact Ev.gcf_fix K ok.1 (by rw [oX.base]; exact hw)
    · rw [e]; rfl
  exact ⟨fun n w h1 h2 => key n w (.inl ⟨h1, h2⟩), fun n w b h => key n w (.inr ⟨b, h⟩)⟩

theorem goes_env {Q : A64proof.A → List KEv → Prop} {κ' : Nat → Ans} {gc : Nat → Gc} {code : List UInt32} {base : Nat} {m : A64proof.A} {l : List KEv} {gc' : Nat → Gc} {κ'' : Nat → Ans} (h : GoesG gc { E with gc := gc', kern := κ'' } κ' code base a Q m l) : GoesG gc E κ' code base a Q m l := by
  induction h with
  | here q => exact .here q
  | step e _ ih => exact .step e ih
  | coll x y _ ih => exact .coll ⟨x.pc, x.r28, x.r18, x.low, x.top, x.r24, x.heap, x.cfg, x.al, x.tp, x.r30, x.r25⟩ y fun m1 l1 d => ih m1 l1 ⟨d.pc, d.tq, ⟨d.seen.reg, d.seen.sp, d.seen.mem⟩, d.log⟩
  | trap x y _ ih => exact .trap ⟨x.at_, x.low⟩ y fun m1 l1 d => ih m1 l1 ⟨d.pc, d.tq, d.reg, d.x0, d.sp, d.mem, d.log⟩
  | wake x y _ ih => exact .wake ⟨x.at_, x.low⟩ y fun m1 l1 d => ih m1 l1 ⟨d.pc, d.tq, d.reg, d.x0, d.sp, d.mem, d.log⟩
  | wait x y _ ih => exact .wait ⟨x.pc, x.r28, x.r18, x.low, x.top, x.r24, x.heap, x.cfg, x.al, x.tp, x.r30, x.r25⟩ y fun m1 l1 d => ih m1 l1 ⟨d.pc, d.tq, ⟨d.seen.reg, d.seen.sp, d.seen.mem⟩, d.log⟩
  | look x y _ ih => exact .look ⟨x.at_, x.x16⟩ y fun N hN => ih N hN

variable {B : Prog} {ent obj : Nat → Nat} {adr : Nat → Nat → Nat} {cch : Nat → Nat → Cache} {f z hd : Nat} {F : Fn} {s t : S} {up : List (Option UInt64)} {ce : Option UInt64} {Lh : List Hfr} {ws ws' : List Mvmproof.Ev}
  {K Kr : Nat → Bool} {R : End} {gs : List Nat} {l0 : List KEv}

/-- **A compiled function's run among the others**: what its bytecode's run comes to, the first thread comes to, whatever the others do; or it makes from some moment on no more steps in its program. -/
theorem goesX (A : P.Alone code' W E a) (hκ : ∀ j M, (κ j).put M = M) (hc : Cut L.code code' L.base a) (h0 : (P.X 0).p = .prog ∧ (∃ h, (P.X 0).R 0 = .prog h) ∧ (P.X 0).H = []) (hP : Placed B code' L.base ent obj adr cch) (hf : B.fn f = some F)
    (h : Runs (P.env E l0.length) B f 0 z (start s up ce hd hd ws) K R)
    (hp : B.pad f = none ∧ ((r 0).m 0).pc.toNat = L.base + 4 * ent f ∨ ((r 0).m 0).pc.toNat = L.base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce ((r 0).m 0)) (hz : ((r 0).m 0).sp.toNat = E.lo + z) (htp : ((r 0).m 0).tp = tpOf (P.env E l0.length) ws) (hW : Win E.fs Lh ((r 0).m 0).mem) (hL : Lh.length = hd + 1)
    (hlog : LogOkA E.O ws l0) (h28 : ((r 0).m 0).reg 28 = a) :
    (∃ n y m l, (@Fin (Loc.of F.n (hP.size f F hf)) (P.env E l0.length) ((r 0).m 0) Lh hd R m ∧ Asked code' L.base E.O R m l) ∧ Tour L c0 κ y (r n) ∧ Run (W (P.ix n y)) m (r n) y) ∨ ∃ n, ∀ i, n ≤ i → k i = 0 → ¬ (P.Y i).P0 := by
  obtain ⟨p0, r0, H0⟩ := h0
  have k0 : (P.X 0).Kg L E := by unfold Tst.Kg; rw [p0, H0]; exact ⟨trivial, fun _ h => by cases h⟩
  have G := enter_ok hP hf (runs_ok (env_ok A k0) hP h) (E := P.env E l0.length) (entry_env hE) hz htp hW hL (Nat.le_refl _) .none hp hlog
  rw [h28] at G
  rcases among A hκ hc (goes_env G) (P.pos 0) ⟨p0, r0, ((r 0).m 0).mem, (A64proof.A.lay_self _).symm⟩ (by unfold gl; rw [H0]; rfl) with ⟨n, y, m, l, q, h1, h2, -⟩ | h
  · exact .inl ⟨n, y, m, l, q, h1.1, h2⟩
  · exact .inr h

/-- **It returns** as it would alone. -/
theorem returnsX (A : P.Alone code' W E a) (hκ : ∀ j M, (κ j).put M = M) (hc : Cut L.code code' L.base a) (h0 : (P.X 0).p = .prog ∧ (∃ h, (P.X 0).R 0 = .prog h) ∧ (P.X 0).H = []) (hP : Placed B code' L.base ent obj adr cch) (hf : B.fn f = some F)
    (h : Runs (P.env E l0.length) B f 0 z (start s up ce hd hd ws) K (.ret t Kr ws' gs))
    (hp : B.pad f = none ∧ ((r 0).m 0).pc.toNat = L.base + 4 * ent f ∨ ((r 0).m 0).pc.toNat = L.base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce ((r 0).m 0)) (hz : ((r 0).m 0).sp.toNat = E.lo + z) (htp : ((r 0).m 0).tp = tpOf (P.env E l0.length) ws) (hW : Win E.fs Lh ((r 0).m 0).mem) (hL : Lh.length = hd + 1)
    (hlog : LogOkA E.O ws l0) (h28 : ((r 0).m 0).reg 28 = a) :
    (∃ n y m l, Back (P.env E l0.length) gs Lh t Kr ws' ((r 0).m 0) m l ∧ Tour L c0 κ y (r n) ∧ Run (W (P.ix n y)) m (r n) y) ∨ ∃ n, ∀ i, n ≤ i → k i = 0 → ¬ (P.Y i).P0 :=
  (goesX A hκ hc h0 hP hf h hp hE hz htp hW hL hlog h28).imp (fun ⟨n, y, m, l, ⟨F, o⟩, q⟩ => ⟨n, y, m, l, F.back hL o.1, q⟩) id
end Pth
end
end A64proof.Gcr
