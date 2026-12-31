import A64proof.Proofs.Retry
import A64proof.Proofs.Together

/-!
# One thread in a piece of its own, the others at whatever they are

In `Amid` (`AmidStep.lean`) nobody runs but the one that collects.  On its way to the flag, and back from it, the others run too.

* `All.only`: what a thread in a piece writes is some of the words that it may write there (`Lc.wr`).
* `Solo`: to the handshake thread `i` is the program, that runs; and it is somewhere in a piece of its own (`Own1`), that touches nothing of `D`, where what the others may write is, and leaves `E` as it is, but for the words that all who collect use (`Shd`).  `μ` is its mark: 1 if it has counted itself as one that collects.
* `Solo.own`: it makes a step, and the count changes as its mark does.  `Solo.piece`, `Solo.prog`, `Solo.hand`: others do.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc
section
variable {L : Wl} {i j c0 : Nat} {C : Sf} {T : Tk} {p q : Stw.Pc} {s s' : Stw.S} {g : Gh} {m : A64proof.A} {M' : Nat → UInt8} {v : UInt64} {w w' : Ws} {R R' : Nat → Rl} {r : Rl} {κ : Nat → Ans} {y : (A64proof.A × List KEv) × UInt64}
variable {D E : Nat → Prop} {U : UInt64 → A64proof.A × List KEv → UInt64 → Prop} {F : A64proof.A × List KEv → Prop} {μ e : UInt64}

/-- A step of the model's leaves the others' places. -/
theorem next_ne {f : Stw.V} {n k : Nat} {a : Stw.Act} (h : Stw.next f n s j a = some s') (e : k ≠ j) : (s'.th k).pc = (s.th k).pc := by
  unfold Stw.next at h; simp only [] at h
  split at h
  · cases h
  cases hq : (s.th j).pc <;> rw [hq] at h <;> simp only [] at h <;> (repeat' split at h) <;> first
    | (cases h; done)
    | (cases h; simp [Stw.S.put, Stw.upd, e]; done)
    | (cases h; simp only [Stw.S.put, Stw.upd, ite_eq_right e]; split <;> simp_all [Stw.Th.seen])

/-- Another one's machine after a step of `j`'s. -/
theorem Ws.put_ne (n : i ≠ j) : (w.put j y).m i = { w.m i with mem := y.1.1.mem } ∧ (w.put j y).lg i = w.lg i ∧ (w.put j y).v i = w.v i :=
  ⟨by show ({ upt w.th j y.1.1 i with mem := y.1.1.mem } : A64proof.A) = _; rw [show upt w.th j y.1.1 i = w.th i from ite_eq_right n]; rfl, ite_eq_right n, ite_eq_right n⟩
/-- And its own. -/
theorem Ws.put_eq : (w.put i y).m i = y.1.1 ∧ (w.put i y).lg i = y.1.2 ∧ (w.put i y).v i = y.2 :=
  ⟨by show ({ upt w.th i y.1.1 i with mem := y.1.1.mem } : A64proof.A) = _; rw [show upt w.th i y.1.1 i = y.1.1 from ite_eq_left rfl], ite_eq_left rfl, ite_eq_left rfl⟩

/-- **What a thread in a piece writes.** -/
theorem All.only (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (hj : j < 16) (nf : ¬ (R j).Fin (s.th j).pc (w.m j)) (o : w.Own κ L j w') {z : Nat} (hz : ∀ a, a.ok → a.wr j (s.th j).pc → ¬ L.has a z) : w'.mem z = w.mem z := by
  obtain ⟨y, o, rfl⟩ := o
  have h := A.is j hj
  have r0 : L.rb 0 = 0x10000040 := (ok.rb 0 (by decide)).mp rfl
  have f16 : ∀ u : Nat, (if u = 2 then 0 else j) < 16 := fun u => by split <;> omega
  cases hr : R j with
  | prog g => rw [hr] at nf; exact absurd trivial nf
  | co => rw [hr] at nf; exact absurd trivial nf
  | sf C g =>
    rw [hr] at h nf
    obtain ⟨hu, k, f, h, -⟩ := h
    rw [← f.code, ← f.base] at o
    exact (Sf.did_own k hκ h nf o.own).kept z fun l hl b => by
      have q := Sf.may_wr (h.fp (i := j)) hl
      exact hz _ (Sf.lc_ok (f16 _) hj l) q.2 (f.has r0 q.1 b)
  | cm C g =>
    rw [hr] at h nf
    obtain ⟨k, f, h⟩ := h
    rw [← f.code, ← f.base] at o
    exact (Sf.did_on k hκ h nf o.own).kept z fun l hl b => by
      have q := Sf.mayP_wr (h.fp (i := j) k) hl
      exact hz _ (Sf.lc_ok (f16 _) hj l) q.2 (f.has r0 q.1 b)
  | tk C =>
    rw [hr] at h nf
    obtain ⟨k, f, h⟩ := h
    rw [← f.code, ← f.base] at o
    exact (Tk.did_own k hκ h nf o).kept z fun l hl b => by
      have q := Tk.may_wr f.me hj hl
      exact hz _ (Tk.lc_ok hj q.1) q.2 (f.has q.1 b)

/-- **While a thread runs no other one gives the flag back**: the one that has it has waited for all. -/
theorem _root_.A64proof.Stw.Inv.busy (h : Stw.Inv 16 true s) (hi : (s.th i).pc = .run) (n : j ≠ i) : (s.th j).pc ≠ .clear := fun e => by
  have fl : s.flag = some j := (h.hold j).1 (by rw [e]; rfl)
  have q := (h.own i).past (by unfold Stw.S.q Stw.S.ph; rw [fl]; simp [e, Stw.Pc.passed, n])
  rw [hi] at q; cases q

/-- **Thread `i` is in a piece of its own**, `μ` being its mark. -/
structure Solo (L : Wl) (c0 : Nat) (D E : Nat → Prop) (U : UInt64 → A64proof.A × List KEv → UInt64 → Prop) (μ : UInt64) (i : Nat) (s : Stw.S) (w : Ws) (R : Nat → Rl) : Prop where
  all : All L c0 s w R
  hi : i < 16
  pr : ∃ g, R i = .prog g
  run : (s.th i).pc = .run
  mid : U μ (w.m i, w.lg i) (w.v i)
  /-- it writes none of the handshake's words -/
  hs : ∀ a, a.ok → a ≠ .sk i → ∀ y, L.has a y → (D y ∨ E y) ∧ ¬ Shd y
  /-- the others may write theirs; none of them gives the flag back meanwhile, for this one runs (`Stw.Inv.busy`) -/
  hd : ∀ j, j < 16 → j ≠ i → ∀ p a, p ≠ .clear → a.ok → a.wr j p → ∀ y, L.has a y → D y

/-- **It makes a step.** -/
theorem Solo.own (ok : L.Ok) (O : Own1 D E κ L.code L.base U F e) (S : Solo L c0 D E U μ i s w R) (I : Stw.Inv 16 true s) (o : w.Own κ L i w') :
    (F (w.m i, w.lg i) ∧ μ = e) ∨ ∃ μ', Solo L c0 D E U μ' i s w' R ∧ Cnt μ w.mem μ' w'.mem ∧ ∀ z, D z ∨ E z → ¬ Shd z → w'.mem z = w.mem z := by
  obtain ⟨y, o, rfl⟩ := o
  obtain ⟨g, hr⟩ := S.pr
  refine (O.own S.mid o).imp_right fun ⟨μ', h1, h2, c⟩ => ⟨μ', ⟨S.all.prog ok I S.hi hr fun a ha n z hz => h2 z (S.hs a ha n z hz).1 (S.hs a ha n z hz).2, S.hi, S.pr, S.run, ?_, S.hs, S.hd⟩, c, h2⟩
  obtain ⟨e1, e2, e3⟩ := Ws.put_eq (w := w) (i := i) (y := y)
  rw [e1, e2, e3]; exact h1
/-- It is at the end or can go on. -/
theorem Solo.goes (O : Own1 D E κ L.code L.base U F e) (S : Solo L c0 D E U μ i s w R) : (F (w.m i, w.lg i) ∧ μ = e) ∨ ∃ w', w.Own κ L i w' := (O.goes S.mid).imp_right fun ⟨y, h⟩ => ⟨_, y, h, rfl⟩

/-- Others have done something. -/
theorem Solo.hand (O : Own1 D E κ L.code L.base U F e) (S : Solo L c0 D E U μ i s w R) (B : All L c0 s' w' R') (hr : R' i = R i) (hp : (s'.th i).pc = (s.th i).pc) (hm : w'.m i = { w.m i with mem := w'.mem } ∧ w'.lg i = w.lg i ∧ w'.v i = w.v i)
    (hD : ∀ z, ¬ D z → w'.mem z = w.mem z) : Solo L c0 D E U μ i s' w' R' :=
  ⟨B, S.hi, by rw [hr]; exact S.pr, hp.trans S.run, by rw [hm.1, hm.2.1, hm.2.2]; exact O.oth (x := (w.m i, w.lg i)) S.mid hD, S.hs, S.hd⟩

/-- **Another thread in a piece makes a step.** -/
theorem Solo.piece (O : Own1 D E κ L.code L.base U F e) (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (S : Solo L c0 D E U μ i s w R) (I : Stw.Inv 16 true s) (hj : j < 16) (n : j ≠ i) (nf : ¬ (R j).Fin (s.th j).pc (w.m j)) (o : w.Own κ L j w') :
    ∃ r, r ≠ .co ∧ (R j).To r ∧ (Solo L c0 D E U μ i s w' (upt R j r) ∨ ∃ a, Stw.Calm s j a → ∃ s', Stw.next Stw.old 16 s j a = some s' ∧ Solo L c0 D E U μ i s' w' (upt R j r)) := by
  have K : ∀ z, ¬ D z → w'.mem z = w.mem z := fun z hz => S.all.only ok hκ hj nf o fun a ha hw h => hz (S.hd j hj n _ a (I.busy S.run n) ha hw z h)
  have hm : w'.m i = { w.m i with mem := w'.mem } ∧ w'.lg i = w.lg i ∧ w'.v i = w.v i := by obtain ⟨y, -, rfl⟩ := o; exact Ws.put_ne (Ne.symm n)
  have hr : ∀ r, upt R j r i = R i := fun _ => ite_eq_right (Ne.symm n)
  obtain ⟨r, h0, ht, h⟩ := S.all.piece ok hκ I hj nf o
  refine ⟨r, h0, ht, h.imp (fun B => S.hand O B (hr r) rfl hm K) fun ⟨a, h⟩ => ⟨a, fun c => ?_⟩⟩
  obtain ⟨s', h1, B⟩ := h c
  exact ⟨s', h1, S.hand O B (hr r) (next_ne h1 (Ne.symm n)) hm K⟩

/-- **Another thread's program makes one**, that writes none of the handshake's words, to no other's stack, and nothing that `i` is at. -/
theorem Solo.prog (O : Own1 D E κ L.code L.base U F e) (ok : L.Ok) (S : Solo L c0 D E U μ i s w R) (I : Stw.Inv 16 true s) (hj : j < 16) (n : j ≠ i) (hr : R j = .prog g) (h : L.Prg j w.mem y.1.1.mem) (hD : ∀ z, ¬ D z → y.1.1.mem z = w.mem z) :
    Solo L c0 D E U μ i s (w.put j y) R := S.hand O (S.all.prog ok I hj hr h) rfl rfl (Ws.put_ne (Ne.symm n)) hD
end
end A64proof.Gcr
