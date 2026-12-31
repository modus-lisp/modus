import A64proof.Proofs.MidRun

/-!
# A block with a LDAXR and a STLXR in it

`Under` (`MidRun.lean`) is of blocks without such a pair, as what one does hangs on others: a STLXR may fail, and then the thread goes round once more.  How often is not known, so there is no number of steps that are left.
The collector counts at its start and at its end who collects, with one such pair each.  If the others leave that word alone the rest is as before:

* `Loop X Y Q`: at the LDAXR, where `X` holds, it reads a word that is none of the others', and comes to where `Y` holds; there is the STLXR, that stores and goes on to `Q`, or fails and goes back to `X`.
* `Und X Y Q`: the thread is somewhere on that way, whatever others have written into `D`.
* `Own1`: what is asked of a piece of a thread's own, that others may be at work beside.  `Under` is one (`own1_under`), and `Und` is (`Loop.own1`).
-/
namespace A64proof
open Mvmproof
variable {D R : Nat → Prop} {g M' : Nat → UInt8} {κ : Nat → Ans} {code : List UInt32} {base : Nat} {x : A × List KEv} {v : UInt64} {y : (A × List KEv) × UInt64}

/-- **A thread's own piece.**  `U`: it is somewhere in it, `v` being what its last LDAXR found; `F`: it is at the end.  Its steps lead on, and leave what is in `D` or `R`; and it is where it was when others have written into `D`. -/
structure Own1 (D R : Nat → Prop) (κ : Nat → Ans) (code : List UInt32) (base : Nat) (U : A × List KEv → UInt64 → Prop) (F : A × List KEv → Prop) : Prop where
  own : ∀ {x v y}, U x v → OwnX κ code base (x, v) y → F x ∨ (U y.1 y.2 ∧ ∀ b, D b ∨ R b → y.1.1.mem b = x.1.mem b)
  oth : ∀ {x v M'}, U x v → (∀ y, ¬ D y → M' y = x.1.mem y) → U ({ x.1 with mem := M' }, x.2) v
  goes : ∀ {x v}, U x v → F x ∨ ∃ y, OwnX κ code base (x, v) y

/-- `Under`, the number of steps not said. -/
def Und1 (D R : Nat → Prop) (κ : Nat → Ans) (code : List UInt32) (base : Nat) (Q : A → List KEv → Prop) (x : A × List KEv) (_ : UInt64) : Prop := ∃ k, Under D R κ code base Q k x
theorem own1_under {Q : A → List KEv → Prop} (hR : ∃ y, R y) : Own1 D R κ code base (Und1 D R κ code base Q) (Done D Q) where
  own := fun ⟨_, h⟩ o => (h.own hR o).imp_right fun ⟨⟨n, _, h⟩, _, k⟩ => ⟨⟨n, h⟩, k⟩
  oth := fun ⟨_, h⟩ a => ⟨_, h.oth a⟩
  goes := fun ⟨_, h⟩ => h.goes hR _

/-- `RchK`, after others have written. -/
theorem rchk_under {Q : A → List KEv → Prop} {m : A} {l L : List KEv} (h : @Gcr.RchK ⟨D, R⟩ κ code base m l Q) (e : LogO D l L) (g : Nat → UInt8) : ∃ k, Under D R κ code base Q k (m.lay D g, L) := by
  obtain ⟨k, m', l', h1, h2⟩ := h
  exact ⟨k, m, l, g, (m', l'), h1, h2, e, rfl⟩

/-- The way round. -/
structure Loop (D R : Nat → Prop) (κ : Nat → Ans) (code : List UInt32) (base : Nat) (X : A → List KEv → Prop) (Y : UInt64 → A → List KEv → Prop) (Q : A → List KEv → Prop) : Prop where
  x : ∀ {m l}, X m l → ∃ t n, insAt code base m = some (.ldaxr t n) ∧ Off D [(m.rs n, 8)] ∧ @Gcr.RchK ⟨D, R⟩ κ code base (exec (.ldaxr t n) m) l (Y (read64 m.mem (m.rs n)))
  y : ∀ {v m l}, Y v m l → ∃ s t n, insAt code base m = some (.stlxr s t n) ∧ Off D [(m.rs n, 8)] ∧ Off R [(m.rs n, 8)] ∧ read64 m.mem (m.rs n) = v ∧
    @Gcr.RchK ⟨D, R⟩ κ code base (exec (.stlxr s t n) m) l Q ∧ @Gcr.RchK ⟨D, R⟩ κ code base (m.stfail s) l X
def Und (D R : Nat → Prop) (κ : Nat → Ans) (code : List UInt32) (base : Nat) (X : A → List KEv → Prop) (Y : UInt64 → A → List KEv → Prop) (Q : A → List KEv → Prop) (x : A × List KEv) (v : UInt64) : Prop :=
  (∃ k, Under D R κ code base X k x) ∨ (∃ k, Under D R κ code base (Y v) k x) ∨ ∃ k, Under D R κ code base Q k x

theorem stfail_lay (m : A) (s : Nat) : (m.lay D g).stfail s = (m.stfail s).lay D g := by
  unfold A.stfail; exact wz_lay { m with pc := m.pc + 4 } s 1
theorem stfail_mem (m : A) (s : Nat) : (m.stfail s).mem = m.mem := by unfold A.stfail A.wz; split <;> rfl

theorem Loop.own1 {X Q : A → List KEv → Prop} {Y : UInt64 → A → List KEv → Prop} (hR : ∃ y, R y) (L : Loop D R κ code base X Y Q) : Own1 D R κ code base (Und D R κ code base X Y Q) (Done D Q) where
  own := by
    intro x v y h o
    rcases h with ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩
    · rcases h.own hR o with d | ⟨⟨n, _, h⟩, _, q⟩
      · obtain ⟨m, l, g, h1, h2, h3⟩ := d
        obtain ⟨x1, l'⟩ := x
        obtain rfl : x1 = m.lay D g := h3
        obtain ⟨t, n, i, f, w⟩ := L.x h1
        obtain rfl := o.ldx (t := t) (n := n) i
        have r : read64 (m.lay D g).mem ((m.lay D g).rs n) = read64 m.mem (m.rs n) := read64_lay (f _ List.mem_cons_self)
        refine .inr ⟨.inr (.inl ?_), fun b _ => by dsimp only; rw [exec_mem rfl]⟩
        rw [r, exec_lay (.ldaxr t n) m (show Off D _ from f)]
        exact rchk_under w h2 g
      · exact .inr ⟨.inl ⟨_, h⟩, q⟩
    · rcases h.own hR o with d | ⟨⟨n, _, h⟩, e, q⟩
      · obtain ⟨m, l, g, h1, h2, h3⟩ := d
        obtain ⟨x1, l'⟩ := x
        obtain rfl : x1 = m.lay D g := h3
        obtain ⟨s, t, n, i, f, f', _, w1, w2⟩ := L.y h1
        have ms : mstep code base m = some (exec (.stlxr s t n) m) := mstep_ins i
        rcases o.stx (s := s) (t := t) (n := n) i with ⟨rfl, _⟩ | rfl
        · refine .inr ⟨.inr (.inr ?_), fun b hb => ?_⟩
          · rw [exec_lay (.stlxr s t n) m (show Off D _ from f)]; exact rchk_under w1 h2 g
          · dsimp only; rw [exec_lay (.stlxr s t n) m (show Off D _ from f)]
            have tm : ∀ {E : Nat → Prop}, Off E [(m.rs n, 8)] → Off E (mtouch code base m) := fun h => by
              unfold mtouch; rw [show (fetch code base m.pc.toNat).bind (fun w => decode w.toNat) = _ from i]; exact h
            show lay D g _ b = lay D g _ b
            by_cases d : D b
            · rw [lay_in d, lay_in d]
            · rw [lay_out d, lay_out d]; exact mstep_kept ms (tm f') (hb.resolve_left d)
        · refine .inr ⟨.inl ?_, fun b _ => by dsimp only; rw [stfail_mem]⟩
          rw [stfail_lay]; exact rchk_under w2 h2 g
      · exact .inr ⟨.inr (.inl (by rw [e]; exact ⟨_, h⟩)), q⟩
    · exact (h.own hR o).imp_right fun ⟨⟨n, _, h⟩, _, q⟩ => ⟨.inr (.inr ⟨_, h⟩), q⟩
  oth := fun h a => h.imp (fun ⟨_, h⟩ => ⟨_, h.oth a⟩) (.imp (fun ⟨_, h⟩ => ⟨_, h.oth a⟩) fun ⟨_, h⟩ => ⟨_, h.oth a⟩)
  goes := by
    intro x v h
    rcases h with ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩
    · rcases h.goes hR v with ⟨m, l, g, h1, h2, h3⟩ | q
      · obtain ⟨x1, l'⟩ := x
        obtain rfl : x1 = m.lay D g := h3
        obtain ⟨t, n, i, _⟩ := L.x h1
        exact .inr ⟨_, .load (show insAt code base (m.lay D g) = _ from i)⟩
      · exact .inr q
    · rcases h.goes hR v with ⟨m, l, g, h1, h2, h3⟩ | q
      · obtain ⟨x1, l'⟩ := x
        obtain rfl : x1 = m.lay D g := h3
        obtain ⟨s, t, n, i, _⟩ := L.y h1
        exact .inr ⟨_, .fail (show insAt code base (m.lay D g) = _ from i)⟩
      · exact .inr q
    · exact h.goes hR v
end A64proof
