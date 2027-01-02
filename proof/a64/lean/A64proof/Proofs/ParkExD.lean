import A64proof.Proofs.ParkExBack

/-!
# A whole run in which another thread's cons moves, 9: the second thread goes on, computed

The first one having come back, the second one finds the flag down, leaves `park`, takes its registers from the frame, among them the pointer to where the cons is now, and returns: 98 steps (`d t`).  The kernel computes them, from memory `Wy`; `nxt_lay`: what they do not touch does not matter.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoWt
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] c a

/-- **The second thread after `t` steps more**, from where it loads the flag to see whether it may go on. -/
def d : Nat → Sx | 0 => (({ (c 158).1.1 with mem := Wy }, (c 158).1.2), (c 158).2) | t + 1 => nxt (d t)
theorem d_0 : d 0 = (({ (c 158).1.1 with mem := Wy }, (c 158).1.2), (c 158).2) := rfl
theorem d_s (t : Nat) : d (t + 1) = nxt (d t) := rfl
attribute [local irreducible] d
/-- The words that it goes through. -/
def pcD : List Nat := List.range' 1483 3 ++ (List.range' 1519 16 ++ (List.range' 1590 16 ++ (List.range' 1608 3 ++ (List.range' 1613 4 ++ (List.range' 1631 18 ++ (List.range' 1651 3 ++ (List.range' 1656 3 ++ (List.range' 1663 3 ++ (List.range' 3691 20 ++ (List.range' 59 9 ++ [1]))))))))))
def wdD (t : Nat) : Nat := pcD.getD t 1
/-- Where it reads and writes. -/
def TL : List (Nat × Nat) := [(0x24FFFE10, 0x25000010), (0x10000FC8, 0x10000FD0), (0x10000DA8, 0x10000DB0), (0x10000FF8, 0x10001000), (0x10000F10, 0x10000F18), (0x1020FFE8, 0x1020FFF0), (0x21001010, 0x21001018), (0x230130C8, 0x230130D0), (0x230131E8, 0x230131F0), (0x26001038, 0x26001040)]
def okT (l : List (UInt64 × Nat)) : Bool := l.all fun p => TL.any fun r => Nat.ble r.1 p.1.toNat && Nat.ble (p.1.toNat + p.2) r.2
def DAt (t : Nat) : Prop := (d t).1.1.pc = UInt64.ofNat (0x400000 + 4 * wdD t) ∧ good (d t) = true ∧ okT (mtouch code 0x400000 (d t).1.1) = true ∧ (insAt code 0x400000 (d t).1.1).isSome = true
instance (t : Nat) : Decidable (DAt t) := inferInstanceAs (Decidable (_ ∧ _))
/-- It writes nothing. -/
def nos (x : Sx) : Bool := match insAt code 0x400000 x.1.1 with | some i => !isSto i | none => true
set_option maxRecDepth 100000 in
/-- All that the kernel computes of these steps, at once: where they are and what they touch; that the flag stays down and the frame's word with the way back as it is; that from step 42 on nothing is written; and registers and words at three of them. -/
theorem dAll : ((∀ t, t ≤ 98 → DAt t ∧ read64 (d t).1.1.mem 0x10000FC8 = 0 ∧ read64 (d t).1.1.mem 0x24FFFF08 = 0x4000EC) ∧ ∀ t, t < 99 → 42 ≤ t → nos (d t) = true) ∧
    (((d 98).1.1.reg 0 = 0x50001001 ∧ (d 98).1.1.sp = 0x24FFFFE0) ∧ (d 98).1.1.reg 24 = 0x70000000 ∧ (d 98).1.1.reg 25 = 0x70001000) ∧ (d 89).1.1.reg 0 = 0x50001001 ∧
    (d 42).1.1.reg 25 = 0 ∧ (read64 (d 42).1.1.mem (C1.ea 16) = 0x70000000 ∧ C1.lm (d 42).1.1.mem = 0x70001000) := by decide +kernel
theorem dT : ∀ t, t ≤ 98 → DAt t := fun t h => (dAll.1.1 t h).1
/-- **It returns the cons**, which is no longer where it was; the SP, the allocation pointer and its limit are what they were at the function's first word. -/
theorem dR : ((d 98).1.1.reg 0 = 0x50001001 ∧ (d 98).1.1.sp = 0x24FFFFE0) ∧ (d 98).1.1.reg 24 = 0x70000000 ∧ (d 98).1.1.reg 25 = 0x70001000 := dAll.2.1

theorem ins1 {m : A} (h : m.pc = 0x400004) : insAt code 0x400000 m = some (.b 0) :=
  (show insAt code 0x400000 m = insAt code 0x400000 { DemoAm.mc with pc := 0x400004 } from by unfold insAt; rw [h]).trans (by decide +kernel)
theorem ex_b (m : A) : exec (.b 0) m = m := by
  show { m with pc := m.pc + UInt64.ofInt (4 * 0) } = m
  rw [show m.pc + UInt64.ofInt (4 * 0) = m.pc from UInt64.add_zero _]
/-- At the word `b .` it stays. -/
theorem nxt_1 {x : Sx} (h : x.1.1.pc = 0x400004) : nxt x = x := by
  obtain ⟨⟨m, l⟩, v⟩ := x
  unfold nxt; dsimp only
  rw [ins1 h]; dsimp only; rw [ex_b]
theorem d_98 : (d 98).1.1.pc = 0x400004 := (dT 98 (by decide)).1.trans (by decide)
theorem d_ge {t : Nat} (h : 98 ≤ t) : d t = d 98 := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : t + 1 = 98
    · rw [e]
    · have := ih (by omega)
      rw [d_s, this]; exact nxt_1 d_98

/-! ## In the memory that there is -/

def iTL (y : Nat) : Prop := ∃ r ∈ TL, r.1 ≤ y ∧ y < r.2
/-- The bytes that it does not touch. -/
def NT (y : Nat) : Prop := ¬ iTL y
theorem okT_ok {l : List (UInt64 × Nat)} (h : okT l = true) : Off NT l := fun p hp i hi n => n (by
  obtain ⟨r, hr, q⟩ := List.any_eq_true.mp (List.all_eq_true.mp h p hp)
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp q
  have h1 := Nat.le_of_ble_eq_true h1; have h2 := Nat.le_of_ble_eq_true h2
  have l : r.2 ≤ 0x26001040 := (by decide : ∀ r ∈ TL, r.2 ≤ 0x26001040) r hr
  have s := an (a := p.1.toNat) (i := i) (by omega)
  rw [UInt64.ofNat_toNat] at s
  exact ⟨r, hr, by omega⟩)
section
variable {D : Nat → Prop} {G : Nat → UInt8} {x : Sx}
/-- The same with other bytes in `D`. -/
noncomputable def layS (D : Nat → Prop) (G : Nat → UInt8) (x : Sx) : Sx := ((x.1.1.lay D G, x.1.2), x.2)
theorem ld_lay {t n : Nat} (i : insAt code 0x400000 x.1.1 = some (.ldaxr t n)) (o : Off D (mtouch code 0x400000 x.1.1)) : read64 (x.1.1.lay D G).mem ((x.1.1.lay D G).rs n) = read64 x.1.1.mem (x.1.1.rs n) := by
  rw [DemoCo.mt_ins i] at o; exact read64_lay fun i hi => o _ List.mem_cons_self i hi
theorem st_lay {s t n : Nat} (i : insAt code 0x400000 x.1.1 = some (.stlxr s t n)) (o : Off D (mtouch code 0x400000 x.1.1)) : read64 (x.1.1.lay D G).mem ((x.1.1.lay D G).rs n) = read64 x.1.1.mem (x.1.1.rs n) := by
  rw [DemoCo.mt_ins i] at o; exact read64_lay fun i hi => o _ List.mem_cons_self i hi
/-- **A step that touches none of them does not see them.** -/
theorem nxt_lay (o : Off D (mtouch code 0x400000 x.1.1)) (s : (insAt code 0x400000 x.1.1).isSome = true) : nxt (layS D G x) = layS D G (nxt x) ∧ (good x = true → good (layS D G x) = true) := by
  obtain ⟨⟨m, l⟩, v⟩ := x
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp s
  have hi' : insAt code 0x400000 (m.lay D G) = some i := hi
  have e := exec_lay (g := G) i m (by rw [← DemoCo.mt_ins hi]; exact o)
  have r : ∀ t n, i = .ldaxr t n → read64 (m.lay D G).mem ((m.lay D G).rs n) = read64 m.mem (m.rs n) := fun t n q => by subst q; exact ld_lay (x := ((m, l), v)) hi o
  have r' : ∀ s t n, i = .stlxr s t n → read64 (m.lay D G).mem ((m.lay D G).rs n) = read64 m.mem (m.rs n) := fun s t n q => by subst q; exact st_lay (x := ((m, l), v)) hi o
  unfold nxt good layS; dsimp only at hi ⊢
  rw [hi, hi']
  cases i with
  | ldaxr t n => exact ⟨by dsimp only; rw [e, r t n rfl], fun h => h⟩
  | stlxr s t n => exact ⟨by dsimp only; rw [e], fun h => by dsimp only at h ⊢; rw [r' s t n rfl]; exact h⟩
  | _ => exact ⟨by dsimp only; rw [e], fun h => h⟩
end
theorem dA {t : Nat} : DAt t := by
  by_cases h : t ≤ 98
  · exact dT t h
  · have q := d_ge (t := t) (by omega)
    have w : wdD t = wdD 98 := by unfold wdD; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [show pcD.length = 99 by decide]; omega)]; decide
    unfold DAt; rw [q, w]; exact dT 98 (by decide)
/-- **Each step is one of the machine's**, whatever else is in memory. -/
theorem e_own (G : Nat → UInt8) (t : Nat) : OwnX κ0 code 0x400000 (layS NT G (d t)) (layS NT G (d (t + 1))) := by
  obtain ⟨-, g, o, s⟩ := dA (t := t)
  obtain ⟨e, g'⟩ := nxt_lay (G := G) (okT_ok o) s
  rw [d_s, ← e]; exact nxt_own (g' g)
theorem lay_e {z : Sx} {V M : Nat → UInt8} (e : A64proof.lay NT M V = M) : layS NT M (({ z.1.1 with mem := V }, z.1.2), z.2) = (({ z.1.1 with mem := M }, z.1.2), z.2) := by
  show ((({ z.1.1 with mem := A64proof.lay NT M V } : A), z.1.2), z.2) = _
  rw [e]
/-- It starts with what the first one has left. -/
theorem e_0 {y : Sx} (B : Bk y) : layS NT y.1.1.mem (d 0) = (({ (c 158).1.1 with mem := y.1.1.mem }, (c 158).1.2), (c 158).2) := by
  have tb : ∀ r ∈ TL, ∀ b, r.1 ≤ b → b < r.2 → TB b := fun r hr b h1 h2 => by
    by_cases s : r = (0x24FFFE10, 0x25000010)
    · subst s; exact .inr (.inl ⟨h1, h2⟩)
    by_cases f : r = (0x10000FC8, 0x10000FD0)
    · subst f; exact .inr (.inr (.inl ⟨h1, h2⟩))
    by_cases f : r = (0x230130C8, 0x230130D0)
    · subst f; exact .inr (.inr (.inr ⟨h1, h2⟩))
    have q : r.2 ≤ 0x30000000 ∧ ∀ q ∈ RX, r.2 ≤ q.1 ∨ q.2 ≤ r.1 := (by decide : ∀ r ∈ TL, r ≠ (0x24FFFE10, 0x25000010) → r ≠ (0x10000FC8, 0x10000FD0) → r ≠ (0x230130C8, 0x230130D0) → r.2 ≤ 0x30000000 ∧ ∀ q ∈ RX, r.2 ≤ q.1 ∨ q.2 ≤ r.1) r hr ‹_› ‹_› ‹_›
    exact .inl ⟨by omega, fun x hx h => by have := q.2 x hx; omega⟩
  have e : A64proof.lay NT y.1.1.mem Wy = y.1.1.mem := by
    funext b
    by_cases h : iTL b
    · rw [lay_out (fun n => n h)]; obtain ⟨r, hr, h1, h2⟩ := h; exact (B.mem b (tb r hr b h1 h2)).symm
    · exact lay_in h
  rw [d_0]; exact lay_e e
end DemoWt
end A64proof
