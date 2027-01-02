import A64proof.Proofs.ParkExProg

/-!
# A whole run in which another thread's cons moves, 16: while the second thread is in its call

* `fol`, `folA`: where a piece of the theory's says that it comes to an end, the run that there is comes there; so at a moment of the run it is known which piece it can be in (`at73`, `late`).
* `sees`: the first thread's collection sees the second one's stack (`Gb.Sees`).
* `wat`: **what is asked of the steps meanwhile** (`Pth.Wat`) holds.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoWt
open DemoB (G geo inG hG)
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] c a d

/-! ## To the end of a piece -/

/-- The second thread's machine and log. -/
noncomputable abbrev at1 (n : Nat) : A × List KEv := ((rs n).m 1, (rs n).lg 1)
def isLdx : I → Bool | .ldaxr _ _ => true | _ => false
section
variable {D R : Nat → Prop} {Q : A → List KEv → Prop} {k n : Nat} {x : A × List KEv}
/-- No way goes past an LDAXR. -/
theorem und_ex (hR : ∃ y, R y) (h : Under D R κ0 code 0x400000 Q k x) (i : (insAt code 0x400000 x.1).any isLdx = true) : Done D Q x := by
  obtain ⟨m, l, g, q, h2, h3⟩ := h
  rw [h3] at i
  obtain ⟨j, hj, e⟩ := (Option.any_eq_true ..).mp i
  have hj : insAt code 0x400000 m = some j := hj
  cases q with
  | done q => exact ⟨m, l, g, q, h2, h3⟩
  | step _ _ _ n _ =>
    have := n.resolve_left (fun q => hR.elim q) j hj
    cases j <;> first | (cases e; done) | (cases this; done)
  | clk f _ => unfold insAt at hj; rw [f] at hj; exact absurd hj (by rw [Option.bind_some, dec_clk9]; nofun)
  | any _ i2 _ => rw [hj] at i2; cases i2; cases e
theorem und_go (hR : ∃ y, R y) (h : Under D R κ0 code 0x400000 Q k (at1 n)) (ht : ks n = 1) : Done D Q (at1 n) ∨ ∃ k', k = k' + 1 ∧ Under D R κ0 code 0x400000 Q k' (at1 (n + 1)) := by
  obtain ⟨y, o, e⟩ := own_ n
  rw [ht] at o e
  refine (h.own hR o).imp_right fun ⟨⟨k', ek, h'⟩, _⟩ => ⟨k', ek, ?_⟩
  show Under D R κ0 code 0x400000 Q k' ((rs (n + 1)).m 1, (rs (n + 1)).lg 1)
  rw [e, Ws.put_eq.1, Ws.put_eq.2.1]; exact h'
/-- **The run comes to the end of the piece**, if it is the second thread's from there on. -/
theorem fol (hR : ∃ y, R y) : ∀ {k n : Nat}, 158 + T0 ≤ n → Under D R κ0 code 0x400000 Q k (at1 n) → ∃ i, Done D Q (at1 (n + i)) := by
  intro k
  induction k with
  | zero =>
    intro n hn h
    exact (und_go hR h (by obtain ⟨t, rfl⟩ : ∃ t, n = 158 + T0 + t := ⟨_, (Nat.add_sub_cancel' hn).symm⟩; exact ksC t)).elim (fun q => ⟨0, q⟩) fun ⟨_, e, _⟩ => by omega
  | succ k ih =>
    intro n hn h
    rcases und_go hR h (by obtain ⟨t, rfl⟩ : ∃ t, n = 158 + T0 + t := ⟨_, (Nat.add_sub_cancel' hn).symm⟩; exact ksC t) with q | ⟨_, e, h⟩
    · exact ⟨0, q⟩
    · obtain rfl : k = _ := Nat.succ.inj e
      obtain ⟨i, q⟩ := ih (by omega) h
      exact ⟨i + 1, by rw [show n + (i + 1) = n + 1 + i by omega]; exact q⟩
theorem ld139 : ((insAt code 0x400000 { DemoAm.mc with pc := UInt64.ofNat (0x400000 + 4 * wu 139) }).any isLdx) = true := by decide +kernel
/-- Or before the first LDAXR of the look at the flag, step 139. -/
theorem folA (hR : ∃ y, R y) : ∀ {d k n : Nat}, n + d = 139 → Under D R κ0 code 0x400000 Q k (at1 n) → ∃ i, n + i ≤ 139 ∧ Done D Q (at1 (n + i)) := by
  intro d
  induction d with
  | zero =>
    intro k n hn h
    obtain rfl : n = 139 := hn
    exact ⟨0, Nat.le_refl _, und_ex hR h (by rw [ins_at (pc1 139), u1A (by decide)]; exact ld139)⟩
  | succ d ih =>
    intro k n hn h
    rcases und_go hR h (ksA (by omega)) with q | ⟨_, _, h⟩
    · exact ⟨0, by omega, q⟩
    · obtain ⟨i, l, q⟩ := ih (by omega) h
      exact ⟨i + 1, by omega, by rw [show n + (i + 1) = n + 1 + i by omega]; exact q⟩
end

/-! ## Where that is -/

/-- The frame's word with the way back: written at step 64, and not again. -/
theorem ea26 : C1.ea 26 = 0x24FFFF08 := by decide +kernel
set_option maxRecDepth 100000 in
theorem wbC : ∀ t, t ≤ 139 → 73 ≤ t → read64 (c t).1.1.mem 0x24FFFF08 = 0x4000EC := by decide +kernel
theorem wbD : ∀ t, t ≤ 98 → read64 (d t).1.1.mem 0x24FFFF08 = 0x4000EC := fun t h => (dAll.1.1 t h).2.2
theorem wb {n : Nat} (h : (73 ≤ n ∧ n ≤ 139) ∨ 158 + T0 ≤ n) : read64 ((rs n).m 1).mem (C1.ea 26) = 0x4000EC := by
  rw [ea26]
  rcases h with h | h
  · rw [m1A (by omega)]; exact wbC n h.2 h.1
  · obtain ⟨t, rfl⟩ : ∃ t, n = 158 + T0 + t := ⟨_, (Nat.add_sub_cancel' h).symm⟩
    rw [m1C]
    refine (rd_bytes (by decide) fun y hy => lay_out fun n => n ⟨(0x24FFFE10, 0x25000010), by decide, by have hy : 0x24FFFF08 ≤ y ∧ y < 0x24FFFF08 + 8 := hy; exact ⟨by show 0x24FFFE10 ≤ y; omega, by show y < 0x25000010; omega⟩⟩).trans ?_
    by_cases l : t ≤ 98
    · exact wbD t l
    · rw [d_ge (by omega)]; exact wbD 98 (by decide)
/-- It is where the call was made from. -/
def Ret (x : A × List KEv) : Prop := x.1.pc = read64 x.1.mem (C1.ea 26)
theorem ret_n {n : Nat} (h : (73 ≤ n ∧ n ≤ 139) ∨ 158 + T0 ≤ n) (q : Ret (at1 n)) : n = N1 := by
  have q : ((rs n).m 1).pc = read64 ((rs n).m 1).mem (C1.ea 26) := q
  rw [wb h] at q
  have := congrArg UInt64.toNat q
  rw [pcn, show (0x4000EC : UInt64).toNat = 0x400000 + 4 * 59 by decide] at this
  exact u1_N1.mp ((wB' (u1 n)).2.2.2.mp (by omega))
theorem q3_ret {C : Rcx} {M : Nat → UInt8} {r : Nat → UInt64} {l : List KEv} {x : A × List KEv} (e : C.ea 26 = C1.ea 26) (h : Done D1 (C.Q3 M r l) x) : Ret x := by
  obtain ⟨m, l', g, q, -, h3⟩ := h
  unfold Ret
  rw [h3]
  show m.pc = read64 (A64proof.lay D1 g m.mem) (C1.ea 26)
  rw [read64_lay (D := D1) (a := C1.ea 26) (okO.i1.od 26 (by decide)), q.pc, q.mem, e]
theorem q1_pc {m0 : A} {l : List KEv} {n : Nat} (h : Done D1 (C1.Q1 m0 l) (at1 n)) : u1 n = 73 := by
  obtain ⟨m, l', g, ⟨⟨⟨pc, -⟩, -⟩, -⟩, -, h3⟩ := h
  have h3 : (rs n).m 1 = m.lay D1 g := h3
  refine (pc73 n).mp ?_
  rw [h3]; exact pc.trans (by decide)

/-- The words of the places in a collection of its own heap where it comes to after an exclusive or a wait. -/
def pcO : List Nat := [1674, 1676, 1682, 1684, 1710, 3550, 3555, 3561, 3566, 3571, 3687, 3689]
theorem wO : ∀ u, u ≤ 256 → (73 ≤ u ∧ u ≤ 139) ∨ 247 ≤ u → wu u ∉ pcO := by decide +kernel
theorem nO {n : Nat} (h : (73 ≤ n ∧ n ≤ 139) ∨ N1 ≤ n) : wu (u1 n) ∉ pcO := by
  have h : (73 ≤ u1 n ∧ u1 n ≤ 139) ∨ 247 ≤ u1 n := h.imp (fun h => by rw [u1A (by omega)]; exact h) fun h => (u1_ge h).1
  by_cases l : u1 n ≤ 256
  · exact wO _ l h
  · rw [wu_ge (by omega)]; decide
section
variable {g : Og} {R0 : Nat → UInt64} {m0 : A} {l : List KEv}
theorem ov_eq {A C : Rcx} (e : C = A.ov C) : C.A = A.A ∧ C.ea 26 = A.ea 26 := by rw [e]; exact ⟨rfl, rfl⟩
theorem C1_A : C1.A = 0x400404 := by unfold C1; rfl
/-- The collection's `Rcx`, where it is as the call's. -/
theorem ogC (h : C1.Hr env1 D1 X1.a R0 m0) : (g.C env1 D1 C1 X1.a R0 m0).A = 0x400404 ∧ (g.C env1 D1 C1 X1.a R0 m0).ea 26 = C1.ea 26 := by
  have e := ov_eq (Og.ov (g := g) h)
  exact ⟨e.1.trans C1_A, e.2⟩
theorem pw1 {A k i : Nat} (e : A = 0x400404) (q : 0x400404 + 4 * k + 4 * i = 0x400000 + 4 * (257 + k + i)) : UInt64.ofNat (A + 4 * k + 4 * i) = UInt64.ofNat (0x400000 + 4 * (257 + k + i)) := by rw [e, q]
theorem po_pc {M : Nat → UInt8} {j : Wn} {v : UInt64} {m : A} {l' : List KEv} (h : C1.Hr env1 D1 X1.a R0 m0) (q : (g.C env1 D1 C1 X1.a R0 m0).PO M R0 l j v m l') : ∃ w ∈ pcO, m.pc = UInt64.ofNat (0x400000 + 4 * w) := by
  have e := (ogC (g := g) h).1
  generalize g.C env1 D1 C1 X1.a R0 m0 = C at e q
  rcases j with (j | j) | j
  · have q : C.P2 M R0 l j v m l' := q
    cases j with
    | lc => obtain ⟨⟨R, H, -⟩, -⟩ := q; exact ⟨1674, by decide, H.pc.trans (pw1 e rfl)⟩
    | sc => obtain ⟨⟨R, H, -⟩, -⟩ := q; exact ⟨1676, by decide, H.pc.trans (pw1 e rfl)⟩
    | lw => obtain ⟨⟨R, H, -⟩, -⟩ := q; exact ⟨1682, by decide, H.pc.trans (pw1 e rfl)⟩
    | sw => obtain ⟨⟨R, H, -⟩, -⟩ := q; exact ⟨1684, by decide, H.pc.trans (pw1 e rfl)⟩
    | tm => obtain ⟨⟨R, H, -⟩, -⟩ := q; exact ⟨1710, by decide, H.pc.trans (pw1 e rfl)⟩
  · obtain ⟨b, q⟩ : ∃ b : C.Md, C.P4 b.p b.M (b.lg l) j v m l' := q
    cases j with
    | a => obtain ⟨⟨R, H, -⟩, -⟩ := q; exact ⟨3550, by decide, H.pc.trans (pw1 e rfl)⟩
    | b => obtain ⟨⟨R, H, -⟩, -⟩ := q; exact ⟨3555, by decide, H.pc.trans (pw1 e rfl)⟩
    | c =>
      rcases q with ⟨⟨R, H, -⟩ | ⟨R, H, -⟩, -⟩
      · exact ⟨3561, by decide, H.pc.trans (pw1 e rfl)⟩
      · exact ⟨3566, by decide, H.pc.trans (pw1 e rfl)⟩
    | d => obtain ⟨⟨R, H, -⟩, -⟩ := q; exact ⟨3571, by decide, H.pc.trans (pw1 e rfl)⟩
  · obtain ⟨b, q⟩ : ∃ b : C.Mr, C.P3 b.mm b.R0 (b.lg l) j v m l' := q
    cases j with
    | lc => obtain ⟨⟨R, H, -⟩, -⟩ := q; exact ⟨3687, by decide, H.pc.trans (pw1 e rfl)⟩
    | sc => obtain ⟨⟨R, H, -⟩, -⟩ := q; exact ⟨3689, by decide, H.pc.trans (pw1 e rfl)⟩
/-- **From such a collection's piece it comes to where the call was made from**, for it comes to none of the places. -/
theorem po_ret {M : Nat → UInt8} {o : Option Wn} {v : UInt64} {n : Nat} (hn : (73 ≤ n ∧ n ≤ 139) ∨ N1 ≤ n) (h : C1.Hr env1 D1 X1.a R0 m0)
    (q : Done D1 (pl ((g.C env1 D1 C1 X1.a R0 m0).PO M R0 l) ((g.C env1 D1 C1 X1.a R0 m0).QO l) o v) (at1 n)) : o = none ∧ Ret (at1 n) := by
  cases o with
  | some j =>
    exfalso
    obtain ⟨m, l', G, q, -, h3⟩ := q
    obtain ⟨w, hw, pc⟩ := po_pc h q
    have h3 : (rs n).m 1 = m.lay D1 G := h3
    have p := pc1 n
    rw [h3] at p
    have := wd_inj (p.symm.trans pc) (by have := (wuT (u1 n)).1; omega) (by have := (by decide : ∀ w ∈ pcO, w < 10000) w hw; omega)
    exact nO hn (this ▸ hw)
  | none =>
    obtain ⟨m, l', G, ⟨b, q⟩, h2, h3⟩ := q
    exact ⟨rfl, q3_ret (ogC h).2 ⟨m, l', G, q, h2, h3⟩⟩
end

section
variable {wt : Wt} {n : Nat} {y : Tst} {m0 : A} {ρ : UInt64 → UInt64}
/-- **Before it has looked at the flag it is on its way there.** -/
theorem at_73 (I : wt.Is L 0 κ0 X1 1 env1 m0 ρ y (rs 73)) : (∀ M r l, wt ≠ .p4 M r l) ∧ (∀ g R0 m l, wt ≠ .own g R0 m l) ∧ ∀ l, wt = .p1 l → Done D1 (C1.Q1 m0 l) (at1 73) := by
  have N : 158 < N1 := by unfold N1; omega
  refine ⟨?_, ?_, ?_⟩
  · rintro M r l rfl
    obtain ⟨⟨-, k, h⟩, -⟩ := (show Solo _ _ _ _ _ _ _ _ _ _ ∧ _ from I) |>.imp (·.mid) id
    obtain ⟨i, li, q⟩ := folA (d := 66) okO.ex rfl h
    have := ret_n (.inl ⟨by omega, li⟩) (q3_ret rfl q); omega
  · rintro g R0 m l rfl
    obtain ⟨⟨μ, S⟩, ⟨as, hr⟩, -⟩ := I
    obtain ⟨o, k, -, h⟩ := S.mid
    obtain ⟨i, li, q⟩ := folA (d := 66) as.ex rfl h
    have := ret_n (.inl ⟨by omega, li⟩) (po_ret (.inl ⟨by omega, li⟩) hr q).2; omega
  · rintro l rfl
    obtain ⟨-, S, -⟩ := I
    obtain ⟨-, k, h⟩ := S.mid
    obtain ⟨i, li, q⟩ := folA (d := 66) okO.ex rfl h
    have := q1_pc q; rw [u1A (by omega)] at this
    obtain rfl : i = 0 := by omega
    exact q
/-- **Once the program goes on it is at the end, and that is there only.** -/
theorem late (hn : N1 ≤ n) (j : J n y) (I : wt.Is L 0 κ0 X1 1 env1 m0 ρ y (rs n)) : wt.Dn X1 1 env1 (rs n) ∧ n = N1 := by
  have hn' : 158 + T0 ≤ n := by unfold N1 at hn; omega
  cases wt with
  | p1 l =>
    exfalso
    obtain ⟨-, S, -⟩ := I
    obtain ⟨-, k, h⟩ := S.mid
    obtain ⟨i, q⟩ := fol okO.ex hn' h
    have := q1_pc q
    have := (u1_ge (n := n + i) (by omega)).1; omega
  | look =>
    exfalso
    obtain ⟨K, g, ⟨hr, -⟩, -⟩ := I
    have u := (u1_ge hn).1
    rcases j.one with ⟨⟨_, q⟩, -⟩ | ⟨_, _, -, _, u2⟩
    · rw [hr] at q; cases q
    · omega
  | p4 M r l =>
    obtain ⟨S, -⟩ := I
    obtain ⟨-, k, h⟩ := S.mid
    obtain ⟨i, q⟩ := fol okO.ex hn' h
    have := ret_n (.inr (by omega)) (q3_ret rfl q)
    obtain rfl : i = 0 := by omega
    exact ⟨q, by omega⟩
  | own g R0 m l =>
    obtain ⟨⟨μ, S⟩, ⟨as, hr⟩, -⟩ := I
    obtain ⟨o, k, -, h⟩ := S.mid
    obtain ⟨i, q⟩ := fol as.ex hn' h
    obtain ⟨rfl, r⟩ := po_ret (.inr (by omega)) hr q
    have := ret_n (.inr (by omega)) r
    obtain rfl : i = 0 := by omega
    exact ⟨q, by omega⟩
end

/-! ## The first thread's collection sees it -/

/-- Where the words are that templates read, and the handlers'. -/
theorem visI {x : UInt64} (h : Cfg x ∨ Hw env1.fs x) : ∃ r ∈ TR1.take 7, r.1 ≤ x.toNat ∧ x.toNat < r.2 := h.elim
  (fun h => let ⟨r, a, b⟩ := DemoSt.trC h; ⟨r, (by decide : ∀ r ∈ DemoSt.TR.take 5, r ∈ TR1.take 7) r a, b⟩)
  fun h => let ⟨r, a, b⟩ := trH h; ⟨r, (by decide : ∀ r ∈ [(0x10200180, 0x10200198), (0x10210000, 0x10210FF8)], r ∈ TR1.take 7) r a, b⟩
theorem visQ {x : UInt64} (h : Cfg x ∨ Hw env1.fs x) : Qb x.toNat := by
  obtain ⟨r, hr, a, b⟩ := visI h
  refine ⟨?_, fun q hq => ?_⟩
  · have := (by decide : ∀ r ∈ TR1.take 7, r.2 ≤ 0x30000000) r hr; omega
  · have := (by decide : ∀ r ∈ TR1.take 7, ∀ q ∈ RX, r.2 ≤ q.1 ∨ q.2 ≤ r.1) r hr q hq; omega
section
variable {r : Nat → UInt64} {m1 : A} (hm : m1.mem = W) (h1 : r 18 = 0x10000000) (h2 : r 24 = 0x50000010) (h3 : r 25 = 0x50000010)
include hm h1 h2 h3
theorem gC_r : gb.C X0 r m1 = Cf ∧ Gb.ac X0 m1 = ac ∧ (Gb.m0 X0 r m1).mem = Mc := by
  refine ⟨DemoCo.gbC_eq (m' := mP) hm (h1.trans r0.1.symm) (h2.trans r0.2.1.symm) (h3.trans r0.2.2.symm), eac hm, ?_⟩
  show callM (Gb.wm X0 m1.mem) = _; rw [hm, mcW]
/-- The collector leaves what is none of its words. -/
theorem sw_rest {m5 : A} {ρ : UInt64 → UInt64} {q : Nat → Nat} {p : Nat} (S : SweptS (gb.C X0 r m1) (Gb.ac X0 m1) (Gb.m0 X0 r m1) m5 ρ q p) {b : Nat} (h : Qb b) : m5.mem b = m1.mem b := by
  obtain ⟨e1, e2, e3⟩ := gC_r hm h1 h2 h3
  rw [e1, e2] at S
  rw [S.rest b ?_ ?_ ?_ ?_ (fun i hi => inxQ (eax i hi) h) (fun i hi => inxQ (fax i hi) h) (fun i hi => inxQ (sax i hi) h), e3, hm]
  · exact mcQ h
  · exact fun q => by have := hG q; have := h.1; omega
  · exact fun q => by have := inG q; have := h.1; omega
  · exact fun q => by have q : Cf.sp - 16 ≤ b := q.1; rw [spf] at q; have := h.1; omega
  · intro c hc hb
    rcases rootsf hc with hc | hc
    · have := h.1; omega
    · obtain ⟨r, hr, r1, r2⟩ := rLx c hc; exact h.2 r hr (by omega)
/-- **The collection sees the second thread's stack.** -/
theorem sees : gb.Sees X1 1 env1 L X0 r m1 := by
  have hi : env1.hi = 0x25000010 := rfl
  have lo : env1.lo = 0x24F00000 := rfl
  have sp : X1.C.sp + 32 = 0x24FFFE10 := rfl
  obtain ⟨e1, e2, e3⟩ := gC_r hm h1 h2 h3
  refine ⟨fun y a b => ?_, ?_, fun y a b q => ?_, fun x h q => ?_, fun x h m5 ρ q p S => sw_rest hm h1 h2 h3 S (visQ h), fun y h => ?_⟩
  · rw [hi] at b; rw [lo] at a
    exact ⟨fun q => by have := hG q; omega, fun q => by have := inG q; omega, fun q => by unfold Gcr.Low at q; omega⟩
  · rw [hm]; decide +kernel
  · rw [hi] at b; rw [sp] at a
    obtain ⟨r, hr, c, d⟩ := inDg q
    have := (by decide +kernel : ∀ r ∈ DRg, r.2 ≤ 0x24FFFE10 ∨ 0x25000010 ≤ r.1) r hr; omega
  · obtain ⟨r, hr, a, b⟩ := visI h
    obtain ⟨q, hq, c, d⟩ := inDg q
    have := (by decide +kernel : ∀ r ∈ TR1.take 7, ∀ q ∈ DRg, r.2 ≤ q.1 ∨ q.2 ≤ r.1) r hr q hq; omega
  · rw [e1, e2, hi, sp] at *
    rcases h with ⟨a, b⟩ | ⟨x, h, rfl⟩
    · exact ⟨fun i hi => ouQ (fao i hi) a b, ouQ (by decide) a b⟩
    · exact ⟨fun i hi => inxQ (fax i (by omega)) (visQ h), inxQ (by decide) (visQ h)⟩
end

/-! ## What is asked -/

theorem dL : (d 42).1.1.reg 25 = 0 ∧ (read64 (d 42).1.1.mem (C1.ea 16) = 0x70000000 ∧ C1.lm (d 42).1.1.mem = 0x70001000) := dAll.2.2.2
/-- After the wait it finds room. -/
theorem e42 : (e 42).1.1.reg 25 = 0 ∧ read64 (e 42).1.1.mem (C1.ea 16) < C1.lm (e 42).1.1.mem := by
  have h1 : read64 (e 42).1.1.mem (C1.ea 16) = 0x70000000 := (rd_bytes (by decide +kernel) fun y hy => lay_out fun n => n ⟨(0x24FFFE10, 0x25000010), by decide, by
    rw [show C1.ea 16 = 0x24FFFEB0 by decide +kernel] at hy
    have hy : 0x24FFFEB0 ≤ y ∧ y < 0x24FFFEB0 + 8 := hy; exact ⟨by show 0x24FFFE10 ≤ y; omega, by show y < 0x25000010; omega⟩⟩).trans dL.2.1
  have h2 : C1.lm (e 42).1.1.mem = 0x70001000 := by
    refine Eq.trans ?_ dL.2.2
    unfold Rcx.lm
    exact congrArg (fun w => sarW w 1) (rd_bytes (by decide +kernel) fun y hy => lay_out fun n => n ⟨(0x26001038, 0x26001040), by decide, by
      rw [show C1.rb + 56 = 0x26001038 by decide +kernel] at hy; exact hy⟩)
  exact ⟨dL.1, by rw [h1, h2]; decide⟩

section
variable {P : Pth L 0 κ0 Zp rs ks}
/-- `Rw`: no word is asked for, for it never sleeps. -/
abbrev Rw0 : UInt64 → Prop := fun _ => False
theorem slp_no {n : Nat} {y : Tst} {S : UInt64} (j : J n y) (h : P.Slp 1 cl0 ts0 code' env1 ad n y S) : False := by
  rcases j.one with ⟨⟨_, q⟩, r, -⟩ | ⟨_, _, q, -⟩ <;> rcases h with ⟨_, _, hr, -⟩ | ⟨⟨_, hr⟩, hs, -⟩
  · rw [hr] at q; cases q
  · rw [r] at hs; cases hs
  · rw [hr] at q; cases q
  · rw [hr] at q; cases q
theorem wtg {i n : Nat} (h : P.Wtg 1 cl0 ts0 code' env1 ad i n) : i = 44 := (u1_lt (by decide)).mp (at_a.mp h.1.2.2)
/-- **What is asked of the steps while it waits holds.** -/
theorem wat (hJ : ∀ n, J n (P.X n)) : P.Wat 1 cl0 ts0 code' env1 ad Rw0 := by
  have jb : ∀ {n y}, P.Bt n y → J n y := fun {n y} b => (hJ n).tns b.1
  have jY : ∀ n, J n (P.Y n) := fun n => (hJ n).tns (P.tn n)
  have n73 : ∀ {n}, P.In 1 cl0 ts0 code' env1 ad n → u1 n ≠ 73 := fun h => by have := (in_u h).2; omega
  have on_ : ∀ {n}, u1 n ≠ 73 → Zp.act (rs n) 1 = .on := fun h => act_ne fun q => h ((pc73 _).mp q.2)
  have run : ∀ {n y}, P.In 1 cl0 ts0 code' env1 ad n → J n y → (y.s.th 1).pc = .run := fun {n y} h j => by
    rcases j.one with ⟨-, r, -⟩ | ⟨_, _, -, a, b⟩
    · exact r
    · have := (in_u h).2; omega
  exact {
    ok := ok
    hκ := DemoCo.κ0_put
    cn := by decide
    c16 := by decide
    start := by
      rcases (hJ 0).one with ⟨h, r, -⟩ | ⟨_, _, -, u, -⟩
      · exact ⟨h, r⟩
      · rw [u1A (by decide)] at u; omega
    on := fun n _ h _ => on_ (n73 h)
    trp := fun n out _ _ t => (no_trp t).elim
    cal := fun n y _ h _ b => by rw [run h (jb b)]; nofun
    aks := fun i n y ρ wt h k b I => by
      obtain rfl := wtg h
      have j := jb b
      by_cases u : u1 n = 73
      · obtain rfl := (u1_lt (by decide)).mp u
        obtain ⟨n4, no, d1⟩ := at_73 I
        refine ⟨fun l e => .inl ⟨d1 l e, _, act_lk ((pc73 73).mpr u), rfl⟩, fun M r l e => absurd e (n4 M r l), fun g R0 m l e => absurd e (no g R0 m l), ?_⟩
        rintro rfl K g' R0 M hr kk bg
        exfalso
        have bp : (∃ R, ((rs 73).m 1).pc = UInt64.ofNat (K.P + 4 * R) ∧ (R = 716 ∨ R = 744)) := by
          cases bg with
          | now F _ | poll F _ _ => obtain ⟨R, H, -⟩ := F; exact ⟨_, H.pc, .inl rfl⟩
          | wait F _ => obtain ⟨R, H, -⟩ := F; exact ⟨_, H.pc, .inr rfl⟩
        obtain ⟨R, pc, hR⟩ := bp
        rw [kk.jc.P, pc1] at pc
        have := wd_inj (b := 915 + R) (pc.trans (by show UInt64.ofNat (0x400404 + 4 * 658 + 4 * R) = _; congr 1; omega)) (by have := (wuT (u1 73)).1; omega) (by omega)
        rw [(wuT (u1 73)).2.1.mpr u] at this; omega
      · refine ⟨fun l _ => .inr ⟨fun q => u (q1_pc q), on_ u⟩, fun _ _ _ _ => on_ u, fun _ _ _ _ _ => on_ u, ?_⟩
        rintro rfl K g' R0 M hr kk bg
        exfalso
        obtain ⟨r, g1, hr1, -⟩ := j.one.resolve_left fun ⟨⟨_, q⟩, _⟩ => by rw [hr] at q; cases q
        have pcs : ∀ {R}, ((rs n).m 1).pc = UInt64.ofNat (K.P + 4 * R) → R = 716 ∨ R = 744 → R = 716 ∧ u1 n = 200 := fun {R} pc hR => by
          rw [kk.jc.P, pc1] at pc
          have := wd_inj (b := 915 + R) (pc.trans (by show UInt64.ofNat (0x400404 + 4 * 658 + 4 * R) = _; congr 1; omega)) (by have := (wuT (u1 n)).1; omega) (by omega)
          have w := wuT (u1 n)
          rcases hR with rfl | rfl
          · exact ⟨rfl, w.2.2.1.mp this⟩
          · exact absurd this w.2.2.2.1
        have at42 : u1 n = 200 → (rs n).m 1 = (e 42).1.1 := fun h => by
          obtain rfl : n = 158 + T0 + 42 := by have := u1_gt (n := n) (by omega); omega
          exact m1C 42
        cases bg with
        | now F h =>
          obtain ⟨R, H, -⟩ := F
          rw [at42 (pcs H.pc (.inl rfl)).2] at h; exact h e42.1
        | poll F _ h =>
          obtain ⟨R, H, -⟩ := F
          rw [at42 (pcs H.pc (.inl rfl)).2] at h; exact h e42.2
        | wait F _ =>
          obtain ⟨R, H, -⟩ := F
          have := (pcs H.pc (.inr rfl)).1; omega
    sees := fun i n y X m0 r' g m1 n' l _ b e => by
      have z := (jb b).z
      rw [e] at z
      obtain ⟨⟨rfl, rfl⟩, h0, h1, h2, h3⟩ := z
      exact sees h0 h1 h2 h3
    oth := fun i n _ k fr z nz => by
      have k0 : ks n = 0 := (ks2 n).resolve_right k
      refine (P.go n).own k0 z ?_
      have z' := (jY n).z
      generalize (P.Y n).p = p at fr z'
      cases p with
      | coll => exact fr.elim
      | flag X _ _ => obtain ⟨rfl, -⟩ := z'; exact koX nz
      | give X | p3 X => obtain ⟨⟨rfl, -⟩, -⟩ := z'; exact koX nz
      | _ => exact z'.elim
    nsn := fun n y S X0 m0 r' g m1 n' l h b _ => (slp_no (jb b) h).elim
    nsv := fun n y C g' X0 m0 r' g m1 n' l h _ b _ => (slp_no (P := P) (S := C.sp) (jb b) (.inl ⟨C, g', h, rfl⟩)).elim
    nth := fun n S h => (slp_no (jY n) h).elim
    own := fun n _ h _ s => by rw [run h (jY n)] at s; cases s
    sm := fun n _ _ t => (no_trp t).elim }
end
end DemoWt
end A64proof
