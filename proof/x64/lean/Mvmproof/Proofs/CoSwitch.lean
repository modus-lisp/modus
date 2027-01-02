import Mvmproof.Proofs.CoTrans

/-!
# `coroutine-transfer`, whole

`transfer_run`: a call of `coroutine-transfer` parks the running computation, enters the other one, and, when some later
switch comes back to where it saved itself, returns the value then in flight.
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof

section
variable {E : Env} {gc : Bool} {W W' : UInt64 → Prop} {G : Gc} {p p' : Gp} {M : Nat → UInt8} {P : Prog}

/-- Memory when `x` has parked itself on the way to `y`, `v` in flight. -/
def gone (G : Gc) (p : Gp) (x y v sp bp ip : UInt64) (M : Nat → UInt8) : Nat → UInt8 :=
  park1 G x sp (ctxWords (leave1 G p x y v M) (G.save x) sp (G.save x) bp ip)

/-- The switch back, `a` its registers and bases, `M` the memory: it goes on at the `save-ctx`, in the frame that has `z` bytes free
below its return address, and finds the invariant as it was, with a value in flight. -/
structure Home (E : Env) (gc : Bool) (W : UInt64 → Prop) (G : Gc) (p : Gp) (P : Prog) (b : Bases) (z : Nat) (a : Ans) (M : Nat → UInt8) : Prop where
  ip : P.lab (a.reg 0) = some (coTransfer, 169)
  bp : (a.reg 5).toNat + 8 = E.lo + z
  sp : (a.reg 4).toNat + 160 = (a.reg 5).toNat
  sb : (⟨a.fs, a.gs⟩ : Bases) = b
  nil : a.reg 15 = nilWord
  ga : GA E gc W G p b M (a.reg 12)
  val : readZ M (p.c2 + 7) 8 ≠ 195932341

theorem wr64 (M : Nat → UInt8) (a v : UInt64) : Mvmproof.write64 M a v = writeN M a v 8 := rfl

theorem park1_pt {x sp : UInt64} {M M' : Nat → UInt8} {y : Nat} (h : M y = M' y) : park1 G x sp M y = park1 G x sp M' y :=
  writeN_pt (writeN_pt (writeN_pt (writeN_pt (writeN_pt h))))
theorem ctx_pt {a sp bx bp ip : UInt64} {M M' : Nat → UInt8} {y : Nat} (h : M y = M' y) : ctxWords M a sp bx bp ip y = ctxWords M' a sp bx bp ip y :=
  writeN_pt (writeN_pt (writeN_pt (writeN_pt h)))
theorem enter1_pt {x : UInt64} {M M' : Nat → UInt8} {y : Nat} (h : M y = M' y) : enter1 G x M y = enter1 G x M' y := writeN_pt (writeN_pt h)
theorem enter2_pt {x : UInt64} {M M' : Nat → UInt8} {y : Nat} (h : M y = M' y) : enter2 G x M y = enter2 G x M' y := writeN_pt (writeN_pt (writeN_pt h))

theorem leave1_in (h : ∀ i : Nat, i < 8 → W (p.c2 + 7 + i.toUInt64)) (w : WSw W G) {x y v : UInt64} (hy : IdOk y) {q : UInt64} (hq : ¬ W q) :
    leave1 G p x y v M q.toNat = M q.toNat := by
  rw [leave1, writeN_in (w.last _ hy) hq, writeN_in h hq]
theorem ctx_in (w : WSw W G) {x sp bx bp ip : UInt64} (hx : IdOk x) {q : UInt64} (hq : ¬ W q) : ctxWords M (G.save x) sp bx bp ip q.toNat = M q.toNat := by
  have s := w.save x hx
  have s0 : In8 W (G.save x) := by have := s 0 (by simp); rwa [UInt64.add_zero] at this
  rw [ctxWords, wr64, writeN_in (s _ (by simp)) hq, wr64, writeN_in (s _ (by simp)) hq, wr64, writeN_in (s _ (by simp)) hq, wr64, writeN_in s0 hq]
theorem park1_in (w : WSw W G) {x sp : UInt64} (hx : IdOk x) {q : UInt64} (hq : ¬ W q) : park1 G x sp M q.toNat = M q.toNat := by
  obtain ⟨s0, s⟩ := w.scan x hx
  rw [park1, writeN_in s0 hq, writeN_in (s _ (by simp)) hq, writeN_in (s _ (by simp)) hq, writeN_in (s _ (by simp)) hq, writeN_in (s _ (by simp)) hq]

theorem save_nt (g : GI E gc W G p fs M) {x : UInt64} (hx : IdOk x) : (G.save x).toNat < 2 ^ 63 := by
  unfold Gc.save; rw [nt_shr1]; have := toNat_lt64 (G.c + (mulW x 128 + 512)); omega

theorem ctx_sp {a sp bx bp ip : UInt64} (ha : a.toNat < 2 ^ 63) : readZ (ctxWords M a sp bx bp ip) a 8 = sp := by
  have e : ∀ o : UInt64, o.toNat < 2 ^ 62 → (a + o).toNat = a.toNat + o.toNat := fun o ho => nt_add (by omega)
  have q1 := e 0x18 (by decide); have q2 := e 0x38 (by decide); have q3 := e 0x28 (by decide)
  simp only [UInt64.reduceToNat] at q1 q2 q3
  rw [readZ_8, ctxWords, rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), read64_write64]

/-- A call of `coroutine-transfer` in `x` with a live `y` and a value. -/
theorem transfer_run (H : Fns P) {A : Act} {K : Nat → Bool} {z : Nat} {x y v va sp bp ip : UInt64}
    (h0 : A.stack = []) (hh : A.hd = A.hd0) (hz : 6400 ≤ z) (hy : K 0 = false ∧ A.s.reg 0 = y) (hv : K 1 = false ∧ A.s.reg 1 = v)
    (h17 : K 17 = false ∧ A.s.reg 17 = va) (h18 : K 18 = false) (h19 : K 19 = false ∧ A.s.reg 19 = nilWord)
    (hna : readZ A.s.mem (A.sb.fs + nargsA) 4 = 2) (g : GA E gc W G p A.sb A.s.mem va) (c : CtlOk G A.s.mem x y)
    (g' : GA E gc W' G p' ⟨sarW (G.dlt y) 1, A.sb.gs⟩ A.s.mem va) (hp : Pass W A.sb.fs W' (sarW (G.dlt y) 1))
    (lb : P.lab ip = some (coTransfer, 169)) (hbp : bp.toNat + 8 = E.lo + z) (hsp : sp.toNat + 160 = bp.toNat) (hs : sp.toNat < 2 ^ 61)
    (hk : ∀ y, (E.kern A.w.length).wr y ≠ none → ∃ a, E.O a ∧ a.toNat = y) (has : E.lo ≤ ((E.kern (A.w.length + 1)).reg 4).toNat → E.Held (z - 176) (E.kern (A.w.length + 1))) :
    ∃ M1, (∀ q : UInt64, ¬ CcW A.sb.fs q → M1 q.toNat = enter1 G y (gone G p x y v sp bp ip A.s.mem) q.toNat) ∧
      (Refused (E.kern A.w.length) (G.call y) M1 ∧ Runs E P gc coTransfer 0 z A K (.off (.call (G.call y) M1 :: A.w)) ∨
      ∃ M2, (∀ q : UInt64, ¬ CcW A.sb.fs q → ¬ CcW (sarW (G.dlt y) 1) q →
          M2 q.toNat = enter2 G y (enter1 G y (gone G p x y v sp bp ip A.s.mem)) q.toNat) ∧
        let w := .away (G.save y) (loadR G y M2 va (A.s.reg 18)) (Mvmproof.write64 M2 schedLock 0) ⟨sarW (G.dlt y) 1, A.sb.gs⟩ :: .call (G.call y) M1 :: A.w
        let a := E.kern (A.w.length + 1)
        let M' := a.oput (Mvmproof.write64 M2 schedLock 0)
        Runs E P gc coTransfer 0 z A K (.off w) ∧
        (∀ W1 p1, Home E gc W1 G p1 P A.sb z a M' → ∃ s K', Runs E P gc coTransfer 0 z A K (.moved a.mv (.ret s K' A.sb w)) ∧
          (K' 16 = false ∧ s.reg 16 = readZ M' (p1.c2 + 7) 8) ∧ (K' 17 = false ∧ s.reg 17 = a.reg 12) ∧ (K' 18 = false ∧ s.reg 18 = a.reg 14) ∧
          (K' 19 = false ∧ s.reg 19 = nilWord) ∧ ∀ q : UInt64, ¬ CcW A.sb.fs q → s.mem q.toNat = writeN M' (p1.c2 + 7) nilWord 8 q.toNat)) := by
  have hF : P.fn coTransfer = some coTransferF := H (coTransfer, coTransferF) (by simp [Co.all])
  have S9 := s9_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) H
  obtain ⟨or, t, t0, t1, t2, tc, tm, ⟨e4, t4, t4'⟩, t17, t18, t19, u0, u1, ⟨e2, u2, u2'⟩, ts⟩ :=
    tA_cs (r := A.s.reg) (M := A.s.mem) (b := A.sb) (by rw [h17.2]; exact g) (by rw [hy.2]; exact c)
  have r0 : Rep1 (Λv (Lam E gc W G p) A.sb A.s.reg A.s.mem) A coTransferF.n (Sy.enter coTransferF 2) A K := Rep1.enter (by decide) h0
    (fun i hi => by
      have hi' : i = 0 ∨ i = 1 ∨ i = 17 ∨ i = 18 := by omega
      rcases hi' with rfl | rfl | rfl | rfl
      · exact ⟨hy.1, rfl⟩
      · exact ⟨hv.1, rfl⟩
      · exact ⟨h17.1, rfl⟩
      · exact ⟨h18, rfl⟩) h19.1 h19.2 hna fun _ _ => rfl
  obtain ⟨A1, K1, R1, f1, r1⟩ := seg_goes (z := z) hF S9 Λv.ok g.cc r0 (pc := 0) (fuel := 3000) t0 (by omega) tc
  rw [t1] at r1
  have a4 := R1.r 4 _ t4; rw [t4'] at a4
  have a17 := R1.r 17 _ t17; have a18 := R1.r 18 _ t18; have a19 := R1.r 19 _ t19
  have s0 := R1.sl 0 _ u0; have s1 := R1.sl 1 _ u1; have s2 := R1.sl 2 _ u2; rw [u2'] at s2
  have st1 : A1.stack = [] := List.length_eq_zero_iff.mp (R1.st.len.trans (by rw [ts]; rfl))
  have m1 : ∀ q : UInt64, ¬ CcW A.sb.fs q → A1.s.mem q.toNat = leave1 G p x y v A.s.mem q.toNat := fun q hq => by
    rw [R1.m q hq, tm, hy.2, hv.2]
  -- the `save-ctx`
  have ix := c.ix; have iy := c.iy
  let M3 := ctxWords A1.s.mem (G.save x) sp (G.save x) bp ip
  let A2 : Act := { A1 with s := ({ A1.s with mem := ctxWords A1.s.mem (A1.s.reg 4) sp (A1.s.reg 4) bp ip }.set 4 0).clobber }
  have m3 : A2.s.mem = M3 := by show ctxWords A1.s.mem (A1.s.reg 4) sp (A1.s.reg 4) bp ip = _; rw [a4.2]
  have g3 : GA E gc W G p A.sb M3 va := g.keep fun q h1 h2 => by
    show ctxWords _ _ _ _ _ _ _ = _
    rw [ctx_in g.sw ix h2, m1 q h1, leave1_in g.gi.v2 g.sw iy h2]
  have sv : readZ M3 (G.save x) 8 = sp := ctx_sp (save_nt g.gi ix)
  let xb : Nat → UInt64 := fun i => if i = 0 then y else if i = 1 then v else if i = 2 then x else A.s.reg i
  have r2 : Rep1 (Λv (Lam E gc W G p) A.sb xb M3) A2 coTransferF.n (syAt coTransferF [(4, .k 0)] 3) A2 (kSave 4 K1) := by
    refine Rep1.mid st1 ?_ ⟨⟨?_, a17.2⟩, ⟨?_, a18.2⟩, ?_, a19.2⟩ ?_ fun q _ => by rw [m3]; rfl
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq; exact ⟨by simp [kSave], rfl⟩
    · simp [kSave, a17.1]
    · simp [kSave, a18.1]
    · simp [kSave, a19.1]
    · intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact s0.trans (congrArg some hy.2)
      · exact s1.trans (congrArg some hv.2)
      · exact s2
  have sb2 : A2.sb = A.sb := R1.sb
  obtain ⟨bc, bm⟩ := tB_cs (E := E) (gc := gc) (W := W) (G := G) (p := p) (b := A.sb) (M := M3) (r := xb) (by rw [show xb 17 = va from h17.2]; exact g3) (by exact ix)
    (by rw [show xb 2 = x from rfl, sv]; exact hs)
  obtain ⟨A3, K3, R3, f3, r3⟩ := seg_goes (z := z) hF (Λ := Lam E gc W G p) (gc := gc) S9 (by rw [sb2]; exact Λv.ok) (by rw [sb2]; exact g.cc) r2 (r := tB) (pc := 170) (fuel := 3000) (or := [])
    (by kernel_rfl) (by show 5208 ≤ z; omega) (by rw [sb2]; exact bc)
  have b0 := R3.r 0 _ rfl; have b17 := R3.r 17 _ rfl; have b18 := R3.r 18 _ rfl; have b19 := R3.r 19 _ rfl
  have bs0 := R3.sl 0 _ rfl; have bs1 := R3.sl 1 _ rfl; have bs2 := R3.sl 2 _ rfl
  have st3 : A3.stack = [] := List.length_eq_zero_iff.mp R3.st.len
  have na3 := R3.na _ rfl
  have sb3 : A3.sb = A.sb := R3.sb.trans sb2
  have w3 : A3.w = A.w := R3.w.trans R1.w
  have hd3 : A3.hd = A.hd := R3.hd.trans R1.hd
  have m4 : ∀ q : UInt64, ¬ CcW A.sb.fs q → A3.s.mem q.toNat = gone G p x y v sp bp ip A.s.mem q.toNat := fun q hq => by
    rw [R3.m q (by rw [sb2]; exact hq), bm, show xb 2 = x from rfl, sv]
    exact park1_pt (ctx_pt (m1 q hq))
  have mW : ∀ q : UInt64, ¬ CcW A.sb.fs q → ¬ W q → A3.s.mem q.toNat = A.s.mem q.toNat := fun q h1 h2 => by
    rw [m4 q h1, gone, park1_in g.sw ix h2, ctx_in g.sw ix h2, leave1_in g.gi.v2 g.sw iy h2]
  have oS : ∀ o ∈ [(0 : UInt64), 0x18, 0x38, 0x28], ∀ i : Nat, i < 8 → E.O (A1.s.reg 4 + o + i.toUInt64) := fun o ho i hi => by
    rw [a4.2]; exact (g.gi.w _ (g.sw.save x ix o ho i hi)).1
  have go : ∀ R, Runs E P gc coTransfer 206 z A3 K3 R → Runs E P gc coTransfer 0 z A K R := fun R hR =>
    r1 R (.saveCtx (sp := sp) (bp := bp) (ip := ip) hF f1 rfl (by decide) a4.1 a4.1 oS lb hbp (by rw [st1]; exact hsp) (r3 R hR))
  -- the call of `%co-enter`
  have dz : down coTransferF.n A3.stack.length z = z - 176 := by rw [st3]; show z - 16 - 160 - 0 = _; rw [Nat.sub_zero, Nat.sub_sub]
  obtain ⟨M1, n1, alt⟩ := enter_run (E := E) (gc := gc) (W := W) (W' := W') (G := G) (p := p) (p' := p') H (A := A3.sub coTransferF.n) (K := fun v => K3 v || spilled v)
    (z := down coTransferF.n A3.stack.length z) (x := y) (va := va) rfl (by rw [dz]; omega) ⟨by rw [b0.1]; rfl, b0.2⟩ iy ⟨by rw [b17.1]; rfl, b17.2.trans h17.2⟩ (by rw [b18.1]; rfl)
    ⟨by rw [b19.1]; rfl, b19.2⟩ (by show readZ A3.s.mem (A3.sb.fs + nargsA) 4 = 1; rw [R3.sb]; exact na3) (by show GA E gc W G p A3.sb A3.s.mem va; rw [sb3]; exact g.keep mW)
    (by show GA E gc W' G p' ⟨_, A3.sb.gs⟩ A3.s.mem va; rw [sb3]; exact g'.pass hp mW) (by show Pass W A3.sb.fs W' _; rw [sb3]; exact hp)
    (by show ∀ y, (E.kern A3.w.length).wr y ≠ none → _; rw [w3]; exact hk)
  have n1' : ∀ q : UInt64, ¬ CcW A.sb.fs q → M1 q.toNat = enter1 G y (gone G p x y v sp bp ip A.s.mem) q.toNat := fun q hq =>
    (n1 q (by show ¬ CcW A3.sb.fs q; rw [sb3]; exact hq)).trans (enter1_pt (m4 q hq))
  refine ⟨M1, n1', ?_⟩
  have cX : ∀ R, R.quits → Runs E P gc coEnter 0 (down coTransferF.n A3.stack.length z) (A3.sub coTransferF.n) (fun v => K3 v || spilled v) R →
      Runs E P gc coTransfer 0 z A K R := fun R q hR => go R (.callX hF f3 rfl hR q)
  rcases alt with ⟨a1, a2⟩ | ⟨M2, B, KB, n2, a1, a2⟩
  · refine .inl ⟨by rw [← w3]; exact a1, ?_⟩
    have := cX (.off _) trivial a2
    rwa [show (A3.sub coTransferF.n).w = A.w from w3] at this
  · have ew : (A3.sub coTransferF.n).w = A.w := w3
    have eb : (A3.sub coTransferF.n).sb = A.sb := sb3
    have e18 : (A3.sub coTransferF.n).s.reg 18 = A.s.reg 18 := b18.2
    have eh : (A3.sub coTransferF.n).hd = A.hd := hd3
    rw [ew, eb, e18] at a1 a2
    rw [eh] at a2
    refine .inr ⟨M2, fun q h1 h2 => (n2 q (by rw [eb]; exact h1) h2).trans (enter2_pt (enter1_pt (m4 q h1))), cX (.off _) trivial a1, fun W1 p1 h => ?_⟩
    have aw := go _ (.callA hF f3 rfl (a2 (dz ▸ has (by have := h.bp; have := h.sp; omega))))
    let a := E.kern (A.w.length + 1)
    let M' := a.oput (Mvmproof.write64 M2 schedLock 0)
    let w := Ev.away (G.save y) (loadR G y M2 va (A.s.reg 18)) (Mvmproof.write64 M2 schedLock 0) ⟨sarW (G.dlt y) 1, A.sb.gs⟩ :: .call (G.call y) M1 :: A.w
    let A4 : Act := ((A3.mv a.mv).back2 a.reg M' ⟨a.fs, a.gs⟩ 0 A.hd w).set 4 2
    let xc : Nat → UInt64 := fun i => if i = 0 then a.mv y else if i = 1 then a.mv v else if i = 2 then a.mv x else if i = 17 then a.reg 12 else a.reg 14
    obtain ⟨or, t, t0, t1, t2, tc, tm, ⟨e16, t16, t16'⟩, t17, t18, t19, ts⟩ := tC_cs (b := A.sb) (r := xc) (M := M') (by exact h.ga) h.val
    have r4 : Rep1 (Λv (Lam E gc W1 G p1) A.sb xc M') A4 coTransferF.n (syAt coTransferF [(4, .k 2)] 3) A4 (fun v => (kBack2 K3 v || v == 16) && v != 4) := by
      refine Rep1.mid (by show (A3.stack.map _).drop _ = []; rw [st3]; exact List.drop_nil) ?_ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, h.nil⟩ ?_ fun q _ => rfl
      · intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq; exact ⟨rfl, rfl⟩
      · intro i hi
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact congrArg (Option.map a.mv) bs0
        · exact congrArg (Option.map a.mv) bs1
        · exact congrArg (Option.map a.mv) bs2
    have sb4 : A4.sb = A.sb := h.sb
    obtain ⟨A5, K5, R5, f5, r5⟩ := seg_goes (z := z) hF (Λ := Lam E gc W1 G p1) (gc := gc) (s9_ok H) (by rw [sb4]; exact Λv.ok) (by rw [sb4]; exact g.cc) r4 (pc := 170) (fuel := 3000) t0
      (by omega) (by rw [sb4]; exact tc)
    rw [t1] at r5
    have c16 := R5.r 16 _ t16; rw [t16'] at c16
    have h5 : A5.hd = A5.hd0 := by rw [R5.hd, R5.hd0]; exact hh.trans (R3.hd0.trans R1.hd0).symm
    have fin := Runs.resume (ρ := a.mv) (p := 169) (q := 4) (len := 0) hF (by unfold Fits; rw [h0]; show 160 + 8 + 8 * 0 + 40 ≤ z; omega) aw (Nat.le_refl _) (R3.hd0.trans R1.hd0) rfl (by decide)
      h.ip h.bp (Nat.zero_le _) h.sp (r5 _ (.ret hF f5 rfl h5)) nofun
    rw [show A5.sb = A.sb from R5.sb.trans sb4, show A5.w = w from R5.w] at fin
    exact ⟨_, _, fin, c16, R5.r 17 _ t17, R5.r 18 _ t18, R5.r 19 _ t19, fun q hq => by rw [R5.m q (by rw [sb4]; exact hq), tm]⟩
end
end Mvmproof.Co
