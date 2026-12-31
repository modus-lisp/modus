import A64proof.Proofs.WayBack

/-!
# The way back without a collection, among the others

The thread is out of the handshake's piece at the entry (`cm`), and nobody has the flag.

* `All.room`: it has not waited, and its limit was 0, as a poll makes it: the block's limit says that there is room.  `All.full`: it says that there is none, and the second piece begins as in `All.second`.
* `All.room'`, `All.full'`: it has waited, and x24 and x25 are new.
* `Solo.none`: at the end of the way back it is the program again, as it was at the call but for x16, x24 and x25.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc
section
variable {L : Wl} {i c0 : Nat} {K : Sf} {g g' : Gh} {s : Stw.S} {w : Ws} {R : Nat → Rl} {κ : Nat → Ans} {D E : Nat → Prop} {C : Rcx} {m0 : A64proof.A} {l : List KEv} {M : Nat → UInt8} {R0 : Nat → UInt64} {c : Nat}
variable {U : A64proof.A × List KEv → UInt64 → Prop}

/-- Where the thread is, for the ways from there. -/
theorem Rcx.Jc.pt (J : C.Jc K m0) {m : A64proof.A} (h : K.F g' c m) (e : 658 + c = 1376 + p) : ∃ R1, Pt (C.A + 4 * 1376) C.z p m.mem R1 m ∧ (∀ k, k < 31 → R1 k = m.reg k) ∧ K.Fc g' c R1 (fun i => read64 m.mem (K.w i)) := by
  obtain ⟨R1, H, -, -, -, f⟩ := h
  have H' : Pt K.P K.z c m.mem R1 m := H
  rw [J.z] at H'
  exact ⟨R1, H'.next (by rw [J.P]; omega), fun k q => (H.reg _ (by omega)).symm.trans (by unfold _root_.A64proof.A.rs; rw [ite_eq_right (by omega)]), f⟩
theorem Rcx.Jc.pt' (J : C.Jc K m0) {m : A64proof.A} (h : K.F g' 716 m) : ∃ R1, Pt (C.A + 4 * 1374) C.z 0 m.mem R1 m ∧ (∀ k, k < 31 → R1 k = m.reg k) ∧ R1 31 = UInt64.ofNat C.sp + 64 := by
  obtain ⟨R1, H, -, -, -, f⟩ := h
  have H' : Pt K.P K.z 716 m.mem R1 m := H
  rw [J.z] at H'
  exact ⟨R1, H'.next (by rw [J.P]), fun k q => (H.reg _ (by omega)).symm.trans (by unfold _root_.A64proof.A.rs; rw [ite_eq_right (by omega)]), (show R1 31 = K.sp from f).trans J.sp⟩
/-- x18 is as at the call. -/
theorem Rcx.Jc.r18 (J : C.Jc K m0) (u : K.u = 3) {m : A64proof.A} (h : K.F g' c m) : m.reg 18 = m0.reg 18 := by
  obtain ⟨R1, H, -, k, -, -⟩ := h
  have q : 18 ∈ Sf.krs K.u := by rw [u]; decide
  exact ((H.reg 18 (by decide)).trans (k 18 q)).trans (J.k 18 (by decide)).symm

/-- **No collection**: its limit was 0, and by the block's there is room. -/
theorem All.room (A : All L c0 s w R) (hi : i < 16) (hr : R i = .prog g) (hp : (s.th i).pc = .run) (h : K.F g' 716 (w.m i)) (a : Aps L D E i) (e1 : C.code = L.code) (e2 : C.base = L.base) (hc : C.EntC) (hw : C.BakC)
    (h2 : @Rcx.I2 ⟨D, E⟩ C) (h4 : @Rcx.I4 ⟨D, E⟩ C) (J : C.Jc K m0) (T : C.Thr w.mem) (h25 : (w.m i).reg 25 = 0) (lt : read64 w.mem (C.ea 16) < C.lm w.mem) :
    Solo L c0 D E (Und1 D E κ L.code L.base (C.Q4 w.mem (upd (w.m i).reg 25 (C.lm w.mem)) (w.lg i))) i s w R := by
  obtain ⟨R1, H, r, h31⟩ := J.pt' h
  refine Solo.of ?_ A hi hr hp a
  rw [← e1, ← e2]
  letI : _root_.A64proof.Gcr.Oth := ⟨D, E⟩
  refine RchK.bind (way_lim h4 h2 hc hw T H ((r 25 (by decide)).trans h25)).kt fun m2 l2 ⟨⟨R2, H2, b, q⟩, el⟩ => ?_
  subst el
  exact way_back h4 hw H2 ((q 31 (by decide) (by decide)).trans h31) ⟨(q 18 (by decide) (by decide)).trans (r 18 (by decide)), (q 24 (by decide) (by decide)).trans (r 24 (by decide)), b⟩ (by rw [b]; exact lt)

/-- By the block's limit there is none: the second piece. -/
theorem All.full (A : All L c0 s w R) (hi : i < 16) (hr : R i = .prog g) (hp : (s.th i).pc = .run) (h : K.F g' 716 (w.m i)) (a : Aps L D E i) (e1 : C.code = L.code) (e2 : C.base = L.base) (hc : C.EntC) (hw : C.BakC)
    (h2 : @Rcx.I2 ⟨D, E⟩ C) (h4 : @Rcx.I4 ⟨D, E⟩ C) (J : C.Jc K m0) (n2 : C.Now2 w.mem) (c1 : read64 w.mem (C.i2 2) = 0) (h25 : (w.m i).reg 25 = 0) (ge : ¬ read64 w.mem (C.ea 16) < C.lm w.mem) (hR : R0 = upd (w.m i).reg 25 (C.lm w.mem)) :
    Solo L c0 D E (Und D E κ L.code L.base (C.X2 w.mem R0 (w.lg i)) (C.Y2 w.mem R0 (w.lg i)) (C.Q2 κ w.mem R0 (w.lg i))) i s w R ∧
      Loop D E κ L.code L.base (C.X2 w.mem R0 (w.lg i)) (C.Y2 w.mem R0 (w.lg i)) (C.Q2 κ w.mem R0 (w.lg i)) := by
  obtain ⟨R1, H, r, h31⟩ := J.pt' h
  rw [← e1, ← e2]
  refine ⟨?_, by letI : _root_.A64proof.Gcr.Oth := ⟨D, E⟩; exact way_loop h2 hc n2 c1⟩
  rw [e1, e2]
  refine Solo.ofL ?_ A hi hr hp a
  rw [← e1, ← e2]
  letI : _root_.A64proof.Gcr.Oth := ⟨D, E⟩
  refine RchK.bind (way_lim h4 h2 hc hw n2.thr H ((r 25 (by decide)).trans h25)).kt fun m2 l2 ⟨⟨R2, H2, b, q⟩, el⟩ => ?_
  subst el
  refine way_full h4 h2 hc hw H2 ((q 31 (by decide) (by decide)).trans h31) (fun k hk => ?_) (by rw [b]; exact ge)
  subst hR
  by_cases e : k = 25
  · subst e; exact b
  · obtain ⟨n1, n2⟩ := (by decide : ∀ i ∈ [5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], i < 31 ∧ (i ≠ 25 → i ∉ [15, 16, 25])) k hk
    unfold upd; rw [ite_eq_right e]; exact (q k (by omega) (n2 e)).trans (r k n1)

/-- Memory when the wish has been reckoned anew, `a` having been x24. -/
def Rcx.wM (C : Rcx) (M : Nat → UInt8) (a b : UInt64) : Nat → UInt8 := write64 M (C.ea 16) (C.wish M a b)
theorem Rcx.wM_16 {a b : UInt64} : read64 (C.wM M a b) (C.ea 16) = C.wish M a b := read64_write64 _ _ _
/-- The rest of the frame stays. -/
theorem Rcx.wM_fr (hl : C.Loc) {a b : UInt64} {n : Nat} (hn : n < 28) (e : n ≠ 16) : read64 (C.wM M a b) (C.ea n) = read64 M (C.ea n) :=
  rd_apart (hl.tp 16 (by decide)) (hl.tp n (by omega)) (hl.apn (by omega) (by decide) e)
section
variable [_root_.A64proof.Gcr.Oth]
theorem Rcx.I4.rd (h : C.I4) (h2 : C.I2) {a b : UInt64} {n : Nat} (hn : n < 11) : read64 (C.wM M a b) (C.i2 n) = read64 M (C.i2 n) := rd_apart (h.loc.tp 16 (by decide)) (h2.ln n hn) (h.ap n hn)
/-- And what the second piece finds in memory. -/
theorem Rcx.I4.now (h : C.I4) (h2 : C.I2) {a b : UInt64} (n : C.Now2 M) : C.Now2 (C.wM M a b) :=
  ⟨(h.rd h2 (by decide)).trans n.sn,
   ⟨by rw [show readZ (C.wM M a b) 0x10000FF8 4 = readZ M 0x10000FF8 4 from readZ_agree fun i hi => wr_out (h.loc.tp 16 (by decide)) ((h.ap 5 (by decide)).not (Bw.of (h2.ln 5 (by decide)) (by omega)))]; exact n.thr.gate,
    (h.rd h2 (n := 7) (by decide)).trans n.thr.v0, (h.rd h2 (n := 8) (by decide)).trans n.thr.v1, (h.rd h2 (n := 9) (by decide)).trans n.thr.v2, n.thr.n0⟩,
   (h.rd h2 (by decide)).trans n.da, n.n0, by rw [h.rd h2 (by decide)]; exact n.ar, n.first⟩
end

/-- **No collection**: it has waited, and there is room now. -/
theorem All.room' (A : All L c0 s w R) (hi : i < 16) (hr : R i = .prog g) (hp : (s.th i).pc = .run) (h : K.F g' 744 (w.m i)) (a : Aps L D E i) (e1 : C.code = L.code) (e2 : C.base = L.base) (hw : C.BakC)
    (h4 : @Rcx.I4 ⟨D, E⟩ C) (J : C.Jc K m0) (lt : C.wish w.mem (m0.reg 24) ((w.m i).reg 24) < (w.m i).reg 25) :
    Solo L c0 D E (Und1 D E κ L.code L.base (C.Q4 (C.wM w.mem (m0.reg 24) ((w.m i).reg 24)) (w.m i).reg (w.lg i))) i s w R := by
  obtain ⟨R1, H, r, -, f31, f13⟩ := J.pt (p := 26) h rfl
  have h31 : R1 31 = UInt64.ofNat C.sp + 64 := (show R1 31 = K.sp from f31).trans J.sp
  refine Solo.of ?_ A hi hr hp a
  rw [← e1, ← e2]
  letI : _root_.A64proof.Gcr.Oth := ⟨D, E⟩
  refine RchK.bind (way_wish h4 hw H h31).kt fun m2 l2 ⟨⟨R2, H2, q⟩, el⟩ => ?_
  subst el
  have H2 := H2.of (show _ = C.wM w.mem (m0.reg 24) ((w.m i).reg 24) by rw [show R1 13 = m0.reg 24 from f13.trans J.k13.symm, r 24 (by decide)]; rfl)
  exact way_back h4 hw H2 ((q 31 (by decide) (by decide)).trans h31) ⟨(q 18 (by decide) (by decide)).trans (r 18 (by decide)), (q 24 (by decide) (by decide)).trans (r 24 (by decide)), (q 25 (by decide) (by decide)).trans (r 25 (by decide))⟩
    (by rw [Rcx.wM_16, q 25 (by decide) (by decide), r 25 (by decide)]; exact lt)
/-- There is still none: the second piece. -/
theorem All.full' (A : All L c0 s w R) (hi : i < 16) (hr : R i = .prog g) (hp : (s.th i).pc = .run) (h : K.F g' 744 (w.m i)) (a : Aps L D E i) (e1 : C.code = L.code) (e2 : C.base = L.base) (hc : C.EntC) (hw : C.BakC)
    (h2 : @Rcx.I2 ⟨D, E⟩ C) (h4 : @Rcx.I4 ⟨D, E⟩ C) (J : C.Jc K m0) (n2 : C.Now2 w.mem) (c1 : read64 w.mem (C.i2 2) = 0) (ge : ¬ C.wish w.mem (m0.reg 24) ((w.m i).reg 24) < (w.m i).reg 25) (hM : M = C.wM w.mem (m0.reg 24) ((w.m i).reg 24)) :
    Solo L c0 D E (Und D E κ L.code L.base (C.X2 M (w.m i).reg (w.lg i)) (C.Y2 M (w.m i).reg (w.lg i)) (C.Q2 κ M (w.m i).reg (w.lg i))) i s w R ∧
      Loop D E κ L.code L.base (C.X2 M (w.m i).reg (w.lg i)) (C.Y2 M (w.m i).reg (w.lg i)) (C.Q2 κ M (w.m i).reg (w.lg i)) := by
  obtain ⟨R1, H, r, -, f31, f13⟩ := J.pt (p := 26) h rfl
  have h31 : R1 31 = UInt64.ofNat C.sp + 64 := (show R1 31 = K.sp from f31).trans J.sp
  subst hM
  rw [← e1, ← e2]
  refine ⟨?_, by letI : _root_.A64proof.Gcr.Oth := ⟨D, E⟩; exact way_loop h2 hc (h4.now h2 n2) ((h4.rd h2 (by decide)).trans c1)⟩
  rw [e1, e2]
  refine Solo.ofL ?_ A hi hr hp a
  rw [← e1, ← e2]
  letI : _root_.A64proof.Gcr.Oth := ⟨D, E⟩
  refine RchK.bind (way_wish h4 hw H h31).kt fun m2 l2 ⟨⟨R2, H2, q⟩, el⟩ => ?_
  subst el
  have H2 := H2.of (show _ = C.wM w.mem (m0.reg 24) ((w.m i).reg 24) by rw [show R1 13 = m0.reg 24 from f13.trans J.k13.symm, r 24 (by decide)]; rfl)
  refine way_full h4 h2 hc hw H2 ((q 31 (by decide) (by decide)).trans h31) (fun k hk => ?_) (by rw [Rcx.wM_16, q 25 (by decide) (by decide), r 25 (by decide)]; exact ge)
  obtain ⟨n1, n2⟩ := (by decide : ∀ i ∈ [5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], i < 31 ∧ i ∉ [16]) k hk
  exact (q k (by omega) n2).trans (r k n1)

/-- **The thread is back in the program, and nothing has been collected**: registers, SP and address are those of a return from the call `m0`, but for x16, x24 and x25; memory is as it was, but for what others have written.
`fr`: the frame has the registers of the call, but for x16. -/
theorem Solo.none (S : Solo L c0 D E U i s w R) (d : Done D (C.Q4 M R0 l) (w.m i, w.lg i)) (sp : m0.sp = UInt64.ofNat C.sp + 304) (x18 : R0 18 = m0.reg 18) (fr : ∀ n, n < 28 → n ≠ 16 → read64 M (C.ea n) = m0.rs (frO.getD n 0)) :
    ((∃ g, R i = .prog g) ∧ (s.th i).pc = .run ∧ All L c0 s w R) ∧ (∀ r, r < 31 → r ≠ 16 → r ≠ 24 → r ≠ 25 → (w.m i).reg r = m0.reg r) ∧
      ((w.m i).reg 16 = read64 M (C.ea 16) ∧ (w.m i).reg 24 = R0 24 ∧ (w.m i).reg 25 = R0 25) ∧ (w.m i).sp = m0.sp ∧ (w.m i).pc = m0.reg 30 ∧ ((w.m i).tp, (w.m i).q) = C.z ∧ ∀ y, ¬ D y → w.mem y = M y := by
  obtain ⟨m', l', g1, q, -, e⟩ := d
  have e : w.m i = m'.lay D g1 := e
  refine ⟨⟨S.pr, S.run, S.all⟩, fun r hr n16 n24 n25 => ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, fun y hy => ?_⟩
  · rw [e]; show m'.reg r = _
    by_cases c : r = 18
    · subst c; exact q.k.1.trans x18
    · obtain ⟨n, hn, n', rfl⟩ := (by decide : ∀ r, r < 31 → ¬ (r = 16 ∨ r = 24 ∨ r = 25 ∨ r = 18) → ∃ n, n < 28 ∧ n ≠ 16 ∧ frO.getD n 0 = r) r hr (by omega)
      rw [q.reg n hn, fr n hn n']
      unfold _root_.A64proof.A.rs; rw [ite_eq_right (by omega)]
  · rw [e]; exact q.reg 16 (by decide)
  · rw [e]; exact q.k.2.1
  · rw [e]; exact q.k.2.2
  · rw [e]; exact q.sp.trans sp.symm
  · rw [e]; exact q.pc.trans (fr 26 (by decide) (by decide))
  · rw [e]; exact q.fx
  · rw [show w.mem = lay D g1 m'.mem from congrArg _root_.A64proof.A.mem e, lay_out hy, q.mem]
end
end A64proof.Gcr
