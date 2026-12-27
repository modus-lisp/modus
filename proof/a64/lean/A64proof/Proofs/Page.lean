import A64proof.Proofs.SysA
import A64proof.Proofs.BlkLoops

/-!
# The clock, and a page for new code
-/
namespace A64proof
open Mvmproof

variable [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A} {code : List UInt32} {base : Nat}

theorem seg_dbl : Seg [eLsl 0 0 1] (fun m m' => m' = m.put 0 (m.reg 0 + m.reg 0)) :=
  (seg_w (dec_lsl (d := 0) (n := 0) (k := 1) (by decide) (by decide) (by decide) (by decide))).mono fun m m' h => by
    rw [ex_lsl (by decide)] at h; rw [h, dbl]; rfl

omit [Loc] in
theorem clk_nr (q : Bool) : remap (clkCall q).nr = (clkCall q).nr := by cases q <;> decide +kernel

theorem clock_ok {q : Bool} {i j : Nat} {l : List KEv} (hA : ARep c K B m) (hlog : LogOkA c.O B.w l)
    (hI : HasAt code i (clockT q) j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    GoesK c.kern code base m l (fun m' l' => m'.pc.toNat = base + 4 * j ∧ (ARep c (kill K 16) (clockd B q (c.kern B.w.length)) m' ∧
      m'.tp = m.tp ∧ m'.q = m.q) ∧ LogOkA c.O (clockd B q (c.kern B.w.length)).w l') := by
  obtain ⟨p0, p1, hj, hb1⟩ := (show HasAt code i ([clkW q] ++ [eLsl 0 0 1]) j from hI).split hb
  simp only [List.length_singleton] at p1 hj hb1
  refine (clk_goes (b := q) hp p0).bind fun m1 l1 ⟨e1, el⟩ => ?_
  rw [hlog.length] at e1
  refine (seg_dbl.reach (i := i + 1) (by rw [e1]; exact pc_next hp hb1) (by simp only [List.length_singleton]; omega) p1).goesK fun m2 hp2 e2 => .here ?_
  refine ⟨by rw [hp2]; simp only [List.length_singleton]; omega, ⟨?_, by rw [e2, e1]; rfl, by rw [e2, e1]; rfl⟩, ?_⟩
  · refine ARep.log (hA.wrh (d := 16) (w := (c.kern B.w.length).ret + (c.kern B.w.length).ret) (by decide) ⟨fun r _ hd => ?_, by rw [e2, e1]; rfl, fun p hp => ?_, nofun⟩
      (s' := (clockd B q (c.kern B.w.length)).s) (flagsOk_keep rfl rfl (by rw [e2, e1]; rfl) hA.flags) rfl rfl) _
    · have h0 : r ≠ 0 := fun h => hd (by subst h; rfl)
      rw [e2, e1]; simp [A.put, A.clkret, upd, h0]
    · cases hp; rw [e2, e1]; exact ⟨by simp [A.put, A.clkret, upd], rfl⟩
  · rw [el]; exact ⟨.inl ⟨(clk_nr q).symm, fun _ _ => rfl, fun x hx => hA.heap x hx⟩, hlog⟩

/-! ## `%MMAP-EXEC-PAGE` -/

/-- A store as an answer of the kernel's, to use `sys_back` for it. -/
def putAns (r a v : UInt64) : Ans := { ret := r, wr := fun x => if (UInt64.ofNat x - a).toNat < 8 ∧ x < 2 ^ 64 then some (v >>> (8 * (UInt64.ofNat x - a))).toUInt8 else none }

omit [Loc] in
theorem putAns_put (r a v : UInt64) (M : Nat → UInt8) : (putAns r a v).put M = write64 M a v := by
  funext x; unfold Ans.put putAns write64; simp only; split <;> rfl

omit [Loc] in
theorem putAns_ok {O : UInt64 → Prop} {r a v : UInt64} (h : ∀ i : Nat, i < 8 → O (a + i.toUInt64)) : WrOk O (putAns r a v) := by
  intro x hx
  unfold putAns at hx; simp only at hx
  split at hx
  · rename_i h1
    refine ⟨UInt64.ofNat x, ?_, by rw [UInt64.toNat_ofNat']; omega⟩
    have := h _ h1.1
    rwa [show a + (UInt64.ofNat x - a).toNat.toUInt64 = UInt64.ofNat x by
      rw [show (UInt64.ofNat x - a).toNat.toUInt64 = UInt64.ofNat x - a from UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel]] at this
  · exact absurd rfl hx

/-- The rounded size, and the arena's word. -/
theorem seg_pageHead : Seg pageHeadT (fun m m' => Fx [1, 9, 10] m m' ∧ m'.mem = m.mem ∧ m'.reg 1 = pageSz (m.reg 0) ∧ m'.reg 9 = bumpA ∧
    m'.reg 10 = read64 m.mem bumpA) := by
  refine (seg_cons (i := .asr 1 0 1) (by decide) <| seg_cons (i := .addsub false false 1 1 (.imm 15)) (by decide) <|
    seg_cons (i := .lsr 1 1 4) (by decide) <| seg_cons (i := .lsl 1 1 4) (by decide) <|
    seg_cons (i := .movz 9 0xFF38 0) (by decide) <| seg_cons (i := .movk 9 0x1000 1) (by decide) <|
    seg_w (i := .ldr 10 9 0) (by decide)).mono fun m m' h => ?_
  rw [ex_asr (by decide), ex_addI (by decide) (by decide), ex_lsr (by decide), ex_lsl (by decide), ex_movz (by decide), ex_movk (by decide), ex_ldr (by decide) (by decide)] at h
  have e : UInt64.ofNat ((UInt64.ofNat 0xFF38).toNat - (UInt64.ofNat 0xFF38).toNat / 2 ^ (16 * 1) % 65536 * 2 ^ (16 * 1) + 0x1000 * 2 ^ (16 * 1)) = bumpA := by decide +kernel
  have e0 : bumpA + UInt64.ofNat 0 = bumpA := by decide +kernel
  subst h
  refine ⟨⟨fun r hr => ?_, rfl⟩, rfl, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [A.put, upd, hr.1, hr.2.1, hr.2.2]
  · simp [A.put, upd, A.rz, pageSz]
  · rw [← e]; simp [A.put, upd]
  · simp only [A.put, upd, if_true, Nat.reduceEqDiff, if_false]
    rw [show UInt64.ofNat (0xFF38 * 2 ^ (16 * 0)) = UInt64.ofNat 0xFF38 from rfl, e, e0]

/-- From the arena. -/
theorem seg_pageBump : Seg pageBumpT (fun m m' => Fx [0, 12] m m' ∧ m'.mem = write64 m.mem (m.reg 9) (m.reg 10 + m.reg 1) ∧ m'.reg 0 = m.reg 10 + m.reg 10) := by
  refine (seg_cons (i := .addsub false false 12 10 (.reg 1)) (by decide) <| seg_cons (i := .str 12 9 0) (by decide) <|
    seg_w (i := .lsl 0 10 1) (by decide)).mono fun m m' h => ?_
  rw [ex_addR (by decide), ex_str (by decide) (by decide), ex_lsl (by decide)] at h
  have e0 : ∀ x : UInt64, x + UInt64.ofNat 0 = x := fun x => UInt64.add_zero x
  subst h
  refine ⟨⟨fun r hr => ?_, rfl⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [A.put, A.next, upd, hr.1, hr.2]
  · simp [A.put, A.next, upd, A.rz]
  · rw [← dbl]; simp [A.put, A.next, upd, A.rz]

/-- Pieces of `pageT`. -/
theorem page_parts {i : Nat} (h : pageT <+: code.drop i) :
    (saveT ++ pageHeadT) <+: code.drop i ∧ (0xB40000AA :: (pageBumpT ++ (0x1400000A :: (pageMvs.map Mv.w ++ (wSvc :: ([eLsl 0 0 1] ++ restT)))))) <+: code.drop (i + 9) ∧
    pageBumpT <+: code.drop (i + 10) ∧ (0x1400000A :: (pageMvs.map Mv.w ++ (wSvc :: ([eLsl 0 0 1] ++ restT)))) <+: code.drop (i + 13) ∧
    pageMvs.map Mv.w <+: code.drop (i + 14) ∧ (wSvc :: ([eLsl 0 0 1] ++ restT)) <+: code.drop (i + 21) ∧ restT <+: code.drop (i + 23) := by
  have h1 : (0xB40000AA :: (pageBumpT ++ (0x1400000A :: (pageMvs.map Mv.w ++ (wSvc :: ([eLsl 0 0 1] ++ restT)))))) <+: code.drop (i + 9) := prefix_right (t := saveT ++ pageHeadT) h
  have h2 := prefix_right (t := [0xB40000AA]) h1
  have h3 := prefix_right (t := pageBumpT) h2
  have h4 := prefix_right (t := [0x1400000A]) h3
  have h5 := prefix_right (t := pageMvs.map Mv.w) h4
  exact ⟨(List.prefix_append _ _).trans h, h1, (List.prefix_append _ _).trans h2, h3, (List.prefix_append _ _).trans h4, h5, prefix_right (t := [wSvc, eLsl 0 0 1]) h5⟩

theorem Front.readO {X : List Nat} {m1 : A} (F : Front X m m1) (hA : ARep c K B m) (hz : c.lo + 32 ≤ m.sp.toNat) {a : UInt64} {w : Nat}
    (hO : ∀ i : Nat, i < w → c.O (a + i.toUInt64)) : readZ m1.mem a w = readZ B.s.mem a w := by
  unfold Mvmproof.readZ; congr 1
  exact foldr_agree _ fun i hi => by rw [F.heap hA hz _ (hO i (List.mem_range.mp hi))]

/-- To the test of the arena's word. -/
theorem page_front {i : Nat} (hA : ARep c K B m) (hz : c.lo + 32 ≤ m.sp.toNat) (h0 : K 0 = false) (hO : ∀ i : Nat, i < 8 → c.O (bumpA + i.toUInt64))
    (hI : (saveT ++ pageHeadT) <+: code.drop i) (hb : base + 4 * (i + 9) < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    Reach code base (i + 9) m (fun m1 => Front [1, 9, 10] m m1 ∧ m1.reg 1 = pageSz (B.s.reg 0) ∧ m1.reg 9 = bumpA ∧ m1.reg 10 = readZ B.s.mem bumpA 8 ∧ m1.reg 0 = B.s.reg 0) := by
  refine ((seg_save.seq seg_pageHead).reach hp hb hI).mono fun m2 ⟨m1, h1, a1, a2, a3, a4, a5⟩ => ?_
  have F := h1 (by omega)
  have r0 : m.reg 0 = B.s.reg 0 := hA.regs 0 (by decide) h0
  have q : m1.reg 0 = B.s.reg 0 := (F.regs 0 (by simp)).trans r0
  have e10 : m2.reg 10 = readZ B.s.mem bumpA 8 := ((a5.trans (readZ_8 _ _).symm)).trans (F.readO hA hz (a := bumpA) (w := 8) hO)
  exact ⟨F.trans a1 a2 (fun _ h => nomatch h) (fun _ h => h), a3.trans (congrArg pageSz q), a4, e10, (a1.1 0 (by decide)).trans q⟩

theorem pageBump_ok {i j : Nat} (hA : ARep c K B m) (hz : c.lo + 32 ≤ m.sp.toNat) (h0 : K 0 = false) (hO : ∀ i : Nat, i < 8 → c.O (bumpA + i.toUInt64))
    (hc : readZ B.s.mem bumpA 8 ≠ 0) (hI : HasAt code i pageT j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    Reach code base j m (ARep c (kSys K) (pageBump B)) := by
  obtain ⟨hj, hI⟩ := hI
  change j = i + 25 at hj; subst hj
  obtain ⟨q1, q2, q3, q4, _, _, q7⟩ := page_parts hI
  refine (page_front hA hz h0 hO q1 (by omega) hp).trans fun m1 hp1 ⟨F, a1, a9, a10, _⟩ => ?_
  refine (reach_cbzI (j := i + 10) (t := 10) (off := 5) (by decide) (by decide) hp1 q2 (by
    rw [if_neg (fun h => hc (by rw [← a10]; exact u64_eq h))]; omega) (by omega)).trans fun m2 hp2 e2 => ?_
  have s2 := same_pc e2
  refine (seg_pageBump.reach hp2 (by show base + 4 * (i + 10 + 3) < _; omega) q3).trans fun m3 hp3 ⟨b1, b2, b3⟩ => ?_
  change _ = base + 4 * (i + 13) at hp3
  refine (reach_bI (j := i + 23) (off := 10) (by decide) hp3 q4 (by omega) (by omega)).trans fun m4 hp4 e4 => ?_
  have s4 := same_pc e4
  refine (seg_rest.reach (i := i + 23) hp4 (by show base + 4 * (i + 23 + 2) < _; omega) q7).mono fun m5 h5 => ?_
  rw [s2.1, a10] at b3
  rw [s2.1, s2.2.2, a9, a10, a1] at b2
  -- the store is made after the pushes, x12 before it does not matter
  have F' : Front sysX m { m1 with reg := upd m1.reg 12 (m3.reg 12) } :=
    F.trans (Y := [12]) ⟨fun r hr => by simp only [List.mem_singleton] at hr; simp [upd, hr], rfl⟩ rfl (by decide) (by decide)
  refine sys_back (s' := (pageBump B).s) (a := putAns 0 bumpA (readZ B.s.mem bumpA 8 + pageSz (B.s.reg 0))) hA hz F' (by decide) (putAns_ok hO) (m3 := m4) (fun r hr => ?_) ?_ ?_ h5 rfl rfl ?_ (fun v hv _ => ?_)
    (fun v hv v0 v16 hk' => sysK_keep hv v0 v16 hk')
  · rw [s4.1]; show m3.reg r = upd m1.reg 12 (m3.reg 12) r
    by_cases h12 : r = 12
    · subst h12; simp [upd]
    · rw [b1.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), s2.1]; simp [upd, h12]
  · rw [s4.2.1, b1.2, s2.2.1]
  · rw [s4.2.2, b2, putAns_put]
  · rw [putAns_put]; rfl
  · rw [s4.1, b3]; show _ = (if v = 0 ∨ v = 16 then _ else _); rw [if_pos hv]

omit [Loc] in
theorem page_call (x : UInt64) (g : Nat → UInt64) (h : g 0 = x) :
    evs pageMvs g 8 = remap (pageCall x).nr ∧ ∀ i, argOf ⟨evs pageMvs g 8, evs pageMvs g 0, evs pageMvs g 1, evs pageMvs g 2, evs pageMvs g 3, evs pageMvs g 4, evs pageMvs g 5⟩ i = argOf (pageCall x) i := by
  refine ⟨by show UInt64.ofNat 222 = remap 9; decide +kernel, fun i => ?_⟩
  match i with
  | 0 => exact numE.1
  | 1 => show sarW (g 0) 1 = sarW x 1; rw [h]
  | 2 => show UInt64.ofNat 7 = 7; decide +kernel
  | 3 => show UInt64.ofNat 0x22 = 0x22; decide +kernel
  | 4 => exact cplE.2
  | n + 5 => exact numE.1

theorem pageMap_ok {i j : Nat} {l : List KEv} (hA : ARep c K B m) (hz : c.lo + 32 ≤ m.sp.toNat) (h0 : K 0 = false) (hO : ∀ i : Nat, i < 8 → c.O (bumpA + i.toUInt64))
    (hc : readZ B.s.mem bumpA 8 = 0) (hw : WrOk c.O (c.kern B.w.length)) (hlog : LogOkA c.O B.w l)
    (hI : HasAt code i pageT j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    GoesK c.kern code base m l (fun m' l' => m'.pc.toNat = base + 4 * j ∧ ARep c (kSys K) (pageMap B (c.kern B.w.length)) m' ∧
      LogOkA c.O (pageMap B (c.kern B.w.length)).w l') := by
  obtain ⟨hj, hI⟩ := hI
  change j = i + 25 at hj; subst hj
  obtain ⟨q1, q2, _, _, q5, q6, _⟩ := page_parts hI
  refine (page_front hA hz h0 hO q1 (by omega) hp).goesK fun m1 hp1 ⟨F, _, _, a10, a0⟩ => ?_
  refine (reach_cbzI (j := i + 14) (t := 10) (off := 5) (by decide) (by decide) hp1 q2 (by
    rw [if_pos (by rw [a10, hc]; rfl)]; omega) (by omega)).goesK fun m2 hp2 e2 => ?_
  have s2 := same_pc e2
  refine ((seg_mvs pageMvs (by decide)).reach hp2 (by show base + 4 * (i + 14 + 7) < _; omega) q5).goesK fun m3 hp3 ⟨b1, b2, b3⟩ => ?_
  have F2 : Front [1, 9, 10] m m2 := F.trans (Y := []) ⟨fun r _ => by rw [s2.1], s2.2.1⟩ s2.2.2 (fun _ h => h) (fun _ h => nomatch h)
  have F3 : Front sysX m m3 := F2.trans (Y := pageMvs.map Mv.dst) ⟨fun r hr => by rw [b1]; exact evs_other _ _ _ hr, b2⟩ b3 (by decide) (by decide)
  obtain ⟨c1, c2⟩ := page_call (B.s.reg 0) m2.reg (by rw [s2.1, a0])
  have kc : m3.kcall = ⟨evs pageMvs m2.reg 8, evs pageMvs m2.reg 0, evs pageMvs m2.reg 1, evs pageMvs m2.reg 2, evs pageMvs m2.reg 3, evs pageMvs m2.reg 4, evs pageMvs m2.reg 5⟩ := by
    unfold A.kcall; rw [b1]
  exact callTail_ok (kc := pageCall (B.s.reg 0)) (res := fun x => x + x) (T := [eLsl 0 0 1])
    (seg_dbl.mono fun m m' h => by subst h; exact ⟨by simp [A.put, upd], fun r hr => by simp [A.put, upd, hr], rfl, rfl⟩) hA hz F3
    (by rw [kc]; exact c1) (fun i _ => by rw [kc]; exact c2 i) (by show nrOkA (remap 9) = true; decide +kernel) hw hlog q6 rfl hb hp3

end A64proof
