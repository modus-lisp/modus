import A64proof.Proofs.Trap
import A64proof.Program

/-!
# A longjmp, and where it lands

`longjmp_ok`: the machine where the longjmp lands (`Fly`), and the owner's stack (`Thr`).  `land_ok`: the owner's
activation once the landing's six words have run.
-/
namespace A64proof
open Mvmproof

theorem Reach.tp {code : List UInt32} {base j : Nat} {m : A} {Q : A → Prop} (h : Reach code base j m Q) : Reach code base j m (fun m' => Q m' ∧ m'.tp = m.tp) := by
  obtain ⟨n, m', hr, hp, hq⟩ := h
  exact ⟨n, m', hr, hp, hq, run_tp hr⟩

theorem Reach.tq {code : List UInt32} {base j : Nat} {m : A} {Q : A → Prop} (h : Reach code base j m Q) :
    Reach code base j m (fun m' => Q m' ∧ m'.tp = m.tp ∧ m'.q = m.q) := by
  obtain ⟨n, m', hr, hp, hq⟩ := h
  exact ⟨n, m', hr, hp, hq, run_tp hr, run_q hr⟩

theorem Goes.tp {code : List UInt32} {base : Nat} {m : A} {Q : A → Prop} (h : Goes code base m Q) : Goes code base m (fun m' => Q m' ∧ m'.tp = m.tp) := by
  obtain ⟨n, m', hr, hq⟩ := h
  exact ⟨n, m', hr, hq, run_tp hr⟩

variable [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A} {code : List UInt32} {base : Nat}

/-! ## `longjmp` -/

/-- The machine where a longjmp lands: the frame `L[d]`, popped, and the thrower's state `s`, but for the vregs `Kt`. -/
structure Fly (E : Env) (r28 : UInt64) (L : List Hfr) (d : Nat) (s : S) (Kt : Nat → Bool) (m : A) : Prop where
  fr : ∃ f, L[d]? = some f ∧ m.sp = f.sp ∧ m.reg 29 = f.fp ∧ m.pc = f.ip
  r0 : m.reg 0 = tW
  r28 : m.reg 28 = r28
  tp : m.tp = E.fs
  /-- the closure environment, when known -/
  x27 : Kt 27 = false → m.reg 27 = s.reg 27
  regs : ∀ v p, phys v = some p → 17 ≤ v → Kt v = false → m.reg p = s.reg v
  heap : ∀ x : UInt64, E.O x → m.mem x.toNat = s.mem x.toNat
  cfg : ∀ x : UInt64, Cfg x → m.mem x.toNat = E.g x.toNat
  win : Win E.fs (L.take d) m.mem

/-- And the bytes of the handler's owner's stack are as they were in `mt`, when it was `B`. -/
def Thr (E : Env) (e : A) (L : List Hfr) (d : Nat) (s : S) (Kt : Nat → Bool) (B : Act) (KB : Nat → Bool) (m : A) : Prop :=
  Fly E (e.reg 28) L d s Kt m ∧ ∃ mt w, ARep ⟨E, e, w⟩ KB B mt ∧ ∀ x, mt.sp.toNat ≤ x → x < E.hi → m.mem x = mt.mem x

theorem longjmp_ok {L : List Hfr} {f : Hfr} {i j : Nat} {k : Int} (hA : ARep c K B m) (ht : m.tp = c.fs) (hW : Win c.fs (L ++ [f]) c.w) (hL : L.length = B.hd) (h0 : 0 < B.hd)
    (hK : CallTo code base (i + 12) k hPopT) (hI : HasAt code i (longjmpT k) j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    Goes code base m (Thr c.toEnv c.e (L ++ [f]) B.hd B.thrown (B.kThrown K) B K) := by
  obtain ⟨rfl, hI⟩ := hI
  have hl : (longjmpT k).length = 23 := rfl
  rw [hl] at hb
  obtain ⟨n, hn⟩ : ∃ n, B.hd = n + 1 := ⟨B.hd - 1, by omega⟩
  obtain ⟨⟨k1, k2⟩, s, hs, hTc, hTb⟩ := hK
  have hTb : base + 4 * (s + 31) < 2 ^ 64 := hTb
  have p0 : tls18T 16 17 0x180 ++ (tls18T 17 15 0xC10 ++ (copy3T 16 17 15 ++ ([eBl k] ++ (tls18T 17 16 0xC10 ++ ([eLdr 16 17 0, eAddImm 31 16 0, eLdr 29 17 8, eLdr 16 17 16, eMovz 0 0x1009 0, eMovk 0 0xDEAD 1] ++ [eBr 16]))))) <+: code.drop i := by
    simpa [longjmpT] using hI
  have p1 := prefix_right p0
  have p2 := prefix_right p1
  have p3 := prefix_right p2
  have p4 := prefix_right p3
  have p5 := prefix_right p4
  have p6 := prefix_right p5
  -- the armed frame, copied
  refine ((seg_tls18 (d := 16) (sc := 17) (off := 0x180) (by decide) (by decide) (by decide) (by decide) (by decide)).reach hp
    (by simp only [tls18T, List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans p0)).tp.goes fun m1 hp1 ⟨h, t1⟩ => ?_
  obtain ⟨a1, a2, -, a3⟩ := h hA.r18
  refine ((seg_tls18 (d := 17) (sc := 15) (off := 0xC10) (by decide) (by decide) (by decide) (by decide) (by decide)).reach (i := i + 3) hp1
    (by simp only [tls18T, List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans p1)).tp.goes fun m2 hp2 ⟨h, t2⟩ => ?_
  obtain ⟨b1, b2, -, b3⟩ := h ((a1.1 18 (by decide)).trans hA.r18)
  refine ((seg_copy3 (s := 16) (d := 17) (t := 15) (by decide) (by decide) (by decide) (by decide) (by decide)).reach (i := i + 6) hp2
    (by simp only [copy3T, List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans p2)).tp.goes fun m3 hp3 ⟨h, t3⟩ => ?_
  obtain ⟨c1, -, c2⟩ := h c.fs hArm 0x10000C10 (by rw [b1.1 16 (by decide), a3, ht]; rfl) (by rw [b3, t1, ht]) (by unfold hArm; omega) (by omega) (by unfold hArm; omega)
  rw [b2, a2] at c2
  have t3 : m3.tp = c.fs := t3.trans (t2.trans (t1.trans ht))
  have F3 : Fx [15, 16, 17] m m3 := (a1.trans b1 (Z := [15, 16, 17]) (by decide) (by decide)).trans c1 (by decide) (by decide)
  have o3 : ∀ x : UInt64, ¬ Hs c.fs x → m3.mem x.toNat = m.mem x.toNat := fun x hx => by
    rw [hs_iff] at hx; rw [c2]; exact copyM_out (by omega) (by omega)
  have W3 : Win c.fs (L ++ [f]) m3.mem := hW.congr fun x hx => (o3 x (hw_hs hx)).trans (hA.win x hx)
  have T3 : FrAt c.fs m3.mem 0x10000C10 f := by
    rw [c2]; exact copyM_fr (by omega) (hW.congr hA.win).top
  obtain ⟨hk, hd⟩ := W3.dep (k := n + 1) (by simp [hL, hn])
  -- the pop
  refine (reach_1 (j := s) (i := i + 12) (dec_bl k1 k2) hp3 p3 (pc_off hp3 hs (by omega))).tp.goes fun m4 hp4 ⟨e4, t4⟩ => ?_
  have r30 : (m4.reg 30).toNat = base + 4 * (i + 12 + 1) := by
    rw [e4]; show (upd m3.reg 30 (m3.pc + 4) 30).toNat = _
    simp only [upd, if_true]; exact pc_next hp3 (by omega)
  have mm4 : m4.mem = m3.mem := by rw [e4]; rfl
  have t4 : m4.tp = c.fs := t4.trans t3
  have F4 : Fx [15, 16, 17, 30] m m4 := F3.trans (Y := [30]) ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [e4]; show upd m3.reg 30 _ r = _; simp [upd, hr], by rw [e4]; rfl⟩ (by decide) (by decide)
  refine (pop_ok (k := n) hTc hTb hp4 r30 (by omega) (by rw [mm4, t4]; exact hd)).tp.goes fun m5 hp5 ⟨⟨d1, d2⟩, t5⟩ => ?_
  rw [t4, mm4] at d2
  have t5 : m5.tp = c.fs := t5.trans t4
  have F5 : Fx [9, 10, 11, 12, 13, 15, 16, 17, 30] m m5 := F4.trans d1 (by decide) (by decide)
  have W5 : Win c.fs L m5.mem := by rw [d2]; exact W3.pop (by omega)
  have T5 : FrAt c.fs m5.mem 0x10000C10 f := T3.keep fun p p1 p2 => read64_agree fun j hj => by
    rw [d2]; exact popM_out (by rw [hw_iff, at_sub c.fs (by omega)]; omega)
  have o5 : ∀ x : UInt64, ¬ (Hw c.fs x ∨ Hs c.fs x) → m5.mem x.toNat = m.mem x.toNat := fun x hx => by
    rw [d2, popM_out fun h => hx (.inl h), o3 x fun h => hx (.inr h)]
  -- the frame, loaded
  refine ((seg_tls18 (d := 17) (sc := 16) (off := 0xC10) (by decide) (by decide) (by decide) (by decide) (by decide)).reach (i := i + 13) hp5
    (by simp only [tls18T, List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans p4)).tp.goes fun m6 hp6 ⟨h, t6⟩ => ?_
  obtain ⟨g1, g2, -, g3⟩ := h ((F5.1 18 (by decide)).trans hA.r18)
  refine ((seg_cons (dec_ldr (t := 16) (n := 17) (off := 0) (by decide) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_addImm (d := 31) (n := 16) (i := 0) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_ldr (t := 29) (n := 17) (off := 8) (by decide) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_ldr (t := 16) (n := 17) (off := 16) (by decide) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_movz (d := 0) (i := 0x1009) (hw := 0) (by decide) (by decide) (by decide)) <|
    seg_w (dec_movk (d := 0) (i := 0xDEAD) (hw := 1) (by decide) (by decide) (by decide))).reach (i := i + 16) hp6
    (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans p5)).tp.goes fun m7 hp7 ⟨e7, t7⟩ => ?_
  rw [ex_ldr (by decide) (by decide), ex_addSp (by decide), ex_ldr (by decide) (by decide), ex_ldr (by decide) (by decide), ex_movz (by decide), ex_movk (by decide)] at e7
  have r17 : m6.reg 17 = at' c.fs 0x10000C10 := by rw [g3, t5]
  obtain ⟨f1, f2, f3⟩ := T5
  have sp7 : m7.sp = f.sp := by
    rw [e7]; simp only [A.put, A.mvsp, upd, if_true]; rw [r17, at_0, g2, f1]; exact UInt64.add_zero _
  have r29 : m7.reg 29 = f.fp := by
    rw [e7]; simp only [A.put, A.mvsp, upd, if_true, Nat.reduceEqDiff, if_false]; rw [r17, at_at, g2]; exact f2
  have r16 : m7.reg 16 = f.ip := by
    rw [e7]; simp only [A.put, A.mvsp, upd, if_true, Nat.reduceEqDiff, if_false]; rw [r17, at_at, g2]; exact f3
  have r0 : m7.reg 0 = tW := by
    rw [e7]; simp only [A.put, A.mvsp, upd, if_true]; rfl
  have mm7 : m7.mem = m5.mem := by rw [e7]; exact g2
  have rr : ∀ r, r ∉ [0, 9, 10, 11, 12, 13, 15, 16, 17, 29, 30] → m7.reg r = m.reg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [e7]; simp only [A.put, A.mvsp, upd, hr, if_false]
    rw [g1.1 r (by simp [hr]), F5.1 r (by simp [hr])]
  refine ⟨1, _, jump_step dec_br16 hp7 p6, ?_⟩
  have ex : exec (.brr 16) m7 = { m7 with pc := m7.reg 16 } := rfl
  rw [ex]
  refine ⟨⟨⟨f, by rw [← hL]; simp, sp7, r29, r16⟩, r0, (rr 28 (by decide)).trans hA.r28, t7.trans (t6.trans t5), fun hk => ?_, fun v p hp hv hk => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩,
    m, c.w, hA, fun x x1 x2 => ?_⟩
  · have hk : B.cenv.isNone = false := by have : (if (27 : Nat) = 27 then B.cenv.isNone else K 27) = false := hk; rwa [if_pos rfl] at this
    show m7.reg 27 = upd B.s.reg 27 (B.cenv.getD 0) 27
    rw [show m7.reg 27 = m.reg 27 from rr 27 (by decide)]
    cases hc : B.cenv with
    | none => rw [hc] at hk; cases hk
    | some w => simp only [upd, if_true]; exact hA.cenv w hc
  · have := phys_cases hp
    have h27 : v ≠ 27 := by omega
    have hk : K v = false := by have : (if v = 27 then B.cenv.isNone else K v) = false := hk; rwa [if_neg h27] at this
    show m7.reg p = upd B.s.reg 27 (B.cenv.getD 0) v
    rw [show upd B.s.reg 27 (B.cenv.getD 0) v = B.s.reg v by simp [upd, h27]]
    rw [show m7.reg p = m.reg p from rr p (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), ← hA.regs v (by unfold okReg; omega) hk, vget, hp]
  · show m7.mem _ = _; rw [mm7, o5 x fun h => (hA.env.sys h).2.1 hx]; exact hA.heap x hx
  · show m7.mem _ = _; rw [mm7, o5 x fun h => (hA.env.sys h).2.2 hx]; exact hA.cfg x hx
  · show Win _ _ m7.mem; rw [mm7, ← hL, List.take_left]; exact W5
  · show m7.mem _ = _
    have := hA.low; have := hA.env.hi
    have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
    have := o5 (UInt64.ofNat x) fun h => by have := (hA.env.sys h).1; omega
    rw [e] at this; rw [mm7]; exact this

/-! ## Where it lands -/

/-- The landing's six words give the owner its activation back.  `m`: the machine at the `setjmp`. -/
theorem land_ok {B' : Act} {s : S} {Kt KB : Nat → Bool} {L : List Hfr} {ip : UInt64} {i : Nat} {m1 : A} {d : Nat} {wl : List Ev} (hA : ARep c K B m) (hf : L[d]? = some ⟨m.sp, m.reg 29, ip⟩)
    (hT : Thr c.toEnv c.e L d s Kt B' KB m1) (hS : B.stack.length ≤ B'.stack.length) (hip : ip.toNat = base + 4 * i) (hb : base + 4 * (i + 6) < 2 ^ 64)
    (hc : landT <+: code.drop i) :
    Reach code base (i + 6) m1 (fun m' => ARep { c with w := m'.mem } (kLand Kt B' KB) (land B s Kt B' wl) m' ∧ Win c.fs (L.take d) m'.mem ∧ m'.tp = c.fs) := by
  obtain ⟨⟨⟨f, f0, f1, f2, f3⟩, r0, r28, tp, x27, regs, heap, cfg, win⟩, mt, w, T, up⟩ := hT
  rw [hf] at f0; cases f0
  have f1 : m1.sp = m.sp := f1
  have f2 : m1.reg 29 = m.reg 29 := f2
  have f3 : m1.pc = ip := f3
  refine (seg_land.tp.reach (by rw [f3]; exact hip) hb hc).mono fun m2 ⟨⟨a1, a2, a3, _, a5, a6⟩, a7⟩ => ⟨?_, (by rw [a3]; exact win), a7.trans tp⟩
  have h1 := hA.fp; have h2 := hA.top; have h3 := hA.geo; have h4 := hA.env.hi; have h5 := Loc.lo; have h6 := hA.low
  have g1 := T.fp; have g3 := T.geo; have g6 := T.low
  have g1 : (mt.reg 29).toNat + Loc.L + 112 = c.e.sp.toNat := g1
  have g6 : c.lo ≤ mt.sp.toNat := g6
  have m29 : mt.reg 29 = m.reg 29 := u64_eq (by omega)
  have r29 : m2.reg 29 = m.reg 29 := (a1 29 (by decide)).trans f2
  have sp2 : m2.sp = m.sp := a2.trans f1
  have up : ∀ x, mt.sp.toNat ≤ x → x < c.hi → m2.mem x = mt.mem x := fun x h1 h2 => by rw [a3]; exact up x h1 h2
  have rd : ∀ a : UInt64, mt.sp.toNat ≤ a.toNat → a.toNat + 8 ≤ c.hi → read64 m2.mem a = read64 mt.mem a := fun a h1 h2 =>
    rd_congr (by omega) fun x x1 x2 => up x (by omega) (by omega)
  rw [m29] at g3 g1
  have pk : ∀ v p x, (v, p) ∈ parks → 9 ≤ v → v ≤ 13 → B'.slot (256 + v) = some x → m2.reg p = x := fun v p x h1 v1 v2 hx => by
    have n := pslot_nat (m := m1) (v := v) (by rw [f2]; exact hA.big) (by omega)
    rw [f2] at n
    have e1 : m2.reg p = read64 m1.mem (pslot m1 v) := a6 (v, p) h1
    rw [e1, ← a3, rd _ (by omega) (by omega)]
    exact T.park v x v1 v2 hx _ (by rw [m29]; exact n)
  refine ⟨hA.env, fun v hv hk => ?_, flagsOk_none _ rfl rfl, a5, (a1 28 (by decide)).trans r28, by rw [r29]; exact hA.fp, ?_, by rw [sp2]; exact hA.low, hA.top,
    fun x hx => by rw [a3]; exact heap x hx, fun x hx => by rw [a3]; exact cfg x hx, fun j w' hj a e => ?_, fun i w' hi hw a e => ?_, fun p hp a e => ?_,
    fun x x1 x2 => ?_, hA.args, fun w h => ?_, fun x _ => rfl, fun v w' v1 v2 hw a e => ?_⟩
  · unfold kLand at hk
    show vget m2 v = if v = 16 then tW else if 9 ≤ v ∧ v ≤ 13 then (B'.slot (256 + v)).getD 0 else if v = 14 ∨ v = 15 then B'.s.reg v else s.reg v
    by_cases h16 : v = 16
    · subst h16; rw [if_pos rfl]; exact (a1 0 (by decide)).trans r0
    rw [if_neg h16] at hk ⊢
    by_cases h9 : 9 ≤ v ∧ v ≤ 13
    · rw [if_pos h9] at hk ⊢
      obtain ⟨x, hx⟩ : ∃ x, B'.slot (256 + v) = some x := by
        cases h : B'.slot (256 + v) with
        | none => rw [h] at hk; cases hk
        | some x => exact ⟨x, rfl⟩
      rw [hx]
      have : v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact pk 9 6 x (by decide) (by decide) (by decide) hx
      · exact pk 10 7 x (by decide) (by decide) (by decide) hx
      · exact pk 11 4 x (by decide) (by decide) (by decide) hx
      · exact pk 12 5 x (by decide) (by decide) (by decide) hx
      · exact pk 13 8 x (by decide) (by decide) (by decide) hx
    rw [if_neg h9] at hk ⊢
    by_cases h14 : v = 14 ∨ v = 15
    · rw [if_pos h14] at hk ⊢
      have hq : phys v = none := by rcases h14 with rfl | rfl <;> rfl
      have n := vslot_nat T.big h14
      rw [m29] at n
      rw [← T.regs v hv hk]; unfold vget; rw [hq]; simp only
      rw [vslot_eq (m := mt) (m' := m2) (r29.trans m29.symm)]
      exact rd _ (by omega) (by omega)
    rw [if_neg h14] at hk ⊢
    split at hk
    · rename_i h17
      have h17 : 17 ≤ v := h17
      cases hq : phys v with
      | none => have := phys_none hv hq; omega
      | some p =>
        have := phys_cases hq
        unfold vget; rw [hq]
        exact (a1 p (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans (regs v p hq h17 hk)
    · cases hk
  · show m2.sp.toNat + 16 * (B'.stack.drop (B'.stack.length - B.stack.length)).length = _
    rw [sp2, r29, List.length_drop]; omega
  · have hj : (B'.stack.drop (B'.stack.length - B.stack.length))[j]? = some (some w') := hj
    rw [List.getElem?_drop] at hj
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    rw [sp2] at e
    rw [rd a (by omega) (by omega)]; exact T.stk _ w' hj a (by omega)
  · rw [r29] at e
    have : 8 * i + 80 < Loc.L := by unfold nslots at hi; omega
    rw [rd a (by omega) (by omega)]; exact T.slots i w' hi hw a (by rw [m29]; exact e)
  · rw [r29] at e
    have := saves_le p hp
    rw [rd a (by omega) (by omega)]; exact T.save p hp a (by rw [m29]; exact e)
  · have x1 : c.e.sp.toNat ≤ x := x1
    rw [up x (by omega) x2]; exact T.up x x1 x2
  · have h : (if Kt 27 then none else some (s.reg 27)) = some w := h
    cases hk : Kt 27 with
    | true => rw [hk] at h; cases h
    | false => rw [hk] at h; cases h; exact (a1 27 (by decide)).trans (x27 hk)
  · rw [r29] at e
    rw [rd a (by omega) (by omega)]; exact T.park v w' v1 v2 hw a (by rw [m29]; exact e)

end A64proof
