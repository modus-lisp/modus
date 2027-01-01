import A64proof.Proofs.Instance21Ready

/-!
# A program that collects a full space while another thread is stopped, and goes on

As `Instance20.lean`, but the space is full to its end, and what there is does not fit in the other one (`full`).  That what counts does (`fitS1`) is shown of the machine that comes to the call, after 60 steps (`mc`): its registers and its stack
point to nothing but what can be got at.  `moved_run`: the first thread comes back with its cons, and thread 1, that is stopped, has on its stack the address where the arena's vector is now, whose word points to the cons.
-/
namespace A64proof
namespace DemoFu
open Mvmproof Gcr
open Demo (nil back)
open DemoSt (code img placed coll TR tr trF alls)
attribute [local instance] anyLoc

/-- The only space that this program collects. -/
abbrev Hg : Geo → UInt64 → Prop := fun G' _ => G' = G

/-! ## There is room for what counts, though not for all -/

/-- **What there is does not fit in the other space**: neither the bytes in use, nor the three objects together. -/
theorem full : ¬ ((s1.reg 17).toNat - G.lo) + (G.lb - G.la) ≤ G.te - G.ts ∧ ¬ szs s1.mem 0x50000000 false + szs s1.mem 0x50000FF0 true + szs s1.mem 0x50002000 false ≤ G.te - G.ts := by dc

theorem sta1 {x : Nat} {k : Bool} (s : Sta G s1.mem x k) : (x = 0x50000000 ∧ k = false) ∨ (x = 0x50000FF0 ∧ k = true) ∨ (x = 0x50002000 ∧ k = false) := by
  obtain ⟨n, hn, rfl⟩ := gr_of s.src s.al
  have t := (by dc : ∀ n ∈ grs, Gcr.bitAt s1.mem G.b G.pb (0x50000000 + 16 * n) = true → (n = 0 ∧ Gcr.bitAt s1.mem G.c G.pb (0x50000000 + 16 * n) = false) ∨
    (n = 0xFF ∧ Gcr.bitAt s1.mem G.c G.pb (0x50000000 + 16 * n) = true) ∨ (n = 0x200 ∧ Gcr.bitAt s1.mem G.c G.pb (0x50000000 + 16 * n) = false)) n hn s.start
  exact t.imp (fun t => ⟨by omega, s.kind.symm.trans t.2⟩) (.imp (fun t => ⟨by omega, s.kind.symm.trans t.2⟩) fun t => ⟨by omega, s.kind.symm.trans t.2⟩)
theorem y1 : szs s1.mem 0x50000FF0 true = 16 := by dc
theorem y2 : szs s1.mem 0x50002000 false = 1024 := by dc
/-- A word that looks like no pointer to an object, or like one to an object that counts. -/
def okW (w : UInt64) : Bool := (w.toNat % 16 != 1 && w.toNat % 16 != 9) || lvl.contains (w.toNat - w.toNat % 16) || !(decide (0x50000000 ≤ w.toNat) && decide (w.toNat < 0x60000000))
theorem okW.live {w : UInt64} (h : okW w = true) {N : Nat → UInt8} {x : Nat} {k : Bool} (q : Isp G N w x k) : G.live x := by
  have e := q.eq; have a := q.al
  have s := hG (y := x) (q.src.elim .inl fun q => .inr (.inr q))
  have t : (tg k = 1 ∨ tg k = 9) := by cases k <;> simp [tg]
  simp only [okW, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, List.contains_iff_mem] at h
  rcases h with (h | h) | h
  · omega
  · show x ∈ lvl; rwa [show w.toNat - w.toNat % 16 = x by omega] at h
  · omega

/-- The machine at the call, after 60 steps. -/
def run60 : Option (A × List KEv) := runK env.kern (blank code 256) 0x400000 60 (m0, [])
def mc : A := match run60 with | some s => s.1 | none => m0
theorem run_mc : runK env.kern (blank code 256) 0x400000 60 (m0, []) = some (mc, []) := by
  have a : run60.isSome = true := by dc
  have b : (run60.map fun s => s.2.length) = some 0 := by dc
  show run60 = _
  unfold mc
  cases e : run60 with
  | none => rw [e] at a; cases a
  | some s =>
    rw [e] at b
    have b := List.length_eq_zero_iff.mp (Option.some.inj b)
    show some s = some (s.1, []); rw [← b]
theorem mc_pc : mc.pc = 0x400400 := by dc
theorem mc_sp : mc.sp = 0x400FFF40 := by dc
theorem mc_reg : ∀ i, i < 28 → okW (mc.reg (frO.getD i 0)) = true := by dc
theorem mc_stk : ∀ i, i < 62 → okW (read64 mc.mem (UInt64.ofNat (0x400FFF40 - 304 + 8 * i))) = true := by dc
theorem mc_oth : ∀ c ∈ rL, okW (read64 mc.mem (UInt64.ofNat c)) = true := by dc

/-- **There is room for what counts.** -/
theorem fitS1 : FitS env G (fun _ => []) [] s1.mem (s1.reg 17) 0 mc where
  room := .inr fun l nd h => by
    refine Nat.le_trans (sum_sub _ l [(0x50000FF0, true), (0x50002000, false)] (nd.imp fun h e => h (congrArg _ e)) fun ⟨x, k⟩ ha => ?_) ?_
    · obtain ⟨s, v⟩ := h _ ha
      rcases sta1 s with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> cases e <;> cases e'
      · exact absurd (show 0x50000000 ∈ lvl from v) (by decide)
      · decide
      · decide
    · simp only [List.map_cons, List.map_nil, y1, y2]; decide
  cls x k i y j s v hi _ q := by
    refine okW.live ?_ q
    rcases sta1 s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (show 0x50000000 ∈ lvl from v) (by decide)
    · rw [y1] at hi
      exact (by dc : ∀ i, i < 2 → okW (read64 s1.mem (UInt64.ofNat (0x50000FF0 + 8 * i))) = true) i (by omega)
    · rw [y2] at hi
      exact (by dc : ∀ i, i < 128 → okW (read64 s1.mem (UInt64.ofNat (0x50002000 + 8 * i))) = true) i (by omega)
  oth c hc _ _ q := okW.live (mc_oth c (hc.elim (fun h => List.mem_append_left _ (rw1 h)) fun h => List.mem_append_right _ (oth h))) q
  reg i hi _ _ q := okW.live (mc_reg i hi) q
  stk i _ lt x k q := by
    rw [mc_sp] at lt q
    have lt : 0x400FFF40 - 304 + 8 * i < 0x40100000 := lt
    exact okW.live (mc_stk i (by omega)) q

/-! ## The run -/

/-- The process, with the collections of the machine's own run. -/
noncomputable abbrev envS : Env := env.stX (either env Hg Hg code 0x400000 0x400400) code 0x400000 256 0x400400 m0 []
/-- **What the collection asks**, of the machine that comes to it. -/
theorem preS1 : (envS.gc 0).pre s1.mem (s1.reg 17) (tpOf env []) := pre_first settled run_mc mc_pc fun h => .inr (fitS1.pre readyS1 rfl h)

/-- An object at the check is one for the machine at the call. -/
theorem isp1 {M : Nat → UInt8} (h : ∀ x : UInt64, env.O x → M x.toNat = s1.mem x.toNat) {w : UInt64} {x : Nat} {k : Bool} (q : Isp G s1.mem w x k) : Isp G M w x k := by
  have hh : G.H x := q.src.elim .inl fun q => .inr (.inr q)
  have hb : ∀ k, Gcr.bitAt M (G.base k) G.pb x = Gcr.bitAt s1.mem (G.base k) G.pb x := fun k => bitAt_agree k (geo.cov _ hh).1 (geo.cov _ hh).2 fun y hy => by
    have := h _ (mine y (.inr hy))
    rwa [show (UInt64.ofNat y).toNat = y by have := inG hy; rw [UInt64.toNat_ofNat']; omega] at this
  exact ⟨q.eq, q.al, q.src, (hb false).trans q.start, (hb true).trans q.kind⟩
theorem ic : Isp G s1.mem 0x50000FF1 0x50000FF0 true := ⟨by decide, by decide, by unfold Geo.F; decide, by dc, by dc⟩
theorem iv : Isp G s1.mem 0x50002009 0x50002000 false := ⟨by decide, by decide, by unfold Geo.F; decide, by dc, by dc⟩

/-- With the memory `M` the cons is at `q` in the other space, its words the same; the vector that was in the arena is there at `v`, and has the cons; thread 1's two words point to them; and it may go on. -/
structure Is (M : Nat → UInt8) (q v : Nat) : Prop where
  lo : 0x50001000 ≤ q ∧ 0x50001000 ≤ v
  hi : q + 16 ≤ 0x50002000 ∧ v + 1024 ≤ 0x50002000
  ap : q + 16 ≤ v ∨ v + 1024 ≤ q
  car : read64 M (UInt64.ofNat q) = 84
  cdr : read64 M (UInt64.ofNat (q + 8)) = nil
  hdr : read64 M (UInt64.ofNat v) = 0x7D32
  elt : read64 M (UInt64.ofNat (v + 16)) = UInt64.ofNat (q + 1)
  stk : read64 M 0x25000000 = UInt64.ofNat (v + 9)
  val : read64 M 0x10200098 = UInt64.ofNat (q + 1)
  flag : read64 M 0x10000FC8 = 0

/-- So it is for whoever sees the program's bytes the same. -/
theorem Is.agree {M M' : Nat → UInt8} {q v : Nat} (h : Is M q v) (hm : ∀ x : UInt64, env.O x → M' x.toNat = M x.toNat) : Is M' q v := by
  have h1 := h.lo; have h2 := h.hi
  have rd : ∀ a, 0x50001000 ≤ a → a + 8 ≤ 0x50002000 → read64 M' (UInt64.ofNat a) = read64 M (UInt64.ofNat a) := fun a a1 a2 => rd_agree (by omega) fun y y1 y2 => by
    have := hm (UInt64.ofNat y) (mine y (.inl (by unfold Geo.H; simp only [G]; omega)))
    rwa [show (UInt64.ofNat y).toNat = y by rw [UInt64.toNat_ofNat']; omega] at this
  have lw : ∀ a : UInt64, a.toNat + 8 ≤ 0x30000000 → (∀ r ∈ TR, a.toNat + 8 ≤ r.1 ∨ r.2 ≤ a.toNat) → read64 M' a = read64 M a := fun a l t => rd_bytes (by omega) fun y hy => by
    have := hm _ (free l t hy.1 hy.2)
    rwa [show (UInt64.ofNat y).toNat = y by have := hy.2; rw [UInt64.toNat_ofNat']; omega] at this
  exact ⟨h1, h2, h.ap, (rd q (by omega) (by omega)).trans h.car, (rd _ (by omega) (by omega)).trans h.cdr, (rd v (by omega) (by omega)).trans h.hdr, (rd _ (by omega) (by omega)).trans h.elt,
    (lw _ (by decide) (by decide)).trans h.stk, (lw _ (by decide) (by decide)).trans h.val, (lw _ (by decide) (by decide)).trans h.flag⟩

/-- **What the collection did.** -/
theorem gc0 : ∃ q v : Nat, (envS.gc 0).ρ 0x50000FF1 = UInt64.ofNat (q + 1) ∧ Is (envS.gc 0).mem q v := by
  obtain ⟨m1, m2, M1, va, tp1, G', PL, AL, t, ρ, q, p, N1, N2, T, y1, rfl, r, S, k, e⟩ := stopped_gc (H := Hg) (HS := Hg) (l0 := []) settled coll placed (F := F0) rfl before (by decide) (by decide) (by rw [vl1]; decide) preS1 readyS1 (.inl (by dc)) entry
    (by dc) (L := [⟨0, 0, 0⟩]) rfl win0 rfl trivial rfl (by dc)
  obtain rfl : (0 : UInt64) = tp1 := T.tp.symm.trans y1.tp
  have e : envS.gc 0 = _ := e
  rw [e]
  have heap := T.heap
  have v := S.mv
  -- thread 1's words are roots, whatever is said of the pieces
  have sm := same_mem readyS1 (M' := M1) (fun x hx => (y1.heap x hx).symm.trans (heap x hx))
  have a1 : (othAt G M1 0).act 1 := (sm.act (by decide)).mpr (by dc)
  have o1 : (othAt G M1 0).Oth PL AL 0x25000000 := .inl ⟨1, by decide, a1, (sm.RT (by decide) (by dc) _).mpr (.inl ⟨0, by dc, by dc⟩)⟩
  have o2 : (othAt G M1 0).Oth PL AL 0x10200098 := .inl ⟨1, by decide, a1, (sm.RT (by decide) (by dc) _).mpr (.inr (.inl ⟨0, by dc, by dc⟩))⟩
  have p1 := s_oth y1 r (code := code) (t := t) o1
  have p2 := s_oth y1 r (code := code) (t := t) o2
  have lw : ∀ a : UInt64, a.toNat + 8 ≤ 0x30000000 → (∀ r ∈ TR, a.toNat + 8 ≤ r.1 ∨ r.2 ≤ a.toNat) → read64 m1.mem a = read64 s1.mem a := fun a l t => rd_bytes (by omega) fun y hy => by
    have := heap _ (free l t hy.1 hy.2)
    rwa [show (UInt64.ofNat y).toNat = y by have := hy.2; rw [UInt64.toNat_ofNat']; omega] at this
  have w1 : read64 m1.mem 0x25000000 = 0x50002009 := (lw _ (by decide) (by decide)).trans (by dc)
  have w2 : read64 m1.mem 0x10200098 = 0x50000FF1 := (lw _ (by decide) (by decide)).trans (by dc)
  have Rv : Gcr.Reach G m1.mem ((rcxS env G PL AL m1 M1 code 0x400000 0x400400 t).KnS (acW M1 0) m1) 0x50002009 := .kn (.inr ⟨_, p1, w1.symm⟩)
  have Rc : Gcr.Reach G m1.mem ((rcxS env G PL AL m1 M1 code 0x400000 0x400400 t).KnS (acW M1 0) m1) 0x50000FF1 := .kn (.inr ⟨_, p2, w2.symm⟩)
  have Ic := isp1 (M := m1.mem) heap ic
  have Iv := isp1 (M := m1.mem) heap iv
  have rd : ∀ a w, a + 8 ≤ 0x50001000 ∨ 0x50002000 ≤ a → 0x50000000 ≤ a → a + 8 ≤ 0x50002400 → read64 s1.mem (UInt64.ofNat a) = w → read64 m1.mem (UInt64.ofNat a) = w := fun a w h1 h2 h3 e => by
    rw [← e]
    refine rd_agree (by omega) fun y y1 y2 => ?_
    have := heap (UInt64.ofNat y) (mine y (.inl (by unfold Geo.H; simp only [G]; omega)))
    rwa [show (UInt64.ofNat y).toNat = y by rw [UInt64.toNat_ofNat']; omega] at this
  have c0 := rd 0x50000FF0 84 (by decide) (by decide) (by decide) (by dc)
  have c1 := rd 0x50000FF8 nil (by decide) (by decide) (by decide) (by dc)
  have v0 := rd 0x50002000 0x7D32 (by decide) (by decide) (by decide) (by dc)
  have v2 := rd 0x50002010 0x50000FF1 (by decide) (by decide) (by decide) (by dc)
  have oc := v.obj _ _ _ Rc Ic
  have ov := v.obj _ _ _ Rv Iv
  have Pc := v.ptr _ _ _ Rc Ic
  have Pv := v.ptr _ _ _ Rv Iv
  have dj := v.inj _ _ _ _ _ _ Rc Rv Ic Iv (by decide)
  have zc : szs m1.mem 0x50000FF0 true = 16 := rfl
  have zv : szs m1.mem 0x50002000 false = 1024 := by unfold szs; rw [v0]; decide
  rw [zc] at oc dj
  rw [zv] at ov dj
  have hi : p ≤ 0x50002000 := S.kept.wf.hi
  have lc : 0x50001000 ≤ q 0x50000FF0 := oc.1
  have lv : 0x50001000 ≤ q 0x50002000 := ov.1
  have non : ∀ {w : UInt64}, (w.toNat < 0x50000000 ∨ 0x60000000 ≤ w.toNat) → ρ w = w := fun {w} h => v.non _ fun x k q => by
    have e := q.eq; have := q.src
    have tk : tg k = 1 ∨ tg k = 9 := by cases k <;> simp [tg]
    have this : G.F x := this
    unfold Geo.F at this; simp only [G] at this; omega
  have sw : Sw m1.mem 0x50002000 false 2 := .inr (by rw [v0]; decide)
  have nw : ¬ Sw m1.mem 0x50002000 false 0 := fun h => h.elim nofun fun h => absurd h.2.1 (by decide)
  refine ⟨q 0x50000FF0, q 0x50002000, of_n Pc.eq, ⟨lc, lv⟩, ⟨by omega, by omega⟩, dj, ?_, ?_, ?_, ?_, ?_, ?_, S.flag⟩
  · have := (oc.2.2.2 0 (by decide)).1 (.inl rfl)
    rw [c0, non (.inl (by decide))] at this; exact this
  · have := (oc.2.2.2 1 (by decide)).1 (.inl rfl)
    rw [c1, non (.inr (by decide))] at this; exact this
  · have := (ov.2.2.2 0 (by decide)).2 nw
    rw [v0] at this; exact this
  · have := (ov.2.2.2 2 (by decide)).1 sw
    rw [v2] at this; exact this.trans (of_n Pc.eq)
  · exact ((S.rt _ p1).trans (congrArg ρ w1)).trans (of_n Pv.eq)
  · exact ((S.rt _ p2).trans (congrArg ρ w2)).trans (of_n Pc.eq)

/-- **The whole run**: the function goes on after its collection and returns. -/
theorem whole : ∃ r Kr w, Runs envS img.prog 0 0 0x100000 B0 K0 (.ret r Kr w [0]) ∧ Kr 16 = false ∧ r.reg 16 = (envS.gc 0).ρ 0x50000FF1 ∧ r.mem = (envS.gc 0).mem := by
  obtain ⟨s', h⟩ := stGc
  let B2 := B1.gcd (envS.gc 0)
  have hm : step B2.s (.mov 16 1) = .next (B2.s.set 16 (B2.s.reg 1)) := rfl
  refine ⟨_, _, _, first (.gcOn (F := F0) (o := .gcCheck) (B := B1) rfl fits rfl rfl canGc h (by decide) (by rw [show B1.s.reg 18 = _ from vl1]; decide) (by dc) ?_
    (.op (F := F0) (o := .mov 16 1) (B := B2) rfl fits rfl ⟨by unfold Op.ok; decide, rfl, by decide, nofun, nofun, nofun, nofun⟩ hm nofun (.ret (F := F0) rfl fits rfl rfl))), ?_, ?_, rfl⟩
  · exact preS1
  · decide
  · show (envS.gc 0).ρ (s1.reg 1) = _; rw [v1]

/-- **The first thread collects while thread 1 is stopped, and comes back with the cons where the collector has put it**, though the space was full; thread 1's words point to where its objects are now, and it may go on. -/
theorem moved_run : GoesK env.kern code 0x400000 m0 [] (fun m' _ => m'.pc = back ∧ m'.sp = m0.sp ∧ ∃ q v : Nat, m'.reg 0 = UInt64.ofNat (q + 1) ∧ Is m'.mem q v) := by
  obtain ⟨r, Kr, w, h, k16, r16, rm⟩ := whole
  refine (stopped_returns (H := Hg) (HS := Hg) (l0 := []) settled coll placed (F := F0) rfl h (.inl (by dc)) entry (by dc) (L := [⟨0, 0, 0⟩]) rfl win0 rfl trivial rfl).mono ?_
  intro m' l' ⟨h1, h2, _, h4, h5, _⟩
  obtain ⟨q, v, g1, g⟩ := gc0
  exact ⟨h1.trans ((stX_ok (either_does settled coll)).gcod (b := 0xC0000) (by dc) _), h2, q, v, (h4 16 0 rfl (by decide) k16).trans (r16.trans g1), g.agree fun x hx => (h5 x hx).trans (by rw [rm])⟩

end DemoFu
end A64proof
