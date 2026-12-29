import A64proof.Proofs.Instance20Ready

/-!
# A program that collects while another thread is stopped, and goes on

`moved_run`: the first thread makes a cons, comes to a GC check that finds no room, and collects the space that all share.  It comes back with the cons in the other space, and thread 1, that is stopped, has the pointer to it that is right now,
on its stack and in its window, and may go on.  What `ReadyS` asks is shown of the program's own memory (`readyS1`); what the collection does is what the collector's words do.
-/
namespace A64proof
namespace DemoSt
open Mvmproof Gcr
open Demo (nil back)
open DemoB (G geo inG hG)
attribute [local instance] anyLoc

/-- The only space that this program collects. -/
abbrev Hg : Geo → UInt64 → Prop := fun G' _ => G' = G
/-- The process, with the collections of the machine's own run. -/
noncomputable abbrev envS : Env := env.stX (either env Hg Hg code 0x400000 0x400400) code 0x400000 256 0x400400 m0 []
theorem preS1 {n : Nat} : (envS.gc n).pre s1.mem (s1.reg 17) (tpOf env []) := pre_any fun _ h => .inr (readyS1.pre rfl (fun _ => trivial) (by dc) h)

/-- The cons, as the machine has it at the call. -/
theorem isp1 {M : Nat → UInt8} (h : ∀ x : UInt64, env.O x → M x.toNat = s1.mem x.toNat) : Isp G M 0x50000001 0x50000000 true := by
  have hh : G.H 0x50000000 := by unfold Geo.H; decide
  have hb : ∀ k, Gcr.bitAt M (G.base k) G.pb 0x50000000 = Gcr.bitAt s1.mem (G.base k) G.pb 0x50000000 := fun k => bitAt_agree k (geo.cov _ hh).1 (geo.cov _ hh).2 fun y hy => by
    have := h _ (mine y (.inr hy))
    rwa [show (UInt64.ofNat y).toNat = y by have := inG hy; rw [UInt64.toNat_ofNat']; omega] at this
  exact ⟨by decide, by decide, by unfold Geo.F; decide, (hb false).trans (by dc), (hb true).trans (by dc)⟩

/-- With the memory `M` the cons is at `q` in the other space, its words the same; thread 1's two words point to it; and it may go on. -/
structure Is (M : Nat → UInt8) (q : Nat) : Prop where
  lo : 0x50001000 ≤ q
  hi : q + 16 ≤ 0x50002000
  car : read64 M (UInt64.ofNat q) = 84
  cdr : read64 M (UInt64.ofNat (q + 8)) = nil
  stk : read64 M 0x25000008 = UInt64.ofNat (q + 1)
  val : read64 M 0x10200098 = UInt64.ofNat (q + 1)
  flag : read64 M 0x10000FC8 = 0

/-- So it is for whoever sees the program's bytes the same. -/
theorem Is.agree {M M' : Nat → UInt8} {q : Nat} (h : Is M q) (hm : ∀ x : UInt64, env.O x → M' x.toNat = M x.toNat) : Is M' q := by
  have h1 := h.lo; have h2 := h.hi
  have rd : ∀ a, 0x50001000 ≤ a → a + 8 ≤ 0x50002000 → read64 M' (UInt64.ofNat a) = read64 M (UInt64.ofNat a) := fun a a1 a2 => rd_agree (by omega) fun y y1 y2 => by
    have := hm (UInt64.ofNat y) (mine y (.inl (by unfold Geo.H; simp only [G]; omega)))
    rwa [show (UInt64.ofNat y).toNat = y by rw [UInt64.toNat_ofNat']; omega] at this
  have lw : ∀ a : UInt64, a.toNat + 8 ≤ 0x30000000 → (∀ r ∈ TR, a.toNat + 8 ≤ r.1 ∨ r.2 ≤ a.toNat) → read64 M' a = read64 M a := fun a l t => rd_bytes (by omega) fun y hy => by
    have := hm _ (free l t hy.1 hy.2)
    rwa [show (UInt64.ofNat y).toNat = y by have := hy.2; rw [UInt64.toNat_ofNat']; omega] at this
  exact ⟨h1, h2, (rd q h1 (by omega)).trans h.car, (rd _ (by omega) (by omega)).trans h.cdr, (lw _ (by decide) (by decide)).trans h.stk, (lw _ (by decide) (by decide)).trans h.val, (lw _ (by decide) (by decide)).trans h.flag⟩

/-- **What the collection did.** -/
theorem gc0 : ∃ q : Nat, (envS.gc 0).ρ 0x50000001 = UInt64.ofNat (q + 1) ∧ Is (envS.gc 0).mem q := by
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
  have o1 : (othAt G M1 0).Oth PL AL 0x25000008 := .inl ⟨1, by decide, a1, (sm.RT (by decide) (by dc) _).mpr (.inl ⟨1, by dc, by dc⟩)⟩
  have o2 : (othAt G M1 0).Oth PL AL 0x10200098 := .inl ⟨1, by decide, a1, (sm.RT (by decide) (by dc) _).mpr (.inr (.inl ⟨0, by dc, by dc⟩))⟩
  have p1 := s_oth y1 r (code := code) (t := t) o1
  have p2 := s_oth y1 r (code := code) (t := t) o2
  have lw : ∀ a : UInt64, a.toNat + 8 ≤ 0x30000000 → (∀ r ∈ TR, a.toNat + 8 ≤ r.1 ∨ r.2 ≤ a.toNat) → read64 m1.mem a = read64 s1.mem a := fun a l t => rd_bytes (by omega) fun y hy => by
    have := heap _ (free l t hy.1 hy.2)
    rwa [show (UInt64.ofNat y).toNat = y by have := hy.2; rw [UInt64.toNat_ofNat']; omega] at this
  have w1 : read64 m1.mem 0x25000008 = 0x50000001 := (lw _ (by decide) (by decide)).trans (by dc)
  have w2 : read64 m1.mem 0x10200098 = 0x50000001 := (lw _ (by decide) (by decide)).trans (by dc)
  have R : Gcr.Reach G m1.mem ((rcxS env G PL AL m1 M1 code 0x400000 0x400400 t).KnS (acW M1 0) m1) 0x50000001 := .kn (.inr ⟨_, p1, w1.symm⟩)
  have I := isp1 (M := m1.mem) heap
  have o := v.obj _ _ _ R I
  have P := v.ptr _ _ _ R I
  have z : szs m1.mem 0x50000000 true = 16 := rfl
  rw [z] at o
  have hi : p ≤ 0x50002000 := S.kept.wf.hi
  have lo : 0x50001000 ≤ q 0x50000000 := o.1
  have non : ∀ {w : UInt64}, (w.toNat < 0x50000000 ∨ 0x60000000 ≤ w.toNat) → ρ w = w := fun {w} h => v.non _ fun x k q => by
    have e := q.eq; have := q.src
    have tk : tg k = 1 ∨ tg k = 9 := by cases k <;> simp [tg]
    have this : G.F x := this
    unfold Geo.F at this; simp only [G] at this; omega
  have rd : ∀ i w, i < 2 → read64 s1.mem (UInt64.ofNat (0x50000000 + 8 * i)) = w → read64 m1.mem (UInt64.ofNat (0x50000000 + 8 * i)) = w := fun i w hi e => by
    rw [← e]
    refine rd_agree (by omega) fun y y1 y2 => ?_
    have := heap (UInt64.ofNat y) (mine y (.inl (by unfold Geo.H; simp only [G]; omega)))
    rwa [show (UInt64.ofNat y).toNat = y by rw [UInt64.toNat_ofNat']; omega] at this
  have c0 := rd 0 84 (by decide) (by dc)
  have c1 := rd 1 nil (by decide) (by dc)
  refine ⟨q 0x50000000, of_n P.eq, lo, by omega, ?_, ?_, ?_, ?_, S.flag⟩
  · have := (o.2.2.2 0 (by decide)).1 (.inl rfl)
    rw [c0, non (.inl (by decide))] at this; exact this
  · have := (o.2.2.2 1 (by decide)).1 (.inl rfl)
    rw [c1, non (.inr (by decide))] at this; exact this
  · exact ((S.rt _ p1).trans (congrArg ρ w1)).trans (of_n P.eq)
  · exact ((S.rt _ p2).trans (congrArg ρ w2)).trans (of_n P.eq)

/-- **The whole run**: the function goes on after its collection and returns. -/
theorem whole : ∃ r Kr w, Runs envS img.prog 0 0 0x100000 B0 K0 (.ret r Kr w [0]) ∧ Kr 16 = false ∧ r.reg 16 = (envS.gc 0).ρ 0x50000001 ∧ r.mem = (envS.gc 0).mem := by
  obtain ⟨s', h⟩ := stGc
  let B2 := B1.gcd (envS.gc 0)
  have hm : step B2.s (.mov 16 1) = .next (B2.s.set 16 (B2.s.reg 1)) := rfl
  refine ⟨_, _, _, first (.gcOn (F := F0) (o := .gcCheck) (B := B1) rfl fits rfl rfl canGc h (by decide) (by rw [show B1.s.reg 18 = _ from vl1]; decide) (by dc) ?_
    (.op (F := F0) (o := .mov 16 1) (B := B2) rfl fits rfl ⟨by unfold Op.ok; decide, rfl, by decide, nofun, nofun, nofun, nofun⟩ hm nofun (.ret (F := F0) rfl fits rfl rfl))), ?_, ?_, rfl⟩
  · exact preS1
  · decide
  · show (envS.gc 0).ρ (s1.reg 1) = _; rw [v1]

/-- **The first thread collects while thread 1 is stopped, and comes back with the cons where the collector has put it**; thread 1's stack and window point there, too, and it may go on. -/
theorem moved_run : GoesK env.kern code 0x400000 m0 [] (fun m' _ => m'.pc = back ∧ m'.sp = m0.sp ∧ ∃ q : Nat, m'.reg 0 = UInt64.ofNat (q + 1) ∧ Is m'.mem q) := by
  obtain ⟨r, Kr, w, h, k16, r16, rm⟩ := whole
  refine (stopped_returns (H := Hg) (HS := Hg) (l0 := []) settled coll placed (F := F0) rfl h (.inl (by dc)) entry (by dc) (L := [⟨0, 0, 0⟩]) rfl win0 rfl trivial rfl).mono ?_
  intro m' l' ⟨h1, h2, _, h4, h5, _⟩
  obtain ⟨q, g1, g⟩ := gc0
  exact ⟨h1.trans ((stX_ok (either_does settled coll)).gcod (b := 0xC0000) (by dc) _), h2, q, (h4 16 0 rfl (by decide) k16).trans (r16.trans g1), g.agree fun x hx => (h5 x hx).trans (by rw [rm])⟩

end DemoSt
end A64proof
