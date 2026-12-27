import A64proof.Proofs.Instance15Ready

/-!
# A program that fills its space, collects and goes on

The program makes a cons, comes to a GC check that finds no room, and returns the cons.  The collector's words are behind it, and x28 has their address.  `moved_run`: the machine comes back with a
pointer to a cons in the other space, the same words in it, and a heap from which the next collection can start.  Nothing is assumed: what the collection does is what the collector's words do.
-/
namespace A64proof
namespace DemoMv
open Mvmproof Gcr
open Demo (fs nil back cfg_lt win_lt)
open DemoB (G geo inG hG bt)

/-! ## The collection, and on -/

/-- The only spaces that this program collects. -/
abbrev Hg : Geo → Prop := (· = G)
/-- The process, with the collections of the machine's own run. -/
noncomputable abbrev envS : Env := env.st Hg code 0x400000 256 0x400400 m0 []
theorem pre1 : Gcr.Pre env Hg s1.mem (s1.reg 17) (tpOf env []) := by rw [va1]; exact ⟨G, rfl, ready⟩

/-- The cons, as the machine has it at the call. -/
theorem isp1 {M : Nat → UInt8} (h : ∀ x : UInt64, env.O x → M x.toNat = s1.mem x.toNat) : Isp G M 0x50000001 0x50000000 true := by
  have hh : G.H 0x50000000 := by unfold Geo.H; decide
  have hb : ∀ k, Gcr.bitAt M (G.base k) G.pb 0x50000000 = Gcr.bitAt s1.mem (G.base k) G.pb 0x50000000 := fun k => bitAt_agree k (geo.cov _ hh).1 (geo.cov _ hh).2 fun y hy => by
    have := h _ (mine y (.inr hy))
    rwa [show (UInt64.ofNat y).toNat = y by have := inG hy; rw [UInt64.toNat_ofNat']; omega] at this
  exact ⟨by decide, by decide, by unfold Geo.F; decide, (hb false).trans (by decide +kernel), (hb true).trans (by decide +kernel)⟩
theorem non {M : Nat → UInt8} {w : UInt64} (h : w.toNat < 0x50000000 ∨ 0x60000000 ≤ w.toNat) (x : Nat) (k : Bool) : ¬ Isp G M w x k := fun q => by
  have e := q.eq; have := q.src
  have tk : tg k = 1 ∨ tg k = 9 := by cases k <;> simp [tg]
  unfold Geo.F at this; simp only [G] at this; omega

/-- **What the collection did**: the cons is at `q`, its words the same, and the heap can be collected again. -/
theorem gc0 : ∃ q : Nat, (0x50001000 ≤ q ∧ q + 16 ≤ 0x50002000) ∧ (envS.gc 0).ρ 0x50000001 = UInt64.ofNat (q + 1) ∧ read64 (envS.gc 0).mem (UInt64.ofNat q) = 84 ∧
    read64 (envS.gc 0).mem (UInt64.ofNat (q + 8)) = nil ∧ Kept G.sw (envS.gc 0).mem (envS.gc 0).va.toNat ∧ Isp G.sw (envS.gc 0).mem (UInt64.ofNat (q + 1)) q true := by
  obtain ⟨m1, m2, M1, va, tp, G', t, ρ, q, p, N1, N2, T, -, rfl, -, S, e⟩ := settled_gc (H := Hg) (l0 := []) settled placed' (F := ⟨0, body0.toList⟩) rfl before (by decide) pre1 (.inl (by decide +kernel)) entry
    (by decide +kernel) (L := [⟨0, 0, 0⟩]) rfl win0 rfl trivial rfl (by decide)
  have e : envS.gc 0 = _ := e
  rw [e]
  show ∃ q : Nat, _ ∧ ρ _ = _ ∧ read64 m2.mem _ = _ ∧ read64 m2.mem _ = _ ∧ Kept G.sw m2.mem (m2.reg 24).toNat ∧ Isp G.sw m2.mem _ _ _
  have I := isp1 (M := m1.mem) T.heap
  have R : Gcr.Reach G m1.mem ((rcx env G m1 M1 code 0x400000 0x400400 t).Kn m1) 0x50000001 := .kn (.inl ⟨1, by decide, ((T.regs 1 1 rfl (by decide)).trans v1).symm⟩)
  have v := S.mv
  have o := v.obj _ _ _ R I
  have P := v.ptr _ _ _ R I
  have z : szs m1.mem 0x50000000 true = 16 := rfl
  rw [z] at o
  have hi : p ≤ 0x50002000 := (v.wf rfl).wf.hi
  have o1 : 0x50001000 ≤ q 0x50000000 := o.1
  have rd : ∀ i w, i < 2 → read64 s1.mem (UInt64.ofNat (0x50000000 + 8 * i)) = w → read64 m1.mem (UInt64.ofNat (0x50000000 + 8 * i)) = w := fun i w hi e => by
    rw [← e]
    refine rd_agree (by omega) fun y y1 y2 => ?_
    have := T.heap (UInt64.ofNat y) (mine y (.inl (by unfold Geo.H; simp only [G]; omega)))
    rwa [show (UInt64.ofNat y).toNat = y by rw [UInt64.toNat_ofNat']; omega] at this
  have w0 := rd 0 84 (by decide) (by decide +kernel)
  have w1 := rd 1 nil (by decide) (by decide +kernel)
  refine ⟨q 0x50000000, ⟨o1, by omega⟩, of_n P.eq, ?_, ?_, S.kept rfl, ?_⟩
  · have := (o.2.2.2 0 (by decide)).1 (.inl rfl)
    rw [w0, v.non _ (non (.inl (by decide)))] at this; exact this
  · have := (o.2.2.2 1 (by decide)).1 (.inl rfl)
    rw [w1, v.non _ (non (.inr (by decide)))] at this; exact this
  · have := P; rwa [of_n P.eq] at this

/-- **The whole run**: the function goes on after its collection and returns. -/
theorem whole : ∃ r Kr w, Runs envS img.prog 0 0 0x100000 B0 K0 (.ret r Kr w [0]) ∧ Kr 16 = false ∧ Kr 17 = false ∧ r.reg 16 = (envS.gc 0).ρ 0x50000001 ∧ r.reg 17 = (envS.gc 0).va ∧ r.mem = (envS.gc 0).mem := by
  obtain ⟨s', h⟩ := stGc
  let B2 := B1.gcd (envS.gc 0)
  have hm : step B2.s (.mov 16 1) = .next (B2.s.set 16 (B2.s.reg 1)) := rfl
  refine ⟨_, _, _, first (.gcOn (F := ⟨0, body0.toList⟩) (o := .gcCheck) (B := B1) rfl fits rfl rfl canGc h (by decide) (by decide) ?_
    (.op (F := ⟨0, body0.toList⟩) (o := .mov 16 1) (B := B2) rfl fits rfl ⟨by unfold Op.ok; decide, rfl, by decide, nofun, nofun, nofun, nofun⟩ hm nofun (.ret (F := ⟨0, body0.toList⟩) rfl fits rfl rfl))), ?_, ?_, ?_, rfl, rfl⟩
  · show (gcOf _ _ _ _ _ _ _ 0).pre _ _ _
    rw [gcOf_pre]; exact pre1
  · decide
  · decide
  · show (envS.gc 0).ρ (s1.reg 1) = _; rw [v1]

/-- **The machine makes the cons, finds no room, collects, and comes back with the cons where the collector has put it**: in the other space, with its words, the heap as the next collection asks. -/
theorem moved_run : GoesK env.kern code 0x400000 m0 [] (fun m' _ => m'.pc = back ∧ m'.sp = m0.sp ∧ ∃ q : Nat, (0x50001000 ≤ q ∧ q + 16 ≤ 0x50002000) ∧ m'.reg 0 = UInt64.ofNat (q + 1) ∧
    read64 m'.mem (UInt64.ofNat q) = 84 ∧ read64 m'.mem (UInt64.ofNat (q + 8)) = nil ∧ Kept G.sw m'.mem (m'.reg 24).toNat ∧ Isp G.sw m'.mem (UInt64.ofNat (q + 1)) q true) := by
  obtain ⟨r, Kr, w, h, k16, k17, r16, r17, rm⟩ := whole
  refine (settled_returns (H := Hg) (l0 := []) settled placed' (F := ⟨0, body0.toList⟩) rfl h (.inl (by decide +kernel)) entry (by decide +kernel) (L := [⟨0, 0, 0⟩]) rfl win0 rfl trivial rfl).mono ?_
  intro m' l' ⟨h1, h2, _, h4, h5, _⟩
  obtain ⟨q, hq, g1, g2, g3, g4, g5⟩ := gc0
  have hm : ∀ x : UInt64, env.O x → m'.mem x.toNat = (envS.gc 0).mem x.toNat := fun x hx => (h5 x hx).trans (by rw [rm])
  have ok' : G.sw.Ok := geo.sw (by decide) rfl
  have mine' : G.sw.Mine env := fun y h => mine y (h.imp (fun h => by unfold Geo.H Geo.sw at *; dsimp only at h ⊢; omega) id)
  have rd : ∀ a, 0x50001000 ≤ a → a + 8 ≤ 0x50002000 → read64 m'.mem (UInt64.ofNat a) = read64 (envS.gc 0).mem (UInt64.ofNat a) := fun a a1 a2 => rd_agree (by omega) fun y y1 y2 => by
    have := hm (UInt64.ofNat y) (mine y (.inl (by unfold Geo.H; simp only [G]; omega)))
    rwa [show (UInt64.ofNat y).toNat = y by rw [UInt64.toNat_ofNat']; omega] at this
  refine ⟨h1.trans ((st_ok settled).gcod (b := 0xC0000) (by decide) _), h2, q, hq, (h4 16 0 rfl (by decide) k16).trans (r16.trans g1), (rd q hq.1 (by omega)).trans g2, (rd _ (by omega) (by omega)).trans g3, ?_, ?_⟩
  · rw [h4 17 24 rfl (by decide) k17, r17]; exact g4.mach ok' mine' hm
  · have hh : G.sw.H q := g5.src.h
    have hb : ∀ k, Gcr.bitAt m'.mem (G.sw.base k) G.sw.pb q = Gcr.bitAt (envS.gc 0).mem (G.sw.base k) G.sw.pb q := fun k => bitAt_agree k (ok'.cov _ hh).1 (ok'.cov _ hh).2 fun y hy => by
      have := hm _ (mine y (.inr hy))
      rwa [show (UInt64.ofNat y).toNat = y by have := inG hy; rw [UInt64.toNat_ofNat']; omega] at this
    exact ⟨g5.eq, g5.al, g5.src, (hb false).trans g5.start, (hb true).trans g5.kind⟩

end DemoMv
end A64proof
