import A64proof.Proofs.Instance15Ready

/-!
# A program that fills its space, collects and goes on

The program makes a cons, comes to a GC check that finds no room, and returns the cons.  The collector's words are behind it, and x28 has their address.  `moved_run`: the machine comes back with a
pointer to a cons in the other space, the same words in it, and a heap from which the next collection can start.  It is so for a program without threads, and for a thread that collects its CPU's own space.  Nothing is assumed: what the collection does is what the collector's words do.
-/
namespace A64proof
namespace DemoMv
open Mvmproof Gcr
open Demo (fs nil back cfg_lt win_lt)
open DemoB (G geo inG hG bt)

/-! ## The collection, and on -/

variable [Use.Md]

/-- The only spaces that this program collects. -/
abbrev Hg : Geo → UInt64 → Prop := fun G' _ => G' = G
/-- The process, with the collections of the machine's own run. -/
noncomputable abbrev envS : Env := env.st Hg code 0x400000 256 0x400400 m0 []
theorem pre1 : Gcr.Pre env Hg s1.mem (s1.reg 17) (tpOf env []) := (alive1 (H := Hg) rfl fun _ _ => .inl).pre

/-- The cons, as the machine has it at the call. -/
theorem isp1 {M : Nat → UInt8} (h : ∀ x : UInt64, env.O x → M x.toNat = s1.mem x.toNat) : Isp G M 0x50000001 0x50000000 true := by
  have hh : G.H 0x50000000 := by unfold Geo.H; decide
  have hb : ∀ k, Gcr.bitAt M (G.base k) G.pb 0x50000000 = Gcr.bitAt s1.mem (G.base k) G.pb 0x50000000 := fun k => bitAt_agree k (geo.cov _ hh).1 (geo.cov _ hh).2 fun y hy => by
    have := h _ (mine y (.inr hy))
    rwa [show (UInt64.ofNat y).toNat = y by have := inG hy; rw [UInt64.toNat_ofNat']; omega] at this
  exact ⟨by decide, by decide, by unfold Geo.F; decide, (hb false).trans (by dk), (hb true).trans (by dk)⟩
theorem non {M : Nat → UInt8} {w : UInt64} (h : w.toNat < 0x50000000 ∨ 0x60000000 ≤ w.toNat) (x : Nat) (k : Bool) : ¬ Isp G M w x k := fun q => by
  have e := q.eq; have := q.src
  have tk : tg k = 1 ∨ tg k = 9 := by cases k <;> simp [tg]
  unfold Geo.F at this; simp only [G] at this; omega

/-- With the memory `M` and VA `va` the cons is at `q` in the other space, its words the same, and the heap can be collected again. -/
structure Is (M : Nat → UInt8) (va : UInt64) (q : Nat) : Prop where
  lo : 0x50001000 ≤ q
  hi : q + 16 ≤ 0x50002000
  car : read64 M (UInt64.ofNat q) = 84
  cdr : read64 M (UInt64.ofNat (q + 8)) = nil
  kept : Kept G.sw M va.toNat
  isp : Isp G.sw M (UInt64.ofNat (q + 1)) q true

/-- So it is for whoever sees the program's bytes the same. -/
theorem Is.agree {M M' : Nat → UInt8} {va : UInt64} {q : Nat} (h : Is M va q) (hm : ∀ x : UInt64, env.O x → M' x.toNat = M x.toNat) : Is M' va q := by
  have h1 := h.lo; have h2 := h.hi
  have ok' : G.sw.Ok := geo.sw (by decide) rfl
  have mine' : G.sw.Mine env := fun y h => mine y (h.imp (fun h => by unfold Geo.H Geo.sw at *; dsimp only at h ⊢; omega) id)
  have rd : ∀ a, 0x50001000 ≤ a → a + 8 ≤ 0x50002000 → read64 M' (UInt64.ofNat a) = read64 M (UInt64.ofNat a) := fun a a1 a2 => rd_agree (by omega) fun y y1 y2 => by
    have := hm (UInt64.ofNat y) (mine y (.inl (by unfold Geo.H; simp only [G]; omega)))
    rwa [show (UInt64.ofNat y).toNat = y by rw [UInt64.toNat_ofNat']; omega] at this
  refine ⟨h1, h2, (rd q h1 (by omega)).trans h.car, (rd _ (by omega) (by omega)).trans h.cdr, h.kept.mach ok' mine' hm, ?_⟩
  have hh : G.sw.H q := h.isp.src.h
  have hb : ∀ k, Gcr.bitAt M' (G.sw.base k) G.sw.pb q = Gcr.bitAt M (G.sw.base k) G.sw.pb q := fun k => bitAt_agree k (ok'.cov _ hh).1 (ok'.cov _ hh).2 fun y hy => by
    have := hm _ (mine y (.inr hy))
    rwa [show (UInt64.ofNat y).toNat = y by have := inG hy; rw [UInt64.toNat_ofNat']; omega] at this
  exact ⟨h.isp.eq, h.isp.al, h.isp.src, (hb false).trans h.isp.start, (hb true).trans h.isp.kind⟩

/-- **What a collection does** that finds the program's memory as `s1` has it and reaches the cons. -/
theorem swept_is {m1 m2 : A64proof.A} {M1 : Nat → UInt8} {c : List UInt32} {t : UInt64} {ρ : UInt64 → UInt64} {q : Nat → Nat} {p : Nat} (S : Swept (rcx env G m1 M1 c 0x400000 0x400400 t) m1 m2 ρ q p)
    (heap : ∀ x : UInt64, env.O x → m1.mem x.toNat = s1.mem x.toNat)
    (R : Gcr.Reach G m1.mem ((rcx env G m1 M1 c 0x400000 0x400400 t).Kn m1) 0x50000001) :
    ∃ q : Nat, ρ 0x50000001 = UInt64.ofNat (q + 1) ∧ Is m2.mem (m2.reg 24) q := by
  have I := isp1 (M := m1.mem) heap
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
    have := heap (UInt64.ofNat y) (mine y (.inl (by unfold Geo.H; simp only [G]; omega)))
    rwa [show (UInt64.ofNat y).toNat = y by rw [UInt64.toNat_ofNat']; omega] at this
  have w0 := rd 0 84 (by decide) (by dk)
  have w1 := rd 1 nil (by decide) (by dk)
  refine ⟨q 0x50000000, of_n P.eq, o1, by omega, ?_, ?_, S.kept rfl, ?_⟩
  · have := (o.2.2.2 0 (by decide)).1 (.inl rfl)
    rw [w0, v.non _ (non (.inl (by decide)))] at this; exact this
  · have := (o.2.2.2 1 (by decide)).1 (.inl rfl)
    rw [w1, v.non _ (non (.inr (by decide)))] at this; exact this
  · have := P; rwa [of_n P.eq] at this

/-- **What the collection did.** -/
theorem gc0 : ∃ q : Nat, (envS.gc 0).ρ 0x50000001 = UInt64.ofNat (q + 1) ∧ Is (envS.gc 0).mem (envS.gc 0).va q := by
  obtain ⟨m1, m2, M1, va, tp, G', t, ρ, q, p, N1, N2, T, -, rfl, -, S, k, e⟩ := settled_gc (H := Hg) (l0 := []) settled placed' (F := ⟨0, body0.toList⟩) rfl before (by decide) (by decide) (by rw [vl1]; decide) pre1 (.inl (by dk)) entry
    (by dk) (L := [⟨0, 0, 0⟩]) rfl win0 rfl trivial rfl (by dk)
  have e : envS.gc 0 = _ := e
  rw [e]
  exact swept_is S T.heap (k false _ (.inr (.inr (.inr (.inr ⟨1, by decide, by decide, by decide, by decide, v1, nofun, by decide⟩)))))

/-- **The whole run**: the function goes on after its collection and returns. -/
theorem whole : ∃ r Kr w, Runs envS img.prog 0 0 0x100000 B0 K0 (.ret r Kr w [0]) ∧ Kr 16 = false ∧ Kr 17 = false ∧ r.reg 16 = (envS.gc 0).ρ 0x50000001 ∧ r.reg 17 = (envS.gc 0).va ∧ r.mem = (envS.gc 0).mem := by
  obtain ⟨s', h⟩ := stGc
  let B2 := B1.gcd (envS.gc 0)
  have hm : step B2.s (.mov 16 1) = .next (B2.s.set 16 (B2.s.reg 1)) := rfl
  refine ⟨_, _, _, first (F := ⟨0, body0.toList⟩) rfl fits rfl (.gcOn (F := ⟨0, body0.toList⟩) (o := .gcCheck) (B := B1) rfl fits rfl rfl canGc h (by decide) (by rw [show B1.s.reg 18 = _ from vl1]; decide) (by dk) ?_
    (.op (F := ⟨0, body0.toList⟩) (o := .mov 16 1) (B := B2) rfl fits rfl ⟨by unfold Op.ok; decide, rfl, by decide, nofun, nofun, nofun, nofun⟩ hm nofun (.ret (F := ⟨0, body0.toList⟩) rfl fits rfl rfl))), ?_, ?_, ?_, rfl, rfl⟩
  · show (gcOf _ _ _ _ _ _ _ _ 0).pre _ _ _
    rw [gcOf_pre]; exact pre1
  · decide
  · decide
  · show (envS.gc 0).ρ (s1.reg 1) = _; rw [v1]

/-- **The machine makes the cons, finds no room, collects, and comes back with the cons where the collector has put it**: in the other space, with its words, the heap as the next collection asks. -/
theorem moved_run : GoesK env.kern code 0x400000 m0 [] (fun m' _ => m'.pc = back ∧ m'.sp = m0.sp ∧ ∃ q : Nat, m'.reg 0 = UInt64.ofNat (q + 1) ∧ Is m'.mem (m'.reg 24) q) := by
  obtain ⟨r, Kr, w, h, k16, k17, r16, r17, rm⟩ := whole
  refine (settled_returns (H := Hg) (l0 := []) settled placed' (F := ⟨0, body0.toList⟩) rfl h (.inl (by dk)) entry (by dk) (L := [⟨0, 0, 0⟩]) rfl win0 rfl trivial rfl).mono ?_
  intro m' l' ⟨h1, h2, _, h4, h5, _⟩
  obtain ⟨q, g1, g⟩ := gc0
  refine ⟨h1.trans ((st_ok settled).gcod (b := 0xC0000) (by dk) _), h2, q, (h4 16 0 rfl (by decide) k16).trans (r16.trans g1), ?_⟩
  rw [h4 17 24 rfl (by decide) k17, r17]; exact g.agree fun x hx => (h5 x hx).trans (by rw [rm])

end DemoMv
end A64proof
