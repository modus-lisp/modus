import Mvmproof.Proofs.CollEntryAll

/-!
# From the call to the return

`called_swept`: called at `m0`, the collector comes back with the machine `m0.swept a` for an answer `a` that is as asked (`Lay.Coll`).  `Called`: what is asked of the call, `Call` without what the entry does; `Ent` is about the
words the entry goes by.
-/
namespace Mvmproof.Gcp
open Mvmproof
open Mvmproof.Co (Rts PtrC PtrO boxed Live Slot Moved)
variable [Gca] [Hosted]

/-- The byte is in none of the words the entry writes, the frame's apart. -/
def Rcx.Unw (C : Rcx) (y : Nat) : Prop := ∀ i, i < 24 → 12 < i → ¬ Bw (C.ea i) y

/-- The word at `c` is no root, but it points to no object, and the collector leaves it alone. -/
def Rcx.Nul (C : Rcx) (H : UInt64 → Prop) (m0 : X) (c : Nat) : Prop := c + 8 < 2 ^ 64 ∧ (¬ PtrC (C.ob H m0.mem) (read64 m0.mem (UInt64.ofNat c)) ∧ ¬ PtrO (C.ob H m0.mem) (read64 m0.mem (UInt64.ofNat c))) ∧
  ∀ b, c ≤ b → b < c + 8 → C.Quiet b ∧ ¬ C.G.H b ∧ C.Unw b

/-- Stack `i` calls the collector at `m0`. -/
structure Called {ι : Type} (C : Rcx) (Y : _root_.Mvmproof.Lay ι) (i : ι) (H Ch : UInt64 → Prop) (m0 : X) : Prop where
  ok : Y.Ok
  h : ∀ y : UInt64, C.G.H y.toNat → H y
  /-- objects live in the program's bytes; so are the fixed roots and the space's bounds -/
  ho : ∀ y, H y → Y.O y
  lo : ∀ b ∈ Rts ++ [268435520, 268435536], ∀ k : Nat, k < 8 → Y.O (b + k.toUInt64)
  /-- where the return address and 12 registers go is not the program's, and on no other stack -/
  fr : C.bp.toNat + 104 ≤ Y.hi i ∧ ∀ c, C.bp.toNat ≤ c → c < C.bp.toNat + 104 → ¬ Y.O (UInt64.ofNat c) ∧ ∀ j, j ≠ i → ¬ Y.stk j (UInt64.ofNat c)
  /-- the registers that are not saved point to no object -/
  np : ∀ p, p = 4 ∨ p = 12 ∨ p = 14 ∨ p = 15 → ¬ PtrC (C.ob H m0.mem) (m0.reg p) ∧ ¬ PtrO (C.ob H m0.mem) (m0.reg p)
  /-- nor do code addresses; no object is on a stack -/
  ra : ∀ w, Y.ra w ∨ w = UInt64.ofNat (m0.rip + 5) → ¬ PtrC (C.ob H m0.mem) w ∧ ¬ PtrO (C.ob H m0.mem) w
  st : ∀ j w, Y.stk j w → ¬ H w
  /-- the stacks' words are roots, or point to nothing; and the fixed ones are -/
  own : ∀ c, c % 8 = 0 → C.bp.toNat + 104 ≤ c → c < Y.hi i → C.D c ∨ C.Nul H m0 c
  par : ∀ j, j ≠ i → ∀ s, Y.par j m0.mem = some s → ∀ c, c % 8 = 0 → s ≤ c → c < Y.hi j → C.D c ∨ C.Nul H m0 c
  /-- the words above the others' outermost frames, if they are as they should be, it leaves alone -/
  tw : ∀ j, j ≠ i → ∀ q, Y.tw j q → Y.ra (read64 m0.mem q) → C.Nul H m0 q.toNat
  rts : ∀ b ∈ Rts, C.D b.toNat ∧ (b.toNat + 8 ≤ C.bp.toNat ∨ C.bp.toNat + 104 ≤ b.toNat)
  /-- the windows and the handler frames, and the rest of what the program knows, the collector leaves alone; the word that stops the threads it sets, and clears -/
  win : ∀ y : UInt64, (Y.win i y ∨ ∃ j, Y.hk j y) → ¬ H y ∧ C.Quiet y.toNat ∧ C.Unw y.toNat
  rest : ∀ y : UInt64, Y.O y → (∀ k, ¬ CcW (Y.fs k) y) → ¬ H y → ¬ Ch y → (C.Quiet y.toNat ∧ C.Unw y.toNat) ∨ Flag y.toNat
  /-- the bitmaps and the words that say where they are are the program's -/
  bo : ∀ y : UInt64, C.G.In y.toNat → Y.O y
  co : ∀ b ∈ cfgWords, ∀ k : Nat, k < 8 → Y.O (b + k.toUInt64)
  /-- the marks are right, and are those of objects in the space being left or in the lock arena -/
  mks : Obs C.G.toBm (Mo C.G.toBm m0.mem) m0.mem
  src : ∀ x k, Mo C.G.toBm m0.mem x k → C.G.F x
  hd : ∀ x k, Mo C.G.toBm m0.mem x k → Hd C.G.toBm k (read64 m0.mem (UInt64.ofNat x))
  big : 65536 ≤ C.G.hi - C.G.lo ∧ C.G.te < 2 ^ 61

section
variable {ι : Type} {C : Rcx} {Y : _root_.Mvmproof.Lay ι} {i : ι} {H Ch : UInt64 → Prop} {m0 : X} {s0 : UInt64}

/-- The words the entry writes above the frame's are ones that stay. -/
theorem Ent.stay (E : Ent C m0) (hC : C.All s0) (hf : C.Fin) {i : Nat} (h1 : i < 24) (h2 : 12 < i) : C.Kw (C.ea i) := by
  rcases (by omega : i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hC.b.tb
  · exact hC.b.me
  · exact hC.a.f1
  · exact hC.a.f2
  · exact (hf.kw 9 (by decide)).1
  · exact (hf.kw 7 (by decide)).1
  · exact (hf.kw 6 (by decide)).1
  · exact E.k
  · exact (hf.k (C.tb + 128) (by unfold Rcx.rds; simp only [List.mem_cons, true_or, or_true])).1
  · exact (hf.kw 10 (by decide)).1
  · exact (hf.kw 2 (by decide)).1

/-- A byte in one of them stays. -/
theorem Ent.stayb (E : Ent C m0) (hC : C.All s0) (hf : C.Fin) {i y : Nat} (h1 : i < 24) (h2 : 12 < i) (h : Bw (C.ea i) y) : C.K y := by
  have k := E.stay hC hf h1 h2 (y - (C.ea i).toNat) (by unfold Bw at h; omega)
  have l := (E.loc.tp i (by omega)).1
  have e := an (a := (C.ea i).toNat) (i := y - (C.ea i).toNat) (by unfold Bw at h; omega)
  rw [UInt64.ofNat_toNat] at e
  rw [e] at k
  rwa [show (C.ea i).toNat + (y - (C.ea i).toNat) = y by unfold Bw at h; omega] at k

/-- What the entry leaves alone. -/
theorem Ent.kept (E : Ent C m0) (hf : C.Fin) (ho : C.Ok) {y : Nat} (o : Off C.sp 15 y) (f : y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y) (u : C.Unw y) : C.M0 y = m0.mem y :=
  E.em.fr y o fun i hi b => by
    by_cases c : 12 < i
    · exact u i hi c b
    · have := Ent.topb hf ho
      unfold Bw at b; rw [ea_fp (by omega), on (by omega)] at b; omega

theorem Ent.kpt (E : Ent C m0) (hC : C.All s0) (hf : C.Fin) {c : Nat} (d : C.D c) (f : c + 8 ≤ C.bp.toNat ∨ C.bp.toNat + 104 ≤ c) : C.Kpt m0 c :=
  ⟨d, fun b h1 h2 => by
    have := (hC.ok.rt c d).2.2 (b - c) (by omega)
    rw [show c + (b - c) = b by omega] at this
    exact E.kept hf hC.ok this.2.2.2.2 (by omega) fun i h1 h2 q => this.2.2.1 (E.stayb hC hf h1 h2 q)⟩

theorem frame_out (hf : C.Fin) (h : ∀ c, C.D c → ¬ (c ≤ y ∧ y < c + 8)) : y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y := by
  refine Classical.byContradiction fun q => h _ (hf.fr ((y - C.bp.toNat) / 8) (by omega)) (by omega)

/-- The bitmaps are as at the call when the first root is looked at. -/
theorem Ent.marks (E : Ent C m0) (hC : C.All s0) (hf : C.Fin) (hstk : C.G.Stk C.M0 C.sp 15) {y : Nat} (hy : C.G.In y) : C.M0 y = m0.mem y := by
  refine E.kept hf hC.ok (hstk.bm y hy) ?_ fun i h1 h2 b => (hC.ok.kp y (E.stayb hC hf h1 h2 b)).2.2.1 hy
  by_cases c : C.bp.toNat ≤ y ∧ y < C.bp.toNat + 104
  · have := ((hC.ok.rt _ (hf.fr ((y - C.bp.toNat) / 8) (by omega))).2.2 ((y - C.bp.toNat) % 8) (by omega)).2.1
    rw [show C.bp.toNat + 8 * ((y - C.bp.toNat) / 8) + (y - C.bp.toNat) % 8 = y by omega] at this
    exact absurd hy this
  · omega

theorem Ent.nul (E : Ent C m0) (hC : C.All s0) (hf : C.Fin) {c : Nat} (n : C.Nul H m0 c) : C.Stl H m0 c :=
  ⟨n.1, n.2.1, fun b h1 h2 => have ⟨q, h, u⟩ := n.2.2 b h1 h2; ⟨q, h, E.kept hf hC.ok q.st (frame_out hf q.d) u⟩⟩

theorem Called.call (T : Called C Y i H Ch m0) (E : Ent C m0) (hC : C.All s0) (hf : C.Fin) (hstk : C.G.Stk C.M0 C.sp 15) : Call C Y i H Ch m0 where
  ok := T.ok
  h := T.h
  ho := T.ho
  lo := T.lo
  sp := E.rsp
  fr := T.fr
  reg q hq := by
    have : ∀ q ∈ frR, q.2 < 12 ∧ frO.getD q.2 0 = q.1 := by decide
    obtain ⟨h1, h2⟩ := this q hq
    have v := E.em.v q.2 (by omega)
    rw [ea_fp (by omega)] at v
    refine v.trans ?_
    rw [← h2]
    rcases (by omega : q.2 = 0 ∨ q.2 = 1 ∨ q.2 = 2 ∨ q.2 = 3 ∨ q.2 = 4 ∨ q.2 = 5 ∨ q.2 = 6 ∨ q.2 = 7 ∨ q.2 = 8 ∨ q.2 = 9 ∨ q.2 = 10 ∨ q.2 = 11) with e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> rfl
  ret := ⟨E.em.v 12 (by decide), E.rip⟩
  sg := E.sg
  np := T.np
  ra := T.ra
  st := T.st
  hm a h1 h2 := by
    refine E.kept hf hC.ok (hstk.heap a h2) ?_ fun i h1 h3 q => (hC.ok.kp a (E.stayb hC hf h1 h3 q)).2.1 h2
    refine frame_out hf fun c d q => ?_
    have := (hC.ok.rt c d).2.2 (a - c) (by omega)
    rw [show c + (a - c) = a by omega] at this
    exact this.1 h2
  own c h1 h2 h3 := (T.own c h1 h2 h3).imp (fun d => E.kpt hC hf d (.inr h2)) (E.nul hC hf)
  par j hj s h c h1 h2 h3 := by
    refine (T.par j hj s h c h1 h2 h3).imp (fun d => ?_) (E.nul hC hf)
    have l := (hC.ok.rt c d).2.1
    have al := (T.ok.pal h)
    refine E.kpt hC hf d ?_
    have b8 := (hC.ok.rt _ (hf.fr 0 (by decide))).1
    by_cases q : C.bp.toNat ≤ c ∧ c < C.bp.toNat + 104
    · have := T.fr.1
      exact absurd (show Y.stk j (UInt64.ofNat c) from by unfold _root_.Mvmproof.Lay.stk; rw [on (by omega)]; omega) ((T.fr.2 c q.1 q.2).2 j hj)
    · omega
  tw j hj q hq h := E.nul hC hf (T.tw j hj q hq h)
  rts b hb := ⟨E.kpt hC hf (T.rts b hb).1 (T.rts b hb).2, (T.rts b hb).2⟩
  win y h := by
    obtain ⟨h1, h2, h3⟩ := T.win y h
    exact ⟨h1, h2, E.kept hf hC.ok h2.st (frame_out hf h2.d) h3⟩
  rest y h1 h2 h3 h4 := by
    exact (T.rest y h1 h2 h3 h4).imp (fun ⟨q, u⟩ => ⟨q, E.kept hf hC.ok q.st (frame_out hf q.d) u⟩) fun f => ⟨f, zero_byte (a := 0x10000FC8) E.fl (by decide) f.1 f.2⟩
  bo := T.bo
  co := T.co
  bm y hy := E.marks hC hf hstk hy
  mks := T.mks
  src := T.src
  hd := T.hd
  big := T.big

/-- **From the call to the return, the collector takes the step that the coroutine theorems count on**, or the process ends as the heap is too full. -/
theorem called_swept (hC : C.All s0) (hf : C.Fin) (hc : C.Code) (hc' : C.CodeS) (hT : RtAt C.code C.base gcA enT) (hG : gcA + 2017 = C.A - 8250) (htab : RtAt C.code C.base C.A scanT) (hstk : C.G.Stk C.M0 C.sp 15)
    (E : Ent C m0) (T : Called C Y i H Ch m0) (hcol : ∀ r M b a, EvOk Y.O (Y.stk i) (Y.fs i) (Y.V i) (.gc r M b) (.gc m0) → Moved Y H (C.ob H) Ch r M a C.tn → Aft C Y.O M a → Y.col i (.gc r M b) a) :
    Reaches C.code C.base (fun m' => (∃ a, Y.Coll i m0 a ∧ m' = m0.swept a m') ∨ C.Over ∧ Spent C.code C.base m') (called m0) :=
  (entry_ok E hC hf hT hG htab hstk).trans fun _ ⟨_, hx, h13, h5, H⟩ => coll_swept hC hf hc hc' hx h13 h5 H hstk (T.call E hC hf hstk) hcol
end
end Mvmproof.Gcp
