import Mvmproof.Proofs.CollGeo

/-!
# What only the kernel's collector does

Most of the kernel's collector is the hosted one with pieces left out, and its runs are the hosted runs (`Goes`).  A few pieces are its own: the entry, where the stack's words are, the limit, the way
out.  `OwnR`: such a run, between the places that the hosted code has at two offsets.  `Rn`: a run, whichever build's: what the lemmas about the roots and the swap ask for.
-/
namespace Mvmproof
/-- No offset of the routine is in it. -/
def Ex.lo : Ex → Bool
  | .x i => decide (i < 4096)
  | .k _ | .gs | .mem _ => true
  | .add a b | .sub a b | .and a b | .or a b | .xor a b | .bts a b | .ld a b _ => a.lo && b.lo
  | .shl a _ | .shr a _ | .sar a _ => a.lo
  | .wr m a v _ => m.lo && a.lo && v.lo
  | .cp a b c d | .fl a b c d | .fb a b c d => a.lo && b.lo && c.lo && d.lo
def Qn.lo : Qn → Bool
  | .eq a b | .lt a b | .le a b | .sl a b | .bit a b => a.lo && b.lo
def Cn.lo : Cn → Bool
  | .q a _ => a.lo
  | .off a _ | .offw a _ => a.lo
  | .offz a y => a.lo && y.lo
  | .offs a n | .offb a n => a.lo && n.lo
  | .dj a _ b _ => a.lo && b.lo
  | .djs a _ b m | .djb a _ b m => a.lo && b.lo && m.lo
def Cs.lo (s : Cs) : Bool := s.r.all Ex.lo && s.st.all Ex.lo && s.m.lo

section
variable {ρ : Vl} [Gca]
theorem Ex.lo_ok (e : Ex) (h : e.lo = true) : e.w ρ.bare = e.w ρ ∧ e.mm ρ.bare = e.mm ρ := by
  induction e <;> simp only [Ex.lo, Bool.and_eq_true] at h
  case x i =>
    refine ⟨?_, rfl⟩
    have := of_decide_eq_true h
    show (if 4096 ≤ i then _ else _) = _; rw [ite_eq_right (by omega)]; rfl
  case k => exact ⟨rfl, rfl⟩
  case gs => exact ⟨rfl, rfl⟩
  case mem => exact ⟨rfl, rfl⟩
  case add ia ib => exact ⟨by rw [Ex.w_add, (ia h.1).1, (ib h.2).1]; rfl, rfl⟩
  case sub ia ib => exact ⟨by rw [Ex.w_sub, (ia h.1).1, (ib h.2).1]; rfl, rfl⟩
  case and ia ib => exact ⟨by rw [Ex.w_and, (ia h.1).1, (ib h.2).1]; rfl, rfl⟩
  case or ia ib => exact ⟨by rw [Ex.w_or, (ia h.1).1, (ib h.2).1]; rfl, rfl⟩
  case xor ia ib => exact ⟨by rw [Ex.w_xor, (ia h.1).1, (ib h.2).1]; rfl, rfl⟩
  case bts ia ib => exact ⟨by rw [Ex.w_bts, (ia h.1).1, (ib h.2).1]; rfl, rfl⟩
  case shl ia => exact ⟨by rw [Ex.w_shl, (ia h).1]; rfl, rfl⟩
  case shr ia => exact ⟨by rw [Ex.w_shr, (ia h).1]; rfl, rfl⟩
  case sar ia => exact ⟨by rw [Ex.w_sar, (ia h).1]; rfl, rfl⟩
  case ld im ia => exact ⟨by rw [Ex.w_ld, (im h.1).2, (ia h.2).1]; rfl, rfl⟩
  case wr im ia iv => exact ⟨rfl, by rw [Ex.mm_wr, (im h.1.1).2, (ia h.1.2).1, (iv h.2).1]; rfl⟩
  case cp i1 i2 i3 i4 => exact ⟨rfl, by rw [Ex.mm_cp, (i1 h.1.1.1).2, (i2 h.1.1.2).1, (i3 h.1.2).1, (i4 h.2).1]; rfl⟩
  case fl i1 i2 i3 i4 => exact ⟨rfl, by rw [Ex.mm_fl, (i1 h.1.1.1).2, (i2 h.1.1.2).1, (i3 h.1.2).1, (i4 h.2).1]; rfl⟩
  case fb i1 i2 i3 i4 => exact ⟨rfl, by rw [Ex.mm_fb, (i1 h.1.1.1).2, (i2 h.1.1.2).1, (i3 h.1.2).1, (i4 h.2).1]; rfl⟩

theorem Qn.lo_ok (q : Qn) (h : q.lo = true) : q.val ρ.bare = q.val ρ := by
  cases q <;> (simp only [Qn.lo, Bool.and_eq_true] at h; unfold Qn.val; dsimp only; rw [(Ex.lo_ok _ h.1).1, (Ex.lo_ok _ h.2).1])

theorem Cn.lo_ok [Oth] {sp : UInt64} {cap : Nat} (c : Cn) (h : c.lo = true) : c.holds ρ.bare sp cap = c.holds ρ sp cap := by
  cases c <;> simp only [Cn.lo, Bool.and_eq_true] at h <;> unfold Cn.holds <;> dsimp only
  case q => rw [Qn.lo_ok _ h]
  case off => rw [(Ex.lo_ok _ h).1]
  case offw => rw [(Ex.lo_ok _ h).1]
  case offz => rw [(Ex.lo_ok _ h.1).1, (Ex.lo_ok _ h.2).1]
  case offs => rw [(Ex.lo_ok _ h.1).1, (Ex.lo_ok _ h.2).1]
  case offb => rw [(Ex.lo_ok _ h.1).1, (Ex.lo_ok _ h.2).1]
  case dj => rw [(Ex.lo_ok _ h.1).1, (Ex.lo_ok _ h.2).1]
  case djs => rw [(Ex.lo_ok _ h.1.1).1, (Ex.lo_ok _ h.1.2).1, (Ex.lo_ok _ h.2).1]
  case djb => rw [(Ex.lo_ok _ h.1.1).1, (Ex.lo_ok _ h.1.2).1, (Ex.lo_ok _ h.2).1]

theorem Cs.lo_g {s : Cs} (h : s.lo = true) {p : Nat} : (s.g p).lo = true := by
  simp only [Cs.lo, Bool.and_eq_true] at h
  show (s.r.getD p (.k 0)).lo = true
  rw [List.getD_eq_getElem?_getD]
  cases e : s.r[p]? with
  | none => rfl
  | some x => exact List.all_eq_true.mp h.1.1 x (List.mem_of_getElem? e)
theorem Cs.lo_st {s : Cs} (h : s.lo = true) : s.st.map (·.w ρ.bare) = s.st.map (·.w ρ) := by
  simp only [Cs.lo, Bool.and_eq_true] at h
  exact List.map_congr_left fun e he => (e.lo_ok (List.all_eq_true.mp h.1.2 e he)).1
theorem Cs.lo_m {s : Cs} (h : s.lo = true) : s.m.mm ρ.bare = s.m.mm ρ := by
  simp only [Cs.lo, Bool.and_eq_true] at h
  exact (s.m.lo_ok h.2).2
end

namespace Gcp
variable [Gca] [Oth]

/-- A run of the piece at `A`, from offset `pc` in state `s0`. -/
def Rn (code : List UInt8) (base A cap pc : Nat) (s0 : Cs) (r : Nat × Cs × List Cn) : Prop :=
  ∀ {sp : UInt64} {ρ : Vl} {m : X}, Fit sp cap → ρ.x 4 = sp → (∀ k, ρ.x (4096 + k) = UInt64.ofNat (loc (A + k))) → (bareM = true → ρ.x 41 = 0 ∧ ∀ y, Zb y → ρ.m 0 y = 0) →
    m.rip = loc (A + pc) → CxAt ρ sp cap s0 m → (∀ c ∈ r.2.2, c.holds ρ sp cap) → Rch code base (fun m' => m'.rip = loc (A + r.1) ∧ CxAt ρ sp cap { r.2.1 with fl := none } m') m

/-- **The kernel's own run**, between the places where the hosted code has the offsets `a` and `r.1` of the piece at `o`. -/
def OwnR (o cap a : Nat) (s0 : Cs) (or : List Bool) (r : Nat × Cs × List Cn) : Prop :=
  Cs.goes colB cap [phi (o + r.1)] (phi (o + a)) s0 or = some (phi (o + r.1), r.2) ∧ (s0.lo && r.2.1.lo && r.2.2.all Cn.lo) = true ∧ s0.fl = none

section
variable {code : List UInt8} {base A : Nat} {sp : UInt64} {M : Nat → UInt8} {cap : Nat} {R : Nat → UInt64} {st : List UInt64} {m : X} {z : Sgt} {pc : Nat} {o : Option Nat} {T : Rt} {s0 : Cs} {r : Nat × Cs × List Cn} {or : List Bool}

theorem Goes.rn {stop : List Nat} (hg : Goes o T cap stop pc s0 or r) (hT : CAt code base A o T) : Rn code base A cap pc s0 r :=
  fun hF h4 hA hz hm H hcs => goes_run hg hT hF h4 hA hz hm H hcs

theorem OwnR.rn {o' : Nat} (hg : OwnR o' cap pc s0 or r) (hT : CAt code base A (some o') T) (hb : bareM = true) : Rn code base A cap pc s0 r := by
  intro sp ρ m hF h4 _ _ hm H hcs
  obtain ⟨o1, e, rfl, k⟩ := hT.b hb; cases e
  obtain ⟨hg, hl, h0⟩ := hg
  simp only [Bool.and_eq_true] at hl
  rw [loc_b hb] at hm; rw [loc_b hb]
  unfold Cs.goes at hg
  obtain ⟨t0, ht, e⟩ := Option.map_eq_some_iff.mp hg
  have tl := from_tail (Tail.start k.ok) ht
  rw [Nat.zero_add] at tl
  have H' : CxAt ρ.bare sp cap s0 m := ⟨by rw [Cs.lo_m hl.1.1, Cs.lo_st hl.1.1]; exact H.stk, fun p h1 h2 => by rw [((s0.g p).lo_ok (Cs.lo_g hl.1.1)).1]; exact H.reg p h1 h2, H.len,
    by rw [h0]; exact FgOk.none, H.fs⟩
  have := run_ok (ρ := ρ.bare) k hF h4 Vl.bare_x 4000 _ t0 s0 _ m tl hm H' (by rw [e]; exact fun c hc => by rw [c.lo_ok (List.all_eq_true.mp hl.2 c hc)]; exact hcs c hc)
  rw [e] at this
  exact this.mono fun m' ⟨h1, h2⟩ => ⟨h1, by rw [← Cs.lo_m hl.1.2, ← Cs.lo_st hl.1.2]; exact h2.stk, fun p h1 h3 => by
    rw [h2.reg p h1 h3]; exact ((r.2.1.g p).lo_ok (Cs.lo_g hl.1.2)).1, h2.len, FgOk.none, h2.fs⟩

/-- **A run, whichever build's.** -/
theorem segR {pc' : Nat} {s' : Cs} {cs : List Cn} {ρ : Vl} (hg : Rn code base A cap pc s0 (pc', s', cs)) (hF : Fit sp cap) (H : Pt A sp cap z pc M R st m) (h0 : CxAt ρ sp cap s0 m)
    (hcs : ∀ c ∈ cs, c.holds ρ sp cap) (h4 : ρ.x 4 = sp) (hA : ∀ k, ρ.x (4096 + k) = UInt64.ofNat (loc (A + k))) (hM : ρ.m 0 = M) :
    Rch code base (Pt A sp cap z pc' (s'.m.mm ρ) (fun p => (s'.g p).w ρ) (s'.st.map (·.w ρ))) m := by
  refine (kb_keep H.kb hF H.stk (hg hF h4 hA (fun hb => ⟨(congrArg Prod.fst (h0.fs.symm.trans H.sg)).trans (H.kb hb).1, fun y hy => by rw [hM]; exact ((H.kb hb).2 y hy).2⟩) H.rip h0 hcs)).mono
    fun m' ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2.stk, h2.reg, h2.fs.trans (h0.fs.symm.trans H.sg), h3 _ _ h2.stk⟩
theorem segR0 {pc' n : Nat} {s' : Cs} {cs : List Cn} (hg : Rn code base A cap pc (Cs.at0 n) (pc', s', cs)) (hF : Fit sp cap) (hn : st.length = n) (h12 : R 12 = 0) (h14 : R 14 = 0) (H : Pt A sp cap z pc M R st m)
    (hcs : ∀ c ∈ cs, c.holds (Vl.at A sp M R st m) sp cap) (hl : n ≤ 4000 := by decide) :
    Rch code base (Pt A sp cap z pc' (s'.m.mm (Vl.at A sp M R st m)) (fun p => (s'.g p).w (Vl.at A sp M R st m)) (s'.st.map (·.w (Vl.at A sp M R st m)))) m :=
  segR hg hF H (at0_ok H hn hl h12 h14) hcs rfl vl_at rfl
theorem segR1 {pc' n : Nat} {s' : Cs} {cs : List Cn} (hg : Rn code base A cap pc (Cs.at n) (pc', s', cs)) (hF : Fit sp cap) (hn : st.length = n) (H : Pt A sp cap z pc M R st m)
    (hcs : ∀ c ∈ cs, c.holds (Vl.at A sp M R st m) sp cap) (hl : n ≤ 4000 := by decide) :
    Rch code base (Pt A sp cap z pc' (s'.m.mm (Vl.at A sp M R st m)) (fun p => (s'.g p).w (Vl.at A sp M R st m)) (s'.st.map (·.w (Vl.at A sp M R st m)))) m :=
  segR hg hF H (at_ok H hn hl) hcs rfl vl_at rfl

/-- Two places of the hosted code that the kernel has at one. -/
theorem CAt.one {o' : Nat} (hT : CAt code base A (some o') T) (hb : bareM = true) {x y a b : Nat} (hx : x + o' = A + a) (hy : y + o' = A + b) (h : phi a = phi b) : loc x = loc y := by
  obtain ⟨o1, e, rfl, -⟩ := hT.b hb; cases e
  rw [show x = gcA + a + 0 by omega, show y = gcA + b + 0 by omega, loc_b hb, loc_b hb]; exact congrArg (gcA + ·) h
/-- Where the kernel has the two places at one, the machine is at both. -/
theorem Pt.zero {A' pc' : Nat} (H : Pt A sp cap z pc M R st m) (h : loc (A' + pc') = loc (A + pc)) : Pt A' sp cap z pc' M R st m := ⟨H.rip.trans h.symm, H.stk, H.reg, H.sg, H.kb⟩
end

section
open Lean Elab Term Meta
/-- The state and the conditions of a closed `Cs.goes`, as a literal. -/
elab "own_lit% " t:term : term => do
  let e ← elabTerm t (Expr.const ``CsOut [])
  synthesizeSyntheticMVarsNoPostponing
  match ← evalGoes (← instantiateMVars e) with
  | some S => return toExpr S.2
  | none => throwError "no such offset"
end
/-- `own_at o n := cap a b s0 or`: the kernel's own run from `a` to `b`, as a theorem. -/
macro "own_at " o:term:max n:ident " := " c:term:max a:term:max b:term:max s0:term:max or:term:max : command =>
  `(theorem $n : OwnR $o $c $a $s0 $or ($b, own_lit% Cs.goes colB $c [phi ($o + $b)] (phi ($o + $a)) $s0 $or) := ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩)
end Gcp
end Mvmproof
