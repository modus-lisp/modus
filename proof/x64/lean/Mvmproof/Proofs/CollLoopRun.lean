import Mvmproof.Proofs.CollWalkRun

/-!
# One round of the scan loop
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Oth]

section
variable {code : List UInt8} {base A : Nat} {sp : UInt64} {M : Nat → UInt8} {R : Nat → UInt64} {m : X} {z : Sgt} {G : Geo}

/-- What holds at the loop's top: `scan_word` is at `A`, the loop at `L`. -/
structure Lpx (code : List UInt8) (base A L : Nat) (G : Geo) (sp : UInt64) (M : Nat → UInt8) (R : Nat → UInt64) (c p : Nat) : Prop where
  cx : Cpx code base A G sp 8 M R
  tab : CAt code base L (some oLoop) loopT
  at_ : L + 4074 = A
  c8 : c % 8 = 0
  cur : R 10 = UInt64.ofNat c
  fr : R 13 = UInt64.ofNat p
  lo : G.ts ≤ c
  hi : p ≤ G.te
  ne : G.te < 2 ^ 64

variable {L c p : Nat}

/-- It is the walk from `c` to `p`. -/
theorem Lpx.wx (h : Lpx code base A L G sp M R c p) : Wx code base A L (some oLoop) loopT 8 0 13 4074 G sp M R c p where
  cx := h.cx
  tab := h.tab
  wk := walk_loop
  at_ := h.at_
  c8 := h.c8
  cur := h.cur
  fr := h.fr
  cov x h1 h2 := h.cx.ok.cov x (.inr (.inl ⟨by have := h.lo; omega, by have := h.hi; omega⟩))
  off hl i hi := Ofw.r <| h.cx.stk.heapW (by
    have h1 := h.hi; have h3 := h.lo; have h4 := h.c8; have h5 := h.cx.ok.al.2.2.2.1
    exact .inr (.inl ⟨by omega, by omega⟩))
  ne := by have := h.hi; have := h.ne; omega

/-- **The end of the loop.** -/
theorem lp_end (h : Lpx code base A L G sp M R c p) (hl : p ≤ c) (hc : c < 2 ^ 64) (H : Pt L sp 8 z 0 M R [] m) : Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ Pt L sp 8 z 401 M R' [] m') m := 
  (wk_end h.wx hl hc H).mono fun _ ⟨R', a, b, d⟩ => ⟨R', a.kp b, a 13 (by decide), d⟩

/-- **A round, over an object of plain bytes.** -/
theorem lp_leaf (h : Lpx code base A L G sp M R c p) (hl : c < p) (hf : Lfa G M c) (hn : c + szs M c false = p ∨ (c + szs M c false < p ∧ bitAt M G.b G.pb (c + szs M c false) = true)) (H : Pt L sp 8 z 0 M R [] m) :
    Rch code base (fun m' => ∃ R', Kl R R' ∧ R' 13 = R 13 ∧ R' 10 = UInt64.ofNat (c + szs M c false) ∧ Pt L sp 8 z 0 M R' [] m') m :=
  (wk_round h.wx hl (fun _ => by have := h.hi; have := h.ne; omega) H).mono fun _ ⟨R', a, o⟩ =>
    (o.resolve_right fun q => q.1 ⟨hf, hn⟩).elim fun _ ⟨b, d⟩ => ⟨R', a.kl, a 13 (by decide), b, d⟩

/-- **A round, up to the call**: any other word. -/
theorem lp_word (h : Lpx code base A L G sp M R c p) (hl : c < p) (hf : ¬ Lfa G M c) (H : Pt L sp 8 z 0 M R [] m) :
    Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ R' 0 = UInt64.ofNat c ∧ Pt A sp 8 z 0 M R' [UInt64.ofNat (loc (L + 392))] m') m :=
  (wk_round h.wx hl (fun q => absurd q hf) H).mono fun _ ⟨R', a, o⟩ =>
    (o.resolve_left fun q => hf q.1.1).elim fun _ ⟨b, d, f⟩ => ⟨R', a.kp b, a 13 (by decide), d, by rw [Nat.zero_add] at f; exact f⟩
end
end Mvmproof.Gcp
