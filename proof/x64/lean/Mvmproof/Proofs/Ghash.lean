import Mvmproof.Proofs.Gf
import Mvmproof.Proofs.AesCtr

/-! # The GHASH kernel -/
namespace Mvmproof
variable [Gca]

set_option maxRecDepth 8000 in
theorem ghLen : ghashT.length = 501 := rfl
def gStart : List Instr :=
  [.sse (.storeV 4 0 0), .sse (.storeV 4 16 1), .sse (.storeV 4 32 2), .sse (.storeV 4 48 3), .sse (.storeV 4 64 4),
   .sse (.storeV 4 80 5), .sse (.storeV 4 96 6), .sse (.storeV 4 112 7), .sse (.storeV 4 128 8), .sse (.storeV 4 144
   9), .sse (.storeV 4 160 10), .shImm .sar 1 1, .aluImm .add 6 7, .aluImm .add 0 7, .sse (.loadV 10 6 32), .sse
   (.loadV 1 6 0), .sse (.vv .pshufb 1 10), .sse (.loadV 0 6 16), .sse (.vv .pshufb 0 10), .test 1 1]
def gStartB : List UInt8 :=
  [0xF3, 0x0F, 0x7F, 0x04, 0x24, 0xF3, 0x0F, 0x7F, 0x4C, 0x24, 0x10, 0xF3, 0x0F, 0x7F, 0x54, 0x24, 0x20, 0xF3, 0x0F,
   0x7F, 0x5C, 0x24, 0x30, 0xF3, 0x0F, 0x7F, 0x64, 0x24, 0x40, 0xF3, 0x0F, 0x7F, 0x6C, 0x24, 0x50, 0xF3, 0x0F, 0x7F,
   0x74, 0x24, 0x60, 0xF3, 0x0F, 0x7F, 0x7C, 0x24, 0x70, 0xF3, 0x44, 0x0F, 0x7F, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00,
   0xF3, 0x44, 0x0F, 0x7F, 0x8C, 0x24, 0x90, 0x00, 0x00, 0x00, 0xF3, 0x44, 0x0F, 0x7F, 0x94, 0x24, 0xA0, 0x00, 0x00,
   0x00, 0x48, 0xD1, 0xF9, 0x48, 0x83, 0xC6, 0x07, 0x48, 0x83, 0xC0, 0x07, 0xF3, 0x44, 0x0F, 0x6F, 0x56, 0x20, 0xF3,
   0x0F, 0x6F, 0x0E, 0x66, 0x41, 0x0F, 0x38, 0x00, 0xCA, 0xF3, 0x0F, 0x6F, 0x46, 0x10, 0x66, 0x41, 0x0F, 0x38, 0x00,
   0xC2, 0x48, 0x85, 0xC9]
set_option maxRecDepth 8000 in
theorem gStart_dec : Dec gStartB gStart := by unfold gStartB gStart; decv

def gBody : List Instr :=
  [.sse (.loadV 2 0 0), .sse (.vv .pshufb 2 10), .sse (.vv .pxor 0 2), .sse (.movaps 3 0), .sse (.vv (.clmul 0) 3 1),
   .sse (.movaps 4 0), .sse (.vv (.clmul 16) 4 1), .sse (.movaps 5 0), .sse (.vv (.clmul 1) 5 1), .sse (.movaps 6 0),
   .sse (.vv (.clmul 17) 6 1), .sse (.vv .pxor 4 5), .sse (.movaps 5 4), .sse (.vsh .srldq 4 8), .sse (.vsh .slldq 5
   8), .sse (.vv .pxor 3 5), .sse (.vv .pxor 6 4), .sse (.movaps 7 3), .sse (.movaps 8 6), .sse (.vsh .slld 3 1), .sse
   (.vsh .slld 6 1), .sse (.vsh .srld 7 31), .sse (.vsh .srld 8 31), .sse (.movaps 9 7), .sse (.vsh .slldq 8 4), .sse
   (.vsh .slldq 7 4), .sse (.vsh .srldq 9 12), .sse (.vv .por 3 7), .sse (.vv .por 6 8), .sse (.vv .por 6 9), .sse
   (.movaps 7 3), .sse (.movaps 8 3), .sse (.movaps 9 3), .sse (.vsh .slld 7 31), .sse (.vsh .slld 8 30), .sse (.vsh
   .slld 9 25), .sse (.vv .pxor 7 8), .sse (.vv .pxor 7 9), .sse (.movaps 8 7), .sse (.vsh .slldq 7 12), .sse (.vsh
   .srldq 8 4), .sse (.vv .pxor 3 7), .sse (.movaps 2 3), .sse (.movaps 4 3), .sse (.movaps 5 3), .sse (.vsh .srld 2
   1), .sse (.vsh .srld 4 2), .sse (.vsh .srld 5 7), .sse (.vv .pxor 2 4), .sse (.vv .pxor 2 5), .sse (.vv .pxor 2 8),
   .sse (.vv .pxor 3 2), .sse (.vv .pxor 6 3), .sse (.movaps 0 6), .aluImm .add 0 16, .aluImm .sub 1 16]
def gBodyB : List UInt8 :=
  [0xF3, 0x0F, 0x6F, 0x10, 0x66, 0x41, 0x0F, 0x38, 0x00, 0xD2, 0x66, 0x0F, 0xEF, 0xC2, 0x66, 0x0F, 0x6F, 0xD8, 0x66,
   0x0F, 0x3A, 0x44, 0xD9, 0x00, 0x66, 0x0F, 0x6F, 0xE0, 0x66, 0x0F, 0x3A, 0x44, 0xE1, 0x10, 0x66, 0x0F, 0x6F, 0xE8,
   0x66, 0x0F, 0x3A, 0x44, 0xE9, 0x01, 0x66, 0x0F, 0x6F, 0xF0, 0x66, 0x0F, 0x3A, 0x44, 0xF1, 0x11, 0x66, 0x0F, 0xEF,
   0xE5, 0x66, 0x0F, 0x6F, 0xEC, 0x66, 0x0F, 0x73, 0xDC, 0x08, 0x66, 0x0F, 0x73, 0xFD, 0x08, 0x66, 0x0F, 0xEF, 0xDD,
   0x66, 0x0F, 0xEF, 0xF4, 0x66, 0x0F, 0x6F, 0xFB, 0x66, 0x44, 0x0F, 0x6F, 0xC6, 0x66, 0x0F, 0x72, 0xF3, 0x01, 0x66,
   0x0F, 0x72, 0xF6, 0x01, 0x66, 0x0F, 0x72, 0xD7, 0x1F, 0x66, 0x41, 0x0F, 0x72, 0xD0, 0x1F, 0x66, 0x44, 0x0F, 0x6F,
   0xCF, 0x66, 0x41, 0x0F, 0x73, 0xF8, 0x04, 0x66, 0x0F, 0x73, 0xFF, 0x04, 0x66, 0x41, 0x0F, 0x73, 0xD9, 0x0C, 0x66,
   0x0F, 0xEB, 0xDF, 0x66, 0x41, 0x0F, 0xEB, 0xF0, 0x66, 0x41, 0x0F, 0xEB, 0xF1, 0x66, 0x0F, 0x6F, 0xFB, 0x66, 0x44,
   0x0F, 0x6F, 0xC3, 0x66, 0x44, 0x0F, 0x6F, 0xCB, 0x66, 0x0F, 0x72, 0xF7, 0x1F, 0x66, 0x41, 0x0F, 0x72, 0xF0, 0x1E,
   0x66, 0x41, 0x0F, 0x72, 0xF1, 0x19, 0x66, 0x41, 0x0F, 0xEF, 0xF8, 0x66, 0x41, 0x0F, 0xEF, 0xF9, 0x66, 0x44, 0x0F,
   0x6F, 0xC7, 0x66, 0x0F, 0x73, 0xFF, 0x0C, 0x66, 0x41, 0x0F, 0x73, 0xD8, 0x04, 0x66, 0x0F, 0xEF, 0xDF, 0x66, 0x0F,
   0x6F, 0xD3, 0x66, 0x0F, 0x6F, 0xE3, 0x66, 0x0F, 0x6F, 0xEB, 0x66, 0x0F, 0x72, 0xD2, 0x01, 0x66, 0x0F, 0x72, 0xD4,
   0x02, 0x66, 0x0F, 0x72, 0xD5, 0x07, 0x66, 0x0F, 0xEF, 0xD4, 0x66, 0x0F, 0xEF, 0xD5, 0x66, 0x41, 0x0F, 0xEF, 0xD0,
   0x66, 0x0F, 0xEF, 0xDA, 0x66, 0x0F, 0xEF, 0xF3, 0x66, 0x0F, 0x6F, 0xC6, 0x48, 0x83, 0xC0, 0x10, 0x48, 0x83, 0xE9,
   0x10]
set_option maxRecDepth 8000 in
theorem gBody_dec : Dec gBodyB gBody := by unfold gBodyB gBody; decv

def gFin : List Instr :=
  [.sse (.vv .pshufb 0 10), .sse (.storeV 6 16 0), .sse (.loadV 0 4 0), .sse (.loadV 1 4 16), .sse (.loadV 2 4 32),
   .sse (.loadV 3 4 48), .sse (.loadV 4 4 64), .sse (.loadV 5 4 80), .sse (.loadV 6 4 96), .sse (.loadV 7 4 112), .sse
   (.loadV 8 4 128), .sse (.loadV 9 4 144), .sse (.loadV 10 4 160)]
def gFinB : List UInt8 :=
  [0x66, 0x41, 0x0F, 0x38, 0x00, 0xC2, 0xF3, 0x0F, 0x7F, 0x46, 0x10, 0xF3, 0x0F, 0x6F, 0x04, 0x24, 0xF3, 0x0F, 0x6F,
   0x4C, 0x24, 0x10, 0xF3, 0x0F, 0x6F, 0x54, 0x24, 0x20, 0xF3, 0x0F, 0x6F, 0x5C, 0x24, 0x30, 0xF3, 0x0F, 0x6F, 0x64,
   0x24, 0x40, 0xF3, 0x0F, 0x6F, 0x6C, 0x24, 0x50, 0xF3, 0x0F, 0x6F, 0x74, 0x24, 0x60, 0xF3, 0x0F, 0x6F, 0x7C, 0x24,
   0x70, 0xF3, 0x44, 0x0F, 0x6F, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0xF3, 0x44, 0x0F, 0x6F, 0x8C, 0x24, 0x90, 0x00,
   0x00, 0x00, 0xF3, 0x44, 0x0F, 0x6F, 0x94, 0x24, 0xA0, 0x00, 0x00, 0x00]
set_option maxRecDepth 8000 in
theorem gFin_dec : Dec gFinB gFin := by unfold gFinB gFin; decv

section
variable {κ : Nat → Ans} {code rest : List UInt8} {base a : Nat} {P : X → List KEv → Prop} {L : List KEv}
variable {sp : UInt64} {cap : Nat} {st : List UInt64} {b : Bases}

/-- The state's address, the data's, the blocks; and the machine's state at the start. -/
structure GP where
  s : UInt64
  ip : UInt64
  n : Nat
  M0 : Nat → UInt8
  R0 : Nat → UInt64
  V0 : Nat → XV

structure GP.Ok (sp : UInt64) (cap : Nat) (c : GP) : Prop where
  sk : Span sp cap c.s 48
  si : Span sp cap c.ip (16 * c.n)
  mask : read128 c.M0 (c.s + 32) = maskV

def GP.h (c : GP) : Nat := (read128 c.M0 c.s).be
def GP.y (c : GP) : Nat := ghashN c.M0 c.h c.ip c.n (read128 c.M0 (c.s + 16)).be

/-- `k` blocks to go. -/
structure GInv (c : GP) (k : Nat) (s : VS) : Prop where
  r6 : s.R 6 = c.s
  r0 : s.R 0 = c.ip + UInt64.ofNat (16 * (c.n - k))
  r1 : (s.R 1).toNat = 16 * k
  v10 : s.V 10 = maskV
  v1 : (s.V 1).nat = c.h
  y : ghashN c.M0 c.h (s.R 0) k (s.V 0).nat = c.y
  m : s.M = c.M0
  kr : ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 6 → s.R p = c.R0 p
  kv : ∀ q, 10 < q → s.V q = c.V0 q
  f : ∀ q, q ≤ 10 → (⟨s.F (2 * q), s.F (2 * q + 1)⟩ : XV) = c.V0 q

set_option maxRecDepth 8000 in
theorem body_v (s : VS) : (vDos gBody s).V 0 = mulK (s.V 0 ^^^ pshufb (read128 s.M (s.R 0 + 0)) (s.V 10)) (s.V 1) := rfl

/-- The vector register an instruction writes, when that is all it writes. -/
def vDst : Instr → Option Nat
  | .sse (.loadV d _ _) | .sse (.vv _ d _) | .sse (.vsh _ d _) | .sse (.movaps d _) | .sse (.pinsrd d _) => some d
  | _ => none

theorem vDo_dst {i : Instr} {d : Nat} (h : vDst i = some d) (s : VS) : ∃ v, vDo i s = { s with V := updV s.V d v } := by
  unfold vDst at h
  split at h
  all_goals first | (cases h; exact ⟨_, rfl⟩) | exact nomatch h

theorem vDos_dst (n : Nat) : ∀ (l : List Instr) (s : VS), (l.all fun i => match vDst i with | some d => d != 1 && Nat.ble d n | none => false) = true →
    ∃ V, vDos l s = { s with V := V } ∧ (0 < n → V 1 = s.V 1) ∧ ∀ q, n < q → V q = s.V q
  | [], s, _ => ⟨s.V, rfl, fun _ => rfl, fun _ _ => rfl⟩
  | i :: l, s, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases e : vDst i with
    | none => rw [e] at h1; exact nomatch h1
    | some d =>
      rw [e] at h1
      have h1 : (d != 1 && Nat.ble d n) = true := h1
      rw [Bool.and_eq_true, bne_iff_ne] at h1
      have hd := Nat.le_of_ble_eq_true h1.2
      obtain ⟨v, hv⟩ := vDo_dst e s
      obtain ⟨V, e1, e2, e3⟩ := vDos_dst n l (vDo i s) h2
      refine ⟨V, ?_, fun h0 => ?_, fun q hq => ?_⟩
      · show vDos l (vDo i s) = _; rw [e1, hv]
      · rw [e2 h0, hv]; exact if_neg (Ne.symm h1.1)
      · rw [e3 q hq, hv]; exact if_neg (by omega)

theorem vDos_append : ∀ (l r : List Instr) (s : VS), vDos (l ++ r) s = vDos r (vDos l s)
  | [], _, _ => rfl
  | _ :: l, r, s => vDos_append l r _

/-- What a line of the body does, and nothing of how. -/
structure Body (s s' : VS) : Prop where
  v0 : s'.V 0 = mulK (s.V 0 ^^^ pshufb (read128 s.M (s.R 0 + 0)) (s.V 10)) (s.V 1)
  v1 : s'.V 1 = s.V 1
  kv : ∀ q, 9 < q → s'.V q = s.V q
  r : s'.R = upd (upd s.R 0 (s.R 0 + 16)) 1 (s.R 1 - 16)
  m : s'.M = s.M
  f : s'.F = s.F
  z : s'.z = some (s.R 1 - 16 == 0)
theorem body_is (s : VS) : Body s (vDos gBody s) := by
  have hv := body_v s
  have e : gBody = gBody.take 54 ++ [.aluImm .add 0 16, .aluImm .sub 1 16] := by decide
  obtain ⟨V, e1, e2, e3⟩ := vDos_dst 9 (gBody.take 54) s (by decide)
  have e4 : vDos gBody s = vDos [.aluImm .add 0 16, .aluImm .sub 1 16] { s with V := V } := by rw [e, vDos_append, e1]
  rw [e4] at hv ⊢
  exact ⟨hv, e2 (by decide), e3, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 8000 in
theorem gh_loop (hdr : code.drop (a - base) = ghashT ++ rest) (hb : base ≤ a) (hc : 8 * cap ≤ sp.toNat) {c : GP} (ok : c.Ok sp cap)
    (hp : ∀ s' m', VIn sp cap 22 st b (a + 0x194) s' m' → GInv c 0 s' → ReachesK κ code base P m' L) :
    ∀ (k : Nat) (s : VS) (m : X), k + 1 ≤ c.n → VIn sp cap 22 st b (a + 0x83) s m → GInv c (k + 1) s → ReachesK κ code base P m L := by
  intro k
  have t1 := ok.si.top
  -- one block
  have one : ∀ (k : Nat) (s : VS) (m : X), k + 1 ≤ c.n → VIn sp cap 22 st b (a + 0x83) s m → GInv c (k + 1) s →
      (∀ s' m', VIn sp cap 22 st b (a + 0x18E) s' m' → GInv c k s' → s'.z = some (decide (k = 0)) → ReachesK κ code base P m' L) → ReachesK κ code base P m L := by
    intro k s m hk h hs hq
    refine v_piece hdr hb hc h (o := 0x83) (e := 0x18E) (by rw [ghLen]; decide) (l := gBodyB) (by unfold gBodyB; rfl) rfl gBody_dec rfl (fun q hq => ?_) fun m1 => ?_
    · have : q = (s.R 0 + 0, 16) := List.mem_singleton.mp (show q ∈ [(s.R 0 + 0, 16)] from hq)
      subst this; rw [UInt64.add_zero, hs.r0]; exact fun i hi => (ok.si.sub (k := 16 * (c.n - (k + 1))) (w := 16) (by omega)).at i hi
    have B := body_is s
    generalize vDos gBody s = s' at B ⊢
    intro h1
    have e16 : s.R 0 + 16 = c.ip + UInt64.ofNat (16 * (c.n - k)) := by
      rw [hs.r0, show 16 * (c.n - k) = 16 * (c.n - (k + 1)) + 16 by omega]; exact ofNat_addN c.ip _ 16
    have n1 : (s.R 1 - 16).toNat = 16 * k := by
      have := hs.r1
      have h2 := down_toNat (sp := s.R 1) (n := 16) (by omega)
      rw [show UInt64.ofNat 16 = 16 from rfl] at h2; omega
    refine hq _ m1 h1 ⟨by rw [B.r]; exact hs.r6, by rw [B.r]; exact e16, by rw [B.r]; exact n1, (B.kv 10 (by decide)).trans hs.v10, by rw [B.v1]; exact hs.v1, ?_, B.m.trans hs.m, fun p p0 p1 p6 => ?_,
      fun q hq => (B.kv q (by omega)).trans (hs.kv q hq), by rw [B.f]; exact hs.f⟩ ?_
    · rw [B.r]
      show ghashN c.M0 c.h (s.R 0 + 16) k (s'.V 0).nat = _
      rw [B.v0, mulK_eq, XV.nat_xor, hs.v10, rev_nat, hs.v1, hs.m, UInt64.add_zero]; exact hs.y
    · rw [B.r, upd_ne p1, upd_ne p0]; exact hs.kr p p0 p1 p6
    · rw [B.z]
      congr 1
      by_cases h0 : k = 0
      · rw [decide_eq_true h0, show s.R 1 - 16 = 0 from u64_eq (by rw [n1, h0]; rfl)]; rfl
      · rw [decide_eq_false h0]; exact beq_eq_false_iff_ne.mpr fun e => h0 (by have : (s.R 1 - 16).toNat = 0 := by rw [e]; rfl
                                                                               omega)
  induction k with
  | zero =>
    intro s m hk h hs
    refine one 0 s m hk h hs fun s1 m1 h1 i1 z1 => ?_
    exact v_jcc hdr hb h1 (o := 0x18E) (by rw [ghLen]; decide) rfl (h1.v.ne z1) (fun h => nomatch h) fun _ m2 h2 => hp _ m2 h2 i1
  | succ k ih =>
    intro s m hk h hs
    refine one (k + 1) s m hk h hs fun s1 m1 h1 i1 z1 => ?_
    refine v_jcc hdr hb h1 (o := 0x18E) (by rw [ghLen]; decide) rfl (h1.v.ne (show s1.z = some false from z1.trans (congrArg some (decide_eq_false (Nat.succ_ne_zero k))))) (fun _ m2 h2 => ?_) fun h => nomatch h
    exact ih _ m2 (by omega) (by rw [show a + 0x83 = ((a + 0x18E : Nat) + 6 - 273 : Int).toNat by omega]; exact h2) i1

theorem gxor_dec : Dec [0x31, 0xC0] [.xor32 0 0] := by decv

def ghP (R : Nat → UInt64) (M : Nat → UInt8) (V : Nat → XV) : GP := ⟨R 6 + 7, R 0 + 7, (sarW (R 1) 1).toNat / 16, M, R, V⟩

theorem upTo10 {p : Nat → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) (h5 : p 5) (h6 : p 6) (h7 : p 7) (h8 : p 8) (h9 : p 9) (h10 : p 10) :
    ∀ q, q ≤ 10 → p q := fun q hq => by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 := by omega
  all_goals assumption

set_option maxRecDepth 8000 in
theorem gh_h (hdr : code.drop (a - base) = ghashT ++ rest) (hb : base ≤ a) (hc : 8 * cap ≤ sp.toNat) (hl : 22 + st.length ≤ cap) {R : Nat → UInt64} {M : Nat → UInt8} {m : X}
    (hm : m.rip = a) (h : SAt sp M cap (R, st) m) (h16 : (sarW (R 1) 1).toNat % 16 = 0) (ok : (ghP R M m.xmm).Ok sp cap)
    (hp : ∀ m' R' w, m'.rip = a + 501 → m'.sb = m.sb → m'.xmm = m.xmm → SAt sp (write128 M (R 6 + 7 + 16) w) cap (R', st) m' →
      (∀ i, i < 16 → w.b i = UInt8.ofNat ((ghP R M m.xmm).y >>> (8 * (15 - i)))) → R' 0 = 0 → (∀ p, p ≠ 0 → p ≠ 1 → p ≠ 6 → R' p = R p) → ReachesK κ code base P m' L) :
    ReachesK κ code base P m L := by
  -- the way out
  have fin : ∀ s' m', VIn sp cap 22 st m.sb (a + 0x194) s' m' → GInv (ghP R M m.xmm) 0 s' → ReachesK κ code base P m' L := fun s1 m1 g1 i1 => by
    refine v_piece hdr hb hc g1 (o := 0x194) (e := 0x1EC) (by rw [ghLen]; decide) (l := gFinB) (by unfold gFinB; rfl) rfl gFin_dec rfl (fun q hq => ?_) fun m2 g2 => ?_
    · have : q = (s1.R 6 + 16, 16) := List.mem_singleton.mp (show q ∈ [(s1.R 6 + 16, 16)] from hq)
      subst this; rw [i1.r6]; exact fun i hi => (ok.sk.sub (k := 16) (w := 16) (by decide)).at i hi
    refine v_close (n := 7) (w := 176) hc rfl (by
      rw [g2.rip, show a + 0x1EC - base = (a - base) + 0x1EC by omega, ← List.drop_drop, hdr, List.drop_append_of_le_length (by rw [ghLen]; decide)]; rfl) (by rw [g2.rip]; omega) g2.v fun m3 r3 b3 x3 h3 => ?_
    have hM : (vDos gFin s1).M = write128 M (R 6 + 7 + 16) (pshufb (s1.V 0) (s1.V 10)) := by
      show write128 s1.M (s1.R 6 + 16) (pshufb (s1.V 0) (s1.V 10)) = _; rw [i1.m, i1.r6]; rfl
    have h4 : VIn sp cap 0 st m.sb (a + 0x1F3) { R := s1.R, V := m3.xmm, F := fun _ => 0, M := write128 M (R 6 + 7 + 16) (pshufb (s1.V 0) (s1.V 10)) } m3 :=
      ⟨by rw [r3, g2.rip], b3.trans g2.sb, by rw [← hM]; exact h3, rfl, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
    refine v_piece hdr hb hc h4 (o := 0x1F3) (e := 0x1F5) (by rw [ghLen]; decide) (by decide) rfl gxor_dec rfl (fun q hq => nomatch hq) fun m5 g5 => ?_
    refine hp m5 (upd s1.R 0 ((s1.R 0 ^^^ s1.R 0) &&& 0xFFFFFFFF)) (pshufb (s1.V 0) (s1.V 10)) g5.rip g5.sb ?_ g5.v.at_ (fun i hi => ?_) (by rw [UInt64.xor_self]; rfl)
      fun p p0 p1 p6 => (upd_ne p0 _).trans (i1.kr p p0 p1 p6)
    · refine (g5.v.xmm.trans x3).trans (funext fun q => ?_)
      by_cases hq : q ≤ 10
      · exact upTo10 (p := fun q => (vDos gFin s1).V q = m.xmm q) (i1.f 0 (by decide)) (i1.f 1 (by decide)) (i1.f 2 (by decide)) (i1.f 3 (by decide)) (i1.f 4 (by decide)) (i1.f 5 (by decide))
          (i1.f 6 (by decide)) (i1.f 7 (by decide)) (i1.f 8 (by decide)) (i1.f 9 (by decide)) (i1.f 10 (by decide)) q hq
      · refine Eq.trans ?_ (i1.kv q (by omega))
        unfold gFin
        simp only [vDos, vDo, updV, show q ≠ 0 by omega, show q ≠ 1 by omega, show q ≠ 2 by omega, show q ≠ 3 by omega, show q ≠ 4 by omega, show q ≠ 5 by omega,
          show q ≠ 6 by omega, show q ≠ 7 by omega, show q ≠ 8 by omega, show q ≠ 9 by omega, show q ≠ 10 by omega, show ¬ (6 : Nat) = 4 by decide, ↓reduceIte]
    · rw [i1.v10, rev_byte _ hi]
      have := i1.y
      rw [show ghashN _ _ _ 0 (s1.V 0).nat = (s1.V 0).nat from rfl] at this
      rw [this]
  have hd0 : code.drop (m.rip - base) = ghashT ++ rest := by rw [hm]; exact hdr
  refine v_open (fr := 22) (n := 7) (w := 176) hc hl rfl (by rw [hd0]; rfl) (by omega) h fun F m1 g1 => ?_
  rw [hm] at g1
  refine v_piece hdr hb hc g1 (o := 7) (e := 0x7D) (by rw [ghLen]; decide) (l := gStartB) (by unfold gStartB; rfl) rfl gStart_dec rfl (fun q hq => ?_) fun m2 g2 => ?_
  · have hq : q ∈ [(R 6 + 7 + 32, 16), (R 6 + 7 + 0, 16), (R 6 + 7 + 16, 16)] := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact fun i hi => (ok.sk.sub (k := 32) (w := 16) (by decide)).at i hi
    · rw [UInt64.add_zero]; exact fun i hi => ok.sk.at i (by dsimp only at hi; omega)
    · exact fun i hi => (ok.sk.sub (k := 16) (w := 16) (by decide)).at i hi
  have hz : (vDos gStart { R := R, V := m.xmm, F := F, M := M }).z = some (decide ((sarW (R 1) 1).toNat = 0)) := by
    show some (sarW (R 1) 1 &&& sarW (R 1) 1 == 0) = _
    congr 1; exact test_z
  have hv10 : (vDos gStart { R := R, V := m.xmm, F := F, M := M }).V 10 = maskV := ok.mask
  have hi : GInv (ghP R M m.xmm) (ghP R M m.xmm).n (vDos gStart { R := R, V := m.xmm, F := F, M := M }) := by
    have em : read128 M (R 6 + 7 + 32) = maskV := ok.mask
    refine ⟨rfl, ?_, ?_, hv10, ?_, ?_, rfl, fun p p0 p1 p6 => ?_, fun q hq => ?_, upTo10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
    · rw [Nat.sub_self]; exact (UInt64.add_zero _).symm
    · show (sarW (R 1) 1).toNat = 16 * ((sarW (R 1) 1).toNat / 16); omega
    · show (pshufb (read128 M (R 6 + 7 + 0)) (read128 M (R 6 + 7 + 32))).nat = _
      rw [em, rev_nat, UInt64.add_zero]; rfl
    · show ghashN _ _ (R 0 + 7) _ (pshufb (read128 M (R 6 + 7 + 16)) (read128 M (R 6 + 7 + 32))).nat = _
      rw [em, rev_nat]; rfl
    · show upd (upd (upd R 1 _) 6 _) 0 _ p = _; rw [upd_ne p0, upd_ne p6, upd_ne p1]; rfl
    · show updV (updV (updV (updV (updV m.xmm 10 _) 1 _) 1 _) 0 _) 0 _ q = _
      simp only [updV, show q ≠ 0 by omega, show q ≠ 1 by omega, show q ≠ 10 by omega, ↓reduceIte]; rfl
  by_cases h0 : (sarW (R 1) 1).toNat = 0
  · rw [decide_eq_true h0] at hz
    refine v_jcc hdr hb g2 (o := 0x7D) (by rw [ghLen]; decide) rfl (g2.v.e hz) (fun _ m3 g3 => ?_) fun h => nomatch h
    have hn : (ghP R M m.xmm).n = 0 := by show (sarW (R 1) 1).toNat / 16 = 0; rw [h0]
    rw [hn] at hi
    exact fin _ m3 (by rw [show a + 0x194 = ((a + 0x7D : Nat) + 6 + 273 : Int).toNat by omega]; exact g3) hi
  · rw [decide_eq_false h0] at hz
    refine v_jcc hdr hb g2 (o := 0x7D) (by rw [ghLen]; decide) rfl (g2.v.e hz) (fun h => nomatch h) fun _ m3 g3 => ?_
    have hn : (ghP R M m.xmm).n - 1 + 1 = (ghP R M m.xmm).n := by
      have : 0 < (sarW (R 1) 1).toNat / 16 := by omega
      show (sarW (R 1) 1).toNat / 16 - 1 + 1 = _; exact Nat.sub_add_cancel this
    exact gh_loop hdr hb hc ok fin ((ghP R M m.xmm).n - 1) _ m3 (by omega) g3 (by rw [hn]; exact hi)

end
end Mvmproof
