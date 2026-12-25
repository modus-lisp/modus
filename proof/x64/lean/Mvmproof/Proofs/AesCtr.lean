import Mvmproof.Proofs.XvBytes

/-!
# The AES-CTR kernel

Three loops: the rounds, the blocks, the last block's bytes.  `CInv` is what holds at the head of the block loop,
`k` bytes done: memory is the start's but for the `k` bytes written (`ctrM`).
-/
namespace Mvmproof
variable [Gca]

section
variable {κ : Nat → Ans} {code rest : List UInt8} {base a : Nat} {P : X → List KEv → Prop} {L : List KEv}
variable {sp : UInt64} {cap : Nat} {st : List UInt64} {b : Bases}

theorem Span.sub {a : UInt64} {n k w : Nat} (h : Span sp cap a n) (hk : k + w ≤ n) : Span sp cap (a + UInt64.ofNat k) w := by
  have e := add_nat (a := a) (n := k) (by have := h.top; omega)
  exact ⟨by rw [e]; have := h.top; omega, fun x h1 h2 => h.off x (by omega) (by omega)⟩

/-- What the round loop leaves alone. -/
structure RKeep (s s' : VS) : Prop where
  m : s'.M = s.M
  f : s'.F = s.F
  r : ∀ p, p ≠ 10 → p ≠ 11 → s'.R p = s.R p
  v : ∀ q, q ≠ 1 → q ≠ 2 → s'.V q = s.V q

theorem RKeep.trans {s s1 s2 : VS} (h : RKeep s s1) (h' : RKeep s1 s2) : RKeep s s2 :=
  ⟨h'.m.trans h.m, h'.f.trans h.f, fun p a b => (h'.r p a b).trans (h.r p a b), fun q a b => (h'.v q a b).trans (h.v q a b)⟩

def roundI : List Instr := [.sse (.loadV 2 11 0), .sse (.vv .aesenc 1 2), .aluImm .add 11 16, .dec 10]

set_option maxRecDepth 8000 in
theorem aesLen : aesCtrT.length = 223 := rfl
theorem round_dec : Dec [0xF3, 0x41, 0x0F, 0x6F, 0x13, 0x66, 0x0F, 0x38, 0xDC, 0xCA, 0x49, 0x83, 0xC3, 0x10, 0x49, 0xFF, 0xCA] roundI := by unfold roundI; dec

set_option maxRecDepth 8000 in
theorem aes_rounds (hdr : code.drop (a - base) = aesCtrT ++ rest) (hb : base ≤ a) (hc : 8 * cap ≤ sp.toNat) : ∀ (j : Nat) (s : VS) (m : X),
    VIn sp cap 8 st b (a + 0x6A) s m → (s.R 10).toNat = j + 1 → Span sp cap (s.R 11) (16 * (j + 2)) →
    (∀ s' m', VIn sp cap 8 st b (a + 0x7D) s' m' → RKeep s s' → Span sp cap (s'.R 11) 16 →
      aesenclast (s'.V 1) (read128 s.M (s'.R 11)) = aesFrom s.M (s.R 11) (j + 1) (s.V 1) → ReachesK κ code base P m' L) → ReachesK κ code base P m L := by
  intro j
  induction j with
  | zero =>
    intro s m h h10 h11 hk
    refine v_piece hdr hb hc h (o := 0x6A) (e := 0x7B) (by rw [aesLen]; decide) (by decide) rfl round_dec rfl
      (fun q hq => ?_) fun m1 h1 => ?_
    · have : q = (s.R 11 + 0, 16) := by simpa [vNeeds, vNeed, roundI] using hq
      subst this; rw [UInt64.add_zero]; exact fun i hi => h11.at i (by dsimp only at hi; omega)
    · have hz : (vDos roundI s).z = some true := by show some (s.R 10 - 1 == 0) = _; rw [dec_z h10]; rfl
      refine v_jcc hdr hb h1 (o := 0x7B) (by rw [aesLen]; decide) rfl (h1.v.ne hz) (fun h => nomatch h) fun _ m2 h2 => hk _ m2 h2 ⟨rfl, rfl, fun p p0 p1 => ?_, fun q q1 q2 => ?_⟩ ?_ ?_
      · show upd (upd s.R 11 _) 10 _ p = _; rw [upd_ne p0, upd_ne p1]
      · show updV (updV s.V 2 _) 1 _ q = _; simp only [updV, q1, q2, ↓reduceIte]
      · show Span sp cap (s.R 11 + 16) 16; exact h11.sub (k := 16) (by omega)
      · show aesenclast (aesenc (s.V 1) (read128 s.M (s.R 11 + 0))) (read128 s.M (s.R 11 + 16)) = _
        rw [UInt64.add_zero]; rfl
  | succ j ih =>
    intro s m h h10 h11 hk
    refine v_piece hdr hb hc h (o := 0x6A) (e := 0x7B) (by rw [aesLen]; decide) (by decide) rfl round_dec rfl
      (fun q hq => ?_) fun m1 h1 => ?_
    · have : q = (s.R 11 + 0, 16) := by simpa [vNeeds, vNeed, roundI] using hq
      subst this; rw [UInt64.add_zero]; exact fun i hi => h11.at i (by dsimp only at hi; omega)
    · have hz : (vDos roundI s).z = some false := by show some (s.R 10 - 1 == 0) = _; rw [dec_z h10]; rfl
      refine v_jcc hdr hb h1 (o := 0x7B) (by rw [aesLen]; decide) rfl (h1.v.ne hz) (fun _ m2 h2 => ?_) fun h => nomatch h
      have e1 : (vDos roundI s).R 11 = s.R 11 + 16 := rfl
      have e2 : (vDos roundI s).V 1 = aesenc (s.V 1) (read128 s.M (s.R 11)) := by
        show aesenc (s.V 1) (read128 s.M (s.R 11 + 0)) = _; rw [UInt64.add_zero]
      have k1 : RKeep s (vDos roundI s) := ⟨rfl, rfl, fun p p0 p1 => by show upd (upd s.R 11 _) 10 _ p = _; rw [upd_ne p0, upd_ne p1],
        fun q q1 q2 => by show updV (updV s.V 2 _) 1 _ q = _; simp only [updV, q1, q2, ↓reduceIte]⟩
      refine ih _ m2 (by rw [show a + 0x6A = ((a + 0x7B : Nat) + 2 - 19 : Int).toNat by omega]; exact h2) (dec_nat h10) (by rw [e1]; exact h11.sub (k := 16) (by omega)) fun s' m' h' k' p' e' => hk s' m' h' (k1.trans k') p' ?_
      rw [show (vDos roundI s).M = s.M from rfl, e1, e2] at e'
      rw [e']; rfl

/-! ## The blocks -/

/-- The kernel's operands as addresses and counts, and the machine's state at the start. -/
structure CP where
  ks : UInt64
  ip : UInt64
  op : UInt64
  n : Nat
  r : Nat
  M0 : Nat → UInt8
  R0 : Nat → UInt64
  V0 : Nat → XV

def CP.j (c : CP) : XV := read128 c.M0 c.ks
def CP.c0 (c : CP) : UInt32 := bswap32 (c.j.hi >>> 32).toUInt32
def CP.kb (c : CP) : Nat → UInt8 := ctrByte c.M0 c.ks c.r

structure CP.Ok (sp : UInt64) (cap : Nat) (c : CP) : Prop where
  sk : Span sp cap c.ks (16 * (c.r + 2))
  si : Span sp cap c.ip c.n
  so : Span sp cap c.op c.n
  r2 : 2 ≤ c.r
  r15 : c.r < 16
  dj : c.op.toNat + c.n ≤ c.ks.toNat ∨ c.ks.toNat + 16 * (c.r + 2) ≤ c.op.toNat
  up : c.op.toNat ≤ c.ip.toNat ∨ c.ip.toNat + c.n ≤ c.op.toNat

/-- `k` bytes done, the counter `e` past the first. -/
structure CInv (c : CP) (k e : Nat) (s : VS) : Prop where
  r6 : s.R 6 = c.ks
  r0 : s.R 0 = c.ip + UInt64.ofNat k
  r2 : s.R 2 = c.op + UInt64.ofNat k
  r1 : (s.R 1).toNat = c.n - k
  r8 : (s.R 8).toNat = c.r
  r9 : s.R 9 = (c.c0 + UInt32.ofNat e).toUInt64
  v0 : s.V 0 = c.j
  m : s.M = ctrM c.M0 c.op c.ip c.kb k
  kr : ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 6 → p ≠ 8 → p ≠ 9 → p ≠ 10 → p ≠ 11 → s.R p = c.R0 p
  kv : ∀ q, q ≠ 0 → q ≠ 1 → q ≠ 2 → s.V q = c.V0 q
  f0 : (⟨s.F 0, s.F 1⟩ : XV) = c.V0 0
  f1 : (⟨s.F 2, s.F 3⟩ : XV) = c.V0 1
  f2 : (⟨s.F 4, s.F 5⟩ : XV) = c.V0 2

theorem ctrM_dj {M : Nat → UInt8} {op ip x : UInt64} {kb : Nat → UInt8} {k : Nat} (h : op.toNat + k < 2 ^ 64)
    (hx : x.toNat < op.toNat ∨ op.toNat + k ≤ x.toNat) : ctrM M op ip kb k x.toNat = M x.toNat := by
  have := toNat_lt64 op; have := toNat_lt64 x
  exact ctrM_off (by rw [UInt64.toNat_sub]; omega)

/-- The keys are still there. -/
theorem CInv.key {c : CP} (ok : c.Ok sp cap) {k e : Nat} (hk : k ≤ c.n) {s : VS} (h : CInv c k e s) {i : Nat} (hi : i < 16 * (c.r + 2)) :
    s.M (c.ks + UInt64.ofNat i).toNat = c.M0 (c.ks + UInt64.ofNat i).toNat := by
  have h1 := ok.sk.top; have h2 := ok.so.top; have h3 := ok.dj
  rw [h.m]
  refine ctrM_dj (by omega) ?_
  rw [add_nat (by omega)]; omega

def headI : List Instr := [.sse (.inc32 9), .mov32 10 9, .sse (.bswap 10), .sse (.movaps 1 0), .sse (.pinsrd 1 10), .sse (.loadV 2 6 16), .sse (.vv .pxor 1 2),
  .lea 11 6 32, .movRR 10 8, .dec 10]
theorem head_dec : Dec [0x41, 0xFF, 0xC1, 0x45, 0x89, 0xCA, 0x41, 0x0F, 0xCA, 0x66, 0x0F, 0x6F, 0xC8, 0x66, 0x41, 0x0F, 0x3A, 0x22, 0xCA, 0x03, 0xF3, 0x0F, 0x6F, 0x56, 0x10, 0x66, 0x0F, 0xEF, 0xCA, 0x4C, 0x8D, 0x5E, 0x20, 0x4D, 0x89, 0xC2, 0x49, 0xFF, 0xCA] headI := by unfold headI; decv
def lastI : List Instr := [.sse (.loadV 2 11 0), .sse (.vv .aesenclast 1 2), .aluImm .cmp 1 16]
theorem last_dec : Dec [0xF3, 0x41, 0x0F, 0x6F, 0x13, 0x66, 0x0F, 0x38, 0xDD, 0xCA, 0x48, 0x83, 0xF9, 0x10] lastI := by unfold lastI; decv

theorem mask32 (x : UInt32) : (x.toUInt64 &&& 0xFFFFFFFF).toUInt32 = x := by
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32, UInt64.toNat_and, UInt32.toNat_toUInt64, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := x.toNat_lt; omega

set_option maxRecDepth 8000 in
theorem aes_enc (hdr : code.drop (a - base) = aesCtrT ++ rest) (hb : base ≤ a) (hc : 8 * cap ≤ sp.toNat) {c : CP} (ok : c.Ok sp cap) {k e : Nat} (hk : k ≤ c.n)
    {s : VS} {m : X} (h : VIn sp cap 8 st b (a + 0x43) s m) (hs : CInv c k e s)
    (hp : ∀ s' m', VIn sp cap 8 st b (a + 0x8B) s' m' → CInv c k (e + 1) s' →
      s'.V 1 = aesBlock c.M0 (c.ks + 16) c.r (ctrBlk c.j (c.c0 + UInt32.ofNat (e + 1))) → s'.c = some (decide (s'.R 1 < 16)) → ReachesK κ code base P m' L) :
    ReachesK κ code base P m L := by
  have hr := ok.r2
  have q9 : ((s.R 9).toUInt32 + 1).toUInt64 = (c.c0 + UInt32.ofNat (e + 1)).toUInt64 := by
    rw [hs.r9, UInt32.toUInt32_toUInt64, UInt32.ofNat_add, ← UInt32.add_assoc]; rfl
  refine v_piece hdr hb hc h (o := 0x43) (e := 0x6A) (by rw [aesLen]; decide) (by decide) rfl head_dec rfl (fun q hq => ?_) fun m1 h1 => ?_
  · have : q = (s.R 6 + 16, 16) := List.mem_singleton.mp (show q ∈ [(s.R 6 + 16, 16)] from hq)
    subst this; rw [hs.r6]; exact fun i hi => (ok.sk.sub (k := 16) (w := 16) (by omega)).at i hi
  have m10 : ((vDos headI s).R 10).toNat = (c.r - 2) + 1 := by
    show (s.R 8 - 1).toNat = _; rw [dec_nat (n := c.r - 1) (by rw [hs.r8]; omega)]; omega
  have m11 : (vDos headI s).R 11 = c.ks + UInt64.ofNat 32 := by show s.R 6 + 32 = _; rw [hs.r6]; rfl
  have v1 : (vDos headI s).V 1 = ctrBlk c.j (c.c0 + UInt32.ofNat (e + 1)) ^^^ read128 c.M0 (c.ks + 16) := by
    show pinsrd3 (s.V 0) (bswap32 (((s.R 9).toUInt32 + 1).toUInt64 &&& 0xFFFFFFFF).toUInt32).toUInt64 ^^^ read128 s.M (s.R 6 + 16) = _
    rw [q9, mask32, hs.v0, hs.r6, read128_congr (M := c.M0) fun i hi => ?_]
    · rfl
    · have := hs.key ok hk (i := 16 + i) (by omega)
      rwa [← ofNat_addN] at this
  refine aes_rounds hdr hb hc (c.r - 2) _ m1 h1 m10 (by rw [m11]; exact ok.sk.sub (by omega)) fun s2 m2 h2 k2 p2 e2 => ?_
  refine v_piece hdr hb hc h2 (o := 0x7D) (e := 0x8B) (by rw [aesLen]; decide) (by decide) rfl last_dec rfl (fun q hq => ?_) fun m3 h3 => ?_
  · have : q = (s2.R 11 + 0, 16) := List.mem_singleton.mp (show q ∈ [(s2.R 11 + 0, 16)] from hq)
    subst this; rw [UInt64.add_zero]; exact fun i hi => p2.at i hi
  have hm : s2.M = s.M := k2.m
  have R2 : ∀ p, p ≠ 9 → p ≠ 10 → p ≠ 11 → s2.R p = s.R p := fun p p9 p10 p11 => by
    rw [k2.r p p10 p11]
    show upd (upd (upd (upd (upd (upd s.R 9 _) 10 _) 10 _) 11 _) 10 _) 10 _ p = _
    rw [upd_ne p10, upd_ne p10, upd_ne p11, upd_ne p10, upd_ne p10, upd_ne p9]
  refine hp _ m3 h3 ⟨(R2 6 (by decide) (by decide) (by decide)).trans hs.r6, (R2 0 (by decide) (by decide) (by decide)).trans hs.r0, (R2 2 (by decide) (by decide) (by decide)).trans hs.r2,
    (congrArg UInt64.toNat (R2 1 (by decide) (by decide) (by decide))).trans hs.r1, (congrArg UInt64.toNat (R2 8 (by decide) (by decide) (by decide))).trans hs.r8, ?_, ?_, hm.trans hs.m,
    fun p p0 p1 p2 p6 p8 p9 p10 p11 => (R2 p p9 p10 p11).trans (hs.kr p p0 p1 p2 p6 p8 p9 p10 p11), fun q q0 q1 q2 => ?_, ?_, ?_, ?_⟩ ?_ rfl
  · show s2.R 9 = _; rw [k2.r 9 (by decide) (by decide)]; exact q9
  · show s2.V 0 = _; rw [k2.v 0 (by decide) (by decide)]; exact hs.v0
  · show updV (updV s2.V 2 _) 1 _ q = _
    simp only [updV, q1, q2, ↓reduceIte]
    rw [k2.v q q1 q2]
    show updV (updV (updV (updV s.V 1 _) 1 _) 2 _) 1 _ q = _
    simp only [updV, q1, q2, ↓reduceIte]; exact hs.kv q q0 q1 q2
  · show (⟨s2.F 0, s2.F 1⟩ : XV) = _; rw [k2.f]; exact hs.f0
  · show (⟨s2.F 2, s2.F 3⟩ : XV) = _; rw [k2.f]; exact hs.f1
  · show (⟨s2.F 4, s2.F 5⟩ : XV) = _; rw [k2.f]; exact hs.f2
  · show aesenclast (s2.V 1) (read128 s2.M (s2.R 11 + 0)) = _
    rw [UInt64.add_zero, hm, show s.M = (vDos headI s).M from rfl, e2, v1, m11, show c.r - 2 + 1 = c.r - 1 by omega]
    unfold aesBlock
    rw [show c.ks + 16 + 16 = c.ks + UInt64.ofNat 32 by rw [UInt64.add_assoc]; rfl]
    refine aesFrom_congr fun i hi => ?_
    rw [ofNat_addN]; exact hs.key ok hk (by omega)

theorem CP.kb_blk (c : CP) (e : Nat) {i : Nat} (hi : i < 16) :
    c.kb (16 * e + i) = (aesBlock c.M0 (c.ks + 16) c.r (ctrBlk c.j (c.c0 + UInt32.ofNat (e + 1)))).b i := by
  unfold CP.kb ctrByte
  rw [show (16 * e + i) / 16 = e by omega, show (16 * e + i) % 16 = i by omega]
  show (aesBlock _ _ _ (ctrBlk c.j (c.c0 + 1 + UInt32.ofNat e))).b i = _
  rw [UInt32.add_assoc, show 1 + UInt32.ofNat e = UInt32.ofNat (e + 1) by rw [Nat.add_comm, UInt32.ofNat_add]; rfl]

/-- Input not yet read is still there. -/
theorem CP.Ok.data {c : CP} (ok : c.Ok sp cap) {k i : Nat} (hki : k ≤ i) (hi : i < c.n) :
    ctrM c.M0 c.op c.ip c.kb k (c.ip + UInt64.ofNat i).toNat = c.M0 (c.ip + UInt64.ofNat i).toNat := by
  have h1 := ok.si.top; have h2 := ok.so.top; have h3 := ok.up
  refine ctrM_dj (by omega) ?_
  rw [add_nat (by omega)]; omega

def fullI : List Instr := [.sse (.loadV 2 0 0), .sse (.vv .pxor 1 2), .sse (.storeV 2 0 1), .aluImm .add 0 16, .aluImm .add 2 16, .aluImm .sub 1 16]
theorem full_dec : Dec [0xF3, 0x0F, 0x6F, 0x10, 0x66, 0x0F, 0xEF, 0xCA, 0xF3, 0x0F, 0x7F, 0x0A, 0x48, 0x83, 0xC0, 0x10, 0x48, 0x83, 0xC2, 0x10, 0x48, 0x83, 0xE9, 0x10] fullI := by unfold fullI; decv

set_option maxRecDepth 8000 in
theorem aes_full (hdr : code.drop (a - base) = aesCtrT ++ rest) (hb : base ≤ a) (hc : 8 * cap ≤ sp.toNat) {c : CP} (ok : c.Ok sp cap) {e : Nat} (hk : 16 * e + 16 ≤ c.n)
    {s : VS} {m : X} (h : VIn sp cap 8 st b (a + 0x8D) s m) (hs : CInv c (16 * e) (e + 1) s)
    (hv : s.V 1 = aesBlock c.M0 (c.ks + 16) c.r (ctrBlk c.j (c.c0 + UInt32.ofNat (e + 1))))
    (hp : ∀ s' m', VIn sp cap 8 st b (a + 0xA5) s' m' → CInv c (16 * (e + 1)) (e + 1) s' → s'.z = some (decide (c.n - 16 * (e + 1) = 0)) → ReachesK κ code base P m' L) :
    ReachesK κ code base P m L := by
  have t1 := ok.si.top; have t2 := ok.so.top
  have e16 : ∀ x : UInt64, x + UInt64.ofNat (16 * e) + 16 = x + UInt64.ofNat (16 * (e + 1)) := fun x => ofNat_addN x (16 * e) 16
  refine v_piece hdr hb hc h (o := 0x8D) (e := 0xA5) (by rw [aesLen]; decide) (by decide) rfl full_dec rfl (fun q hq => ?_) fun m1 h1 => ?_
  · have hq : q ∈ [(s.R 0 + 0, 16), (s.R 2 + 0, 16)] := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [UInt64.add_zero, hs.r0]; exact fun i hi => (ok.si.sub (k := 16 * e) (w := 16) hk).at i hi
    · rw [UInt64.add_zero, hs.r2]; exact fun i hi => (ok.so.sub (k := 16 * e) (w := 16) hk).at i hi
  have n1 : (s.R 1 - 16).toNat = c.n - 16 * (e + 1) := by
    have := hs.r1
    have h2 := down_toNat (sp := s.R 1) (n := 16) (by omega)
    rw [show UInt64.ofNat 16 = 16 from rfl] at h2; omega
  refine hp _ m1 h1 ⟨hs.r6, ?_, ?_, n1, hs.r8, hs.r9, hs.v0, ?_, fun p p0 p1 p2 p6 p8 p9 p10 p11 => ?_, fun q q0 q1 q2 => ?_, hs.f0, hs.f1, hs.f2⟩ ?_
  · show s.R 0 + 16 = _; rw [hs.r0, e16]
  · show s.R 2 + 16 = _; rw [hs.r2, e16]
  · show write128 s.M (s.R 2 + 0) (s.V 1 ^^^ read128 s.M (s.R 0 + 0)) = _
    rw [UInt64.add_zero, UInt64.add_zero, hs.r2, hs.r0, hs.m]
    refine ctrM_block (by omega) fun i hi => ?_
    rw [XV.b_xor, hv, ← c.kb_blk e hi, read128_b _ _ hi, ofNat_addN, ok.data (by omega) (by omega), UInt8.xor_comm]
  · show upd (upd (upd s.R 0 _) 2 _) 1 _ p = _
    rw [upd_ne p1, upd_ne p2, upd_ne p0]; exact hs.kr p p0 p1 p2 p6 p8 p9 p10 p11
  · show updV (updV s.V 2 _) 1 _ q = _
    simp only [updV, q1, q2, ↓reduceIte]; exact hs.kv q q0 q1 q2
  · show some (s.R 1 - 16 == 0) = _
    congr 1
    by_cases h0 : c.n - 16 * (e + 1) = 0
    · rw [decide_eq_true h0, show s.R 1 - 16 = 0 from u64_eq (by rw [n1, h0]; rfl)]; rfl
    · rw [decide_eq_false h0]; exact beq_eq_false_iff_ne.mpr fun e => h0 (by rw [← n1, e]; rfl)

/-! ## The last bytes -/

/-- At the end: all written, but the XMM registers saved are still to load. -/
structure EInv (c : CP) (s : VS) : Prop where
  m : s.M = ctrM c.M0 c.op c.ip c.kb c.n
  kr : ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 6 → p ≠ 8 → p ≠ 9 → p ≠ 10 → p ≠ 11 → s.R p = c.R0 p
  kv : ∀ q, q ≠ 0 → q ≠ 1 → q ≠ 2 → s.V q = c.V0 q
  f0 : (⟨s.F 0, s.F 1⟩ : XV) = c.V0 0
  f1 : (⟨s.F 2, s.F 3⟩ : XV) = c.V0 1
  f2 : (⟨s.F 4, s.F 5⟩ : XV) = c.V0 2

/-- `j` bytes of the last block done. -/
structure TInv (c : CP) (e j : Nat) (s : VS) : Prop where
  r0 : s.R 0 = c.ip + UInt64.ofNat (16 * e)
  r2 : s.R 2 = c.op + UInt64.ofNat (16 * e)
  r1 : (s.R 1).toNat = c.n - 16 * e
  r11 : s.R 11 = UInt64.ofNat j
  m : s.M = ctrM c.M0 c.op c.ip c.kb (16 * e + j)
  fx : ∀ i, i < 16 → (⟨s.F 6, s.F 7⟩ : XV).b i = c.kb (16 * e + i)
  kr : ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 6 → p ≠ 8 → p ≠ 9 → p ≠ 10 → p ≠ 11 → s.R p = c.R0 p
  kv : ∀ q, q ≠ 0 → q ≠ 1 → q ≠ 2 → s.V q = c.V0 q
  f0 : (⟨s.F 0, s.F 1⟩ : XV) = c.V0 0
  f1 : (⟨s.F 2, s.F 3⟩ : XV) = c.V0 1
  f2 : (⟨s.F 4, s.F 5⟩ : XV) = c.V0 2

def xorB (x : UInt64) (w : UInt8) : UInt64 := x &&& 0xFFFFFFFFFFFFFF00 ||| (x.toUInt8 ^^^ w).toUInt64

theorem xorB_low (x : UInt8) (w : UInt8) : ((xorB x.toUInt64 w) >>> UInt64.ofNat (8 * 0)).toUInt8 = x ^^^ w := by
  rw [show UInt64.ofNat (8 * 0) = 0 from rfl, UInt64.shiftRight_zero]
  unfold xorB
  rw [UInt64.toUInt8_or, UInt64.toUInt8_and, UInt8.toUInt8_toUInt64, UInt8.toUInt8_toUInt64, show (0xFFFFFFFFFFFFFF00 : UInt64).toUInt8 = 0 by decide, UInt8.and_zero, UInt8.zero_or]

/-- `xor r10b, [rsp + r11 + 48]`: a byte of the frame. -/
theorem v_xorB (hdr : code.drop (a - base) = aesCtrT ++ rest) (hb : base ≤ a) (hc : 8 * cap ≤ sp.toNat) {s : VS} {m : X} (h : VIn sp cap 8 st b (a + 0xB7) s m)
    {j : Nat} (hj : j < 16) (h11 : s.R 11 = UInt64.ofNat j)
    (hk : ∀ m', VIn sp cap 8 st b (a + 0xBC) { s with R := upd s.R 10 (xorB (s.R 10) ((⟨s.F 6, s.F 7⟩ : XV).b j)), z := none, c := none } m' → ReachesK κ code base P m' L) :
    ReachesK κ code base P m L := by
  obtain ⟨r, hs, v⟩ := h
  refine .sse (i := .xorBX 10 4 11 48) (len := 5) ⟨by omega, by
    rw [r, show a + 0xB7 - base = (a - base) + 0xB7 by omega, ← List.drop_drop, hdr, List.drop_append_of_le_length (by rw [aesLen]; decide)]; rfl⟩ (hk _ ⟨by show m.rip + 5 = _; omega, hs, ?_⟩)
  have ea : m.reg 4 + m.reg 11 + 48 = m.reg 4 + UInt64.ofNat (48 + j) := by
    rw [v.at_.regs 11 (by decide)]
    show m.reg 4 + s.R 11 + 48 = _
    rw [h11, UInt64.add_assoc, UInt64.add_comm _ 48, UInt64.ofNat_add]; rfl
  have eb : m.mem (m.reg 4 + m.reg 11 + 48).toNat = (⟨s.F 6, s.F 7⟩ : XV).b j := by
    rw [ea]; unfold XV.b
    by_cases h8 : j < 8
    · rw [ite_eq_left h8, ← v.frameRd hc (k := 6) (by decide), read64_b _ _ h8, ofNat_addN]
    · rw [ite_eq_right h8, ← v.frameRd hc (k := 7) (by decide), read64_b _ _ (by omega), ofNat_addN, show 8 * 7 + (j - 8) = 48 + j by omega]
  refine VAt.reg v (show 10 ≠ 4 by decide) ?_ ?_ ?_ ?_ ?_ <;> first | rfl | (intro _ h; cases h; done) | skip
  show upd m.reg 10 (xorB (m.reg 10) (m.mem (m.reg 4 + m.reg 11 + 48).toNat)) = _
  rw [eb, show m.reg 10 = s.R 10 from v.at_.regs 10 (by decide)]

def byte1I : List Instr := [.sse (.loadBX 10 0 11)]
theorem byte1_dec : Dec [0x46, 0x0F, 0xB6, 0x14, 0x18] byte1I := by unfold byte1I; decv
def byte2I : List Instr := [.sse (.storeBX 2 11 10), .inc 11, .alu .cmp 11 1]
theorem byte2_dec : Dec [0x46, 0x88, 0x14, 0x1A, 0x49, 0xFF, 0xC3, 0x49, 0x39, 0xCB] byte2I := by unfold byte2I; decv

set_option maxRecDepth 8000 in
theorem aes_bytes (hdr : code.drop (a - base) = aesCtrT ++ rest) (hb : base ≤ a) (hc : 8 * cap ≤ sp.toNat) {c : CP} (ok : c.Ok sp cap) {e : Nat} (hl : c.n - 16 * e < 16)
    (hp : ∀ s' m', VIn sp cap 8 st b (a + 0xC8) s' m' → EInv c s' → ReachesK κ code base P m' L) :
    ∀ (w j : Nat) (s : VS) (m : X), 16 * e + j + (w + 1) = c.n → VIn sp cap 8 st b (a + 0xB2) s m → TInv c e j s → ReachesK κ code base P m L := by
  intro w
  have t1 := ok.si.top; have t2 := ok.so.top
  have n64 := toNat_lt64 c.op
  -- one byte; then `z` says whether another
  have one : ∀ (w j : Nat) (s : VS) (m : X), 16 * e + j + (w + 1) = c.n → VIn sp cap 8 st b (a + 0xB2) s m → TInv c e j s →
      (∀ s' m', VIn sp cap 8 st b (a + 0xC6) s' m' → TInv c e (j + 1) s' → s'.c = some (decide (0 < w)) → ReachesK κ code base P m' L) → ReachesK κ code base P m L := by
    intro w j s m hw h hs hk
    have hj : j < 16 := by omega
    refine v_piece hdr hb hc h (o := 0xB2) (e := 0xB7) (by rw [aesLen]; decide) (by decide) rfl byte1_dec rfl (fun q hq => ?_) fun m1 h1 => ?_
    · have : q = (s.R 0 + s.R 11, 1) := List.mem_singleton.mp (show q ∈ [(s.R 0 + s.R 11, 1)] from hq)
      subst this; rw [hs.r0, hs.r11, ofNat_addN]; exact fun i hi => (ok.si.sub (k := 16 * e + j) (w := 1) (by omega)).at i hi
    refine v_xorB hdr hb hc h1 hj hs.r11 fun m2 h2 => ?_
    refine v_piece hdr hb hc h2 (o := 0xBC) (e := 0xC6) (by rw [aesLen]; decide) (by decide) rfl byte2_dec rfl (fun q hq => ?_) fun m3 h3 => ?_
    · have : q = (s.R 2 + s.R 11, 1) := List.mem_singleton.mp (show q ∈ [(s.R 2 + s.R 11, 1)] from hq)
      subst this; rw [hs.r2, hs.r11, ofNat_addN]; exact fun i hi => (ok.so.sub (k := 16 * e + j) (w := 1) (by omega)).at i hi
    have e11 : s.R 11 + 1 = UInt64.ofNat (j + 1) := by rw [hs.r11, UInt64.ofNat_add]; rfl
    refine hk _ m3 h3 ⟨hs.r0, hs.r2, hs.r1, e11, ?_, hs.fx, fun p p0 p1 p2 p6 p8 p9 p10 p11 => ?_, hs.kv, hs.f0, hs.f1, hs.f2⟩ ?_
    · show writeN s.M (s.R 2 + s.R 11) (xorB (s.M (s.R 0 + s.R 11).toNat).toUInt64 ((⟨s.F 6, s.F 7⟩ : XV).b j)) 1 = _
      rw [hs.r2, hs.r11, ofNat_addN, hs.r0, ofNat_addN, hs.m, ok.data (Nat.le_refl _) (by omega), hs.fx j hj]
      refine ctrM_step (by omega) fun i hi => ?_
      obtain rfl : i = 0 := by omega
      exact xorB_low _ _
    · show upd (upd (upd s.R 10 _) 10 _) 11 _ p = _
      rw [upd_ne p11, upd_ne p10, upd_ne p10]; exact hs.kr p p0 p1 p2 p6 p8 p9 p10 p11
    · show some (decide (s.R 11 + 1 < s.R 1)) = _
      congr 1
      rw [e11]
      refine decide_eq_decide.mpr (UInt64.lt_iff_toNat_lt.trans ?_)
      rw [hs.r1, UInt64.toNat_ofNat']; omega
  induction w with
  | zero =>
    intro j s m hw h hs
    refine one 0 j s m hw h hs fun s' m' h' hs' hc' => ?_
    refine v_jcc hdr hb h' (o := 0xC6) (by rw [aesLen]; decide) rfl (h'.v.lt hc') (fun h => nomatch h) fun _ m2 h2 => ?_
    exact hp _ m2 h2 ⟨by rw [hs'.m, show 16 * e + (j + 1) = c.n by omega], hs'.kr, hs'.kv, hs'.f0, hs'.f1, hs'.f2⟩
  | succ w ih =>
    intro j s m hw h hs
    refine one (w + 1) j s m hw h hs fun s' m' h' hs' hc' => ?_
    refine v_jcc hdr hb h' (o := 0xC6) (by rw [aesLen]; decide) rfl (h'.v.lt hc') (fun _ m2 h2 => ?_) fun h => nomatch h
    exact ih (j + 1) s' m2 (by omega) (by rw [show a + 0xB2 = ((a + 0xC6 : Nat) + 2 - 22 : Int).toNat by omega]; exact h2) hs'

/-! ## The whole kernel -/

def tailI : List Instr := [.sse (.storeV 4 48 1), .alu .xor 11 11]
theorem tail_dec : Dec [0xF3, 0x0F, 0x7F, 0x4C, 0x24, 0x30, 0x4D, 0x31, 0xDB] tailI := by unfold tailI; decv

set_option maxRecDepth 8000 in
/-- From the head of the block loop, something to do, to its end. -/
theorem aes_blocks (hdr : code.drop (a - base) = aesCtrT ++ rest) (hb : base ≤ a) (hc : 8 * cap ≤ sp.toNat) {c : CP} (ok : c.Ok sp cap)
    (hp : ∀ s' m', VIn sp cap 8 st b (a + 0xC8) s' m' → EInv c s' → ReachesK κ code base P m' L) :
    ∀ (w e : Nat) (s : VS) (m : X), c.n < 16 * (e + w) → 16 * e < c.n → VIn sp cap 8 st b (a + 0x43) s m → CInv c (16 * e) e s → ReachesK κ code base P m L := by
  intro w
  induction w with
  | zero => intro e s m h1 h2; omega
  | succ w ih =>
    intro e s m h1 h2 h hs
    have n64 := ok.so.top
    refine aes_enc hdr hb hc ok (by omega) h hs fun s1 m1 g1 i1 v1 z1 => ?_
    have e1 : decide (s1.R 1 < 16) = decide (c.n - 16 * e < 16) := decide_eq_decide.mpr (UInt64.lt_iff_toNat_lt.trans (by rw [i1.r1]; exact Iff.rfl))
    rw [e1] at z1
    by_cases h16 : c.n - 16 * e < 16
    · rw [decide_eq_true h16] at z1
      refine v_jcc hdr hb g1 (o := 0x8B) (by rw [aesLen]; decide) rfl (g1.v.lt z1) (fun _ m2 g2 => ?_) fun h => nomatch h
      refine v_piece hdr hb hc (by rw [show a + 0xA9 = ((a + 0x8B : Nat) + 2 + 28 : Int).toNat by omega]; exact g2) (o := 0xA9) (e := 0xB2) (by rw [aesLen]; decide) (by decide) rfl tail_dec rfl
        (fun q hq => nomatch hq) fun m3 g3 => ?_
      refine aes_bytes hdr hb hc ok h16 hp (c.n - 16 * e - 1) 0 _ m3 (by omega) g3 ⟨i1.r0, i1.r2, i1.r1, ?_, i1.m, fun i hi => ?_, fun p p0 p1 p2 p6 p8 p9 p10 p11 => ?_, i1.kv, i1.f0, i1.f1, i1.f2⟩
      · show s1.R 11 ^^^ s1.R 11 = _; rw [UInt64.xor_self]; rfl
      · rw [c.kb_blk e hi, ← v1]; rfl
      · show upd s1.R 11 _ p = _; rw [upd_ne p11]; exact i1.kr p p0 p1 p2 p6 p8 p9 p10 p11
    · rw [decide_eq_false h16] at z1
      refine v_jcc hdr hb g1 (o := 0x8B) (by rw [aesLen]; decide) rfl (g1.v.lt z1) (fun h => nomatch h) fun _ m2 g2 => ?_
      refine aes_full hdr hb hc ok (e := e) (by omega) g2 i1 v1 fun s3 m3 g3 i3 z3 => ?_
      by_cases h0 : c.n - 16 * (e + 1) = 0
      · rw [decide_eq_true h0] at z3
        refine v_jcc hdr hb g3 (o := 0xA5) (by rw [aesLen]; decide) rfl (g3.v.ne z3) (fun h => nomatch h) fun _ m4 g4 => ?_
        refine v_jmp hdr hb g4 (o := 0xA7) (by rw [aesLen]; decide) rfl fun m5 g5 => ?_
        exact hp _ m5 (by rw [show a + 0xC8 = ((a + 0xA7 : Nat) + 2 + 31 : Int).toNat by omega]; exact g5) ⟨by rw [i3.m, show 16 * (e + 1) = c.n by omega], i3.kr, i3.kv, i3.f0, i3.f1, i3.f2⟩
      · rw [decide_eq_false h0] at z3
        refine v_jcc hdr hb g3 (o := 0xA5) (by rw [aesLen]; decide) rfl (g3.v.ne z3) (fun _ m4 g4 => ?_) fun h => nomatch h
        exact ih (e + 1) s3 m4 (by omega) (by omega) (by rw [show a + 0x43 = ((a + 0xA5 : Nat) + 2 - 100 : Int).toNat by omega]; exact g4) i3

def startI : List Instr := [.sse (.storeV 4 0 0), .sse (.storeV 4 16 1), .sse (.storeV 4 32 2), .shImm .sar 1 1, .movRR 8 1, .aluImm .and 8 15, .shImm .shr 1 4,
  .aluImm .add 6 7, .aluImm .add 0 7, .aluImm .add 2 7, .sse (.loadV 0 6 0), .loadZ 4 9 6 12, .sse (.bswap 9), .test 1 1]
theorem start_dec : Dec [0xF3, 0x0F, 0x7F, 0x04, 0x24, 0xF3, 0x0F, 0x7F, 0x4C, 0x24, 0x10, 0xF3, 0x0F, 0x7F, 0x54, 0x24, 0x20, 0x48, 0xD1, 0xF9, 0x49, 0x89, 0xC8, 0x49, 0x83, 0xE0, 0x0F, 0x48, 0xC1, 0xE9, 0x04, 0x48, 0x83, 0xC6, 0x07, 0x48, 0x83, 0xC0, 0x07, 0x48, 0x83, 0xC2, 0x07, 0xF3, 0x0F, 0x6F, 0x06, 0x44, 0x8B, 0x4E, 0x0C, 0x41, 0x0F, 0xC9, 0x48, 0x85, 0xC9] startI := by unfold startI; decv
def endI : List Instr := [.sse (.loadV 0 4 0), .sse (.loadV 1 4 16), .sse (.loadV 2 4 32)]
theorem end_dec : Dec [0xF3, 0x0F, 0x6F, 0x04, 0x24, 0xF3, 0x0F, 0x6F, 0x4C, 0x24, 0x10, 0xF3, 0x0F, 0x6F, 0x54, 0x24, 0x20] endI := by unfold endI; decv
theorem xor_dec : Dec [0x31, 0xC0] [.xor32 0 0] := by decv

/-- The kernel's operands in the registers: RSI, RAX, RDX, and RCX the count. -/
def aesP (R : Nat → UInt64) (M : Nat → UInt8) (V : Nat → XV) : CP :=
  ⟨R 6 + 7, R 0 + 7, R 2 + 7, (sarW (R 1) 1 >>> 4).toNat, (sarW (R 1) 1 &&& 15).toNat, M, R, V⟩

set_option maxRecDepth 8000 in
theorem aes_h (hdr : code.drop (a - base) = aesCtrT ++ rest) (hb : base ≤ a) (hc : 8 * cap ≤ sp.toNat) (hl : 8 + st.length ≤ cap) {R : Nat → UInt64} {M : Nat → UInt8} {m : X}
    (hm : m.rip = a) (h : SAt sp M cap (R, st) m) (ok : (aesP R M m.xmm).Ok sp cap)
    (hp : ∀ m' R', m'.rip = a + 223 → m'.sb = m.sb → m'.xmm = m.xmm → SAt sp (ctrM M (R 2 + 7) (R 0 + 7) (ctrByte M (R 6 + 7) (sarW (R 1) 1 &&& 15).toNat) (sarW (R 1) 1 >>> 4).toNat) cap (R', st) m' →
      R' 0 = 0 → (∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 6 → p ≠ 8 → p ≠ 9 → p ≠ 10 → p ≠ 11 → R' p = R p) → ReachesK κ code base P m' L) :
    ReachesK κ code base P m L := by
  have hr15 := ok.r15
  -- the way out
  have fin : ∀ s' m', VIn sp cap 8 st m.sb (a + 0xC8) s' m' → EInv (aesP R M m.xmm) s' → ReachesK κ code base P m' L := fun s1 m1 g1 i1 => by
    refine v_piece hdr hb hc g1 (o := 0xC8) (e := 0xD9) (by rw [aesLen]; decide) (by decide) rfl end_dec rfl (fun q hq => nomatch hq) fun m2 g2 => ?_
    refine v_close (n := 4) (w := 64) hc rfl (by
      rw [g2.rip, show a + 0xD9 - base = (a - base) + 0xD9 by omega, ← List.drop_drop, hdr, List.drop_append_of_le_length (by rw [aesLen]; decide)]; rfl) (by rw [g2.rip]; omega) g2.v fun m3 r3 b3 x3 h3 => ?_
    have h4 : VIn sp cap 0 st m.sb (a + 0xDD) { R := s1.R, V := m3.xmm, F := fun _ => 0, M := s1.M } m3 :=
      ⟨by rw [r3, g2.rip], b3.trans g2.sb, h3, rfl, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
    refine v_piece hdr hb hc h4 (o := 0xDD) (e := 0xDF) (by rw [aesLen]; decide) (by decide) rfl xor_dec rfl (fun q hq => nomatch hq) fun m5 g5 => ?_
    have h5 := g5.v.at_
    refine hp m5 (upd s1.R 0 ((s1.R 0 ^^^ s1.R 0) &&& 0xFFFFFFFF)) g5.rip g5.sb ?_ (by rw [← show s1.M = ctrM M (R 2 + 7) (R 0 + 7) (ctrByte M (R 6 + 7) (sarW (R 1) 1 &&& 15).toNat) (sarW (R 1) 1 >>> 4).toNat from i1.m]; exact h5) (by rw [UInt64.xor_self]; rfl)
      fun p p0 p1 p2 p6 p8 p9 p10 p11 => (upd_ne p0 _).trans (i1.kr p p0 p1 p2 p6 p8 p9 p10 p11)
    refine (g5.v.xmm.trans x3).trans (funext fun q => ?_)
    show updV (updV (updV s1.V 0 ⟨s1.F 0, s1.F 1⟩) 1 ⟨s1.F 2, s1.F 3⟩) 2 ⟨s1.F 4, s1.F 5⟩ q = _
    simp only [updV]
    by_cases q2 : q = 2
    · subst q2; exact i1.f2
    by_cases q1 : q = 1
    · subst q1; exact i1.f1
    by_cases q0 : q = 0
    · subst q0; exact i1.f0
    simp only [q0, q1, q2, ↓reduceIte]; exact i1.kv q q0 q1 q2
  have hd0 : code.drop (m.rip - base) = aesCtrT ++ rest := by rw [hm]; exact hdr
  refine v_open (fr := 8) (n := 4) (w := 64) hc hl rfl (by rw [hd0]; rfl) (by omega) h fun F m1 g1 => ?_
  rw [hm] at g1
  have sk := ok.sk
  refine v_piece hdr hb hc g1 (o := 4) (e := 0x3D) (by rw [aesLen]; decide) (by decide) rfl start_dec rfl (fun q hq => ?_) fun m2 g2 => ?_
  · have hq : q ∈ [(R 6 + 7 + 0, 16), (R 6 + 7 + 12, 4)] := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [UInt64.add_zero]; exact fun i hi => sk.at i (by dsimp only at hi; omega)
    · exact fun i hi => (sk.sub (k := 12) (w := 4) (by omega)).at i hi
  have hz : (vDos startI { R := R, V := m.xmm, F := F, M := M }).z = some (decide ((aesP R M m.xmm).n = 0)) := by
    show some ((sarW (R 1) 1 >>> 4) &&& (sarW (R 1) 1 >>> 4) == 0) = _
    congr 1; exact test_z
  by_cases h0 : (aesP R M m.xmm).n = 0
  · rw [decide_eq_true h0] at hz
    refine v_jcc hdr hb g2 (o := 0x3D) (by rw [aesLen]; decide) rfl (g2.v.e hz) (fun _ m3 g3 => ?_) fun h => nomatch h
    refine fin _ m3 (by rw [show a + 0xC8 = ((a + 0x3D : Nat) + 6 + 133 : Int).toNat by omega]; exact g3) ⟨by rw [h0, ctrM_zero]; rfl, fun p p0 p1 p2 p6 p8 p9 p10 p11 => ?_, fun q q0 _ _ => ?_, rfl, rfl, rfl⟩
    · show upd (upd (upd (upd (upd (upd (upd (upd (upd R 1 _) 8 _) 8 _) 1 _) 6 _) 0 _) 2 _) 9 _) 9 _ p = _
      simp only [upd, p0, p1, p2, p6, p8, p9, ↓reduceIte]; rfl
    · show updV m.xmm 0 _ q = _; simp only [updV, q0, ↓reduceIte]; rfl
  · rw [decide_eq_false h0] at hz
    refine v_jcc hdr hb g2 (o := 0x3D) (by rw [aesLen]; decide) rfl (g2.v.e hz) (fun h => nomatch h) fun _ m3 g3 => ?_
    refine aes_blocks hdr hb hc ok fin ((aesP R M m.xmm).n / 16 + 1) 0 _ m3 (by omega) (by omega) g3
      ⟨rfl, (UInt64.add_zero _).symm, (UInt64.add_zero _).symm, rfl, rfl, ?_, ?_, ctrM_zero.symm, fun p p0 p1 p2 p6 p8 p9 p10 p11 => ?_, fun q q0 _ _ => ?_, rfl, rfl, rfl⟩
    · show (bswap32 (readZ M (R 6 + 7 + 12) 4).toUInt32).toUInt64 = (bswap32 ((read128 M (R 6 + 7)).hi >>> 32).toUInt32 + 0).toUInt64
      rw [read_top, UInt32.add_zero]
    · show read128 M (R 6 + 7 + 0) = read128 M (R 6 + 7); rw [UInt64.add_zero]
    · show upd (upd (upd (upd (upd (upd (upd (upd (upd R 1 _) 8 _) 8 _) 1 _) 6 _) 0 _) 2 _) 9 _) 9 _ p = _
      simp only [upd, p0, p1, p2, p6, p8, p9, ↓reduceIte]; rfl
    · show updV m.xmm 0 _ q = _; simp only [updV, q0, ↓reduceIte]; rfl

end
end Mvmproof
