import Mvmproof.Proofs.AskRun
import Mvmproof.Proofs.BlkLoop

/-!
# Straight lines with vector registers

What the crypto kernels' code works on (`VS`): the registers, the XMM registers, the words of the frame its
`sub rsp` opened, and memory off the stack.  `vDo` is one instruction's effect, a function; `vLine` runs a
piece of code inside a template, so what a piece does is a computation, and loops are inductions over pieces.
-/
namespace Mvmproof
variable [Gca]

theorem fetch_bswap9 (a : Nat) (r : List UInt8) : fetch a (0x41 :: 0x0F :: 0xC9 :: r) = some (.sse (.bswap 9), 3) := by
  have h1 : decode a (0x41 :: 0x0F :: 0xC9 :: r) = none := by first | rfl | (cases r <;> rfl)
  have h2 : decodeX a (0x41 :: 0x0F :: 0xC9 :: r) = none := by first | rfl | (cases r <;> rfl)
  have h3 : decodeSse (0x41 :: 0x0F :: 0xC9 :: r) = none := by
    cases r with
    | nil => rfl
    | cons m t =>
      have e : decodeSseR 0 true 0 0 1 (0x0F :: 0xC9 :: m :: t) = none := by
        by_cases h : m.toNat / 64 = 3 <;> simp [decodeSseR, h]
        intros; cases t <;> rfl
      show Option.map _ (Option.map _ (decodeSseR 0 true 0 0 1 _)) = none
      rw [e]; rfl
  have h4 : decodeBlk (0x41 :: 0x0F :: 0xC9 :: r) = none := by first | rfl | (cases r <;> rfl)
  have h5 : decodeSys (0x41 :: 0x0F :: 0xC9 :: r) = none := by first | rfl | (cases r <;> rfl)
  unfold fetch; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; dsimp only; rw [h4]; dsimp only; rw [h5]; rfl

theorem fetch_bswap10 (a : Nat) (r : List UInt8) : fetch a (0x41 :: 0x0F :: 0xCA :: r) = some (.sse (.bswap 10), 3) := by
  have h1 : decode a (0x41 :: 0x0F :: 0xCA :: r) = none := by first | rfl | (cases r <;> rfl)
  have h2 : decodeX a (0x41 :: 0x0F :: 0xCA :: r) = none := by first | rfl | (cases r <;> rfl)
  have h3 : decodeSse (0x41 :: 0x0F :: 0xCA :: r) = none := by
    cases r with
    | nil => rfl
    | cons m t =>
      have e : decodeSseR 0 true 0 0 1 (0x0F :: 0xCA :: m :: t) = none := by
        by_cases h : m.toNat / 64 = 3 <;> simp [decodeSseR, h]
        intros; cases t <;> rfl
      show Option.map _ (Option.map _ (decodeSseR 0 true 0 0 1 _)) = none
      rw [e]; rfl
  have h4 : decodeBlk (0x41 :: 0x0F :: 0xCA :: r) = none := by first | rfl | (cases r <;> rfl)
  have h5 : decodeSys (0x41 :: 0x0F :: 0xCA :: r) = none := by first | rfl | (cases r <;> rfl)
  unfold fetch; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; dsimp only; rw [h4]; dsimp only; rw [h5]; rfl

/-- `dec`, where a decoder looks at what follows. -/
macro "decv" : tactic => `(tactic| repeat first
  | exact .nil
  | refine .cons 2 (by decide) (fun _ _ => rfl) ?_
  | refine .cons 3 (by decide) (fun _ _ => rfl) ?_
  | refine .cons 4 (by decide) (fun _ _ => rfl) ?_
  | refine .cons 5 (by decide) (fun _ _ => rfl) ?_
  | refine .cons 6 (by decide) (fun _ _ => rfl) ?_
  | refine .cons 7 (by decide) (fun _ _ => rfl) ?_
  | (refine .cons 2 (by decide) ?_ ?_; (intro _ r; rcases r with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩ <;> rfl))
  | (refine .cons 3 (by decide) ?_ ?_; (intro _ r; rcases r with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩ <;> rfl))
  | (refine .cons 4 (by decide) ?_ ?_; (intro _ r; rcases r with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩ <;> rfl))
  | (refine .cons 5 (by decide) ?_ ?_; (intro _ r; rcases r with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩ <;> rfl))
  | (refine .cons 6 (by decide) ?_ ?_; (intro _ r; rcases r with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩ <;> rfl))
  | (refine .cons 7 (by decide) ?_ ?_; (intro _ r; rcases r with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩ <;> rfl))
  | refine .cons 10 (by decide) (fun _ _ => rfl) ?_
  | refine .cons 3 (by decide) (fun h r => fetch_bswap9 h r) ?_
  | refine .cons 3 (by decide) (fun h r => fetch_bswap10 h r) ?_)

structure VS where
  R : Nat → UInt64
  V : Nat → XV
  F : Nat → UInt64
  M : Nat → UInt8
  z : Option Bool := none
  c : Option Bool := none

def updV (f : Nat → XV) (r : Nat) (v : XV) : Nat → XV := fun q => if q = r then v else f q

/-- The instruction is one of a line's, `fr` the words of the frame. -/
def vGood (fr : Nat) : Instr → Bool
  | .shImm _ d _ | .dec d | .inc d => d != 4
  | .movRR d s | .mov32 d s | .test d s | .alu _ d s | .xor32 d s => d != 4 && s != 4
  | .aluImm _ d _ => d != 4
  | .lea d b _ | .loadZ _ d b _ => d != 4 && b != 4
  | .sse (.loadV _ b off) | .sse (.storeV b off _) => b != 4 || (off.toNat % 16 == 0 && off.toNat / 8 + 1 < fr)
  | .sse (.vv ..) | .sse (.vsh ..) | .sse (.movaps ..) => true
  | .sse (.pinsrd _ r) | .sse (.bswap r) | .sse (.inc32 r) => r != 4
  | .sse (.loadBX d b i) | .sse (.storeBX b i d) => d != 4 && b != 4 && i != 4
  | _ => false

/-- What memory off the stack it reads or writes. -/
def vNeed : Instr → VS → List (UInt64 × Nat)
  | .loadZ w _ b off, s => [(s.R b + off, w)]
  | .sse (.loadV _ b off), s | .sse (.storeV b off _), s => if b = 4 then [] else [(s.R b + off, 16)]
  | .sse (.loadBX _ b i), s | .sse (.storeBX b i _), s => [(s.R b + s.R i, 1)]
  | _, _ => []

def vDo : Instr → VS → VS
  | .shImm k d n, s => { s with R := upd s.R d (k.val (s.R d) n.toUInt64), z := none, c := none }
  | .movRR d t, s => { s with R := upd s.R d (s.R t) }
  | .mov32 d t, s => { s with R := upd s.R d (s.R t &&& 0xFFFFFFFF) }
  | .xor32 d t, s => { s with R := upd s.R d ((s.R d ^^^ s.R t) &&& 0xFFFFFFFF), z := none, c := none }
  | .test d t, s => { s with z := some (s.R d &&& s.R t == 0), c := some false }
  | .aluImm .cmp d i, s => { s with z := some (s.R d - i == 0), c := some (decide (s.R d < i)) }
  | .alu .cmp d t, s => { s with z := some (s.R d - s.R t == 0), c := some (decide (s.R d < s.R t)) }
  | .aluImm op d i, s => { s with R := upd s.R d (op.val (s.R d) i), z := some (op.val (s.R d) i == 0), c := none }
  | .alu op d t, s => { s with R := upd s.R d (op.val (s.R d) (s.R t)), z := some (op.val (s.R d) (s.R t) == 0), c := none }
  | .dec d, s => { s with R := upd s.R d (s.R d - 1), z := some (s.R d - 1 == 0), c := none }
  | .inc d, s => { s with R := upd s.R d (s.R d + 1), z := none, c := none }
  | .lea d b off, s => { s with R := upd s.R d (s.R b + off) }
  | .loadZ w d b off, s => { s with R := upd s.R d (readZ s.M (s.R b + off) w) }
  | .sse (.loadV d b off), s => { s with V := updV s.V d (if b = 4 then ⟨s.F (off.toNat / 8), s.F (off.toNat / 8 + 1)⟩ else read128 s.M (s.R b + off)) }
  | .sse (.storeV b off t), s => if b = 4 then { s with F := upd (upd s.F (off.toNat / 8) (s.V t).lo) (off.toNat / 8 + 1) (s.V t).hi }
      else { s with M := write128 s.M (s.R b + off) (s.V t) }
  | .sse (.vv o d t), s => { s with V := updV s.V d (o.val (s.V d) (s.V t)) }
  | .sse (.vsh o d n), s => { s with V := updV s.V d (o.val (s.V d) n) }
  | .sse (.movaps d t), s => { s with V := updV s.V d (s.V t) }
  | .sse (.pinsrd d r), s => { s with V := updV s.V d (pinsrd3 (s.V d) (s.R r)) }
  | .sse (.bswap r), s => { s with R := upd s.R r (bswap32 (s.R r).toUInt32).toUInt64 }
  | .sse (.inc32 r), s => { s with R := upd s.R r ((s.R r).toUInt32 + 1).toUInt64, z := none }
  | .sse (.loadBX d b i), s => { s with R := upd s.R d (s.M (s.R b + s.R i).toNat).toUInt64 }
  | .sse (.storeBX b i t), s => { s with M := writeN s.M (s.R b + s.R i) (s.R t) 1 }
  | _, s => s

def vDos : List Instr → VS → VS
  | [], s => s
  | i :: is, s => vDos is (vDo i s)
def vNeeds : List Instr → VS → List (UInt64 × Nat)
  | [], _ => []
  | i :: is, s => vNeed i s ++ vNeeds is (vDo i s)

/-- The frame's words over the ones pushed before it. -/
def frame (fr : Nat) (F : Nat → UInt64) (st : List UInt64) : List UInt64 := (List.range fr).map F ++ st

structure VAt (sp : UInt64) (cap fr : Nat) (st : List UInt64) (s : VS) (m : X) : Prop where
  at_ : SAt sp s.M cap (s.R, frame fr s.F st) m
  xmm : m.xmm = s.V
  z : ∀ b, s.z = some b → m.zf = b
  c : ∀ b, s.c = some b → m.cf = b

theorem frame_get {fr k : Nat} {F : Nat → UInt64} {st : List UInt64} (h : k < fr) : (frame fr F st)[k]? = some (F k) := by
  unfold frame; rw [List.getElem?_append_left (by simpa using h)]; simp [h]

theorem frame_split {fr k : Nat} {F : Nat → UInt64} {st : List UInt64} (h : k < fr) (v : UInt64) :
    ∃ xs ys, xs.length = k ∧ frame fr F st = xs ++ F k :: ys ∧ frame fr (upd F k v) st = xs ++ v :: ys := by
  have hl : k < (frame fr F st).length := by unfold frame; simp; omega
  have hg : (frame fr F st)[k] = F k := by have := frame_get (F := F) (st := st) h; rw [List.getElem?_eq_getElem hl] at this; exact Option.some.inj this
  refine ⟨(frame fr F st).take k, (frame fr F st).drop (k + 1), by rw [List.length_take]; omega, by rw [← hg]; exact list_split hl, ?_⟩
  rw [← list_set hl]
  unfold frame
  rw [List.set_append_left _ _ (by simpa using h)]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  rw [List.getElem_set]; simp only [List.getElem_map, List.getElem_range, upd]
  by_cases e : k = i
  · subst e; simp
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]

theorem write64_two (m : Nat → UInt8) (a v : UInt64) : write64 m a v = writeN m a v 8 := rfl

section
variable {sp : UInt64} {cap fr : Nat} {st : List UInt64} {s : VS} {m m' : X}

theorem VAt.frameAddr (h : VAt sp cap fr st s m) : m.reg 4 = sp - UInt64.ofNat (8 * (frame fr s.F st).length) := h.at_.rsp

theorem VAt.frameRd (h : VAt sp cap fr st s m) (hc : 8 * cap ≤ sp.toNat) {k : Nat} (hk : k < fr) :
    read64 m.mem (m.reg 4 + UInt64.ofNat (8 * k)) = s.F k := by
  have hl : (frame fr s.F st).length ≤ cap := h.at_.len
  rw [h.frameAddr]; exact h.at_.words.get (by omega) (frame_get hk)

/-- A register written. -/
theorem VAt.reg {d : Nat} {w : UInt64} (h : VAt sp cap fr st s m) (hd : d ≠ 4) (hr : m'.reg = upd m.reg d w) (hm : m'.mem = m.mem)
    (hx : m'.xmm = m.xmm) {z c : Option Bool} (hz : ∀ b, z = some b → m'.zf = b) (hc : ∀ b, c = some b → m'.cf = b) :
    VAt sp cap fr st { s with R := upd s.R d w, z := z, c := c } m' := ⟨h.at_.reg hd hr hm, hx.trans h.xmm, hz, hc⟩

theorem VAt.xm {d : Nat} {w : XV} (h : VAt sp cap fr st s m) (hx : m'.xmm = updV m.xmm d w) (hr : m'.reg = m.reg) (hm : m'.mem = m.mem)
    (hz : m'.zf = m.zf) (hc : m'.cf = m.cf) : VAt sp cap fr st { s with V := updV s.V d w } m' :=
  ⟨h.at_.same hr hm, by rw [hx, h.xmm], fun b hb => hz.trans (h.z b hb), fun b hb => hc.trans (h.c b hb)⟩

/-- A word of the frame written. -/
theorem VAt.set (h : VAt sp cap fr st s m) (hc : 8 * cap ≤ sp.toNat) {k : Nat} (hk : k < fr) {v : UInt64} (hr : m'.reg = m.reg)
    (hm : m'.mem = write64 m.mem (m.reg 4 + UInt64.ofNat (8 * k)) v) (hx : m'.xmm = m.xmm) (hz : m'.zf = m.zf) (hcf : m'.cf = m.cf) :
    VAt sp cap fr st { s with F := upd s.F k v } m' := by
  obtain ⟨xs, ys, hl, e1, e2⟩ := frame_split (F := s.F) (st := st) hk v
  have h1 := h.at_
  rw [e1] at h1
  exact ⟨by show SAt sp s.M cap (s.R, frame fr (upd s.F k v) st) m'; rw [e2]; exact h1.setAt hc hr (by rw [hl]; exact hm), hx.trans h.xmm,
    fun b hb => hz.trans (h.z b hb), fun b hb => hcf.trans (h.c b hb)⟩

theorem SAt.memOff {R : Nat → UInt64} {ws : List UInt64} {M M' : Nat → UInt8} (h : SAt sp M cap (R, ws) m) (hc : 8 * cap ≤ sp.toNat) (hr : m'.reg = m.reg)
    (hi : ∀ x, ¬ Off sp cap x → m'.mem x = m.mem x) (ho : ∀ x, Off sp cap x → m'.mem x = M' x) : SAt sp M' cap (R, ws) m' :=
  (h.stk.mem hc (by rw [hr]) hi ho).regEq fun p hp => by rw [hr]; exact (h.regs p hp).symm

/-- Memory off the stack written. -/
theorem VAt.wr (h : VAt sp cap fr st s m) (hc : 8 * cap ≤ sp.toNat) {M' : Nat → UInt8} (hr : m'.reg = m.reg)
    (hi : ∀ x, ¬ Off sp cap x → m'.mem x = m.mem x) (ho : ∀ x, Off sp cap x → m'.mem x = M' x) (hx : m'.xmm = m.xmm) (hz : m'.zf = m.zf) (hcf : m'.cf = m.cf) :
    VAt sp cap fr st { s with M := M' } m' :=
  ⟨h.at_.memOff hc hr hi ho, hx.trans h.xmm, fun b hb => hz.trans (h.z b hb), fun b hb => hcf.trans (h.c b hb)⟩

theorem VAt.rdZ (h : VAt sp cap fr st s m) {a : UInt64} {w : Nat} (ho : ∀ i : Nat, i < w → Off sp cap (a + i.toUInt64).toNat) :
    readZ m.mem a w = readZ s.M a w := readZ_congr fun i hi => h.at_.oth _ (ho i hi)

theorem off16 {a : UInt64} (ho : ∀ i : Nat, i < 16 → Off sp cap (a + i.toUInt64).toNat) :
    (∀ i : Nat, i < 8 → Off sp cap (a + i.toUInt64).toNat) ∧ ∀ i : Nat, i < 8 → Off sp cap (a + 8 + i.toUInt64).toNat :=
  ⟨fun i hi => ho i (by omega), fun i hi => by
    have := ho (8 + i) (by omega)
    rwa [show (8 + i).toUInt64 = 8 + i.toUInt64 from UInt64.ofNat_add 8 i, ← UInt64.add_assoc] at this⟩

theorem VAt.rd128 (h : VAt sp cap fr st s m) {a : UInt64} (ho : ∀ i : Nat, i < 16 → Off sp cap (a + i.toUInt64).toNat) :
    read128 m.mem a = read128 s.M a := by
  unfold read128
  rw [← readZ_8, ← readZ_8, ← readZ_8, ← readZ_8, h.rdZ (off16 ho).1, h.rdZ (off16 ho).2]

variable {κ : Nat → Ans} {code : List UInt8} {base : Nat} {P : X → List KEv → Prop} {L : List KEv}

theorem ReachesK.det {m : X} {i : Instr} {len : Nat} (hf : fetch m.rip (code.drop (m.rip - base)) = some (i, len)) (hb : base ≤ m.rip)
    (he : ∃ m', Exec (m.rip + len) i m m') (h : ∀ m', Exec (m.rip + len) i m m' → m'.sb = m.sb → ReachesK κ code base P m' L) : ReachesK κ code base P m L :=
  ReachesK.atF rfl hb hf he fun m' hx => h m' hx hx.same.sb

theorem flagz {op : Alu} {a b : UInt64} (h : op ≠ .cmp) : (Alu.flags op a b).1 = (op.val a b == 0) := by
  cases op <;> first | rfl | exact absurd rfl h

set_option maxHeartbeats 1600000 in
theorem v_step (hc : 8 * cap ≤ sp.toNat) {i : Instr} {len : Nat} (hf : fetch m.rip (code.drop (m.rip - base)) = some (i, len)) (hb : base ≤ m.rip)
    (g : vGood fr i = true) (n : ∀ q ∈ vNeed i s, ∀ k : Nat, k < q.2 → Off sp cap (q.1 + k.toUInt64).toNat) (h : VAt sp cap fr st s m)
    (hk : ∀ m', m'.rip = m.rip + len → m'.sb = m.sb → VAt sp cap fr st (vDo i s) m' → ReachesK κ code base P m' L) : ReachesK κ code base P m L := by
  have rg := h.at_.regs
  dsimp only at rg
  cases i <;> simp only [vGood, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.false_eq_true] at g
  case shImm k d w =>
    refine .det hf hb ⟨_, .shImm (zf := false) (sf := false) (cf := false) (of := false)⟩ fun m' hx sb => ?_
    cases hx; refine hk _ rfl sb ?_; dsimp only [vDo]
    refine VAt.reg h g ?_ ?_ ?_ ?_ ?_ <;> first | exact (congrArg (upd m.reg d) (by rw [rg d g])) | rfl | exact (fun _ h => nomatch h) | exact (fun _ h => nomatch h)
  case movRR d t =>
    refine .det hf hb ⟨_, .movRR⟩ fun m' hx sb => ?_
    cases hx; refine hk _ rfl sb ?_; dsimp only [vDo]
    refine VAt.reg h g.1 ?_ ?_ ?_ ?_ ?_ <;> first | exact (congrArg (upd m.reg d) (by rw [rg t g.2])) | rfl | exact h.z | exact h.c
  case mov32 d t =>
    refine .det hf hb ⟨_, .mov32⟩ fun m' hx sb => ?_
    cases hx; refine hk _ rfl sb ?_; dsimp only [vDo]
    refine VAt.reg h g.1 ?_ ?_ ?_ ?_ ?_ <;> first | exact (congrArg (upd m.reg d) (by rw [rg t g.2])) | rfl | exact h.z | exact h.c
  case xor32 d t =>
    refine .det hf hb ⟨_, .xor32⟩ fun m' hx sb => ?_
    cases hx; refine hk _ rfl sb ?_; dsimp only [vDo]
    refine VAt.reg h g.1 ?_ ?_ ?_ ?_ ?_ <;> first | exact (congrArg (upd m.reg d) (by rw [rg d g.1, rg t g.2])) | rfl | exact (fun _ h => nomatch h) | exact (fun _ h => nomatch h)
  case lea d b off =>
    refine .det hf hb ⟨_, .lea⟩ fun m' hx sb => ?_
    cases hx; refine hk _ rfl sb ?_; dsimp only [vDo]
    refine VAt.reg h g.1 ?_ ?_ ?_ ?_ ?_ <;> first | exact (congrArg (upd m.reg d) (by rw [rg b g.2])) | rfl | exact h.z | exact h.c
  case inc d =>
    refine .det hf hb ⟨_, .inc⟩ fun m' hx sb => ?_
    cases hx; refine hk _ rfl sb ?_; dsimp only [vDo]
    refine VAt.reg h g ?_ ?_ ?_ ?_ ?_ <;> first | exact (congrArg (upd m.reg d) (by rw [rg d g])) | rfl | exact (fun _ h => nomatch h) | exact (fun _ h => nomatch h)
  case dec d =>
    refine .det hf hb ⟨_, .dec⟩ fun m' hx sb => ?_
    cases hx; refine hk _ rfl sb ?_; dsimp only [vDo]
    refine VAt.reg h g ?_ ?_ ?_ ?_ ?_ <;> first | exact (congrArg (upd m.reg d) (by rw [rg d g])) | rfl | exact (fun b hb => by rw [← Option.some.inj hb, ← rg d g]) | exact (fun _ h => nomatch h)
  case test d t =>
    refine .det hf hb ⟨_, .test⟩ fun m' hx sb => ?_
    cases hx; refine hk _ rfl sb ?_; dsimp only [vDo]
    exact ⟨h.at_.same rfl rfl, h.xmm, fun b hb => by rw [← Option.some.inj hb, ← rg d g.1, ← rg t g.2]; rfl, fun b hb => by rw [← Option.some.inj hb]; rfl⟩
  case aluImm op d w =>
    by_cases ho : op = .cmp
    · subst ho
      refine .det hf hb ⟨_, .cmpImm⟩ fun m' hx sb => ?_
      cases hx with
      | aluImm h => exact absurd rfl h
      | cmpImm =>
        refine hk _ rfl sb ?_; dsimp only [vDo]
        exact ⟨h.at_.same rfl rfl, h.xmm, fun b hb => by rw [← Option.some.inj hb, ← rg d g]; rfl, fun b hb => by rw [← Option.some.inj hb, ← rg d g]; rfl⟩
    · refine .det hf hb ⟨_, .aluImm ho⟩ fun m' hx sb => ?_
      cases hx with
      | cmpImm => exact absurd rfl ho
      | aluImm =>
        refine hk _ rfl sb ?_
        have := VAt.reg (w := (op.val (s.R d) w)) (z := some (op.val (s.R d) w == 0)) (c := none) h g (m' := { m with rip := m.rip + len, reg := upd m.reg d (op.val (m.reg d) w) }.setFlags (Alu.flags op (m.reg d) w))
          (congrArg (upd m.reg d) (by rw [rg d g])) rfl rfl (fun b hb => by rw [← Option.some.inj hb, ← rg d g]; exact flagz ho) (fun _ h => nomatch h)
        cases op <;> first | exact this | exact absurd rfl ho
  case alu op d t =>
    by_cases ho : op = .cmp
    · subst ho
      refine .det hf hb ⟨_, .cmp⟩ fun m' hx sb => ?_
      cases hx with
      | alu h => exact absurd rfl h
      | cmp =>
        refine hk _ rfl sb ?_; dsimp only [vDo]
        exact ⟨h.at_.same rfl rfl, h.xmm, fun b hb => by rw [← Option.some.inj hb, ← rg d g.1, ← rg t g.2]; rfl, fun b hb => by rw [← Option.some.inj hb, ← rg d g.1, ← rg t g.2]; rfl⟩
    · refine .det hf hb ⟨_, .alu ho⟩ fun m' hx sb => ?_
      cases hx with
      | cmp => exact absurd rfl ho
      | alu =>
        refine hk _ rfl sb ?_
        have := VAt.reg (w := (op.val (s.R d) (s.R t))) (z := some (op.val (s.R d) (s.R t) == 0)) (c := none) h g.1 (m' := { m with rip := m.rip + len, reg := upd m.reg d (op.val (m.reg d) (m.reg t)) }.setFlags (Alu.flags op (m.reg d) (m.reg t)))
          (congrArg (upd m.reg d) (by rw [rg d g.1, rg t g.2])) rfl rfl (fun b hb => by rw [← Option.some.inj hb, ← rg d g.1, ← rg t g.2]; exact flagz ho) (fun _ h => nomatch h)
        cases op <;> first | exact this | exact absurd rfl ho
  case loadZ w d b off =>
    have n' := n (s.R b + off, w) (by simp [vNeed])
    refine .det hf hb ⟨_, .loadZ⟩ fun m' hx sb => ?_
    cases hx; refine hk _ rfl sb ?_; dsimp only [vDo]
    refine VAt.reg h g.1 ?_ ?_ ?_ ?_ ?_ <;> first | exact (congrArg (upd m.reg d) (by rw [rg b g.2]; exact h.rdZ n')) | rfl | exact h.z | exact h.c
  case sse i =>
    refine .sse ⟨hb, hf⟩ ?_
    cases i <;> simp only [vGood, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.false_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at g
    case movaps d t => refine hk _ rfl rfl ?_; dsimp only [vDo]; refine VAt.xm h ?_ ?_ ?_ ?_ ?_ <;> first | exact (congrArg (updV m.xmm d) (by rw [h.xmm])) | rfl
    case vv o d t => refine hk _ rfl rfl ?_; dsimp only [vDo]; refine VAt.xm h ?_ ?_ ?_ ?_ ?_ <;> first | exact (congrArg (updV m.xmm d) (by rw [h.xmm])) | rfl
    case vsh o d w => refine hk _ rfl rfl ?_; dsimp only [vDo]; refine VAt.xm h ?_ ?_ ?_ ?_ ?_ <;> first | exact (congrArg (updV m.xmm d) (by rw [h.xmm])) | rfl
    case pinsrd d r => refine hk _ rfl rfl ?_; dsimp only [vDo]; refine VAt.xm h ?_ ?_ ?_ ?_ ?_ <;> first | exact (congrArg (updV m.xmm d) (by rw [h.xmm, rg r g])) | rfl
    case bswap r => refine hk _ rfl rfl ?_; dsimp only [vDo]; refine VAt.reg h g ?_ ?_ ?_ ?_ ?_ <;> first | exact (congrArg (upd m.reg _) (by rw [rg r g])) | rfl | exact h.z | exact h.c
    case inc32 r => refine hk _ rfl rfl ?_; dsimp only [vDo]; refine VAt.reg h g ?_ ?_ ?_ ?_ ?_ <;> first | exact (congrArg (upd m.reg _) (by rw [rg r g])) | rfl | exact h.c | exact (fun _ h => nomatch h)
    case loadV d b off =>
      by_cases b4 : b = 4
      · subst b4
        have g : off.toNat % 16 = 0 ∧ off.toNat / 8 + 1 < fr := by simpa using g
        have h1 := h.frameRd hc (k := off.toNat / 8) (by omega)
        have h2 := h.frameRd hc (k := off.toNat / 8 + 1) (by omega)
        have e : UInt64.ofNat (8 * (off.toNat / 8)) = off := by rw [show 8 * (off.toNat / 8) = off.toNat by omega]; exact UInt64.ofNat_toNat ..
        rw [e] at h1
        rw [show 8 * (off.toNat / 8 + 1) = 8 * (off.toNat / 8) + 8 by omega, UInt64.ofNat_add, e, ← UInt64.add_assoc] at h2
        refine hk _ rfl rfl ?_; dsimp only [vDo]; refine VAt.xm h ?_ ?_ ?_ ?_ ?_ <;> first | rfl | exact congrArg (updV m.xmm d) (by rw [ite_eq_left rfl, ← h1, ← h2]; rfl)
      · have n' := n (s.R b + off, 16) (by simp [vNeed, b4])
        refine hk _ rfl rfl ?_; dsimp only [vDo]; refine VAt.xm h ?_ ?_ ?_ ?_ ?_ <;> first | rfl | exact congrArg (updV m.xmm d) (by rw [ite_eq_right b4, rg b b4]; exact h.rd128 n')
    case storeV b off t =>
      by_cases b4 : b = 4
      · subst b4
        have g : off.toNat % 16 = 0 ∧ off.toNat / 8 + 1 < fr := by simpa using g
        have e : UInt64.ofNat (8 * (off.toNat / 8)) = off := by rw [show 8 * (off.toNat / 8) = off.toNat by omega]; exact UInt64.ofNat_toNat ..
        have e2 : UInt64.ofNat (8 * (off.toNat / 8 + 1)) = off + 8 := by
          rw [show 8 * (off.toNat / 8 + 1) = 8 * (off.toNat / 8) + 8 by omega, UInt64.ofNat_add, e]; rfl
        have h1 := h.set hc (k := off.toNat / 8) (by omega) (v := (s.V t).lo) (m' := { m with mem := write64 m.mem (m.reg 4 + off) (s.V t).lo }) rfl (by rw [e]) rfl rfl rfl
        have h2 := h1.set hc (k := off.toNat / 8 + 1) (by omega) (v := (s.V t).hi) (m' := (FI.storeV 4 off t).exec (m.rip + len) m) rfl
          (by show write64 (write64 _ _ _) _ _ = write64 (write64 _ _ _) (m.reg 4 + _) _; rw [e2, ← UInt64.add_assoc, h.xmm]) rfl rfl rfl
        exact hk _ rfl rfl h2
      · have n' := n (s.R b + off, 16) (by simp [vNeed, b4])
        obtain ⟨n1, n2⟩ := off16 n'
        refine hk _ rfl rfl ?_
        have := h.wr hc (M' := write128 s.M (s.R b + off) (s.V t)) (m' := (FI.storeV b off t).exec (m.rip + len) m) rfl
          (fun x hx => by
            show write64 (write64 m.mem (m.reg b + off) (m.xmm t).lo) (m.reg b + off + 8) (m.xmm t).hi x = _
            rw [rg b b4, write64_two, write64_two, writeN_in _ n2 hx, writeN_in _ n1 hx])
          (fun x hx => by
            show write64 (write64 m.mem (m.reg b + off) (m.xmm t).lo) (m.reg b + off + 8) (m.xmm t).hi x = write64 (write64 _ _ _) _ _ x
            rw [rg b b4, h.xmm]
            exact writeN_eq _ _ _ (writeN_eq _ _ _ (h.at_.oth x hx))) rfl rfl rfl
        simpa only [vDo, ite_eq_right b4] using this
    case loadBX d b i =>
      have n' := n (s.R b + s.R i, 1) (by simp [vNeed]) 0 Nat.one_pos
      rw [show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero] at n'
      refine hk _ rfl rfl ?_; dsimp only [vDo]; refine VAt.reg h g.1.1 ?_ ?_ ?_ ?_ ?_ <;> first | exact (congrArg (upd m.reg _) (by rw [rg b g.1.2, rg i g.2]; exact congrArg _ (h.at_.oth _ n'))) | rfl | exact h.z | exact h.c
    case storeBX b i t =>
      have n' := n (s.R b + s.R i, 1) (by simp [vNeed])
      exact hk _ rfl rfl (h.wr hc (M' := writeN s.M (s.R b + s.R i) (s.R t) 1) rfl
        (fun x hx => by show writeN _ (m.reg b + m.reg i) _ 1 x = _; rw [rg b g.1.2, rg i g.2]; exact writeN_in _ n' hx)
        (fun x hx => by show writeN _ (m.reg b + m.reg i) (m.reg t) 1 x = _; rw [rg b g.1.2, rg i g.2, rg t g.1.1]; exact writeN_eq _ _ _ (h.at_.oth x hx)) rfl rfl rfl)

/-- A piece of a template: `is`, from offset `o` on, `k` bytes. -/
theorem v_line (hc : 8 * cap ≤ sp.toNat) {is : List Instr} : ∀ {l rest : List UInt8} {s : VS} {m : X}, Dec l is → is.all (vGood fr) = true → base ≤ m.rip →
    code.drop (m.rip - base) = l ++ rest → (∀ q ∈ vNeeds is s, ∀ k : Nat, k < q.2 → Off sp cap (q.1 + k.toUInt64).toNat) → VAt sp cap fr st s m →
    (∀ m', m'.rip = m.rip + l.length → m'.sb = m.sb → VAt sp cap fr st (vDos is s) m' → ReachesK κ code base P m' L) → ReachesK κ code base P m L := by
  induction is with
  | nil => intro l rest s m hd _ _ _ _ h hk; cases hd; exact hk m rfl rfl h
  | cons i is ih =>
    intro l rest s m hd hg hb hdr hn h hk
    cases hd with
    | cons n hle hf hd =>
      rw [List.all_cons, Bool.and_eq_true] at hg
      have e : l = l.take n ++ l.drop n := (List.take_append_drop ..).symm
      have tl : (l.take n).length = n := by rw [List.length_take]; omega
      refine v_step hc (i := i) (len := n) (by rw [hdr, e, List.append_assoc]; exact hf _ _) hb hg.1
        (fun q hq => hn q (by simp only [vNeeds, List.mem_append]; exact .inl hq)) h fun m1 r1 s1 h1 => ?_
      refine ih hd hg.2 (by omega) (rest := rest) ?_ (fun q hq => hn q (by simp only [vNeeds, List.mem_append]; exact .inr hq)) h1 fun m' r' s' h' => hk m' ?_ (s'.trans s1) h'
      · rw [e, List.append_assoc] at hdr
        have := drop_at hb hdr
        rwa [tl, ← r1] at this
      · rw [r', r1, List.length_drop]; omega

/-- At `o` in the template `T`, the bases `b`, no call made since `L`. -/
structure VIn (sp : UInt64) (cap fr : Nat) (st : List UInt64) (b : Bases) (r : Nat) (s : VS) (m : X) : Prop where
  rip : m.rip = r
  sb : m.sb = b
  v : VAt sp cap fr st s m

theorem v_piece {T rest l : List UInt8} {a o e : Nat} {b : Bases} {s : VS} {m : X} {is : List Instr} (hdr : code.drop (a - base) = T ++ rest) (hb : base ≤ a) (hc : 8 * cap ≤ sp.toNat)
    (h : VIn sp cap fr st b (a + o) s m) (ho : o ≤ T.length) (hT : T.drop o = l ++ T.drop e) (he : o + l.length = e) (hd : Dec l is) (hg : is.all (vGood fr) = true)
    (hn : ∀ q ∈ vNeeds is s, ∀ k : Nat, k < q.2 → Off sp cap (q.1 + k.toUInt64).toNat)
    (hk : ∀ m', VIn sp cap fr st b (a + e) (vDos is s) m' → ReachesK κ code base P m' L) : ReachesK κ code base P m L := by
  obtain ⟨r, hs, h⟩ := h
  subst he
  refine v_line hc hd hg (by omega) (rest := T.drop (o + l.length) ++ rest) ?_ hn h fun m' r' s' h' => hk m' ⟨by omega, s'.trans hs, h'⟩
  rw [r, show a + o - base = (a - base) + o by omega, ← List.drop_drop, hdr, List.drop_append_of_le_length ho, hT, List.append_assoc]

theorem VAt.rip (h : VAt sp cap fr st s m) (n : Nat) : VAt sp cap fr st s { m with rip := n } := ⟨h.at_.same rfl rfl, h.xmm, h.z, h.c⟩

/-- A conditional jump at `o`. -/
theorem v_jcc {T rest : List UInt8} {a o n : Nat} {b : Bases} {s : VS} {m : X} {cc : Cc} {t : Int} (hdr : code.drop (a - base) = T ++ rest) (hb : base ≤ a)
    (h : VIn sp cap fr st b (a + o) s m) (ho : o ≤ T.length) (hf : fetch (a + o) (T.drop o ++ rest) = some (.jcc cc t, n)) {v : Bool} (hv : cc.holds m = v)
    (ht : v = true → ∀ m', VIn sp cap fr st b t.toNat s m' → ReachesK κ code base P m' L)
    (hn : v = false → ∀ m', VIn sp cap fr st b (a + (o + n)) s m' → ReachesK κ code base P m' L) : ReachesK κ code base P m L := by
  obtain ⟨r, hs, h⟩ := h
  refine .det (len := n) (i := .jcc cc t) (by rw [r, show a + o - base = (a - base) + o by omega, ← List.drop_drop, hdr, List.drop_append_of_le_length ho]; exact hf) (by omega)
    ⟨_, .jcc⟩ fun m' hx sb => ?_
  cases hx
  cases v with
  | true => exact ht rfl _ ⟨by show ite _ _ _ = _; rw [ite_eq_left hv], hs, h.rip _⟩
  | false => exact hn rfl _ ⟨by show ite _ _ _ = _; rw [ite_eq_right (by rw [hv]; decide)]; omega, hs, h.rip _⟩

theorem v_jmp {T rest : List UInt8} {a o n : Nat} {b : Bases} {s : VS} {m : X} {t : Int} (hdr : code.drop (a - base) = T ++ rest) (hb : base ≤ a)
    (h : VIn sp cap fr st b (a + o) s m) (ho : o ≤ T.length) (hf : fetch (a + o) (T.drop o ++ rest) = some (.jmp t, n))
    (hk : ∀ m', VIn sp cap fr st b t.toNat s m' → ReachesK κ code base P m' L) : ReachesK κ code base P m L := by
  obtain ⟨r, hs, h⟩ := h
  refine .det (len := n) (i := .jmp t) (by rw [r, show a + o - base = (a - base) + o by omega, ← List.drop_drop, hdr, List.drop_append_of_le_length ho]; exact hf) (by omega)
    ⟨_, .jmp⟩ fun m' hx sb => ?_
  cases hx
  exact hk _ ⟨rfl, hs, h.rip _⟩

theorem VAt.ne (h : VAt sp cap fr st s m) {v : Bool} (hz : s.z = some v) : Cc.ne.holds m = !v := by show (!m.zf) = _; rw [h.z v hz]
theorem VAt.e (h : VAt sp cap fr st s m) {v : Bool} (hz : s.z = some v) : Cc.e.holds m = v := h.z v hz
theorem VAt.lt (h : VAt sp cap fr st s m) {v : Bool} (hz : s.c = some v) : Cc.b.holds m = v := h.c v hz

/-! ## The frame -/

theorem Words.of_get {M : Nat → UInt8} {sp : UInt64} : ∀ {ws : List UInt64}, 8 * ws.length ≤ sp.toNat →
    (∀ k w, ws[k]? = some w → read64 M (sp - UInt64.ofNat (8 * ws.length) + UInt64.ofNat (8 * k)) = w) → Words M sp ws
  | [], _, _ => trivial
  | x :: ws, hl, h => by
    simp only [List.length_cons] at hl h
    have := toNat_lt64 sp
    refine ⟨by have := h 0 x rfl; rwa [show UInt64.ofNat (8 * 0) = 0 from rfl, UInt64.add_zero] at this, Words.of_get (by omega) fun k w hk => ?_⟩
    have := h (k + 1) w (by simpa using hk)
    rwa [show sp - UInt64.ofNat (8 * (ws.length + 1)) + UInt64.ofNat (8 * (k + 1)) = sp - UInt64.ofNat (8 * ws.length) + UInt64.ofNat (8 * k) by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_add, down_toNat (by omega), down_toNat (by omega), UInt64.toNat_ofNat', UInt64.toNat_ofNat']
      omega] at this

theorem Words.append {M : Nat → UInt8} {sp : UInt64} : ∀ {xs ys : List UInt64}, 8 * (xs ++ ys).length ≤ sp.toNat → Words M sp ys →
    (∀ k w, xs[k]? = some w → read64 M (sp - UInt64.ofNat (8 * (xs ++ ys).length) + UInt64.ofNat (8 * k)) = w) → Words M sp (xs ++ ys)
  | [], _, _, hy, _ => hy
  | x :: xs, ys, hl, hy, h => by
    simp only [List.cons_append, List.length_cons] at hl h
    have := toNat_lt64 sp
    refine ⟨by have := h 0 x rfl; rwa [show UInt64.ofNat (8 * 0) = 0 from rfl, UInt64.add_zero] at this, Words.append (by omega) hy fun k w hk => ?_⟩
    have := h (k + 1) w (by simpa using hk)
    rwa [show sp - UInt64.ofNat (8 * ((xs ++ ys).length + 1)) + UInt64.ofNat (8 * (k + 1)) = sp - UInt64.ofNat (8 * (xs ++ ys).length) + UInt64.ofNat (8 * k) by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_add, down_toNat (by omega), down_toNat (by omega), UInt64.toNat_ofNat', UInt64.toNat_ofNat']
      omega] at this

theorem frame_length {F : Nat → UInt64} : (frame fr F st).length = fr + st.length := by unfold frame; simp

/-- `sub rsp, 8 * fr`: the frame's words whatever they are. -/
theorem v_open {R : Nat → UInt64} {M : Nat → UInt8} {n : Nat} {w : UInt64} (hc : 8 * cap ≤ sp.toNat) (hl : fr + st.length ≤ cap) (hw : w = UInt64.ofNat (8 * fr))
    (hf : fetch m.rip (code.drop (m.rip - base)) = some (.aluImm .sub 4 w, n)) (hb : base ≤ m.rip) (h : SAt sp M cap (R, st) m)
    (hk : ∀ F m', VIn sp cap fr st m.sb (m.rip + n) { R := R, V := m.xmm, F := F, M := M } m' → ReachesK κ code base P m' L) : ReachesK κ code base P m L := by
  refine .det hf hb ⟨_, .aluImm (by decide)⟩ fun m' hx sb => ?_
  cases hx with
  | aluImm _ =>
    refine hk (fun k => read64 m.mem (sp - UInt64.ofNat (8 * (fr + st.length)) + UInt64.ofNat (8 * k))) _ ⟨rfl, sb, ⟨⟨fun p hp => (upd_ne hp _).trans (h.regs p hp), ?_, ?_, ?_, h.oth⟩, rfl, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩⟩
    · show upd m.reg 4 (m.reg 4 - w) 4 = _
      have := h.rsp
      dsimp only at this
      rw [upd_eq, this, sub_sub', hw, frame_length, ← UInt64.ofNat_add]; congr 2; omega
    · refine Words.append (by have := frame_length (fr := fr) (F := fun k => read64 m.mem (sp - UInt64.ofNat (8 * (fr + st.length)) + UInt64.ofNat (8 * k))) (st := st); unfold frame at this; rw [this]; omega) h.words fun k w hk => ?_
      obtain ⟨hk1, hk2⟩ := List.getElem?_eq_some_iff.mp hk
      rw [← hk2]
      simp only [List.length_append, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      rfl
    · show (frame fr _ st).length ≤ cap; rw [frame_length]; exact hl

/-- `add rsp, 8 * fr`. -/
theorem v_close {n : Nat} {w : UInt64} (hc : 8 * cap ≤ sp.toNat) (hw : w = UInt64.ofNat (8 * fr))
    (hf : fetch m.rip (code.drop (m.rip - base)) = some (.aluImm .add 4 w, n)) (hb : base ≤ m.rip) (h : VAt sp cap fr st s m)
    (hk : ∀ m', m'.rip = m.rip + n → m'.sb = m.sb → m'.xmm = s.V → SAt sp s.M cap (s.R, st) m' → ReachesK κ code base P m' L) : ReachesK κ code base P m L := by
  refine .det hf hb ⟨_, .aluImm (by decide)⟩ fun m' hx sb => ?_
  have hl := h.at_.len
  dsimp only at hl
  rw [frame_length] at hl
  cases hx with
  | aluImm _ =>
    refine hk _ rfl sb h.xmm ⟨fun p hp => (upd_ne hp _).trans (h.at_.regs p hp), ?_, ?_, by dsimp only; omega, h.at_.oth⟩
    · show upd m.reg 4 (m.reg 4 + w) 4 = _
      rw [upd_eq, h.frameAddr, frame_length, hw, show 8 * (fr + st.length) = 8 * st.length + 8 * fr by omega, UInt64.ofNat_add, ← sub_sub']
      exact UInt64.sub_add_cancel _ _
    · exact Words.drop (xs := (List.range fr).map s.F) h.at_.words

end
end Mvmproof
