import Mvmproof.Proofs.CollRoot
import Mvmproof.Proofs.CollEx

/-!
# A root and the loop, used

The spaces are a running CLI's, as in `CollEx.lean`.  A root holds a cons; its CAR is a vector with two elements, the cons again and a string.  One of the string's words
looks like a pointer to the cons.  `scan_word` is called for the root and goes back to the loop's beginning.
-/
namespace Mvmproof.Gcp.Ex2
open Mvmproof Mvmproof.Gcp
attribute [local instance] Ex.gca Ex.hosted
open Mvmproof.Gcp.Ex (G sp ok)

def B : Nat := 0x1fe5581
def A : Nat := 0x1fe656b
/-- The two routines, where they are in the image; what is between them is left out. -/
def code : List UInt8 := loopB ++ (List.replicate 3673 0 ++ scanB)

/-- The cons at 0x2000001000, the vector at 0x2000001010, the string at 0x2000001030; their marks. -/
def ws : List (Nat × Nat) := [(0x10000E00, 0x2000000400), (0x10000E18, 0x2071071000), (0x10000F98, 0xFE4000), (0x10000DA8, 0x7B4655C30000), (0x10000048, 0x2038000000), (0x10000060, 0x2000001001),
  (0x2000001000, 0x2000001019), (0x2000001008, 0x200002C951),
  (0x2000001010, 0x232), (0x2000001018, 0), (0x2000001020, 0x2000001001), (0x2000001028, 0x2000001039),
  (0x2000001030, 0x231), (0x2000001038, 0), (0x2000001040, 0x2000001001), (0x2000001048, 7),
  (0x2071071018, 0xB), (0x2072055018, 1)]
def M (a : Nat) : UInt8 := match ws.find? fun p => p.1 ≤ a ∧ a < p.1 + 8 with
  | some p => UInt8.ofNat (p.2 / 256 ^ (a - p.1))
  | none => 0

/-- The registers: the root's address, from-space, the loop at the first copy, the end of the copies, no old space. -/
def R (p : Nat) : UInt64 := if p = 0 then 0x10000060 else if p = 1 then 0x2038000000 else if p = 3 then 0x2000000400 else if p = 10 then 0x2038000000 else if p = 13 then 0x2038000000 else 0
def m : X where
  rip := A
  reg p := if p = 4 then sp - 8 else R p
  zf := false
  sf := false
  cf := false
  of := false
  mem := fun a => if 0x7FFC736FBFF8 ≤ a ∧ a < 0x7FFC736FC000 then UInt8.ofNat (B / 256 ^ (a - 0x7FFC736FBFF8)) else M a

theorem nz {a : Nat} (h : M a ≠ 0) : ∃ p ∈ ws, p.1 ≤ a ∧ a < p.1 + 8 := by
  unfold M at h
  split at h
  · rename_i p e
    exact ⟨p, List.mem_of_find?_eq_some e, of_decide_eq_true (List.find?_some (p := fun p : Nat × Nat => decide (p.1 ≤ a ∧ a < p.1 + 8)) e)⟩
  · exact absurd rfl h
theorem nzb {a j : Nat} (h : (M a).toNat.testBit j = true) : ∃ p ∈ ws, p.1 ≤ a ∧ a < p.1 + 8 := nz fun e => by
  rw [e] at h; revert h; show Nat.testBit 0 j = true → False; simp

theorem at_ : G.At M where
  bm := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  gate := .inl (by decide +kernel)
  gsw := by simp only [Geo.H, Bm.In, Bm.len]; decide +kernel
  ts := by decide +kernel
  rgn := by simp only [Geo.H, Bm.In, Bm.len]; decide +kernel
  ar := by decide +kernel
  arw := by simp only [Geo.H, Bm.In, Bm.len]; decide +kernel

theorem stk : G.Stk M sp 8 where
  fit := by decide +kernel
  heap := Ex.stk.heap
  bm := Ex.stk.bm
  low := Ex.stk.low
  rgn := by simp only [Off]; decide +kernel
  arw := by simp only [Off]; decide +kernel
  gsw := by simp only [Off]; decide +kernel

theorem len : loopB.length = 401 := by decide +kernel
theorem tabS : RtAt code B A scanT :=
  ⟨by decide, ⟨[], by
    rw [show A - B = loopB.length + 3673 by rw [len]; rfl, ← List.drop_drop]
    unfold code
    rw [List.drop_left, List.drop_left' (List.length_replicate ..), List.append_nil]; decide +kernel⟩, scan_ok, by decide +kernel, fun u _ h => by unfold gcA A at h; simp only [Ex.gca] at h; omega⟩
theorem tabL : RtAt code B B loopT :=
  ⟨Nat.le_refl _, ⟨_, by rw [Nat.sub_self, List.drop_zero, show loopT.bytes = loopB by decide +kernel]; rfl⟩, loop_ok, by decide +kernel, fun u _ h => by unfold gcA B at h; simp only [Ex.gca] at h; omega⟩

theorem cpx : Cpx code B A G sp 8 M R := ⟨tabS.c rfl, ok, at_, stk, rfl, rfl, rfl, rfl⟩

theorem pt : Pt A sp 8 (0, 0, m.xmm, fun p => m.reg (p + 15)) 0 M R [UInt64.ofNat (B + 0)] m where
  rip := rfl
  stk := ⟨fun _ _ => rfl, rfl, ⟨by decide +kernel, trivial⟩, by decide, fun a h => by
    have : sp.toNat = 0x7FFC736FC000 := rfl
    exact ite_eq_right (by omega)⟩
  reg p _ h4 := by show (if p = 4 then _ else _) = _; rw [ite_eq_right h4]
  sg := rfl
  kb h := Bool.noConfusion h

/-- The three objects are all. -/
theorem sta {x : Nat} {k : Bool} (h : Sta G M x k) : (x = 0x2000001000 ∧ k = true) ∨ (x = 0x2000001010 ∧ k = false) ∨ (x = 0x2000001030 ∧ k = false) := by
  have src : 0x2000000400 ≤ x ∧ x < 0x2038000000 := by
    have := h.src; unfold Geo.F at this; simp only [G] at this; omega
  have al := h.al
  have s : (M (0x2071071000 + (x - 0x2000000400) / 16 / 8)).toNat.testBit ((x - 0x2000000400) / 16 % 8) = true := h.start
  have e : 0x2071071018 ≤ 0x2071071000 + (x - 0x2000000400) / 16 / 8 ∧ 0x2071071000 + (x - 0x2000000400) / 16 / 8 < 0x2071071020 := by
    obtain ⟨p, hp, q⟩ := nzb s
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at q <;> omega
  have t : ∀ j, j < 8 → ∀ b, b < 8 → (M (0x2071071018 + j)).toNat.testBit b = true → j = 0 ∧ (b = 0 ∨ b = 1 ∨ b = 3) := by decide +kernel
  have := t ((x - 0x2000000400) / 16 / 8 - 0x18) (by omega) ((x - 0x2000000400) / 16 % 8) (by omega) (by rw [show 0x2071071018 + ((x - 0x2000000400) / 16 / 8 - 0x18) = 0x2071071000 + (x - 0x2000000400) / 16 / 8 by omega]; exact s)
  have hx : x = 0x2000001000 ∨ x = 0x2000001010 ∨ x = 0x2000001030 := by omega
  have hk := h.kind
  rcases hx with rfl | rfl | rfl
  · exact .inl ⟨rfl, hk.symm.trans (by decide +kernel)⟩
  · exact .inr (.inl ⟨rfl, hk.symm.trans (by decide +kernel)⟩)
  · exact .inr (.inr ⟨rfl, hk.symm.trans (by decide +kernel)⟩)

theorem z1 : szs M 0x2000001000 true = 16 := by decide +kernel
theorem z2 : szs M 0x2000001010 false = 32 := by decide +kernel
theorem z3 : szs M 0x2000001030 false = 32 := by decide +kernel

theorem wf0 : Wf0 G M 0x2000001050 where
  obj x k h := by
    rcases sta h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [z1]; exact ⟨by decide, .inl ⟨by decide, by decide⟩⟩
    · rw [z2]; exact ⟨by decide, .inl ⟨by decide, by decide⟩⟩
    · rw [z3]; exact ⟨by decide, .inl ⟨by decide, by decide⟩⟩
  dj x k y j h h' ne := by
    rcases sta h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases sta h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [z1, z2, z3] <;> omega
  fw x k h e := by
    rcases sta h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd e (by decide +kernel)
  clr k z h1 h2 := by
    simp only [G] at h1 h2
    cases e : bitAt M (G.base k) G.pb z with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨p, hp, q⟩ := nzb (show (M (G.base k + (z - 0x2000000400) / 16 / 8)).toNat.testBit ((z - 0x2000000400) / 16 % 8) = true from e)
      have hb : G.base k = 0x2071071000 ∨ G.base k = 0x2072055000 := by cases k; exact .inl rfl; exact .inr rfl
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at q <;> omega
  hi := by decide
  room := by decide
  lt := by decide
theorem wf : Wf G M 0x2000001050 := wf0.wf (by decide) fun _ _ => trivial

theorem rot : Rot G M sp 0x10000060 where
  lt := by decide
  heap := by simp only [Geo.H, Bm.In, Bm.len]; decide +kernel
  off i hi := ⟨(by simp only [Off]; decide +kernel : ∀ i, i < 8 → Off sp 8 (0x10000060 + i)) i hi, id⟩
  fr _ _ _ _ _ := id
  own := by
    have r1 : rgn M = 0x10000040 := by decide +kernel
    have r2 : arW M = 0x7B4655C43080 := by decide +kernel
    intro i hi q
    unfold Own at q
    rw [r1, r2] at q
    rcases q with ⟨w, hw, q⟩ | ⟨j, hj, q⟩ | ⟨j, hj, q⟩ | ⟨j, hj, q⟩
    · simp only [lowOwn, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at q <;> omega
    · revert i j; decide +kernel
    · revert i j; decide +kernel
    · revert i j; decide +kernel

/-- **The graph has been copied**: the root points to a cons in the new space, whose CAR is a vector, whose elements are that cons and a string; the word in the string that looks like
a pointer is as it was. -/
theorem run : Reaches code B (fun m' => m'.rip = B + 401 ∧ ∃ q1 q2 q3 : Nat, (0x2038000000 ≤ q1 ∧ 0x2038000000 ≤ q2 ∧ 0x2038000000 ≤ q3) ∧
    read64 m'.mem 0x10000060 = UInt64.ofNat (q1 + 1) ∧
    read64 m'.mem (UInt64.ofNat q1) = UInt64.ofNat (q2 + 9) ∧ read64 m'.mem (UInt64.ofNat (q1 + 8)) = 0x200002C951 ∧
    read64 m'.mem (UInt64.ofNat q2) = 0x232 ∧ read64 m'.mem (UInt64.ofNat (q2 + 16)) = UInt64.ofNat (q1 + 1) ∧ read64 m'.mem (UInt64.ofNat (q2 + 24)) = UInt64.ofNat (q3 + 9) ∧
    read64 m'.mem (UInt64.ofNat q3) = 0x231 ∧ read64 m'.mem (UInt64.ofNat (q3 + 16)) = 0x2000001001 ∧ read64 m'.mem (UInt64.ofNat (q3 + 24)) = 7) m := by
  refine (root_ok cpx wf (Inv.init ok) (c := 0x10000060) rfl rfl rot (fun _ _ _ => trivial) rfl pt).reaches.trans fun m1 ⟨L1, p1, M1, R1, I1, _, s1, u1, _, x1, k1, e13, _, _, H1⟩ => ?_
  refine (sw_ret (B := B) (pc := 0) tabS (.mk (by decide)) (by decide) rfl H1).reaches.trans fun m2 H2 => ?_
  have hl : Lpx code B A B G sp M1 R1 G.ts p1 := ⟨x1, tabL, rfl, by decide, (k1 10 (by decide)).trans rfl, e13, Nat.le_refl _, I1.pte wf ok, by decide⟩
  refine (lp_ok wf rfl _ (Nat.le_refl _) hl I1 (Cur.init I1) I1.lay.le.1 H2).reaches.mono fun m3 ⟨L2, S2, p2, M2, R2, I2, C2, a2, _, _, _, _, H3⟩ => ⟨H3.rip, ?_⟩
  -- the machine's memory
  have rd : ∀ a : Nat, a + 8 ≤ 0x7FFC736F0000 → read64 m3.mem (UInt64.ofNat a) = read64 M2 (UInt64.ofNat a) := fun a ha =>
    rd_agree (by omega) fun b h1 h2 => H3.stk.oth b (.inl (by have : sp.toNat = 0x7FFC736FC000 := rfl; omega))
  have rt : read64 M2 (UInt64.ofNat 0x10000060) = read64 M1 (UInt64.ofNat 0x10000060) := rd_agree (by decide) fun b h1 h2 => by
    have := rot.heap (b - 0x10000060) (by omega); rw [show 0x10000060 + (b - 0x10000060) = b by omega] at this
    exact a2 b (by omega) this.1 this.2
  have s1 := s1.mono (L' := [] ++ L1 ++ L2) fun o h => List.mem_append_left _ h
  rw [← rt] at s1
  generalize hL : [] ++ L1 ++ L2 = L at I2 C2 s1
  have pte := I2.pte wf ok
  have bd : ∀ o ∈ L, 0x2038000000 ≤ o.q ∧ o.q + o.n ≤ 0x206FFFFC00 := fun o h => by
    have := I2.lay.le.2 o h; have e1 : G.ts = 0x2038000000 := rfl; have e2 : G.te = 0x206FFFFC00 := rfl; omega
  -- the pointers
  have p1 : Isp G M 0x2000001001 0x2000001000 true := ⟨by decide +kernel, by decide +kernel, by decide, .inl ⟨by decide, by decide⟩, by decide +kernel, by decide +kernel⟩
  have p2 : Isp G M 0x2000001019 0x2000001010 false := ⟨by decide +kernel, by decide +kernel, by decide, .inl ⟨by decide, by decide⟩, by decide +kernel, by decide +kernel⟩
  have p3 : Isp G M 0x2000001039 0x2000001030 false := ⟨by decide +kernel, by decide +kernel, by decide, .inl ⟨by decide, by decide⟩, by decide +kernel, by decide +kernel⟩
  have no : ∀ w : UInt64, ¬ w &&& 15 = 1 → ¬ w &&& 15 = 9 → ∀ x k, ¬ Isp G M w x k := fun w h1 h9 x k q => by cases k <;> first | exact h9 q.tag | exact h1 q.tag
  have nl : ∀ x k, ¬ Isp G M 0x200002C951 x k := fun x k q => by
    have e : x = 0x200002C950 := by have := congrArg UInt64.toNat q.adr; rw [on q.lt] at this; rw [← this]; decide +kernel
    have := q.start; subst e; exact absurd this (by decide +kernel)
  -- what is where
  obtain ⟨o1, h1, x1, k1, e1⟩ := s1.ptr (x := 0x2000001000) (k := true) (by rw [show read64 M (UInt64.ofNat 0x10000060) = 0x2000001001 by decide +kernel]; exact p1)
  have n1 : o1.n = 16 := by rw [(I2.src o1 h1).2, x1, k1]; exact z1
  have l1 : ¬ Lf M o1 := fun q => by have := q.1; rw [k1] at this; cases this
  have a0 := (I2.done C2 h1 (i := 0) (by omega)).2 l1
  have a1 := (I2.done C2 h1 (i := 1) (by omega)).2 l1
  rw [x1] at a0 a1
  rw [show read64 M (UInt64.ofNat (0x2000001000 + 8 * 0)) = 0x2000001019 by decide +kernel] at a0
  rw [show read64 M (UInt64.ofNat (0x2000001000 + 8 * 1)) = 0x200002C951 by decide +kernel] at a1
  obtain ⟨o2, h2, x2, k2, e2⟩ := a0.ptr p2
  have n2 : o2.n = 32 := by rw [(I2.src o2 h2).2, x2, k2]; exact z2
  have l2 : ¬ Lf M o2 := fun q => by have := q.2; rw [x2] at this; revert this; decide +kernel
  have b0 := (I2.done C2 h2 (i := 0) (by omega)).2 l2
  have b2 := (I2.done C2 h2 (i := 2) (by omega)).2 l2
  have b3 := (I2.done C2 h2 (i := 3) (by omega)).2 l2
  rw [x2] at b0 b2 b3
  rw [show read64 M (UInt64.ofNat (0x2000001010 + 8 * 0)) = 0x232 by decide +kernel] at b0
  rw [show read64 M (UInt64.ofNat (0x2000001010 + 8 * 2)) = 0x2000001001 by decide +kernel] at b2
  rw [show read64 M (UInt64.ofNat (0x2000001010 + 8 * 3)) = 0x2000001039 by decide +kernel] at b3
  obtain ⟨o1', h1', x1', -, e1'⟩ := b2.ptr p1
  cases I2.uni h1 h1' (x1.trans x1'.symm)
  obtain ⟨o3, h3, x3, k3, e3⟩ := b3.ptr p3
  have n3 : o3.n = 32 := by rw [(I2.src o3 h3).2, x3, k3]; exact z3
  have l3 : Lf M o3 := ⟨k3, by rw [x3]; decide +kernel⟩
  have c0 := (I2.done C2 h3 (i := 0) (by omega)).1 l3
  have c2 := (I2.done C2 h3 (i := 2) (by omega)).1 l3
  have c3 := (I2.done C2 h3 (i := 3) (by omega)).1 l3
  rw [x3] at c0 c2 c3
  have d1 := bd o1 h1; have d2 := bd o2 h2; have d3 := bd o3 h3
  refine ⟨o1.q, o2.q, o3.q, ⟨d1.1, d2.1, d3.1⟩, (rd _ (by decide)).trans e1, (rd _ (by omega)).trans e2, (rd _ (by omega)).trans (a1.non nl), (rd _ (by omega)).trans (b0.non (no _ (by decide) (by decide))),
    (rd _ (by omega)).trans e1', (rd _ (by omega)).trans e3, (rd _ (by omega)).trans (c0.trans ?_), (rd _ (by omega)).trans (c2.trans ?_), (rd _ (by omega)).trans (c3.trans ?_)⟩ <;> decide +kernel
end Mvmproof.Gcp.Ex2
