import Mvmproof.Proofs.CollRefillAll

/-!
# The two ways back, used

`refilled`: a thread that holds the runtime's lock wants 2 MB for a table; its slice of the lock arena has no room, and it is given 2.375 MB more.  `again`: a poll took the main thread's limit away, and it is put back.
-/
namespace Mvmproof.Gcp.Ex4
open Mvmproof Mvmproof.Gcp

@[reducible] def gca : Gca := ⟨0x1000010, false⟩
theorem hosted : @Hosted gca := @Hosted.mk gca rfl
attribute [local instance] gca hosted

/-- `cmp r, r14`, a jump over the call, the call; the collector's entry is 16 bytes from the start. -/
def code (r : Nat) : List UInt8 := eAlu 0x39 r 14 ++ eJccTo 12 (5 : Nat) ++ eCallTo 2 ++ [0x90, 0x90] ++ _root_.Mvmproof.enB
def base : Nat := 0x1000000

/-- Memory with these words. -/
def wm (l : List (Nat × Nat)) (a : Nat) : UInt8 := match l.find? fun p => p.1 ≤ a ∧ a < p.1 + 8 with
  | some p => UInt8.ofNat (p.2 / 256 ^ (a - p.1))
  | none => 0

/-- Checked one by one. -/
theorem fr {bp : UInt64} {l : List UInt64} (h : l.all (fun a => decide (Fre bp a 8)) = true) : ∀ a ∈ l, Fre bp a 8 := fun a ha => of_decide_eq_true (List.all_eq_true.mp h a ha)

theorem tab (r : Nat) (hr : r = 0 ∨ r = 12) : RtAt (code r) base gcA enT :=
  ⟨by decide +kernel, ⟨[], by rcases hr with rfl | rfl <;> decide +kernel⟩, enT_ok, by decide +kernel, fun u hu h => hu (by omega)⟩
theorem cmp (r : Nat) (hr : r = 0 ∨ r = 12) : CmpAt (code r) base (0x1000009 - 9) r 5 := ⟨by decide +kernel, [0xE8, 2, 0, 0, 0, 0x90, 0x90] ++ _root_.Mvmproof.enB, by rcases hr with rfl | rfl <;> decide +kernel⟩

/-! ## A slice that is full -/

/-- Where the image has these words.  The site; the thread's number (2: the first after the main one) and the word that names its block; the arena's words and the block. -/
def wf : List (Nat × Nat) := [(0x1000000, 0x0000058C0FF0394C), (0x10000DA8, 0x7B4655C00000), (0x7B4655C13050, 1), (0x7B4650000010, 2), (0x10000FF8, 1), (0x10000F10, 0x7B4655C1B840),
  (0x10000D98, 0x7B4655C1BC00), (0x7B4655C1BC00, 0x3000000000), (0x7B4655C1BC08, 0x3000200000), (0x7B4655C1BC10, 0x3010000000),
  (0x7B4655C1B840, 0x3000100000), (0x7B4655C1B848, 0x3000100000), (0x7B4655C1B850, 0x100000), (0x7B4655C1B870, 0x3000100000), (0x7B4655C1B878, 0x30001F0000)]
def mf : X where
  rip := 0x1000009
  reg p := if p = 0 then 0x30003E8010 else if p = 4 then 0x7FFC736FC0A8 else if p = 12 then 0x30001E8010 else if p = 14 then 0x30001F0000 else UInt64.ofNat p
  zf := false
  sf := false
  cf := false
  of := false
  gs := 0x7B4650000000
  mem := wm wf

theorem full : Full mf 0x7FFC736FC040 0x7B4655C1BC00 0x10000F10 0x7B4655C1B840 where
  ent := {
    rsp := by decide +kernel
    top := by decide +kernel
    rip := by decide +kernel
    idl := ⟨by decide +kernel, by decide +kernel, by decide +kernel, .inr (by decide +kernel), by decide +kernel⟩
    fre := fr (by decide +kernel) }
  r14 := by decide +kernel
  r12 := by decide +kernel
  rb0 := by decide +kernel
  one := by decide +kernel
  arw := by decide +kernel
  aw0 := by decide +kernel
  lo := by decide +kernel
  hi := by decide +kernel
  sz := by decide +kernel
  room := by decide +kernel
  fd := by decide +kernel
  fb := by decide +kernel
  fa := by decide +kernel
  ap := by decide +kernel
  ca := by decide +kernel
  cb := by decide +kernel

/-- **It goes on after the call**: 2 MB are wanted; the chunk is 2.375 MB, from the arena's frontier up. -/
theorem refilled : Reaches (code 0) base (fun m => m.rip = 0x100000E ∧ m.reg 12 = 0x3000200000 ∧ m.reg 0 = 0x3000400000 ∧ m.reg 14 = 0x300043A000 ∧ (∀ p, p ≠ 0 → p ≠ 12 → p ≠ 14 → m.reg p = mf.reg p) ∧
    read64 m.mem 0x7B4655C1BC08 = 0x3000460000 ∧ read64 m.mem 0x7B4655C1B840 = 0x3000200000) (called mf) := by
  have w : want mf.mem (bck mf) (mf.reg 0) (mf.reg 12) = 0x200000 := by decide +kernel
  have n : read64 mf.mem (0x7B4655C1BC00 + 8) = 0x3000200000 := by decide +kernel
  have k : kin mf = szR := by decide +kernel
  refine (refill_past (r := 0) (n := 5) full (tab 0 (.inl rfl)) k (.inl rfl) (by decide +kernel) (cmp 0 (.inl rfl)) (by decide +kernel)).mono fun m ⟨h, m1, H, hr, hm⟩ => ?_
  rw [w, n] at H
  rw [hr, hm]
  have r0 := H.r0; rw [ite_eq_left k] at r0
  exact ⟨h, H.r12, r0.trans (by decide +kernel), H.r14.trans (by decide +kernel), H.reg, H.af.trans (by decide +kernel), H.from_⟩

/-! ## A limit that was taken away -/

/-- The site, threads in use; region 0 is not named, and its block has the limit. -/
def wt : List (Nat × Nat) := [(0x1000000, 0x0000058C0FF4394D), (0x10000DA8, 0x7B4655C00000), (0x7B4655C13050, 1), (0x10000078, 0x2018000000)]
def mt : X where
  rip := 0x1000009
  reg p := if p = 4 then 0x7FFC736FC0A8 else if p = 12 then 0x2010000000 else if p = 14 then 0 else UInt64.ofNat p
  zf := false
  sf := false
  cf := false
  of := false
  mem := wm wt

theorem taken : Taken mt 0x7FFC736FC040 0x10000F08 0 where
  ent := {
    rsp := by decide +kernel
    top := by decide +kernel
    rip := by decide +kernel
    idl := ⟨by decide +kernel, by decide +kernel, by decide +kernel, .inl (by decide +kernel), by decide +kernel⟩
    fre := fr (by decide +kernel) }
  r14 := by decide +kernel
  fb := by decide +kernel
  lt := by decide +kernel
  cmp := by decide +kernel

/-- **It goes on after the call**, with the limit the block has. -/
theorem again : Reaches (code 12) base (fun m => m.rip = 0x100000E ∧ m.reg 14 = 0x2018000000 ∧ ∀ p, p ≠ 14 → m.reg p = mt.reg p) (called mt) :=
  (limit_past (r := 12) (n := 5) taken (tab 12 (.inr rfl)) (by decide +kernel) (by decide +kernel) (cmp 12 (.inr rfl)) (by decide +kernel) (by decide +kernel)).mono fun _ ⟨h, h14, hr, _⟩ => ⟨h, h14.trans (by decide +kernel), hr⟩
end Mvmproof.Gcp.Ex4
