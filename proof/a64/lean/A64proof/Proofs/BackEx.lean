import A64proof.Proofs.OutEx
import A64proof.Proofs.BackAll

/-!
# What the way back without a collection asks can be had

The threads of `WayEx.lean`, where the first one is out of the handshake's piece at the entry: with x25 0, not having waited; or having waited, with another x24.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoAm
open DemoSt (s1 readyS1)
attribute [local instance] Gcr.anyLoc

theorem bak : C.BakC := ⟨⟨⟨by decide, by decide, by decide +kernel, by decide, bak_dec⟩, by decide⟩, (coll.all C rfl rfl rfl).2.2.1.f⟩
theorem i4 : @Rcx.I4 ⟨L.wS 0, L.wE 0, True⟩ C := @Rcx.I4.mk ⟨L.wS 0, L.wE 0, True⟩ C i1.loc i1.od (fun _ hj => i1.un 16 (by decide) _ hj) (fun _ hj => off_of inS (by decide +kernel) hj) (by unfold Ap; decide +kernel)

/-- The handshake's piece at the entry. -/
def K : Sf := { u := 3, code := code, base := 0x400000, P := 0x400404 + 4 * 658, z := (0, mc.q), da := 0x23000000, rb := 0x10000040, cb := 0x21000000, sp := 0x4007FF10, me := 0, K0 := fun i => if i = 13 then mc.reg 24 else mc.reg i }
theorem kok : K.Cok := by
  obtain ⟨⟨a, b⟩, c, d⟩ := Sf.lies_on (C := K) rfl (by decide) (by decide +kernel) (by decide +kernel)
  exact ⟨⟨a, b, by decide, by decide +kernel, by unfold Ap; decide +kernel, by decide, by decide⟩, rfl, c, d⟩
theorem kof : K.Of L 0 := ⟨rfl, rfl, rfl, rfl, by decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem jc : C.Jc K mc := ⟨rfl, rfl, by decide +kernel, by decide +kernel, by decide, rfl⟩

/-- The first thread at the piece's one end, x25 being 0; and at the other, x24 being less than it was. -/
def m4 : A := { mc with pc := UInt64.ofNat (K.P + 4 * 716), sp := 0x4007FF10, reg := fun i => if i = 25 then 0 else mc.reg i }
def m5 : A := { mc with pc := UInt64.ofNat (K.P + 4 * 744), sp := 0x4007FF10, reg := fun i => if i = 13 then mc.reg 24 else if i = 24 then 0x50000000 else mc.reg i }
/-- What it wants ends 16 bytes behind x24. -/
def M5 : Nat → UInt8 := write64 s1.mem (C.ea 16) 0x50000018
/-- The space's block has a limit 16 bytes behind x24. -/
def M4 : Nat → UInt8 := write64 s1.mem (C.rb + 56) 0xA0000040
def w4 : Ws := ⟨M4, fun i => if i = 0 then m4 else mc, fun _ => 0, fun _ => []⟩
def w5 : Ws := ⟨M5, fun i => if i = 0 then m5 else mc, fun _ => 0, fun _ => []⟩
theorem all4 : All L 0 s0 w4 R0 := all_of (by decide +kernel)
theorem all5 : All L 0 s0 w5 R0 := all_of (by decide +kernel)
theorem f4 : K.F ⟨0, m4.reg 24, 0⟩ 716 (w4.m 0) :=
  ⟨fun i => m4.rs i, ⟨rfl, fun _ _ => rfl, rfl, rfl⟩, rfl, by unfold Sf.Kr; decide +kernel, ⟨rfl, rfl⟩, rfl⟩
theorem f5 : K.F ⟨read64 M5 (K.w 14), m5.reg 24, m5.reg 25⟩ 744 (w5.m 0) :=
  ⟨fun i => m5.rs i, ⟨rfl, fun _ _ => rfl, rfl, rfl⟩, rfl, by unfold Sf.Kr; decide +kernel, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **What is asked can be had**, both ways: there is room, and the thread is on its way back. -/
theorem room {κ : Nat → Ans} : Solo L 0 (L.wS 0) (L.wE 0) (Und1 (L.wS 0) (L.wE 0) κ L.code L.base (C.Q3 w4.mem (upd (w4.m 0).reg 25 (C.lm w4.mem)) (w4.lg 0)) 0) 0 0 s0 w4 R0 := by
  have lt : read64 w4.mem (C.ea 16) < C.lm w4.mem := by decide +kernel
  have z : (w4.m 0).reg 25 = 0 := by decide +kernel
  have T : C.Thr w4.mem := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact All.room (K := K) (m0 := mc) all4 (by decide) (by rfl) at0.1 f4 aps (by rfl) (by rfl) (coll.all C rfl rfl rfl).1 bak i2 i4 jc T z lt
theorem room' {κ : Nat → Ans} : Solo L 0 (L.wS 0) (L.wE 0) (Und1 (L.wS 0) (L.wE 0) κ L.code L.base (C.Q3 (C.wM w5.mem (mc.reg 24) ((w5.m 0).reg 24)) (w5.m 0).reg (w5.lg 0)) 0) 0 0 s0 w5 R0 := by
  have lt : C.wish w5.mem (mc.reg 24) ((w5.m 0).reg 24) < (w5.m 0).reg 25 := by decide +kernel
  exact All.room' (K := K) (m0 := mc) all5 (by decide) (by rfl) at0.1 f5 aps (by rfl) (by rfl) bak i4 jc lt

/-! ## Another one has counted itself -/

/-- The first thread at the same end of that piece, and wants a collection; the count is 1, the second thread's. -/
def m6 : A := { mc with pc := UInt64.ofNat (K.P + 4 * 716), sp := 0x4007FF10 }
def M6 : Nat → UInt8 := write64 s1.mem 0x10000EE0 1
def w6 : Ws := ⟨M6, fun i => if i = 0 then m6 else mc, fun _ => 0, fun _ => []⟩
theorem all6 : All L 0 s0 w6 R0 := all_of (by decide +kernel)
theorem f6 : K.F ⟨0, m6.reg 24, m6.reg 25⟩ 716 (w6.m 0) :=
  ⟨fun i => m6.rs i, ⟨rfl, fun _ _ => rfl, rfl, rfl⟩, rfl, by unfold Sf.Kr; decide +kernel, ⟨rfl, rfl⟩, rfl⟩
/-- The count is the sum of the marks. -/
theorem tally : Tally (fun j => if j = 1 then 1 else 0) w6.mem := ⟨by decide +kernel, 0, by decide +kernel⟩
/-- **It can begin its own all the same**: it is in the second piece, not having counted itself yet. -/
theorem second {κ : Nat → Ans} : Solo L 0 (L.wS 0) (L.wE 0) (UndF (L.wS 0) (L.wE 0) κ L.code L.base (C.P2 w6.mem (w6.m 0).reg (w6.lg 0)) (C.Q2 w6.mem (w6.m 0).reg (w6.lg 0)) mk2) 0 0 s0 w6 R0 := by
  have n2 : C.Now2 w6.mem := ⟨⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  exact (All.second (K := K) (m0 := mc) all6 (by decide) (by rfl) at0.1 f6 aps (by rfl) (by rfl) (coll.all C rfl rfl rfl).1 i2 jc n2 (by decide +kernel)).1
end DemoAm
end A64proof
