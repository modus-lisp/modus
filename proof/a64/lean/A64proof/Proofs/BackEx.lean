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
theorem i4 : @Rcx.I4 ⟨L.wD 0, L.wE 0⟩ C := @Rcx.I4.mk ⟨L.wD 0, L.wE 0⟩ C i1.loc i1.od (fun _ hj => i1.un 16 (by decide) _ hj) (fun _ hj => off_of inD0 (by decide +kernel) hj) (by unfold Ap; decide +kernel)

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
theorem room {κ : Nat → Ans} : Solo L 0 (L.wD 0) (L.wE 0) (Und1 (L.wD 0) (L.wE 0) κ L.code L.base (C.Q4 w4.mem (upd (w4.m 0).reg 25 (C.lm w4.mem)) (w4.lg 0))) 0 s0 w4 R0 := by
  have lt : read64 w4.mem (C.ea 16) < C.lm w4.mem := by decide +kernel
  have z : (w4.m 0).reg 25 = 0 := by decide +kernel
  have T : C.Thr w4.mem := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact All.room (K := K) (m0 := mc) all4 (by decide) (by rfl) at0.1 f4 aps_least (by rfl) (by rfl) (coll.all C rfl rfl rfl).1 bak i2 i4 jc T z lt
theorem room' {κ : Nat → Ans} : Solo L 0 (L.wD 0) (L.wE 0) (Und1 (L.wD 0) (L.wE 0) κ L.code L.base (C.Q4 (C.wM w5.mem (mc.reg 24) ((w5.m 0).reg 24)) (w5.m 0).reg (w5.lg 0))) 0 s0 w5 R0 := by
  have lt : C.wish w5.mem (mc.reg 24) ((w5.m 0).reg 24) < (w5.m 0).reg 25 := by decide +kernel
  exact All.room' (K := K) (m0 := mc) all5 (by decide) (by rfl) at0.1 f5 aps_least (by rfl) (by rfl) bak i4 jc lt
end DemoAm
end A64proof
