import Shim.Proof.Stop.DeliverBytes

/-!
# An event delivered with STOP armed: through gate `v` to its stub, on IST1

Gate `v`, the GDT's code descriptor at 0x1A210 and IST1 at 0x1A264 are the listing's bytes (`Armed.code`); `decide` reads them
for all 256 gates.  So with STOP armed every event of a vector below 256 and a frame of five or six words has a rule
(`deliver_eq`): there is no `Step.lost` from STOP's states, nor from any armed state.
-/

namespace Shim.Stop
open Snpfw Snpfw.Fwl Stage0

set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {H : Hw} {s0 s : S}

theorem pword_low (hA : Armed H s) {a : Nat} (ha : a + 8 ≤ 0xA0000) : s.pword (.ofNat a) = some (word s.st.mem a) := by
  unfold S.pword
  rw [if_pos (List.all_eq_true.mpr fun i hi => by
    have := List.mem_range.mp hi
    rw [u64_ofNat_add]; exact hA.priv_low (by rw [u64_toNat_ofNat_lt (by omega)]; omega)), u64_toNat_ofNat_lt (by omega)]

theorem word_listing (hA : Armed H s) {a W : Nat} (h1 : ∀ i < 8, CodeR (a + i) ∧ a + i ≠ 0x1A225)
    (h2 : ∀ i < 8, Bytes.byte (a - 0x17000 + i) = UInt8.ofNat (W / 256 ^ i)) (ha : 0x17000 ≤ a) (hW : W < 2 ^ 64) :
    word s.st.mem a = W := by
  rw [word_of_bytes (W := W) (fun i hi => ?_), Nat.mod_eq_of_lt hW]
  rw [hA.mem_code (h1 i hi).1 (h1 i hi).2, codeAt, show a + i - 0x17000 = a - 0x17000 + i by omega, h2 i hi]

/-- Where an event's frame goes: IST1's top, 0x20000, less the frame. -/
def frRsp (fr : List UInt64) : Nat := 0x20000 - 8 * fr.length

def frE (fr : List UInt64) : List Keyproof.Acc :=
  (List.range (8 * fr.length)).map fun i =>
    (⟨UInt64.ofNat (frRsp fr) + .ofNat i, true, UInt8.ofNat ((fr.getD (i / 8) 0).toNat / 256 ^ (i % 8))⟩ : Keyproof.Acc)

/-- The CPU after the delivery: at the stub, on IST1. -/
def dS (s : S) (v : Nat) (fr : List UInt64) : S :=
  let s1 := (s.after (frE fr)).set 4 (.ofNat (frRsp fr))
  { s1 with rip := .ofNat (0x19000 + 7 * v), intr := false, tf := false, cs := (⟨0x10, 0, 0xFFFFFFFF, 0x9B, false⟩, true) }

theorem deliver_eq (hA : Armed H s) {v : Nat} {fr : List UInt64} (hv : v < 256) (hf : fr.length = 5 ∨ fr.length = 6) :
    deliver s v fr = some (dS s v fr) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := gate_fields v hv
  have hlo : s.pword (.ofNat (0x18000 + 16 * v)) = some (gateLo v) := by
    rw [pword_low hA (by omega)]; congr 1
    exact word_listing hA (fun i hi => ⟨.inl ⟨by omega, by unfold stoppingAt low; omega⟩, by omega⟩)
      (fun i hi => by rw [show 0x18000 + 16 * v - 0x17000 + i = 0x1000 + 16 * v + i by omega, gate_bytes v hv i (by omega), if_pos hi])
      (by omega) f5
  have hhi : s.pword (.ofNat (0x18000 + 16 * v) + 8) = some 0 := by
    rw [show (UInt64.ofNat (0x18000 + 16 * v) + 8) = .ofNat (0x18000 + 16 * v + 8) by
      rw [show (8 : UInt64) = .ofNat 8 from rfl, u64_ofNat_add], pword_low hA (by omega)]
    congr 1
    exact word_listing hA (W := 0) (fun i hi => ⟨.inl ⟨by omega, by unfold stoppingAt low; omega⟩, by omega⟩)
      (fun i hi => by
        rw [show 0x18000 + 16 * v + 8 - 0x17000 + i = 0x1000 + 16 * v + (8 + i) by omega, gate_bytes v hv (8 + i) (by omega),
          if_neg (by omega)]; simp)
      (by omega) (by decide)
  have hgd : s.pword (.ofNat (0x1A200 + 0x10)) = some 0x00AF9B000000FFFF := by
    rw [pword_low hA (by omega)]; congr 1
    exact word_listing hA (fun i hi => ⟨.inr (.inr ⟨by omega, by omega⟩), by omega⟩)
      (fun i hi => by rw [show 0x1A200 + 0x10 - 0x17000 + i = 0x3210 + i by omega]; exact gdt_bytes i hi) (by omega) (by decide)
  have hist : s.pword (.ofNat (0x1A240 + 0x24 + 8 * (1 - 1))) = some 0x20000 := by
    rw [pword_low hA (by omega)]; congr 1
    exact word_listing hA (fun i hi => ⟨.inr (.inr ⟨by omega, by omega⟩), by omega⟩)
      (fun i hi => by rw [show 0x1A240 + 0x24 + 8 * (1 - 1) - 0x17000 + i = 0x3264 + i by omega]; exact ist_bytes i hi) (by omega) (by decide)
  have hpriv : ∀ i < 8 * fr.length, s.priv (UInt64.ofNat (frRsp fr) + .ofNat i) = true := fun i hi => by
    rw [u64_ofNat_add]; exact hA.priv_low (by unfold frRsp at *; rw [u64_toNat_ofNat_lt (by omega)]; omega)
  have hgd' : s.pword (.ofNat 0x1A210) = some 0x00AF9B000000FFFF := hgd
  have hist' : s.pword (.ofNat 0x1A264) = some 0x20000 := hist
  have hall : ((List.range (8 * fr.length)).map fun i => (⟨UInt64.ofNat (131072 - 8 * fr.length) + .ofNat i, true,
      UInt8.ofNat ((fr.getD (i / 8) 0).toNat / 256 ^ (i % 8))⟩ : Keyproof.Acc)).all (fun a => s.priv a.addr) = true :=
    List.all_eq_true.mpr fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha; exact hpriv i (List.mem_range.mp hi)
  have h8 : ¬ (131072 < 8 * fr.length) := by omega
  unfold deliver
  rw [if_neg (by rw [hA.idtr, hA.cs]; simp; omega)]
  simp only [hA.idtr, hA.gdtr, hA.tr, hlo, hhi, f1, f2, f3, f4]
  simp only [hgd', hist', hall]
  simp [h8, dS, frE, frRsp]

end Shim.Stop
