import Shim.Proof.Stop.Help

/-! The listing's bytes that delivery reads: the 256 gates, the GDT's code descriptor, IST1 (by `decide`, in the kernel). -/

namespace Shim.Stop

set_option autoImplicit false

theorem gate_bytes : ∀ v < 256, ∀ i < 16, Bytes.byte (0x1000 + 16 * v + i) = if i < 8 then UInt8.ofNat (gateLo v / 256 ^ i) else 0 := by
  decide +kernel

theorem gate_fields : ∀ v < 256, gateLo v % 65536 + 65536 * (gateLo v / 2 ^ 48) + 2 ^ 32 * (0 % 2 ^ 32) = 0x19000 + 7 * v ∧
    gateLo v / 65536 % 65536 = 0x10 ∧ gateLo v / 2 ^ 32 % 8 = 1 ∧ gateLo v / 2 ^ 40 % 256 = 0x8E ∧ gateLo v < 2 ^ 64 := by
  decide +kernel

theorem gdt_bytes : ∀ i < 8, Bytes.byte (0x3210 + i) = UInt8.ofNat (0x00AF9B000000FFFF / 256 ^ i) := by decide +kernel
theorem ist_bytes : ∀ i < 8, Bytes.byte (0x3264 + i) = UInt8.ofNat (0x20000 / 256 ^ i) := by decide +kernel

end Shim.Stop
