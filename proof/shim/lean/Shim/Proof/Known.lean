import Shim.Proof.A3g
import Shim.Proof.Routines

/-!
# At every point the model has a rule

`Kn.known`: at every point of the run (`Inv`) the model has a rule for the instruction there (`Known`), so a run never takes
`Step.wild`.  For each instruction: its bytes are the shim's and the guest's alone (`decode_main`, `priv_at`; in low RAM,
`decode_tail`, `priv_tail`), and `exec` has a result, which for most instructions it has whatever the state, and for the rest
(loads and stores, the system instructions, PVALIDATE, the MSR) by what the invariant says of the registers and pages there.
-/

namespace Shim.Proof.Kn
open Shim Snpfw Shim.Proof

set_option autoImplicit false
set_option maxRecDepth 4096

variable {H : Hw} {s0 s : S}

/-- A rule at an instruction in the blob, from its decoding and a result of `exec`. -/
theorem kn {p : Pt} {o len : Nat} {i : I} (hs : SF H s0) (hI : Inv H s0 p s) (hp : posOf p ≤ 0x1DA)
    (hr : s.rip = .ofNat (blobAt + o)) (ho : o + 16 ≤ 0xFFE8)
    (hdec : ∀ f, decode (.ofNat (blobAt + o)) (ov f (codeAt o)) = some (i, len)) (hl : o + len ≤ 0x10000) (hf : Fresh s i)
    (hx : ∃ s', exec H (s.rip + .ofNat len) s i = some s') : ∃ w, Known H (.run s) w := by
  obtain ⟨s', hx⟩ := hx
  exact ⟨_, known_of hI.mapped (decode_main hs hI hp hr ho hdec) (priv_at hs hI hr hl) hf hx⟩

theorem known {p : Pt} (hS : Start H s0) (hI : Inv H s0 p s) : ∃ w, Known H (.run s) w := sorry

end Shim.Proof.Kn

namespace Shim.Proof

theorem addrOf_lt {p : Pt} (hv : p.valid = true) : addrOf p < 2 ^ 64 := sorry
theorem addrOf_shim {p : Pt} (hv : p.valid = true) : addrOf p ∈ shimAddrs := sorry
theorem kernelAt_not_shim : kernelAt ∉ shimAddrs := sorry

end Shim.Proof
