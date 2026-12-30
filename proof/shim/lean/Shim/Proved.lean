import Shim.Statement
import Shim.Proof.Reaches
import Shim.Proof.C.KeysStay
import Shim.Proof.C.HostIndependent

/-!
# The claim, as a theorem

The statement is `Claim` (`Shim/Statement.lean`); its proof is in `Proof/`, as for stage 0 and keyproof.  All five are proved:
`Reaches` (`Proof/Reaches.lean`), `Stops` (`Proof/Stops.lean`), `KeysStay` (`Proof/C/KeysStay.lean`), `HostIndependent`
(`Proof/C/HostIndependent.lean`) and `Hands` (`Proof/A3g.lean`).
-/

namespace Shim

theorem reaches : Reaches := Shim.Proof.reaches
theorem stops : Stops := Shim.Stop.stops
theorem keysStay : KeysStay := Shim.Proof.C.keysStay
theorem hostIndependent : HostIndependent := Shim.Proof.C.hostIndependent
theorem hands : Hands := Shim.Proof.A3.hands

theorem shim : Claim := ⟨reaches, stops, keysStay, hostIndependent, hands⟩

end Shim
