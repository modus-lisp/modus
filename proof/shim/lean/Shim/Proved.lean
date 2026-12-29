import Shim.Statement
import Shim.Proof.Reaches
import Shim.Proof.C.KeysStay

/-!
# The claim, as a theorem

The statement is `Claim` (`Shim/Statement.lean`); its proof is in `Proof/`, as for stage 0 and keyproof.  Proved: `Reaches`
(`Proof/Reaches.lean`), `Stops` (`Proof/Stops.lean`), `KeysStay` (`Proof/C/KeysStay.lean`) and `Hands` (`Proof/A3g.lean`).
`HostIndependent` is still `sorry`.
-/

namespace Shim

theorem reaches : Reaches := Shim.Proof.reaches
theorem stops : Stops := Shim.Stop.stops
theorem keysStay : KeysStay := Shim.Proof.C.keysStay
theorem hostIndependent : HostIndependent := sorry
theorem hands : Hands := Shim.Proof.A3.hands

theorem shim : Claim := ⟨reaches, stops, keysStay, hostIndependent, hands⟩

end Shim
