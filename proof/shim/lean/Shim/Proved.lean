import Shim.Statement
import Shim.Proof.Reaches

/-!
# The claim, as a theorem

The statement is `Claim` (`Shim/Statement.lean`); its proof is in `Proof/`, as for stage 0 and keyproof.  Proved: `Reaches`
(`Proof/Reaches.lean`), `Stops` (`Proof/Stops.lean`) and `Hands` (`Proof/A3g.lean`).  `KeysStay` and `HostIndependent` (part C)
are still `sorry`.
-/

namespace Shim

theorem reaches : Reaches := Shim.Proof.reaches
theorem stops : Stops := Shim.Stop.stops
theorem keysStay : KeysStay := sorry
theorem hostIndependent : HostIndependent := sorry
theorem hands : Hands := Shim.Proof.A3.hands

theorem shim : Claim := ⟨reaches, stops, keysStay, hostIndependent, hands⟩

end Shim
