import Shim.Statement

/-!
# The claim, as a theorem: NOT PROVED YET

The statement is `Claim` (`Shim/Statement.lean`); this is where its proof goes, as `Proof/` does for stage 0 and keyproof.  For now
each part is `sorry`, so that what is claimed type-checks and can be reviewed before the proof starts.  proof/shim/README.md has
the plan and the estimate.
-/

namespace Shim

theorem reaches : Reaches := sorry
theorem stops : Stops := sorry
theorem keysStay : KeysStay := sorry
theorem hostIndependent : HostIndependent := sorry
theorem hands : Hands := sorry

theorem shim : Claim := ⟨reaches, stops, keysStay, hostIndependent, hands⟩

end Shim
