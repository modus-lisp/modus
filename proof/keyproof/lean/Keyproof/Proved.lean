import Keyproof.Statement
import Keyproof.Block
import Keyproof.Proof.Main

/-! # The claim, of the released block's bytes.  The proof is in `Proof/`; `Proof/Main.lean` puts it together. -/

namespace Keyproof

/- See `Proof/Main.lean`: elaborating a term whose type mentions `Record` otherwise has Lean try to decide the `if` in it. -/
attribute [local irreducible] Record

theorem keyproof : Claim Block.bytes := Proof.claim

end Keyproof
