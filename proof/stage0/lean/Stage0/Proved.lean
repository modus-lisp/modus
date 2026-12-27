import Stage0.Proofs.Whole

/-!
# The two theorems

What they say is in `Stage0/Statement.lean`.  The proof, in `Stage0/Proofs/`, from the source to the bytes:

* `Effects`, `Source`, `Pieces`, `Outcome`: what stage0.fw does, whatever the host answers;
* `Code`: so does the code compiled from it (snpfw's theorem about its compiler, in snpfw's model of the instructions);
* `Memory`, `Safe`, `Routines`, `Oracle`, `Simulate`, `Program`: so does the CPU, running the ROM's bytes in 64-bit mode;
* `Low`, `Start32`, `Whole`: and it gets there from the reset vector, or halts.
-/

namespace Stage0

theorem stage0 : OnlyTheBlob := fun launch cr3 efer _ run => (Proofs.Safe.run (Proofs.launched_safe launch cr3 efer) run 1).1.1

theorem stage0_secrets : NoSecretLoads := fun launch cr3 efer _ run => (Proofs.Safe.run (Proofs.launched_safe launch cr3 efer) run 1).1.2

end Stage0
