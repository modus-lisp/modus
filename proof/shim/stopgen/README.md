# Generators of `Stops`' proof text

Not trusted: Lean checks what they write.  Each writes part of `lean/Shim/Proof/Stop/`, and carries the paths of the session that
used it (edit them to rerun):

- `ext.py BYTES.lean OUT.bin`: the shim's 0xB000 bytes from `Shim/Bytes.lean`; `Gen.lean` (`lake env lean --run`): the model's
  decoding of STOP's instructions at their low addresses.
- `mkdec.py`: `Stop/DecodedTail.lean`, the three instructions before STOPPING, decoded from the bytes before it alone (the shared
  `Shim/Proof/Decoded.lean` decodes the others).
- `mkzr.py`, `mkkeys.py`, `mksay.py`, `mkputc.py` (appends to `StepP.lean`'s hand-written head), `mkdisp.py`: `StepZ`, `StepK`,
  `StepS`, `StepP`, `Dispatch`.
- `splitat.py`: split `Inv.lean`'s `AtM` into eight matches (the kernel's recursion on one of 144 literal cases overflowed).
- `mkmut.py DIR NAME`: a copy of `proof/` with one of `Simulate.lean`'s mutants made to `Shim/Bytes.lean`, for rebuilding the proof
  on it.
