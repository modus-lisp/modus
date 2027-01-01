import Stage0.Rom
import Snpfw.Deep.Stage0
import Snpfw.Fwl.Encode

/-!
# The program's bytes are what the proved compiler makes of the source

`Snpfw/Deep/` is stage0/*.fw as snpfw's front end (its fwl.lisp) gives it to Lean; `Program.romCode` and `image` are snpfw's
compiler and encoder, whose theorem (snpfw's `Fwl/Correct.lean`) is about whatever they give.  What stage0/fwl.lisp makes
of the same source, in Common Lisp, is the same bytes.
-/

namespace Stage0
open Snpfw Snpfw.Fwl

/-- The program: its three units' procedures. -/
def program : List Proc := Deep.Validate.procs ++ Deep.Sha256.procs ++ Deep.Stage0.procs

theorem program_compiled : Rom.program.map Piece.byte = image (Program.romCode program "fw_stage0") := by
  decide +kernel

end Stage0
