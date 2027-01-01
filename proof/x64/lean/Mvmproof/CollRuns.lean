import Mvmproof.CollBody
import Mvmproof.SymElab

/-!
# The collector's subroutines, run on symbols

Each `goes_def` runs a piece of `scan_word` or `copy_object` from one offset to another, for one set of answers to what it asks; the kernel checks the run.
-/
namespace Mvmproof.Gcp
open Mvmproof

macro "goes_def " n:ident " := " t:term : command => `(theorem $n : $t = some (goes_lit% $t) := by kernel_rfl)

/-- At the start of a piece: any registers, `n` words on the stack. -/
abbrev Cs.at (n : Nat) : Cs := { Cs.init with st := (List.range n).map fun i => .x (60 + i) }
/-- The same, with no old space: R12 and R14 are 0. -/
abbrev Cs.at0 (n : Nat) : Cs := { Cs.at n with r := (Cs.init.r.set 14 (.k 0)).set 12 (.k 0) }

/-! ## `copy_object`

Only `scan_word` calls it: on the stack are the way back, `scan_word`'s two words and its own way back. -/

-- the first word
goes_def cpA0 := Cs.goes scanT 8 [514, 592] 410 (Cs.at0 4) [true]
goes_def cpA1 := Cs.goes scanT 8 [514, 592] 410 (Cs.at0 4) [false, false, true]
goes_def cpA2 := Cs.goes scanT 8 [514, 592] 410 (Cs.at0 4) [false, false, false]
-- where each thread has a region
goes_def cpA3 := Cs.goes scanT 8 [514, 592] 410 (Cs.at0 4) [false, true, true]
goes_def cpA4 := Cs.goes scanT 8 [514, 592] 410 (Cs.at0 4) [false, true, false]
-- does it say where the copy is?
goes_def cpB0 := Cs.goes scanT 8 [592, 1576] 514 (Cs.at0 4) [true, true]
goes_def cpB1 := Cs.goes scanT 8 [592, 1576] 514 (Cs.at0 4) [true, false, false]
goes_def cpB2 := Cs.goes scanT 8 [592, 1576] 514 (Cs.at0 4) [false, false, true]
goes_def cpB3 := Cs.goes scanT 8 [592, 1576] 514 (Cs.at0 4) [false, false, false, false]
goes_def cpB4 := Cs.goes scanT 8 [592, 1576] 514 (Cs.at0 4) [true, false, true]
goes_def cpB5 := Cs.goes scanT 8 [592, 1576] 514 (Cs.at0 4) [false, false, false, true]
goes_def cpBF := Cs.goes scanT 8 [592, 1576] 514 (Cs.at0 4) [false, true]
goes_def cpF0 := Cs.goes scanT 8 [592, 410, 1631] 1576 (Cs.at0 4) [true]
goes_def cpF1 := Cs.goes scanT 8 [592, 410, 1631] 1576 (Cs.at0 4) [false, true]
-- the size
goes_def cpS0 := Cs.goes scanT 8 [720, 753] 592 (Cs.at0 4) [false]
goes_def cpS1 := Cs.goes scanT 8 [720, 753] 592 (Cs.at0 4) [true, true]
goes_def cpS2 := Cs.goes scanT 8 [720, 753] 592 (Cs.at0 4) [true, false, true]
goes_def cpS3 := Cs.goes scanT 8 [720, 753] 592 (Cs.at0 4) [true, false, false, true]
goes_def cpS4 := Cs.goes scanT 8 [720, 753] 592 (Cs.at0 4) [true, false, false, false, true]
goes_def cpS5 := Cs.goes scanT 8 [720, 753] 592 (Cs.at0 4) [true, false, false, false, false, true]
goes_def cpS6 := Cs.goes scanT 8 [720, 753] 592 (Cs.at0 4) [true, false, false, false, false, false]
-- does it end in the space it is in?
goes_def cpG0 := Cs.goes scanT 8 [753] 720 (Cs.at0 4) [true]
goes_def cpG1 := Cs.goes scanT 8 [753] 720 (Cs.at0 4) [false, true]
goes_def cpG2 := Cs.goes scanT 8 [753] 720 (Cs.at0 4) [false, false, false]
-- its place, the marks and the copying
goes_def cpP := Cs.goes scanT 8 [887] 753 (Cs.at0 4) []
goes_def cpC := Cs.goes scanT 8 [1057] 887 (Cs.at0 4) [false]
goes_def cpO := Cs.goes scanT 8 [1631] 887 (Cs.at0 4) [true]
-- back into `scan_word`, whose word is written, and out
goes_def cpR1 := Cs.goes scanT 8 [409] 1631 { Cs.at0 3 with st := .add (.x 40) (.k 212) :: (Cs.at0 3).st } []
goes_def cpR2 := Cs.goes scanT 8 [409] 1631 { Cs.at0 3 with st := .add (.x 40) (.k 397) :: (Cs.at0 3).st } []

/-! ## Along a list

When a cons has been copied, the conses its CDR leads to are copied right behind it.  On the stack is the result, too. -/

-- the CDR of the last copy: a cons's pointer, into the space that is left
goes_def chP0 := Cs.goes scanT 8 [1109, 1524] 1057 (Cs.at0 5) [true]
goes_def chP1 := Cs.goes scanT 8 [1109, 1524] 1057 (Cs.at0 5) [false, true]
goes_def chP2 := Cs.goes scanT 8 [1109, 1524] 1057 (Cs.at0 5) [false, false, true]
goes_def chPG := Cs.goes scanT 8 [1109, 1524] 1057 (Cs.at0 5) [false, false, false]
-- the marks
goes_def chS := Cs.goes scanT 8 [1198, 1524] 1109 (Cs.at0 5) [true]
goes_def chK := Cs.goes scanT 8 [1198, 1524] 1109 (Cs.at0 5) [false, true]
goes_def chG := Cs.goes scanT 8 [1198, 1524] 1109 (Cs.at0 5) [false, false]
-- the first word, as `cpA0` to `cpB5`
goes_def chA0 := Cs.goes scanT 8 [1292, 1370] 1198 (Cs.at0 5) [true]
goes_def chA1 := Cs.goes scanT 8 [1292, 1370] 1198 (Cs.at0 5) [false, false, true]
goes_def chA2 := Cs.goes scanT 8 [1292, 1370] 1198 (Cs.at0 5) [false, false, false]
goes_def chA3 := Cs.goes scanT 8 [1292, 1370] 1198 (Cs.at0 5) [false, true, true]
goes_def chA4 := Cs.goes scanT 8 [1292, 1370] 1198 (Cs.at0 5) [false, true, false]
goes_def chB0 := Cs.goes scanT 8 [1370, 1524] 1292 (Cs.at0 5) [true, true]
goes_def chB1 := Cs.goes scanT 8 [1370, 1524] 1292 (Cs.at0 5) [true, false, false]
goes_def chB2 := Cs.goes scanT 8 [1370, 1524] 1292 (Cs.at0 5) [false, false, true]
goes_def chB3 := Cs.goes scanT 8 [1370, 1524] 1292 (Cs.at0 5) [false, false, false, false]
goes_def chB4 := Cs.goes scanT 8 [1370, 1524] 1292 (Cs.at0 5) [true, false, true]
goes_def chB5 := Cs.goes scanT 8 [1370, 1524] 1292 (Cs.at0 5) [false, false, false, true]
goes_def chBF := Cs.goes scanT 8 [1370, 1524] 1292 (Cs.at0 5) [false, true]
-- the copying, and out
goes_def chC := Cs.goes scanT 8 [1057] 1370 (Cs.at0 5) []
goes_def chE := Cs.goes scanT 8 [1631] 1524 (Cs.at0 5) []

/-! ## `scan_word`

Its tag; is the address where objects are taken from; the marks. -/

goes_def swT0 := Cs.goes scanT 8 [37, 222, 409] 0 (Cs.at0 1) [false, false]
goes_def swT1 := Cs.goes scanT 8 [37, 222, 409] 0 (Cs.at0 1) [true]
goes_def swT9 := Cs.goes scanT 8 [37, 222, 409] 0 (Cs.at0 1) [false, true]
goes_def swC0 := Cs.goes scanT 8 [118, 409] 37 (Cs.at0 3) [false, true]
goes_def swC1 := Cs.goes scanT 8 [118, 409] 37 (Cs.at0 3) [true, false, false, false]
goes_def swC2 := Cs.goes scanT 8 [118, 409] 37 (Cs.at0 3) [false, false, false, false, false]
goes_def swC3 := Cs.goes scanT 8 [118, 409] 37 (Cs.at0 3) [true, true]
goes_def swC4 := Cs.goes scanT 8 [118, 409] 37 (Cs.at0 3) [false, false, true]
goes_def swC5 := Cs.goes scanT 8 [118, 409] 37 (Cs.at0 3) [true, false, true]
goes_def swC6 := Cs.goes scanT 8 [118, 409] 37 (Cs.at0 3) [true, false, false, true]
goes_def swC7 := Cs.goes scanT 8 [118, 409] 37 (Cs.at0 3) [false, false, false, true]
goes_def swC8 := Cs.goes scanT 8 [118, 409] 37 (Cs.at0 3) [false, false, false, false, true]
goes_def swO0 := Cs.goes scanT 8 [303, 409] 222 (Cs.at0 3) [false, true]
goes_def swO1 := Cs.goes scanT 8 [303, 409] 222 (Cs.at0 3) [true, false, false, false]
goes_def swO2 := Cs.goes scanT 8 [303, 409] 222 (Cs.at0 3) [false, false, false, false, false]
goes_def swO3 := Cs.goes scanT 8 [303, 409] 222 (Cs.at0 3) [true, true]
goes_def swO4 := Cs.goes scanT 8 [303, 409] 222 (Cs.at0 3) [false, false, true]
goes_def swO5 := Cs.goes scanT 8 [303, 409] 222 (Cs.at0 3) [true, false, true]
goes_def swO6 := Cs.goes scanT 8 [303, 409] 222 (Cs.at0 3) [true, false, false, true]
goes_def swO7 := Cs.goes scanT 8 [303, 409] 222 (Cs.at0 3) [false, false, false, true]
goes_def swO8 := Cs.goes scanT 8 [303, 409] 222 (Cs.at0 3) [false, false, false, false, true]
goes_def swCS := Cs.goes scanT 8 [410, 409] 118 (Cs.at0 3) [true]
goes_def swCK := Cs.goes scanT 8 [410, 409] 118 (Cs.at0 3) [false, true]
goes_def swCG := Cs.goes scanT 8 [410, 409] 118 (Cs.at0 3) [false, false]
goes_def swOS := Cs.goes scanT 8 [410, 409] 303 (Cs.at0 3) [true]
goes_def swOK := Cs.goes scanT 8 [410, 409] 303 (Cs.at0 3) [false, true]
goes_def swOG := Cs.goes scanT 8 [410, 409] 303 (Cs.at0 3) [false, false]
end Mvmproof.Gcp
