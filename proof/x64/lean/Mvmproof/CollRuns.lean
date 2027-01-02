import Mvmproof.CollBody
import Mvmproof.CollBare

/-!
# The collector's subroutines, run on symbols

Each `goes_at` runs a piece of `scan_word` or `copy_object` from one offset to another, for one set of answers to what it asks; Lean's kernel checks the run, and that it is one of the bare kernel's collector, too.
-/
namespace Mvmproof.Gcp
open Mvmproof

/-- At the start of a piece: any registers, `n` words on the stack. -/
abbrev Cs.at (n : Nat) : Cs := { Cs.init with st := (List.range n).map fun i => .x (60 + i) }
/-- The same, with no old space: R12 and R14 are 0. -/
abbrev Cs.at0 (n : Nat) : Cs := { Cs.at n with r := (Cs.init.r.set 14 (.k 0)).set 12 (.k 0) }

/-! ## `copy_object`

Only `scan_word` calls it: on the stack are the way back, `scan_word`'s two words and its own way back. -/

-- the first word
goes_at oScan cpA0 := Cs.goes scanT 8 [514, 592] 410 (Cs.at0 4) [true]
goes_at oScan cpA1 := Cs.goes scanT 8 [514, 592] 410 (Cs.at0 4) [false, false, true]
goes_at oScan cpA2 := Cs.goes scanT 8 [514, 592] 410 (Cs.at0 4) [false, false, false]
-- where each thread has a region
goes_at oScan cpA3 := Cs.goes scanT 8 [514, 592] 410 (Cs.at0 4) [false, true, true]
goes_at oScan cpA4 := Cs.goes scanT 8 [514, 592] 410 (Cs.at0 4) [false, true, false]
-- does it say where the copy is?
goes_at oScan cpB0 := Cs.goes scanT 8 [592, 1576] 514 (Cs.at0 4) [true, true]
goes_at oScan cpB1 := Cs.goes scanT 8 [592, 1576] 514 (Cs.at0 4) [true, false, false]
goes_at oScan cpB2 := Cs.goes scanT 8 [592, 1576] 514 (Cs.at0 4) [false, false, true]
goes_at oScan cpB3 := Cs.goes scanT 8 [592, 1576] 514 (Cs.at0 4) [false, false, false, false]
goes_at oScan cpB4 := Cs.goes scanT 8 [592, 1576] 514 (Cs.at0 4) [true, false, true]
goes_at oScan cpB5 := Cs.goes scanT 8 [592, 1576] 514 (Cs.at0 4) [false, false, false, true]
goes_at oScan cpBF := Cs.goes scanT 8 [592, 1576] 514 (Cs.at0 4) [false, true]
goes_at oScan cpF0 := Cs.goes scanT 8 [592, 410, 1631] 1576 (Cs.at0 4) [true]
goes_at oScan cpF1 := Cs.goes scanT 8 [592, 410, 1631] 1576 (Cs.at0 4) [false, true]
-- the size
goes_at oScan cpS0 := Cs.goes scanT 8 [720, 753] 592 (Cs.at0 4) [false]
goes_at oScan cpS1 := Cs.goes scanT 8 [720, 753] 592 (Cs.at0 4) [true, true]
goes_at oScan cpS2 := Cs.goes scanT 8 [720, 753] 592 (Cs.at0 4) [true, false, true]
goes_at oScan cpS3 := Cs.goes scanT 8 [720, 753] 592 (Cs.at0 4) [true, false, false, true]
goes_at oScan cpS4 := Cs.goes scanT 8 [720, 753] 592 (Cs.at0 4) [true, false, false, false, true]
goes_at oScan cpS5 := Cs.goes scanT 8 [720, 753] 592 (Cs.at0 4) [true, false, false, false, false, true]
goes_at oScan cpS6 := Cs.goes scanT 8 [720, 753] 592 (Cs.at0 4) [true, false, false, false, false, false]
-- does it end in the space it is in?
goes_def cpG0 := Cs.goes scanT 8 [753] 720 (Cs.at0 4) [true]
goes_def cpG1 := Cs.goes scanT 8 [753] 720 (Cs.at0 4) [false, true]
goes_at oScan cpG2 := Cs.goes scanT 8 [753] 720 (Cs.at0 4) [false, false, false]
-- its place, the marks and the copying
goes_at oScan cpP := Cs.goes scanT 8 [887] 753 (Cs.at0 4) []
goes_at oScan cpC := Cs.goes scanT 8 [1057] 887 (Cs.at0 4) [false]
goes_at oScan cpO := Cs.goes scanT 8 [1631] 887 (Cs.at0 4) [true]
-- back into `scan_word`, whose word is written, and out
goes_at oScan cpR1 := Cs.goes scanT 8 [409] 1631 { Cs.at0 3 with st := .x (4096 + 212) :: (Cs.at0 3).st } []
goes_at oScan cpR2 := Cs.goes scanT 8 [409] 1631 { Cs.at0 3 with st := .x (4096 + 397) :: (Cs.at0 3).st } []

/-! ## Along a list

When a cons has been copied, the conses its CDR leads to are copied right behind it.  On the stack is the result, too. -/

-- the CDR of the last copy: a cons's pointer, into the space that is left
goes_at oScan chP0 := Cs.goes scanT 8 [1109, 1524] 1057 (Cs.at0 5) [true]
goes_at oScan chP1 := Cs.goes scanT 8 [1109, 1524] 1057 (Cs.at0 5) [false, true]
goes_at oScan chP2 := Cs.goes scanT 8 [1109, 1524] 1057 (Cs.at0 5) [false, false, true]
goes_at oScan chPG := Cs.goes scanT 8 [1109, 1524] 1057 (Cs.at0 5) [false, false, false]
-- the marks
goes_at oScan chS := Cs.goes scanT 8 [1198, 1524] 1109 (Cs.at0 5) [true]
goes_at oScan chK := Cs.goes scanT 8 [1198, 1524] 1109 (Cs.at0 5) [false, true]
goes_at oScan chG := Cs.goes scanT 8 [1198, 1524] 1109 (Cs.at0 5) [false, false]
-- the first word, as `cpA0` to `cpB5`
goes_at oScan chA0 := Cs.goes scanT 8 [1292, 1370] 1198 (Cs.at0 5) [true]
goes_at oScan chA1 := Cs.goes scanT 8 [1292, 1370] 1198 (Cs.at0 5) [false, false, true]
goes_at oScan chA2 := Cs.goes scanT 8 [1292, 1370] 1198 (Cs.at0 5) [false, false, false]
goes_at oScan chA3 := Cs.goes scanT 8 [1292, 1370] 1198 (Cs.at0 5) [false, true, true]
goes_at oScan chA4 := Cs.goes scanT 8 [1292, 1370] 1198 (Cs.at0 5) [false, true, false]
goes_at oScan chB0 := Cs.goes scanT 8 [1370, 1524] 1292 (Cs.at0 5) [true, true]
goes_at oScan chB1 := Cs.goes scanT 8 [1370, 1524] 1292 (Cs.at0 5) [true, false, false]
goes_at oScan chB2 := Cs.goes scanT 8 [1370, 1524] 1292 (Cs.at0 5) [false, false, true]
goes_at oScan chB3 := Cs.goes scanT 8 [1370, 1524] 1292 (Cs.at0 5) [false, false, false, false]
goes_at oScan chB4 := Cs.goes scanT 8 [1370, 1524] 1292 (Cs.at0 5) [true, false, true]
goes_at oScan chB5 := Cs.goes scanT 8 [1370, 1524] 1292 (Cs.at0 5) [false, false, false, true]
goes_at oScan chBF := Cs.goes scanT 8 [1370, 1524] 1292 (Cs.at0 5) [false, true]
-- the copying, and out
goes_at oScan chC := Cs.goes scanT 8 [1057] 1370 (Cs.at0 5) []
goes_at oScan chE := Cs.goes scanT 8 [1631] 1524 (Cs.at0 5) []

/-! ## `scan_word`

Its tag; is the address where objects are taken from; the marks. -/

goes_at oScan swT0 := Cs.goes scanT 8 [37, 222, 409] 0 (Cs.at0 1) [false, false]
goes_at oScan swT1 := Cs.goes scanT 8 [37, 222, 409] 0 (Cs.at0 1) [true]
goes_at oScan swT9 := Cs.goes scanT 8 [37, 222, 409] 0 (Cs.at0 1) [false, true]
goes_at oScan swC0 := Cs.goes scanT 8 [118, 409] 37 (Cs.at0 3) [false, true]
goes_at oScan swC1 := Cs.goes scanT 8 [118, 409] 37 (Cs.at0 3) [true, false, false, false]
goes_at oScan swC2 := Cs.goes scanT 8 [118, 409] 37 (Cs.at0 3) [false, false, false, false, false]
goes_at oScan swC3 := Cs.goes scanT 8 [118, 409] 37 (Cs.at0 3) [true, true]
goes_at oScan swC4 := Cs.goes scanT 8 [118, 409] 37 (Cs.at0 3) [false, false, true]
goes_at oScan swC5 := Cs.goes scanT 8 [118, 409] 37 (Cs.at0 3) [true, false, true]
goes_at oScan swC6 := Cs.goes scanT 8 [118, 409] 37 (Cs.at0 3) [true, false, false, true]
goes_at oScan swC7 := Cs.goes scanT 8 [118, 409] 37 (Cs.at0 3) [false, false, false, true]
goes_at oScan swC8 := Cs.goes scanT 8 [118, 409] 37 (Cs.at0 3) [false, false, false, false, true]
goes_at oScan swO0 := Cs.goes scanT 8 [303, 409] 222 (Cs.at0 3) [false, true]
goes_at oScan swO1 := Cs.goes scanT 8 [303, 409] 222 (Cs.at0 3) [true, false, false, false]
goes_at oScan swO2 := Cs.goes scanT 8 [303, 409] 222 (Cs.at0 3) [false, false, false, false, false]
goes_at oScan swO3 := Cs.goes scanT 8 [303, 409] 222 (Cs.at0 3) [true, true]
goes_at oScan swO4 := Cs.goes scanT 8 [303, 409] 222 (Cs.at0 3) [false, false, true]
goes_at oScan swO5 := Cs.goes scanT 8 [303, 409] 222 (Cs.at0 3) [true, false, true]
goes_at oScan swO6 := Cs.goes scanT 8 [303, 409] 222 (Cs.at0 3) [true, false, false, true]
goes_at oScan swO7 := Cs.goes scanT 8 [303, 409] 222 (Cs.at0 3) [false, false, false, true]
goes_at oScan swO8 := Cs.goes scanT 8 [303, 409] 222 (Cs.at0 3) [false, false, false, false, true]
goes_at oScan swCS := Cs.goes scanT 8 [410, 409] 118 (Cs.at0 3) [true]
goes_at oScan swCK := Cs.goes scanT 8 [410, 409] 118 (Cs.at0 3) [false, true]
goes_at oScan swCG := Cs.goes scanT 8 [410, 409] 118 (Cs.at0 3) [false, false]
goes_at oScan swOS := Cs.goes scanT 8 [410, 409] 303 (Cs.at0 3) [true]
goes_at oScan swOK := Cs.goes scanT 8 [410, 409] 303 (Cs.at0 3) [false, true]
goes_at oScan swOG := Cs.goes scanT 8 [410, 409] 303 (Cs.at0 3) [false, false]
end Mvmproof.Gcp
