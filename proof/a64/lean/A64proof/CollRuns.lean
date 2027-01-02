import A64proof.CollBody
import A64proof.Touch

/-!
# The collector's subroutines, run on symbols

Each `goes_def` runs a piece of `scan_word` or `copy_object` from one word to another, for one set of answers to what it asks; the kernel checks the run.
-/
namespace A64proof.Gcr
open Mvmproof A64proof

section
open Lean Meta Elab Tactic
/-- `rfl`, checked by the kernel alone. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← mkEqRefl a)
end
macro "goes_def " n:ident " := " t:term : command => `(theorem $n : $t = goes_lit% $t := by kernel_rfl)
/-- What a piece touches; the kernel checks it. -/
macro "touch_def " n:ident " := " t:term : command => `(theorem $n : $t = touch_lit% $t := by kernel_rfl)

/-- At the start of a piece: any registers, but x5 = 7, x6 = 1, and x2, x3, x8 = 0: there is no old space. -/
abbrev Cs.c0 : Cs := ⟨[.x 0, .x 1, .k 0, .k 0, .x 4, .k 7, .k 1, .x 7, .k 0, .x 9, .x 10, .x 11, .x 12, .x 13, .x 14, .x 15,
  .x 16, .x 17, .x 18, .x 19, .x 20, .x 21, .x 22, .x 23, .x 24, .x 25, .x 26, .x 27, .x 28, .x 29, .x 30, .x 31], none, .mem 0⟩

/-! ## `scan_word` -/

-- the tag
goes_def swT1 := Cs.goes scanT [8, 9] 0 Cs.c0 [true]
goes_def swT9 := Cs.goes scanT [8, 9] 0 Cs.c0 [false, true]
goes_def swT0 := Cs.goes scanT [8, 9] 0 Cs.c0 [false, false]
-- the address: in from-space, or in the lock arena
goes_def swA0 := Cs.goes scanT [29, 57] 9 Cs.c0 [false, false]
goes_def swA1 := Cs.goes scanT [29, 57] 9 Cs.c0 [true, true]
goes_def swA2 := Cs.goes scanT [29, 57] 9 Cs.c0 [true, false, true]
goes_def swA3 := Cs.goes scanT [29, 57] 9 Cs.c0 [true, false, false, true]
goes_def swA4 := Cs.goes scanT [29, 57] 9 Cs.c0 [true, false, false, false]
goes_def swB1 := Cs.goes scanT [29, 57] 9 Cs.c0 [false, true, true]
goes_def swB2 := Cs.goes scanT [29, 57] 9 Cs.c0 [false, true, false, true]
goes_def swB3 := Cs.goes scanT [29, 57] 9 Cs.c0 [false, true, false, false, true]
goes_def swB4 := Cs.goes scanT [29, 57] 9 Cs.c0 [false, true, false, false, false]
-- the same, if the word at 0x10000FC8 is another's: to the load of it, and on
goes_def swF1 := Cs.goes scanT [16, 29] 9 Cs.c0 [true]
goes_def swF2 := Cs.goes scanT [16, 29] 9 Cs.c0 [false, true]
goes_def swG1 := Cs.goes scanT [29, 57] 17 Cs.c0 [true]
goes_def swG2 := Cs.goes scanT [29, 57] 17 Cs.c0 [false, true]
goes_def swG3 := Cs.goes scanT [29, 57] 17 Cs.c0 [false, false, true]
-- the marks
goes_def swM0 := Cs.goes scanT [57, 58] 29 Cs.c0 [true]
goes_def swMc0 := Cs.goes scanT [57, 58] 29 Cs.c0 [false, true, true]
goes_def swMc1 := Cs.goes scanT [57, 58] 29 Cs.c0 [false, true, false]
goes_def swMo0 := Cs.goes scanT [57, 58] 29 Cs.c0 [false, false, true]
goes_def swMo1 := Cs.goes scanT [57, 58] 29 Cs.c0 [false, false, false]
-- after the call
goes_def swR := Cs.goes scanT [57] 55 Cs.c0 []
/-! ## `copy_object` -/

-- the first word: does it say where the copy is?
goes_def cpA0 := Cs.goes scanT [87, 184] 58 Cs.c0 [true]
goes_def cpA1 := Cs.goes scanT [87, 184] 58 Cs.c0 [false, false, true]
goes_def cpA2 := Cs.goes scanT [87, 184] 58 Cs.c0 [false, true, true]
goes_def cpA3 := Cs.goes scanT [87, 184] 58 Cs.c0 [false, true, false, true]
goes_def cpA4 := Cs.goes scanT [87, 184] 58 Cs.c0 [false, true, false, false]
goes_def cpA5 := Cs.goes scanT [87, 184] 58 Cs.c0 [false, false, false, true]
goes_def cpA6 := Cs.goes scanT [87, 184] 58 Cs.c0 [false, false, false, false, true]
goes_def cpA7 := Cs.goes scanT [87, 184] 58 Cs.c0 [false, false, false, false, false]
-- it does
goes_def cpF0 := Cs.goes scanT [192, 58] 184 Cs.c0 [true]
goes_def cpF1 := Cs.goes scanT [192, 58] 184 Cs.c0 [false, true]
-- the size
goes_def cpS0 := Cs.goes scanT [113] 87 Cs.c0 [true]
goes_def cpS1 := Cs.goes scanT [113] 87 Cs.c0 [false, true]
goes_def cpS2 := Cs.goes scanT [113] 87 Cs.c0 [false, false, true]
goes_def cpS3 := Cs.goes scanT [113] 87 Cs.c0 [false, false, false, true]
goes_def cpS4 := Cs.goes scanT [113] 87 Cs.c0 [false, false, false, false, true]
goes_def cpS5 := Cs.goes scanT [113] 87 Cs.c0 [false, false, false, false, false, true]
goes_def cpS6 := Cs.goes scanT [113] 87 Cs.c0 [false, false, false, false, false, false]
-- the place
goes_def cpP := Cs.goes scanT [151] 113 Cs.c0 [false]
-- 16 bytes more, or done
goes_def cpL1 := Cs.goes scanT [151, 156] 151 Cs.c0 [false]
goes_def cpL0 := Cs.goes scanT [151, 156] 151 Cs.c0 [true]
-- the forward, the marks
goes_def cpM1 := Cs.goes scanT [192] 156 Cs.c0 [false]
goes_def cpM0 := Cs.goes scanT [192] 156 Cs.c0 [true]
/-! ## What they touch -/

touch_def swT1T := Cs.goesT scanT [8, 9] 0 Cs.c0 [true]
touch_def swT9T := Cs.goesT scanT [8, 9] 0 Cs.c0 [false, true]
touch_def swT0T := Cs.goesT scanT [8, 9] 0 Cs.c0 [false, false]
touch_def swA0T := Cs.goesT scanT [29, 57] 9 Cs.c0 [false, false]
touch_def swA1T := Cs.goesT scanT [29, 57] 9 Cs.c0 [true, true]
touch_def swA2T := Cs.goesT scanT [29, 57] 9 Cs.c0 [true, false, true]
touch_def swA3T := Cs.goesT scanT [29, 57] 9 Cs.c0 [true, false, false, true]
touch_def swA4T := Cs.goesT scanT [29, 57] 9 Cs.c0 [true, false, false, false]
touch_def swB1T := Cs.goesT scanT [29, 57] 9 Cs.c0 [false, true, true]
touch_def swB2T := Cs.goesT scanT [29, 57] 9 Cs.c0 [false, true, false, true]
touch_def swB3T := Cs.goesT scanT [29, 57] 9 Cs.c0 [false, true, false, false, true]
touch_def swB4T := Cs.goesT scanT [29, 57] 9 Cs.c0 [false, true, false, false, false]
touch_def swF1T := Cs.goesT scanT [16, 29] 9 Cs.c0 [true]
touch_def swF2T := Cs.goesT scanT [16, 29] 9 Cs.c0 [false, true]
touch_def swG1T := Cs.goesT scanT [29, 57] 17 Cs.c0 [true]
touch_def swG2T := Cs.goesT scanT [29, 57] 17 Cs.c0 [false, true]
touch_def swG3T := Cs.goesT scanT [29, 57] 17 Cs.c0 [false, false, true]
touch_def swM0T := Cs.goesT scanT [57, 58] 29 Cs.c0 [true]
touch_def swMc0T := Cs.goesT scanT [57, 58] 29 Cs.c0 [false, true, true]
touch_def swMc1T := Cs.goesT scanT [57, 58] 29 Cs.c0 [false, true, false]
touch_def swMo0T := Cs.goesT scanT [57, 58] 29 Cs.c0 [false, false, true]
touch_def swMo1T := Cs.goesT scanT [57, 58] 29 Cs.c0 [false, false, false]
touch_def swRT := Cs.goesT scanT [57] 55 Cs.c0 []
touch_def cpA0T := Cs.goesT scanT [87, 184] 58 Cs.c0 [true]
touch_def cpA1T := Cs.goesT scanT [87, 184] 58 Cs.c0 [false, false, true]
touch_def cpA2T := Cs.goesT scanT [87, 184] 58 Cs.c0 [false, true, true]
touch_def cpA3T := Cs.goesT scanT [87, 184] 58 Cs.c0 [false, true, false, true]
touch_def cpA4T := Cs.goesT scanT [87, 184] 58 Cs.c0 [false, true, false, false]
touch_def cpA5T := Cs.goesT scanT [87, 184] 58 Cs.c0 [false, false, false, true]
touch_def cpA6T := Cs.goesT scanT [87, 184] 58 Cs.c0 [false, false, false, false, true]
touch_def cpA7T := Cs.goesT scanT [87, 184] 58 Cs.c0 [false, false, false, false, false]
touch_def cpF0T := Cs.goesT scanT [192, 58] 184 Cs.c0 [true]
touch_def cpF1T := Cs.goesT scanT [192, 58] 184 Cs.c0 [false, true]
touch_def cpS0T := Cs.goesT scanT [113] 87 Cs.c0 [true]
touch_def cpS1T := Cs.goesT scanT [113] 87 Cs.c0 [false, true]
touch_def cpS2T := Cs.goesT scanT [113] 87 Cs.c0 [false, false, true]
touch_def cpS3T := Cs.goesT scanT [113] 87 Cs.c0 [false, false, false, true]
touch_def cpS4T := Cs.goesT scanT [113] 87 Cs.c0 [false, false, false, false, true]
touch_def cpS5T := Cs.goesT scanT [113] 87 Cs.c0 [false, false, false, false, false, true]
touch_def cpS6T := Cs.goesT scanT [113] 87 Cs.c0 [false, false, false, false, false, false]
touch_def cpPT := Cs.goesT scanT [151] 113 Cs.c0 [false]
touch_def cpL1T := Cs.goesT scanT [151, 156] 151 Cs.c0 [false]
touch_def cpL0T := Cs.goesT scanT [151, 156] 151 Cs.c0 [true]
touch_def cpM1T := Cs.goesT scanT [192] 156 Cs.c0 [false]
touch_def cpM0T := Cs.goesT scanT [192] 156 Cs.c0 [true]
end A64proof.Gcr
