import A64proof.CollEnds

/-!
# The collector stops the other threads

It does so for the first thread's space, when there are other threads.  `stpA` (0x211b15c): which CPU this is, and the flag at 0x10000FC8 is taken.  `stpB` (0x211b1c4): the 16 records of the thread table are looked at one after
the other, until none says that its thread runs.  `stpC` (0x211b2c8): from where to where the lock arena is in use.
What is left out: another collector has the flag, and a thread still runs (it is waited for).
-/
namespace A64proof.Gcr
open Mvmproof A64proof
def stpAW : List UInt32 := [
  0xd29ffd0d, 0xf2a2000d, 0xd53bd050, 0x8b1001ad, 0xf94001ad, 0xf94009ad, 0xd37ae5ae, 0x8b0901ce, 0x910401ce, 0x910009ad, 0xf90003e9, 0xf90007ed,
  0xd281f90b, 0xf2a2000b, 0xc85ffd6c, 0xf100019f, 0x540000a1, 0xc80afd6d, 0xf100015f, 0x54ffff21, 0x14000006]
def stpBW : List UInt32 := [
  0xd5033bbf, 0xd280002a, 0xf9000bea, 0xf9000fff, 0xf9400fea, 0xf100415f, 0x54000762, 0xd379e14e, 0xf94003e9, 0x8b0901ce, 0x910401ce, 0x9100054a,
  0xf9000fea, 0xd37ff94a, 0xf94007ed, 0xeb0d015f, 0x54fffe80, 0x9101a1cb, 0xc8dffd6a, 0xf1000d5f, 0x54fffe01, 0xf94003e9, 0xd280002a, 0xf900612a,
  0xd5033bbf, 0xc8dffd6a, 0xf1000d5f, 0x54fffd21]
def stpCW : List UInt32 := [
  0xf94003e9, 0xf900613f, 0xf94003e9, 0xf900453f, 0xd281b80a, 0xf2a2000a, 0xb840014a, 0xf100015f, 0x540001e1, 0xf9402d2b, 0xf100017f, 0x54000180,
  0x91402d6b, 0x9130016b, 0xf940016c, 0xf940056d, 0xf100019f, 0x540000c0, 0xeb0c01bf, 0x54000080, 0x54000063, 0xf900412c, 0xf900452d]
def stpAT : List I := dec_lit% stpAW
def stpBT : List I := dec_lit% stpBW
def stpCT : List I := dec_lit% stpCW
set_option maxRecDepth 100000 in
theorem stpA_dec : decAll stpAW = some stpAT := by unfold stpAT; exact rfl
set_option maxRecDepth 100000 in
theorem stpB_dec : decAll stpBW = some stpBT := by unfold stpBT; exact rfl
set_option maxRecDepth 100000 in
theorem stpC_dec : decAll stpCW = some stpCT := by unfold stpCT; exact rfl

-- there are others, and it is the first one's space
goes_def eEs := Cs.goes entCT [42] 31 Cs.init [false, false, false]
-- no one has the flag; it is taken
goes_def sA := Cs.goes stpAT [26] 0 Cs.init [false]
-- the loop's counter is 0; a round: its own record, that of a thread that does not run; the end
goes_def sB := Cs.goes stpBT [4] 0 Cs.init []
goes_def sLo := Cs.goes stpBT [4, 65] 4 Cs.init [false, true]
goes_def sLn := Cs.goes stpBT [4, 65] 4 Cs.init [false, false, true]
goes_def sLe := Cs.goes stpBT [4, 65] 4 Cs.init [true]
-- the arena, said to be empty
goes_def sCa := Cs.goes stpCT [2] 0 Cs.init []
goes_def sC := Cs.goes stpCT [4] 2 Cs.init []
-- the lock is held; there is no arena; it has not begun; it is empty; its end is before its beginning; it is in use
goes_def sD0 := Cs.goes stpCT [23] 4 Cs.init [true]
goes_def sD1 := Cs.goes stpCT [23] 4 Cs.init [false, true]
goes_def sD2 := Cs.goes stpCT [23] 4 Cs.init [false, false, true]
goes_def sD3 := Cs.goes stpCT [23] 4 Cs.init [false, false, false, true]
goes_def sD4 := Cs.goes stpCT [23] 4 Cs.init [false, false, false, false, true]
goes_def sD5 := Cs.goes stpCT [23] 4 Cs.init [false, false, false, false, false]

-- and what each of them touches
touch_def eEsT := Cs.goesT entCT [42] 31 Cs.init [false, false, false]
touch_def sAT := Cs.goesT stpAT [26] 0 Cs.init [false]
touch_def sBT := Cs.goesT stpBT [4] 0 Cs.init []
touch_def sLoT := Cs.goesT stpBT [4, 65] 4 Cs.init [false, true]
touch_def sLnT := Cs.goesT stpBT [4, 65] 4 Cs.init [false, false, true]
touch_def sLeT := Cs.goesT stpBT [4, 65] 4 Cs.init [true]
touch_def sCaT := Cs.goesT stpCT [2] 0 Cs.init []
touch_def sCT := Cs.goesT stpCT [4] 2 Cs.init []
touch_def sD0T := Cs.goesT stpCT [23] 4 Cs.init [true]
touch_def sD1T := Cs.goesT stpCT [23] 4 Cs.init [false, true]
touch_def sD2T := Cs.goesT stpCT [23] 4 Cs.init [false, false, true]
touch_def sD3T := Cs.goesT stpCT [23] 4 Cs.init [false, false, false, true]
touch_def sD4T := Cs.goesT stpCT [23] 4 Cs.init [false, false, false, false, true]
touch_def sD5T := Cs.goesT stpCT [23] 4 Cs.init [false, false, false, false, false]
end A64proof.Gcr
