import A64proof.CollStop

/-!
# The collector lets the other threads go

After the counters (`finE`), when others were stopped.  `evaW` (0x211cdf8): the lock arena has been emptied, so its marks and its bytes are cleared, and it and the 16 slices of it begin anew.
`relW` (0x211cf04): the first thread's space has the caller's frontier and limit in its block, and the flag at 0x10000FC8 is cleared.  `popW` (0x211cf8c): the registers that were kept meanwhile.
What is left out: a thread waits for the flag, and is woken.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
def evaW : List UInt32 := [
  0xf94003e9, 0xf940452d, 0xf10001bf, 0x54000800, 0xf940412c, 0xf940412c, 0xf940452d, 0xd281c00e, 0xf2a2000e, 0xf94001ce, 0x9341fdce, 0xd281c30f, 0xf2a2000f, 0xf94001ef,
  0x9341fdef, 0xcb0e018c, 0xd347fd8c, 0xcb0e01ad, 0xd347fdad, 0x8b0f018c, 0x8b0f01ad, 0xeb0d019f, 0x54000082, 0xf900019f, 0x9100218c, 0x17fffffc, 0xf940412c, 0xf940452d,
  0xd281c00e, 0xf2a2000e, 0xf94001ce, 0x9341fdce, 0xd281c80f, 0xf2a2000f, 0xf94001ef, 0x9341fdef, 0xcb0e018c, 0xd347fd8c, 0xcb0e01ad, 0xd347fdad, 0x8b0f018c, 0x8b0f01ad,
  0xeb0d019f, 0x54000082, 0xf900019f, 0x9100218c, 0x17fffffc, 0xf940412c, 0xf940452d, 0xeb0d019f, 0x54000082, 0xf900019f, 0x9100218c, 0x17fffffc, 0xf9402d2b, 0x91402d6b,
  0x9120016b, 0xf940412c, 0xf902056c, 0xd280020a, 0xf900197f, 0xf9001d7f, 0x9101016b, 0xd100054a, 0xf100015f, 0x54ffff61, 0xf900453f]
def relW : List UInt32 := [
  0xd280080b, 0xf2a2000b, 0xd37ffb0c, 0xf900196c, 0xd37ffb2c, 0xf9001d6c, 0xd280080c, 0xf2a2000c, 0xf940118c, 0xd28a020b, 0xf2a2000b, 0xd53bd04a, 0x8b0a016b, 0xf900016c,
  0xd281f90b, 0xf2a2000b, 0xd5033bbf, 0xf900017f, 0xd5033bbf, 0xf94003ec, 0x9103218c, 0xa9bf07e0, 0xa9bf0fe2, 0xa9bf27e8, 0xf940018a, 0xf100015f, 0x54000100]
def popW : List UInt32 := [
  0xa8c127e8, 0xa8c10fe2, 0xa8c107e0]

def evaT : List I := dec_lit% evaW
def relT : List I := dec_lit% relW
def popT : List I := dec_lit% popW
set_option maxRecDepth 100000 in
theorem eva_dec : decAll evaW = some evaT := by unfold evaT; exact rfl
set_option maxRecDepth 100000 in
theorem rel_dec : decAll relW = some relT := by unfold relT; exact rfl
set_option maxRecDepth 100000 in
theorem pop_dec : decAll popW = some popT := by unfold popT; exact rfl

-- others are stopped: the times, as before, but not to the end yet
goes_def gHs := Cs.goes finET [37] 0 Cs.init [true, false]
goes_def gIs := Cs.goes finET [37] 0 Cs.init [false, false]
-- the arena was not emptied; or it was: from where to where its start marks are, and its cons marks, and it
goes_def vF := Cs.goes evaT [67] 0 Cs.init [true]
goes_def vU := Cs.goes evaT [21] 0 Cs.init [false]
goes_def vV := Cs.goes evaT [42] 26 Cs.init []
goes_def vW := Cs.goes evaT [49] 47 Cs.init []
-- a round of the clearing, and its end
goes_def vA0 := Cs.goes evaT [26, 21] 21 Cs.init [true]
goes_def vA1 := Cs.goes evaT [26, 21] 21 Cs.init [false]
goes_def vB0 := Cs.goes evaT [47, 42] 42 Cs.init [true]
goes_def vB1 := Cs.goes evaT [47, 42] 42 Cs.init [false]
goes_def vC0 := Cs.goes evaT [54, 49] 49 Cs.init [true]
goes_def vC1 := Cs.goes evaT [54, 49] 49 Cs.init [false]
-- the slices: one is emptied, and there are more, or not; the arena's end is forgotten
goes_def vX := Cs.goes evaT [60] 54 Cs.init []
goes_def vS1 := Cs.goes evaT [66, 60] 60 Cs.init [false]
goes_def vS0 := Cs.goes evaT [66, 60] 60 Cs.init [true]
goes_def vY := Cs.goes evaT [67] 66 Cs.init []
-- the flag is cleared; nobody waits
goes_def vR := Cs.goes relT [34] 0 Cs.init [true]
goes_def vP := Cs.goes popT [3] 0 Cs.init []

-- and what each of them touches
touch_def gHsT := Cs.goesT finET [37] 0 Cs.init [true, false]
touch_def gIsT := Cs.goesT finET [37] 0 Cs.init [false, false]
touch_def vFT := Cs.goesT evaT [67] 0 Cs.init [true]
touch_def vUT := Cs.goesT evaT [21] 0 Cs.init [false]
touch_def vVT := Cs.goesT evaT [42] 26 Cs.init []
touch_def vWT := Cs.goesT evaT [49] 47 Cs.init []
touch_def vA0T := Cs.goesT evaT [26, 21] 21 Cs.init [true]
touch_def vA1T := Cs.goesT evaT [26, 21] 21 Cs.init [false]
touch_def vB0T := Cs.goesT evaT [47, 42] 42 Cs.init [true]
touch_def vB1T := Cs.goesT evaT [47, 42] 42 Cs.init [false]
touch_def vC0T := Cs.goesT evaT [54, 49] 49 Cs.init [true]
touch_def vC1T := Cs.goesT evaT [54, 49] 49 Cs.init [false]
touch_def vXT := Cs.goesT evaT [60] 54 Cs.init []
touch_def vS1T := Cs.goesT evaT [66, 60] 60 Cs.init [false]
touch_def vS0T := Cs.goesT evaT [66, 60] 60 Cs.init [true]
touch_def vYT := Cs.goesT evaT [67] 66 Cs.init []
touch_def vRT := Cs.goesT relT [34] 0 Cs.init [true]
touch_def vPT := Cs.goesT popT [3] 0 Cs.init []
end A64proof.Gcr
