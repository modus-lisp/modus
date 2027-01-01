import A64proof.CollRuns

/-!
# The collector's entry and its end

`entA` (0x211ae04): the registers go to the frame; are there threads?  `entB` (0x211b010): the counters.  Then the clock is read (0x211b0b0).  `entC` (0x211b0b4): the space's block, the collector's
own frame.  `entD` (0x211b324): the registers it works with, up to the first root.
`finZ` (0x211c278) is how the scan loop is left.  After it: `finA` (0x211c3ec) clears the marks of the space that is left.  `finB` (0x211c6cc) and `finC` (0x211c7a4): is a space being set up, are there old ones?  `finD` (0x211ccc8): the
two spaces change places, and the clock is read (0x211cd60).  `finE` (0x211cd64): the times and byte counts.  `finF` (0x211cf98): the registers come back.
What is between belongs to other threads, or to the old space.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
def entAW : List UInt32 := [
  0xa9b107e0, 0xa9010fe2, 0xa90217e4, 0xa9031fe6, 0xa90427e8, 0xa9052fea, 0xa90637ec, 0xa9073fee, 0xa90847f0, 0xf9004ff3, 0xf90053f4, 0xf90057f5,
  0xf9005bf6, 0xf9005ff7, 0xf90063fa, 0xf90067fb, 0xf9006bfd, 0xf9006ffe, 0xf90073fc, 0xd281b510, 0xf2a20010, 0xf9400209, 0xf100013f, 0x54000d80,
  0x91404d29, 0xf9402930, 0xf100021f, 0x54000d00]
-- with threads: which CPU this is, and whether another thread has asked everyone to stop
def entHW : List UInt32 := [
  0xd29ffd0d, 0xf2a2000d, 0xd53bd050, 0x8b1001ad, 0xf94001ad, 0xf94009ad, 0xd37ae5ae, 0x8b0901ce, 0x910401ce, 0x910009ad, 0xd281f90b, 0xf2a2000b,
  0xc8dffd6c, 0xf100019f, 0x540006c0, 0xeb0d019f, 0x54000680]
-- nobody has: has the thread asked for a collection?
def entIW : List UInt32 := [0xf100033f, 0x54000441]
-- it has not, and its limit is 0; or it has waited and x24 is another: is there room now?
def bakW : List UInt32 := [
  0xd281ff10, 0xf2a20010, 0xb840020f, 0xf10001ff, 0x54000180, 0xd29ffd0f, 0xf2a2000f, 0xd53bd050, 0x8b1001ef, 0xf94001ef, 0xf94009ef, 0xd37ef5ef,
  0xd281e110, 0xf2a20010, 0x8b0f0210, 0x14000003, 0xd281e110, 0xf2a20010, 0xf940020f, 0xf10001ff, 0x54000061, 0xd280080f, 0xf2a2000f, 0xf9401df9,
  0x9341ff39, 0x14000005, 0xf94043f0, 0xcb0d0210, 0x8b180210, 0xf90043f0, 0xf94043f0, 0xeb19021f, 0x5400fd43]
def entBW : List UInt32 := [
  0xd28ac510, 0xf2a20010, 0xd53bd051, 0x8b110210, 0xd2800031, 0xf9000211, 0xd281dc0a, 0xf2a2000a, 0xc85ffd4b, 0x9100056b, 0xc80cfd4b, 0x35ffffac,
  0xf100097f, 0x540000e3, 0xd281dd0a, 0xf2a2000a, 0xc85ffd4b, 0x9100056b, 0xc80cfd4b, 0x35ffffac, 0xd281de0a, 0xf2a2000a, 0xf940014d, 0xf10001bf,
  0x54000200, 0xd281dc0a, 0xf2a2000a]
def entCW : List UInt32 := [
  0xd37ff929, 0xd29fe010, 0xf2a20010, 0xf9000209, 0xd281ff10, 0xf2a20010, 0xb8400211, 0xf100023f, 0x54000180, 0xd29ffd11, 0xf2a20011, 0xd53bd050,
  0x8b100231, 0xf9400231, 0xf9400a31, 0xd37ef631, 0xd281e110, 0xf2a20010, 0x8b110210, 0x14000003, 0xd281e110, 0xf2a20010, 0xf9400211, 0xf100023f,
  0x54000061, 0xd2800811, 0xf2a20011, 0xd10103ff, 0xf9000bff, 0xd281b510, 0xf2a20010, 0xf9400209, 0xf100013f, 0x54000f60, 0x91404d29, 0xf9402930,
  0xf100021f, 0x54000ee0, 0xd280080a, 0xf2a2000a, 0xeb0a023f, 0x54000e61]
def entDW : List UInt32 := [
  0xd28ac609, 0xf2a20009, 0xd53bd04a, 0x8b0a0129, 0xf940012a, 0xb400008a, 0xf900013f, 0xd2800109, 0xf9400129, 0xf9400233, 0x9341fe73, 0xf9400636,
  0x9341fed6, 0xaa1603f5, 0xf9400a39, 0x9341ff39, 0x8b190274, 0xf9400e37, 0x9341fef7, 0xd281c010, 0xf2a20010, 0xf940021b, 0x9341ff7b, 0xd281c310,
  0xf2a20010, 0xf940021c, 0x9341ff9c, 0xd28000e5, 0xd2800026, 0xd281c807, 0xf2a20007, 0xf94000e7, 0x9341fce7, 0xd2800003, 0xd2800008, 0xd2800002,
  0xd281ff11, 0xf2a20011, 0xb8400230, 0xf100021f, 0x54000180, 0xd29ffd10, 0xf2a20010, 0xd53bd051, 0x8b110210, 0xf9400210, 0xf9400a10, 0xd37ef610,
  0xd281e111, 0xf2a20011, 0x8b100231, 0x14000003, 0xd281e111, 0xf2a20011, 0xf9400230, 0xf100021f, 0x54000061, 0xd2800810, 0xf2a20010, 0xd280080a,
  0xf2a2000a, 0xeb0a021f, 0x54000501, 0xd281b10c, 0xf2a2000c, 0xf940018c, 0xf100019f, 0x54000460, 0x91001d8c, 0xd2819c0d, 0xf2a2000d, 0xf94001ad,
  0xf10001bf, 0x540003a0, 0xf9400d8e, 0xf10005df, 0x54000100, 0xf10011df, 0x540000c0, 0xf9401d8f, 0xf10001ff, 0x540002a0, 0xf9400983, 0x14000004,
  0x910019ce, 0xf9000d8e]
def finZW : List UInt32 := [
  0xaa1a03e0, 0xaa0103fa, 0xeb08035f, 0x54000b42]
def finAW : List UInt32 := [
  0xaa1a03e1, 0xeb15001f, 0x54ffe8a3, 0xeb08003f, 0x54ffe863, 0xd281ff11, 0xf2a20011, 0xb8400230, 0xf100021f, 0x54000180, 0xd29ffd10, 0xf2a20010,
  0xd53bd051, 0x8b110210, 0xf9400210, 0xf9400a10, 0xd37ef610, 0xd281e111, 0xf2a20011, 0x8b100231, 0x14000003, 0xd281e111, 0xf2a20011, 0xf9400230,
  0xf100021f, 0x54000061, 0xd2800810, 0xf2a20010, 0xd280080a, 0xf2a2000a, 0xeb0a021f, 0x540001a1, 0xd281b10c, 0xf2a2000c, 0xf940018c, 0xf100019f,
  0x54000100, 0x91001d8c, 0xf9400d8d, 0xf10009bf, 0x54000060, 0xf10015bf, 0x54000041, 0xf9400599, 0xcb1b0269, 0xd347fd29, 0x8b090389, 0xd347ff2a,
  0x8b0a012a, 0xd1001d4b, 0xeb0b013f, 0x54000082, 0xf900013f, 0x91002129, 0x17fffffc, 0xeb0a013f, 0x54000082, 0x3900013f, 0x91000529, 0x17fffffc,
  0xd281c80c, 0xf2a2000c, 0xf940018c, 0x9341fd8c, 0xcb1b0269, 0xd347fd29, 0x8b090189, 0xd347ff2a, 0x8b0a012a, 0xd1001d4b, 0xeb0b013f, 0x54000082,
  0xf900013f, 0x91002129, 0x17fffffc, 0xeb0a013f, 0x54000082, 0x3900013f, 0x91000529, 0x17fffffc, 0xf100011f, 0x54000ce0]
def finBW : List UInt32 := [
  0xd281ff11, 0xf2a20011, 0xb8400230, 0xf100021f, 0x54000180, 0xd29ffd10, 0xf2a20010, 0xd53bd051, 0x8b110210, 0xf9400210, 0xf9400a10, 0xd37ef610,
  0xd281e111, 0xf2a20011, 0x8b100231, 0x14000003, 0xd281e111, 0xf2a20011, 0xf9400230, 0xf100021f, 0x54000061, 0xd2800810, 0xf2a20010, 0xd280080a,
  0xf2a2000a, 0xeb0a021f, 0x54000381, 0xd2819110, 0xf2a20010, 0xf9400209, 0x9341fd29, 0xeb13013f, 0x540002c1]
def finCW : List UInt32 := [
  0xd281ff11, 0xf2a20011, 0xb8400230, 0xf100021f, 0x54000180, 0xd29ffd10, 0xf2a20010, 0xd53bd051, 0x8b110210, 0xf9400210, 0xf9400a10, 0xd37ef610,
  0xd281e111, 0xf2a20011, 0x8b100231, 0x14000003, 0xd281e111, 0xf2a20011, 0xf9400230, 0xf100021f, 0x54000061, 0xd2800810, 0xf2a20010, 0xd280080a,
  0xf2a2000a, 0xeb0a021f, 0x540025e1, 0xd281b10c, 0xf2a2000c, 0xf940018c, 0xf100019f, 0x54002540]
def finDW : List UInt32 := [
  0xd281ff11, 0xf2a20011, 0xb8400230, 0xf100021f, 0x54000180, 0xd29ffd10, 0xf2a20010, 0xd53bd051, 0x8b110210, 0xf9400210, 0xf9400a10, 0xd37ef610,
  0xd281e111, 0xf2a20011, 0x8b100231, 0x14000003, 0xd281e111, 0xf2a20011, 0xf9400230, 0xf100021f, 0x54000061, 0xd2800810, 0xf2a20010, 0xd37ffac9,
  0xf9000209, 0xd37ffa69, 0xf9000609, 0xaa1503f8, 0xd344ff29, 0xd2a0200a, 0xeb0a013f, 0x54000043, 0xaa0a03e9, 0x8b1902d9, 0xcb090339, 0xf9401209,
  0x91000929, 0xf9001209]
def finEW : List UInt32 := [
  0xd37ff929, 0xd29fe010, 0xf2a20010, 0xf940020a, 0xcb0a012b, 0xd29fe310, 0xf2a20010, 0xf900020b, 0xd29fe110, 0xf2a20010, 0xf940020a, 0x8b0b014a,
  0xf900020a, 0xd29fe210, 0xf2a20010, 0xf940020a, 0xeb0b015f, 0x54000042, 0xf900020b, 0xcb1602ac, 0xd37ff98c, 0xd29fe510, 0xf2a20010, 0xf900020c,
  0xd29fe410, 0xf2a20010, 0xf940020a, 0x8b0c014a, 0xf900020a, 0xd28ac510, 0xf2a20010, 0xd53bd051, 0x8b110210, 0xf900021f, 0xf9400bea, 0xf100055f,
  0x54000d21]
def finFW : List UInt32 := [
  0x910103ff, 0xd281dc0a, 0xf2a2000a, 0xc85ffd4b, 0xd100056b, 0xc80cfd4b, 0x35ffffac, 0xf94073fc, 0xf9406ffe, 0xf9406bfd, 0xf94067fb, 0xf94063fa,
  0xf9405ff7, 0xf9405bf6, 0xf94057f5, 0xf94053f4, 0xf9404ff3, 0xa94847f0, 0xa9473fee, 0xa94637ec, 0xa9452fea, 0xa94427e8, 0xa9431fe6, 0xa94217e4,
  0xa9410fe2, 0xa8cf07e0, 0xd65f03c0]
def entAT : List I := dec_lit% entAW
def entHT : List I := dec_lit% entHW
def entIT : List I := dec_lit% entIW
def bakT : List I := dec_lit% bakW
def entBT : List I := dec_lit% entBW
def entCT : List I := dec_lit% entCW
def entDT : List I := dec_lit% entDW
def finZT : List I := dec_lit% finZW
def finAT : List I := dec_lit% finAW
def finBT : List I := dec_lit% finBW
def finCT : List I := dec_lit% finCW
def finDT : List I := dec_lit% finDW
def finET : List I := dec_lit% finEW
def finFT : List I := dec_lit% finFW
set_option maxRecDepth 100000 in
theorem entA_dec : decAll entAW = some entAT := by unfold entAT; exact rfl
set_option maxRecDepth 100000 in
theorem entH_dec : decAll entHW = some entHT := by unfold entHT; exact rfl
theorem entI_dec : decAll entIW = some entIT := by unfold entIT; exact rfl
set_option maxRecDepth 100000 in
theorem bak_dec : decAll bakW = some bakT := by unfold bakT; exact rfl
set_option maxRecDepth 100000 in
theorem entB_dec : decAll entBW = some entBT := by unfold entBT; exact rfl
set_option maxRecDepth 100000 in
theorem entC_dec : decAll entCW = some entCT := by unfold entCT; exact rfl
set_option maxRecDepth 100000 in
theorem entD_dec : decAll entDW = some entDT := by unfold entDT; exact rfl
set_option maxRecDepth 100000 in
theorem finZ_dec : decAll finZW = some finZT := by unfold finZT; exact rfl
set_option maxRecDepth 100000 in
theorem finA_dec : decAll finAW = some finAT := by unfold finAT; exact rfl
set_option maxRecDepth 100000 in
theorem finB_dec : decAll finBW = some finBT := by unfold finBT; exact rfl
set_option maxRecDepth 100000 in
theorem finC_dec : decAll finCW = some finCT := by unfold finCT; exact rfl
set_option maxRecDepth 100000 in
theorem finD_dec : decAll finDW = some finDT := by unfold finDT; exact rfl
set_option maxRecDepth 100000 in
theorem finE_dec : decAll finEW = some finET := by unfold finET; exact rfl
set_option maxRecDepth 100000 in
theorem finF_dec : decAll finFW = some finFT := by unfold finFT; exact rfl

/-! ## The entry's runs

The way depends on whether threads have been started.  The space's block is looked up in seven places; `…t` is the way with threads: the CPU's number is in a block of the thread's window, and the
block's address in a table by that number. -/

-- the registers go to the frame
goes_def eA := Cs.goes entAT [19] 0 Cs.init []
-- no thread table; or one, in use
goes_def eAo := Cs.goes entAT [131] 19 Cs.init [true]
goes_def eAt := Cs.goes entAT [28] 19 Cs.init [false, false]
-- nobody has asked all to stop, and the thread has asked for a collection
goes_def eH := Cs.goes entHT [68] 0 Cs.init [true]
goes_def eI := Cs.goes entIT [35] 0 Cs.init [true]
-- one more collects; none before it; no test is on
goes_def eB := Cs.goes entBT [40] 0 Cs.init [true, true]
-- the time; the space's block; a word of the collector's own; the thread table again
goes_def eC := Cs.goes entCT [4] 0 Cs.init []
goes_def eCo := Cs.goes entCT [27] 4 Cs.init [true, false]
goes_def eCt := Cs.goes entCT [27] 4 Cs.init [false, true]
goes_def eCs := Cs.goes entCT [31] 27 Cs.init []
goes_def eEo := Cs.goes entCT [156] 31 Cs.init [true]
goes_def eEt := Cs.goes entCT [156] 31 Cs.init [false, false, true]
-- the registers, and the block again; no old space, or not the first one's block
goes_def eDo := Cs.goes entDT [59] 0 Cs.init [true, true, false]
goes_def eDt := Cs.goes entDT [59] 0 Cs.init [true, false, true]
goes_def eFo := Cs.goes entDT [102] 59 Cs.init [false, true]
goes_def eFt := Cs.goes entDT [102] 59 Cs.init [true]

/-- The words of a list, written one after the other, the last first. -/
def nest : List (Nat × Ex × Ex) → Ex
  | [] => .mem 0
  | (_, a, v) :: l => .wr (nest l) a v 8

/-! ## The end's runs -/

goes_def gZ := Cs.goes finZT [93] 0 Cs.c0 []
-- nothing is left to scan; the block; no old space, or not the first one's block; from where to where the start marks are cleared
goes_def gA := Cs.goes finAT [5] 0 Cs.c0 [false]
goes_def gAo := Cs.goes finAT [28] 5 Cs.c0 [true, false]
goes_def gAt := Cs.goes finAT [28] 5 Cs.c0 [false, true]
goes_def gPo := Cs.goes finAT [50] 28 Cs.c0 [false, true]
goes_def gPt := Cs.goes finAT [50] 28 Cs.c0 [true]
-- the same for the cons marks
goes_def gB := Cs.goes finAT [70] 60 Cs.c0 []
goes_def gC := Cs.goes finAT [184] 80 Cs.c0 []
-- a round of the clearing: 8 bytes, then 1
goes_def gL0 := Cs.goes finAT [55, 50] 50 Cs.c0 [true]
goes_def gL1 := Cs.goes finAT [55, 50] 50 Cs.c0 [false]
goes_def gM0 := Cs.goes finAT [60, 55] 55 Cs.c0 [true]
goes_def gM1 := Cs.goes finAT [60, 55] 55 Cs.c0 [false]
goes_def gN0 := Cs.goes finAT [75, 70] 70 Cs.c0 [true]
goes_def gN1 := Cs.goes finAT [75, 70] 70 Cs.c0 [false]
goes_def gO0 := Cs.goes finAT [80, 75] 75 Cs.c0 [true]
goes_def gO1 := Cs.goes finAT [80, 75] 75 Cs.c0 [false]
-- no space is being set up; there are no old ones
goes_def gDo := Cs.goes finBT [23] 0 Cs.c0 [true, false]
goes_def gDt := Cs.goes finBT [23] 0 Cs.c0 [false, true]
goes_def gQo := Cs.goes finBT [54] 23 Cs.c0 [false, true]
goes_def gQt := Cs.goes finBT [54] 23 Cs.c0 [true]
goes_def gEo := Cs.goes finCT [23] 0 Cs.c0 [true, false]
goes_def gEt := Cs.goes finCT [23] 0 Cs.c0 [false, true]
goes_def gRo := Cs.goes finCT [329] 23 Cs.c0 [false, true]
goes_def gRt := Cs.goes finCT [329] 23 Cs.c0 [true]
-- the swap: what is kept free is a 16th of the space, or 16 MB
goes_def gSo := Cs.goes finDT [23] 0 Cs.c0 [true, false]
goes_def gSt := Cs.goes finDT [23] 0 Cs.c0 [false, true]
goes_def gF := Cs.goes finDT [38] 23 Cs.c0 [true]
goes_def gG := Cs.goes finDT [38] 23 Cs.c0 [false]
-- the times: the longest so far, or not
goes_def gH := Cs.goes finET [141] 0 Cs.init [true, true]
goes_def gI := Cs.goes finET [141] 0 Cs.init [false, true]
-- the registers
goes_def gJ := Cs.goes finFT [26] 0 Cs.init []

/-- The word x28 points at: a branch to the entry. -/
def trampW : UInt32 := 0x140004FF
theorem tramp_dec : decode trampW.toNat = some (.b 1279) := by decide

/-! What each of them touches (`Touch.lean`), in order. -/
touch_def eAT := Cs.goesT entAT [19] 0 Cs.init []
touch_def eAoT := Cs.goesT entAT [131] 19 Cs.init [true]
touch_def eAtT := Cs.goesT entAT [28] 19 Cs.init [false, false]
touch_def eHT := Cs.goesT entHT [68] 0 Cs.init [true]
touch_def eIT := Cs.goesT entIT [35] 0 Cs.init [true]
touch_def eBT := Cs.goesT entBT [40] 0 Cs.init [true, true]
touch_def eCT := Cs.goesT entCT [4] 0 Cs.init []
touch_def eCoT := Cs.goesT entCT [27] 4 Cs.init [true, false]
touch_def eCtT := Cs.goesT entCT [27] 4 Cs.init [false, true]
touch_def eCsT := Cs.goesT entCT [31] 27 Cs.init []
touch_def eEoT := Cs.goesT entCT [156] 31 Cs.init [true]
touch_def eEtT := Cs.goesT entCT [156] 31 Cs.init [false, false, true]
touch_def eDoT := Cs.goesT entDT [59] 0 Cs.init [true, true, false]
touch_def eDtT := Cs.goesT entDT [59] 0 Cs.init [true, false, true]
touch_def eFoT := Cs.goesT entDT [102] 59 Cs.init [false, true]
touch_def eFtT := Cs.goesT entDT [102] 59 Cs.init [true]
touch_def gZT := Cs.goesT finZT [93] 0 Cs.c0 []
touch_def gAT := Cs.goesT finAT [5] 0 Cs.c0 [false]
touch_def gAoT := Cs.goesT finAT [28] 5 Cs.c0 [true, false]
touch_def gAtT := Cs.goesT finAT [28] 5 Cs.c0 [false, true]
touch_def gPoT := Cs.goesT finAT [50] 28 Cs.c0 [false, true]
touch_def gPtT := Cs.goesT finAT [50] 28 Cs.c0 [true]
touch_def gBT := Cs.goesT finAT [70] 60 Cs.c0 []
touch_def gCT := Cs.goesT finAT [184] 80 Cs.c0 []
touch_def gL0T := Cs.goesT finAT [55, 50] 50 Cs.c0 [true]
touch_def gL1T := Cs.goesT finAT [55, 50] 50 Cs.c0 [false]
touch_def gM0T := Cs.goesT finAT [60, 55] 55 Cs.c0 [true]
touch_def gM1T := Cs.goesT finAT [60, 55] 55 Cs.c0 [false]
touch_def gN0T := Cs.goesT finAT [75, 70] 70 Cs.c0 [true]
touch_def gN1T := Cs.goesT finAT [75, 70] 70 Cs.c0 [false]
touch_def gO0T := Cs.goesT finAT [80, 75] 75 Cs.c0 [true]
touch_def gO1T := Cs.goesT finAT [80, 75] 75 Cs.c0 [false]
touch_def gDoT := Cs.goesT finBT [23] 0 Cs.c0 [true, false]
touch_def gDtT := Cs.goesT finBT [23] 0 Cs.c0 [false, true]
touch_def gQoT := Cs.goesT finBT [54] 23 Cs.c0 [false, true]
touch_def gQtT := Cs.goesT finBT [54] 23 Cs.c0 [true]
touch_def gEoT := Cs.goesT finCT [23] 0 Cs.c0 [true, false]
touch_def gEtT := Cs.goesT finCT [23] 0 Cs.c0 [false, true]
touch_def gRoT := Cs.goesT finCT [329] 23 Cs.c0 [false, true]
touch_def gRtT := Cs.goesT finCT [329] 23 Cs.c0 [true]
touch_def gSoT := Cs.goesT finDT [23] 0 Cs.c0 [true, false]
touch_def gStT := Cs.goesT finDT [23] 0 Cs.c0 [false, true]
touch_def gFT := Cs.goesT finDT [38] 23 Cs.c0 [true]
touch_def gGT := Cs.goesT finDT [38] 23 Cs.c0 [false]
touch_def gHT := Cs.goesT finET [141] 0 Cs.init [true, true]
touch_def gIT := Cs.goesT finET [141] 0 Cs.init [false, true]
touch_def gJT := Cs.goesT finFT [26] 0 Cs.init []
end A64proof.Gcr
