import A64proof.CollRuns

/-!
# Where the roots are looked at

`rootW` (0x211b4bc to 0x211b6b0 in the image): the stack from word 43, eight fixed words from 49, the extra values from 73, the bindings from 94; at the end the
question whether other threads are stopped.  `gapW` (0x211bb44 to 0x211bbc8): is there an old space?  Without one, on to the scan loop (`loopW`), which follows.
`scan_word` is called from words 46, 51 to 72, 90 and 117; a run stops there.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
def rootW : List UInt32 := [
  0xd281ff10, 0xf2a20010, 0xb8400211, 0xf100023f, 0x54000180, 0xd29ffd11, 0xf2a20011, 0xd53bd050, 0x8b100231, 0xf9400231, 0xf9400a31, 0xd37ef631,
  0xd281e110, 0xf2a20010, 0x8b110210, 0x14000003, 0xd281e110, 0xf2a20010, 0xf9400211, 0xf100023f, 0x54000061, 0xd2800811, 0xf2a20011, 0xf9400bea,
  0xf100015f, 0x540000e0, 0xf94003e9, 0xf94007ea, 0xd100094a, 0xd37ae54a, 0x8b09014a, 0xf940bd57, 0xf940163a, 0x9341ff5a, 0xf100035f, 0x540000e0,
  0xcb1a02e9, 0xd2a0200a, 0xeb09015f, 0x54000082, 0xaa1703fa, 0x14000002, 0x910003fa, 0xeb17035f, 0x540000a2, 0xaa1a03e9, 0x97fff926, 0x9100235a,
  0x17fffffb, 0xd281f409, 0xf2a20009, 0x97fff921, 0xd281f609, 0xf2a20009, 0x97fff91e, 0xd2801009, 0xf2a20009, 0x97fff91b, 0xd2801109, 0xf2a20009,
  0x97fff918, 0xd2802909, 0xf2a20009, 0x97fff915, 0xd2802e09, 0xf2a20009, 0x97fff912, 0xd281fa09, 0xf2a20009, 0x97fff90f, 0xd281b109, 0xf2a20009,
  0x97fff90c, 0xd2801210, 0xf2a20010, 0xd53bd049, 0x8b090210, 0xf940021a, 0x9341ff5a, 0xd100075a, 0xf100035f, 0x540001ad, 0xf100435f, 0x5400016c,
  0xd2801309, 0xf2a20009, 0xd53bd050, 0x8b100129, 0xf100035f, 0x540000ad, 0x97fff8fa, 0x91002129, 0xd100075a, 0x17fffffb, 0xd53bd04a, 0xf100015f,
  0x54000101, 0xd281ac0a, 0xf2a2000a, 0xf940014a, 0xd348fd4a, 0xd378dd4a, 0xf100015f, 0x54000260, 0xd2a20009, 0x8b0a0129, 0xf9462d3a, 0x9341ff5a,
  0xf100035f, 0x540001ad, 0xf946312a, 0x9341fd4a, 0xf100015f, 0x54000060, 0x91002149, 0x14000002, 0x9131e129, 0x97fff8df, 0x91004129, 0xd100075a,
  0xf100035f, 0x54ffff8c, 0xf9400bea, 0xf100015f, 0x540024c0]

def gapW : List UInt32 := [
  0xd281ff11, 0xf2a20011, 0xb8400230, 0xf100021f, 0x54000180, 0xd29ffd10, 0xf2a20010, 0xd53bd051, 0x8b110210, 0xf9400210, 0xf9400a10, 0xd37ef610,
  0xd281e111, 0xf2a20011, 0x8b100231, 0x14000003, 0xd281e111, 0xf2a20011, 0xf9400230, 0xf100021f, 0x54000061, 0xd2800810, 0xf2a20010, 0xd280080a,
  0xf2a2000a, 0xeb0a021f, 0x540029e1, 0xd2819910, 0xf2a20010, 0xf9400209, 0x9341fd29, 0xf100013f, 0x54002920]

def rootT : List I := dec_lit% rootW
def gapT : List I := dec_lit% gapW

set_option maxRecDepth 100000 in
theorem root_dec : decAll rootW = some rootT := by unfold rootT; exact rfl
set_option maxRecDepth 100000 in
theorem gap_dec : decAll gapW = some gapT := by unfold gapT; exact rfl

-- the space's block: the first one, or with threads this CPU's
goes_def rtG0 := Cs.goes rootT [23] 0 Cs.c0 [true, false]
goes_def rtG1 := Cs.goes rootT [23] 0 Cs.c0 [false, true]
-- where the stack begins
goes_def rtB0 := Cs.goes rootT [43] 23 Cs.c0 [true, true]
goes_def rtB1 := Cs.goes rootT [43] 23 Cs.c0 [true, false, true]
goes_def rtB2 := Cs.goes rootT [43] 23 Cs.c0 [true, false, false]
-- a word of it
goes_def rtS0 := Cs.goes rootT [49, 46] 43 Cs.c0 [true]
goes_def rtS1 := Cs.goes rootT [49, 46] 43 Cs.c0 [false]
goes_def rtS2 := Cs.goes rootT [43] 47 Cs.c0 []
-- the fixed words
goes_def rtF0 := Cs.goes rootT [51] 49 Cs.c0 []
goes_def rtF1 := Cs.goes rootT [54] 52 Cs.c0 []
goes_def rtF2 := Cs.goes rootT [57] 55 Cs.c0 []
goes_def rtF3 := Cs.goes rootT [60] 58 Cs.c0 []
goes_def rtF4 := Cs.goes rootT [63] 61 Cs.c0 []
goes_def rtF5 := Cs.goes rootT [66] 64 Cs.c0 []
goes_def rtF6 := Cs.goes rootT [69] 67 Cs.c0 []
goes_def rtF7 := Cs.goes rootT [72] 70 Cs.c0 []
-- the extra values: none, too many, some; one more
goes_def rtX0 := Cs.goes rootT [94, 88] 73 Cs.c0 [true]
goes_def rtX1 := Cs.goes rootT [94, 88] 73 Cs.c0 [false, true]
goes_def rtX2 := Cs.goes rootT [94, 88] 73 Cs.c0 [false, false]
goes_def rtX3 := Cs.goes rootT [94, 90] 88 Cs.c0 [true]
goes_def rtX4 := Cs.goes rootT [94, 90] 88 Cs.c0 [false]
goes_def rtX5 := Cs.goes rootT [88] 91 Cs.c0 []
-- the bindings: the thread's window, or the first one's; none, in the window, in a block of their own
goes_def rtW0 := Cs.goes rootT [104, 122] 94 Cs.c0 [true]
goes_def rtW1 := Cs.goes rootT [104, 122] 94 Cs.c0 [false, true]
goes_def rtW2 := Cs.goes rootT [104, 122] 94 Cs.c0 [false, false]
goes_def rtV0 := Cs.goes rootT [122, 117] 104 Cs.c0 [true]
goes_def rtV1 := Cs.goes rootT [122, 117] 104 Cs.c0 [false, true]
goes_def rtV2 := Cs.goes rootT [122, 117] 104 Cs.c0 [false, false]
goes_def rtV3 := Cs.goes rootT [122, 117] 118 Cs.c0 [true]
goes_def rtV4 := Cs.goes rootT [122, 117] 118 Cs.c0 [false]
-- no thread has been stopped
goes_def rtZ := Cs.goes rootT [418] 122 Cs.c0 [true]
-- no old space
goes_def gpA0 := Cs.goes gapT [23] 0 Cs.c0 [true, false]
goes_def gpA1 := Cs.goes gapT [23] 0 Cs.c0 [false, true]
goes_def gpB0 := Cs.goes gapT [361] 23 Cs.c0 [true]
goes_def gpB1 := Cs.goes gapT [361] 23 Cs.c0 [false, true]
/-! ## What they touch -/

touch_def rtG0T := Cs.goesT rootT [23] 0 Cs.c0 [true, false]
touch_def rtG1T := Cs.goesT rootT [23] 0 Cs.c0 [false, true]
touch_def rtB0T := Cs.goesT rootT [43] 23 Cs.c0 [true, true]
touch_def rtB1T := Cs.goesT rootT [43] 23 Cs.c0 [true, false, true]
touch_def rtB2T := Cs.goesT rootT [43] 23 Cs.c0 [true, false, false]
touch_def rtS0T := Cs.goesT rootT [49, 46] 43 Cs.c0 [true]
touch_def rtS1T := Cs.goesT rootT [49, 46] 43 Cs.c0 [false]
touch_def rtS2T := Cs.goesT rootT [43] 47 Cs.c0 []
touch_def rtF0T := Cs.goesT rootT [51] 49 Cs.c0 []
touch_def rtF1T := Cs.goesT rootT [54] 52 Cs.c0 []
touch_def rtF2T := Cs.goesT rootT [57] 55 Cs.c0 []
touch_def rtF3T := Cs.goesT rootT [60] 58 Cs.c0 []
touch_def rtF4T := Cs.goesT rootT [63] 61 Cs.c0 []
touch_def rtF5T := Cs.goesT rootT [66] 64 Cs.c0 []
touch_def rtF6T := Cs.goesT rootT [69] 67 Cs.c0 []
touch_def rtF7T := Cs.goesT rootT [72] 70 Cs.c0 []
touch_def rtX0T := Cs.goesT rootT [94, 88] 73 Cs.c0 [true]
touch_def rtX1T := Cs.goesT rootT [94, 88] 73 Cs.c0 [false, true]
touch_def rtX2T := Cs.goesT rootT [94, 88] 73 Cs.c0 [false, false]
touch_def rtX3T := Cs.goesT rootT [94, 90] 88 Cs.c0 [true]
touch_def rtX4T := Cs.goesT rootT [94, 90] 88 Cs.c0 [false]
touch_def rtX5T := Cs.goesT rootT [88] 91 Cs.c0 []
touch_def rtW0T := Cs.goesT rootT [104, 122] 94 Cs.c0 [true]
touch_def rtW1T := Cs.goesT rootT [104, 122] 94 Cs.c0 [false, true]
touch_def rtW2T := Cs.goesT rootT [104, 122] 94 Cs.c0 [false, false]
touch_def rtV0T := Cs.goesT rootT [122, 117] 104 Cs.c0 [true]
touch_def rtV1T := Cs.goesT rootT [122, 117] 104 Cs.c0 [false, true]
touch_def rtV2T := Cs.goesT rootT [122, 117] 104 Cs.c0 [false, false]
touch_def rtV3T := Cs.goesT rootT [122, 117] 118 Cs.c0 [true]
touch_def rtV4T := Cs.goesT rootT [122, 117] 118 Cs.c0 [false]
touch_def rtZT := Cs.goesT rootT [418] 122 Cs.c0 [true]
touch_def gpA0T := Cs.goesT gapT [23] 0 Cs.c0 [true, false]
touch_def gpA1T := Cs.goesT gapT [23] 0 Cs.c0 [false, true]
touch_def gpB0T := Cs.goesT gapT [361] 23 Cs.c0 [true]
touch_def gpB1T := Cs.goesT gapT [361] 23 Cs.c0 [false, true]
end A64proof.Gcr
