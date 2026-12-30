import A64proof.CollRoots
import A64proof.CollLoop

/-!
# The roots of the threads that are stopped

`recW` (0x211b6b0 to 0x211b9a4 in the image): for each of the 16 records whose thread is stopped, its stack from word 24, the values in its window from 31, its bindings from 48; then, from 77, the pieces that
threads have carved out of the first one's space.  `wkAW` (from 0x211b810): the objects of such a piece, one after the other; the numbers of its words are those of the scan loop's (`loopW`), whose code it
shares from word 11 on.  `arnW` and `wkBW`: the same for the lock arena, if it is not being emptied.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
def recW : List UInt32 := [
  0xf9000fff, 0xf9400fea, 0xf100415f, 0x54000942, 0xd379e14e, 0xf94003e9, 0x8b0901ce, 0x910401ce, 0x9100054a, 0xf9000fea, 0xd37ff94a, 0xf94007ed, 0xeb0d015f, 0x54fffe80,
  0xf94035ca, 0xf100015f, 0x54fffe20, 0xf1000d5f, 0x54fffde0, 0xf94039da, 0xf9403dca, 0xf90013ea, 0xf9401dca, 0xf9001bea, 0xf94013e9, 0xeb09035f, 0x540000a2, 0xaa1a03e9,
  0x97fff8bb, 0x9100235a, 0x17fffffa, 0xd2a20009, 0xf9401bea, 0x8b0a0129, 0xf90017e9, 0xf940493a, 0x9341ff5a, 0xd100075a, 0xf100035f, 0x5400012d, 0xf100435f, 0x540000ec,
  0x91026129, 0x97fff8ac, 0x91002129, 0xd100075a, 0xf100035f, 0x54ffff8c, 0xf94017e9, 0xd2a2000a, 0xeb0a013f, 0x54000121, 0xd281ac0b, 0xf2a2000b, 0xf940016b, 0xd348fd6b,
  0xd378dd6b, 0xf100017f, 0x54000240, 0x8b0b0129, 0xf9462d3a, 0x9341ff5a, 0xf100035f, 0x540001ad, 0xf946312a, 0x9341fd4a, 0xf100015f, 0x54000060, 0x91002149, 0x14000002,
  0x9131e129, 0x97fff890, 0x91004129, 0xd100075a, 0xf100035f, 0x54ffff8c, 0x17ffffb5, 0xf9000fff, 0xf9400fea, 0xf94003e9, 0xf940312b, 0xeb0b015f, 0x54000d62, 0xf9402d2b,
  0x9140296b, 0xd37ae54c, 0x8b0c016b, 0x9100054a, 0xf9000fea, 0xf940017a, 0x9341ff5a, 0xf100035f, 0x54fffe40, 0xf940196c, 0x9341fd8c, 0xf90013ec, 0xf94013e9, 0xeb09035f,
  0x54000b42, 0xaa0703ea, 0xcb1b034b, 0xd347fd6c, 0x8b0c014c, 0xd344fd6b, 0x8a05016b, 0x3940018e, 0x9acb20cf, 0xea0f01df, 0x54000841, 0xf940034d, 0xd3481dae, 0xd378fdce,
  0xd348fdaf, 0xd37df1f0, 0x91004357, 0xf10045df, 0x54000180, 0xf1004ddf, 0x54000140, 0xf10049df, 0x540000e0, 0xf10055df, 0x540000a0, 0xf1005ddf, 0x54000060, 0x91004209,
  0x14000003, 0xd37ef5ef, 0x910041e9, 0x91003d29, 0xd344fd29, 0xd37ced29, 0x8b090358, 0x8b1002fa, 0xf10041df, 0x540004a0, 0xf10045df, 0x54000460, 0xf10049df, 0x54000420,
  0xf1004ddf, 0x540003e0, 0xf10051df, 0x540003a0, 0xf10055df, 0x54000360, 0xf10059df, 0x54000320, 0xf1005ddf, 0x540002e0, 0xf10061df, 0x540002a0, 0xf100c5df, 0x54000260,
  0xf10181df, 0x54000220, 0xf10191df, 0x540001e0, 0xf10195df, 0x540001a0, 0xf10199df, 0x54000160, 0xeb1a02ff, 0x54000122, 0xf94002ea, 0x8a05014b, 0xf100057f, 0x54000061,
  0xaa1703e9, 0x97fff82e, 0x910022f7, 0x17fffff7, 0xaa1803fa, 0x17ffffb3, 0xf940034a, 0x8a05014b, 0xf100057f, 0x54000061, 0x91000349, 0x97fff824, 0xf940074a, 0x8a05014b,
  0xf100057f, 0x54000061, 0x91002349, 0x97fff81e, 0x9100435a, 0x17ffffa5, 0x17ffff92]

def wkAW : List UInt32 := [
  0xf9000fea, 0xf940017a, 0x9341ff5a, 0xf100035f, 0x54fffe40, 0xf940196c, 0x9341fd8c, 0xf90013ec, 0xf94013e9, 0xeb09035f, 0x54000b42, 0xaa0703ea, 0xcb1b034b, 0xd347fd6c,
  0x8b0c014c, 0xd344fd6b, 0x8a05016b, 0x3940018e, 0x9acb20cf, 0xea0f01df, 0x54000841, 0xf940034d, 0xd3481dae, 0xd378fdce, 0xd348fdaf, 0xd37df1f0, 0x91004357, 0xf10045df,
  0x54000180, 0xf1004ddf, 0x54000140, 0xf10049df, 0x540000e0, 0xf10055df, 0x540000a0, 0xf1005ddf, 0x54000060, 0x91004209, 0x14000003, 0xd37ef5ef, 0x910041e9, 0x91003d29,
  0xd344fd29, 0xd37ced29, 0x8b090358, 0x8b1002fa, 0xf10041df, 0x540004a0, 0xf10045df, 0x54000460, 0xf10049df, 0x54000420, 0xf1004ddf, 0x540003e0, 0xf10051df, 0x540003a0,
  0xf10055df, 0x54000360, 0xf10059df, 0x54000320, 0xf1005ddf, 0x540002e0, 0xf10061df, 0x540002a0, 0xf100c5df, 0x54000260, 0xf10181df, 0x54000220, 0xf10191df, 0x540001e0,
  0xf10195df, 0x540001a0, 0xf10199df, 0x54000160, 0xeb1a02ff, 0x54000122, 0xf94002ea, 0x8a05014b, 0xf100057f, 0x54000061, 0xaa1703e9, 0x97fff82e, 0x910022f7, 0x17fffff7,
  0xaa1803fa, 0x17ffffb3, 0xf940034a, 0x8a05014b, 0xf100057f, 0x54000061, 0x91000349, 0x97fff824, 0xf940074a, 0x8a05014b, 0xf100057f, 0x54000061, 0x91002349, 0x97fff81e,
  0x9100435a, 0x17ffffa5]

def arnW : List UInt32 := [
  0xf94003e9, 0xf940452b, 0xf100017f, 0x54000ca1, 0xf9402d2b, 0x91402d6b, 0x9130016b, 0xf940017a, 0xf100035f, 0x54000be0, 0xf940056c, 0xf90013ec]

def wkBW : List UInt32 := [
  0xf9402d2b, 0x91402d6b, 0x9130016b, 0xf940017a, 0xf100035f, 0x54000be0, 0xf940056c, 0xf90013ec, 0xf94013e9, 0xeb09035f, 0x54000b42, 0xaa0703ea, 0xcb1b034b, 0xd347fd6c,
  0x8b0c014c, 0xd344fd6b, 0x8a05016b, 0x3940018e, 0x9acb20cf, 0xea0f01df, 0x54000841, 0xf940034d, 0xd3481dae, 0xd378fdce, 0xd348fdaf, 0xd37df1f0, 0x91004357, 0xf10045df,
  0x54000180, 0xf1004ddf, 0x54000140, 0xf10049df, 0x540000e0, 0xf10055df, 0x540000a0, 0xf1005ddf, 0x54000060, 0x91004209, 0x14000003, 0xd37ef5ef, 0x910041e9, 0x91003d29,
  0xd344fd29, 0xd37ced29, 0x8b090358, 0x8b1002fa, 0xf10041df, 0x540004a0, 0xf10045df, 0x54000460, 0xf10049df, 0x54000420, 0xf1004ddf, 0x540003e0, 0xf10051df, 0x540003a0,
  0xf10055df, 0x54000360, 0xf10059df, 0x54000320, 0xf1005ddf, 0x540002e0, 0xf10061df, 0x540002a0, 0xf100c5df, 0x54000260, 0xf10181df, 0x54000220, 0xf10191df, 0x540001e0,
  0xf10195df, 0x540001a0, 0xf10199df, 0x54000160, 0xeb1a02ff, 0x54000122, 0xf94002ea, 0x8a05014b, 0xf100057f, 0x54000061, 0xaa1703e9, 0x97fff7c5, 0x910022f7, 0x17fffff7,
  0xaa1803fa, 0x17ffffb3, 0xf940034a, 0x8a05014b, 0xf100057f, 0x54000061, 0x91000349, 0x97fff7bb, 0xf940074a, 0x8a05014b, 0xf100057f, 0x54000061, 0x91002349, 0x97fff7b5,
  0x9100435a, 0x17ffffa5]

def recT : List I := dec_lit% recW
def wkAT : List I := dec_lit% wkAW
def arnT : List I := dec_lit% arnW
def wkBT : List I := dec_lit% wkBW
set_option maxRecDepth 100000 in
theorem rec_dec : decAll recW = some recT := by unfold recT; exact rfl
set_option maxRecDepth 100000 in
theorem wkA_dec : decAll wkAW = some wkAT := by unfold wkAT; exact rfl
set_option maxRecDepth 100000 in
theorem arn_dec : decAll arnW = some arnT := by unfold arnT; exact rfl
set_option maxRecDepth 100000 in
theorem wkB_dec : decAll wkBW = some wkBT := by unfold wkBT; exact rfl

-- a thread has been stopped: where the caller's own stack begins is in its record; and on to the records
goes_def rtB3 := Cs.goes rootT [43] 23 Cs.c0 [false, true]
goes_def rtB4 := Cs.goes rootT [43] 23 Cs.c0 [false, false, true]
goes_def rtB5 := Cs.goes rootT [43] 23 Cs.c0 [false, false, false]
goes_def rtY := Cs.goes rootT [125] 122 Cs.c0 [false]
-- the records: the counter; the end; the caller's own; a free one; one that runs; one that is stopped
goes_def rcI := Cs.goes recT [1] 0 Cs.c0 []
goes_def rcE := Cs.goes recT [1, 77, 24] 1 Cs.c0 [true]
goes_def rcO := Cs.goes recT [1, 77, 24] 1 Cs.c0 [false, true]
goes_def rcF := Cs.goes recT [1, 77, 24] 1 Cs.c0 [false, false, true]
goes_def rcR := Cs.goes recT [1, 77, 24] 1 Cs.c0 [false, false, false, true]
goes_def rcS := Cs.goes recT [1, 77, 24] 1 Cs.c0 [false, false, false, false]
-- its stack
goes_def rcS0 := Cs.goes recT [31, 28] 24 Cs.c0 [true]
goes_def rcS1 := Cs.goes recT [31, 28] 24 Cs.c0 [false]
goes_def rcS2 := Cs.goes recT [24] 29 Cs.c0 []
-- its values: none, too many, some; one more, no more
goes_def rcX0 := Cs.goes recT [48, 43] 31 Cs.c0 [true]
goes_def rcX1 := Cs.goes recT [48, 43] 31 Cs.c0 [false, true]
goes_def rcX2 := Cs.goes recT [48, 43] 31 Cs.c0 [false, false]
goes_def rcX3 := Cs.goes recT [48, 43] 44 Cs.c0 [true]
goes_def rcX4 := Cs.goes recT [48, 43] 44 Cs.c0 [false]
-- its bindings: a window of its own, the first one's without and with a block; none, in the window, in a block of their own; one more, no more
goes_def rcW0 := Cs.goes recT [60, 1] 48 Cs.c0 [true]
goes_def rcW1 := Cs.goes recT [60, 1] 48 Cs.c0 [false, true]
goes_def rcW2 := Cs.goes recT [60, 1] 48 Cs.c0 [false, false]
goes_def rcV0 := Cs.goes recT [1, 71] 60 Cs.c0 [true]
goes_def rcV1 := Cs.goes recT [1, 71] 60 Cs.c0 [false, true]
goes_def rcV2 := Cs.goes recT [1, 71] 60 Cs.c0 [false, false]
goes_def rcV3 := Cs.goes recT [1, 71] 72 Cs.c0 [true]
goes_def rcV4 := Cs.goes recT [1, 71] 72 Cs.c0 [false]
-- the pieces: the counter; the end; one that is not in use; one that is; back
goes_def pcI := Cs.goes recT [78] 77 Cs.c0 []
goes_def pcE := Cs.goes recT [78, 189, 96] 78 Cs.c0 [true]
goes_def pcF := Cs.goes recT [78, 189, 96] 78 Cs.c0 [false, true]
goes_def pcU := Cs.goes recT [78, 189, 96] 78 Cs.c0 [false, false]
goes_def pcB := Cs.goes recT [78] 188 Cs.c0 []
-- the arena: it is being emptied, it has not begun, it is walked
goes_def anE := Cs.goes arnT [104, 12] 0 Cs.c0 [true]
goes_def anF := Cs.goes arnT [104, 12] 0 Cs.c0 [false, true]
goes_def anU := Cs.goes arnT [104, 12] 0 Cs.c0 [false, false]
-- an object: the end, a cons, another; the next one
goes_def wkE := Cs.goes wkAT [100, 21, 86] 8 Cs.c0 [true]
goes_def wkC := Cs.goes wkAT [100, 21, 86] 8 Cs.c0 [false, true]
goes_def wkO := Cs.goes wkAT [100, 21, 86] 8 Cs.c0 [false, false]
goes_def wkX := Cs.goes wkAT [8] 84 Cs.c0 []
goes_def wkY := Cs.goes wkAT [8] 98 Cs.c0 []

-- and what each of them touches
touch_def rtB3T := Cs.goesT rootT [43] 23 Cs.c0 [false, true]
touch_def rtB4T := Cs.goesT rootT [43] 23 Cs.c0 [false, false, true]
touch_def rtB5T := Cs.goesT rootT [43] 23 Cs.c0 [false, false, false]
touch_def rtYT := Cs.goesT rootT [125] 122 Cs.c0 [false]
touch_def rcIT := Cs.goesT recT [1] 0 Cs.c0 []
touch_def rcET := Cs.goesT recT [1, 77, 24] 1 Cs.c0 [true]
touch_def rcOT := Cs.goesT recT [1, 77, 24] 1 Cs.c0 [false, true]
touch_def rcFT := Cs.goesT recT [1, 77, 24] 1 Cs.c0 [false, false, true]
touch_def rcRT := Cs.goesT recT [1, 77, 24] 1 Cs.c0 [false, false, false, true]
touch_def rcST := Cs.goesT recT [1, 77, 24] 1 Cs.c0 [false, false, false, false]
touch_def rcS0T := Cs.goesT recT [31, 28] 24 Cs.c0 [true]
touch_def rcS1T := Cs.goesT recT [31, 28] 24 Cs.c0 [false]
touch_def rcS2T := Cs.goesT recT [24] 29 Cs.c0 []
touch_def rcX0T := Cs.goesT recT [48, 43] 31 Cs.c0 [true]
touch_def rcX1T := Cs.goesT recT [48, 43] 31 Cs.c0 [false, true]
touch_def rcX2T := Cs.goesT recT [48, 43] 31 Cs.c0 [false, false]
touch_def rcX3T := Cs.goesT recT [48, 43] 44 Cs.c0 [true]
touch_def rcX4T := Cs.goesT recT [48, 43] 44 Cs.c0 [false]
touch_def rcW0T := Cs.goesT recT [60, 1] 48 Cs.c0 [true]
touch_def rcW1T := Cs.goesT recT [60, 1] 48 Cs.c0 [false, true]
touch_def rcW2T := Cs.goesT recT [60, 1] 48 Cs.c0 [false, false]
touch_def rcV0T := Cs.goesT recT [1, 71] 60 Cs.c0 [true]
touch_def rcV1T := Cs.goesT recT [1, 71] 60 Cs.c0 [false, true]
touch_def rcV2T := Cs.goesT recT [1, 71] 60 Cs.c0 [false, false]
touch_def rcV3T := Cs.goesT recT [1, 71] 72 Cs.c0 [true]
touch_def rcV4T := Cs.goesT recT [1, 71] 72 Cs.c0 [false]
touch_def pcIT := Cs.goesT recT [78] 77 Cs.c0 []
touch_def pcET := Cs.goesT recT [78, 189, 96] 78 Cs.c0 [true]
touch_def pcFT := Cs.goesT recT [78, 189, 96] 78 Cs.c0 [false, true]
touch_def pcUT := Cs.goesT recT [78, 189, 96] 78 Cs.c0 [false, false]
touch_def pcBT := Cs.goesT recT [78] 188 Cs.c0 []
touch_def anET := Cs.goesT arnT [104, 12] 0 Cs.c0 [true]
touch_def anFT := Cs.goesT arnT [104, 12] 0 Cs.c0 [false, true]
touch_def anUT := Cs.goesT arnT [104, 12] 0 Cs.c0 [false, false]
touch_def wkET := Cs.goesT wkAT [100, 21, 86] 8 Cs.c0 [true]
touch_def wkCT := Cs.goesT wkAT [100, 21, 86] 8 Cs.c0 [false, true]
touch_def wkOT := Cs.goesT wkAT [100, 21, 86] 8 Cs.c0 [false, false]
touch_def wkXT := Cs.goesT wkAT [8] 84 Cs.c0 []
touch_def wkYT := Cs.goesT wkAT [8] 98 Cs.c0 []
end A64proof.Gcr
