import A64proof.CollRuns

/-!
# The scan loop

The words of `emit-aarch64-native-gc-trampoline` that go through the copies (0x211c0e8 to 0x211c288 in the image; `tools/collwords.py` makes the table), and their
runs on symbols.  x26 is the object being looked at, x21 the end of the copies.  Of a cons both words are looked at (from word 86); an object of plain bytes is stepped
over; of any other the words from the third on are, x23 going up to x26 while x24 keeps the next object.  `scan_word` is called for a word whose low three bits are 001.
It is outside this table: a run stops at the `bl`.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
def loopW : List UInt32 := [
  0xaa1603e0, 0xd2800001, 0xf100011f, 0x540000a0, 0xd2819901, 0xf2a20001, 0xf9400021, 0x9341fc21, 0xaa0003fa, 0xeb15035f, 0x54000b42, 0xaa0703ea,
  0xcb1b034b, 0xd347fd6c, 0x8b0c014c, 0xd344fd6b, 0x8a05016b, 0x3940018e, 0x9acb20cf, 0xea0f01df, 0x54000841, 0xf940034d, 0xd3481dae, 0xd378fdce,
  0xd348fdaf, 0xd37df1f0, 0x91004357, 0xf10045df, 0x54000180, 0xf1004ddf, 0x54000140, 0xf10049df, 0x540000e0, 0xf10055df, 0x540000a0, 0xf1005ddf,
  0x54000060, 0x91004209, 0x14000003, 0xd37ef5ef, 0x910041e9, 0x91003d29, 0xd344fd29, 0xd37ced29, 0x8b090358, 0x8b1002fa, 0xf10041df, 0x540004a0,
  0xf10045df, 0x54000460, 0xf10049df, 0x54000420, 0xf1004ddf, 0x540003e0, 0xf10051df, 0x540003a0, 0xf10055df, 0x54000360, 0xf10059df, 0x54000320,
  0xf1005ddf, 0x540002e0, 0xf10061df, 0x540002a0, 0xf100c5df, 0x54000260, 0xf10181df, 0x54000220, 0xf10191df, 0x540001e0, 0xf10195df, 0x540001a0,
  0xf10199df, 0x54000160, 0xeb1a02ff, 0x54000122, 0xf94002ea, 0x8a05014b, 0xf100057f, 0x54000061, 0xaa1703e9, 0x97fff5f8, 0x910022f7, 0x17fffff7,
  0xaa1803fa, 0x17ffffb4, 0xf940034a, 0x8a05014b, 0xf100057f, 0x54000061, 0x91000349, 0x97fff5ee, 0xf940074a, 0x8a05014b, 0xf100057f, 0x54000061,
  0x91002349, 0x97fff5e8, 0x9100435a, 0x17ffffa6, 0xaa1a03e0, 0xaa0103fa, 0xeb08035f, 0x54000b42]

def loopT : List I := dec_lit% loopW

set_option maxRecDepth 100000 in
theorem loop_dec : decAll loopW = some loopT := by unfold loopT; exact rfl

-- from the start of the copies
goes_def lpI := Cs.goes loopT [9] 0 Cs.c0 []
-- is there more; a cons?
goes_def lpE := Cs.goes loopT [100, 21, 86] 9 Cs.c0 [true]
goes_def lpC := Cs.goes loopT [100, 21, 86] 9 Cs.c0 [false, true]
goes_def lpO := Cs.goes loopT [100, 21, 86] 9 Cs.c0 [false, false]
-- the size
goes_def lpS0 := Cs.goes loopT [46] 21 Cs.c0 [true]
goes_def lpS1 := Cs.goes loopT [46] 21 Cs.c0 [false, true]
goes_def lpS2 := Cs.goes loopT [46] 21 Cs.c0 [false, false, true]
goes_def lpS3 := Cs.goes loopT [46] 21 Cs.c0 [false, false, false, true]
goes_def lpS4 := Cs.goes loopT [46] 21 Cs.c0 [false, false, false, false, true]
goes_def lpS5 := Cs.goes loopT [46] 21 Cs.c0 [false, false, false, false, false]
-- a word of an object: none left, no pointer, perhaps one
goes_def lpW0 := Cs.goes loopT [84, 82, 81] 74 Cs.c0 [true]
goes_def lpW1 := Cs.goes loopT [84, 82, 81] 74 Cs.c0 [false, true]
goes_def lpW2 := Cs.goes loopT [84, 82, 81] 74 Cs.c0 [false, false]
goes_def lpN := Cs.goes loopT [74] 82 Cs.c0 []
-- the next object
goes_def lpX := Cs.goes loopT [9] 84 Cs.c0 []
-- a cons's words
goes_def lpA1 := Cs.goes loopT [92, 91] 86 Cs.c0 [true]
goes_def lpA2 := Cs.goes loopT [92, 91] 86 Cs.c0 [false]
goes_def lpD1 := Cs.goes loopT [98, 97] 92 Cs.c0 [true]
goes_def lpD2 := Cs.goes loopT [98, 97] 92 Cs.c0 [false]
goes_def lpY := Cs.goes loopT [9] 98 Cs.c0 []
/-! ## What they touch -/

touch_def lpIT := Cs.goesT loopT [9] 0 Cs.c0 []
touch_def lpET := Cs.goesT loopT [100, 21, 86] 9 Cs.c0 [true]
touch_def lpCT := Cs.goesT loopT [100, 21, 86] 9 Cs.c0 [false, true]
touch_def lpOT := Cs.goesT loopT [100, 21, 86] 9 Cs.c0 [false, false]
touch_def lpS0T := Cs.goesT loopT [46] 21 Cs.c0 [true]
touch_def lpS1T := Cs.goesT loopT [46] 21 Cs.c0 [false, true]
touch_def lpS2T := Cs.goesT loopT [46] 21 Cs.c0 [false, false, true]
touch_def lpS3T := Cs.goesT loopT [46] 21 Cs.c0 [false, false, false, true]
touch_def lpS4T := Cs.goesT loopT [46] 21 Cs.c0 [false, false, false, false, true]
touch_def lpS5T := Cs.goesT loopT [46] 21 Cs.c0 [false, false, false, false, false]
touch_def lpW0T := Cs.goesT loopT [84, 82, 81] 74 Cs.c0 [true]
touch_def lpW1T := Cs.goesT loopT [84, 82, 81] 74 Cs.c0 [false, true]
touch_def lpW2T := Cs.goesT loopT [84, 82, 81] 74 Cs.c0 [false, false]
touch_def lpNT := Cs.goesT loopT [74] 82 Cs.c0 []
touch_def lpXT := Cs.goesT loopT [9] 84 Cs.c0 []
touch_def lpA1T := Cs.goesT loopT [92, 91] 86 Cs.c0 [true]
touch_def lpA2T := Cs.goesT loopT [92, 91] 86 Cs.c0 [false]
touch_def lpD1T := Cs.goesT loopT [98, 97] 92 Cs.c0 [true]
touch_def lpD2T := Cs.goesT loopT [98, 97] 92 Cs.c0 [false]
touch_def lpYT := Cs.goesT loopT [9] 98 Cs.c0 []
end A64proof.Gcr
