import Mvmproof.Program

/-! Made by `tools/fnlit.py` from a dump of the image; `imgcheck` compares it with the image. -/
namespace Mvmproof.Co.Catch
set_option maxRecDepth 4000

/-- `%DYNB-LOOKUP` -/
def dynbLookup : Nat := 292
def dynbLookupF : Fn := ⟨8, [
    .fr (.enter 2), .fr (.slotSet 0 0), .fr (.slotSet 1 1), .skip false, .op (.mov 4 0), .op (.li 5 6336), .op (.bor 6 0 5), .op (.testImm 6 1),
    .br .bne 353, .chk .add 4 0 5, .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.slotSet 2 4), .op (.cmpImm 4 0), .br .bne 51, .fr (.slotRef 4 1),
    .fr (.push 4), .fr (.slotRef 0 0), .tls (.setNargs 1), .call 282, .op (.mov 4 16), .op (.li 5 32), .op (.bor 6 4 5), .op (.testImm 6 1),
    .br .bne 359, .chk .sub 4 4 5, .fr (.push 4), .fr (.slotRef 0 0), .tls (.setNargs 1), .call 275, .op (.mov 4 16), .op (.li 5 2), .op (.bor 6 4 5),
    .op (.testImm 6 1), .br .bne 365, .chk .sub 4 4 5, .fr (.push 4), .fr (.slotRef 3 0), .op (.li 4 6368), .op (.bor 5 3 4), .op (.testImm 5 1),
    .br .bne 371, .chk .add 3 3 4, .fr (.pop 2), .fr (.pop 1), .fr (.pop 0), .tls (.setNargs 4), .call 284, .skip false, .skip true, .ret, .skip false,
    .fr (.slotRef 0 2), .fr (.slotRef 1 1), .tls (.setNargs 2), .call 279, .op (.mov 4 16), .fr (.slotSet 3 4), .op (.shr 4 4 1), .op (.load 4 4 1),
    .op (.shl 4 4 1), .fr (.slotSet 4 4), .fr (.slotRef 4 0), .op (.li 5 6320), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 377, .chk .add 4 4 5,
    .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.slotSet 5 4), .fr (.slotRef 16 4), .op (.testImm 16 1), .br .bne 383, .op (.cmpImm 16 0), .br .ble 154,
    .fr (.slotRef 16 4), .fr (.slotRef 4 5), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 389, .op (.cmp 16 4), .br .bgt 154, .fr (.slotRef 16 4),
    .op (.li 5 2), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 395, .chk .sub 16 16 5, .op (.testImm 16 1), .br .beq 96, .op (.mov 0 16),
    .op (.li 1 8), .tls (.setNargs 2), .call 2036, .br .br 106, .op (.mov 6 16), .op (.shl 16 16 4), .op (.mov 5 16), .op (.sar 5 5 4), .op (.cmp 5 6),
    .br .beq 106, .op (.mov 0 6), .op (.li 1 8), .tls (.setNargs 2), .call 2036, .fr (.push 16), .fr (.slotRef 5 2), .fr (.pop 16), .op (.bor 6 16 5),
    .op (.testImm 6 1), .br .bne 402, .chk .add 16 16 5, .op (.shr 16 16 1), .op (.load 16 16 3), .fr (.slotRef 4 1), .op (.cmp 16 4), .br .bne 154,
    .skip false, .fr (.slotRef 4 4), .op (.testImm 4 1), .br .beq 128, .op (.mov 0 4), .op (.li 1 8), .tls (.setNargs 2), .call 2036, .op (.mov 4 16),
    .br .br 138, .op (.mov 6 4), .op (.shl 4 4 4), .op (.sar 5 4 4), .op (.cmp 5 6), .br .beq 138, .op (.mov 0 6), .op (.li 1 8), .tls (.setNargs 2),
    .call 2036, .op (.mov 4 16), .op (.li 5 16), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 407, .chk .sub 4 4 5, .fr (.push 4), .fr (.slotRef 5 2),
    .fr (.pop 4), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 413, .chk .add 4 4 5, .tls (.setMv 1), .op (.mov 16 4), .skip false, .br .br 349,
    .fr (.slotRef 4 0), .fr (.push 4), .op (.mov 0 4), .tls (.setNargs 1), .call 285, .op (.mov 1 16), .fr (.slotRef 2 1), .fr (.pop 0),
    .tls (.setNargs 3), .call 289, .br (.bnnull 16) 216, .fr (.slotRef 16 4), .op (.cmpImm 16 131070), .br .bne 219, .fr (.slotRef 16 1),
    .op (.li 5 126), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 419, .op (.band 16 16 5), .op (.testImm 16 1), .br .beq 181, .op (.mov 0 16),
    .op (.li 1 6), .tls (.setNargs 2), .call 2036, .br .br 191, .op (.mov 6 16), .op (.shl 16 16 3), .op (.mov 5 16), .op (.sar 5 5 3), .op (.cmp 5 6),
    .br .beq 191, .op (.mov 0 6), .op (.li 1 6), .tls (.setNargs 2), .call 2036, .op (.li 5 6400), .op (.add 16 16 5), .fr (.push 16),
    .fr (.slotRef 5 0), .fr (.pop 16), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 426, .chk .add 16 16 5, .op (.shr 16 16 1), .op (.load 16 16 3),
    .fr (.slotRef 4 1), .op (.cmp 16 4), .br .bne 219, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 286, .br (.bnull 16) 219, .fr (.slotRef 0 2),
    .tls (.setNargs 1), .call 278, .op (.testImm 16 1), .br .bne 431, .op (.cmpImm 16 131070), .br .bge 219, .tls (.setMv 1), .op (.li 16 0),
    .br .br 349, .skip false, .fr (.slotRef 5 1), .fr (.push 5), .fr (.slotRef 0 0), .tls (.setNargs 1), .call 282, .op (.mov 5 16), .op (.li 6 32),
    .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 439, .chk .sub 5 5 6, .fr (.push 5), .fr (.slotRef 2 5), .op (.li 5 2), .op (.bor 6 2 5),
    .op (.testImm 6 1), .br .bne 445, .chk .sub 2 2 5, .fr (.slotRef 3 2), .fr (.pop 1), .fr (.pop 0), .tls (.setNargs 4), .call 284, .op (.mov 4 16),
    .fr (.slotSet 6 4), .op (.cmpImm 4 0), .br .bne 310, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 286, .br (.bnull 16) 307, .fr (.slotRef 0 2),
    .tls (.setNargs 1), .call 278, .op (.testImm 16 1), .br .bne 451, .op (.cmpImm 16 131070), .br .bge 307, .fr (.slotRef 16 1), .fr (.push 16),
    .fr (.slotRef 4 1), .op (.li 5 126), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 457, .op (.band 4 4 5), .op (.testImm 4 1), .br .beq 274,
    .op (.mov 0 4), .op (.li 1 6), .tls (.setNargs 2), .call 2036, .op (.mov 4 16), .br .br 284, .op (.mov 6 4), .op (.shl 4 4 3), .op (.sar 5 4 3),
    .op (.cmp 5 6), .br .beq 284, .op (.mov 0 6), .op (.li 1 6), .tls (.setNargs 2), .call 2036, .op (.mov 4 16), .op (.li 5 6400), .op (.add 4 4 5),
    .fr (.push 4), .fr (.slotRef 5 0), .fr (.pop 4), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 465, .chk .add 4 4 5, .op (.shr 4 4 1),
    .fr (.pop 16), .op (.store 4 16 3), .op (.li 16 131070), .fr (.push 16), .fr (.slotRef 4 3), .op (.shr 4 4 1), .fr (.pop 16), .op (.sar 16 16 1),
    .op (.store 4 16 1), .op (.shl 16 16 1), .tls (.setMv 1), .op (.li 16 0), .br .br 348, .tls (.setMv 1), .op (.li 16 0), .br .br 348,
    .fr (.slotRef 16 6), .op (.li 5 16), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 471, .chk .sub 16 16 5, .fr (.push 16), .fr (.slotRef 5 2),
    .fr (.pop 16), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 476, .chk .sub 16 16 5, .op (.testImm 16 1), .br .beq 330, .op (.mov 0 16),
    .op (.li 1 18446744073709551608), .tls (.setNargs 2), .call 2036, .br .br 334, .op (.sar 16 16 4), .op (.li 6 2), .op (.neg 6 6),
    .op (.band 16 16 6), .op (.li 5 2), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 483, .chk .add 16 16 5, .fr (.push 16), .fr (.slotRef 4 3),
    .op (.shr 4 4 1), .fr (.pop 16), .op (.sar 16 16 1), .op (.store 4 16 1), .op (.shl 16 16 1), .tls (.setMv 1), .fr (.slotRef 16 6), .skip false,
    .skip false, .skip false, .skip true, .ret, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3144, .op (.mov 4 16), .br .br 10,
    .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3148, .op (.mov 4 16), .br .br 26, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2),
    .call 3148, .op (.mov 4 16), .br .br 36, .op (.mov 0 3), .op (.mov 1 4), .tls (.setNargs 2), .call 3144, .op (.mov 3 16), .br .br 43,
    .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3144, .op (.mov 4 16), .br .br 68, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2),
    .call 3172, .br (.bnull 16) 154, .br .br 76, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3173, .br (.bnull 16) 154, .br .br 83,
    .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3148, .op (.testImm 16 1), .br .beq 96, .br .br 91, .op (.mov 0 16), .op (.mov 1 5),
    .tls (.setNargs 2), .call 3144, .br .br 113, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3148, .op (.mov 4 16), .br .br 143,
    .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3144, .op (.mov 4 16), .br .br 150, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2),
    .call 3151, .op (.testImm 16 1), .br .beq 181, .br .br 176, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3144, .br .br 200,
    .op (.mov 0 16), .op (.li 1 131070), .tls (.setNargs 2), .call 3171, .br (.bnull 16) 219, .tls (.setMv 1), .op (.li 16 0), .br .br 349,
    .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3148, .op (.mov 5 16), .br .br 231, .op (.mov 0 2), .op (.mov 1 5), .tls (.setNargs 2),
    .call 3148, .op (.mov 2 16), .br .br 238, .op (.mov 0 16), .op (.li 1 131070), .tls (.setNargs 2), .call 3171, .br (.bnull 16) 307, .br .br 258,
    .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3151, .op (.mov 4 16), .op (.testImm 4 1), .br .beq 274, .br .br 268, .op (.mov 0 4),
    .op (.mov 1 5), .tls (.setNargs 2), .call 3144, .op (.mov 4 16), .br .br 293, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3148,
    .br .br 316, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3148, .op (.testImm 16 1), .br .beq 330, .br .br 325, .op (.mov 0 16),
    .op (.mov 1 5), .tls (.setNargs 2), .call 3144, .br .br 339]⟩

/-- `%DYNB-FIND` -/
def dynbFind : Nat := 284
def dynbFindF : Fn := ⟨8, [
    .fr (.enter 4), .fr (.slotSet 0 0), .fr (.slotSet 1 1), .fr (.slotSet 2 2), .fr (.slotSet 3 3), .fr (.slotRef 16 2), .op (.testImm 16 1),
    .br .bne 99, .op (.cmpImm 16 0), .br .bge 15, .op (.li 16 0), .tls (.setMv 1), .tls (.setMv 1), .skip true, .ret, .fr (.slotRef 16 1),
    .fr (.slotRef 4 3), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 109, .op (.cmp 16 4), .br .bge 27, .op (.li 16 0), .tls (.setMv 1),
    .tls (.setMv 1), .skip true, .ret, .fr (.slotRef 16 1), .op (.shr 16 16 1), .op (.load 16 16 3), .fr (.push 16), .fr (.slotRef 4 0), .fr (.pop 16),
    .op (.cmp 16 4), .br .beq 66, .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 47, .op (.objSubtag 5 16), .op (.cmpImm 5 192), .br .bge 60,
    .op (.cmpImm 5 96), .br .beq 60, .op (.cmpImm 5 100), .br .beq 60, .op (.cmpImm 5 102), .br .beq 60, .op (.objTag 5 4), .op (.cmpImm 5 18),
    .br .bne 78, .op (.objSubtag 5 4), .op (.cmpImm 5 192), .br .bge 60, .op (.cmpImm 5 96), .br .beq 60, .op (.cmpImm 5 100), .br .beq 60,
    .op (.cmpImm 5 102), .br .beq 60, .br .br 78, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3043, .br (.bnull 16) 78, .br .br 68,
    .op (.li 16 3735883785), .br (.bnull 16) 78, .fr (.slotRef 16 1), .op (.li 4 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 119,
    .chk .add 16 16 4, .tls (.setMv 1), .tls (.setMv 1), .skip true, .ret, .fr (.slotRef 16 1), .op (.li 4 32), .op (.bor 5 16 4), .op (.testImm 5 1),
    .br .bne 127, .chk .sub 16 16 4, .fr (.slotSet 1 16), .fr (.slotRef 16 2), .op (.li 4 2), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 132,
    .chk .sub 16 16 4, .fr (.slotSet 2 16), .yield, .fr (.slotRef 16 2), .op (.testImm 16 1), .br .bne 99, .op (.cmpImm 16 0), .br .bge 15, .br .br 10,
    .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3171, .br (.bnull 16) 15, .op (.li 16 0), .tls (.setMv 1), .tls (.setMv 1), .skip true,
    .ret, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3171, .br (.bnull 16) 27, .op (.li 16 0), .tls (.setMv 1), .tls (.setMv 1),
    .skip true, .ret, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3144, .tls (.setMv 1), .tls (.setMv 1), .skip true, .ret,
    .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3148, .br .br 84, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3148,
    .fr (.slotSet 2 16), .yield, .fr (.slotRef 16 2), .op (.testImm 16 1), .br .bne 99, .op (.cmpImm 16 0), .br .bge 15, .br .br 10]⟩

/-- `%DYNB-FILTER-UNBOUND-P` -/
def unboundP : Nat := 289
def unboundPF : Fn := ⟨8, [
    .fr (.enter 3), .fr (.slotSet 0 0), .fr (.slotSet 1 1), .fr (.slotSet 2 2), .tls (.setNargs 1), .call 286, .br (.bnull 16) 34, .fr (.slotRef 16 2),
    .op (.li 5 8190), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 52, .op (.band 16 16 5), .fr (.push 16), .fr (.slotRef 5 1), .fr (.pop 16),
    .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 57, .chk .add 16 16 5, .op (.shr 16 16 1), .op (.load 16 16 0), .op (.shl 16 16 1), .op (.li 4 0),
    .op (.cmp 16 4), .br .beq 30, .op (.mov 16 19), .tls (.setMv 1), .skip true, .ret, .op (.li 16 3735883785), .tls (.setMv 1), .skip true, .ret,
    .fr (.slotRef 0 1), .fr (.slotRef 1 2), .tls (.setNargs 2), .call 287, .op (.shr 16 16 1), .op (.load 16 16 1), .op (.shl 16 16 1), .op (.li 4 0),
    .op (.cmp 16 4), .br .beq 48, .op (.mov 16 19), .tls (.setMv 1), .skip true, .ret, .op (.li 16 3735883785), .tls (.setMv 1), .skip true, .ret,
    .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3151, .br .br 13, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3144,
    .br .br 20]⟩

/-- `%HC-FRAME-PUSH` -/
def framePush : Nat := 3688
def framePushF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 401626660),
    .fr (.pop 1), .tls (.setNargs 2), .call 3787, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .skip false, .op (.li 4 536877936),
    .op (.shr 4 4 1), .op (.load 5 4 2), .op (.cmpImm 5 0), .br .beq 36, .op (.li 4 536877152), .op (.shr 4 4 1), .tls (.load 5 4 3), .op (.cmpImm 5 0),
    .br .bne 56, .op (.li 4 536877760), .op (.shr 4 4 1), .op (.load 5 4 3), .op (.cmpImm 5 0), .br .beq 36, .op (.li 4 537177648), .op (.shr 4 4 1),
    .op (.load 5 4 0), .op (.cmpImm 5 0), .br .bne 56, .op (.li 5 536878912), .op (.shr 5 5 1), .op (.load 5 5 3), .op (.testImm 5 1), .br .beq 56,
    .op (.li 4 548), .op (.aref 4 5 4), .br (.bnull 4) 56, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 56, .op (.car 5 4), .op (.li 6 185675312),
    .op (.cmp 5 6), .br .bne 56, .op (.cdr 4 4), .op (.cmpImm 4 195932341), .br .beq 56, .tls (.setMv 1), .br .br 61, .op (.li 0 185675312),
    .op (.li 1 548), .tls (.setNargs 2), .call 306, .op (.mov 4 16), .fr (.slotSet 1 4), .op (.mov 16 4), .fr (.slotRef 4 0), .op .gcCheck,
    .op (.cons 16 4 16), .op (.mov 4 16), .op (.li 5 536877936), .op (.shr 5 5 1), .op (.load 6 5 2), .op (.cmpImm 6 0), .br .beq 87,
    .op (.li 5 536877152), .op (.shr 5 5 1), .tls (.load 6 5 3), .op (.cmpImm 6 0), .br .bne 105, .op (.li 5 536877760), .op (.shr 5 5 1),
    .op (.load 6 5 3), .op (.cmpImm 6 0), .br .beq 87, .op (.li 5 537177648), .op (.shr 5 5 1), .op (.load 6 5 0), .op (.cmpImm 6 0), .br .bne 105,
    .op (.li 5 536878912), .op (.shr 5 5 1), .op (.load 5 5 3), .op (.testImm 5 1), .br .beq 105, .op (.li 6 548), .op (.aref 6 5 6),
    .br (.bnull 6) 105, .op (.objTag 5 6), .op (.cmpImm 5 2), .br .bne 105, .op (.car 5 6), .op (.li 7 185675312), .op (.cmp 5 7), .br .bne 105,
    .op (.setcdr 6 4), .tls (.setMv 1), .br .br 110, .op (.mov 1 4), .op (.li 0 185675312), .op (.li 2 548), .tls (.setNargs 3), .call 309,
    .fr (.slotRef 16 1), .skip false, .tls (.setMv 1), .skip true, .ret]⟩

/-- `%HC-BARRIER-POP` -/
def barrierPop : Nat := 3693
def barrierPopF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 153545382),
    .fr (.pop 1), .tls (.setNargs 2), .call 3787, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .op (.mov 4 0), .op (.li 5 536877936),
    .op (.shr 5 5 1), .op (.load 6 5 2), .op (.cmpImm 6 0), .br .beq 36, .op (.li 5 536877152), .op (.shr 5 5 1), .tls (.load 6 5 3), .op (.cmpImm 6 0),
    .br .bne 54, .op (.li 5 536877760), .op (.shr 5 5 1), .op (.load 6 5 3), .op (.cmpImm 6 0), .br .beq 36, .op (.li 5 537177648), .op (.shr 5 5 1),
    .op (.load 6 5 0), .op (.cmpImm 6 0), .br .bne 54, .op (.li 5 536878912), .op (.shr 5 5 1), .op (.load 5 5 3), .op (.testImm 5 1), .br .beq 54,
    .op (.li 6 548), .op (.aref 6 5 6), .br (.bnull 6) 54, .op (.objTag 5 6), .op (.cmpImm 5 2), .br .bne 54, .op (.car 5 6), .op (.li 7 185675312),
    .op (.cmp 5 7), .br .bne 54, .op (.setcdr 6 4), .tls (.setMv 1), .br .br 59, .op (.mov 1 4), .op (.li 0 185675312), .op (.li 2 548),
    .tls (.setNargs 3), .call 309, .op (.mov 16 19), .tls (.setMv 1), .skip true, .ret]⟩

/-- `%FAULT-SELF-BASE` -/
def selfBase : Nat := 3647
def selfBaseF : Fn := ⟨8, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 796322146),
    .fr (.pop 1), .tls (.setNargs 2), .call 3787, .op (.mov 16 19), .skip true, .ret, .skip false, .op (.li 4 536877152), .op (.shr 4 4 1),
    .tls (.load 4 4 2), .op (.shl 4 4 1), .fr (.slotSet 0 4), .op (.li 4 536877160), .op (.shr 4 4 1), .tls (.load 4 4 2), .op (.shl 4 4 1),
    .fr (.slotSet 1 4), .op (.mov 16 4), .op (.testImm 4 1), .br .bne 68, .op (.cmpImm 4 0), .br .bne 32, .fr (.slotRef 16 0), .br .br 64,
    .fr (.slotRef 16 1), .op (.li 4 4294967296), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 75, .op (.cmp 16 4), .br .blt 46, .fr (.slotRef 16 1),
    .op (.li 4 8589934592), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 81, .chk .sub 16 16 4, .br .br 47, .fr (.slotRef 16 1), .op (.li 4 131072),
    .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 86, .chk .mul 16 16 4, .op (.li 4 131072), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 91,
    .chk .mul 16 16 4, .fr (.push 16), .fr (.slotRef 4 0), .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 96, .chk .add 16 16 4,
    .skip false, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3175, .br (.bnull 16) 32,
    .fr (.slotRef 16 0), .br .br 64, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3174, .br (.bnull 16) 46, .br .br 39, .op (.mov 0 16),
    .op (.mov 1 4), .tls (.setNargs 2), .call 3148, .br .br 47, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3146, .br .br 52,
    .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3146, .br .br 57, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3144,
    .br .br 64]⟩

/-- `%PENDING-FAULT-CODE` -/
def faultCode : Nat := 3648
def faultCodeF : Fn := ⟨0, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 480775780),
    .fr (.pop 1), .tls (.setNargs 2), .call 3787, .op (.mov 16 19), .skip true, .ret, .tls (.setNargs 0), .call 3647, .op (.li 4 536914976),
    .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 26, .chk .add 16 16 4, .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .skip true,
    .ret, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3144, .br .br 21]⟩

/-- `%TAKE-PENDING-FAULT` -/
def takeFault : Nat := 3650
def takeFaultF : Fn := ⟨8, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 913451576),
    .fr (.pop 1), .tls (.setNargs 2), .call 3787, .op (.mov 16 19), .skip true, .ret, .tls (.setNargs 0), .call 3648, .op (.cmpImm 16 8), .br .bne 20,
    .tls (.setNargs 0), .call 3770, .skip false, .tls (.setNargs 0), .call 3648, .op (.mov 4 16), .fr (.slotSet 0 4), .op (.cmpImm 4 0), .br .bne 28,
    .br .br 253, .tls (.setNargs 0), .call 3649, .fr (.slotRef 0 0), .op (.cmpImm 0 5654), .br .bne 48, .op (.li 4 536878944), .op (.shr 4 4 1),
    .op (.load 4 4 3), .op (.testImm 4 1), .br .beq 258, .op (.li 0 2072), .op (.aref 0 4 0), .op (.cmpImm 0 0), .br .beq 258, .tls (.setMv 1),
    .op (.mov 1 19), .tls (.setNargs 255), .call 3613, .op (.mov 0 16), .br .br 162, .fr (.slotRef 0 0), .op (.cmpImm 0 7710), .br .bne 66,
    .op (.li 4 536878944), .op (.shr 4 4 1), .op (.load 4 4 3), .op (.testImm 4 1), .br .beq 265, .op (.li 0 2074), .op (.aref 0 4 0),
    .op (.cmpImm 0 0), .br .beq 265, .tls (.setMv 1), .op (.mov 1 19), .tls (.setNargs 255), .call 3613, .op (.mov 0 16), .br .br 162,
    .fr (.slotRef 0 0), .op (.cmpImm 0 16), .br .bne 107, .op (.li 5 536878944), .op (.shr 5 5 1), .op (.load 5 5 3), .op (.testImm 5 1), .br .beq 272,
    .op (.li 4 1226), .op (.aref 4 5 4), .op (.cmpImm 4 0), .br .beq 272, .tls (.setMv 1), .fr (.push 4), .var .none (.li 1 33569769), .fr (.push 1),
    .op (.mov 1 19), .fr (.push 1), .var .none (.li 1 33569801), .fr (.push 1), .op (.mov 1 19), .op (.mov 4 19), .op .gcCheck, .op (.cons 1 4 1),
    .op (.mov 4 1), .fr (.pop 1), .op .gcCheck, .op (.cons 1 1 4), .op (.mov 4 1), .fr (.pop 1), .op .gcCheck, .op (.cons 1 1 4), .op (.mov 4 1),
    .fr (.pop 1), .op .gcCheck, .op (.cons 1 1 4), .fr (.pop 0), .tls (.setNargs 255), .call 3613, .op (.mov 0 16), .br .br 162, .fr (.slotRef 0 0),
    .op (.cmpImm 0 8), .br .bne 125, .op (.li 4 536878944), .op (.shr 4 4 1), .op (.load 4 4 3), .op (.testImm 4 1), .br .beq 279, .op (.li 0 2122),
    .op (.aref 0 4 0), .op (.cmpImm 0 0), .br .beq 279, .tls (.setMv 1), .op (.mov 1 19), .tls (.setNargs 255), .call 3613, .op (.mov 0 16),
    .br .br 162, .op (.li 5 536878944), .op (.shr 5 5 1), .op (.load 5 5 3), .op (.testImm 5 1), .br .beq 286, .op (.li 4 2076), .op (.aref 4 5 4),
    .op (.cmpImm 4 0), .br .beq 286, .tls (.setMv 1), .fr (.push 4), .var .none (.li 1 33452025), .fr (.push 1), .op (.mov 1 19), .fr (.push 1),
    .var .none (.li 1 33452057), .fr (.push 1), .op (.mov 1 19), .op (.li 4 3735883785), .op .gcCheck, .op (.cons 1 4 1), .op (.mov 4 1), .fr (.pop 1),
    .op .gcCheck, .op (.cons 1 1 4), .op (.mov 4 1), .fr (.pop 1), .op .gcCheck, .op (.cons 1 1 4), .op (.mov 4 1), .fr (.pop 1), .op .gcCheck,
    .op (.cons 1 1 4), .fr (.pop 0), .tls (.setNargs 255), .call 3613, .op (.mov 0 16), .tls (.setNargs 1), .call 3652, .op (.mov 4 16),
    .op (.li 5 536877936), .op (.shr 5 5 1), .op (.load 6 5 2), .op (.cmpImm 6 0), .br .beq 185, .op (.li 5 536877152), .op (.shr 5 5 1),
    .tls (.load 6 5 3), .op (.cmpImm 6 0), .br .bne 202, .op (.li 5 536877760), .op (.shr 5 5 1), .op (.load 6 5 3), .op (.cmpImm 6 0), .br .beq 185,
    .op (.li 5 537180736), .op (.shr 5 5 1), .op (.load 6 5 0), .op (.cmpImm 6 0), .br .bne 202, .op (.li 5 536878912), .op (.shr 5 5 1),
    .op (.load 5 5 3), .op (.testImm 5 1), .br .beq 202, .op (.objRef 6 5 1), .br (.bnull 6) 202, .op (.objTag 5 6), .op (.cmpImm 5 2), .br .bne 202,
    .op (.car 5 6), .op (.li 7 507148864), .op (.cmp 5 7), .br .bne 202, .op (.setcdr 6 4), .tls (.setMv 1), .br .br 207, .op (.mov 1 4),
    .op (.li 0 507148864), .op (.li 2 2), .tls (.setNargs 3), .call 309, .op (.li 0 536877936), .op (.shr 0 0 1), .op (.load 4 0 2), .op (.cmpImm 4 0),
    .br .beq 227, .op (.li 0 536877152), .op (.shr 0 0 1), .tls (.load 4 0 3), .op (.cmpImm 4 0), .br .bne 246, .op (.li 0 536877760), .op (.shr 0 0 1),
    .op (.load 4 0 3), .op (.cmpImm 4 0), .br .beq 227, .op (.li 0 537180736), .op (.shr 0 0 1), .op (.load 4 0 0), .op (.cmpImm 4 0), .br .bne 246,
    .op (.li 4 536878912), .op (.shr 4 4 1), .op (.load 4 4 3), .op (.testImm 4 1), .br .beq 246, .op (.objRef 0 4 1), .br (.bnull 0) 246,
    .op (.objTag 4 0), .op (.cmpImm 4 2), .br .bne 246, .op (.car 4 0), .op (.li 5 507148864), .op (.cmp 4 5), .br .bne 246, .op (.cdr 0 0),
    .op (.cmpImm 0 195932341), .br .beq 246, .tls (.setMv 1), .br .br 251, .op (.li 0 507148864), .op (.li 1 2), .tls (.setNargs 2), .call 306,
    .op (.mov 0 16), .tls (.setNargs 1), .call 3651, .op (.mov 16 19), .skip false, .tls (.setMv 1), .skip true, .ret, .op (.li 0 2072),
    .op (.li 1 370721718), .op (.li 2 638890090), .tls (.setNargs 3), .call 9710, .op (.mov 0 16), .br .br 43, .op (.li 0 2074), .op (.li 1 191244380),
    .op (.li 2 638890090), .tls (.setNargs 3), .call 9710, .op (.mov 0 16), .br .br 61, .op (.li 0 1226), .op (.li 1 304394078), .op (.li 2 188207090),
    .tls (.setNargs 3), .call 9710, .op (.mov 4 16), .br .br 79, .op (.li 0 2122), .op (.li 1 891410130), .op (.li 2 638890090), .tls (.setNargs 3),
    .call 9710, .op (.mov 0 16), .br .br 120, .op (.li 0 2076), .op (.li 1 986330152), .op (.li 2 638890090), .tls (.setNargs 3), .call 9710,
    .op (.mov 4 16), .br .br 135]⟩

/-- `%CONTAINED` -/
def contained : Nat := 4676
def containedF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 855168278),
    .fr (.pop 1), .tls (.setNargs 2), .call 3787, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .skip false, .var .none (.li 0 33452601),
    .tls (.setNargs 1), .call 3688, .op (.mov 4 16), .fr (.slotSet 1 4), .setjmp, .op (.mov 16 16), .br (.bnnull 16) 98, .fr (.slotRef 4 0),
    .fr (.push 4), .op (.mov 0 19), .op (.mov 1 19), .op (.mov 2 19), .op (.mov 3 19), .fr (.pop 4), .br (.bnnull 4) 34, .tls (.setNargs 0), .call 3776,
    .op (.objTag 5 4), .op (.cmpImm 5 18), .br .bne 52, .op (.objSubtag 5 4), .op (.cmpImm 5 160), .br .bne 52, .fr (.push 0), .fr (.push 1),
    .fr (.push 2), .fr (.push 3), .op (.mov 0 4), .tls (.setNargs 1), .call 1721, .op (.mov 4 16), .fr (.pop 3), .fr (.pop 2), .fr (.pop 1),
    .fr (.pop 0), .op (.objTag 5 4), .op (.cmpImm 5 18), .br .bne 64, .op (.objSubtag 5 4), .op (.cmpImm 5 164), .br .bne 64, .op (.objRef 5 4 1),
    .op (.objRef 4 4 0), .setCenv 5, .tls (.setNargs 0), .callInd false 4, .br .br 85, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 72,
    .op (.mov 7 4), .op (.mov 0 7), .tls (.setNargs 1), .call 1868, .br .br 85, .op (.objTag 5 4), .op (.cmpImm 5 18), .br .bne 83,
    .op (.objSubtag 5 4), .op (.cmpImm 5 100), .br .bne 83, .op (.mov 7 4), .op (.mov 0 7), .tls (.setNargs 1), .call 1879, .br .br 85,
    .tls (.setNargs 0), .callInd false 4, .clearH, .fr (.push 16), .op (.li 4 268435600), .tls (.load 4 4 3), .fr (.push 4), .fr (.slotRef 0 1),
    .tls (.setNargs 1), .call 3693, .fr (.pop 4), .op (.li 5 268435600), .tls (.store 5 4 3), .fr (.pop 16), .br .br 199, .fr (.slotRef 0 1),
    .tls (.setNargs 1), .call 3693, .tls (.setNargs 0), .call 3650, .skip false, .skip false, .op (.li 5 536877936), .op (.shr 5 5 1),
    .op (.load 6 5 2), .op (.cmpImm 6 0), .br .beq 125, .op (.li 5 536877152), .op (.shr 5 5 1), .tls (.load 6 5 3), .op (.cmpImm 6 0), .br .bne 144,
    .op (.li 5 536877760), .op (.shr 5 5 1), .op (.load 6 5 3), .op (.cmpImm 6 0), .br .beq 125, .op (.li 5 537180736), .op (.shr 5 5 1),
    .op (.load 6 5 0), .op (.cmpImm 6 0), .br .bne 144, .op (.li 6 536878912), .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 144,
    .op (.objRef 5 6 1), .br (.bnull 5) 144, .op (.objTag 6 5), .op (.cmpImm 6 2), .br .bne 144, .op (.car 6 5), .op (.li 7 507148864), .op (.cmp 6 7),
    .br .bne 144, .op (.cdr 5 5), .op (.cmpImm 5 195932341), .br .beq 144, .tls (.setMv 1), .br .br 149, .op (.li 0 507148864), .op (.li 1 2),
    .tls (.setNargs 2), .call 306, .op (.mov 5 16), .fr (.slotSet 3 5), .op (.mov 4 19), .op (.li 5 536877936), .op (.shr 5 5 1), .op (.load 6 5 2),
    .op (.cmpImm 6 0), .br .beq 171, .op (.li 5 536877152), .op (.shr 5 5 1), .tls (.load 6 5 3), .op (.cmpImm 6 0), .br .bne 188,
    .op (.li 5 536877760), .op (.shr 5 5 1), .op (.load 6 5 3), .op (.cmpImm 6 0), .br .beq 171, .op (.li 5 537178086), .op (.shr 5 5 1),
    .op (.load 6 5 0), .op (.cmpImm 6 0), .br .bne 188, .op (.li 5 536878912), .op (.shr 5 5 1), .op (.load 5 5 3), .op (.testImm 5 1), .br .beq 188,
    .op (.objRef 6 5 2), .br (.bnull 6) 188, .op (.objTag 5 6), .op (.cmpImm 5 2), .br .bne 188, .op (.car 5 6), .op (.li 7 287223782), .op (.cmp 5 7),
    .br .bne 188, .op (.setcdr 6 4), .tls (.setMv 1), .br .br 193, .op (.mov 1 4), .op (.li 0 287223782), .op (.li 2 4), .tls (.setNargs 3), .call 309,
    .op (.mov 4 19), .skip false, .fr (.slotSet 2 4), .tls (.setMv 1), .fr (.slotRef 16 2), .skip false, .skip false, .skip true, .ret]⟩

/-- All of them. -/
def all : List (Nat × Fn) := [(dynbLookup, dynbLookupF), (dynbFind, dynbFindF), (unboundP, unboundPF), (framePush, framePushF), (barrierPop, barrierPopF), (selfBase, selfBaseF), (faultCode, faultCodeF), (takeFault, takeFaultF), (contained, containedF)]

end Mvmproof.Co.Catch
