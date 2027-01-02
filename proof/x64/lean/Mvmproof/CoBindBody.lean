import Mvmproof.Program

/-! Made by `tools/fnlit.py` from a dump of the image; `imgcheck` compares it with the image. -/
namespace Mvmproof.Co.Bind
set_option maxRecDepth 4000

/-- `%DYNBIND-C` -/
def dynbindC : Nat := 316
def dynbindCF : Fn := ⟨8, [
    .fr (.enter 3), .fr (.slotSet 0 0), .fr (.slotSet 1 1), .fr (.slotSet 2 2), .op (.li 16 536877936), .op (.shr 16 16 1), .op (.load 16 16 2),
    .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .beq 34, .op (.li 16 536877152), .op (.shr 16 16 1), .tls (.load 16 16 2), .op (.shl 16 16 1),
    .op (.cmpImm 16 0), .br .bne 41, .op (.li 16 536877160), .op (.shr 16 16 1), .tls (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0),
    .br .bne 41, .op (.li 16 536877760), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne 41,
    .op (.li 16 536877768), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne 41, .fr (.slotRef 0 0),
    .fr (.slotRef 1 1), .fr (.slotRef 2 2), .tls (.setNargs 3), .call 315, .skip true, .ret, .fr (.slotRef 0 0), .fr (.slotRef 1 1), .tls (.setNargs 2),
    .call 302, .skip true, .ret]⟩

/-- `%DYNBIND` -/
def dynbind : Nat := 302
def dynbindF : Fn := ⟨16, [
    .fr (.enter 2), .fr (.slotSet 0 0), .fr (.slotSet 1 1), .skip false, .fr (.slotSet 2 0), .op (.mov 4 1), .fr (.slotSet 3 1), .skip false,
    .skip false, .fr (.slotRef 5 2), .fr (.slotSet 5 5), .fr (.slotRef 5 3), .fr (.slotSet 6 5), .op (.li 16 536877936), .op (.shr 16 16 1),
    .op (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne 27, .fr (.slotRef 0 5), .fr (.slotRef 1 6), .tls (.setNargs 2), .call 327,
    .skip false, .skip false, .skip true, .ret, .op (.li 16 536877152), .op (.shr 16 16 1), .tls (.load 16 16 2), .op (.shl 16 16 1),
    .op (.cmpImm 16 0), .br .bne 227, .op (.li 16 536877160), .op (.shr 16 16 1), .tls (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0),
    .br .bne 227, .op (.li 16 536877760), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .fr (.push 16), .op (.li 5 537133056),
    .op (.li 6 18446744073172680704), .op (.add 5 5 6), .fr (.pop 16), .op (.cmp 16 5), .br .bne 227, .op (.li 16 536877768), .op (.shr 16 16 1),
    .op (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne 227, .op (.li 16 537133056), .op (.li 6 6336), .op (.add 16 16 6),
    .op (.shr 16 16 1), .op (.load 16 16 3), .fr (.push 16), .op (.li 5 537133056), .op (.li 6 8192), .op (.add 5 5 6), .fr (.pop 16), .op (.cmp 16 5),
    .br .beq 99, .op (.objTag 6 16), .op (.cmpImm 6 18), .br .bne 80, .op (.objSubtag 6 16), .op (.cmpImm 6 192), .br .bge 93, .op (.cmpImm 6 96),
    .br .beq 93, .op (.cmpImm 6 100), .br .beq 93, .op (.cmpImm 6 102), .br .beq 93, .op (.objTag 6 5), .op (.cmpImm 6 18), .br .bne 227,
    .op (.objSubtag 6 5), .op (.cmpImm 6 192), .br .bge 93, .op (.cmpImm 6 96), .br .beq 93, .op (.cmpImm 6 100), .br .beq 93, .op (.cmpImm 6 102),
    .br .beq 93, .br .br 227, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3116, .br (.bnull 16) 227, .br .br 101,
    .op (.li 16 3735883785), .br (.bnull 16) 227, .op (.li 16 537133056), .op (.li 5 6320), .op (.add 16 16 5), .op (.shr 16 16 1), .op (.load 16 16 3),
    .op (.cmpImm 16 1792), .br .bge 227, .skip false, .op (.li 5 537133056), .op (.li 6 6304), .op (.add 5 5 6), .op (.shr 5 5 1), .op (.load 5 5 3),
    .fr (.slotSet 7 5), .op (.li 5 537133056), .op (.li 6 6320), .op (.add 5 5 6), .op (.shr 5 5 1), .op (.load 5 5 3), .fr (.slotSet 8 5),
    .op (.li 5 537133056), .op (.li 7 40960), .op (.add 5 5 7), .fr (.push 5), .fr (.slotRef 6 5), .op (.li 7 8190), .op (.bor 8 6 7),
    .op (.testImm 8 1), .br .bne 409, .op (.band 6 6 7), .fr (.pop 5), .op (.add 5 5 6), .fr (.slotSet 9 5), .fr (.slotRef 16 5), .fr (.push 16),
    .fr (.slotRef 5 7), .op (.shr 5 5 1), .fr (.pop 16), .op (.store 5 16 3), .fr (.slotRef 16 6), .fr (.push 16), .fr (.slotRef 5 7), .op (.li 6 16),
    .op (.add 5 5 6), .op (.shr 5 5 1), .fr (.pop 16), .op (.store 5 16 3), .fr (.slotRef 16 7), .op (.li 6 32), .op (.add 16 16 6), .fr (.push 16),
    .op (.li 5 537133056), .op (.li 6 6304), .op (.add 5 5 6), .op (.shr 5 5 1), .fr (.pop 16), .op (.store 5 16 3), .fr (.slotRef 16 8), .op (.li 6 2),
    .op (.add 16 16 6), .fr (.push 16), .op (.li 5 537133056), .op (.li 6 6320), .op (.add 5 5 6), .op (.shr 5 5 1), .fr (.pop 16), .op (.store 5 16 3),
    .skip false, .fr (.slotRef 5 9), .op (.shr 5 5 1), .op (.load 5 5 0), .op (.shl 5 5 1), .fr (.slotSet 10 5), .op (.mov 16 5), .op (.testImm 5 1),
    .br .bne 417, .op (.cmpImm 5 510), .br .bge 189, .fr (.slotRef 16 10), .op (.li 6 2), .op (.add 16 16 6), .fr (.push 16), .fr (.slotRef 5 9),
    .op (.shr 5 5 1), .fr (.pop 16), .op (.sar 16 16 1), .op (.store 5 16 0), .op (.shl 16 16 1), .skip false, .fr (.slotRef 16 8), .op (.li 6 2),
    .op (.add 16 16 6), .fr (.push 16), .op (.li 5 537133056), .op (.li 7 38912), .op (.add 5 5 7), .fr (.push 5), .fr (.slotRef 6 5), .op (.li 8 1022),
    .op (.bor 9 6 8), .op (.testImm 9 1), .br .bne 423, .op (.band 6 6 8), .fr (.push 6), .fr (.slotRef 7 5), .op (.li 8 1022), .op (.bor 9 7 8),
    .op (.testImm 9 1), .br .bne 433, .op (.band 7 7 8), .fr (.pop 6), .op (.add 6 6 7), .fr (.pop 5), .op (.add 5 5 6), .op (.shr 5 5 1),
    .fr (.pop 16), .op (.sar 16 16 1), .op (.store 5 16 1), .op (.shl 16 16 1), .tls (.setMv 1), .fr (.slotRef 16 6), .skip false, .skip false,
    .skip false, .skip true, .ret, .skip false, .tls (.setNargs 0), .call 274, .op (.mov 5 16), .fr (.slotSet 7 5), .op (.cmpImm 5 0), .br .bne 254,
    .skip false, .fr (.slotRef 0 5), .tls (.setNargs 1), .call 305, .op (.mov 5 16), .fr (.slotSet 8 5), .br (.bnull 5) 248, .fr (.slotRef 16 6),
    .op (.setcdr 5 16), .skip true, .tls (.setMv 1), .fr (.slotRef 16 6), .skip false, .br .br 404, .fr (.slotRef 0 5), .fr (.slotRef 1 6),
    .tls (.setNargs 2), .call 304, .skip false, .br .br 404, .skip false, .fr (.slotRef 0 7), .tls (.setNargs 1), .call 281, .op (.mov 5 16),
    .fr (.slotSet 8 5), .fr (.slotRef 0 7), .tls (.setNargs 1), .call 288, .op (.mov 5 16), .fr (.slotSet 9 5), .fr (.slotRef 16 8), .fr (.push 16),
    .fr (.push 6), .fr (.slotRef 0 7), .tls (.setNargs 1), .call 283, .op (.mov 5 16), .fr (.pop 6), .fr (.pop 16), .op (.bor 6 16 5),
    .op (.testImm 6 1), .br .bne 443, .op (.cmp 16 5), .br .blt 280, .br .br 306, .fr (.slotRef 0 7), .tls (.setNargs 1), .call 283,
    .op (.testImm 16 1), .br .bne 449, .op (.cmpImm 16 128), .br .ble 326, .fr (.slotRef 16 8), .fr (.push 16), .fr (.push 6), .fr (.slotRef 0 7),
    .tls (.setNargs 1), .call 283, .op (.mov 5 16), .fr (.pop 6), .op (.li 7 128), .op (.bor 8 5 7), .op (.testImm 8 1), .br .bne 455, .chk .sub 5 5 7,
    .fr (.pop 16), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 463, .op (.cmp 16 5), .br .bne 326, .fr (.slotRef 0 7), .tls (.setNargs 1),
    .call 287, .br (.bnull 16) 322, .skip false, .fr (.slotRef 5 5), .fr (.slotSet 10 5), .fr (.slotRef 5 6), .fr (.slotSet 11 5), .fr (.slotRef 16 10),
    .fr (.slotSet 2 16), .fr (.slotSet 3 5), .op (.mov 16 19), .skip false, .yield, .br .br 8, .fr (.slotRef 0 5), .tls (.setNargs 1), .call 300,
    .br .br 403, .fr (.slotRef 16 5), .fr (.push 16), .fr (.slotRef 5 9), .op (.shr 5 5 1), .fr (.pop 16), .op (.store 5 16 3), .fr (.slotRef 16 6),
    .fr (.push 16), .fr (.slotRef 5 9), .op (.li 6 16), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 469, .chk .add 5 5 6, .op (.shr 5 5 1),
    .fr (.pop 16), .op (.store 5 16 3), .fr (.slotRef 5 7), .fr (.push 5), .fr (.slotRef 5 9), .op (.li 6 32), .op (.bor 7 5 6), .op (.testImm 7 1),
    .br .bne 475, .chk .add 5 5 6, .fr (.push 5), .fr (.slotRef 2 8), .op (.li 5 2), .op (.bor 6 2 5), .op (.testImm 6 1), .br .bne 481,
    .chk .add 2 2 5, .fr (.pop 1), .fr (.pop 0), .tls (.setNargs 3), .call 289, .skip false, .fr (.slotRef 0 7), .tls (.setNargs 1), .call 291,
    .op (.mov 5 16), .fr (.slotSet 10 5), .op (.cmpImm 5 0), .br .bne 371, .br .br 400, .fr (.slotRef 0 7), .fr (.slotRef 1 10), .fr (.slotRef 2 5),
    .tls (.setNargs 3), .call 294, .fr (.slotRef 16 8), .op (.li 6 2), .op (.bor 7 16 6), .op (.testImm 7 1), .br .bne 487, .chk .add 16 16 6,
    .fr (.push 16), .fr (.slotRef 0 7), .op (.li 6 6336), .op (.bor 7 0 6), .op (.testImm 7 1), .br .bne 494, .chk .add 0 0 6, .op (.shr 0 0 1),
    .op (.load 0 0 3), .fr (.slotRef 1 5), .tls (.setNargs 2), .call 285, .op (.mov 5 16), .op (.shr 5 5 1), .fr (.pop 16), .op (.sar 16 16 1),
    .op (.store 5 16 1), .op (.shl 16 16 1), .skip false, .tls (.setMv 1), .fr (.slotRef 16 6), .skip false, .skip false, .skip false, .skip false,
    .skip true, .ret, .fr (.push 5), .op (.mov 0 6), .op (.mov 1 7), .tls (.setNargs 2), .call 3224, .op (.mov 6 16), .fr (.pop 5), .br .br 131,
    .op (.mov 0 16), .op (.li 1 510), .tls (.setNargs 2), .call 3244, .br (.bnull 16) 189, .br .br 179, .fr (.push 5), .fr (.push 7), .op (.mov 0 6),
    .op (.mov 1 8), .tls (.setNargs 2), .call 3224, .op (.mov 6 16), .fr (.pop 7), .fr (.pop 5), .br .br 204, .fr (.push 5), .fr (.push 6),
    .op (.mov 0 7), .op (.mov 1 8), .tls (.setNargs 2), .call 3224, .op (.mov 7 16), .fr (.pop 6), .fr (.pop 5), .br .br 211, .op (.mov 0 16),
    .op (.mov 1 5), .tls (.setNargs 2), .call 3247, .br (.bnull 16) 280, .br .br 306, .op (.mov 0 16), .op (.li 1 128), .tls (.setNargs 2), .call 3245,
    .br (.bnull 16) 326, .br .br 287, .fr (.push 6), .op (.mov 0 5), .op (.mov 1 7), .tls (.setNargs 2), .call 3221, .op (.mov 5 16), .fr (.pop 6),
    .br .br 300, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3248, .br (.bnull 16) 326, .br .br 306, .op (.mov 0 5), .op (.mov 1 6),
    .tls (.setNargs 2), .call 3217, .op (.mov 5 16), .br .br 340, .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3217, .op (.mov 5 16),
    .br .br 351, .op (.mov 0 2), .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .op (.mov 2 16), .br .br 358, .fr (.push 5), .op (.mov 0 16),
    .op (.mov 1 6), .tls (.setNargs 2), .call 3217, .fr (.pop 5), .br .br 382, .fr (.push 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3217,
    .op (.mov 0 16), .fr (.pop 5), .br .br 389]⟩

/-- `%DYNUNBIND-C` -/
def dynunbindC : Nat := 317
def dynunbindCF : Fn := ⟨8, [
    .fr (.enter 3), .tls (.getNargs 4), .op (.cmpImm 4 6), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 161605178),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .fr (.slotSet 1 1), .fr (.slotSet 2 2),
    .op (.li 16 536877936), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .beq 47, .op (.li 16 536877152),
    .op (.shr 16 16 1), .tls (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne 54, .op (.li 16 536877160), .op (.shr 16 16 1),
    .tls (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne 54, .op (.li 16 536877760), .op (.shr 16 16 1), .op (.load 16 16 2),
    .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne 54, .op (.li 16 536877768), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1),
    .op (.cmpImm 16 0), .br .bne 54, .fr (.slotRef 0 0), .fr (.slotRef 1 1), .fr (.slotRef 2 2), .tls (.setNargs 3), .call 315, .skip true, .ret,
    .fr (.slotRef 0 0), .fr (.slotRef 1 1), .tls (.setNargs 2), .call 303, .skip true, .ret]⟩

/-- `%DYNUNBIND` -/
def dynunbind : Nat := 303
def dynunbindF : Fn := ⟨8, [
    .fr (.enter 2), .tls (.getNargs 4), .op (.cmpImm 4 4), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 252049782),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .fr (.slotSet 1 1), .op (.li 16 536877936),
    .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne 28, .fr (.slotRef 0 0), .fr (.slotRef 1 1),
    .tls (.setNargs 2), .call 327, .skip true, .ret, .op (.li 16 536877152), .op (.shr 16 16 1), .tls (.load 16 16 2), .op (.shl 16 16 1),
    .op (.cmpImm 16 0), .br .bne 154, .op (.li 16 536877160), .op (.shr 16 16 1), .tls (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0),
    .br .bne 154, .op (.li 16 536877760), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .fr (.push 16), .op (.li 4 537133056),
    .op (.li 5 18446744073172680704), .op (.add 4 4 5), .fr (.pop 16), .op (.cmp 16 4), .br .bne 154, .op (.li 16 536877768), .op (.shr 16 16 1),
    .op (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne 154, .op (.li 16 537133056), .op (.li 4 6320), .op (.add 16 16 4),
    .op (.shr 16 16 1), .op (.load 16 16 3), .op (.cmpImm 16 0), .br .ble 154, .op (.li 16 537133056), .op (.li 6 6304), .op (.add 16 16 6),
    .op (.shr 16 16 1), .op (.load 16 16 3), .op (.li 5 32), .op (.sub 16 16 5), .op (.shr 16 16 1), .op (.load 16 16 3), .fr (.slotRef 4 0),
    .op (.cmp 16 4), .br .bne 154, .skip false, .op (.li 4 537133056), .op (.li 5 6304), .op (.add 4 4 5), .op (.shr 4 4 1), .op (.load 4 4 3),
    .fr (.slotSet 2 4), .op (.li 4 537133056), .op (.li 5 6320), .op (.add 4 4 5), .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.slotSet 3 4),
    .op (.li 4 537133056), .op (.li 6 40960), .op (.add 4 4 6), .fr (.push 4), .fr (.slotRef 5 0), .op (.li 6 8190), .op (.bor 7 5 6),
    .op (.testImm 7 1), .br .bne 258, .op (.band 5 5 6), .fr (.pop 4), .op (.add 4 4 5), .fr (.slotSet 4 4), .fr (.slotRef 16 3), .op (.li 5 2),
    .op (.sub 16 16 5), .fr (.push 16), .op (.li 4 537133056), .op (.li 5 6320), .op (.add 4 4 5), .op (.shr 4 4 1), .fr (.pop 16), .op (.store 4 16 3),
    .fr (.slotRef 16 2), .op (.li 5 32), .op (.sub 16 16 5), .fr (.push 16), .op (.li 4 537133056), .op (.li 5 6304), .op (.add 4 4 5),
    .op (.shr 4 4 1), .fr (.pop 16), .op (.store 4 16 3), .skip false, .fr (.slotRef 4 4), .op (.shr 4 4 1), .op (.load 4 4 0), .op (.shl 4 4 1),
    .fr (.slotSet 5 4), .op (.mov 16 4), .op (.testImm 4 1), .br .bne 264, .op (.cmpImm 4 0), .br .ble 148, .fr (.slotRef 16 5), .op (.testImm 16 1),
    .br .bne 270, .op (.cmpImm 16 510), .br .bge 148, .fr (.slotRef 16 5), .op (.li 5 2), .op (.sub 16 16 5), .fr (.push 16), .fr (.slotRef 4 4),
    .op (.shr 4 4 1), .fr (.pop 16), .op (.sar 16 16 1), .op (.store 4 16 0), .op (.shl 16 16 1), .skip false, .tls (.setMv 1), .fr (.slotRef 16 1),
    .skip false, .skip true, .ret, .skip false, .tls (.setNargs 0), .call 274, .op (.mov 4 16), .fr (.slotSet 2 4), .op (.cmpImm 4 0), .br .bne 181,
    .skip false, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 305, .op (.mov 4 16), .fr (.slotSet 3 4), .br (.bnull 4) 175, .fr (.slotRef 16 1),
    .op (.setcdr 4 16), .skip true, .tls (.setMv 1), .fr (.slotRef 16 1), .skip false, .br .br 255, .fr (.slotRef 0 0), .fr (.slotRef 1 1),
    .tls (.setNargs 2), .call 304, .skip false, .br .br 255, .skip false, .fr (.slotRef 0 2), .tls (.setNargs 1), .call 281, .op (.mov 4 16),
    .fr (.slotSet 3 4), .op (.mov 16 4), .op (.testImm 4 1), .br .bne 276, .op (.cmpImm 4 0), .br .ble 222, .fr (.slotRef 4 2), .fr (.push 4),
    .fr (.slotRef 4 0), .fr (.push 4), .fr (.slotRef 0 2), .tls (.setNargs 1), .call 288, .op (.mov 4 16), .op (.li 5 32), .op (.bor 6 4 5),
    .op (.testImm 6 1), .br .bne 282, .chk .sub 4 4 5, .fr (.push 4), .fr (.slotRef 3 3), .op (.li 4 2), .op (.bor 5 3 4), .op (.testImm 5 1),
    .br .bne 288, .chk .sub 3 3 4, .fr (.pop 2), .fr (.pop 1), .fr (.pop 0), .tls (.setNargs 4), .call 299, .op (.cmpImm 16 2), .br .bne 222,
    .tls (.setMv 1), .fr (.slotRef 16 1), .br .br 254, .tls (.setNargs 0), .call 272, .op (.cmpImm 16 0), .br .bne 252, .fr (.slotRef 0 2),
    .fr (.slotRef 1 0), .tls (.setNargs 2), .call 298, .op (.cmpImm 16 0), .br .bne 252, .skip false, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 305,
    .op (.mov 4 16), .fr (.slotSet 4 4), .br (.bnull 4) 246, .fr (.slotRef 16 1), .op (.setcdr 4 16), .skip true, .tls (.setMv 1), .fr (.slotRef 16 1),
    .skip false, .br .br 254, .fr (.slotRef 0 0), .fr (.slotRef 1 1), .tls (.setNargs 2), .call 304, .skip false, .br .br 254, .tls (.setMv 1),
    .fr (.slotRef 16 1), .skip false, .skip false, .skip true, .ret, .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3224, .op (.mov 5 16),
    .br .br 99, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3245, .br (.bnull 16) 148, .br .br 133, .op (.mov 0 16), .op (.li 1 510),
    .tls (.setNargs 2), .call 3244, .br (.bnull 16) 148, .br .br 138, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3245,
    .br (.bnull 16) 222, .br .br 192, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3221, .op (.mov 4 16), .br .br 205, .op (.mov 0 3),
    .op (.mov 1 4), .tls (.setNargs 2), .call 3221, .op (.mov 3 16), .br .br 212]⟩

/-- `%GV-SAVE-FILL` -/
def gvSaveFill : Nat := 313
def gvSaveFillF : Fn := ⟨8, [
    .fr (.enter 2), .fr (.slotSet 0 0), .fr (.slotSet 1 1), .op (.li 16 536877936), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1),
    .op (.cmpImm 16 0), .br .beq 137, .op (.li 16 536877152), .op (.shr 16 16 1), .tls (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0),
    .br .bne 182, .op (.li 16 536877160), .op (.shr 16 16 1), .tls (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne 182, .skip false,
    .op (.li 4 536877760), .op (.shr 4 4 1), .op (.load 4 4 2), .op (.shl 4 4 1), .op (.cmpImm 4 0), .br .bne 47, .op (.li 4 536877768),
    .op (.shr 4 4 1), .op (.load 4 4 2), .op (.shl 4 4 1), .op (.li 5 0), .op (.cmp 4 5), .br .beq 41, .op (.mov 4 19), .fr (.slotSet 2 4),
    .br (.bnull 4) 54, .skip false, .br (.bnull 4) 182, .br .br 137, .op (.li 4 3735883785), .fr (.slotSet 2 4), .br (.bnull 4) 54, .skip false,
    .br (.bnull 4) 182, .br .br 137, .op (.mov 4 19), .fr (.slotSet 2 4), .br (.bnull 4) 54, .fr (.slotRef 16 2), .skip false, .br (.bnull 16) 182,
    .br .br 137, .op (.li 16 536877760), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .fr (.push 16), .op (.li 4 537133056),
    .op (.li 5 18446744073172680704), .op (.add 4 4 5), .fr (.pop 16), .op (.cmp 16 4), .br .beq 96, .op (.objTag 5 16), .op (.cmpImm 5 18),
    .br .bne 77, .op (.objSubtag 5 16), .op (.cmpImm 5 192), .br .bge 90, .op (.cmpImm 5 96), .br .beq 90, .op (.cmpImm 5 100), .br .beq 90,
    .op (.cmpImm 5 102), .br .beq 90, .op (.objTag 5 4), .op (.cmpImm 5 18), .br .bne 134, .op (.objSubtag 5 4), .op (.cmpImm 5 192), .br .bge 90,
    .op (.cmpImm 5 96), .br .beq 90, .op (.cmpImm 5 100), .br .beq 90, .op (.cmpImm 5 102), .br .beq 90, .br .br 134, .op (.mov 0 16), .op (.mov 1 4),
    .tls (.setNargs 2), .call 3116, .br (.bnull 16) 134, .br .br 98, .op (.li 16 3735883785), .br (.bnull 16) 134, .op (.li 16 536877768),
    .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne 130, .op (.li 16 537133056), .op (.li 6 40960),
    .op (.add 16 16 6), .fr (.push 16), .fr (.slotRef 5 0), .op (.li 6 8190), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 187, .op (.band 5 5 6),
    .fr (.pop 16), .op (.add 16 16 5), .op (.shr 16 16 1), .op (.load 16 16 0), .op (.shl 16 16 1), .op (.li 4 0), .op (.cmp 16 4), .br .beq 126,
    .op (.mov 16 19), .skip false, .br (.bnull 16) 182, .br .br 137, .op (.li 16 3735883785), .skip false, .br (.bnull 16) 182, .br .br 137,
    .op (.mov 16 19), .skip false, .br (.bnull 16) 182, .br .br 137, .op (.mov 16 19), .skip false, .br (.bnull 16) 182, .skip false,
    .fr (.slotRef 0 0), .fr (.slotRef 1 1), .tls (.setNargs 2), .call 314, .op (.mov 4 16), .fr (.slotSet 2 4), .br (.bnull 4) 176, .skip false,
    .br (.bnull 4) 152, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 154, .op (.cdr 4 4), .br .br 170, .op (.mov 4 19), .br .br 170, .fr (.push 5),
    .fr (.push 4), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 193, .op (.objRef 1 6 0), .op (.cmpImm 1 0),
    .br .beq 193, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3873, .op (.mov 4 16), .fr (.pop 5), .tls (.setMv 1), .op (.mov 16 4),
    .skip false, .skip false, .skip true, .ret, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 309, .skip false, .skip true, .ret, .fr (.slotRef 0 0),
    .tls (.setNargs 1), .call 309, .skip true, .ret, .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3224, .op (.mov 5 16), .br .br 114,
    .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3), .call 9927, .op (.mov 1 16), .fr (.pop 5),
    .br .br 165]⟩

/-- `%GV-SAVE` -/
def gvSave : Nat := 309
def gvSaveF : Fn := ⟨8, [
    .fr (.enter 1), .fr (.slotSet 0 0), .op (.li 16 536877936), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0),
    .br .bne 51, .skip false, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 305, .op (.mov 4 16), .fr (.slotSet 1 4), .br (.bnull 4) 46, .skip false,
    .br (.bnull 4) 22, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 24, .op (.cdr 4 4), .br .br 40, .op (.mov 4 19), .br .br 40, .fr (.push 5),
    .fr (.push 4), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 106, .op (.objRef 1 6 0), .op (.cmpImm 1 0),
    .br .beq 106, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3873, .op (.mov 4 16), .fr (.pop 5), .tls (.setMv 1), .op (.mov 16 4),
    .skip false, .skip false, .skip true, .ret, .op (.li 0 391864682), .op (.sar 16 0 1), .skip false, .skip true, .ret, .skip false,
    .fr (.slotRef 0 0), .tls (.setNargs 1), .call 307, .op (.mov 4 16), .fr (.slotSet 1 4), .op (.cmpImm 4 0), .br .bne 100, .skip false,
    .fr (.slotRef 0 0), .tls (.setNargs 1), .call 305, .op (.mov 4 16), .fr (.slotSet 2 4), .br (.bnull 4) 96, .skip false, .br (.bnull 4) 73,
    .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 75, .op (.cdr 4 4), .br .br 91, .op (.mov 4 19), .br .br 91, .fr (.push 5), .fr (.push 4),
    .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 115, .op (.objRef 1 6 0), .op (.cmpImm 1 0), .br .beq 115,
    .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3873, .op (.mov 4 16), .fr (.pop 5), .tls (.setMv 1), .op (.mov 16 4), .skip false,
    .skip false, .br .br 103, .op (.li 0 391864682), .op (.sar 16 0 1), .skip false, .br .br 103, .fr (.slotRef 16 1), .op (.shr 16 16 1),
    .op (.load 16 16 3), .skip false, .skip true, .ret, .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3),
    .call 9927, .op (.mov 1 16), .fr (.pop 5), .br .br 35, .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090),
    .tls (.setNargs 3), .call 9927, .op (.mov 1 16), .fr (.pop 5), .br .br 86]⟩

/-- `%DYNB-BBLK` -/
def bblk : Nat := 274
def bblkF : Fn := ⟨8, [
    .fr (.enter 0), .skip false, .tls (.setNargs 0), .call 272, .op (.mov 4 16), .fr (.slotSet 0 4), .op (.cmpImm 4 0), .br .bne 13, .tls (.setNargs 0),
    .call 273, .skip false, .skip true, .ret, .tls (.setMv 1), .fr (.slotRef 16 0), .skip false, .skip true, .ret]⟩

/-- `%DYNB-BLOCK` -/
def block : Nat := 272
def blockF : Fn := ⟨8, [
    .fr (.enter 0), .skip false, .op (.li 4 536877152), .op (.shr 4 4 1), .tls (.load 4 4 2), .op (.shl 4 4 1), .fr (.slotSet 0 4),
    .op (.li 4 536877160), .op (.shr 4 4 1), .tls (.load 4 4 2), .op (.shl 4 4 1), .fr (.slotSet 1 4), .op (.cmpImm 4 0), .br .bne 34,
    .fr (.slotRef 16 0), .op (.cmpImm 16 0), .br .bne 22, .op (.li 16 0), .skip false, .tls (.setMv 1), .skip true, .ret, .op (.li 16 536870912),
    .fr (.push 16), .fr (.slotRef 4 0), .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 100, .chk .add 16 16 4, .skip false,
    .tls (.setMv 1), .skip true, .ret, .fr (.slotRef 16 1), .op (.li 4 4294967296), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 108,
    .op (.cmp 16 4), .br .blt 73, .fr (.slotRef 16 1), .op (.li 4 8589934592), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 114, .chk .sub 16 16 4,
    .op (.li 4 131072), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 119, .chk .mul 16 16 4, .op (.li 4 131072), .op (.bor 5 16 4),
    .op (.testImm 5 1), .br .bne 124, .chk .mul 16 16 4, .fr (.push 16), .fr (.slotRef 4 0), .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1),
    .br .bne 129, .chk .add 16 16 4, .op (.li 4 536870912), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 134, .chk .add 16 16 4, .skip false,
    .tls (.setMv 1), .skip true, .ret, .fr (.slotRef 16 1), .op (.li 4 131072), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 142, .chk .mul 16 16 4,
    .op (.li 4 131072), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 147, .chk .mul 16 16 4, .fr (.push 16), .fr (.slotRef 4 0), .fr (.pop 16),
    .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 152, .chk .add 16 16 4, .op (.li 4 536870912), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 157,
    .chk .add 16 16 4, .skip false, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3217, .skip false,
    .tls (.setMv 1), .skip true, .ret, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3247, .br (.bnull 16) 73, .br .br 41, .op (.mov 0 16),
    .op (.mov 1 4), .tls (.setNargs 2), .call 3221, .br .br 47, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3219, .br .br 52,
    .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3219, .br .br 57, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3217,
    .br .br 64, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3217, .skip false, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 16),
    .op (.mov 1 4), .tls (.setNargs 2), .call 3219, .br .br 79, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3219, .br .br 84,
    .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3217, .br .br 91, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3217,
    .skip false, .tls (.setMv 1), .skip true, .ret]⟩

/-- `%DYNB-DEPTH` -/
def depth : Nat := 281
def depthF : Fn := ⟨8, [
    .fr (.enter 1), .fr (.slotSet 0 0), .op (.mov 16 0), .op (.li 4 6320), .op (.bor 5 0 4), .op (.testImm 5 1), .br .bne 12, .chk .add 16 0 4,
    .op (.shr 16 16 1), .op (.load 16 16 3), .skip true, .ret, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3217, .op (.shr 16 16 1),
    .op (.load 16 16 3), .skip true, .ret]⟩

/-- `%DYNB-NEXT` -/
def next : Nat := 288
def nextF : Fn := ⟨8, [
    .fr (.enter 1), .fr (.slotSet 0 0), .skip false, .op (.mov 4 0), .op (.li 5 6304), .op (.bor 6 0 5), .op (.testImm 6 1), .br .bne 25,
    .chk .add 4 0 5, .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.slotSet 1 4), .op (.cmpImm 4 0), .br .bne 20, .fr (.slotRef 0 0), .tls (.setNargs 1),
    .call 282, .skip false, .skip true, .ret, .tls (.setMv 1), .fr (.slotRef 16 1), .skip false, .skip true, .ret, .op (.mov 0 4), .op (.mov 1 5),
    .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .br .br 9]⟩

/-- `%DYNB-CAPACITY` -/
def capacity : Nat := 283
def capacityF : Fn := ⟨8, [
    .fr (.enter 1), .fr (.slotSet 0 0), .skip false, .op (.mov 4 0), .op (.li 5 6336), .op (.bor 6 0 5), .op (.testImm 6 1), .br .bne 25,
    .chk .add 4 0 5, .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.slotSet 1 4), .op (.cmpImm 4 0), .br .bne 19, .tls (.setMv 1), .op (.li 16 114),
    .skip false, .skip true, .ret, .fr (.slotRef 0 1), .tls (.setNargs 1), .call 284, .skip false, .skip true, .ret, .op (.mov 0 4), .op (.mov 1 5),
    .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .br .br 9]⟩

/-- `%DYNB-EXT-CAP` -/
def extCap : Nat := 284
def extCapF : Fn := ⟨8, [
    .fr (.enter 1), .fr (.slotSet 0 0), .op (.mov 16 0), .op (.li 4 16), .op (.bor 5 0 4), .op (.testImm 5 1), .br .bne 12, .chk .sub 16 0 4,
    .op (.shr 16 16 1), .op (.load 16 16 3), .skip true, .ret, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3221, .op (.shr 16 16 1),
    .op (.load 16 16 3), .skip true, .ret]⟩

/-- `%DYNB-SET-TOP` -/
def setTop : Nat := 289
def setTopF : Fn := ⟨8, [
    .fr (.enter 3), .fr (.slotSet 0 0), .fr (.slotSet 1 1), .fr (.slotSet 2 2), .fr (.push 1), .op (.mov 4 0), .op (.li 5 6304), .op (.bor 6 0 5),
    .op (.testImm 6 1), .br .bne 29, .chk .add 4 0 5, .op (.shr 4 4 1), .fr (.pop 16), .op (.store 4 16 3), .fr (.slotRef 16 2), .fr (.push 16),
    .fr (.slotRef 4 0), .op (.li 5 6320), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 35, .chk .add 4 4 5, .op (.shr 4 4 1), .fr (.pop 16),
    .op (.store 4 16 3), .fr (.slotRef 16 2), .tls (.setMv 1), .skip true, .ret, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3217,
    .op (.mov 4 16), .br .br 11, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .br .br 22]⟩

/-- `%DYNB-FILTER` -/
def filter : Nat := 291
def filterF : Fn := ⟨8, [
    .fr (.enter 1), .fr (.slotSet 0 0), .op (.mov 16 0), .op (.li 4 6336), .op (.bor 5 0 4), .op (.testImm 5 1), .br .bne 40, .chk .add 16 0 4,
    .op (.shr 16 16 1), .op (.load 16 16 3), .op (.cmpImm 16 0), .br .bne 16, .op (.li 16 0), .tls (.setMv 1), .skip true, .ret, .skip false,
    .fr (.slotRef 4 0), .op (.li 5 6368), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 45, .chk .add 4 4 5, .op (.shr 4 4 1), .op (.load 4 4 3),
    .fr (.slotSet 1 4), .op (.cmpImm 4 0), .br .bne 35, .fr (.slotRef 16 0), .op (.li 4 6400), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 51,
    .chk .add 16 16 4, .br .br 36, .fr (.slotRef 16 1), .skip false, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 16), .op (.mov 1 4),
    .tls (.setNargs 2), .call 3217, .br .br 8, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .br .br 23,
    .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3217, .br .br 36]⟩

/-- `%DYNB-FILTER-WIDE-P` -/
def wideP : Nat := 292
def widePF : Fn := ⟨8, [
    .fr (.enter 1), .fr (.slotSet 0 0), .op (.mov 16 0), .op (.li 5 6368), .op (.bor 6 0 5), .op (.testImm 6 1), .br .bne 24, .chk .add 16 0 5,
    .op (.shr 16 16 1), .op (.load 16 16 3), .op (.li 4 0), .op (.cmp 16 4), .br .beq 14, .br .br 20, .op (.li 16 3735883785), .br (.bnull 16) 20,
    .op (.mov 16 19), .tls (.setMv 1), .skip true, .ret, .op (.li 16 3735883785), .tls (.setMv 1), .skip true, .ret, .op (.mov 0 16), .op (.mov 1 5),
    .tls (.setNargs 2), .call 3217, .br .br 8]⟩

/-- `%DYNB-FILTER-COUNT` -/
def filterCount : Nat := 294
def filterCountF : Fn := ⟨8, [
    .fr (.enter 3), .fr (.slotSet 0 0), .fr (.slotSet 1 1), .fr (.slotSet 2 2), .tls (.setNargs 1), .call 292, .br (.bnull 16) 49, .skip false,
    .fr (.slotRef 4 2), .op (.li 5 8190), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 81, .op (.band 4 4 5), .fr (.push 4), .fr (.slotRef 5 1),
    .fr (.pop 4), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 87, .chk .add 4 4 5, .fr (.slotSet 3 4), .op (.shr 4 4 1), .op (.load 4 4 0),
    .op (.shl 4 4 1), .fr (.slotSet 4 4), .op (.mov 16 4), .op (.testImm 4 1), .br .bne 93, .op (.cmpImm 4 510), .br .bge 44, .fr (.slotRef 16 4),
    .op (.li 5 2), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 99, .chk .add 16 16 5, .fr (.push 16), .fr (.slotRef 4 3), .op (.shr 4 4 1),
    .fr (.pop 16), .op (.sar 16 16 1), .op (.store 4 16 0), .op (.shl 16 16 1), .skip false, .op (.li 16 0), .tls (.setMv 1), .skip true, .ret,
    .skip false, .fr (.slotRef 0 1), .fr (.slotRef 1 2), .tls (.setNargs 2), .call 293, .op (.mov 4 16), .fr (.slotSet 3 4), .op (.shr 16 4 1),
    .op (.load 16 16 1), .op (.shl 16 16 1), .op (.li 5 2), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 104, .chk .add 16 16 5, .op (.li 5 131070),
    .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 109, .op (.band 16 16 5), .fr (.push 16), .fr (.slotRef 4 3), .op (.shr 4 4 1), .fr (.pop 16),
    .op (.sar 16 16 1), .op (.store 4 16 1), .op (.shl 16 16 1), .skip false, .op (.li 16 0), .tls (.setMv 1), .skip true, .ret, .op (.mov 0 4),
    .op (.mov 1 5), .tls (.setNargs 2), .call 3224, .op (.mov 4 16), .br .br 14, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3217,
    .op (.mov 4 16), .br .br 21, .op (.mov 0 16), .op (.li 1 510), .tls (.setNargs 2), .call 3244, .br (.bnull 16) 44, .br .br 31, .op (.mov 0 16),
    .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .br .br 37, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .br .br 64,
    .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3224, .br .br 69]⟩

/-- `%DYNB-FILTER-DROP` -/
def filterDrop : Nat := 297
def filterDropF : Fn := ⟨8, [
    .fr (.enter 4), .fr (.slotSet 0 0), .fr (.slotSet 1 1), .fr (.slotSet 2 2), .fr (.slotSet 3 3), .skip false, .tls (.setNargs 1), .call 292,
    .op (.mov 4 16), .fr (.slotSet 4 4), .fr (.slotRef 16 2), .fr (.slotRef 4 3), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 111, .op (.cmp 16 4),
    .br .blt 23, .op (.li 16 0), .tls (.setMv 1), .skip false, .tls (.setMv 1), .skip true, .ret, .skip false, .fr (.slotRef 4 2), .op (.shr 4 4 1),
    .op (.load 4 4 3), .fr (.slotSet 5 4), .fr (.slotRef 16 4), .br (.bnull 16) 73, .skip false, .op (.li 5 8190), .op (.bor 6 4 5), .op (.testImm 6 1),
    .br .bne 122, .op (.band 4 4 5), .fr (.push 4), .fr (.slotRef 5 1), .fr (.pop 4), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 128,
    .chk .add 4 4 5, .fr (.slotSet 6 4), .op (.shr 4 4 1), .op (.load 4 4 0), .op (.shl 4 4 1), .fr (.slotSet 7 4), .op (.mov 16 4), .op (.testImm 4 1),
    .br .bne 134, .op (.cmpImm 4 0), .br .ble 71, .fr (.slotRef 16 7), .op (.testImm 16 1), .br .bne 140, .op (.cmpImm 16 510), .br .bge 71,
    .fr (.slotRef 16 7), .op (.li 5 2), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 146, .chk .sub 16 16 5, .fr (.push 16), .fr (.slotRef 4 6),
    .op (.shr 4 4 1), .fr (.pop 16), .op (.sar 16 16 1), .op (.store 4 16 0), .op (.shl 16 16 1), .skip false, .br .br 101, .skip false,
    .fr (.slotRef 0 1), .fr (.slotRef 1 5), .tls (.setNargs 2), .call 293, .op (.mov 4 16), .fr (.slotSet 6 4), .op (.shr 16 4 1), .op (.load 16 16 1),
    .op (.shl 16 16 1), .op (.li 5 2), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 151, .chk .sub 16 16 5, .op (.li 5 131070), .op (.bor 6 16 5),
    .op (.testImm 6 1), .br .bne 156, .op (.band 16 16 5), .fr (.push 16), .fr (.slotRef 4 6), .op (.shr 4 4 1), .fr (.pop 16), .op (.sar 16 16 1),
    .op (.store 4 16 1), .op (.shl 16 16 1), .skip false, .skip false, .fr (.slotRef 16 2), .op (.li 4 32), .op (.bor 5 16 4), .op (.testImm 5 1),
    .br .bne 161, .chk .add 16 16 4, .fr (.slotSet 2 16), .yield, .br .br 10, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3247,
    .br (.bnull 16) 23, .op (.li 16 0), .tls (.setMv 1), .skip false, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 4), .op (.mov 1 5),
    .tls (.setNargs 2), .call 3224, .op (.mov 4 16), .br .br 36, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .op (.mov 4 16),
    .br .br 43, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3245, .br (.bnull 16) 71, .br .br 53, .op (.mov 0 16), .op (.li 1 510),
    .tls (.setNargs 2), .call 3244, .br (.bnull 16) 71, .br .br 58, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3221, .br .br 64,
    .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3221, .br .br 88, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3224,
    .br .br 93, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3217, .fr (.slotSet 2 16), .yield, .br .br 10]⟩

/-- `%DYNB-CACHE-SLOT` -/
def cacheSlot : Nat := 285
def cacheSlotF : Fn := ⟨8, [
    .fr (.enter 2), .fr (.slotSet 0 0), .fr (.slotSet 1 1), .tls (.setNargs 1), .call 284, .op (.testImm 16 1), .br .beq 12, .op (.mov 0 16),
    .op (.li 1 8), .tls (.setNargs 2), .call 2074, .br .br 22, .op (.mov 5 16), .op (.shl 16 16 4), .op (.mov 4 16), .op (.sar 4 4 4), .op (.cmp 4 5),
    .br .beq 22, .op (.mov 0 5), .op (.li 1 8), .tls (.setNargs 2), .call 2074, .fr (.push 16), .fr (.slotRef 4 1), .op (.li 5 1022), .op (.bor 6 4 5),
    .op (.testImm 6 1), .br .bne 62, .op (.band 4 4 5), .op (.testImm 4 1), .br .beq 37, .op (.mov 0 4), .op (.li 1 2), .tls (.setNargs 2), .call 2074,
    .op (.mov 4 16), .br .br 47, .op (.mov 6 4), .op (.shl 4 4 1), .op (.sar 5 4 1), .op (.cmp 5 6), .br .beq 47, .op (.mov 0 6), .op (.li 1 2),
    .tls (.setNargs 2), .call 2074, .op (.mov 4 16), .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 70, .chk .add 16 16 4,
    .fr (.push 16), .fr (.slotRef 4 0), .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 75, .chk .add 16 16 4, .tls (.setMv 1),
    .skip true, .ret, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3224, .op (.mov 4 16), .op (.testImm 4 1), .br .beq 37, .br .br 31,
    .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3217, .br .br 52, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3217,
    .tls (.setMv 1), .skip true, .ret]⟩

/-- `%DYNB-UNWIND` -/
def unwind : Nat := 299
def unwindF : Fn := ⟨8, [
    .fr (.enter 4), .fr (.slotSet 0 0), .fr (.slotSet 1 1), .fr (.slotSet 2 2), .fr (.slotSet 3 3), .fr (.push 2), .fr (.push 5), .tls (.setNargs 1),
    .call 282, .op (.mov 4 16), .fr (.pop 5), .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 108, .op (.cmp 16 4), .br .blt 104,
    .fr (.slotRef 16 2), .op (.shr 16 16 1), .op (.load 16 16 3), .fr (.push 16), .fr (.slotRef 4 1), .fr (.pop 16), .op (.cmp 16 4), .br .beq 56,
    .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 37, .op (.objSubtag 5 16), .op (.cmpImm 5 192), .br .bge 50, .op (.cmpImm 5 96), .br .beq 50,
    .op (.cmpImm 5 100), .br .beq 50, .op (.cmpImm 5 102), .br .beq 50, .op (.objTag 5 4), .op (.cmpImm 5 18), .br .bne 104, .op (.objSubtag 5 4),
    .op (.cmpImm 5 192), .br .bge 50, .op (.cmpImm 5 96), .br .beq 50, .op (.cmpImm 5 100), .br .beq 50, .op (.cmpImm 5 102), .br .beq 50, .br .br 104,
    .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3116, .br (.bnull 16) 104, .br .br 58, .op (.li 16 3735883785), .br (.bnull 16) 104,
    .skip false, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 291, .op (.mov 4 16), .fr (.slotSet 4 4), .op (.cmpImm 4 0), .br .bne 67, .br .br 82,
    .fr (.slotRef 4 0), .fr (.push 4), .fr (.slotRef 4 4), .fr (.push 4), .fr (.slotRef 4 2), .fr (.push 4), .fr (.slotRef 0 0), .tls (.setNargs 1),
    .call 288, .op (.mov 3 16), .fr (.pop 2), .fr (.pop 1), .fr (.pop 0), .tls (.setNargs 4), .call 297, .fr (.slotRef 4 0), .fr (.push 4),
    .fr (.slotRef 4 2), .fr (.push 4), .fr (.slotRef 0 0), .tls (.setNargs 1), .call 281, .op (.mov 2 16), .op (.li 4 2), .op (.bor 5 2 4),
    .op (.testImm 5 1), .br .bne 114, .chk .sub 2 2 4, .fr (.pop 1), .fr (.pop 0), .tls (.setNargs 3), .call 289, .op (.li 16 2), .skip false,
    .tls (.setMv 1), .skip true, .ret, .op (.li 16 0), .tls (.setMv 1), .skip true, .ret, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2),
    .call 3247, .br (.bnull 16) 104, .br .br 17, .op (.mov 0 2), .op (.mov 1 4), .tls (.setNargs 2), .call 3221, .op (.mov 2 16), .br .br 95]⟩

/-- `%DYNB-BASE` -/
def base : Nat := 282
def baseF : Fn := ⟨8, [
    .fr (.enter 1), .fr (.slotSet 0 0), .skip false, .op (.mov 4 0), .op (.li 5 6336), .op (.bor 6 0 5), .op (.testImm 6 1), .br .bne 29,
    .chk .add 4 0 5, .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.slotSet 1 4), .op (.cmpImm 4 0), .br .bne 24, .fr (.slotRef 16 0), .op (.li 4 6368),
    .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 35, .chk .add 16 16 4, .skip false, .tls (.setMv 1), .skip true, .ret, .fr (.slotRef 16 1),
    .skip false, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .br .br 9,
    .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3217, .skip false, .tls (.setMv 1), .skip true, .ret]⟩

/-- All of them. -/
def all : List (Nat × Fn) := [(dynbindC, dynbindCF), (dynbind, dynbindF), (dynunbindC, dynunbindCF), (dynunbind, dynunbindF), (gvSaveFill, gvSaveFillF), (gvSave, gvSaveF), (bblk, bblkF), (block, blockF), (depth, depthF), (next, nextF), (capacity, capacityF), (extCap, extCapF), (setTop, setTopF), (filter, filterF), (wideP, widePF), (filterCount, filterCountF), (filterDrop, filterDropF), (cacheSlot, cacheSlotF), (unwind, unwindF), (base, baseF)]

end Mvmproof.Co.Bind
