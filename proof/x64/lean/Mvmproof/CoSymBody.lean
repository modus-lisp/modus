import Mvmproof.Program

/-! Made by `tools/fnlit.py` from a dump of the image; `imgcheck` compares it with the image. -/
namespace Mvmproof.Co.Symb
set_option maxRecDepth 4000

/-- `%NATIVE-SYM-RESOLVE` -/
def symRes : Nat := 1721
def symResF : Fn := ⟨16, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 11296832),
    .fr (.pop 1), .tls (.setNargs 2), .call 3787, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .skip false, .op (.li 4 536877936),
    .op (.shr 4 4 1), .op (.load 5 4 2), .op (.cmpImm 5 0), .br .beq 36, .op (.li 4 536877152), .op (.shr 4 4 1), .tls (.load 5 4 3), .op (.cmpImm 5 0),
    .br .bne 55, .op (.li 4 536877760), .op (.shr 4 4 1), .op (.load 5 4 3), .op (.cmpImm 5 0), .br .beq 36, .op (.li 4 537181354), .op (.shr 4 4 1),
    .op (.load 5 4 0), .op (.cmpImm 5 0), .br .bne 55, .op (.li 5 536878912), .op (.shr 5 5 1), .op (.load 5 5 3), .op (.testImm 5 1), .br .beq 55,
    .op (.objRef 4 5 117), .br (.bnull 4) 55, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 55, .op (.car 5 4), .op (.li 6 661372074), .op (.cmp 5 6),
    .br .bne 55, .op (.cdr 4 4), .op (.cmpImm 4 195932341), .br .beq 55, .tls (.setMv 1), .br .br 60, .op (.li 0 661372074), .op (.li 1 234),
    .tls (.setNargs 2), .call 306, .op (.mov 4 16), .fr (.slotSet 1 4), .fr (.slotRef 5 0), .op (.objRef 4 5 0), .fr (.slotSet 2 4), .op (.testImm 4 1),
    .br .beq 73, .op (.objTag 5 4), .op (.cmpImm 5 18), .br .bne 87, .op (.objSubtag 5 4), .op (.cmpImm 5 96), .br .beq 73, .br .br 87,
    .op (.li 4 3735883785), .br (.bnull 4) 87, .fr (.slotRef 4 2), .op (.li 5 510), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 352,
    .op (.band 4 4 5), .fr (.slotSet 3 4), .fr (.slotRef 4 1), .br (.bnull 4) 143, .fr (.slotRef 4 3), .br (.bnull 4) 134, .br .br 93, .op (.mov 4 19),
    .fr (.slotSet 3 4), .fr (.slotRef 4 1), .br (.bnull 4) 143, .fr (.slotRef 4 3), .br (.bnull 4) 134, .skip false, .fr (.slotRef 5 1),
    .fr (.slotSet 4 5), .fr (.slotRef 5 3), .fr (.slotSet 5 5), .fr (.slotRef 4 4), .op (.objTag 5 4), .op (.cmpImm 5 18), .br .bne 120,
    .op (.objSubtag 5 4), .op (.cmpImm 5 100), .br .bne 120, .op (.mov 5 4), .fr (.slotRef 6 5), .op (.cmpImm 6 0), .br .blt 363, .op (.arrayLen 4 4),
    .op (.cmp 6 4), .br .bge 363, .op (.aref 4 5 6), .skip false, .fr (.slotSet 4 4), .br (.bnull 4) 218, .op (.objTag 4 4), .op (.cmpImm 4 2),
    .br .bne 218, .br .br 150, .fr (.slotRef 0 4), .fr (.slotRef 1 5), .tls (.setNargs 2), .call 84, .op (.mov 4 16), .skip false, .fr (.slotSet 4 4),
    .br (.bnull 4) 218, .op (.objTag 4 4), .op (.cmpImm 4 2), .br .bne 218, .fr (.slotRef 16 4), .br (.bnull 16) 165, .br .br 152, .op (.mov 4 19),
    .fr (.slotSet 4 4), .br (.bnull 4) 218, .op (.objTag 4 4), .op (.cmpImm 4 2), .br .bne 218, .fr (.slotRef 16 4), .br (.bnull 16) 165, .br .br 152,
    .op (.mov 4 19), .fr (.slotSet 4 4), .op (.mov 16 4), .br (.bnull 4) 218, .op (.objTag 4 16), .op (.cmpImm 4 2), .br .bne 218, .fr (.slotRef 16 4),
    .br (.bnull 16) 165, .op (.objTag 5 16), .op (.cmpImm 5 2), .br .bne 175, .op (.car 16 16), .fr (.slotRef 4 0), .op (.cmp 16 4), .br .bne 218,
    .fr (.slotRef 16 4), .br (.bnull 16) 201, .op (.objTag 4 16), .op (.cmpImm 4 2), .br .bne 203, .br .br 199, .op (.mov 16 19), .fr (.slotRef 4 0),
    .op (.cmp 16 4), .br .bne 218, .fr (.slotRef 16 4), .br (.bnull 16) 201, .op (.objTag 4 16), .op (.cmpImm 4 2), .br .bne 203, .br .br 199,
    .fr (.push 5), .op (.mov 6 16), .fr (.push 6), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 379,
    .op (.objRef 1 6 0), .op (.cmpImm 1 0), .br .beq 379, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3775, .fr (.pop 5),
    .fr (.slotRef 4 0), .op (.cmp 16 4), .br .bne 218, .fr (.slotRef 16 4), .br (.bnull 16) 201, .op (.objTag 4 16), .op (.cmpImm 4 2), .br .bne 203,
    .op (.cdr 16 16), .br .br 348, .op (.mov 16 19), .br .br 348, .op (.mov 5 16), .fr (.push 5), .op (.li 5 536878944), .op (.shr 5 5 1),
    .op (.load 5 5 3), .op (.testImm 5 1), .br .beq 388, .op (.objRef 1 5 0), .op (.cmpImm 1 0), .br .beq 388, .tls (.setMv 1), .fr (.pop 0),
    .tls (.setNargs 2), .call 3775, .br .br 348, .skip false, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 1722, .op (.mov 4 16), .fr (.slotSet 5 4),
    .fr (.slotRef 16 3), .br (.bnull 16) 346, .op (.mov 0 4), .tls (.setNargs 1), .call 2087, .br (.bnull 16) 346, .tls (.setNargs 0), .call 8637,
    .br (.bnull 16) 346, .fr (.slotRef 16 1), .br (.bnull 16) 236, .br .br 296, .op (.li 4 512), .fr (.push 4), .var .none (.li 1 33475833),
    .fr (.push 1), .op (.mov 1 19), .op (.mov 4 19), .op .gcCheck, .op (.cons 1 4 1), .op (.mov 4 1), .fr (.pop 1), .op .gcCheck, .op (.cons 1 1 4),
    .fr (.pop 0), .tls (.setNargs 255), .call 933, .fr (.slotSet 1 16), .fr (.slotRef 16 1), .op (.mov 4 16), .op (.li 5 536877936), .op (.shr 5 5 1),
    .op (.load 6 5 2), .op (.cmpImm 6 0), .br .beq 274, .op (.li 5 536877152), .op (.shr 5 5 1), .tls (.load 6 5 3), .op (.cmpImm 6 0), .br .bne 291,
    .op (.li 5 536877760), .op (.shr 5 5 1), .op (.load 6 5 3), .op (.cmpImm 6 0), .br .beq 274, .op (.li 5 537181354), .op (.shr 5 5 1),
    .op (.load 6 5 0), .op (.cmpImm 6 0), .br .bne 291, .op (.li 5 536878912), .op (.shr 5 5 1), .op (.load 5 5 3), .op (.testImm 5 1), .br .beq 291,
    .op (.objRef 6 5 117), .br (.bnull 6) 291, .op (.objTag 5 6), .op (.cmpImm 5 2), .br .bne 291, .op (.car 5 6), .op (.li 7 661372074),
    .op (.cmp 5 7), .br .bne 291, .op (.setcdr 6 4), .tls (.setMv 1), .br .br 296, .op (.mov 1 4), .op (.li 0 661372074), .op (.li 2 234),
    .tls (.setNargs 3), .call 309, .skip false, .fr (.slotRef 4 1), .fr (.slotSet 6 4), .fr (.slotRef 4 3), .fr (.slotSet 7 4), .fr (.slotRef 4 5),
    .fr (.slotRef 5 0), .op .gcCheck, .op (.cons 4 5 4), .fr (.slotSet 8 4), .fr (.slotRef 16 6), .op (.objTag 4 16), .op (.cmpImm 4 18), .br .bne 323,
    .op (.objSubtag 4 16), .op (.cmpImm 4 100), .br .bne 323, .fr (.slotRef 4 6), .fr (.slotRef 5 7), .fr (.slotRef 6 8), .op (.cmpImm 5 0),
    .br .blt 398, .op (.arrayLen 7 4), .op (.cmp 5 7), .br .bge 398, .op (.aset 4 5 6), .br .br 345, .fr (.slotRef 16 6), .op (.objTag 4 16),
    .op (.cmpImm 4 18), .br .bne 340, .op (.objSubtag 4 16), .op (.cmpImm 4 34), .br .bne 340, .fr (.slotRef 4 6), .fr (.slotRef 5 7),
    .fr (.slotRef 6 8), .op (.cmpImm 5 0), .br .blt 407, .op (.arrayLen 7 4), .op (.cmp 5 7), .br .bge 407, .op (.u8set 4 5 6), .br .br 345,
    .fr (.slotRef 0 6), .fr (.slotRef 1 7), .fr (.slotRef 2 8), .tls (.setNargs 3), .call 2819, .skip false, .fr (.slotRef 16 5), .skip false,
    .skip false, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3151, .op (.mov 4 16), .fr (.slotSet 3 4),
    .fr (.slotRef 4 1), .br (.bnull 4) 143, .fr (.slotRef 4 3), .br (.bnull 4) 134, .br .br 93, .fr (.push 5), .fr (.push 6), .op (.mov 0 5),
    .op (.mov 1 6), .tls (.setNargs 2), .call 3773, .op (.mov 4 16), .fr (.pop 6), .fr (.pop 5), .skip false, .fr (.slotSet 4 4), .br (.bnull 4) 218,
    .op (.objTag 4 4), .op (.cmpImm 4 2), .br .bne 218, .br .br 150, .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090),
    .tls (.setNargs 3), .call 9710, .op (.mov 1 16), .fr (.pop 5), .br .br 187, .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090),
    .tls (.setNargs 3), .call 9710, .op (.mov 1 16), .fr (.pop 0), .tls (.setNargs 2), .call 3775, .br .br 348, .fr (.push 5), .fr (.push 6),
    .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3773, .fr (.pop 6), .fr (.pop 5), .br .br 345, .fr (.push 5), .fr (.push 6),
    .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3773, .fr (.pop 6), .fr (.pop 5), .br .br 345]⟩

/-- `%FUNCALL-GF-1` -/
def gf1 : Nat := 1880
def gf1F : Fn := ⟨8, [
    .fr (.enter 2), .tls (.getNargs 4), .op (.cmpImm 4 4), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 61330538),
    .fr (.pop 1), .tls (.setNargs 2), .call 3787, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .fr (.slotSet 1 1), .tls (.setNargs 1),
    .call 2429, .br (.bnull 16) 31, .fr (.slotRef 4 0), .fr (.push 4), .op (.mov 0 4), .tls (.setNargs 1), .call 2430, .op (.mov 1 16),
    .fr (.slotRef 2 1), .fr (.pop 0), .tls (.setNargs 3), .call 2607, .skip true, .ret, .tls (.setNargs 0), .call 3776, .skip true, .ret]⟩

/-- `%GF-P` -/
def gfP : Nat := 2429
def gfPF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 1190412),
    .fr (.pop 1), .tls (.setNargs 2), .call 3787, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .op (.testImm 0 1), .br .beq 25,
    .br (.bnull 0) 23, .op (.objTag 4 0), .op (.cmpImm 4 2), .br .bne 23, .op (.mov 16 19), .br .br 188, .fr (.slotRef 16 0), .br (.bnnull 16) 27,
    .op (.mov 16 19), .br .br 188, .fr (.slotRef 4 0), .op (.objSubtag 16 4), .op (.testImm 16 1), .br .bne 191, .op (.cmpImm 16 100), .br .bne 187,
    .skip false, .fr (.slotRef 4 0), .fr (.slotSet 1 4), .op (.consp 16 4), .br (.bnull 16) 55, .fr (.push 4), .op (.li 4 536878944), .op (.shr 4 4 1),
    .op (.load 4 4 3), .op (.testImm 4 1), .br .beq 197, .op (.objRef 1 4 24), .op (.cmpImm 1 0), .br .beq 197, .tls (.setMv 1), .fr (.pop 0),
    .tls (.setNargs 2), .call 3775, .skip false, .op (.cmpImm 16 2), .br .blt 185, .br .br 74, .fr (.slotRef 16 1), .op (.objTag 4 16),
    .op (.cmpImm 4 18), .br .bne 69, .op (.objSubtag 4 16), .op (.cmpImm 4 104), .br .bne 69, .fr (.slotRef 0 1), .tls (.setNargs 1), .call 2715,
    .skip false, .op (.cmpImm 16 2), .br .blt 185, .br .br 74, .fr (.slotRef 16 1), .op (.arrayLen 16 16), .skip false, .op (.cmpImm 16 2),
    .br .blt 185, .skip false, .fr (.slotRef 5 0), .fr (.slotSet 1 5), .op (.li 5 0), .fr (.slotSet 2 5), .fr (.slotRef 5 1), .op (.objTag 5 5),
    .op (.cmpImm 5 18), .br .bne 91, .fr (.slotRef 5 1), .op (.li 6 3735883785), .op (.cmp 5 6), .br .bne 88, .br .br 91, .fr (.slotRef 6 1),
    .op (.objSubtag 5 6), .br .br 92, .op (.li 5 0), .fr (.slotSet 3 5), .op (.cmpImm 5 42), .br .bne 118, .fr (.slotRef 5 1), .fr (.slotRef 6 2),
    .op (.cmpImm 6 0), .br .blt 210, .op (.arrayLen 8 5), .op (.cmp 6 8), .br .bge 210, .op (.shl 7 6 1), .op (.add 7 7 5), .op (.li 8 7),
    .op (.add 7 7 8), .op (.load 7 7 2), .op (.shl 16 7 1), .op (.testImm 16 1), .br .bne 221, .op (.cmpImm 16 0), .br .blt 221,
    .op (.cmpImm 16 2228224), .br .bge 221, .op (.shl 16 16 7), .op (.li 5 5), .op (.bor 16 16 5), .br .br 167, .fr (.slotRef 16 3),
    .op (.cmpImm 16 100), .br .bne 130, .fr (.slotRef 5 1), .fr (.slotRef 6 2), .op (.cmpImm 6 0), .br .blt 225, .op (.arrayLen 7 5), .op (.cmp 6 7),
    .br .bge 225, .op (.aref 16 5 6), .br .br 167, .fr (.slotRef 16 3), .op (.cmpImm 16 34), .br .bne 142, .fr (.slotRef 5 1), .fr (.slotRef 6 2),
    .op (.cmpImm 6 0), .br .blt 234, .op (.arrayLen 7 5), .op (.cmp 6 7), .br .bge 234, .op (.u8ref 16 5 6), .br .br 167, .fr (.slotRef 16 3),
    .op (.cmpImm 16 38), .br .bne 163, .fr (.slotRef 5 1), .fr (.slotRef 6 2), .op (.cmpImm 6 0), .br .blt 243, .op (.arrayLen 7 5), .op (.cmp 6 7),
    .br .bge 243, .op (.u8ref 16 5 6), .op (.testImm 16 1), .br .bne 252, .op (.cmpImm 16 0), .br .blt 252, .op (.cmpImm 16 2228224), .br .bge 252,
    .op (.shl 16 16 7), .op (.li 5 5), .op (.bor 16 16 5), .br .br 167, .fr (.slotRef 0 1), .fr (.slotRef 1 2), .tls (.setNargs 2), .call 2817,
    .skip false, .fr (.push 16), .op (.li 5 536878944), .op (.shr 5 5 1), .op (.load 5 5 3), .op (.testImm 5 1), .br .beq 256, .op (.objRef 4 5 20),
    .op (.cmpImm 4 0), .br .beq 256, .tls (.setMv 1), .fr (.pop 16), .op (.cmp 16 4), .br .beq 183, .op (.mov 16 19), .br .br 188,
    .op (.li 16 3735883785), .br .br 188, .op (.mov 16 19), .br .br 188, .op (.mov 16 19), .tls (.setMv 1), .skip true, .ret, .op (.mov 0 16),
    .op (.li 1 100), .tls (.setNargs 2), .call 3175, .br (.bnull 16) 187, .br .br 33, .op (.li 0 48), .op (.li 1 21176252), .op (.li 2 188207090),
    .tls (.setNargs 3), .call 9710, .op (.mov 1 16), .fr (.pop 0), .tls (.setNargs 2), .call 3775, .skip false, .op (.cmpImm 16 2), .br .blt 185,
    .br .br 74, .fr (.push 5), .fr (.push 6), .fr (.push 7), .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3773, .fr (.pop 7), .fr (.pop 6),
    .fr (.pop 5), .br .br 108, .op (.mov 0 16), .tls (.setNargs 1), .call 3774, .br .br 167, .fr (.push 5), .fr (.push 6), .op (.mov 0 5),
    .op (.mov 1 6), .tls (.setNargs 2), .call 3773, .fr (.pop 6), .fr (.pop 5), .br .br 167, .fr (.push 5), .fr (.push 6), .op (.mov 0 5),
    .op (.mov 1 6), .tls (.setNargs 2), .call 3773, .fr (.pop 6), .fr (.pop 5), .br .br 167, .fr (.push 5), .fr (.push 6), .op (.mov 0 5),
    .op (.mov 1 6), .tls (.setNargs 2), .call 3773, .fr (.pop 6), .fr (.pop 5), .br .br 153, .op (.mov 0 16), .tls (.setNargs 1), .call 3774,
    .br .br 167, .op (.li 0 40), .op (.li 1 297037432), .op (.li 2 638890090), .tls (.setNargs 3), .call 9710, .op (.mov 4 16), .fr (.pop 16),
    .op (.cmp 16 4), .br .beq 183, .op (.mov 16 19), .br .br 188]⟩

/-- `%GF-NAME` -/
def gfName : Nat := 2430
def gfNameF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 1011583362),
    .fr (.pop 1), .tls (.setNargs 2), .call 3787, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .skip false, .fr (.slotSet 1 0),
    .op (.li 4 2), .fr (.slotSet 2 4), .op (.objTag 4 0), .op (.cmpImm 4 18), .br .bne 29, .op (.li 5 3735883785), .op (.cmp 0 5), .br .bne 26,
    .br .br 29, .fr (.slotRef 5 1), .op (.objSubtag 4 5), .br .br 30, .op (.li 4 0), .fr (.slotSet 3 4), .op (.cmpImm 4 42), .br .bne 56,
    .fr (.slotRef 4 1), .fr (.slotRef 5 2), .op (.cmpImm 5 0), .br .blt 109, .op (.arrayLen 7 4), .op (.cmp 5 7), .br .bge 109, .op (.shl 6 5 1),
    .op (.add 6 6 4), .op (.li 7 7), .op (.add 6 6 7), .op (.load 6 6 2), .op (.shl 16 6 1), .op (.testImm 16 1), .br .bne 118, .op (.cmpImm 16 0),
    .br .blt 118, .op (.cmpImm 16 2228224), .br .bge 118, .op (.shl 16 16 7), .op (.li 4 5), .op (.bor 16 16 4), .br .br 105, .fr (.slotRef 16 3),
    .op (.cmpImm 16 100), .br .bne 68, .fr (.slotRef 4 1), .fr (.slotRef 5 2), .op (.cmpImm 5 0), .br .blt 122, .op (.arrayLen 6 4), .op (.cmp 5 6),
    .br .bge 122, .op (.aref 16 4 5), .br .br 105, .fr (.slotRef 16 3), .op (.cmpImm 16 34), .br .bne 80, .fr (.slotRef 4 1), .fr (.slotRef 5 2),
    .op (.cmpImm 5 0), .br .blt 129, .op (.arrayLen 6 4), .op (.cmp 5 6), .br .bge 129, .op (.u8ref 16 4 5), .br .br 105, .fr (.slotRef 16 3),
    .op (.cmpImm 16 38), .br .bne 101, .fr (.slotRef 4 1), .fr (.slotRef 5 2), .op (.cmpImm 5 0), .br .blt 136, .op (.arrayLen 6 4), .op (.cmp 5 6),
    .br .bge 136, .op (.u8ref 16 4 5), .op (.testImm 16 1), .br .bne 143, .op (.cmpImm 16 0), .br .blt 143, .op (.cmpImm 16 2228224), .br .bge 143,
    .op (.shl 16 16 7), .op (.li 4 5), .op (.bor 16 16 4), .br .br 105, .fr (.slotRef 0 1), .fr (.slotRef 1 2), .tls (.setNargs 2), .call 2817,
    .skip false, .tls (.setMv 1), .skip true, .ret, .fr (.push 5), .fr (.push 6), .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3773,
    .fr (.pop 6), .fr (.pop 5), .br .br 46, .op (.mov 0 16), .tls (.setNargs 1), .call 3774, .br .br 105, .fr (.push 5), .op (.mov 0 4), .op (.mov 1 5),
    .tls (.setNargs 2), .call 3773, .fr (.pop 5), .br .br 105, .fr (.push 5), .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3773,
    .fr (.pop 5), .br .br 105, .fr (.push 5), .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3773, .fr (.pop 5), .br .br 91, .op (.mov 0 16),
    .tls (.setNargs 1), .call 3774, .br .br 105]⟩

/-- `%FUNCALL-IC-1` -/
def ic1 : Nat := 1869
def ic1F : Fn := ⟨8, [
    .fr (.enter 2), .tls (.getNargs 4), .op (.cmpImm 4 4), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 685866956),
    .fr (.pop 1), .tls (.setNargs 2), .call 3787, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .fr (.slotSet 1 1), .tls (.setNargs 1),
    .call 1852, .br (.bnull 16) 30, .fr (.slotRef 4 0), .fr (.push 4), .op (.mov 1 19), .fr (.slotRef 4 1), .op .gcCheck, .op (.cons 1 4 1),
    .fr (.pop 0), .tls (.setNargs 2), .call 9001, .skip true, .ret, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 3390, .br (.bnull 16) 105,
    .fr (.slotRef 0 0), .tls (.setNargs 1), .call 1747, .op (.mov 4 16), .fr (.push 4), .fr (.slotRef 4 1), .fr (.push 4), .fr (.pop 0),
    .op (.mov 1 19), .op (.mov 2 19), .op (.mov 3 19), .fr (.pop 4), .br (.bnnull 4) 49, .tls (.setNargs 0), .call 3776, .op (.objTag 5 4),
    .op (.cmpImm 5 18), .br .bne 67, .op (.objSubtag 5 4), .op (.cmpImm 5 160), .br .bne 67, .fr (.push 0), .fr (.push 1), .fr (.push 2), .fr (.push 3),
    .op (.mov 0 4), .tls (.setNargs 1), .call 1721, .op (.mov 4 16), .fr (.pop 3), .fr (.pop 2), .fr (.pop 1), .fr (.pop 0), .op (.objTag 5 4),
    .op (.cmpImm 5 18), .br .bne 80, .op (.objSubtag 5 4), .op (.cmpImm 5 164), .br .bne 80, .op (.objRef 5 4 1), .op (.objRef 4 4 0), .setCenv 5,
    .tls (.setNargs 1), .callInd false 4, .skip true, .ret, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 89, .op (.mov 1 0), .op (.mov 0 4),
    .tls (.setNargs 2), .call 1869, .skip true, .ret, .op (.objTag 5 4), .op (.cmpImm 5 18), .br .bne 101, .op (.objSubtag 5 4), .op (.cmpImm 5 100),
    .br .bne 101, .op (.mov 1 0), .op (.mov 0 4), .tls (.setNargs 2), .call 1880, .skip true, .ret, .tls (.setNargs 1), .callInd false 4, .skip true,
    .ret, .tls (.setNargs 0), .call 3776, .skip true, .ret]⟩

/-- `%INTERP-CLOSURE-P` -/
def icP : Nat := 1852
def icPF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 1061019854),
    .fr (.pop 1), .tls (.setNargs 2), .call 3787, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .br (.bnull 0) 62, .op (.objTag 4 0),
    .op (.cmpImm 4 2), .br .bne 62, .op (.mov 16 0), .br (.bnull 0) 26, .op (.objTag 5 0), .op (.cmpImm 5 2), .br .bne 28, .op (.car 16 0), .br .br 44,
    .op (.mov 16 19), .br .br 44, .fr (.push 5), .op (.mov 6 16), .fr (.push 6), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3),
    .op (.testImm 6 1), .br .beq 66, .op (.objRef 1 6 0), .op (.cmpImm 1 0), .br .beq 66, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3775,
    .fr (.pop 5), .fr (.push 16), .op (.li 5 536878944), .op (.shr 5 5 1), .op (.load 5 5 3), .op (.testImm 5 1), .br .beq 75, .op (.li 4 836),
    .op (.aref 4 5 4), .op (.cmpImm 4 0), .br .beq 75, .tls (.setMv 1), .fr (.pop 16), .op (.cmp 16 4), .br .beq 60, .op (.mov 16 19), .br .br 63,
    .op (.li 16 3735883785), .br .br 63, .op (.mov 16 19), .tls (.setMv 1), .skip true, .ret, .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098),
    .op (.li 2 188207090), .tls (.setNargs 3), .call 9710, .op (.mov 1 16), .fr (.pop 5), .br .br 40, .op (.li 0 836), .op (.li 1 511664468),
    .op (.li 2 638890090), .tls (.setNargs 3), .call 9710, .op (.mov 4 16), .fr (.pop 16), .op (.cmp 16 4), .br .beq 60, .op (.mov 16 19), .br .br 63]⟩

/-- All of them. -/
def all : List (Nat × Fn) := [(symRes, symResF), (gf1, gf1F), (gfP, gfPF), (gfName, gfNameF), (ic1, ic1F), (icP, icPF)]

end Mvmproof.Co.Symb
