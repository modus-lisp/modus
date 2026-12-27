import Mvmproof.Program

/-! Made by `tools/fnlit.py` from a dump of the image; `imgcheck` compares it with the image. -/
namespace Mvmproof.Co
set_option maxRecDepth 4000

/-- `%GC-REGION-0` -/
def region0 : Nat := 349
def region0F : Fn := ⟨0, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 43275308),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .op (.li 16 536871040), .tls (.setMv 1), .skip true, .ret]⟩

/-- `%GC-REGION` -/
def region : Nat := 347
def regionF : Fn := ⟨8, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 620406294),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .skip false, .tls (.setNargs 0), .call 346, .op (.mov 4 16),
    .fr (.slotSet 0 4), .skip false, .op (.shr 4 4 1), .op (.load 4 4 2), .op (.shl 4 4 1), .fr (.slotSet 1 4), .fr (.slotRef 4 0), .op (.li 5 8),
    .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 71, .chk .add 4 4 5, .op (.shr 4 4 1), .op (.load 4 4 2), .op (.shl 4 4 1), .fr (.slotSet 2 4),
    .op (.mov 16 4), .op (.testImm 4 1), .br .bne 77, .op (.cmpImm 4 0), .br .bne 48, .fr (.slotRef 16 1), .op (.testImm 16 1), .br .bne 83,
    .op (.cmpImm 16 0), .br .bne 46, .op (.li 16 536871040), .br .br 66, .fr (.slotRef 16 1), .br .br 66, .fr (.slotRef 16 2), .op (.li 4 131072),
    .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 90, .chk .mul 16 16 4, .op (.li 4 131072), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 95,
    .chk .mul 16 16 4, .fr (.push 16), .fr (.slotRef 4 1), .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 100, .chk .add 16 16 4,
    .skip false, .skip false, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2975, .op (.mov 4 16),
    .br .br 30, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3006, .br (.bnull 16) 48, .br .br 39, .op (.mov 0 16), .op (.li 1 0),
    .tls (.setNargs 2), .call 3006, .br (.bnull 16) 46, .op (.li 16 536871040), .br .br 66, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2),
    .call 2977, .br .br 54, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 2977, .br .br 59, .op (.mov 0 16), .op (.mov 1 4),
    .tls (.setNargs 2), .call 2975, .br .br 66]⟩

/-- `%GC-READ64` -/
def read64 : Nat := 398
def read64F : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 328713846),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .skip false, .op (.shr 4 0 1),
    .op (.load 4 4 2), .op (.shl 4 4 1), .fr (.slotSet 1 4), .fr (.slotRef 4 0), .op (.li 5 8), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 59,
    .chk .add 4 4 5, .op (.shr 4 4 1), .op (.load 4 4 2), .op (.shl 4 4 1), .fr (.slotSet 2 4), .op (.mov 16 4), .op (.testImm 4 1), .br .bne 65,
    .op (.cmpImm 4 0), .br .bne 37, .fr (.slotRef 16 1), .br .br 55, .fr (.slotRef 16 2), .op (.li 4 131072), .op (.bor 5 16 4), .op (.testImm 5 1),
    .br .bne 72, .chk .mul 16 16 4, .op (.li 4 131072), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 77, .chk .mul 16 16 4, .fr (.push 16),
    .fr (.slotRef 4 1), .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 82, .chk .add 16 16 4, .skip false, .tls (.setMv 1), .skip true,
    .ret, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2975, .op (.mov 4 16), .br .br 26, .op (.mov 0 16), .op (.li 1 0),
    .tls (.setNargs 2), .call 3006, .br (.bnull 16) 37, .fr (.slotRef 16 1), .br .br 55, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2),
    .call 2977, .br .br 43, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 2977, .br .br 48, .op (.mov 0 16), .op (.mov 1 4),
    .tls (.setNargs 2), .call 2975, .br .br 55]⟩

/-- `%GC-WRITE64` -/
def write64 : Nat := 399
def write64F : Fn := ⟨8, [
    .fr (.enter 2), .tls (.getNargs 4), .op (.cmpImm 4 4), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 224614520),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .fr (.slotSet 1 1), .skip false,
    .op (.mov 4 1), .op (.testImm 1 1), .br .beq 28, .op (.mov 0 1), .op (.li 1 18446744073709551584), .tls (.setNargs 2), .call 1955, .op (.mov 4 16),
    .op (.testImm 4 1), .br .beq 40, .br .br 34, .op (.sar 4 4 16), .op (.li 6 2), .op (.neg 6 6), .op (.band 4 4 6), .op (.testImm 4 1), .br .beq 40,
    .op (.mov 0 4), .op (.li 1 18446744073709551584), .tls (.setNargs 2), .call 1955, .op (.mov 4 16), .br .br 44, .op (.sar 4 4 16), .op (.li 6 2),
    .op (.neg 6 6), .op (.band 4 4 6), .fr (.slotSet 2 4), .fr (.slotRef 4 1), .fr (.push 4), .fr (.slotRef 5 2), .op (.li 6 131072), .op (.bor 7 5 6),
    .op (.testImm 7 1), .br .bne 87, .chk .mul 5 5 6, .op (.li 6 131072), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 93, .chk .mul 5 5 6,
    .fr (.pop 4), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 99, .chk .sub 4 4 5, .fr (.slotSet 3 4), .fr (.push 4), .fr (.slotRef 4 0),
    .op (.shr 4 4 1), .fr (.pop 16), .op (.sar 16 16 1), .op (.store 4 16 2), .op (.shl 16 16 1), .fr (.slotRef 16 2), .fr (.push 16),
    .fr (.slotRef 4 0), .op (.li 5 8), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 105, .chk .add 4 4 5, .op (.shr 4 4 1), .fr (.pop 16),
    .op (.sar 16 16 1), .op (.store 4 16 2), .op (.shl 16 16 1), .skip false, .skip true, .ret, .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2),
    .call 2977, .op (.mov 5 16), .br .br 53, .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 2977, .op (.mov 5 16), .br .br 58,
    .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2979, .op (.mov 4 16), .br .br 63, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2),
    .call 2975, .op (.mov 4 16), .br .br 79]⟩

/-- `%GC-META-SCALE` -/
def metaScale : Nat := 422
def metaScaleF : Fn := ⟨8, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 831767238),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .skip false, .tls (.setNargs 0), .call 347, .op (.mov 4 16),
    .fr (.slotSet 0 4), .skip false, .op (.mov 0 4), .tls (.setNargs 1), .call 398, .op (.mov 4 16), .fr (.slotSet 1 4), .fr (.slotRef 0 0),
    .op (.li 5 32), .op (.bor 6 0 5), .op (.testImm 6 1), .br .bne 71, .chk .add 0 0 5, .tls (.setNargs 1), .call 398, .op (.mov 4 16),
    .fr (.slotSet 2 4), .op (.mov 4 17), .op (.shl 4 4 1), .fr (.slotSet 3 4), .op (.mov 16 4), .fr (.slotRef 4 1), .op (.bor 5 16 4),
    .op (.testImm 5 1), .br .bne 76, .op (.cmp 16 4), .br .bge 47, .op (.li 16 4), .br .br 66, .fr (.slotRef 16 3), .fr (.push 16), .fr (.slotRef 4 1),
    .fr (.push 4), .fr (.slotRef 6 2), .fr (.pop 4), .op (.bor 7 4 6), .op (.testImm 7 1), .br .bne 83, .chk .add 4 4 6, .fr (.pop 16),
    .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 91, .op (.cmp 16 4), .br .blt 65, .op (.li 16 4), .br .br 66, .op (.li 16 2), .skip false,
    .skip false, .tls (.setMv 1), .skip true, .ret, .op (.mov 1 5), .tls (.setNargs 2), .call 2975, .op (.mov 0 16), .br .br 31, .op (.mov 0 16),
    .op (.mov 1 4), .tls (.setNargs 2), .call 3002, .br (.bnull 16) 47, .op (.li 16 4), .br .br 66, .fr (.push 5), .op (.mov 0 4), .op (.mov 1 6),
    .tls (.setNargs 2), .call 2975, .op (.mov 4 16), .fr (.pop 5), .br .br 57, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3005,
    .br (.bnull 16) 65, .op (.li 16 4), .br .br 66]⟩

/-- `%GC-META-WRITE` -/
def metaWrite : Nat := 424
def metaWriteF : Fn := ⟨8, [
    .fr (.enter 3), .tls (.getNargs 4), .op (.cmpImm 4 6), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 1031105452),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .fr (.slotSet 1 1), .fr (.slotSet 2 2),
    .fr (.push 0), .op (.mov 1 2), .op (.testImm 2 1), .br .bne 36, .op (.cmpImm 2 2), .br .bne 25, .fr (.slotRef 1 1), .br .br 31, .fr (.slotRef 1 1),
    .op (.li 4 4), .op (.bor 5 1 4), .op (.testImm 5 1), .br .bne 43, .chk .mul 1 1 4, .fr (.pop 0), .tls (.setNargs 2), .call 399, .skip true, .ret,
    .op (.mov 0 1), .op (.li 1 2), .tls (.setNargs 2), .call 3006, .br (.bnull 16) 25, .fr (.slotRef 1 1), .br .br 31, .op (.mov 0 1), .op (.mov 1 4),
    .tls (.setNargs 2), .call 2977, .op (.mov 1 16), .br .br 31]⟩

/-- `%THR-TABLE` -/
def thrTable : Nat := 4464
def thrTableF : Fn := ⟨8, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 12565566),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .skip false, .tls (.setNargs 0), .call 4316, .op (.mov 4 16),
    .fr (.slotSet 0 4), .skip false, .fr (.slotSet 1 4), .op (.mov 16 4), .op (.li 4 0), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 33,
    .op (.cmp 16 4), .br .beq 41, .op (.mov 16 19), .skip false, .br (.bnull 16) 46, .op (.li 16 0), .br .br 52, .op (.mov 0 16), .op (.mov 1 4),
    .tls (.setNargs 2), .call 3006, .skip false, .br (.bnull 16) 46, .op (.li 16 0), .br .br 52, .op (.li 16 3735883785), .skip false,
    .br (.bnull 16) 46, .op (.li 16 0), .br .br 52, .fr (.slotRef 16 0), .op (.li 4 155648), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 56,
    .chk .add 16 16 4, .skip false, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 2975, .br .br 52]⟩

/-- `%THR-REC` -/
def thrRec : Nat := 4473
def thrRecF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 1012203114),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .tls (.setNargs 0), .call 4464,
    .fr (.push 16), .fr (.slotRef 4 0), .op (.li 5 256), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 37, .chk .mul 4 4 5, .op (.li 5 512),
    .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 43, .chk .add 4 4 5, .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 49,
    .chk .add 16 16 4, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2977, .op (.mov 4 16), .br .br 24,
    .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2975, .op (.mov 4 16), .br .br 29, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2),
    .call 2975, .br .br 34]⟩

/-- `%CO-MAX` -/
def coMax : Nat := 5136
def coMaxF : Fn := ⟨0, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 781226270),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .op (.li 16 128), .tls (.setMv 1), .skip true, .ret]⟩

/-- `%CO-GET` -/
def coGet : Nat := 5140
def coGetF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 325045658),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .op (.li 0 536877936), .op (.shr 0 0 1),
    .op (.load 4 0 2), .op (.cmpImm 4 0), .br .beq 35, .op (.li 0 536877152), .op (.shr 0 0 1), .tls (.load 4 0 3), .op (.cmpImm 4 0), .br .bne 55,
    .op (.li 0 536877760), .op (.shr 0 0 1), .op (.load 4 0 3), .op (.cmpImm 4 0), .br .beq 35, .op (.li 0 537177866), .op (.shr 0 0 1),
    .op (.load 4 0 0), .op (.cmpImm 4 0), .br .bne 55, .op (.li 4 536878912), .op (.shr 4 4 1), .op (.load 4 4 3), .op (.testImm 4 1), .br .beq 55,
    .op (.li 0 824), .op (.aref 0 4 0), .br (.bnull 0) 55, .op (.objTag 4 0), .op (.cmpImm 4 2), .br .bne 55, .op (.car 4 0), .op (.li 5 354152202),
    .op (.cmp 4 5), .br .bne 55, .op (.cdr 0 0), .op (.cmpImm 0 195932341), .br .beq 55, .tls (.setMv 1), .br .br 60, .op (.li 0 354152202),
    .op (.li 1 824), .tls (.setNargs 2), .call 298, .op (.mov 0 16), .fr (.push 0), .fr (.slotRef 4 0), .fr (.pop 0), .op (.bor 5 0 4),
    .op (.testImm 5 1), .br .bne 71, .chk .add 0 0 4, .tls (.setNargs 1), .call 398, .skip true, .ret, .op (.mov 1 4), .tls (.setNargs 2), .call 2975,
    .op (.mov 0 16), .br .br 67]⟩

/-- `%CO-SET` -/
def coSet : Nat := 5141
def coSetF : Fn := ⟨8, [
    .fr (.enter 2), .tls (.getNargs 4), .op (.cmpImm 4 4), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 225819826),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .fr (.slotSet 1 1), .op (.li 0 536877936),
    .op (.shr 0 0 1), .op (.load 4 0 2), .op (.cmpImm 4 0), .br .beq 36, .op (.li 0 536877152), .op (.shr 0 0 1), .tls (.load 4 0 3), .op (.cmpImm 4 0),
    .br .bne 56, .op (.li 0 536877760), .op (.shr 0 0 1), .op (.load 4 0 3), .op (.cmpImm 4 0), .br .beq 36, .op (.li 0 537177866), .op (.shr 0 0 1),
    .op (.load 4 0 0), .op (.cmpImm 4 0), .br .bne 56, .op (.li 4 536878912), .op (.shr 4 4 1), .op (.load 4 4 3), .op (.testImm 4 1), .br .beq 56,
    .op (.li 0 824), .op (.aref 0 4 0), .br (.bnull 0) 56, .op (.objTag 4 0), .op (.cmpImm 4 2), .br .bne 56, .op (.car 4 0), .op (.li 5 354152202),
    .op (.cmp 4 5), .br .bne 56, .op (.cdr 0 0), .op (.cmpImm 0 195932341), .br .beq 56, .tls (.setMv 1), .br .br 61, .op (.li 0 354152202),
    .op (.li 1 824), .tls (.setNargs 2), .call 298, .op (.mov 0 16), .fr (.push 0), .fr (.slotRef 4 0), .fr (.pop 0), .op (.bor 5 0 4),
    .op (.testImm 5 1), .br .bne 73, .chk .add 0 0 4, .fr (.slotRef 1 1), .tls (.setNargs 2), .call 399, .skip true, .ret, .op (.mov 1 4),
    .tls (.setNargs 2), .call 2975, .op (.mov 0 16), .br .br 68]⟩

/-- `%CO-SAVE-AREA` -/
def coSaveArea : Nat := 5142
def coSaveAreaF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 935674400),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .op (.li 16 536877936), .op (.shr 16 16 1),
    .op (.load 4 16 2), .op (.cmpImm 4 0), .br .beq 35, .op (.li 16 536877152), .op (.shr 16 16 1), .tls (.load 4 16 3), .op (.cmpImm 4 0), .br .bne 55,
    .op (.li 16 536877760), .op (.shr 16 16 1), .op (.load 4 16 3), .op (.cmpImm 4 0), .br .beq 35, .op (.li 16 537177866), .op (.shr 16 16 1),
    .op (.load 4 16 0), .op (.cmpImm 4 0), .br .bne 55, .op (.li 4 536878912), .op (.shr 4 4 1), .op (.load 4 4 3), .op (.testImm 4 1), .br .beq 55,
    .op (.li 16 824), .op (.aref 16 4 16), .br (.bnull 16) 55, .op (.objTag 4 16), .op (.cmpImm 4 2), .br .bne 55, .op (.car 4 16),
    .op (.li 5 354152202), .op (.cmp 4 5), .br .bne 55, .op (.cdr 16 16), .op (.cmpImm 16 195932341), .br .beq 55, .tls (.setMv 1), .br .br 59,
    .op (.li 0 354152202), .op (.li 1 824), .tls (.setNargs 2), .call 298, .fr (.push 16), .fr (.slotRef 4 0), .op (.li 5 128), .op (.bor 6 4 5),
    .op (.testImm 6 1), .br .bne 79, .chk .mul 4 4 5, .op (.li 5 512), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 85, .chk .add 4 4 5,
    .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 91, .chk .add 16 16 4, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 4),
    .op (.mov 1 5), .tls (.setNargs 2), .call 2977, .op (.mov 4 16), .br .br 66, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2975,
    .op (.mov 4 16), .br .br 71, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 2975, .br .br 76]⟩

/-- `%CO-SCAN-ENTRY` -/
def coScanEntry : Nat := 5143
def coScanEntryF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 650178858),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .op (.li 16 536877936), .op (.shr 16 16 1),
    .op (.load 4 16 2), .op (.cmpImm 4 0), .br .beq 35, .op (.li 16 536877152), .op (.shr 16 16 1), .tls (.load 4 16 3), .op (.cmpImm 4 0), .br .bne 55,
    .op (.li 16 536877760), .op (.shr 16 16 1), .op (.load 4 16 3), .op (.cmpImm 4 0), .br .beq 35, .op (.li 16 537177866), .op (.shr 16 16 1),
    .op (.load 4 16 0), .op (.cmpImm 4 0), .br .bne 55, .op (.li 4 536878912), .op (.shr 4 4 1), .op (.load 4 4 3), .op (.testImm 4 1), .br .beq 55,
    .op (.li 16 824), .op (.aref 16 4 16), .br (.bnull 16) 55, .op (.objTag 4 16), .op (.cmpImm 4 2), .br .bne 55, .op (.car 4 16),
    .op (.li 5 354152202), .op (.cmp 4 5), .br .bne 55, .op (.cdr 16 16), .op (.cmpImm 16 195932341), .br .beq 55, .tls (.setMv 1), .br .br 59,
    .op (.li 0 354152202), .op (.li 1 824), .tls (.setNargs 2), .call 298, .fr (.push 16), .fr (.slotRef 4 0), .op (.li 5 96), .op (.bor 6 4 5),
    .op (.testImm 6 1), .br .bne 79, .chk .mul 4 4 5, .op (.li 5 10240), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 85, .chk .add 4 4 5,
    .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 91, .chk .add 16 16 4, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 4),
    .op (.mov 1 5), .tls (.setNargs 2), .call 2977, .op (.mov 4 16), .br .br 66, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2975,
    .op (.mov 4 16), .br .br 71, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 2975, .br .br 76]⟩

/-- `%CO-STACK-TOP` -/
def coStackTop : Nat := 5144
def coStackTopF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 178045958),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .op (.li 4 16), .op (.bor 5 0 4),
    .op (.testImm 5 1), .br .bne 29, .chk .mul 0 0 4, .op (.li 4 18432), .op (.bor 5 0 4), .op (.testImm 5 1), .br .bne 34, .chk .add 0 0 4,
    .tls (.setNargs 1), .call 5140, .skip true, .ret, .op (.mov 1 4), .tls (.setNargs 2), .call 2977, .op (.mov 0 16), .br .br 20, .op (.mov 1 4),
    .tls (.setNargs 2), .call 2975, .op (.mov 0 16), .br .br 25]⟩

/-- `%CO-STATE` -/
def coState : Nat := 5145
def coStateF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 997156184),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .op (.li 4 16), .op (.bor 5 0 4),
    .op (.testImm 5 1), .br .bne 29, .chk .mul 0 0 4, .op (.li 4 20480), .op (.bor 5 0 4), .op (.testImm 5 1), .br .bne 34, .chk .add 0 0 4,
    .tls (.setNargs 1), .call 5140, .skip true, .ret, .op (.mov 1 4), .tls (.setNargs 2), .call 2977, .op (.mov 0 16), .br .br 20, .op (.mov 1 4),
    .tls (.setNargs 2), .call 2975, .op (.mov 0 16), .br .br 25]⟩

/-- `%CO-WINDOW` -/
def coWindow : Nat := 5147
def coWindowF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 882029294),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .op (.li 0 64), .tls (.setNargs 1),
    .call 5140, .fr (.push 16), .fr (.slotRef 4 0), .op (.li 5 65536), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 33, .chk .mul 4 4 5,
    .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 39, .chk .add 16 16 4, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 4),
    .op (.mov 1 5), .tls (.setNargs 2), .call 2977, .op (.mov 4 16), .br .br 25, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 2975,
    .br .br 30]⟩

/-- `%CO-DELTA` -/
def coDelta : Nat := 5150
def coDeltaF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 1061997126),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .skip false, .fr (.slotSet 1 0),
    .op (.mov 16 0), .op (.li 4 0), .op (.bor 5 0 4), .op (.testImm 5 1), .br .bne 29, .op (.cmp 0 4), .br .beq 37, .op (.mov 16 19), .skip false,
    .br (.bnull 16) 42, .op (.li 16 0), .br .br 50, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3006, .skip false, .br (.bnull 16) 42,
    .op (.li 16 0), .br .br 50, .op (.li 16 3735883785), .skip false, .br (.bnull 16) 42, .op (.li 16 0), .br .br 50, .fr (.slotRef 0 0),
    .tls (.setNargs 1), .call 5147, .op (.li 4 536870912), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 53, .chk .sub 16 16 4, .tls (.setMv 1),
    .skip true, .ret, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 2979, .br .br 50]⟩

/-- `COROUTINES-STARTED-P` -/
def coStarted : Nat := 5151
def coStartedF : Fn := ⟨0, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 209301742),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .op (.li 16 536877936), .op (.shr 16 16 1), .op (.load 4 16 2),
    .op (.cmpImm 4 0), .br .beq 34, .op (.li 16 536877152), .op (.shr 16 16 1), .tls (.load 4 16 3), .op (.cmpImm 4 0), .br .bne 58,
    .op (.li 16 536877760), .op (.shr 16 16 1), .op (.load 4 16 3), .op (.cmpImm 4 0), .br .beq 34, .op (.li 16 537177866), .op (.shr 16 16 1),
    .op (.load 4 16 0), .op (.cmpImm 4 0), .br .bne 58, .op (.li 4 536878912), .op (.shr 4 4 1), .op (.load 4 4 3), .op (.testImm 4 1), .br .beq 58,
    .op (.li 16 824), .op (.aref 16 4 16), .br (.bnull 16) 58, .op (.objTag 4 16), .op (.cmpImm 4 2), .br .bne 58, .op (.car 4 16),
    .op (.li 5 354152202), .op (.cmp 4 5), .br .bne 58, .op (.cdr 16 16), .op (.cmpImm 16 195932341), .br .beq 58, .tls (.setMv 1), .op (.testImm 16 1),
    .br .bne 90, .op (.cmpImm 16 0), .br .ble 86, .br .br 66, .op (.li 0 354152202), .op (.li 1 824), .tls (.setNargs 2), .call 298,
    .op (.testImm 16 1), .br .bne 90, .op (.cmpImm 16 0), .br .ble 86, .fr (.push 5), .op (.li 0 0), .tls (.setNargs 1), .call 5140, .fr (.pop 5),
    .op (.li 4 2), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 79, .op (.cmp 16 4), .br .beq 84, .op (.mov 16 19), .br .br 87, .op (.mov 0 16),
    .op (.mov 1 4), .tls (.setNargs 2), .call 3006, .br .br 87, .op (.li 16 3735883785), .br .br 87, .op (.mov 16 19), .tls (.setMv 1), .skip true,
    .ret, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3003, .br (.bnull 16) 86, .br .br 66]⟩

/-- `%MVM-ON-MAIN-THREAD-P` -/
def onMain : Nat := 8393
def onMainF : Fn := ⟨0, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 451684480),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .op (.li 16 536879088), .op (.shr 16 16 1), .op (.load 16 16 2),
    .op (.shl 16 16 1), .op (.testImm 16 1), .br .bne 35, .op (.cmpImm 16 0), .br .bne 24, .op (.li 16 3735883785), .br .br 32, .tls (.cpuRef 16 16),
    .op (.testImm 16 1), .br .bne 42, .op (.cmpImm 16 0), .br .bne 31, .op (.li 16 3735883785), .br .br 32, .op (.mov 16 19), .tls (.setMv 1),
    .skip true, .ret, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3006, .br (.bnull 16) 24, .op (.li 16 3735883785), .br .br 32,
    .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3006, .br (.bnull 16) 31, .op (.li 16 3735883785), .br .br 32]⟩

/-- `%CO-MARK-PARKED` -/
def coParked : Nat := 5156
def coParkedF : Fn := ⟨8, [
    .fr (.enter 2), .tls (.getNargs 4), .op (.cmpImm 4 4), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 469058884),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .fr (.slotSet 1 1), .skip false,
    .tls (.setNargs 1), .call 5143, .op (.mov 4 16), .fr (.slotSet 2 4), .op (.mov 0 4), .op (.li 4 16), .op (.bor 5 0 4), .op (.testImm 5 1),
    .br .bne 74, .chk .add 0 0 4, .fr (.slotRef 1 1), .tls (.setNargs 2), .call 399, .fr (.slotRef 4 2), .op (.li 5 32), .op (.bor 6 4 5),
    .op (.testImm 6 1), .br .bne 79, .chk .add 4 4 5, .fr (.push 4), .fr (.slotRef 0 0), .tls (.setNargs 1), .call 5144, .op (.mov 1 16), .fr (.pop 0),
    .tls (.setNargs 2), .call 399, .fr (.slotRef 4 2), .op (.li 5 48), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 85, .chk .add 4 4 5,
    .fr (.push 4), .fr (.slotRef 0 0), .tls (.setNargs 1), .call 5150, .op (.mov 1 16), .fr (.pop 0), .tls (.setNargs 2), .call 399, .fr (.slotRef 0 2),
    .op (.li 4 64), .op (.bor 5 0 4), .op (.testImm 5 1), .br .bne 91, .chk .add 0 0 4, .op (.li 1 0), .tls (.setNargs 2), .call 399,
    .fr (.slotRef 0 2), .op (.li 1 2), .tls (.setNargs 2), .call 399, .skip false, .skip true, .ret, .op (.mov 1 4), .tls (.setNargs 2), .call 2975,
    .op (.mov 0 16), .br .br 27, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2975, .op (.mov 4 16), .br .br 36, .op (.mov 0 4),
    .op (.mov 1 5), .tls (.setNargs 2), .call 2975, .op (.mov 4 16), .br .br 50, .op (.mov 1 4), .tls (.setNargs 2), .call 2975, .op (.mov 0 16),
    .br .br 64]⟩

/-- `%CO-MARK-RUNNING` -/
def coRunning : Nat := 5157
def coRunningF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 446107048),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .tls (.setNargs 1), .call 5143,
    .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 399, .skip true, .ret]⟩

/-- `%CO-ENTER` -/
def coEnter : Nat := 5158
def coEnterF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 561179110),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .skip false, .fr (.slotRef 0 0),
    .tls (.setNargs 1), .call 5144, .op (.mov 4 16), .fr (.slotSet 1 4), .tls (.setNargs 0), .call 422, .op (.mov 4 16), .fr (.slotSet 2 4),
    .op (.li 0 0), .tls (.setNargs 1), .call 4473, .op (.mov 0 16), .op (.li 4 240), .op (.bor 5 0 4), .op (.testImm 5 1), .br .bne 96, .chk .add 0 0 4,
    .fr (.slotRef 1 1), .tls (.setNargs 2), .call 399, .tls (.setNargs 0), .call 349, .op (.mov 0 16), .op (.li 4 48), .op (.bor 5 0 4),
    .op (.testImm 5 1), .br .bne 102, .chk .add 0 0 4, .fr (.slotRef 1 1), .fr (.slotRef 2 2), .tls (.setNargs 3), .call 424, .op (.li 16 316),
    .fr (.push 16), .op (.li 16 8196), .fr (.push 16), .fr (.slotRef 0 0), .tls (.setNargs 1), .call 5150, .fr (.push 16), .op (.li 16 0),
    .op (.mov 3 16), .fr (.pop 2), .fr (.pop 1), .fr (.pop 0), .sys .three, .op (.mov 16 0), .op (.li 0 0), .tls (.setNargs 1), .call 4473,
    .op (.mov 4 16), .op (.li 5 112), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 108, .chk .add 4 4 5, .fr (.push 4), .fr (.slotRef 0 0),
    .tls (.setNargs 1), .call 5150, .op (.mov 1 16), .fr (.pop 0), .tls (.setNargs 2), .call 399, .op (.li 0 16), .fr (.slotRef 1 0),
    .tls (.setNargs 2), .call 5141, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 5157, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 5142,
    .op (.shr 16 16 1), .restoreCtx 16, .skip false, .skip true, .ret, .op (.mov 0 0), .op (.mov 1 4), .tls (.setNargs 2), .call 2975, .op (.mov 0 16),
    .br .br 34, .op (.mov 0 0), .op (.mov 1 4), .tls (.setNargs 2), .call 2975, .op (.mov 0 16), .br .br 45, .op (.mov 0 4), .op (.mov 1 5),
    .tls (.setNargs 2), .call 2975, .op (.mov 4 16), .br .br 73]⟩

/-- `COROUTINE-TRANSFER` -/
def coTransfer : Nat := 5161
def coTransferF : Fn := ⟨8, [
    .fr (.enter 2), .tls (.getNargs 4), .op (.cmpImm 4 4), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 840290534),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .fr (.slotSet 1 1), .tls (.setNargs 0),
    .call 5151, .br (.bnull 16) 23, .tls (.setNargs 0), .call 8393, .br (.bnull 16) 34, .br .br 41, .var .none (.li 0 33552873), .tls (.setNargs 1),
    .call 67, .op (.mov 0 16), .op (.mov 1 19), .tls (.setNargs 255), .call 3473, .tls (.setNargs 0), .call 8393, .br (.bnull 16) 34, .br .br 41,
    .var .none (.li 0 33552937), .tls (.setNargs 1), .call 67, .op (.mov 0 16), .op (.mov 1 19), .tls (.setNargs 255), .call 3473, .skip false,
    .op (.li 0 16), .tls (.setNargs 1), .call 5140, .op (.mov 4 16), .fr (.slotSet 2 4), .fr (.slotRef 16 0), .op (.bor 5 16 4), .op (.testImm 5 1),
    .br .bne 306, .op (.cmp 16 4), .br .bne 56, .tls (.setMv 1), .fr (.slotRef 16 1), .br .br 303, .fr (.slotRef 16 0), .op (.testImm 16 1),
    .br .bne 314, .op (.cmpImm 16 0), .br .bge 62, .br .br 91, .fr (.slotRef 16 0), .fr (.push 16), .fr (.push 5), .tls (.setNargs 0), .call 5136,
    .op (.mov 4 16), .fr (.pop 5), .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 320, .op (.cmp 16 4), .br .blt 76, .br .br 91,
    .fr (.slotRef 0 0), .tls (.setNargs 1), .call 5145, .op (.testImm 16 1), .br .bne 326, .op (.cmpImm 16 0), .br .bne 84, .br .br 91,
    .fr (.slotRef 0 0), .tls (.setNargs 1), .call 5145, .op (.testImm 16 1), .br .bne 332, .op (.cmpImm 16 6), .br .bne 104,
    .var .none (.li 0 33553001), .tls (.setNargs 1), .call 67, .op (.mov 4 16), .fr (.push 4), .op (.mov 1 19), .fr (.slotRef 4 0), .op .gcCheck,
    .op (.cons 1 4 1), .fr (.pop 0), .tls (.setNargs 255), .call 3473, .br .br 303, .fr (.slotRef 16 1), .op (.mov 4 16), .op (.li 5 536877936),
    .op (.shr 5 5 1), .op (.load 6 5 2), .op (.cmpImm 6 0), .br .beq 126, .op (.li 5 536877152), .op (.shr 5 5 1), .tls (.load 6 5 3),
    .op (.cmpImm 6 0), .br .bne 144, .op (.li 5 536877760), .op (.shr 5 5 1), .op (.load 6 5 3), .op (.cmpImm 6 0), .br .beq 126, .op (.li 5 537174154),
    .op (.shr 5 5 1), .op (.load 6 5 0), .op (.cmpImm 6 0), .br .bne 144, .op (.li 5 536878912), .op (.shr 5 5 1), .op (.load 5 5 3),
    .op (.testImm 5 1), .br .beq 144, .op (.li 6 828), .op (.aref 6 5 6), .br (.bnull 6) 144, .op (.objTag 5 6), .op (.cmpImm 5 2), .br .bne 144,
    .op (.car 5 6), .op (.li 7 512458890), .op (.cmp 5 7), .br .bne 144, .op (.setcdr 6 4), .tls (.setMv 1), .br .br 149, .op (.mov 1 4),
    .op (.li 0 512458890), .op (.li 2 828), .tls (.setNargs 3), .call 301, .fr (.slotRef 0 0), .op (.li 4 16), .op (.bor 5 0 4), .op (.testImm 5 1),
    .br .bne 338, .chk .mul 0 0 4, .op (.li 4 21504), .op (.bor 5 0 4), .op (.testImm 5 1), .br .bne 343, .chk .add 0 0 4, .fr (.slotRef 1 2),
    .tls (.setNargs 2), .call 5141, .skip false, .fr (.slotRef 0 2), .tls (.setNargs 1), .call 5142, .op (.mov 4 16), .op (.shr 4 4 1), .saveCtx 4,
    .fr (.slotSet 3 4), .op (.mov 16 4), .op (.li 4 0), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 182, .op (.cmp 16 4), .br .beq 189,
    .op (.mov 16 19), .skip false, .br (.bnull 16) 208, .br .br 192, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3006, .skip false,
    .br (.bnull 16) 208, .br .br 192, .op (.li 16 3735883785), .skip false, .br (.bnull 16) 208, .fr (.slotRef 4 2), .fr (.push 4), .op (.mov 0 4),
    .tls (.setNargs 1), .call 5142, .op (.mov 0 16), .tls (.setNargs 1), .call 398, .op (.mov 1 16), .fr (.pop 0), .tls (.setNargs 2), .call 5156,
    .fr (.slotRef 0 0), .tls (.setNargs 1), .call 5158, .br .br 303, .skip false, .op (.li 4 536877936), .op (.shr 4 4 1), .op (.load 5 4 2),
    .op (.cmpImm 5 0), .br .beq 229, .op (.li 4 536877152), .op (.shr 4 4 1), .tls (.load 5 4 3), .op (.cmpImm 5 0), .br .bne 249,
    .op (.li 4 536877760), .op (.shr 4 4 1), .op (.load 5 4 3), .op (.cmpImm 5 0), .br .beq 229, .op (.li 4 537174154), .op (.shr 4 4 1),
    .op (.load 5 4 0), .op (.cmpImm 5 0), .br .bne 249, .op (.li 5 536878912), .op (.shr 5 5 1), .op (.load 5 5 3), .op (.testImm 5 1), .br .beq 249,
    .op (.li 4 828), .op (.aref 4 5 4), .br (.bnull 4) 249, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 249, .op (.car 5 4), .op (.li 6 512458890),
    .op (.cmp 5 6), .br .bne 249, .op (.cdr 4 4), .op (.cmpImm 4 195932341), .br .beq 249, .tls (.setMv 1), .br .br 254, .op (.li 0 512458890),
    .op (.li 1 828), .tls (.setNargs 2), .call 298, .op (.mov 4 16), .fr (.slotSet 3 4), .op (.mov 16 19), .op (.mov 4 16), .op (.li 5 536877936),
    .op (.shr 5 5 1), .op (.load 6 5 2), .op (.cmpImm 6 0), .br .beq 277, .op (.li 5 536877152), .op (.shr 5 5 1), .tls (.load 6 5 3),
    .op (.cmpImm 6 0), .br .bne 295, .op (.li 5 536877760), .op (.shr 5 5 1), .op (.load 6 5 3), .op (.cmpImm 6 0), .br .beq 277, .op (.li 5 537174154),
    .op (.shr 5 5 1), .op (.load 6 5 0), .op (.cmpImm 6 0), .br .bne 295, .op (.li 5 536878912), .op (.shr 5 5 1), .op (.load 5 5 3),
    .op (.testImm 5 1), .br .beq 295, .op (.li 6 828), .op (.aref 6 5 6), .br (.bnull 6) 295, .op (.objTag 5 6), .op (.cmpImm 5 2), .br .bne 295,
    .op (.car 5 6), .op (.li 7 512458890), .op (.cmp 5 7), .br .bne 295, .op (.setcdr 6 4), .tls (.setMv 1), .br .br 300, .op (.mov 1 4),
    .op (.li 0 512458890), .op (.li 2 828), .tls (.setNargs 3), .call 301, .tls (.setMv 1), .fr (.slotRef 16 3), .skip false, .skip false, .skip true,
    .ret, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3006, .br (.bnull 16) 56, .tls (.setMv 1), .fr (.slotRef 16 1), .br .br 303,
    .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3002, .br (.bnull 16) 62, .br .br 91, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2),
    .call 3005, .br (.bnull 16) 76, .br .br 91, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3006, .br (.bnull 16) 84, .br .br 91,
    .op (.mov 0 16), .op (.li 1 6), .tls (.setNargs 2), .call 3006, .br (.bnull 16) 104, .br .br 91, .op (.mov 1 4), .tls (.setNargs 2), .call 2977,
    .op (.mov 0 16), .br .br 155, .op (.mov 1 4), .tls (.setNargs 2), .call 2975, .op (.mov 0 16), .br .br 160]⟩

/-- `%GV-REF-FILL` -/
def gvRefFill : Nat := 298
def gvRefFillF : Fn := ⟨8, [
    .fr (.enter 2), .fr (.slotSet 0 0), .fr (.slotSet 1 1), .skip false, .op (.li 4 536878912), .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.slotSet 2 4),
    .skip false, .op (.li 4 536877936), .op (.shr 4 4 1), .op (.load 4 4 2), .op (.shl 4 4 1), .op (.cmpImm 4 0), .br .bne 17, .op (.li 4 0),
    .br .br 21, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 293, .op (.mov 4 16), .fr (.slotSet 3 4), .op (.cmpImm 4 0), .br .beq 48, .skip false,
    .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.slotSet 4 4), .fr (.push 4), .op (.li 0 391864682), .op (.sar 4 0 1), .fr (.pop 16), .op (.cmp 16 4),
    .br .bne 41, .tls (.setMv 1), .op (.mov 16 19), .skip false, .skip false, .skip false, .skip true, .ret, .tls (.setMv 1), .fr (.slotRef 16 4),
    .skip false, .skip false, .skip false, .skip true, .ret, .fr (.slotRef 16 2), .op (.testImm 16 1), .br .bne 73, .op (.li 16 536877936),
    .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne 66, .tls (.setNargs 0), .call 296, .fr (.slotRef 0 0),
    .tls (.setNargs 1), .call 294, .skip false, .skip false, .skip true, .ret, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 294, .skip false,
    .skip false, .skip true, .ret, .skip false, .fr (.slotRef 5 2), .fr (.slotRef 6 1), .op (.cmpImm 6 0), .br .blt 248, .op (.arrayLen 4 5),
    .op (.cmp 6 4), .br .bge 248, .op (.aref 4 5 6), .fr (.slotSet 4 4), .op (.mov 16 4), .br (.bnull 4) 175, .op (.objTag 4 16), .op (.cmpImm 4 2),
    .br .bne 175, .fr (.slotRef 16 4), .br (.bnull 16) 104, .op (.objTag 5 16), .op (.cmpImm 5 2), .br .bne 115, .op (.car 16 16), .fr (.slotRef 4 0),
    .op (.cmp 16 4), .br .bne 175, .skip false, .fr (.slotRef 4 4), .br (.bnull 4) 142, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 144, .br .br 140,
    .op (.mov 16 19), .fr (.slotRef 4 0), .op (.cmp 16 4), .br .bne 175, .skip false, .fr (.slotRef 4 4), .br (.bnull 4) 142, .op (.objTag 5 4),
    .op (.cmpImm 5 2), .br .bne 144, .br .br 140, .fr (.push 5), .op (.mov 6 16), .fr (.push 6), .op (.li 6 536878944), .op (.shr 6 6 1),
    .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 265, .op (.objRef 1 6 0), .op (.cmpImm 1 0), .br .beq 265, .tls (.setMv 1), .fr (.pop 0),
    .tls (.setNargs 2), .call 3590, .fr (.pop 5), .fr (.slotRef 4 0), .op (.cmp 16 4), .br .bne 175, .skip false, .fr (.slotRef 4 4),
    .br (.bnull 4) 142, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 144, .op (.cdr 4 4), .br .br 160, .op (.mov 4 19), .br .br 160, .fr (.push 5),
    .fr (.push 4), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 274, .op (.objRef 1 6 0), .op (.cmpImm 1 0),
    .br .beq 274, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3590, .op (.mov 4 16), .fr (.pop 5), .fr (.slotSet 5 4), .fr (.push 4),
    .op (.li 0 391864682), .op (.sar 4 0 1), .fr (.pop 16), .op (.cmp 16 4), .br .bne 171, .tls (.setMv 1), .op (.mov 16 19), .skip false, .br .br 243,
    .tls (.setMv 1), .fr (.slotRef 16 5), .skip false, .br .br 243, .skip false, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 291, .op (.mov 4 16),
    .fr (.slotSet 5 4), .br (.bnull 4) 240, .op (.objTag 4 4), .op (.cmpImm 4 2), .br .bne 240, .skip false, .fr (.slotRef 5 2), .fr (.slotRef 6 1),
    .fr (.slotRef 7 5), .op (.cmpImm 6 0), .br .blt 283, .op (.arrayLen 4 5), .op (.cmp 6 4), .br .bge 283, .op (.aset 5 6 7), .op (.mov 4 7),
    .fr (.slotSet 6 4), .skip false, .fr (.slotRef 4 5), .br (.bnull 4) 205, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 207, .op (.cdr 4 4),
    .br .br 223, .op (.mov 4 19), .br .br 223, .fr (.push 5), .fr (.push 4), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3),
    .op (.testImm 6 1), .br .beq 295, .op (.objRef 1 6 0), .op (.cmpImm 1 0), .br .beq 295, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2),
    .call 3590, .op (.mov 4 16), .fr (.pop 5), .fr (.slotSet 7 4), .fr (.push 4), .op (.li 0 391864682), .op (.sar 4 0 1), .fr (.pop 16),
    .op (.cmp 16 4), .br .bne 235, .tls (.setMv 1), .op (.mov 16 19), .skip false, .skip false, .br .br 242, .tls (.setMv 1), .fr (.slotRef 16 7),
    .skip false, .skip false, .br .br 242, .tls (.setMv 1), .op (.mov 16 19), .skip false, .skip false, .skip false, .skip false, .skip true, .ret,
    .fr (.push 5), .fr (.push 6), .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3588, .op (.mov 4 16), .fr (.pop 6), .fr (.pop 5),
    .fr (.slotSet 4 4), .br (.bnull 4) 175, .op (.objTag 4 4), .op (.cmpImm 4 2), .br .bne 175, .fr (.slotRef 16 4), .br (.bnull 16) 104, .br .br 90,
    .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3), .call 9421, .op (.mov 1 16), .fr (.pop 5),
    .br .br 127, .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3), .call 9421, .op (.mov 1 16),
    .fr (.pop 5), .br .br 155, .fr (.push 5), .fr (.push 6), .fr (.push 7), .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3588,
    .op (.mov 4 16), .fr (.pop 7), .fr (.pop 6), .fr (.pop 5), .br .br 196, .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090),
    .tls (.setNargs 3), .call 9421, .op (.mov 1 16), .fr (.pop 5), .br .br 218]⟩

/-- `%DYNB-VALUE-ADDR` -/
def dynbAddr : Nat := 293
def dynbAddrF : Fn := ⟨8, [
    .fr (.enter 1), .fr (.slotSet 0 0), .op (.li 16 536877936), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0),
    .br .bne 12, .tls (.setMv 1), .op (.li 16 0), .skip true, .ret, .skip false, .op (.li 4 536877152), .op (.shr 4 4 1), .tls (.load 4 4 2),
    .op (.shl 4 4 1), .fr (.slotSet 1 4), .op (.li 4 536877160), .op (.shr 4 4 1), .tls (.load 4 4 2), .op (.shl 4 4 1), .fr (.slotSet 2 4),
    .op (.cmpImm 4 0), .br .bne 174, .fr (.slotRef 16 1), .op (.cmpImm 16 0), .br .bne 174, .op (.li 16 536877760), .op (.shr 16 16 1),
    .op (.load 16 16 2), .op (.shl 16 16 1), .op (.li 4 8589934080), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 416, .op (.band 16 16 4),
    .fr (.slotSet 1 16), .op (.li 16 536877768), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .fr (.slotSet 2 16), .fr (.slotRef 16 1),
    .fr (.push 16), .op (.li 4 537133056), .op (.li 5 18446744073172680704), .op (.add 4 4 5), .fr (.pop 16), .op (.cmp 16 4), .br .bne 174,
    .fr (.slotRef 16 2), .op (.cmpImm 16 0), .br .bne 174, .op (.li 16 537133056), .op (.li 5 6336), .op (.add 16 16 5), .op (.shr 16 16 1),
    .op (.load 16 16 3), .fr (.push 16), .op (.li 4 537133056), .op (.li 5 8192), .op (.add 4 4 5), .fr (.pop 16), .op (.cmp 16 4), .br .bne 174,
    .op (.li 16 537133056), .op (.li 5 40960), .op (.add 16 16 5), .fr (.push 16), .fr (.slotRef 4 0), .op (.li 5 8190), .op (.bor 6 4 5),
    .op (.testImm 6 1), .br .bne 421, .op (.band 4 4 5), .fr (.pop 16), .op (.add 16 16 4), .op (.shr 16 16 1), .op (.load 16 16 0), .op (.shl 16 16 1),
    .op (.cmpImm 16 0), .br .bne 86, .op (.li 16 0), .skip true, .ret, .skip false, .op (.li 4 537133056), .op (.li 6 38912), .op (.add 4 4 6),
    .fr (.push 4), .fr (.slotRef 5 0), .op (.li 7 1022), .op (.bor 8 5 7), .op (.testImm 8 1), .br .bne 427, .op (.band 5 5 7), .fr (.push 5),
    .fr (.slotRef 6 0), .op (.li 7 1022), .op (.bor 8 6 7), .op (.testImm 8 1), .br .bne 435, .op (.band 6 6 7), .fr (.pop 5), .op (.add 5 5 6),
    .fr (.pop 4), .op (.add 4 4 5), .op (.shr 4 4 1), .op (.load 4 4 1), .op (.shl 4 4 1), .fr (.slotSet 3 4), .skip false, .op (.mov 5 4),
    .op (.add 4 4 5), .fr (.slotSet 4 4), .op (.mov 5 4), .op (.add 4 4 5), .fr (.slotSet 5 4), .op (.mov 5 4), .op (.add 4 4 5), .fr (.slotSet 6 4),
    .op (.mov 5 4), .op (.add 4 4 5), .fr (.slotSet 7 4), .fr (.slotRef 16 3), .op (.testImm 16 1), .br .bne 443, .op (.cmpImm 16 0), .br .ble 166,
    .fr (.slotRef 16 3), .fr (.push 16), .op (.li 4 537133056), .op (.li 6 6320), .op (.add 4 4 6), .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.pop 16),
    .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 449, .op (.cmp 16 4), .br .bgt 166, .op (.li 16 537133056), .op (.li 6 8160), .op (.add 16 16 6),
    .fr (.push 16), .fr (.slotRef 5 7), .fr (.pop 16), .op (.add 16 16 5), .op (.shr 16 16 1), .op (.load 16 16 3), .fr (.slotRef 4 0), .op (.cmp 16 4),
    .br .bne 166, .op (.li 16 537133056), .op (.li 5 8176), .op (.add 16 16 5), .fr (.push 16), .fr (.slotRef 4 7), .fr (.pop 16), .op (.add 16 16 4),
    .skip false, .skip false, .skip true, .ret, .op (.li 0 537133056), .fr (.slotRef 1 0), .tls (.setNargs 2), .call 284, .skip false, .skip false,
    .skip true, .ret, .fr (.slotRef 16 2), .op (.cmpImm 16 0), .br .bne 183, .fr (.slotRef 16 1), .op (.cmpImm 16 0), .br .bne 183, .tls (.setMv 1),
    .op (.li 16 0), .br .br 413, .skip false, .fr (.slotRef 4 2), .op (.cmpImm 4 0), .br .bne 196, .op (.li 4 536870912), .fr (.push 4),
    .fr (.slotRef 5 1), .fr (.pop 4), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 455, .chk .add 4 4 5, .br .br 255, .fr (.slotRef 4 2),
    .op (.li 5 4294967296), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 461, .op (.cmp 4 5), .br .blt 232, .fr (.slotRef 4 2),
    .op (.li 5 8589934592), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 467, .chk .sub 4 4 5, .op (.li 5 131072), .op (.bor 6 4 5),
    .op (.testImm 6 1), .br .bne 473, .chk .mul 4 4 5, .op (.li 5 131072), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 479, .chk .mul 4 4 5,
    .fr (.push 4), .fr (.slotRef 5 1), .fr (.pop 4), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 485, .chk .add 4 4 5, .op (.li 5 536870912),
    .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 491, .chk .add 4 4 5, .br .br 255, .fr (.slotRef 4 2), .op (.li 5 131072), .op (.bor 6 4 5),
    .op (.testImm 6 1), .br .bne 497, .chk .mul 4 4 5, .op (.li 5 131072), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 503, .chk .mul 4 4 5,
    .fr (.push 4), .fr (.slotRef 5 1), .fr (.pop 4), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 509, .chk .add 4 4 5, .op (.li 5 536870912),
    .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 515, .chk .add 4 4 5, .fr (.slotSet 3 4), .op (.li 5 6336), .op (.bor 6 4 5), .op (.testImm 6 1),
    .br .bne 521, .chk .add 4 4 5, .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.slotSet 4 4), .op (.cmpImm 4 0), .br .bne 271, .fr (.slotRef 0 3),
    .fr (.slotRef 1 0), .tls (.setNargs 2), .call 284, .br .br 412, .skip false, .fr (.slotRef 4 3), .op (.li 5 6368), .op (.bor 6 4 5),
    .op (.testImm 6 1), .br .bne 527, .chk .add 4 4 5, .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.slotSet 5 4), .op (.cmpImm 4 0), .br .beq 304,
    .fr (.slotRef 16 0), .op (.li 4 8190), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 533, .op (.band 16 16 4), .fr (.push 16), .fr (.slotRef 4 5),
    .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 538, .chk .add 16 16 4, .op (.shr 16 16 1), .op (.load 16 16 0), .op (.shl 16 16 1),
    .op (.cmpImm 16 0), .br .bne 304, .tls (.setMv 1), .op (.li 16 0), .br .br 411, .skip false, .fr (.slotRef 0 4), .fr (.slotRef 1 0),
    .tls (.setNargs 2), .call 271, .op (.mov 4 16), .op (.shr 4 4 1), .op (.load 4 4 1), .op (.shl 4 4 1), .fr (.slotSet 6 4), .op (.mov 16 4),
    .op (.testImm 4 1), .br .bne 543, .op (.cmpImm 4 0), .br .ble 406, .fr (.slotRef 16 6), .fr (.push 16), .fr (.slotRef 4 3), .op (.li 6 6320),
    .op (.bor 7 4 6), .op (.testImm 7 1), .br .bne 549, .chk .add 4 4 6, .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.pop 16), .op (.bor 5 16 4),
    .op (.testImm 5 1), .br .bne 557, .op (.cmp 16 4), .br .bgt 406, .fr (.slotRef 16 6), .op (.testImm 16 1), .br .beq 343, .op (.mov 0 16),
    .op (.li 1 8), .tls (.setNargs 2), .call 1955, .br .br 353, .op (.mov 6 16), .op (.shl 16 16 4), .op (.mov 5 16), .op (.sar 5 5 4), .op (.cmp 5 6),
    .br .beq 353, .op (.mov 0 6), .op (.li 1 8), .tls (.setNargs 2), .call 1955, .op (.li 5 32), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 566,
    .chk .sub 16 16 5, .fr (.push 16), .fr (.slotRef 5 4), .fr (.pop 16), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 571, .chk .add 16 16 5,
    .op (.shr 16 16 1), .op (.load 16 16 3), .fr (.slotRef 4 0), .op (.cmp 16 4), .br .bne 406, .skip false, .fr (.slotRef 4 6), .op (.testImm 4 1),
    .br .beq 380, .op (.mov 0 4), .op (.li 1 8), .tls (.setNargs 2), .call 1955, .op (.mov 4 16), .br .br 390, .op (.mov 6 4), .op (.shl 4 4 4),
    .op (.sar 5 4 4), .op (.cmp 5 6), .br .beq 390, .op (.mov 0 6), .op (.li 1 8), .tls (.setNargs 2), .call 1955, .op (.mov 4 16), .op (.li 5 16),
    .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 576, .chk .sub 4 4 5, .fr (.push 4), .fr (.slotRef 5 4), .fr (.pop 4), .op (.bor 6 4 5),
    .op (.testImm 6 1), .br .bne 582, .chk .add 4 4 5, .tls (.setMv 1), .op (.mov 16 4), .skip false, .br .br 410, .fr (.slotRef 0 3),
    .fr (.slotRef 1 0), .tls (.setNargs 2), .call 284, .skip false, .skip false, .skip false, .skip false, .skip true, .ret, .op (.mov 0 16),
    .op (.mov 1 4), .tls (.setNargs 2), .call 2982, .br .br 37, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2982, .op (.mov 4 16),
    .br .br 76, .fr (.push 6), .op (.mov 0 5), .op (.mov 1 7), .tls (.setNargs 2), .call 2982, .op (.mov 5 16), .fr (.pop 6), .br .br 97, .fr (.push 5),
    .op (.mov 0 6), .op (.mov 1 7), .tls (.setNargs 2), .call 2982, .op (.mov 6 16), .fr (.pop 5), .br .br 104, .op (.mov 0 16), .op (.li 1 0),
    .tls (.setNargs 2), .call 3003, .br (.bnull 16) 166, .br .br 130, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3004,
    .br (.bnull 16) 166, .br .br 143, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2975, .op (.mov 4 16), .br .br 255, .op (.mov 0 4),
    .op (.mov 1 5), .tls (.setNargs 2), .call 3005, .br (.bnull 16) 232, .br .br 203, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2979,
    .op (.mov 4 16), .br .br 209, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2977, .op (.mov 4 16), .br .br 214, .op (.mov 0 4),
    .op (.mov 1 5), .tls (.setNargs 2), .call 2977, .op (.mov 4 16), .br .br 219, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2975,
    .op (.mov 4 16), .br .br 226, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2975, .op (.mov 4 16), .br .br 255, .op (.mov 0 4),
    .op (.mov 1 5), .tls (.setNargs 2), .call 2977, .op (.mov 4 16), .br .br 238, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2977,
    .op (.mov 4 16), .br .br 243, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2975, .op (.mov 4 16), .br .br 250, .op (.mov 0 4),
    .op (.mov 1 5), .tls (.setNargs 2), .call 2975, .op (.mov 4 16), .br .br 255, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2975,
    .op (.mov 4 16), .br .br 261, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2975, .op (.mov 4 16), .br .br 278, .op (.mov 0 16),
    .op (.mov 1 4), .tls (.setNargs 2), .call 2982, .br .br 289, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 2975, .br .br 296,
    .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3003, .br (.bnull 16) 406, .br .br 319, .fr (.push 5), .op (.mov 0 4), .op (.mov 1 6),
    .tls (.setNargs 2), .call 2975, .op (.mov 4 16), .fr (.pop 5), .br .br 327, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3004,
    .br (.bnull 16) 406, .fr (.slotRef 16 6), .op (.testImm 16 1), .br .beq 343, .br .br 338, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2),
    .call 2979, .br .br 358, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 2975, .br .br 365, .op (.mov 0 4), .op (.mov 1 5),
    .tls (.setNargs 2), .call 2979, .op (.mov 4 16), .br .br 395, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 2975, .op (.mov 4 16),
    .br .br 402]⟩

/-- `%GV-SET-C` -/
def gvSetC : Nat := 301
def gvSetCF : Fn := ⟨8, [
    .fr (.enter 3), .fr (.slotSet 0 0), .fr (.slotSet 1 1), .fr (.slotSet 2 2), .op (.li 16 536877936), .op (.shr 16 16 1), .op (.load 16 16 2),
    .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .beq 138, .op (.li 16 536877152), .op (.shr 16 16 1), .tls (.load 16 16 2), .op (.shl 16 16 1),
    .op (.cmpImm 16 0), .br .bne 161, .op (.li 16 536877160), .op (.shr 16 16 1), .tls (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0),
    .br .bne 161, .skip false, .op (.li 4 536877760), .op (.shr 4 4 1), .op (.load 4 4 2), .op (.shl 4 4 1), .op (.cmpImm 4 0), .br .bne 48,
    .op (.li 4 536877768), .op (.shr 4 4 1), .op (.load 4 4 2), .op (.shl 4 4 1), .op (.li 5 0), .op (.cmp 4 5), .br .beq 42, .op (.mov 4 19),
    .fr (.slotSet 3 4), .br (.bnull 4) 55, .skip false, .br (.bnull 4) 161, .br .br 138, .op (.li 4 3735883785), .fr (.slotSet 3 4), .br (.bnull 4) 55,
    .skip false, .br (.bnull 4) 161, .br .br 138, .op (.mov 4 19), .fr (.slotSet 3 4), .br (.bnull 4) 55, .fr (.slotRef 16 3), .skip false,
    .br (.bnull 16) 161, .br .br 138, .op (.li 16 536877760), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .fr (.push 16),
    .op (.li 4 537133056), .op (.li 5 18446744073172680704), .op (.add 4 4 5), .fr (.pop 16), .op (.cmp 16 4), .br .beq 97, .op (.objTag 5 16),
    .op (.cmpImm 5 18), .br .bne 78, .op (.objSubtag 5 16), .op (.cmpImm 5 192), .br .bge 91, .op (.cmpImm 5 96), .br .beq 91, .op (.cmpImm 5 100),
    .br .beq 91, .op (.cmpImm 5 102), .br .beq 91, .op (.objTag 5 4), .op (.cmpImm 5 18), .br .bne 135, .op (.objSubtag 5 4), .op (.cmpImm 5 192),
    .br .bge 91, .op (.cmpImm 5 96), .br .beq 91, .op (.cmpImm 5 100), .br .beq 91, .op (.cmpImm 5 102), .br .beq 91, .br .br 135, .op (.mov 0 16),
    .op (.mov 1 4), .tls (.setNargs 2), .call 2874, .br (.bnull 16) 135, .br .br 99, .op (.li 16 3735883785), .br (.bnull 16) 135,
    .op (.li 16 536877768), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne 131, .op (.li 16 537133056),
    .op (.li 6 40960), .op (.add 16 16 6), .fr (.push 16), .fr (.slotRef 5 0), .op (.li 6 8190), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 167,
    .op (.band 5 5 6), .fr (.pop 16), .op (.add 16 16 5), .op (.shr 16 16 1), .op (.load 16 16 0), .op (.shl 16 16 1), .op (.li 4 0), .op (.cmp 16 4),
    .br .beq 127, .op (.mov 16 19), .skip false, .br (.bnull 16) 161, .br .br 138, .op (.li 16 3735883785), .skip false, .br (.bnull 16) 161,
    .br .br 138, .op (.mov 16 19), .skip false, .br (.bnull 16) 161, .br .br 138, .op (.mov 16 19), .skip false, .br (.bnull 16) 161, .skip false,
    .fr (.slotRef 0 0), .fr (.slotRef 1 2), .tls (.setNargs 2), .call 300, .op (.mov 4 16), .fr (.slotSet 3 4), .br (.bnull 4) 154, .fr (.slotRef 16 1),
    .op (.setcdr 4 16), .skip true, .tls (.setMv 1), .fr (.slotRef 16 1), .skip false, .skip true, .ret, .fr (.slotRef 0 0), .fr (.slotRef 1 1),
    .tls (.setNargs 2), .call 309, .skip false, .skip true, .ret, .fr (.slotRef 0 0), .fr (.slotRef 1 1), .tls (.setNargs 2), .call 309, .skip true,
    .ret, .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 2982, .op (.mov 5 16), .br .br 115]⟩

/-- `%GV-SET` -/
def gvSet : Nat := 309
def gvSetF : Fn := ⟨8, [
    .fr (.enter 2), .fr (.slotSet 0 0), .fr (.slotSet 1 1), .op (.li 16 536877936), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1),
    .op (.cmpImm 16 0), .br .bne 31, .skip false, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 291, .op (.mov 4 16), .fr (.slotSet 2 4),
    .br (.bnull 4) 24, .fr (.slotRef 16 1), .op (.setcdr 4 16), .skip true, .tls (.setMv 1), .fr (.slotRef 16 1), .skip false, .skip true, .ret,
    .fr (.slotRef 0 0), .fr (.slotRef 1 1), .tls (.setNargs 2), .call 290, .skip false, .skip true, .ret, .skip false, .fr (.slotRef 0 0),
    .tls (.setNargs 1), .call 293, .op (.mov 4 16), .fr (.slotSet 2 4), .op (.cmpImm 4 0), .br .bne 59, .skip false, .fr (.slotRef 0 0),
    .tls (.setNargs 1), .call 291, .op (.mov 4 16), .fr (.slotSet 3 4), .br (.bnull 4) 53, .fr (.slotRef 16 1), .op (.setcdr 4 16), .skip true,
    .tls (.setMv 1), .fr (.slotRef 16 1), .skip false, .br .br 67, .fr (.slotRef 0 0), .fr (.slotRef 1 1), .tls (.setNargs 2), .call 290, .skip false,
    .br .br 67, .fr (.slotRef 16 1), .fr (.push 16), .fr (.slotRef 4 2), .op (.shr 4 4 1), .fr (.pop 16), .op (.store 4 16 3), .tls (.setMv 1),
    .fr (.slotRef 16 1), .skip false, .skip true, .ret]⟩

/-- `%GV-MEMO-CELL` -/
def gvMemoCell : Nat := 300
def gvMemoCellF : Fn := ⟨8, [
    .fr (.enter 2), .fr (.slotSet 0 0), .fr (.slotSet 1 1), .skip false, .op (.li 4 536878912), .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.slotSet 2 4),
    .op (.testImm 4 1), .br .bne 15, .op (.mov 16 19), .skip false, .tls (.setMv 1), .skip true, .ret, .skip false, .fr (.slotRef 5 2),
    .fr (.slotRef 6 1), .op (.cmpImm 6 0), .br .blt 98, .op (.arrayLen 4 5), .op (.cmp 6 4), .br .bge 98, .op (.aref 4 5 6), .fr (.slotSet 3 4),
    .op (.mov 16 4), .br (.bnull 4) 68, .op (.objTag 4 16), .op (.cmpImm 4 2), .br .bne 68, .fr (.slotRef 16 3), .br (.bnull 16) 41, .op (.objTag 5 16),
    .op (.cmpImm 5 2), .br .bne 47, .op (.car 16 16), .fr (.slotRef 4 0), .op (.cmp 16 4), .br .bne 68, .fr (.slotRef 16 3), .br .br 93,
    .op (.mov 16 19), .fr (.slotRef 4 0), .op (.cmp 16 4), .br .bne 68, .fr (.slotRef 16 3), .br .br 93, .fr (.push 5), .op (.mov 6 16), .fr (.push 6),
    .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 115, .op (.objRef 1 6 0), .op (.cmpImm 1 0), .br .beq 115,
    .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3590, .fr (.pop 5), .fr (.slotRef 4 0), .op (.cmp 16 4), .br .bne 68, .fr (.slotRef 16 3),
    .br .br 93, .skip false, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 291, .op (.mov 4 16), .fr (.slotSet 4 4), .br (.bnull 4) 91,
    .op (.objTag 4 4), .op (.cmpImm 4 2), .br .bne 91, .skip false, .fr (.slotRef 5 2), .fr (.slotRef 6 1), .fr (.slotRef 7 4), .op (.cmpImm 6 0),
    .br .blt 124, .op (.arrayLen 4 5), .op (.cmp 6 4), .br .bge 124, .op (.aset 5 6 7), .fr (.slotRef 16 4), .skip false, .br .br 92, .op (.mov 16 19),
    .skip false, .skip false, .skip false, .tls (.setMv 1), .skip true, .ret, .fr (.push 5), .fr (.push 6), .op (.mov 0 5), .op (.mov 1 6),
    .tls (.setNargs 2), .call 3588, .op (.mov 4 16), .fr (.pop 6), .fr (.pop 5), .fr (.slotSet 3 4), .br (.bnull 4) 68, .op (.objTag 4 4),
    .op (.cmpImm 4 2), .br .bne 68, .fr (.slotRef 16 3), .br (.bnull 16) 41, .br .br 32, .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098),
    .op (.li 2 188207090), .tls (.setNargs 3), .call 9421, .op (.mov 1 16), .fr (.pop 5), .br .br 59, .fr (.push 5), .fr (.push 6), .fr (.push 7),
    .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3588, .fr (.pop 7), .fr (.pop 6), .fr (.pop 5), .fr (.slotRef 16 4), .skip false,
    .br .br 92]⟩

/-- `%GV-CELL` -/
def gvCell : Nat := 291
def gvCellF : Fn := ⟨16, [
    .fr (.enter 1), .fr (.slotSet 0 0), .skip false, .op (.li 4 536871168), .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.slotSet 1 4), .op (.cmpImm 4 0),
    .br .beq 20, .br (.bnull 4) 20, .op (.objTag 4 4), .op (.cmpImm 4 2), .br .bne 20, .skip false, .fr (.slotRef 4 1), .br (.bnull 4) 33,
    .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 41, .br .br 25, .tls (.setMv 1), .op (.mov 16 19), .skip false, .skip true, .ret, .op (.cdr 4 4),
    .fr (.slotSet 2 4), .br (.bnull 4) 253, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 253, .br (.bnull 4) 189, .br .br 64, .op (.mov 4 19),
    .fr (.slotSet 2 4), .br (.bnull 4) 253, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 253, .br (.bnull 4) 189, .br .br 64, .fr (.push 5),
    .fr (.push 4), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 482, .op (.objRef 1 6 0), .op (.cmpImm 1 0),
    .br .beq 482, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3590, .op (.mov 4 16), .fr (.pop 5), .fr (.slotSet 2 4), .br (.bnull 4) 253,
    .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 253, .fr (.slotRef 4 2), .br (.bnull 4) 189, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 75,
    .op (.cdr 4 4), .br (.bnull 4) 222, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 103, .op (.cdr 4 4), .br (.bnull 4) 131, .br .br 97,
    .fr (.push 5), .fr (.push 4), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 491, .op (.objRef 1 6 0),
    .op (.cmpImm 1 0), .br .beq 491, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3590, .op (.mov 4 16), .fr (.pop 5), .br (.bnull 4) 222,
    .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 103, .op (.cdr 4 4), .br (.bnull 4) 131, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 135,
    .op (.cdr 4 4), .br (.bnull 4) 222, .br .br 125, .fr (.push 5), .fr (.push 4), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3),
    .op (.testImm 6 1), .br .beq 500, .op (.objRef 1 6 0), .op (.cmpImm 1 0), .br .beq 500, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2),
    .call 3590, .op (.mov 4 16), .fr (.pop 5), .br (.bnull 4) 131, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 135, .op (.cdr 4 4),
    .br (.bnull 4) 222, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 163, .op (.cdr 4 4), .br (.bnull 4) 189, .br .br 157, .op (.mov 4 19),
    .fr (.slotSet 3 4), .br (.bnull 4) 294, .br .br 256, .fr (.push 5), .fr (.push 4), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3),
    .op (.testImm 6 1), .br .beq 509, .op (.objRef 1 6 0), .op (.cmpImm 1 0), .br .beq 509, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2),
    .call 3590, .op (.mov 4 16), .fr (.pop 5), .br (.bnull 4) 222, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 163, .op (.cdr 4 4),
    .br (.bnull 4) 189, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 194, .op (.cdr 4 4), .br (.bnull 4) 222, .br .br 185, .fr (.push 5),
    .fr (.push 4), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 518, .op (.objRef 1 6 0), .op (.cmpImm 1 0),
    .br .beq 518, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3590, .op (.mov 4 16), .fr (.pop 5), .br (.bnull 4) 189, .op (.objTag 5 4),
    .op (.cmpImm 5 2), .br .bne 194, .op (.cdr 4 4), .br (.bnull 4) 222, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 230, .br .br 214,
    .op (.mov 4 19), .fr (.slotSet 3 4), .br (.bnull 4) 294, .br (.bnull 4) 267, .br .br 258, .fr (.push 5), .fr (.push 4), .op (.li 6 536878944),
    .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 527, .op (.objRef 1 6 0), .op (.cmpImm 1 0), .br .beq 527, .tls (.setMv 1),
    .fr (.pop 0), .tls (.setNargs 2), .call 3590, .op (.mov 4 16), .fr (.pop 5), .br (.bnull 4) 222, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 230,
    .op (.car 4 4), .fr (.slotSet 3 4), .br (.bnull 4) 294, .br (.bnull 4) 267, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 273, .br .br 261,
    .op (.mov 4 19), .fr (.slotSet 3 4), .br (.bnull 4) 294, .br (.bnull 4) 267, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 273, .br .br 261,
    .fr (.push 5), .fr (.push 4), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 536, .op (.objRef 1 6 0),
    .op (.cmpImm 1 0), .br .beq 536, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3590, .op (.mov 4 16), .fr (.pop 5), .fr (.slotSet 3 4),
    .br (.bnull 4) 294, .br (.bnull 4) 267, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 273, .br .br 261, .op (.mov 4 19), .fr (.slotSet 3 4),
    .br (.bnull 4) 294, .fr (.slotRef 4 3), .br (.bnull 4) 267, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 273, .op (.car 4 4), .fr (.slotSet 4 4),
    .br (.bnull 4) 300, .op (.testImm 4 1), .br .bne 305, .br .br 300, .op (.mov 4 19), .fr (.slotSet 4 4), .br (.bnull 4) 300, .op (.testImm 4 1),
    .br .bne 305, .br .br 300, .fr (.push 5), .fr (.push 4), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1),
    .br .beq 545, .op (.objRef 1 6 0), .op (.cmpImm 1 0), .br .beq 545, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3590, .op (.mov 4 16),
    .fr (.pop 5), .fr (.slotSet 4 4), .br (.bnull 4) 300, .op (.testImm 4 1), .br .bne 305, .br .br 300, .op (.mov 4 19), .fr (.slotSet 4 4),
    .br (.bnull 4) 300, .fr (.slotRef 16 4), .op (.testImm 16 1), .br .bne 305, .fr (.slotRef 0 0), .fr (.slotRef 1 1), .tls (.setNargs 2), .call 292,
    .br .br 478, .skip false, .fr (.slotRef 5 0), .fr (.push 5), .op (.mov 5 19), .fr (.push 5), .fr (.slotRef 2 4), .op (.arrayLen 2 2), .op (.li 5 2),
    .op (.bor 6 2 5), .op (.testImm 6 1), .br .bne 554, .chk .sub 2 2 5, .fr (.pop 1), .fr (.pop 0), .tls (.setNargs 3), .call 194, .op (.mov 4 16),
    .fr (.slotSet 5 4), .op (.mov 16 4), .op (.testImm 4 1), .br .bne 473, .skip false, .fr (.slotRef 5 4), .op (.mov 6 4), .op (.cmpImm 4 0),
    .br .blt 560, .op (.arrayLen 4 5), .op (.cmp 6 4), .br .bge 560, .op (.aref 4 5 6), .fr (.slotSet 6 4), .skip false, .fr (.slotRef 4 6),
    .br (.bnnull 4) 342, .op (.mov 4 19), .tls (.setMv 1), .br .br 468, .skip false, .fr (.slotRef 5 6), .br (.bnull 5) 356, .op (.objTag 6 5),
    .op (.cmpImm 6 2), .br .bne 364, .op (.car 5 5), .fr (.slotSet 8 5), .op (.mov 4 5), .br (.bnull 5) 393, .op (.objTag 6 5), .op (.cmpImm 6 2),
    .br .bne 400, .br .br 386, .op (.mov 5 19), .fr (.slotSet 8 5), .op (.mov 4 5), .br (.bnull 5) 393, .op (.objTag 6 5), .op (.cmpImm 6 2),
    .br .bne 400, .br .br 386, .fr (.push 6), .fr (.push 5), .op (.li 7 536878944), .op (.shr 7 7 1), .op (.load 7 7 3), .op (.testImm 7 1),
    .br .beq 570, .op (.objRef 1 7 0), .op (.cmpImm 1 0), .br .beq 570, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3590, .op (.mov 5 16),
    .fr (.pop 6), .fr (.slotSet 8 5), .op (.mov 4 5), .br (.bnull 5) 393, .op (.objTag 6 4), .op (.cmpImm 6 2), .br .bne 400, .op (.car 4 4),
    .fr (.slotRef 5 0), .op (.cmp 4 5), .br .bne 424, .fr (.slotRef 4 8), .tls (.setMv 1), .br .br 468, .op (.mov 4 19), .fr (.slotRef 5 0),
    .op (.cmp 4 5), .br .bne 424, .fr (.slotRef 4 8), .tls (.setMv 1), .br .br 468, .fr (.push 5), .fr (.push 6), .fr (.push 4), .op (.li 7 536878944),
    .op (.shr 7 7 1), .op (.load 7 7 3), .op (.testImm 7 1), .br .beq 581, .op (.objRef 1 7 0), .op (.cmpImm 1 0), .br .beq 581, .tls (.setMv 1),
    .fr (.pop 0), .tls (.setNargs 2), .call 3590, .op (.mov 4 16), .fr (.pop 6), .fr (.pop 5), .fr (.slotRef 5 0), .op (.cmp 4 5), .br .bne 424,
    .fr (.slotRef 4 8), .tls (.setMv 1), .br .br 468, .skip false, .fr (.slotRef 4 6), .br (.bnull 4) 438, .op (.objTag 5 4), .op (.cmpImm 5 2),
    .br .bne 446, .op (.cdr 4 4), .fr (.slotSet 6 4), .yield, .fr (.slotRef 4 6), .br (.bnnull 4) 342, .op (.mov 4 19), .tls (.setMv 1), .br .br 468,
    .op (.mov 4 19), .fr (.slotSet 6 4), .yield, .fr (.slotRef 4 6), .br (.bnnull 4) 342, .op (.mov 4 19), .tls (.setMv 1), .br .br 468, .fr (.push 5),
    .fr (.push 4), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 592, .op (.objRef 1 6 0), .op (.cmpImm 1 0),
    .br .beq 592, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3590, .op (.mov 4 16), .fr (.pop 5), .fr (.slotSet 6 4), .yield,
    .fr (.slotRef 4 6), .br (.bnnull 4) 342, .op (.mov 4 19), .tls (.setMv 1), .tls (.setMv 1), .op (.mov 16 4), .skip false, .skip false, .br .br 477,
    .fr (.slotRef 0 0), .fr (.slotRef 1 1), .tls (.setNargs 2), .call 292, .skip false, .skip false, .skip false, .skip true, .ret, .fr (.push 5),
    .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3), .call 9421, .op (.mov 1 16), .fr (.pop 5), .br .br 52,
    .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3), .call 9421, .op (.mov 1 16), .fr (.pop 5),
    .br .br 86, .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3), .call 9421, .op (.mov 1 16),
    .fr (.pop 5), .br .br 114, .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3), .call 9421,
    .op (.mov 1 16), .fr (.pop 5), .br .br 146, .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3),
    .call 9421, .op (.mov 1 16), .fr (.pop 5), .br .br 174, .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090),
    .tls (.setNargs 3), .call 9421, .op (.mov 1 16), .fr (.pop 5), .br .br 205, .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098),
    .op (.li 2 188207090), .tls (.setNargs 3), .call 9421, .op (.mov 1 16), .fr (.pop 5), .br .br 241, .fr (.push 5), .op (.li 0 0),
    .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3), .call 9421, .op (.mov 1 16), .fr (.pop 5), .br .br 284, .op (.mov 0 2),
    .op (.mov 1 5), .tls (.setNargs 2), .call 2979, .op (.mov 2 16), .br .br 317, .fr (.push 5), .fr (.push 6), .op (.mov 0 5), .op (.mov 1 6),
    .tls (.setNargs 2), .call 3588, .op (.mov 4 16), .fr (.pop 6), .fr (.pop 5), .br .br 335, .fr (.push 5), .fr (.push 6), .op (.li 0 0),
    .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3), .call 9421, .op (.mov 1 16), .fr (.pop 6), .fr (.pop 5), .br .br 375,
    .fr (.push 5), .fr (.push 6), .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3), .call 9421, .op (.mov 1 16),
    .fr (.pop 6), .fr (.pop 5), .br .br 412, .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3), .call 9421,
    .op (.mov 1 16), .fr (.pop 5), .br .br 457]⟩

/-- `%HT-HASH` -/
def htHash : Nat := 194
def htHashF : Fn := ⟨16, [
    .fr (.enter 3), .tls (.getNargs 4), .op (.cmpImm 4 6), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 581303314),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .fr (.slotSet 1 1), .fr (.slotSet 2 2),
    .skip false, .fr (.slotSet 3 0), .fr (.slotSet 4 1), .op (.mov 4 2), .fr (.slotSet 5 2), .skip false, .skip false, .fr (.slotRef 5 3),
    .fr (.slotSet 7 5), .fr (.slotRef 5 4), .fr (.slotSet 8 5), .fr (.slotRef 5 5), .fr (.slotSet 9 5), .fr (.slotRef 16 8), .br (.bnull 16) 54,
    .fr (.slotRef 16 8), .op (.li 5 3735883785), .op (.cmp 16 5), .br .beq 54, .fr (.slotRef 16 8), .fr (.push 16), .var .none (.li 5 33066217),
    .fr (.pop 16), .op (.cmp 16 5), .br .bne 54, .fr (.slotRef 0 7), .op (.li 1 0), .tls (.setNargs 2), .call 196, .fr (.push 16), .fr (.slotRef 5 9),
    .fr (.pop 16), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 895, .op (.band 16 16 5), .br .br 891, .fr (.slotRef 16 7), .op (.testImm 16 1),
    .br .bne 131, .skip false, .fr (.slotRef 5 7), .op (.testImm 5 1), .br .bne 900, .op (.cmpImm 5 0), .br .bge 83, .skip false, .fr (.slotRef 6 7),
    .fr (.slotSet 11 6), .op (.testImm 6 1), .br .bne 77, .op (.li 5 0), .fr (.push 5), .fr (.pop 5), .op (.bor 7 5 6), .op (.testImm 7 1),
    .br .bne 908, .chk .sub 5 5 6, .skip false, .br .br 84, .fr (.slotRef 0 11), .tls (.setNargs 1), .call 2879, .op (.mov 5 16), .skip false,
    .br .br 84, .fr (.slotRef 5 7), .fr (.slotSet 10 5), .fr (.push 5), .op (.testImm 5 1), .br .beq 94, .op (.mov 0 5),
    .op (.li 1 18446744073709551600), .tls (.setNargs 2), .call 1955, .op (.mov 5 16), .br .br 98, .op (.sar 5 5 8), .op (.li 7 2), .op (.neg 7 7),
    .op (.band 5 5 7), .fr (.pop 16), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 915, .op (.bxor 16 16 5), .fr (.push 16), .fr (.slotRef 5 10),
    .op (.testImm 5 1), .br .beq 113, .op (.mov 0 5), .op (.li 1 18446744073709551584), .tls (.setNargs 2), .call 1955, .op (.mov 5 16), .br .br 117,
    .op (.sar 5 5 16), .op (.li 7 2), .op (.neg 7 7), .op (.band 5 5 7), .fr (.pop 16), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 920,
    .op (.bxor 16 16 5), .fr (.push 16), .fr (.slotRef 5 9), .fr (.pop 16), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 925, .op (.band 16 16 5),
    .skip false, .br .br 891, .fr (.slotRef 16 8), .br (.bnull 16) 388, .skip false, .fr (.slotRef 5 7), .fr (.slotSet 10 5), .op (.consp 16 5),
    .br (.bnull 16) 142, .op (.mov 16 19), .skip false, .br (.bnull 16) 388, .br .br 286, .fr (.slotRef 16 10), .op (.objTag 5 16), .op (.cmpImm 5 18),
    .br .bne 153, .op (.objSubtag 5 16), .op (.cmpImm 5 98), .br .bne 153, .op (.li 16 3735883785), .skip false, .br (.bnull 16) 388, .br .br 286,
    .fr (.slotRef 16 10), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 167, .op (.objSubtag 5 16), .op (.cmpImm 5 38), .br .beq 161, .br .br 167,
    .op (.li 16 3735883785), .br (.bnull 16) 167, .op (.li 16 3735883785), .skip false, .br (.bnull 16) 388, .br .br 286, .fr (.slotRef 16 10),
    .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 181, .op (.objSubtag 5 16), .op (.cmpImm 5 42), .br .beq 175, .br .br 181, .op (.li 16 3735883785),
    .br (.bnull 16) 181, .op (.li 16 3735883785), .skip false, .br (.bnull 16) 388, .br .br 286, .fr (.slotRef 16 10), .op (.objTag 5 16),
    .op (.cmpImm 5 18), .br .bne 283, .op (.objSubtag 5 16), .op (.cmpImm 5 98), .br .beq 208, .op (.cmpImm 5 38), .br .beq 208, .op (.cmpImm 5 42),
    .br .beq 208, .op (.cmpImm 5 104), .br .bne 283, .op (.objRef 16 16 6), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 283, .op (.objSubtag 5 16),
    .op (.cmpImm 5 98), .br .beq 208, .op (.cmpImm 5 38), .br .beq 208, .op (.cmpImm 5 42), .br .beq 208, .op (.cmpImm 5 104), .br .beq 194,
    .br .br 283, .op (.li 16 3735883785), .br (.bnull 16) 283, .skip false, .fr (.slotRef 6 10), .fr (.slotSet 11 6), .op (.li 6 0),
    .fr (.slotSet 12 6), .skip false, .fr (.slotRef 7 11), .op (.objSubtag 6 7), .fr (.slotSet 13 6), .op (.cmpImm 6 34), .br .beq 223,
    .op (.cmpImm 6 38), .br .bne 232, .fr (.slotRef 6 11), .fr (.slotRef 7 12), .op (.cmpImm 7 0), .br .blt 931, .op (.arrayLen 8 6), .op (.cmp 7 8),
    .br .bge 931, .op (.u8ref 16 6 7), .br .br 270, .fr (.slotRef 16 13), .op (.cmpImm 16 42), .br .bne 242, .fr (.push 5), .fr (.slotRef 0 11),
    .fr (.slotRef 1 12), .tls (.setNargs 2), .call 50, .fr (.pop 5), .br .br 270, .fr (.slotRef 16 13), .op (.cmpImm 16 46), .br .bne 252,
    .fr (.push 5), .fr (.slotRef 0 11), .fr (.slotRef 1 12), .tls (.setNargs 2), .call 50, .fr (.pop 5), .br .br 270, .fr (.slotRef 16 13),
    .op (.cmpImm 16 48), .br .bne 262, .fr (.push 5), .fr (.slotRef 0 11), .fr (.slotRef 1 12), .tls (.setNargs 2), .call 58, .fr (.pop 5), .br .br 270,
    .fr (.slotRef 6 11), .fr (.slotRef 7 12), .op (.cmpImm 7 0), .br .blt 942, .op (.arrayLen 8 6), .op (.cmp 7 8), .br .bge 942, .op (.aref 16 6 7),
    .skip false, .skip false, .op (.li 5 2), .op (.cmp 16 5), .br .beq 279, .op (.mov 16 19), .skip false, .br (.bnull 16) 388, .br .br 286,
    .op (.li 16 3735883785), .skip false, .br (.bnull 16) 388, .br .br 286, .op (.mov 16 19), .skip false, .br (.bnull 16) 388, .fr (.slotRef 16 7),
    .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 322, .op (.objSubtag 5 16), .op (.cmpImm 5 98), .br .beq 313, .op (.cmpImm 5 38), .br .beq 313,
    .op (.cmpImm 5 42), .br .beq 313, .op (.cmpImm 5 104), .br .bne 322, .op (.objRef 16 16 6), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 322,
    .op (.objSubtag 5 16), .op (.cmpImm 5 98), .br .beq 313, .op (.cmpImm 5 38), .br .beq 313, .op (.cmpImm 5 42), .br .beq 313, .op (.cmpImm 5 104),
    .br .beq 299, .br .br 322, .op (.li 16 3735883785), .br (.bnull 16) 322, .fr (.slotRef 16 7), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 388,
    .op (.objSubtag 5 16), .op (.cmpImm 5 104), .br .bne 388, .skip false, .fr (.slotRef 0 7), .tls (.setNargs 1), .call 2656, .op (.mov 5 16),
    .fr (.slotSet 10 5), .op (.mov 16 5), .op (.objTag 5 5), .op (.cmpImm 5 18), .br .bne 354, .op (.objSubtag 5 16), .op (.cmpImm 5 98), .br .beq 357,
    .op (.cmpImm 5 38), .br .beq 357, .op (.cmpImm 5 42), .br .beq 357, .op (.cmpImm 5 104), .br .bne 354, .op (.objRef 16 16 6), .op (.objTag 5 16),
    .op (.cmpImm 5 18), .br .bne 354, .op (.objSubtag 5 16), .op (.cmpImm 5 98), .br .beq 357, .op (.cmpImm 5 38), .br .beq 357, .op (.cmpImm 5 42),
    .br .beq 357, .op (.cmpImm 5 104), .br .beq 341, .op (.li 16 18446744072861067614), .skip false, .br .br 891, .op (.li 16 3735883785),
    .br (.bnull 16) 385, .fr (.slotRef 16 10), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 369, .op (.objSubtag 5 16), .op (.cmpImm 5 104),
    .br .bne 369, .op (.li 16 18446744072861067614), .skip false, .br .br 891, .skip false, .fr (.slotRef 5 10), .fr (.slotSet 11 5),
    .op (.li 5 3735883785), .fr (.slotSet 12 5), .fr (.slotRef 5 9), .fr (.slotSet 13 5), .fr (.slotRef 16 11), .fr (.slotSet 3 16),
    .fr (.slotRef 16 12), .fr (.slotSet 4 16), .fr (.slotSet 5 5), .op (.mov 16 19), .skip false, .yield, .br .br 23, .op (.li 16 18446744072861067614),
    .skip false, .br .br 891, .skip false, .fr (.slotRef 5 7), .fr (.slotSet 10 5), .op (.consp 16 5), .br (.bnull 16) 402, .op (.mov 16 19),
    .skip false, .br (.bnull 16) 754, .fr (.slotRef 16 8), .br (.bnull 16) 752, .op (.li 16 124), .op (.cmpImm 16 64), .br .ble 587, .br .br 576,
    .fr (.slotRef 16 10), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 418, .op (.objSubtag 5 16), .op (.cmpImm 5 98), .br .bne 418,
    .op (.li 16 3735883785), .skip false, .br (.bnull 16) 754, .fr (.slotRef 16 8), .br (.bnull 16) 752, .op (.li 16 124), .op (.cmpImm 16 64),
    .br .ble 587, .br .br 576, .fr (.slotRef 16 10), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 437, .op (.objSubtag 5 16), .op (.cmpImm 5 38),
    .br .beq 426, .br .br 437, .op (.li 16 3735883785), .br (.bnull 16) 437, .op (.li 16 3735883785), .skip false, .br (.bnull 16) 754,
    .fr (.slotRef 16 8), .br (.bnull 16) 752, .op (.li 16 124), .op (.cmpImm 16 64), .br .ble 587, .br .br 576, .fr (.slotRef 16 10),
    .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 456, .op (.objSubtag 5 16), .op (.cmpImm 5 42), .br .beq 445, .br .br 456, .op (.li 16 3735883785),
    .br (.bnull 16) 456, .op (.li 16 3735883785), .skip false, .br (.bnull 16) 754, .fr (.slotRef 16 8), .br (.bnull 16) 752, .op (.li 16 124),
    .op (.cmpImm 16 64), .br .ble 587, .br .br 576, .fr (.slotRef 16 10), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 568, .op (.objSubtag 5 16),
    .op (.cmpImm 5 98), .br .beq 483, .op (.cmpImm 5 38), .br .beq 483, .op (.cmpImm 5 42), .br .beq 483, .op (.cmpImm 5 104), .br .bne 568,
    .op (.objRef 16 16 6), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 568, .op (.objSubtag 5 16), .op (.cmpImm 5 98), .br .beq 483,
    .op (.cmpImm 5 38), .br .beq 483, .op (.cmpImm 5 42), .br .beq 483, .op (.cmpImm 5 104), .br .beq 469, .br .br 568, .op (.li 16 3735883785),
    .br (.bnull 16) 568, .skip false, .fr (.slotRef 6 10), .fr (.slotSet 11 6), .op (.li 6 0), .fr (.slotSet 12 6), .skip false, .fr (.slotRef 7 11),
    .op (.objSubtag 6 7), .fr (.slotSet 13 6), .op (.cmpImm 6 34), .br .beq 498, .op (.cmpImm 6 38), .br .bne 507, .fr (.slotRef 6 11),
    .fr (.slotRef 7 12), .op (.cmpImm 7 0), .br .blt 953, .op (.arrayLen 8 6), .op (.cmp 7 8), .br .bge 953, .op (.u8ref 16 6 7), .br .br 545,
    .fr (.slotRef 16 13), .op (.cmpImm 16 42), .br .bne 517, .fr (.push 5), .fr (.slotRef 0 11), .fr (.slotRef 1 12), .tls (.setNargs 2), .call 50,
    .fr (.pop 5), .br .br 545, .fr (.slotRef 16 13), .op (.cmpImm 16 46), .br .bne 527, .fr (.push 5), .fr (.slotRef 0 11), .fr (.slotRef 1 12),
    .tls (.setNargs 2), .call 50, .fr (.pop 5), .br .br 545, .fr (.slotRef 16 13), .op (.cmpImm 16 48), .br .bne 537, .fr (.push 5),
    .fr (.slotRef 0 11), .fr (.slotRef 1 12), .tls (.setNargs 2), .call 58, .fr (.pop 5), .br .br 545, .fr (.slotRef 6 11), .fr (.slotRef 7 12),
    .op (.cmpImm 7 0), .br .blt 964, .op (.arrayLen 8 6), .op (.cmp 7 8), .br .bge 964, .op (.aref 16 6 7), .skip false, .skip false, .op (.li 5 2),
    .op (.cmp 16 5), .br .beq 559, .op (.mov 16 19), .skip false, .br (.bnull 16) 754, .fr (.slotRef 16 8), .br (.bnull 16) 752, .op (.li 16 124),
    .op (.cmpImm 16 64), .br .ble 587, .br .br 576, .op (.li 16 3735883785), .skip false, .br (.bnull 16) 754, .fr (.slotRef 16 8), .br (.bnull 16) 752,
    .op (.li 16 124), .op (.cmpImm 16 64), .br .ble 587, .br .br 576, .op (.mov 16 19), .skip false, .br (.bnull 16) 754, .fr (.slotRef 16 8),
    .br (.bnull 16) 752, .op (.li 16 124), .op (.cmpImm 16 64), .br .ble 587, .fr (.slotRef 0 7), .tls (.setNargs 1), .call 193, .fr (.push 16),
    .fr (.slotRef 5 9), .fr (.pop 16), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 975, .op (.band 16 16 5), .br .br 891, .skip false,
    .op (.li 5 2324794), .fr (.slotSet 10 5), .skip false, .fr (.slotRef 6 7), .fr (.slotSet 13 6), .op (.consp 5 6), .br (.bnull 5) 610, .fr (.push 6),
    .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 980, .op (.objRef 1 6 14), .op (.cmpImm 1 0), .br .beq 980,
    .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3590, .op (.mov 5 16), .br .br 624, .fr (.slotRef 5 13), .op (.objTag 6 5),
    .op (.cmpImm 6 18), .br .bne 622, .op (.objSubtag 6 5), .op (.cmpImm 6 104), .br .bne 622, .op (.mov 0 5), .tls (.setNargs 1), .call 2619,
    .op (.mov 5 16), .br .br 624, .fr (.slotRef 5 13), .op (.arrayLen 5 5), .skip false, .fr (.slotSet 11 5), .op (.li 5 0), .fr (.slotSet 12 5),
    .fr (.slotRef 16 12), .fr (.slotRef 5 11), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 989, .op (.cmp 16 5), .br .blt 637, .tls (.setMv 1),
    .br .br 742, .fr (.slotRef 16 10), .op (.testImm 16 1), .br .beq 645, .op (.mov 0 16), .op (.li 1 10), .tls (.setNargs 2), .call 1955, .br .br 655,
    .op (.mov 6 16), .op (.shl 16 16 5), .op (.mov 5 16), .op (.sar 5 5 5), .op (.cmp 5 6), .br .beq 655, .op (.mov 0 6), .op (.li 1 10),
    .tls (.setNargs 2), .call 1955, .fr (.push 16), .fr (.slotRef 5 10), .fr (.pop 16), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 996,
    .chk .sub 16 16 5, .fr (.push 16), .skip false, .fr (.slotRef 6 7), .fr (.slotSet 13 6), .fr (.slotRef 6 12), .fr (.slotSet 14 6), .skip false,
    .fr (.slotRef 7 13), .op (.objSubtag 6 7), .fr (.slotSet 15 6), .op (.cmpImm 6 34), .br .beq 676, .op (.cmpImm 6 38), .br .bne 685,
    .fr (.slotRef 6 13), .fr (.slotRef 7 14), .op (.cmpImm 7 0), .br .blt 1001, .op (.arrayLen 5 6), .op (.cmp 7 5), .br .bge 1001, .op (.u8ref 5 6 7),
    .br .br 720, .fr (.slotRef 5 15), .op (.cmpImm 5 42), .br .bne 694, .fr (.slotRef 0 13), .fr (.slotRef 1 14), .tls (.setNargs 2), .call 50,
    .op (.mov 5 16), .br .br 720, .fr (.slotRef 5 15), .op (.cmpImm 5 46), .br .bne 703, .fr (.slotRef 0 13), .fr (.slotRef 1 14), .tls (.setNargs 2),
    .call 50, .op (.mov 5 16), .br .br 720, .fr (.slotRef 5 15), .op (.cmpImm 5 48), .br .bne 712, .fr (.slotRef 0 13), .fr (.slotRef 1 14),
    .tls (.setNargs 2), .call 58, .op (.mov 5 16), .br .br 720, .fr (.slotRef 6 13), .fr (.slotRef 7 14), .op (.cmpImm 7 0), .br .blt 1011,
    .op (.arrayLen 5 6), .op (.cmp 7 5), .br .bge 1011, .op (.aref 5 6 7), .skip false, .skip false, .fr (.pop 16), .op (.bor 6 16 5),
    .op (.testImm 6 1), .br .bne 1021, .chk .add 16 16 5, .op (.li 5 8388606), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 1026,
    .op (.band 16 16 5), .fr (.slotSet 10 16), .fr (.slotRef 16 12), .op (.li 5 2), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 1031,
    .chk .add 16 16 5, .fr (.slotSet 12 16), .yield, .br .br 628, .fr (.slotRef 16 10), .fr (.push 16), .fr (.slotRef 5 9), .fr (.pop 16),
    .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 1038, .op (.band 16 16 5), .skip false, .br .br 891, .op (.li 16 18446744072861067614), .br .br 891,
    .fr (.slotRef 16 7), .op (.li 5 255), .op (.band 16 16 5), .op (.li 5 5), .op (.bxor 16 16 5), .op (.test 16 16), .br .bne 771, .fr (.slotRef 16 7),
    .op (.sar 16 16 7), .fr (.push 16), .fr (.slotRef 5 9), .fr (.pop 16), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 1044, .op (.band 16 16 5),
    .br .br 891, .fr (.slotRef 16 7), .br (.bnnull 16) 775, .op (.li 16 34), .br .br 891, .fr (.slotRef 16 7), .op (.li 5 3735883785), .op (.cmp 16 5),
    .br .bne 781, .op (.li 16 38), .br .br 891, .fr (.slotRef 0 7), .tls (.setNargs 1), .call 3220, .br (.bnull 16) 796, .fr (.slotRef 0 7),
    .tls (.setNargs 1), .call 3224, .fr (.push 16), .fr (.slotRef 5 9), .fr (.pop 16), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 1049,
    .op (.band 16 16 5), .br .br 891, .fr (.slotRef 0 7), .tls (.setNargs 1), .call 3221, .br (.bnull 16) 811, .fr (.slotRef 0 7), .tls (.setNargs 1),
    .call 3222, .fr (.push 16), .fr (.slotRef 5 9), .fr (.pop 16), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 1054, .op (.band 16 16 5),
    .br .br 891, .fr (.slotRef 16 7), .br (.bnull 16) 824, .op (.objTag 5 16), .op (.cmpImm 5 2), .br .bne 824, .fr (.slotRef 16 8),
    .br (.bnull 16) 865, .fr (.slotRef 16 7), .br (.bnull 16) 865, .op (.objTag 5 16), .op (.cmpImm 5 2), .br .bne 865, .br .br 853, .fr (.slotRef 5 7),
    .op (.objSubtag 16 5), .op (.testImm 16 1), .br .bne 1059, .op (.cmpImm 16 166), .br .bne 846, .fr (.slotRef 5 7), .op (.li 6 0), .op (.cmpImm 6 0),
    .br .blt 1065, .op (.arrayLen 7 5), .op (.cmp 6 7), .br .bge 1065, .op (.objRef 16 5 0), .fr (.push 16), .fr (.slotRef 5 9), .fr (.pop 16),
    .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 1074, .op (.band 16 16 5), .br .br 891, .fr (.slotRef 16 8), .br (.bnull 16) 865,
    .fr (.slotRef 16 7), .br (.bnull 16) 865, .op (.objTag 5 16), .op (.cmpImm 5 2), .br .bne 865, .fr (.slotRef 0 7), .op (.li 1 0),
    .tls (.setNargs 2), .call 202, .fr (.push 16), .fr (.slotRef 5 9), .fr (.pop 16), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 1079,
    .op (.band 16 16 5), .br .br 891, .fr (.slotRef 16 8), .br (.bnull 16) 890, .fr (.slotRef 0 7), .tls (.setNargs 1), .call 1120, .br (.bnull 16) 890,
    .skip false, .fr (.slotRef 0 7), .tls (.setNargs 1), .call 1140, .op (.mov 5 16), .fr (.slotSet 10 5), .fr (.slotRef 5 8), .fr (.slotSet 11 5),
    .fr (.slotRef 5 9), .fr (.slotSet 12 5), .fr (.slotRef 16 10), .fr (.slotSet 3 16), .fr (.slotRef 16 11), .fr (.slotSet 4 16), .fr (.slotSet 5 5),
    .op (.mov 16 19), .skip false, .yield, .br .br 23, .op (.li 16 18446744072861067614), .skip false, .skip false, .skip true, .ret, .op (.mov 0 16),
    .op (.mov 1 5), .tls (.setNargs 2), .call 2982, .br .br 891, .op (.mov 0 5), .op (.li 1 0), .fr (.push 5), .tls (.setNargs 2), .call 3002,
    .fr (.pop 5), .br (.bnull 16) 83, .br .br 63, .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 2979, .op (.mov 5 16), .skip false,
    .br .br 84, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 2984, .br .br 103, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2),
    .call 2984, .br .br 122, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 2982, .skip false, .br .br 891, .fr (.push 5), .fr (.push 6),
    .fr (.push 7), .op (.mov 0 6), .op (.mov 1 7), .tls (.setNargs 2), .call 3588, .fr (.pop 7), .fr (.pop 6), .fr (.pop 5), .br .br 270, .fr (.push 5),
    .fr (.push 6), .fr (.push 7), .op (.mov 0 6), .op (.mov 1 7), .tls (.setNargs 2), .call 3588, .fr (.pop 7), .fr (.pop 6), .fr (.pop 5), .br .br 270,
    .fr (.push 5), .fr (.push 6), .fr (.push 7), .op (.mov 0 6), .op (.mov 1 7), .tls (.setNargs 2), .call 3588, .fr (.pop 7), .fr (.pop 6),
    .fr (.pop 5), .br .br 545, .fr (.push 5), .fr (.push 6), .fr (.push 7), .op (.mov 0 6), .op (.mov 1 7), .tls (.setNargs 2), .call 3588,
    .fr (.pop 7), .fr (.pop 6), .fr (.pop 5), .br .br 545, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 2982, .br .br 891, .fr (.push 5),
    .op (.li 0 28), .op (.li 1 21176252), .op (.li 2 188207090), .tls (.setNargs 3), .call 9421, .op (.mov 1 16), .fr (.pop 5), .br .br 605,
    .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3005, .br (.bnull 16) 637, .tls (.setMv 1), .br .br 742, .op (.mov 0 16), .op (.mov 1 5),
    .tls (.setNargs 2), .call 2979, .br .br 662, .fr (.push 6), .fr (.push 7), .op (.mov 0 6), .op (.mov 1 7), .tls (.setNargs 2), .call 3588,
    .op (.mov 5 16), .fr (.pop 7), .fr (.pop 6), .br .br 720, .fr (.push 6), .fr (.push 7), .op (.mov 0 6), .op (.mov 1 7), .tls (.setNargs 2),
    .call 3588, .op (.mov 5 16), .fr (.pop 7), .fr (.pop 6), .br .br 720, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 2975, .br .br 727,
    .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 2982, .br .br 732, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 2975,
    .fr (.slotSet 12 16), .yield, .br .br 628, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 2982, .skip false, .br .br 891,
    .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 2982, .br .br 891, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 2982,
    .br .br 891, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 2982, .br .br 891, .op (.mov 0 16), .op (.li 1 166), .tls (.setNargs 2),
    .call 3006, .br (.bnull 16) 846, .br .br 830, .fr (.push 5), .fr (.push 6), .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3588,
    .fr (.pop 6), .fr (.pop 5), .br .br 838, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 2982, .br .br 891, .op (.mov 0 16),
    .op (.mov 1 5), .tls (.setNargs 2), .call 2982, .br .br 891]⟩

/-- `%GC-REGION-CELL` -/
def regionCell : Nat := 346
def regionCellF : Fn := ⟨0, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 277492624),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .op (.li 16 536879088), .op (.shr 16 16 1), .op (.load 16 16 2),
    .op (.shl 16 16 1), .op (.testImm 16 1), .br .bne 38, .op (.cmpImm 16 0), .br .bne 24, .op (.li 16 536878608), .br .br 35, .tls (.cpuRef 16 16),
    .op (.li 4 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 45, .chk .mul 16 16 4, .op (.li 4 536878608), .op (.bor 5 16 4), .op (.testImm 5 1),
    .br .bne 50, .chk .add 16 16 4, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3006,
    .br (.bnull 16) 24, .op (.li 16 536878608), .br .br 35, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 2977, .br .br 30,
    .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 2975, .br .br 35]⟩

/-- `%THR-PAGE` -/
def thrPage : Nat := 4316
def thrPageF : Fn := ⟨8, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 251345700),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .skip false, .tls (.setNargs 0), .call 4314, .op (.mov 0 16),
    .tls (.setNargs 1), .call 398, .op (.mov 4 16), .fr (.slotSet 0 4), .fr (.slotRef 16 0), .op (.testImm 16 1), .br .bne 100, .op (.cmpImm 16 0),
    .br .ble 29, .fr (.slotRef 16 0), .br .br 96, .tls (.setNargs 0), .call 4315, .op (.mov 0 16), .tls (.setNargs 1), .call 4197, .skip false,
    .tls (.setNargs 0), .call 4314, .op (.mov 0 16), .tls (.setNargs 1), .call 398, .op (.mov 4 16), .fr (.slotSet 1 4), .fr (.slotRef 16 1),
    .op (.testImm 16 1), .br .bne 107, .op (.cmpImm 16 0), .br .ble 54, .tls (.setNargs 0), .call 4315, .op (.mov 0 16), .tls (.setNargs 1), .call 4198,
    .fr (.slotRef 16 1), .br .br 95, .skip false, .op (.li 0 2260992), .sys .mapS, .op (.mov 4 0), .fr (.slotSet 2 4), .fr (.slotRef 16 2),
    .op (.testImm 16 1), .br .bne 113, .op (.cmpImm 16 8192), .br .bge 71, .tls (.setNargs 0), .call 4315, .op (.mov 0 16), .tls (.setNargs 1),
    .call 4198, .op (.li 16 0), .br .br 94, .fr (.slotRef 4 2), .fr (.push 4), .fr (.slotRef 1 2), .op (.li 4 16384), .op (.bor 5 1 4),
    .op (.testImm 5 1), .br .bne 119, .chk .add 1 1 4, .fr (.pop 0), .tls (.setNargs 2), .call 4139, .tls (.setNargs 0), .call 4314, .op (.mov 0 16),
    .fr (.slotRef 1 2), .tls (.setNargs 2), .call 399, .tls (.setNargs 0), .call 4315, .op (.mov 0 16), .tls (.setNargs 1), .call 4198,
    .fr (.slotRef 16 2), .skip false, .skip false, .skip false, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2),
    .call 3003, .br (.bnull 16) 29, .fr (.slotRef 16 0), .br .br 96, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3003, .br (.bnull 16) 54,
    .br .br 47, .op (.mov 0 16), .op (.li 1 8192), .tls (.setNargs 2), .call 3002, .br (.bnull 16) 71, .br .br 64, .op (.mov 0 1), .op (.mov 1 4),
    .tls (.setNargs 2), .call 2975, .op (.mov 1 16), .br .br 79]⟩

/-- `%THR-PAGE-SLOT` -/
def thrPageSlot : Nat := 4314
def thrPageSlotF : Fn := ⟨0, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 200459622),
    .fr (.pop 1), .tls (.setNargs 2), .call 3602, .op (.mov 16 19), .skip true, .ret, .op (.li 16 536877904), .tls (.setMv 1), .skip true, .ret]⟩

/-- All of them. -/
def all : List (Nat × Fn) := [(region0, region0F), (region, regionF), (read64, read64F), (write64, write64F), (metaScale, metaScaleF), (metaWrite, metaWriteF), (thrTable, thrTableF), (thrRec, thrRecF), (coMax, coMaxF), (coGet, coGetF), (coSet, coSetF), (coSaveArea, coSaveAreaF), (coScanEntry, coScanEntryF), (coStackTop, coStackTopF), (coState, coStateF), (coWindow, coWindowF), (coDelta, coDeltaF), (coStarted, coStartedF), (onMain, onMainF), (coParked, coParkedF), (coRunning, coRunningF), (coEnter, coEnterF), (coTransfer, coTransferF), (gvRefFill, gvRefFillF), (dynbAddr, dynbAddrF), (gvSetC, gvSetCF), (gvSet, gvSetF), (gvMemoCell, gvMemoCellF), (gvCell, gvCellF), (htHash, htHashF), (regionCell, regionCellF), (thrPage, thrPageF), (thrPageSlot, thrPageSlotF)]

end Mvmproof.Co
