import Mvmproof.Program

/-! Made by `tools/fnlit.py` from a dump of the image; `imgcheck` compares it with the image. -/
namespace Mvmproof.Co
set_option maxRecDepth 4000

/-- `%GC-REGION-0` -/
def region0 : Nat := 367
def region0F : Fn := ⟨0, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 43275308),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .op (.li 16 536871040), .tls (.setMv 1), .skip true, .ret]⟩

/-- `%GC-REGION` -/
def region : Nat := 365
def regionF : Fn := ⟨8, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 620406294),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .skip false, .tls (.setNargs 0), .call 364, .op (.mov 4 16),
    .fr (.slotSet 0 4), .skip false, .op (.shr 4 4 1), .op (.load 4 4 2), .op (.shl 4 4 1), .fr (.slotSet 1 4), .fr (.slotRef 4 0), .op (.li 5 8),
    .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 71, .chk .add 4 4 5, .op (.shr 4 4 1), .op (.load 4 4 2), .op (.shl 4 4 1), .fr (.slotSet 2 4),
    .op (.mov 16 4), .op (.testImm 4 1), .br .bne 77, .op (.cmpImm 4 0), .br .bne 48, .fr (.slotRef 16 1), .op (.testImm 16 1), .br .bne 83,
    .op (.cmpImm 16 0), .br .bne 46, .op (.li 16 536871040), .br .br 66, .fr (.slotRef 16 1), .br .br 66, .fr (.slotRef 16 2), .op (.li 4 131072),
    .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 90, .chk .mul 16 16 4, .op (.li 4 131072), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 95,
    .chk .mul 16 16 4, .fr (.push 16), .fr (.slotRef 4 1), .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 100, .chk .add 16 16 4,
    .skip false, .skip false, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .op (.mov 4 16),
    .br .br 30, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3248, .br (.bnull 16) 48, .br .br 39, .op (.mov 0 16), .op (.li 1 0),
    .tls (.setNargs 2), .call 3248, .br (.bnull 16) 46, .op (.li 16 536871040), .br .br 66, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2),
    .call 3219, .br .br 54, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3219, .br .br 59, .op (.mov 0 16), .op (.mov 1 4),
    .tls (.setNargs 2), .call 3217, .br .br 66]⟩

/-- `%GC-READ64` -/
def read64 : Nat := 416
def read64F : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 328713846),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .skip false, .op (.shr 4 0 1),
    .op (.load 4 4 2), .op (.shl 4 4 1), .fr (.slotSet 1 4), .fr (.slotRef 4 0), .op (.li 5 8), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 59,
    .chk .add 4 4 5, .op (.shr 4 4 1), .op (.load 4 4 2), .op (.shl 4 4 1), .fr (.slotSet 2 4), .op (.mov 16 4), .op (.testImm 4 1), .br .bne 65,
    .op (.cmpImm 4 0), .br .bne 37, .fr (.slotRef 16 1), .br .br 55, .fr (.slotRef 16 2), .op (.li 4 131072), .op (.bor 5 16 4), .op (.testImm 5 1),
    .br .bne 72, .chk .mul 16 16 4, .op (.li 4 131072), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 77, .chk .mul 16 16 4, .fr (.push 16),
    .fr (.slotRef 4 1), .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 82, .chk .add 16 16 4, .skip false, .tls (.setMv 1), .skip true,
    .ret, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .br .br 26, .op (.mov 0 16), .op (.li 1 0),
    .tls (.setNargs 2), .call 3248, .br (.bnull 16) 37, .fr (.slotRef 16 1), .br .br 55, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2),
    .call 3219, .br .br 43, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3219, .br .br 48, .op (.mov 0 16), .op (.mov 1 4),
    .tls (.setNargs 2), .call 3217, .br .br 55]⟩

/-- `%GC-WRITE64` -/
def write64 : Nat := 417
def write64F : Fn := ⟨8, [
    .fr (.enter 2), .tls (.getNargs 4), .op (.cmpImm 4 4), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 224614520),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .fr (.slotSet 1 1), .skip false,
    .op (.mov 4 1), .op (.testImm 1 1), .br .beq 28, .op (.mov 0 1), .op (.li 1 18446744073709551584), .tls (.setNargs 2), .call 2074, .op (.mov 4 16),
    .op (.testImm 4 1), .br .beq 40, .br .br 34, .op (.sar 4 4 16), .op (.li 6 2), .op (.neg 6 6), .op (.band 4 4 6), .op (.testImm 4 1), .br .beq 40,
    .op (.mov 0 4), .op (.li 1 18446744073709551584), .tls (.setNargs 2), .call 2074, .op (.mov 4 16), .br .br 44, .op (.sar 4 4 16), .op (.li 6 2),
    .op (.neg 6 6), .op (.band 4 4 6), .fr (.slotSet 2 4), .fr (.slotRef 4 1), .fr (.push 4), .fr (.slotRef 5 2), .op (.li 6 131072), .op (.bor 7 5 6),
    .op (.testImm 7 1), .br .bne 87, .chk .mul 5 5 6, .op (.li 6 131072), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 93, .chk .mul 5 5 6,
    .fr (.pop 4), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 99, .chk .sub 4 4 5, .fr (.slotSet 3 4), .fr (.push 4), .fr (.slotRef 4 0),
    .op (.shr 4 4 1), .fr (.pop 16), .op (.sar 16 16 1), .op (.store 4 16 2), .op (.shl 16 16 1), .fr (.slotRef 16 2), .fr (.push 16),
    .fr (.slotRef 4 0), .op (.li 5 8), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 105, .chk .add 4 4 5, .op (.shr 4 4 1), .fr (.pop 16),
    .op (.sar 16 16 1), .op (.store 4 16 2), .op (.shl 16 16 1), .skip false, .skip true, .ret, .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2),
    .call 3219, .op (.mov 5 16), .br .br 53, .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3219, .op (.mov 5 16), .br .br 58,
    .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3221, .op (.mov 4 16), .br .br 63, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2),
    .call 3217, .op (.mov 4 16), .br .br 79]⟩

/-- `%GC-META-SCALE` -/
def metaScale : Nat := 440
def metaScaleF : Fn := ⟨8, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 831767238),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .skip false, .tls (.setNargs 0), .call 365, .op (.mov 4 16),
    .fr (.slotSet 0 4), .skip false, .op (.mov 0 4), .tls (.setNargs 1), .call 416, .op (.mov 4 16), .fr (.slotSet 1 4), .fr (.slotRef 0 0),
    .op (.li 5 32), .op (.bor 6 0 5), .op (.testImm 6 1), .br .bne 71, .chk .add 0 0 5, .tls (.setNargs 1), .call 416, .op (.mov 4 16),
    .fr (.slotSet 2 4), .op (.mov 4 17), .op (.shl 4 4 1), .fr (.slotSet 3 4), .op (.mov 16 4), .fr (.slotRef 4 1), .op (.bor 5 16 4),
    .op (.testImm 5 1), .br .bne 76, .op (.cmp 16 4), .br .bge 47, .op (.li 16 4), .br .br 66, .fr (.slotRef 16 3), .fr (.push 16), .fr (.slotRef 4 1),
    .fr (.push 4), .fr (.slotRef 6 2), .fr (.pop 4), .op (.bor 7 4 6), .op (.testImm 7 1), .br .bne 83, .chk .add 4 4 6, .fr (.pop 16),
    .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 91, .op (.cmp 16 4), .br .blt 65, .op (.li 16 4), .br .br 66, .op (.li 16 2), .skip false,
    .skip false, .tls (.setMv 1), .skip true, .ret, .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .op (.mov 0 16), .br .br 31, .op (.mov 0 16),
    .op (.mov 1 4), .tls (.setNargs 2), .call 3244, .br (.bnull 16) 47, .op (.li 16 4), .br .br 66, .fr (.push 5), .op (.mov 0 4), .op (.mov 1 6),
    .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .fr (.pop 5), .br .br 57, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3247,
    .br (.bnull 16) 65, .op (.li 16 4), .br .br 66]⟩

/-- `%GC-META-WRITE` -/
def metaWrite : Nat := 442
def metaWriteF : Fn := ⟨8, [
    .fr (.enter 3), .tls (.getNargs 4), .op (.cmpImm 4 6), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 1031105452),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .fr (.slotSet 1 1), .fr (.slotSet 2 2),
    .fr (.push 0), .op (.mov 1 2), .op (.testImm 2 1), .br .bne 36, .op (.cmpImm 2 2), .br .bne 25, .fr (.slotRef 1 1), .br .br 31, .fr (.slotRef 1 1),
    .op (.li 4 4), .op (.bor 5 1 4), .op (.testImm 5 1), .br .bne 43, .chk .mul 1 1 4, .fr (.pop 0), .tls (.setNargs 2), .call 417, .skip true, .ret,
    .op (.mov 0 1), .op (.li 1 2), .tls (.setNargs 2), .call 3248, .br (.bnull 16) 25, .fr (.slotRef 1 1), .br .br 31, .op (.mov 0 1), .op (.mov 1 4),
    .tls (.setNargs 2), .call 3219, .op (.mov 1 16), .br .br 31]⟩

/-- `%THR-TABLE` -/
def thrTable : Nat := 4756
def thrTableF : Fn := ⟨8, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 12565566),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .skip false, .tls (.setNargs 0), .call 4606, .op (.mov 4 16),
    .fr (.slotSet 0 4), .skip false, .fr (.slotSet 1 4), .op (.mov 16 4), .op (.li 4 0), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 33,
    .op (.cmp 16 4), .br .beq 41, .op (.mov 16 19), .skip false, .br (.bnull 16) 46, .op (.li 16 0), .br .br 52, .op (.mov 0 16), .op (.mov 1 4),
    .tls (.setNargs 2), .call 3248, .skip false, .br (.bnull 16) 46, .op (.li 16 0), .br .br 52, .op (.li 16 3735883785), .skip false,
    .br (.bnull 16) 46, .op (.li 16 0), .br .br 52, .fr (.slotRef 16 0), .op (.li 4 155648), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 56,
    .chk .add 16 16 4, .skip false, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3217, .br .br 52]⟩

/-- `%THR-REC` -/
def thrRec : Nat := 4765
def thrRecF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 1012203114),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .tls (.setNargs 0), .call 4756,
    .fr (.push 16), .fr (.slotRef 4 0), .op (.li 5 256), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 37, .chk .mul 4 4 5, .op (.li 5 512),
    .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 43, .chk .add 4 4 5, .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 49,
    .chk .add 16 16 4, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3219, .op (.mov 4 16), .br .br 24,
    .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .br .br 29, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2),
    .call 3217, .br .br 34]⟩

/-- `%CO-MAX` -/
def coMax : Nat := 5428
def coMaxF : Fn := ⟨0, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 781226270),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .op (.li 16 128), .tls (.setMv 1), .skip true, .ret]⟩

/-- `%CO-GET` -/
def coGet : Nat := 5432
def coGetF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 325045658),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .op (.li 0 536877936), .op (.shr 0 0 1),
    .op (.load 4 0 2), .op (.cmpImm 4 0), .br .beq 35, .op (.li 0 536877152), .op (.shr 0 0 1), .tls (.load 4 0 3), .op (.cmpImm 4 0), .br .bne 55,
    .op (.li 0 536877760), .op (.shr 0 0 1), .op (.load 4 0 3), .op (.cmpImm 4 0), .br .beq 35, .op (.li 0 537177866), .op (.shr 0 0 1),
    .op (.load 4 0 0), .op (.cmpImm 4 0), .br .bne 55, .op (.li 4 536878912), .op (.shr 4 4 1), .op (.load 4 4 3), .op (.testImm 4 1), .br .beq 55,
    .op (.li 0 866), .op (.aref 0 4 0), .br (.bnull 0) 55, .op (.objTag 4 0), .op (.cmpImm 4 2), .br .bne 55, .op (.car 4 0), .op (.li 5 354152202),
    .op (.cmp 4 5), .br .bne 55, .op (.cdr 0 0), .op (.cmpImm 0 195932341), .br .beq 55, .tls (.setMv 1), .br .br 60, .op (.li 0 354152202),
    .op (.li 1 866), .tls (.setNargs 2), .call 312, .op (.mov 0 16), .fr (.push 0), .fr (.slotRef 4 0), .fr (.pop 0), .op (.bor 5 0 4),
    .op (.testImm 5 1), .br .bne 71, .chk .add 0 0 4, .tls (.setNargs 1), .call 416, .skip true, .ret, .op (.mov 1 4), .tls (.setNargs 2), .call 3217,
    .op (.mov 0 16), .br .br 67]⟩

/-- `%CO-SET` -/
def coSet : Nat := 5433
def coSetF : Fn := ⟨8, [
    .fr (.enter 2), .tls (.getNargs 4), .op (.cmpImm 4 4), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 225819826),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .fr (.slotSet 1 1), .op (.li 0 536877936),
    .op (.shr 0 0 1), .op (.load 4 0 2), .op (.cmpImm 4 0), .br .beq 36, .op (.li 0 536877152), .op (.shr 0 0 1), .tls (.load 4 0 3), .op (.cmpImm 4 0),
    .br .bne 56, .op (.li 0 536877760), .op (.shr 0 0 1), .op (.load 4 0 3), .op (.cmpImm 4 0), .br .beq 36, .op (.li 0 537177866), .op (.shr 0 0 1),
    .op (.load 4 0 0), .op (.cmpImm 4 0), .br .bne 56, .op (.li 4 536878912), .op (.shr 4 4 1), .op (.load 4 4 3), .op (.testImm 4 1), .br .beq 56,
    .op (.li 0 866), .op (.aref 0 4 0), .br (.bnull 0) 56, .op (.objTag 4 0), .op (.cmpImm 4 2), .br .bne 56, .op (.car 4 0), .op (.li 5 354152202),
    .op (.cmp 4 5), .br .bne 56, .op (.cdr 0 0), .op (.cmpImm 0 195932341), .br .beq 56, .tls (.setMv 1), .br .br 61, .op (.li 0 354152202),
    .op (.li 1 866), .tls (.setNargs 2), .call 312, .op (.mov 0 16), .fr (.push 0), .fr (.slotRef 4 0), .fr (.pop 0), .op (.bor 5 0 4),
    .op (.testImm 5 1), .br .bne 73, .chk .add 0 0 4, .fr (.slotRef 1 1), .tls (.setNargs 2), .call 417, .skip true, .ret, .op (.mov 1 4),
    .tls (.setNargs 2), .call 3217, .op (.mov 0 16), .br .br 68]⟩

/-- `%CO-SAVE-AREA` -/
def coSaveArea : Nat := 5434
def coSaveAreaF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 935674400),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .op (.li 16 536877936), .op (.shr 16 16 1),
    .op (.load 4 16 2), .op (.cmpImm 4 0), .br .beq 35, .op (.li 16 536877152), .op (.shr 16 16 1), .tls (.load 4 16 3), .op (.cmpImm 4 0), .br .bne 55,
    .op (.li 16 536877760), .op (.shr 16 16 1), .op (.load 4 16 3), .op (.cmpImm 4 0), .br .beq 35, .op (.li 16 537177866), .op (.shr 16 16 1),
    .op (.load 4 16 0), .op (.cmpImm 4 0), .br .bne 55, .op (.li 4 536878912), .op (.shr 4 4 1), .op (.load 4 4 3), .op (.testImm 4 1), .br .beq 55,
    .op (.li 16 866), .op (.aref 16 4 16), .br (.bnull 16) 55, .op (.objTag 4 16), .op (.cmpImm 4 2), .br .bne 55, .op (.car 4 16),
    .op (.li 5 354152202), .op (.cmp 4 5), .br .bne 55, .op (.cdr 16 16), .op (.cmpImm 16 195932341), .br .beq 55, .tls (.setMv 1), .br .br 59,
    .op (.li 0 354152202), .op (.li 1 866), .tls (.setNargs 2), .call 312, .fr (.push 16), .fr (.slotRef 4 0), .op (.li 5 128), .op (.bor 6 4 5),
    .op (.testImm 6 1), .br .bne 79, .chk .mul 4 4 5, .op (.li 5 512), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 85, .chk .add 4 4 5,
    .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 91, .chk .add 16 16 4, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 4),
    .op (.mov 1 5), .tls (.setNargs 2), .call 3219, .op (.mov 4 16), .br .br 66, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3217,
    .op (.mov 4 16), .br .br 71, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3217, .br .br 76]⟩

/-- `%CO-SCAN-ENTRY` -/
def coScanEntry : Nat := 5435
def coScanEntryF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 650178858),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .op (.li 16 536877936), .op (.shr 16 16 1),
    .op (.load 4 16 2), .op (.cmpImm 4 0), .br .beq 35, .op (.li 16 536877152), .op (.shr 16 16 1), .tls (.load 4 16 3), .op (.cmpImm 4 0), .br .bne 55,
    .op (.li 16 536877760), .op (.shr 16 16 1), .op (.load 4 16 3), .op (.cmpImm 4 0), .br .beq 35, .op (.li 16 537177866), .op (.shr 16 16 1),
    .op (.load 4 16 0), .op (.cmpImm 4 0), .br .bne 55, .op (.li 4 536878912), .op (.shr 4 4 1), .op (.load 4 4 3), .op (.testImm 4 1), .br .beq 55,
    .op (.li 16 866), .op (.aref 16 4 16), .br (.bnull 16) 55, .op (.objTag 4 16), .op (.cmpImm 4 2), .br .bne 55, .op (.car 4 16),
    .op (.li 5 354152202), .op (.cmp 4 5), .br .bne 55, .op (.cdr 16 16), .op (.cmpImm 16 195932341), .br .beq 55, .tls (.setMv 1), .br .br 59,
    .op (.li 0 354152202), .op (.li 1 866), .tls (.setNargs 2), .call 312, .fr (.push 16), .fr (.slotRef 4 0), .op (.li 5 96), .op (.bor 6 4 5),
    .op (.testImm 6 1), .br .bne 79, .chk .mul 4 4 5, .op (.li 5 10240), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 85, .chk .add 4 4 5,
    .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 91, .chk .add 16 16 4, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 4),
    .op (.mov 1 5), .tls (.setNargs 2), .call 3219, .op (.mov 4 16), .br .br 66, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3217,
    .op (.mov 4 16), .br .br 71, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3217, .br .br 76]⟩

/-- `%CO-STACK-TOP` -/
def coStackTop : Nat := 5436
def coStackTopF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 178045958),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .op (.li 4 16), .op (.bor 5 0 4),
    .op (.testImm 5 1), .br .bne 29, .chk .mul 0 0 4, .op (.li 4 18432), .op (.bor 5 0 4), .op (.testImm 5 1), .br .bne 34, .chk .add 0 0 4,
    .tls (.setNargs 1), .call 5432, .skip true, .ret, .op (.mov 1 4), .tls (.setNargs 2), .call 3219, .op (.mov 0 16), .br .br 20, .op (.mov 1 4),
    .tls (.setNargs 2), .call 3217, .op (.mov 0 16), .br .br 25]⟩

/-- `%CO-STATE` -/
def coState : Nat := 5437
def coStateF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 997156184),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .op (.li 4 16), .op (.bor 5 0 4),
    .op (.testImm 5 1), .br .bne 29, .chk .mul 0 0 4, .op (.li 4 20480), .op (.bor 5 0 4), .op (.testImm 5 1), .br .bne 34, .chk .add 0 0 4,
    .tls (.setNargs 1), .call 5432, .skip true, .ret, .op (.mov 1 4), .tls (.setNargs 2), .call 3219, .op (.mov 0 16), .br .br 20, .op (.mov 1 4),
    .tls (.setNargs 2), .call 3217, .op (.mov 0 16), .br .br 25]⟩

/-- `%CO-WINDOW` -/
def coWindow : Nat := 5439
def coWindowF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 882029294),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .op (.li 0 64), .tls (.setNargs 1),
    .call 5432, .fr (.push 16), .fr (.slotRef 4 0), .op (.li 5 65536), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 33, .chk .mul 4 4 5,
    .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 39, .chk .add 16 16 4, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 4),
    .op (.mov 1 5), .tls (.setNargs 2), .call 3219, .op (.mov 4 16), .br .br 25, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3217,
    .br .br 30]⟩

/-- `%CO-DELTA` -/
def coDelta : Nat := 5442
def coDeltaF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 1061997126),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .skip false, .fr (.slotSet 1 0),
    .op (.mov 16 0), .op (.li 4 0), .op (.bor 5 0 4), .op (.testImm 5 1), .br .bne 29, .op (.cmp 0 4), .br .beq 37, .op (.mov 16 19), .skip false,
    .br (.bnull 16) 42, .op (.li 16 0), .br .br 50, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3248, .skip false, .br (.bnull 16) 42,
    .op (.li 16 0), .br .br 50, .op (.li 16 3735883785), .skip false, .br (.bnull 16) 42, .op (.li 16 0), .br .br 50, .fr (.slotRef 0 0),
    .tls (.setNargs 1), .call 5439, .op (.li 4 536870912), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 53, .chk .sub 16 16 4, .tls (.setMv 1),
    .skip true, .ret, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3221, .br .br 50]⟩

/-- `COROUTINES-STARTED-P` -/
def coStarted : Nat := 5443
def coStartedF : Fn := ⟨0, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 209301742),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .op (.li 16 536877936), .op (.shr 16 16 1), .op (.load 4 16 2),
    .op (.cmpImm 4 0), .br .beq 34, .op (.li 16 536877152), .op (.shr 16 16 1), .tls (.load 4 16 3), .op (.cmpImm 4 0), .br .bne 58,
    .op (.li 16 536877760), .op (.shr 16 16 1), .op (.load 4 16 3), .op (.cmpImm 4 0), .br .beq 34, .op (.li 16 537177866), .op (.shr 16 16 1),
    .op (.load 4 16 0), .op (.cmpImm 4 0), .br .bne 58, .op (.li 4 536878912), .op (.shr 4 4 1), .op (.load 4 4 3), .op (.testImm 4 1), .br .beq 58,
    .op (.li 16 866), .op (.aref 16 4 16), .br (.bnull 16) 58, .op (.objTag 4 16), .op (.cmpImm 4 2), .br .bne 58, .op (.car 4 16),
    .op (.li 5 354152202), .op (.cmp 4 5), .br .bne 58, .op (.cdr 16 16), .op (.cmpImm 16 195932341), .br .beq 58, .tls (.setMv 1), .op (.testImm 16 1),
    .br .bne 90, .op (.cmpImm 16 0), .br .ble 86, .br .br 66, .op (.li 0 354152202), .op (.li 1 866), .tls (.setNargs 2), .call 312,
    .op (.testImm 16 1), .br .bne 90, .op (.cmpImm 16 0), .br .ble 86, .fr (.push 5), .op (.li 0 0), .tls (.setNargs 1), .call 5432, .fr (.pop 5),
    .op (.li 4 2), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 79, .op (.cmp 16 4), .br .beq 84, .op (.mov 16 19), .br .br 87, .op (.mov 0 16),
    .op (.mov 1 4), .tls (.setNargs 2), .call 3248, .br .br 87, .op (.li 16 3735883785), .br .br 87, .op (.mov 16 19), .tls (.setMv 1), .skip true,
    .ret, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3245, .br (.bnull 16) 86, .br .br 66]⟩

/-- `%MVM-ON-MAIN-THREAD-P` -/
def onMain : Nat := 8841
def onMainF : Fn := ⟨0, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 451684480),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .op (.li 16 536879088), .op (.shr 16 16 1), .op (.load 16 16 2),
    .op (.shl 16 16 1), .op (.testImm 16 1), .br .bne 35, .op (.cmpImm 16 0), .br .bne 24, .op (.li 16 3735883785), .br .br 32, .tls (.cpuRef 16 16),
    .op (.testImm 16 1), .br .bne 42, .op (.cmpImm 16 0), .br .bne 31, .op (.li 16 3735883785), .br .br 32, .op (.mov 16 19), .tls (.setMv 1),
    .skip true, .ret, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3248, .br (.bnull 16) 24, .op (.li 16 3735883785), .br .br 32,
    .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3248, .br (.bnull 16) 31, .op (.li 16 3735883785), .br .br 32]⟩

/-- `%CO-MARK-PARKED` -/
def coParked : Nat := 5448
def coParkedF : Fn := ⟨8, [
    .fr (.enter 2), .tls (.getNargs 4), .op (.cmpImm 4 4), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 469058884),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .fr (.slotSet 1 1), .skip false,
    .tls (.setNargs 1), .call 5435, .op (.mov 4 16), .fr (.slotSet 2 4), .op (.mov 0 4), .op (.li 4 16), .op (.bor 5 0 4), .op (.testImm 5 1),
    .br .bne 74, .chk .add 0 0 4, .fr (.slotRef 1 1), .tls (.setNargs 2), .call 417, .fr (.slotRef 4 2), .op (.li 5 32), .op (.bor 6 4 5),
    .op (.testImm 6 1), .br .bne 79, .chk .add 4 4 5, .fr (.push 4), .fr (.slotRef 0 0), .tls (.setNargs 1), .call 5436, .op (.mov 1 16), .fr (.pop 0),
    .tls (.setNargs 2), .call 417, .fr (.slotRef 4 2), .op (.li 5 48), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 85, .chk .add 4 4 5,
    .fr (.push 4), .fr (.slotRef 0 0), .tls (.setNargs 1), .call 5442, .op (.mov 1 16), .fr (.pop 0), .tls (.setNargs 2), .call 417, .fr (.slotRef 0 2),
    .op (.li 4 64), .op (.bor 5 0 4), .op (.testImm 5 1), .br .bne 91, .chk .add 0 0 4, .op (.li 1 0), .tls (.setNargs 2), .call 417,
    .fr (.slotRef 0 2), .op (.li 1 2), .tls (.setNargs 2), .call 417, .skip false, .skip true, .ret, .op (.mov 1 4), .tls (.setNargs 2), .call 3217,
    .op (.mov 0 16), .br .br 27, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .br .br 36, .op (.mov 0 4),
    .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .br .br 50, .op (.mov 1 4), .tls (.setNargs 2), .call 3217, .op (.mov 0 16),
    .br .br 64]⟩

/-- `%CO-MARK-RUNNING` -/
def coRunning : Nat := 5449
def coRunningF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 446107048),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .tls (.setNargs 1), .call 5435,
    .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 417, .skip true, .ret]⟩

/-- `%CO-ENTER` -/
def coEnter : Nat := 5450
def coEnterF : Fn := ⟨8, [
    .fr (.enter 1), .tls (.getNargs 4), .op (.cmpImm 4 2), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 561179110),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .skip false, .fr (.slotRef 0 0),
    .tls (.setNargs 1), .call 5436, .op (.mov 4 16), .fr (.slotSet 1 4), .tls (.setNargs 0), .call 440, .op (.mov 4 16), .fr (.slotSet 2 4),
    .op (.li 0 0), .tls (.setNargs 1), .call 4765, .op (.mov 0 16), .op (.li 4 240), .op (.bor 5 0 4), .op (.testImm 5 1), .br .bne 96, .chk .add 0 0 4,
    .fr (.slotRef 1 1), .tls (.setNargs 2), .call 417, .tls (.setNargs 0), .call 367, .op (.mov 0 16), .op (.li 4 48), .op (.bor 5 0 4),
    .op (.testImm 5 1), .br .bne 102, .chk .add 0 0 4, .fr (.slotRef 1 1), .fr (.slotRef 2 2), .tls (.setNargs 3), .call 442, .op (.li 16 316),
    .fr (.push 16), .op (.li 16 8196), .fr (.push 16), .fr (.slotRef 0 0), .tls (.setNargs 1), .call 5442, .fr (.push 16), .op (.li 16 0),
    .op (.mov 3 16), .fr (.pop 2), .fr (.pop 1), .fr (.pop 0), .sys .three, .op (.mov 16 0), .op (.li 0 0), .tls (.setNargs 1), .call 4765,
    .op (.mov 4 16), .op (.li 5 112), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 108, .chk .add 4 4 5, .fr (.push 4), .fr (.slotRef 0 0),
    .tls (.setNargs 1), .call 5442, .op (.mov 1 16), .fr (.pop 0), .tls (.setNargs 2), .call 417, .op (.li 0 16), .fr (.slotRef 1 0),
    .tls (.setNargs 2), .call 5433, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 5449, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 5434,
    .op (.shr 16 16 1), .restoreCtx 16, .skip false, .skip true, .ret, .op (.mov 0 0), .op (.mov 1 4), .tls (.setNargs 2), .call 3217, .op (.mov 0 16),
    .br .br 34, .op (.mov 0 0), .op (.mov 1 4), .tls (.setNargs 2), .call 3217, .op (.mov 0 16), .br .br 45, .op (.mov 0 4), .op (.mov 1 5),
    .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .br .br 73]⟩

/-- `COROUTINE-TRANSFER` -/
def coTransfer : Nat := 5453
def coTransferF : Fn := ⟨8, [
    .fr (.enter 2), .tls (.getNargs 4), .op (.cmpImm 4 4), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 840290534),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .fr (.slotSet 1 1), .tls (.setNargs 0),
    .call 5443, .br (.bnull 16) 23, .tls (.setNargs 0), .call 8841, .br (.bnull 16) 34, .br .br 41, .var .none (.li 0 33361353), .tls (.setNargs 1),
    .call 68, .op (.mov 0 16), .op (.mov 1 19), .tls (.setNargs 255), .call 3750, .tls (.setNargs 0), .call 8841, .br (.bnull 16) 34, .br .br 41,
    .var .none (.li 0 33361417), .tls (.setNargs 1), .call 68, .op (.mov 0 16), .op (.mov 1 19), .tls (.setNargs 255), .call 3750, .skip false,
    .op (.li 0 16), .tls (.setNargs 1), .call 5432, .op (.mov 4 16), .fr (.slotSet 2 4), .fr (.slotRef 16 0), .op (.bor 5 16 4), .op (.testImm 5 1),
    .br .bne 306, .op (.cmp 16 4), .br .bne 56, .tls (.setMv 1), .fr (.slotRef 16 1), .br .br 303, .fr (.slotRef 16 0), .op (.testImm 16 1),
    .br .bne 314, .op (.cmpImm 16 0), .br .bge 62, .br .br 91, .fr (.slotRef 16 0), .fr (.push 16), .fr (.push 5), .tls (.setNargs 0), .call 5428,
    .op (.mov 4 16), .fr (.pop 5), .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 320, .op (.cmp 16 4), .br .blt 76, .br .br 91,
    .fr (.slotRef 0 0), .tls (.setNargs 1), .call 5437, .op (.testImm 16 1), .br .bne 326, .op (.cmpImm 16 0), .br .bne 84, .br .br 91,
    .fr (.slotRef 0 0), .tls (.setNargs 1), .call 5437, .op (.testImm 16 1), .br .bne 332, .op (.cmpImm 16 6), .br .bne 104,
    .var .none (.li 0 33361481), .tls (.setNargs 1), .call 68, .op (.mov 4 16), .fr (.push 4), .op (.mov 1 19), .fr (.slotRef 4 0), .op .gcCheck,
    .op (.cons 1 4 1), .fr (.pop 0), .tls (.setNargs 255), .call 3750, .br .br 303, .fr (.slotRef 16 1), .op (.mov 4 16), .op (.li 5 536877936),
    .op (.shr 5 5 1), .op (.load 6 5 2), .op (.cmpImm 6 0), .br .beq 126, .op (.li 5 536877152), .op (.shr 5 5 1), .tls (.load 6 5 3),
    .op (.cmpImm 6 0), .br .bne 144, .op (.li 5 536877760), .op (.shr 5 5 1), .op (.load 6 5 3), .op (.cmpImm 6 0), .br .beq 126, .op (.li 5 537174154),
    .op (.shr 5 5 1), .op (.load 6 5 0), .op (.cmpImm 6 0), .br .bne 144, .op (.li 5 536878912), .op (.shr 5 5 1), .op (.load 5 5 3),
    .op (.testImm 5 1), .br .beq 144, .op (.li 6 872), .op (.aref 6 5 6), .br (.bnull 6) 144, .op (.objTag 5 6), .op (.cmpImm 5 2), .br .bne 144,
    .op (.car 5 6), .op (.li 7 512458890), .op (.cmp 5 7), .br .bne 144, .op (.setcdr 6 4), .tls (.setMv 1), .br .br 149, .op (.mov 1 4),
    .op (.li 0 512458890), .op (.li 2 872), .tls (.setNargs 3), .call 315, .fr (.slotRef 0 0), .op (.li 4 16), .op (.bor 5 0 4), .op (.testImm 5 1),
    .br .bne 338, .chk .mul 0 0 4, .op (.li 4 21504), .op (.bor 5 0 4), .op (.testImm 5 1), .br .bne 343, .chk .add 0 0 4, .fr (.slotRef 1 2),
    .tls (.setNargs 2), .call 5433, .skip false, .fr (.slotRef 0 2), .tls (.setNargs 1), .call 5434, .op (.mov 4 16), .op (.shr 4 4 1), .saveCtx 4,
    .fr (.slotSet 3 4), .op (.mov 16 4), .op (.li 4 0), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 182, .op (.cmp 16 4), .br .beq 189,
    .op (.mov 16 19), .skip false, .br (.bnull 16) 208, .br .br 192, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3248, .skip false,
    .br (.bnull 16) 208, .br .br 192, .op (.li 16 3735883785), .skip false, .br (.bnull 16) 208, .fr (.slotRef 4 2), .fr (.push 4), .op (.mov 0 4),
    .tls (.setNargs 1), .call 5434, .op (.mov 0 16), .tls (.setNargs 1), .call 416, .op (.mov 1 16), .fr (.pop 0), .tls (.setNargs 2), .call 5448,
    .fr (.slotRef 0 0), .tls (.setNargs 1), .call 5450, .br .br 303, .skip false, .op (.li 4 536877936), .op (.shr 4 4 1), .op (.load 5 4 2),
    .op (.cmpImm 5 0), .br .beq 229, .op (.li 4 536877152), .op (.shr 4 4 1), .tls (.load 5 4 3), .op (.cmpImm 5 0), .br .bne 249,
    .op (.li 4 536877760), .op (.shr 4 4 1), .op (.load 5 4 3), .op (.cmpImm 5 0), .br .beq 229, .op (.li 4 537174154), .op (.shr 4 4 1),
    .op (.load 5 4 0), .op (.cmpImm 5 0), .br .bne 249, .op (.li 5 536878912), .op (.shr 5 5 1), .op (.load 5 5 3), .op (.testImm 5 1), .br .beq 249,
    .op (.li 4 872), .op (.aref 4 5 4), .br (.bnull 4) 249, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 249, .op (.car 5 4), .op (.li 6 512458890),
    .op (.cmp 5 6), .br .bne 249, .op (.cdr 4 4), .op (.cmpImm 4 195932341), .br .beq 249, .tls (.setMv 1), .br .br 254, .op (.li 0 512458890),
    .op (.li 1 872), .tls (.setNargs 2), .call 312, .op (.mov 4 16), .fr (.slotSet 3 4), .op (.mov 16 19), .op (.mov 4 16), .op (.li 5 536877936),
    .op (.shr 5 5 1), .op (.load 6 5 2), .op (.cmpImm 6 0), .br .beq 277, .op (.li 5 536877152), .op (.shr 5 5 1), .tls (.load 6 5 3),
    .op (.cmpImm 6 0), .br .bne 295, .op (.li 5 536877760), .op (.shr 5 5 1), .op (.load 6 5 3), .op (.cmpImm 6 0), .br .beq 277, .op (.li 5 537174154),
    .op (.shr 5 5 1), .op (.load 6 5 0), .op (.cmpImm 6 0), .br .bne 295, .op (.li 5 536878912), .op (.shr 5 5 1), .op (.load 5 5 3),
    .op (.testImm 5 1), .br .beq 295, .op (.li 6 872), .op (.aref 6 5 6), .br (.bnull 6) 295, .op (.objTag 5 6), .op (.cmpImm 5 2), .br .bne 295,
    .op (.car 5 6), .op (.li 7 512458890), .op (.cmp 5 7), .br .bne 295, .op (.setcdr 6 4), .tls (.setMv 1), .br .br 300, .op (.mov 1 4),
    .op (.li 0 512458890), .op (.li 2 872), .tls (.setNargs 3), .call 315, .tls (.setMv 1), .fr (.slotRef 16 3), .skip false, .skip false, .skip true,
    .ret, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3248, .br (.bnull 16) 56, .tls (.setMv 1), .fr (.slotRef 16 1), .br .br 303,
    .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3244, .br (.bnull 16) 62, .br .br 91, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2),
    .call 3247, .br (.bnull 16) 76, .br .br 91, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3248, .br (.bnull 16) 84, .br .br 91,
    .op (.mov 0 16), .op (.li 1 6), .tls (.setNargs 2), .call 3248, .br (.bnull 16) 104, .br .br 91, .op (.mov 1 4), .tls (.setNargs 2), .call 3219,
    .op (.mov 0 16), .br .br 155, .op (.mov 1 4), .tls (.setNargs 2), .call 3217, .op (.mov 0 16), .br .br 160]⟩

/-- `%GV-REF-FILL` -/
def gvRefFill : Nat := 312
def gvRefFillF : Fn := ⟨8, [
    .fr (.enter 2), .fr (.slotSet 0 0), .fr (.slotSet 1 1), .skip false, .op (.li 4 536878912), .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.slotSet 2 4),
    .skip false, .op (.li 4 536877936), .op (.shr 4 4 1), .op (.load 4 4 2), .op (.shl 4 4 1), .op (.cmpImm 4 0), .br .beq 66, .op (.li 4 536877160),
    .op (.shr 4 4 1), .tls (.load 4 4 2), .op (.shl 4 4 1), .op (.cmpImm 4 0), .br .beq 68, .skip false, .op (.li 5 536877152), .op (.shr 5 5 1),
    .tls (.load 5 5 3), .fr (.slotSet 4 5), .op (.li 5 536877280), .fr (.push 5), .fr (.slotRef 6 4), .op (.mov 7 6), .op (.add 6 6 7), .fr (.pop 5),
    .op (.add 5 5 6), .op (.shr 5 5 1), .op (.load 5 5 3), .fr (.slotSet 5 5), .op (.cmpImm 5 0), .br .beq 63, .fr (.push 5), .fr (.slotRef 6 0),
    .op (.li 7 8190), .op (.bor 8 6 7), .op (.testImm 8 1), .br .bne 299, .op (.band 6 6 7), .fr (.pop 4), .op (.add 4 4 6), .op (.shr 4 4 1),
    .op (.load 4 4 0), .op (.shl 4 4 1), .op (.li 5 0), .op (.cmp 4 5), .br .beq 58, .op (.mov 4 19), .skip false, .br (.bnull 4) 68, .op (.li 4 0),
    .br .br 72, .op (.li 4 3735883785), .skip false, .br (.bnull 4) 68, .op (.li 4 0), .br .br 72, .op (.mov 4 19), .skip false, .br (.bnull 4) 68,
    .op (.li 4 0), .br .br 72, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 307, .op (.mov 4 16), .fr (.slotSet 3 4), .op (.cmpImm 4 0), .br .beq 99,
    .skip false, .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.slotSet 4 4), .fr (.push 4), .op (.li 0 391864682), .op (.sar 4 0 1), .fr (.pop 16),
    .op (.cmp 16 4), .br .bne 92, .tls (.setMv 1), .op (.mov 16 19), .skip false, .skip false, .skip false, .skip true, .ret, .tls (.setMv 1),
    .fr (.slotRef 16 4), .skip false, .skip false, .skip false, .skip true, .ret, .fr (.slotRef 16 2), .op (.testImm 16 1), .br .bne 124,
    .op (.li 16 536877936), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne 117, .tls (.setNargs 0),
    .call 310, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 308, .skip false, .skip false, .skip true, .ret, .fr (.slotRef 0 0), .tls (.setNargs 1),
    .call 308, .skip false, .skip false, .skip true, .ret, .skip false, .fr (.slotRef 5 2), .fr (.slotRef 6 1), .op (.cmpImm 6 0), .br .blt 307,
    .op (.arrayLen 4 5), .op (.cmp 6 4), .br .bge 307, .op (.aref 4 5 6), .fr (.slotSet 4 4), .op (.mov 16 4), .br (.bnull 4) 226, .op (.objTag 4 16),
    .op (.cmpImm 4 2), .br .bne 226, .fr (.slotRef 16 4), .br (.bnull 16) 155, .op (.objTag 5 16), .op (.cmpImm 5 2), .br .bne 166, .op (.car 16 16),
    .fr (.slotRef 4 0), .op (.cmp 16 4), .br .bne 226, .skip false, .fr (.slotRef 4 4), .br (.bnull 4) 193, .op (.objTag 5 4), .op (.cmpImm 5 2),
    .br .bne 195, .br .br 191, .op (.mov 16 19), .fr (.slotRef 4 0), .op (.cmp 16 4), .br .bne 226, .skip false, .fr (.slotRef 4 4), .br (.bnull 4) 193,
    .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 195, .br .br 191, .fr (.push 5), .op (.mov 6 16), .fr (.push 6), .op (.li 6 536878944),
    .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 324, .op (.objRef 1 6 0), .op (.cmpImm 1 0), .br .beq 324, .tls (.setMv 1),
    .fr (.pop 0), .tls (.setNargs 2), .call 3873, .fr (.pop 5), .fr (.slotRef 4 0), .op (.cmp 16 4), .br .bne 226, .skip false, .fr (.slotRef 4 4),
    .br (.bnull 4) 193, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 195, .op (.cdr 4 4), .br .br 211, .op (.mov 4 19), .br .br 211, .fr (.push 5),
    .fr (.push 4), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 333, .op (.objRef 1 6 0), .op (.cmpImm 1 0),
    .br .beq 333, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3873, .op (.mov 4 16), .fr (.pop 5), .fr (.slotSet 5 4), .fr (.push 4),
    .op (.li 0 391864682), .op (.sar 4 0 1), .fr (.pop 16), .op (.cmp 16 4), .br .bne 222, .tls (.setMv 1), .op (.mov 16 19), .skip false, .br .br 294,
    .tls (.setMv 1), .fr (.slotRef 16 5), .skip false, .br .br 294, .skip false, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 305, .op (.mov 4 16),
    .fr (.slotSet 5 4), .br (.bnull 4) 291, .op (.objTag 4 4), .op (.cmpImm 4 2), .br .bne 291, .skip false, .fr (.slotRef 5 2), .fr (.slotRef 6 1),
    .fr (.slotRef 7 5), .op (.cmpImm 6 0), .br .blt 342, .op (.arrayLen 4 5), .op (.cmp 6 4), .br .bge 342, .op (.aset 5 6 7), .op (.mov 4 7),
    .fr (.slotSet 6 4), .skip false, .fr (.slotRef 4 5), .br (.bnull 4) 256, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 258, .op (.cdr 4 4),
    .br .br 274, .op (.mov 4 19), .br .br 274, .fr (.push 5), .fr (.push 4), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3),
    .op (.testImm 6 1), .br .beq 354, .op (.objRef 1 6 0), .op (.cmpImm 1 0), .br .beq 354, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2),
    .call 3873, .op (.mov 4 16), .fr (.pop 5), .fr (.slotSet 7 4), .fr (.push 4), .op (.li 0 391864682), .op (.sar 4 0 1), .fr (.pop 16),
    .op (.cmp 16 4), .br .bne 286, .tls (.setMv 1), .op (.mov 16 19), .skip false, .skip false, .br .br 293, .tls (.setMv 1), .fr (.slotRef 16 7),
    .skip false, .skip false, .br .br 293, .tls (.setMv 1), .op (.mov 16 19), .skip false, .skip false, .skip false, .skip false, .skip true, .ret,
    .fr (.push 5), .op (.mov 0 6), .op (.mov 1 7), .tls (.setNargs 2), .call 3224, .op (.mov 6 16), .fr (.pop 5), .br .br 45, .fr (.push 5),
    .fr (.push 6), .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3870, .op (.mov 4 16), .fr (.pop 6), .fr (.pop 5), .fr (.slotSet 4 4),
    .br (.bnull 4) 226, .op (.objTag 4 4), .op (.cmpImm 4 2), .br .bne 226, .fr (.slotRef 16 4), .br (.bnull 16) 155, .br .br 141, .fr (.push 5),
    .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3), .call 9927, .op (.mov 1 16), .fr (.pop 5), .br .br 178,
    .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3), .call 9927, .op (.mov 1 16), .fr (.pop 5),
    .br .br 206, .fr (.push 5), .fr (.push 6), .fr (.push 7), .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3870, .op (.mov 4 16),
    .fr (.pop 7), .fr (.pop 6), .fr (.pop 5), .br .br 247, .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090),
    .tls (.setNargs 3), .call 9927, .op (.mov 1 16), .fr (.pop 5), .br .br 269]⟩

/-- `%DYNB-VALUE-ADDR` -/
def dynbAddr : Nat := 307
def dynbAddrF : Fn := ⟨24, [
    .fr (.enter 1), .fr (.slotSet 0 0), .op (.li 16 536877936), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0),
    .br .bne 12, .tls (.setMv 1), .op (.li 16 0), .skip true, .ret, .skip false, .op (.li 4 536877152), .op (.shr 4 4 1), .tls (.load 4 4 2),
    .op (.shl 4 4 1), .fr (.slotSet 1 4), .op (.li 4 536877160), .op (.shr 4 4 1), .tls (.load 4 4 2), .op (.shl 4 4 1), .fr (.slotSet 2 4),
    .op (.cmpImm 4 0), .br .beq 170, .skip false, .op (.li 4 536877152), .op (.shr 4 4 1), .tls (.load 4 4 3), .fr (.slotSet 3 4), .op (.mov 5 4),
    .op (.add 4 4 5), .fr (.slotSet 4 4), .op (.li 4 536877280), .fr (.push 4), .fr (.slotRef 5 4), .fr (.pop 4), .op (.add 4 4 5), .op (.shr 4 4 1),
    .op (.load 4 4 3), .fr (.slotSet 5 4), .op (.li 4 536877248), .fr (.push 4), .fr (.slotRef 5 4), .fr (.pop 4), .op (.add 4 4 5), .op (.shr 4 4 1),
    .op (.load 4 4 3), .fr (.slotSet 6 4), .fr (.slotRef 16 5), .op (.cmpImm 16 0), .br .beq 169, .op (.cmpImm 4 0), .br .bne 55, .br .br 169,
    .fr (.slotRef 16 5), .fr (.push 16), .fr (.slotRef 4 0), .op (.li 5 8190), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 565, .op (.band 4 4 5),
    .fr (.pop 16), .op (.add 16 16 4), .op (.shr 16 16 1), .op (.load 16 16 0), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne 74, .op (.li 16 0),
    .tls (.setMv 1), .skip true, .ret, .skip false, .fr (.slotRef 4 0), .op (.li 5 1022), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 571,
    .op (.band 4 4 5), .fr (.slotSet 7 4), .fr (.slotRef 4 6), .op (.li 5 18446744073709551600), .op (.add 4 4 5), .op (.shr 4 4 1), .op (.load 4 4 3),
    .fr (.slotSet 8 4), .op (.mov 5 4), .op (.add 4 4 5), .fr (.slotSet 9 4), .op (.mov 5 4), .op (.add 4 4 5), .fr (.slotSet 10 4), .op (.mov 5 4),
    .op (.add 4 4 5), .fr (.slotSet 11 4), .fr (.slotRef 4 6), .fr (.push 4), .fr (.slotRef 6 11), .op (.mov 7 6), .op (.add 6 6 7), .fr (.pop 4),
    .op (.add 4 4 6), .fr (.push 4), .fr (.slotRef 5 7), .op (.mov 6 5), .op (.add 5 5 6), .fr (.pop 4), .op (.add 4 4 5), .op (.shr 4 4 1),
    .op (.load 4 4 1), .op (.shl 4 4 1), .fr (.slotSet 12 4), .op (.mov 5 4), .op (.add 4 4 5), .fr (.slotSet 13 4), .op (.mov 5 4), .op (.add 4 4 5),
    .fr (.slotSet 14 4), .op (.mov 5 4), .op (.add 4 4 5), .fr (.slotSet 15 4), .fr (.slotRef 4 6), .fr (.push 4), .fr (.slotRef 5 15), .op (.mov 6 5),
    .op (.add 5 5 6), .fr (.pop 4), .op (.add 4 4 5), .fr (.slotSet 16 4), .fr (.slotRef 16 12), .op (.cmpImm 16 0), .br .beq 159, .fr (.slotRef 16 12),
    .fr (.push 16), .op (.li 4 536877232), .fr (.push 4), .fr (.slotRef 5 4), .fr (.pop 4), .op (.add 4 4 5), .op (.shr 4 4 1), .op (.load 4 4 3),
    .fr (.pop 16), .op (.cmp 16 4), .br .bgt 159, .fr (.slotRef 16 16), .op (.li 5 18446744073709551584), .op (.add 16 16 5), .op (.shr 16 16 1),
    .op (.load 16 16 3), .fr (.slotRef 4 0), .op (.cmp 16 4), .br .bne 159, .fr (.slotRef 16 16), .op (.li 4 18446744073709551600), .op (.add 16 16 4),
    .skip true, .ret, .op (.li 0 536870912), .fr (.push 0), .fr (.slotRef 4 4), .fr (.pop 0), .op (.add 0 0 4), .fr (.slotRef 1 0), .tls (.setNargs 2),
    .call 298, .skip true, .ret, .skip false, .fr (.slotRef 16 2), .op (.cmpImm 16 0), .br .bne 323, .fr (.slotRef 16 1), .op (.cmpImm 16 0),
    .br .bne 323, .op (.li 16 536877760), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .op (.li 4 8589934080), .op (.bor 5 16 4),
    .op (.testImm 5 1), .br .bne 577, .op (.band 16 16 4), .fr (.slotSet 1 16), .op (.li 16 536877768), .op (.shr 16 16 1), .op (.load 16 16 2),
    .op (.shl 16 16 1), .fr (.slotSet 2 16), .fr (.slotRef 16 1), .fr (.push 16), .op (.li 4 537133056), .op (.li 5 18446744073172680704),
    .op (.add 4 4 5), .fr (.pop 16), .op (.cmp 16 4), .br .bne 323, .fr (.slotRef 16 2), .op (.cmpImm 16 0), .br .bne 323, .op (.li 16 537133056),
    .op (.li 5 6336), .op (.add 16 16 5), .op (.shr 16 16 1), .op (.load 16 16 3), .fr (.push 16), .op (.li 4 537133056), .op (.li 5 8192),
    .op (.add 4 4 5), .fr (.pop 16), .op (.cmp 16 4), .br .bne 323, .op (.li 16 537133056), .op (.li 5 40960), .op (.add 16 16 5), .fr (.push 16),
    .fr (.slotRef 4 0), .op (.li 5 8190), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 582, .op (.band 4 4 5), .fr (.pop 16), .op (.add 16 16 4),
    .op (.shr 16 16 1), .op (.load 16 16 0), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne 235, .tls (.setMv 1), .op (.li 16 0), .skip true, .ret,
    .skip false, .op (.li 4 537133056), .op (.li 6 38912), .op (.add 4 4 6), .fr (.push 4), .fr (.slotRef 5 0), .op (.li 7 1022), .op (.bor 8 5 7),
    .op (.testImm 8 1), .br .bne 588, .op (.band 5 5 7), .fr (.push 5), .fr (.slotRef 6 0), .op (.li 7 1022), .op (.bor 8 6 7), .op (.testImm 8 1),
    .br .bne 596, .op (.band 6 6 7), .fr (.pop 5), .op (.add 5 5 6), .fr (.pop 4), .op (.add 4 4 5), .op (.shr 4 4 1), .op (.load 4 4 1),
    .op (.shl 4 4 1), .fr (.slotSet 3 4), .skip false, .op (.mov 5 4), .op (.add 4 4 5), .fr (.slotSet 4 4), .op (.mov 5 4), .op (.add 4 4 5),
    .fr (.slotSet 5 4), .op (.mov 5 4), .op (.add 4 4 5), .fr (.slotSet 6 4), .op (.mov 5 4), .op (.add 4 4 5), .fr (.slotSet 7 4), .fr (.slotRef 16 3),
    .op (.testImm 16 1), .br .bne 604, .op (.cmpImm 16 0), .br .ble 315, .fr (.slotRef 16 3), .fr (.push 16), .op (.li 4 537133056), .op (.li 6 6320),
    .op (.add 4 4 6), .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 610, .op (.cmp 16 4),
    .br .bgt 315, .op (.li 16 537133056), .op (.li 6 8160), .op (.add 16 16 6), .fr (.push 16), .fr (.slotRef 5 7), .fr (.pop 16), .op (.add 16 16 5),
    .op (.shr 16 16 1), .op (.load 16 16 3), .fr (.slotRef 4 0), .op (.cmp 16 4), .br .bne 315, .op (.li 16 537133056), .op (.li 5 8176),
    .op (.add 16 16 5), .fr (.push 16), .fr (.slotRef 4 7), .fr (.pop 16), .op (.add 16 16 4), .skip false, .skip false, .skip true, .ret,
    .op (.li 0 537133056), .fr (.slotRef 1 0), .tls (.setNargs 2), .call 298, .skip false, .skip false, .skip true, .ret, .fr (.slotRef 16 2),
    .op (.cmpImm 16 0), .br .bne 332, .fr (.slotRef 16 1), .op (.cmpImm 16 0), .br .bne 332, .tls (.setMv 1), .op (.li 16 0), .br .br 562, .skip false,
    .fr (.slotRef 4 2), .op (.cmpImm 4 0), .br .bne 345, .op (.li 4 536870912), .fr (.push 4), .fr (.slotRef 5 1), .fr (.pop 4), .op (.bor 6 4 5),
    .op (.testImm 6 1), .br .bne 616, .chk .add 4 4 5, .br .br 404, .fr (.slotRef 4 2), .op (.li 5 4294967296), .op (.bor 6 4 5), .op (.testImm 6 1),
    .br .bne 622, .op (.cmp 4 5), .br .blt 381, .fr (.slotRef 4 2), .op (.li 5 8589934592), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 628,
    .chk .sub 4 4 5, .op (.li 5 131072), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 634, .chk .mul 4 4 5, .op (.li 5 131072), .op (.bor 6 4 5),
    .op (.testImm 6 1), .br .bne 640, .chk .mul 4 4 5, .fr (.push 4), .fr (.slotRef 5 1), .fr (.pop 4), .op (.bor 6 4 5), .op (.testImm 6 1),
    .br .bne 646, .chk .add 4 4 5, .op (.li 5 536870912), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 652, .chk .add 4 4 5, .br .br 404,
    .fr (.slotRef 4 2), .op (.li 5 131072), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 658, .chk .mul 4 4 5, .op (.li 5 131072), .op (.bor 6 4 5),
    .op (.testImm 6 1), .br .bne 664, .chk .mul 4 4 5, .fr (.push 4), .fr (.slotRef 5 1), .fr (.pop 4), .op (.bor 6 4 5), .op (.testImm 6 1),
    .br .bne 670, .chk .add 4 4 5, .op (.li 5 536870912), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 676, .chk .add 4 4 5, .fr (.slotSet 3 4),
    .op (.li 5 6336), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 682, .chk .add 4 4 5, .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.slotSet 4 4),
    .op (.cmpImm 4 0), .br .bne 420, .fr (.slotRef 0 3), .fr (.slotRef 1 0), .tls (.setNargs 2), .call 298, .br .br 561, .skip false,
    .fr (.slotRef 4 3), .op (.li 5 6368), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 688, .chk .add 4 4 5, .op (.shr 4 4 1), .op (.load 4 4 3),
    .fr (.slotSet 5 4), .op (.cmpImm 4 0), .br .beq 453, .fr (.slotRef 16 0), .op (.li 4 8190), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 694,
    .op (.band 16 16 4), .fr (.push 16), .fr (.slotRef 4 5), .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 699, .chk .add 16 16 4,
    .op (.shr 16 16 1), .op (.load 16 16 0), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne 453, .tls (.setMv 1), .op (.li 16 0), .br .br 560,
    .skip false, .fr (.slotRef 0 4), .fr (.slotRef 1 0), .tls (.setNargs 2), .call 285, .op (.mov 4 16), .op (.shr 4 4 1), .op (.load 4 4 1),
    .op (.shl 4 4 1), .fr (.slotSet 6 4), .op (.mov 16 4), .op (.testImm 4 1), .br .bne 704, .op (.cmpImm 4 0), .br .ble 555, .fr (.slotRef 16 6),
    .fr (.push 16), .fr (.slotRef 4 3), .op (.li 6 6320), .op (.bor 7 4 6), .op (.testImm 7 1), .br .bne 710, .chk .add 4 4 6, .op (.shr 4 4 1),
    .op (.load 4 4 3), .fr (.pop 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 718, .op (.cmp 16 4), .br .bgt 555, .fr (.slotRef 16 6),
    .op (.testImm 16 1), .br .beq 492, .op (.mov 0 16), .op (.li 1 8), .tls (.setNargs 2), .call 2074, .br .br 502, .op (.mov 6 16), .op (.shl 16 16 4),
    .op (.mov 5 16), .op (.sar 5 5 4), .op (.cmp 5 6), .br .beq 502, .op (.mov 0 6), .op (.li 1 8), .tls (.setNargs 2), .call 2074, .op (.li 5 32),
    .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 727, .chk .sub 16 16 5, .fr (.push 16), .fr (.slotRef 5 4), .fr (.pop 16), .op (.bor 6 16 5),
    .op (.testImm 6 1), .br .bne 732, .chk .add 16 16 5, .op (.shr 16 16 1), .op (.load 16 16 3), .fr (.slotRef 4 0), .op (.cmp 16 4), .br .bne 555,
    .skip false, .fr (.slotRef 4 6), .op (.testImm 4 1), .br .beq 529, .op (.mov 0 4), .op (.li 1 8), .tls (.setNargs 2), .call 2074, .op (.mov 4 16),
    .br .br 539, .op (.mov 6 4), .op (.shl 4 4 4), .op (.sar 5 4 4), .op (.cmp 5 6), .br .beq 539, .op (.mov 0 6), .op (.li 1 8), .tls (.setNargs 2),
    .call 2074, .op (.mov 4 16), .op (.li 5 16), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 737, .chk .sub 4 4 5, .fr (.push 4), .fr (.slotRef 5 4),
    .fr (.pop 4), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 743, .chk .add 4 4 5, .tls (.setMv 1), .op (.mov 16 4), .skip false, .br .br 559,
    .fr (.slotRef 0 3), .fr (.slotRef 1 0), .tls (.setNargs 2), .call 298, .skip false, .skip false, .skip false, .skip false, .skip true, .ret,
    .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3224, .op (.mov 4 16), .br .br 63, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2),
    .call 3224, .op (.mov 4 16), .br .br 81, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3224, .br .br 185, .op (.mov 0 4),
    .op (.mov 1 5), .tls (.setNargs 2), .call 3224, .op (.mov 4 16), .br .br 224, .fr (.push 6), .op (.mov 0 5), .op (.mov 1 7), .tls (.setNargs 2),
    .call 3224, .op (.mov 5 16), .fr (.pop 6), .br .br 246, .fr (.push 5), .op (.mov 0 6), .op (.mov 1 7), .tls (.setNargs 2), .call 3224,
    .op (.mov 6 16), .fr (.pop 5), .br .br 253, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3245, .br (.bnull 16) 315, .br .br 279,
    .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3246, .br (.bnull 16) 315, .br .br 292, .op (.mov 0 4), .op (.mov 1 5),
    .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .br .br 404, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3247, .br (.bnull 16) 381,
    .br .br 352, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3221, .op (.mov 4 16), .br .br 358, .op (.mov 0 4), .op (.mov 1 5),
    .tls (.setNargs 2), .call 3219, .op (.mov 4 16), .br .br 363, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3219, .op (.mov 4 16),
    .br .br 368, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .br .br 375, .op (.mov 0 4), .op (.mov 1 5),
    .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .br .br 404, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3219, .op (.mov 4 16),
    .br .br 387, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3219, .op (.mov 4 16), .br .br 392, .op (.mov 0 4), .op (.mov 1 5),
    .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .br .br 399, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .op (.mov 4 16),
    .br .br 404, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .br .br 410, .op (.mov 0 4), .op (.mov 1 5),
    .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .br .br 427, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3224, .br .br 438,
    .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3217, .br .br 445, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3245,
    .br (.bnull 16) 555, .br .br 468, .fr (.push 5), .op (.mov 0 4), .op (.mov 1 6), .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .fr (.pop 5),
    .br .br 476, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3246, .br (.bnull 16) 555, .fr (.slotRef 16 6), .op (.testImm 16 1),
    .br .beq 492, .br .br 487, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3221, .br .br 507, .op (.mov 0 16), .op (.mov 1 5),
    .tls (.setNargs 2), .call 3217, .br .br 514, .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3221, .op (.mov 4 16), .br .br 544,
    .op (.mov 0 4), .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .op (.mov 4 16), .br .br 551]⟩

/-- `%GV-SET-C` -/
def gvSetC : Nat := 315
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
    .op (.mov 1 4), .tls (.setNargs 2), .call 3116, .br (.bnull 16) 135, .br .br 99, .op (.li 16 3735883785), .br (.bnull 16) 135,
    .op (.li 16 536877768), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne 131, .op (.li 16 537133056),
    .op (.li 6 40960), .op (.add 16 16 6), .fr (.push 16), .fr (.slotRef 5 0), .op (.li 6 8190), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 167,
    .op (.band 5 5 6), .fr (.pop 16), .op (.add 16 16 5), .op (.shr 16 16 1), .op (.load 16 16 0), .op (.shl 16 16 1), .op (.li 4 0), .op (.cmp 16 4),
    .br .beq 127, .op (.mov 16 19), .skip false, .br (.bnull 16) 161, .br .br 138, .op (.li 16 3735883785), .skip false, .br (.bnull 16) 161,
    .br .br 138, .op (.mov 16 19), .skip false, .br (.bnull 16) 161, .br .br 138, .op (.mov 16 19), .skip false, .br (.bnull 16) 161, .skip false,
    .fr (.slotRef 0 0), .fr (.slotRef 1 2), .tls (.setNargs 2), .call 314, .op (.mov 4 16), .fr (.slotSet 3 4), .br (.bnull 4) 154, .fr (.slotRef 16 1),
    .op (.setcdr 4 16), .skip true, .tls (.setMv 1), .fr (.slotRef 16 1), .skip false, .skip true, .ret, .fr (.slotRef 0 0), .fr (.slotRef 1 1),
    .tls (.setNargs 2), .call 327, .skip false, .skip true, .ret, .fr (.slotRef 0 0), .fr (.slotRef 1 1), .tls (.setNargs 2), .call 327, .skip true,
    .ret, .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3224, .op (.mov 5 16), .br .br 115]⟩

/-- `%GV-SET` -/
def gvSet : Nat := 327
def gvSetF : Fn := ⟨8, [
    .fr (.enter 2), .fr (.slotSet 0 0), .fr (.slotSet 1 1), .op (.li 16 536877936), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1),
    .op (.cmpImm 16 0), .br .bne 31, .skip false, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 305, .op (.mov 4 16), .fr (.slotSet 2 4),
    .br (.bnull 4) 24, .fr (.slotRef 16 1), .op (.setcdr 4 16), .skip true, .tls (.setMv 1), .fr (.slotRef 16 1), .skip false, .skip true, .ret,
    .fr (.slotRef 0 0), .fr (.slotRef 1 1), .tls (.setNargs 2), .call 304, .skip false, .skip true, .ret, .skip false, .fr (.slotRef 0 0),
    .tls (.setNargs 1), .call 307, .op (.mov 4 16), .fr (.slotSet 2 4), .op (.cmpImm 4 0), .br .bne 59, .skip false, .fr (.slotRef 0 0),
    .tls (.setNargs 1), .call 305, .op (.mov 4 16), .fr (.slotSet 3 4), .br (.bnull 4) 53, .fr (.slotRef 16 1), .op (.setcdr 4 16), .skip true,
    .tls (.setMv 1), .fr (.slotRef 16 1), .skip false, .br .br 67, .fr (.slotRef 0 0), .fr (.slotRef 1 1), .tls (.setNargs 2), .call 304, .skip false,
    .br .br 67, .fr (.slotRef 16 1), .fr (.push 16), .fr (.slotRef 4 2), .op (.shr 4 4 1), .fr (.pop 16), .op (.store 4 16 3), .tls (.setMv 1),
    .fr (.slotRef 16 1), .skip false, .skip true, .ret]⟩

/-- `%GV-MEMO-CELL` -/
def gvMemoCell : Nat := 314
def gvMemoCellF : Fn := ⟨8, [
    .fr (.enter 2), .fr (.slotSet 0 0), .fr (.slotSet 1 1), .skip false, .op (.li 4 536878912), .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.slotSet 2 4),
    .op (.testImm 4 1), .br .bne 15, .op (.mov 16 19), .skip false, .tls (.setMv 1), .skip true, .ret, .skip false, .fr (.slotRef 5 2),
    .fr (.slotRef 6 1), .op (.cmpImm 6 0), .br .blt 98, .op (.arrayLen 4 5), .op (.cmp 6 4), .br .bge 98, .op (.aref 4 5 6), .fr (.slotSet 3 4),
    .op (.mov 16 4), .br (.bnull 4) 68, .op (.objTag 4 16), .op (.cmpImm 4 2), .br .bne 68, .fr (.slotRef 16 3), .br (.bnull 16) 41, .op (.objTag 5 16),
    .op (.cmpImm 5 2), .br .bne 47, .op (.car 16 16), .fr (.slotRef 4 0), .op (.cmp 16 4), .br .bne 68, .fr (.slotRef 16 3), .br .br 93,
    .op (.mov 16 19), .fr (.slotRef 4 0), .op (.cmp 16 4), .br .bne 68, .fr (.slotRef 16 3), .br .br 93, .fr (.push 5), .op (.mov 6 16), .fr (.push 6),
    .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 115, .op (.objRef 1 6 0), .op (.cmpImm 1 0), .br .beq 115,
    .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3873, .fr (.pop 5), .fr (.slotRef 4 0), .op (.cmp 16 4), .br .bne 68, .fr (.slotRef 16 3),
    .br .br 93, .skip false, .fr (.slotRef 0 0), .tls (.setNargs 1), .call 305, .op (.mov 4 16), .fr (.slotSet 4 4), .br (.bnull 4) 91,
    .op (.objTag 4 4), .op (.cmpImm 4 2), .br .bne 91, .skip false, .fr (.slotRef 5 2), .fr (.slotRef 6 1), .fr (.slotRef 7 4), .op (.cmpImm 6 0),
    .br .blt 124, .op (.arrayLen 4 5), .op (.cmp 6 4), .br .bge 124, .op (.aset 5 6 7), .fr (.slotRef 16 4), .skip false, .br .br 92, .op (.mov 16 19),
    .skip false, .skip false, .skip false, .tls (.setMv 1), .skip true, .ret, .fr (.push 5), .fr (.push 6), .op (.mov 0 5), .op (.mov 1 6),
    .tls (.setNargs 2), .call 3870, .op (.mov 4 16), .fr (.pop 6), .fr (.pop 5), .fr (.slotSet 3 4), .br (.bnull 4) 68, .op (.objTag 4 4),
    .op (.cmpImm 4 2), .br .bne 68, .fr (.slotRef 16 3), .br (.bnull 16) 41, .br .br 32, .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098),
    .op (.li 2 188207090), .tls (.setNargs 3), .call 9927, .op (.mov 1 16), .fr (.pop 5), .br .br 59, .fr (.push 5), .fr (.push 6), .fr (.push 7),
    .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3870, .fr (.pop 7), .fr (.pop 6), .fr (.pop 5), .fr (.slotRef 16 4), .skip false,
    .br .br 92]⟩

/-- `%GV-CELL` -/
def gvCell : Nat := 305
def gvCellF : Fn := ⟨16, [
    .fr (.enter 1), .fr (.slotSet 0 0), .skip false, .op (.li 4 536871168), .op (.shr 4 4 1), .op (.load 4 4 3), .fr (.slotSet 1 4), .op (.cmpImm 4 0),
    .br .beq 20, .br (.bnull 4) 20, .op (.objTag 4 4), .op (.cmpImm 4 2), .br .bne 20, .skip false, .fr (.slotRef 4 1), .br (.bnull 4) 33,
    .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 41, .br .br 25, .tls (.setMv 1), .op (.mov 16 19), .skip false, .skip true, .ret, .op (.cdr 4 4),
    .fr (.slotSet 2 4), .br (.bnull 4) 131, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 131, .br (.bnull 4) 100, .br .br 64, .op (.mov 4 19),
    .fr (.slotSet 2 4), .br (.bnull 4) 131, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 131, .br (.bnull 4) 100, .br .br 64, .fr (.push 5),
    .fr (.push 4), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 360, .op (.objRef 1 6 0), .op (.cmpImm 1 0),
    .br .beq 360, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3873, .op (.mov 4 16), .fr (.pop 5), .fr (.slotSet 2 4), .br (.bnull 4) 131,
    .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 131, .fr (.slotRef 4 2), .br (.bnull 4) 100, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 108,
    .op (.cdr 4 4), .br (.bnull 4) 100, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 108, .op (.cdr 4 4), .br (.bnull 4) 100, .op (.objTag 5 4),
    .op (.cmpImm 5 2), .br .bne 108, .op (.cdr 4 4), .br (.bnull 4) 100, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 108, .op (.cdr 4 4),
    .br (.bnull 4) 100, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 108, .op (.cdr 4 4), .br (.bnull 4) 100, .op (.objTag 5 4), .op (.cmpImm 5 2),
    .br .bne 108, .op (.car 4 4), .fr (.slotSet 3 4), .br (.bnull 4) 172, .br (.bnull 4) 145, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 151,
    .br .br 139, .op (.mov 4 19), .fr (.slotSet 3 4), .br (.bnull 4) 172, .br (.bnull 4) 145, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 151,
    .br .br 139, .fr (.push 5), .fr (.push 4), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 369,
    .op (.objRef 1 6 0), .op (.cmpImm 1 0), .br .beq 369, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3873, .op (.mov 4 16), .fr (.pop 5),
    .fr (.slotSet 3 4), .br (.bnull 4) 172, .br (.bnull 4) 145, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 151, .br .br 139, .op (.mov 4 19),
    .fr (.slotSet 3 4), .br (.bnull 4) 172, .fr (.slotRef 4 3), .br (.bnull 4) 145, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 151, .op (.car 4 4),
    .fr (.slotSet 4 4), .br (.bnull 4) 178, .op (.testImm 4 1), .br .bne 183, .br .br 178, .op (.mov 4 19), .fr (.slotSet 4 4), .br (.bnull 4) 178,
    .op (.testImm 4 1), .br .bne 183, .br .br 178, .fr (.push 5), .fr (.push 4), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3),
    .op (.testImm 6 1), .br .beq 378, .op (.objRef 1 6 0), .op (.cmpImm 1 0), .br .beq 378, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2),
    .call 3873, .op (.mov 4 16), .fr (.pop 5), .fr (.slotSet 4 4), .br (.bnull 4) 178, .op (.testImm 4 1), .br .bne 183, .br .br 178, .op (.mov 4 19),
    .fr (.slotSet 4 4), .br (.bnull 4) 178, .fr (.slotRef 16 4), .op (.testImm 16 1), .br .bne 183, .fr (.slotRef 0 0), .fr (.slotRef 1 1),
    .tls (.setNargs 2), .call 306, .br .br 356, .skip false, .fr (.slotRef 5 0), .fr (.push 5), .op (.mov 5 19), .fr (.push 5), .fr (.slotRef 2 4),
    .op (.arrayLen 2 2), .op (.li 5 2), .op (.bor 6 2 5), .op (.testImm 6 1), .br .bne 387, .chk .sub 2 2 5, .fr (.pop 1), .fr (.pop 0),
    .tls (.setNargs 3), .call 201, .op (.mov 4 16), .fr (.slotSet 5 4), .op (.mov 16 4), .op (.testImm 4 1), .br .bne 351, .skip false,
    .fr (.slotRef 5 4), .op (.mov 6 4), .op (.cmpImm 4 0), .br .blt 393, .op (.arrayLen 4 5), .op (.cmp 6 4), .br .bge 393, .op (.aref 4 5 6),
    .fr (.slotSet 6 4), .skip false, .fr (.slotRef 4 6), .br (.bnnull 4) 220, .op (.mov 4 19), .tls (.setMv 1), .br .br 346, .skip false,
    .fr (.slotRef 5 6), .br (.bnull 5) 234, .op (.objTag 6 5), .op (.cmpImm 6 2), .br .bne 242, .op (.car 5 5), .fr (.slotSet 8 5), .op (.mov 4 5),
    .br (.bnull 5) 271, .op (.objTag 6 5), .op (.cmpImm 6 2), .br .bne 278, .br .br 264, .op (.mov 5 19), .fr (.slotSet 8 5), .op (.mov 4 5),
    .br (.bnull 5) 271, .op (.objTag 6 5), .op (.cmpImm 6 2), .br .bne 278, .br .br 264, .fr (.push 6), .fr (.push 5), .op (.li 7 536878944),
    .op (.shr 7 7 1), .op (.load 7 7 3), .op (.testImm 7 1), .br .beq 403, .op (.objRef 1 7 0), .op (.cmpImm 1 0), .br .beq 403, .tls (.setMv 1),
    .fr (.pop 0), .tls (.setNargs 2), .call 3873, .op (.mov 5 16), .fr (.pop 6), .fr (.slotSet 8 5), .op (.mov 4 5), .br (.bnull 5) 271,
    .op (.objTag 6 4), .op (.cmpImm 6 2), .br .bne 278, .op (.car 4 4), .fr (.slotRef 5 0), .op (.cmp 4 5), .br .bne 302, .fr (.slotRef 4 8),
    .tls (.setMv 1), .br .br 346, .op (.mov 4 19), .fr (.slotRef 5 0), .op (.cmp 4 5), .br .bne 302, .fr (.slotRef 4 8), .tls (.setMv 1), .br .br 346,
    .fr (.push 5), .fr (.push 6), .fr (.push 4), .op (.li 7 536878944), .op (.shr 7 7 1), .op (.load 7 7 3), .op (.testImm 7 1), .br .beq 414,
    .op (.objRef 1 7 0), .op (.cmpImm 1 0), .br .beq 414, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2), .call 3873, .op (.mov 4 16), .fr (.pop 6),
    .fr (.pop 5), .fr (.slotRef 5 0), .op (.cmp 4 5), .br .bne 302, .fr (.slotRef 4 8), .tls (.setMv 1), .br .br 346, .skip false, .fr (.slotRef 4 6),
    .br (.bnull 4) 316, .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 324, .op (.cdr 4 4), .fr (.slotSet 6 4), .yield, .fr (.slotRef 4 6),
    .br (.bnnull 4) 220, .op (.mov 4 19), .tls (.setMv 1), .br .br 346, .op (.mov 4 19), .fr (.slotSet 6 4), .yield, .fr (.slotRef 4 6),
    .br (.bnnull 4) 220, .op (.mov 4 19), .tls (.setMv 1), .br .br 346, .fr (.push 5), .fr (.push 4), .op (.li 6 536878944), .op (.shr 6 6 1),
    .op (.load 6 6 3), .op (.testImm 6 1), .br .beq 425, .op (.objRef 1 6 0), .op (.cmpImm 1 0), .br .beq 425, .tls (.setMv 1), .fr (.pop 0),
    .tls (.setNargs 2), .call 3873, .op (.mov 4 16), .fr (.pop 5), .fr (.slotSet 6 4), .yield, .fr (.slotRef 4 6), .br (.bnnull 4) 220, .op (.mov 4 19),
    .tls (.setMv 1), .tls (.setMv 1), .op (.mov 16 4), .skip false, .skip false, .br .br 355, .fr (.slotRef 0 0), .fr (.slotRef 1 1),
    .tls (.setNargs 2), .call 306, .skip false, .skip false, .skip false, .skip true, .ret, .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098),
    .op (.li 2 188207090), .tls (.setNargs 3), .call 9927, .op (.mov 1 16), .fr (.pop 5), .br .br 52, .fr (.push 5), .op (.li 0 0),
    .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3), .call 9927, .op (.mov 1 16), .fr (.pop 5), .br .br 119, .fr (.push 5),
    .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3), .call 9927, .op (.mov 1 16), .fr (.pop 5), .br .br 162,
    .op (.mov 0 2), .op (.mov 1 5), .tls (.setNargs 2), .call 3221, .op (.mov 2 16), .br .br 195, .fr (.push 5), .fr (.push 6), .op (.mov 0 5),
    .op (.mov 1 6), .tls (.setNargs 2), .call 3870, .op (.mov 4 16), .fr (.pop 6), .fr (.pop 5), .br .br 213, .fr (.push 5), .fr (.push 6),
    .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3), .call 9927, .op (.mov 1 16), .fr (.pop 6), .fr (.pop 5),
    .br .br 253, .fr (.push 5), .fr (.push 6), .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090), .tls (.setNargs 3), .call 9927,
    .op (.mov 1 16), .fr (.pop 6), .fr (.pop 5), .br .br 290, .fr (.push 5), .op (.li 0 0), .op (.li 1 501257098), .op (.li 2 188207090),
    .tls (.setNargs 3), .call 9927, .op (.mov 1 16), .fr (.pop 5), .br .br 335]⟩

/-- `%HT-HASH` -/
def htHash : Nat := 201
def htHashF : Fn := ⟨16, [
    .fr (.enter 3), .tls (.getNargs 4), .op (.cmpImm 4 6), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 581303314),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .fr (.slotSet 1 1), .fr (.slotSet 2 2),
    .skip false, .fr (.slotSet 3 0), .fr (.slotSet 4 1), .op (.mov 4 2), .fr (.slotSet 5 2), .skip false, .skip false, .fr (.slotRef 5 3),
    .fr (.slotSet 7 5), .fr (.slotRef 5 4), .fr (.slotSet 8 5), .fr (.slotRef 5 5), .fr (.slotSet 9 5), .fr (.slotRef 16 8), .br (.bnull 16) 59,
    .fr (.slotRef 16 8), .op (.li 5 3735883785), .op (.cmp 16 5), .br .beq 59, .fr (.slotRef 16 8), .fr (.push 16), .var .none (.li 5 32891401),
    .fr (.pop 16), .op (.cmp 16 5), .br .bne 59, .skip false, .fr (.slotRef 0 7), .op (.li 1 0), .tls (.setNargs 2), .call 205, .op (.mov 5 16),
    .fr (.push 5), .fr (.slotRef 6 9), .fr (.pop 5), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 1000, .op (.band 5 5 6), .tls (.setMv 1),
    .op (.mov 16 5), .skip false, .br .br 996, .fr (.slotRef 16 7), .op (.testImm 16 1), .br .bne 145, .skip false, .fr (.slotRef 5 7),
    .op (.testImm 5 1), .br .bne 1006, .op (.cmpImm 5 0), .br .bge 88, .skip false, .fr (.slotRef 6 7), .fr (.slotSet 11 6), .op (.testImm 6 1),
    .br .bne 82, .op (.li 5 0), .fr (.push 5), .fr (.pop 5), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 1014, .chk .sub 5 5 6, .skip false,
    .br .br 89, .fr (.slotRef 0 11), .tls (.setNargs 1), .call 3121, .op (.mov 5 16), .skip false, .br .br 89, .fr (.slotRef 5 7), .fr (.slotSet 10 5),
    .skip false, .fr (.push 5), .op (.mov 6 5), .op (.testImm 5 1), .br .beq 103, .op (.mov 0 5), .op (.li 1 18446744073709551600), .fr (.push 5),
    .tls (.setNargs 2), .call 2074, .op (.mov 6 16), .fr (.pop 5), .br .br 107, .op (.sar 6 6 8), .op (.li 8 2), .op (.neg 8 8), .op (.band 6 6 8),
    .fr (.pop 5), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 1021, .op (.bxor 5 5 6), .fr (.push 5), .fr (.slotRef 6 10), .op (.testImm 6 1),
    .br .beq 124, .op (.mov 0 6), .op (.li 1 18446744073709551584), .fr (.push 5), .tls (.setNargs 2), .call 2074, .op (.mov 6 16), .fr (.pop 5),
    .br .br 128, .op (.sar 6 6 16), .op (.li 8 2), .op (.neg 8 8), .op (.band 6 6 8), .fr (.pop 5), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 1027,
    .op (.bxor 5 5 6), .fr (.push 5), .fr (.slotRef 6 9), .fr (.pop 5), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 1033, .op (.band 5 5 6),
    .tls (.setMv 1), .op (.mov 16 5), .skip false, .skip false, .br .br 996, .fr (.slotRef 16 8), .br (.bnull 16) 402, .skip false, .fr (.slotRef 5 7),
    .fr (.slotSet 10 5), .op (.consp 16 5), .br (.bnull 16) 156, .op (.mov 16 19), .skip false, .br (.bnull 16) 402, .br .br 300, .fr (.slotRef 16 10),
    .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 167, .op (.objSubtag 5 16), .op (.cmpImm 5 98), .br .bne 167, .op (.li 16 3735883785), .skip false,
    .br (.bnull 16) 402, .br .br 300, .fr (.slotRef 16 10), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 181, .op (.objSubtag 5 16),
    .op (.cmpImm 5 38), .br .beq 175, .br .br 181, .op (.li 16 3735883785), .br (.bnull 16) 181, .op (.li 16 3735883785), .skip false,
    .br (.bnull 16) 402, .br .br 300, .fr (.slotRef 16 10), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 195, .op (.objSubtag 5 16),
    .op (.cmpImm 5 42), .br .beq 189, .br .br 195, .op (.li 16 3735883785), .br (.bnull 16) 195, .op (.li 16 3735883785), .skip false,
    .br (.bnull 16) 402, .br .br 300, .fr (.slotRef 16 10), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 297, .op (.objSubtag 5 16),
    .op (.cmpImm 5 98), .br .beq 222, .op (.cmpImm 5 38), .br .beq 222, .op (.cmpImm 5 42), .br .beq 222, .op (.cmpImm 5 104), .br .bne 297,
    .op (.objRef 16 16 6), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 297, .op (.objSubtag 5 16), .op (.cmpImm 5 98), .br .beq 222,
    .op (.cmpImm 5 38), .br .beq 222, .op (.cmpImm 5 42), .br .beq 222, .op (.cmpImm 5 104), .br .beq 208, .br .br 297, .op (.li 16 3735883785),
    .br (.bnull 16) 297, .skip false, .fr (.slotRef 6 10), .fr (.slotSet 11 6), .op (.li 6 0), .fr (.slotSet 12 6), .skip false, .fr (.slotRef 7 11),
    .op (.objSubtag 6 7), .fr (.slotSet 13 6), .op (.cmpImm 6 34), .br .beq 237, .op (.cmpImm 6 38), .br .bne 246, .fr (.slotRef 6 11),
    .fr (.slotRef 7 12), .op (.cmpImm 7 0), .br .blt 1039, .op (.arrayLen 8 6), .op (.cmp 7 8), .br .bge 1039, .op (.u8ref 16 6 7), .br .br 284,
    .fr (.slotRef 16 13), .op (.cmpImm 16 42), .br .bne 256, .fr (.push 5), .fr (.slotRef 0 11), .fr (.slotRef 1 12), .tls (.setNargs 2), .call 50,
    .fr (.pop 5), .br .br 284, .fr (.slotRef 16 13), .op (.cmpImm 16 46), .br .bne 266, .fr (.push 5), .fr (.slotRef 0 11), .fr (.slotRef 1 12),
    .tls (.setNargs 2), .call 50, .fr (.pop 5), .br .br 284, .fr (.slotRef 16 13), .op (.cmpImm 16 48), .br .bne 276, .fr (.push 5),
    .fr (.slotRef 0 11), .fr (.slotRef 1 12), .tls (.setNargs 2), .call 58, .fr (.pop 5), .br .br 284, .fr (.slotRef 6 11), .fr (.slotRef 7 12),
    .op (.cmpImm 7 0), .br .blt 1050, .op (.arrayLen 8 6), .op (.cmp 7 8), .br .bge 1050, .op (.aref 16 6 7), .skip false, .skip false, .op (.li 5 2),
    .op (.cmp 16 5), .br .beq 293, .op (.mov 16 19), .skip false, .br (.bnull 16) 402, .br .br 300, .op (.li 16 3735883785), .skip false,
    .br (.bnull 16) 402, .br .br 300, .op (.mov 16 19), .skip false, .br (.bnull 16) 402, .fr (.slotRef 16 7), .op (.objTag 5 16), .op (.cmpImm 5 18),
    .br .bne 336, .op (.objSubtag 5 16), .op (.cmpImm 5 98), .br .beq 327, .op (.cmpImm 5 38), .br .beq 327, .op (.cmpImm 5 42), .br .beq 327,
    .op (.cmpImm 5 104), .br .bne 336, .op (.objRef 16 16 6), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 336, .op (.objSubtag 5 16),
    .op (.cmpImm 5 98), .br .beq 327, .op (.cmpImm 5 38), .br .beq 327, .op (.cmpImm 5 42), .br .beq 327, .op (.cmpImm 5 104), .br .beq 313,
    .br .br 336, .op (.li 16 3735883785), .br (.bnull 16) 336, .fr (.slotRef 16 7), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 402,
    .op (.objSubtag 5 16), .op (.cmpImm 5 104), .br .bne 402, .skip false, .fr (.slotRef 0 7), .tls (.setNargs 1), .call 2893, .op (.mov 5 16),
    .fr (.slotSet 10 5), .op (.mov 16 5), .op (.objTag 5 5), .op (.cmpImm 5 18), .br .bne 368, .op (.objSubtag 5 16), .op (.cmpImm 5 98), .br .beq 371,
    .op (.cmpImm 5 38), .br .beq 371, .op (.cmpImm 5 42), .br .beq 371, .op (.cmpImm 5 104), .br .bne 368, .op (.objRef 16 16 6), .op (.objTag 5 16),
    .op (.cmpImm 5 18), .br .bne 368, .op (.objSubtag 5 16), .op (.cmpImm 5 98), .br .beq 371, .op (.cmpImm 5 38), .br .beq 371, .op (.cmpImm 5 42),
    .br .beq 371, .op (.cmpImm 5 104), .br .beq 355, .op (.li 16 18446744072861067614), .skip false, .br .br 996, .op (.li 16 3735883785),
    .br (.bnull 16) 399, .fr (.slotRef 16 10), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 383, .op (.objSubtag 5 16), .op (.cmpImm 5 104),
    .br .bne 383, .op (.li 16 18446744072861067614), .skip false, .br .br 996, .skip false, .fr (.slotRef 5 10), .fr (.slotSet 11 5),
    .op (.li 5 3735883785), .fr (.slotSet 12 5), .fr (.slotRef 5 9), .fr (.slotSet 13 5), .fr (.slotRef 16 11), .fr (.slotSet 3 16),
    .fr (.slotRef 16 12), .fr (.slotSet 4 16), .fr (.slotSet 5 5), .op (.mov 16 19), .skip false, .yield, .br .br 23, .op (.li 16 18446744072861067614),
    .skip false, .br .br 996, .skip false, .fr (.slotRef 5 7), .fr (.slotSet 10 5), .op (.consp 16 5), .br (.bnull 16) 416, .op (.mov 16 19),
    .skip false, .br (.bnull 16) 777, .fr (.slotRef 16 8), .br (.bnull 16) 775, .op (.li 16 124), .op (.cmpImm 16 64), .br .ble 606, .br .br 590,
    .fr (.slotRef 16 10), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 432, .op (.objSubtag 5 16), .op (.cmpImm 5 98), .br .bne 432,
    .op (.li 16 3735883785), .skip false, .br (.bnull 16) 777, .fr (.slotRef 16 8), .br (.bnull 16) 775, .op (.li 16 124), .op (.cmpImm 16 64),
    .br .ble 606, .br .br 590, .fr (.slotRef 16 10), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 451, .op (.objSubtag 5 16), .op (.cmpImm 5 38),
    .br .beq 440, .br .br 451, .op (.li 16 3735883785), .br (.bnull 16) 451, .op (.li 16 3735883785), .skip false, .br (.bnull 16) 777,
    .fr (.slotRef 16 8), .br (.bnull 16) 775, .op (.li 16 124), .op (.cmpImm 16 64), .br .ble 606, .br .br 590, .fr (.slotRef 16 10),
    .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 470, .op (.objSubtag 5 16), .op (.cmpImm 5 42), .br .beq 459, .br .br 470, .op (.li 16 3735883785),
    .br (.bnull 16) 470, .op (.li 16 3735883785), .skip false, .br (.bnull 16) 777, .fr (.slotRef 16 8), .br (.bnull 16) 775, .op (.li 16 124),
    .op (.cmpImm 16 64), .br .ble 606, .br .br 590, .fr (.slotRef 16 10), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 582, .op (.objSubtag 5 16),
    .op (.cmpImm 5 98), .br .beq 497, .op (.cmpImm 5 38), .br .beq 497, .op (.cmpImm 5 42), .br .beq 497, .op (.cmpImm 5 104), .br .bne 582,
    .op (.objRef 16 16 6), .op (.objTag 5 16), .op (.cmpImm 5 18), .br .bne 582, .op (.objSubtag 5 16), .op (.cmpImm 5 98), .br .beq 497,
    .op (.cmpImm 5 38), .br .beq 497, .op (.cmpImm 5 42), .br .beq 497, .op (.cmpImm 5 104), .br .beq 483, .br .br 582, .op (.li 16 3735883785),
    .br (.bnull 16) 582, .skip false, .fr (.slotRef 6 10), .fr (.slotSet 11 6), .op (.li 6 0), .fr (.slotSet 12 6), .skip false, .fr (.slotRef 7 11),
    .op (.objSubtag 6 7), .fr (.slotSet 13 6), .op (.cmpImm 6 34), .br .beq 512, .op (.cmpImm 6 38), .br .bne 521, .fr (.slotRef 6 11),
    .fr (.slotRef 7 12), .op (.cmpImm 7 0), .br .blt 1061, .op (.arrayLen 8 6), .op (.cmp 7 8), .br .bge 1061, .op (.u8ref 16 6 7), .br .br 559,
    .fr (.slotRef 16 13), .op (.cmpImm 16 42), .br .bne 531, .fr (.push 5), .fr (.slotRef 0 11), .fr (.slotRef 1 12), .tls (.setNargs 2), .call 50,
    .fr (.pop 5), .br .br 559, .fr (.slotRef 16 13), .op (.cmpImm 16 46), .br .bne 541, .fr (.push 5), .fr (.slotRef 0 11), .fr (.slotRef 1 12),
    .tls (.setNargs 2), .call 50, .fr (.pop 5), .br .br 559, .fr (.slotRef 16 13), .op (.cmpImm 16 48), .br .bne 551, .fr (.push 5),
    .fr (.slotRef 0 11), .fr (.slotRef 1 12), .tls (.setNargs 2), .call 58, .fr (.pop 5), .br .br 559, .fr (.slotRef 6 11), .fr (.slotRef 7 12),
    .op (.cmpImm 7 0), .br .blt 1072, .op (.arrayLen 8 6), .op (.cmp 7 8), .br .bge 1072, .op (.aref 16 6 7), .skip false, .skip false, .op (.li 5 2),
    .op (.cmp 16 5), .br .beq 573, .op (.mov 16 19), .skip false, .br (.bnull 16) 777, .fr (.slotRef 16 8), .br (.bnull 16) 775, .op (.li 16 124),
    .op (.cmpImm 16 64), .br .ble 606, .br .br 590, .op (.li 16 3735883785), .skip false, .br (.bnull 16) 777, .fr (.slotRef 16 8), .br (.bnull 16) 775,
    .op (.li 16 124), .op (.cmpImm 16 64), .br .ble 606, .br .br 590, .op (.mov 16 19), .skip false, .br (.bnull 16) 777, .fr (.slotRef 16 8),
    .br (.bnull 16) 775, .op (.li 16 124), .op (.cmpImm 16 64), .br .ble 606, .skip false, .fr (.slotRef 0 7), .tls (.setNargs 1), .call 200,
    .op (.mov 5 16), .fr (.push 5), .fr (.slotRef 6 9), .fr (.pop 5), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 1083, .op (.band 5 5 6),
    .tls (.setMv 1), .op (.mov 16 5), .skip false, .br .br 996, .skip false, .op (.li 5 2324794), .fr (.slotSet 10 5), .skip false, .fr (.slotRef 6 7),
    .fr (.slotSet 13 6), .op (.consp 5 6), .br (.bnull 5) 629, .fr (.push 6), .op (.li 6 536878944), .op (.shr 6 6 1), .op (.load 6 6 3),
    .op (.testImm 6 1), .br .beq 1089, .op (.objRef 1 6 24), .op (.cmpImm 1 0), .br .beq 1089, .tls (.setMv 1), .fr (.pop 0), .tls (.setNargs 2),
    .call 3873, .op (.mov 5 16), .br .br 643, .fr (.slotRef 5 13), .op (.objTag 6 5), .op (.cmpImm 6 18), .br .bne 641, .op (.objSubtag 6 5),
    .op (.cmpImm 6 104), .br .bne 641, .op (.mov 0 5), .tls (.setNargs 1), .call 2788, .op (.mov 5 16), .br .br 643, .fr (.slotRef 5 13),
    .op (.arrayLen 5 5), .skip false, .fr (.slotSet 11 5), .op (.li 5 0), .fr (.slotSet 12 5), .fr (.slotRef 16 12), .fr (.slotRef 5 11),
    .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 1098, .op (.cmp 16 5), .br .blt 656, .tls (.setMv 1), .br .br 761, .fr (.slotRef 16 10),
    .op (.testImm 16 1), .br .beq 664, .op (.mov 0 16), .op (.li 1 10), .tls (.setNargs 2), .call 2074, .br .br 674, .op (.mov 6 16),
    .op (.shl 16 16 5), .op (.mov 5 16), .op (.sar 5 5 5), .op (.cmp 5 6), .br .beq 674, .op (.mov 0 6), .op (.li 1 10), .tls (.setNargs 2), .call 2074,
    .fr (.push 16), .fr (.slotRef 5 10), .fr (.pop 16), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 1105, .chk .sub 16 16 5, .fr (.push 16),
    .skip false, .fr (.slotRef 6 7), .fr (.slotSet 13 6), .fr (.slotRef 6 12), .fr (.slotSet 14 6), .skip false, .fr (.slotRef 7 13),
    .op (.objSubtag 6 7), .fr (.slotSet 15 6), .op (.cmpImm 6 34), .br .beq 695, .op (.cmpImm 6 38), .br .bne 704, .fr (.slotRef 6 13),
    .fr (.slotRef 7 14), .op (.cmpImm 7 0), .br .blt 1110, .op (.arrayLen 5 6), .op (.cmp 7 5), .br .bge 1110, .op (.u8ref 5 6 7), .br .br 739,
    .fr (.slotRef 5 15), .op (.cmpImm 5 42), .br .bne 713, .fr (.slotRef 0 13), .fr (.slotRef 1 14), .tls (.setNargs 2), .call 50, .op (.mov 5 16),
    .br .br 739, .fr (.slotRef 5 15), .op (.cmpImm 5 46), .br .bne 722, .fr (.slotRef 0 13), .fr (.slotRef 1 14), .tls (.setNargs 2), .call 50,
    .op (.mov 5 16), .br .br 739, .fr (.slotRef 5 15), .op (.cmpImm 5 48), .br .bne 731, .fr (.slotRef 0 13), .fr (.slotRef 1 14), .tls (.setNargs 2),
    .call 58, .op (.mov 5 16), .br .br 739, .fr (.slotRef 6 13), .fr (.slotRef 7 14), .op (.cmpImm 7 0), .br .blt 1120, .op (.arrayLen 5 6),
    .op (.cmp 7 5), .br .bge 1120, .op (.aref 5 6 7), .skip false, .skip false, .fr (.pop 16), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 1130,
    .chk .add 16 16 5, .op (.li 5 8388606), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 1135, .op (.band 16 16 5), .fr (.slotSet 10 16),
    .fr (.slotRef 16 12), .op (.li 5 2), .op (.bor 6 16 5), .op (.testImm 6 1), .br .bne 1140, .chk .add 16 16 5, .fr (.slotSet 12 16), .yield,
    .br .br 647, .skip false, .fr (.slotRef 5 10), .fr (.push 5), .fr (.slotRef 6 9), .fr (.pop 5), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 1147,
    .op (.band 5 5 6), .tls (.setMv 1), .op (.mov 16 5), .skip false, .skip false, .br .br 996, .op (.li 16 18446744072861067614), .br .br 996,
    .fr (.slotRef 16 7), .op (.li 5 255), .op (.band 16 16 5), .op (.li 5 5), .op (.bxor 16 16 5), .op (.test 16 16), .br .bne 798, .skip false,
    .fr (.slotRef 5 7), .op (.sar 5 5 7), .fr (.push 5), .fr (.slotRef 6 9), .fr (.pop 5), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 1153,
    .op (.band 5 5 6), .tls (.setMv 1), .op (.mov 16 5), .skip false, .br .br 996, .fr (.slotRef 16 7), .br (.bnnull 16) 803, .tls (.setMv 1),
    .op (.li 16 34), .br .br 996, .fr (.slotRef 16 7), .op (.li 5 3735883785), .op (.cmp 16 5), .br .bne 810, .tls (.setMv 1), .op (.li 16 38),
    .br .br 996, .fr (.slotRef 0 7), .tls (.setNargs 1), .call 3477, .br (.bnull 16) 830, .skip false, .fr (.slotRef 0 7), .tls (.setNargs 1),
    .call 3481, .op (.mov 5 16), .fr (.push 5), .fr (.slotRef 6 9), .fr (.pop 5), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 1159,
    .op (.band 5 5 6), .tls (.setMv 1), .op (.mov 16 5), .skip false, .br .br 996, .fr (.slotRef 0 7), .tls (.setNargs 1), .call 3478,
    .br (.bnull 16) 850, .skip false, .fr (.slotRef 0 7), .tls (.setNargs 1), .call 3479, .op (.mov 5 16), .fr (.push 5), .fr (.slotRef 6 9),
    .fr (.pop 5), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 1165, .op (.band 5 5 6), .tls (.setMv 1), .op (.mov 16 5), .skip false, .br .br 996,
    .fr (.slotRef 16 7), .br (.bnull 16) 863, .op (.objTag 5 16), .op (.cmpImm 5 2), .br .bne 863, .fr (.slotRef 16 8), .br (.bnull 16) 913,
    .fr (.slotRef 16 7), .br (.bnull 16) 913, .op (.objTag 5 16), .op (.cmpImm 5 2), .br .bne 913, .br .br 896, .fr (.slotRef 5 7),
    .op (.objSubtag 16 5), .op (.testImm 16 1), .br .bne 1171, .op (.cmpImm 16 166), .br .bne 889, .skip false, .fr (.slotRef 6 7), .op (.li 7 0),
    .op (.cmpImm 7 0), .br .blt 1177, .op (.arrayLen 5 6), .op (.cmp 7 5), .br .bge 1177, .op (.objRef 5 6 0), .fr (.push 5), .fr (.slotRef 6 9),
    .fr (.pop 5), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 1187, .op (.band 5 5 6), .tls (.setMv 1), .op (.mov 16 5), .skip false, .br .br 996,
    .fr (.slotRef 16 8), .br (.bnull 16) 913, .fr (.slotRef 16 7), .br (.bnull 16) 913, .op (.objTag 5 16), .op (.cmpImm 5 2), .br .bne 913,
    .skip false, .fr (.slotRef 0 7), .op (.li 1 0), .tls (.setNargs 2), .call 212, .op (.mov 5 16), .fr (.push 5), .fr (.slotRef 6 9), .fr (.pop 5),
    .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 1193, .op (.band 5 5 6), .tls (.setMv 1), .op (.mov 16 5), .skip false, .br .br 996,
    .fr (.slotRef 16 8), .br (.bnull 16) 938, .fr (.slotRef 0 7), .tls (.setNargs 1), .call 1168, .br (.bnull 16) 938, .skip false, .fr (.slotRef 0 7),
    .tls (.setNargs 1), .call 1188, .op (.mov 5 16), .fr (.slotSet 10 5), .fr (.slotRef 5 8), .fr (.slotSet 11 5), .fr (.slotRef 5 9),
    .fr (.slotSet 12 5), .fr (.slotRef 16 10), .fr (.slotSet 3 16), .fr (.slotRef 16 11), .fr (.slotSet 4 16), .fr (.slotSet 5 5), .op (.mov 16 19),
    .skip false, .yield, .br .br 23, .fr (.slotRef 0 7), .tls (.setNargs 1), .call 2004, .br (.bnull 16) 972, .skip false, .fr (.push 5),
    .fr (.slotRef 0 7), .tls (.setNargs 1), .call 2005, .op (.mov 0 16), .fr (.pop 5), .br (.bnull 0) 952, .fr (.slotRef 0 7), .br .br 958,
    .fr (.push 5), .fr (.slotRef 0 7), .tls (.setNargs 1), .call 741, .op (.mov 0 16), .fr (.pop 5), .tls (.setNargs 1), .call 206, .op (.mov 5 16),
    .fr (.push 5), .fr (.slotRef 6 9), .fr (.pop 5), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 1199, .op (.band 5 5 6), .tls (.setMv 1),
    .op (.mov 16 5), .skip false, .br .br 996, .fr (.slotRef 16 8), .br (.bnull 16) 995, .fr (.slotRef 0 7), .tls (.setNargs 1), .call 3270,
    .br (.bnull 16) 995, .skip false, .fr (.slotRef 0 7), .op (.li 1 0), .tls (.setNargs 2), .call 210, .op (.mov 5 16), .fr (.push 5),
    .fr (.slotRef 6 9), .fr (.pop 5), .op (.bor 7 5 6), .op (.testImm 7 1), .br .bne 1205, .op (.band 5 5 6), .tls (.setMv 1), .op (.mov 16 5),
    .skip false, .br .br 996, .op (.li 16 18446744072861067614), .skip false, .skip false, .skip true, .ret, .op (.mov 0 5), .op (.mov 1 6),
    .tls (.setNargs 2), .call 3224, .op (.mov 5 16), .br .br 55, .op (.mov 0 5), .op (.li 1 0), .fr (.push 5), .tls (.setNargs 2), .call 3244,
    .fr (.pop 5), .br (.bnull 16) 88, .br .br 68, .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3221, .op (.mov 5 16), .skip false,
    .br .br 89, .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3226, .op (.mov 5 16), .br .br 112, .op (.mov 0 5), .op (.mov 1 6),
    .tls (.setNargs 2), .call 3226, .op (.mov 5 16), .br .br 133, .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3224, .op (.mov 5 16),
    .br .br 140, .fr (.push 5), .fr (.push 6), .fr (.push 7), .op (.mov 0 6), .op (.mov 1 7), .tls (.setNargs 2), .call 3870, .fr (.pop 7),
    .fr (.pop 6), .fr (.pop 5), .br .br 284, .fr (.push 5), .fr (.push 6), .fr (.push 7), .op (.mov 0 6), .op (.mov 1 7), .tls (.setNargs 2),
    .call 3870, .fr (.pop 7), .fr (.pop 6), .fr (.pop 5), .br .br 284, .fr (.push 5), .fr (.push 6), .fr (.push 7), .op (.mov 0 6), .op (.mov 1 7),
    .tls (.setNargs 2), .call 3870, .fr (.pop 7), .fr (.pop 6), .fr (.pop 5), .br .br 559, .fr (.push 5), .fr (.push 6), .fr (.push 7), .op (.mov 0 6),
    .op (.mov 1 7), .tls (.setNargs 2), .call 3870, .fr (.pop 7), .fr (.pop 6), .fr (.pop 5), .br .br 559, .op (.mov 0 5), .op (.mov 1 6),
    .tls (.setNargs 2), .call 3224, .op (.mov 5 16), .br .br 602, .fr (.push 5), .op (.li 0 48), .op (.li 1 21176252), .op (.li 2 188207090),
    .tls (.setNargs 3), .call 9927, .op (.mov 1 16), .fr (.pop 5), .br .br 624, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3247,
    .br (.bnull 16) 656, .tls (.setMv 1), .br .br 761, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3221, .br .br 681, .fr (.push 6),
    .fr (.push 7), .op (.mov 0 6), .op (.mov 1 7), .tls (.setNargs 2), .call 3870, .op (.mov 5 16), .fr (.pop 7), .fr (.pop 6), .br .br 739,
    .fr (.push 6), .fr (.push 7), .op (.mov 0 6), .op (.mov 1 7), .tls (.setNargs 2), .call 3870, .op (.mov 5 16), .fr (.pop 7), .fr (.pop 6),
    .br .br 739, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .br .br 746, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2),
    .call 3224, .br .br 751, .op (.mov 0 16), .op (.mov 1 5), .tls (.setNargs 2), .call 3217, .fr (.slotSet 12 16), .yield, .br .br 647, .op (.mov 0 5),
    .op (.mov 1 6), .tls (.setNargs 2), .call 3224, .op (.mov 5 16), .br .br 770, .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3224,
    .op (.mov 5 16), .br .br 794, .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3224, .op (.mov 5 16), .br .br 826, .op (.mov 0 5),
    .op (.mov 1 6), .tls (.setNargs 2), .call 3224, .op (.mov 5 16), .br .br 846, .op (.mov 0 16), .op (.li 1 166), .tls (.setNargs 2), .call 3248,
    .br (.bnull 16) 889, .br .br 869, .fr (.push 6), .fr (.push 7), .op (.mov 0 6), .op (.mov 1 7), .tls (.setNargs 2), .call 3870, .op (.mov 5 16),
    .fr (.pop 7), .fr (.pop 6), .br .br 878, .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3224, .op (.mov 5 16), .br .br 885,
    .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3224, .op (.mov 5 16), .br .br 909, .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2),
    .call 3224, .op (.mov 5 16), .br .br 968, .op (.mov 0 5), .op (.mov 1 6), .tls (.setNargs 2), .call 3224, .op (.mov 5 16), .br .br 991]⟩

/-- `%GC-REGION-CELL` -/
def regionCell : Nat := 364
def regionCellF : Fn := ⟨0, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 277492624),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .op (.li 16 536879088), .op (.shr 16 16 1), .op (.load 16 16 2),
    .op (.shl 16 16 1), .op (.testImm 16 1), .br .bne 38, .op (.cmpImm 16 0), .br .bne 24, .op (.li 16 536878608), .br .br 35, .tls (.cpuRef 16 16),
    .op (.li 4 16), .op (.bor 5 16 4), .op (.testImm 5 1), .br .bne 45, .chk .mul 16 16 4, .op (.li 4 536878608), .op (.bor 5 16 4), .op (.testImm 5 1),
    .br .bne 50, .chk .add 16 16 4, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3248,
    .br (.bnull 16) 24, .op (.li 16 536878608), .br .br 35, .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3219, .br .br 30,
    .op (.mov 0 16), .op (.mov 1 4), .tls (.setNargs 2), .call 3217, .br .br 35]⟩

/-- `%THR-PAGE` -/
def thrPage : Nat := 4606
def thrPageF : Fn := ⟨8, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 251345700),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .skip false, .tls (.setNargs 0), .call 4604, .op (.mov 0 16),
    .tls (.setNargs 1), .call 416, .op (.mov 4 16), .fr (.slotSet 0 4), .fr (.slotRef 16 0), .op (.testImm 16 1), .br .bne 100, .op (.cmpImm 16 0),
    .br .ble 29, .fr (.slotRef 16 0), .br .br 96, .tls (.setNargs 0), .call 4605, .op (.mov 0 16), .tls (.setNargs 1), .call 4487, .skip false,
    .tls (.setNargs 0), .call 4604, .op (.mov 0 16), .tls (.setNargs 1), .call 416, .op (.mov 4 16), .fr (.slotSet 1 4), .fr (.slotRef 16 1),
    .op (.testImm 16 1), .br .bne 107, .op (.cmpImm 16 0), .br .ble 54, .tls (.setNargs 0), .call 4605, .op (.mov 0 16), .tls (.setNargs 1), .call 4488,
    .fr (.slotRef 16 1), .br .br 95, .skip false, .op (.li 0 2260992), .sys .mapS, .op (.mov 4 0), .fr (.slotSet 2 4), .fr (.slotRef 16 2),
    .op (.testImm 16 1), .br .bne 113, .op (.cmpImm 16 8192), .br .bge 71, .tls (.setNargs 0), .call 4605, .op (.mov 0 16), .tls (.setNargs 1),
    .call 4488, .op (.li 16 0), .br .br 94, .fr (.slotRef 4 2), .fr (.push 4), .fr (.slotRef 1 2), .op (.li 4 16384), .op (.bor 5 1 4),
    .op (.testImm 5 1), .br .bne 119, .chk .add 1 1 4, .fr (.pop 0), .tls (.setNargs 2), .call 4429, .tls (.setNargs 0), .call 4604, .op (.mov 0 16),
    .fr (.slotRef 1 2), .tls (.setNargs 2), .call 417, .tls (.setNargs 0), .call 4605, .op (.mov 0 16), .tls (.setNargs 1), .call 4488,
    .fr (.slotRef 16 2), .skip false, .skip false, .skip false, .tls (.setMv 1), .skip true, .ret, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2),
    .call 3245, .br (.bnull 16) 29, .fr (.slotRef 16 0), .br .br 96, .op (.mov 0 16), .op (.li 1 0), .tls (.setNargs 2), .call 3245, .br (.bnull 16) 54,
    .br .br 47, .op (.mov 0 16), .op (.li 1 8192), .tls (.setNargs 2), .call 3244, .br (.bnull 16) 71, .br .br 64, .op (.mov 0 1), .op (.mov 1 4),
    .tls (.setNargs 2), .call 3217, .op (.mov 1 16), .br .br 79]⟩

/-- `%THR-PAGE-SLOT` -/
def thrPageSlot : Nat := 4604
def thrPageSlotF : Fn := ⟨0, [
    .fr (.enter 0), .tls (.getNargs 4), .op (.cmpImm 4 0), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 200459622),
    .fr (.pop 1), .tls (.setNargs 2), .call 3885, .op (.mov 16 19), .skip true, .ret, .op (.li 16 536877904), .tls (.setMv 1), .skip true, .ret]⟩

/-- All of them. -/
def all : List (Nat × Fn) := [(region0, region0F), (region, regionF), (read64, read64F), (write64, write64F), (metaScale, metaScaleF), (metaWrite, metaWriteF), (thrTable, thrTableF), (thrRec, thrRecF), (coMax, coMaxF), (coGet, coGetF), (coSet, coSetF), (coSaveArea, coSaveAreaF), (coScanEntry, coScanEntryF), (coStackTop, coStackTopF), (coState, coStateF), (coWindow, coWindowF), (coDelta, coDeltaF), (coStarted, coStartedF), (onMain, onMainF), (coParked, coParkedF), (coRunning, coRunningF), (coEnter, coEnterF), (coTransfer, coTransferF), (gvRefFill, gvRefFillF), (dynbAddr, dynbAddrF), (gvSetC, gvSetCF), (gvSet, gvSetF), (gvMemoCell, gvMemoCellF), (gvCell, gvCellF), (htHash, htHashF), (regionCell, regionCellF), (thrPage, thrPageF), (thrPageSlot, thrPageSlotF)]

end Mvmproof.Co
