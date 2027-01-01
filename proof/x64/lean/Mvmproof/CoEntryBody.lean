import Mvmproof.Program

/-! Made by `tools/fnlit.py` from a dump of the image; `imgcheck` compares it with the image. -/
namespace Mvmproof.Co.Entry
set_option maxRecDepth 4000

/-- `%CO-SET-STATE` -/
def coSetState : Nat := 5377
def coSetStateF : Fn := ⟨8, [
    .fr (.enter 2), .tls (.getNargs 4), .op (.cmpImm 4 4), .br .beq 14, .op (.cmpImm 4 510), .br .beq 14, .fr (.push 4), .op (.li 0 533444598),
    .fr (.pop 1), .tls (.setNargs 2), .call 3825, .op (.mov 16 19), .skip true, .ret, .fr (.slotSet 0 0), .fr (.slotSet 1 1), .op (.li 4 16),
    .op (.bor 5 0 4), .op (.testImm 5 1), .br .bne 31, .chk .mul 0 0 4, .op (.li 4 20480), .op (.bor 5 0 4), .op (.testImm 5 1), .br .bne 36,
    .chk .add 0 0 4, .fr (.slotRef 1 1), .tls (.setNargs 2), .call 5372, .skip true, .ret, .op (.mov 1 4), .tls (.setNargs 2), .call 3176,
    .op (.mov 0 16), .br .br 21, .op (.mov 1 4), .tls (.setNargs 2), .call 3174, .op (.mov 0 16), .br .br 26]⟩

/-- `%CO-ENTRY` -/
def coEntry : Nat := 5395
def coEntryN : Nat := 216
def coEntryP : List (Nat × List Ins) := [(0, [
    .fr (.enter 0), .skip false, .op (.li 0 16), .tls (.setNargs 1), .call 5371, .op (.mov 4 16), .fr (.slotSet 0 4), .fr (.slotRef 0 0), .op (.li 1 4),
    .tls (.setNargs 2), .call 5377, .skip false, .op (.li 4 536877936), .op (.shr 4 4 1), .op (.load 5 4 2), .op (.cmpImm 5 0), .br .beq 32,
    .op (.li 4 536877152), .op (.shr 4 4 1), .tls (.load 5 4 3), .op (.cmpImm 5 0), .br .bne 52, .op (.li 4 536877760), .op (.shr 4 4 1),
    .op (.load 5 4 3), .op (.cmpImm 5 0), .br .beq 32, .op (.li 4 537174154), .op (.shr 4 4 1), .op (.load 5 4 0), .op (.cmpImm 5 0), .br .bne 52,
    .op (.li 5 536878912), .op (.shr 5 5 1), .op (.load 5 5 3), .op (.testImm 5 1), .br .beq 52, .op (.li 4 860), .op (.aref 4 5 4), .br (.bnull 4) 52,
    .op (.objTag 5 4), .op (.cmpImm 5 2), .br .bne 52, .op (.car 5 4), .op (.li 6 512458890), .op (.cmp 5 6), .br .bne 52, .op (.cdr 4 4),
    .op (.cmpImm 4 195932341), .br .beq 52, .tls (.setMv 1), .br .br 57, .op (.li 0 512458890), .op (.li 1 860), .tls (.setNargs 2), .call 306,
    .op (.mov 4 16), .fr (.slotSet 1 4), .op (.mov 4 19), .fr (.slotSet 2 4), .op (.mov 16 19), .op (.mov 4 16), .op (.li 5 536877936),
    .op (.shr 5 5 1), .op (.load 6 5 2), .op (.cmpImm 6 0), .br .beq 82, .op (.li 5 536877152), .op (.shr 5 5 1), .tls (.load 6 5 3), .op (.cmpImm 6 0),
    .br .bne 101, .op (.li 5 536877760), .op (.shr 5 5 1), .op (.load 6 5 3), .op (.cmpImm 6 0), .br .beq 82, .op (.li 5 537174154), .op (.shr 5 5 1),
    .op (.load 6 5 0), .op (.cmpImm 6 0), .br .bne 101, .op (.li 5 536878912), .op (.shr 5 5 1), .op (.load 5 5 3), .op (.testImm 5 1), .br .beq 101,
    .op (.li 6 860), .op (.aref 6 5 6), .br (.bnull 6) 101, .op (.objTag 5 6), .op (.cmpImm 5 2), .br .bne 101, .op (.car 5 6), .op (.li 7 512458890),
    .op (.cmp 5 7), .br .bne 101, .op (.setcdr 6 4), .op (.mov 16 4), .tls (.setMv 1), .br .br 107, .op (.mov 16 4), .op (.mov 1 16),
    .op (.li 0 512458890), .op (.li 2 860), .tls (.setNargs 3), .call 309]),
(32573, [
    .skip false, .fr (.slotRef 0 0), .op (.li 1 6), .tls (.setNargs 2), .call 5377, .skip false, .fr (.slotRef 0 0), .op (.li 5 16), .op (.bor 6 0 5),
    .op (.testImm 6 1), .br .bne 34745, .chk .mul 0 0 5, .op (.li 5 21504), .op (.bor 6 0 5), .op (.testImm 6 1), .br .bne 34751, .chk .add 0 0 5,
    .tls (.setNargs 1), .call 5371, .op (.mov 4 16), .fr (.slotSet 3 4), .fr (.slotRef 16 2), .op (.mov 4 16), .op (.li 5 536877936), .op (.shr 5 5 1),
    .op (.load 6 5 2), .op (.cmpImm 6 0), .br .beq 32616, .op (.li 5 536877152), .op (.shr 5 5 1), .tls (.load 6 5 3), .op (.cmpImm 6 0),
    .br .bne 32635, .op (.li 5 536877760), .op (.shr 5 5 1), .op (.load 6 5 3), .op (.cmpImm 6 0), .br .beq 32616, .op (.li 5 537174154),
    .op (.shr 5 5 1), .op (.load 6 5 0), .op (.cmpImm 6 0), .br .bne 32635, .op (.li 5 536878912), .op (.shr 5 5 1), .op (.load 5 5 3),
    .op (.testImm 5 1), .br .beq 32635, .op (.li 6 860), .op (.aref 6 5 6), .br (.bnull 6) 32635, .op (.objTag 5 6), .op (.cmpImm 5 2), .br .bne 32635,
    .op (.car 5 6), .op (.li 7 512458890), .op (.cmp 5 7), .br .bne 32635, .op (.setcdr 6 4), .op (.mov 16 4), .tls (.setMv 1), .br .br 32641,
    .op (.mov 16 4), .op (.mov 1 16), .op (.li 0 512458890), .op (.li 2 860), .tls (.setNargs 3), .call 309, .fr (.slotRef 0 0), .tls (.setNargs 1),
    .call 5388, .fr (.slotRef 0 3), .fr (.slotRef 4 0), .op (.bor 5 0 4), .op (.testImm 5 1), .br .bne 34757, .op (.cmp 0 4), .br .bne 32653,
    .op (.li 0 0), .br .br 32664, .fr (.slotRef 0 3), .tls (.setNargs 1), .call 5376, .op (.mov 0 16), .op (.testImm 0 1), .br .bne 34764,
    .op (.cmpImm 0 6), .br .bne 32663, .op (.li 0 0), .br .br 32664, .fr (.slotRef 0 3), .tls (.setNargs 1), .call 5389, .skip false, .skip false,
    .skip false, .skip true, .ret])]

/-- All of them. -/
def all : List (Nat × Fn) := [(coSetState, coSetStateF)]

end Mvmproof.Co.Entry
