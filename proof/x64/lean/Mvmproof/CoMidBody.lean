import Mvmproof.Program

/-! Made by `tools/fnlit.py` from a dump of the image; `imgcheck` compares it with the image. -/
namespace Mvmproof.Co.Entry.Mid
set_option maxRecDepth 4000

/-- `%CO-ENTRY` -/
def head : Nat := 5203
def headN : Nat := 208
def headP : List (Nat × List Ins) := [(107, [
    .skip false, .op (.mov 4 19), .fr (.slotSet 3 4), .fr (.slotRef 4 0), .op (.li 5 160), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 32219,
    .chk .add 4 4 5, .op (.li 5 2199023255552), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 32225, .chk .mul 4 4 5, .fr (.slotSet 4 4),
    .op (.mov 4 19), .fr (.slotSet 5 4), .op (.mov 4 19), .fr (.slotSet 6 4), .op (.mov 4 19), .fr (.slotSet 7 4), .op (.mov 4 19), .fr (.slotSet 8 4),
    .op (.li 4 0), .fr (.slotSet 9 4), .op (.mov 4 19), .fr (.slotSet 10 4), .op (.mov 4 19), .fr (.slotSet 11 4), .op (.mov 4 19), .fr (.slotSet 12 4),
    .op (.li 4 0), .fr (.slotSet 13 4), .op (.mov 4 19), .fr (.slotSet 14 4), .op (.mov 4 19), .fr (.slotSet 15 4), .op (.mov 4 19),
    .fr (.slotSet 16 4), .op (.mov 4 19), .fr (.slotSet 17 4), .op (.mov 4 19), .fr (.slotSet 18 4), .op (.li 4 0), .fr (.slotSet 19 4), .op (.li 4 0),
    .fr (.slotSet 20 4), .op (.mov 4 19), .fr (.slotSet 21 4), .op (.mov 4 19), .fr (.slotSet 22 4), .op (.mov 4 19), .fr (.slotSet 23 4),
    .op (.li 4 0), .fr (.slotSet 24 4), .op (.mov 4 19), .fr (.slotSet 25 4), .op (.mov 4 19), .fr (.slotSet 26 4), .op (.mov 4 19),
    .fr (.slotSet 27 4), .op (.mov 4 19), .fr (.slotSet 28 4), .op (.mov 4 19), .fr (.slotSet 29 4), .op (.mov 4 19), .fr (.slotSet 30 4),
    .op (.mov 4 19), .fr (.slotSet 31 4), .op (.mov 4 19), .fr (.slotSet 32 4), .op (.mov 4 19), .fr (.slotSet 33 4), .op (.mov 4 19),
    .fr (.slotSet 34 4), .op (.mov 4 19), .fr (.slotSet 35 4), .op (.mov 4 19), .fr (.slotSet 36 4), .op (.mov 4 19), .fr (.slotSet 37 4),
    .op (.mov 4 19), .fr (.slotSet 38 4), .op (.mov 4 19), .fr (.slotSet 39 4), .op (.mov 4 19), .fr (.slotSet 40 4), .op (.mov 4 19),
    .fr (.slotSet 41 4), .op (.mov 4 19), .fr (.slotSet 42 4), .op (.li 4 18446744073709551614), .fr (.slotSet 43 4), .op (.mov 4 19),
    .fr (.slotSet 44 4), .op (.mov 4 19), .fr (.slotSet 45 4), .op (.mov 4 19), .fr (.slotSet 46 4), .op (.li 4 536877936), .op (.shr 4 4 1),
    .op (.load 5 4 2), .op (.cmpImm 5 0), .br .beq 226, .op (.li 4 536877152), .op (.shr 4 4 1), .tls (.load 5 4 3), .op (.cmpImm 5 0), .br .bne 246]),
(246, [
    .op (.li 0 496030038), .op (.li 1 724), .tls (.setNargs 2), .call 299, .op (.mov 4 16), .fr (.slotSet 47 4), .op (.mov 4 19), .fr (.slotSet 48 4),
    .op (.mov 4 19), .fr (.slotSet 49 4), .op (.mov 4 19), .fr (.slotSet 50 4), .op (.mov 4 19), .fr (.slotSet 51 4), .op (.mov 4 19),
    .fr (.slotSet 52 4), .op (.mov 4 19), .fr (.slotSet 53 4), .op (.mov 4 19), .fr (.slotSet 54 4), .op (.mov 4 19), .fr (.slotSet 55 4),
    .op (.mov 4 19), .fr (.slotSet 56 4), .op (.mov 4 19), .fr (.slotSet 57 4), .op (.li 4 0), .fr (.slotSet 58 4), .op (.mov 4 19),
    .fr (.slotSet 59 4), .op (.mov 4 19), .fr (.slotSet 60 4), .op (.mov 4 19), .fr (.slotSet 61 4), .op (.mov 4 19), .fr (.slotSet 62 4),
    .op (.mov 4 19), .fr (.slotSet 63 4), .op (.mov 4 19), .fr (.slotSet 64 4), .op (.mov 4 19), .fr (.slotSet 65 4), .op (.li 4 0),
    .fr (.slotSet 66 4), .op (.mov 4 19), .fr (.slotSet 67 4), .op (.mov 4 19), .fr (.slotSet 68 4), .op (.mov 4 19), .fr (.slotSet 69 4),
    .op (.li 4 536877936), .op (.shr 4 4 1), .op (.load 4 4 2), .op (.shl 4 4 1), .op (.li 5 0), .op (.cmp 4 5), .br .beq 308, .op (.mov 4 19),
    .fr (.slotSet 70 4), .fr (.slotRef 4 70), .br (.bnull 4) 321]),
(321, [
    .op (.mov 4 19), .fr (.slotSet 71 4), .fr (.slotRef 4 70), .br (.bnull 4) 334]),
(334, [
    .op (.mov 4 19), .fr (.slotSet 72 4), .fr (.slotRef 4 70), .br (.bnull 4) 347]),
(347, [
    .op (.mov 4 19), .fr (.slotSet 73 4), .fr (.slotRef 4 70), .br (.bnull 4) 360]),
(360, [
    .op (.mov 4 19), .fr (.slotSet 74 4), .fr (.slotRef 4 70), .br (.bnull 4) 373]),
(373, [
    .op (.mov 4 19), .fr (.slotSet 75 4), .fr (.slotRef 4 70), .br (.bnull 4) 386]),
(386, [
    .op (.mov 4 19), .fr (.slotSet 76 4), .fr (.slotRef 4 70), .br (.bnull 4) 399]),
(399, [
    .op (.mov 4 19), .fr (.slotSet 77 4), .fr (.slotRef 4 70), .br (.bnull 4) 412]),
(412, [
    .op (.mov 4 19), .fr (.slotSet 78 4), .fr (.slotRef 4 70), .br (.bnull 4) 425]),
(425, [
    .op (.mov 4 19), .fr (.slotSet 79 4), .fr (.slotRef 4 70), .br (.bnull 4) 438]),
(438, [
    .op (.mov 4 19), .fr (.slotSet 80 4), .fr (.slotRef 4 70), .br (.bnull 4) 451]),
(451, [
    .op (.mov 4 19), .fr (.slotSet 81 4), .fr (.slotRef 4 70), .br (.bnull 4) 464]),
(464, [
    .op (.mov 4 19), .fr (.slotSet 82 4), .fr (.slotRef 4 70), .br (.bnull 4) 477]),
(477, [
    .op (.mov 4 19), .fr (.slotSet 83 4), .fr (.slotRef 4 70), .br (.bnull 4) 490]),
(490, [
    .op (.mov 4 19), .fr (.slotSet 84 4), .fr (.slotRef 4 70), .br (.bnull 4) 503]),
(503, [
    .op (.mov 4 19), .fr (.slotSet 85 4), .fr (.slotRef 4 70), .br (.bnull 4) 516]),
(516, [
    .op (.mov 4 19), .fr (.slotSet 86 4), .fr (.slotRef 4 70), .br (.bnull 4) 529]),
(529, [
    .op (.mov 4 19), .fr (.slotSet 87 4), .fr (.slotRef 4 70), .br (.bnull 4) 542]),
(542, [
    .op (.mov 4 19), .fr (.slotSet 88 4), .fr (.slotRef 4 70), .br (.bnull 4) 555]),
(555, [
    .op (.mov 4 19), .fr (.slotSet 89 4), .fr (.slotRef 4 70), .br (.bnull 4) 568]),
(568, [
    .op (.mov 4 19), .fr (.slotSet 90 4), .fr (.slotRef 4 70), .br (.bnull 4) 581]),
(581, [
    .op (.mov 4 19), .fr (.slotSet 91 4), .fr (.slotRef 4 70), .br (.bnull 4) 594]),
(594, [
    .op (.mov 4 19), .fr (.slotSet 92 4), .fr (.slotRef 4 70), .br (.bnull 4) 607]),
(607, [
    .op (.mov 4 19), .fr (.slotSet 93 4), .fr (.slotRef 4 70), .br (.bnull 4) 620]),
(620, [
    .op (.mov 4 19), .fr (.slotSet 94 4), .fr (.slotRef 4 70), .br (.bnull 4) 633]),
(633, [
    .op (.mov 4 19), .fr (.slotSet 95 4), .fr (.slotRef 4 70), .br (.bnull 4) 646]),
(646, [
    .op (.mov 4 19), .fr (.slotSet 96 4), .fr (.slotRef 4 70), .br (.bnull 4) 659]),
(659, [
    .op (.mov 4 19), .fr (.slotSet 97 4), .fr (.slotRef 4 70), .br (.bnull 4) 672]),
(672, [
    .op (.mov 4 19), .fr (.slotSet 98 4), .fr (.slotRef 4 70), .br (.bnull 4) 685]),
(685, [
    .op (.mov 4 19), .fr (.slotSet 99 4), .fr (.slotRef 4 70), .br (.bnull 4) 698]),
(698, [
    .op (.mov 4 19), .fr (.slotSet 100 4), .fr (.slotRef 4 70), .br (.bnull 4) 711]),
(711, [
    .op (.mov 4 19), .fr (.slotSet 101 4), .fr (.slotRef 4 70), .br (.bnull 4) 724]),
(724, [
    .op (.mov 4 19), .fr (.slotSet 102 4), .fr (.slotRef 4 70), .br (.bnull 4) 737]),
(737, [
    .op (.mov 4 19), .fr (.slotSet 103 4), .fr (.slotRef 4 70), .br (.bnull 4) 750]),
(750, [
    .op (.mov 4 19), .fr (.slotSet 104 4), .fr (.slotRef 4 70), .br (.bnull 4) 763]),
(763, [
    .op (.mov 4 19), .fr (.slotSet 105 4), .fr (.slotRef 4 70), .br (.bnull 4) 776]),
(776, [
    .op (.mov 4 19), .fr (.slotSet 106 4), .fr (.slotRef 4 70), .br (.bnull 4) 789]),
(789, [
    .op (.mov 4 19), .fr (.slotSet 107 4), .fr (.slotRef 4 70), .br (.bnull 4) 802]),
(802, [
    .op (.mov 4 19), .fr (.slotSet 108 4), .fr (.slotRef 4 70), .br (.bnull 4) 815]),
(815, [
    .op (.mov 4 19), .fr (.slotSet 109 4), .fr (.slotRef 4 70), .br (.bnull 4) 828]),
(828, [
    .op (.mov 4 19), .fr (.slotSet 110 4), .fr (.slotRef 4 70), .br (.bnull 4) 841]),
(841, [
    .op (.mov 4 19), .fr (.slotSet 111 4), .fr (.slotRef 4 70), .br (.bnull 4) 854]),
(854, [
    .op (.mov 4 19), .fr (.slotSet 112 4), .fr (.slotRef 4 70), .br (.bnull 4) 867]),
(867, [
    .op (.mov 4 19), .fr (.slotSet 113 4), .fr (.slotRef 4 70), .br (.bnull 4) 880]),
(880, [
    .op (.mov 4 19), .fr (.slotSet 114 4), .fr (.slotRef 4 70), .br (.bnull 4) 893]),
(893, [
    .op (.mov 4 19), .fr (.slotSet 115 4), .fr (.slotRef 4 70), .br (.bnull 4) 906]),
(906, [
    .op (.mov 4 19), .fr (.slotSet 116 4), .fr (.slotRef 4 70), .br (.bnull 4) 919]),
(919, [
    .op (.mov 4 19), .fr (.slotSet 117 4), .fr (.slotRef 4 70), .br (.bnull 4) 932]),
(932, [
    .op (.mov 4 19), .fr (.slotSet 118 4), .fr (.slotRef 4 70), .br (.bnull 4) 945]),
(945, [
    .op (.mov 4 19), .fr (.slotSet 119 4), .fr (.slotRef 4 70), .br (.bnull 4) 958]),
(958, [
    .op (.mov 4 19), .fr (.slotSet 120 4), .fr (.slotRef 4 70), .br (.bnull 4) 971]),
(971, [
    .op (.mov 4 19), .fr (.slotSet 121 4), .fr (.slotRef 4 70), .br (.bnull 4) 984]),
(984, [
    .op (.mov 4 19), .fr (.slotSet 122 4), .fr (.slotRef 4 70), .br (.bnull 4) 997]),
(997, [
    .op (.mov 4 19), .fr (.slotSet 123 4), .fr (.slotRef 4 70), .br (.bnull 4) 1010]),
(1010, [
    .op (.mov 4 19), .fr (.slotSet 124 4), .fr (.slotRef 4 70), .br (.bnull 4) 1023]),
(1023, [
    .op (.mov 4 19), .fr (.slotSet 125 4), .fr (.slotRef 4 70), .br (.bnull 4) 1036]),
(1036, [
    .op (.mov 4 19), .fr (.slotSet 126 4), .fr (.slotRef 4 70), .br (.bnull 4) 1049]),
(1049, [
    .op (.mov 4 19), .fr (.slotSet 127 4), .fr (.slotRef 4 70), .br (.bnull 4) 1062]),
(1062, [
    .op (.mov 4 19), .fr (.slotSet 128 4), .fr (.slotRef 4 70), .br (.bnull 4) 1075]),
(1075, [
    .op (.mov 4 19), .fr (.slotSet 129 4), .fr (.slotRef 4 70), .br (.bnull 4) 1088]),
(1088, [
    .op (.mov 4 19), .fr (.slotSet 130 4), .fr (.slotRef 4 70), .br (.bnull 4) 1101]),
(1101, [
    .op (.mov 4 19), .fr (.slotSet 131 4), .fr (.slotRef 4 70), .br (.bnull 4) 1114]),
(1114, [
    .op (.mov 4 19), .fr (.slotSet 132 4), .fr (.slotRef 4 70), .br (.bnull 4) 1127]),
(1127, [
    .op (.mov 4 19), .fr (.slotSet 133 4), .fr (.slotRef 4 70), .br (.bnull 4) 1140]),
(1140, [
    .op (.mov 4 19), .fr (.slotSet 134 4), .fr (.slotRef 4 70), .br (.bnull 4) 1153]),
(1153, [
    .op (.mov 4 19), .fr (.slotSet 135 4), .fr (.slotRef 4 70), .br (.bnull 4) 1166]),
(1166, [
    .op (.mov 4 19), .fr (.slotSet 136 4), .fr (.slotRef 4 70), .br (.bnull 4) 1179]),
(1179, [
    .op (.mov 4 19), .fr (.slotSet 137 4)])]

/-- `%CO-ENTRY` -/
def arm : Nat := 5203
def armN : Nat := 208
def armP : List (Nat × List Ins) := [(4841, [
    .setjmp, .op (.mov 4 16), .br (.bnnull 4) 22649])]

/-- `%CO-ENTRY` -/
def out : Nat := 5203
def outN : Nat := 208
def outP : List (Nat × List Ins) := [(13882, [
    .skip false, .op (.mov 16 19), .fr (.push 16), .clearH])]

/-- `%CO-ENTRY` -/
def mvs : Nat := 5203
def mvsN : Nat := 208
def mvsP : List (Nat × List Ins) := [(22646, [
    .tls (.setMv 1), .fr (.pop 16), .br .br 32028])]

/-- `%CO-ENTRY` -/
def fns : Nat := 5203
def fnsN : Nat := 208
def fnsP : List (Nat × List Ins) := [(32028, [
    .skip false, .skip false, .op (.li 4 536877936), .op (.shr 4 4 1), .op (.load 5 4 2), .op (.cmpImm 5 0), .br .beq 32050, .op (.li 4 536877152),
    .op (.shr 4 4 1), .tls (.load 5 4 3), .op (.cmpImm 5 0), .br .bne 32070]),
(32070, [
    .op (.li 0 705815946), .op (.li 1 832), .tls (.setNargs 2), .call 299, .op (.mov 4 16), .fr (.slotSet 3 4), .fr (.slotRef 4 0), .fr (.slotSet 4 4),
    .op (.mov 4 19), .fr (.slotSet 5 4), .fr (.slotRef 16 3), .op (.objTag 4 16), .op (.cmpImm 4 18), .br .bne 32098, .op (.objSubtag 4 16),
    .op (.cmpImm 4 100), .br .bne 32098, .fr (.slotRef 4 3), .fr (.slotRef 5 4), .fr (.slotRef 6 5), .op (.cmpImm 5 0), .br .blt 34241,
    .op (.arrayLen 7 4), .op (.cmp 5 7), .br .bge 34241, .op (.aset 4 5 6), .fr (.slotRef 16 5), .br .br 32121])]

/-- All of them. -/
def all : List (Nat × Fn) := []

end Mvmproof.Co.Entry.Mid
