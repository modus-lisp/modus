import Mvmproof.Program

/-! Made by `tools/fnlit.py` from a dump of the image; `imgcheck` compares it with the image. -/
namespace Mvmproof.Co.Entry.Mid
set_option maxRecDepth 4000

/-- `%CO-ENTRY` -/
def head : Nat := 5456
def headN : Nat := 216
def headP : List (Nat × List Ins) := [(107, [
    .skip false, .op (.mov 4 19), .fr (.slotSet 3 4), .fr (.slotRef 4 0), .op (.li 5 160), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 32671,
    .chk .add 4 4 5, .op (.li 5 2199023255552), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 32677, .chk .mul 4 4 5, .fr (.slotSet 4 4),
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
    .op (.li 0 496030038), .op (.li 1 760), .tls (.setNargs 2), .call 312, .op (.mov 4 16), .fr (.slotSet 47 4), .op (.mov 4 19), .fr (.slotSet 48 4),
    .op (.mov 4 19), .fr (.slotSet 49 4), .op (.mov 4 19), .fr (.slotSet 50 4), .op (.mov 4 19), .fr (.slotSet 51 4), .op (.mov 4 19),
    .fr (.slotSet 52 4), .op (.mov 4 19), .fr (.slotSet 53 4), .op (.mov 4 19), .fr (.slotSet 54 4), .op (.mov 4 19), .fr (.slotSet 55 4),
    .op (.mov 4 19), .fr (.slotSet 56 4), .op (.mov 4 19), .fr (.slotSet 57 4), .op (.li 4 0), .fr (.slotSet 58 4), .op (.mov 4 19),
    .fr (.slotSet 59 4), .op (.mov 4 19), .fr (.slotSet 60 4), .op (.mov 4 19), .fr (.slotSet 61 4), .op (.mov 4 19), .fr (.slotSet 62 4),
    .op (.mov 4 19), .fr (.slotSet 63 4), .op (.mov 4 19), .fr (.slotSet 64 4), .op (.mov 4 19), .fr (.slotSet 65 4), .op (.li 4 0),
    .fr (.slotSet 66 4), .op (.mov 4 19), .fr (.slotSet 67 4), .op (.mov 4 19), .fr (.slotSet 68 4), .op (.mov 4 19), .fr (.slotSet 69 4),
    .op (.mov 4 19), .fr (.slotSet 70 4), .op (.li 4 536877936), .op (.shr 4 4 1), .op (.load 4 4 2), .op (.shl 4 4 1), .op (.li 5 0), .op (.cmp 4 5),
    .br .beq 310, .op (.mov 4 19), .fr (.slotSet 71 4), .fr (.slotRef 4 71), .br (.bnull 4) 323]),
(323, [
    .op (.mov 4 19), .fr (.slotSet 72 4), .fr (.slotRef 4 71), .br (.bnull 4) 336]),
(336, [
    .op (.mov 4 19), .fr (.slotSet 73 4), .fr (.slotRef 4 71), .br (.bnull 4) 349]),
(349, [
    .op (.mov 4 19), .fr (.slotSet 74 4), .fr (.slotRef 4 71), .br (.bnull 4) 362]),
(362, [
    .op (.mov 4 19), .fr (.slotSet 75 4), .fr (.slotRef 4 71), .br (.bnull 4) 375]),
(375, [
    .op (.mov 4 19), .fr (.slotSet 76 4), .fr (.slotRef 4 71), .br (.bnull 4) 388]),
(388, [
    .op (.mov 4 19), .fr (.slotSet 77 4), .fr (.slotRef 4 71), .br (.bnull 4) 401]),
(401, [
    .op (.mov 4 19), .fr (.slotSet 78 4), .fr (.slotRef 4 71), .br (.bnull 4) 414]),
(414, [
    .op (.mov 4 19), .fr (.slotSet 79 4), .fr (.slotRef 4 71), .br (.bnull 4) 427]),
(427, [
    .op (.mov 4 19), .fr (.slotSet 80 4), .fr (.slotRef 4 71), .br (.bnull 4) 440]),
(440, [
    .op (.mov 4 19), .fr (.slotSet 81 4), .fr (.slotRef 4 71), .br (.bnull 4) 453]),
(453, [
    .op (.mov 4 19), .fr (.slotSet 82 4), .fr (.slotRef 4 71), .br (.bnull 4) 466]),
(466, [
    .op (.mov 4 19), .fr (.slotSet 83 4), .fr (.slotRef 4 71), .br (.bnull 4) 479]),
(479, [
    .op (.mov 4 19), .fr (.slotSet 84 4), .fr (.slotRef 4 71), .br (.bnull 4) 492]),
(492, [
    .op (.mov 4 19), .fr (.slotSet 85 4), .fr (.slotRef 4 71), .br (.bnull 4) 505]),
(505, [
    .op (.mov 4 19), .fr (.slotSet 86 4), .fr (.slotRef 4 71), .br (.bnull 4) 518]),
(518, [
    .op (.mov 4 19), .fr (.slotSet 87 4), .fr (.slotRef 4 71), .br (.bnull 4) 531]),
(531, [
    .op (.mov 4 19), .fr (.slotSet 88 4), .fr (.slotRef 4 71), .br (.bnull 4) 544]),
(544, [
    .op (.mov 4 19), .fr (.slotSet 89 4), .fr (.slotRef 4 71), .br (.bnull 4) 557]),
(557, [
    .op (.mov 4 19), .fr (.slotSet 90 4), .fr (.slotRef 4 71), .br (.bnull 4) 570]),
(570, [
    .op (.mov 4 19), .fr (.slotSet 91 4), .fr (.slotRef 4 71), .br (.bnull 4) 583]),
(583, [
    .op (.mov 4 19), .fr (.slotSet 92 4), .fr (.slotRef 4 71), .br (.bnull 4) 596]),
(596, [
    .op (.mov 4 19), .fr (.slotSet 93 4), .fr (.slotRef 4 71), .br (.bnull 4) 609]),
(609, [
    .op (.mov 4 19), .fr (.slotSet 94 4), .fr (.slotRef 4 71), .br (.bnull 4) 622]),
(622, [
    .op (.mov 4 19), .fr (.slotSet 95 4), .fr (.slotRef 4 71), .br (.bnull 4) 635]),
(635, [
    .op (.mov 4 19), .fr (.slotSet 96 4), .fr (.slotRef 4 71), .br (.bnull 4) 648]),
(648, [
    .op (.mov 4 19), .fr (.slotSet 97 4), .fr (.slotRef 4 71), .br (.bnull 4) 661]),
(661, [
    .op (.mov 4 19), .fr (.slotSet 98 4), .fr (.slotRef 4 71), .br (.bnull 4) 674]),
(674, [
    .op (.mov 4 19), .fr (.slotSet 99 4), .fr (.slotRef 4 71), .br (.bnull 4) 687]),
(687, [
    .op (.mov 4 19), .fr (.slotSet 100 4), .fr (.slotRef 4 71), .br (.bnull 4) 700]),
(700, [
    .op (.mov 4 19), .fr (.slotSet 101 4), .fr (.slotRef 4 71), .br (.bnull 4) 713]),
(713, [
    .op (.mov 4 19), .fr (.slotSet 102 4), .fr (.slotRef 4 71), .br (.bnull 4) 726]),
(726, [
    .op (.mov 4 19), .fr (.slotSet 103 4), .fr (.slotRef 4 71), .br (.bnull 4) 739]),
(739, [
    .op (.mov 4 19), .fr (.slotSet 104 4), .fr (.slotRef 4 71), .br (.bnull 4) 752]),
(752, [
    .op (.mov 4 19), .fr (.slotSet 105 4), .fr (.slotRef 4 71), .br (.bnull 4) 765]),
(765, [
    .op (.mov 4 19), .fr (.slotSet 106 4), .fr (.slotRef 4 71), .br (.bnull 4) 778]),
(778, [
    .op (.mov 4 19), .fr (.slotSet 107 4), .fr (.slotRef 4 71), .br (.bnull 4) 791]),
(791, [
    .op (.mov 4 19), .fr (.slotSet 108 4), .fr (.slotRef 4 71), .br (.bnull 4) 804]),
(804, [
    .op (.mov 4 19), .fr (.slotSet 109 4), .fr (.slotRef 4 71), .br (.bnull 4) 817]),
(817, [
    .op (.mov 4 19), .fr (.slotSet 110 4), .fr (.slotRef 4 71), .br (.bnull 4) 830]),
(830, [
    .op (.mov 4 19), .fr (.slotSet 111 4), .fr (.slotRef 4 71), .br (.bnull 4) 843]),
(843, [
    .op (.mov 4 19), .fr (.slotSet 112 4), .fr (.slotRef 4 71), .br (.bnull 4) 856]),
(856, [
    .op (.mov 4 19), .fr (.slotSet 113 4), .fr (.slotRef 4 71), .br (.bnull 4) 869]),
(869, [
    .op (.mov 4 19), .fr (.slotSet 114 4), .fr (.slotRef 4 71), .br (.bnull 4) 882]),
(882, [
    .op (.mov 4 19), .fr (.slotSet 115 4), .fr (.slotRef 4 71), .br (.bnull 4) 895]),
(895, [
    .op (.mov 4 19), .fr (.slotSet 116 4), .fr (.slotRef 4 71), .br (.bnull 4) 908]),
(908, [
    .op (.mov 4 19), .fr (.slotSet 117 4), .fr (.slotRef 4 71), .br (.bnull 4) 921]),
(921, [
    .op (.mov 4 19), .fr (.slotSet 118 4), .fr (.slotRef 4 71), .br (.bnull 4) 934]),
(934, [
    .op (.mov 4 19), .fr (.slotSet 119 4), .fr (.slotRef 4 71), .br (.bnull 4) 947]),
(947, [
    .op (.mov 4 19), .fr (.slotSet 120 4), .fr (.slotRef 4 71), .br (.bnull 4) 960]),
(960, [
    .op (.mov 4 19), .fr (.slotSet 121 4), .fr (.slotRef 4 71), .br (.bnull 4) 973]),
(973, [
    .op (.mov 4 19), .fr (.slotSet 122 4), .fr (.slotRef 4 71), .br (.bnull 4) 986]),
(986, [
    .op (.mov 4 19), .fr (.slotSet 123 4), .fr (.slotRef 4 71), .br (.bnull 4) 999]),
(999, [
    .op (.mov 4 19), .fr (.slotSet 124 4), .fr (.slotRef 4 71), .br (.bnull 4) 1012]),
(1012, [
    .op (.mov 4 19), .fr (.slotSet 125 4), .fr (.slotRef 4 71), .br (.bnull 4) 1025]),
(1025, [
    .op (.mov 4 19), .fr (.slotSet 126 4), .fr (.slotRef 4 71), .br (.bnull 4) 1038]),
(1038, [
    .op (.mov 4 19), .fr (.slotSet 127 4), .fr (.slotRef 4 71), .br (.bnull 4) 1051]),
(1051, [
    .op (.mov 4 19), .fr (.slotSet 128 4), .fr (.slotRef 4 71), .br (.bnull 4) 1064]),
(1064, [
    .op (.mov 4 19), .fr (.slotSet 129 4), .fr (.slotRef 4 71), .br (.bnull 4) 1077]),
(1077, [
    .op (.mov 4 19), .fr (.slotSet 130 4), .fr (.slotRef 4 71), .br (.bnull 4) 1090]),
(1090, [
    .op (.mov 4 19), .fr (.slotSet 131 4), .fr (.slotRef 4 71), .br (.bnull 4) 1103]),
(1103, [
    .op (.mov 4 19), .fr (.slotSet 132 4), .fr (.slotRef 4 71), .br (.bnull 4) 1116]),
(1116, [
    .op (.mov 4 19), .fr (.slotSet 133 4), .fr (.slotRef 4 71), .br (.bnull 4) 1129]),
(1129, [
    .op (.mov 4 19), .fr (.slotSet 134 4), .fr (.slotRef 4 71), .br (.bnull 4) 1142]),
(1142, [
    .op (.mov 4 19), .fr (.slotSet 135 4), .fr (.slotRef 4 71), .br (.bnull 4) 1155]),
(1155, [
    .op (.mov 4 19), .fr (.slotSet 136 4), .fr (.slotRef 4 71), .br (.bnull 4) 1168]),
(1168, [
    .op (.mov 4 19), .fr (.slotSet 137 4), .fr (.slotRef 4 71), .br (.bnull 4) 1181]),
(1181, [
    .op (.mov 4 19), .fr (.slotSet 138 4), .fr (.slotRef 4 71), .br (.bnull 4) 1194]),
(1194, [
    .op (.mov 4 19), .fr (.slotSet 139 4)])]

/-- `%CO-ENTRY` -/
def arm : Nat := 5456
def armN : Nat := 216
def armP : List (Nat × List Ins) := [(4910, [
    .setjmp, .op (.mov 4 16), .br (.bnnull 4) 22971])]

/-- `%CO-ENTRY` -/
def out : Nat := 5456
def outN : Nat := 216
def outP : List (Nat × List Ins) := [(14074, [
    .skip false, .op (.mov 16 19), .fr (.push 16), .clearH])]

/-- `%CO-ENTRY` -/
def mvs : Nat := 5456
def mvsN : Nat := 216
def mvsP : List (Nat × List Ins) := [(22968, [
    .tls (.setMv 1), .fr (.pop 16), .br .br 32480])]

/-- `%CO-ENTRY` -/
def fns : Nat := 5456
def fnsN : Nat := 216
def fnsP : List (Nat × List Ins) := [(32480, [
    .skip false, .skip false, .op (.li 4 536877936), .op (.shr 4 4 1), .op (.load 5 4 2), .op (.cmpImm 5 0), .br .beq 32502, .op (.li 4 536877152),
    .op (.shr 4 4 1), .tls (.load 5 4 3), .op (.cmpImm 5 0), .br .bne 32522]),
(32522, [
    .op (.li 0 705815946), .op (.li 1 870), .tls (.setNargs 2), .call 312, .op (.mov 4 16), .fr (.slotSet 3 4), .fr (.slotRef 4 0), .fr (.slotSet 4 4),
    .op (.mov 4 19), .fr (.slotSet 5 4), .fr (.slotRef 16 3), .op (.objTag 4 16), .op (.cmpImm 4 18), .br .bne 32550, .op (.objSubtag 4 16),
    .op (.cmpImm 4 100), .br .bne 32550, .fr (.slotRef 4 3), .fr (.slotRef 5 4), .fr (.slotRef 6 5), .op (.cmpImm 5 0), .br .blt 34723,
    .op (.arrayLen 7 4), .op (.cmp 5 7), .br .bge 34723, .op (.aset 4 5 6), .fr (.slotRef 16 5), .br .br 32573])]

/-- All of them. -/
def all : List (Nat × Fn) := []

end Mvmproof.Co.Entry.Mid
