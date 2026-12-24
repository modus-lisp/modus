import Mvmproof.Program

/-! Made by `tools/fnlit.py` from a dump of the image; `imgcheck` compares it with the image. -/
namespace Mvmproof.Co.Entry.Mid
set_option maxRecDepth 4000

/-- `%CO-ENTRY` -/
def head : Nat := 5136
def headN : Nat := 184
def headP : List (Nat × List Ins) := [(107, [
    .skip false, .op (.mov 4 19), .fr (.slotSet 3 4), .fr (.slotRef 4 0), .op (.li 5 160), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 30333,
    .chk .add 4 4 5, .op (.li 5 2199023255552), .op (.bor 6 4 5), .op (.testImm 6 1), .br .bne 30339, .chk .mul 4 4 5, .fr (.slotSet 4 4),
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
    .fr (.slotSet 44 4), .op (.li 4 536877936), .op (.shr 4 4 1), .op (.load 5 4 2), .op (.cmpImm 5 0), .br .beq 222, .op (.li 4 536877152),
    .op (.shr 4 4 1), .tls (.load 5 4 3), .op (.cmpImm 5 0), .br .bne 242]),
(242, [
    .op (.li 0 496030038), .op (.li 1 690), .tls (.setNargs 2), .call 297, .op (.mov 4 16), .fr (.slotSet 45 4), .op (.mov 4 19), .fr (.slotSet 46 4),
    .op (.mov 4 19), .fr (.slotSet 47 4), .op (.mov 4 19), .fr (.slotSet 48 4), .op (.mov 4 19), .fr (.slotSet 49 4), .op (.mov 4 19),
    .fr (.slotSet 50 4), .op (.mov 4 19), .fr (.slotSet 51 4), .op (.mov 4 19), .fr (.slotSet 52 4), .op (.mov 4 19), .fr (.slotSet 53 4),
    .op (.mov 4 19), .fr (.slotSet 54 4), .op (.mov 4 19), .fr (.slotSet 55 4), .op (.li 4 0), .fr (.slotSet 56 4), .op (.mov 4 19),
    .fr (.slotSet 57 4), .op (.mov 4 19), .fr (.slotSet 58 4), .op (.li 4 536877936), .op (.shr 4 4 1), .op (.load 4 4 2), .op (.shl 4 4 1),
    .op (.li 5 0), .op (.cmp 4 5), .br .beq 286, .op (.mov 4 19), .fr (.slotSet 59 4), .fr (.slotRef 4 59), .br (.bnull 4) 299]),
(299, [
    .op (.mov 4 19), .fr (.slotSet 60 4), .fr (.slotRef 4 59), .br (.bnull 4) 312]),
(312, [
    .op (.mov 4 19), .fr (.slotSet 61 4), .fr (.slotRef 4 59), .br (.bnull 4) 325]),
(325, [
    .op (.mov 4 19), .fr (.slotSet 62 4), .fr (.slotRef 4 59), .br (.bnull 4) 338]),
(338, [
    .op (.mov 4 19), .fr (.slotSet 63 4), .fr (.slotRef 4 59), .br (.bnull 4) 351]),
(351, [
    .op (.mov 4 19), .fr (.slotSet 64 4), .fr (.slotRef 4 59), .br (.bnull 4) 364]),
(364, [
    .op (.mov 4 19), .fr (.slotSet 65 4), .fr (.slotRef 4 59), .br (.bnull 4) 377]),
(377, [
    .op (.mov 4 19), .fr (.slotSet 66 4), .fr (.slotRef 4 59), .br (.bnull 4) 390]),
(390, [
    .op (.mov 4 19), .fr (.slotSet 67 4), .fr (.slotRef 4 59), .br (.bnull 4) 403]),
(403, [
    .op (.mov 4 19), .fr (.slotSet 68 4), .fr (.slotRef 4 59), .br (.bnull 4) 416]),
(416, [
    .op (.mov 4 19), .fr (.slotSet 69 4), .fr (.slotRef 4 59), .br (.bnull 4) 429]),
(429, [
    .op (.mov 4 19), .fr (.slotSet 70 4), .fr (.slotRef 4 59), .br (.bnull 4) 442]),
(442, [
    .op (.mov 4 19), .fr (.slotSet 71 4), .fr (.slotRef 4 59), .br (.bnull 4) 455]),
(455, [
    .op (.mov 4 19), .fr (.slotSet 72 4), .fr (.slotRef 4 59), .br (.bnull 4) 468]),
(468, [
    .op (.mov 4 19), .fr (.slotSet 73 4), .fr (.slotRef 4 59), .br (.bnull 4) 481]),
(481, [
    .op (.mov 4 19), .fr (.slotSet 74 4), .fr (.slotRef 4 59), .br (.bnull 4) 494]),
(494, [
    .op (.mov 4 19), .fr (.slotSet 75 4), .fr (.slotRef 4 59), .br (.bnull 4) 507]),
(507, [
    .op (.mov 4 19), .fr (.slotSet 76 4), .fr (.slotRef 4 59), .br (.bnull 4) 520]),
(520, [
    .op (.mov 4 19), .fr (.slotSet 77 4), .fr (.slotRef 4 59), .br (.bnull 4) 533]),
(533, [
    .op (.mov 4 19), .fr (.slotSet 78 4), .fr (.slotRef 4 59), .br (.bnull 4) 546]),
(546, [
    .op (.mov 4 19), .fr (.slotSet 79 4), .fr (.slotRef 4 59), .br (.bnull 4) 559]),
(559, [
    .op (.mov 4 19), .fr (.slotSet 80 4), .fr (.slotRef 4 59), .br (.bnull 4) 572]),
(572, [
    .op (.mov 4 19), .fr (.slotSet 81 4), .fr (.slotRef 4 59), .br (.bnull 4) 585]),
(585, [
    .op (.mov 4 19), .fr (.slotSet 82 4), .fr (.slotRef 4 59), .br (.bnull 4) 598]),
(598, [
    .op (.mov 4 19), .fr (.slotSet 83 4), .fr (.slotRef 4 59), .br (.bnull 4) 611]),
(611, [
    .op (.mov 4 19), .fr (.slotSet 84 4), .fr (.slotRef 4 59), .br (.bnull 4) 624]),
(624, [
    .op (.mov 4 19), .fr (.slotSet 85 4), .fr (.slotRef 4 59), .br (.bnull 4) 637]),
(637, [
    .op (.mov 4 19), .fr (.slotSet 86 4), .fr (.slotRef 4 59), .br (.bnull 4) 650]),
(650, [
    .op (.mov 4 19), .fr (.slotSet 87 4), .fr (.slotRef 4 59), .br (.bnull 4) 663]),
(663, [
    .op (.mov 4 19), .fr (.slotSet 88 4), .fr (.slotRef 4 59), .br (.bnull 4) 676]),
(676, [
    .op (.mov 4 19), .fr (.slotSet 89 4), .fr (.slotRef 4 59), .br (.bnull 4) 689]),
(689, [
    .op (.mov 4 19), .fr (.slotSet 90 4), .fr (.slotRef 4 59), .br (.bnull 4) 702]),
(702, [
    .op (.mov 4 19), .fr (.slotSet 91 4), .fr (.slotRef 4 59), .br (.bnull 4) 715]),
(715, [
    .op (.mov 4 19), .fr (.slotSet 92 4), .fr (.slotRef 4 59), .br (.bnull 4) 728]),
(728, [
    .op (.mov 4 19), .fr (.slotSet 93 4), .fr (.slotRef 4 59), .br (.bnull 4) 741]),
(741, [
    .op (.mov 4 19), .fr (.slotSet 94 4), .fr (.slotRef 4 59), .br (.bnull 4) 754]),
(754, [
    .op (.mov 4 19), .fr (.slotSet 95 4), .fr (.slotRef 4 59), .br (.bnull 4) 767]),
(767, [
    .op (.mov 4 19), .fr (.slotSet 96 4), .fr (.slotRef 4 59), .br (.bnull 4) 780]),
(780, [
    .op (.mov 4 19), .fr (.slotSet 97 4), .fr (.slotRef 4 59), .br (.bnull 4) 793]),
(793, [
    .op (.mov 4 19), .fr (.slotSet 98 4), .fr (.slotRef 4 59), .br (.bnull 4) 806]),
(806, [
    .op (.mov 4 19), .fr (.slotSet 99 4), .fr (.slotRef 4 59), .br (.bnull 4) 819]),
(819, [
    .op (.mov 4 19), .fr (.slotSet 100 4), .fr (.slotRef 4 59), .br (.bnull 4) 832]),
(832, [
    .op (.mov 4 19), .fr (.slotSet 101 4), .fr (.slotRef 4 59), .br (.bnull 4) 845]),
(845, [
    .op (.mov 4 19), .fr (.slotSet 102 4), .fr (.slotRef 4 59), .br (.bnull 4) 858]),
(858, [
    .op (.mov 4 19), .fr (.slotSet 103 4), .fr (.slotRef 4 59), .br (.bnull 4) 871]),
(871, [
    .op (.mov 4 19), .fr (.slotSet 104 4), .fr (.slotRef 4 59), .br (.bnull 4) 884]),
(884, [
    .op (.mov 4 19), .fr (.slotSet 105 4), .fr (.slotRef 4 59), .br (.bnull 4) 897]),
(897, [
    .op (.mov 4 19), .fr (.slotSet 106 4), .fr (.slotRef 4 59), .br (.bnull 4) 910]),
(910, [
    .op (.mov 4 19), .fr (.slotSet 107 4), .fr (.slotRef 4 59), .br (.bnull 4) 923]),
(923, [
    .op (.mov 4 19), .fr (.slotSet 108 4), .fr (.slotRef 4 59), .br (.bnull 4) 936]),
(936, [
    .op (.mov 4 19), .fr (.slotSet 109 4), .fr (.slotRef 4 59), .br (.bnull 4) 949]),
(949, [
    .op (.mov 4 19), .fr (.slotSet 110 4), .fr (.slotRef 4 59), .br (.bnull 4) 962]),
(962, [
    .op (.mov 4 19), .fr (.slotSet 111 4), .fr (.slotRef 4 59), .br (.bnull 4) 975]),
(975, [
    .op (.mov 4 19), .fr (.slotSet 112 4), .fr (.slotRef 4 59), .br (.bnull 4) 988]),
(988, [
    .op (.mov 4 19), .fr (.slotSet 113 4), .fr (.slotRef 4 59), .br (.bnull 4) 1001]),
(1001, [
    .op (.mov 4 19), .fr (.slotSet 114 4), .fr (.slotRef 4 59), .br (.bnull 4) 1019]),
(1019, [
    .op (.mov 4 19), .fr (.slotSet 115 4)])]

/-- `%CO-ENTRY` -/
def arm : Nat := 5136
def armN : Nat := 184
def armP : List (Nat × List Ins) := [(6846, [
    .setjmp, .op (.mov 4 16), .br (.bnnull 4) 22204])]

/-- `%CO-ENTRY` -/
def out : Nat := 5136
def outN : Nat := 184
def outP : List (Nat × List Ins) := [(14855, [
    .skip false, .op (.mov 16 19), .fr (.push 16), .op (.li 4 268435600), .tls (.load 4 4 3), .fr (.push 4), .op (.li 4 268435608), .tls (.load 4 4 3),
    .fr (.push 4), .op (.li 4 268435616), .tls (.load 4 4 3), .fr (.push 4), .op (.li 4 268435624), .tls (.load 4 4 3), .fr (.push 4),
    .op (.li 4 268435632), .tls (.load 4 4 3), .fr (.push 4), .clearH])]

/-- `%CO-ENTRY` -/
def mvs : Nat := 5136
def mvsN : Nat := 184
def mvsP : List (Nat × List Ins) := [(22187, [
    .fr (.pop 4), .op (.li 5 268435632), .tls (.store 5 4 3), .fr (.pop 4), .op (.li 5 268435624), .tls (.store 5 4 3), .fr (.pop 4),
    .op (.li 5 268435616), .tls (.store 5 4 3), .fr (.pop 4), .op (.li 5 268435608), .tls (.store 5 4 3), .fr (.pop 4), .op (.li 5 268435600),
    .tls (.store 5 4 3), .fr (.pop 16), .br .br 30142])]

/-- `%CO-ENTRY` -/
def fns : Nat := 5136
def fnsN : Nat := 184
def fnsP : List (Nat × List Ins) := [(30142, [
    .skip false, .skip false, .op (.li 4 536877936), .op (.shr 4 4 1), .op (.load 5 4 2), .op (.cmpImm 5 0), .br .beq 30164, .op (.li 4 536877152),
    .op (.shr 4 4 1), .tls (.load 5 4 3), .op (.cmpImm 5 0), .br .bne 30184]),
(30184, [
    .op (.li 0 705815946), .op (.li 1 798), .tls (.setNargs 2), .call 297, .op (.mov 4 16), .fr (.slotSet 3 4), .fr (.slotRef 4 0), .fr (.slotSet 4 4),
    .op (.mov 4 19), .fr (.slotSet 5 4), .fr (.slotRef 16 3), .op (.objTag 4 16), .op (.cmpImm 4 18), .br .bne 30212, .op (.objSubtag 4 16),
    .op (.cmpImm 4 100), .br .bne 30212, .fr (.slotRef 4 3), .fr (.slotRef 5 4), .fr (.slotRef 6 5), .op (.cmpImm 5 0), .br .blt 32546,
    .op (.arrayLen 7 4), .op (.cmp 5 7), .br .bge 32546, .op (.aset 4 5 6), .fr (.slotRef 16 5), .br .br 30235])]

/-- All of them. -/
def all : List (Nat × Fn) := []

end Mvmproof.Co.Entry.Mid
