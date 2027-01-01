import A64proof.Park

/-!
# The collector takes the flag and waits for the others

Words 1492 to 1584 of the collector, 93 of them.  It takes the flag at 0x10000FC8: if that is taken it goes to `park` (`Park.lean`) for the other's collection and then tries again.
Then, for each of the 16 records of the thread table but its own, it waits until the record does not say RUNNING (3): it says that it sleeps (+0xC0), looks once more, and sleeps in a FUTEX_WAIT for at most 10 ms.  In the end it takes back that it sleeps.
`CollStop.lean` has the same words for when nobody has to be waited for.

In `takT` these words are from 334 on, as `park`'s first word is 0 and they lie so in the image; what is before them is not said.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
def takW : List UInt32 := [
  0xd29ffd0d, 0xf2a2000d, 0xd53bd050, 0x8b1001ad, 0xf94001ad, 0xf94009ad, 0xd37ae5ae, 0x8b0901ce, 0x910401ce, 0x910009ad,
  0xf90003e9, 0xf90007ed, 0xd281f90b, 0xf2a2000b, 0xc85ffd6c, 0xf100019f, 0x540000a1, 0xc80afd6d, 0xf100015f, 0x54ffff21,
  0x14000006, 0xd5033f5f, 0x97fffe9c, 0xf94003e9, 0xf94007ed, 0x17fffff3, 0xd5033bbf, 0xd280002a, 0xf9000bea, 0xf9000fff,
  0xf9400fea, 0xf100415f, 0x54000762, 0xd379e14e, 0xf94003e9, 0x8b0901ce, 0x910401ce, 0x9100054a, 0xf9000fea, 0xd37ff94a,
  0xf94007ed, 0xeb0d015f, 0x54fffe80, 0x9101a1cb, 0xc8dffd6a, 0xf1000d5f, 0x54fffe01, 0xf94003e9, 0xd280002a, 0xf900612a,
  0xd5033bbf, 0xc8dffd6a, 0xf1000d5f, 0x54fffd21, 0xa9bf0be1, 0xa9bf23e3, 0x91034120, 0xc85ffc01, 0x91000421, 0xc803fc01,
  0xf100007f, 0x54ffff81, 0x91030120, 0xd2800022, 0xd2801001, 0xd292d003, 0xf2a01303, 0xa9bf0fff, 0x910003e3, 0xd2800c48,
  0xd4000001, 0x910043ff, 0x9101b801, 0xf100003f, 0x540001c1, 0xc8dffd6a, 0xf1000d5f, 0x54000160, 0xd281b509, 0xf2a20009,
  0xf9400129, 0x91404d29, 0x91036120, 0xc85ffc01, 0x91000421, 0xc803fc01, 0xf100007f, 0x54ffff81, 0xa8c123e3, 0xa8c10be1,
  0x17ffffd1, 0xf94003e9, 0xf900613f]
def takH : List I := decH_lit% takW
set_option maxRecDepth 100000 in
theorem tak_dec : decH takW = takH := by unfold takH; exact rfl
def takT : List I := List.replicate 334 (.brr 0) ++ takH

/-- Where another thread's words are touched; also `park`'s first word, the head of the loop over the records (364), and the end. -/
def tcuts : List Nat := [0, 348, 351, 355, 364, 378, 383, 385, 391, 393, 404, 409, 417, 419, 426, 427]
abbrev tkG (pc : Nat) (or : List Bool) : CsOut := Cs.goes takT tcuts pc Cs.init or
abbrev tkT (pc : Nat) (or : List Bool) : List (Ex × Nat) := Cs.goesT takT tcuts pc Cs.init or
abbrev tkW (pc : Nat) (or : List Bool) : List (Ex × Nat) := Cs.runW takT tcuts 2000 pc Cs.init or
goes_def t334 := tkG 334 []
touch_def t334T := tkT 334 []
touch_def t334W := tkW 334 []
goes_def t348t := tkG 348 [true]
touch_def t348tT := tkT 348 [true]
touch_def t348tW := tkW 348 [true]
goes_def t348f := tkG 348 [false]
touch_def t348fT := tkT 348 [false]
touch_def t348fW := tkW 348 [false]
goes_def t351 := tkG 351 []
touch_def t351T := tkT 351 []
touch_def t351W := tkW 351 []
goes_def t352t := tkG 352 [true]
touch_def t352tT := tkT 352 [true]
touch_def t352tW := tkW 352 [true]
goes_def t356 := tkG 356 []
touch_def t356T := tkT 356 []
touch_def t356W := tkW 356 []
goes_def t357 := tkG 357 []
touch_def t357T := tkT 357 []
touch_def t357W := tkW 357 []
goes_def t364t := tkG 364 [true]
touch_def t364tT := tkT 364 [true]
touch_def t364tW := tkW 364 [true]
goes_def t364ft := tkG 364 [false, true]
touch_def t364ftT := tkT 364 [false, true]
touch_def t364ftW := tkW 364 [false, true]
goes_def t364ff := tkG 364 [false, false]
touch_def t364ffT := tkT 364 [false, false]
touch_def t364ffW := tkW 364 [false, false]
goes_def t378t := tkG 378 [true]
touch_def t378tT := tkT 378 [true]
touch_def t378tW := tkW 378 [true]
goes_def t378f := tkG 378 [false]
touch_def t378fT := tkT 378 [false]
touch_def t378fW := tkW 378 [false]
goes_def t383 := tkG 383 []
touch_def t383T := tkT 383 []
touch_def t383W := tkW 383 []
goes_def t385t := tkG 385 [true]
touch_def t385tT := tkT 385 [true]
touch_def t385tW := tkW 385 [true]
goes_def t385f := tkG 385 [false]
touch_def t385fT := tkT 385 [false]
touch_def t385fW := tkW 385 [false]
goes_def t391 := tkG 391 []
touch_def t391T := tkT 391 []
touch_def t391W := tkW 391 []
goes_def t393 := tkG 393 []
touch_def t393T := tkT 393 []
touch_def t393W := tkW 393 []
goes_def t394t := tkG 394 [true]
touch_def t394tT := tkT 394 [true]
touch_def t394tW := tkW 394 [true]
goes_def t405t := tkG 405 [true]
touch_def t405tT := tkT 405 [true]
touch_def t405tW := tkW 405 [true]
goes_def t405f := tkG 405 [false]
touch_def t405fT := tkT 405 [false]
touch_def t405fW := tkW 405 [false]
goes_def t409t := tkG 409 [true]
touch_def t409tT := tkT 409 [true]
touch_def t409tW := tkW 409 [true]
goes_def t409f := tkG 409 [false]
touch_def t409fT := tkT 409 [false]
touch_def t409fW := tkW 409 [false]
goes_def t417 := tkG 417 []
touch_def t417T := tkT 417 []
touch_def t417W := tkW 417 []
goes_def t419 := tkG 419 []
touch_def t419T := tkT 419 []
touch_def t419W := tkW 419 []
goes_def t420t := tkG 420 [true]
touch_def t420tT := tkT 420 [true]
touch_def t420tW := tkW 420 [true]
goes_def t426 := tkG 426 []
touch_def t426T := tkT 426 []
touch_def t426W := tkW 426 []
/-- These runs write nothing but what their first instruction does (1: it is a store). -/
def tkE : List (Nat × List Bool × Nat) := [(348, [true], 0), (348, [false], 0), (352, [true], 0), (356, [], 0), (357, [], 0), (364, [true], 0), (378, [true], 0), (378, [false], 0), (383, [], 1), (385, [true], 0), (391, [], 0), (394, [true], 0), (405, [true], 0), (405, [false], 0), (409, [true], 0), (409, [false], 0), (417, [], 0), (419, [], 1), (420, [true], 0), (426, [], 1)]
theorem tkW_e : (tkE.all fun p => ((tkW p.1 p.2.1).drop p.2.2).isEmpty) = true := by kernel_rfl
-- the instructions there; that the runs begin
theorem i348 : takT[348]? = some (.ldaxr 12 11) := by kernel_rfl
theorem i351 : takT[351]? = some (.stlxr 10 13 11) := by kernel_rfl
theorem i364 : takT[364]? = some (.ldr 10 31 24) := by kernel_rfl
theorem i378 : takT[378]? = some (.ldr 10 11 0) := by kernel_rfl
theorem i383 : takT[383]? = some (.str 10 9 192) := by kernel_rfl
theorem i385 : takT[385]? = some (.ldr 10 11 0) := by kernel_rfl
theorem i391 : takT[391]? = some (.ldaxr 1 0) := by kernel_rfl
theorem i393 : takT[393]? = some (.stlxr 3 1 0) := by kernel_rfl
theorem i409 : takT[409]? = some (.ldr 10 11 0) := by kernel_rfl
theorem i417 : takT[417]? = some (.ldaxr 1 0) := by kernel_rfl
theorem i419 : takT[419]? = some (.stlxr 3 1 0) := by kernel_rfl
theorem i426 : takT[426]? = some (.str 31 9 192) := by kernel_rfl
theorem x334 : (takT[334]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem s348t : (Cs.step takT 348 Cs.init [true]).isSome = true := by kernel_rfl
theorem s348f : (Cs.step takT 348 Cs.init [false]).isSome = true := by kernel_rfl
theorem s351 : (Cs.step takT 351 Cs.init []).isSome = true := by kernel_rfl
theorem x352 : (takT[352]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem x356 : (takT[356]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem x357 : (takT[357]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem s364t : (Cs.step takT 364 Cs.init [true]).isSome = true := by kernel_rfl
theorem s364ft : (Cs.step takT 364 Cs.init [false, true]).isSome = true := by kernel_rfl
theorem s364ff : (Cs.step takT 364 Cs.init [false, false]).isSome = true := by kernel_rfl
theorem s378t : (Cs.step takT 378 Cs.init [true]).isSome = true := by kernel_rfl
theorem s378f : (Cs.step takT 378 Cs.init [false]).isSome = true := by kernel_rfl
theorem s383 : (Cs.step takT 383 Cs.init []).isSome = true := by kernel_rfl
theorem s385t : (Cs.step takT 385 Cs.init [true]).isSome = true := by kernel_rfl
theorem s385f : (Cs.step takT 385 Cs.init [false]).isSome = true := by kernel_rfl
theorem s391 : (Cs.step takT 391 Cs.init []).isSome = true := by kernel_rfl
theorem s393 : (Cs.step takT 393 Cs.init []).isSome = true := by kernel_rfl
theorem x394 : (takT[394]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem x405 : (takT[405]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem s409t : (Cs.step takT 409 Cs.init [true]).isSome = true := by kernel_rfl
theorem s409f : (Cs.step takT 409 Cs.init [false]).isSome = true := by kernel_rfl
theorem s417 : (Cs.step takT 417 Cs.init []).isSome = true := by kernel_rfl
theorem s419 : (Cs.step takT 419 Cs.init []).isSome = true := by kernel_rfl
theorem x420 : (takT[420]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem s426 : (Cs.step takT 426 Cs.init []).isSome = true := by kernel_rfl
end A64proof.Gcr
