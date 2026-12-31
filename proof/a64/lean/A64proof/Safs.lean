import A64proof.Take
import A64proof.SafeWords

/-!
# Into a safe region and out of it, giving the flag back, and from the collector's entry into `park` and back

Four pieces of code, one table for each, so that every place has a number of its own:
* `safeInT` (trap 0x542, 85 words) from 0 on: the thread notes the count of region 0's collections, publishes SP and frontier, says SAFE, and wakes a collector that sleeps.
* `safeOutT` (trap 0x543, 202 words) from 100 on: it says RUNNING and looks at the flag; if that is taken, it says SAFE again, waits as in `park` (`Park.lean`), looks at region 0's block and starts again.  In the end it looks at the block.
* `givW`, words 3390 to 3426 of the collector, from 310 on: region 0's frontier and limit are written and its count noted, the flag is cleared, and all who sleep on it are woken.  `CollStopF.lean` has the same words for when nobody sleeps (`relW`, `popW`).
* `cmW`, words 1306 to 1373 of the collector, from 648 on: whoever comes there and finds that another has the flag notes the count, calls `park` (word 1158, here 500), and looks at region 0's block.  It leaves for word 1374 (716), or for 1402 (744) if region 0 has been collected.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
def givW : List UInt32 := [
  0xd280080b, 0xf2a2000b, 0xd37ffb0c, 0xf900196c, 0xd37ffb2c, 0xf9001d6c, 0xd280080c, 0xf2a2000c, 0xf940118c, 0xd28a020b,
  0xf2a2000b, 0xd53bd04a, 0x8b0a016b, 0xf900016c, 0xd281f90b, 0xf2a2000b, 0xd5033bbf, 0xf900017f, 0xd5033bbf, 0xf94003ec,
  0x9103218c, 0xa9bf07e0, 0xa9bf0fe2, 0xa9bf27e8, 0xf940018a, 0xf100015f, 0x54000100, 0xaa0b03e0, 0xd29fffe2, 0xf2afffe2,
  0xd2801021, 0xd2800003, 0xd2800c48, 0xd4000001, 0xa8c127e8, 0xa8c10fe2, 0xa8c107e0]
def cmW : List UInt32 := [
  0xd29ffd0d, 0xf2a2000d, 0xd53bd050, 0x8b1001ad, 0xf94001ad, 0xf94009ad, 0xd37ae5ae, 0x8b0901ce, 0x910401ce, 0x910009ad, 0xd281f90b, 0xf2a2000b,
  0xc8dffd6c, 0xf100019f, 0x540006c0, 0xeb0d019f, 0x54000680, 0xaa1803ed, 0xd280080f, 0xf2a2000f, 0xf94011ef, 0xd28a0211, 0xf2a20011, 0xd53bd050,
  0x8b100231, 0xf900022f, 0x97ffff52, 0xd281ff10, 0xf2a20010, 0xb840020f, 0xf10001ff, 0x54000180, 0xd29ffd0f, 0xf2a2000f, 0xd53bd050, 0x8b1001ef,
  0xf94001ef, 0xf94009ef, 0xd37ef5ef, 0xd281e110, 0xf2a20010, 0x8b0f0210, 0x14000003, 0xd281e110, 0xf2a20010, 0xf940020f, 0xf10001ff, 0x54000061,
  0xd280080f, 0xf2a2000f, 0xd280080a, 0xf2a2000a, 0xeb0a01ff, 0x540001e1, 0xf94011eb, 0xd28a020c, 0xf2a2000c, 0xd53bd050, 0x8b10018c, 0xf940018a,
  0xeb0a017f, 0x540000e0, 0xf900018b, 0xf94019f8, 0x9341ff18, 0xf9401df9, 0x9341ff39, 0x1400001d]
def sfiH : List I := decH_lit% safeInT
def sfoH : List I := decH_lit% safeOutT
def givH : List I := decH_lit% givW
def cmH : List I := decH_lit% cmW
set_option maxRecDepth 100000 in
theorem sfi_dec : decH safeInT = sfiH := by unfold sfiH; exact rfl
set_option maxRecDepth 100000 in
theorem sfo_dec : decH safeOutT = sfoH := by unfold sfoH; exact rfl
set_option maxRecDepth 100000 in
theorem giv_dec : decH givW = givH := by unfold givH; exact rfl
set_option maxRecDepth 100000 in
theorem cm_dec : decH cmW = cmH := by unfold cmH; exact rfl
def sfoT : List I := List.replicate 100 (.brr 0) ++ sfoH
def givT : List I := List.replicate 310 (.brr 0) ++ givH
def cmT : List I := List.replicate 648 (.brr 0) ++ cmH

/-- Where another thread's words are touched; the comparisons that ask whether the thread's region is region 0 (243, 285, 700); `park`; and the ends. -/
def sfCuts : List Nat := [21, 53, 56, 62, 70, 71, 81, 85, 122, 124, 129, 136, 144, 145, 155, 161, 163, 169, 173, 175, 186, 191, 199, 201, 210, 212, 243, 245, 254, 256, 285, 287, 296, 298, 302, 313, 327, 334, 343, 347, 500, 660, 668, 700, 702, 711, 713, 716, 744]
abbrev sfG (T : List I) (pc : Nat) (or : List Bool) : CsOut := Cs.goes T sfCuts pc Cs.init or
abbrev sfT (T : List I) (pc : Nat) (or : List Bool) : List (Ex × Nat) := Cs.goesT T sfCuts pc Cs.init or
abbrev sfW (T : List I) (pc : Nat) (or : List Bool) : List (Ex × Nat) := Cs.runW T sfCuts 2000 pc Cs.init or
goes_def u0ff := sfG sfiH 0 [false, false]
touch_def u0ffT := sfT sfiH 0 [false, false]
touch_def u0ffW := sfW sfiH 0 [false, false]
goes_def u21ft := sfG sfiH 21 [false, true]
touch_def u21ftT := sfT sfiH 21 [false, true]
touch_def u21ftW := sfW sfiH 21 [false, true]
goes_def u53 := sfG sfiH 53 []
touch_def u53T := sfT sfiH 53 []
touch_def u53W := sfW sfiH 53 []
goes_def u56 := sfG sfiH 56 []
touch_def u56T := sfT sfiH 56 []
touch_def u56W := sfW sfiH 56 []
goes_def u62t := sfG sfiH 62 [true]
touch_def u62tT := sfT sfiH 62 [true]
touch_def u62tW := sfW sfiH 62 [true]
goes_def u62f := sfG sfiH 62 [false]
touch_def u62fT := sfT sfiH 62 [false]
touch_def u62fW := sfW sfiH 62 [false]
goes_def u70 := sfG sfiH 70 []
touch_def u70T := sfT sfiH 70 []
touch_def u70W := sfW sfiH 70 []
goes_def u71t := sfG sfiH 71 [true]
touch_def u71tT := sfT sfiH 71 [true]
touch_def u71tW := sfW sfiH 71 [true]
goes_def u71f := sfG sfiH 71 [false]
touch_def u71fT := sfT sfiH 71 [false]
touch_def u71fW := sfW sfiH 71 [false]
goes_def u72t := sfG sfiH 72 [true]
touch_def u72tT := sfT sfiH 72 [true]
touch_def u72tW := sfW sfiH 72 [true]
goes_def u82 := sfG sfiH 82 []
touch_def u82T := sfT sfiH 82 []
touch_def u82W := sfW sfiH 82 []
goes_def u100ff := sfG sfoT 100 [false, false]
touch_def u100ffT := sfT sfoT 100 [false, false]
touch_def u100ffW := sfW sfoT 100 [false, false]
goes_def u122 := sfG sfoT 122 []
touch_def u122T := sfT sfoT 122 []
touch_def u122W := sfW sfoT 122 []
goes_def u124tft := sfG sfoT 124 [true, false, true]
touch_def u124tftT := sfT sfoT 124 [true, false, true]
touch_def u124tftW := sfW sfoT 124 [true, false, true]
goes_def u124f := sfG sfoT 124 [false]
touch_def u124fT := sfT sfoT 124 [false]
touch_def u124fW := sfW sfoT 124 [false]
goes_def u129 := sfG sfoT 129 []
touch_def u129T := sfT sfoT 129 []
touch_def u129W := sfW sfoT 129 []
goes_def u136t := sfG sfoT 136 [true]
touch_def u136tT := sfT sfoT 136 [true]
touch_def u136tW := sfW sfoT 136 [true]
goes_def u136f := sfG sfoT 136 [false]
touch_def u136fT := sfT sfoT 136 [false]
touch_def u136fW := sfW sfoT 136 [false]
goes_def u144 := sfG sfoT 144 []
touch_def u144T := sfT sfoT 144 []
touch_def u144W := sfW sfoT 144 []
goes_def u145t := sfG sfoT 145 [true]
touch_def u145tT := sfT sfoT 145 [true]
touch_def u145tW := sfW sfoT 145 [true]
goes_def u145f := sfG sfoT 145 [false]
touch_def u145fT := sfT sfoT 145 [false]
touch_def u145fW := sfW sfoT 145 [false]
goes_def u146t := sfG sfoT 146 [true]
touch_def u146tT := sfT sfoT 146 [true]
touch_def u146tW := sfW sfoT 146 [true]
goes_def u156 := sfG sfoT 156 []
touch_def u156T := sfT sfoT 156 []
touch_def u156W := sfW sfoT 156 []
goes_def u161 := sfG sfoT 161 []
touch_def u161T := sfT sfoT 161 []
touch_def u161W := sfW sfoT 161 []
goes_def u163 := sfG sfoT 163 []
touch_def u163T := sfT sfoT 163 []
touch_def u163W := sfW sfoT 163 []
goes_def u164t := sfG sfoT 164 [true]
touch_def u164tT := sfT sfoT 164 [true]
touch_def u164tW := sfW sfoT 164 [true]
goes_def u169t := sfG sfoT 169 [true]
touch_def u169tT := sfT sfoT 169 [true]
touch_def u169tW := sfW sfoT 169 [true]
goes_def u169f := sfG sfoT 169 [false]
touch_def u169fT := sfT sfoT 169 [false]
touch_def u169fW := sfW sfoT 169 [false]
goes_def u173 := sfG sfoT 173 []
touch_def u173T := sfT sfoT 173 []
touch_def u173W := sfW sfoT 173 []
goes_def u175 := sfG sfoT 175 []
touch_def u175T := sfT sfoT 175 []
touch_def u175W := sfW sfoT 175 []
goes_def u176t := sfG sfoT 176 [true]
touch_def u176tT := sfT sfoT 176 [true]
touch_def u176tW := sfW sfoT 176 [true]
goes_def u187t := sfG sfoT 187 [true]
touch_def u187tT := sfT sfoT 187 [true]
touch_def u187tW := sfW sfoT 187 [true]
goes_def u187f := sfG sfoT 187 [false]
touch_def u187fT := sfT sfoT 187 [false]
touch_def u187fW := sfW sfoT 187 [false]
goes_def u191t := sfG sfoT 191 [true]
touch_def u191tT := sfT sfoT 191 [true]
touch_def u191tW := sfW sfoT 191 [true]
goes_def u191f := sfG sfoT 191 [false]
touch_def u191fT := sfT sfoT 191 [false]
touch_def u191fW := sfW sfoT 191 [false]
goes_def u199 := sfG sfoT 199 []
touch_def u199T := sfT sfoT 199 []
touch_def u199W := sfW sfoT 199 []
goes_def u201 := sfG sfoT 201 []
touch_def u201T := sfT sfoT 201 []
touch_def u201W := sfW sfoT 201 []
goes_def u202t := sfG sfoT 202 [true]
touch_def u202tT := sfT sfoT 202 [true]
touch_def u202tW := sfW sfoT 202 [true]
goes_def u210 := sfG sfoT 210 []
touch_def u210T := sfT sfoT 210 []
touch_def u210W := sfW sfoT 210 []
goes_def u212ft := sfG sfoT 212 [false, true]
touch_def u212ftT := sfT sfoT 212 [false, true]
touch_def u212ftW := sfW sfoT 212 [false, true]
goes_def u213t := sfG sfoT 213 [true]
touch_def u213tT := sfT sfoT 213 [true]
touch_def u213tW := sfW sfoT 213 [true]
goes_def u243t := sfG sfoT 243 [true]
touch_def u243tT := sfT sfoT 243 [true]
touch_def u243tW := sfW sfoT 243 [true]
goes_def u243f := sfG sfoT 243 [false]
touch_def u243fT := sfT sfoT 243 [false]
touch_def u243fW := sfW sfoT 243 [false]
goes_def u245t := sfG sfoT 245 [true]
touch_def u245tT := sfT sfoT 245 [true]
touch_def u245tW := sfW sfoT 245 [true]
goes_def u245f := sfG sfoT 245 [false]
touch_def u245fT := sfT sfoT 245 [false]
touch_def u245fW := sfW sfoT 245 [false]
goes_def u254 := sfG sfoT 254 []
touch_def u254T := sfT sfoT 254 []
touch_def u254W := sfW sfoT 254 []
goes_def u256 := sfG sfoT 256 []
touch_def u256T := sfT sfoT 256 []
touch_def u256W := sfW sfoT 256 []
goes_def u285t := sfG sfoT 285 [true]
touch_def u285tT := sfT sfoT 285 [true]
touch_def u285tW := sfW sfoT 285 [true]
goes_def u285f := sfG sfoT 285 [false]
touch_def u285fT := sfT sfoT 285 [false]
touch_def u285fW := sfW sfoT 285 [false]
goes_def u287t := sfG sfoT 287 [true]
touch_def u287tT := sfT sfoT 287 [true]
touch_def u287tW := sfW sfoT 287 [true]
goes_def u287f := sfG sfoT 287 [false]
touch_def u287fT := sfT sfoT 287 [false]
touch_def u287fW := sfW sfoT 287 [false]
goes_def u296 := sfG sfoT 296 []
touch_def u296T := sfT sfoT 296 []
touch_def u296W := sfW sfoT 296 []
goes_def u298 := sfG sfoT 298 []
touch_def u298T := sfT sfoT 298 []
touch_def u298W := sfW sfoT 298 []
goes_def u310 := sfG givT 310 []
touch_def u310T := sfT givT 310 []
touch_def u310W := sfW givT 310 []
goes_def u313 := sfG givT 313 []
touch_def u313T := sfT givT 313 []
touch_def u313W := sfW givT 313 []
goes_def u327 := sfG givT 327 []
touch_def u327T := sfT givT 327 []
touch_def u327W := sfW givT 327 []
goes_def u334t := sfG givT 334 [true]
touch_def u334tT := sfT givT 334 [true]
touch_def u334tW := sfW givT 334 [true]
goes_def u334f := sfG givT 334 [false]
touch_def u334fT := sfT givT 334 [false]
touch_def u334fW := sfW givT 334 [false]
goes_def u344 := sfG givT 344 []
touch_def u344T := sfT givT 344 []
touch_def u344W := sfW givT 344 []
goes_def u648 := sfG cmT 648 []
touch_def u648T := sfT cmT 648 []
touch_def u648W := sfW cmT 648 []
goes_def u660t := sfG cmT 660 [true]
touch_def u660tT := sfT cmT 660 [true]
touch_def u660tW := sfW cmT 660 [true]
goes_def u660ft := sfG cmT 660 [false, true]
touch_def u660ftT := sfT cmT 660 [false, true]
touch_def u660ftW := sfW cmT 660 [false, true]
goes_def u660ff := sfG cmT 660 [false, false]
touch_def u660ffT := sfT cmT 660 [false, false]
touch_def u660ffW := sfW cmT 660 [false, false]
goes_def u668 := sfG cmT 668 []
touch_def u668T := sfT cmT 668 []
touch_def u668W := sfW cmT 668 []
goes_def u675ft := sfG cmT 675 [false, true]
touch_def u675ftT := sfT cmT 675 [false, true]
touch_def u675ftW := sfW cmT 675 [false, true]
goes_def u700t := sfG cmT 700 [true]
touch_def u700tT := sfT cmT 700 [true]
touch_def u700tW := sfW cmT 700 [true]
goes_def u700f := sfG cmT 700 [false]
touch_def u700fT := sfT cmT 700 [false]
touch_def u700fW := sfW cmT 700 [false]
goes_def u702t := sfG cmT 702 [true]
touch_def u702tT := sfT cmT 702 [true]
touch_def u702tW := sfW cmT 702 [true]
goes_def u702f := sfG cmT 702 [false]
touch_def u702fT := sfT cmT 702 [false]
touch_def u702fW := sfW cmT 702 [false]
goes_def u711 := sfG cmT 711 []
touch_def u711T := sfT cmT 711 []
touch_def u711W := sfW cmT 711 []
goes_def u713 := sfG cmT 713 []
touch_def u713T := sfT cmT 713 []
touch_def u713W := sfW cmT 713 []
-- the instructions at the cut points; that the runs begin
theorem y0 : (sfiH[0]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem j21 : sfiH[21]? = some (.ldr 10 10 32) := by kernel_rfl
theorem s21ft' : (Cs.step sfiH 21 Cs.init [false, true]).isSome = true := by kernel_rfl
theorem j53 : sfiH[53]? = some (.str 16 15 48) := by kernel_rfl
theorem s53' : (Cs.step sfiH 53 Cs.init []).isSome = true := by kernel_rfl
theorem j56 : sfiH[56]? = some (.str 16 14 104) := by kernel_rfl
theorem s56' : (Cs.step sfiH 56 Cs.init []).isSome = true := by kernel_rfl
theorem j62 : sfiH[62]? = some (.ldr 12 11 0) := by kernel_rfl
theorem s62t' : (Cs.step sfiH 62 Cs.init [true]).isSome = true := by kernel_rfl
theorem s62f' : (Cs.step sfiH 62 Cs.init [false]).isSome = true := by kernel_rfl
theorem j70 : sfiH[70]? = some (.ldaxr 12 11) := by kernel_rfl
theorem s70' : (Cs.step sfiH 70 Cs.init []).isSome = true := by kernel_rfl
theorem j71 : sfiH[71]? = some (.stlxr 0 31 11) := by kernel_rfl
theorem s71t' : (Cs.step sfiH 71 Cs.init [true]).isSome = true := by kernel_rfl
theorem s71f' : (Cs.step sfiH 71 Cs.init [false]).isSome = true := by kernel_rfl
theorem y72 : (sfiH[72]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem y82 : (sfiH[82]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem y100 : (sfoT[100]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem j122 : sfoT[122]? = some (.str 10 14 104) := by kernel_rfl
theorem s122' : (Cs.step sfoT 122 Cs.init []).isSome = true := by kernel_rfl
theorem j124 : sfoT[124]? = some (.ldr 12 11 0) := by kernel_rfl
theorem s124tft' : (Cs.step sfoT 124 Cs.init [true, false, true]).isSome = true := by kernel_rfl
theorem s124f' : (Cs.step sfoT 124 Cs.init [false]).isSome = true := by kernel_rfl
theorem j129 : sfoT[129]? = some (.str 10 14 104) := by kernel_rfl
theorem s129' : (Cs.step sfoT 129 Cs.init []).isSome = true := by kernel_rfl
theorem j136 : sfoT[136]? = some (.ldr 12 11 0) := by kernel_rfl
theorem s136t' : (Cs.step sfoT 136 Cs.init [true]).isSome = true := by kernel_rfl
theorem s136f' : (Cs.step sfoT 136 Cs.init [false]).isSome = true := by kernel_rfl
theorem j144 : sfoT[144]? = some (.ldaxr 12 11) := by kernel_rfl
theorem s144' : (Cs.step sfoT 144 Cs.init []).isSome = true := by kernel_rfl
theorem j145 : sfoT[145]? = some (.stlxr 0 31 11) := by kernel_rfl
theorem s145t' : (Cs.step sfoT 145 Cs.init [true]).isSome = true := by kernel_rfl
theorem s145f' : (Cs.step sfoT 145 Cs.init [false]).isSome = true := by kernel_rfl
theorem y146 : (sfoT[146]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem y156 : (sfoT[156]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem j161 : sfoT[161]? = some (.ldaxr 1 0) := by kernel_rfl
theorem s161' : (Cs.step sfoT 161 Cs.init []).isSome = true := by kernel_rfl
theorem j163 : sfoT[163]? = some (.stlxr 3 1 0) := by kernel_rfl
theorem s163' : (Cs.step sfoT 163 Cs.init []).isSome = true := by kernel_rfl
theorem y164 : (sfoT[164]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem j169 : sfoT[169]? = some (.ldr 12 11 0) := by kernel_rfl
theorem s169t' : (Cs.step sfoT 169 Cs.init [true]).isSome = true := by kernel_rfl
theorem s169f' : (Cs.step sfoT 169 Cs.init [false]).isSome = true := by kernel_rfl
theorem j173 : sfoT[173]? = some (.ldaxr 1 0) := by kernel_rfl
theorem s173' : (Cs.step sfoT 173 Cs.init []).isSome = true := by kernel_rfl
theorem j175 : sfoT[175]? = some (.stlxr 3 1 0) := by kernel_rfl
theorem s175' : (Cs.step sfoT 175 Cs.init []).isSome = true := by kernel_rfl
theorem y176 : (sfoT[176]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem y187 : (sfoT[187]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem j191 : sfoT[191]? = some (.ldr 12 11 0) := by kernel_rfl
theorem s191t' : (Cs.step sfoT 191 Cs.init [true]).isSome = true := by kernel_rfl
theorem s191f' : (Cs.step sfoT 191 Cs.init [false]).isSome = true := by kernel_rfl
theorem j199 : sfoT[199]? = some (.ldaxr 1 0) := by kernel_rfl
theorem s199' : (Cs.step sfoT 199 Cs.init []).isSome = true := by kernel_rfl
theorem j201 : sfoT[201]? = some (.stlxr 3 1 0) := by kernel_rfl
theorem s201' : (Cs.step sfoT 201 Cs.init []).isSome = true := by kernel_rfl
theorem y202 : (sfoT[202]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem j210 : sfoT[210]? = some (.ldaxr 1 0) := by kernel_rfl
theorem s210' : (Cs.step sfoT 210 Cs.init []).isSome = true := by kernel_rfl
theorem j212 : sfoT[212]? = some (.stlxr 3 1 0) := by kernel_rfl
theorem s212ft' : (Cs.step sfoT 212 Cs.init [false, true]).isSome = true := by kernel_rfl
theorem y213 : (sfoT[213]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem j243 : sfoT[243]? = some (.addsub true true 31 15 (.reg 10)) := by kernel_rfl
theorem s243t' : (Cs.step sfoT 243 Cs.init [true]).isSome = true := by kernel_rfl
theorem s243f' : (Cs.step sfoT 243 Cs.init [false]).isSome = true := by kernel_rfl
theorem j245 : sfoT[245]? = some (.ldr 11 15 32) := by kernel_rfl
theorem s245t' : (Cs.step sfoT 245 Cs.init [true]).isSome = true := by kernel_rfl
theorem s245f' : (Cs.step sfoT 245 Cs.init [false]).isSome = true := by kernel_rfl
theorem j254 : sfoT[254]? = some (.ldr 24 15 48) := by kernel_rfl
theorem s254' : (Cs.step sfoT 254 Cs.init []).isSome = true := by kernel_rfl
theorem j256 : sfoT[256]? = some (.ldr 25 15 56) := by kernel_rfl
theorem s256' : (Cs.step sfoT 256 Cs.init []).isSome = true := by kernel_rfl
theorem j285 : sfoT[285]? = some (.addsub true true 31 15 (.reg 10)) := by kernel_rfl
theorem s285t' : (Cs.step sfoT 285 Cs.init [true]).isSome = true := by kernel_rfl
theorem s285f' : (Cs.step sfoT 285 Cs.init [false]).isSome = true := by kernel_rfl
theorem j287 : sfoT[287]? = some (.ldr 11 15 32) := by kernel_rfl
theorem s287t' : (Cs.step sfoT 287 Cs.init [true]).isSome = true := by kernel_rfl
theorem s287f' : (Cs.step sfoT 287 Cs.init [false]).isSome = true := by kernel_rfl
theorem j296 : sfoT[296]? = some (.ldr 24 15 48) := by kernel_rfl
theorem s296' : (Cs.step sfoT 296 Cs.init []).isSome = true := by kernel_rfl
theorem j298 : sfoT[298]? = some (.ldr 25 15 56) := by kernel_rfl
theorem s298' : (Cs.step sfoT 298 Cs.init []).isSome = true := by kernel_rfl
theorem y310 : (givT[310]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem j313 : givT[313]? = some (.str 12 11 48) := by kernel_rfl
theorem s313' : (Cs.step givT 313 Cs.init []).isSome = true := by kernel_rfl
theorem j327 : givT[327]? = some (.str 31 11 0) := by kernel_rfl
theorem s327' : (Cs.step givT 327 Cs.init []).isSome = true := by kernel_rfl
theorem j334 : givT[334]? = some (.ldr 10 12 0) := by kernel_rfl
theorem s334t' : (Cs.step givT 334 Cs.init [true]).isSome = true := by kernel_rfl
theorem s334f' : (Cs.step givT 334 Cs.init [false]).isSome = true := by kernel_rfl
theorem y344 : (givT[344]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem y648 : (cmT[648]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem j660 : cmT[660]? = some (.ldr 12 11 0) := by kernel_rfl
theorem s660t' : (Cs.step cmT 660 Cs.init [true]).isSome = true := by kernel_rfl
theorem s660ft' : (Cs.step cmT 660 Cs.init [false, true]).isSome = true := by kernel_rfl
theorem s660ff' : (Cs.step cmT 660 Cs.init [false, false]).isSome = true := by kernel_rfl
theorem j668 : cmT[668]? = some (.ldr 15 15 32) := by kernel_rfl
theorem s668' : (Cs.step cmT 668 Cs.init []).isSome = true := by kernel_rfl
theorem y675 : (cmT[675]?.elim true fun i => !isEx i) = true := by kernel_rfl
theorem j700 : cmT[700]? = some (.addsub true true 31 15 (.reg 10)) := by kernel_rfl
theorem s700t' : (Cs.step cmT 700 Cs.init [true]).isSome = true := by kernel_rfl
theorem s700f' : (Cs.step cmT 700 Cs.init [false]).isSome = true := by kernel_rfl
theorem j702 : cmT[702]? = some (.ldr 11 15 32) := by kernel_rfl
theorem s702t' : (Cs.step cmT 702 Cs.init [true]).isSome = true := by kernel_rfl
theorem s702f' : (Cs.step cmT 702 Cs.init [false]).isSome = true := by kernel_rfl
theorem j711 : cmT[711]? = some (.ldr 24 15 48) := by kernel_rfl
theorem s711' : (Cs.step cmT 711 Cs.init []).isSome = true := by kernel_rfl
theorem j713 : cmT[713]? = some (.ldr 25 15 56) := by kernel_rfl
theorem s713' : (Cs.step cmT 713 Cs.init []).isSome = true := by kernel_rfl
end A64proof.Gcr
