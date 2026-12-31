import A64proof.CollRuns
import A64proof.Own

/-!
# The words in which a thread waits for another's collection

`emit-aarch64-stw-park`, the 120 words before the collector's entry.  x14 is the thread's record.  It pushes x1-x4, publishes its SP and its frontier, says PARKED (1), wakes the collector if that sleeps, and waits for the
flag at 0x10000FC8 to be 0; then it says RUNNING (3), pops and returns.

What other threads look at or write to, it touches with one instruction each; `cuts` are these (and 28, the store of the frontier).  Each `goes_def` goes from one of them to the next, or to one from the word after a store that failed or after a system call.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
def parkW : List UInt32 := [
  0xa9bf0be1, 0xa9bf13e3, 0x910003f0, 0xf90039d0, 0xd281ff10, 0xf2a20010, 0xb840020f, 0xf10001ff, 0x54000180, 0xd29ffd0f,
  0xf2a2000f, 0xd53bd050, 0x8b1001ef, 0xf94001ef, 0xf94009ef, 0xd37ef5ef, 0xd281e110, 0xf2a20010, 0x8b0f0210, 0x14000003,
  0xd281e110, 0xf2a20010, 0xf940020f, 0xf10001ff, 0x54000061, 0xd280080f, 0xf2a2000f, 0xd37ffb10, 0xf90019f0, 0xd2800030,
  0xd5033bbf, 0xf90035d0, 0xd5033bbf, 0xd281f90b, 0xf2a2000b, 0xc8dffd6c, 0xf100019f, 0x54000240, 0xd281b50f, 0xf2a2000f,
  0xf94001ef, 0x91404def, 0x910301eb, 0xc85ffd6c, 0xc800fd7f, 0xf100001f, 0x54ffffa1, 0xf100019f, 0x540000e0, 0xaa0b03e0,
  0xd2800022, 0xd2801021, 0xd2800003, 0xd2800c48, 0xd4000001, 0xd281b50f, 0xf2a2000f, 0xf94001ef, 0x91404def, 0x910321e0,
  0xc85ffc01, 0x91000421, 0xc803fc01, 0xf100007f, 0x54ffff81, 0xd5033bbf, 0xd281f90b, 0xf2a2000b, 0xc8dffd6c, 0xf100019f,
  0x54000440, 0x910381e0, 0xc85ffc01, 0x91000421, 0xc803fc01, 0xf100007f, 0x54ffff81, 0xaa0b03e0, 0xaa0c03e2, 0xd2801001,
  0xd285a003, 0xf2a02623, 0xa9bf0fff, 0x910003e3, 0xd2800c48, 0xd4000001, 0x910043ff, 0x9101b801, 0xf100003f, 0x54fffd21,
  0xc8dffd6c, 0xf100019f, 0x54fffcc1, 0xd281b50f, 0xf2a2000f, 0xf94001ef, 0x91404def, 0x9103a1e0, 0xc85ffc01, 0x91000421,
  0xc803fc01, 0xf100007f, 0x54ffff81, 0x17ffffdb, 0xd281b50f, 0xf2a2000f, 0xf94001ef, 0x91404def, 0x910321e0, 0xc85ffc01,
  0xd1000421, 0xc803fc01, 0xf100007f, 0x54ffff81, 0xd2800070, 0xf90035d0, 0xd5033bbf, 0xa8c113e3, 0xa8c10be1, 0xd65f03c0]

/-- What the words say; the two `svc`s are not instructions of `A64.lean`'s. -/
def decH (l : List UInt32) : List I := l.map fun w => (decode w.toNat).getD (.brr 0)
section
open Lean Elab Term Meta
unsafe def evalLisU (e : Expr) : MetaM (List I) := evalExpr (List I) (mkApp (.const ``List [0]) (.const ``I [])) e
@[implemented_by evalLisU] opaque evalLis (e : Expr) : MetaM (List I)
elab "decH_lit% " t:term : term => do
  let e ← elabTerm (← `(decH $t)) (mkApp (.const ``List [0]) (.const ``I []))
  synthesizeSyntheticMVarsNoPostponing
  return toExpr (← evalLis (← instantiateMVars e))
end
def parkT : List I := decH_lit% parkW
set_option maxRecDepth 100000 in
theorem park_dec : decH parkW = parkT := by unfold parkT; exact rfl

/-- Where another thread's words are touched, and the return. -/
def cuts : List Nat := [28, 31, 35, 43, 44, 54, 60, 62, 68, 72, 74, 85, 90, 98, 100, 109, 111, 115, 119]

/-- A run of `park` from word `pc`, and what it touches. -/
abbrev pkG (pc : Nat) (or : List Bool) : CsOut := Cs.goes parkT cuts pc Cs.init or
abbrev pkT (pc : Nat) (or : List Bool) : List (Ex × Nat) := Cs.goesT parkT cuts pc Cs.init or
/-- And what it writes. -/
abbrev pkW (pc : Nat) (or : List Bool) : List (Ex × Nat) := Cs.runW parkT cuts 2000 pc Cs.init or
goes_def k0ft := pkG 0 [false, true]
touch_def k0ftT := pkT 0 [false, true]
touch_def k0ftW := pkW 0 [false, true]
goes_def k28 := pkG 28 []
touch_def k28T := pkT 28 []
goes_def k31 := pkG 31 []
touch_def k31T := pkT 31 []
goes_def k35t := pkG 35 [true]
touch_def k35tT := pkT 35 [true]
goes_def k35f := pkG 35 [false]
touch_def k35fT := pkT 35 [false]
goes_def k43 := pkG 43 []
touch_def k43T := pkT 43 []
goes_def k44t := pkG 44 [true]
touch_def k44tT := pkT 44 [true]
goes_def k44f := pkG 44 [false]
touch_def k44fT := pkT 44 [false]
goes_def k45t := pkG 45 [true]
touch_def k45tT := pkT 45 [true]
goes_def k55 := pkG 55 []
touch_def k55T := pkT 55 []
goes_def k60 := pkG 60 []
touch_def k60T := pkT 60 []
goes_def k62 := pkG 62 []
touch_def k62T := pkT 62 []
goes_def k63t := pkG 63 [true]
touch_def k63tT := pkT 63 [true]
goes_def k68t := pkG 68 [true]
touch_def k68tT := pkT 68 [true]
goes_def k68f := pkG 68 [false]
touch_def k68fT := pkT 68 [false]
goes_def k72 := pkG 72 []
touch_def k72T := pkT 72 []
goes_def k74 := pkG 74 []
touch_def k74T := pkT 74 []
touch_def k74W := pkW 74 []
goes_def k75t := pkG 75 [true]
touch_def k75tT := pkT 75 [true]
goes_def k86t := pkG 86 [true]
touch_def k86tT := pkT 86 [true]
goes_def k86f := pkG 86 [false]
touch_def k86fT := pkT 86 [false]
goes_def k90t := pkG 90 [true]
touch_def k90tT := pkT 90 [true]
goes_def k90f := pkG 90 [false]
touch_def k90fT := pkT 90 [false]
goes_def k98 := pkG 98 []
touch_def k98T := pkT 98 []
goes_def k100 := pkG 100 []
touch_def k100T := pkT 100 []
goes_def k101t := pkG 101 [true]
touch_def k101tT := pkT 101 [true]
goes_def k109 := pkG 109 []
touch_def k109T := pkT 109 []
goes_def k111 := pkG 111 []
touch_def k111T := pkT 111 []
goes_def k112t := pkG 112 [true]
touch_def k112tT := pkT 112 [true]
goes_def k115 := pkG 115 []
touch_def k115T := pkT 115 []
/-- The other runs write nothing but what their first instruction does (1: it is a store). -/
def pkE : List (Nat × List Bool × Nat) := [(28, [], 1), (31, [], 1), (35, [true], 0), (35, [false], 0), (43, [], 0), (44, [true], 1), (44, [false], 1), (45, [true], 0), (55, [], 0), (60, [], 0), (62, [], 1), (63, [true], 0),
  (68, [true], 0), (68, [false], 0), (72, [], 0), (75, [true], 0), (86, [true], 0), (86, [false], 0), (90, [true], 0), (90, [false], 0), (98, [], 0), (100, [], 1), (101, [true], 0), (109, [], 0), (111, [], 1), (112, [true], 0), (115, [], 1)]
theorem pkW_e : (pkE.all fun p => ((pkW p.1 p.2.1).drop p.2.2).isEmpty) = true := by kernel_rfl
end A64proof.Gcr
