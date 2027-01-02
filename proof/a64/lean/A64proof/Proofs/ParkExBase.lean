import A64proof.Proofs.AmongCollB
import A64proof.Proofs.SeatRun

/-!
# A whole run in which another thread's cons moves, 1: the process
-/
namespace A64proof
namespace DemoWt
open Mvmproof Gcr
attribute [local instance] anyLoc

/-! ## The program of the second thread, and the code -/

/-- A poll; a GC check; VR := V0. -/
def body1 (off : Int) : Array Ins := #[.look off, .op .gcCheck, .op (.mov 16 0), .ret]
def ent1 : Nat := 40
def adr1 : Array Nat :=
  letI := Loc.of 0 (by decide)
  let a := ent1 + prologueT.length
  let b := a + 4
  let c := b + (emitC .gcCheck).length
  let d := c + (emit (.mov 16 0)).length
  #[a, b, c, d, d + retT.length]
/-- From the poll's branch to its tail, which is behind the return; and from the tail's last word back. -/
def offP : Int := (adr1.getD 4 0 : Int) - (adr1.getD 0 0 + 3 : Nat)
def bakP : Int := (adr1.getD 0 0 + 4 : Nat) - ((adr1.getD 4 0 + 28 : Nat) : Int)
/-- The words: first those to which the calls return, `b .+4` and `b .`; then the function. -/
def pw : List UInt32 :=
  letI := Loc.of 0 (by decide)
  Demo.padTo 256 (Demo.padTo ent1 [0x14000001, 0x14000000] ++ (prologueT ++ ([eAddImm 16 18 0xFC8, ldW, eSubsImm 31 16 0, eBcondOff 1 offP] ++ (emitC .gcCheck ++ (emit (.mov 16 0) ++ (retT ++ clampT bakP))))))
def code : List UInt32 := pw ++ DemoAm.code.drop 256
/-- Where everything is: as in `AmidEx.lean`. -/
def L : Wl := { DemoAm.L with code := code }

/-! ## Memory, and the two machines -/

/-- Words written, the last one first. -/
def wrs (l : List (Nat × Nat)) (M : Nat → UInt8) : Nat → UInt8 := l.foldr (fun p M => write64 M (UInt64.ofNat p.1) (UInt64.ofNat p.2)) M
/-- What the first thread's way to the flag has written, and its loop's two words: it is to look at record 0. -/
def w0L : List (Nat × Nat) := (0x4007FEE8, 0) :: DemoCo.AN.filter fun p => p.1 != 0x4007FEE8
/-- The second thread runs: its record; its CPU's block, number and region; that region's frontier and limit. -/
def w1L : List (Nat × Nat) := [(0x230131E8, 3), (0x230131F0, 0), (0x1020FFE8, 0x21001000), (0x21001010, 2), (0x10000F10, 0x26001000), (0x26001030, 2 * 0x70000000), (0x26001038, 2 * 0x70001000)]
/-- **Memory at the start.** -/
def M0 : Nat → UInt8 := wrs (w1L ++ w0L) DemoSt.s1.mem
/-- **The first thread**: it has the flag, and is about to look at the first record. -/
def a0 : A := { DemoAm.mc with pc := 0x401BCC, reg := DemoAm.T.K0, sp := 0x4007FED0, mem := M0 }
/-- **The second one**, at its function's first word, with the cons in x0; x30 is the word `b .`. -/
def c0 : A := { DemoAm.mc with
  pc := 0x4000A0
  reg := fun i => if i = 0 then 0x50000001 else if i = 18 then 0x10000000 else if i = 24 then 0x70000000 else if i = 25 then 0x70001000 else if i = 26 then 0x60000001 else if i = 28 then 0x400400 else if i = 30 then 0x400004 else 0
  sp := 0x24FFFFE0
  tp := 0x200000
  mem := M0 }

/-! ## The collector is there -/

theorem len : pw.length = 256 ∧ code.length = 3711 ∧ DemoAm.code.length = 3711 := by decide +kernel
/-- From word 256 on the code is that of `AmidEx.lean`. -/
theorem same {i : Nat} (h : 256 ≤ i) : code[i]? = DemoAm.code[i]? := by
  unfold code
  rw [List.getElem?_append_right (by rw [len.1]; exact h), len.1, List.getElem?_drop, show 256 + (i - 256) = i by omega]
section
variable {W : List UInt32} {T : List I} {x : UInt32} {n : Nat}
theorem mvX (h : RtAx DemoAm.code 0x400000 (0x400404 + 4 * n) W T) : RtAx code 0x400000 (0x400404 + 4 * n) W T :=
  ⟨h.ge, h.al, fun i hi => by rw [← h.at_ i hi]; exact same (by omega), h.top, h.dec⟩
theorem mv (h : RtAt DemoAm.code 0x400000 (0x400404 + 4 * n) W T) : RtAt code 0x400000 (0x400404 + 4 * n) W T := ⟨mvX h.toRtAx, h.nx⟩
theorem mvF {p : Nat} (q : 0x400400 ≤ p) (h : fetch DemoAm.code 0x400000 p = some x) : fetch code 0x400000 p = some x := by
  rw [← h]; unfold fetch
  rw [same (by omega)]
end
theorem coll : CollAtS code 0x400000 0x400400 := by
  let C0 : Rcx := { UseS.C with code := DemoAm.code, base := 0x400000, A := 0x400404 }
  obtain ⟨E, K, F, t⟩ := DemoAm.coll.all C0 rfl rfl rfl
  obtain ⟨P, S, L⟩ := DemoAm.coll.stp C0 rfl rfl rfl
  refine ⟨⟨fun C h1 h2 h3 => ?_, by decide, ⟨256, by decide⟩⟩, fun C h1 h2 h3 => ?_⟩ <;> have h3 : C.A = 0x400404 := h3
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> rw [h1, h2, h3]
    · exact mv E.a
    · exact mv E.h
    · exact mv E.i
    · exact mvX E.b
    · exact mvF (by decide) E.t
    · exact mv E.c
    · exact mv E.d
    · exact mv (n := 0) K.s
    · exact mv K.r
    · exact mv K.g
    · exact mv K.l
    · exact mv F.z
    · exact mv F.a
    · exact mv F.b
    · exact mv F.c
    · exact mv F.d
    · exact mvF (by decide) F.t
    · exact mv F.e
    · exact mvX F.f
    · exact mvF (by decide) t
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> rw [h1, h2, h3]
    · exact mvX P.a
    · exact mv P.b
    · exact mv P.c
    · exact mv S.r
    · exact mv S.a
    · exact mv S.n
    · exact mv S.b
    · exact mv L.e
    · exact mv L.r
    · exact mv L.p
theorem ok : L.Ok := Wl.ok_of (by decide +kernel) (by decide)
end DemoWt
end A64proof
