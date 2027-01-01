import A64proof.Proofs.Instance14
import A64proof.Proofs.Settled
import A64proof.Proofs.CollExCode

/-!
# A program that collects: the program, and its run up to the GC check

There are two such machines, as in `CollExBase.lean`: in one threads have never been started; in the other they have, and the one that runs is on CPU 2 and has that CPU's space.
-/
namespace A64proof
namespace DemoMv
open Mvmproof Gcr
open Demo (fs nil back cfg_lt win_lt)
open DemoB (G geo inG hG bt)

/-! ## The program and the collector, in memory -/

/-- V1 := (V0 . NIL); a GC check; VR := V1. -/
def body0 : Array Ins := #[.op (.cons 1 0 19), .op .gcCheck, .op (.mov 16 1), .ret]
def ent0 : Nat := 40
def adr0 : Array Nat :=
  letI := Loc.of 0 (by decide)
  let a := ent0 + prologueT.length
  let b := a + (DemoB.alloc 0 (.cons 1 0 19)).length
  let c := b + (emitC .gcCheck).length
  let d := c + (emit (.mov 16 1)).length
  #[a, b, c, d, d + retT.length]
/-- The program's words. -/
def pw : List UInt32 :=
  letI := Loc.of 0 (by decide)
  Demo.padTo 256 (Demo.padTo ent0 (bitSub 0xE18 ++ bitSub 0xE40) ++ (prologueT ++ (DemoB.alloc (adr0.getD 0 0) (.cons 1 0 19) ++ (emitC .gcCheck ++ (emit (.mov 16 1) ++ retT)))))
/-- All of them: the collector's behind the program's. -/
def code : List UInt32 := pw ++ Use.code

/-- What the program is shown to be in: the collector's first word is not there. -/
def img : Img := { code := (blank code 256).toArray, base := 0x400000, fns := #[⟨0, ent0, ent0, body0, adr0, #[]⟩] }
theorem placed : Placed img.prog img.code.toList img.base img.ent img.obj img.adr img.cch := Img.placedB_sound (I := img) (by decide +kernel)

theorem placed' : Placed img.prog (blank code 256) 0x400000 img.ent img.obj img.adr img.cch := by
  have := placed; rwa [show img.code.toList = blank code 256 from Code.ofArray_toList _] at this

/-! ### The collector is there -/

/-! Behind any 256 words `pw`. -/
section
local instance : Use.Md := ⟨false⟩
variable {pw : List UInt32} (l : pw.length = 256)
include l
theorem cw (j : Nat) : (pw ++ Use.code)[256 + j]? = Use.code[j]? := by
  rw [List.getElem?_append_right (by omega), l, Nat.add_sub_cancel_left]
theorem relocX {W : List UInt32} {T : List I} (n : Nat) (h : RtAx Use.C.code Use.C.base (Use.C.A + 4 * n) W T) : RtAx (pw ++ Use.code) 0x400000 (0x400404 + 4 * n) W T := by
  have e : Use.C.A + 4 * n - Use.C.base = 4 * (n + 1) := by show Use.A + 4 * n - (Use.A - 4) = _; unfold Use.A; omega
  have t : 0x2119a0c + 4 * n + 4 * W.length < 2 ^ 64 := h.top
  refine ⟨by omega, by omega, fun i hi => ?_, by omega, h.dec⟩
  have q := h.at_ i hi
  rw [e, Nat.mul_div_cancel_left _ (by decide)] at q
  rw [show (0x400404 + 4 * n - 0x400000) / 4 + i = 256 + (n + 1 + i) by omega, cw l]; exact q
theorem reloc {W : List UInt32} {T : List I} (n : Nat) (h : RtAt Use.C.code Use.C.base (Use.C.A + 4 * n) W T) : RtAt (pw ++ Use.code) 0x400000 (0x400404 + 4 * n) W T := ⟨relocX l n h.toRtAx, h.nx⟩
theorem word {x : UInt32} (n : Nat) (h : Use.code[n]? = some x) : fetch (pw ++ Use.code) 0x400000 (0x400400 + 4 * n) = some x := by
  unfold fetch; rw [ite_eq_left (by omega), show (0x400400 + 4 * n - 0x400000) / 4 = 256 + n by omega, cw l]; exact h
theorem coll_of : CollAt (pw ++ Use.code) 0x400000 0x400400 := by
  refine ⟨fun C h1 h2 h3 => ?_, by decide, ⟨256, by decide⟩⟩
  have h3 : C.A = 0x400404 := h3
  have E := Use.codE; have R := Use.cod; have F := Use.codF
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> rw [h1, h2, h3]
  · exact reloc l 1278 E.a
  · exact reloc l 1306 E.h
  · exact reloc l 1374 E.i
  · exact relocX l 1409 E.b
  · exact word l 1450 (by decide +kernel)
  · exact reloc l 1450 E.c
  · exact reloc l 1606 E.d
  · exact reloc l 0 R.s
  · exact reloc l 1708 R.r
  · exact reloc l 2126 R.g
  · exact reloc l 2487 R.l
  · exact reloc l 2587 F.z
  · exact reloc l 2680 F.a
  · exact reloc l 2864 F.b
  · exact reloc l 2918 F.c
  · exact reloc l 3247 F.d
  · exact word l 3286 (by decide +kernel)
  · exact reloc l 3286 F.e
  · exact relocX l 3427 F.f
  · exact word l 0 (by decide +kernel)
end
theorem coll : CollAt code 0x400000 0x400400 := coll_of (by decide +kernel)

/-! ## The process -/

section
variable [Use.Md]
/-- The block with the space's bounds: the first one; or, threads having been started, that of the thread's CPU, whose number is 2. -/
def uA : Use := if Use.Md.th then ⟨0x22000000, 0x21000000, 2, 0x23000000⟩ else .one
/-- What is in memory at the start: the bounds of the two spaces, the stack's end, where the bitmaps are, all twice the number. -/
def ws : List (Nat × Nat) := [(uA.rb.toNat, 2 * 0x50000000), (uA.rb.toNat + 8, 2 * 0x50001000), (uA.rb.toNat + 16, 2 * 0x1000), (uA.rb.toNat + 24, 2 * 0x40100000),
  (0x10000E00, 2 * 0x50000000), (0x10000E18, 2 * 0x58000000), (0x10000E40, 2 * 0x58001000)] ++
  -- threads have been started; the table is in use; the CPU's block, its number, and the space's block in the list by that number
  if Use.Md.th then [(0x10000FF8, 1), (0x10000DA8, 0x23000000), (0x23013050, 1), (0x9000FFE8, 0x21000000), (0x21000010, 2), (0x10000F10, 0x22000000)] else []
/-- Memory at the start: these, and zeros. -/
def g : Nat → UInt8 := Use.mm ws
theorem mm0 {l : List (Nat × Nat)} {y : Nat} (h : ∀ p ∈ l, y < p.1 ∨ p.1 + 8 ≤ y) : Use.mm l y = 0 := by
  unfold Use.mm
  rw [List.find?_eq_none.mpr fun p hp => by have := h p hp; simp only [decide_eq_true_eq]; omega]
theorem wsF : ∀ p ∈ ws, p.1 + 8 ≤ 0x50000000 ∨ 0x60000000 ≤ p.1 := by dk
theorem g0 {y : Nat} (h : 0x50000000 ≤ y) (h' : y < 0x60000000) : g y = 0 := mm0 fun p hp => by have := wsF p hp; omega
theorem cfgs : Cfgs g G := ⟨by dk, by dk, by dk, by dk, by dk⟩
theorem clean (k : Bool) {z : Nat} (h : G.H z) : Gcr.bitAt g (G.base k) G.pb z = false := by
  unfold Gcr.bitAt
  have q := inG (in_byte (B := G.toBm) k (hG h).1 (hG h).2)
  rw [g0 (Nat.le_trans (by decide) q.1) (Nat.lt_of_lt_of_le q.2 (by decide))]; simp
theorem kept0 : Kept G g 0x50000000 := by
  have no : ∀ x k, ¬ Sta G g x k := fun x k s => by
    have := clean false (z := x) (s.src.elim .inl fun q => .inr (.inr q))
    exact absurd (s.start.symm.trans this) (by decide)
  exact ⟨⟨fun x k s => (no x k s).elim, fun x k _ _ s => (no x k s).elim, fun x k s => (no x k s).elim, fun k z h1 h2 => clean k (.inr (.inl ⟨h1, h2⟩)), by decide, by decide⟩,
    fun k z h1 h2 => clean k (.inl ⟨h1, h2⟩), by decide, by decide⟩

def env : Env := { Demo.env with g := g }
theorem ok : env.Ok where
  hi := Demo.env_ok.hi
  cfg := Demo.env_ok.cfg
  apart := Demo.env_ok.apart
  tab h := absurd (show tbl g = 0 by dk) h
  bitsT _ h := h.elim
  hT := Demo.env_ok.hT
  bits _ _ _ _ h := h.elim
theorem own {x : UInt64} (h1 : 0x50000000 ≤ x.toNat) (h2 : x.toNat < 0x60000000) : env.O x := DemoB.own h1 h2
theorem mine : G.Mine env := DemoB.mine
theorem settled : Settled env code 0x400000 256 0x400400 := ⟨ok, coll, by dk, by decide⟩

/-! ## The run up to the collection -/

/-- The space's end is 16 bytes behind its start: there is room for one cons. -/
def m0 : A := { DemoB.m0 with
  reg := fun r => if r = 25 then 0x50000010 else if r = 28 then 0x400400 else DemoB.m0.reg r
  mem := g }
def s0 : S := ⟨fun v => if v = 0 then 84 else if v = 17 then 0x50000000 else if v = 18 then 0x50000010 else if v = 19 then nil else 0, none, none, g⟩
def K0 : Nat → Bool := fun v => v != 0 && v != 17 && v != 18 && v != 19

theorem entry_of {n : Nat} (hn : n ≤ 1) : @Entry (Loc.of n (by omega)) env K0 s0 [] none m0 := by
  letI := Loc.of n (by omega)
  refine ⟨ok, fun v p hp hk => ?_, ⟨rfl, rfl⟩, rfl, ?_, by dk, fun _ _ => rfl, fun _ _ => rfl, fun j w h => ?_, fun w h => ?_⟩
  · have : v = 0 ∨ v = 17 ∨ v = 18 ∨ v = 19 := by
      simp only [K0, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hk; omega
    rcases this with rfl | rfl | rfl | rfl <;> cases hp <;> rfl
  · show env.lo + 112 + (80 + 8 * n) ≤ m0.sp.toNat
    exact Nat.le_trans (Nat.add_le_add_left (show 80 + 8 * n ≤ 88 by omega) _) (by dk)
  · simp at h
  · cases h
theorem entry : @Entry (Loc.of 0 (by decide)) env K0 s0 [] none m0 := entry_of (by decide)
theorem win0 : Win fs [⟨0, 0, 0⟩] m0.mem := by
  refine ⟨[], ⟨0, 0, 0⟩, rfl, by decide, ⟨by dk, fun i f h => ?_⟩, by dk, by dk, by dk⟩
  simp at h

def B0 : Act := start s0 [] none 0 0 []
def o1 : Op := .cons 1 0 19
def s1 : S := outM g o1 B0.s (match step B0.s o1 with | .next s => s | _ => B0.s)
def B1 : Act := { B0 with s := s1 }
def K1 : Nat → Bool := kAfter o1 K0
theorem k1 : o1.ok := by unfold o1 Op.ok; decide
theorem st1 : step B0.s o1 = .next (match step B0.s o1 with | .next s => s | _ => B0.s) := rfl
theorem va1 : s1.reg 17 = 0x50000010 := by dk
theorem vl1 : s1.reg 18 = 0x50000010 := by dk
theorem v1 : s1.reg 1 = 0x50000001 := by dk

theorem fits : Fits 0 B0.stack.length 0x100000 := by show 112 + (80 + 8 * 0) + 16 * 0 + 16 ≤ 0x100000; decide

theorem at0 : ∀ cfg, cfg = 0xE18 ∨ cfg = 0xE40 → 0x58000000 ≤ (A64proof.bitAt g cfg 0x50000000).toNat ∧ (A64proof.bitAt g cfg 0x50000000).toNat < 0x58002000 := by
  rintro _ (rfl | rfl) <;> dk
theorem fresh (j : Nat) (hj : j < 16) : (env.lend 0x50000000).O (0x50000000 + j.toUInt64) := by
  have e : (0x50000000 + j.toUInt64).toNat = 0x50000000 + j := by
    rw [toNat_add, show j.toUInt64.toNat = j by show (UInt64.ofNat j).toNat = j; rw [UInt64.toNat_ofNat']; omega, show (0x50000000 : UInt64).toNat = 0x50000000 from rfl]; omega
  have o := own (x := 0x50000000 + j.toUInt64) (by omega) (by omega)
  refine ⟨o.1, fun t => t.elim o.2 fun q => ?_⟩
  obtain ⟨cfg, hc, -, q⟩ := q
  have q : _ = A64proof.bitAt g cfg 0x50000000 := q
  have := at0 cfg hc; rw [← q] at this; omega

/-- The cons made by a program that begins so, whatever the collections do. -/
theorem first {gc : Nat → Gc} {R : End} {P : Prog} {F : Fn} (hf : P.fn 0 = some F) (hz : Fits F.n B0.stack.length 0x100000) (hi : F.body[0]? = some (.op o1))
    (h : Runs (wi env gc) P 0 1 0x100000 B1 K1 R) : Runs (wi env gc) P 0 0 0x100000 B0 K0 R := by
  refine .opM (F := F) (o := o1) hf hz hi rfl (fun x h => ?_) ⟨k1, by decide, by decide, ?_, ?_, fun _ => ⟨rfl, by dk, ?_⟩, fun h => absurd h (by decide)⟩ st1 h
  · obtain ⟨cfg, hc, -, rfl⟩ := h
    have : 0x58000000 ≤ (A64proof.bitAt g cfg 0x50000000).toNat ∧ _ := at0 cfg hc
    have o : env.O (A64proof.bitAt g cfg 0x50000000) := own (by omega) (by omega)
    exact o
  · intro p hp; cases hp
  · intro p hp i hi
    have : p = (0x50000000, 16) := by simpa [Mvmproof.writes, show B0.s.reg 17 = 0x50000000 from rfl, o1] using hp
    subst this; exact fresh i hi
  · exact fun j hj => fresh j hj

theorem canGc {E : Env} : Can E K1 B1.s .gcCheck := by
  refine ⟨trivial, rfl, by decide, nofun, nofun, nofun, fun _ => ⟨?_, ?_, nofun⟩⟩
  · show (s1.reg 17).toNat < _; rw [va1]; decide
  · show (s1.reg 18).toNat < _; rw [vl1]; decide
theorem stGc : ∃ s', step B1.s .gcCheck = .gc s' := by
  show ∃ s', (match step s1 .gcCheck with | x => x) = .gc s'
  simp only [step, check, va1, vl1]; exact ⟨_, rfl⟩

/-- **It comes to the check**, and there is no room. -/
theorem before {gc : Nat → Gc} : Runs (wi env gc) img.prog 0 0 0x100000 B0 K0 (.coll s1 K1 [] [] (Held 0 K1 B1 false)) := by
  obtain ⟨s', h⟩ := stGc
  exact first (F := ⟨0, body0.toList⟩) rfl fits rfl (.gc (F := ⟨0, body0.toList⟩) (o := .gcCheck) (B := B1) rfl fits rfl rfl canGc h)

end
end DemoMv
end A64proof
