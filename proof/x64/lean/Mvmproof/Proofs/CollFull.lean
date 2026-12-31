import Mvmproof.Proofs.CollSwapSt

/-!
# The heap is too full

If the copies are not below the new limit, the collector does not return: it writes a message (`write(2, ...)`) and ends the process (`exit_group(137)`).  `full_ok`: from the comparison to the first of the two system calls, and, whatever
that one answers, to the second.
-/
namespace Mvmproof.Gcp
open Mvmproof

variable [Gca]

/-- Of two ways one cannot be. -/
theorem _root_.Mvmproof.Reaches.sure {code : List UInt8} {base : Nat} {P Q : X → Prop} {q : Prop} {m : X} (h : Reaches code base (fun m' => P m' ∨ q ∧ Q m') m) (n : ¬ q) : Reaches code base P m :=
  h.mono fun _ h => h.resolve_right fun h => n h.1

/-- "Modus: heap exhausted -- the live data does not fit the heap after a full collection", a line of its own. -/
def heapMsg : List UInt8 := (swXB.drop 5).take 86
/-- Where the new limit is. -/
def Rcx.lim (C : Rcx) : Nat := C.G.ts + (C.G.hi - C.G.lo) - rsv (C.G.hi - C.G.lo)
omit [Gca] in
theorem heapMsg_ : heapMsg = "\nModus: heap exhausted -- the live data does not fit the heap after a full collection\n".toList.map fun c => c.toNat.toUInt8 := by decide +kernel

/-- What was copied does not end below the new limit: what can be reached is too much for a space. -/
def Rcx.Over (C : Rcx) : Prop := ∃ L p, Cps C.G C.M0 L p ∧ C.lim ≤ p

/-- The machine is at the system call that writes the message to the standard error output. -/
structure Warns (code : List UInt8) (base : Nat) (m : X) : Prop where
  at_ : SysAt code base m 2
  nr : m.reg 0 = 1
  fd : m.reg 7 = 2
  len : m.reg 2 = 86
  txt : base ≤ (m.reg 6).toNat ∧ (code.drop ((m.reg 6).toNat - base)).take 86 = heapMsg
/-- It is at the one that ends the process, with the code 137. -/
def Exits (code : List UInt8) (base : Nat) (m : X) : Prop := SysAt code base m 2 ∧ m.reg 0 = 231 ∧ m.reg 7 = 137
/-- It is at the first, and goes on to the second whatever the kernel answers. -/
structure Spent (code : List UInt8) (base : Nat) (m : X) : Prop extends Warns code base m where
  next : ∀ a r11 zf sf cf of, Reaches code base (Exits code base) (m.back 2 a r11 zf sf cf of)

goes_def sX0 := Cs.goes swX 14 [] 0 (Cs.at 0) []
goes_def sX1 := Cs.goes swX 14 [] 109 (Cs.at 0) []
omit [Gca] in
theorem swX107 : ∃ t, Rt.from swX 107 = some (([0x0f, 0x05], .i .syscall) :: t) := ⟨_, rfl⟩
omit [Gca] in
theorem swX119 : ∃ t, Rt.from swX 119 = some (([0x0f, 0x05], .i .syscall) :: t) := ⟨_, rfl⟩

section
variable {code : List UInt8} {base B : Nat} {sp : UInt64} {z : Sgt} {M : Nat → UInt8} {R : Nat → UInt64} {m : X}

theorem swX_sys (hT : RtAt code base B swX) {o : Nat} (h : ∃ t, Rt.from swX o = some (([0x0f, 0x05], .i .syscall) :: t)) (e : m.rip = B + o) : SysAt code base m 2 := by
  obtain ⟨t, h⟩ := h
  have tl := from_tail (Tail.start hT.ok) h
  rw [Nat.zero_add] at tl
  have := hT.ge
  exact ⟨by omega, by rw [e]; exact tl.fetch hT⟩

theorem full_ok (hT : RtAt code base B swX) (hc : 8 * 14 ≤ sp.toNat) (H : Pt B sp 14 z 0 M R [] m) : Reaches code base (Spent code base) m :=
  (seg sX0 hT (.mk hc) rfl H nofun).reaches.mono fun m1 H1 => by
    have hb := hT.ge; have ht := hT.top
    have ht : B + 121 < 2 ^ 64 := ht
    have r6 : (m1.reg 6).toNat = B + 5 := by
      rw [H1.reg 6 (by decide) (by decide)]
      show (UInt64.ofNat B + 5).toNat = _
      rw [UInt64.toNat_add, UInt64.toNat_ofNat']; show (B % 2 ^ 64 + 5) % 2 ^ 64 = _; omega
    refine ⟨⟨swX_sys hT swX107 H1.rip, H1.reg 0 (by decide) (by decide), H1.reg 7 (by decide) (by decide), H1.reg 2 (by decide) (by decide), ⟨by omega, ?_⟩⟩, fun a r11 zf sf cf of => ?_⟩
    · obtain ⟨rest, hr⟩ := hT.at_
      rw [r6, show B + 5 - base = (B - base) + 5 by omega, ← List.drop_drop, hr]
      rfl
    · have H2 : Pt B sp 14 (Sgs (m1.back 2 a r11 zf sf cf of)) 109 (m1.back 2 a r11 zf sf cf of).mem (m1.back 2 a r11 zf sf cf of).reg [] (m1.back 2 a r11 zf sf cf of) :=
        ⟨by show m1.rip + 2 = _; rw [H1.rip], ⟨fun _ _ => rfl, H1.stk.rsp, trivial, Nat.zero_le _, fun _ _ => rfl⟩, fun _ _ _ => rfl, rfl⟩
      exact (seg sX1 hT (.mk hc) rfl H2 nofun).reaches.mono fun m2 H3 => ⟨swX_sys hT swX119 H3.rip, H3.reg 0 (by decide) (by decide), H3.reg 7 (by decide) (by decide)⟩
end
end Mvmproof.Gcp
