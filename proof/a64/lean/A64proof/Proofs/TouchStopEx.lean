import A64proof.Proofs.TouchStop
import A64proof.Proofs.CollStopEx

/-!
# A stopped thread's system call goes on

In the example with another thread stopped (`CollStopEx.lean`) thread 1 waits in a system call, and the kernel may fill a buffer for it at any time.  If that is where nothing is touched, say in the 64 KB
below its stack's words (`buffer_free`), the first thread collects all the same, and what the kernel wrote is there in the end (`amid`).  In the thread table what comes before the word at 0x13050 is free, too (`table_free`).
-/
namespace A64proof.Gcr.UseS
open Mvmproof A64proof A64proof.Gcr
open A64proof.Gcr.Use (sp κ)
attribute [local instance] anyLoc

theorem free {a b : Nat} (h1 : b ≤ 0x2000000400) (hd : ∀ c ∈ dl, c + 8 ≤ a ∨ b ≤ c) {l : List (UInt64 × Nat)} (hk : ∀ p ∈ l, p.1.toNat + p.2 < 2 ^ 63 ∧ (p.1.toNat + p.2 ≤ a ∨ b ≤ p.1.toNat)) {y : Nat} (ha : a ≤ y) (hb : y < b) : ¬ C.Tl l y := by
  have o := out (a := y) (.inl (by omega))
  rintro (q | q | q | ⟨c, q, q1, q2⟩ | ⟨p, hp, i, hi, e⟩)
  · exact o.1 q
  · obtain ⟨k, z, h, rfl⟩ := q
    have cz := ok.cov z h
    exact o.2 (in_byte (B := G.toBm) k cz.1 cz.2)
  · have q : sp - 16 ≤ y ∧ y < sp := q
    have : 0x2000000400 ≤ sp - 16 := by dc
    omega
  · have := hd c (dL q); omega
  · have r := hk p hp
    rw [← UInt64.ofNat_toNat (x := p.1), an (by omega)] at e; omega

/-- Where the kernel writes. -/
def Buf (y : Nat) : Prop := 0x300F0000 ≤ y ∧ y < 0x30100000
theorem buffer_free {y : Nat} (h : Buf y) : ¬ C.Ts ac PL [] y := free (a := 0x300F0000) (b := 0x30100000) (by dc) (by dc) (by dc) h.1 h.2
theorem table_free {y : Nat} (h1 : daN ≤ y) (h2 : y < daN + 0x13050) : ¬ C.Ts ac PL [] y := free (a := daN) (b := daN + 0x13050) (by dc) (by dc) (by dc) h1 h2

/-- **It collects, whatever is written into the buffer meanwhile**, and that is there in the end. -/
theorem amid : ∃ (k : Nat) (m' : A64proof.A), (∃ ρ q p, SweptS C ac m m' ρ q p) ∧ ∀ w : List (Option (Nat → UInt8)), w.countP (·.isNone) = k →
    ∃ L, runOK Buf κ C.code C.base w (m, []) = some (m'.lay Buf (lastO m.mem w), L) := by
  obtain ⟨k, m', l', a, b⟩ := stop_among (κ := κ) (l := []) stops als at_ fin_ pg fs so codE cod codF codP codR codL (by dc) (by dc) (by dc) (D := Buf) fun y q => buffer_free q
  exact ⟨k, m', a.2, fun w hw => (b w hw).imp fun _ => And.right⟩
end A64proof.Gcr.UseS
