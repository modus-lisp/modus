import Shim.Proof.C.StepTw
import Shim.Proof.C.PtOffs
import Shim.Proof.A3e
import Shim.Proof.Stop.Walk

/-!
# C: what a step reads outside its record avoids the hidden bytes

Its bytes (`fetchOK_*`), and the tables in force: stage 0's, or the shim's (`walkOK_*`).
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false

/-! ## Smaller sets -/

theorem Agr.mono {X Y : Nat → Prop} (hXY : ∀ a, X a → Y a) {m1 m2 : UInt64 → UInt8} (h : Agr X m1 m2) : Agr Y m1 m2 :=
  fun a ha => h a (fun hx => ha (hXY _ hx))

theorem secret_hidden : ∀ a, Secret0 a → Hidden a := fun _ h => .inl h

theorem Tw.mono {X Y : Nat → Prop} (hXY : ∀ a, X a → Y a) {s1 s2 : S} (h : Tw X s1 s2) : Tw Y s1 s2 := by
  obtain ⟨m, l, e, ha, hl⟩ := h; exact ⟨m, l, e, ha.mono hXY, hl⟩

theorem WalkOK.mono {X Y : Nat → Prop} (hXY : ∀ a, X a → Y a) {H : Hw} {mem : UInt64 → UInt8} {b : UInt64}
    (h : WalkOK Y H mem b) : WalkOK X H mem b := fun m' hm => h m' (hm.mono hXY)

theorem StepOK.mono {X Y : Nat → Prop} (hXY : ∀ a, X a → Y a) {H : Hw} {s : S} (h : StepOK Y H s) : StepOK X H s :=
  ⟨fun i hi hx => h.fetch i hi (hXY _ hx), h.dec, h.walk.mono hXY, fun q len hd => (h.walk3 q len hd).mono hXY,
    fun q len hd => ⟨(h.gdt q len hd).1, fun x h1 h2 hx => (h.gdt q len hd).2 x h1 h2 (hXY _ hx)⟩⟩

theorem DelOK.mono {X Y : Nat → Prop} (hXY : ∀ a, X a → Y a) {s : S} (h : DelOK Y s) : DelOK X s :=
  ⟨h.bounds, fun x h1 h2 hx => h.idt x h1 h2 (hXY _ hx), fun x h1 h2 hx => h.gdt x h1 h2 (hXY _ hx),
    fun x h1 h2 hx => h.tss x h1 h2 (hXY _ hx)⟩

/-! ## The decoder -/

/-- With `L`'s bytes at RIP, the decoder reads only them. -/
theorem dec_of {s : S} {L : List UInt8} {r : Option (I × Nat)} (hn : L.length ≤ 16)
    (hf : ∀ i < L.length, s.fetch i = L.getD i 0) (hd : DecL s.rip L r) :
    (∀ f, (∀ i < 16, f i = s.fetch i) → decode s.rip f = decode s.rip s.fetch) ∧ decode s.rip s.fetch = r := by
  have e : ∀ f, (∀ i < L.length, f i = L.getD i 0) → decode s.rip f = r := fun f h => by
    rw [← Shim.Stop.ov_eq f L h]; exact hd f
  have e0 := e s.fetch hf
  exact ⟨fun f h => by rw [e0]; exact e f fun i hi => by rw [h i (by omega)]; exact hf i hi, e0⟩

/-! ## The tables -/

theorem nh_low {x : Nat} (h : x < 0x1C000) : ¬ Hidden x := by unfold Hidden Secret0 CopyPage; omega

/-- The shim's tables, wherever they are in force: memory that agrees but on the hidden bytes walks the same. -/
theorem walkOK_shim {H : Hw} (hc : 32 ≤ H.cpos ∧ H.cpos < 52) {mem : UInt64 → UInt8}
    (ht : ∀ x, 0x10000 ≤ x → x < 0x16000 → mem (.ofNat x) = tableByte H.cpos x) :
    WalkOK Hidden H mem (.ofNat (0x10000 + 2 ^ H.cpos)) := by
  intro m' hm x hx
  have ht' : ∀ x, 0x10000 ≤ x → x < 0x16000 → m' (.ofNat x) = tableByte H.cpos x := fun y h1 h2 => by
    rw [← hm _ (nh_low (by rw [UInt64.toNat_ofNat']; omega)), ht y h1 h2]
  rw [Shim.Stop.walk_shim hc.1 (by omega) ht' hx, Shim.Stop.walk_shim hc.1 (by omega) ht hx]

/-- Stage 0's tables. -/
theorem walkOK_s0 {H : Hw} {s0 : S} (hs : SF H s0) {mem : UInt64 → UInt8}
    (hm : ∀ x : UInt64, 0x800000 ≤ x.toNat → x.toNat < 0x806000 → mem x = s0.st.mem x) : WalkOK Hidden H mem s0.cr3 := by
  have tab : ∀ m : UInt64 → UInt8, (∀ x : UInt64, 0x800000 ≤ x.toNat → x.toNat < 0x806000 → m x = s0.st.mem x) →
      Stage0.Tables H.cpos m := fun m hm => by
    have e : ∀ a, 0x800000 ≤ a → a + 8 ≤ 0x806000 → Stage0.word m a = Stage0.word s0.st.mem a := fun a h1 h2 =>
      word_congr' fun i hi => hm _ (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat']; omega)
    exact ⟨by rw [e _ (by decide) (by decide)]; exact hs.tables.l4,
      fun i hi => by rw [e _ (by omega) (by omega)]; exact hs.tables.l3 i hi,
      fun k hk => by rw [e _ (by omega) (by omega)]; exact hs.tables.l2 k hk⟩
  have hc : (UInt32.ofNat (s0.cr3.toNat % 2 ^ H.cpos)) = 0x800000 := by
    rw [hs.cr3]
    have : 2 ^ 32 ≤ 2 ^ H.cpos := Nat.pow_le_pow_right (by decide) hs.cpos.1
    have h8 : (0x800000 : UInt64).toNat = 0x800000 := rfl
    rw [h8, Nat.mod_eq_of_lt (by omega : 0x800000 < 2 ^ H.cpos)]; rfl
  intro m' hm' x hx
  have hm2 : ∀ x : UInt64, 0x800000 ≤ x.toNat → x.toNat < 0x806000 → m' x = s0.st.mem x := fun y h1 h2 => by
    rw [← hm' y (by unfold Hidden Secret0 CopyPage; omega), hm y h1 h2]
  rw [hc, walk_stage0 hs.cpos.1 (tab _ hm2) hx, walk_stage0 hs.cpos.1 (tab _ hm) hx]

/-- The shim's CR3, as `Armed` has it. -/
theorem cr3_eq {H : Hw} (hc : 32 ≤ H.cpos ∧ H.cpos < 52) : (0x10000 ||| cbit H.cpos : UInt64) = .ofNat (0x10000 + 2 ^ H.cpos) := by
  have hpw : 2 ^ H.cpos < 2 ^ 52 := Nat.pow_lt_pow_right (by decide : 1 < 2) hc.2
  have hpw2 : 2 ^ 32 ≤ 2 ^ H.cpos := Nat.pow_le_pow_right (by decide) hc.1
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, show (0x10000 : UInt64).toNat = 0x10000 from rfl, cbit, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : 2 ^ H.cpos < 2 ^ 64), Nat.or_two_pow_eq_add_of_lt (by omega : 0x10000 < 2 ^ H.cpos),
    Nat.mod_eq_of_lt (by omega)]

end Shim.Proof.C
