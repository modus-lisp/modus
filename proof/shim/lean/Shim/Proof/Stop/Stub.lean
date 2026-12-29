import Shim.Proof.Stop.StepH
import Shim.Proof.Stop.Deliver
import Shim.Proof.Stop.StepW2
import Shim.Proof.Stop.StepS

/-!
# The 256 stubs (`MOV AL, v; JMP STOP`), and STOP's invariant after an event's delivery
-/

namespace Shim.Stop
open Snpfw Snpfw.Fwl Stage0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option Elab.async false

variable {H : Hw} {s0 s : S}

/-- The stub's displacement to STOP. -/
def stubD (v : Nat) : Nat := 0x6F9 - 7 * v

theorem stub_bytes : ∀ v < 256, Bytes.byte (0x2000 + 7 * v + 0) = 0xB0 ∧ Bytes.byte (0x2000 + 7 * v + 1) = UInt8.ofNat v ∧
    Bytes.byte (0x2000 + 7 * v + 2) = 0xE9 ∧ Bytes.byte (0x2000 + 7 * v + 3) = UInt8.ofNat (stubD v % 256) ∧
    Bytes.byte (0x2000 + 7 * v + 4) = UInt8.ofNat (stubD v / 256) ∧ Bytes.byte (0x2000 + 7 * v + 5) = 0 ∧
    Bytes.byte (0x2000 + 7 * v + 6) = 0 := by
  decide +kernel

theorem codeL_2 (pc : Nat) : codeL pc 2 = [codeAt (pc + 0), codeAt (pc + 1)] := by simp [codeL, List.range, List.range.loop]
theorem codeL_5 (pc : Nat) : codeL pc 5 = [codeAt (pc + 0), codeAt (pc + 1), codeAt (pc + 2), codeAt (pc + 3), codeAt (pc + 4)] := by
  simp [codeL, List.range, List.range.loop]

theorem codeL_stub0 {v : Nat} (hv : v < 256) : codeL (0x19000 + 7 * v) 2 = [0xB0, UInt8.ofNat v] := by
  obtain ⟨b0, b1, -⟩ := stub_bytes v hv
  rw [codeL_2]; unfold codeAt
  rw [show 0x19000 + 7 * v + 0 - 0x17000 = 0x2000 + 7 * v + 0 by omega, show 0x19000 + 7 * v + 1 - 0x17000 = 0x2000 + 7 * v + 1 by omega,
    b0, b1]

theorem codeL_stub1 {v : Nat} (hv : v < 256) :
    codeL (0x19002 + 7 * v) 5 = [0xE9, UInt8.ofNat (stubD v % 256), UInt8.ofNat (stubD v / 256), 0, 0] := by
  obtain ⟨-, -, b2, b3, b4, b5, b6⟩ := stub_bytes v hv
  rw [codeL_5]; unfold codeAt
  rw [show 0x19002 + 7 * v + 0 - 0x17000 = 0x2000 + 7 * v + 2 by omega, show 0x19002 + 7 * v + 1 - 0x17000 = 0x2000 + 7 * v + 3 by omega,
    show 0x19002 + 7 * v + 2 - 0x17000 = 0x2000 + 7 * v + 4 by omega, show 0x19002 + 7 * v + 3 - 0x17000 = 0x2000 + 7 * v + 5 by omega,
    show 0x19002 + 7 * v + 4 - 0x17000 = 0x2000 + 7 * v + 6 by omega, b2, b3, b4, b5, b6]

theorem dec_stub0 (v : Nat) (f : Nat → UInt8) :
    decode (.ofNat (0x19000 + 7 * v)) (ov f [0xB0, UInt8.ofNat v]) = some (.movR8 0 (UInt8.ofNat v), 2) := by
  simp [decode, decodeMore, Keyproof.decode, ov, Keyproof.modrm]

theorem dec_stub1 {v : Nat} (hv : v < 256) (f : Nat → UInt8) :
    decode (.ofNat (0x19002 + 7 * v)) (ov f [0xE9, UInt8.ofNat (stubD v % 256), UInt8.ofNat (stubD v / 256), 0, 0]) =
      some (.k (.jmp 0x19700), 5) := by
  have hd : stubD v < 65536 := by unfold stubD; omega
  simp [decode, Keyproof.decode, ov, Keyproof.sx, Keyproof.le, List.range, List.range.loop]
  rw [if_neg (by omega)]
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_add, UInt64.toNat_mul]
  have e1 : stubD v % 256 + 256 * (stubD v / 256 % 256) = stubD v := by
    rw [Nat.mod_eq_of_lt (show stubD v / 256 < 256 by omega)]; omega
  rw [e1, Nat.mod_eq_of_lt (by unfold stubD; omega)]
  unfold stubD; omega

/-- A stub's first instruction. -/
theorem n_stub0 {v : Nat} (hv : v < 256) : ∀ l, Base H s0 s → s.rip = .ofNat (0x19000 + 7 * v) → Stk s l → l.length ≤ 3 → l = [] → Next H s0 s := by
  intro l hb hr hk hl ha
  refine next_at hb hr (by omega) (by unfold stoppingAt low; omega) (codeL_stub0 hv) (dec_stub0 v) (by omega) (by simp) trivial ?_
  refine ⟨_, by simp only [exec, show (0 : Nat) < 4 by decide, if_true]; rfl, ?_⟩
  refine ⟨base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, l, stk_keep hk (by simp [S.set]) (by omega) fun _ _ => rfl,
    hl, ?_⟩
  show At ((UInt64.ofNat (0x19000 + 7 * v + 2)).toNat) l _
  rw [u64_toNat_ofNat_lt (by omega), At, if_pos (by omega)]
  exact ⟨⟨v, hv, .inr (by omega)⟩, ha⟩

/-- A stub's JMP to STOP. -/
theorem n_stub1 {v : Nat} (hv : v < 256) : ∀ l, Base H s0 s → s.rip = .ofNat (0x19002 + 7 * v) → Stk s l → l.length ≤ 3 → l = [] → Next H s0 s := by
  intro l hb hr hk hl ha
  refine next_at hb hr (by omega) (by unfold stoppingAt low; omega) (codeL_stub1 hv) (dec_stub1 hv) (by omega) (by simp) trivial ?_
  refine ⟨_, by xsimp, ?_⟩
  exact good_of (pc := 0x19700) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
    rfl (by decide) ha

/-! ## After an event -/

theorem deliver_cond {v : Nat} {fr : List UInt64} {s1 : S} (h : deliver s v fr = some s1) : v < 256 ∧ (fr.length = 5 ∨ fr.length = 6) := by
  unfold deliver at h
  split at h
  · exact absurd h (by simp)
  · rename_i hc; simp only [Classical.not_not] at hc; exact ⟨hc.1, hc.2.1⟩

/-- **An event delivered from a state with `Base`** (STOP armed, its requests and stores as allowed): STOP's invariant at the
stub, with the same start. -/
theorem good_deliver {v : Nat} {fr : List UInt64} {s1 : S} (hb : Base H s0 s) (h : deliver s v fr = some s1) : Good H s0 s1 := by
  have hA := hb.armed
  obtain ⟨hv, hf⟩ := deliver_cond h
  rw [deliver_eq hA hv hf, Option.some.injEq] at h
  subst h
  have hfr : frRsp fr = 0x1FFD8 ∨ frRsp fr = 0x1FFD0 := by unfold frRsp; omega
  have hsafe : SafeW (wipeEnd s) s (frE fr) := by
    intro a ha _
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi' := List.mem_range.mp hi
    have ht : (UInt64.ofNat (frRsp fr) + UInt64.ofNat i).toNat = frRsp fr + i := by
      rw [u64_ofNat_add, u64_toNat_ofNat_lt (by unfold frRsp at *; omega)]
    refine ⟨by rw [ht]; exact notProt_low (by unfold frRsp at *; omega) (by unfold frRsp at *; omega), fun hs => ?_⟩
    rw [hA.unshared (by rw [ht]; unfold SharedRegion frRsp at *; omega)] at hs; exact absurd hs (by decide)
  have hL : SafeL (frE fr) := by
    intro a ha hw; obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha; simp at hw
  refine ⟨base_after hb hsafe hL ⟨rfl, rfl, rfl, by show true = s.cs.2; rw [hA.cs], rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, [],
    ⟨frRsp fr, hfr, by simp [dS, S.set], fun i hi => absurd hi (by simp)⟩, by simp, ?_⟩
  show At ((UInt64.ofNat (0x19000 + 7 * v)).toNat) [] _
  rw [u64_toNat_ofNat_lt (by omega), At, if_pos (by omega)]
  exact ⟨⟨v, hv, .inl rfl⟩, rfl⟩

end Shim.Stop
