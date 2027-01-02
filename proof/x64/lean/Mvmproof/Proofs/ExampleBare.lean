import Mvmproof.Proofs.Call

/-!
# A program for bare metal that meets the assumptions

One function with 64 slots, whose frame is cleared (`zeroT`), and a real machine to start it on: nothing is left to ask.

    0: trap 0x311;  ret
-/
namespace Mvmproof.Bare
local instance : Gca := ⟨0, true⟩

def prog : Prog where
  fn
    | 0 => some ⟨64, [.trap .noHz, .ret]⟩
    | _ => none
  ptr _ := none

def code : List UInt8 := prologueT 64 ++ zeroT 64 ++ emitTr .noHz ++ retT
def adr (_ i : Nat) : Nat := 0x1001A0 + [36, 38, 47].getD i 0

set_option maxRecDepth 8000 in
theorem placed : Placed prog true code 0x1001A0 (fun _ => 0x1001A0) (fun _ => 0x1001A0) adr where
  pad _ _ _ := .inl rfl
  lab _ _ _ h := by cases h
  pro f F h := by
    match f, h with
    | 0, h => cases h; exact ⟨by decide, .inr ⟨0x1001A0 + 15, ⟨by decide, by decide, code.drop 15, by decide⟩, ⟨by decide, by decide, code.drop 36, by decide⟩⟩⟩
  ins f F pc i h hi := by
    match f, h with
    | 0, h =>
      cases h
      match pc, hi with
      | 0, hi => cases hi; exact ⟨by decide, by decide, code.drop 38, by decide⟩
      | 1, hi => cases hi; exact ⟨by decide, by decide, code.drop 47, by decide⟩
  low f i := by
    unfold adr
    have : ∀ l : List Nat, (∀ x ∈ l, x < 200) → l.getD i 0 < 200 := fun l h => by
      rw [List.getD_eq_getElem?_getD]
      cases e : l[i]? with
      | none => decide
      | some x => exact h x (List.mem_of_getElem? e)
    have := this [36, 38, 47] (by decide)
    omega
  ptr w g h := by cases h
  sig f F p h hi := by
    have hm := List.mem_of_getElem? hi
    rcases f with _ | _ | f <;> first | (cases h; done) | (cases h; simp at hm)

/-- The kernel's stack, 1 MB below 0xC000000, and the tables. -/
def env : Env where
  lo := 0xBF00000
  hi := 0xC000000
  T := fun x => hByte x.toNat ∧ (x.toNat < 0xBF00000 ∨ 0xC000000 ≤ x.toNat)

/-- All of memory and all registers 0, but for RSP. -/
def start : X where
  rip := 0x1001A0
  reg := fun p => if p = 4 then 0xBFFF000 else 0
  zf := false
  sf := false
  cf := false
  of := false
  mem := fun _ => 0

def s0 : S := ⟨fun _ => 0, none, none, fun _ => 0⟩

theorem env_hw : env.Hw := ⟨fun _ => rfl, fun o ho => by
  have e : hFr = 0x0FD00000 ∧ hXt = 0x28 := hFr_bare rfl
  have ho' := ho
  unfold hByte at ho'; rw [e.1, e.2] at ho'
  have t : (UInt64.ofNat o).toNat = o := by rw [UInt64.toNat_ofNat']; omega
  have z : env.fs + UInt64.ofNat o = UInt64.ofNat o := UInt64.zero_add _
  have out : o < 0xBF00000 ∨ 0xC000000 ≤ o := by omega
  rw [z]
  exact ⟨⟨by rw [t]; exact ho, by rw [t]; exact out⟩, by rw [show env.fs = 0 from rfl, UInt64.sub_zero, t]; exact ho, by rw [t]; exact out⟩⟩

theorem env_cfg : env.Cfg := fun a ha i hi => by
  have h : (0x10000CE0 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x10000D08) ∨ (0x10000D30 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x10001000) := by
    simp only [cfgWords, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact .inl ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
        | exact .inr ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  have t : (a + i.toUInt64).toNat = a.toNat + i := by
    rw [UInt64.toNat_add, show (i.toUInt64).toNat = i from by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega]; omega
  refine ⟨.inr (by rw [t]; show 0xC000000 ≤ _; omega), fun ⟨hT, _⟩ => ?_⟩
  have e : hFr = 0x0FD00000 ∧ hXt = 0x28 := hFr_bare rfl
  unfold hByte at hT; rw [t, e.1, e.2] at hT; omega

theorem read0 (a : UInt64) : read64 (fun _ => 0) a = 0 := by simp [read64]

theorem runs : Runs env prog true 0 0 0xFF000 ⟨s0.clobber, [], fun _ => none, [], none, 0, 0, [], fun _ => none, ⟨0, 0⟩⟩ (fun _ => true)
    (.ret (stepTr s0.clobber .noHz) (kTr .noHz fun _ => true) ⟨0, 0⟩ []) :=
  .trap rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl) (fun _ h => nomatch h) trivial (fun _ h => nomatch h) <|
    .ret rfl (Nat.le_of_ble_eq_true rfl) rfl rfl

/-- The code runs, over the clearing of its frame, to its return address with 0 in VR (RAX). -/
theorem ok : ReachesK env.kern code 0x1001A0 (fun m' l => l = [] ∧ m'.rip = 0 ∧ m'.reg 4 = 0xBFFF008 ∧ m'.reg 0 = 0) start [] := by
  have hE : Entry env 64 (fun _ => true) s0 [] ⟨0, 0⟩ start :=
    { regs := fun _ _ h => by cases h
      kspill := fun _ _ => rfl
      room := by decide
      top := by decide
      big := by decide
      heap := fun _ _ _ => rfl
      args := fun _ _ h => by simp at h
      fs := rfl
      gs := rfl }
  refine (function_returns placed (fun x (h : env.T x) => h.2) env_hw (fun _ => env_cfg) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (F := ⟨64, [.trap .noHz, .ret]⟩) rfl runs (.inl rfl) hE nofun rfl
    (L := [frameAt start.mem (env.fs + hArmed)]) rfl (by decide) ⟨read0 _, fun i hi => absurd hi (by simp), fun f hf => by simp at hf; subst hf; rfl, fun _ => read0 _⟩
    ⟨fun _ h => h.elim, fun _ h => h.elim⟩ (l := []) trivial).mono fun m' l' ⟨hl, h1, h2, _, _, h5, _⟩ => ⟨List.eq_nil_of_length_eq_zero hl.length, ?_, h2, ?_⟩
  · rw [h1, show start.mem = fun _ => 0 from rfl, read0]; rfl
  · exact h5 16 0 rfl (by decide) rfl

end Mvmproof.Bare
