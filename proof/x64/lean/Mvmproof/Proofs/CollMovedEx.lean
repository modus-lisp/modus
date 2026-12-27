import Mvmproof.Proofs.CollMoved
import Mvmproof.Proofs.CollAllRun

/-!
# What is asked of a collection, of one

`Ex3.moved`: the collection of `CollAllRun.lean` is one as the coroutine theorems count on.  The program knows R11, the first word of the waiting coroutine's stack and the fixed roots;
the other word of that stack only looks like a pointer, and the program does not count it as one.
-/
namespace Mvmproof.Gcp.Ex3
open Mvmproof Mvmproof.Gcp
open Mvmproof.Co (Rts PtrC PtrO boxed Live Moved)
attribute [local instance] Ex.gca
open Mvmproof.Gcp.Ex (sp)

/-- The thread that collects, and the coroutine that waits. -/
def Yy : _root_.Mvmproof.Lay Bool where
  lo j := if j then 0x7B4655E00000 else 0x7FFC736FB000
  hi j := if j then 0x7B4655E00010 else 0x7FFC736FC0B8
  fs j := if j then 0x7B4600000000 else 0
  tab x := E0 ≤ x.toNat ∧ x.toNat < E0 + code.length
def Hh (y : UInt64) : Prop := G.H y.toNat
/-- What the collector writes elsewhere: its words, the roots, the bitmaps. -/
def chw : List (Nat × Nat) := aw.map (·, 8) ++ dl.map (·, 8) ++ [(0x7B4655C000C0, 8), (0x7B4655C00080, 8), (G.b, G.len), (G.c, G.len)]
def Chh (y : UInt64) : Prop := ∃ q ∈ chw, q.1 ≤ y.toNat ∧ y.toNat < q.1 + q.2
def rr : Roots := ⟨fun i => if i = 11 then some 0x2000001001 else none, fun w => w = 0x2000001019⟩

/-- All that can be reached. -/
def ll : List Nat := [0x2000001001, 0x2000001019, 0x2000001039, 0, 5]
theorem reg_ {i : Nat} {w : UInt64} (h : rr.reg i = some w) : w = 0x2000001001 := by
  have h : (if i = 11 then some 0x2000001001 else none) = some w := h
  split at h
  · exact (Option.some.inj h).symm
  · exact absurd h nofun
theorem lc {w : UInt64} (h : w.toNat ∈ ll) (q : w &&& 15 = 1) : w = 0x2000001001 := by
  have q := congrArg UInt64.toNat q; rw [low4] at q
  exact UInt64.toNat_inj.mp ((by decide : ∀ n ∈ ll, n % 16 = 1 → n = 0x2000001001) _ h q)
theorem lo_ {w : UInt64} (h : w.toNat ∈ ll) (q : w &&& 15 = 9) : w = 0x2000001019 ∨ w = 0x2000001039 := by
  have q := congrArg UInt64.toNat q; rw [low4] at q
  exact ((by decide : ∀ n ∈ ll, n % 16 = 9 → n = 0x2000001019 ∨ n = 0x2000001039) _ h q).imp UInt64.toNat_inj.mp UInt64.toNat_inj.mp
theorem rt3 {b : UInt64} (h : b ∈ Rts) : b = 0x10000080 ∨ b = 0x10000FA0 ∨ b = 0x10000FB0 := by
  rcases h with _ | ⟨_, _ | ⟨_, _ | ⟨_, h⟩⟩⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · cases h
theorem v1 : (readZ M 0x10000080 8).toNat = 0x2000001039 := by rw [readZ_8]; decide +kernel
theorem v2 : (readZ M 0x10000FA0 8).toNat = 0 := by rw [readZ_8]; decide +kernel
theorem v3 : (readZ M 0x10000FB0 8).toNat = 0 := by rw [readZ_8]; decide +kernel
theorem live {w : UInt64} (h : Live Hh rr M w) : w.toNat ∈ ll := by
  induction h with
  | reg h => rw [reg_ h]; exact .head _
  | stk h => have h : _ = (0x2000001019 : UInt64) := h; rw [h]; exact .tail _ (.head _)
  | root h =>
    rcases rt3 h with e | e | e <;> rw [e]
    · rw [v1]; decide
    · rw [v2]; decide
    · rw [v3]; decide
  | car _ q ih => rw [lc ih q.1]; decide +kernel
  | cdr _ q ih => rw [lc ih q.1]; decide +kernel
  | el _ q b hi ih =>
    rcases lo_ ih q.1 with e | e <;> rw [e] at b hi ⊢
    · rw [show (readZ M (0x2000001019 - 9) 8).toNat / 256 = 2 by decide +kernel] at hi
      exact (by decide +kernel : ∀ i, i < 2 → (readZ M (0x2000001019 + 7 + UInt64.ofNat (8 * i)) 8).toNat ∈ ll) _ hi
    · exact absurd b (by unfold boxed; decide +kernel)
theorem i1 : Isp C.G C.M0 0x2000001001 (0x2000001001 - 1 : UInt64).toNat true := ⟨by decide +kernel, by decide +kernel, by decide +kernel, .inl ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem i2 : Isp C.G C.M0 0x2000001019 (0x2000001019 - 9 : UInt64).toNat false := ⟨by decide +kernel, by decide +kernel, by decide +kernel, .inl ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem i3 : Isp C.G C.M0 0x2000001039 (0x2000001039 - 9 : UInt64).toNat false := ⟨by decide +kernel, by decide +kernel, by decide +kernel, .inl ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem rs_ {b : UInt64} (h : b ∈ Rts) : b.toNat + 8 ≤ 0x7FFC736FC040 ∧ ∃ q ∈ fixR, b.toNat = q.2 := by
  rcases rt3 h with e | e | e <;> rw [e]
  · exact ⟨by decide, (208, 0x10000080), by decide, rfl⟩
  · exact ⟨by decide, (163, 0x10000FA0), by decide, rfl⟩
  · exact ⟨by decide, (178, 0x10000FB0), by decide, rfl⟩

theorem stk_ {j : Bool} {x : UInt64} (h : Yy.stk j x) : (j = false ∧ 0x7FFC736FB000 ≤ x.toNat ∧ x.toNat < 0x7FFC736FC0B8) ∨ (j = true ∧ 0x7B4655E00000 ≤ x.toNat ∧ x.toNat < 0x7B4655E00010) := by
  cases j
  · exact .inl ⟨rfl, h⟩
  · exact .inr ⟨rfl, h⟩
/-- The windows' offsets. -/
theorem win_ {j : Bool} {x : UInt64} (h : Yy.win j x) : (j = false ∧ hByte x.toNat) ∨ (j = true ∧ 0x7B4600000000 ≤ x.toNat ∧ hByte (x.toNat - 0x7B4600000000)) := by
  have l := toNat_lt64 x
  cases j
  · refine .inl ⟨rfl, ?_⟩
    have h : hByte (x - 0).toNat := h
    rwa [UInt64.sub_zero] at h
  · refine .inr ⟨rfl, ?_⟩
    have h : hByte (x - 0x7B4600000000).toNat := h
    rw [UInt64.toNat_sub] at h
    have e : (0x7B4600000000 : UInt64).toNat = 0x7B4600000000 := rfl
    rw [e] at h
    by_cases q : 0x7B4600000000 ≤ x.toNat
    · rw [show (2 ^ 64 - 0x7B4600000000 + x.toNat) % 2 ^ 64 = x.toNat - 0x7B4600000000 by omega] at h
      exact ⟨q, h⟩
    · unfold hByte at h; omega
theorem hby {o : Nat} (h : hByte o) : 0x10000180 ≤ o ∧ o < 0x10005000 := by unfold hByte at h; omega

/-- Bytes that are the program's. -/
theorem yo {x : UInt64} (h : (0x10000000 ≤ x.toNat ∧ x.toNat < 0x10000180) ∨ (0x10000F00 ≤ x.toNat ∧ x.toNat < 0x10001000) ∨ (0x2000000000 ≤ x.toNat ∧ x.toNat < 0x2074000000)) : Yy.O x := by
  rintro (t | ⟨j, t | t⟩)
  · have t : E0 ≤ x.toNat ∧ x.toNat < E0 + code.length := t
    have l : code.length < 0x10000 := by decide +kernel
    unfold E0 at t; omega
  · rcases stk_ t with ⟨rfl, t⟩ | ⟨rfl, t⟩ <;> omega
  · rcases win_ t with ⟨rfl, q⟩ | ⟨rfl, q, g⟩
    · unfold hByte at q; omega
    · omega
theorem hho {y : UInt64} (h : Hh y) : 0x2000000400 ≤ y.toNat ∧ y.toNat < 0x2070100000 := by
  have h : G.H y.toNat := h
  simp only [Geo.H, G, Ex.G] at h; omega

theorem lo5 (b : UInt64) (hb : b ∈ Rts ++ [268435520, 268435536]) (k : Nat) (hk : k < 8) : Yy.O (b + k.toUInt64) := by
  have : b = 0x10000080 ∨ b = 0x10000FA0 ∨ b = 0x10000FB0 ∨ b = 0x10000040 ∨ b = 0x10000050 := by
    rcases List.mem_append.mp hb with h | h
    · rcases rt3 h with e | e | e
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr (.inl e))
    · rcases List.mem_cons.mp h with h | h
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (List.mem_singleton.mp h))))
  refine yo ?_
  have t : b.toNat = 0x10000080 ∨ b.toNat = 0x10000FA0 ∨ b.toNat = 0x10000FB0 ∨ b.toNat = 0x10000040 ∨ b.toNat = 0x10000050 := by
    rcases this with e | e | e | e | e <;> rw [e]
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr rfl)))
  have e := an (a := b.toNat) (i := k) (by omega)
  rw [UInt64.ofNat_toNat] at e
  rw [e]; omega

/-- Bytes that are not among those the collector writes. -/
theorem quiet {n : Nat} (no : ∀ q ∈ chw, ¬ (q.1 ≤ n ∧ n < q.1 + q.2)) (st : n < 0x7FFC736FB000 ∨ 0x7FFC736FC0B8 ≤ n) : C.Quiet n := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show Off sp 14 _; have := spn; unfold Off; omega
  · rintro (h | h)
    · exact no (G.b, G.len) (by unfold chw; simp) h
    · exact no (G.c, G.len) (by unfold chw; simp) h
  · intro h; have h : 0x7FFC736FC020 ≤ n ∧ n < 0x7FFC736FC028 := h; omega
  · intro c h; exact no (c, 8) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (dL h))))
  · intro i hi h
    unfold Bw at h; rw [wdE i hi] at h
    have : aw.getD i 0 ∈ aw := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by exact hi)]; exact List.getElem_mem _
    exact no (_, 8) (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem this))) h

theorem bef : Bef C Yy Hh Chh rr M where
  h _ := Iff.rfl
  hm _ _ _ := rfl
  reg i w h := by
    rw [reg_ h]; exact .inl ⟨0x7FFC736FC050, root _ (by decide), by decide +kernel⟩
  stk w h := by have h : w = 0x2000001019 := h; rw [h]; exact ⟨0x7B4655E00000, root _ (by decide), by decide +kernel⟩
  rts b hb := ⟨.inl (.inr (.inl (rs_ hb).2)), .inl (rs_ hb).1, (readZ_8 _ _).symm⟩
  ptr w h := by
    have h := live h
    refine ⟨fun q => ?_, fun q => ?_⟩
    · rw [lc h q.1]; exact i1
    · rcases lo_ h q.1 with e | e <;> rw [e]
      · exact i2
      · exact i3
  ho y h := yo (by have := hho h; omega)
  lo := lo5
  rest y ho hw hh hc := by
    have st : ¬ (0x7FFC736FB000 ≤ y.toNat ∧ y.toNat < 0x7FFC736FC0B8) := fun h => ho (.inr ⟨false, .inl h⟩)
    exact ⟨quiet (fun q h h' => hc ⟨q, h, h'⟩) (by omega), rfl⟩
  big := by decide

theorem moved : Reaches C.code C.base (fun m' => ∃ L, Moved Yy Hh Chh rr M (ansC C L m') 0x206FFFFC00) m :=
  (coll_moved all fin_ cod codS cpx rfl rfl pt stk.heap bef).mono fun _ ⟨L, _, _, _, _, _, _, h⟩ => ⟨L, h⟩
end Mvmproof.Gcp.Ex3
