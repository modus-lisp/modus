import Mvmproof.Proofs.CollMoved
import Mvmproof.Proofs.CollAllRun

/-!
# What is asked of a collection, of one

`Ex3.moved`: the collection of `CollAllRun.lean` is one as the coroutine theorems count on.  The program knows R11, the words of the waiting coroutine's stack and the fixed roots;
the second word of that stack only looks like a pointer: it has the tag of one and the address of a byte where objects live, but none is marked there.
`obs3`: the marks are those of the three objects, but for those in the stopped thread's region.
-/
namespace Mvmproof.Gcp.Ex3
open Mvmproof Mvmproof.Gcp
open Mvmproof.Co (Rts PtrC PtrO boxed Live Moved)
attribute [local instance] Ex.gca Ex.hosted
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
def rr : Roots := ⟨fun i => if i = 11 then some 0x2000001001 else none, fun w => w = 0x2000001019 ∨ w = 0x200002C951⟩

theorem reg_ {i : Nat} {w : UInt64} (h : rr.reg i = some w) : w = 0x2000001001 := by
  have h : (if i = 11 then some 0x2000001001 else none) = some w := h
  split at h
  · exact (Option.some.inj h).symm
  · exact absurd h nofun
theorem rt3 {b : UInt64} (h : b ∈ Rts) : b = 0x10000080 ∨ b = 0x10000FA0 ∨ b = 0x10000FB0 := by
  rcases h with _ | ⟨_, _ | ⟨_, _ | ⟨_, h⟩⟩⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · cases h
theorem rs3 {b : UInt64} (h : b ∈ Rts) : b.toNat + 8 ≤ 0x7FFC736FC040 ∧ ∃ q ∈ fixR, b.toNat = q.2 := by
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
    · rw [hByte_h] at h; omega
theorem hby {o : Nat} (h : hByte o) : 0x10000180 ≤ o ∧ o < 0x10005000 := by rw [hByte_h] at h; omega

/-- Bytes that are the program's. -/
theorem yo {x : UInt64} (h : (0x10000000 ≤ x.toNat ∧ x.toNat < 0x10000180) ∨ (0x10000F00 ≤ x.toNat ∧ x.toNat < 0x10001000) ∨ (0x2000000000 ≤ x.toNat ∧ x.toNat < 0x2074000000)) : Yy.O x := by
  rintro (t | ⟨j, t | t⟩)
  · have t : E0 ≤ x.toNat ∧ x.toNat < E0 + code.length := t
    have l : code.length < 0x10000 := by decide +kernel
    unfold E0 at t; omega
  · rcases stk_ t with ⟨rfl, t⟩ | ⟨rfl, t⟩ <;> omega
  · rcases win_ t with ⟨rfl, q⟩ | ⟨rfl, q, g⟩
    · rw [hByte_h] at q; omega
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
  · show Off sp 15 _; have := spn; unfold Off; omega
  · rintro (h | h)
    · exact no (G.b, G.len) (by unfold chw; simp) h
    · exact no (G.c, G.len) (by unfold chw; simp) h
  · intro h; have h : 0x7FFC736FC018 ≤ n ∧ n < 0x7FFC736FC028 := h; omega
  · intro c h; exact no (c, 8) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (dL h))))
  · intro i hi h
    unfold Bw at h; rw [wdE i hi] at h
    have : aw.getD i 0 ∈ aw := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by exact hi)]; exact List.getElem_mem _
    exact no (_, 8) (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem this))) h

/-! ## The objects -/

/-- The vector at 0x2000001010 and the symbol at 0x2000001030. -/
def Ob2 (x : Nat) (k : Bool) : Prop := (x = 0x2000001010 ∨ x = 0x2000001030) ∧ k = false
/-- Those and the cons at 0x2000001000. -/
def Ob3 : Nat → Bool → Prop := And1 Ob2 0x2000001000 true

theorem ob3 {x : Nat} {k : Bool} (h : Ob3 x k) : (x = 0x2000001000 ∧ k = true) ∨ (x = 0x2000001010 ∧ k = false) ∨ (x = 0x2000001030 ∧ k = false) := by
  rcases h with ⟨h | h, k⟩ | h
  · exact .inr (.inl ⟨h, k⟩)
  · exact .inr (.inr ⟨h, k⟩)
  · exact .inl h

/-- A memory of words, 0 elsewhere. -/
def Mw (ws : List (Nat × Nat)) (a : Nat) : UInt8 := match ws.find? fun p => p.1 ≤ a ∧ a < p.1 + 8 with
  | some p => UInt8.ofNat (p.2 / 256 ^ (a - p.1))
  | none => 0

theorem mw_nz {ws : List (Nat × Nat)} {a j : Nat} (h : (Mw ws a).toNat.testBit j = true) : ∃ p ∈ ws, p.1 ≤ a ∧ a < p.1 + 8 := by
  unfold Mw at h
  split at h
  · rename_i p e
    exact ⟨p, List.mem_of_find?_eq_some e, of_decide_eq_true (List.find?_some (p := fun p : Nat × Nat => decide (p.1 ≤ a ∧ a < p.1 + 8)) e)⟩
  · exfalso; revert h; show Nat.testBit 0 j = true → False; simp

/-- In each bitmap one word is not 0, that at 24, but for the one with the marks of the other thread's region. -/
theorem mw_bit {ws : List (Nat × Nat)} (k : Bool) (hw : ∀ p ∈ ws, p.1 + 8 ≤ 0x2071071000 ∨ 0x2073000000 + 0x100000 ≤ p.1 ∨ p.1 = 0x2071071018 ∨ p.1 = 0x2072055018 ∨ p.1 = 0x2071E74FF8 ∨ p.1 = 0x2072E58FF8) {z : Nat} (h0 : z % 16 = 0) (h1 : G.pb ≤ z) (h2 : z < G.pe) (hr : ¬ G.rg z)
    (h : bitAt (Mw ws) (G.base k) G.pb z = true) : 0x18 ≤ gr G.pb z / 8 ∧ gr G.pb z / 8 < 0x20 := by
  have l := (gr_lt (B := G.toBm) h1 h2).1
  obtain ⟨p, hp, q⟩ := mw_nz h
  have w := hw p hp
  have le : G.len = (0x2071000000 - 0x2000000400) / 128 + 8 := rfl
  have b1 : G.base false = 0x2071071000 := rfl
  have b2 : G.base true = 0x2072055000 := rfl
  rw [le] at l
  have hr : ¬ (0x2070200000 ≤ z ∧ z < 0x2070201000) := hr
  have pb : G.pb = 0x2000000400 := rfl
  unfold gr at *
  cases k
  · rw [b1] at q; omega
  · rw [b2] at q; omega

/-- The marks, by the 64 bits of those two words. -/
theorem mw_obs {ws : List (Nat × Nat)} {Ob : Nat → Bool → Prop} (hA : G.toBm.At (Mw ws)) (hw : ∀ p ∈ ws, p.1 + 8 ≤ 0x2071071000 ∨ 0x2073000000 + 0x100000 ≤ p.1 ∨ p.1 = 0x2071071018 ∨ p.1 = 0x2072055018 ∨ p.1 = 0x2071E74FF8 ∨ p.1 = 0x2072E58FF8)
    (h3 : ∀ x k, Ob x k → Ob3 x k) (hs : ∀ i, i < 64 → (bitAt (Mw ws) (G.base false) G.pb (0x2000001000 + 16 * i) = true ↔ ∃ k, Ob (0x2000001000 + 16 * i) k))
    (hc : ∀ i, i < 64 → (bitAt (Mw ws) (G.base true) G.pb (0x2000001000 + 16 * i) = true ↔ Ob (0x2000001000 + 16 * i) true)) : Obs G.toBm Ob (Mw ws) := by
  have pb : G.pb = 0x2000000400 := rfl
  have pe : G.pe = 0x2071000000 := rfl
  have at_ : ∀ {x k}, Ob x k → ∃ i, i < 64 ∧ x = 0x2000001000 + 16 * i := fun h => by
    rcases ob3 (h3 _ _ h) with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
  have fnd : ∀ k z, z % 16 = 0 → G.pb ≤ z → z < G.pe → ¬ G.rg z → bitAt (Mw ws) (G.base k) G.pb z = true → ∃ i, i < 64 ∧ z = 0x2000001000 + 16 * i := fun k z h0 h1 h2 hr h => by
    have := mw_bit k hw h0 h1 h2 hr h
    unfold gr at this
    exact ⟨(z - 0x2000001000) / 16, by omega, by omega⟩
  refine ⟨hA, fun x k h => ?_, fun x h h' => ?_, fun z h0 h1 h2 hr => ⟨fun h => ?_, fun ⟨k, h⟩ => ?_⟩, fun z h0 h1 h2 hr => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := at_ h
    show _ ∧ G.pb ≤ _ ∧ _ < G.pe ∧ ¬ (0x2070200000 ≤ _ ∧ _ < 0x2070201000); omega
  · rcases ob3 (h3 _ _ h) with ⟨rfl, -⟩ | ⟨-, q⟩ | ⟨-, q⟩
    · rcases ob3 (h3 _ _ h') with ⟨-, q⟩ | ⟨q, -⟩ | ⟨q, -⟩
      · cases q
      · exact absurd q (by decide)
      · exact absurd q (by decide)
    · cases q
    · cases q
  · obtain ⟨i, hi, rfl⟩ := fnd false z h0 h1 h2 hr h; exact (hs i hi).mp h
  · obtain ⟨i, hi, rfl⟩ := at_ h; exact (hs i hi).mpr ⟨k, h⟩
  · obtain ⟨i, hi, rfl⟩ := fnd true z h0 h1 h2 hr h; exact (hc i hi).mp h
  · obtain ⟨i, hi, rfl⟩ := at_ h; exact (hc i hi).mpr h

theorem mM : M = Mw ws := rfl
theorem obs3 : Obs G.toBm Ob3 M := by
  rw [mM]
  refine mw_obs at_.bm wsb (fun _ _ => id) (fun i hi => ?_) fun i hi => ?_
  · rw [(by decide +kernel : ∀ i, i < 64 → bitAt (Mw ws) (G.base false) G.pb (0x2000001000 + 16 * i) = (i == 0 || i == 1 || i == 3)) i hi]
    simp only [Bool.or_eq_true, beq_iff_eq]
    refine ⟨fun h => ?_, fun ⟨k, h⟩ => by have := ob3 h; omega⟩
    rcases h with (rfl | rfl) | rfl
    · exact ⟨true, .inr ⟨rfl, rfl⟩⟩
    · exact ⟨false, .inl ⟨.inl rfl, rfl⟩⟩
    · exact ⟨false, .inl ⟨.inr rfl, rfl⟩⟩
  · rw [(by decide +kernel : ∀ i, i < 64 → bitAt (Mw ws) (G.base true) G.pb (0x2000001000 + 16 * i) = (i == 0)) i hi]
    simp only [beq_iff_eq]
    refine ⟨fun h => by subst h; exact .inr ⟨rfl, rfl⟩, fun h => ?_⟩
    rcases ob3 h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · omega
    · cases h
    · cases h

theorem inF (x : Nat) (k : Bool) (h : Ob3 x k) : G.F x := by
  rcases ob3 h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> exact .inl ⟨by decide +kernel, by decide +kernel⟩

theorem obsM : Obs G.toBm (Mo G.toBm M) M := obs3.self
theorem srcM (x : Nat) (k : Bool) (h : Mo G.toBm M x k) : G.F x := inF x k ((obs3.mo x k).mpr h)
/-- The two that are no conses have headers, and the cons no mark. -/
theorem hdM (x : Nat) (k : Bool) (h : Mo G.toBm M x k) : Hd G.toBm k (read64 M (UInt64.ofNat x)) := by
  rcases ob3 ((obs3.mo x k).mpr h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .of (by decide +kernel)
  · unfold Hd Hdr; decide +kernel
  · unfold Hd Hdr; decide +kernel

/-- The bitmaps' bytes. -/
theorem inB {y : Nat} (h : G.In y) : 0x2071071000 ≤ y ∧ y < 0x2074000000 := by
  have b1 : G.b = 0x2071071000 := rfl
  have b2 : G.c = 0x2072055000 := rfl
  have le : G.len = (0x2071000000 - 0x2000000400) / 128 + 8 := rfl
  unfold Bm.In at h; omega
theorem inY {y : UInt64} (h : G.In y.toNat) : Yy.O y := yo (.inr (.inr (by have := inB h; omega)))
theorem cfgA {b : UInt64} (hb : b ∈ cfgWords) : 0x10000CE0 ≤ b.toNat ∧ b.toNat ≤ 0x10000F98 := by
  have t : cfgWords.all (fun b => Nat.ble 0x10000CE0 b.toNat && Nat.ble b.toNat 0x10000F98) = true := by decide +kernel
  have := List.all_eq_true.mp t b hb
  simpa only [Bool.and_eq_true, Nat.ble_eq] using this
theorem cfgO {b : UInt64} (hb : b ∈ cfgWords) {k : Nat} (hk : k < 8) : Yy.O (b + k.toUInt64) := by
  obtain ⟨h1, h2⟩ := cfgA hb
  have e := an (a := b.toNat) (i := k) (by omega)
  rw [UInt64.ofNat_toNat] at e
  rintro (t | ⟨j, t | t⟩)
  · have t : E0 ≤ (b + k.toUInt64).toNat ∧ (b + k.toUInt64).toNat < E0 + code.length := t
    have l : code.length < 0x10000 := by decide +kernel
    unfold E0 at t; omega
  · rcases stk_ t with ⟨rfl, t⟩ | ⟨rfl, t⟩ <;> omega
  · rcases win_ t with ⟨rfl, q⟩ | ⟨rfl, q, g⟩
    · rw [hByte_h] at q; omega
    · omega

theorem bef : Bef C Yy Hh Chh rr M where
  h _ := fun h => h
  hm _ _ _ := rfl
  reg i w h := by
    rw [reg_ h]; exact .inl ⟨0x7FFC736FC050, root _ (by decide), by decide +kernel⟩
  stk w h := by
    rcases (h : w = 0x2000001019 ∨ w = 0x200002C951) with h | h <;> rw [h]
    · exact .inl ⟨0x7B4655E00000, root _ (by decide), by decide +kernel⟩
    · exact .inl ⟨0x7B4655E00008, root _ (by decide), by decide +kernel⟩
  rts b hb := ⟨.inl (.inr (.inl (rs3 hb).2)), .inl (rs3 hb).1, (readZ_8 _ _).symm⟩
  bo _ := inY
  co _ hb _ hk := cfgO hb hk
  bm _ _ := rfl
  mks := obsM
  src := srcM
  hd := hdM
  ho y h := yo (by have := hho h; omega)
  lo := lo5
  rest y ho hw hh hc := by
    have st : ¬ (0x7FFC736FB000 ≤ y.toNat ∧ y.toNat < 0x7FFC736FC0B8) := fun h => ho (.inr ⟨false, .inl h⟩)
    exact .inl ⟨quiet (fun q h h' => hc ⟨q, h, h'⟩) (by omega), rfl⟩
  big := by decide

theorem moved : Reaches C.code C.base (fun m' => ∃ L, Moved Yy Hh (Rcx.ob C Hh) Chh rr M (ansC C L m') 0x206FFFFC00) m :=
  (((coll_moved (fun _ => rfl) (fun _ _ _ => ⟨id, id⟩) all fin_ cod codS cpx rfl rfl pt stk bef).mono fun _ h => h.imp_right And.right).sure fits_).mono fun _ ⟨L, _, _, _, _, _, T, h⟩ => ⟨L, h (T.lt rfl)⟩
end Mvmproof.Gcp.Ex3
