import Mvmproof.Proofs.Marks
import Mvmproof.Proofs.CollSweptEx

/-!
# Marks, made and used

* `made`: two objects are there; the program makes a cons and finds no room at the next heap check.  In its memory at the call of the collector the marks are those of the three objects.
* `swept_after`: the collection of `CollSweptEx.lean`, `Called.ptr` now had from the marks (`called_ptr`) and not looked up; at the return the marks are those of the copies, whatever the program may know at the call.
-/
namespace Mvmproof.Gcp.Ex3
open Mvmproof Mvmproof.Gcp
open Mvmproof.Co (Rts PtrC PtrO boxed Live Moved)
attribute [local instance] Ex.gca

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

/-- In each bitmap one word is not 0, that at 24. -/
theorem mw_bit {ws : List (Nat × Nat)} (k : Bool) (hw : ∀ p ∈ ws, p.1 + 8 ≤ 0x2071071000 ∨ 0x2073000000 + 0x100000 ≤ p.1 ∨ p.1 = 0x2071071018 ∨ p.1 = 0x2072055018) {z : Nat} (h1 : G.pb ≤ z) (h2 : z < G.pe)
    (h : bitAt (Mw ws) (G.base k) G.pb z = true) : 0x18 ≤ gr G.pb z / 8 ∧ gr G.pb z / 8 < 0x20 := by
  have l := (gr_lt (B := G.toBm) h1 h2).1
  obtain ⟨p, hp, q⟩ := mw_nz h
  have w := hw p hp
  have le : G.len = (0x2071000000 - 0x2000000400) / 128 + 8 := rfl
  have b1 : G.base false = 0x2071071000 := rfl
  have b2 : G.base true = 0x2072055000 := rfl
  rw [le] at l
  cases k
  · rw [b1] at q; omega
  · rw [b2] at q; omega

/-- The marks, by the 64 bits of those two words. -/
theorem mw_obs {ws : List (Nat × Nat)} {Ob : Nat → Bool → Prop} (hA : G.toBm.At (Mw ws)) (hw : ∀ p ∈ ws, p.1 + 8 ≤ 0x2071071000 ∨ 0x2073000000 + 0x100000 ≤ p.1 ∨ p.1 = 0x2071071018 ∨ p.1 = 0x2072055018)
    (h3 : ∀ x k, Ob x k → Ob3 x k) (hs : ∀ i, i < 64 → (bitAt (Mw ws) (G.base false) G.pb (0x2000001000 + 16 * i) = true ↔ ∃ k, Ob (0x2000001000 + 16 * i) k))
    (hc : ∀ i, i < 64 → (bitAt (Mw ws) (G.base true) G.pb (0x2000001000 + 16 * i) = true ↔ Ob (0x2000001000 + 16 * i) true)) : Obs G.toBm Ob (Mw ws) := by
  have pb : G.pb = 0x2000000400 := rfl
  have pe : G.pe = 0x2071000000 := rfl
  have at_ : ∀ {x k}, Ob x k → ∃ i, i < 64 ∧ x = 0x2000001000 + 16 * i := fun h => by
    rcases ob3 (h3 _ _ h) with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
  have fnd : ∀ k z, z % 16 = 0 → G.pb ≤ z → z < G.pe → bitAt (Mw ws) (G.base k) G.pb z = true → ∃ i, i < 64 ∧ z = 0x2000001000 + 16 * i := fun k z h0 h1 h2 h => by
    have := mw_bit k hw h1 h2 h
    unfold gr at this
    exact ⟨(z - 0x2000001000) / 16, by omega, by omega⟩
  refine ⟨hA, fun x k h => ?_, fun x h h' => ?_, fun z h0 h1 h2 => ⟨fun h => ?_, fun ⟨k, h⟩ => ?_⟩, fun z h0 h1 h2 => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := at_ h
    show _ ∧ G.pb ≤ _ ∧ _ < G.pe; omega
  · rcases ob3 (h3 _ _ h) with ⟨rfl, -⟩ | ⟨-, q⟩ | ⟨-, q⟩
    · rcases ob3 (h3 _ _ h') with ⟨-, q⟩ | ⟨q, -⟩ | ⟨q, -⟩
      · cases q
      · exact absurd q (by decide)
      · exact absurd q (by decide)
    · cases q
    · cases q
  · obtain ⟨i, hi, rfl⟩ := fnd false z h0 h1 h2 h; exact (hs i hi).mp h
  · obtain ⟨i, hi, rfl⟩ := at_ h; exact (hs i hi).mpr ⟨k, h⟩
  · obtain ⟨i, hi, rfl⟩ := fnd true z h0 h1 h2 h; exact (hc i hi).mp h
  · obtain ⟨i, hi, rfl⟩ := at_ h; exact (hc i hi).mpr h

/-! ## Made -/

/-- Memory before: no cons yet, nor its marks. -/
def wsP : List (Nat × Nat) := ws.map fun p => if p.1 = 0x2000001000 ∨ p.1 = 0x2000001008 ∨ p.1 = 0x2072055018 then (p.1, 0) else if p.1 = 0x2071071018 then (p.1, 0xA) else p

theorem obs2 : Obs G.toBm Ob2 (Mw wsP) := by
  refine mw_obs ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (fun _ _ => .inl) (fun i hi => ?_) fun i hi => ?_
  · rw [(by decide +kernel : ∀ i, i < 64 → bitAt (Mw wsP) (G.base false) G.pb (0x2000001000 + 16 * i) = (i == 1 || i == 3)) i hi]
    simp only [Bool.or_eq_true, beq_iff_eq, Ob2]
    exact ⟨fun h => ⟨false, by omega, rfl⟩, fun ⟨_, h, _⟩ => by omega⟩
  · rw [(by decide +kernel : ∀ i, i < 64 → bitAt (Mw wsP) (G.base true) G.pb (0x2000001000 + 16 * i) = false) i hi]
    exact ⟨nofun, fun h => nomatch h.2⟩

def consP : Prog where
  fn f := if f = 0 then some ⟨0, [.op (.cons 8 0 1), .op .gcCheck]⟩ else none
  ptr _ := none
/-- V0 and V1 have what goes into the cons, VA is where it goes; VL is 0: no room. -/
def Ac : Act where
  s := ⟨fun v => if v = 0 then 0x2000001019 else if v = 1 then 5 else if v = 17 then 0x2000001000 else 0, none, none, Mw wsP⟩
  stack := []
  slot := fun _ => none
  up := []
  cenv := none
  hd := 0
  hd0 := 0
  w := []
  fp := fun _ => none
  sb := ⟨0, 0⟩

theorem inO {κ : Nat → Ans} {x : UInt64} (h : G.In x.toNat ∨ (0x2000000000 ≤ x.toNat ∧ x.toNat < 0x2074000000)) : (Yg.env1 false κ).O x := by
  have h : 0x2000000000 ≤ x.toNat ∧ x.toNat < 0x2074000000 := by
    refine h.elim (fun h => ?_) id
    have le : G.len = (0x2071000000 - 0x2000000400) / 128 + 8 := rfl
    unfold Bm.In at h; rw [le] at h
    have b1 : G.b = 0x2071071000 := rfl
    have b2 : G.c = 0x2072055000 := rfl
    omega
  have o : Yy.O x := yo (.inr (.inr h))
  refine ⟨.inl (show x.toNat < 0x7FFC736FB000 by omega), ?_⟩
  rintro (t | t)
  · exact o (.inl t)
  · exact o (.inr ⟨_, .inr t⟩)

/-- **The program's cons has its marks when the collector is called.** -/
theorem made (κ : Nat → Ans) : ∃ s K, Runs (Yg.env1 false κ) consP true 0 0 4096 Ac (fun _ => false) (.stop .collect s K []) ∧ Obs G.toBm Ob3 s.mem := by
  have va : (Ac.s.reg 17).toNat = 0x2000001000 := rfl
  have wr : ∀ p ∈ writes Ac.s (.cons 8 0 1), ∀ i : Nat, i < p.2 → (p.1 + i.toUInt64).toNat = 0x2000001000 + i ∧ i < 16 := fun p hp i hi => by
    simp only [writes, List.mem_singleton] at hp; subst hp
    have hi : i < 16 := hi
    exact ⟨an (a := 0x2000001000) (i := i) (by omega), hi⟩
  have ni : ∀ i, i < 16 → ¬ G.In (0x2000001000 + i) := fun i hi h => by
    have b1 : G.b = 0x2071071000 := rfl
    have b2 : G.c = 0x2072055000 := rfl
    unfold Bm.In at h; omega
  have can : CanM (Yg.env1 false κ) (fun _ => false) Ac.s (.cons 8 0 1) :=
    canM_of (B := G.toBm) obs2.at_ ok.sep (by simp [Op.ok, okReg]) (fun _ _ => rfl) (by decide) (by decide) (fun x h => inO (.inl h)) fun p hp i hi => by
      obtain ⟨e, l⟩ := wr p hp i hi
      exact ⟨inO (.inr (by omega)), by rw [e]; exact ni i l, by rw [e]; unfold Low; omega⟩
  obtain ⟨s', st⟩ : ∃ s', step Ac.s (.cons 8 0 1) = .next s' := ⟨_, rfl⟩
  have ob := obs2.op ok.sep can rfl st (by decide) (by decide) (by decide) (fun k h => by rw [va] at h; rcases h.1 with h | h <;> exact absurd h (by decide)) fun p hp i hi => by
    obtain ⟨e, l⟩ := wr p hp i hi
    rw [e]; exact ni i l
  have st' : step Ac.s (.cons 8 0 1) = .next s' := st
  cases st
  have ft : Fits 0 0 4096 := by unfold Fits; decide
  exact ⟨_, _, .opM (F := ⟨0, _⟩) rfl ft rfl rfl rfl can st' (.gcEnd (F := ⟨0, _⟩) rfl ft rfl (by trivial) (by decide) rfl), ob⟩

/-! ## Used -/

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

/-- A word of these aims at an object. -/
theorem aim {w : UInt64} (h : w.toNat ∈ lg) : Aims Hh Ob3 w :=
  ⟨fun q => by rw [lgc h q.1]; exact .inr ⟨rfl, rfl⟩, fun q => by
    rcases lgo h q.1 with e | e <;> rw [e]
    · exact .inl ⟨.inl rfl, rfl⟩
    · exact .inl ⟨.inr rfl, rfl⟩⟩

/-- The layout, a collection being one as `Moved` says after which the marks are those of the copies. -/
def Yh : _root_.Mvmproof.Lay Bool := { Yg with
  col := fun _ ev a => match ev with
    | .gc r M _ => (∃ h1, Moved Yy Hh Chh r M a h1) ∧ ∃ Ob', After G Hh r M a Ob'
    | _ => True }

theorem cfgO {b : UInt64} (hb : b ∈ cfgWords) {k : Nat} (hk : k < 8) : Yg.O (b + k.toUInt64) ∧ Mb (b + k.toUInt64).toNat = M (b + k.toUInt64).toNat := by
  have t : cfgWords.all (fun b => Nat.ble 0x10000CE0 b.toNat && Nat.ble b.toNat 0x10000F98 && wb.all fun p => Nat.ble (b.toNat + 8) p.1 || Nat.ble (p.1 + 8) b.toNat) = true := by decide +kernel
  have := List.all_eq_true.mp t b hb
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  have e := an (a := b.toNat) (i := k) (by omega)
  rw [UInt64.ofNat_toNat] at e
  refine ⟨?_, (mb fun p hp => by have := h3 p hp; omega).symm⟩
  rintro (t | ⟨j, t | t⟩)
  · have t : E0 ≤ (b + k.toUInt64).toNat ∧ (b + k.toUInt64).toNat < E0 + code.length := t
    have l : code.length < 0x10000 := by decide +kernel
    unfold E0 at t; omega
  · rcases stk_ t with ⟨rfl, t⟩ | ⟨rfl, t⟩ <;> omega
  · rcases win_ t with ⟨rfl, q⟩ | ⟨rfl, q, g⟩
    · unfold hByte at q; omega
    · omega

section
variable {r : Roots} {M' : Nat → UInt8} {b : Bases}

theorem obsE (hE : EvOk Yg.O (Yg.stk false) (.gc r M' b) (.gc mc)) : Obs G.toBm Ob3 M' :=
  obs3.keep ok.bm (fun b hb => read64_agree fun k hk => by
    obtain ⟨o, e⟩ := cfgO hb hk
    exact (hE.2.1 _ o).symm.trans e) fun y hy => by
    have b1 : G.b = 0x2071071000 := rfl
    have b2 : G.c = 0x2072055000 := rfl
    have le : G.len = (0x2071000000 - 0x2000000400) / 128 + 8 := rfl
    have r : 0x2071071000 ≤ y ∧ y < 0x2074000000 := by unfold Bm.In at hy; omega
    have e := on (a := y) (by omega)
    have := hE.2.1 (UInt64.ofNat y) (yo (.inr (.inr (by omega))))
    rw [e] at this
    exact this.symm.trans (mb fun p hp => by
      have := (by decide : ∀ p ∈ wb, p.1 + 8 ≤ 0x2071071000 ∨ 0x2074000000 ≤ p.1) p hp
      omega).symm

/-- What is in the objects aims at objects. -/
theorem fullE (hE : EvOk Yg.O (Yg.stk false) (.gc r M' b) (.gc mc)) : Full Hh Ob3 M' := by
  have hp : ∀ a : UInt64, 0x2000001000 ≤ a.toNat → a.toNat < 0x2000002000 → readZ M' a 8 = readZ M a 8 := fun a h1 h2 => by
    rw [readZ_8, readZ_8]
    refine read64_agree fun k hk => ?_
    have e := an (a := a.toNat) (i := k) (by omega)
    rw [UInt64.ofNat_toNat] at e
    refine (hE.2.1 _ (yo (.inr (.inr (by omega))))).symm.trans (mb fun p hp => ?_).symm
    have := (by decide : ∀ p ∈ wb, p.1 + 8 ≤ 0x2000001000 ∨ 0x2000002008 ≤ p.1) p hp
    omega
  refine ⟨fun x h => ?_, fun x h b i hi => ?_⟩
  · rcases ob3 h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · rw [show x = 0x2000001000 from UInt64.toNat_inj.mp h, hp _ (by decide) (by decide), hp _ (by decide) (by decide)]
      exact ⟨aim (lsub (by decide +kernel)), aim (lsub (by decide +kernel))⟩
    · cases h
    · cases h
  · rcases ob3 h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · cases h
    · rw [show x = 0x2000001010 from UInt64.toNat_inj.mp h] at b hi ⊢
      rw [hp _ (by decide) (by decide), show (readZ M 0x2000001010 8).toNat / 256 = 2 by decide +kernel] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rw [hp _ (by decide) (by decide)] <;> exact aim (lsub (by decide +kernel))
    · rw [show x = 0x2000001030 from UInt64.toNat_inj.mp h, hp _ (by decide) (by decide)] at b
      exact absurd b (by unfold boxed; decide +kernel)
end

theorem inY {y : UInt64} (h : C.G.In y.toNat) : Yh.O y := by
  have h : G.In y.toNat := h
  have b1 : G.b = 0x2071071000 := rfl
  have b2 : G.c = 0x2072055000 := rfl
  have le : G.len = (0x2071000000 - 0x2000000400) / 128 + 8 := rfl
  exact yo (.inr (.inr (by unfold Bm.In at h; omega)))
theorem inF (x : Nat) (k : Bool) (h : Ob3 x k) : C.G.F x := by
  rcases ob3 h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> exact .inl ⟨by decide +kernel, by decide +kernel⟩

/-- The call, its `ptr` from the marks. -/
theorem callM : Called C Yh false Hh Chh mc where
  ok := ⟨yok.stk, yok.win, yok.sw, yok.ts, yok.al, yok.par, fun {_ M _} h => yok.pal (M := M) h⟩
  h := call.h
  ho := call.ho
  lo := call.lo
  fr := call.fr
  np := call.np
  ra := call.ra
  st := call.st
  own := call.own
  par := call.par
  rts := call.rts
  win := call.win
  rest := call.rest
  ptr _ _ _ hE _ hl := called_ptr ent all fin_ stk (fun _ => inY) inF hE (obsE hE) (aim (live2 hE hl))
  big := call.big

/-- **The collector, called at `mc`, comes back with the marks of the copies.** -/
theorem swept_after : Reaches C.code C.base (fun m' => ∃ a, Yh.Coll false mc a ∧ m' = mc.swept a m') (called mc) :=
  called_swept all fin_ cod codS entT rfl cpx.tab stk ent callM fun _ _ _ _ hE h hR =>
    ⟨⟨_, ⟨h.fix, h.tag, h.slot, h.inj, h.root, h.rest, h.free, h.al, h.room, h.top, h.lo, h.hi⟩⟩,
      called_after ent all fin_ stk callM (fun _ => inY) (fun _ hb _ hk => (cfgO hb hk).1) inF hE (obsE hE) (fullE hE) (fun _ hl => aim (live2 hE hl)) hR⟩
end Mvmproof.Gcp.Ex3
