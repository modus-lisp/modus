import Mvmproof.Proofs.CollCall
import Mvmproof.Proofs.CollMovedEx

/-!
# A call of the collector, used

`Ex3.swept`: from the call to the return, the collection of `CollAllRun.lean` is the step the coroutine theorems take, `Coll` with what `Moved` says for whatever the program may know at the call; and at the return the marks are those of the copies.
-/
namespace Mvmproof.Gcp.Ex3
open Mvmproof Mvmproof.Gcp
open Mvmproof.Co (Rts PtrC PtrO boxed Live Moved)
attribute [local instance] Ex.gca Ex.hosted
open Mvmproof.Gcp.Ex (sp)

/-- The layout: of a collection it is said that it is one as `Moved` says, after which the heap is as the next one needs it. -/
def Yg : _root_.Mvmproof.Lay Bool := { Yy with
  ra := fun w => 0x1000000 ≤ w.toNat ∧ w.toNat < 0x2000000
  col := fun _ ev a => match ev with
    | .gc r M _ => ∃ h1, Moved Yy Hh (Rcx.ob C Hh) Chh r M a h1 ∧ Mks G.toBm C.dm (a.oput M) (a.reg 12).toNat h1
    | _ => True }

/-- The words the entry writes, and what was in them. -/
def wb : List (Nat × Nat) := (List.range 13).map (0x7FFC736FC040 + 8 * ·, 0) ++ [(0x7FFC736FC038, 0), (0x7FFC736FC030, 0), (0x7FFC736FC028, 0), (0x7FFC736FC010, 0), (0x10005628, 0), (0x10000EE0, 0), (0x10000FC8, 0),
  (0x7B4655C000C0, 0), (0x7B4655C00080, 0), (0x7B4655C00088, 0), (0x10000D38, 0x100000)]
/-- Memory at the call. -/
def Mb (a : Nat) : UInt8 := match wb.find? fun p => p.1 ≤ a ∧ a < p.1 + 8 with
  | some p => UInt8.ofNat (p.2 / 256 ^ (a - p.1))
  | none => M a
theorem mb {a : Nat} (h : ∀ p ∈ wb, ¬ (p.1 ≤ a ∧ a < p.1 + 8)) : M a = Mb a := by
  unfold Mb; split
  · rename_i p e
    exact absurd (of_decide_eq_true (List.find?_some (p := fun p : Nat × Nat => decide (p.1 ≤ a ∧ a < p.1 + 8)) e)) (h p (List.mem_of_find?_eq_some e))
  · rfl
/-- The machine at the call. -/
def mc : X where
  rip := 0x1EFFFFB
  reg p := if p = 0 then 0x1234 else if p = 4 then 0x7FFC736FC0A8 else if p = 5 then 0x7FFC736FD000 else if p = 11 then 0x2000001001 else if p = 12 then 0x2010000000 else if p = 14 then 0x2010000000 else 0
  zf := false
  sf := false
  cf := false
  of := false
  mem := Mb

/-! ## The entry's words -/

def al : List Nat := wb.map (·.1) ++ [0x10000DA8, 0x7B4655C00050, 16, 0x10000EF0, 0x10000FF8, 0x10000F08, 0x7B4655C000F8, 0x10000DC0, 0x7B4655C00058, 0x7B4655C1BC00, 0x7B4655C1BC08, 0x10005630, 0x10000040, 0x10000048, 0x10000050,
  0x10000058, 0x10000D88]
theorem eaE : ∀ i, i < 41 → (C.ea i).toNat = al.getD i 0 := by decide +kernel
theorem loc : C.Loc where
  tp i hi := by rw [eaE i hi]; exact (by decide +kernel : ∀ i, i < 41 → al.getD i 0 + 8 ≤ 2 ^ 64 ∧ (al.getD i 0 + 128 ≤ C.sp.toNat ∨ C.sp.toNat ≤ al.getD i 0)) i hi
  ap i hi j hj := by
    unfold Ap; rw [eaE i hi, eaE j (by omega)]
    exact (by decide +kernel : ∀ i, i < 41 → ∀ j, j < i → al.getD i 0 + 8 ≤ al.getD j 0 ∨ al.getD j 0 + 8 ≤ al.getD i 0) i hi j hj

theorem ent : Ent C mc where
  loc := loc
  em := ⟨fun a _ h => mb fun p hp q => by
    obtain ⟨i, hi, e⟩ := (by decide : ∀ p ∈ wb, ∃ i, i < 24 ∧ p.1 = al.getD i 0) p hp
    refine h i hi ?_
    unfold Bw; rw [eaE i (by omega), ← e]; exact q, by decide +kernel⟩
  sp := by decide +kernel
  rsp := by decide +kernel
  sg := rfl
  rip := by decide
  r14 := .inl (by decide +kernel)
  da := by decide +kernel
  arm := by decide +kernel
  fl := by decide +kernel
  cnt := by decide +kernel
  sn := by decide +kernel
  sl i hi := by
    rw [show C.sN.toNat = 2 by decide +kernel] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact .inl (by decide +kernel)
    · have e : (C.sl 1 + 104).toNat = 0x7B4655C001E8 := by decide +kernel
      refine .inr ⟨by decide +kernel, by rw [e]; decide, fun y h => ?_, fun j hj => ?_⟩
      · unfold Bw at h; rw [e] at h; show Off sp 15 y; have := spn; unfold Off; omega
      · unfold Ap; rw [e, eaE j (by omega)]
        exact (by decide +kernel : ∀ j, j < 24 → al.getD j 0 + 8 ≤ 0x7B4655C001E8 ∨ 0x7B4655C001E8 + 8 ≤ al.getD j 0) j hj
  dc := by decide +kernel
  cb := by decide +kernel
  ar := by decide +kernel
  ft := by decide +kernel
  lo := by decide +kernel
  k := kw (by decide +kernel)

theorem entT : RtAt C.code C.base gcA enT :=
  ⟨Nat.le_refl _, ⟨code.drop 2017, by decide +kernel⟩, enT_ok, by decide +kernel, fun u hu h => hu (by omega)⟩

/-- Nor are those words among what is `quiet`. -/
theorem unw {n : Nat} (no : ∀ q ∈ chw, ¬ (q.1 ≤ n ∧ n < q.1 + q.2)) (st : n < 0x7FFC736FB000 ∨ 0x7FFC736FC0B8 ≤ n) : C.Unw n := fun i h1 h2 b => by
  unfold Bw at b; rw [eaE i (by omega)] at b
  rcases (by decide +kernel : ∀ i, i < 24 → i ≤ 12 ∨ (al.getD i 0, 8) ∈ chw ∨ (0x7FFC736FC000 ≤ al.getD i 0 ∧ al.getD i 0 < 0x7FFC736FC0B0)) i h1 with h | h | h
  · omega
  · exact no _ h b
  · omega

/-- Where a byte of a stack or a window is, and whose it is. -/
theorem who {j : Bool} {x : UInt64} (h : Yy.stk j x ∨ Yy.win j x) : if j then 0x7B4610000000 ≤ x.toNat ∧ x.toNat < 0x7B4656000000 else (x.toNat < 0x20000000 ∨ 0x7FFC736FB000 ≤ x.toNat) := by
  rcases h with h | h
  · rcases stk_ h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact .inr h.1
    · show _ ∧ _; omega
  · rcases win_ h with ⟨rfl, q⟩ | ⟨rfl, q, g⟩
    · have := hby q; exact .inl (by omega)
    · have := hby g; show _ ∧ _; omega
theorem who1 {j k : Bool} {x : UInt64} (hn : j ≠ k) (h : Yy.stk j x ∨ Yy.win j x) (h' : Yy.stk k x ∨ Yy.win k x) : False := by
  have h := who h; have h' := who h'
  cases j <;> cases k <;> simp only [ite_true, Bool.false_eq_true, ite_false] at h h' <;> first | exact hn rfl | omega

theorem yok : Yg.Ok where
  stk hn h h' := who1 hn (.inl h) (.inl h')
  win hn h h' := who1 hn (.inr h) (.inr h')
  sw {j k x} h h' := by
    by_cases e : j = k
    · subst e
      rcases stk_ h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rcases win_ h' with ⟨-, g⟩ | ⟨e, -⟩
        · have := hby g; omega
        · cases e
      · rcases win_ h' with ⟨e, -⟩ | ⟨-, h', g⟩
        · cases e
        · have := hby g; omega
    · exact who1 e (.inl h) (.inr h')
  ts {j x} t h := by
    have t : E0 ≤ x.toNat ∧ x.toNat < E0 + code.length := t
    have l : code.length < 0x10000 := by decide +kernel
    unfold E0 at t
    rcases h with h | h
    · rcases stk_ h with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    · rcases win_ h with ⟨-, h⟩ | ⟨-, h, g⟩
      · have := hby h; omega
      · omega
  al j := by cases j <;> decide
  par _ := rfl
  pal {j M s} h := by
    have h : some (Yy.lo j) = some s := h
    cases h; exact ⟨by cases j <;> decide, Nat.le_refl _⟩

/-- No byte the collector writes is one of a handler frame, but the waiting one's saved RBX. -/
theorem wn0 : ∀ q ∈ chw, ∀ w ∈ [(0x10000180, 0x20), (0x10000400, 8), (0x10000C10, 0x20), (0x10001000, 0x4000)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1 := by decide +kernel
theorem wn1 : ∀ q ∈ chw, (∀ w ∈ [(0x7B4610000180, 0x18), (0x7B4610000400, 8), (0x7B4610000C10, 0x20)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1) ∧
    (q.1 + q.2 ≤ 0x7B4610001000 ∨ 0x7B4610005000 ≤ q.1 ∨ (q.2 = 8 ∧ 0x7B4610001000 ≤ q.1 ∧ (q.1 - 0x7B4610001000) % 32 = 24)) := by decide +kernel

theorem win_q {y : UInt64} (h : Yg.win false y ∨ ∃ j, Yg.hk j y) : ¬ Hh y ∧ C.Quiet y.toNat ∧ C.Unw y.toNat := by
  have t : hByte y.toNat ∨ (0x7B4600000000 ≤ y.toNat ∧ hByte (y.toNat - 0x7B4600000000) ∧ ¬ hRbx (y.toNat - 0x7B4600000000)) := by
    rcases h with h | ⟨j, h, nr⟩
    · rcases win_ h with ⟨-, h⟩ | ⟨e, -⟩
      · exact .inl h
      · cases e
    · rcases win_ h with ⟨-, h⟩ | ⟨rfl, h, g⟩
      · exact .inl h
      · refine .inr ⟨h, g, fun q => nr ?_⟩
        show hRbx (y - 0x7B4600000000).toNat
        rwa [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (show (0x7B4600000000 : UInt64).toNat ≤ y.toNat from h))]
  have r : (0x10000180 ≤ y.toNat ∧ y.toNat < 0x10005000) ∨ (0x7B4610000180 ≤ y.toNat ∧ y.toNat < 0x7B4610005000) := t.imp hby fun ⟨h, g, _⟩ => by have := hby g; omega
  have no : ∀ q ∈ chw, ¬ (q.1 ≤ y.toNat ∧ y.toNat < q.1 + q.2) := fun q hq c => ?_
  · exact ⟨fun h => by have := hho h; omega, quiet no (by omega), unw no (by omega)⟩
  rcases t with t | ⟨t, g, nr⟩
  · have := wn0 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at this
    rw [hByte_h] at t; omega
  · have := wn1 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at this
    rw [hByte_h] at g; rw [hRbx_h] at nr
    omega

theorem rg_ (p : Nat) (h : p = 4 ∨ p = 12 ∨ p = 14 ∨ 15 ≤ p) : mc.reg p = 0x7FFC736FC0A8 ∨ mc.reg p = 0x2010000000 ∨ mc.reg p = 0 := by
  rcases h with rfl | rfl | rfl | h
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inl rfl)
  · refine .inr (.inr ?_)
    show (if p = 0 then _ else if p = 4 then _ else if p = 5 then _ else if p = 11 then _ else if p = 12 then _ else if p = 14 then _ else 0 : UInt64) = 0
    iterate 6 rw [ite_eq_right (by omega)]

/-- The bitmaps and the words that say where they are are not among those the entry writes. -/
theorem mbB {y : Nat} (h : G.In y) : Mb y = M y := (mb fun p hp => by
  have := inB h
  have := (by decide : ∀ p ∈ wb, p.1 + 8 ≤ 0x2071071000 ∨ 0x2074000000 ≤ p.1) p hp
  omega).symm
theorem mbC {b : UInt64} (hb : b ∈ cfgWords) : read64 Mb b = read64 M b := read64_agree fun k hk => by
  have t : cfgWords.all (fun b => wb.all fun p => Nat.ble (b.toNat + 8) p.1 || Nat.ble (p.1 + 8) b.toNat) = true := by decide +kernel
  have t := List.all_eq_true.mp t b hb
  simp only [Nat.ble_eq, List.all_eq_true, Bool.or_eq_true] at t
  have := cfgA hb
  have e := an (a := b.toNat) (i := k) (by omega)
  rw [UInt64.ofNat_toNat] at e
  exact (mb fun p hp => by have := t p hp; omega).symm
/-- The marks at the call. -/
theorem mksC : Obs G.toBm (Mo G.toBm Mb) Mb := (obs3.keep ok.bm (fun _ hb => mbC hb) fun _ hy => mbB hy).self

theorem call : Called C Yg false Hh Chh mc where
  ok := yok
  h _ := fun h => h
  ho y h := yo (by have := hho h; omega)
  lo := lo5
  fr := frame_on (Y := Yg) yok (by decide +kernel) (by decide +kernel)
  np p h := by
    constructor <;> intro q <;> have q := q.1 <;> rcases rg_ p (h.imp_right (·.imp_right (·.imp_right (Nat.le_of_eq ·.symm)))) with e | e | e <;> rw [e] at q <;> exact absurd q (by decide)
  ra w h := by
    have h : 0x1000000 ≤ w.toNat ∧ w.toNat < 0x2000000 := h.elim id fun h => by rw [h]; decide
    have := UInt64.toNat_sub_of_le w 1 (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))
    have := UInt64.toNat_sub_of_le w 9 (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))
    exact ⟨fun q => by have := hho q.2.1; omega, fun q => by have := hho q.2.1; omega⟩
  st j w h q := by have := hho q; rcases stk_ h with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  own c c1 c2 c3 := by
    have c2 : 0x7FFC736FC0A8 ≤ c := c2
    have c3 : c < 0x7FFC736FC0B8 := c3
    refine .inl (.inl (.inl ⟨(c - 0x7FFC736FC040) / 8, ?_, ?_⟩))
    · show c = 0x7FFC736FC040 + _; omega
    · exact Nat.lt_of_lt_of_eq c3 (by decide +kernel : 0x7FFC736FC0B8 = (C0.r (C0.r (bp + 18446744073709551568) + 120)).toNat)
  par j hj s h c c1 c2 c3 := by
    cases j
    · exact absurd rfl hj
    · have h : some 0x7B4655E00000 = some s := h
      cases h
      have c3 : c < 0x7B4655E00010 := c3
      rcases (by omega : c = 0x7B4655E00000 ∨ c = 0x7B4655E00008) with rfl | rfl <;> exact .inl (root _ (by decide))
  tw j hj q hq := by have h2 : Yg.hi j ≤ q.toNat := hq.2.1; have := hq.2.2; omega
  rts b hb := ⟨.inl (.inr (.inl (rs3 hb).2)), .inl (rs3 hb).1⟩
  win y h := (win_q h).imp id .inl
  rest y ho _ _ hc := by
    have st : ¬ (0x7FFC736FB000 ≤ y.toNat ∧ y.toNat < 0x7FFC736FC0B8) := fun h => ho (.inr ⟨false, .inl h⟩)
    have no : ∀ q ∈ chw, ¬ (q.1 ≤ y.toNat ∧ y.toNat < q.1 + q.2) := fun q h h' => hc ⟨q, h, h'⟩
    exact .inl ⟨quiet no (by omega), unw no (by omega)⟩
  bo _ := inY
  co _ hb _ hk := cfgO hb hk
  mks := mksC
  src x k h := srcM x k (h.same ok.bm fun _ hy => (mbB hy).symm)
  hd x k h := by
    have h' : Mo G.toBm M x k := h.same ok.bm fun _ hy => (mbB hy).symm
    have e : read64 Mb (UInt64.ofNat x) = read64 M (UInt64.ofNat x) := by
      rcases ob3 ((obs3.mo x k).mpr h') with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · decide +kernel
      · decide +kernel
      · decide +kernel
    exact e ▸ hdM x k h'
  big := by decide

/-- **The collector, called at `mc`, comes back with the machine `mc.swept a`, and `a` is as the coroutine theorems ask.** -/
theorem swept : Reaches C.code C.base (fun m' => ∃ a, Yg.Coll false mc a ∧ m' = mc.swept a m') (called mc) :=
  (called_swept all fin_ cod codS entT rfl cpx.tab stk ent call fun _ _ _ _ _ h hm => ⟨_, ⟨h.fix, h.ptc, h.pto, h.slot, h.inj, h.root, h.rest, h.free, h.al, h.l8, h.room, h.top, h.lo, h.hi⟩, hm.mks⟩).sure fits_

/-- R11 and a word of the stack. -/
def rk : Roots := ⟨rr.reg, fun w => w = 0x2000001019⟩
/-- There is something the program may know: R11, a word of its stack. -/
theorem known : EvOk Yg.O (Yg.stk false) (Yg.fs false) (Yg.V false) (.gc rk Mb ⟨0, 0⟩) (.gc mc) :=
  ⟨fun p w h => by
    refine ⟨?_, ?_⟩
    · have h : (if p = 11 then some 0x2000001001 else none) = some w := h
      split at h
      · omega
      · exact absurd h nofun
    rw [reg_ (i := p) h]
    have h : (if p = 11 then some 0x2000001001 else none) = some w := h
    split at h
    · rename_i e; rw [e]; rfl
    · exact absurd h nofun, fun _ _ => rfl, rfl, by show 0x7FFC736FB000 ≤ (0x7FFC736FC0A8 : UInt64).toNat ∧ (0x7FFC736FC0A8 : UInt64).toNat < 0x7FFC736FC0B8; decide,
    ⟨fun w h => ⟨0x7FFC736FC0A8, by decide, by show (0x7FFC736FC0A8 : UInt64).toNat ≤ _; decide, by show 0x7FFC736FB000 ≤ (0x7FFC736FC0A8 + 7 : UInt64).toNat ∧ (0x7FFC736FC0A8 + 7 : UInt64).toNat < 0x7FFC736FC0B8; decide, by
      have h : w = 0x2000001019 := h
      rw [h]; decide +kernel⟩, by decide, fun a h => by have h1 : 0x7FFC736FC0B8 ≤ a.toNat := h.2.1; have h2 : a.toNat + 8 ≤ 0x7FFC736FC0B8 := h.2.2; omega⟩⟩
end Mvmproof.Gcp.Ex3
