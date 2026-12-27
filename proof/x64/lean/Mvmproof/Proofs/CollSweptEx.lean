import Mvmproof.Proofs.CollCall
import Mvmproof.Proofs.CollMovedEx

/-!
# A call of the collector, used

`Ex3.swept`: from the call to the return, the collection of `CollAllRun.lean` is the step the coroutine theorems take, `Coll` with what `Moved` says for whatever the program may know at the call.
-/
namespace Mvmproof.Gcp.Ex3
open Mvmproof Mvmproof.Gcp
open Mvmproof.Co (Rts PtrC PtrO boxed Live Moved)
attribute [local instance] Ex.gca
open Mvmproof.Gcp.Ex (sp)

/-- The layout: of a collection it is said that it is one as `Moved` says. -/
def Yg : _root_.Mvmproof.Lay Bool := { Yy with
  ra := fun w => 0x1000000 ≤ w.toNat ∧ w.toNat < 0x2000000
  col := fun _ ev a => match ev with
    | .gc r M _ => ∃ h1, Moved Yy Hh Chh r M a h1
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
  tp i hi := by rw [eaE i hi]; exact (by decide +kernel : ∀ i, i < 41 → al.getD i 0 + 8 ≤ 2 ^ 64 ∧ (al.getD i 0 + 120 ≤ C.sp.toNat ∨ C.sp.toNat ≤ al.getD i 0)) i hi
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
  r14 := by decide +kernel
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
      · unfold Bw at h; rw [e] at h; show Off sp 14 y; have := spn; unfold Off; omega
      · unfold Ap; rw [e, eaE j (by omega)]
        exact (by decide +kernel : ∀ j, j < 24 → al.getD j 0 + 8 ≤ 0x7B4655C001E8 ∨ 0x7B4655C001E8 + 8 ≤ al.getD j 0) j hj
  dc := by decide +kernel
  cb := by decide +kernel
  ar := by decide +kernel
  ft := by decide +kernel
  lo := by decide +kernel
  k := kw (by decide +kernel)

theorem entT : RtAt C.code C.base gcA enT :=
  ⟨Nat.le_refl _, ⟨code.drop 1505, by decide +kernel⟩, enT_ok, by decide +kernel, fun u hu h => hu (by omega)⟩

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
theorem wf0 : ∀ q ∈ chw, ∀ w ∈ [(0x10000180, 0x20), (0x10000400, 8), (0x10000C10, 0x20), (0x10001000, 0x4000)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1 := by decide +kernel
theorem wf1 : ∀ q ∈ chw, (∀ w ∈ [(0x7B4610000180, 0x18), (0x7B4610000400, 8), (0x7B4610000C10, 0x20)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1) ∧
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
  · have := wf0 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at this
    unfold hByte at t; omega
  · have := wf1 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at this
    unfold hByte at g; unfold hRbx at nr
    omega

/-- What can be reached, whatever the program knows of the registers and the stack. -/
def lg : List Nat := ll ++ [0x1234, 0x7FFC736FC0A8, 0x7FFC736FD000, 0x2010000000]
theorem lgc {w : UInt64} (h : w.toNat ∈ lg) (q : w &&& 15 = 1) : w = 0x2000001001 := by
  have q := congrArg UInt64.toNat q; rw [low4] at q
  exact UInt64.toNat_inj.mp ((by decide : ∀ n ∈ lg, n % 16 = 1 → n = 0x2000001001) _ h q)
theorem lgo {w : UInt64} (h : w.toNat ∈ lg) (q : w &&& 15 = 9) : w = 0x2000001019 ∨ w = 0x2000001039 := by
  have q := congrArg UInt64.toNat q; rw [low4] at q
  exact ((by decide : ∀ n ∈ lg, n % 16 = 9 → n = 0x2000001019 ∨ n = 0x2000001039) _ h q).imp UInt64.toNat_inj.mp UInt64.toNat_inj.mp
theorem lsub {n : Nat} (h : n ∈ ll) : n ∈ lg := List.mem_append_left _ h

theorem rg_ (p : Nat) : (mc.reg p).toNat ∈ lg := by
  show (if p = 0 then _ else _ : UInt64).toNat ∈ lg
  repeat' split
  all_goals decide
theorem st_ {a : UInt64} (h1 : a.toNat % 8 = 0) (h2 : 0x7FFC736FC0A8 ≤ a.toNat) (h3 : a.toNat + 7 < 0x7FFC736FC0B8) : (read64 Mb a).toNat ∈ lg := by
  have : a.toNat = 0x7FFC736FC0A8 ∨ a.toNat = 0x7FFC736FC0B0 := by omega
  rcases this with e | e
  · rw [show a = 0x7FFC736FC0A8 from UInt64.toNat_inj.mp e]; decide +kernel
  · rw [show a = 0x7FFC736FC0B0 from UInt64.toNat_inj.mp e]; decide +kernel

theorem live2 {r : Roots} {M' : Nat → UInt8} {b : Bases} (hE : EvOk Yg.O (Yg.stk false) (.gc r M' b) (.gc mc)) {w : UInt64} (h : Live Hh r M' w) : w.toNat ∈ lg := by
  obtain ⟨e1, e2, -, -, e5⟩ := hE
  have rd : ∀ a : UInt64, (∀ k : Nat, k < 8 → Yg.O (a + k.toUInt64)) → a.toNat + 8 < 2 ^ 63 → (∀ p ∈ wb, a.toNat + 8 ≤ p.1 ∨ p.1 + 8 ≤ a.toNat) → readZ M' a 8 = readZ M a 8 := fun a h l w => by
    rw [readZ_8, readZ_8]; refine read64_agree fun k hk => (e2 _ (h k hk)).symm.trans (mb fun p hp => ?_).symm
    have := an (a := a.toNat) (i := k) (by omega); rw [UInt64.ofNat_toNat] at this
    have := w p hp; omega
  have wh : ∀ p ∈ wb, p.1 + 8 ≤ 0x2000001000 ∨ 0x2000002008 ≤ p.1 := by decide
  have hp : ∀ a : UInt64, 0x2000001000 ≤ a.toNat → a.toNat < 0x2000002000 → readZ M' a 8 = readZ M a 8 := fun a h1 h2 => rd a (fun k hk => yo (.inr (.inr (by
    have := an (a := a.toNat) (i := k) (by omega); rw [UInt64.ofNat_toNat] at this; omega)))) (by omega) fun p hp => by have := wh p hp; omega
  induction h with
  | reg h => rw [← e1 _ _ h]; exact rg_ _
  | stk h =>
    obtain ⟨a, a1, a2, a3, rfl⟩ := e5 _ h
    have := toNat_lt64 a
    have e : (a + 7).toNat = a.toNat + 7 := by rw [UInt64.toNat_add]; show (_ + 7) % 2 ^ 64 = _; omega
    refine st_ a1 a2 ?_
    have a3 : _ ∧ (a + 7).toNat < 0x7FFC736FC0B8 := a3
    omega
  | root h =>
    rcases rt3 h with e | e | e <;> rw [e, rd _ (fun k hk => yo (by
      have := an (a := 0x10000080) (i := k) (by omega); have := an (a := 0x10000FA0) (i := k) (by omega); have := an (a := 0x10000FB0) (i := k) (by omega)
      simp only [UInt64.reduceOfNat] at *; omega)) (by decide) (by decide)]
    · rw [v1]; decide
    · rw [v2]; decide
    · rw [v3]; decide
  | car _ q ih => rw [lgc ih q.1, hp _ (by decide) (by decide)]; exact lsub (by decide +kernel)
  | cdr _ q ih => rw [lgc ih q.1, hp _ (by decide) (by decide)]; exact lsub (by decide +kernel)
  | el _ q b hi ih =>
    rcases lgo ih q.1 with e | e <;> rw [e] at b hi ⊢
    · rw [hp _ (by decide) (by decide), show (readZ M (0x2000001019 - 9) 8).toNat / 256 = 2 by decide +kernel] at hi
      rename_i i _
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rw [hp _ (by decide) (by decide)] <;> exact lsub (by decide +kernel)
    · rw [hp _ (by decide) (by decide)] at b
      exact absurd b (by unfold boxed; decide +kernel)

theorem call : Called C Yg false Hh Chh mc where
  ok := yok
  h _ := Iff.rfl
  ho y h := yo (by have := hho h; omega)
  lo := lo5
  fr := by decide +kernel
  np p h := by
    have := rg_ p
    have k : (mc.reg p).toNat = 0x7FFC736FC0A8 ∨ (mc.reg p).toNat = 0x2010000000 ∨ (mc.reg p).toNat = 0 := by
      rcases h with rfl | rfl | rfl | h
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inl rfl)
      · refine .inr (.inr ?_)
        show (if p = 0 then _ else if p = 4 then _ else if p = 5 then _ else if p = 11 then _ else if p = 12 then _ else if p = 14 then _ else 0 : UInt64).toNat = 0
        iterate 6 rw [ite_eq_right (by omega)]
        rfl
    exact ⟨fun q => by have q := congrArg UInt64.toNat q.1; rw [low4] at q; simp only [UInt64.reduceToNat] at q; omega,
      fun q => by have q := congrArg UInt64.toNat q.1; rw [low4] at q; simp only [UInt64.reduceToNat] at q; omega⟩
  ra w h := by
    have h : 0x1000000 ≤ w.toNat ∧ w.toNat < 0x2000000 := h.elim id fun h => by rw [h]; decide
    have := UInt64.toNat_sub_of_le w 1 (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))
    have := UInt64.toNat_sub_of_le w 9 (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))
    exact ⟨fun q => by have := hho q.2; omega, fun q => by have := hho q.2; omega⟩
  st j w h q := by have := hho q; rcases stk_ h with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  own c c1 c2 c3 := by
    have c2 : 0x7FFC736FC0A8 ≤ c := c2
    have c3 : c < 0x7FFC736FC0B8 := c3
    refine .inl (.inl ⟨(c - 0x7FFC736FC040) / 8, ?_, ?_⟩)
    · show c = 0x7FFC736FC040 + _; omega
    · exact Nat.lt_of_lt_of_eq c3 (by decide +kernel : 0x7FFC736FC0B8 = (C0.r (C0.r (bp + 18446744073709551568) + 120)).toNat)
  par j hj s h c c1 c2 c3 := by
    cases j
    · exact absurd rfl hj
    · have h : some 0x7B4655E00000 = some s := h
      cases h
      have c3 : c < 0x7B4655E00010 := c3
      rcases (by omega : c = 0x7B4655E00000 ∨ c = 0x7B4655E00008) with rfl | rfl <;> exact root _ (by decide)
  rts b hb := ⟨.inl (.inr (.inl (rs_ hb).2)), .inl (rs_ hb).1⟩
  win y h := win_q h
  rest y ho _ _ hc := by
    have st : ¬ (0x7FFC736FB000 ≤ y.toNat ∧ y.toNat < 0x7FFC736FC0B8) := fun h => ho (.inr ⟨false, .inl h⟩)
    have no : ∀ q ∈ chw, ¬ (q.1 ≤ y.toNat ∧ y.toNat < q.1 + q.2) := fun q h h' => hc ⟨q, h, h'⟩
    exact ⟨quiet no (by omega), unw no (by omega)⟩
  ptr r M' b hE w h := by
    have h := live2 hE h
    refine ⟨fun q => ?_, fun q => ?_⟩
    · rw [lgc h q.1]; exact i1
    · rcases lgo h q.1 with e | e <;> rw [e]
      · exact i2
      · exact i3
  big := by decide

/-- **The collector, called at `mc`, comes back with the machine `mc.swept a`, and `a` is as the coroutine theorems ask.** -/
theorem swept : Reaches C.code C.base (fun m' => ∃ a, Yg.Coll false mc a ∧ m' = mc.swept a m') (called mc) :=
  called_swept all fin_ cod codS entT rfl cpx.tab stk ent call fun _ _ _ _ _ h _ => ⟨_, ⟨h.fix, h.tag, h.slot, h.inj, h.root, h.rest, h.free, h.al, h.room, h.top, h.lo, h.hi⟩⟩

/-- There is something the program may know: R11, a word of its stack. -/
theorem known : EvOk Yg.O (Yg.stk false) (.gc rr Mb ⟨0, 0⟩) (.gc mc) :=
  ⟨fun p w h => by
    rw [reg_ h]
    have h : (if p = 11 then some 0x2000001001 else none) = some w := h
    split at h
    · rename_i e; rw [e]; rfl
    · exact absurd h nofun, fun _ _ => rfl, rfl, by show 0x7FFC736FB000 ≤ (0x7FFC736FC0A8 : UInt64).toNat ∧ (0x7FFC736FC0A8 : UInt64).toNat < 0x7FFC736FC0B8; decide,
    fun w h => ⟨0x7FFC736FC0A8, by decide, by show (0x7FFC736FC0A8 : UInt64).toNat ≤ _; decide, by show 0x7FFC736FB000 ≤ (0x7FFC736FC0A8 + 7 : UInt64).toNat ∧ (0x7FFC736FC0A8 + 7 : UInt64).toNat < 0x7FFC736FC0B8; decide, by
      have h : w = 0x2000001019 := h
      rw [h]; decide +kernel⟩⟩
end Mvmproof.Gcp.Ex3
