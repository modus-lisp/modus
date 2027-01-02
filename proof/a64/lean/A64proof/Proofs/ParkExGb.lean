import A64proof.Proofs.ParkExReady
import A64proof.Proofs.ParkExCall
import A64proof.Proofs.AmongCollE
import A64proof.Proofs.GoesOn

/-!
# A whole run in which another thread's cons moves, 6: the first thread's collection

* `X0`, `okX0`: its call; `koX`: on its way to the flag and back it writes nothing but what the second thread leaves it to write.
* `gb`, `rd`: **what is asked where it has waited for all** (`Gb.Rd`), the second thread being in `park`; `atW`, `since`: and that is a call of the collector.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoWt
open DemoAm (farw off_of byt UR wU inU lowU hiU far)
open DemoB (G geo inG hG)
open DemoSt (env s1)
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] c a

/-! ## The call -/

abbrev Cw : Rcx := { DemoAm.C with code := code }
/-- Every byte but those that the second thread and its waits leave to others. -/
def E0 (y : Nat) : Prop := L.wE 0 y ∨ ¬ D1 y
/-- The limit in the second thread's CPU's block: its poll keeps there what it had, when it finds the flag up. -/
def Lmt (y : Nat) : Prop := 0x26001038 ≤ y ∧ y < 0x26001040
/-- What others may write: the handshake's words that are theirs, their stacks, and that. -/
def D0 (y : Nat) : Prop := L.wS 0 y ∨ Lmt y
def X0 : Cll := ⟨Cw, D0, E0⟩
/-- `DS1`, reckoned. -/
def DSl : List (Nat × Nat) := [
  (0x10000060, 0x10000080), (0x10005628, 0x10005630), (0x10000FC8, 0x10000FD0), (0x230130C0, 0x230130C8), (0x230130C8, 0x230130D0), (0x230130D0, 0x230130D8),
  (0x230130D8, 0x230130E0), (0x230130E0, 0x230130E8), (0x230130E8, 0x230130F0), (0x26001030, 0x26001038), (0x10000070, 0x10000078), (0x23013168, 0x23013170),
  (0x10005010, 0x10005018), (0x23013170, 0x23013178), (0x40000000, 0x40100000), (0x26002030, 0x26002038), (0x23013268, 0x23013270), (0x10405010, 0x10405018),
  (0x23013270, 0x23013278), (0x27020000, 0x27028000), (0x26003030, 0x26003038), (0x230132E8, 0x230132F0), (0x10605010, 0x10605018), (0x230132F0, 0x230132F8),
  (0x27030000, 0x27038000), (0x26004030, 0x26004038), (0x23013368, 0x23013370), (0x10805010, 0x10805018), (0x23013370, 0x23013378), (0x27040000, 0x27048000),
  (0x26005030, 0x26005038), (0x230133E8, 0x230133F0), (0x10A05010, 0x10A05018), (0x230133F0, 0x230133F8), (0x27050000, 0x27058000), (0x26006030, 0x26006038),
  (0x23013468, 0x23013470), (0x10C05010, 0x10C05018), (0x23013470, 0x23013478), (0x27060000, 0x27068000), (0x26007030, 0x26007038), (0x230134E8, 0x230134F0),
  (0x10E05010, 0x10E05018), (0x230134F0, 0x230134F8), (0x27070000, 0x27078000), (0x26008030, 0x26008038), (0x23013568, 0x23013570), (0x11005010, 0x11005018),
  (0x23013570, 0x23013578), (0x27080000, 0x27088000), (0x26009030, 0x26009038), (0x230135E8, 0x230135F0), (0x11205010, 0x11205018), (0x230135F0, 0x230135F8),
  (0x27090000, 0x27098000), (0x2600A030, 0x2600A038), (0x23013668, 0x23013670), (0x11405010, 0x11405018), (0x23013670, 0x23013678), (0x270A0000, 0x270A8000),
  (0x2600B030, 0x2600B038), (0x230136E8, 0x230136F0), (0x11605010, 0x11605018), (0x230136F0, 0x230136F8), (0x270B0000, 0x270B8000), (0x2600C030, 0x2600C038),
  (0x23013768, 0x23013770), (0x11805010, 0x11805018), (0x23013770, 0x23013778), (0x270C0000, 0x270C8000), (0x2600D030, 0x2600D038), (0x230137E8, 0x230137F0),
  (0x11A05010, 0x11A05018), (0x230137F0, 0x230137F8), (0x270D0000, 0x270D8000), (0x2600E030, 0x2600E038), (0x23013868, 0x23013870), (0x11C05010, 0x11C05018),
  (0x23013870, 0x23013878), (0x270E0000, 0x270E8000), (0x2600F030, 0x2600F038), (0x230138E8, 0x230138F0), (0x11E05010, 0x11E05018), (0x230138F0, 0x230138F8),
  (0x270F0000, 0x270F8000), (0x10000EE0, 0x10000EF0), (0x1000FF00, 0x1000FF30)]
theorem dsl : DSl = DS1 := by decide +kernel
/-- The word is in one of the places of `D1`. -/
def inn (a : UInt64) : Bool := DSl.any fun r => decide (r.1 ≤ a.toNat ∧ a.toNat + 8 ≤ r.2)
theorem innD {a : UInt64} (h : inn a = true) {y : Nat} (b : Bw a y) : D1 y := by
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  have h := of_decide_eq_true h
  exact ⟨r, dsl ▸ hr, by unfold Bw at b; omega⟩
theorem innD' {a : UInt64} (h : inn a = true) (l : a.toNat + 8 ≤ 2 ^ 64) {j : Nat} (hj : j < 8) : D1 (a + j.toUInt64).toNat := innD h (Bw.of l hj)
theorem spw : Cw.sp = 0x4007FED0 := DemoAm.sp_.2
theorem Aw : Cw.A = 0x400404 := DemoCo.spC.2.1
theorem locw : Cw.Loc := ⟨DemoAm.okX.i1.loc.tp, DemoAm.okX.i1.loc.ap⟩
/-- The frame is on the first thread's stack. -/
theorem fr0 {i : Nat} (hi : i < 29) {j : Nat} (hj : j < 8) : D1 (Cw.ea i + j.toUInt64).toNat := by
  have e := ea_fr' (C := Cw) (by rw [spw]; decide) hi
  rw [spw] at e
  have q : 16 ≤ (if i = 28 then 16 else if i < 18 then 64 + 8 * i else 72 + 8 * i) ∧ (if i = 28 then 16 else if i < 18 then 64 + 8 * i else 72 + 8 * i) < 300 := by split <;> first | omega | (split <;> omega)
  have s := an (a := (Cw.ea i).toNat) (i := j) (by omega)
  rw [UInt64.ofNat_toNat] at s
  exact ⟨(0x40000000, 0x40100000), dsl ▸ (by decide), by rw [s]; show 0x40000000 ≤ _ ∧ _ < 0x40100000; omega⟩
theorem un0 : ∀ i, i < 28 → ∀ j : Nat, j < 8 → ¬ E0 (Cw.ea i + j.toUInt64).toNat := fun i hi j hj q => q.elim (DemoAm.okX.i1.un i hi j hj) fun n => n (fr0 (by omega) hj)

theorem no_l {a : UInt64} (h : farw [(0x26001038, 0x26001040)] a = true) {j : Nat} (hj : j < 8) (n : ¬ L.wS 0 (a + j.toUInt64).toNat) : ¬ D0 (a + j.toUInt64).toNat :=
  fun q => q.elim n (off_of (P := Lmt) (l := [(0x26001038, 0x26001040)]) (fun h => ⟨_, List.mem_cons_self, h⟩) h hj)
theorem eaL : ∀ i, i < 28 → farw [(0x26001038, 0x26001040)] (Cw.ea i) = true := by decide +kernel
theorem i2L : ∀ i, i < 9 → farw [(0x26001038, 0x26001040)] (Cw.i2 i) = true := by decide +kernel
theorem od0 : ∀ i, i < 28 → ∀ j : Nat, j < 8 → ¬ D0 (Cw.ea i + j.toUInt64).toNat := fun i hi _ hj => no_l (eaL i hi) hj (DemoAm.okX.i1.od i hi _ hj)

/-- The pieces, reckoned. -/
def Kl : Sf := ⟨3, code, 0x400000, 0x400404 + 4 * 658, (0, DemoAm.mc.q), 0x23000000, 0x10000040, 0x21000000, 0x4007FF10, 0, fun _ => 0⟩
def Tl : Tk := ⟨code, 0x400000, 0x400404 + 4 * 1158, (0, DemoAm.mc.q), 0x23000000, 0x10000040, 0x21000000, 0x4007FED0, 0, fun i => if i = 17 then 0x10000040 else 0⟩
def Fl : Sf := ⟨2, code, 0x400000, 0x400404 + 4 * 3080, (0, DemoAm.mc.q), 0x23000000, 0x10000040, 0x21000000, 0x4007FED0, 0, fun _ => 0⟩
theorem ek : X0.k (fun _ => 0) = Kl := by
  show Sf.mk 3 code 0x400000 (DemoAm.C.A + 4 * 658) DemoAm.C.z DemoAm.C.da DemoAm.C.rb DemoAm.C.cb (UInt64.ofNat DemoAm.C.sp + 64) 0 (fun i => if i = 13 then 0 else 0) = _
  rw [DemoAm.rb_, DemoAm.cb_, DemoAm.da_, DemoAm.sp_.1, show (fun i : Nat => if i = 13 then (0 : UInt64) else 0) = fun _ => 0 from funext fun i => by split <;> rfl]; rfl
theorem et : X0.t (fun _ => 0) = Tl := by
  show Tk.mk code 0x400000 (DemoAm.C.A + 4 * 1158) DemoAm.C.z DemoAm.C.da DemoAm.C.rb DemoAm.C.cb (UInt64.ofNat DemoAm.C.sp) 0 (fun i => if i = 17 then DemoAm.C.rb else 0) = _
  rw [DemoAm.rb_, DemoAm.cb_, DemoAm.da_, DemoAm.sp_.1]; rfl
theorem ef : X0.f (fun _ => 0) = Fl := by
  show Sf.mk 2 code 0x400000 (DemoAm.C.A + 4 * 3080) DemoAm.C.z DemoAm.C.da DemoAm.C.rb DemoAm.C.cb (UInt64.ofNat DemoAm.C.sp) 0 (fun _ => 0) = _
  rw [DemoAm.rb_, DemoAm.cb_, DemoAm.da_, DemoAm.sp_.1]; rfl
/-- From the collector's first word on a step is where it was. -/
theorem fe {p : Nat} (q : 0x400400 ≤ p) : fetch code 0x400000 p = fetch DemoAm.code 0x400000 p := by unfold fetch; rw [same (by omega)]
theorem mvL {p : Nat} {T : List I} (q : 0x400400 ≤ p) (h : Lies DemoAm.code 0x400000 p T) : Lies code 0x400000 p T := ⟨h.top, fun j i h1 h2 => by rw [fe (by omega)]; exact h.at_ j i h1 h2⟩
theorem k0 : Kl.Cok := by
  have h := DemoAm.kok
  exact ⟨⟨mvL (by decide) h.ok.lies, fun j hj k => (fe (show 0x400400 ≤ 0x400404 + 4 * 658 + 4 * j by omega)).trans (h.ok.svc j hj k), h.ok.me, h.ok.ln, h.ok.ap, h.ok.rb0, h.ok.da0⟩, rfl, mvL (by decide) h.park, fun j hj => (fe (show 0x400400 ≤ 0x400404 + 4 * 658 + 2000 + 4 * j by omega)).trans (h.svc j hj)⟩
theorem t0 : Tl.Ok := by
  have h := DemoAm.tok
  exact ⟨mvL (by decide) h.lies, mvL (by decide) h.park, fun j hj => (fe (show 0x400400 ≤ 0x400404 + 4 * 1158 + 4 * j by omega)).trans (h.svc j hj), (fe (by decide)).trans h.clr, h.me, h.ln, h.ap, h.rb0⟩
theorem f0 : Fl.Ok := by
  have h := DemoAm.fok
  exact ⟨mvL (by decide) h.lies, fun j hj k => (fe (show 0x400400 ≤ 0x400404 + 4 * 3080 + 4 * j by omega)).trans (h.svc j hj k), h.me, h.ln, h.ap, h.rb0, h.da0⟩
theorem bak0 : Cw.BakC := ⟨⟨by show RtAx code 0x400000 (Cw.A + 4 * 1376) _ _; rw [Aw]; exact bak.w.toRtAx, bak.w.nx⟩, (coll.all Cw rfl rfl rfl).2.2.1.f⟩
theorem i2w : ∀ i, i < 2 → inn (Cw.i2 i) = true := by decide +kernel
theorem okX0 : X0.Ok L where
  code := rfl
  base := rfl
  da := DemoAm.okX.da
  tp := DemoAm.okX.tp
  cb := DemoAm.okX.cb
  cpu := DemoAm.okX.cpu
  rb := DemoAm.okX.rb
  a := DemoAm.okX.a
  lt := DemoAm.okX.lt
  lo := DemoAm.okX.lo
  hi := DemoAm.okX.hi
  top := DemoAm.okX.top
  kk := ek ▸ k0
  tk := et ▸ t0
  fk := ef ▸ f0
  ent := (coll.all Cw rfl rfl rfl).1
  bak := bak0
  i1 := ⟨locw, od0, un0, DemoAm.okX.i1.ap⟩
  i2 := by
    have h := DemoAm.okX.i2
    exact @Rcx.I2.mk ⟨D0, E0, True⟩ Cw (@Rcx.I2.ln ⟨DemoAm.X.D, DemoAm.X.E, True⟩ DemoAm.C h) (@Rcx.I2.ap ⟨DemoAm.X.D, DemoAm.X.E, True⟩ DemoAm.C h) (fun i hi j hj => no_l (i2L i hi) hj (@Rcx.I2.od ⟨DemoAm.X.D, DemoAm.X.E, True⟩ DemoAm.C h i hi j hj))
      (fun i hi j hj q => q.elim (@Rcx.I2.un ⟨DemoAm.X.D, DemoAm.X.E, True⟩ DemoAm.C h i hi j hj) fun n => n (innD' (i2w i hi) (@Rcx.I2.ln ⟨DemoAm.X.D, DemoAm.X.E, True⟩ DemoAm.C h i (Nat.lt_trans hi (by decide))) hj))
      fun _ q => .inl (.inr q)
  i4 := by
    have h := DemoAm.okX.i4
    exact @Rcx.I4.mk ⟨D0, E0, True⟩ Cw locw od0 (un0 16 (by decide)) (fun j hj => no_l (by decide +kernel) hj (@Rcx.I4.ol ⟨DemoAm.X.D, DemoAm.X.E, True⟩ DemoAm.C h j hj)) (@Rcx.I4.ap ⟨DemoAm.X.D, DemoAm.X.E, True⟩ DemoAm.C h)
  o3 := by
    have h := DemoAm.okX.o3
    exact @Rcx.O3.mk ⟨D0, E0, True⟩ Cw locw (coll.all Cw rfl rfl rfl).2.2.1.f od0 fun _ q => .inl (.inr q)
  aps := ⟨fun a ha n y h => ⟨(DemoAm.okX.aps.s a ha n y h).1.imp .inl .inl, (DemoAm.okX.aps.s a ha n y h).2⟩, fun j hj n p a np ha w y h => .inl (DemoAm.okX.aps.d j hj n p a np ha w y h), fun _ q => .inl (.inr q)⟩
  ex := DemoAm.okX.ex.imp fun _ => .inl
  od := fun j hj => no_l (by decide +kernel) hj (DemoAm.okX.od j hj)
  apk := DemoAm.okX.apk
  apt := DemoAm.okX.apt
  apf := DemoAm.okX.apf
  aps' := DemoAm.okX.aps'
/-- **What is not the others' to write, the second thread being the one, the first leaves alone** on its way to the flag and back. -/
theorem koX {y : Nat} (n : ¬ D1 y) : X0.Ko y where
  e := .inr (.inr n)
  s h := n (wSD (.inr h))
  k i hi w ne b := n (innD ((by decide +kernel : ∀ i, i < 26 → (i < 8 ∨ 14 ≤ i) → i ≠ 16 → inn (Kl.w i) = true) i hi w ne) (ek ▸ b))
  t i hi w b := n (innD ((by decide +kernel : ∀ i, i < 25 → (i < 10 ∨ 15 ≤ i) → inn (Tl.w i) = true) i hi w) (et ▸ b))
  f i hi w b := n (innD ((by decide +kernel : ∀ i, i < 26 → (i < 8 ∨ 14 ≤ i) → inn (Fl.w i) = true) i hi w) (ef ▸ b))
theorem ca0 : ∀ i ∈ gvW, Ap 0x10000EE0 ((X0.f fun _ => 0).w i) := by rw [ef]; unfold Ap; decide +kernel
end DemoWt
end A64proof
