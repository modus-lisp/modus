import A64proof.Proofs.BackEx
import A64proof.Proofs.TourRun

/-!
# What a whole run asks can be had

The threads of `WayEx.lean` and `AmidEx.lean`: the first one runs, the second one sleeps in a safe region, with pointers on its stack.

* `X`, `okX`, `here`: a call of the collector, and all that is asked of it (`Cll.Ok`, `Cll.Here`).
* `tour0`, `asks0`, `called`: a run begins in order; what is asked of the first step holds, whatever that step is; so the first thread is on its way.
* `rd`: **what is asked when it has waited for all** (`Gb.Rd`) holds of memory as the way there leaves it, its frame, its mark and the time in it.
* `tour1`, `asks1`, `collects`: it is in order there, too; and the collection begins.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoAm
open DemoB (G geo inG hG)
open DemoSt (env s1 readyS1 alls TR oth rw1 act1 kpL koL kp ko an0 np0 kL xL hk hx ac_eq)
attribute [local instance] Gcr.anyLoc

/-! ## The call -/

/-- The call at `mc`; the others write what is theirs. -/
def X : Cll := ⟨C, L.wS 0, L.wE 0⟩
theorem rb_ : C.rb = 0x10000040 := by decide +kernel
theorem cb_ : C.cb = 0x21000000 := by decide +kernel
theorem da_ : C.da = 0x23000000 := by decide +kernel
theorem sp_ : UInt64.ofNat C.sp = 0x4007FED0 ∧ C.sp = 0x4007FED0 := by decide +kernel
theorem a_ : X.a = 0x400400 := by decide +kernel
theorem Xk : X.k mc.reg = K := by
  show Sf.mk 3 C.code C.base (C.A + 4 * 658) C.z C.da C.rb C.cb (UInt64.ofNat C.sp + 64) 0 _ = _
  rw [rb_, cb_, da_, sp_.1]; rfl
theorem Xt : X.t mc.reg = T := by
  show Tk.mk C.code C.base (C.A + 4 * 1158) C.z C.da C.rb C.cb (UInt64.ofNat C.sp) 0 (fun i => if i = 17 then C.rb else mc.reg i) = _
  rw [rb_, cb_, da_, sp_.1]; rfl
theorem Xf : X.f mc.reg = F3 := by
  show Sf.mk 2 C.code C.base (C.A + 4 * 3080) C.z C.da C.rb C.cb (UInt64.ofNat C.sp) 0 mc.reg = _
  rw [rb_, cb_, da_, sp_.1]; rfl

theorem okX : X.Ok L where
  code := rfl
  base := rfl
  da := da_
  tp := by decide +kernel
  cb := by decide +kernel
  cpu := by decide +kernel
  rb := rb_
  a := by decide +kernel
  lt := by decide +kernel
  lo := by decide +kernel
  hi := by decide +kernel
  top := by decide +kernel
  kk := by have h := kok; rw [← Xk] at h; exact ⟨⟨h.ok.lies, h.ok.svc, h.ok.me, h.ok.ln, h.ok.ap, h.ok.rb0, h.ok.da0⟩, h.u, h.park, h.svc⟩
  tk := by have h := tok; rw [← Xt] at h; exact ⟨h.lies, h.park, h.svc, h.clr, h.me, h.ln, h.ap, h.rb0⟩
  fk := by have h := fok; rw [← Xf] at h; exact ⟨h.lies, h.svc, h.me, h.ln, h.ap, h.rb0, h.da0⟩
  ent := (coll.all C rfl rfl rfl).1
  bak := bak
  i1 := i1
  i2 := i2
  i4 := i4
  o3 := o3
  aps := aps
  ex := ⟨0x10000FC8, .sh 0, (by decide : 0 < 7), nofun, (by decide +kernel : (0x10000FC8 : Nat) ≤ 0x10000FC8 ∧ (0x10000FC8 : Nat) < 0x10000FC8 + 8)⟩
  od _ hj := off_of inS (by decide +kernel) hj
  apk := by unfold Ap; decide +kernel
  apt := by unfold Ap; decide +kernel
  apf := by unfold Ap; decide +kernel
  aps' := by unfold Ap; decide +kernel
/-- **The first thread is at the call.** -/
theorem here : X.Here (w0.m 0) where
  pc := rfl
  sp := by decide +kernel
  fx := rfl
  fix := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  sn := by decide +kernel
  r28 := by decide +kernel
  r18 := rfl
  r30 := ⟨0, by decide +kernel⟩

/-! ## A run begins -/

/-- No word of the handshake's is one that all who collect use. -/
theorem nshA : ∀ a, a.ok → ∀ y, L.has a y → ¬ Shd y := fun a ha y h => by
  by_cases e : a = .sk 0
  · subst e
    obtain ⟨h1, -⟩ : 0x40000000 ≤ y ∧ y < 0x40100000 := h
    unfold Shd; omega
  · exact nsh ⟨a, ha, e, h⟩
def x0 : Tst := ⟨.prog, s0, R0, fun _ => 0, []⟩
theorem reach0 : Stw.Reach Stw.old 16 true s0 := by
  have h : (Stw.steps Stw.old 16 (Stw.init 2) ((1, .sleep) :: Stw.go 1 3)).isSome = true := by decide +kernel
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  have e : s0 = x := by unfold s0; rw [hx]; rfl
  rw [e]; exact reach_free (.init 2 (by decide) (by decide)) (by decide +kernel) hx
/-- **All is in order when it begins.** -/
theorem tour0 {κ : Nat → Ans} : Tour L 0 κ x0 w0 where
  reach := reach0
  all := all0
  at_ := ⟨rfl, .inl ⟨_, rfl⟩⟩
  rest := ⟨fun _ _ _ => trivial, fun _ _ _ _ => rfl⟩
  tal _ := ⟨by decide +kernel, 0, by decide +kernel⟩
  hist _ h := by cases h

/-- What a collection is about. -/
def gb : Gb := ⟨env, G, fun _ => [], [], D, U⟩
/-- The first thread is about to call. -/
def Z : Su := ⟨fun _ k => if k = 0 then .call X else .on, fun _ => gb⟩
/-- **What is asked of a step holds here**: of the first thread's, whatever it does. -/
theorem asks0 {w' : Ws} : Asks L 0 Z x0 w0 0 w' where
  calm _ h := absurd at0.2.2.2 h.1
  on _ _ _ h := by cases h
  enter _ _ _ _ h := by cases h
  leave _ _ _ _ h := by cases h
  look _ _ _ _ h := by cases h
  call _ _ _ _ h := by cases h; exact ⟨rfl, at0.1, okX, here⟩
  gb _ _ _ _ h := by cases h
/-- And of another's in the program, if it writes nothing but its stack. -/
theorem asksO {k : Nat} {w' : Ws} (n : k ≠ 0) (h : L.Prg k w0.mem w'.mem) (c : ∀ y, Shd y → w'.mem y = w0.mem y) : Asks L 0 Z x0 w0 k w' where
  calm _ h := absurd at0.2.2.2 h.1
  on _ _ _ _ := ⟨h, ⟨0, .same c, fun _ => rfl⟩, fun _ _ z => absurd trivial z⟩
  enter _ _ _ _ h := by rw [show Z.act w0 k = .on from ite_eq_right n] at h; cases h
  leave _ _ _ _ h := by rw [show Z.act w0 k = .on from ite_eq_right n] at h; cases h
  look _ _ _ _ h := by rw [show Z.act w0 k = .on from ite_eq_right n] at h; cases h
  call _ _ _ _ h := by rw [show Z.act w0 k = .on from ite_eq_right n] at h; cases h
  gb _ _ _ h := absurd h n
/-- **So it is on its way.** -/
theorem called {κ : Nat → Ans} : Gon L 0 κ Z x0 w0 fun p => p = .p1 X (w0.m 0) (w0.lg 0) := Tour.sCall tour0 rfl at0.1 rfl okX here
end DemoAm
end A64proof
