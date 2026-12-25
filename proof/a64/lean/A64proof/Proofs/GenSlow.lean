import A64proof.Proofs.GenAdd

/-!
# A checked sum that overflows

`add_slow`: where a program adds two fixnums and the sum is none, it goes on with a new bignum in Vd, the sum.
-/
namespace A64proof
open Mvmproof
namespace Sym

variable {V : Env} {P : Prog} {B : Act} {K : Nat → Bool}

theorem Room.of_regs {s s' : S} (h : Room V s) (e17 : s'.reg 17 = s.reg 17) (e18 : s'.reg 18 = s.reg 18) (e19 : s'.reg 19 = s.reg 19) : Room V s' :=
  ⟨e17 ▸ h.heap, e17 ▸ h.al, e17 ▸ h.own, by rw [e17, e18]; exact h.room, e18 ▸ h.low, e17 ▸ h.notT, e19 ▸ h.nil, h.cnt, h.mv, e17 ▸ h.sepC, e17 ▸ h.sepM⟩

/-- `add-checked Vd Va Vb` where the sum of the fixnums at Va and Vb is no fixnum: the function goes on as if the instruction had put a bignum in Vd, `r` being what
`GENERIC-ADD` left. -/
theorem add_slow {f pc z : Nat} {Fn : Fn} {d a b : Nat} {off : Int} (hT : Has P addT) (hg : P.gen .add = some 2972) (hf : P.fn f = some Fn)
    (hi : Fn.body[pc]? = some (.x (.chk false d a b off))) (ho : (XOp.chk false d a b off).ok) (htp : tpOf V B.w = V.fs) (hd : d ≠ 17 ∧ d ≠ 18 ∧ d ≠ 19)
    (ka : K a = false) (kb : K b = false) (h17 : K 17 = false) (h18 : K 18 = false) (h19 : K 19 = false) (hr : Room V B.s)
    (hz : 112 + localsOf Fn.n + 16 * (2 + B.stack.length) + addZ ≤ z)
    (ha : isFix (B.s.reg a)) (hb : isFix (B.s.reg b)) (hv : addOv (B.s.reg a) (B.s.reg b) = true) :
    ∃ B' K', (∀ R, Runs V P f (pc + 1) z B' K' R → Runs V P f pc z B K R) ∧ K' d = false ∧ K' 17 = false ∧ K' 18 = false ∧ K' 19 = false ∧
      B'.s.reg d = B.s.reg 17 + 9 ∧ IsBig B'.s.mem (B'.s.reg d) (untag (B.s.reg a) + untag (B.s.reg b)) ∧
      (∀ v, v ≤ 16 → v ≠ d → v ≠ other d → K' v = K v ∧ B'.s.reg v = B.s.reg v) ∧
      B'.s.reg 17 = B.s.reg 17 + 32 ∧ B'.s.reg 18 = B.s.reg 18 ∧ B'.s.reg 19 = B.s.reg 19 ∧
      B'.stack = B.stack ∧ B'.slot = B.slot ∧ B'.hd = B.hd ∧ B'.hd0 = B.hd0 ∧ B'.w = B.w ∧
      ∀ x : UInt64, Room.Else V B.s x → B'.s.mem x.toNat = B.s.mem x.toNat := by
  have hz' : addZ ≤ down Fn.n (2 + B.stack.length) z := by unfold down; omega
  have h := generic_add (V := V) (P := P) (B := (genU V B a b).goIn (none :: none :: B.stack)) (K := kIn (kGen K)) (z := down Fn.n (2 + B.stack.length) z)
    hT htp rfl rfl rfl rfl (by simp [kIn, kGen, h17]) (by simp [kIn, kGen, h18]) (by simp [kIn, kGen, h19]) (Room.of_regs hr rfl rfl rfl) hz' ha hb hv
  obtain ⟨t, Kt, h, k16, k17, k18, k19, e16, big, e17, e18, e19, hm⟩ := h
  have e16 : t.reg 16 = B.s.reg 17 + 9 := e16
  have e17 : t.reg 17 = B.s.reg 17 + 32 := e17
  have e18 : t.reg 18 = B.s.reg 18 := e18
  have e19 : t.reg 19 = B.s.reg 19 := e19
  have fit : Fits Fn.n (2 + B.stack.length) z := by unfold Fits; unfold addZ at hz; omega
  have od : 17 ≠ other d ∧ 18 ≠ other d ∧ 19 ≠ other d := by unfold other; refine ⟨?_, ?_, ?_⟩ <;> (repeat' split) <;> omega
  have up : ∀ v, v ≠ d → (gotA B d t B.w).s.reg v = if v ≤ 16 then B.s.reg v else t.reg v := fun v hv => by simp [gotA, upd, hv]
  have kp : ∀ v, v ≠ d → v ≠ other d → kGot K Kt d v = if v ≤ 16 then K v else Kt v := fun v h1 h2 => by simp [kGot, kill, h1, h2]
  have at' : (gotA B d t B.w).s.reg d = t.reg 16 := by simp [gotA, upd]
  refine ⟨gotA B d t B.w, kGot K Kt d, fun R hR => .slow hf (by unfold Fits at fit ⊢; omega) ⟨hi, ⟨.add, rfl, hg⟩, ho, fit, htp, hr.cnt, ka, kb, by
      show ¬ addOv _ _ = false; rw [hv]; decide⟩ h k16 hR, by simp [kGot, kill], ?_, ?_, ?_, by rw [at', e16], ?_, fun v h1 h2 h3 => ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, fun x hx => ?_⟩
  · rw [kp 17 hd.1.symm od.1]; exact k17
  · rw [kp 18 hd.2.1.symm od.2.1]; exact k18
  · rw [kp 19 hd.2.2.symm od.2.2]; exact k19
  · rw [at']; exact big
  · rw [kp v h2 h3, up v h2, if_pos h1, if_pos h1]; exact ⟨rfl, rfl⟩
  · rw [up 17 hd.1.symm]; exact e17
  · rw [up 18 hd.2.1.symm]; exact e18
  · rw [up 19 hd.2.2.symm]; exact e19
  · refine (hm x hx).trans ?_
    show writeN B.s.mem (V.fs + nargsA) 2 4 x.toNat = _
    refine writeN_other _ _ _ _ _ (Nat.le_of_not_lt fun hlt => hx.2.1 _ hlt ?_)
    show x = _ + UInt64.ofNat _
    rw [UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel]

end Sym
end A64proof
