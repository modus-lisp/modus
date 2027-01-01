import A64proof.Proofs.GenSub

/-!
# A checked sum or difference that overflows

`add_slow`, `sub_slow`: where a program adds or subtracts two fixnums and the result is none, it goes on with a new bignum in Vd, the result.
-/
namespace A64proof
open Mvmproof
namespace Sym

variable {V : Env} {P : Prog} {B : Act} {K : Nat → Bool}

theorem Room.of_regs {s s' : S} {n : Nat} (h : Room V s n) (e17 : s'.reg 17 = s.reg 17) (e18 : s'.reg 18 = s.reg 18) (e19 : s'.reg 19 = s.reg 19) : Room V s' n :=
  ⟨e17 ▸ h.heap, e17 ▸ h.al, e17 ▸ h.own, by rw [e17, e18]; exact h.room, e18 ▸ h.low, e17 ▸ h.notT, e19 ▸ h.nil, h.cnt, h.mv, e17 ▸ h.sepC, e17 ▸ h.sepM, fun h => absurd h (by decide)⟩

/-- From instruction `pc` of function `f` the program goes on as if the instruction had put a bignum, `v`, in Vd, made in `n` bytes at VA: every other vreg up to VR but
the other name of Vd is as it was, the stack and the frame too, and of the memory nothing is written but the `n` bytes, the argument count and `w` bytes from the count of values on. -/
def GoesBig (V : Env) (P : Prog) (f pc z d n : Nat) (B : Act) (K : Nat → Bool) (v : Int) (w : Nat := 8) (big : (Nat → UInt8) → UInt64 → Int → Prop := IsBig) : Prop :=
  ∃ B' K', (∀ R, Runs V P f (pc + 1) z B' K' R → Runs V P f pc z B K R) ∧ K' d = false ∧ K' 17 = false ∧ K' 18 = false ∧ K' 19 = false ∧
    B'.s.reg d = B.s.reg 17 + (n - 32).toUInt64 + 9 ∧ big B'.s.mem (B'.s.reg d) v ∧
    (∀ v, v ≤ 16 → v ≠ d → v ≠ other d → K' v = K v ∧ B'.s.reg v = B.s.reg v) ∧
    B'.s.reg 17 = B.s.reg 17 + n.toUInt64 ∧ B'.s.reg 18 = B.s.reg 18 ∧ B'.s.reg 19 = B.s.reg 19 ∧
    B'.stack = B.stack ∧ B'.slot = B.slot ∧ B'.hd = B.hd ∧ B'.hd0 = B.hd0 ∧ B'.w = B.w ∧
    ∀ x : UInt64, Room.Else V B.s n x w → B'.s.mem x.toNat = B.s.mem x.toNat

/-- What the function `g` makes goes to Vd. -/
theorem slow_big {f pc z g n w : Nat} {big : (Nat → UInt8) → UInt64 → Int → Prop} {Fn : Fn} {o : XOp} {d a b : Nat} {v : Int} (hf : P.fn f = some Fn) (hg : GenAt V P Fn pc z B K o g d a b)
    (hd : d ≠ 17 ∧ d ≠ 18 ∧ d ≠ 19)
    (h : Makes V P g (down Fn.n (2 + B.stack.length) z) n ((genU V B a b).goIn (none :: none :: B.stack)) (kIn (kGen K)) v w big) (fit : Fits Fn.n (2 + B.stack.length) z) :
    GoesBig V P f pc z d n B K v w big := by
  obtain ⟨t, Kt, h, k16, k17, k18, k19, e16, hbig, e17, e18, e19, hm⟩ := h
  have e16 : t.reg 16 = B.s.reg 17 + (n - 32).toUInt64 + 9 := e16
  have e17 : t.reg 17 = B.s.reg 17 + n.toUInt64 := e17
  have e18 : t.reg 18 = B.s.reg 18 := e18
  have e19 : t.reg 19 = B.s.reg 19 := e19
  have od : 17 ≠ other d ∧ 18 ≠ other d ∧ 19 ≠ other d := by unfold other; refine ⟨?_, ?_, ?_⟩ <;> (repeat' split) <;> omega
  have up : ∀ v, v ≠ d → (gotA B d t B.w).s.reg v = if v ≤ 16 then B.s.reg v else t.reg v := fun v hv => by simp [gotA, upd, hv]
  have kp : ∀ v, v ≠ d → v ≠ other d → kGot K Kt d v = if v ≤ 16 then K v else Kt v := fun v h1 h2 => by simp [kGot, kill, h1, h2]
  have at' : (gotA B d t B.w).s.reg d = t.reg 16 := by simp [gotA, upd]
  refine ⟨gotA B d t B.w, kGot K Kt d, fun R hR => .slow (gs := []) hf (by unfold Fits at fit ⊢; omega) hg h k16 hR,
    by simp [kGot, kill], ?_, ?_, ?_, by rw [at', e16], ?_, fun v h1 h2 h3 => ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, fun x hx => ?_⟩
  · rw [kp 17 hd.1.symm od.1]; exact k17
  · rw [kp 18 hd.2.1.symm od.2.1]; exact k18
  · rw [kp 19 hd.2.2.symm od.2.2]; exact k19
  · rw [at']; exact hbig
  · rw [kp v h2 h3, up v h2, if_pos h1, if_pos h1]; exact ⟨rfl, rfl⟩
  · rw [up 17 hd.1.symm]; exact e17
  · rw [up 18 hd.2.1.symm]; exact e18
  · rw [up 19 hd.2.2.symm]; exact e19
  · refine (hm x hx).trans ?_
    show writeN B.s.mem (V.fs + nargsA) 2 4 x.toNat = _
    refine writeN_other _ _ _ _ _ (Nat.le_of_not_lt fun hlt => hx.2.1 _ hlt ?_)
    show x = _ + UInt64.ofNat _
    rw [UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel]

/-- `add-checked Vd Va Vb` where the sum of the fixnums at Va and Vb is no fixnum. -/
theorem add_slow {f pc z : Nat} {Fn : Fn} {d a b : Nat} {off : Int} (hT : Has P addT) (hg : P.gen .add = some 2972) (hf : P.fn f = some Fn)
    (hi : Fn.body[pc]? = some (.x (.chk false d a b off))) (ho : (XOp.chk false d a b off).ok) (htp : tpOf V B.w = V.fs) (hd : d ≠ 17 ∧ d ≠ 18 ∧ d ≠ 19)
    (ka : K a = false) (kb : K b = false) (h17 : K 17 = false) (h18 : K 18 = false) (h19 : K 19 = false) (hr : Room V B.s 32)
    (hz : 112 + localsOf Fn.n + 16 * (2 + B.stack.length) + addZ ≤ z)
    (ha : isFix (B.s.reg a)) (hb : isFix (B.s.reg b)) (hv : addOv (B.s.reg a) (B.s.reg b) = true) :
    GoesBig V P f pc z d 32 B K (untag (B.s.reg a) + untag (B.s.reg b)) := by
  have fit : Fits Fn.n (2 + B.stack.length) z := by unfold Fits; unfold addZ at hz; omega
  exact slow_big hf ⟨hi, ⟨.add, rfl, hg⟩, ho, fit, htp, hr.cnt, ka, kb, by show ¬ addOv _ _ = false; rw [hv]; decide⟩ hd
    (generic_add (V := V) (P := P) (B := (genU V B a b).goIn (none :: none :: B.stack)) (K := kIn (kGen K)) hT htp rfl rfl rfl rfl
      (by simp [kIn, kGen, h17]) (by simp [kIn, kGen, h18]) (by simp [kIn, kGen, h19]) (Room.of_regs hr rfl rfl rfl) (by unfold down; omega) ha hb hv) fit

/-- `sub-checked Vd Va Vb` where the difference of the fixnums at Va and Vb is no fixnum. -/
theorem sub_slow {f pc z : Nat} {Fn : Fn} {d a b : Nat} {off : Int} (hT : Has P subT) (hg : P.gen .sub = some 2976) (hf : P.fn f = some Fn)
    (hi : Fn.body[pc]? = some (.x (.chk true d a b off))) (ho : (XOp.chk true d a b off).ok) (htp : tpOf V B.w = V.fs) (hd : d ≠ 17 ∧ d ≠ 18 ∧ d ≠ 19)
    (ka : K a = false) (kb : K b = false) (h17 : K 17 = false) (h18 : K 18 = false) (h19 : K 19 = false) (hr : Room V B.s (subN (B.s.reg b)))
    (hz : 112 + localsOf Fn.n + 16 * (2 + B.stack.length) + subZ ≤ z)
    (ha : isFix (B.s.reg a)) (hb : isFix (B.s.reg b)) (hv : subOv (B.s.reg a) (B.s.reg b) = true) :
    GoesBig V P f pc z d (subN (B.s.reg b)) B K (untag (B.s.reg a) - untag (B.s.reg b)) := by
  have fit : Fits Fn.n (2 + B.stack.length) z := by unfold Fits; unfold subZ at hz; omega
  exact slow_big hf ⟨hi, ⟨.sub, rfl, hg⟩, ho, fit, htp, hr.cnt, ka, kb, by show ¬ subOv _ _ = false; rw [hv]; decide⟩ hd
    (generic_sub (V := V) (P := P) (B := (genU V B a b).goIn (none :: none :: B.stack)) (K := kIn (kGen K)) hT htp rfl rfl rfl rfl
      (by simp [kIn, kGen, h17]) (by simp [kIn, kGen, h18]) (by simp [kIn, kGen, h19]) (Room.of_regs hr rfl rfl rfl) (by unfold down; omega) ha hb hv) fit

end Sym
end A64proof
