import Mvmproof.Proofs.CoEnt
import Mvmproof.Proofs.CoMid

/-!
# The object after a heap check

`cons_op`: the `cons` after a heap check, in a memory that has room for new objects (`Rm`): it is in the two words at the allocation pointer.  (The check: `gc_alt`, in `CoPast.lean`.)
-/
namespace Mvmproof.Co
variable [Gca]
open Mvmproof

/-- New objects go to the bytes from `h0` up to `h1`, which are the code's to write; the pointer `va` is there, the limit `vl` leaves room for what a passed check allows, and
the collector's tables have a bit for each. -/
structure Rm (h0 h1 : Nat) (E : Env) (gc : Bool) (W : UInt64 → Prop) (fs : UInt64) (M : Nat → UInt8) (va vl : UInt64) : Prop where
  lo : h0 ≤ va.toNat
  hi : vl.toNat + 4096 ≤ h1
  va_ : va.toNat < 2 ^ 61
  vl_ : vl.toNat + 4096 < 2 ^ 61
  w : ∀ y : UInt64, h0 ≤ y.toNat → y.toNat < h1 → W y
  bit : gc = true → ∀ a : UInt64, h0 ≤ a.toNat → a.toNat < h1 → ∀ kind, BitIn E.G kind M a
  cf : ∀ a ∈ cfgWords, ∀ i : Nat, i < 8 → ¬ CcW fs (a + i.toUInt64) ∧ ¬ W (a + i.toUInt64)

/-- What the code may write. -/
def Wr (E : Env) (gc : Bool) (W : UInt64 → Prop) (fs : UInt64) : Prop := ∀ y, W y → E.O y ∧ ¬ CcW fs y ∧ (gc = true → ∀ c ∈ cfgWords, 8 ≤ (y - c).toNat)

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {P : Prog} {A : Act} {K : Nat → Bool} {F : Fn} {f pc z h0 h1 d a b : Nat} {va vl fs : UInt64}

theorem at_ {va : UInt64} {i : Nat} (hi : i < 4096) (h : va.toNat < 2 ^ 61) : (va + i.toUInt64).toNat = va.toNat + i := by
  rw [nt_add (by rw [toU32 (by omega)]; omega), toU32 (by omega)]

/-- **A cons**, there being room. -/
theorem cons_op (wr : Wr E gc W A.sb.fs) (rm : Rm h0 h1 E gc W A.sb.fs A.s.mem va vl) (lt : va.toNat < vl.toNat) (hF : P.fn f = some F) (hz : Fits F.n A.stack.length z)
    (i1 : F.body[pc]? = some (.op (.cons d a b))) (ok : (okReg d ∧ d ≠ 17) ∧ okReg a ∧ okReg b) (k17 : K 17 = false ∧ A.s.reg 17 = va)
    (ka : K a = false) (kb : K b = false) :
    ∃ A' K', A'.stack = A.stack ∧ A'.slot = A.slot ∧ Entry.Same A A' ∧ A'.s.mem = Mvmproof.write64 (Mvmproof.write64 A.s.mem va (A.s.reg a)) (va + 8) (A.s.reg b) ∧
      (K' d = false ∧ A'.s.reg d = va + 1) ∧ (K' 17 = false ∧ A'.s.reg 17 = va + 16) ∧ (∀ v, v ≠ d → v ≠ 17 → v ≠ 16 → K v = false → K' v = false ∧ A'.s.reg v = A.s.reg v) ∧
      ∀ R, Runs E P gc f (pc + 1) z A' K' R → Runs E P gc f pc z A K R := by
  have v1 := rm.va_; have v2 := rm.vl_
  have lo := rm.lo; have hi := rm.hi
  have hW : ∀ i : Nat, i < 16 → W (va + i.toUInt64) := fun i hi => by
    have e := at_ (va := va) (i := i) (by omega) v1
    exact rm.w _ (by omega) (by omega)
  let s2 : S := { A.s.alloc d (A.s.reg 17 + 1) 16 with mem := Mvmproof.write64 (Mvmproof.write64 A.s.mem (A.s.reg 17) (A.s.reg a)) (A.s.reg 17 + 8) (A.s.reg b) }
  have st : step A.s (.cons d a b) = .next s2 := rfl
  refine ⟨{ A with s := outS (.cons d a b) s2 }, kAfter (.cons d a b) K, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, fun R q => .op hF hz i1 rfl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (fun _ _ _ h => nomatch h) st q⟩
  · show Mvmproof.write64 (Mvmproof.write64 A.s.mem (A.s.reg 17) (A.s.reg a)) (A.s.reg 17 + 8) (A.s.reg b) = _; rw [k17.2]
  · refine ⟨by unfold kAfter kdef kO kalloc; simp [defs], ?_⟩
    show (if d = 17 then A.s.reg 17 + UInt64.ofNat 16 else if d = d then A.s.reg 17 + 1 else A.s.reg d) = _
    rw [if_neg ok.1.2, if_pos rfl, k17.2]
  · refine ⟨by unfold kAfter kdef kO kalloc; simp [defs], ?_⟩
    show A.s.reg 17 + UInt64.ofNat 16 = _
    rw [k17.2]; rfl
  · intro v n1 n2 n3 kv
    refine ⟨by unfold kAfter kdef kO kalloc; simp [kv, n3], ?_⟩
    show (if v = 17 then _ else if v = d then _ else A.s.reg v) = _
    rw [if_neg n2, if_neg n1]
  · exact ⟨ok.1.1, ok.1.2, ok.2.1, ok.2.2⟩
  · intro v hv
    simp only [uses, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | assumption | exact k17.1
  · exact nofun
  · intro p hp i hi
    simp only [writes, List.mem_singleton] at hp
    subst hp
    show E.O (A.s.reg 17 + _); rw [k17.2]; exact (wr _ (hW i hi)).1
  · intro g p hp i hi
    simp only [writes, List.mem_singleton] at hp
    subst hp
    show ∀ c ∈ cfgWords, 8 ≤ (A.s.reg 17 + _ - c).toNat; rw [k17.2]; exact (wr _ (hW i hi)).2.2 g
  · intro g
    show BitIn _ _ _ (A.s.reg 17) ∧ BitIn _ _ _ (A.s.reg 17)
    rw [k17.2]; exact ⟨rm.bit g _ lo (by omega) _, rm.bit g _ lo (by omega) _⟩

theorem Rm.keep {M M' : Nat → UInt8} (h : Rm h0 h1 E gc W fs M va vl) (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) : Rm h0 h1 E gc W fs M' va vl :=
  { h with bit := fun g a h1 h2 k => (h.bit g a h1 h2 k).congr fun b hb => (readZ_8 _ _).symm.trans ((readZ_congr fun i hi => hM _ (h.cf b hb i hi).1 (h.cf b hb i hi).2).trans (readZ_8 _ _)) }
/-- The pointer moved up. -/
theorem Rm.up {M : Nat → UInt8} (h : Rm h0 h1 E gc W fs M va vl) {n : UInt64} (hn : va.toNat < vl.toNat ∧ n.toNat ≤ 4096) : Rm h0 h1 E gc W fs M (va + n) vl := by
  have v1 := h.va_; have v2 := h.vl_; have lo := h.lo
  have e : (va + n).toNat = va.toNat + n.toNat := nt_add (by omega)
  exact { h with lo := by omega, va_ := by omega }
/-- The words of a cons, read back; the rest of memory. -/
theorem cons_mem {M : Nat → UInt8} {x y : UInt64} (h : va.toNat < 2 ^ 61) :
    readZ (Mvmproof.write64 (Mvmproof.write64 M va x) (va + 8) y) va 8 = x ∧ readZ (Mvmproof.write64 (Mvmproof.write64 M va x) (va + 8) y) (va + 8) 8 = y ∧
    ∀ q : UInt64, ¬ Bind.Rg va.toNat 16 q → Mvmproof.write64 (Mvmproof.write64 M va x) (va + 8) y q.toNat = M q.toNat := by
  have e : (va + 8).toNat = va.toNat + 8 := nt_add (by show _ + 8 < _; omega)
  have w : ∀ {M : Nat → UInt8} {a v : UInt64}, Mvmproof.write64 M a v = writeN M a v 8 := by
    intro M a v; rfl
  refine ⟨?_, ?_, fun q hq => ?_⟩
  · rw [w, w, Bind.rd_away (.inl (by omega)) (by omega) (by omega) (by decide), Bind.rd_same]
  · rw [w, w, Bind.rd_same]
  · unfold Bind.Rg at hq
    have := toNat_lt64 q
    rw [write64_other _ _ _ q (by rw [UInt64.toNat_sub, e]; omega), write64_other _ _ _ q (by rw [UInt64.toNat_sub]; omega)]
end
end Mvmproof.Co
