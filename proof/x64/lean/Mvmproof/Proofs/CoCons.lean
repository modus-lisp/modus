import Mvmproof.Proofs.CoEnt
import Mvmproof.Proofs.CoMid

/-!
# The object after a heap check

`cons_op`: the `cons` after a heap check, in a memory that has room for new objects (`Rm`): it is in the two words at the allocation pointer.  (The check: `gc_alt`, in `CoPast.lean`.)
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof

/-- Where the bitmaps are: the code may write them; the bytes from `h0` up to `h1` are none of them, nor of the collector's own words, and they have bits for those. -/
structure Bmw (B : Gcp.Bm) (W : UInt64 → Prop) (h0 h1 : Nat) : Prop where
  sep : B.Sep
  w : ∀ y : UInt64, B.In y.toNat → W y
  hp : ∀ y : UInt64, h0 ≤ y.toNat → y.toNat < h1 → B.pb ≤ y.toNat ∧ y.toNat < B.pe ∧ ¬ Gcp.Low y.toNat ∧ ¬ B.In y.toNat

/-- New objects go to the bytes from `h0` up to `h1`, which are the code's to write; the pointer `va` is there, the limit `vl` leaves room for what a passed check allows, and
the marks are right: none from `va` on, and the objects known, `o`, have theirs. -/
structure Rm (h0 h1 : Nat) (B : Gcp.Bm) (D : Gcp.Dm) (o : Obj) (gc : Bool) (W : UInt64 → Prop) (fs : UInt64) (M : Nat → UInt8) (va vl : UInt64) : Prop where
  lo : h0 ≤ va.toNat
  hi : vl.toNat + 4096 ≤ h1
  al : va.toNat % 16 = 0
  va_ : va.toNat < 2 ^ 61
  vl_ : vl.toNat + 4096 < 2 ^ 61
  w : ∀ y : UInt64, h0 ≤ y.toNat → y.toNat < h1 → W y
  bm : Bmw B W h0 h1
  mks : gc = true → Gcp.Mkd B D o M va.toNat h1
  cf : ∀ a ∈ cfgWords, ∀ i : Nat, i < 8 → ¬ CcW fs (a + i.toUInt64) ∧ ¬ W (a + i.toUInt64)

/-- What the code may write. -/
def Wr (E : Env) (gc : Bool) (W : UInt64 → Prop) (fs : UInt64) : Prop := ∀ y, W y → E.O y ∧ ¬ CcW fs y ∧ (gc = true → ∀ c ∈ cfgWords, 8 ≤ (y - c).toNat)

section
variable {B : Gcp.Bm} {D : Gcp.Dm} {o : Obj} {E : Env} {gc : Bool} {W : UInt64 → Prop} {P : Prog} {A : Act} {K : Nat → Bool} {F : Fn} {f pc z h0 h1 d a b : Nat} {va va' vl fs : UInt64}

theorem at_ {va : UInt64} {i : Nat} (hi : i < 4096) (h : va.toNat < 2 ^ 61) : (va + i.toUInt64).toNat = va.toNat + i := by
  rw [nt_add (by rw [toU32 (by omega)]; omega), toU32 (by omega)]

/-- **An allocation**, of `n` bytes, there being room: with the collector on, its marks go to the bitmaps. -/
theorem alloc_run {F : Fn} {n : Nat} {i : Op} {s2 : S} (wr : Wr E gc W A.sb.fs) (rm : Rm h0 h1 B D o gc W A.sb.fs A.s.mem va vl) (lt : va.toNat < vl.toNat) (hF : P.fn f = some F) (hz : Fits F.n A.stack.length z) (i1 : F.body[pc]? = some (.op i))
    (ha : i.allocs = true) (hm : i.marked = true) (ok : i.ok) (us : ∀ v ∈ uses i, K v = false) (hn : 0 < n ∧ n ≤ 4096) (r17 : A.s.reg 17 = va) (ws : writes A.s i = [(va, n)]) (st : step A.s i = .next s2)
    (sz : Gcp.szs s2.mem va.toNat (Gcp.pairs i) = n) (hd : Gcp.pairs i = false → Gcp.Hdr (Mvmproof.read64 s2.mem va)) (cr : gc = true → Gcp.pairs i = true → Gcp.Nf B (Mvmproof.read64 s2.mem va)) :
    ∃ A', A'.s.reg = s2.clobber.reg ∧ A'.stack = A.stack ∧ A'.slot = A.slot ∧ Entry.Same A A' ∧ (∀ y : UInt64, ¬ B.In y.toNat → A'.s.mem y.toNat = s2.mem y.toNat) ∧ (gc = true → Gcp.Mkd B D o A'.s.mem (va.toNat + n) h1 ∧ Gcp.Mo B A'.s.mem va.toNat (Gcp.pairs i)) ∧
      ∀ R, Runs E P gc f (pc + 1) z A' (kAfter i K) R → Runs E P gc f pc z A K R := by
  have v1 := rm.va_; have v2 := rm.vl_
  have lo := rm.lo; have hi := rm.hi
  have hW : ∀ i : Nat, i < n → h0 ≤ (va + i.toUInt64).toNat ∧ (va + i.toUInt64).toNat < h1 := fun i hi => by
    rw [nt_add (by rw [toU32 (by omega)]; omega), toU32 (by omega)]; omega
  have hw : ∀ p ∈ writes A.s i, ∀ k : Nat, k < p.2 → (h0 ≤ (p.1 + k.toUInt64).toNat ∧ (p.1 + k.toUInt64).toNat < h1) := fun p hp => by
    rw [ws, List.mem_singleton] at hp; subst hp; exact hW
  have hO : ∀ p ∈ writes A.s i, ∀ k : Nat, k < p.2 → E.O (p.1 + k.toUInt64) := fun p hp i hi => (wr _ (rm.w _ (hw p hp i hi).1 (hw p hp i hi).2)).1
  by_cases g : gc = true
  · obtain ⟨b1, b2, -⟩ := rm.bm.hp va lo (by omega)
    have mk := rm.mks g
    have can : CanM E K A.s i := Gcp.canM_of mk.mks.obs.at_ rm.bm.sep ok us (by rw [r17]; exact b1) (by rw [r17]; exact b2) (fun x hx => (wr x (rm.bm.w x hx)).1) fun p hp i hi =>
      ⟨hO p hp i hi, (rm.bm.hp _ (hw p hp i hi).1 (hw p hp i hi).2).2.2.2, (rm.bm.hp _ (hw p hp i hi).1 (hw p hp i hi).2).2.2.1⟩
    refine ⟨{ A with s := outM i A.s s2 }, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun y hy => ?_, fun _ => ?_, fun R q => .opM hF hz i1 g ha can st q⟩
    · exact Gcp.outM_in mk.mks.obs.at_ rm.bm.sep can st (by rw [r17]; exact b1) (by rw [r17]; exact b2) hy
    · have := Gcp.Mkd.op (n := n) (by rw [r17]; exact mk) rm.bm.sep can ha st (by rw [r17]; exact b1) (by rw [r17]; exact b2) (by rw [r17]; exact rm.al) (by rw [r17]; omega) hn.1 (fun p hp i hi => (rm.bm.hp _ (hw p hp i hi).1 (hw p hp i hi).2).2.2.2) (by rw [r17]; exact ws) (by rw [r17]; exact sz) (by rw [r17]; exact hd) (by rw [r17]; exact cr g)
      rwa [r17] at this
  · have can : Can gc E K A.s i := ⟨ok, us, fun p hp => (by rw [allocs_reads ha] at hp; cases hp), hO, fun g' => absurd g' g, fun g' => absurd g' g⟩
    have hd : i.isBr = false := by cases i <;> first | rfl | cases ha
    refine ⟨{ A with s := outS i s2 }, by unfold outS; rw [if_pos hm], rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun y _ => by show (outS i s2).mem _ = _; unfold outS; rw [if_pos hm]; rfl, fun g' => absurd g' g, fun R q => .op hF hz i1 hd can (fun g' => absurd g' g) st q⟩

/-- The words of a cons, read back; the rest of memory. -/
theorem cons_mem {M : Nat → UInt8} {x y : UInt64} (h : va.toNat < 2 ^ 61) :
    readZ (Mvmproof.write64 (Mvmproof.write64 M va x) (va + 8) y) va 8 = x ∧ readZ (Mvmproof.write64 (Mvmproof.write64 M va x) (va + 8) y) (va + 8) 8 = y ∧
    ∀ q : UInt64, ¬ Rg va.toNat 16 q → Mvmproof.write64 (Mvmproof.write64 M va x) (va + 8) y q.toNat = M q.toNat := by
  have e : (va + 8).toNat = va.toNat + 8 := nt_add (by show _ + 8 < _; omega)
  have w : ∀ {M : Nat → UInt8} {a v : UInt64}, Mvmproof.write64 M a v = writeN M a v 8 := by
    intro M a v; rfl
  refine ⟨?_, ?_, fun q hq => ?_⟩
  · rw [w, w, Bind.rd_away (.inl (by omega)) (by omega) (by omega) (by decide), Bind.rd_same]
  · rw [w, w, Bind.rd_same]
  · unfold Rg at hq
    have := toNat_lt64 q
    rw [write64_other _ _ _ q (by rw [UInt64.toNat_sub, e]; omega), write64_other _ _ _ q (by rw [UInt64.toNat_sub]; omega)]

/-- **A cons**, there being room. -/
theorem cons_op (wr : Wr E gc W A.sb.fs) (rm : Rm h0 h1 B D o gc W A.sb.fs A.s.mem va vl) (lt : va.toNat < vl.toNat) (hF : P.fn f = some F) (hz : Fits F.n A.stack.length z)
    (i1 : F.body[pc]? = some (.op (.cons d a b))) (ok : (okReg d ∧ d ≠ 17) ∧ okReg a ∧ okReg b) (k17 : K 17 = false ∧ A.s.reg 17 = va)
    (ka : K a = false) (kb : K b = false) (nf : gc = true → Gcp.Nf B (A.s.reg a)) :
    ∃ A' K', A'.stack = A.stack ∧ A'.slot = A.slot ∧ Entry.Same A A' ∧ ((∀ y : UInt64, ¬ B.In y.toNat → A'.s.mem y.toNat = Mvmproof.write64 (Mvmproof.write64 A.s.mem va (A.s.reg a)) (va + 8) (A.s.reg b) y.toNat) ∧
        (gc = true → Gcp.Mkd B D o A'.s.mem (va.toNat + 16) h1 ∧ Gcp.Mo B A'.s.mem va.toNat true)) ∧
      (K' d = false ∧ A'.s.reg d = va + 1) ∧ (K' 17 = false ∧ A'.s.reg 17 = va + 16) ∧ (∀ v, v ≠ d → v ≠ 17 → v ≠ 16 → K v = false → K' v = false ∧ A'.s.reg v = A.s.reg v) ∧
      ∀ R, Runs E P gc f (pc + 1) z A' K' R → Runs E P gc f pc z A K R := by
  let s2 : S := { A.s.alloc d (A.s.reg 17 + 1) 16 with mem := Mvmproof.write64 (Mvmproof.write64 A.s.mem (A.s.reg 17) (A.s.reg a)) (A.s.reg 17 + 8) (A.s.reg b) }
  have st : step A.s (.cons d a b) = .next s2 := rfl
  have us : ∀ v ∈ uses (.cons d a b), K v = false := fun v hv => by
    simp only [uses, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h | h <;> rw [h] <;> first | assumption | exact k17.1
  obtain ⟨A', q1, q2, q3, q4, q5, q6, q7⟩ := alloc_run (n := 16) wr rm lt hF hz i1 rfl rfl ⟨ok.1.1, ok.1.2, ok.2.1, ok.2.2⟩ us (by decide) k17.2 (by show [(A.s.reg 17, 16)] = _; rw [k17.2]) st rfl nofun fun g _ => by
    show Gcp.Nf B (Mvmproof.read64 (Mvmproof.write64 (Mvmproof.write64 A.s.mem (A.s.reg 17) (A.s.reg a)) (A.s.reg 17 + 8) (A.s.reg b)) va)
    rw [k17.2, ← readZ_8, (cons_mem rm.va_).1]; exact nf g
  refine ⟨A', kAfter (.cons d a b) K, q2, q3, q4, ⟨fun y hy => (q5 y hy).trans ?_, q6⟩, ?_, ?_, ?_, q7⟩
  · show Mvmproof.write64 (Mvmproof.write64 A.s.mem (A.s.reg 17) (A.s.reg a)) (A.s.reg 17 + 8) (A.s.reg b) _ = _; rw [k17.2]
  · refine ⟨by unfold kAfter kdef kO kalloc; simp [defs], ?_⟩
    rw [q1]
    show (if d = 17 then A.s.reg 17 + UInt64.ofNat 16 else if d = d then A.s.reg 17 + 1 else A.s.reg d) = _
    rw [if_neg ok.1.2, if_pos rfl, k17.2]
  · refine ⟨by unfold kAfter kdef kO kalloc; simp [defs], ?_⟩
    rw [q1]
    show A.s.reg 17 + UInt64.ofNat 16 = _
    rw [k17.2]; rfl
  · intro v n1 n2 n3 kv
    refine ⟨by unfold kAfter kdef kO kalloc; simp [kv, n3], ?_⟩
    rw [q1]
    show (if v = 17 then _ else if v = d then _ else A.s.reg v) = _
    rw [if_neg n2, if_neg n1]

/-- A change in `W`, the marks right still. -/
theorem Rm.keepM {M M' : Nat → UInt8} (h : Rm h0 h1 B D o gc W fs M va vl) (mk : gc = true → (∀ b ∈ cfgWords, Mvmproof.read64 M' b = Mvmproof.read64 M b) → Gcp.Mkd B D o M' va'.toNat h1)
    (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) (lo : h0 ≤ va'.toNat) (al : va'.toNat % 16 = 0) (hv : va'.toNat < 2 ^ 61) : Rm h0 h1 B D o gc W fs M' va' vl :=
  { h with
    lo := lo, al := al, va_ := hv
    mks := fun g => mk g fun b hb => (readZ_8 _ _).symm.trans ((readZ_congr fun i hi => hM _ (h.cf b hb i hi).1 (h.cf b hb i hi).2).trans (readZ_8 _ _)) }
end
end Mvmproof.Co
