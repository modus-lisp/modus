import Mvmproof.Proofs.CoPast

/-!
# The closure that reports an error

`clo_run`: `%co-run`, when its function ended in an error, makes a list of the coroutine's id and the condition, and a closure over it, for `%contained` to call.
-/
namespace Mvmproof.Co.Catch
variable [Gca]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Entry Mvmproof.Co.Progv

/-! ## One instruction each -/
section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {P : Prog} {A : Act} {K : Nat → Bool} {F : Fn} {f pc z h0 h1 idx : Nat} {va vl o v : UInt64}

/-- A store in an object. -/
theorem objset_run (wr : Wr E gc W A.sb.fs) (hF : P.fn f = some F) (hz : Fits F.n (A.stack.length + 1) z) (i0 : F.body[pc]? = some (.op (.objSet 0 idx 5))) (hi : idx < 256) (r0 : K 0 = false ∧ A.s.reg 0 = o)
    (r5 : K 5 = false ∧ A.s.reg 5 = v) (own : ∀ i : Nat, i < 8 → W (o + UInt64.ofNat (8 * idx + 7) + i.toUInt64))
    (card : gc = true → CardIn E.G A.s.mem (o + UInt64.ofNat (8 * idx + 7)) ∧ Guarded E A.s.mem A.sb.fs (guardLets A.s.mem A.sb.fs o v = true)) :
    ∃ A', A'.s.reg = A.s.reg ∧ A'.stack = A.stack ∧ A'.slot = A.slot ∧ Entry.Same A A' ∧ A'.s.mem = Mvmproof.write64 A.s.mem (o + UInt64.ofNat (8 * idx + 7)) v ∧
      ∀ R, Runs E P gc f (pc + 1) z A' K R → Runs E P gc f pc z A K R := by
  let s2 : S := { A.s with mem := Mvmproof.write64 A.s.mem (A.s.reg 0 + UInt64.ofNat (8 * idx + 7)) (A.s.reg 5) }
  have hz' : Fits F.n A.stack.length z := by unfold Fits at *; omega
  have kk : kAfter (.objSet 0 idx 5) K = K := funext fun v => by unfold kAfter kdef; simp [defs, kO, spilled]
  refine ⟨{ A with s := outS (.objSet 0 idx 5) s2 }, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, fun R hR => .op hF hz' i0 rfl ⟨⟨by decide, by decide, hi⟩, ?_, ?_, ?_, ?_, ?_⟩ ?_ (s' := s2) rfl (by rw [kk]; exact hR)⟩
  · show Mvmproof.write64 A.s.mem (A.s.reg 0 + _) (A.s.reg 5) = _; rw [r0.2, r5.2]
  · intro v hv
    simp only [uses, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact r0.1
    · exact r5.1
  · intro p hp; simp [reads] at hp
  · intro p hp i hi
    simp only [writes, List.mem_singleton] at hp
    subst hp
    show E.O (A.s.reg 0 + _ + _); rw [r0.2]; exact (wr _ (own i hi)).1
  · intro g p hp i hi
    simp only [writes, List.mem_singleton] at hp
    subst hp
    show ∀ c ∈ cfgWords, 8 ≤ (A.s.reg 0 + _ + _ - c).toNat; rw [r0.2]; exact (wr _ (own i hi)).2.2 g
  · intro g; show CardIn _ _ (A.s.reg 0 + _); rw [r0.2]; exact (card g).1
  · intro g t v' e
    simp only [Op.asks, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [r0.2, r5.2]
    exact (card g).2.imp_right fun q => ⟨q.1, hz, q.2⟩

/-- An object of two words, a check for its 32 bytes before it. -/
theorem alloc_run (wr : Wr E gc W A.sb.fs) (rm : Rm h0 h1 E gc W A.sb.fs A.s.mem va vl) (hF : P.fn f = some F) (hz : Fits F.n A.stack.length z) (i0 : F.body[pc]? = some (.op (.gcCheckN 32 true)))
    (i1 : F.body[pc + 1]? = some (.op (.allocObj 0 2 82))) (k17 : K 17 = false ∧ A.s.reg 17 = va) (k18 : K 18 = false ∧ A.s.reg 18 = vl) :
    (∃ s', Runs E P gc f pc z A K (.stop .collect s' (fun v => K v || v == 16) A.w)) ∨
    (va.toNat + 32 < vl.toNat ∧ ∃ A' K', A'.stack = A.stack ∧ A'.slot = A.slot ∧ Entry.Same A A' ∧ A'.s.mem = zeroW (Mvmproof.write64 A.s.mem va 594) (va + 8) 3 ∧
      (K' 0 = false ∧ A'.s.reg 0 = va + 9) ∧ (K' 17 = false ∧ A'.s.reg 17 = va + 32) ∧ (∀ v, v ≠ 0 → v ≠ 17 → v ≠ 16 → K v = false → K' v = false ∧ A'.s.reg v = A.s.reg v) ∧
      ∀ R, Runs E P gc f (pc + 1 + 1) z A' K' R → Runs E P gc f pc z A K R) := by
  have v1 := rm.va_; have v2 := rm.vl_
  have e32 : (va + UInt64.ofNat 32).toNat = va.toNat + 32 := nt_add (by show _ + 32 < _; omega)
  have hu : ∀ v ∈ uses (.gcCheckN 32 true), K v = false := fun v hv => by
    simp only [uses, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact k17.1
    · exact k18.1
  by_cases h : ¬ slt (va + UInt64.ofNat 32) vl = true
  · refine .inl ⟨A.s.clobber, .gcEnd hF hz i0 ⟨by decide, by decide⟩ hu ?_⟩
    show check A.s (A.s.reg 17 + _) = _; unfold check; rw [k17.2, k18.2, if_neg h]
  have h := Classical.not_not.mp h
  have lt := slt_room h (by omega)
  rw [e32] at lt
  have lo := rm.lo; have hi := rm.hi
  have hW : ∀ i : Nat, i < 32 → W (va + i.toUInt64) := fun i hi => by
    have e := at_ (va := va) (i := i) (by omega) v1
    exact rm.w _ (by omega) (by omega)
  have s0 : step A.s (.gcCheckN 32 true) = .next A.s.clobber := by show check A.s (A.s.reg 17 + _) = _; unfold check; rw [k17.2, k18.2, if_pos h]
  have kk : kAfter (.gcCheckN 32 true) K = fun v => K v || v == 16 := funext fun v => by unfold kAfter kdef; simp [defs, kO, kvr]
  let s2 : S := { A.s.clobber.alloc 0 (A.s.clobber.reg 17 + 9) (8 * objWords 2 + 8) with
      mem := zeroW (Mvmproof.write64 A.s.clobber.mem (A.s.clobber.reg 17) (objHeader 2 82)) (A.s.clobber.reg 17 + 8) (objWords 2) }
  have can : Can gc E (fun v => K v || v == 16) A.s.clobber (.allocObj 0 2 82) := by
    refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      simp only [uses, List.mem_cons, List.not_mem_nil, or_false] at hv
      subst hv; show (K 17 || _) = false; rw [k17.1]; rfl
    · intro p hp; simp [reads] at hp
    · intro p hp i hi
      simp only [writes, List.mem_singleton] at hp
      subst hp
      show E.O (A.s.reg 17 + _); rw [k17.2]; exact (wr _ (hW i hi)).1
    · intro g p hp i hi
      simp only [writes, List.mem_singleton] at hp
      subst hp
      show ∀ c ∈ cfgWords, 8 ≤ (A.s.reg 17 + _ - c).toNat; rw [k17.2]; exact (wr _ (hW i hi)).2.2 g
    · intro g; show BitIn _ _ _ (A.s.reg 17); rw [k17.2]; exact rm.bit g _ lo (by omega) _
  refine .inr ⟨lt, { A with s := outS (.allocObj 0 2 82) s2 }, kAfter (.allocObj 0 2 82) fun v => K v || v == 16, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, fun R q =>
    .op hF hz i0 rfl ⟨⟨by decide, by decide⟩, hu, nofun, nofun, fun _ => nofun, fun _ => trivial⟩ (fun _ _ _ h => nomatch h) s0 (by
      rw [kk]
      exact .op (A := { A with s := A.s.clobber }) hF hz i1 rfl can (fun _ _ _ h => nomatch h) (s' := s2) rfl q)⟩
  · show zeroW (Mvmproof.write64 A.s.mem (A.s.reg 17) 594) (A.s.reg 17 + 8) 3 = _; rw [k17.2]
  · refine ⟨by unfold kAfter kdef kO kalloc; simp [defs], ?_⟩
    show A.s.reg 17 + 9 = _; rw [k17.2]
  · refine ⟨by unfold kAfter kdef kO kalloc; simp [defs], ?_⟩
    show A.s.reg 17 + UInt64.ofNat 32 = _; rw [k17.2]; rfl
  · intro v n1 n2 n3 kv
    refine ⟨by unfold kAfter kdef kO kalloc; simp [kv, n3], ?_⟩
    show (if v = 17 then _ else if v = 0 then _ else A.s.reg v) = _
    rw [if_neg n2, if_neg n1]

theorem FrK.cons {A' : Act} {K' : Nat → Bool} {kn : Nat → Bool} {m : Nat} {sg : Nat → UInt64} {va' : UInt64} (h : FrK A K kn m sg va vl) (st : A'.stack = A.stack) (sl : A'.slot = A.slot) (r17 : K' 17 = false ∧ A'.s.reg 17 = va')
    (r18 : K' 18 = false ∧ A'.s.reg 18 = A.s.reg 18) (r19 : K' 19 = false ∧ A'.s.reg 19 = A.s.reg 19) : FrK A' K' kn m sg va' vl :=
  ⟨st.trans h.st, fun i hi => by rw [sl]; exact h.sl i hi, r17, ⟨r18.1, r18.2.trans h.r18.2⟩, ⟨r19.1, r19.2.trans h.r19.2⟩⟩
end

/-! ## The list and the closure -/
section
variable {ι : Type} [DecidableEq ι] {S : Sys ι}

/-- The words from `b` on: the list `(id cd)` and the closure over it, `cw` its code's address. -/
def clW (b cw id cd : UInt64) : List (Nat × UInt64) := [(0, cd), (8, nilWord), (16, id), (24, b + 1), (32, 594), (48, cw), (56, b + 17)]
structure Clo (S : Sys ι) (M : Nat → UInt8) (b cw id cd : UInt64) : Prop where
  lo : S.h0 ≤ b.toNat
  hi : b.toNat + 64 ≤ S.h1
  al : b.toNat % 16 = 0
  sm : b.toNat < 2 ^ 61
  w : ∀ p ∈ clW b cw id cd, readZ M (b + UInt64.ofNat p.1) 8 = p.2

variable {main j : ι} {c : Bc} {κ : Nat → Ans} {s : Stt} {M M' : Nat → UInt8} {w : List Ev} {va vl v : UInt64}

/-- New objects in the `n` bytes from `va` on. -/
theorem _root_.Mvmproof.Co.Entry.Past.obj (hS : S.Ok) (zh : Zok S (Zh c S.h0 S.h1)) (dis : ∀ y, S.Hp y → ¬ Zb keys c y) (h : Past S main j c bound κ s M w va vl v) (lt : va.toNat < vl.toNat) {n : UInt64} (hn : n.toNat ≤ 4096 ∧ n.toNat % 16 = 0)
    (lo : S.h0 ≤ va.toNat ∧ vl.toNat + 4096 ≤ S.h1) (hm : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ (va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + n.toNat) → M' y.toNat = M y.toNat) : Past S main j c bound κ s M' w (va + n) vl v :=
  (h.mem hS zh (fun y h1 _ h3 => hm y h1 fun q => h3 ⟨q.1, by omega⟩) (stk_off h.st h.bs.bs (Nat.le_of_lt bound_n) fun y hy => hm y ((hS.O (zh.V y (.inl hy))).2 j) fun q => dis y ⟨by omega, by omega⟩ hy)).up hS lt hn

/-- A word outside what changed. -/
theorem rdk {fs a : UInt64} {lo hi : Nat} (hm : ∀ y : UInt64, ¬ CcW fs y → ¬ (lo ≤ y.toNat ∧ y.toNat < hi) → M' y.toNat = M y.toNat) (nc : ∀ i : Nat, i < 8 → ¬ CcW fs (a + i.toUInt64)) (h64 : a.toNat + 8 ≤ 2 ^ 64)
    (hd : a.toNat + 8 ≤ lo ∨ hi ≤ a.toNat) : readZ M' a 8 = readZ M a 8 := readZ_congr fun i hi' => hm _ (nc i hi') fun q => by
  have e : (a + i.toUInt64).toNat = a.toNat + i := by rw [nt_add (by rw [toU32 (by omega)]; omega), toU32 (by omega)]
  omega

/-- A stretch of moves. -/
theorem pl_run {E : Env} {gc : Bool} {P : Prog} {A : Act} {K : Nat → Bool} {F : Fn} {f z m m' : Nat} {kn : Nat → Bool} {sg sg' : Nat → UInt64} (hF : P.fn f = some F) (cc : ∀ y, CcW A.sb.fs y → E.O y) (h : FrK A K kn m sg va vl)
    {l : List (Nat × T)} (hl : ∀ q ∈ l, K q.1 = false ∧ A.s.reg q.1 = q.2.w (rv (Lp sg) A)) {fuel pc pe : Nat} {t : Run} (hs : Sy.run [] (sumOf []) F fuel pc (syK F.n l kn m) [] = t)
    (e1 : t.1 = pe ∧ t.2.2.1 = [] ∧ t.2.1.m = .mem 0 ∧ t.2.2.2 ≤ z ∧ Kp t ∧ SlK t kn) (k8 : ∀ i, kn i = true → i < 8) (hsg : ∀ i, i < 8 → sg' i = sg i)
    (hst : ∃ es : List T, t.2.1.st = es.map some ∧ es.map (·.w (rv (Lp sg) A)) = (List.range m').map fun i => sg' (300 + i)) :
    ∃ A' K', FrK A' K' kn m' sg' va vl ∧ Entry.Same A A' ∧ Fits F.n m' z ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      (∀ R, Runs E P gc f pe z A' K' R → Runs E P gc f pc z A K R) ∧ ∀ v e, gr t.2.1.r v = some e → K' v = false ∧ A'.s.reg v = e.w (rv (Lp sg) A) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := e1
  obtain ⟨A1, K1, f1, sm1, ft1, m1, r1, g1, -⟩ := seg_K (E := E) (gc := gc) (z := z) (k' := kn) (m' := m') (sg' := sg') hF nosum cc (h.rep (F := F) (Λ := Lp sg) Lp.slot hl) h.r17.2 h.r18.2 hs a4 a5.1 a5.2.1 a5.2.2
    (by rw [a2]; exact fun _ h => nomatch h) (fun i hi => ⟨_, a6 i (k8 i hi) hi, (congrArg Prod.fst (rv_slot (Λ := Lp sg) Lp.slot)).trans (hsg i (k8 i hi)).symm⟩) hst
  rw [a1] at r1
  exact ⟨A1, K1, f1, sm1, ft1, fun y hy => (m1 y hy).trans (by rw [a3]; rfl), r1, g1⟩

/-- The slots known when the condition has been read: the id, the first value, the list that was, the condition. -/
def k3 (i : Nat) : Bool := decide (i < 3)
def kE : Nat → Bool := knR k3 4
theorem kE8 : ∀ i, kE i = true → i < 8 := fun i h => by unfold kE knR k3 at h; simp at h; omega
def cl1 : Run := seg_lit% Sy.run [] (sumOf []) coRunF 3 270 (syK 8 [(5, .x 5)] kE 0) []
def cl2 : Run := seg_lit% Sy.run [] (sumOf []) coRunF 1 275 (syK 8 [(5, .x 5)] kE 1) []
def cl3 : Run := seg_lit% Sy.run [] (sumOf []) coRunF 1 278 (syK 8 [(5, .x 5)] kE 1) []
def cl4 : Run := seg_lit% Sy.run [] (sumOf []) coRunF 1 281 (syK 8 [(0, .x 0)] kE 2) []
def cl5 : Run := seg_lit% Sy.run [] (sumOf []) coRunF 1 283 (syK 8 [(0, .x 0)] kE 1) []
def Pl (t : Run) (pe : Nat) : Prop := t.1 = pe ∧ t.2.2.1 = [] ∧ t.2.1.m = .mem 0 ∧ t.2.2.2 ≤ 4000 ∧ Kp t ∧ SlK t kE
instance {t : Run} {pe : Nat} : Decidable (Pl t pe) := by unfold Pl; infer_instance
theorem Pl.up {t : Run} {pe z : Nat} (h : Pl t pe) (hz : 4000 ≤ z) : t.1 = pe ∧ t.2.2.1 = [] ∧ t.2.1.m = .mem 0 ∧ t.2.2.2 ≤ z ∧ Kp t ∧ SlK t kE := ⟨h.1, h.2.1, h.2.2.1, Nat.le_trans h.2.2.2.1 hz, h.2.2.2.2⟩
theorem cl1_ : Pl cl1 273 ∧ cl1.2.1.st = [some (.x 5)] ∧ gr cl1.2.1.r 5 = some (.k nilWord) ∧ gr cl1.2.1.r 6 = some (.x 104) := by decide +kernel
theorem cl2_ : Pl cl2 276 ∧ cl2.2.1.st = [some (.x 400)] ∧ gr cl2.2.1.r 5 = some (.x 5) ∧ gr cl2.2.1.r 6 = some (.x 100) := by decide +kernel
theorem cl3_ : Pl cl3 279 ∧ cl3.2.1.st = [some (.x 5), some (.x 400)] := by decide +kernel
theorem cl4_ : Pl cl4 282 ∧ cl4.2.1.st = [some (.x 401)] ∧ gr cl4.2.1.r 5 = some (.x 400) ∧ gr cl4.2.1.r 0 = some (.x 0) := by decide +kernel
theorem cl5_ : Pl cl5 284 ∧ cl5.2.1.st = [] ∧ gr cl5.2.1.r 5 = some (.x 400) ∧ gr cl5.2.1.r 0 = some (.x 0) := by decide +kernel

/-- `M'` is `M` but for the calling convention's words and the bytes from `lo` up to `hi`. -/
def Of (fs : UInt64) (M' M : Nat → UInt8) (lo hi : Nat) : Prop := ∀ y : UInt64, ¬ CcW fs y → ¬ (lo ≤ y.toNat ∧ y.toNat < hi) → M' y.toNat = M y.toNat
theorem Of.tr {fs : UInt64} {M'' M' M : Nat → UInt8} {a b a' b' lo hi : Nat} (h : Of fs M'' M' a b) (h' : Of fs M' M a' b') (c : ∀ n, a ≤ n ∧ n < b ∨ a' ≤ n ∧ n < b' → lo ≤ n ∧ n < hi) : Of fs M'' M lo hi :=
  fun y h1 h2 => (h y h1 fun q => h2 (c _ (.inl q))).trans (h' y h1 fun q => h2 (c _ (.inr q)))

/-- **The closure made.** -/
theorem clo_run {P : Prog} {A : Act} {K : Nat → Bool} {z' : Nat} {sg : Nat → UInt64} {cw : UInt64} (hF : P.fn Progv.coRun = some coRunF) (hS : S.Ok) (md : (S.gp j).md = 2) (zh : Zok S (Zh c S.h0 S.h1))
    (dis : ∀ y, S.Hp y → ¬ Zb keys c y) (hz : 4000 ≤ z') (h : FrK A K kE 0 sg va vl) (sb : A.sb = S.sb j) (pa : Past S main j c bound κ s A.s.mem A.w va vl nilWord) (pw : P.ptr cw = some 5146) :
    (∃ s' K', Runs (S.Y.env j κ) P S.gc Progv.coRun 269 z' A K (.stop .collect s' K' A.w)) ∨
    ∃ A' K', FrK A' K' kE 0 sg (va + 64) vl ∧ (K' 0 = false ∧ A'.s.reg 0 = va + 41) ∧ Entry.Same A A' ∧ Past S main j c bound κ s A'.s.mem A'.w (va + 64) vl nilWord ∧ Clo S A'.s.mem va cw (sg 0) (sg 4) ∧
      readZ A'.s.mem (S.Y.fs j + nargsA) 4 = 1 ∧ ∀ R, Runs (S.Y.env j κ) P S.gc Progv.coRun 286 z' A' K' R → Runs (S.Y.env j κ) P S.gc Progv.coRun 269 z' A K R := by
  have fs : A.sb.fs = S.Y.fs j := by rw [sb]; rfl
  have hh := pa.hb hS md dis
  have rm := hh.rm; have wr := hh.cx.g.w; have cc : ∀ y, CcW (S.Y.fs j) y → (S.Y.env j κ).O y := hh.cx.cc
  have lo := rm.lo; have hi := rm.hi; have v1 := rm.va_; have v2 := rm.vl_
  have al : va.toNat % 16 = 0 := by obtain ⟨_, _, R, _⟩ := pa.ex; exact R.all.2.al
  have ft : ∀ {m}, m ≤ 7 → Fits coRunF.n m z' := fun h => fits8 hF hz h
  have st0 := h.st
  -- the code's address
  obtain ⟨A1, eA1⟩ : ∃ A1 : Act, A1 = { A with s := (A.s.set 5 cw).clobber } := ⟨_, rfl⟩
  have ks : ∀ v, K v = false → v ≠ 5 → kFn 5 K v = false := fun v k _ => by unfold kFn; simp [k, spilled]
  have f1 : FrK A1 (kFn 5 K) kE 0 sg va vl := by
    rw [eA1]; exact ⟨h.st, h.sl, ⟨ks _ h.r17.1 (by decide), h.r17.2⟩, ⟨ks _ h.r18.1 (by decide), h.r18.2⟩, ⟨ks _ h.r19.1 (by decide), h.r19.2⟩⟩
  have r5 : kFn 5 K 5 = false ∧ A1.s.reg 5 = cw := ⟨by unfold kFn; simp, by rw [eA1]; rfl⟩
  have fs1 : A1.sb.fs = S.Y.fs j := by rw [eA1]; exact fs
  have s1 : Entry.Same A A1 := by rw [eA1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have m1 : A1.s.mem = A.s.mem := by rw [eA1]; rfl
  have g1 : ∀ R, Runs (S.Y.env j κ) P S.gc Progv.coRun 270 z' A1 (kFn 5 K) R → Runs (S.Y.env j κ) P S.gc Progv.coRun 269 z' A K R := fun R hR =>
    .fnAddr hF (by rw [st0]; exact ft (Nat.zero_le _)) rfl (by decide) pw (by rw [eA1] at hR; exact hR)
  clear eA1
  -- pushed; the condition
  obtain ⟨a0, a1, a2, a3⟩ := cl1_
  obtain ⟨A2, K2, f2, s2, -, m2, g2, q2⟩ := pl_run (E := S.Y.env j κ) (gc := S.gc) (z := z') (m' := 1) (sg' := upd sg 300 cw) (fuel := 3) (pc := 270) hF (by rw [fs1]; exact cc) f1 (l := [(5, .x 5)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨r5.1, rfl⟩)
    (by kernel_rfl) (a0.up hz) kE8 (fun i hi => upd_ne (by omega)) ⟨[.x 5], a1, congrArg (· :: []) (r5.2.trans upd_eq.symm)⟩
  rw [fs1] at m2
  have fs2 : A2.sb.fs = S.Y.fs j := by rw [s2.sb, fs1]
  have x5 := q2 5 _ a2; have x6 := q2 6 _ a3
  have x6' : A2.s.reg 6 = sg 4 := x6.2.trans (congrArg Prod.fst (rv_slot (Λ := Lp sg) (i := 4) Lp.slot))
  have M2 : Of (S.Y.fs j) A2.s.mem A.s.mem va.toNat va.toNat := fun y hy _ => (m2 y hy).trans (congrFun m1 _)
  have rm2 : Rm S.h0 S.h1 (S.Y.env j κ) S.gc (S.W j) (S.Y.fs j) A2.s.mem va vl := rm.keep fun y hy _ => M2 y hy (by omega)
  have w2 : A2.w = A.w := s2.w.trans s1.w
  -- a cons
  rcases cons_run (d := 5) (a := 6) (b := 5) (pc := 273) (A := A2) (K := K2) (by rw [fs2]; exact wr) (by rw [fs2]; exact rm2) hF (by rw [f2.st]; exact ft (by simp)) rfl rfl (by decide) f2.r17 f2.r18 x6.1 x5.1 with
    ⟨s', r⟩ | ⟨lt, A3, K3, st3, sl3, s3, m3, c5, c17, kp3, g3⟩
  · exact .inl ⟨s', _, g1 _ (g2 _ (by rw [← w2]; exact r))⟩
  have f3 := f2.cons st3 sl3 c17 (kp3 18 (by decide) (by decide) (by decide) f2.r18.1) (kp3 19 (by decide) (by decide) (by decide) f2.r19.1)
  have fs3 : A3.sb.fs = S.Y.fs j := by rw [s3.sb, fs2]
  -- the id
  obtain ⟨b0, b1, b2, b3⟩ := cl2_
  obtain ⟨A4, K4, f4, s4, -, m4, g4, q4⟩ := pl_run (E := S.Y.env j κ) (gc := S.gc) (z := z') (m' := 1) (sg' := upd sg 300 cw) (fuel := 1) (pc := 275) hF (by rw [fs3]; exact cc) f3 (l := [(5, .x 5)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨c5.1, rfl⟩)
    (by kernel_rfl) (b0.up hz) kE8 (fun i hi => rfl) ⟨[.x 400], b1, congrArg (· :: []) (congrArg Prod.fst (rv_slot (Λ := Lp (upd sg 300 cw)) (i := 300) Lp.slot))⟩
  rw [fs3] at m4
  have fs4 : A4.sb.fs = S.Y.fs j := by rw [s4.sb, fs3]
  have y5 := q4 5 _ b2; have y6 := q4 6 _ b3
  have y6' : A4.s.reg 6 = sg 0 := y6.2.trans (congrArg Prod.fst (rv_slot (Λ := Lp (upd sg 300 cw)) (i := 0) Lp.slot))
  have w4 : A4.w = A.w := s4.w.trans (s3.w.trans w2)
  have n16 : (va + 16).toNat = va.toNat + 16 := nt_add (by show _ + 16 < _; omega)
  have hW : ∀ y : UInt64, S.h0 ≤ y.toNat → y.toNat < S.h1 → S.W j y := rm.w
  -- off the new objects is off what is written elsewhere
  have M3 : Of (S.Y.fs j) A3.s.mem A2.s.mem va.toNat (va.toNat + 16) := fun y _ h2 => by rw [m3]; exact (cons_mem v1).2.2 y h2
  have e0 : readZ A3.s.mem va 8 = sg 4 := by rw [m3, x6']; exact (cons_mem v1).1
  have e8 : readZ A3.s.mem (va + 8) 8 = nilWord := by rw [m3, x5.2]; exact (cons_mem v1).2.1
  have M4 : Of (S.Y.fs j) A4.s.mem A3.s.mem va.toNat va.toNat := fun y hy _ => m4 y hy
  have M4' : Of (S.Y.fs j) A4.s.mem A.s.mem va.toNat (va.toNat + 16) := M4.tr (M3.tr (lo := va.toNat) (hi := va.toNat + 16) M2 (by omega)) (by omega)
  have rm4 : Rm S.h0 S.h1 (S.Y.env j κ) S.gc (S.W j) (S.Y.fs j) A4.s.mem (va + 16) vl := (rm.keep fun y hy hw => M4' y hy fun q => hw (hW y (by omega) (by omega))).up ⟨lt, by decide⟩
  -- the other cons
  rcases cons_run (d := 5) (a := 6) (b := 5) (pc := 276) (A := A4) (K := K4) (by rw [fs4]; exact wr) (by rw [fs4]; exact rm4) hF (by rw [f4.st]; exact ft (by simp)) rfl rfl (by decide) f4.r17 f4.r18 y6.1 y5.1 with
    ⟨s', r⟩ | ⟨lt5, A5, K5, st5, sl5, s5, m5, d5, d17, kp5, g5⟩
  · exact .inl ⟨s', _, g1 _ (g2 _ (g3 _ (g4 _ (by rw [← w4]; exact r))))⟩
  have f5 := f4.cons st5 sl5 d17 (kp5 18 (by decide) (by decide) (by decide) f4.r18.1) (kp5 19 (by decide) (by decide) (by decide) f4.r19.1)
  have fs5 : A5.sb.fs = S.Y.fs j := by rw [s5.sb, fs4]
  have n16' : (va + 16 + 16).toNat = va.toNat + 32 := by rw [nt_add (by show _ + 16 < _; omega), n16]; rfl
  have M5 : Of (S.Y.fs j) A5.s.mem A4.s.mem (va.toNat + 16) (va.toNat + 32) := fun y _ h2 => by rw [m5]; exact (cons_mem rm4.va_).2.2 y (by unfold Rg; rw [n16]; exact h2)
  have e16 : readZ A5.s.mem (va + 16) 8 = sg 0 := by rw [m5, y6']; exact (cons_mem rm4.va_).1
  have e24 : readZ A5.s.mem (va + 16 + 8) 8 = va + 1 := by rw [m5, y5.2.trans c5.2]; exact (cons_mem rm4.va_).2.1
  -- pushed
  obtain ⟨b0, b1⟩ := cl3_
  obtain ⟨A6, K6, f6, s6, -, m6, g6, -⟩ := pl_run (E := S.Y.env j κ) (gc := S.gc) (z := z') (m' := 2) (sg' := upd (upd sg 301 cw) 300 (va + 16 + 1)) (fuel := 1) (pc := 278) hF (by rw [fs5]; exact cc) f5 (l := [(5, .x 5)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨d5.1, rfl⟩)
    (by kernel_rfl) (b0.up hz) kE8 (fun i hi => (upd_ne (by omega)).trans ((upd_ne (by omega)).trans (upd_ne (by omega)).symm)) ⟨[.x 5, .x 400], b1, by
      show [A5.s.reg 5, ((rv (Lp (upd sg 300 cw)) A5).x (100 + 300)).1] = [va + 16 + 1, cw]
      rw [d5.2, rv_slot (Λ := Lp (upd sg 300 cw)) (sg := upd sg 300 cw) Lp.slot]; rfl⟩
  rw [fs5] at m6
  have fs6 : A6.sb.fs = S.Y.fs j := by rw [s6.sb, fs5]
  have w6 : A6.w = A.w := s6.w.trans (s5.w.trans w4)
  have M6 : Of (S.Y.fs j) A6.s.mem A5.s.mem va.toNat va.toNat := fun y hy _ => m6 y hy
  have M6' : Of (S.Y.fs j) A6.s.mem A.s.mem va.toNat (va.toNat + 32) := M6.tr (M5.tr (lo := va.toNat) (hi := va.toNat + 32) M4' (by omega)) (by omega)
  have rm6 : Rm S.h0 S.h1 (S.Y.env j κ) S.gc (S.W j) (S.Y.fs j) A6.s.mem (va + 16 + 16) vl := ((rm.keep fun y hy hw => M6' y hy fun q => hw (hW y (by omega) (by omega))).up ⟨lt, by decide⟩).up ⟨lt5, by decide⟩
  -- the object
  rcases alloc_run (pc := 279) (A := A6) (K := K6) (by rw [fs6]; exact wr) (by rw [fs6]; exact rm6) hF (by rw [f6.st]; exact ft (by simp)) rfl rfl f6.r17 f6.r18 with ⟨s', r⟩ | ⟨lt7, A7, K7, st7, sl7, s7, m7, o0, o17, kp7, g7⟩
  · exact .inl ⟨s', _, g1 _ (g2 _ (g3 _ (g4 _ (g5 _ (g6 _ (by rw [← w6]; exact r))))))⟩
  have f7 := f6.cons st7 sl7 o17 (kp7 18 (by decide) (by decide) (by decide) f6.r18.1) (kp7 19 (by decide) (by decide) (by decide) f6.r19.1)
  have fs7 : A7.sb.fs = S.Y.fs j := by rw [s7.sb, fs6]
  rw [n16'] at lt7
  have n8 : (va + 16 + 16 + 8).toNat = va.toNat + 40 := by rw [nt_add (by show _ + 8 < _; omega), n16']; rfl
  have M7 : Of (S.Y.fs j) A7.s.mem A6.s.mem (va.toNat + 32) (va.toNat + 64) := fun y _ h2 => by
    have := toNat_lt64 y
    rw [m7, zeroW_other _ _ _ _ (by rw [UInt64.toNat_sub, n8]; omega), write64_other _ _ _ _ (by rw [UInt64.toNat_sub, n16']; omega)]
  have e32 : readZ A7.s.mem (va + 16 + 16) 8 = 594 := by
    rw [m7]
    refine (readZ_congr fun i hi => zeroW_other _ _ _ _ ?_).trans (rd_same _ _)
    rw [UInt64.toNat_sub, n8, nt_add (by rw [toU32 (by omega)]; omega), toU32 (by omega), n16']; omega
  -- the environment
  obtain ⟨b0, b1, b2, b3⟩ := cl4_
  obtain ⟨A8, K8, f8, s8, -, m8, g8, q8⟩ := pl_run (E := S.Y.env j κ) (gc := S.gc) (z := z') (m' := 1) (sg' := upd sg 300 cw) (fuel := 1) (pc := 281) hF (by rw [fs7]; exact cc) f7 (l := [(0, .x 0)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨o0.1, rfl⟩)
    (by kernel_rfl) (b0.up hz) kE8 (fun i hi => (upd_ne (by omega)).trans ((upd_ne (by omega)).trans (upd_ne (by omega))).symm) ⟨[.x 401], b1, congrArg (· :: []) (congrArg Prod.fst (rv_slot (Λ := Lp (upd (upd sg 301 cw) 300 (va + 16 + 1))) (i := 301) Lp.slot))⟩
  rw [fs7] at m8
  have fs8 : A8.sb.fs = S.Y.fs j := by rw [s8.sb, fs7]
  have t5 := q8 5 _ b2; have t0 := q8 0 _ b3
  have t5' : A8.s.reg 5 = va + 16 + 1 := t5.2.trans (congrArg Prod.fst (rv_slot (Λ := Lp (upd (upd sg 301 cw) 300 (va + 16 + 1))) (i := 300) Lp.slot))
  have t0' : A8.s.reg 0 = va + 16 + 16 + 9 := t0.2.trans o0.2
  have M8 : Of (S.Y.fs j) A8.s.mem A7.s.mem va.toNat va.toNat := fun y hy _ => m8 y hy
  have M8' : Of (S.Y.fs j) A8.s.mem A.s.mem va.toNat (va.toNat + 64) := M8.tr (M7.tr (lo := va.toNat) (hi := va.toNat + 64) M6' (by omega)) (by omega)
  have a56 : va + 16 + 16 + 9 + UInt64.ofNat (8 * 1 + 7) = va + 56 := by simp only [UInt64.add_assoc]; rfl
  have a48 : va + 16 + 16 + 9 + UInt64.ofNat (8 * 0 + 7) = va + 48 := by simp only [UInt64.add_assoc]; rfl
  have n56 : (va + 56).toNat = va.toNat + 56 := nt_add (by show _ + 56 < _; omega)
  have n48 : (va + 48).toNat = va.toNat + 48 := nt_add (by show _ + 48 < _; omega)
  have own : ∀ {a : UInt64} {n : Nat}, n + 8 ≤ 64 → a.toNat = va.toNat + n → ∀ i : Nat, i < 8 → S.W j (a + i.toUInt64) := fun hn ha i hi => by
    have e := at_ (va := _) (i := i) (by omega) (show UInt64.toNat _ < 2 ^ 61 by rw [ha]; omega)
    exact hW _ (by omega) (by omega)
  have card : ∀ {M : Nat → UInt8} {a t v : UInt64} {n : Nat}, Of (S.Y.fs j) M A.s.mem va.toNat (va.toNat + 64) → n < 64 → a.toNat = va.toNat + n → S.gc = true →
      CardIn (S.Y.env j κ).G M a ∧ Guarded (S.Y.env j κ) M (S.Y.fs j) (guardLets M (S.Y.fs j) t v = true) := fun hM hn ha g => by
    obtain ⟨_, _, R, _⟩ := pa.ex
    exact Sys.Room.grd hS (R.all.2.tabs g) (fun y _ hy hw => hM y hy fun q => hw (hW y (by omega) (by omega))) (hS.new ⟨by omega, by omega⟩) _ _
  obtain ⟨A9, r9, st9, sl9, s9, m9, g9⟩ := objset_run (E := S.Y.env j κ) (gc := S.gc) (W := S.W j) (z := z') (idx := 1) (pc := 282) (by rw [fs8]; exact wr) hF (by rw [f8.st]; exact ft (by simp)) rfl (by decide) ⟨t0.1, t0'⟩ ⟨t5.1, t5'⟩
    (by rw [a56]; exact own (by decide) n56) (by rw [a56, fs8]; exact card M8' (by decide) n56)
  rw [a56] at m9
  have f9 := f8.cons st9 sl9 (K' := K8) (va' := va + 16 + 16 + 32) ⟨f8.r17.1, by rw [r9]; exact f8.r17.2⟩ ⟨f8.r18.1, by rw [r9]⟩ ⟨f8.r19.1, by rw [r9]⟩
  have fs9 : A9.sb.fs = S.Y.fs j := by rw [s9.sb, fs8]
  have M9 : Of (S.Y.fs j) A9.s.mem A8.s.mem (va.toNat + 48) (va.toNat + 64) := fun y _ h2 => by
    have := toNat_lt64 y
    rw [m9, write64_other _ _ _ _ (by rw [UInt64.toNat_sub, n56]; omega)]
  have e56 : readZ A9.s.mem (va + 56) 8 = va + 16 + 1 := by rw [m9]; exact rd_same _ _
  -- the code
  obtain ⟨b0, b1, b2, b3⟩ := cl5_
  obtain ⟨A10, K10, f10, s10, -, m10, g10, q10⟩ := pl_run (E := S.Y.env j κ) (gc := S.gc) (z := z') (m' := 0) (sg' := sg) (fuel := 1) (pc := 283) hF (by rw [fs9]; exact cc) f9 (l := [(0, .x 0)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨t0.1, rfl⟩)
    (by kernel_rfl) (b0.up hz) kE8 (fun i hi => (upd_ne (by omega)).symm) ⟨[], b1, rfl⟩
  rw [fs9] at m10
  have fs10 : A10.sb.fs = S.Y.fs j := by rw [s10.sb, fs9]
  have u5 := q10 5 _ b2; have u0 := q10 0 _ b3
  have u5' : A10.s.reg 5 = cw := u5.2.trans (congrArg Prod.fst (rv_slot (Λ := Lp (upd sg 300 cw)) (i := 300) Lp.slot))
  have u0' : A10.s.reg 0 = va + 16 + 16 + 9 := u0.2.trans ((congrFun r9 0).trans t0')
  have M10 : Of (S.Y.fs j) A10.s.mem A9.s.mem va.toNat va.toNat := fun y hy _ => m10 y hy
  have M10' : Of (S.Y.fs j) A10.s.mem A.s.mem va.toNat (va.toNat + 64) := M10.tr (M9.tr (lo := va.toNat) (hi := va.toNat + 64) M8' (by omega)) (by omega)
  obtain ⟨A11, r11, st11, sl11, s11, m11, g11⟩ := objset_run (E := S.Y.env j κ) (gc := S.gc) (W := S.W j) (z := z') (idx := 0) (pc := 284) (by rw [fs10]; exact wr) hF (by rw [f10.st]; exact ft (by simp)) rfl (by decide) ⟨u0.1, u0'⟩ ⟨u5.1, u5'⟩
    (by rw [a48]; exact own (by decide) n48) (by rw [a48, fs10]; exact card M10' (by decide) n48)
  rw [a48] at m11
  have f11 := f10.cons st11 sl11 (K' := K10) (va' := va + 16 + 16 + 32) ⟨f10.r17.1, by rw [r11]; exact f10.r17.2⟩ ⟨f10.r18.1, by rw [r11]⟩ ⟨f10.r19.1, by rw [r11]⟩
  have fs11 : A11.sb.fs = S.Y.fs j := by rw [s11.sb, fs10]
  have M11 : Of (S.Y.fs j) A11.s.mem A10.s.mem (va.toNat + 48) (va.toNat + 56) := fun y _ h2 => by
    have := toNat_lt64 y
    rw [m11, write64_other _ _ _ _ (by rw [UInt64.toNat_sub, n48]; omega)]
  have e48 : readZ A11.s.mem (va + 48) 8 = cw := by rw [m11]; exact rd_same _ _
  -- the count of arguments
  obtain ⟨A12, f12, m12, s12, r12, -, na, g12⟩ := nargsK (E := S.Y.env j κ) (P := P) (gc := S.gc) (n := 1) (a := 285) (z := z') hF (ft (Nat.zero_le _)) (by rw [fs11]; exact cc) (by decide) rfl f11
  rw [fs11] at m12 na
  have M12 : Of (S.Y.fs j) A12.s.mem A11.s.mem va.toNat va.toNat := fun y hy _ => m12 y hy
  have e64 : va + 16 + 16 + 32 = va + 64 := by simp only [UInt64.add_assoc]; rfl
  have e41 : va + 16 + 16 + 9 = va + 41 := by simp only [UInt64.add_assoc]; rfl
  have sq := ((((((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11).trans s12
  -- the words at the end
  have B : va.toNat + 64 ≤ S.h1 := by omega
  have nc : ∀ {a : UInt64} {n : Nat}, n + 8 ≤ 64 → a.toNat = va.toNat + n → ∀ i : Nat, i < 8 → ¬ CcW (S.Y.fs j) (a + i.toUInt64) := fun hn ha i hi => (wr _ (own hn ha i hi)).2.1
  have k9 : Of (S.Y.fs j) A12.s.mem A9.s.mem (va.toNat + 48) (va.toNat + 56) := M12.tr (M11.tr (lo := va.toNat + 48) (hi := va.toNat + 56) M10 (by omega)) (by omega)
  have k7 : Of (S.Y.fs j) A12.s.mem A7.s.mem (va.toNat + 48) (va.toNat + 64) := k9.tr (M9.tr (lo := va.toNat + 48) (hi := va.toNat + 64) M8 (by omega)) (by omega)
  have k5 : Of (S.Y.fs j) A12.s.mem A5.s.mem (va.toNat + 32) (va.toNat + 64) := k7.tr (M7.tr (lo := va.toNat + 32) (hi := va.toNat + 64) M6 (by omega)) (by omega)
  have k3 : Of (S.Y.fs j) A12.s.mem A3.s.mem (va.toNat + 16) (va.toNat + 64) := k5.tr (M5.tr (lo := va.toNat + 16) (hi := va.toNat + 64) M4 (by omega)) (by omega)
  have k0 : Of (S.Y.fs j) A12.s.mem A.s.mem va.toNat (va.toNat + 64) := M12.tr (M11.tr (lo := va.toNat) (hi := va.toNat + 64) M10' (by omega)) (by omega)
  have n0 : va.toNat = va.toNat + 0 := rfl
  have n8 : (va + 8).toNat = va.toNat + 8 := nt_add (by show _ + 8 < _; omega)
  have n24 : (va + 16 + 8).toNat = va.toNat + 24 := by rw [nt_add (by show _ + 8 < _; omega), n16]; rfl
  refine .inr ⟨A12, K10, by rw [← e64]; exact f12, ⟨u0.1, by rw [r12, r11, u0', e41]⟩, sq, ?_, ⟨lo, B, al, v1, ?_⟩, na, fun R hR => g1 R (g2 R (g3 R (g4 R (g5 R (g6 R (g7 R (g8 R (g9 R (g10 R (g11 R (g12 R hR)))))))))))⟩
  · rw [sq.w]; exact pa.obj hS zh dis lt (by decide) ⟨lo, hi⟩ k0
  · simp only [clW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have q0 : va + UInt64.ofNat 0 = va := UInt64.add_zero _
    have q24 : va + UInt64.ofNat 24 = va + 16 + 8 := by simp only [UInt64.add_assoc]; rfl
    have q32 : va + UInt64.ofNat 32 = va + 16 + 16 := by simp only [UInt64.add_assoc]; rfl
    have q17 : va + 17 = va + 16 + 1 := by simp only [UInt64.add_assoc]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [q0]; exact (rdk k3 (nc (by decide) n0) (by omega) (.inl (by omega))).trans e0
    · exact (rdk k3 (nc (by decide) n8) (by omega) (.inl (by omega))).trans e8
    · exact (rdk k5 (nc (by decide) n16) (by omega) (.inl (by omega))).trans e16
    · rw [q24]; exact (rdk k5 (nc (by decide) n24) (by omega) (.inl (by omega))).trans e24
    · rw [q32]; exact (rdk k7 (nc (by decide) n16') (by omega) (.inl (by omega))).trans e32
    · exact (rdk (lo := va.toNat) (hi := va.toNat) (fun y hy h => M12 y hy h) (nc (by decide) n48) (by omega) (.inr (by omega))).trans e48
    · rw [q17]; exact (rdk k9 (nc (by decide) n56) (by omega) (.inr (by omega))).trans e56
end
end Mvmproof.Co.Catch
