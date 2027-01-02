import Mvmproof.Proofs.CoPush

/-!
# The closure that reports an error

`clo_run`: `%co-run`, when its function ended in an error, makes a list of the coroutine's id and the condition, and a closure over it, for `%contained` to call.  Each of its three heap checks may collect.
-/
namespace Mvmproof.Co.Catch
variable [Gca] [Hosted]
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
  refine ⟨{ A with s := outS (.objSet 0 idx 5) s2 }, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, fun R hR => .opH hF hz' i0 rfl ⟨⟨by decide, by decide, hi⟩, ?_, ?_, ?_, ?_, ?_⟩ ?_ (s' := s2) rfl (by rw [kk]; exact hR)⟩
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

/-- An object of two words, there being room. -/
theorem alloc_op {B : Gcp.Bm} {D : Gcp.Dm} {o : Obj} (wr : Wr E gc W A.sb.fs) (rm : Rm h0 h1 B D o gc W A.sb.fs A.s.mem va vl) (lt : va.toNat + 32 < vl.toNat) (hF : P.fn f = some F) (hz : Fits F.n A.stack.length z)
    (i1 : F.body[pc]? = some (.op (.allocObj 0 2 82))) (k17 : K 17 = false ∧ A.s.reg 17 = va) :
    ∃ A' K', A'.stack = A.stack ∧ A'.slot = A.slot ∧ Entry.Same A A' ∧ ((∀ y : UInt64, ¬ B.In y.toNat → A'.s.mem y.toNat = zeroW (Mvmproof.write64 A.s.mem va 594) (va + 8) 3 y.toNat) ∧ (gc = true → Gcp.Mkd B D o A'.s.mem (va.toNat + 32) h1 ∧ Gcp.Mo B A'.s.mem va.toNat false)) ∧
      (K' 0 = false ∧ A'.s.reg 0 = va + 9) ∧ (K' 17 = false ∧ A'.s.reg 17 = va + 32) ∧ (∀ v, v ≠ 0 → v ≠ 17 → v ≠ 16 → K v = false → K' v = false ∧ A'.s.reg v = A.s.reg v) ∧
      ∀ R, Runs E P gc f (pc + 1) z A' K' R → Runs E P gc f pc z A K R := by
  let s2 : S := { A.s.alloc 0 (A.s.reg 17 + 9) (8 * objWords 2 + 8) with
      mem := zeroW (Mvmproof.write64 A.s.mem (A.s.reg 17) (objHeader 2 82)) (A.s.reg 17 + 8) (objWords 2) }
  have us : ∀ v ∈ uses (.allocObj 0 2 82), K v = false := fun v hv => by
    simp only [uses, List.mem_cons, List.not_mem_nil, or_false] at hv
    rw [hv]; exact k17.1
  have hd : Mvmproof.read64 s2.mem va = 594 := by
    have v1 := rm.va_
    have n8 : (va + 8).toNat = va.toNat + 8 := nt_add (by show _ + 8 < _; omega)
    show Mvmproof.read64 (zeroW (Mvmproof.write64 A.s.mem (A.s.reg 17) 594) (A.s.reg 17 + 8) 3) va = _
    rw [k17.2, ← readZ_8]
    refine (readZ_congr fun i hi => zeroW_other _ _ _ _ ?_).trans (rd_same _ _)
    rw [UInt64.toNat_sub, n8, nt_add (by rw [toU32 (by omega)]; omega), toU32 (by omega)]; omega
  obtain ⟨A', q1, q2, q3, q4, q5, q6, q7⟩ := alloc_run (n := 32) (i := .allocObj 0 2 82) (s2 := s2) wr rm (by omega) hF hz i1 rfl rfl ⟨by decide, by decide, by decide, by decide⟩ us (by decide) k17.2 (by show [(A.s.reg 17, 32)] = _; rw [k17.2]) rfl (by unfold Gcp.szs; rw [UInt64.ofNat_toNat, hd]; rfl) (fun _ => by rw [hd]; unfold Gcp.Hdr; decide) fun _ h => nomatch h
  refine ⟨A', kAfter (.allocObj 0 2 82) K, q2, q3, q4, ⟨fun y hy => (q5 y hy).trans ?_, q6⟩, ?_, ?_, ?_, q7⟩
  · show zeroW (Mvmproof.write64 A.s.mem (A.s.reg 17) 594) (A.s.reg 17 + 8) 3 _ = _; rw [k17.2]
  · refine ⟨by unfold kAfter kdef kO kalloc; simp [defs], ?_⟩
    rw [q1]; show A.s.reg 17 + 9 = _; rw [k17.2]
  · refine ⟨by unfold kAfter kdef kO kalloc; simp [defs], ?_⟩
    rw [q1]; show A.s.reg 17 + UInt64.ofNat 32 = _; rw [k17.2]; rfl
  · intro v n1 n2 n3 kv
    refine ⟨by unfold kAfter kdef kO kalloc; simp [kv, n3], ?_⟩
    rw [q1]
    show (if v = 17 then _ else if v = 0 then _ else A.s.reg v) = _
    rw [if_neg n2, if_neg n1]

theorem FrK.cons {A' : Act} {K' : Nat → Bool} {kn : Nat → Bool} {m : Nat} {sg : Nat → UInt64} {va' : UInt64} (h : FrK A K kn m sg va vl) (st : A'.stack = A.stack) (sl : A'.slot = A.slot) (r17 : K' 17 = false ∧ A'.s.reg 17 = va')
    (r18 : K' 18 = false ∧ A'.s.reg 18 = A.s.reg 18) (r19 : K' 19 = false ∧ A'.s.reg 19 = A.s.reg 19) : FrK A' K' kn m sg va' vl :=
  ⟨st.trans h.st, fun i hi => by rw [sl]; exact h.sl i hi, r17, ⟨r18.1, r18.2.trans h.r18.2⟩, ⟨r19.1, r19.2.trans h.r19.2⟩⟩
end

/-! ## The list and the closure -/
section
variable {ι : Type} [DecidableEq ι] {S : Sys ι}

/-- The list `e`, `(id cd)`. -/
structure Lst (E : Env) (W : UInt64 → Prop) (o : Obj) (fs : UInt64) (M : Nat → UInt8) (e id cd : UInt64) : Prop where
  car : Car E W o fs M e id
  cdr : ∃ l, Cdr E W o fs M e l ∧ Car E W o fs M l cd ∧ Cdr E W o fs M l nilWord
/-- The closure `w` over it, `cw` its code's address. -/
structure Clo (E : Env) (W : UInt64 → Prop) (o : Obj) (fs : UInt64) (M : Nat → UInt8) (w cw id cd e : UInt64) : Prop where
  vc : Vc E W o fs M w 594
  code : Wd E W fs M (w + 7) 8 cw
  env : Wd E W fs M (w + 15) 8 e
  lst : Lst E W o fs M e id cd

section
variable {E : Env} {W W' W0 W1 Ch : UInt64 → Prop} {G : Gc} {o o' : Obj} {fs : UInt64} {M M' : Nat → UInt8} {X : List UInt64} {ρ : UInt64 → UInt64}
theorem Wd.mono {a v : UInt64} {n : Nat} (h : Wd E W fs M a n v) (hW : ∀ y, W' y → W y) (hM : ∀ y : UInt64, ¬ W y → ¬ CcW fs y → M' y.toNat = M y.toNat) : Wd E W' fs M' a n v :=
  ⟨fun i hi => ⟨(h.1 i hi).1, (h.1 i hi).2.1, fun q => (h.1 i hi).2.2 (hW _ q)⟩, (readZ_congr fun i hi => hM _ (h.1 i hi).2.2 (h.1 i hi).2.1).trans h.2⟩
variable (hW : ∀ y, W' y → W y) (hM : ∀ y : UInt64, ¬ W y → ¬ CcW fs y → M' y.toNat = M y.toNat)
include hW hM
theorem Car.mono {a v : UInt64} (h : Car E W o fs M a v) : Car E W' o fs M' a v := { h with at_ := Wd.mono h.at_ hW hM }
theorem Cdr.mono {a v : UInt64} (h : Cdr E W o fs M a v) : Cdr E W' o fs M' a v := { h with at_ := Wd.mono h.at_ hW hM }
theorem Lst.mono {e id cd : UInt64} (h : Lst E W o fs M e id cd) : Lst E W' o fs M' e id cd := ⟨Car.mono hW hM h.car, h.cdr.imp fun _ q => ⟨Cdr.mono hW hM q.1, Car.mono hW hM q.2.1, Cdr.mono hW hM q.2.2⟩⟩
theorem Clo.mono {w cw id cd e : UInt64} (h : Clo E W o fs M w cw id cd e) : Clo E W' o fs M' w cw id cd e :=
  ⟨{ h.vc with hdr := Wd.mono h.vc.hdr hW hM }, Wd.mono h.code hW hM, Wd.mono h.env hW hM, Lst.mono hW hM h.lst⟩
omit hW hM

variable (T : Tr X Ch W0 W1 M M' ρ E W W' G o o' fs)
include T
theorem _root_.Mvmproof.Co.Tr.lst {e id cd : UInt64} (h : Lst E W o fs M e id cd) (l : Lk o X W0 M e) : Lst E W' o' fs M' (ρ e) (ρ id) (ρ cd) := by
  obtain ⟨x, h1, h2, h3⟩ := h.cdr
  obtain ⟨g1, l1⟩ := T.cdr h1 l
  exact ⟨(T.car h.car l).1, ρ x, g1, (T.car h2 l1).1, by have := (T.cdr h3 l1).1; rwa [T.nil] at this⟩
theorem _root_.Mvmproof.Co.Tr.clo {w cw id cd e : UInt64} (h : Clo E W o fs M w cw id cd e) (l : Lk o X W0 M w) (lw : cw &&& 7 ≠ 1) : Clo E W' o' fs M' (ρ w) cw (ρ id) (ρ cd) (ρ e) := by
  have c := (T.el (i := 0) h.vc l (by decide) rfl h.code).1
  obtain ⟨d, l2⟩ := T.el (i := 1) h.vc l (by decide) rfl h.env
  rw [T.C.low lw] at c
  exact ⟨T.vc h.vc l, c, d, T.lst h.lst l2⟩
end

variable {j : ι} {c : Bc} {κ : Nat → Ans} {s : Stt} {l : List Ev} {M M' : Nat → UInt8} {va vl v : UInt64}

/-- A word of a new object, once the free part starts above it. -/
theorem wd_new (hS : S.Ok) (bk : BcOk S j c) {n m : Nat} (hn : S.h0 ≤ n) (hm : m ≤ S.h1) {x v : UInt64} (h1 : n ≤ x.toNat) (h2 : x.toNat + 8 ≤ m) (h3 : x.toNat < 2 ^ 61) (hv : readZ M x 8 = v) :
    Wd (S.Y.env j κ) (S.Wm c m) (S.Y.fs j) M x 8 v ∧ S.Hb x := by
  have k : ∀ i : Nat, i < 8 → S.Hb (x + i.toUInt64) ∧ ¬ S.Um c m (x + i.toUInt64) := fun i hi => by
    have e := at_ (va := x) (i := i) (by omega) h3
    exact um_new hS bk hn hm (by omega) (by omega)
  refine ⟨⟨fun i hi => ⟨Lay.env_O.mpr (Classical.not_not.mp fun q => (k i hi).2 (.inl q)), fun q => (k i hi).2 (.inr (.inl (.inl ⟨j, q⟩))), fun q => (k i hi).2 (.inr q)⟩, hv⟩, ?_⟩
  have := (k 0 (by decide)).1
  rwa [show ((0 : Nat).toUInt64) = 0 from rfl, UInt64.add_zero] at this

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

/-- And but for the bytes `B`, the bitmaps'. -/
def OfB (B : UInt64 → Prop) (fs : UInt64) (M' M : Nat → UInt8) (lo hi : Nat) : Prop := ∀ y : UInt64, ¬ CcW fs y → ¬ (lo ≤ y.toNat ∧ y.toNat < hi) → ¬ B y → M' y.toNat = M y.toNat
theorem Of.trB {B : UInt64 → Prop} {fs : UInt64} {M'' M' M : Nat → UInt8} {a b a' b' lo hi : Nat} (h : Of fs M'' M' a b) (h' : OfB B fs M' M a' b') (c : ∀ n, a ≤ n ∧ n < b ∨ a' ≤ n ∧ n < b' → lo ≤ n ∧ n < hi) : OfB B fs M'' M lo hi :=
  fun y h1 h2 h3 => (h y h1 fun q => h2 (c _ (.inl q))).trans (h' y h1 (fun q => h2 (c _ (.inr q))) h3)

/-- A stretch of moves, in a running coroutine. -/
theorem mv_go {P : Prog} {A : Act} {K : Nat → Bool} {F : Fn} {f z m m' : Nat} {sg sg' : Nat → UInt64} {Y : UInt64 → Prop} (C : Cur S j c κ s l A.s.mem A.w (A.s.reg 17) (A.s.reg 18)) (bk : BcOk S j c) (md : (S.gp j).md = 2) (al : (S.Y.lo j + z) % 8 = 0) (sb : A.sb = S.sb j)
    (hF : P.fn f = some F) (hz : Fits F.n A.stack.length z) (h : FrK A K kE m sg (A.s.reg 17) (A.s.reg 18))
    {l' : List (Nat × T)} (hl : ∀ q ∈ l', K q.1 = false ∧ A.s.reg q.1 = q.2.w (rv (Lp sg) A)) {fuel pc pe : Nat} {t : Run} (hs : Sy.run [] (sumOf []) F fuel pc (syK F.n l' kE m) [] = t)
    (e1 : Pl t pe) (z4 : 4000 ≤ z) (hsg : ∀ i, i < 8 → sg' i = sg i) (hst : ∃ es : List T, t.2.1.st = es.map some ∧ es.map (·.w (rv (Lp sg) A)) = (List.range m').map fun i => sg' (300 + i)) :
    ∃ A' K', Go S j c κ s l P z f Y S.e _root_.id pc A K pe A' K' ∧ FrK A' K' kE m' sg' (A'.s.reg 17) (A'.s.reg 18) ∧ Fits F.n m' z ∧ ∀ v e, gr t.2.1.r v = some e → K' v = false ∧ A'.s.reg v = e.w (rv (Lp sg) A) := by
  have fs : A.sb.fs = S.Y.fs j := by rw [sb]; rfl
  obtain ⟨A', K', f', sm, ft, m, r, g⟩ := pl_run (E := S.Y.env j κ) (gc := S.gc) hF (by rw [fs]; exact (C.hb bk md).cx.cc) h hl hs (e1.up z4) kE8 hsg hst
  rw [fs] at m
  have r17 := f'.r17.2; have r18 := f'.r18.2
  refine ⟨A', K', C.go bk al hF hz (fun y hy => m y hy) sm r17 r18 r, ?_, ft, g⟩
  rw [r17, r18]; exact f'

/-- The object made, its room checked: the environment is slot 300, the code's address slot 301. -/
theorem clo_tail {P : Prog} {A : Act} {K : Nat → Bool} {z : Nat} {sg : Nat → UInt64} {Y : UInt64 → Prop} (C : Cur S j c κ s l A.s.mem A.w (A.s.reg 17) (A.s.reg 18)) (bk : BcOk S j c) (md : (S.gp j).md = 2) (al : (S.Y.lo j + z) % 8 = 0) (sb : A.sb = S.sb j)
    (hF : P.fn Progv.coRun = some coRunF) (hz : 4000 ≤ z) (h : FrK A K kE 2 sg (A.s.reg 17) (A.s.reg 18)) (lt : (A.s.reg 17).toNat + 32 < (A.s.reg 18).toNat) :
    ∃ e A' K', Go S j c κ s l P z Progv.coRun Y e _root_.id 280 A K 286 A' K' ∧ FrK A' K' kE 0 sg (A'.s.reg 17) (A'.s.reg 18) ∧ K' 0 = false ∧ readZ A'.s.mem (S.Y.fs j + nargsA) 4 = 1 ∧
      Vc (S.Y.env j κ) ((S.at e).Wm c (A'.s.reg 17).toNat) e.ob (S.Y.fs j) A'.s.mem (A'.s.reg 0) 594 ∧ Wd (S.Y.env j κ) ((S.at e).Wm c (A'.s.reg 17).toNat) (S.Y.fs j) A'.s.mem (A'.s.reg 0 + 7) 8 (sg 301) ∧
      Wd (S.Y.env j κ) ((S.at e).Wm c (A'.s.reg 17).toNat) (S.Y.fs j) A'.s.mem (A'.s.reg 0 + 15) 8 (sg 300) := by
  have hS := C.ok
  have fs : A.sb.fs = S.Y.fs j := by rw [sb]; rfl
  have hh := C.hb bk md
  have rm := hh.rm; have wr := hh.cx.g.w; have cc : ∀ y, CcW (S.Y.fs j) y → (S.Y.env j κ).O y := hh.cx.cc
  have al16 := C.runs.all.2.al
  obtain ⟨va, eva⟩ : ∃ va, va = A.s.reg 17 := ⟨_, rfl⟩
  obtain ⟨vl, evl⟩ : ∃ vl, vl = A.s.reg 18 := ⟨_, rfl⟩
  rw [← eva] at al16
  rw [← eva, ← evl] at rm h lt
  have lo := rm.lo; have hi := rm.hi; have v1 := rm.va_; have v2 := rm.vl_
  have ft : ∀ {m}, m ≤ 7 → Fits coRunF.n m z := fun h => fits8 hF hz h
  have n8 : (va + 8).toNat = va.toNat + 8 := nt_add (by show _ + 8 < _; omega)
  have n9 : (va + 9).toNat = va.toNat + 9 := nt_add (by show _ + 9 < _; omega)
  have n16 : (va + 16).toNat = va.toNat + 16 := nt_add (by show _ + 16 < _; omega)
  have n24 : (va + 24).toNat = va.toNat + 24 := nt_add (by show _ + 24 < _; omega)
  have n32 : (va + 32).toNat = va.toNat + 32 := nt_add (by show _ + 32 < _; omega)
  -- the object
  obtain ⟨A7, K7, st7, sl7, s7, m7, o0, o17, kp7, g7⟩ := alloc_op (pc := 280) (A := A) (K := K) (by rw [fs]; exact wr) (by rw [fs]; exact rm) lt hF (by rw [h.st]; exact ft (by simp)) rfl h.r17
  have f7 := h.cons st7 sl7 o17 (kp7 18 (by decide) (by decide) (by decide) h.r18.1) (kp7 19 (by decide) (by decide) (by decide) h.r19.1)
  have fs7 : A7.sb.fs = S.Y.fs j := by rw [s7.sb, fs]
  have M7 : OfB S.Bb (S.Y.fs j) A7.s.mem A.s.mem va.toNat (va.toNat + 32) := fun y _ h2 h3 => by
    have := toNat_lt64 y
    rw [m7.1 y h3, zeroW_other _ _ _ _ (by rw [UInt64.toNat_sub, n8]; omega), write64_other _ _ _ _ (by rw [UInt64.toNat_sub]; omega)]
  have e0 : readZ A7.s.mem va 8 = 594 := by
    refine (readZ_congr fun i hi => m7.1 _ (rm.bm.hp _ (by rw [at_ (by omega) v1]; omega) (by rw [at_ (by omega) v1]; omega)).2.2.2).trans ?_
    refine (readZ_congr fun i hi => zeroW_other _ _ _ _ ?_).trans (rd_same _ _)
    rw [UInt64.toNat_sub, n8, nt_add (by rw [toU32 (by omega)]; omega), toU32 (by omega)]; omega
  -- the environment
  obtain ⟨b0, b1, b2, b3⟩ := cl4_
  obtain ⟨A8, K8, f8, s8, -, m8, g8, q8⟩ := pl_run (E := S.Y.env j κ) (gc := S.gc) (z := z) (m' := 1) (sg' := upd sg 300 (sg 301)) (fuel := 1) (pc := 281) hF (by rw [fs7]; exact cc) f7 (l := [(0, .x 0)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨o0.1, rfl⟩)
    (by kernel_rfl) (b0.up hz) kE8 (fun i hi => upd_ne (by omega)) ⟨[.x 401], b1, congrArg (· :: []) ((congrArg Prod.fst (rv_slot (Λ := Lp sg) (i := 301) Lp.slot)).trans upd_eq.symm)⟩
  rw [fs7] at m8
  have fs8 : A8.sb.fs = S.Y.fs j := by rw [s8.sb, fs7]
  have t5 := q8 5 _ b2; have t0 := q8 0 _ b3
  have t5' : A8.s.reg 5 = sg 300 := t5.2.trans (congrArg Prod.fst (rv_slot (Λ := Lp sg) (i := 300) Lp.slot))
  have t0' : A8.s.reg 0 = va + 9 := t0.2.trans o0.2
  have M8 : Of (S.Y.fs j) A8.s.mem A7.s.mem va.toNat va.toNat := fun y hy _ => m8 y hy
  have M8' : OfB S.Bb (S.Y.fs j) A8.s.mem A.s.mem va.toNat (va.toNat + 32) := M8.trB M7 (by omega)
  have a24 : va + 9 + UInt64.ofNat (8 * 1 + 7) = va + 24 := by simp only [UInt64.add_assoc]; rfl
  have a16 : va + 9 + UInt64.ofNat (8 * 0 + 7) = va + 16 := by simp only [UInt64.add_assoc]; rfl
  have hW : ∀ y : UInt64, S.h0 ≤ y.toNat → y.toNat < S.h1 → S.W j y := rm.w
  have own : ∀ {a : UInt64} {n : Nat}, n + 8 ≤ 32 → a.toNat = va.toNat + n → ∀ i : Nat, i < 8 → S.W j (a + i.toUInt64) := fun hn ha i hi => by
    have e := at_ (va := _) (i := i) (by omega) (show UInt64.toNat _ < 2 ^ 61 by rw [ha]; omega)
    exact hW _ (by omega) (by omega)
  have card : ∀ {M : Nat → UInt8} {a t v : UInt64} {n : Nat}, OfB S.Bb (S.Y.fs j) M A.s.mem va.toNat (va.toNat + 32) → n < 32 → a.toNat = va.toNat + n → S.gc = true →
      CardIn (S.Y.env j κ).G M a ∧ Guarded (S.Y.env j κ) M (S.Y.fs j) (guardLets M (S.Y.fs j) t v = true) := fun hM hn ha g =>
    Sys.Room.grd hS (C.runs.all.2.tabs g) (fun y _ hy hw => hM y hy (fun q => hw (hW y (by omega) (by omega))) fun q => hw (rm.bm.w y q)) (hS.new ⟨by omega, by omega⟩) _ _
  obtain ⟨A9, r9, st9, sl9, s9, m9, g9⟩ := objset_run (E := S.Y.env j κ) (gc := S.gc) (W := S.W j) (z := z) (idx := 1) (pc := 282) (by rw [fs8]; exact wr) hF (by rw [f8.st]; exact ft (by simp)) rfl (by decide) ⟨t0.1, t0'⟩ ⟨t5.1, t5'⟩
    (by rw [a24]; exact own (by decide) n24) (by rw [a24, fs8]; exact card M8' (by decide) n24)
  rw [a24] at m9
  have f9 := f8.cons st9 sl9 (K' := K8) (va' := va + 32) ⟨f8.r17.1, by rw [r9]; exact f8.r17.2⟩ ⟨f8.r18.1, by rw [r9]⟩ ⟨f8.r19.1, by rw [r9]⟩
  have fs9 : A9.sb.fs = S.Y.fs j := by rw [s9.sb, fs8]
  have M9 : Of (S.Y.fs j) A9.s.mem A8.s.mem (va.toNat + 16) (va.toNat + 32) := fun y _ h2 => by
    have := toNat_lt64 y
    rw [m9, write64_other _ _ _ _ (by rw [UInt64.toNat_sub, n24]; omega)]
  have e24 : readZ A9.s.mem (va + 24) 8 = sg 300 := by rw [m9]; exact rd_same _ _
  -- the code
  obtain ⟨b0, b1, b2, b3⟩ := cl5_
  obtain ⟨A10, K10, f10, s10, -, m10, g10, q10⟩ := pl_run (E := S.Y.env j κ) (gc := S.gc) (z := z) (m' := 0) (sg' := sg) (fuel := 1) (pc := 283) hF (by rw [fs9]; exact cc) f9 (l := [(0, .x 0)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨t0.1, rfl⟩)
    (by kernel_rfl) (b0.up hz) kE8 (fun i hi => (upd_ne (by omega)).symm) ⟨[], b1, rfl⟩
  rw [fs9] at m10
  have fs10 : A10.sb.fs = S.Y.fs j := by rw [s10.sb, fs9]
  have u5 := q10 5 _ b2; have u0 := q10 0 _ b3
  have u5' : A10.s.reg 5 = sg 301 := u5.2.trans ((congrArg Prod.fst (rv_slot (Λ := Lp (upd sg 300 (sg 301))) (i := 300) Lp.slot)).trans (show upd sg 300 (sg 301) 300 = _ from upd_eq))
  have u0' : A10.s.reg 0 = va + 9 := u0.2.trans ((congrFun r9 0).trans t0')
  have M10 : Of (S.Y.fs j) A10.s.mem A9.s.mem va.toNat va.toNat := fun y hy _ => m10 y hy
  have M10' : OfB S.Bb (S.Y.fs j) A10.s.mem A.s.mem va.toNat (va.toNat + 32) := M10.trB (M9.trB (lo := va.toNat) (hi := va.toNat + 32) M8' (by omega)) (by omega)
  obtain ⟨A11, r11, st11, sl11, s11, m11, g11⟩ := objset_run (E := S.Y.env j κ) (gc := S.gc) (W := S.W j) (z := z) (idx := 0) (pc := 284) (by rw [fs10]; exact wr) hF (by rw [f10.st]; exact ft (by simp)) rfl (by decide) ⟨u0.1, u0'⟩ ⟨u5.1, u5'⟩
    (by rw [a16]; exact own (by decide) n16) (by rw [a16, fs10]; exact card M10' (by decide) n16)
  rw [a16] at m11
  have f11 := f10.cons st11 sl11 (K' := K10) (va' := va + 32) ⟨f10.r17.1, by rw [r11]; exact f10.r17.2⟩ ⟨f10.r18.1, by rw [r11]⟩ ⟨f10.r19.1, by rw [r11]⟩
  have fs11 : A11.sb.fs = S.Y.fs j := by rw [s11.sb, fs10]
  have M11 : Of (S.Y.fs j) A11.s.mem A10.s.mem (va.toNat + 16) (va.toNat + 24) := fun y _ h2 => by
    have := toNat_lt64 y
    rw [m11, write64_other _ _ _ _ (by rw [UInt64.toNat_sub, n16]; omega)]
  have e16 : readZ A11.s.mem (va + 16) 8 = sg 301 := by rw [m11]; exact rd_same _ _
  -- the count of arguments
  obtain ⟨A12, f12, m12, s12, r12, -, na, g12⟩ := nargsK (E := S.Y.env j κ) (P := P) (gc := S.gc) (n := 1) (a := 285) (z := z) hF (ft (Nat.zero_le _)) (by rw [fs11]; exact cc) (by decide) rfl f11
  rw [fs11] at m12 na
  have M12 : Of (S.Y.fs j) A12.s.mem A11.s.mem va.toNat va.toNat := fun y hy _ => m12 y hy
  have sq := ((((s7.trans s8).trans s9).trans s10).trans s11).trans s12
  -- the words at the end
  have nc : ∀ {a : UInt64} {n : Nat}, n + 8 ≤ 32 → a.toNat = va.toNat + n → ∀ i : Nat, i < 8 → ¬ CcW (S.Y.fs j) (a + i.toUInt64) := fun hn ha i hi => (wr _ (own hn ha i hi)).2.1
  have k9 : Of (S.Y.fs j) A12.s.mem A9.s.mem (va.toNat + 16) (va.toNat + 24) := M12.tr (M11.tr (lo := va.toNat + 16) (hi := va.toNat + 24) M10 (by omega)) (by omega)
  have k7 : Of (S.Y.fs j) A12.s.mem A7.s.mem (va.toNat + 16) (va.toNat + 32) := k9.tr (M9.tr (lo := va.toNat + 16) (hi := va.toNat + 32) M8 (by omega)) (by omega)
  have k0 : OfB S.Bb (S.Y.fs j) A12.s.mem A.s.mem va.toNat (va.toNat + 32) := M12.trB (M11.trB (lo := va.toNat) (hi := va.toNat + 32) M10' (by omega)) (by omega)
  have r0 : A12.s.reg 0 = va + 9 := by rw [r12, r11]; exact u0'
  have w0 : readZ A12.s.mem va 8 = 594 := (rdk k7 (nc (by decide) (n := 0) rfl) (by omega) (.inl (by omega))).trans e0
  have w1 : readZ A12.s.mem (va + 16) 8 = sg 301 := (rdk (lo := va.toNat) (hi := va.toNat) (fun y hy h => M12 y hy h) (nc (by decide) n16) (by omega) (.inr (by omega))).trans e16
  have w2 : readZ A12.s.mem (va + 24) 8 = sg 300 := (rdk k9 (nc (by decide) n24) (by omega) (.inr (by omega))).trans e24
  have mk7 : S.gc = true → Gcp.Mkd S.G.bm S.e.d (fun k y => S.e.ob k y ∨ k = false ∧ y = va) A7.s.mem (va.toNat + 32) S.h1 := fun g =>
    ⟨(m7.2 g).1.mks, fun k y q => q.elim ((m7.2 g).1.ob k y) fun ⟨a, b⟩ => by rw [a, b]; exact (m7.2 g).2⟩
  have mk12 : S.gc = true → Gcp.Mkd S.G.bm S.e.d (fun k y => S.e.ob k y ∨ k = false ∧ y = va) A12.s.mem (va.toNat + 32) S.h1 := fun g => (mk7 g).sameU rm.bm.sep.ok
    (fun b hb => (readZ_8 _ _).symm.trans ((readZ_congr fun i hi => k7 _ (rm.cf b hb i hi).1 fun q => (rm.cf b hb i hi).2 (hW _ (by omega) (by omega))).trans (readZ_8 _ _)))
    (fun y hy => k7 y ((hS.bb hy).2.2.2.2 j) fun q => (rm.bm.hp y (by omega) (by omega)).2.2.2 hy) fun y hy => k7 y ((hS.hb (hS.cgh (C.runs.all.2.cg g) y ((mk7 g).mks.fst hy))).2.1 j) fun q => by
      obtain ⟨x, k, m, a1, a2⟩ := hy
      have me := (mk7 g).ob false va (.inr ⟨rfl, rfl⟩)
      have sz : Gcp.szs A7.s.mem va.toNat false = 32 := by unfold Gcp.szs; rw [UInt64.ofNat_toNat, ← readZ_8, e0]; rfl
      have := m.1.1
      by_cases c : x = va.toNat
      · omega
      · have dj := (mk7 g).mks.dj _ _ _ _ m me c
        have := (mk7 g).mks.free _ _ m; have := (mk7 g).mks.rng; have := (mk7 g).mks.obj _ _ m; have := Gcp.szs16 A7.s.mem x k
        rw [sz] at dj; omega
  have r17 := f12.r17.2; have r18 := f12.r18.2
  have nw : ∀ {x v : UInt64} {o : Nat}, x.toNat = va.toNat + o → o + 8 ≤ 32 → readZ A12.s.mem x 8 = v → Wd (S.Y.env j κ) (S.Wm c (va + 32).toNat) (S.Y.fs j) A12.s.mem x 8 v ∧ S.Hb x := fun hx ho hv =>
    wd_new hS bk lo (by omega) (by omega) (by omega) (by omega) hv
  have G := C.goM (Y := Y) (pc' := 286) (K' := K10) bk al hF (by rw [h.st]; exact ft (by simp)) (n := 32) (.inr ⟨by rw [← eva, ← evl]; omega, by decide, by decide⟩) (fun g _ => by rw [← eva, n32]; exact ⟨(mk12 g).mks, fun k y q => (mk12 g).ob k y (.inl q)⟩) (fun y hy h3 h4 => k0 y hy (by rw [eva]; exact h3) h4) sq (by rw [r17, eva]) (by rw [r18, evl])
      (fun R hR => g7 R (g8 R (g9 R (g10 R (g11 R (g12 R hR))))))
  refine ⟨S.emk A12.s.mem, A12, K10, G.trans (G.cur.goK (S := S.at S.e) (Y := fun _ => True) bk al hF (by rw [f12.st]; exact ft (by simp))) fun _ _ => trivial, by rw [r17, r18]; exact f12, u0.1, na, ?_, ?_, ?_⟩
  · rw [r17, r0]
    have q := nw (o := 0) rfl (by decide) w0
    have e9 : va + 9 - 9 = va := UInt64.add_sub_cancel _ _
    exact ⟨UInt64.toNat_inj.mp (by rw [and15, n9]; show _ = 9; omega), by rw [e9]; exact q.1, by unfold boxed; decide, by rw [e9]; exact ⟨q.2, fun g => (mk12 g).ob false va (.inr ⟨rfl, rfl⟩)⟩⟩
  · rw [r17, r0, show va + 9 + 7 = va + 16 by rw [UInt64.add_assoc]; rfl]; exact (nw n16 (by decide) w1).1
  · rw [r17, r0, show va + 9 + 15 = va + 24 by rw [UInt64.add_assoc]; rfl]; exact (nw n24 (by decide) w2).1

/-- What `%co-run` knows where the closure is made: its callers' words, and its own slots. -/
def Fk (sg : Nat → UInt64) (A : Act) (x : UInt64) : Prop := some x ∈ A.up ∨ ∃ i, kE i = true ∧ x = sg i
section
variable {P : Prog} {A A' : Act} {K K' : Nat → Bool} {z f pc pc' m : Nat} {sg sg' : Nat → UInt64} {e : Ep} {ρ : UInt64 → UInt64} {Y Y' : UInt64 → Prop}
theorem Fk.kn (h : FrK A K kE m sg va vl) {x : UInt64} (q : Fk sg A x) : Kn 8 K A x := by
  rcases q with q | ⟨i, hi, rfl⟩
  · exact .up q
  · exact .slot (kE8 i hi) (h.sl i hi)
theorem Fk.go (h : Go S j c κ s l P z f Y e ρ pc A K pc' A' K') (hsg : ∀ i, i < 8 → sg' i = ρ (sg i)) {x : UInt64} (q : Fk sg A x) : Fk sg' A' (ρ x) := by
  rcases q with q | ⟨i, hi, rfl⟩
  · exact .inl (by rw [h.up]; exact List.mem_map.mpr ⟨_, q, rfl⟩)
  · exact .inr ⟨i, hi, (hsg i (kE8 i hi)).symm⟩
theorem _root_.Mvmproof.Co.Entry.Go.weak (h : Go S j c κ s l P z f Y e ρ pc A K pc' A' K') (hY : ∀ x, Y' x → Y x) : Go S j c κ s l P z f Y' e ρ pc A K pc' A' K' :=
  { h with stp := fun X hX => h.stp X fun w hw => hY w (hX w hw) }
theorem FrK.gc (h : FrK A K kE m sg va vl) (st : A'.stack = A.stack.map (Option.map ρ)) (sl : ∀ i, A'.slot i = (A.slot i).map ρ) (k : K' 17 = false ∧ K' 18 = false) (r19 : K' 19 = false ∧ A'.s.reg 19 = A.s.reg 19) :
    FrK A' K' kE m (fun i => ρ (sg i)) (A'.s.reg 17) (A'.s.reg 18) :=
  ⟨by rw [st, h.st, List.map_map]; rfl, fun i hi => by rw [sl, h.sl i hi]; rfl, ⟨k.1, rfl⟩, ⟨k.2, rfl⟩, ⟨r19.1, r19.2.trans h.r19.2⟩⟩
end

/-- **The closure made.** -/
theorem clo_run {P : Prog} {A : Act} {K : Nat → Bool} {z : Nat} {sg : Nat → UInt64} {cw : UInt64} (C : Cur S j c κ s l A.s.mem A.w (A.s.reg 17) (A.s.reg 18)) (bk : BcOk S j c) (md : (S.gp j).md = 2) (al : (S.Y.lo j + z) % 8 = 0) (sb : A.sb = S.sb j)
    (hF : P.fn Progv.coRun = some coRunF) (hz : 4000 ≤ z) (h : FrK A K kE 0 sg (A.s.reg 17) (A.s.reg 18)) (pw : P.ptr cw = some 5454) (lw : cw &&& 7 ≠ 1) (n0 : sg 0 &&& 7 ≠ 1 ∧ Gcp.Nf S.G.bm (sg 0)) (n4 : Gcp.Nf S.G.bm (sg 4)) :
    Quit S P j z κ s Progv.coRun 269 A K ∨
    ∃ e ρ A' K' env, Go S j c κ s l P z Progv.coRun (Fk sg A) e ρ 269 A K 286 A' K' ∧ FrK A' K' kE 0 (fun i => ρ (sg i)) (A'.s.reg 17) (A'.s.reg 18) ∧ K' 0 = false ∧ readZ A'.s.mem (S.Y.fs j + nargsA) 4 = 1 ∧
      Clo (S.Y.env j κ) ((S.at e).Wm c (A'.s.reg 17).toNat) e.ob (S.Y.fs j) A'.s.mem (A'.s.reg 0) cw (ρ (sg 0)) (ρ (sg 4)) env := by
  have ft : ∀ {m}, m ≤ 7 → Fits coRunF.n m z := fun h => fits8 hF hz h
  have fz : ∀ {A : Act} {K m sg va vl}, FrK A K kE m sg va vl → m ≤ 7 → Fits coRunF.n A.stack.length z := fun h hm => by rw [h.st, List.length_map, List.length_range]; exact ft hm
  -- the code's address
  obtain ⟨A1, eA1⟩ : ∃ A1 : Act, A1 = { A with s := (A.s.set 5 cw).clobber } := ⟨_, rfl⟩
  have ks : ∀ v, K v = false → v ≠ 5 → kFn 5 K v = false := fun v k _ => by unfold kFn; simp [k, spilled]
  have r17 : A1.s.reg 17 = A.s.reg 17 := by rw [eA1]; rfl
  have r18 : A1.s.reg 18 = A.s.reg 18 := by rw [eA1]; rfl
  have f1 : FrK A1 (kFn 5 K) kE 0 sg (A1.s.reg 17) (A1.s.reg 18) := by
    rw [eA1]; exact ⟨h.st, h.sl, ⟨ks _ h.r17.1 (by decide), rfl⟩, ⟨ks _ h.r18.1 (by decide), rfl⟩, ⟨ks _ h.r19.1 (by decide), h.r19.2⟩⟩
  have r5 : kFn 5 K 5 = false ∧ A1.s.reg 5 = cw := ⟨by unfold kFn; simp, by rw [eA1]; rfl⟩
  have G1 : Go S j c κ s l P z Progv.coRun (Fk sg A) S.e _root_.id 269 A K 270 A1 (kFn 5 K) :=
    C.go bk al hF (fz h (by decide)) (fun y _ => by rw [eA1]; rfl) (by rw [eA1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) r17 r18 fun R hR =>
      .fnAddr hF (fz h (by decide)) rfl (by decide) pw (by rw [eA1] at hR; exact hR)
  clear eA1
  -- pushed; the condition
  obtain ⟨a0, a1, a2, a3⟩ := cl1_
  obtain ⟨A2, K2, G2, f2, -, q2⟩ := mv_go (Y := Fk sg A1) (m' := 1) (sg' := upd sg 300 cw) (fuel := 3) (pc := 270) G1.cur bk md al (G1.sb.trans sb) hF (fz f1 (by decide)) f1 (l' := [(5, .x 5)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨r5.1, rfl⟩)
    (by kernel_rfl) a0 hz (fun i hi => upd_ne (by omega)) ⟨[.x 5], a1, congrArg (· :: []) (r5.2.trans upd_eq.symm)⟩
  have x5 := q2 5 _ a2; have x6 := q2 6 _ a3
  have x5' : A2.s.reg 5 = nilWord := x5.2
  have x6' : A2.s.reg 6 = sg 4 := x6.2.trans (congrArg Prod.fst (rv_slot (Λ := Lp sg) (i := 4) Lp.slot))
  have G12 := G1.trans G2 fun x q => Fk.go G1 (fun _ _ => rfl) q
  -- a cons
  rcases cons_S (d := 5) (a := 6) (b := 5) (pc := 273) G12.cur bk md al (G12.sb.trans sb) hF (fz f2 (by decide)) rfl rfl (by decide) (by decide) f2.r17.1 f2.r18.1 f2.r19 x6.1 x5.1 (fun _ => by rw [x6']; exact n4) with q | ⟨e3, ρ3, A3, K3, G3, st3, sl3, c5, k3, -, k19, ⟨car3, cdr3⟩⟩
  · exact .inl (G12.quit q)
  have f3 := f2.gc st3 sl3 k3 (k19 (by decide) f2.r19.1)
  have G13 := G12.trans G3 fun x q => Fk.kn f2 (Fk.go G12 (sg' := upd sg 300 cw) (fun i hi => upd_ne (by omega)) q)
  rw [x5', (G3.stp [] fun _ h => nomatch h).nil] at cdr3
  rw [x6'] at car3
  have b3 := bk.at e3
  have cw3 : ρ3 cw = cw := (G3.stp [] fun _ h => nomatch h).low lw
  -- the id
  obtain ⟨b0, b1, b2, b3'⟩ := cl2_
  obtain ⟨A4, K4, G4, f4, -, q4⟩ := mv_go (Y := fun _ => True) (m' := 1) (sg' := fun i => ρ3 (upd sg 300 cw i)) (fuel := 1) (pc := 275) G3.cur b3 md al (G13.sb.trans sb) hF (fz f3 (by decide)) f3 (l' := [(5, .x 5)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨c5, rfl⟩)
    (by kernel_rfl) b0 hz (fun i hi => rfl) ⟨[.x 400], b1, congrArg (· :: []) (congrArg Prod.fst (rv_slot (Λ := Lp fun i => ρ3 (upd sg 300 cw i)) (i := 300) Lp.slot))⟩
  have y5 := q4 5 _ b2; have y6 := q4 6 _ b3'
  have y5' : A4.s.reg 5 = A3.s.reg 5 := y5.2
  have y6' : A4.s.reg 6 = ρ3 (sg 0) := y6.2.trans (congrArg Prod.fst (rv_slot (Λ := Lp fun i => ρ3 (upd sg 300 cw i)) (i := 0) Lp.slot))
  have G14 := G13.trans G4 fun _ _ => trivial
  have T4 := (G4.stp [A3.s.reg 5] fun _ _ => trivial).tr j j κ
  have car4 := (T4.car car3 (.kn (by simp))).1
  have cdr4 := (T4.cdr cdr3 (.kn (by simp))).1
  -- the other cons
  rcases cons_S (d := 5) (a := 6) (b := 5) (pc := 276) G4.cur b3 md al (G14.sb.trans sb) hF (fz f4 (by decide)) rfl rfl (by decide) (by decide) f4.r17.1 f4.r18.1 f4.r19 y6.1 y5.1 (fun _ => by rw [y6', (G3.stp [] fun _ h => nomatch h).low n0.1]; exact n0.2) with q | ⟨e5, ρ5, A5, K5, G5, st5, sl5, d5, k5, -, k19, ⟨car5, cdr5⟩⟩
  · exact .inl (G14.quit q)
  have f5 := f4.gc st5 sl5 k5 (k19 (by decide) f4.r19.1)
  have G15 := G14.trans G5 fun x q => Fk.kn f4 (Fk.go G14 (fun i hi => congrArg ρ3 (upd_ne (by omega))) q)
  rw [y5'] at cdr5
  rw [y6'] at car5
  have b5 := bk.at e5
  have T5 := (G5.stp [A3.s.reg 5] fun x hx => by
    obtain rfl := List.mem_singleton.mp hx
    rw [← y5']; exact .reg (by decide) y5.1).tr j j κ
  have L5 : Lst (S.Y.env j κ) ((S.at e5).Wm c (A5.s.reg 17).toNat) e5.ob (S.Y.fs j) A5.s.mem (A5.s.reg 5) (ρ5 (ρ3 (sg 0))) (ρ5 (ρ3 (sg 4))) :=
    ⟨car5, _, cdr5, (T5.car car4 (.kn (by simp))).1, by have : Cdr _ _ _ _ _ _ (ρ5 nilWord) := (T5.cdr cdr4 (.kn (by simp))).1; rwa [T5.nil] at this⟩
  have cw5 : ρ5 cw = cw := (G5.stp [] fun _ h => nomatch h).low lw
  -- pushed
  obtain ⟨b0, b1⟩ := cl3_
  obtain ⟨sg5, hs5⟩ : ∃ sg5 : Nat → UInt64, sg5 = fun i => ρ5 (ρ3 (upd sg 300 cw i)) := ⟨_, rfl⟩
  rw [← hs5] at f5
  have s53 : sg5 300 = cw := by rw [hs5]; show ρ5 (ρ3 (upd sg 300 cw 300)) = _; rw [upd_eq, cw3, cw5]
  obtain ⟨A6, K6, G6, f6, -, -⟩ := mv_go (Y := fun _ => True) (m' := 2) (sg' := upd (upd sg5 301 cw) 300 (A5.s.reg 5)) (fuel := 1) (pc := 278) G5.cur b5 md al (G15.sb.trans sb) hF (fz f5 (by decide)) f5 (l' := [(5, .x 5)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨d5, rfl⟩)
    (by kernel_rfl) b0 hz (fun i hi => (upd_ne (by omega)).trans (upd_ne (by omega))) ⟨[.x 5, .x 400], b1, by
      show [A5.s.reg 5, ((rv (Lp sg5) A5).x (100 + 300)).1] = [A5.s.reg 5, cw]
      rw [rv_slot (Λ := Lp sg5) (sg := sg5) Lp.slot, s53]⟩
  have G16 := G15.trans G6 fun _ _ => trivial
  have L6 := ((G6.stp [A5.s.reg 5] fun _ _ => trivial).tr j j κ).lst L5 (.kn (by simp))
  -- the object's room
  rcases G6.cur.chk (P := P) (f := Progv.coRun) (pc := 279) (o := .gcCheckN 32 true) b5 md al (G16.sb.trans sb) hF (fz f6 (by decide)) rfl rfl ⟨by decide, by decide⟩ (fun v hv => by
      simp only [uses, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact f6.r17.1
      · exact f6.r18.1) ⟨f6.r17.1, f6.r18.1, f6.r19⟩ with q | ⟨e7, ρ7, A7, ck, lt, G7⟩
  · exact .inl (G16.quit q)
  have f7 := f6.ckd G6.cur.ok ck
  have f7' : FrK A7 (kAfter (.gcCheckN 32 true) K6) kE 2 (fun i => ρ7 (upd (upd sg5 301 cw) 300 (A5.s.reg 5) i)) (A7.s.reg 17) (A7.s.reg 18) := by
    have k : ∀ v, v ≠ 16 → K6 v = false → kAfter (.gcCheckN 32 true) K6 v = false := fun v n q => by unfold kAfter kdef; simp [defs, kO, kvr, n, q]
    exact ⟨f7.st, f7.sl, ⟨k _ (by decide) f7.r17.1, rfl⟩, ⟨k _ (by decide) f7.r18.1, rfl⟩, ⟨k _ (by decide) f7.r19.1, f7.r19.2⟩⟩
  have sgs : ∀ i, i < 8 → upd (upd sg5 301 cw) 300 (A5.s.reg 5) i = ρ5 (ρ3 (sg i)) := fun i hi => by rw [upd_ne (by omega), upd_ne (by omega), hs5]; exact congrArg (fun x => ρ5 (ρ3 x)) (upd_ne (by omega))
  have G17 := G16.trans G7 fun x q => Fk.kn f6 (Fk.go G16 sgs q)
  have L7 := ((G7.stp [A5.s.reg 5] fun x hx => by
    obtain rfl := List.mem_singleton.mp hx
    exact .st (i := 0) (by rw [f6.st]; exact congrArg some (congrArg some upd_eq))).tr j j κ).lst L6 (.kn (by simp))
  have cw7 : ρ7 cw = cw := (G7.stp [] fun _ h => nomatch h).low lw
  -- the object
  obtain ⟨e8, A8, K8, G8, f8, k0, na, vc, co, en⟩ := clo_tail (Y := fun _ => True) G7.cur (bk.at e7) md al (G17.sb.trans sb) hF hz f7' lt
  have G18 := G17.trans G8 fun _ _ => trivial
  have L8 := ((G8.stp [ρ7 (A5.s.reg 5)] fun _ _ => trivial).tr j j κ).lst L7 (.kn (by simp))
  refine .inr ⟨_, _, A8, K8, _, G18, ⟨f8.st, fun i hi => (f8.sl i hi).trans (congrArg (fun x => some (ρ7 x)) (sgs i (kE8 i hi))), f8.r17, f8.r18, f8.r19⟩, k0, na, vc, ?_, en, ?_⟩
  · rwa [show ρ7 (upd (upd sg5 301 cw) 300 (A5.s.reg 5) 301) = cw by rw [upd_ne (by decide), upd_eq, cw7]] at co
  · rw [upd_eq]; exact L8
end
end Mvmproof.Co.Catch
