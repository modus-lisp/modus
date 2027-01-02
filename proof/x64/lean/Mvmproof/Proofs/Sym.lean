import Mvmproof.Sym
import Mvmproof.Proofs.Tls

/-!
# What a run on symbols says of the spec's runs
-/
namespace Mvmproof
variable [Gca]

section fold
variable {ρ : Val}
theorem T.add'_ev (a b : T) : (T.add' a b).ev ρ = (T.add a b).ev ρ := by unfold T.add'; split <;> rfl
theorem T.sub'_ev (a b : T) : (T.sub' a b).ev ρ = (T.sub a b).ev ρ := by unfold T.sub'; split <;> rfl
theorem T.mul'_ev (a b : T) : (T.mul' a b).ev ρ = (T.mul a b).ev ρ := by unfold T.mul'; split <;> rfl
theorem T.and'_ev (a b : T) : (T.and' a b).ev ρ = (T.and a b).ev ρ := by unfold T.and'; split <;> rfl
theorem T.or'_ev (a b : T) : (T.or' a b).ev ρ = (T.or a b).ev ρ := by unfold T.or'; split <;> rfl
theorem T.xor'_ev (a b : T) : (T.xor' a b).ev ρ = (T.xor a b).ev ρ := by unfold T.xor'; split <;> rfl
theorem T.shl'_ev (a : T) (n : Nat) : (T.shl' a n).ev ρ = (T.shl a n).ev ρ := by unfold T.shl'; split <;> rfl
theorem T.shr'_ev (a : T) (n : Nat) : (T.shr' a n).ev ρ = (T.shr a n).ev ρ := by unfold T.shr'; split <;> rfl
theorem T.sar'_ev (a : T) (n : Nat) : (T.sar' a n).ev ρ = (T.sar a n).ev ρ := by unfold T.sar'; split <;> rfl

theorem T.add'_w (a b : T) : (T.add' a b).w ρ = a.w ρ + b.w ρ := congrArg Prod.fst (T.add'_ev a b)
theorem T.sub'_w (a b : T) : (T.sub' a b).w ρ = a.w ρ - b.w ρ := congrArg Prod.fst (T.sub'_ev a b)
theorem T.mul'_w (a b : T) : (T.mul' a b).w ρ = mulW (a.w ρ) (b.w ρ) := congrArg Prod.fst (T.mul'_ev a b)
theorem T.and'_w (a b : T) : (T.and' a b).w ρ = a.w ρ &&& b.w ρ := congrArg Prod.fst (T.and'_ev a b)
theorem T.or'_w (a b : T) : (T.or' a b).w ρ = a.w ρ ||| b.w ρ := congrArg Prod.fst (T.or'_ev a b)
theorem T.xor'_w (a b : T) : (T.xor' a b).w ρ = a.w ρ ^^^ b.w ρ := congrArg Prod.fst (T.xor'_ev a b)
theorem T.shl'_w (a : T) (n : Nat) : (T.shl' a n).w ρ = shlW (a.w ρ) n := congrArg Prod.fst (T.shl'_ev a n)
theorem T.shr'_w (a : T) (n : Nat) : (T.shr' a n).w ρ = shrW (a.w ρ) n := congrArg Prod.fst (T.shr'_ev a n)
theorem T.sar'_w (a : T) (n : Nat) : (T.sar' a n).w ρ = sarW (a.w ρ) n := congrArg Prod.fst (T.sar'_ev a n)
theorem T.k_w (w : UInt64) : (T.k w).w ρ = w := rfl
theorem T.x_w (i : Nat) : (T.x i).w ρ = (ρ.x i).1 := rfl
theorem T.ld_w (m a : T) (n : Nat) : (T.ld m a n).w ρ = readZ (m.mm ρ) (a.w ρ) n := rfl
theorem T.wr_mm (m a v : T) (n : Nat) : (T.wr m a v n).mm ρ = writeN (m.mm ρ) (a.w ρ) (v.w ρ) n := rfl
theorem T.mem_mm (i : Nat) : (T.mem i).mm ρ = (ρ.m i).2 := rfl

/-- What the variables stand for inside a callee. -/
def Val.sub1 (ρ : Val) (l : List T) (m : T) : Val :=
  ⟨fun i => (l.getD i (.x i)).ev ρ, fun i => if i = 0 then m.ev ρ else ρ.m i, ρ.I, ρ.F⟩

theorem T.sub1_ev (l : List T) (m : T) (t : T) : (t.sub1 l m).ev ρ = t.ev (ρ.sub1 l m) := by
  induction t with
  | x i => rfl
  | k w => rfl
  | mem i => unfold T.sub1; split <;> (rename_i h; simp [T.ev, Val.sub1, h])
  | add a b iha ihb => rw [T.sub1, T.add'_ev]; simp only [T.ev, iha, ihb]
  | sub a b iha ihb => rw [T.sub1, T.sub'_ev]; simp only [T.ev, iha, ihb]
  | mul a b iha ihb => rw [T.sub1, T.mul'_ev]; simp only [T.ev, iha, ihb]
  | and a b iha ihb => rw [T.sub1, T.and'_ev]; simp only [T.ev, iha, ihb]
  | or a b iha ihb => rw [T.sub1, T.or'_ev]; simp only [T.ev, iha, ihb]
  | xor a b iha ihb => rw [T.sub1, T.xor'_ev]; simp only [T.ev, iha, ihb]
  | shl a n iha => rw [T.sub1, T.shl'_ev]; simp only [T.ev, iha]
  | shr a n iha => rw [T.sub1, T.shr'_ev]; simp only [T.ev, iha]
  | sar a n iha => rw [T.sub1, T.sar'_ev]; simp only [T.ev, iha]
  | ld m a n ihm iha => rw [T.sub1]; simp only [T.ev, ihm, iha]
  | wr m a v n ihm iha ihv => rw [T.sub1]; simp only [T.ev, ihm, iha, ihv]
  | ap i a iha => rw [T.sub1]; simp only [T.ev, iha]; rfl

theorem T.sub1_w (l : List T) (m : T) (t : T) : (t.sub1 l m).w ρ = t.w (ρ.sub1 l m) := congrArg Prod.fst (T.sub1_ev l m t)
theorem T.sub1_mm (l : List T) (m : T) (t : T) : (t.sub1 l m).mm ρ = t.mm (ρ.sub1 l m) := congrArg Prod.snd (T.sub1_ev l m t)

theorem C.sub1_holds (l : List T) (m : T) {E : Env} {gc : Bool} {fs : UInt64} (c : C) :
    (c.sub1 l m).holds ρ E gc fs ↔ c.holds (ρ.sub1 l m) E gc fs := by
  have hI : (ρ.sub1 l m).I = ρ.I := rfl
  cases c <;> simp only [C.sub1, C.holds, T.sub1_w, T.sub1_mm, hI]
end fold

/-- The pushed words are the ones known. -/
def SymSt (ρ : Val) : List (Option T) → List (Option UInt64) → Prop
  | [], [] => True
  | e :: l, w :: m => (∀ t, e = some t → w = some (t.w ρ)) ∧ SymSt ρ l m
  | _, _ => False
theorem SymSt.len {ρ : Val} : ∀ {l : List (Option T)} {m : List (Option UInt64)}, SymSt ρ l m → m.length = l.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp only [List.length_cons, SymSt.len h.2]

/-- The start: the values, the program's memory, the activation the function was entered with. -/
structure Rep1 (ρ : Val) (A0 : Act) (n : Nat) (s : Sy) (A : Act) (K : Nat → Bool) : Prop where
  r : ∀ v e, gr s.r v = some e → K v = false ∧ A.s.reg v = e.w ρ
  len : s.sl.length = n
  sl : ∀ i e, gr s.sl i = some e → A.slot i = some (e.w ρ)
  st : SymSt ρ s.st A.stack
  cc : ∀ b a c, s.cc = some (b, a, c) → A.s.cc = some (ccV b (a.w ρ) (c.w ρ))
  na : ∀ e, s.na = some e → readZ A.s.mem (A0.sb.fs + nargsA) 4 = e.w ρ
  m : ∀ y : UInt64, ¬ CcW A0.sb.fs y → A.s.mem y.toNat = s.m.mm ρ y.toNat
  up : A.up = A0.up
  hd : A.hd = A0.hd
  hd0 : A.hd0 = A0.hd0
  w : A.w = A0.w
  sb : A.sb = A0.sb

/-- What stays the same for every function: the invariant, and what the variables from 19 on stand for. -/
structure Amb where
  I : Nat → UInt64 → (Nat → UInt8) → UInt64 → Prop := fun _ _ _ _ => True
  X : Nat → UInt64 := fun _ => 0
  F : Nat → UInt64 → UInt64 := fun _ _ => 0

structure Amb.Ok (Λ : Amb) (ρ : Val) (b : Bases) : Prop where
  I : ρ.I = Λ.I
  F : ρ.F = Λ.F
  X : ∀ i, 19 ≤ i → i ≠ gsV → i ≠ fsV → (ρ.x i).1 = Λ.X i
  gs : (ρ.x gsV).1 = b.gs
  fs : (ρ.x fsV).1 = b.fs

/-- What a summary promises.  The callee is entered with VA, VL and VN known, VN being NIL; they come back, the
bases and what the kernel was asked too, and the memory is `S.m` but for the calling convention's two words. -/
def SumOk (E : Env) (P : Prog) (gc : Bool) (Λ : Amb) (g : Nat) (S : Summ) : Prop :=
  ∀ (ρ : Val) (A : Act) (K : Nat → Bool) (z : Nat), A.stack = [] → A.hd = A.hd0 → S.need ≤ z →
    (∀ i, i < S.n ∨ i = 17 ∨ i = 18 → K i = false ∧ A.s.reg i = (ρ.x i).1) → K 19 = false → A.s.reg 19 = nilWord →
    Λ.Ok ρ A.sb → readZ A.s.mem (A.sb.fs + nargsA) 4 = UInt64.ofNat S.na →
    (∀ y : UInt64, ¬ CcW A.sb.fs y → A.s.mem y.toNat = (ρ.m 0).2 y.toNat) →
    (∀ y : UInt64, CcW A.sb.fs y → E.O y) →
    (∀ c ∈ S.cs, c.holds ρ E gc A.sb.fs) →
    ∃ s1 K1, Runs E P gc g 0 z A K (.ret s1 K1 A.sb A.w) ∧ K1 16 = false ∧ s1.reg 16 = S.res.w ρ ∧
      (∀ v, v = 17 ∨ v = 18 ∨ v = 19 → K1 v = false ∧ s1.reg v = A.s.reg v) ∧
      ∀ y : UInt64, ¬ CcW A.sb.fs y → s1.mem y.toNat = S.m.mm ρ y.toNat

theorem inReg_ok {v : Nat} (h : inReg v = true) : okReg v ∧ spilled v = false := by
  unfold inReg at h; unfold okReg spilled
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨by omega, ?_⟩
  rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; omega

theorem gr_set {l : List (Option T)} {d v : Nat} {e : Option T} {x : T} (h : gr (l.set d e) v = some x) :
    v = d ∧ e = some x ∨ v ≠ d ∧ gr l v = some x := by
  unfold gr at h ⊢
  rw [List.getElem?_set] at h
  by_cases hv : d = v
  · subst hv
    simp only [↓reduceIte] at h
    split at h
    · exact .inl ⟨rfl, h⟩
    · cases h
  · rw [if_neg hv] at h; exact .inr ⟨fun e => hv e.symm, h⟩

section
variable {ρ : Val} {A0 A : Act} {n : Nat} {s : Sy} {K : Nat → Bool} {E : Env} {gc : Bool}

theorem Rep1.read (H : Rep1 ρ A0 n s A K) {a : T} {k : Nat} (h : (C.rd a k).holds ρ E gc A0.sb.fs) :
    readZ A.s.mem (a.w ρ) k = (T.ld s.m a k).w ρ := readZ_congr fun i hi => H.m _ (h i hi).2

theorem Rep1.read8 (H : Rep1 ρ A0 n s A K) {a : T} (h : (C.rd a 8).holds ρ E gc A0.sb.fs) :
    read64 A.s.mem (a.w ρ) = (T.ld s.m a 8).w ρ := by rw [← H.read h, readZ_8]

/-- What `Sy.val` says of the instructions that set one vreg. -/
theorem val_ok (H : Rep1 ρ A0 n s A K) {o : Op} {d : Nat} {e : T} {keep : Bool} {cs : List C} (hv : s.val o = some (d, e, keep, cs))
    (hd : inReg d = true) (hu : ∀ v ∈ uses o, inReg v = true) (hc : ∀ c ∈ cs, c.holds ρ E gc A0.sb.fs) :
    step A.s o = .next (if keep then A.s.set d (e.w ρ) else (A.s.set d (e.w ρ)).clobber) ∧ o.ok ∧ (∀ v ∈ uses o, K v = false) ∧
      (∀ p ∈ reads A.s o, ∀ i : Nat, i < p.2 → E.O (p.1 + i.toUInt64)) ∧ writes A.s o = [] ∧ o.marked = false ∧ o.isBr = false ∧
      defs o = [d] ∧ ∀ v, kO o v = true → v = 16 := by
  have R : ∀ {v x}, gr s.r v = some x → K v = false ∧ A.s.reg v = x.w ρ := fun h => H.r _ _ h
  have hd1 := (inReg_ok hd).1
  have cl : ∀ v, clob d v = true → v = 16 := fun v h => by unfold clob at h; rw [(inReg_ok hd).2] at h; cases h
  have ok2 : ∀ {a}, inReg a = true → okReg a := fun h => (inReg_ok h).1
  have s2 : ∀ w : UInt64, shlW w 2 = w <<< 2 := fun _ => rfl
  have s1 : ∀ w : UInt64, shlW w 1 = w <<< 1 := fun _ => rfl
  cases o <;> simp only [Sy.val, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hv
  case li a w =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
    exact ⟨by simp [step, T.k_w], hd1, by simp [uses], by simp [reads], rfl, rfl, rfl, rfl, cl⟩
  case mov a b =>
    obtain ⟨x, hx, rfl, rfl, rfl, rfl⟩ := hv
    have ⟨k, r⟩ := R hx
    exact ⟨by simp [step, r], ⟨hd1, ok2 (hu _ (by simp [uses]))⟩, by simp [uses, k], by simp [reads], rfl, rfl, rfl, rfl, cl⟩
  case neg a b | shl a b _ | shr a b _ | sar a b _ | objTag a b =>
    obtain ⟨x, hx, rfl, rfl, rfl, rfl⟩ := hv
    have ⟨k, r⟩ := R hx
    exact ⟨by simp [step, r, T.sub'_w, T.shl'_w, T.shr'_w, T.sar'_w, T.and'_w, T.k_w, s1], ⟨hd1, ok2 (hu _ (by simp [uses]))⟩,
      by simp [uses, k], by simp [reads], rfl, rfl, rfl, rfl, cl⟩
  case add a b c | sub a b c | band a b c | bor a b c | bxor a b c | mul a b c =>
    obtain ⟨x, hx, y, hy, rfl, rfl, rfl, rfl⟩ := hv
    have ⟨k, r⟩ := R hx
    have ⟨k', r'⟩ := R hy
    exact ⟨by simp [step, r, r', T.add'_w, T.sub'_w, T.mul'_w, T.and'_w, T.or'_w, T.xor'_w],
      ⟨hd1, ok2 (hu _ (by simp [uses])), ok2 (hu _ (by simp [uses]))⟩, by simp [uses, k, k'], by simp [reads], rfl, rfl, rfl, rfl, cl⟩
  case car a b | cdr a b =>
    obtain ⟨x, hx, rfl, rfl, rfl, rfl⟩ := hv
    have ⟨k, r⟩ := R hx
    have h := hc _ (List.mem_singleton.mpr rfl)
    have h8 := H.read8 h
    simp only [C.holds, T.sub'_w, T.add'_w, T.k_w] at h h8
    refine ⟨by simp only [step, r, h8, if_true], ⟨hd1, ok2 (hu _ (by simp [uses]))⟩, by simp [uses, k], ?_, rfl, rfl, rfl, rfl, cl⟩
    simp only [reads, List.mem_singleton]; rintro p rfl i hi; rw [r]; exact (h i hi).1
  case objRef a b j =>
    obtain ⟨x, hx, hv⟩ := hv
    split at hv
    · rename_i hj
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
      have ⟨k, r⟩ := R hx
      have h := hc _ (List.mem_singleton.mpr rfl)
      have h8 := H.read8 h
      simp only [C.holds, T.sub'_w, T.add'_w, T.k_w] at h h8
      refine ⟨by simp only [step, r, h8, if_true], ⟨hd1, ok2 (hu _ (by simp [uses])), hj⟩, by simp [uses, k], ?_, rfl, rfl, rfl, rfl, cl⟩
      simp only [reads, List.mem_singleton]; rintro p rfl i hi; rw [r]; exact (h i hi).1
    · cases hv
  case load a b w =>
    obtain ⟨x, hx, hv⟩ := hv
    split at hv
    · rename_i hj
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
      have ⟨k, r⟩ := R hx
      have h := hc _ (List.mem_singleton.mpr rfl)
      have h8 := H.read h
      refine ⟨by simp only [step, r, h8, if_true], ⟨hd1, ok2 (hu _ (by simp [uses])), hj⟩, by simp [uses, k], ?_, rfl, rfl, rfl, rfl, ?_⟩
      · simp only [reads, List.mem_singleton]; rintro p rfl i hi; rw [r]; exact (h i hi).1
      · intro v hv; simp only [kO, kload, Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1.2
    · cases hv
  case aref a b c =>
    obtain ⟨x, hx, y, hy, rfl, rfl, rfl, rfl⟩ := hv
    have ⟨k, r⟩ := R hx
    have ⟨k', r'⟩ := R hy
    have h := hc _ (List.mem_singleton.mpr rfl)
    have h8 := H.read8 h
    simp only [C.holds, T.add'_w, T.shl'_w, T.k_w, s2] at h h8
    refine ⟨by simp only [step, r, r', h8]; rfl, ⟨hd1, ok2 (hu _ (by simp [uses])), ok2 (hu _ (by simp [uses]))⟩, by simp [uses, k, k'], ?_, rfl, rfl, rfl, rfl, ?_⟩
    · simp only [reads, List.mem_singleton]; rintro p rfl i hi; rw [r, r']; exact (h i hi).1
    · intro v hv; simp only [kO, karef, Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1.1
  case arrayLen a b | objSubtag a b =>
    obtain ⟨x, hx, hv⟩ := hv
    split at hv
    · rename_i hj
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
      have ⟨k, r⟩ := R hx
      have ⟨k19, r19⟩ := R hj.2.2.2
      rw [T.k_w] at r19
      have h := hc _ (List.mem_cons_self ..)
      have ho : isObj (x.w ρ) nilWord = true := hc (.ob x) (by simp)
      have h8 := H.read8 h
      simp only [C.holds, T.sub'_w, T.k_w] at h h8
      refine ⟨by simp only [step, r, r19, ho, header, h8, if_true]; rfl, ⟨hd1, ok2 (hu _ (by simp [uses])), hj.1, hj.2.1, hj.2.2.1⟩, by simp [uses, k, k19], ?_, rfl, rfl, rfl, rfl, cl⟩
      simp only [reads, r, r19, ho, if_true, List.mem_singleton]; rintro p rfl i hi; exact (h i hi).1
    · cases hv

/-- From `A` at `pc`, any run on from some activation that `s'` describes, at `pc'`, is a run. -/
def Goes (E : Env) (P : Prog) (gc : Bool) (f z : Nat) (ρ : Val) (A0 : Act) (n pc : Nat) (A : Act) (K : Nat → Bool) (pc' : Nat) (s' : Sy) : Prop :=
  ∃ A' K', Rep1 ρ A0 n s' A' K' ∧ ∀ R, Runs E P gc f pc' z A' K' R → Runs E P gc f pc z A K R

theorem fixT_w {h : List (T × T)} {e : T} {fs : UInt64} (hc : ∀ c ∈ (fixT h e).2, c.holds ρ E gc fs) : (fixT h e).1.w ρ = e.w ρ := by
  revert hc; unfold fixT; split
  · rename_i p hp
    intro hc
    have h1 := hc _ (List.mem_singleton.mpr rfl)
    simp only [C.holds] at h1
    exact h1.symm
  · intro _; rfl

theorem way_ok {or or' : List Bool} {o : Op} {cmp g : Bool} {a b : T} {cs : List C} {fs : UInt64} (h : way or o cmp a b = some (g, cs, or'))
    (hc : ∀ c ∈ cs, c.holds ρ E gc fs) : (ccOf o).map (· (ccV cmp (a.w ρ) (b.w ρ))) = some g := by
  unfold way at h
  split at h
  · obtain ⟨f, hf, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    rw [hf]; simp only [T.k_w, Option.map_some, h.1]
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hc _ (List.mem_singleton.mpr rfl)
    · cases h

theorem wayN_ok {or or' : List Bool} {g : Bool} {a b : T} {cs : List C} {fs : UInt64} (h : wayN or a b = some (g, cs, or'))
    (hc : ∀ c ∈ cs, c.holds ρ E gc fs) : (a.w ρ == b.w ρ) = g := by
  unfold wayN at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hc _ (List.mem_singleton.mpr rfl)
    · cases h

/-- A write elsewhere leaves the nargs word. -/
theorem na_keep {M : Nat → UInt8} {fs a v : UInt64} {k : Nat} (h : ∀ i : Nat, i < k → ¬ CcW fs (a + i.toUInt64)) :
    readZ (writeN M a v k) (fs + nargsA) 4 = readZ M (fs + nargsA) 4 := readZ_congr fun i hi => by
  refine writeN_other _ _ _ _ _ (outside fun j hj e => h j hj (.inl ?_))
  rw [e, UInt64.add_comm, UInt64.add_sub_cancel]
  have : i.toUInt64.toNat = i := by rw [show i.toUInt64 = UInt64.ofNat i from rfl, UInt64.toNat_ofNat']; omega
  omega

section
variable {P : Prog} {f z pc : Nat} {F : Fn}

theorem val_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) {o : Op} (hb : F.body[pc]? = some (.op o))
    {d : Nat} {e : T} {keep : Bool} {cs : List C} {h : List (T × T)} (hv : s.val o = some (d, e, keep, cs))
    (hd : inReg d = true) (hu : ∀ v ∈ uses o, inReg v = true) (hc : ∀ c ∈ cs ++ (fixT h e).2, c.holds ρ E gc A0.sb.fs) :
    Goes E P gc f z ρ A0 F.n pc A K (pc + 1)
      { s with r := if kO o 16 then (s.r.set d (some (fixT h e).1)).set 16 none else s.r.set d (some (fixT h e).1), cc := if keep then s.cc else none } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := val_ok H hv hd hu fun c hh => hc c (List.mem_append_left _ hh)
  have he := fixT_w fun c hh => hc c (List.mem_append_right _ hh)
  have hm : ∀ s', outS o s' = s' := fun s' => by unfold outS; rw [h6]; rfl
  have ha : o.asks = none := by cases o <;> first | rfl | cases h6
  have hmk : MarksIn E.G A.s A.s.mem o := by cases o <;> first | trivial | cases h6
  refine ⟨_, _, ?_, fun R hR => .op hF hz hb h7 ⟨h2, h3, h4, by simp [h5], by simp [h5], fun _ => hmk⟩ (fun _ _ t v h => by rw [ha] at h; cases h) h1 (by rw [hm]; exact hR)⟩
  have hreg : ∀ v x, gr (s.r.set d (some (fixT h e).1)) v = some x → (kO o v = true → False) → kAfter o K v = false ∧ upd A.s.reg d (e.w ρ) v = x.w ρ := by
    intro v x hx hk
    have hk : kO o v = false := by
      cases hh : kO o v with
      | false => rfl
      | true => exact (hk hh).elim
    simp only [kAfter, h8, kdef, hk, Bool.or_false, upd]
    rcases gr_set hx with ⟨rfl, h⟩ | ⟨hne, h⟩
    · cases h; simp [he]
    · have := H.r _ _ h; simp [this.1, this.2, hne]
  constructor
  case r =>
    intro v x hx
    have : kAfter o K v = false ∧ upd A.s.reg d (e.w ρ) v = x.w ρ := by
      dsimp only at hx
      split at hx
      · rcases gr_set hx with ⟨_, h⟩ | ⟨hne, h⟩
        · cases h
        · exact hreg v x h fun hk => hne (h9 v hk)
      · rename_i hk; exact hreg v x hx fun hk' => hk (h9 v hk' ▸ hk')
    cases keep <;> exact this
  case cc => 
    intro b a c hh
    cases keep
    · cases hh
    · exact H.cc b a c hh
  case na => cases keep <;> exact H.na
  case m => cases keep <;> exact H.m
  all_goals cases keep <;> first | exact H.len | exact H.sl | exact H.st | exact H.up | exact H.hd | exact H.hd0 | exact H.w | exact H.sb

theorem kA0 {o : Op} (h1 : defs o = []) (h2 : ∀ v, kO o v = false) {v : Nat} (h : K v = false) : kAfter o K v = false := by
  simp [kAfter, kdef, h1, h2, h]

/-- The compares. -/
theorem cmp_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) {o : Op} (hb : F.body[pc]? = some (.op o))
    {cmp : Bool} {x y : T} (h1 : step A.s o = .next { A.s with cc := some (ccV cmp (x.w ρ) (y.w ρ)), v := none })
    (ho : o.ok) (hu : ∀ v ∈ uses o, K v = false) (hr : reads A.s o = []) (hw : writes A.s o = []) (hm : o.marked = false) (hbr : o.isBr = false)
    (hd : defs o = []) (hk : ∀ v, kO o v = false) :
    Goes E P gc f z ρ A0 F.n pc A K (pc + 1) { s with cc := some (cmp, x, y) } := by
  have he : ∀ s', outS o s' = s' := fun s' => by unfold outS; rw [hm]; rfl
  have ha : o.asks = none := by cases o <;> first | rfl | cases hm
  have hmk : MarksIn E.G A.s A.s.mem o := by cases o <;> first | trivial | cases hm
  refine ⟨_, _, ?_, fun R hR => .op hF hz hb hbr ⟨ho, hu, by simp [hr], by simp [hw], by simp [hw], fun _ => hmk⟩
    (fun _ _ t v h => by rw [ha] at h; cases h) h1 (by rw [he]; exact hR)⟩
  exact { H with
    r := fun v x h => have := H.r v x h; ⟨kA0 hd hk this.1, this.2⟩
    cc := fun b a c h => by cases h; rfl }

/-- The memory after a store of the program's bytes. -/
theorem Rep1.wrote (H : Rep1 ρ A0 n s A K) {a v : T} {k : Nat} (hc : (C.wr a k).holds ρ E gc A0.sb.fs) :
    readZ (writeN A.s.mem (a.w ρ) (v.w ρ) k) (A0.sb.fs + nargsA) 4 = readZ A.s.mem (A0.sb.fs + nargsA) 4 ∧
    ∀ y : UInt64, ¬ CcW A0.sb.fs y → writeN A.s.mem (a.w ρ) (v.w ρ) k y.toNat = (T.wr s.m a v k).mm ρ y.toNat :=
  ⟨na_keep fun i hi => (hc i hi).2.1, fun y hy => writeN_congr _ _ _ _ (H.m y hy)⟩

theorem store_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) {a v w : Nat}
    (hb : F.body[pc]? = some (.op (.store a v w))) {x y : T} (hx : gr s.r a = some x) (hy : gr s.r v = some y)
    (ia : inReg a = true) (iv : inReg v = true) (hw : w < 4) (hc : (C.wr x (2 ^ w)).holds ρ E gc A0.sb.fs) :
    Goes E P gc f z ρ A0 F.n pc A K (pc + 1) { s with m := .wr s.m x y (2 ^ w) } := by
  have ⟨ka, ra⟩ := H.r _ _ hx
  have ⟨kv, rv⟩ := H.r _ _ hy
  have ⟨w1, w2⟩ := H.wrote (v := y) hc
  refine ⟨_, _, ?_, fun R hR => .op hF hz hb rfl ⟨⟨(inReg_ok ia).1, (inReg_ok iv).1, hw⟩, by simp [uses, ka, kv], by simp [reads], ?_, ?_, fun _ => trivial⟩
    (fun _ _ t v h => by cases h) rfl hR⟩
  · exact { H with
      r := fun v x h => have := H.r v x h; ⟨kA0 rfl (fun _ => rfl) this.1, this.2⟩
      na := fun e h => by show readZ (writeN A.s.mem (A.s.reg a) (A.s.reg v) _) _ _ = _; rw [ra, rv, w1]; exact H.na e h
      m := fun y' h => by show writeN A.s.mem (A.s.reg a) (A.s.reg v) _ _ = _; rw [ra, rv]; exact w2 y' h }
  · simp only [writes, List.mem_singleton]; rintro p rfl i hi; rw [ra]; exact (hc i hi).1
  · simp only [writes, List.mem_singleton]; rintro g p rfl i hi; rw [ra]; exact (hc i hi).2.2 g

theorem setcdr_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n (A.stack.length + 1) z) {d v : Nat}
    (hb : F.body[pc]? = some (.op (.setcdr d v))) {x y : T} (hx : gr s.r d = some x) (hy : gr s.r v = some y)
    (ia : inReg d = true) (iv : inReg v = true) (hc : (C.wr (x.add' (.k 7)) 8).holds ρ E gc A0.sb.fs)
    (hs : (C.st s.m (x.add' (.k 7)) x y).holds ρ E gc A0.sb.fs) :
    Goes E P gc f z ρ A0 F.n pc A K (pc + 1) { s with m := .wr s.m (x.add' (.k 7)) y 8, cc := none } := by
  have ⟨ka, ra⟩ := H.r _ _ hx
  have ⟨kv, rv⟩ := H.r _ _ hy
  have ⟨w1, w2⟩ := H.wrote (v := y) hc
  have e : (x.add' (.k 7)).w ρ = x.w ρ + 7 := by rw [T.add'_w, T.k_w]
  rw [e] at w1 w2
  simp only [C.holds, e] at hc hs
  refine ⟨_, _, ?_, fun R hR => .op hF (by unfold Fits at hz ⊢; omega) hb rfl
    ⟨⟨(inReg_ok ia).1, (inReg_ok iv).1⟩, by simp [uses, ka, kv], by simp [reads], ?_, ?_, fun g => ?_⟩ (fun g _ t v' h => ?_) rfl hR⟩
  · exact { H with
      r := fun v x h => have := H.r v x h; ⟨kA0 rfl (fun _ => rfl) this.1, this.2⟩
      cc := fun _ _ _ h => by cases h
      na := fun e h => by show readZ (writeN A.s.mem (A.s.reg d + 7) (A.s.reg v) 8) _ _ = _; rw [ra, rv, w1]; exact H.na e h
      m := fun y' h => by show writeN A.s.mem (A.s.reg d + 7) (A.s.reg v) 8 _ = _; rw [ra, rv]; exact w2 y' h }
  · simp only [writes, List.mem_singleton]; rintro p rfl i hi; rw [ra]; exact (hc i hi).1
  · simp only [writes, List.mem_singleton]; rintro g p rfl i hi; rw [ra]; exact (hc i hi).2.2 g
  · show CardIn _ _ (A.s.reg d + 7); rw [ra]; exact (hs g _ H.m).1
  · cases h
    rw [H.sb, ra, rv]
    rcases (hs g _ H.m).2 with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨h1, hz, h2⟩

theorem aset_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n (A.stack.length + 1) z) {d i v : Nat}
    (hb : F.body[pc]? = some (.op (.aset d i v))) {x j y : T} (hx : gr s.r d = some x) (hj : gr s.r i = some j) (hy : gr s.r v = some y)
    (ia : inReg d = true) (ij : inReg i = true) (iv : inReg v = true) (hc : (C.wr ((x.add' (j.shl' 2)).add' (.k 7)) 8).holds ρ E gc A0.sb.fs)
    (hs : (C.st s.m ((x.add' (j.shl' 2)).add' (.k 7)) x y).holds ρ E gc A0.sb.fs) :
    Goes E P gc f z ρ A0 F.n pc A K (pc + 1) { s with r := s.r.set 16 none, m := .wr s.m ((x.add' (j.shl' 2)).add' (.k 7)) y 8, cc := none } := by
  have ⟨ka, ra⟩ := H.r _ _ hx
  have ⟨kj, rj⟩ := H.r _ _ hj
  have ⟨kv, rv⟩ := H.r _ _ hy
  have ⟨w1, w2⟩ := H.wrote (v := y) hc
  have e : ((x.add' (j.shl' 2)).add' (.k 7)).w ρ = x.w ρ + shlW (j.w ρ) 2 + 7 := by rw [T.add'_w, T.add'_w, T.shl'_w, T.k_w]
  rw [e] at w1 w2
  simp only [C.holds, e] at hc hs
  refine ⟨_, _, ?_, fun R hR => .op hF (by unfold Fits at hz ⊢; omega) hb rfl
    ⟨⟨(inReg_ok ia).1, (inReg_ok ij).1, (inReg_ok iv).1⟩, by simp [uses, ka, kj, kv], by simp [reads], ?_, ?_, fun g => ?_⟩ (fun g _ t v' h => ?_) rfl hR⟩
  · exact { H with
      r := fun v x h => by
        rcases gr_set h with ⟨rfl, h'⟩ | ⟨hne, h'⟩
        · cases h'
        · have := H.r _ _ h'
          exact ⟨by simp [kAfter, kdef, defs, kO, kaset, this.1, hne], this.2⟩
      cc := fun _ _ _ h => by cases h
      na := fun e h => by show readZ (writeN A.s.mem (A.s.reg d + shlW (A.s.reg i) 2 + 7) (A.s.reg v) 8) _ _ = _; rw [ra, rj, rv, w1]; exact H.na e h
      m := fun y' h => by show writeN A.s.mem (A.s.reg d + shlW (A.s.reg i) 2 + 7) (A.s.reg v) 8 _ = _; rw [ra, rj, rv]; exact w2 y' h }
  · simp only [writes, List.mem_singleton]; rintro p rfl i' hi; rw [ra, rj]; exact (hc i' hi).1
  · simp only [writes, List.mem_singleton]; rintro g p rfl i' hi; rw [ra, rj]; exact (hc i' hi).2.2 g
  · show CardIn _ _ (A.s.reg d + shlW (A.s.reg i) 2 + 7); rw [ra, rj]; exact (hs g _ H.m).1
  · cases h
    rw [H.sb, ra, rv]
    rcases (hs g _ H.m).2 with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨h1, hz, h2⟩

/-- A branch on the flags. -/
theorem br_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) {o : Op} {t : Nat}
    (hb : F.body[pc]? = some (.br o t)) {cmp g : Bool} {a b : T} (hcc : s.cc = some (cmp, a, b))
    (hw : (ccOf o).map (· (ccV cmp (a.w ρ) (b.w ρ))) = some g) :
    Goes E P gc f z ρ A0 F.n pc A K (if g then t else pc + 1) s := by
  have h := H.cc _ _ _ hcc
  have h1 : step A.s o = branch A.s (some g) ∧ o.isBr = true ∧ o.ok ∧ uses o = [] ∧ defs o = [] ∧ ∀ v, kO o v = false := by
    cases o <;> simp only [ccOf, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hw <;>
      exact ⟨by simp only [step, h, Option.map_some, hw], rfl, trivial, rfl, rfl, fun _ => rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h1
  have HH : Rep1 ρ A0 F.n s { A with s := A.s } (kAfter o K) :=
    { H with r := fun v x h => have := H.r v x h; ⟨kA0 h5 h6 this.1, this.2⟩ }
  cases g
  · exact ⟨_, _, HH, fun R hR => .brNext hF hz hb h2 h3 (by simp [h4]) h1 hR⟩
  · exact ⟨_, _, HH, fun R hR => .brJump hF hz hb h2 h3 (by simp [h4]) h1 hR⟩

theorem nil_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) {no : Bool} {r t : Nat}
    (hb : F.body[pc]? = some (.br (if no then .bnnull r else .bnull r) t)) (ir : inReg r = true) {g : Bool} {x y : T}
    (hx : gr s.r r = some x) (hy : gr s.r 19 = some y) (hw : (x.w ρ == y.w ρ) = g) :
    Goes E P gc f z ρ A0 F.n pc A K (if no then (if g then pc + 1 else t) else if g then t else pc + 1) { s with cc := none } := by
  have ⟨ka, ra⟩ := H.r _ _ hx
  have ⟨kv, rv⟩ := H.r _ _ hy
  cases no <;> simp only [if_true, if_false, Bool.false_eq_true] at hb ⊢
  all_goals
    have h1 : ∀ o : Op, defs o = [] → (∀ v, kO o v = false) → Rep1 ρ A0 F.n { s with cc := none } { A with s := A.s.clobber } (kAfter o K) := fun o h5 h6 =>
      { H with r := fun v x h => have := H.r v x h; ⟨kA0 h5 h6 this.1, this.2⟩, cc := fun _ _ _ h => by cases h }
    cases g
  · exact ⟨_, _, h1 (.bnull r) rfl fun _ => rfl, fun R hR => .brNext hF hz hb rfl (inReg_ok ir).1 (by simp [uses, ka, kv]) (by simp [step, branch, ra, rv, hw]) hR⟩
  · exact ⟨_, _, h1 (.bnull r) rfl fun _ => rfl, fun R hR => .brJump hF hz hb rfl (inReg_ok ir).1 (by simp [uses, ka, kv]) (by simp [step, branch, ra, rv, hw]) hR⟩
  · exact ⟨_, _, h1 (.bnnull r) rfl fun _ => rfl, fun R hR => .brJump hF hz hb rfl (inReg_ok ir).1 (by simp [uses, ka, kv]) (by simp [step, branch, ra, rv, bne, hw]) hR⟩
  · exact ⟨_, _, h1 (.bnnull r) rfl fun _ => rfl, fun R hR => .brNext hF hz hb rfl (inReg_ok ir).1 (by simp [uses, ka, kv]) (by simp [step, branch, ra, rv, bne, hw]) hR⟩

theorem jmp_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) {t : Nat}
    (hb : F.body[pc]? = some (.br .br t)) : Goes E P gc f z ρ A0 F.n pc A K t s :=
  ⟨{ A with s := A.s }, _, { H with r := fun v x h => have := H.r v x h; ⟨kA0 (o := .br) rfl (fun _ => rfl) this.1, this.2⟩ },
    fun R hR => .brJump hF hz hb rfl trivial (by simp [uses]) rfl hR⟩
end
end

end Mvmproof
