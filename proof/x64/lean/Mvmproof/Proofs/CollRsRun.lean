import Mvmproof.Proofs.CollRs
import Mvmproof.Proofs.CollOwn

/-!
# The loops that look at roots

A piece run between two roots (`On.run`), what it reads (`On.rd`), and the three kinds of loops: over the words of a range (`On.up`), and over so many words a distance apart
(`On.cnt`, `On.cntT`).  Each is stated for any table whose runs are the ones asked for.
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Oth]

section
variable {C : Rcx} {T T' : Nat → Prop} {B pc : Nat} {M M' : Nat → UInt8} {R R' : Nat → UInt64} {st st0 : List UInt64} {m m' : X} {t : Rt} {s : List Nat} {n : Nat} {o : Option Nat}

/-- The registers that stay, and memory. -/
def Rk (s' : Cs) : Prop := s'.m = .mem 0 ∧ s'.g 12 = .k 0 ∧ s'.g 14 = .k 0 ∧ s'.g 1 = .x 1 ∧ s'.g 3 = .x 3 ∧ s'.g 5 = .x 5 ∧ s'.g 13 = .x 13
omit [Gca] [Oth] in
theorem Rk.of {s' : Cs} (h0 : s'.m = .mem 0) (h1 : s'.g 12 = .k 0) (h2 : s'.g 14 = .k 0) (h3 : s'.g 1 = .x 1) (h4 : s'.g 3 = .x 3) (h5 : s'.g 5 = .x 5) (h6 : s'.g 13 = .x 13) : Rk s' :=
  ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-- **From one root to the next.** -/
theorem On.runV {pc' : Nat} {s' : Cs} {cs : List Cn} (h : On C T B pc M R st m) (hg : Rn C.code C.base B 15 pc (Cs.at0 n) (pc', s', cs))
    (hn : st.length = n) (k0 : s'.m = .mem 0) (k12 : (s'.g 12).w (Vl.at B C.sp M R st m) = 0) (k14 : (s'.g 14).w (Vl.at B C.sp M R st m) = 0) (k1 : s'.g 1 = .x 1) (k3 : s'.g 3 = .x 3) (k5 : s'.g 5 = .x 5) (k13 : s'.g 13 = .x 13)
    (hcs : ∀ c ∈ cs, c.holds (Vl.at B C.sp M R st m) C.sp 15) (hl : n ≤ 4000 := by omega) :
    Rch C.code C.base (On C T B pc' M (fun p => (s'.g p).w (Vl.at B C.sp M R st m)) (s'.st.map (·.w (Vl.at B C.sp M R st m)))) m := by
  have hx := h.cx
  refine (segR0 hg hx.stk.F hn hx.r12 hx.r14 h.pt hcs hl).mono fun m' H => ?_
  rw [k0] at H
  obtain ⟨L, p, h1, h2⟩ := h.rs
  exact ⟨⟨L, p, h1, by show ((s'.g 13).w _) = _; rw [k13]; exact h2⟩, ⟨hx.tab, hx.ok, hx.mem, hx.stk, k12, k14,
    by show ((s'.g 3).w _) = _; rw [k3]; exact hx.lo, by show ((s'.g 1).w _) = _; rw [k1]; exact hx.hi⟩, by show ((s'.g 5).w _) = _; rw [k5]; exact h.bp, H⟩
theorem On.runR {pc' : Nat} {s' : Cs} {cs : List Cn} (h : On C T B pc M R st m) (hg : Rn C.code C.base B 15 pc (Cs.at0 n) (pc', s', cs))
    (hn : st.length = n) (hk : Rk s') (hcs : ∀ c ∈ cs, c.holds (Vl.at B C.sp M R st m) C.sp 15) (hl : n ≤ 4000 := by omega) :
    Rch C.code C.base (On C T B pc' M (fun p => (s'.g p).w (Vl.at B C.sp M R st m)) (s'.st.map (·.w (Vl.at B C.sp M R st m)))) m := by
  obtain ⟨k0, k12, k14, k1, k3, k5, k13⟩ := hk
  exact h.runV hg hn k0 (by rw [k12]; rfl) (by rw [k14]; rfl) k1 k3 k5 k13 hcs hl
theorem On.run {pc' : Nat} {s' : Cs} {or : List Bool} {cs : List Cn} (h : On C T B pc M R st m) (hg : Goes o t 15 s pc (Cs.at0 n) or (pc', s', cs)) (hT : CAt C.code C.base B o t)
    (hn : st.length = n) (hk : Rk s') (hcs : ∀ c ∈ cs, c.holds (Vl.at B C.sp M R st m) C.sp 15) (hl : n ≤ 4000 := by omega) :
    Rch C.code C.base (On C T B pc' M (fun p => (s'.g p).w (Vl.at B C.sp M R st m)) (s'.st.map (·.w (Vl.at B C.sp M R st m)))) m :=
  h.runR (hg.rn hT) hn hk hcs hl

/-- A word that stays is read. -/
theorem On.rd (h : On C T B pc M R st m) (ho : C.Ok) {e : Ex} {a : UInt64} (he : e.w (Vl.at B C.sp M R st m) = a) (hk : C.Kw a) :
    (Cn.off e 8).holds (Vl.at B C.sp M R st m) C.sp 15 ∧ (Ex.ld (.mem 0) e 8).w (Vl.at B C.sp M R st m) = read64 C.M0 a := by
  obtain ⟨L, p, h1, -⟩ := h.rs
  refine ⟨fun i hi => by rw [he]; exact ⟨(ho.kp _ (hk i hi)).2.2.2.2, ho.kO _ (hk i hi)⟩, ?_⟩
  show readZ M (e.w _) 8 = _
  rw [he, readZ_8]; exact ho.kw h1 hk
/-- One of the words the collector writes for itself, too. -/
theorem On.rdW (h : On C T B pc M R st m) (ho : C.Ok) {e : Ex} {a v : UInt64} (he : e.w (Vl.at B C.sp M R st m) = a) (hk : ∀ i : Nat, i < 8 → C.W (a + i.toUInt64).toNat) (hv : read64 M a = v) :
    (Cn.offw e 8).holds (Vl.at B C.sp M R st m) C.sp 15 ∧ (Ex.ld (.mem 0) e 8).w (Vl.at B C.sp M R st m) = v := by
  refine ⟨fun i hi => by rw [he]; exact ⟨(ho.xs _ (hk i hi)).2.2, ho.xO _ (hk i hi)⟩, ?_⟩
  show readZ M (e.w _) 8 = _
  rw [he, readZ_8]; exact hv

/-- Where it is only read. -/
instance {ρ : Vl} {sp : UInt64} {cap : Nat} {e : Ex} {n : Nat} : Coe ((Cn.offw e n).holds ρ sp cap) ((Cn.off e n).holds ρ sp cap) := ⟨rW⟩
instance {ρ : Vl} {sp : UInt64} {cap : Nat} {e y : Ex} : Coe ((Cn.off e 8).holds ρ sp cap) ((Cn.offz e y).holds ρ sp cap) := ⟨fun h => ⟨fun i hi => (h i hi).1, .inl fun i hi => (h i hi).2⟩⟩

/-- The word at `a` stays; or other threads write it, but only small numbers, and never 0. -/
def Rcx.Kz (C : Rcx) (a : UInt64) : Prop := C.Kw a ∨ Oth.Z a ∧ (read64 C.M0 a ≠ 0 ∧ (read64 C.M0 a).toNat < 4) ∧ ∀ i : Nat, i < 8 →
  ¬ C.G.H (a + i.toUInt64).toNat ∧ ¬ C.G.In (a + i.toUInt64).toNat ∧ ¬ C.W (a + i.toUInt64).toNat ∧ Off C.sp 15 (a + i.toUInt64).toNat ∧ ∀ c, C.D c → ¬ (c ≤ (a + i.toUInt64).toNat ∧ (a + i.toUInt64).toNat < c + 8)
/-- Whether that word is 0. -/
theorem On.rdZ (h : On C T B pc M R st m) (ho : C.Ok) {e : Ex} {a : UInt64} (he : e.w (Vl.at B C.sp M R st m) = a) (hk : C.Kz a) :
    (Cn.offz e (.ld (.mem 0) e 8)).holds (Vl.at B C.sp M R st m) C.sp 15 ∧ (Ex.ld (.mem 0) e 8).w (Vl.at B C.sp M R st m) = read64 C.M0 a := by
  rcases hk with hk | ⟨hz, hv, hk⟩
  · have r := h.rd ho he hk
    exact ⟨⟨fun i hi => (r.1 i hi).1, .inl fun i hi => (r.1 i hi).2⟩, r.2⟩
  · obtain ⟨L, p, h1, -⟩ := h.rs
    have v : (Ex.ld (.mem 0) e 8).w (Vl.at B C.sp M R st m) = read64 C.M0 a := by
      show readZ M (e.w _) 8 = _
      rw [he, readZ_8]
      exact read64_agree fun i hi => let ⟨q1, q2, q3, _, q5⟩ := hk i hi; h1.rest _ (toNat_lt64 _) q1 q2 q3 q5
    exact ⟨⟨fun i hi => by rw [he]; exact (hk i hi).2.2.2.1, .inr ⟨by rw [he]; exact hz, by rw [v]; exact hv⟩⟩, v⟩

/-- A run that writes one of those that the collector writes for itself. -/
theorem On.runW {pc' : Nat} {s' : Cs} {or : List Bool} {cs : List Cn} {e v : Ex} {a : UInt64} (h : On C T B pc M R st m) (hg : Goes o t 15 s pc (Cs.at0 n) or (pc', s', cs)) (hT : CAt C.code C.base B o t)
    (ho : C.Ok) (hn : st.length = n) (hk : Rk { s' with m := .mem 0 }) (hw : s'.m = .wr (.mem 0) e v 8) (hcs : ∀ c ∈ cs, c.holds (Vl.at B C.sp M R st m) C.sp 15)
    (he : e.w (Vl.at B C.sp M R st m) = a) (ha : ∀ i : Nat, i < 8 → C.W (a + i.toUInt64).toNat) (h64 : a.toNat + 8 < 2 ^ 64) (hX : ∀ b, a.toNat ≤ b → b < a.toNat + 8 → ¬ C.Xb b) (hl : n ≤ 4000 := by omega) :
    Rch C.code C.base (On C T B pc' (write64 M a (v.w (Vl.at B C.sp M R st m))) (fun p => (s'.g p).w (Vl.at B C.sp M R st m)) (s'.st.map (·.w (Vl.at B C.sp M R st m)))) m := by
  obtain ⟨-, k12, k14, k1, k3, k5, k13⟩ := hk
  have hx := h.cx
  refine (segR0 (hg.rn hT) hx.stk.F hn hx.r12 hx.r14 h.pt hcs hl).mono fun m' H => ?_
  rw [hw] at H
  change s'.g 12 = _ at k12; change s'.g 14 = _ at k14; change s'.g 1 = _ at k1; change s'.g 3 = _ at k3; change s'.g 5 = _ at k5; change s'.g 13 = _ at k13
  have em : (Ex.wr (.mem 0) e v 8).mm (Vl.at B C.sp M R st m) = write64 M a (v.w (Vl.at B C.sp M R st m)) := by
    rw [write64_eq_writeN, ← he]; rfl
  have H : Pt B C.sp 15 C.z pc' (write64 M a (v.w (Vl.at B C.sp M R st m))) (fun p => (s'.g p).w (Vl.at B C.sp M R st m)) (s'.st.map (·.w (Vl.at B C.sp M R st m))) m' := em ▸ H
  obtain ⟨L, p, h1, h2⟩ := h.rs
  have ea : a = UInt64.ofNat a.toNat := UInt64.ofNat_toNat.symm
  have oth : ∀ b, b < 2 ^ 64 → ¬ C.W b → write64 M a (v.w (Vl.at B C.sp M R st m)) b = M b := fun b h1 h2 => by
    rw [ea]; refine wr_other (by omega) h1 (Classical.byContradiction fun q => h2 ?_)
    have := ha (b - a.toNat) (by omega)
    have e := an (a := a.toNat) (i := b - a.toNat) (by omega)
    rw [UInt64.ofNat_toNat] at e; rw [e, show a.toNat + (b - a.toNat) = b by omega] at this; exact this
  have aH : ∀ a, C.G.H a ∨ C.G.In a → Off C.sp 15 a := fun a q => q.elim (hx.stk.heap a) (hx.stk.bm a)
  have R1 := h1.keep ho (M' := write64 M a (v.w (Vl.at B C.sp M R st m))) (fun b h1 h2 _ => oth b h1 h2) (fun b q1 q2 => by
    have nW : ¬ C.W b := fun q => q2 (ho.xs b q).2.2
    rw [oth b q1 nW]
    exact h1.rest b q1 (fun q => q2 (aH b (.inl q))) (fun q => q2 (aH b (.inr q))) nW fun c hc q => q2 (by
      have := ((ho.rt c hc).2.2 (b - c) (by omega)).2.2.2.2; rwa [show c + (b - c) = b by omega] at this)) aH fun b hx => by
        rw [ea]; exact wr_other (by omega) (ho.xw b hx).2 (Classical.byContradiction fun q => hX b (by omega) (by omega) hx)
  have hx1 := hx.keep (M' := write64 M a (v.w (Vl.at B C.sp M R st m))) fun b q1 q2 => oth b q1 (ho.kp b (ho.own b ((ho.ownM h1).mp q2))).2.2.2.1
  exact ⟨⟨L, p, R1, by show ((s'.g 13).w _) = _; rw [k13]; exact h2⟩, ⟨hx1.tab, hx1.ok, hx1.mem, hx1.stk, by show ((s'.g 12).w _) = _; rw [k12]; rfl, by show ((s'.g 14).w _) = _; rw [k14]; rfl,
    by show ((s'.g 3).w _) = _; rw [k3]; exact hx.lo, by show ((s'.g 1).w _) = _; rw [k1]; exact hx.hi⟩, by show ((s'.g 5).w _) = _; rw [k5]; exact h.bp, H⟩

theorem On.fs (h : On C T B pc M R st m) : (Ex.x 41).w (Vl.at B C.sp M R st m) = C.z.1 := congrArg Prod.fst h.pt.sg

theorem q_sl {ρ : Vl} {sp : UInt64} {cap : Nat} {a b : Ex} {u v : UInt64} (ha : a.w ρ = u) (hb : b.w ρ = v) (t : Bool) (h : slt u v = t) : (Cn.q (.sl a b) t).holds ρ sp cap := by
  show slt (a.w ρ) (b.w ρ) = t
  rw [ha, hb]; exact h
/-- The question answered as it is. -/
theorem q_lt' {ρ : Vl} {sp : UInt64} {cap : Nat} {a b : Ex} {u v : UInt64} (ha : a.w ρ = u) (hb : b.w ρ = v) (t : Bool) (h : decide (u < v) = t) : (Cn.q (.lt a b) t).holds ρ sp cap := by
  show decide (a.w ρ < b.w ρ) = t
  rw [ha, hb]; exact h
theorem q_eq' {ρ : Vl} {sp : UInt64} {cap : Nat} {a b : Ex} {u v : UInt64} (ha : a.w ρ = u) (hb : b.w ρ = v) (t : Bool) (h : (u == v) = t) : (Cn.q (.eq a b) t).holds ρ sp cap := by
  show (a.w ρ == b.w ρ) = t
  rw [ha, hb]; exact h

/-- How often a loop goes that counts `k` down to 0, signed. -/
def nn (k : UInt64) : Nat := if k.toNat < 2 ^ 63 then k.toNat else 0
theorem nn_slt (k : UInt64) : slt 0 k = decide (0 < nn k) := by
  rw [slt_toNat]; unfold nn
  have : (0 : UInt64).toNat = 0 := rfl
  have := k.toNat_lt
  rw [decide_eq_decide]
  split <;> split <;> omega
theorem nn_slt20 (k : UInt64) : slt 20 k = decide (20 < nn k) := by
  rw [slt_toNat]; unfold nn
  have : (20 : UInt64).toNat = 20 := rfl
  have := k.toNat_lt
  rw [decide_eq_decide]
  split <;> split <;> omega
omit [Gca] [Oth] in
theorem nn_dec {k : UInt64} (h : 0 < nn k) : nn (k + 18446744073709551615) = nn k - 1 := by
  have e : (k + 18446744073709551615).toNat = k.toNat - 1 := by
    unfold nn at h
    rw [UInt64.toNat_add]; show (_ + 18446744073709551615) % 2 ^ 64 = _
    split at h <;> omega
  unfold nn at h ⊢; rw [e]
  split at h <;> split <;> omega

/-- What a call pushes. -/
abbrev rt (ret : Nat) : Ex := .x (4096 + ret)
omit [Oth] in
theorem rt_w (ret : Nat) : (rt ret).w (Vl.at B C.sp M R st m) = UInt64.ofNat (loc (B + ret)) := vl_at (A := B) (sp := C.sp) (M := M) (R := R) (st := st) (m := m) ret

theorem st_at (hn : st.length = n) (hl : n ≤ 4000 := by omega) : (Cs.at0 n).st.map (·.w (Vl.at B C.sp M R st m)) = st := by
  subst hn
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_map, List.getElem_map, List.getElem_range, Ex.w_x]
  show (if 60 + i = 4 then _ else if 60 + i < 16 then _ else if 60 + i = 41 then _ else if 60 + i < 4096 then st.getD (60 + i - 60) 0 else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl

/-- The state at a call with register 0 as `e`. -/
abbrev Cs.cl (n ret : Nat) (e : Ex) (f : Option Fg := none) : Cs := { Cs.at0 n with r := (Cs.at0 n).r.set 0 e, st := rt ret :: (Cs.at0 n).st, fl := f }

/-- Up to a call and back. -/
theorem On.call {ret cl : Nat} {e : Ex} {f : Option Fg} {cs : List Cn} {or : List Bool} {c : Nat} (h : On C T B pc M R st m) (hg : Goes o t 15 s pc (Cs.at0 n) or (cl, Cs.cl n ret e f, cs)) (hT : CAt C.code C.base B o t)
    (ho : C.Ok) (hA : B + cl = C.A) (hn : st.length = n) (hn7 : n ≤ 7) (hr : loc (B + ret) < 2 ^ 64) (hcs : ∀ c ∈ cs, c.holds (Vl.at B C.sp M R st m) C.sp 15)
    (hc : e.w (Vl.at B C.sp M R st m) = UInt64.ofNat c) (hd : C.D c) :
    Rch C.code C.base (fun m' => ∃ M' R', On C (fun a => T a ∨ a = c) B ret M' R' st m' ∧ Kp R R' ∧ R' 2 = R 2) m := by
  refine (h.run hg hT hn (.of rfl rfl rfl rfl rfl rfl rfl) hcs).trans fun m1 H => ?_
  have H' : On C T B cl M (fun p => ((Cs.cl n ret e f).g p).w (Vl.at B C.sp M R st m)) (UInt64.ofNat (loc (B + ret)) :: st) m1 := by
    have e : (Cs.cl n ret e f).st.map (·.w (Vl.at B C.sp M R st m)) = UInt64.ofNat (loc (B + ret)) :: st := by
      show (rt ret).w _ :: (Cs.at0 n).st.map _ = _; rw [rt_w, st_at hn]
    rw [e] at H; exact H
  refine (H'.scan ho hA hc hd (by omega) hr rfl).mono fun m2 ⟨M2, R2, H2, k, _, k2⟩ => ⟨M2, R2, H2, Kp.trans ?_ k, k2⟩
  exact .of h.cx.r12 h.cx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ## Over the words of a range -/

/-- The loop at `L`, up to register `q`: its runs. -/
def UpL (o : Option Nat) (t : Rt) (s : List Nat) (n L ret E cl q : Nat) (cs : List Cn) : Prop :=
  Goes o t 15 s L (Cs.at0 n) [false] (cl, Cs.cl n ret (.x 7) (some (.cmp (.x 7) (.x q))), .q (.lt (.x 7) (.x q)) true :: cs) ∧
  Goes o t 15 s L (Cs.at0 n) [true] (E, { Cs.at0 n with fl := some (.cmp (.x 7) (.x q)) }, [.q (.lt (.x 7) (.x q)) false]) ∧
  Goes o t 15 s ret (Cs.at0 n) [] (L, { Cs.at0 n with r := (Cs.at0 n).r.set 7 (.add (.x 7) (.k 8)) }, [])

/-- The words from `a` up to `e`. -/
def Rng (a e : UInt64) (c : Nat) : Prop := ∃ i, c = a.toNat + 8 * i ∧ c < e.toNat

theorem On.up {L ret E cl q : Nat} {cs : List Cn} (hU : UpL o t s n L ret E cl q cs) (hcs : cs = [] ∨ cs = [.off (.x 7) 8]) (hq : q = 2 ∨ q = 10 ∨ q = 11) (hT : CAt C.code C.base B o t) (ho : C.Ok) (hA : B + cl = C.A)
    (hn7 : n ≤ 7) (hr : loc (B + ret) < 2 ^ 64) {e : UInt64} : ∀ (j : Nat) {a : UInt64} {T : Nat → Prop} {M : Nat → UInt8} {R : Nat → UInt64} {m : X}, On C T B L M R st m → st.length = n → R 7 = a → R q = e →
    e.toNat - a.toNat ≤ j → (∀ c, Rng a e c → C.D c) → Rch C.code C.base (fun m' => ∃ M' R', On C (fun c => T c ∨ Rng a e c) B E M' R' st m') m
  | j, a, T, M, R, m, h, hn, h7, hqe, hj, hd => by
    have q0 : (Ex.x q).w (Vl.at B C.sp M R st m) = e := by rcases hq with rfl | rfl | rfl <;> exact hqe
    by_cases hl : a < e
    · have hl' := UInt64.lt_iff_toNat_lt.mp hl
      have d0 := hd a.toNat ⟨0, rfl, hl'⟩
      have r0 := ho.rt _ d0
      have ea : a = UInt64.ofNat a.toNat := UInt64.ofNat_toNat.symm
      refine (h.call hU.1 hT ho hA hn hn7 hr (al_mem (q_lt' (ρ := Vl.at B C.sp M R st m) (a := .x 7) (u := a) h7 q0 true (decide_eq_true hl)) ?_) (c := a.toNat) (h7.trans ea) d0).trans fun m1 ⟨M1, R1, H1, k1, k2⟩ => ?_
      · rcases hcs with rfl | rfl
        · nofun
        · exact al_mem (fun i hi => by rw [show (Ex.x 7).w (Vl.at B C.sp M R st m) = UInt64.ofNat a.toNat from h7.trans ea, an (by omega)]; exact ⟨(r0.2.2 i hi).2.2.2.2, ho.rO _ d0 i hi⟩) nofun
      refine (H1.run hU.2.2 hT hn (.of rfl rfl rfl rfl rfl rfl rfl) nofun).trans fun m2 H2 => ?_
      rw [show List.map _ _ = st from st_at hn] at H2
      have e7 : R1 7 + 8 = a + 8 := by rw [k1 7 (by decide), h7]
      have eq : R1 q = e := by
        rcases hq with rfl | rfl | rfl
        · exact k2.trans hqe
        · exact (k1 10 (by decide)).trans hqe
        · exact (k1 11 (by decide)).trans hqe
      have ne : (a + 8).toNat = a.toNat + 8 := by
        rw [UInt64.toNat_add]; show (_ + 8) % 2 ^ 64 = _; have := r0.2.1; omega
      have sub : ∀ c, Rng a e c ↔ c = a.toNat ∨ Rng (a + 8) e c := fun c => by
        unfold Rng; rw [ne]
        constructor
        · rintro ⟨i, h1, h2⟩
          cases i with
          | zero => exact .inl (by omega)
          | succ i => exact .inr ⟨i, by omega, h2⟩
        · rintro (h1 | ⟨i, h1, h2⟩)
          · exact ⟨0, by omega, by omega⟩
          · exact ⟨i + 1, by omega, h2⟩
      cases j with
      | zero => omega
      | succ j =>
        refine (On.up hU hcs hq hT ho hA hn7 hr j (a := a + 8) H2 hn e7 (by rcases hq with rfl | rfl | rfl <;> exact eq) (by rw [ne]; omega) fun c hc => hd c ((sub c).mpr (.inr hc))).mono fun m3 ⟨M3, R3, H3⟩ => ⟨M3, R3, H3.mono fun c hc => ?_⟩
        rcases hc with hc | hc
        · exact .inl (.inl hc)
        · rcases (sub c).mp hc with q | q
          · exact .inl (.inr q)
          · exact .inr q
    · refine (h.run hU.2.1 hT hn (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem (q_lt' (ρ := Vl.at B C.sp M R st m) (a := .x 7) (u := a) h7 q0 false (decide_eq_false hl)) nofun)).mono fun m1 H1 => ?_
      rw [show List.map _ _ = st from st_at hn] at H1
      refine ⟨_, _, H1.mono fun c hc => hc.elim id fun ⟨i, h1, h2⟩ => ?_⟩
      exact absurd (UInt64.lt_iff_toNat_lt.mpr (by omega)) hl

/-! ## So many words a distance apart -/

/-- The loop at `L`: register 10 counts, register 7 goes up by `k`.  It is entered only with something to count. -/
def CntL (o : Option Nat) (t : Rt) (s : List Nat) (n L ret E cl k : Nat) : Prop :=
  Goes o t 15 s L (Cs.at0 n) [] (cl, Cs.cl n ret (.x 7), []) ∧
  ∀ b, Goes o t 15 s ret (Cs.at0 n) [b] (if b then L else E, { Cs.at0 n with r := ((Cs.at0 n).r.set 7 (.add (.x 7) (.k (UInt64.ofNat k)))).set 10 (.add (.x 10) (.k 18446744073709551615)), fl := some (.cmp (.add (.x 10) (.k 18446744073709551615)) (.k 0)) },
    [.q (.sl (.k 0) (.add (.x 10) (.k 18446744073709551615))) b])

/-- `j` words from `a` up, `k` bytes apart. -/
def Evr (a : UInt64) (k j : Nat) (c : Nat) : Prop := ∃ i, i < j ∧ c = a.toNat + k * i

theorem Evr.next {a : UInt64} {k j c : Nat} (hj : 0 < j) (h2 : 1 < j → a.toNat + k < 2 ^ 64) (hk : k < 2 ^ 64) : Evr a k j c ↔ c = a.toNat ∨ Evr (a + UInt64.ofNat k) k (j - 1) c := by
  have ne : 1 < j → (a + UInt64.ofNat k).toNat = a.toNat + k := fun q => by have := h2 q; rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
  constructor
  · rintro ⟨i, h1, h3⟩
    cases i with
    | zero => exact .inl (by simpa using h3)
    | succ i => exact .inr ⟨i, by omega, by rw [ne (by omega), h3, Nat.mul_succ]; omega⟩
  · rintro (h1 | ⟨i, h1, h3⟩)
    · exact ⟨0, hj, by simpa using h1⟩
    · exact ⟨i + 1, by omega, by rw [h3, ne (by omega), Nat.mul_succ]; omega⟩

theorem On.cnt {L ret E cl k : Nat} (hU : CntL o t s n L ret E cl k) (hk : k < 2 ^ 64) (hT : CAt C.code C.base B o t) (ho : C.Ok) (hA : B + cl = C.A)
    (hn7 : n ≤ 7) (hr : loc (B + ret) < 2 ^ 64) : ∀ (j : Nat) {a : UInt64} {T : Nat → Prop} {M : Nat → UInt8} {R : Nat → UInt64} {m : X}, On C T B L M R st m → st.length = n → R 7 = a → nn (R 10) = j → 0 < j →
    (∀ c, Evr a k j c → C.D c) → Rch C.code C.base (fun m' => ∃ M' R', On C (fun c => T c ∨ Evr a k j c) B E M' R' st m') m
  | 0, _, _, _, _, _, _, _, _, _, h0, _ => absurd h0 (Nat.lt_irrefl _)
  | j + 1, a, T, M, R, m, h, hn, h7, h10, _, hd => by
    have d0 := hd a.toNat ⟨0, Nat.succ_pos _, by omega⟩
    have ea : a = UInt64.ofNat a.toNat := UInt64.ofNat_toNat.symm
    refine (h.call hU.1 hT ho hA hn hn7 hr nofun (c := a.toNat) (h7.trans ea) d0).trans fun m1 ⟨M1, R1, H1, k1, _⟩ => ?_
    have e10 : R1 10 = R 10 := k1 10 (by decide)
    have nx := nn_dec (k := R1 10) (by rw [e10, h10]; exact Nat.succ_pos _)
    rw [e10, h10, Nat.add_sub_cancel, ← e10] at nx
    have big : 1 < j + 1 → a.toNat + k < 2 ^ 64 := fun q => by have := (ho.rt _ (hd (a.toNat + k * 1) ⟨1, q, rfl⟩)).2.1; omega
    have cq : (Cn.q (.sl (.k 0) (.add (.x 10) (.k 18446744073709551615))) (decide (0 < j))).holds (Vl.at B C.sp M1 R1 st m1) C.sp 15 := by
      show slt 0 (R1 10 + 18446744073709551615) = _
      rw [nn_slt, nx]
    refine (H1.run (hU.2 (decide (0 < j))) hT hn (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem cq nofun)).trans fun m2 H2 => ?_
    rw [show List.map _ _ = st from st_at hn] at H2
    have sub := fun c => Evr.next (c := c) (Nat.succ_pos j) big hk
    by_cases hj : 0 < j
    · rw [show (if decide (0 < j) = true then L else E) = L from ite_eq_left (decide_eq_true hj)] at H2
      refine (On.cnt hU hk hT ho hA hn7 hr j (a := a + UInt64.ofNat k) H2 hn (congrArg (· + UInt64.ofNat k) ((k1 7 (by decide)).trans h7)) nx hj fun c hc => hd c ((sub c).mpr (.inr hc))).mono fun m3 ⟨M3, R3, H3⟩ => ⟨M3, R3, H3.mono fun c hc => ?_⟩
      rcases hc with hc | hc
      · exact .inl (.inl hc)
      · rcases (sub c).mp hc with q | q
        · exact .inl (.inr q)
        · exact .inr q
    · rw [show (if decide (0 < j) = true then L else E) = E from ite_eq_right (by simpa using hj)] at H2
      refine .done ⟨_, _, H2.mono fun c hc => hc.imp id fun hc => ?_⟩
      obtain ⟨i, h1, h2⟩ := hc
      have : i = 0 := by omega
      subst this; simpa using h2

/-- The loop that asks at its top. -/
def CntT (o : Option Nat) (t : Rt) (s : List Nat) (n L ret E cl k : Nat) : Prop :=
  Goes o t 15 s L (Cs.at0 n) [false] (cl, Cs.cl n ret (.x 7) (some (.cmp (.x 10) (.k 0))), [.q (.sl (.k 0) (.x 10)) true]) ∧
  Goes o t 15 s L (Cs.at0 n) [true] (E, { Cs.at0 n with fl := some (.cmp (.x 10) (.k 0)) }, [.q (.sl (.k 0) (.x 10)) false]) ∧
  Goes o t 15 s ret (Cs.at0 n) [] (L, { Cs.at0 n with r := ((Cs.at0 n).r.set 7 (.add (.x 7) (.k (UInt64.ofNat k)))).set 10 (.add (.x 10) (.k 18446744073709551615)), fl := some (.cmp (.x 10) (.k 1)) }, [])

theorem On.cntT {L ret E cl k : Nat} (hU : CntT o t s n L ret E cl k) (hk : k < 2 ^ 64) (hT : CAt C.code C.base B o t) (ho : C.Ok) (hA : B + cl = C.A)
    (hn7 : n ≤ 7) (hr : loc (B + ret) < 2 ^ 64) : ∀ (j : Nat) {a : UInt64} {T : Nat → Prop} {M : Nat → UInt8} {R : Nat → UInt64} {m : X}, On C T B L M R st m → st.length = n → R 7 = a → nn (R 10) = j →
    (∀ c, Evr a k j c → C.D c) → Rch C.code C.base (fun m' => ∃ M' R', On C (fun c => T c ∨ Evr a k j c) B E M' R' st m') m
  | 0, a, T, M, R, m, h, hn, h7, h10, hd => by
    refine (h.run hU.2.1 hT hn (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem (q_sl (u := 0) (v := R 10) rfl rfl _ (by rw [nn_slt, h10]; rfl)) nofun)).mono fun m1 H1 => ?_
    rw [show List.map _ _ = st from st_at hn] at H1
    exact ⟨_, _, H1.mono fun c hc => hc.elim id fun ⟨i, h1, _⟩ => absurd h1 (Nat.not_lt_zero _)⟩
  | j + 1, a, T, M, R, m, h, hn, h7, h10, hd => by
    have d0 := hd a.toNat ⟨0, Nat.succ_pos _, by omega⟩
    have ea : a = UInt64.ofNat a.toNat := UInt64.ofNat_toNat.symm
    refine (h.call hU.1 hT ho hA hn hn7 hr (al_mem (q_sl (u := 0) (v := R 10) rfl rfl _ (by rw [nn_slt, h10]; exact decide_eq_true (Nat.succ_pos _))) nofun) (c := a.toNat) (h7.trans ea) d0).trans fun m1 ⟨M1, R1, H1, k1, _⟩ => ?_
    have e10 : R1 10 = R 10 := k1 10 (by decide)
    have nx := nn_dec (k := R1 10) (by rw [e10, h10]; exact Nat.succ_pos _)
    rw [e10, h10, Nat.add_sub_cancel, ← e10] at nx
    have big : 1 < j + 1 → a.toNat + k < 2 ^ 64 := fun q => by have := (ho.rt _ (hd (a.toNat + k * 1) ⟨1, q, rfl⟩)).2.1; omega
    refine (H1.run hU.2.2 hT hn (.of rfl rfl rfl rfl rfl rfl rfl) nofun).trans fun m2 H2 => ?_
    rw [show List.map _ _ = st from st_at hn] at H2
    have sub := fun c => Evr.next (c := c) (Nat.succ_pos j) big hk
    refine (On.cntT hU hk hT ho hA hn7 hr j (a := a + UInt64.ofNat k) H2 hn (congrArg (· + UInt64.ofNat k) ((k1 7 (by decide)).trans h7)) nx fun c hc => hd c ((sub c).mpr (.inr hc))).mono fun m3 ⟨M3, R3, H3⟩ => ⟨M3, R3, H3.mono fun c hc => ?_⟩
    rcases hc with hc | hc
    · exact .inl (.inl hc)
    · rcases (sub c).mp hc with q | q
      · exact .inl (.inr q)
      · exact .inr q
end
end Mvmproof.Gcp
