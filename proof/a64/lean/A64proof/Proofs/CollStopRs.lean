import A64proof.CollStopR
import A64proof.Proofs.CollStop

/-!
# While the roots of the stopped threads are looked at

The collector keeps four words in its frame for this, from SP + 24 (`Rcx.sw`): which record or piece is next, where the stack or the piece ends, the thread's window and how far it is from the first one.
They are among the roots, as they are on the caller's stack, and have been looked at when they are used; what is in them then is of no interest to the program (`Rcx.W`).
`Os`: as `On0`, and `V` is in them.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

def Rcx.sw (C : Rcx) (j : Nat) : UInt64 := UInt64.ofNat C.sp + UInt64.ofNat (24 + 8 * j)

structure Rcx.Wok [Oth] (C : Rcx) : Prop where
  ok : C.Ok
  lt : C.sp + 56 < 2 ^ 64
  ws : ∀ c, C.W c ↔ ∃ j, j < 4 ∧ c = (C.sw j).toNat
  wd : ∀ c, C.W c → C.D c
  wr : ∀ c, C.W c → ∀ i, i < 8 → ¬ Oth.R (c + i) := by exact fun _ _ _ _ => Oth.Nr.r _

structure Os [Oth] (C : Rcx) (V : Nat → UInt64) (T : Nat → Prop) (B pc : Nat) (R : Nat → UInt64) (m : A64proof.A) : Prop extends On0 C T B pc R m where
  w : ∀ j, j < 4 → read64 m.mem (C.sw j) = V j

section
variable {C : Rcx} {T T' : Nat → Prop} {B pc p : Nat} {M M' : Nat → UInt8} {R R' : Nat → UInt64} {m m' : A64proof.A} {L : List Ob} {W : List UInt32} {t : List I} {V : Nat → UInt64}
variable [Oth]

/-! None of the others' are: a word that stays, a root, and what is either. -/
theorem Rcx.Ok.nK (ho : C.Ok) {a : UInt64} (h : C.Kw a) : ∀ i : Nat, i < 8 → ¬ Oth.D (a + i.toUInt64).toNat := fun i hi => ho.oK _ (h i hi)
theorem Rcx.Ok.nD (ho : C.Ok) {a : UInt64} (h : C.D a.toNat) : ∀ i : Nat, i < 8 → ¬ Oth.D (a + i.toUInt64).toNat := fun i hi => by
  have r := (ho.rt _ h).2.1
  have := an (a := a.toNat) (i := i) (by omega)
  rw [UInt64.ofNat_toNat] at this; rw [this]; exact ho.oD _ h i hi
theorem Rcx.Ok.nW' (ho : C.Ok) {a : UInt64} (h : C.Kw a ∨ (C.D a.toNat ∧ ¬ C.W a.toNat)) : ∀ i : Nat, i < 8 → ¬ Oth.D (a + i.toUInt64).toNat := h.elim ho.nK fun h => ho.nD h.1

theorem sw_n (hW : C.Wok) {j : Nat} (hj : j < 4) : (C.sw j).toNat = C.sp + 24 + 8 * j := by
  have := hW.lt
  exact (addN (a := C.sp) (b := 24 + 8 * j) (on (by omega)) (on (by omega)) (by omega)).trans (by omega)
theorem Rcx.Wok.w (hW : C.Wok) {j : Nat} (hj : j < 4) : C.W (C.sw j).toNat := (hW.ws _).mpr ⟨j, hj, rfl⟩

theorem Rcx.Wok.n (hW : C.Wok) {j : Nat} (hj : j < 4) : ∀ i : Nat, i < 8 → ¬ Oth.D (C.sw j + i.toUInt64).toNat := hW.ok.nD (hW.wd _ (hW.w hj))

theorem Rcx.Wok.rw (hW : C.Wok) : Unr (· < 4) C.sw := fun j hj i hi => by
  have := sw_n hW hj; have := hW.lt
  have e := an (a := (C.sw j).toNat) (i := i) (by omega)
  rw [UInt64.ofNat_toNat] at e; rw [e]; exact hW.wr _ (hW.w hj) i hi

/-- Two roots are the same or apart. -/
theorem Rcx.Ok.dd (ho : C.Ok) {c d : Nat} (h1 : C.D c) (h2 : C.D d) (n : c ≠ d) {y : Nat} (hy : c ≤ y ∧ y < c + 8) : ¬ (d ≤ y ∧ y < d + 8) := by
  have a := (ho.rt c h1).1; have b := (ho.rt d h2).1; omega
/-- A word that stays is none of the roots. -/
theorem Rcx.Ok.kd (ho : C.Ok) {d y : Nat} (h2 : C.D d) (hk : C.K y) : ¬ (d ≤ y ∧ y < d + 8) := fun q => by
  have := ((ho.rt d h2).2.2 (y - d) (by omega)).2.2.1
  rw [show d + (y - d) = y by omega] at this; exact this hk

/-- The collector writes its own words. -/
theorem Rs.wr (hW : C.Wok) (h : Rs C L p T M) (e : ∀ y, (∀ c, C.W c → ¬ (c ≤ y ∧ y < c + 8)) → M' y = M y) : Rs C L p T M' := by
  have ho := hW.ok
  refine ⟨h.inv.keep ho.wf ho.ok fun a _ hh => e a fun c hc q => ?_, fun a a1 a2 a3 a4 => (e a fun c hc => a4 c (hW.wd c hc)).trans (h.rest a a1 a2 a3 a4), fun c hd hn => ?_⟩
  · have := (ho.rt c (hW.wd c hc)).2.2 (a - c) (by omega)
    rw [show c + (a - c) = a by omega] at this; exact hh.elim this.1 this.2.1
  · rw [rd_agree (M' := M) (Nat.le_of_lt (ho.rt c hd).2.1) fun b h1 h2 => e b fun d hc => ho.dd hd (hW.wd d hc) (fun q => hn (q ▸ hc)) ⟨h1, h2⟩]
    exact h.rt c hd hn

theorem nest_w (hW : C.Wok) {ρ : Vl} (hv : ∀ j, j < 4 → read64 (ρ.m 0) (C.sw j) = V j) : ∀ l : List (Nat × Ex × Ex), (∀ q ∈ l, q.1 < 4 ∧ q.2.1.w ρ = C.sw q.1) →
    (∀ y, (∀ c, C.W c → ¬ (c ≤ y ∧ y < c + 8)) → (nest l).mm ρ y = ρ.m 0 y) ∧ ∀ j, j < 4 → read64 ((nest l).mm ρ) (C.sw j) = sets ρ V l j
  | [], _ => ⟨fun _ _ => rfl, hv⟩
  | (i, a, v) :: l, hq => by
    obtain ⟨h1, h2⟩ := nest_w hW hv l fun q hq' => hq q (List.mem_cons_of_mem _ hq')
    obtain ⟨hi, ha⟩ := hq _ List.mem_cons_self
    have lt := hW.lt
    have li : ∀ j, j < 4 → (C.sw j).toNat + 8 ≤ 2 ^ 64 := fun j hj => by rw [sw_n hW hj]; omega
    have e : (nest ((i, a, v) :: l)).mm ρ = write64 ((nest l).mm ρ) (C.sw i) (v.w ρ) := by rw [← ha]; rfl
    rw [e]
    refine ⟨fun y hy => (wr_out (li i hi) (hy _ (hW.w hi))).trans (h1 y hy), fun j hj => ?_⟩
    show _ = set (sets ρ V l) i (v.w ρ) j
    unfold set; split
    · rename_i e; subst e; exact read64_write64 _ _ _
    · rename_i e
      exact (rd_apart (li i hi) (li j hj) (by unfold Ap; rw [sw_n hW hj, sw_n hW hi]; omega)).trans (h2 j hj)

theorem Os.mono (h : Os C V T B pc R m) (ht : ∀ a, T' a → T a) : Os C V T' B pc R m := ⟨h.toOn0.mono ht, h.w⟩
theorem Os.eqv {V' : Nat → UInt64} (h : Os C V T B pc R m) (e : ∀ j, j < 4 → V j = V' j) : Os C V' T B pc R m := ⟨h.toOn0, fun j hj => (h.w j hj).trans (e j hj)⟩
theorem Os.next {B' pc' : Nat} (h : Os C V T B pc R m) (e : B + 4 * pc = B' + 4 * pc') : Os C V T B' pc' R m := ⟨h.toOn0.next e, h.w⟩
/-- What is in one of the words. -/
theorem Os.rw (h : Os C V T B pc R m) {j : Nat} (hj : j < 4) : readZ m.mem (R 31 + UInt64.ofNat (24 + 8 * j)) 8 = V j := by
  rw [readZ_8, show R 31 = UInt64.ofNat C.sp from (of_n h.hsp)]; exact h.w j hj

/-- One of the four words is touched. -/
theorem Os.o (h : Os C V T B pc R m) (hW : C.Wok) (j : Nat) (hj : j < 4) {l : List (Ex × Nat)} (h' : OffE Oth.D (Vl.at B C.z m.mem R) l) :
    OffE Oth.D (Vl.at B C.z m.mem R) ((.add (.x 31) (.k (UInt64.ofNat (24 + 8 * j))), 8) :: l) :=
  off_w (by show R 31 + _ = C.sw j; rw [show R 31 = UInt64.ofNat C.sp from of_n h.hsp]; rfl) (hW.n hj) h'

theorem Os.scan (hW : C.Wok) {c q n : Nat} (h : Os C V T B q R m) (hT : RtAt C.code C.base B W t) (hB : B = C.A + 4 * n) (hi : t[q]? = some (.bl (-(n + q : Nat)))) (hc : (R 9).toNat = c) (hd : C.D c ∧ ¬ C.W c) :
    Rch C.code C.base (fun m' => ∃ R', Os C V (fun a => T a ∨ a = c) B (q + 1) R' m' ∧ Sm R R' [9, 31]) m := by
  have ho := hW.ok
  refine (h.toOn0.scan ho hT hB hi hc hd.1 hd.2).mono fun m1 ⟨R1, h1, k, e⟩ => ⟨R1, ⟨h1, fun j hj => ?_⟩, k⟩
  refine .trans ?_ (h.w j hj)
  have dj := hW.wd _ (hW.w hj)
  have r := ho.rt _ dj
  refine rd_bytes (Nat.le_of_lt r.2.1) fun y hy => ?_
  have r2 := r.2.2 (y - (C.sw j).toNat) (by unfold Bw at hy; omega)
  rw [show (C.sw j).toNat + (y - (C.sw j).toNat) = y by unfold Bw at hy; omega] at r2
  exact e y r2.1 r2.2.1 r2.2.2.2 (ho.dd dj hd.1 (fun q => hd.2 (q ▸ hW.w hj)) hy)

theorem Os.runQ {stop : List Nat} {pc' : Nat} {s' : Cs} {or : List Bool} {cs : List Cn} {l : List (Ex × Nat)} (h : Os C V T B pc R m) (hg : Cs.goes t stop pc Cs.c0 or = (pc', s', cs)) (hl : Cs.goesT t stop pc Cs.c0 or = l) (hT : RtAt C.code C.base B W t)
    (hk : (∀ r ∈ [21] ++ kj, s'.gs r = Cs.c0.gs r ∧ r < 32) ∧ s'.m = .mem 0) (hcs : ∀ c ∈ cs, c.holds (Vl.at B C.z m.mem R)) (ho : OffE Oth.D (Vl.at B C.z m.mem R) l) :
    Rch C.code C.base (Os C V T B pc' (fun i => (s'.gs i).w (Vl.at B C.z m.mem R))) m :=
  (h.toOn0.runQ hg hl hT hk hcs ho).mono fun _ ⟨h1, e⟩ => ⟨h1, by rw [e]; exact h.w⟩

/-- A run that writes some of the four words, `l`. -/
theorem Os.runW (hW : C.Wok) {stop : List Nat} {pc' : Nat} {s' : Cs} {or : List Bool} {cs : List Cn} {lt : List (Ex × Nat)} (h : Os C V T B pc R m) (hg : Cs.goes t stop pc Cs.c0 or = (pc', s', cs)) (ht : Cs.goesT t stop pc Cs.c0 or = lt) (hT : RtAt C.code C.base B W t)
    (l : List (Nat × Ex × Ex)) (hk : (∀ r ∈ [21] ++ kj, s'.gs r = Cs.c0.gs r ∧ r < 32) ∧ s'.m = nest l) (hl : ∀ q ∈ l, q.1 < 4 ∧ q.2.1 = .add (.x 31) (.k (UInt64.ofNat (24 + 8 * q.1))))
    (hcs : ∀ c ∈ cs, c.holds (Vl.at B C.z m.mem R)) (hn : OffE Oth.D (Vl.at B C.z m.mem R) lt) :
    Rch C.code C.base (Os C (sets (Vl.at B C.z m.mem R) V l) T B pc' (fun i => (s'.gs i).w (Vl.at B C.z m.mem R))) m := by
  have ho := hW.ok
  obtain ⟨L, p, hR, hp⟩ := h.rs
  have hs : ∀ q ∈ l, q.1 < 4 ∧ q.2.1.w (Vl.at B C.z m.mem R) = C.sw q.1 := fun q hq => ⟨(hl q hq).1, by
    rw [(hl q hq).2]; show R 31 + _ = _; rw [show R 31 = UInt64.ofNat C.sp from of_n h.hsp]; rfl⟩
  refine (segQ hg ht hT rfl rfl rfl (c0_ok h.cx.rg) h.pt hcs hn (by rw [hk.2]; exact hW.rw.nest l hs)).mono fun m1 H => ?_
  have em : m1.mem = (nest l).mm (Vl.at B C.z m.mem R) := by rw [H.mem, hk.2]
  obtain ⟨w1, w2⟩ := nest_w hW (ρ := Vl.at B C.z m.mem R) h.w l hs
  have hR1 : Rs C L p T m1.mem := hR.wr hW (by rw [em]; exact w1)
  have k : ∀ r ∈ [21] ++ Gcr.kj, (s'.gs r).w (Vl.at B C.z m.mem R) = R r := fun r hr => by rw [(hk.1 r hr).1]; exact c0_ok h.cx.rg r (hk.1 r hr).2
  have kk : Kj R (fun i => (s'.gs i).w (Vl.at B C.z m.mem R)) := fun r hr => k r (List.mem_append_right _ hr)
  have ea : arW m.mem = arW C.M0 := by unfold arW; rw [ho.kw hR ho.k1]
  have c1 : Cpx C.code C.base C.A C.G C.sp m1.mem R := h.cx.keep ((ho.kw hR1 ho.k1).trans (ho.kw hR ho.k1).symm) ((ho.kw hR1 ho.k2).trans (ho.kw hR ho.k2).symm) fun i hi => by
    rw [ea, ho.kM hR1 (ho.k3 i hi), ho.kM hR (ho.k3 i hi)]
  refine ⟨⟨⟨L, p, hR1, ?_⟩, ⟨c1.tab, c1.ok, c1.rg.kj kk, c1.mem, c1.stk, c1.dj⟩, ?_, ?_, ⟨H.pc, H.reg, rfl, H.fx⟩⟩, by rw [em]; exact w2⟩
  · show ((s'.gs 21).w _).toNat = _; rw [k 21 (by decide)]; exact hp
  · show ((s'.gs 31).w _).toNat = _; rw [k 31 (by decide)]; exact h.hsp
  · show (s'.gs 18).w _ = _; rw [k 18 (by decide)]; exact h.r18

/-- A word that is only read is apart from the four. -/
theorem Rcx.Wok.dj (hW : C.Wok) {ρ : Vl} {e : Ex} {a : UInt64} (hk : C.Kw a) (he : e.w ρ = a) (h31 : ρ.x 31 = UInt64.ofNat C.sp) {j : Nat} (hj : j < 4) :
    (Cn.dj e 8 (.add (.x 31) (.k (UInt64.ofNat (24 + 8 * j)))) 8).holds ρ := fun i hi => by
  have h := hW.ok.kd (hW.wd _ (hW.w hj)) (hk i hi)
  have ef : (Ex.add (.x 31) (.k (UInt64.ofNat (24 + 8 * j)))).w ρ = C.sw j := by show ρ.x 31 + _ = _; rw [h31]; rfl
  rw [he, ef, UInt64.toNat_sub]
  have := u64 (a + i.toUInt64); have := sw_n hW hj; have := hW.lt; omega
theorem Os.r31 (h : Os C V T B pc R m) : (Vl.at B C.z m.mem R).x 31 = UInt64.ofNat C.sp := of_n h.hsp

/-! ## A stopped thread -/

/-- **A thread's stack**: the words from `s` to `e`. -/
theorem Os.stack (hW : C.Wok) (hT : RtAt C.code C.base B recW recT) (hB : B = C.A + 4 * 1833) {s e : Nat} (hd : ∀ i, s + 8 * i < e → C.D (s + 8 * i) ∧ ¬ C.W (s + 8 * i)) (hv : (V 1).toNat = e) :
    ∀ (n i : Nat) (T : Nat → Prop) (R : Nat → UInt64) (m : A64proof.A), e - (s + 8 * i) ≤ n → Os C V T B 24 R m → (R 26).toNat = s + 8 * i → (∀ j, j < i → s + 8 * j < e → T (s + 8 * j)) →
    Rch C.code C.base (fun m' => ∃ R', Os C V (fun c => T c ∨ ∃ i, c = s + 8 * i ∧ c < e) B 31 R' m') m
  | n, i, T, R, m, hn, h, h26, ht => by
    have w1 : ((Ex.ld (.mem 0) (.add (.x 31) (.k 32)) 8).w (Vl.at B C.z m.mem R)).toNat = e := (congrArg UInt64.toNat (h.rw (j := 1) (by decide))).trans hv
    by_cases l : s + 8 * i < e
    · have hD := hd _ l
      have r := hW.ok.rt _ hD.1
      refine (h.runQ rcS1 rcS1T hT (by decide) (al_mem (q_lt h26 w1 (dT l)) nofun) (h.o hW 1 (by decide) off_nil)).trans fun m1 h1 => ?_
      refine (h1.scan hW hT hB (by rfl) h26 hD).trans fun m2 ⟨R2, h2, k2⟩ => ?_
      refine (h2.runQ rcS2 rcS2T hT (by decide) nofun off_nil).trans fun m3 h3 => ?_
      have b26 : (R2 26).toNat = s + 8 * i := by rw [k2.kp 26 (by decide)]; exact h26
      have a26 : (R2 26 + 8).toNat = s + 8 * (i + 1) := (addN (b := 8) b26 rfl (by omega)).trans (by omega)
      cases n with
      | zero => omega
      | succ n =>
        refine (Os.stack hW hT hB hd hv n (i + 1) _ _ m3 (by omega) h3 a26 fun j hj hl => ?_).mono fun m4 ⟨R4, h4⟩ => ⟨R4, h4.mono fun c q => q.imp .inl id⟩
        by_cases e : j = i
        · subst e; exact .inr rfl
        · exact .inl (ht j (by omega) hl)
    · refine (h.runQ rcS0 rcS0T hT (by decide) (al_mem (q_lt h26 w1 (dF l)) nofun) (h.o hW 1 (by decide) off_nil)).mono fun m1 h1 => ⟨_, h1.mono fun c q => q.elim id ?_⟩
      rintro ⟨j, rfl, hl⟩
      exact ht j (by omega) hl

/-- As seen from another window. -/
def Rcx.at_ (C : Rcx) (δ : UInt64) : Rcx := { C with z := (δ, C.z.2) }

theorem Os.xs (hW : C.Wok) (hT : RtAt C.code C.base B recW recT) (hB : B = C.A + 4 * 1833) {δ : UInt64} (hd : ∀ c, (C.at_ δ).RX c → C.D c ∧ ¬ C.W c) :
    ∀ (j i : Nat) (T : Nat → Prop) (R : Nat → UInt64) (m : A64proof.A),
    i + (j + 1) = (C.at_ δ).xn → j + 1 < 2 ^ 63 → Os C V T B 43 R m → (R 26).toNat = j + 1 → R 9 = 268435608 + δ + UInt64.ofNat (8 * i) → (∀ k, k < i → T (268435608 + δ + UInt64.ofNat (8 * k)).toNat) →
    Rch C.code C.base (fun m' => ∃ R', Os C V (fun c => T c ∨ (C.at_ δ).RX c) B 48 R' m') m
  | j, i, T, R, m, hi, hj, h, h26, h9, ht => by
    refine (h.scan hW hT hB (by rfl) (c := (268435608 + δ + UInt64.ofNat (8 * i)).toNat) (congrArg UInt64.toNat h9) (hd _ ⟨i, by omega, rfl⟩)).trans fun m2 ⟨R2, h2, k2⟩ => ?_
    have b26 : (R2 26).toNat = j + 1 := by rw [k2.kp 26 (by decide)]; exact h26
    have b9 : R2 9 = 268435608 + δ + UInt64.ofNat (8 * i) := (k2.sm 9 (by decide)).trans h9
    have d := dec1 b26
    have ht' : ∀ k, k < i + 1 → T (268435608 + δ + UInt64.ofNat (8 * k)).toNat ∨ (268435608 + δ + UInt64.ofNat (8 * k)).toNat = (268435608 + δ + UInt64.ofNat (8 * i)).toNat := fun k hk => by
      by_cases e : k = i
      · subst e; exact .inr rfl
      · exact .inl (ht k (by omega))
    have q : ∀ t, decide (0 < j) = t → (Cn.q (.sl (.k 0) (.add (.x 26) (.k 18446744073709551615))) t).holds (Vl.at B C.z m2.mem R2) := fun t e =>
      q_s (u := 0) (v := R2 26 + 18446744073709551615) rfl rfl (by rw [slt0_nat (by omega), d]; exact e)
    cases j with
    | zero =>
      refine (h2.runQ rcX4 rcX4T hT (by decide) (al_mem (q _ rfl) nofun) off_nil).mono fun m3 h3 => ⟨_, h3.mono fun c q => q.elim .inl ?_⟩
      rintro ⟨k, hk, rfl⟩; exact ht' k (by omega)
    | succ j =>
      refine (h2.runQ rcX3 rcX3T hT (by decide) (al_mem (q _ (dT (by omega))) nofun) off_nil).trans fun m3 h3 => ?_
      refine (Os.xs hW hT hB hd j (i + 1) _ _ m3 (by omega) (by omega) h3 d ?_ ht').mono fun m4 ⟨R4, h4⟩ => ⟨R4, h4.mono fun c q => q.imp .inl id⟩
      show R2 9 + 8 = _
      rw [b9, show 8 * (i + 1) = 8 * i + 8 from rfl, UInt64.ofNat_add, ← UInt64.add_assoc]; rfl

theorem win_k (δ k l : UInt64) : 268435456 + δ + k = 268435456 + k + δ := by rw [UInt64.add_assoc, UInt64.add_comm δ, ← UInt64.add_assoc]

/-- **The values in its window**, which is `δ` from the first one. -/
theorem Os.extra (hW : C.Wok) (h : Os C V T B 31 R m) (hT : RtAt C.code C.base B recW recT) (hB : B = C.A + 4 * 1833) {δ : UInt64} (hv : V 3 = δ) (hk : C.Kw (268435600 + δ)) (hd : ∀ c, (C.at_ δ).RX c → C.D c ∧ ¬ C.W c) :
    Rch C.code C.base (fun m' => ∃ R' V', Os C V' (fun c => T c ∨ (C.at_ δ).RX c) B 48 R' m' ∧ V' 0 = V 0 ∧ V' 2 = 268435456 + δ) m := by
  have v3 : (Ex.ld (.mem 0) (.add (.x 31) (.k 48)) 8).w (Vl.at B C.z m.mem R) = δ := (h.rw (j := 3) (by decide)).trans hv
  have b : (Ex.add (.k 268435456) (.ld (.mem 0) (.add (.x 31) (.k 48)) 8)).w (Vl.at B C.z m.mem R) = 268435456 + δ := congrArg (268435456 + ·) v3
  have b1 : (Ex.add (.add (.k 268435456) (.ld (.mem 0) (.add (.x 31) (.k 48)) 8)) (.k 144)).w (Vl.at B C.z m.mem R) = 268435600 + δ := (congrArg (· + 144) b).trans (win_k δ 144 0)
  have w : (Ex.add (.sar (.ld (.mem 0) (.add (.add (.k 268435456) (.ld (.mem 0) (.add (.x 31) (.k 48)) 8)) (.k 144)) 8) 1) (.k 18446744073709551615)).w (Vl.at B C.z m.mem R) = (C.at_ δ).xw := by
    show sarW (readZ m.mem (Ex.w _ _) 8) 1 + 18446744073709551615 = _; rw [b1, h.rd hW.ok hk]; rfl
  have d := hW.dj hk b1 h.r31 (j := 2) (by decide)
  let l : List (Nat × Ex × Ex) := [(2, .add (.x 31) (.k 40), .add (.k 268435456) (.ld (.mem 0) (.add (.x 31) (.k 48)) 8))]
  have fi : ∀ {T' R' m'}, Os C (sets (Vl.at B C.z m.mem R) V l) T' B 48 R' m' → ∃ R' V', Os C V' T' B 48 R' m' ∧ V' 0 = V 0 ∧ V' 2 = 268435456 + δ := fun h => ⟨_, _, h, rfl, b⟩
  have oX : OffE Oth.D (Vl.at B C.z m.mem R) [(.add (.x 31) (.k 48), 8), (.add (.x 31) (.k 40), 8), (.add (.add (.k 268435456) (.ld (.mem 0) (.add (.x 31) (.k 48)) 8)) (.k 144), 8)] :=
    h.o hW 3 (by decide) (h.o hW 2 (by decide) (off_w b1 (hW.ok.nK hk) off_nil))
  have none : (C.at_ δ).xn = 0 → ∀ c, T c ∨ (C.at_ δ).RX c → T c := fun e c q => q.elim id fun ⟨i, hi, _⟩ => by omega
  cases a : slt 0 (C.at_ δ).xw with
  | false =>
    exact (h.runW hW rcX0 rcX0T hT l (by decide) (by decide) (al_mem d (al_mem (q_s (a := .k 0) rfl w a) nofun)) oX).mono fun m1 h1 => fi (h1.mono (none (by unfold Rcx.xn nn; rw [a]; split <;> rfl)))
  | true =>
    cases b : slt 16 (C.at_ δ).xw with
    | true =>
      exact (h.runW hW rcX1 rcX1T hT l (by decide) (by decide) (al_mem d (al_mem (q_s (a := .k 0) rfl w a) (al_mem (q_s (a := .k 16) rfl w b) nofun))) oX).mono fun m1 h1 => fi (h1.mono (none (by unfold Rcx.xn; rw [b]; rfl)))
    | false =>
      have e : (C.at_ δ).xn = (C.at_ δ).xw.toNat := (ite_eq_right (by rw [b]; exact Bool.false_ne_true)).trans (ite_eq_left a)
      have q := slt0 a
      obtain ⟨j, hj⟩ : ∃ j, (C.at_ δ).xn = j + 1 := ⟨(C.at_ δ).xn - 1, by omega⟩
      refine (h.runW hW rcX2 rcX2T hT l (by decide) (by decide) (al_mem d (al_mem (q_s (a := .k 0) rfl w a) (al_mem (q_s (a := .k 16) rfl w b) nofun))) oX).trans fun m1 h1 => ?_
      refine (Os.xs hW hT hB hd j 0 T _ m1 (by omega) (by omega) h1 ((congrArg UInt64.toNat w).trans (by omega)) ?_ nofun).mono fun m2 ⟨R2, h2⟩ => fi h2
      exact (congrArg (· + 152) (congrArg (268435456 + ·) v3)).trans ((win_k δ 152 0).trans (UInt64.add_zero _).symm)

theorem Os.bs (hW : C.Wok) (hT : RtAt C.code C.base B recW recT) (hB : B = C.A + 4 * 1833) {δ : UInt64} (hd : ∀ c, (C.at_ δ).RB c → C.D c ∧ ¬ C.W c) :
    ∀ (j i : Nat) (T : Nat → Prop) (R : Nat → UInt64) (m : A64proof.A),
    i + (j + 1) = (C.at_ δ).hn → j + 1 < 2 ^ 63 → Os C V T B 71 R m → (R 26).toNat = j + 1 → R 9 = (C.at_ δ).hs + UInt64.ofNat (16 * i) → (∀ k, k < i → T ((C.at_ δ).hs + UInt64.ofNat (16 * k)).toNat) →
    Rch C.code C.base (fun m' => ∃ R', Os C V (fun c => T c ∨ (C.at_ δ).RB c) B 1 R' m') m
  | j, i, T, R, m, hi, hj, h, h26, h9, ht => by
    refine (h.scan hW hT hB (by rfl) (c := ((C.at_ δ).hs + UInt64.ofNat (16 * i)).toNat) (congrArg UInt64.toNat h9) (hd _ ⟨i, by omega, rfl⟩)).trans fun m2 ⟨R2, h2, k2⟩ => ?_
    have b26 : (R2 26).toNat = j + 1 := by rw [k2.kp 26 (by decide)]; exact h26
    have b9 : R2 9 = (C.at_ δ).hs + UInt64.ofNat (16 * i) := (k2.sm 9 (by decide)).trans h9
    have d := dec1 b26
    have ht' : ∀ k, k < i + 1 → T ((C.at_ δ).hs + UInt64.ofNat (16 * k)).toNat ∨ ((C.at_ δ).hs + UInt64.ofNat (16 * k)).toNat = ((C.at_ δ).hs + UInt64.ofNat (16 * i)).toNat := fun k hk => by
      by_cases e : k = i
      · subst e; exact .inr rfl
      · exact .inl (ht k (by omega))
    have q : ∀ t, decide (0 < j) = t → (Cn.q (.sl (.k 0) (.add (.x 26) (.k 18446744073709551615))) t).holds (Vl.at B C.z m2.mem R2) := fun t e =>
      q_s (u := 0) (v := R2 26 + 18446744073709551615) rfl rfl (by rw [slt0_nat (by omega), d]; exact e)
    cases j with
    | zero =>
      refine (h2.runQ rcV4 rcV4T hT (by decide) (al_mem (q _ rfl) nofun) off_nil).mono fun m3 h3 => ⟨_, h3.mono fun c q => q.elim .inl ?_⟩
      rintro ⟨k, hk, rfl⟩; exact ht' k (by omega)
    | succ j =>
      refine (h2.runQ rcV3 rcV3T hT (by decide) (al_mem (q _ (dT (by omega))) nofun) off_nil).trans fun m3 h3 => ?_
      refine (Os.bs hW hT hB hd j (i + 1) _ _ m3 (by omega) (by omega) h3 d ?_ ht').mono fun m4 ⟨R4, h4⟩ => ⟨R4, h4.mono fun c q => q.imp .inl id⟩
      show R2 9 + 16 = _
      rw [b9, show 16 * (i + 1) = 16 * i + 16 from rfl, UInt64.ofNat_add, ← UInt64.add_assoc]; rfl

/-- **Its bindings.** -/
theorem Os.binds (hW : C.Wok) (h : Os C V T B 48 R m) (hT : RtAt C.code C.base B recW recT) (hB : B = C.A + 4 * 1833) {δ : UInt64} (hv : V 2 = 268435456 + δ) (kd : δ = 0 → C.Kw 268438880)
    (kc : (C.at_ δ).hb ≠ 0 → C.Kw (268435456 + (C.at_ δ).hb + 3160)) (ke : 0 < (C.at_ δ).hn → C.Kw (268435456 + (C.at_ δ).hb + 3168)) (hd : ∀ c, (C.at_ δ).RB c → C.D c ∧ ¬ C.W c) :
    Rch C.code C.base (fun m' => ∃ R', Os C V (fun c => T c ∨ (C.at_ δ).RB c) B 1 R' m') m := by
  have ho := hW.ok
  have v2 : (Ex.ld (.mem 0) (.add (.x 31) (.k 40)) 8).w (Vl.at B C.z m.mem R) = 268435456 + δ := (h.rw (j := 2) (by decide)).trans hv
  have none : (C.at_ δ).hn = 0 → ∀ c, T c ∨ (C.at_ δ).RB c → T c := fun e c q => q.elim id fun ⟨i, hi, _⟩ => by omega
  have s1 : Rch C.code C.base (fun m' => ∃ R', ((C.at_ δ).hb = 0 ∧ Os C V T B 1 R' m') ∨ ((C.at_ δ).hb ≠ 0 ∧ R' 9 = 268435456 + (C.at_ δ).hb ∧ Os C V T B 60 R' m')) m := by
    by_cases e : δ = 0
    · have q1 := q_e (ρ := Vl.at B C.z m.mem R) true v2 (b := .k 268435456) (v := 268435456) rfl (dT (by rw [e]; rfl))
      have w : (Ex.shl (.shr (.ld (.mem 0) (.k 268438880) 8) 8) 8).w (Vl.at B C.z m.mem R) = (C.at_ δ).hb := by
        show readZ m.mem 268438880 8 >>> 8 <<< 8 = _; rw [h.rd ho (kd e)]; unfold Rcx.hb; rw [ite_eq_left (show (C.at_ δ).z.1 = 0 from e)]; rfl
      have oW : OffE Oth.D (Vl.at B C.z m.mem R) [(.add (.x 31) (.k 40), 8), (.k 268438880, 8)] := h.o hW 2 (by decide) (off_w rfl (ho.nK (kd e)) off_nil)
      by_cases f : (C.at_ δ).hb = 0
      · exact (h.runQ rcW1 rcW1T hT (by decide) (al_mem q1 (al_mem (q_e true w rfl (dT f)) nofun)) oW).mono fun m1 h1 => ⟨_, .inl ⟨f, h1⟩⟩
      · refine (h.runQ rcW2 rcW2T hT (by decide) (al_mem q1 (al_mem (q_e false w rfl (dF f)) nofun)) oW).mono fun m1 h1 => ⟨_, .inr ⟨f, ?_, h1⟩⟩
        show Ex.w _ _ + Ex.w _ _ = _; rw [w, v2, e]; rfl
    · have w : (C.at_ δ).hb = δ := ite_eq_right e
      have n : ¬ (268435456 + δ = 268435456) := fun q => e (by
        have q := congrArg (18446744073441116160 + ·) q
        rw [← UInt64.add_assoc, show (18446744073441116160 + 268435456 : UInt64) = 0 from rfl, UInt64.zero_add] at q; exact q)
      exact (h.runQ rcW0 rcW0T hT (by decide) (al_mem (q_e (b := .k 268435456) (v := 268435456) false v2 rfl (dF n)) nofun) (h.o hW 2 (by decide) off_nil)).mono fun m1 h1 => ⟨_, .inr ⟨by rw [w]; exact e, by rw [w]; exact v2, h1⟩⟩
  refine s1.trans fun m1 ⟨R1, h1⟩ => ?_
  rcases h1 with ⟨f, h1⟩ | ⟨f, e9, h1⟩
  · exact .done ⟨_, h1.mono (none (ite_eq_left f))⟩
  have w : (Ex.sar (.ld (.mem 0) (.add (.x 9) (.k 3160)) 8) 1).w (Vl.at B C.z m1.mem R1) = (C.at_ δ).hw := by
    show sarW (readZ m1.mem (R1 9 + 3160) 8) 1 = _; rw [e9, h1.rd ho (kc f)]; rfl
  have en : (C.at_ δ).hn = nn (C.at_ δ).hw := ite_eq_right f
  have oV : OffE Oth.D (Vl.at B C.z m1.mem R1) [(.add (.x 9) (.k 3160), 8)] := off_w (congrArg (· + (3160 : UInt64)) e9) (ho.nK (kc f)) off_nil
  cases a : slt 0 (C.at_ δ).hw with
  | false => exact (h1.runQ rcV0 rcV0T hT (by decide) (al_mem (q_s (a := .k 0) rfl w a) nofun) oV).mono fun m2 h2 => ⟨_, h2.mono (none (by rw [en]; unfold nn; rw [a]; rfl))⟩
  | true =>
    have q := slt0 a
    have en : (C.at_ δ).hn = (C.at_ δ).hw.toNat := by rw [en]; unfold nn; rw [a]; rfl
    have w' : (Ex.sar (.ld (.mem 0) (.add (.x 9) (.k 3168)) 8) 1).w (Vl.at B C.z m1.mem R1) = sarW ((C.at_ δ).r (268435456 + (C.at_ δ).hb + 3168)) 1 := by
      show sarW (readZ m1.mem (R1 9 + 3168) 8) 1 = _; rw [e9, h1.rd ho (ke (by omega))]; rfl
    have oV2 : OffE Oth.D (Vl.at B C.z m1.mem R1) [(.add (.x 9) (.k 3160), 8), (.add (.x 9) (.k 3168), 8)] := off_app (l := [_]) oV (off_w (congrArg (· + (3168 : UInt64)) e9) (ho.nK (ke (by omega))) off_nil)
    obtain ⟨j, hj⟩ : ∃ j, (C.at_ δ).hn = j + 1 := ⟨(C.at_ δ).hn - 1, by omega⟩
    have s2 : Rch C.code C.base (fun m' => ∃ R', Os C V T B 71 R' m' ∧ R' 26 = (C.at_ δ).hw ∧ R' 9 = (C.at_ δ).hs) m1 := by
      unfold Rcx.hs
      by_cases g : sarW ((C.at_ δ).r (268435456 + (C.at_ δ).hb + 3168)) 1 = 0
      · rw [ite_eq_left g]
        refine (h1.runQ rcV1 rcV1T hT (by decide) (al_mem (q_s (a := .k 0) rfl w a) (al_mem (q_e true w' rfl (dT g)) nofun)) oV2).mono fun m2 h2 => ⟨_, h2, w, ?_⟩
        show R1 9 + 3192 = _; rw [e9]
      · rw [ite_eq_right g]
        exact (h1.runQ rcV2 rcV2T hT (by decide) (al_mem (q_s (a := .k 0) rfl w a) (al_mem (q_e false w' rfl (dF g)) nofun)) oV2).mono fun m2 h2 => ⟨_, h2, w, congrArg (· + (8 : UInt64)) w'⟩
    refine s2.trans fun m2 ⟨R2, h2, e26, e9⟩ => ?_
    exact Os.bs hW hT hB hd j 0 T R2 m2 (by omega) (by omega) h2 (by rw [e26]; omega) (by rw [e9]; exact (UInt64.add_zero _).symm) nofun
end
end A64proof.Gcr
