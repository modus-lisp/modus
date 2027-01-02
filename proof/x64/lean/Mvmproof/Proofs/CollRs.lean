import Mvmproof.Proofs.CollRoot
import Mvmproof.CollRoots

/-!
# While the roots are looked at

`Rcx`: what a collection starts from, and which words of memory are what: the roots, those the collector reads and that stay, those it writes for itself.
`On`: the machine is somewhere in the code that looks at the roots, some of them (`T`) looked at.  `On.scan`: one call of `scan_word`.
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Oth]

structure Rcx where
  code : List UInt8
  /-- where the image is, and `scan_word` -/
  (base A : Nat)
  G : Geo
  /-- memory when the first root is looked at -/
  M0 : Nat → UInt8
  top : Nat
  sp : UInt64
  z : Sgt
  /-- RBP -/
  bp : UInt64
  /-- bytes of words that are read and stay -/
  K : Nat → Prop
  /-- the roots -/
  D : Nat → Prop
  /-- bytes of the words the collector writes for itself -/
  W : Nat → Prop
  /-- of these, those that are known to hold what `Xv` has there -/
  Xb : Nat → Prop := fun _ => False
  Xv : Nat → UInt8 := fun _ => 0

structure Rcx.Ok (C : Rcx) : Prop where
  ok : C.G.Ok
  wf : Wf C.G C.M0 C.top
  fit : 120 ≤ C.sp.toNat
  kp : ∀ a, C.K a → a < 2 ^ 64 ∧ ¬ C.G.H a ∧ ¬ C.G.In a ∧ ¬ C.W a ∧ Off C.sp 15 a
  own : ∀ a, Own C.G C.M0 a → C.K a
  gs : C.z.2.1 = C.G.gs
  rt : ∀ c, C.D c → c % 8 = 0 ∧ c + 8 < 2 ^ 64 ∧ ∀ i, i < 8 → ¬ C.G.H (c + i) ∧ ¬ C.G.In (c + i) ∧ ¬ C.K (c + i) ∧ ¬ C.W (c + i) ∧ Off C.sp 15 (c + i)
  /-- what a root points to can be reached -/
  rp : ∀ c, C.D c → ∀ x k, Isp C.G C.M0 (read64 C.M0 (UInt64.ofNat c)) x k → C.G.P x k
  xs : ∀ a, C.W a → ¬ C.G.H a ∧ ¬ C.G.In a ∧ Off C.sp 15 a
  xw : ∀ a, C.Xb a → C.W a ∧ a < 2 ^ 64 := by exact fun _ h => h.elim
  /-- no other thread writes a word that stays, or has to do with a root or a word that the collector writes -/
  kO : ∀ a, C.K a → ¬ Oth.D a := by exact fun _ _ => id
  rO : ∀ c, C.D c → ∀ i, i < 8 → ¬ Oth.D (c + i) := by exact fun _ _ _ _ => id
  /-- but another may read a root that is no pointer: the collector does not write it -/
  rR : ∀ c, C.D c → ∀ x k, Isp C.G C.M0 (read64 C.M0 (UInt64.ofNat c)) x k → ∀ i, i < 8 → ¬ Oth.R (c + i) := by exact fun _ _ _ _ _ _ _ => id
  xO : ∀ a, C.W a → Oth.Free a := by exact fun _ _ => ⟨id, id⟩

/-- The word at `a` is one that stays. -/
def Rcx.Kw (C : Rcx) (a : UInt64) : Prop := ∀ i : Nat, i < 8 → C.K (a + i.toUInt64).toNat

/-- Those of `T` have been looked at.  `L`: what has been copied. -/
structure Rs (C : Rcx) (L : List Ob) (p : Nat) (T : Nat → Prop) (M : Nat → UInt8) : Prop where
  inv : Inv C.G C.M0 L (fun _ => False) p M
  rest : ∀ a, a < 2 ^ 64 → ¬ C.G.H a → ¬ C.G.In a → ¬ C.W a → (∀ c, C.D c → ¬ (c ≤ a ∧ a < c + 8)) → M a = C.M0 a
  rt : ∀ c, C.D c → (T c → Sc C.G C.M0 L (read64 C.M0 (UInt64.ofNat c)) (read64 M (UInt64.ofNat c))) ∧
    (read64 M (UInt64.ofNat c) = read64 C.M0 (UInt64.ofNat c) ∨ Sc C.G C.M0 L (read64 C.M0 (UInt64.ofNat c)) (read64 M (UInt64.ofNat c)))
  xk : ∀ a, C.Xb a → M a = C.Xv a

/-- At offset `pc` of the code at `B`. -/
structure On (C : Rcx) (T : Nat → Prop) (B pc : Nat) (M : Nat → UInt8) (R : Nat → UInt64) (st : List UInt64) (m : X) : Prop where
  rs : ∃ L p, Rs C L p T M ∧ R 13 = UInt64.ofNat p
  cx : Cpx C.code C.base C.A C.G C.sp 15 M R
  bp : R 5 = C.bp
  pt : Pt B C.sp 15 C.z pc M R st m

section
variable {C : Rcx} {T T' : Nat → Prop} {B pc : Nat} {M M' : Nat → UInt8} {R R' : Nat → UInt64} {st st0 : List UInt64} {m m' : X} {L : List Ob} {p : Nat}
  {sp : UInt64} {cap cap' : Nat} {z : Sgt} {code : List UInt8} {base A : Nat} {G : Geo} {M0 : Nat → UInt8} {top : Nat}

/-! ## Another view of the stack -/

instance (a : Nat) : Decidable (Off sp cap a) := by unfold Off; infer_instance

/-- `M` off the stack, `N` on it. -/
def vw (sp : UInt64) (cap : Nat) (M N : Nat → UInt8) (a : Nat) : UInt8 := if Off sp cap a then M a else N a

theorem off_dn (hc : 8 * cap ≤ sp.toNat) (k : cap' + st0.length ≤ cap) {a : Nat} (h : Off sp cap a) : Off (sp - UInt64.ofNat (8 * st0.length)) cap' a := by
  unfold Off at h ⊢; rw [down_toNat (by omega)]; omega

theorem down_len (n k : Nat) : sp - UInt64.ofNat (8 * n) - UInt64.ofNat (8 * k) = sp - UInt64.ofNat (8 * (k + n)) := by
  rw [sub_sub', Nat.mul_add, Nat.add_comm (8 * k), UInt64.ofNat_add]

theorem words_dn {N : Nat → UInt8} : ∀ {st : List UInt64}, Words N sp (st ++ st0) ↔ Words N (sp - UInt64.ofNat (8 * st0.length)) st ∧ Words N sp st0
  | [] => ⟨fun h => ⟨trivial, h⟩, And.right⟩
  | w :: st => by
    show (_ ∧ _) ↔ (_ ∧ _) ∧ _
    have e : sp - UInt64.ofNat (8 * st0.length) - UInt64.ofNat (8 * (st.length + 1)) = sp - UInt64.ofNat (8 * ((st ++ st0).length + 1)) := by
      rw [sub_sub', ← UInt64.ofNat_add, List.length_append]; congr 2; omega
    rw [e]; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, (words_dn.mp h2).1⟩, (words_dn.mp h2).2⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, words_dn.mpr ⟨h2, h3⟩⟩⟩

/-- The words `st0` are left alone from here on: the stack is what is above them. -/
theorem Pt.dn (H : Pt B sp cap z pc M R (st ++ st0) m) (hF : Fit sp cap) (k : cap' + st0.length ≤ cap) (l : st.length ≤ cap') :
    Pt B (sp - UInt64.ofNat (8 * st0.length)) cap' z pc (vw sp cap M m.mem) R st m := by
  have K := H.stk
  have hc := hF.le
  refine ⟨H.rip, ⟨fun _ _ => rfl, ?_, (words_dn.mp K.words).1, l, fun a _ => ?_⟩, H.reg, H.sg, fun hb => ⟨(H.kb hb).1, fun y hy => ?_⟩⟩
  · have := K.rsp; dsimp only at this ⊢
    rw [this, sub_sub', ← UInt64.ofNat_add, List.length_append]; congr 2; omega
  · unfold vw; split
    · rename_i h; exact K.oth a h
    · rfl
  · have q := (H.kb hb).2 y hy
    exact ⟨q.1, (ite_eq_left (Classical.byContradiction fun o => (hF.fr y o).2 q.1)).trans q.2⟩

/-- Back. -/
theorem Pt.up {N : Nat → UInt8} (H : Pt B (sp - UInt64.ofNat (8 * st0.length)) cap' z pc M R st m) (hF : Fit sp cap) (k : cap' + st0.length ≤ cap)
    (h0 : Words M sp st0) : Pt B sp cap z pc (vw sp cap M N) R (st ++ st0) m := by
  have K := H.stk
  have l := K.len
  have hc := hF.le
  have e := down_toNat (sp := sp) (n := 8 * st0.length) (by omega)
  dsimp only at l
  refine ⟨H.rip, ⟨fun _ _ => rfl, ?_, words_dn.mpr ⟨K.words, h0.congr (by omega) fun a h1 h2 => K.oth a (.inr (by omega))⟩, by show (st ++ st0).length ≤ _; rw [List.length_append]; omega, fun a h => ?_⟩, H.reg, H.sg, fun hb => ⟨(H.kb hb).1, fun y hy => ?_⟩⟩
  · have := K.rsp; dsimp only at this ⊢
    rw [this, sub_sub', ← UInt64.ofNat_add, List.length_append]; congr 2; omega
  · exact (K.oth a (off_dn hc k h)).trans (ite_eq_left (c := Off sp cap a) h).symm
  · have q := (H.kb hb).2 y hy
    exact ⟨q.1, (ite_eq_left (Classical.byContradiction fun o => (hF.fr y o).2 q.1)).trans q.2⟩

theorem Cpx.dn (hx : Cpx code base A G sp cap M R) (k : cap' + st0.length ≤ cap) (h : ∀ a, a < 2 ^ 64 → Own G M a → M' a = M a) :
    Cpx code base A G (sp - UInt64.ofNat (8 * st0.length)) cap' M' R := by
  have s := hx.stk
  have y := hx.keep h
  have o : ∀ {a}, Off sp cap a → Off (sp - UInt64.ofNat (8 * st0.length)) cap' a := off_dn s.fit k
  have s := y.stk
  exact ⟨y.tab, y.ok, y.mem, ⟨by have := s.fit; rw [down_toNat (by omega)]; omega, fun _ h => o (s.heap _ h), fun _ h => o (s.bm _ h), fun _ h => o (s.low _ h), fun i h => o (s.rgn i h), fun i h => o (s.arw i h), fun i h => o (s.gsw i h), fun y q => s.own y fun h => q (o h), s.hbO, s.lowO, s.rgnO, s.arwO, s.gswO⟩, y.r12, y.r14, y.lo, y.hi⟩

theorem Cpx.own (hx : Cpx code base A G sp cap M R) {a : Nat} (h : Own G M a) : Off sp cap a := by
  rcases h with ⟨w, h1, h2, h3⟩ | ⟨i, h1, rfl⟩ | ⟨i, h1, rfl⟩ | ⟨i, h1, rfl⟩
  · refine hx.stk.low _ ?_
    have : 0x10000000 ≤ w.1 ∧ w.1 + w.2 ≤ 0x10001000 := (by decide : ∀ w ∈ lowOwn, 0x10000000 ≤ w.1 ∧ w.1 + w.2 ≤ 0x10001000) w h1
    unfold Low; omega
  · exact hx.stk.rgn i h1
  · exact hx.stk.arw i h1
  · exact hx.stk.gsw i h1

/-! ## What stays -/

theorem Rcx.Ok.kM (ho : C.Ok) (h : Rs C L p T M) {a : Nat} (hk : C.K a) : M a = C.M0 a := by
  obtain ⟨h1, h2, h3, h4, -⟩ := ho.kp a hk
  refine h.rest a h1 h2 h3 h4 fun c hc q => ?_
  have := ((ho.rt c hc).2.2 (a - c) (by omega)).2.2.1
  rw [show c + (a - c) = a by omega] at this
  exact this hk

theorem Rcx.Ok.kw (ho : C.Ok) (h : Rs C L p T M) {a : UInt64} (hk : C.Kw a) : read64 M a = read64 C.M0 a := read64_agree fun i hi => ho.kM h (hk i hi)

theorem Rcx.Ok.ownM (ho : C.Ok) (h : Rs C L p T M) {a : Nat} : Own C.G M a ↔ Own C.G C.M0 a := by
  have low : ∀ a : UInt64, (a.toNat, 8) ∈ lowOwn → a.toNat + 8 ≤ 2 ^ 64 → read64 M a = read64 C.M0 a := fun a h1 h2 => ho.kw h fun i hi => ho.own _ (.inl ⟨_, h1, by
    show a.toNat ≤ _ ∧ _ < a.toNat + 8
    have := an (a := a.toNat) (i := i) (by omega); rw [UInt64.ofNat_toNat] at this; omega⟩)
  have e1 : rgn M = rgn C.M0 := by unfold rgn; rw [low 0x10000F08 (by decide) (by decide)]
  have e2 : arW M = arW C.M0 := by unfold arW; rw [low 0x10000DA8 (by decide) (by decide)]
  unfold Own; rw [e1, e2]

/-- A word that has been looked at is no pointer to where objects are taken from: looked at again, it stays. -/
theorem Sc.again {w w' : UInt64} {S : Nat → Prop} (h : Sc G M0 L w w') (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) : ∀ x k, ¬ Isp G M0 w' x k := by
  rcases h with ⟨n, e⟩ | ⟨o, h1, -, e⟩
  · rw [e]; exact n
  · intro x k q
    have f := (hI.facts ho).2.1 o h1
    have pt := hI.pte hw ho
    have tl := hw.lt
    have a := q.adr
    have : tg o.k = 1 ∨ tg o.k = 9 := by cases o.k <;> simp [tg]
    have e' := congrArg UInt64.toNat a
    rw [hi60, e, on (by omega), on q.lt] at e'
    exact F_ts ho q.src (y := x) (by omega) (by omega) rfl

/-- `c` is looked at. -/
theorem Rs.scan {L1 : List Ob} {p' c : Nat} (ho : C.Ok) (h : Rs C L p T M) (hd : C.D c) (hI : Inv C.G C.M0 (L ++ L1) (fun _ => False) p' M')
    (hs : Sc C.G C.M0 (L ++ L1) (read64 M (UInt64.ofNat c)) (read64 M' (UInt64.ofNat c)))
    (hr : ∀ a, a < 2 ^ 64 → ¬ C.G.H a → ¬ C.G.In a → ¬ (c ≤ a ∧ a < c + 8) → M' a = M a) : Rs C (L ++ L1) p' (fun a => T a ∨ a = c) M' := by
  have hc : Sc C.G C.M0 (L ++ L1) (read64 C.M0 (UInt64.ofNat c)) (read64 M' (UInt64.ofNat c)) := by
    rcases (h.rt c hd).2 with e | e
    · rw [← e]; exact hs
    · rw [hs.non (e.again h.inv ho.wf ho.ok)]; exact e.mono fun _ => List.mem_append_left _
  refine ⟨hI, fun a h1 h2 h3 h4 h5 => (hr a h1 h2 h3 (h5 c hd)).trans (h.rest a h1 h2 h3 h4 h5), fun c' hd' => ?_, fun a hx => ?_⟩
  rotate_left
  · obtain ⟨w, l⟩ := ho.xw a hx
    refine (hr a l (ho.xs a w).1 (ho.xs a w).2.1 fun q => ?_).trans (h.xk a hx)
    have := ((ho.rt c hd).2.2 (a - c) (by omega)).2.2.2.1
    rw [show c + (a - c) = a by omega] at this; exact this w
  by_cases e : c' = c
  · subst e; exact ⟨fun _ => hc, .inr hc⟩
  · have r := ho.rt c hd; have r' := ho.rt c' hd'
    have eq : read64 M' (UInt64.ofNat c') = read64 M (UInt64.ofNat c') := rd_agree (Nat.le_of_lt r'.2.1) fun b h1 h2 => by
      have := r'.2.2 (b - c') (by omega); rw [show c' + (b - c') = b by omega] at this
      exact hr b (by omega) this.1 this.2.1 (by omega)
    rw [eq]
    exact ⟨fun t => (((h.rt c' hd').1 (t.resolve_right e))).mono fun _ => List.mem_append_left _, (h.rt c' hd').2.imp id fun q => q.mono fun _ => List.mem_append_left _⟩

/-- Memory that is the same but on the stack, or in the collector's own words. -/
theorem Rs.keep (ho : C.Ok) (h : Rs C L p T M) (hm : ∀ a, a < 2 ^ 64 → ¬ C.W a → Off C.sp 15 a → M' a = M a) (hr : ∀ a, a < 2 ^ 64 → ¬ Off C.sp 15 a → M' a = C.M0 a)
    (hs : ∀ a, C.G.H a ∨ C.G.In a → Off C.sp 15 a) (hx : ∀ a, C.Xb a → M' a = M a) : Rs C L p T M' where
  xk a h1 := (hx a h1).trans (h.xk a h1)
  inv := h.inv.keep ho.wf ho.ok fun a h1 h2 => hm a h1 (fun x => h2.elim (ho.xs a x).1 (ho.xs a x).2.1) (hs a h2)
  rest a h1 h2 h3 h4 h5 := by
    by_cases q : Off C.sp 15 a
    · exact (hm a h1 h4 q).trans (h.rest a h1 h2 h3 h4 h5)
    · exact hr a h1 q
  rt c hd := by
    have r := ho.rt c hd
    have eq : read64 M' (UInt64.ofNat c) = read64 M (UInt64.ofNat c) := rd_agree (Nat.le_of_lt r.2.1) fun b h1 h2 => by
      have := r.2.2 (b - c) (by omega); rw [show c + (b - c) = b by omega] at this
      exact hm b (by omega) this.2.2.2.1 this.2.2.2.2
    rw [eq]; exact h.rt c hd

theorem Rs.mono (h : Rs C L p T M) (ht : ∀ a, T' a → T a) : Rs C L p T' M := ⟨h.inv, h.rest, fun c hd => ⟨fun t => (h.rt c hd).1 (ht c t), (h.rt c hd).2⟩, h.xk⟩
theorem On.mono (h : On C T B pc M R st m) (ht : ∀ a, T' a → T a) : On C T' B pc M R st m :=
  ⟨let ⟨L, p, h1, h2⟩ := h.rs; ⟨L, p, h1.mono ht, h2⟩, h.cx, h.bp, h.pt⟩

/-- **A root is looked at**, from code at `B` with `st` on its stack. -/
theorem On.scan (ho : C.Ok) {c : Nat} {pc' : Nat} {r : UInt64} (h : On C T B pc M R (r :: st) m) (hpc : B + pc = C.A) (hc : R 0 = UInt64.ofNat c) (hd : C.D c)
    (hl : st.length ≤ 7) (hB : loc (B + pc') < 2 ^ 64) (hr : r = UInt64.ofNat (loc (B + pc'))) :
    Rch C.code C.base (fun m' => ∃ M' R', On C (fun a => T a ∨ a = c) B pc' M' R' st m' ∧ Kp R R' ∧ R' 0 = R 0 ∧ R' 2 = R 2) m := by
  obtain ⟨L, p, hR, hp⟩ := h.rs
  have hx := h.cx
  have fit := hx.stk.fit
  have hD := ho.rt c hd
  have ow := fun a => ho.ownM hR (a := a)
  have w0 := (words_dn (st := [r])).mp h.pt.stk.words
  have p0 : Pt C.A C.sp 15 C.z 0 M R ([r] ++ st) m := h.pt.re (by rw [hpc]; rfl) rfl
  have p1 := p0.dn (cap' := 8) hx.stk.F (by omega) (by show 1 ≤ 8; omega)
  have on1 : ∀ a, Off C.sp 15 a → vw C.sp 15 M m.mem a = M a := fun a q => ite_eq_left q
  have x1 : Cpx C.code C.base C.A C.G (C.sp - UInt64.ofNat (8 * st.length)) 8 (vw C.sp 15 M m.mem) R := hx.dn (by omega) fun a _ q => on1 a (hx.own q)
  have i1 : Inv C.G C.M0 L (fun _ => False) p (vw C.sp 15 M m.mem) := hR.inv.keep ho.wf ho.ok fun a _ q => on1 a (q.elim (hx.stk.heap a) (hx.stk.bm a))
  have ow1 : ∀ a, Own C.G (vw C.sp 15 M m.mem) a → Own C.G M a := fun a q => by
    obtain ⟨e1, e2, -⟩ := At.keep (M' := vw C.sp 15 M m.mem) hx.mem fun a _ q => on1 a (hx.own q)
    unfold Own at q ⊢; rwa [e1, e2] at q
  have cO : ∀ a, c ≤ a → a < c + 8 → Off C.sp 15 a := fun a h1 h2 => by
    have := (hD.2.2 (a - c) (by omega)).2.2.2.2; rwa [show c + (a - c) = a by omega] at this
  have ec : ∀ {N N' : Nat → UInt8}, (∀ a, Off C.sp 15 a → N a = N' a) → read64 N (UInt64.ofNat c) = read64 N' (UInt64.ofNat c) := fun q => rd_agree (Nat.le_of_lt hD.2.1) fun b h1 h2 => q b (cO b h1 h2)
  have hM : ∀ x k, Isp C.G C.M0 (read64 (vw C.sp 15 M m.mem) (UInt64.ofNat c)) x k → Isp C.G C.M0 (read64 C.M0 (UInt64.ofNat c)) x k := fun x k q => by
    rw [ec on1] at q
    rcases (hR.rt c hd).2 with e | e
    · rwa [e] at q
    · exact absurd q (e.again hR.inv ho.wf ho.ok x k)
  have hP := fun x k q => ho.rp c hd x k (hM x k q)
  have hRot : Rot C.G (vw C.sp 15 M m.mem) (C.sp - UInt64.ofNat (8 * st.length)) c := ⟨Nat.le_of_lt hD.2.1, fun i hi => ⟨(hD.2.2 i hi).1, (hD.2.2 i hi).2.1⟩, fun i hi => ⟨off_dn fit (by omega) (hD.2.2 i hi).2.2.2.2, ho.rO c hd i hi⟩,
    fun x k q => ho.rR c hd x k (hM x k ((i1.isp ho.wf ho.ok).mp q)), fun i hi q => (hD.2.2 i hi).2.2.1 (ho.own _ ((ow _).mp (ow1 _ q)))⟩
  refine (root_ok x1 ho.wf i1 hp hc hRot hP ho.gs p1).trans fun m1 ⟨L1, p2, M1, R1, hI1, n1, sc, oth, pp, hx1, k1, c13, c0, c2, H1⟩ => ?_
  have aH : ∀ a, C.G.H a ∨ C.G.In a → Off C.sp 15 a := fun a q => q.elim (hx.stk.heap a) (hx.stk.bm a)
  refine (sw_ret (B := B) (pc := pc') hx1.tab hx1.stk.F hB hr H1).mono fun m2 H2 => ?_
  have s64 := toNat_lt64 C.sp
  have w1 : Words M1 C.sp st := by
    refine w0.2.congr (by omega) fun a h1 h2 => ?_
    have no : ¬ Off C.sp 15 a := fun q => by unfold Off at q; omega
    rw [oth a (by omega) (fun q => no (aH a (.inl q))) (fun q => no (aH a (.inr q))) (fun q => no (cO a q.1 q.2))]
    exact ite_eq_right no
  have H3 := H2.up (N := M) (cap := 15) hx.stk.F (by omega) w1
  have on2 : ∀ a, Off C.sp 15 a → vw C.sp 15 M1 M a = M1 a := fun a q => ite_eq_left q
  have rr : ∀ a, a < 2 ^ 64 → ¬ C.G.H a → ¬ C.G.In a → ¬ (c ≤ a ∧ a < c + 8) → vw C.sp 15 M1 M a = M a := fun a h1 h2 h3 h4 => by
    by_cases q : Off C.sp 15 a
    · rw [on2 a q, oth a h1 h2 h3 h4, on1 a q]
    · exact ite_eq_right q
  have i2 := hI1.keep ho.wf ho.ok (M' := vw C.sp 15 M1 M) fun a _ q => on2 a (aH a q)
  have R2 := hR.scan ho hd i2 (by rw [ec on2, ← ec on1]; exact sc) rr
  exact ⟨_, _, ⟨⟨_, _, R2, c13⟩, (hx.kp k1).keep fun a h1 q => rr a h1 (fun g => ((ho.kp a (ho.own _ ((ow _).mp q))).2.1 g)) (fun g => ((ho.kp a (ho.own _ ((ow _).mp q))).2.2.1 g)) fun g => by
      have := (hD.2.2 (a - c) (by omega)).2.2.1; rw [show c + (a - c) = a by omega] at this; exact this (ho.own _ ((ow _).mp q)),
    (k1 5 (by decide)).trans h.bp, H3⟩, k1, c0, c2⟩
end
end Mvmproof.Gcp
