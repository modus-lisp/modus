import A64proof.CollRoots
import A64proof.Proofs.CollLoopAll

/-!
# While the roots are looked at

`Rcx`: what a collection starts from, and which words of memory are what: the roots (`D`) and those that the collector reads and that stay (`K`).
`On`: the machine is somewhere in the code that looks at the roots, some of them (`T`) looked at.  `On.scan`: one call of `scan_word`.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

structure Rcx where
  code : List UInt32
  /-- where the image is, and `scan_word` -/
  (base A : Nat)
  G : Geo
  /-- memory when the first root is looked at -/
  M0 : Nat → UInt8
  top : Nat
  /-- the collector's own SP -/
  sp : Nat
  /-- TPIDR_EL0 and the vector registers -/
  z : Fx
  /-- where the stack begins -/
  sb : Nat
  /-- x18, which the collector leaves alone -/
  x18 : UInt64
  /-- bytes of words that are read and stay -/
  K : Nat → Prop
  /-- the roots -/
  D : Nat → Prop

/-- The word at `a` is one that stays. -/
def Rcx.Kw (C : Rcx) (a : UInt64) : Prop := ∀ i : Nat, i < 8 → C.K (a + i.toUInt64).toNat

structure Rcx.Ok (C : Rcx) : Prop where
  ok : C.G.Ok
  wf : Wf C.G C.M0 C.top
  /-- the collector's words below its SP are no one else's -/
  stk : C.G.Stk C.M0 C.sp
  kp : ∀ a, C.K a → ¬ C.G.H a ∧ ¬ C.G.In a ∧ ¬ SB C.sp a
  rt : ∀ c, C.D c → c % 8 = 0 ∧ c + 8 < 2 ^ 64 ∧ ∀ i, i < 8 → ¬ C.G.H (c + i) ∧ ¬ C.G.In (c + i) ∧ ¬ C.K (c + i) ∧ ¬ SB C.sp (c + i)
  /-- `scan_word` reads these -/
  k1 : C.Kw 0x10000DA8
  k2 : C.Kw 0x10000FC8
  k3 : ∀ i : Nat, i < 16 → C.K (arW C.M0 + i.toUInt64).toNat

/-- A word when the first root is looked at. -/
abbrev Rcx.r (C : Rcx) (a : UInt64) : UInt64 := read64 C.M0 a

/-- Those of `T` have been looked at.  `L`: what has been copied. -/
structure Rs (C : Rcx) (L : List Ob) (p : Nat) (T : Nat → Prop) (M : Nat → UInt8) : Prop where
  inv : Inv C.G C.M0 L (fun _ => False) p M
  rest : ∀ a, ¬ C.G.H a → ¬ C.G.In a → ¬ SB C.sp a → (∀ c, C.D c → ¬ (c ≤ a ∧ a < c + 8)) → M a = C.M0 a
  rt : ∀ c, C.D c → (T c → Sc C.G C.M0 L (C.r (UInt64.ofNat c)) (read64 M (UInt64.ofNat c))) ∧
    (read64 M (UInt64.ofNat c) = C.r (UInt64.ofNat c) ∨ Sc C.G C.M0 L (C.r (UInt64.ofNat c)) (read64 M (UInt64.ofNat c)))

/-- At word `pc` of the code at `B`. -/
structure On (C : Rcx) (T : Nat → Prop) (B pc : Nat) (R : Nat → UInt64) (m : A64proof.A) : Prop where
  rs : ∃ L p, Rs C L p T m.mem ∧ (R 21).toNat = p
  cx : Cpx C.code C.base C.A C.G C.sp m.mem R
  hsp : (R 31).toNat = C.sp
  sb : (R 23).toNat = C.sb
  r18 : R 18 = C.x18
  pt : Pt B C.z pc m.mem R m

section
variable {C : Rcx} {T T' : Nat → Prop} {B pc p : Nat} {M M' : Nat → UInt8} {R R' : Nat → UInt64} {m m' : A64proof.A} {L : List Ob} {G : Geo} {M0 : Nat → UInt8} {top : Nat} {W : List UInt32} {t : List I}

theorem Rcx.Ok.kM (ho : C.Ok) (h : Rs C L p T M) {a : Nat} (hk : C.K a) : M a = C.M0 a := by
  obtain ⟨h1, h2, h3⟩ := ho.kp a hk
  refine h.rest a h1 h2 h3 fun c hc q => ?_
  have := ((ho.rt c hc).2.2 (a - c) (by omega)).2.2.1
  rw [show c + (a - c) = a by omega] at this
  exact this hk
theorem Rcx.Ok.kw (ho : C.Ok) (h : Rs C L p T M) {a : UInt64} (hk : C.Kw a) : read64 M a = C.r a := read64_agree fun i hi => ho.kM h (hk i hi)

theorem Isp.one {M : Nat → UInt8} {w : UInt64} {x y : Nat} {k j : Bool} (h : Isp G M w x k) (h' : Isp G M w y j) : x = y ∧ k = j := h.uniq h'

/-- What a pointer becomes. -/
theorem Sc.ptr {w w' : UInt64} {x : Nat} {k : Bool} (h : Sc G M0 L w w') (hi : Isp G M0 w x k) : ∃ o ∈ L, o.x = x ∧ o.k = k ∧ w' = UInt64.ofNat (o.q + tg k) := by
  rcases h with ⟨n, -⟩ | ⟨o, h1, h2, h3⟩
  · exact absurd hi (n _ _)
  · obtain ⟨e1, e2⟩ := h2.uniq hi
    exact ⟨o, h1, e1, e2, by rw [← e2]; exact h3⟩
/-- What any other word becomes. -/
theorem Sc.non {w w' : UInt64} (h : Sc G M0 L w w') (hi : ∀ x k, ¬ Isp G M0 w x k) : w' = w := h.elim And.right fun ⟨_, _, q, _⟩ => absurd q (hi _ _)

/-- A word that has been looked at is no pointer to where objects are taken from: looked at again, it stays. -/
theorem Sc.again {w w' : UInt64} {S : Nat → Prop} (h : Sc G M0 L w w') (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) : ∀ x k, ¬ Isp G M0 w' x k := by
  rcases h with ⟨n, e⟩ | ⟨o, h1, -, e⟩
  · rw [e]; exact n
  · intro x k q
    have f := (hI.facts ho).2.1 o h1
    have pt := hI.pte hw ho
    have tl := hw.lt
    have a := q.eq
    have a16 := q.al
    have := tg_lt o.k
    rw [e, on (by omega)] at a
    have := tg_lt k
    exact F_ts ho q.src (y := x) (by omega) (by omega) rfl

/-- `c` is looked at. -/
theorem Rs.scan {L1 : List Ob} {p' c : Nat} (ho : C.Ok) (h : Rs C L p T M) (hd : C.D c) (hI : Inv C.G C.M0 (L ++ L1) (fun _ => False) p' M')
    (hs : Sc C.G C.M0 (L ++ L1) (read64 M (UInt64.ofNat c)) (read64 M' (UInt64.ofNat c)))
    (hr : ∀ a, ¬ C.G.H a → ¬ C.G.In a → ¬ SB C.sp a → ¬ (c ≤ a ∧ a < c + 8) → M' a = M a) : Rs C (L ++ L1) p' (fun a => T a ∨ a = c) M' := by
  have hc : Sc C.G C.M0 (L ++ L1) (C.r (UInt64.ofNat c)) (read64 M' (UInt64.ofNat c)) := by
    rcases (h.rt c hd).2 with e | e
    · rw [← e]; exact hs
    · rw [hs.non (e.again h.inv ho.wf ho.ok)]; exact e.mono fun _ => List.mem_append_left _
  refine ⟨hI, fun a h2 h3 h4 h5 => (hr a h2 h3 h4 (h5 c hd)).trans (h.rest a h2 h3 h4 h5), fun c' hd' => ?_⟩
  by_cases e : c' = c
  · subst e; exact ⟨fun _ => hc, .inr hc⟩
  · have r := ho.rt c hd; have r' := ho.rt c' hd'
    have eq : read64 M' (UInt64.ofNat c') = read64 M (UInt64.ofNat c') := rd_agree (Nat.le_of_lt r'.2.1) fun b h1 h2 => by
      have := r'.2.2 (b - c') (by omega); rw [show c' + (b - c') = b by omega] at this
      exact hr b this.1 this.2.1 this.2.2.2 (by omega)
    rw [eq]
    exact ⟨fun t => (((h.rt c' hd').1 (t.resolve_right e))).mono fun _ => List.mem_append_left _, (h.rt c' hd').2.imp id fun q => q.mono fun _ => List.mem_append_left _⟩

theorem Rs.mono (h : Rs C L p T M) (ht : ∀ a, T' a → T a) : Rs C L p T' M := ⟨h.inv, h.rest, fun c hd => ⟨fun t => (h.rt c hd).1 (ht c t), (h.rt c hd).2⟩⟩
theorem On.mono (h : On C T B pc R m) (ht : ∀ a, T' a → T a) : On C T' B pc R m :=
  ⟨let ⟨L, p, h1, h2⟩ := h.rs; ⟨L, p, h1.mono ht, h2⟩, h.cx, h.hsp, h.sb, h.r18, h.pt⟩

/-- `scan_word`'s surroundings, when the words it reads are the same. -/
theorem Cpx.keep {code : List UInt32} {base A sp : Nat} (h : Cpx code base A G sp M R) (e1 : read64 M' 0x10000DA8 = read64 M 0x10000DA8) (e2 : read64 M' 0x10000FC8 = read64 M 0x10000FC8)
    (e3 : ∀ i : Nat, i < 16 → M' (arW M + i.toUInt64).toNat = M (arW M + i.toUInt64).toNat) : Cpx code base A G sp M' R := by
  have ea : arW M' = arW M := by unfold arW; rw [e1]
  have f1 : read64 M' (arW M) = read64 M (arW M) := read64_agree fun i hi => e3 i (by omega)
  have f2 : read64 M' (arW M + 8) = read64 M (arW M + 8) := read64_agree fun i hi => by
    have := e3 (8 + i) (by omega)
    rw [show arW M + 8 + i.toUInt64 = arW M + (8 + i).toUInt64 by rw [UInt64.add_assoc]; exact congrArg (arW M + ·) (UInt64.ofNat_add 8 i).symm]
    exact this
  refine ⟨h.tab, h.ok, h.rg, ⟨?_, ?_⟩, ⟨h.stk.fit, h.stk.lt, h.stk.heap, ?_⟩⟩
  · rw [ea, f1, f2, e2]; exact h.mem.ar
  · rw [ea]; exact h.mem.arw
  · rw [ea]; exact h.stk.arw

/-- `bl` to `scan_word`, `n` words before `B`. -/
theorem bl_to {code : List UInt32} {base A n : Nat} {z : Fx} (hT : RtAt code base B W t) (hB : B = A + 4 * n) {q : Nat} (hi : t[q]? = some (.bl (-(n + q : Nat)))) (H : Pt B z q M R m) :
    Rch code base (Pt A z 0 M (upd R 30 (UInt64.ofNat (B + 4 * (q + 1))))) m := by
  refine ⟨_, .one (hT.step hi H.pc), ?_, fun i hi => ?_, H.mem, H.fx⟩
  · show m.pc + UInt64.ofInt (4 * (-((n + q : Nat) : Int))) = UInt64.ofNat (A + 4 * 0)
    rw [H.pc, show (4 * (-((n + q : Nat) : Int))) = -((4 * (n + q) : Nat) : Int) by omega, UInt64.ofInt_neg, ofInt_nat, hB,
      show A + 4 * n + 4 * q = A + 4 * (n + q) by omega, UInt64.ofNat_add, ← UInt64.sub_eq_add_neg, UInt64.add_sub_cancel]; simp
  · have r := H.reg i hi
    show A64proof.A.rs _ i = _
    unfold A64proof.A.rs at r ⊢
    show (if i = 31 then m.sp else upd m.reg 30 (m.pc + 4) i) = upd R 30 _ i
    by_cases e : i = 30
    · subst e; rw [ite_eq_right (by decide), upd_eq, upd_eq, H.pc]; exact (UInt64.ofNat_add _ 4).symm
    · rw [upd_ne e, upd_ne e]; exact r

/-- **A root is looked at.** -/
theorem On.scan (ho : C.Ok) {c q n : Nat} (h : On C T B q R m) (hT : RtAt C.code C.base B W t) (hB : B = C.A + 4 * n) (hi : t[q]? = some (.bl (-(n + q : Nat)))) (hc : (R 9).toNat = c) (hd : C.D c) :
    Rch C.code C.base (fun m' => ∃ R', On C (fun a => T a ∨ a = c) B (q + 1) R' m' ∧ Sm R R' [9, 31]) m := by
  obtain ⟨L, p, hR, hp⟩ := h.rs
  have hx := h.cx
  have hD := ho.rt c hd
  have hw := ho.wf
  refine (bl_to hT hB hi h.pt).trans fun m2 H2 => ?_
  have kp : Kp R (upd R 30 (UInt64.ofNat (B + 4 * (q + 1)))) := fun r hr => upd_ne (fun q => by subst q; revert hr; decide) _
  refine (sw_ok (hx.kp kp) (by rw [upd_ne (by decide)]; exact h.hsp) H2 (p := p) (c := c) (by rw [upd_ne (by decide)]; exact hp) (by rw [upd_ne (by decide)]; exact hc) (by omega)
    (fun j hj => (hD.2.2 j hj).2.2.2) (fun x k => hR.inv.seen hw ho.ok) (fun x k q q' => by have := hR.inv.fresh hw ho.ok q q'; rw [this.2.1]; exact this.1)).mono ?_
  rintro m3 ⟨M3, p', R3, hSc, eo, k3, e21, H3⟩
  obtain ⟨L1, N, v, hI1, n1, sc, rfl, ag, pp⟩ := hR.inv.scan hw ho.ok (by omega) hSc
  have hI2 : Inv C.G C.M0 (L ++ L1) (fun _ => False) p' m3.mem := (hI1.root hw ho.ok (by omega) (fun i hi => ⟨(hD.2.2 i hi).1, (hD.2.2 i hi).2.1⟩) v).keep hw ho.ok
    fun a _ h2 => eo a fun q => h2.elim (hx.stk.heap a q).1 (hx.stk.heap a q).2.1
  have oth : ∀ a, ¬ C.G.H a → ¬ C.G.In a → ¬ SB C.sp a → ¬ (c ≤ a ∧ a < c + 8) → m3.mem a = m.mem a := fun a a1 a2 a3 a4 =>
    (eo a a3).trans ((wr_other (by omega) (by omega)).trans (ag a a1 a2))
  have ec : read64 m3.mem (UInt64.ofNat c) = v := by
    rw [eo.rd (by omega) fun i hi => (hD.2.2 i hi).2.2.2]; exact read64_write64 _ _ _
  have R2 := hR.scan ho hd hI2 (by rw [ec]; exact sc) oth
  have ks : Sm R R3 [9, 31] := ⟨fun r hr => (k3.kp r hr).trans (kp r hr), fun r hr => by
    have : r ∈ [9, 30, 31] ∧ r ≠ 30 := by revert hr; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    rw [k3.sm r this.1, upd_ne this.2]⟩
  have ea : arW m.mem = arW C.M0 := by unfold arW; rw [ho.kw hR ho.k1]
  refine ⟨R3, ⟨⟨_, _, R2, e21⟩, (hx.kp ks.kp).keep ((ho.kw R2 ho.k1).trans (ho.kw hR ho.k1).symm) ((ho.kw R2 ho.k2).trans (ho.kw hR ho.k2).symm) fun i hi => ?_, by rw [ks.sm 31 (by decide)]; exact h.hsp,
    by rw [ks.kp 23 (by decide)]; exact h.sb, by rw [ks.kp 18 (by decide)]; exact h.r18, H3.pt (upd_eq _ _ _)⟩, ks⟩
  rw [ea, ho.kM R2 (ho.k3 i hi), ho.kM hR (ho.k3 i hi)]

/-- **A run that writes nothing**, and leaves the collector's registers, x21, x23 and SP alone. -/
theorem On.run {stop : List Nat} {pc' : Nat} {s' : Cs} {or : List Bool} {cs : List Cn} (h : On C T B pc R m) (hg : Cs.goes t stop pc Cs.c0 or = (pc', s', cs)) (hT : RtAt C.code C.base B W t)
    (hk : (∀ r ∈ [21, 23] ++ kj, s'.gs r = Cs.c0.gs r ∧ r < 32) ∧ s'.m = .mem 0) (hcs : ∀ c ∈ cs, c.holds (Vl.at B C.z m.mem R)) :
    Rch C.code C.base (On C T B pc' (fun i => (s'.gs i).w (Vl.at B C.z m.mem R))) m := by
  obtain ⟨L, p, hR, hp⟩ := h.rs
  refine (seg hg hT rfl rfl rfl (c0_ok h.cx.rg) h.pt hcs).mono fun m1 H => ?_
  have em : m1.mem = m.mem := by rw [H.mem, hk.2]; rfl
  have k : ∀ r ∈ [21, 23] ++ Gcr.kj, (s'.gs r).w (Vl.at B C.z m.mem R) = R r := fun r hr => by rw [(hk.1 r hr).1]; exact c0_ok h.cx.rg r (hk.1 r hr).2
  have kk : Kj R (fun i => (s'.gs i).w (Vl.at B C.z m.mem R)) := fun r hr => k r (List.mem_append_right _ hr)
  refine ⟨⟨L, p, by rw [em]; exact hR, ?_⟩, ?_, ?_, ?_, ?_, ⟨H.pc, H.reg, rfl, H.fx⟩⟩
  · show ((s'.gs 21).w _).toNat = _; rw [k 21 (by decide)]; exact hp
  · rw [em]; exact ⟨h.cx.tab, h.cx.ok, h.cx.rg.kj kk, h.cx.mem, h.cx.stk⟩
  · show ((s'.gs 31).w _).toNat = _; rw [k 31 (by decide)]; exact h.hsp
  · show ((s'.gs 23).w _).toNat = _; rw [k 23 (by decide)]; exact h.sb
  · show (s'.gs 18).w _ = _; rw [k 18 (by decide)]; exact h.r18

/-- A word that stays is read. -/
theorem On.rd (h : On C T B pc R m) (ho : C.Ok) {a : UInt64} (hk : C.Kw a) : readZ m.mem a 8 = C.r a := by
  obtain ⟨L, p, hR, -⟩ := h.rs; rw [readZ_8]; exact ho.kw hR hk
/-- A word that is 0 stays 0, root or not. -/
theorem On.rd0 (h : On C T B pc R m) (ho : C.Ok) {a : UInt64} (hk : C.Kw a ∨ C.D a.toNat) (h0 : C.r a = 0) : readZ m.mem a 8 = 0 := by
  rcases hk with hk | hd
  · rw [h.rd ho hk, h0]
  · obtain ⟨L, p, hR, -⟩ := h.rs
    have := (hR.rt _ hd).2
    rw [UInt64.ofNat_toNat, h0] at this
    rw [readZ_8]
    rcases this with e | e
    · exact e
    · refine e.non fun x k q => ?_
      have a := q.eq; cases k <;> simp [tg] at a
end
end A64proof.Gcr
