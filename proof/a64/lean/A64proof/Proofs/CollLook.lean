import A64proof.Proofs.CollLoopRun

/-!
# A word of a copy is looked at

`Cur`: how far the loop has got.  Of a cons both words are looked at, of an object of plain bytes none, of any other the words after the first two (`Se`).
`Lps.look`: the loop looks at the word at `c`.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- Word `i` of the object is one that the collector looks at. -/
def Se (M0 : Nat → UInt8) (o : Ob) (i : Nat) : Prop :=
  o.k = true ∨ ((read64 M0 (UInt64.ofNat o.x)).toNat % 256 ∉ leafs ∧ 2 ≤ i ∧ i < 2 + (read64 M0 (UInt64.ofNat o.x)).toNat / 256)

/-- The words before `c` have been looked at, those that are. -/
def Cur (M0 : Nat → UInt8) (L : List Ob) (S : Nat → Prop) (c : Nat) : Prop := ∀ o ∈ L, ∀ i, 8 * i < o.n → (S (o.q + 8 * i) ↔ o.q + 8 * i < c ∧ Se M0 o i)

/-- The bytes that are not the objects', the marks' or `scan_word`'s are as they were. -/
def Ags (G : Geo) (sp : Nat) (M M' : Nat → UInt8) : Prop := ∀ a, ¬ G.H a → ¬ G.In a → ¬ SB sp a → M' a = M a
theorem Ags.trans {G : Geo} {sp : Nat} {M M' M'' : Nat → UInt8} (h : Ags G sp M M') (h' : Ags G sp M' M'') : Ags G sp M M'' := fun a h1 h2 h3 => (h' a h1 h2 h3).trans (h a h1 h2 h3)
theorem Ags.refl {G : Geo} {sp : Nat} (M : Nat → UInt8) : Ags G sp M M := fun _ _ _ _ => rfl

section
variable {G : Geo} {M0 M : Nat → UInt8} {top c c' p p' : Nat} {L L1 : List Ob} {S : Nat → Prop}

/-- Over words that are not looked at. -/
theorem Cur.skip (hC : Cur M0 L S c) (hl : Lay G.ts L p) {o : Ob} (h : o ∈ L) (h1 : o.q ≤ c) (h2 : c ≤ c') (h3 : c' ≤ o.q + o.n) (hn : ∀ i, 8 * i < o.n → c ≤ o.q + 8 * i → o.q + 8 * i < c' → ¬ Se M0 o i) :
    Cur M0 L S c' := fun o' h' i hi => (hC o' h' i hi).trans ⟨fun q => ⟨by omega, q.2⟩, fun q => ⟨by
      apply Classical.byContradiction; intro k
      have := hl.one (c := o'.q + 8 * i) h h' (by omega) (by omega) (by omega) (by omega)
      subst this; exact hn i hi (by omega) q.1 q.2, q.2⟩⟩

/-- On to the next word. -/
theorem Cur.word (hC : Cur M0 L S c) (hl : Lay G.ts (L ++ L1) p') (al : ∀ o ∈ L ++ L1, o.q % 16 = 0) (n1 : ∀ o ∈ L1, p ≤ o.q) (hS : ∀ a, S a → a < p) (hp : p % 16 = 0)
    {o : Ob} {i : Nat} (h : o ∈ L) (hi : 8 * i < o.n) (e : c = o.q + 8 * i) (hf : Se M0 o i) (hcp : c < p) : Cur M0 (L ++ L1) (fun a => S a ∨ a = c) (c + 8) := by
  have hs := List.mem_append_left L1 h
  have a0 := al o hs
  intro o' h' i' hi'
  have a' := al o' h'
  show (S (o'.q + 8 * i') ∨ o'.q + 8 * i' = c) ↔ _
  rcases List.mem_append.mp h' with g | g
  · rw [hC o' g i' hi']
    constructor
    · rintro (q | q)
      · exact ⟨by omega, q.2⟩
      · have := hl.one (c := c) hs h' (by omega) (by omega) (by omega) (by omega)
        subst this
        have : i' = i := by omega
        subst this; exact ⟨by omega, hf⟩
    · intro q
      by_cases e : o'.q + 8 * i' = c
      · exact .inr e
      · exact .inl ⟨by omega, q.2⟩
  · have := n1 o' g
    constructor
    · rintro (q | q)
      · have := hS _ q; omega
      · omega
    · intro q; omega

/-- What is at `c` is the start of a copy, if an object starts there. -/
theorem Inv.start (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) {o : Ob} (h : o ∈ L) : bitAt M G.c G.pb o.q = o.k := by
  have pt := hI.pte hw ho
  have f := (hI.facts ho).2.1
  have fo := f o h
  have cc := ho.cov o.q (.inr (.inl ⟨by omega, by omega⟩))
  have e : bitAt M G.c G.pb o.q = _ := hI.bit true o.q cc.1 cc.2
  rw [e, hw.clr true o.q (by omega) (by omega), Bool.false_or]
  cases k : o.k with
  | true => exact List.any_eq_true.mpr ⟨o, h, by simp [k]⟩
  | false =>
    rw [List.any_eq_false]; intro o' h' q
    rw [Bool.and_eq_true] at q
    have f' := f o' h'
    have := gr_inj ho f'.1 fo.1 (ho.cov o'.q (.inr (.inl ⟨by omega, by omega⟩))).1 cc.1 (of_decide_eq_true q.2)
    have := hI.lay.one (c := o.q) h h' (by omega) (by omega) (by omega) (by omega)
    subst this; rw [k] at q; exact absurd q.1 (by decide)
end

section
variable {code : List UInt32} {base A B sp : Nat} {z : Fx} {G : Geo} {M0 M M' : Nat → UInt8} {R R' : Nat → UInt64} {m : A64proof.A} {top c p : Nat} {L : List Ob} {S : Nat → Prop}

variable [Oth]

omit [Oth] in
theorem Low.of {a : Nat} (h1 : 0x10000000 ≤ a) (h2 : a + 8 ≤ 0x10001000) : ∀ b, a ≤ b → b < a + 8 → Low b := fun _ _ _ => ⟨by omega, by omega⟩

/-- `scan_word`'s surroundings stay. -/
theorem Cpx.mv (h : Cpx code base A G sp M R) (ha : Ags G sp M M') : Cpx code base A G sp M' R := by
  have ho := h.ok
  have low : ∀ b, Low b → M' b = M b := fun b hb => ha b (fun q => (ho.heap b q).1 hb) (fun q => ho.low b q hb) fun q => (h.stk.heap b q).2.2 hb
  have r : ∀ a : Nat, 0x10000000 ≤ a → a + 8 ≤ 0x10001000 → read64 M' (UInt64.ofNat a) = read64 M (UInt64.ofNat a) := fun a h1 h2 => rd_agree (by omega) fun b h3 h4 => low b (Low.of h1 h2 b h3 h4)
  have e0 : read64 M' (268438952 : UInt64) = read64 M (268438952 : UInt64) := r 268438952 (by decide) (by decide)
  have ea : arW M' = arW M := by unfold arW; rw [show (0x10000DA8 : UInt64) = 268438952 from rfl, e0]
  have ab : ∀ i : Nat, i < 16 → M' (arW M + i.toUInt64).toNat = M (arW M + i.toUInt64).toNat := fun i hi => ha _ (h.mem.arw i hi).1 (h.mem.arw i hi).2 (h.stk.arw i hi)
  have e1 : read64 M' (arW M) = read64 M (arW M) := read64_agree fun i hi => ab i (by omega)
  have e2 : read64 M' (arW M + 8) = read64 M (arW M + 8) := read64_agree fun i hi => by
    have := ab (8 + i) (by omega)
    rw [show arW M + 8 + i.toUInt64 = arW M + (8 + i).toUInt64 by
      rw [UInt64.add_assoc]; exact congrArg (arW M + ·) (UInt64.ofNat_add 8 i).symm]
    exact this
  refine ⟨h.tab, ho, h.rg, ⟨?_, ?_⟩, ⟨h.stk.fit, h.stk.lt, h.stk.heap, ?_⟩, h.dj.mv ea e2⟩
  · have := h.mem.ar
    rw [ea, e1, e2, show read64 M' 0x10000FC8 = read64 M 0x10000FC8 from r 0x10000FC8 (by decide) (by decide)]; exact this
  · rw [ea]; exact h.mem.arw
  · rw [ea]; exact h.stk.arw

/-- `bl` to `scan_word`. -/
theorem bl_ok (hT : RtAt code base B loopW loopT) (hB : B = A + 4 * 2487) {q : Nat} (hi : loopT[q]? = some (.bl (-(2487 + q : Nat)))) (H : Pt B z q M R m) :
    Rch code base (Pt A z 0 M (upd R 30 (UInt64.ofNat (B + 4 * (q + 1))))) m := by
  refine .one (hT.step hi H.pc) (by rw [hT.touch_at hi H.pc]; exact nofun) (n := hT.pl hi H.pc rfl) ⟨?_, fun i hi => ?_, H.mem, H.fx⟩
  · show m.pc + UInt64.ofInt (4 * (-((2487 + q : Nat) : Int))) = UInt64.ofNat (A + 4 * 0)
    rw [H.pc, show (4 * (-((2487 + q : Nat) : Int))) = -((4 * (2487 + q) : Nat) : Int) by omega, UInt64.ofInt_neg, ofInt_nat, hB,
      show A + 4 * 2487 + 4 * q = A + 4 * (2487 + q) by omega, UInt64.ofNat_add, ← UInt64.sub_eq_add_neg, UInt64.add_sub_cancel]; simp
  · have r := H.reg i hi
    show A64proof.A.rs _ i = _
    unfold A64proof.A.rs at r ⊢
    show (if i = 31 then m.sp else upd m.reg 30 (m.pc + 4) i) = upd R 30 _ i
    by_cases e : i = 30
    · subst e; rw [ite_eq_right (by decide), upd_eq, upd_eq, H.pc]; exact (UInt64.ofNat_add _ 4).symm
    · rw [upd_ne e, upd_ne e]; exact r

/-- **The loop is at `c`**, with the copies `L` made, which end at `p`. -/
structure Lps (code : List UInt32) (base A B sp : Nat) (G : Geo) (M0 : Nat → UInt8) (L : List Ob) (S : Nat → Prop) (p c : Nat) (M : Nat → UInt8) (R : Nat → UInt64) : Prop where
  cx : Cpx code base A G sp M R
  tab : RtAt code base B loopW loopT
  rel : B = A + 4 * 2487
  hsp : (R 31).toNat = sp
  hp : (R 21).toNat = p
  inv : Inv G M0 L S p M
  cur : Cur M0 L S c

theorem Lps.kj (h : Lps code base A B sp G M0 L S p c M R) (k : Kj R R') (e : R' 21 = R 21) : Lps code base A B sp G M0 L S p c M R' :=
  ⟨⟨h.cx.tab, h.cx.ok, h.cx.rg.kj k, h.cx.mem, h.cx.stk, h.cx.dj⟩, h.tab, h.rel, by rw [k 31 (by decide)]; exact h.hsp, by rw [e]; exact h.hp, h.inv, h.cur⟩
theorem Lps.to (h : Lps code base A B sp G M0 L S p c M R) {c' : Nat} (hc : Cur M0 L S c') : Lps code base A B sp G M0 L S p c' M R := ⟨h.cx, h.tab, h.rel, h.hsp, h.hp, h.inv, hc⟩

/-- A word that has not been looked at is as it was. -/
theorem Lps.was (h : Lps code base A B sp G M0 L S p c M R) {o : Ob} {i : Nat} (ho : o ∈ L) (hi : 8 * i < o.n) (hc : c ≤ o.q + 8 * i) :
    read64 M (UInt64.ofNat (o.q + 8 * i)) = read64 M0 (UInt64.ofNat (o.x + 8 * i)) := (h.inv.wd o ho i hi).2 fun s => by have := ((h.cur o ho i hi).mp s).1; omega

/-- **The word at `c` is looked at**: by `scan_word`, called at word `q` of the loop, if its low three bits are 001; else it is no pointer, and the call is passed over. -/
theorem Lps.look (h : Lps code base A B sp G M0 L S p c M R) (hw : Wf G M0 top) {o : Ob} {i q : Nat} (ho' : o ∈ L) (hi : 8 * i < o.n) (hc : c = o.q + 8 * i) (hse : Se M0 o i)
    (hb : loopT[q]? = some (.bl (-(2487 + q : Nat))))
    (run : Rch code base (fun m' => ∃ R', Kj R R' ∧ (∀ r ∈ [21, 23, 24, 26], R' r = R r) ∧
      (((read64 M (UInt64.ofNat c)).toNat % 8 = 1 ∧ (R' 9).toNat = c ∧ Pt B z q M R' m') ∨ (¬ (read64 M (UInt64.ofNat c)).toNat % 8 = 1 ∧ Pt B z (q + 1) M R' m'))) m) :
    Rch code base (fun m' => ∃ L1 p' R', Lps code base A B sp G M0 (L ++ L1) (fun a => S a ∨ a = c) p' (c + 8) m'.mem R' ∧ Kj R R' ∧ (∀ r ∈ [23, 24, 26], R' r = R r) ∧ p ≤ p' ∧ Ags G sp M m'.mem ∧
      Pt B z (q + 1) m'.mem R' m') m := by
  have ho := h.cx.ok
  have ⟨p16, f, tp⟩ := h.inv.facts ho
  have fo := f o ho'
  have pt := h.inv.pte hw ho
  have tl := hw.lt
  have cp : c + 8 ≤ p := by omega
  have cH : ∀ j, j < 8 → G.H (c + j) := fun j hj => .inr (.inl ⟨by omega, by omega⟩)
  have ew : read64 M (UInt64.ofNat c) = read64 M0 (UInt64.ofNat (o.x + 8 * i)) := by rw [hc]; exact h.was ho' hi (by omega)
  have hl : ∀ x k, Isp G M0 (read64 M (UInt64.ofNat c)) x k → G.live x := fun x k q => by
    rw [ew] at q
    have s := h.inv.src o ho'
    exact hw.cls o.x o.k i x k s.1 (h.inv.liv o ho') (by rw [← s.2]; exact hi) hse q
  refine run.trans fun m1 ⟨R1, k1, e1, H1⟩ => ?_
  have h1 := h.kj k1 (e1 21 (by decide))
  rcases H1 with ⟨t, c9, H1⟩ | ⟨t, H1⟩
  · refine (bl_ok h.tab h.rel hb H1).trans fun m2 H2 => ?_
    have kp : Kp R1 (upd R1 30 (UInt64.ofNat (B + 4 * (q + 1)))) := fun r hr => upd_ne (fun q => by subst q; revert hr; decide) _
    refine (sw_ok (h1.cx.kp kp) (by rw [upd_ne (by decide)]; exact h1.hsp) H2 (p := p) (c := c) (by rw [upd_ne (by decide)]; exact h1.hp) (by rw [upd_ne (by decide)]; exact c9) (by omega)
      (fun j hj q => (h.cx.stk.heap _ q).1 (cH j hj)) (fun j hj => h.cx.dj.hd _ (cH j hj)) (fun _ _ _ j hj => Oth.nr (h.cx.dj.heap _ (cH j hj))) (fun x k => h.inv.seen hw ho) (fun x k q q' => by have := h.inv.fresh hw ho q hl q'; rw [this.2.1]; exact this.1)).mono ?_
    rintro m3 ⟨M3, p', R3, hSc, eo, k3, e21, H3⟩
    obtain ⟨L1, N, v, hI1, n1, sc, rfl, ag, pp⟩ := h.inv.scan hw ho (by omega) hl hSc
    rw [ew] at sc
    have hI2 := hI1.look hw ho (List.mem_append_left L1 ho') hi sc
    rw [← hc] at hI2
    have hI3 : Inv G M0 (L ++ L1) (fun a => S a ∨ a = c) p' m3.mem := hI2.keep hw ho fun a _ h2 => eo a fun q => h2.elim (h.cx.stk.heap a q).1 (h.cx.stk.heap a q).2.1
    have hC2 := h.cur.word hI1.lay (fun o h => ((hI1.facts ho).2.1 o h).1) n1 h.inv.sc p16 ho' hi hc hse (by omega)
    have ag3 : Ags G sp M m3.mem := fun a a1 a2 a3 => (eo a a3).trans ((wr_other (by omega) (by
      apply Classical.byContradiction; intro q
      have := cH (a - c) (by omega); rw [show c + (a - c) = a by omega] at this; exact a1 this)).trans (ag a a1 a2))
    have kj : Kj R1 R3 := fun r hr => by
      by_cases e : r = 31
      · subst e; rw [k3.sm 31 (by decide), upd_ne (by decide)]
      · have : r ∈ kl := by revert hr e; simp only [Gcr.kj, kl, List.mem_cons, List.not_mem_nil, or_false]; omega
        rw [k3.kp r this, kp r this]
    have h3 := (h1.cx.mv ag3)
    refine ⟨L1, p', R3, ⟨⟨h.cx.tab, ho, h3.rg.kj kj, h3.mem, h3.stk, h3.dj⟩, h.tab, h.rel, by rw [kj 31 (by decide)]; exact h1.hsp, e21, hI3, hC2⟩, k1.trans kj, fun r hr => ?_, pp, ag3,
      H3.pt (upd_eq _ _ _)⟩
    have : r ∈ kl ∧ r ∈ [21, 23, 24, 26] := by revert hr; simp only [kl, List.mem_cons, List.not_mem_nil, or_false]; omega
    rw [k3.kp r this.1, kp r this.1, e1 r this.2]
  · refine .done ⟨[], p, R1, ?_, k1, fun r hr => e1 r (List.mem_cons_of_mem _ hr), Nat.le_refl _, by rw [H1.mem]; exact .refl M, by rw [H1.mem]; exact H1⟩
    rw [H1.mem, List.append_nil]
    have sc : Sc G M0 L (read64 M0 (UInt64.ofNat (o.x + 8 * i))) (read64 M (UInt64.ofNat c)) := .inl ⟨fun x k q => t (by
      rw [ew, q.eq]; have := q.al; cases k <;> simp [tg] <;> omega), ew⟩
    have hI2 := h.inv.look hw ho ho' hi sc
    rw [← hc, wr_self (by omega)] at hI2
    have hC2 := h.cur.word (L1 := []) (p' := p) (p := p) (by rw [List.append_nil]; exact h.inv.lay) (fun o h => (f o (by rwa [List.append_nil] at h)).1) nofun h.inv.sc p16 ho' hi hc hse (by omega)
    rw [List.append_nil] at hC2
    exact ⟨h1.cx, h.tab, h.rel, h1.hsp, h1.hp, hI2, hC2⟩
end
end A64proof.Gcr
