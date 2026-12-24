import A64proof.Proofs.BlkPass

/-!
# The block operations, proved

`blk_ok`: from an activation at an operation's first word, the words run to the one after the last, and what is there is the
activation after mvmproof's `stepB`.  After words were stored, the cards from the first byte's to the last one's are marked
(`BlkMem`).
-/
namespace A64proof
open Mvmproof

variable [Loc]
variable {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A} {code : List UInt32} {base i j : Nat}

theorem Reach.cast {Q : A → Prop} {j j' : Nat} (h : Reach code base j m Q) (e : j = j') : Reach code base j' m Q := e ▸ h

/-! ## Operands -/

/-- Scratch registers and flags only. -/
def LiveS (m m' : A) : Prop := (∀ r, Live r → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp

theorem LiveS.trans {a b d : A} (h1 : LiveS a b) (h2 : LiveS b d) : LiveS a d :=
  ⟨fun r hr => (h2.1 r hr).trans (h1.1 r hr), h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem LiveS.vget (h : LiveS m m') (v : Nat) : vget m' v = vget m v :=
  vget_congr h.2.1 (h.1 29 (by unfold Live; omega)) fun p hp => h.1 p (phys_live hp)

theorem liveS_of {X : List Nat} (hX : ∀ r ∈ X, ¬ Live r) (h : ∀ r, r ∉ X → m'.reg r = m.reg r) (hm : m'.mem = m.mem) (hs : m'.sp = m.sp) : LiveS m m' :=
  ⟨fun r hr => h r fun hx => hX r hx hr, hm, hs⟩

theorem same_live (h : SameM m m') : LiveS m m' := ⟨fun r _ => by rw [h.1], h.2.2, h.2.1⟩

/-- Where an operand is: in the scratch register, or in its own. -/
theorem ens_src (v sc : Nat) : (ensureSrc v sc).2 = sc ∨ Live (ensureSrc v sc).2 := by
  rcases ensure_reg v sc with e | e
  · exact .inl e
  · exact .inr (phys_live e)

theorem seg_ensN {v sc : Nat} (hv : okReg v) (hs : 9 ≤ sc ∧ sc ≤ 17) : Seg (ensureSrc v sc).1 (fun m m' => m'.reg (ensureSrc v sc).2 = vget m v ∧
    (∀ r, r ≠ sc → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp) := by
  unfold ensureSrc
  cases hp : phys v with
  | some p => simp only; exact seg_nil.mono fun m m' h => by subst h; simp [vget, hp]
  | none =>
    simp only
    have hoff : slotOff v < 32768 ∧ slotOff v % 8 = 0 := Loc.off (phys_none hv hp)
    refine (seg_w (dec_ldr (by omega) (by decide) hoff.1 hoff.2)).mono fun m m' h => ?_
    subst h; rw [ex_ldr (by omega) (by decide)]
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp [A.put, upd, vget, hp, vslot]
    · intro r hr; simp [A.put, upd, hr]

/-- An element's first byte. -/
def elA (bytes : Bool) (o i : UInt64) : UInt64 := if bytes then elB o i else elW o i

theorem seg_elt {rd a sa i si : Nat} {bytes : Bool} (ha : okReg a) (hi : okReg i) (hr : 9 ≤ rd ∧ rd ≤ 11) (h1 : 12 ≤ sa ∧ sa ≤ 17) (h2 : 12 ≤ si ∧ si ≤ 17)
    (hne : sa ≠ si) : Seg (eltT rd a sa i si bytes) (fun m m' => m'.reg rd = elA bytes (vget m a) (vget m i) ∧
      (∀ r, r ≠ rd → r ≠ sa → r ≠ si → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp) := by
  have pa := ens_src a sa; have pi := ens_src i si
  have la : (ensureSrc a sa).2 < 31 ∧ (ensureSrc a sa).2 ≠ si := by unfold Live at pa; omega
  have li : (ensureSrc i si).2 < 31 ∧ (ensureSrc i si).2 ≠ rd := by unfold Live at pi; omega
  have two : Seg [eAddImm rd (ensureSrc a sa).2 7, if bytes then eAddAsr rd rd (ensureSrc i si).2 1 else eAddLsl rd rd (ensureSrc i si).2 2]
      (fun m m' => m' = (m.put rd (m.reg (ensureSrc a sa).2 + (7 : UInt64))).put rd ((m.reg (ensureSrc a sa).2 + (7 : UInt64)) +
        (if bytes then sarW (m.reg (ensureSrc i si).2) 1 else m.reg (ensureSrc i si).2 <<< (2 : UInt64)))) := by
    cases bytes with
    | true =>
      refine (seg_cons (dec_addImm (i := 7) (by omega) (by omega) (by decide)) (seg_w (dec_addAsr (k := 1) (by omega) (by omega) (by omega) (by decide)))).mono fun m m' e => ?_
      rw [ex_addI (by omega) la.1, ex_addAsr (by omega) (by omega) li.1] at e
      rw [e]; simp only [A.put, upd, if_true, if_neg li.2]; rfl
    | false =>
      refine (seg_cons (dec_addImm (i := 7) (by omega) (by omega) (by decide)) (seg_w (dec_addLsl (k := 2) (by omega) (by omega) (by omega) (by decide) (by decide)))).mono fun m m' e => ?_
      rw [ex_addI (by omega) la.1, ex_addlsl (by omega) (by omega) li.1] at e
      rw [e]; simp only [A.put, upd, if_true, if_neg li.2]; rfl
  refine (((seg_ensN ha (by omega)).seq (seg_ensN hi (by omega))).seq two).mono ?_
  rintro m m' ⟨m2, ⟨m1, ⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩, e⟩
  have vi : vget m1 i = vget m i := (liveS_of (X := [sa]) (by simp only [List.mem_singleton]; rintro r rfl; unfold Live; omega)
    (fun r hr => a2 r (by simpa using hr)) a3 a4).vget i
  have ra : m2.reg (ensureSrc a sa).2 = vget m a := by rw [b2 _ la.2, a1]
  rw [ra, b1, vi] at e
  subst e
  refine ⟨?_, fun r r1 r2 r3 => ?_, b3.trans a3, b4.trans a4⟩
  · simp only [A.put, upd, if_true]
    cases bytes
    · simp only [elA, elW]; simp only [Bool.false_eq_true, if_false]; rw [UInt64.add_assoc, UInt64.add_comm (7 : UInt64), ← UInt64.add_assoc]
    · simp only [elA, elB, if_true]; rw [UInt64.add_assoc, UInt64.add_comm (7 : UInt64), ← UInt64.add_assoc]
  · simp only [A.put, upd, if_neg r1]; rw [b2 r r3, a2 r r2]

/-! ## The guard's gate, the marks -/

theorem live18 : Live 18 := by unfold Live; omega

/-- Memory the guard may leave: `m`'s, but with more than one thread the 32 bytes below SP. -/
def NearT (m : A) (M : Nat → UInt8) : Prop := Near m M ∧ (readZ m.mem thr 4 = 0 → M = m.mem)

theorem NearT.refl (m : A) : NearT m m.mem := ⟨.refl m, fun _ => rfl⟩

theorem NearT.from {M : Nat → UInt8} (h : NearT m' M) (hm : m'.mem = m.mem) (hs : m'.sp = m.sp) : NearT m M := by
  unfold NearT Near at h ⊢; rw [hm, hs] at h; exact h

/-- `memmove`'s guard loop is jumped over with one thread; else each word is asked about. -/
theorem reach_pass {g : Int} {N : Nat} (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + 21) < 2 ^ 64) (hc : passT g <+: code.drop i)
    (h18 : m.reg 18 = 0x10000000) (hl : CallTo code base (i + 16) g guardSub) (hs : readZ m.mem thr 4 ≠ 0 → 32 ≤ m.sp.toNat)
    (hN : (m.reg 11).toNat = 8 * N) (hr : (m.reg 10).toNat + 8 * N < 2 ^ 64)
    (hP : ∀ M, NearT m M → ∀ j, j < N → Pass M m.tp (read64 M (m.reg 10 + UInt64.ofNat (8 * j))) (m.reg 17)) :
    Reach code base (i + 21) m (fun m' => (∀ r, ¬ (12 ≤ r ∧ r ≤ 16) → r ≠ 30 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ NearT m m'.mem) := by
  by_cases h1 : readZ m.mem thr 4 = 0
  · refine (seg_gateW.reach hp (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans hc)).trans fun m1 hp1 h => ?_
    change _ = base + 4 * (i + 2) at hp1
    obtain ⟨a1, a2, a3, -, a5⟩ := h h18
    refine (reach_cbz (j := i + 21) (by decide) (by decide) rfl hp1 (prefix_right (t := [eAddImm 12 18 0xDB8, eLdrw0 12 12]) hc) (by rw [a5, if_pos h1]) hb).mono fun m2 e => ?_
    obtain ⟨e1, e2, e3⟩ := same_pc e
    exact ⟨fun r hr _ => by rw [e1]; exact a1 r (by omega), e2.trans a2, by rw [e3.trans a3]; exact .refl m⟩
  · have hs := hs h1
    exact ((pass_run hc hb hl h18 hs hN hr hp h1).1 (hP _ ⟨push_near hs, fun h => absurd h h1⟩)).mono fun m' ⟨a, b, c⟩ => ⟨a, b, c, fun h => absurd h h1⟩

/-- At the word 0 of a refusal, `j` being the word behind the guard's call. -/
def StuckB (code : List UInt32) (base j : Nat) (m m' : A) : Prop := fetch code base m'.pc.toNat = some 0 ∧
  (∀ r, Live r → m'.reg r = m.reg r) ∧ ∃ M, NearT m M ∧ m'.mem = refMem M m.tp (UInt64.ofNat (base + 4 * j))

theorem pass_live (h : PassR m m') : LiveS m m' := ⟨fun r hr => h.1 r (by unfold Live at hr; omega) (by unfold Live at hr; omega), h.2.2.1, h.2.1⟩

set_option maxRecDepth 8000 in
/-- The mark of a range: the routine is entered behind its first move. -/
theorem reach_markR {c : Int} (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + 4) < 2 ^ 64) (hc : markT c <+: code.drop i)
    (h18 : m.reg 18 = 0x10000000) (hl : Linked code base (i + 3) 116 c) (hn : tbl m.mem ≠ 0 → (ncard m.mem).toNat < 2 ^ 62) :
    Reach code base (i + 4) m (MarkR (m.reg 10) (m.reg 11) m) := by
  have c0 : [eAddImm 12 18 0xCE0, eLdr 12 12 0] <+: code.drop i := (List.prefix_append _ [eCbzTo 12 2, eBl c]).trans hc
  have c2 : [eCbzTo 12 2, eBl c] <+: code.drop (i + 2) := prefix_right (t := [eAddImm 12 18 0xCE0, eLdr 12 12 0]) hc
  have c3 : [eBl c] <+: code.drop (i + 3) := prefix_right (t := [eCbzTo 12 2]) c2
  refine (seg_gateX.reach hp (by simp only [List.length_cons, List.length_nil]; omega) c0).trans fun m1 hp1 h1 => ?_
  change _ = base + 4 * (i + 2) at hp1
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 h18
  by_cases ht : tbl m.mem = 0
  · refine (reach_cbz (j := i + 4) (by decide) (by decide) rfl hp1 c2 (by rw [a5, if_pos ht]) hb).mono fun m2 e2 => ?_
    rw [e2]
    refine ⟨fun r h1 _ => a1 r (by omega), a2, fun _ => a4, fun x => ?_⟩
    rw [if_neg (fun h => h.1 ht)]; show m1.mem _ = _; rw [a3]
  obtain ⟨j, hs, hjb, hje, l1, l2⟩ := hl
  have hn := hn ht
  refine (reach_cbz (j := i + 3) (by decide) (by decide) rfl hp1 c2 (by rw [a5, if_neg ht]) (by omega)).trans fun m2 hp2 e2 => ?_
  refine (reach_1 (j := j + 116) (dec_bl l1 l2) hp2 c3 (pc_off hp2 (by omega) (by omega))).trans fun m3 hp3 e3 => ?_
  have r3 : ∀ q, q ≠ 12 → q ≠ 30 → m3.reg q = m.reg q := fun q h1 h2 => by
    rw [e3]; simp only [exec, upd, if_neg h2]; rw [e2]; exact a1 q h1
  have r30 : m3.reg 30 = m2.pc + 4 := by rw [e3]; simp [exec, upd]
  have mm3 : m3.mem = m.mem := by rw [e3]; show m2.mem = _; rw [e2]; exact a3
  have ms3 : m3.sp = m.sp := by rw [e3]; show m2.sp = _; rw [e2]; exact a2
  have hcb : (cardBody ++ [eRet]) <+: code.drop (j + 116) := body_at hs
  refine (reach_body (i := j + 116) (by omega) ((List.prefix_append _ _).trans hcb) hp3
    (by rw [r3 18 (by decide) (by decide), h18]) (by rw [mm3]; exact ht) (by rw [mm3]; exact hn)).trans fun m4 hp4 ⟨⟨b1, b2, b3, b4⟩, b5⟩ => ?_
  have hcr : [eRet] <+: code.drop (j + 116 + 19) := prefix_right (t := cardBody) hcb
  refine (reach_ret (j := i + 4) hp4 hcr (by rw [b5, r30]; exact pc_next hp2 (by omega))).mono fun m5 e5 => ?_
  rw [e5]
  refine ⟨fun q h1 h2 => ?_, ?_, fun h => absurd h ht, fun x => ?_⟩
  · show m4.reg q = _; rw [b1 q h1 h2, r3 q (by omega) h2]
  · show m4.sp = _; rw [b2, ms3]
  · show m4.mem _ = _; rw [b4 x, r3 10 (by decide) (by decide), r3 11 (by decide) (by decide), mm3]

/-- The cards of `n` words (tagged) from element `i` of `o` on: marked when `n` is above 0. -/
def CardR (o i n : UInt64) (m m' : A) : Prop :=
  (∀ r, Live r → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧
  ∀ x : UInt64, m'.mem x.toNat = if slt 0 n = true ∧ Marked m.mem (elW o i) (elW o i + (n <<< 2) - 1) x then 0 else m.mem x.toNat

theorem slt_pos (n : UInt64) : (n == 0 || slt n 0) = !slt 0 n := by
  have h0 : (0 : UInt64).toInt64.toInt = 0 := rfl
  have e : ∀ a b : UInt64, slt a b = decide (a.toInt64.toInt < b.toInt64.toInt) := fun a b => by unfold slt; first | rfl | (simp only [Int64.lt_iff_toInt_lt])
  have z : (n == 0) = decide (n.toInt64.toInt = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => by rw [h]; rfl, fun h => by
      have : n.toInt64 = (0 : UInt64).toInt64 := Int64.toInt_inj.mp (by rw [h, h0])
      have := congrArg Int64.toUInt64 this; simp only [UInt64.toUInt64_toInt64] at this; exact this⟩
  rw [e, e, z, h0, ← decide_not, ← Bool.decide_or]; exact decide_eq_decide.mpr (by omega)

theorem reach_cards {a i' n : Nat} {c : Int} (ha : okReg a) (hi : okReg i') (hn : okReg n) (hp : m.pc.toNat = base + 4 * i)
    (hb : base + 4 * (i + (cardsT a i' n c).length) < 2 ^ 64) (hc : cardsT a i' n c <+: code.drop i) (h18 : m.reg 18 = 0x10000000)
    (hl : Linked code base (i + (cardsT a i' n c).length - 1) 116 c) (ht : tbl m.mem ≠ 0 → (ncard m.mem).toNat < 2 ^ 62) :
    Reach code base (i + (cardsT a i' n c).length) m (CardR (vget m a) (vget m i') (vget m n) m) := by
  have pa := ens_src a 12; have pi := ens_src i' 13; have pn := ens_src n 14
  unfold cardsT at hb hc hl ⊢
  have hL : Seg ((ensureSrc a 12).1 ++ ((ensureSrc i' 13).1 ++ ((ensureSrc n 14).1 ++ [eSubsImm 31 (ensureSrc n 14).2 0]))) (fun m m' =>
      LiveS m m' ∧ m'.reg (ensureSrc a 12).2 = vget m a ∧ m'.reg (ensureSrc i' 13).2 = vget m i' ∧ m'.reg (ensureSrc n 14).2 = vget m n ∧
      m'.fl = subF (vget m n) 0) := by
    refine ((seg_ensN ha (by decide)).seq ((seg_ensN hi (by decide)).seq ((seg_ensN hn (by decide)).seq
      (seg_w (dec_subsImm (d := 31) (i := 0) (by decide) (by unfold Live at pn; omega) (by decide)))))).mono ?_
    rintro m m' ⟨m1, ⟨a1, a2, a3, a4⟩, m2, ⟨b1, b2, b3, b4⟩, m3, ⟨d1, d2, d3, d4⟩, e⟩
    rw [ex_cmpI (by unfold Live at pn; omega)] at e
    have l1 : LiveS m m1 := liveS_of (X := [12]) (by unfold Live; decide) (fun r hr => a2 r (by simpa using hr)) a3 a4
    have l2 : LiveS m1 m2 := liveS_of (X := [13]) (by unfold Live; decide) (fun r hr => b2 r (by simpa using hr)) b3 b4
    have l3 : LiveS m2 m3 := liveS_of (X := [14]) (by unfold Live; decide) (fun r hr => d2 r (by simpa using hr)) d3 d4
    have l : LiveS m m3 := (l1.trans l2).trans l3
    subst e
    refine ⟨⟨l.1, l.2.1, l.2.2⟩, ?_, ?_, ?_, ?_⟩
    · show m3.reg _ = _; rw [d2 _ (by unfold Live at pa; omega), b2 _ (by unfold Live at pa; omega), a1]
    · show m3.reg _ = _; rw [d2 _ (by unfold Live at pi; omega), b1, l1.vget]
    · show m3.reg _ = _; rw [d1, (l1.trans l2).vget]
    · show subF (m3.reg _) _ = _; rw [d1, (l1.trans l2).vget]; rfl
  generalize ((ensureSrc a 12).1 ++ ((ensureSrc i' 13).1 ++ ((ensureSrc n 14).1 ++ [eSubsImm 31 (ensureSrc n 14).2 0]))) = P at *
  have len : (eBcondTo 13 9 :: (rangeT (ensureSrc a 12).2 (ensureSrc i' 13).2 (ensureSrc n 14).2 ++ markT c)).length = 9 := rfl
  rw [List.length_append, len] at hb hl ⊢
  rw [← Nat.add_assoc] at hb hl ⊢
  refine (hL.reach hp (by omega) ((List.prefix_append _ _).trans hc)).trans fun m1 hp1 ⟨l1, ra, ri, rn, hf⟩ => ?_
  have c1 := prefix_right hc
  have hcc : m1.cond 13 = !slt 0 (vget m n) := by rw [cond_13 hf, slt_pos]
  by_cases hs : slt 0 (vget m n) = true
  · refine (reach_bcond (j := i + P.length + 1) (cc := 13) (off := (9 : Nat)) (dec_bcondTo (by decide) (by decide)) hp1 c1 (by
      rw [hcc, hs, Bool.not_true, if_neg (by decide)]; rfl) (by omega)).trans fun m2 hp2 e2 => ?_
    have s2 := same_pc e2
    have c2 := prefix_right (t := [eBcondTo 13 9]) c1
    have hR : Seg (rangeT (ensureSrc a 12).2 (ensureSrc i' 13).2 (ensureSrc n 14).2) (fun m m' => (∀ r, r ≠ 10 → r ≠ 11 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp ∧
        m'.reg 10 = elW (m.reg (ensureSrc a 12).2) (m.reg (ensureSrc i' 13).2) ∧
        m'.reg 11 = elW (m.reg (ensureSrc a 12).2) (m.reg (ensureSrc i' 13).2) + (m.reg (ensureSrc n 14).2 <<< 2) - 1) := by
      unfold Live at pa pi pn
      refine (seg_cons (dec_addImm (i := 7) (by decide) (by omega) (by decide)) <| seg_cons (dec_addLsl (k := 2) (by decide) (by decide) (by omega) (by decide) (by decide)) <|
        seg_cons (dec_addLsl (k := 2) (by decide) (by decide) (by omega) (by decide) (by decide)) <| seg_w (dec_subImm (i := 1) (by decide) (by decide) (by decide))).mono fun m m' e => ?_
      rw [ex_addI (by decide) (by omega), ex_addlsl (by decide) (by decide) (by omega), ex_addlsl (by decide) (by decide) (by omega), ex_subI (by decide) (by decide)] at e
      have E : m.reg (ensureSrc a 12).2 + (7 : UInt64) + (m.reg (ensureSrc i' 13).2 <<< (2 : UInt64)) = elW (m.reg (ensureSrc a 12).2) (m.reg (ensureSrc i' 13).2) := by
        unfold elW; rw [UInt64.add_assoc, UInt64.add_comm (7 : UInt64), ← UInt64.add_assoc]
      rw [← E]; subst e
      refine ⟨fun r h1 h2 => ?_, rfl, rfl, ?_, ?_⟩
      · simp [A.put, upd, h1, h2]
      · simp only [A.put, upd, if_true, if_neg (show ¬ (10 : Nat) = 11 by decide), if_neg (show ¬ (ensureSrc i' 13).2 = 10 by omega)]; rfl
      · simp only [A.put, upd, if_true, if_neg (show ¬ (10 : Nat) = 11 by decide), if_neg (show ¬ (ensureSrc i' 13).2 = 10 by omega), if_neg (show ¬ (ensureSrc n 14).2 = 10 by omega)]; rfl
    refine (hR.reach hp2 (by simp only [rangeT, List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans c2)).trans fun m3 hp3 ⟨f1, f2, f3, f4, f5⟩ => ?_
    change _ = base + 4 * (i + P.length + 1 + 4) at hp3
    rw [s2.1, ra, ri] at f4; rw [s2.1, ra, ri, rn] at f5
    have mm3 : m3.mem = m.mem := by rw [f2, s2.2.2, l1.2.1]
    have r3 : ∀ r, Live r → m3.reg r = m.reg r := fun r hr => by rw [f1 r (by unfold Live at hr; omega) (by unfold Live at hr; omega), s2.1, l1.1 r hr]
    refine (reach_markR (i := i + P.length + 1 + 4) hp3 (by omega) (prefix_right (t := rangeT (ensureSrc a 12).2 (ensureSrc i' 13).2 (ensureSrc n 14).2) c2) (by rw [r3 18 live18, h18]) hl (by rw [mm3]; exact ht)).mono fun m4 ⟨k1, k2, _, k4⟩ => ?_
    refine ⟨fun r hr => by rw [k1 r (by unfold Live at hr; omega) (by unfold Live at hr; omega), r3 r hr], by rw [k2, f3, s2.2.1, l1.2.2], fun x => ?_⟩
    rw [k4 x, f4, f5, mm3]; simp only [hs, true_and]
  · refine (reach_bcond (j := i + P.length + 9) (cc := 13) (off := (9 : Nat)) (dec_bcondTo (by decide) (by decide)) hp1 c1 (by
      rw [hcc, Bool.eq_false_iff.mpr hs, Bool.not_false, if_pos rfl]; rfl) hb).mono fun m2 e2 => ?_
    have l2 := l1.trans (same_live (same_pc e2))
    exact ⟨l2.1, l2.2.2, fun x => by rw [if_neg (fun h => hs h.1), l2.2.1]⟩

/-! ## Up to the cards -/

/-- The operation is done; its cards are not marked. -/
def CoreB (o : Mvmproof.BOp) (m m' : A) : Prop :=
  (∀ r, Live r → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ ∃ M, NearT m M ∧ (o.barrier = false → M = m.mem) ∧ m'.mem = o.mem (vget m) M

/-- Four operands, or five, are in x9-x11. -/
theorem seg_movePre {d di s si n : Nat} {bytes : Bool} (ho : okReg d ∧ okReg di ∧ okReg s ∧ okReg si ∧ okReg n) :
    Seg (movePre d di s si n bytes) (fun m m' => LiveS m m' ∧ m'.reg 9 = elA bytes (vget m d) (vget m di) ∧ m'.reg 10 = elA bytes (vget m s) (vget m si) ∧
      (m'.reg 11 = if bytes then sarW (vget m n) 1 else vget m n <<< (2 : UInt64)) ∧ (bytes = false → m'.reg 17 = vget m d)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ho
  have pn := ens_src n 16; have pd := ens_src d 12
  have s1 : Seg (if bytes then [] else (ensureSrc d 12).1 ++ [eMovReg 17 (ensureSrc d 12).2]) (fun m m' => (∀ r, r ≠ 12 → r ≠ 17 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp ∧
      (bytes = false → m'.reg 17 = vget m d)) := by
    cases bytes with
    | true => exact seg_nil.mono fun m m' e => by subst e; exact ⟨fun _ _ _ => rfl, rfl, rfl, nofun⟩
    | false =>
      refine ((seg_ensN h1 (by decide)).seq (seg_w (dec_orrReg (d := 17) (n := 31) (by decide) (by decide) (by unfold Live at pd; omega)))).mono ?_
      rintro m m' ⟨m1, ⟨a1, a2, a3, a4⟩, e⟩
      rw [ex_mov (by decide) (by unfold Live at pd; omega)] at e; subst e
      exact ⟨fun r r1 r2 => by simp only [A.put, upd, if_neg r2]; exact a2 r r1, a3, a4, fun _ => by simp only [A.put, upd, if_true]; exact a1⟩
  have s2 : Seg ((ensureSrc n 16).1 ++ [if bytes then eAsr 11 (ensureSrc n 16).2 1 else eLsl 11 (ensureSrc n 16).2 2]) (fun m m' =>
      (∀ r, r ≠ 11 → r ≠ 16 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp ∧ m'.reg 11 = if bytes then sarW (vget m n) 1 else vget m n <<< (2 : UInt64)) := by
    have ln : (ensureSrc n 16).2 < 31 := by unfold Live at pn; omega
    cases bytes with
    | true =>
      refine ((seg_ensN h5 (by decide)).seq (seg_w (dec_asr (d := 11) (k := 1) (by decide) (by omega) (by decide)))).mono ?_
      rintro m m' ⟨m1, ⟨a1, a2, a3, a4⟩, e⟩
      rw [ex_asr (by decide), rz_of ln, a1] at e; subst e
      exact ⟨fun r r1 r2 => by simp only [A.put, upd, if_neg r1]; exact a2 r r2, a3, a4, by simp [A.put, upd]⟩
    | false =>
      refine ((seg_ensN h5 (by decide)).seq (seg_w (dec_lsl (d := 11) (k := 2) (by decide) (by omega) (by decide) (by decide)))).mono ?_
      rintro m m' ⟨m1, ⟨a1, a2, a3, a4⟩, e⟩
      rw [ex_lsl (by decide), rz_of ln, a1] at e; subst e
      exact ⟨fun r r1 r2 => by simp only [A.put, upd, if_neg r1]; exact a2 r r2, a3, a4, by simp [A.put, upd]⟩
  refine (((seg_elt h1 h2 (rd := 9) (sa := 12) (si := 13) (by decide) (by decide) (by decide) (by decide)).seq s1).seq
    ((seg_elt h3 h4 (rd := 10) (sa := 14) (si := 15) (by decide) (by decide) (by decide) (by decide)).seq s2)).mono ?_
  rintro m m' ⟨m2, ⟨m1, ⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩, m3, ⟨d1, d2, d3, d4⟩, f1, f2, f3, f4⟩
  have l1 : LiveS m m1 := liveS_of (X := [9, 12, 13]) (by unfold Live; decide) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact a2 r hr.1 hr.2.1 hr.2.2) a3 a4
  have l2 : LiveS m1 m2 := liveS_of (X := [12, 17]) (by unfold Live; decide) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact b1 r hr.1 hr.2) b2 b3
  have l3 : LiveS m2 m3 := liveS_of (X := [10, 14, 15]) (by unfold Live; decide) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact d2 r hr.1 hr.2.1 hr.2.2) d3 d4
  have l4 : LiveS m3 m' := liveS_of (X := [11, 16]) (by unfold Live; decide) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact f1 r hr.1 hr.2) f2 f3
  have l12 := l1.trans l2
  refine ⟨(l12.trans l3).trans l4, ?_, ?_, ?_, fun hb => ?_⟩
  · rw [f1 9 (by decide) (by decide), d2 9 (by decide) (by decide) (by decide), b1 9 (by decide) (by decide), a1]
  · rw [f1 10 (by decide) (by decide), d1, l12.vget, l12.vget]
  · rw [f4, (l12.trans l3).vget]
  · rw [f1 17 (by decide) (by decide), d2 17 (by decide) (by decide) (by decide), b4 hb, l1.vget]

theorem seg_fillPre {a i n v : Nat} {bytes : Bool} (ho : okReg a ∧ okReg i ∧ okReg n ∧ okReg v) :
    Seg (fillPre a i n v bytes) (fun m m' => LiveS m m' ∧ m'.reg 9 = elA bytes (vget m a) (vget m i) ∧ m'.reg 10 = sarW (vget m n) 1 ∧
      m'.reg 11 = if bytes then (vget m v <<< (55 : UInt64)) >>> (56 : UInt64) else vget m v) := by
  obtain ⟨h1, h2, h3, h4⟩ := ho
  have pn := ens_src n 14; have pv := ens_src v 15
  have s1 : Seg ((ensureSrc n 14).1 ++ [eAsr 10 (ensureSrc n 14).2 1]) (fun m m' =>
      (∀ r, r ≠ 10 → r ≠ 14 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp ∧ m'.reg 10 = sarW (vget m n) 1) := by
    have ln : (ensureSrc n 14).2 < 31 := by unfold Live at pn; omega
    refine ((seg_ensN h3 (by decide)).seq (seg_w (dec_asr (d := 10) (k := 1) (by decide) (by omega) (by decide)))).mono ?_
    rintro m m' ⟨m1, ⟨a1, a2, a3, a4⟩, e⟩
    rw [ex_asr (by decide), rz_of ln, a1] at e; subst e
    exact ⟨fun r r1 r2 => by simp only [A.put, upd, if_neg r1]; exact a2 r r2, a3, a4, by simp [A.put, upd]⟩
  have lv : (ensureSrc v 15).2 < 31 := by unfold Live at pv; omega
  have s2 : Seg ((ensureSrc v 15).1 ++ (if bytes then [eLsl 11 (ensureSrc v 15).2 55, eLsr 11 11 56] else [eMovReg 11 (ensureSrc v 15).2])) (fun m m' =>
      (∀ r, r ≠ 11 → r ≠ 15 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp ∧
      m'.reg 11 = if bytes then (vget m v <<< (55 : UInt64)) >>> (56 : UInt64) else vget m v) := by
    cases bytes with
    | true =>
      refine ((seg_ensN h4 (by decide)).seq (seg_cons (dec_lsl (d := 11) (k := 55) (by decide) (by omega) (by decide) (by decide)) <|
        seg_w (dec_lsr (d := 11) (n := 11) (k := 56) (by decide) (by decide) (by decide)))).mono ?_
      rintro m m' ⟨m1, ⟨a1, a2, a3, a4⟩, e⟩
      rw [ex_lsl (by decide), rz_of lv, a1, ex_lsr (by decide), rz_of (by decide)] at e; subst e
      exact ⟨fun r r1 r2 => by simp only [A.put, upd, if_neg r1]; exact a2 r r2, a3, a4, by simp [A.put, upd]⟩
    | false =>
      refine ((seg_ensN h4 (by decide)).seq (seg_w (dec_orrReg (d := 11) (n := 31) (by decide) (by decide) (by omega)))).mono ?_
      rintro m m' ⟨m1, ⟨a1, a2, a3, a4⟩, e⟩
      rw [ex_mov (by decide) lv, a1] at e; subst e
      exact ⟨fun r r1 r2 => by simp only [A.put, upd, if_neg r1]; exact a2 r r2, a3, a4, by simp [A.put, upd]⟩
  refine ((seg_elt h1 h2 (rd := 9) (sa := 12) (si := 13) (by decide) (by decide) (by decide) (by decide)).seq (s1.seq s2)).mono ?_
  rintro m m' ⟨m1, ⟨a1, a2, a3, a4⟩, m2, ⟨b1, b2, b3, b4⟩, d1, d2, d3, d4⟩
  have l1 : LiveS m m1 := liveS_of (X := [9, 12, 13]) (by unfold Live; decide) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact a2 r hr.1 hr.2.1 hr.2.2) a3 a4
  have l2 : LiveS m1 m2 := liveS_of (X := [10, 14]) (by unfold Live; decide) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact b1 r hr.1 hr.2) b2 b3
  have l3 : LiveS m2 m' := liveS_of (X := [11, 15]) (by unfold Live; decide) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact d1 r hr.1 hr.2) d2 d3
  refine ⟨(l1.trans l2).trans l3, ?_, ?_, ?_⟩
  · rw [d1 9 (by decide) (by decide), b1 9 (by decide) (by decide), a1]
  · rw [d1 10 (by decide) (by decide), b4, l1.vget]
  · rw [d4, (l1.trans l2).vget]

theorem fx5_live (h : Fx [9, 10, 11, 12, 13] m m') : (∀ r, Live r → m'.reg r = m.reg r) ∧ m'.sp = m.sp :=
  ⟨fun r hr => h.1 r fun h' => by unfold Live at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h'; omega, h.2⟩

/-- The count of words in bytes. -/
theorem words8 {n : UInt64} {a : UInt64} (h : a.toNat + 8 * (sarW n 1).toNat < 2 ^ 64) (he : n &&& 1 = 0) : (n <<< (2 : UInt64)).toNat = 8 * (sarW n 1).toNat := by
  have h2 := Mvmproof.sarW_half (w := n) (by omega)
  have e : n.toNat % 2 = 0 := by
    have := congrArg UInt64.toNat he
    rw [UInt64.toNat_and] at this
    simpa [Nat.and_one_is_mod] using this
  rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftLeft_eq]; omega

/-- The value's low byte, untagged. -/
theorem low_byte (v : UInt64) : UInt8.ofNat ((v <<< (55 : UInt64)) >>> (56 : UInt64)).toNat = (sarW v 1).toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  have e1 : (UInt8.ofNat ((v <<< (55 : UInt64)) >>> (56 : UInt64)).toNat).toBitVec = ((v.toBitVec <<< 55) >>> 56).setWidth 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [UInt8.toNat_toBitVec, UInt8.toNat_ofNat', BitVec.toNat_setWidth, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft]
    simp [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
  have e2 : (sarW v 1).toUInt8.toBitVec = (v.toBitVec.sshiftRight 1).setWidth 8 := by
    show (BitVec.sshiftRight' v.toBitVec _).setWidth 8 = _; rfl
  rw [e1, e2]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_sshiftRight]
  have : 1 + k < 64 := by omega
  simp [hk, this, show ¬ 64 ≤ k by omega, show 56 + k < 64 by omega, show 56 + k - 55 = 1 + k by omega]
  intro _; omega

/-- A fill's guard: its operands, and then the site. -/
theorem fillG_run {a v : Nat} {g : Int} (ha : okReg a) (hv : okReg v) (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + (fillG a v g).length) < 2 ^ 64)
    (hc : fillG a v g <+: code.drop i) (h18 : m.reg 18 = 0x10000000) (hl : CallTo code base (i + (fillG a v g).length - 1) g guardSub) :
    (Pass m.mem m.tp (vget m v) (vget m a) → Reach code base (i + (fillG a v g).length) m (LiveS m)) ∧
    (¬ Pass m.mem m.tp (vget m v) (vget m a) → ∃ k, Reach code base k m (StuckB code base (i + (fillG a v g).length) m)) := by
  have pv := ens_src v 16; have pa := ens_src a 17
  have lg : (fillG a v g).length = ((ensureSrc v 16).1 ++ (ensureSrc a 17).1).length + 6 := by unfold fillG; rw [List.length_append]; rfl
  rw [lg] at hb hl ⊢
  rw [← Nat.add_assoc] at hb hl ⊢
  have H := (((seg_ensN hv (sc := 16) (by decide)).seq (seg_ensN ha (sc := 17) (by decide))).tp).reach hp (by omega) ((List.prefix_append _ _).trans hc)
  have cg := prefix_right hc
  have R := fun (m1 : A) (hp1 : m1.pc.toNat = _) (e18 : m1.reg 18 = 0x10000000) =>
    guardT_run (m := m1) (pv := (ensureSrc v 16).2) (pt := (ensureSrc a 17).2) (by unfold Live at pv; omega) (by unfold Live at pa; omega) (by unfold Live at pa; omega) hp1 hb cg e18 hl
  have H : Reach code base (i + ((ensureSrc v 16).1 ++ (ensureSrc a 17).1).length) m (fun m1 => (∀ r, r ≠ 16 → r ≠ 17 → m1.reg r = m.reg r) ∧ m1.mem = m.mem ∧ m1.sp = m.sp ∧ m1.tp = m.tp ∧
      m1.reg (ensureSrc v 16).2 = vget m v ∧ m1.reg (ensureSrc a 17).2 = vget m a) := H.mono fun m1 ⟨⟨m1', ⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩, t⟩ => by
    refine ⟨fun r x y => by rw [b2 r y, a2 r x], b3.trans a3, b4.trans a4, t, by rw [b2 _ (by unfold Live at pv; omega), a1], ?_⟩
    rw [b1]; exact (liveS_of (X := [16]) (by unfold Live; decide) (fun r hr => a2 r (by simpa using hr)) a3 a4).vget a
  refine ⟨fun hP => H.trans fun m1 hp1 ⟨a1, a2, a3, a4, a5, a6⟩ => ?_, fun hP => ?_⟩
  · refine ((R m1 hp1 (by rw [a1 18 (by decide) (by decide), h18])).1 (by rw [a2, a4, a5, a6]; exact hP)).mono fun m2 h => ?_
    exact (liveS_of (X := [16, 17]) (by unfold Live; decide) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact a1 r hr.1 hr.2) a2 a3).trans (pass_live h)
  · obtain ⟨n1, m1, r1, hp1, a1, a2, a3, a4, a5, a6⟩ := H
    obtain ⟨k, n2, m2, r2, hp2, b1, b2, b3⟩ := (R m1 hp1 (by rw [a1 18 (by decide) (by decide), h18])).2 (by rw [a2, a4, a5, a6]; exact hP)
    exact ⟨k, n1 + n2, m2, by rw [run_add, r1]; exact r2, hp2, b1, fun r x => by unfold Live at x; rw [b2 r (by omega) (by omega), a1 r (by omega) (by omega)], m.mem, .refl m, by rw [b3, a2, a4]⟩

theorem core_ok {o : Mvmproof.BOp} {g : Int} (ho : okBlk o) (hf : o.fine (vget m)) (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + (blkCore g o).length) < 2 ^ 64)
    (hc : blkCore g o <+: code.drop i) (h18 : m.reg 18 = 0x10000000) (hl : o.barrier = true → CallTo code base (i + guardAt o) g guardSub)
    (hs : o.barrier = true → readZ m.mem thr 4 ≠ 0 → 32 ≤ m.sp.toNat)
    (hP : ∀ M, NearT m M → ∀ j, j < (blkPairs (vget m) M o).1 → Pass M m.tp ((blkPairs (vget m) M o).2 j).1 ((blkPairs (vget m) M o).2 j).2) :
    Reach code base (i + (blkCore g o).length) m (CoreB o m) := by
  have hlen : moveT.length = 36 ∧ fillWT.length = 8 ∧ fillBT.length = 12 ∧ (passT g).length = 21 := ⟨rfl, rfl, rfl, rfl⟩
  cases o with
  | kern => cases ho
  | move d di s si n k =>
    obtain ⟨hr, hk⟩ := ho
    have hk : k = 0 ∨ k = 1 := by omega
    obtain ⟨f1, f2, f3, _⟩ := hf
    rcases hk with rfl | rfl
    · simp only [Mvmproof.BOp.wr, Mvmproof.BOp.rd] at f1 f2
      have f3 := f3 rfl
      have L := words8 f1 f3
      have hl : CallTo code base (i + ((movePre d di s si n false).length + 16)) g guardSub := hl rfl
      rw [show blkCore g (.move d di s si n 0) = movePre d di s si n false ++ (passT g ++ moveT) from rfl] at hb hc ⊢
      rw [List.length_append, List.length_append, hlen.1, hlen.2.2.2] at hb ⊢
      refine ((seg_movePre hr).tp.reach hp (by omega) ((List.prefix_append _ _).trans hc)).trans fun m1 hp1 ⟨⟨l1, a1, a2, a3, a4⟩, t1⟩ => ?_
      have c1 := prefix_right hc
      have a4 := a4 rfl
      simp only [elA, Bool.false_eq_true, if_false] at a1 a2 a3
      refine (reach_pass (N := (sarW (vget m n) 1).toNat) hp1 (by omega) ((List.prefix_append _ _).trans c1) (by rw [l1.1 18 live18, h18]) (by rw [Nat.add_assoc]; exact hl)
        (by rw [l1.2.1, l1.2.2]; exact hs rfl) (by rw [a3, L]) (by rw [a2]; exact f2) fun M hM j hj => ?_).trans fun m2 hp2 ⟨b1, b2, b3⟩ => ?_
      · rw [a2, a4, t1]; exact hP M (hM.from l1.2.1 l1.2.2) j hj
      have c2 := prefix_right c1
      rw [hlen.2.2.2] at c2
      have e9 := (b1 9 (by decide) (by decide)).trans a1; have e10 := (b1 10 (by decide) (by decide)).trans a2; have e11 := (b1 11 (by decide) (by decide)).trans a3
      refine ((move_loop (by omega) c2 hp2 (by rw [e9, e11, L]; exact f1) (by rw [e10, e11, L]; exact f2)).mono fun m3 ⟨d1, d2⟩ => ?_).cast (by omega)
      obtain ⟨x1, x2⟩ := fx5_live d1
      refine ⟨fun r hr => by rw [x1 r hr, b1 r (by unfold Live at hr; omega) (by unfold Live at hr; omega), l1.1 r hr], by rw [x2, b2, l1.2.2], m2.mem, b3.from l1.2.1 l1.2.2, nofun, ?_⟩
      rw [d2, e9, e10, e11, L]; rfl
    · simp only [Mvmproof.BOp.wr, Mvmproof.BOp.rd] at f1 f2
      rw [show blkCore g (.move d di s si n 1) = movePre d di s si n true ++ moveT from rfl] at hb hc ⊢
      rw [List.length_append, hlen.1] at hb ⊢
      refine ((seg_movePre hr).reach hp (by omega) ((List.prefix_append _ _).trans hc)).trans fun m1 hp1 ⟨l1, a1, a2, a3, _⟩ => ?_
      simp only [elA, if_true] at a1 a2 a3
      refine ((move_loop (by omega) (prefix_right hc) hp1 (by rw [a1, a3]; exact f1) (by rw [a2, a3]; exact f2)).mono fun m3 ⟨d1, d2⟩ => ?_).cast (by omega)
      obtain ⟨x1, x2⟩ := fx5_live d1
      refine ⟨fun r hr => by rw [x1 r hr, l1.1 r hr], by rw [x2, l1.2.2], m.mem, .refl m, fun _ => rfl, ?_⟩
      rw [d2, a1, a2, a3, l1.2.1]; rfl
  | fill a i' n v k =>
    obtain ⟨hr, hk⟩ := ho
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · rw [show blkCore g (.fill a i' n v 0) = fillG a v g ++ (fillPre a i' n v false ++ fillWT) from rfl] at hb hc ⊢
      have lg : 0 < (fillG a v g).length ∧ (fillG a v 0).length = (fillG a v g).length := by unfold fillG guardT gateT; simp; omega
      have hl : CallTo code base (i + (fillG a v g).length - 1) g guardSub := by
        have : CallTo code base (i + ((fillG a v 0).length - 1)) g guardSub := hl rfl
        rwa [lg.2, ← Nat.add_sub_assoc lg.1] at this
      rw [List.length_append, List.length_append, hlen.2.1] at hb ⊢
      refine ((fillG_run hr.1 hr.2.2.2 hp (by omega) ((List.prefix_append _ _).trans hc) h18 hl).1 (hP m.mem (.refl m) 0 Nat.one_pos)).trans fun m2 hp2 l2 => ?_
      have c1 := prefix_right hc
      refine ((seg_fillPre ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩).reach hp2 (by omega) ((List.prefix_append _ _).trans c1)).trans fun m3 hp3 ⟨l3, d1, d2, d3⟩ => ?_
      rw [l2.vget, l2.vget] at d1; rw [l2.vget] at d2 d3
      simp only [elA, Bool.false_eq_true, if_false] at d1 d3
      have l3 := l2.trans l3
      refine ((fillW_loop (by omega) (prefix_right c1) hp3).mono fun m4 ⟨x1, x2⟩ => ?_).cast (by omega)
      obtain ⟨y1, y2⟩ := fx5_live x1
      refine ⟨fun r hr => by rw [y1 r hr, l3.1 r hr], by rw [y2, l3.2.2], m.mem, .refl m, fun _ => rfl, ?_⟩
      rw [x2, d1, d2, d3, l3.2.1]; rfl
    · rw [show blkCore g (.fill a i' n v 1) = fillPre a i' n v true ++ fillBT from rfl] at hb hc ⊢
      rw [List.length_append, hlen.2.2.1] at hb ⊢
      refine ((seg_fillPre ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩).reach hp (by omega) ((List.prefix_append _ _).trans hc)).trans fun m3 hp3 ⟨l3, d1, d2, d3⟩ => ?_
      simp only [elA, if_true] at d1 d3
      have hB : ((vget m v <<< (55 : UInt64)) >>> (56 : UInt64)).toNat < 256 := by
        rw [UInt64.toNat_shiftRight, show (56 : UInt64).toNat % 64 = 56 from rfl, Nat.shiftRight_eq_div_pow]
        have := (vget m v <<< (55 : UInt64)).toNat_lt; omega
      refine ((fillB_loop hB (by rw [d3, UInt64.ofNat_toNat]) (by omega) (prefix_right hc) hp3).mono fun m4 ⟨x1, x2⟩ => ?_).cast (by omega)
      obtain ⟨y1, y2⟩ := fx5_live x1
      refine ⟨fun r hr => by rw [y1 r hr, l3.1 r hr], by rw [y2, l3.2.2], m.mem, .refl m, fun _ => rfl, ?_⟩
      rw [x2, d1, d2, l3.2.1, low_byte, ← stos_filled _ _ _ _ (sarW (vget m n) 1).toNat_lt]; rfl

/-- The guard refuses: the `J`th word of a move, the ones before let through, or a fill's value. -/
theorem core_stuck {o : Mvmproof.BOp} {g : Int} (ho : okBlk o) (hf : o.fine (vget m)) (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + (blkCore g o).length) < 2 ^ 64)
    (hc : blkCore g o <+: code.drop i) (h18 : m.reg 18 = 0x10000000) (hl : o.barrier = true → CallTo code base (i + guardAt o) g guardSub)
    (ht : readZ m.mem thr 4 ≠ 0) (hs : 32 ≤ m.sp.toNat) {J : Nat} (hJ : J < (blkPairs (vget m) m.mem o).1)
    (hP : ∀ M, NearT m M → (∀ j, j < J → Pass M m.tp ((blkPairs (vget m) M o).2 j).1 ((blkPairs (vget m) M o).2 j).2) ∧
      ¬ Pass M m.tp ((blkPairs (vget m) M o).2 J).1 ((blkPairs (vget m) M o).2 J).2) :
    ∃ k, Reach code base k m (StuckB code base (i + guardAt o + 1) m) := by
  have hlen : moveT.length = 36 ∧ (passT g).length = 21 := ⟨rfl, rfl⟩
  cases o with
  | kern => cases ho
  | move d di s si n k =>
    obtain ⟨hr, hk⟩ := ho
    obtain rfl : k = 0 := by
      by_cases h : k = 0
      · exact h
      · simp only [blkPairs, if_neg h] at hJ; cases hJ
    obtain ⟨f1, f2, f3, _⟩ := hf
    simp only [Mvmproof.BOp.wr, Mvmproof.BOp.rd] at f1 f2
    have L := words8 f1 (f3 rfl)
    have hl : CallTo code base (i + ((movePre d di s si n false).length + 16)) g guardSub := hl rfl
    rw [show blkCore g (.move d di s si n 0) = movePre d di s si n false ++ (passT g ++ moveT) from rfl] at hb hc
    rw [List.length_append, List.length_append, hlen.1, hlen.2] at hb
    obtain ⟨n1, m1, r1, hp1, ⟨l1, a1, a2, a3, a4⟩, t1⟩ := (seg_movePre hr).tp.reach hp (by omega) ((List.prefix_append _ _).trans hc)
    have a4 := a4 rfl
    simp only [elA, Bool.false_eq_true, if_false] at a1 a2 a3
    have hs1 : 32 ≤ m1.sp.toNat := by rw [l1.2.2]; exact hs
    have ht1 : readZ m1.mem thr 4 ≠ 0 := by rw [l1.2.1]; exact ht
    have N1 : NearT m (pushP m1) := NearT.from ⟨push_near hs1, fun h => absurd h ht1⟩ l1.2.1 l1.2.2
    obtain ⟨P1, P2⟩ := hP _ N1
    obtain ⟨k, n2, m2, r2, hp2, b1, b2, M, b3, b4⟩ := (pass_run (N := (sarW (vget m n) 1).toNat) ((List.prefix_append _ _).trans (prefix_right hc)) (by omega) (by rw [Nat.add_assoc]; exact hl)
      (by rw [l1.1 18 live18, h18]) hs1 (by rw [a3, L]) (by rw [a2]; exact f2) hp1 ht1).2 J hJ (fun j hj => by rw [a2, a4, t1]; exact P1 j hj) (by rw [a2, a4, t1]; exact P2)
    refine ⟨k, n1 + n2, m2, by rw [run_add, r1]; exact r2, hp2, b1, fun r x => by rw [b2 r (by unfold Live at x; omega) (by unfold Live at x; omega), l1.1 r x], M, NearT.from ⟨b3, fun h => absurd h ht1⟩ l1.2.1 l1.2.2, ?_⟩
    rw [b4, t1]; rfl
  | fill a i' n v k =>
    obtain ⟨hr, hk⟩ := ho
    obtain rfl : k = 0 := by
      by_cases h : k = 0
      · exact h
      · simp only [blkPairs, if_neg h] at hJ; cases hJ
    obtain rfl : J = 0 := by have : J < 1 := hJ; omega
    rw [show blkCore g (.fill a i' n v 0) = fillG a v g ++ (fillPre a i' n v false ++ fillWT) from rfl] at hb hc
    have lg : 0 < (fillG a v g).length ∧ (fillG a v 0).length = (fillG a v g).length := by unfold fillG guardT gateT; simp; omega
    have hl : CallTo code base (i + (fillG a v g).length - 1) g guardSub := by
      have : CallTo code base (i + ((fillG a v 0).length - 1)) g guardSub := hl rfl
      rwa [lg.2, ← Nat.add_sub_assoc lg.1] at this
    rw [List.length_append] at hb
    obtain ⟨k, h⟩ := (fillG_run hr.1 hr.2.2.2 hp (by omega) ((List.prefix_append _ _).trans hc) h18 hl).2 (hP m.mem (.refl m)).2
    refine ⟨k, ?_⟩
    rw [show i + guardAt (.fill a i' n v 0) + 1 = i + (fillG a v g).length by show i + ((fillG a v 0).length - 1) + 1 = _; rw [lg.2]; omega]
    exact h

/-! ## The activation after it -/

/-- A byte of the card table. -/
def CardB (g : Nat → UInt8) (x : UInt64) : Prop := tbl g ≠ 0 ∧ (x - tbl g).toNat < (ncard g).toNat

/-- The program's memory changed, and cards. -/
theorem ARep.memO (h : ARep c K B m) {s' : S} (hr : ∀ r, Live r → m'.reg r = m.reg r) (hsp : m'.sp = m.sp)
    (hO : ∀ x : UInt64, c.O x → m'.mem x.toNat = s'.mem x.toNat) (hN : ∀ x : UInt64, ¬ c.O x → ¬ CardB c.g x → x.toNat < c.lo ∨ m.sp.toNat ≤ x.toNat → m'.mem x.toNat = m.mem x.toNat)
    (hf : FlagsOk s' m') (e1 : s'.reg = B.s.reg) : ARep c K { B with s := s' } m' := by
  have r29 := hr 29 (by unfold Live; omega)
  have hs : ∀ x : UInt64, m.sp.toNat ≤ x.toNat → x.toNat < c.hi → m'.mem x.toNat = m.mem x.toNat := fun x h1 h2 =>
    hN x (h.stackNotO h1 h2) (fun hx => by
      have := h.env.apart x ((h.env.tab hx.1).2 x hx.2).1; have := h.low; omega) (.inr h1)
  have hh : m.sp.toNat ≤ c.hi := by
    have f1 := h.fp; have f2 := h.top; have f3 := h.geo
    have f2 : c.e.sp.toNat + 16 * B.up.length ≤ c.hi := f2
    omega
  refine h.finish (fun v hv hk => ?_) hf (fun r hr' => hr r (by unfold Live; omega)) hsp hO (fun x h1 h2 _ => hs x h1 h2)
    (fun x hx => hN x (h.cfgNotO hx) (fun hx' => ((h.env.tab hx'.1).2 x hx'.2).2 hx) (by have := h.env.apart x (h.env.fixT hx); omega))
  rw [e1, ← h.regs v hv hk]
  unfold vget
  cases hp : phys v with
  | some p => exact hr p (phys_live hp)
  | none =>
    simp only
    rw [vslot_eq r29]
    have hv' := phys_none hv hp
    have e := vslot_nat h.big hv'
    have f1 := h.fp; have f2 := h.top; have f3 := h.geo; have f4 := h.env.hi; have f5 := Loc.lo
    have f2 : c.e.sp.toNat + 16 * B.up.length ≤ c.hi := f2
    refine read64_agree fun i hi => hs _ ?_ ?_ <;>
      rw [toNat_add, show (i.toUInt64).toNat = i by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega] <;> omega

/-- What an operation leaves in memory: its bytes, and when it stored words, 0 in the cards from the first byte's to the last one's.  Not said of the 32
bytes below SP. -/
def BlkMem (o : Mvmproof.BOp) (r : Nat → UInt64) (m m' : A) : Prop := ∀ x : UInt64, ¬ (m.sp.toNat ≤ x.toNat + 32 ∧ x.toNat < m.sp.toNat) → m'.mem x.toNat =
  if o.barrier = true ∧ slt 0 (r (blkMark o).2.2) = true ∧ Marked m.mem (o.wr r).1 ((o.wr r).1 + (r (blkMark o).2.2 <<< 2) - 1) x then 0
  else o.mem r m.mem x.toNat

theorem okBlk_ok {o : Mvmproof.BOp} (ho : okBlk o) : o.ok ∧ ∀ v ∈ o.uses, okReg v := by
  cases o with
  | kern => cases ho
  | move d di s si n k =>
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := ho
    exact ⟨⟨h1, h2, h3, h4, h5, by omega⟩, by simp only [Mvmproof.BOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨h1, h2, h3, h4, h5⟩⟩
  | fill a i n v k =>
    obtain ⟨⟨h1, h2, h3, h4⟩, h6⟩ := ho
    exact ⟨⟨h1, h2, h3, h4, h6⟩, by simp only [Mvmproof.BOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨h1, h2, h3, h4⟩⟩

/-! ## The guard's questions, the program's and the machine's -/

/-- The machine with the memory the guard may leave represents the activation still. -/
theorem ARep.near (h : ARep c K B m) (hz : readZ c.g thr 4 ≠ 0 → c.lo + 32 ≤ m.sp.toNat) {M : Nat → UInt8} (hM : NearT m M) : ARep c K B { m with mem := M } := by
  have w4 := h.words.2.2.2
  have out : ∀ x : UInt64, x.toNat < c.lo ∨ m.sp.toNat ≤ x.toNat → M x.toNat = m.mem x.toNat := fun x hx => by
    by_cases ht : readZ c.g thr 4 = 0
    · rw [hM.2 (w4.trans ht)]
    · have := hz ht; exact hM.1 _ (by omega)
  have hh : m.sp.toNat ≤ c.hi := by
    have f1 := h.fp; have f2 := h.top; have f3 := h.geo
    have f2 : c.e.sp.toNat + 16 * B.up.length ≤ c.hi := f2
    omega
  exact h.memO (m' := { m with mem := M }) (s' := B.s) (fun _ _ => rfl) rfl (fun x hx => (out x (by have := hx.1; omega)).trans (h.heap x hx)) (fun x _ _ hx => out x hx)
    (flagsOk_keep rfl rfl rfl h.flags) rfl

theorem blkPairs_n (r : Nat → UInt64) (M M' : Nat → UInt8) (o : Mvmproof.BOp) : (blkPairs r M o).1 = (blkPairs r M' o).1 := by
  cases o <;> simp only [blkPairs] <;> split <;> rfl

theorem blkPairs_congr {r r' : Nat → UInt64} {o : Mvmproof.BOp} (h : ∀ v ∈ o.uses, r v = r' v) (M : Nat → UInt8) : blkPairs r M o = blkPairs r' M o := by
  have e := (Mvmproof.BOp.congr h).2.1
  cases o with
  | move d di s si n k => simp only [blkPairs]; rw [e, h d (by simp [Mvmproof.BOp.uses]), h n (by simp [Mvmproof.BOp.uses])]
  | fill a i n v k => simp only [blkPairs]; rw [h a (by simp [Mvmproof.BOp.uses]), h v (by simp [Mvmproof.BOp.uses])]
  | kern => rfl

/-- The words a move reads are the program's. -/
theorem ARep.pairs (h : ARep c K B m) {o : Mvmproof.BOp} {r : Nat → UInt64} (hr : ∀ i : Nat, i < (o.rd r).2 → c.O ((o.rd r).1 + i.toUInt64)) {j : Nat}
    (hj : j < (blkPairs r m.mem o).1) : (blkPairs r m.mem o).2 j = (blkPairs r B.s.mem o).2 j := by
  cases o with
  | move d di s si n k =>
    by_cases hk : k = 0
    · subst hk
      have hj : j < (sarW (r n) 1).toNat := hj
      show (read64 _ _, _) = (read64 _ _, _)
      congr 1
      refine read64_agree fun i hi => h.heap _ ?_
      have := hr (8 * j + i) (show _ < 8 * (sarW (r n) 1).toNat by omega)
      rwa [show (8 * j + i).toUInt64 = UInt64.ofNat (8 * j) + i.toUInt64 from UInt64.ofNat_add .., ← UInt64.add_assoc] at this
    · simp only [blkPairs, if_neg hk]
  | fill a i n v k => rfl
  | kern => rfl

theorem ARep.asked (h : ARep c K B m) (hz : readZ c.g thr 4 ≠ 0 → c.lo + 32 ≤ m.sp.toNat) {o : Mvmproof.BOp} (ho : okBlk o) (hu : ∀ v ∈ o.uses, K v = false)
    (hr : ∀ i : Nat, i < (o.rd B.s.reg).2 → c.O ((o.rd B.s.reg).1 + i.toUInt64)) {M : Nat → UInt8} (hM : NearT m M) :
    ARep c K B { m with mem := M } ∧ (blkPairs (vget m) M o).1 = (blkPairs B.s.reg B.s.mem o).1 ∧
    ∀ j, j < (blkPairs B.s.reg B.s.mem o).1 → (blkPairs (vget m) M o).2 j = (blkPairs B.s.reg B.s.mem o).2 j := by
  have A := h.near hz hM
  rw [blkPairs_congr (r := vget m) (r' := B.s.reg) (fun v hv => h.regs v ((okBlk_ok ho).2 v hv) (hu v hv)) M]
  exact ⟨A, blkPairs_n _ _ _ _, fun j hj => A.pairs hr (by rw [blkPairs_n _ _ B.s.mem]; exact hj)⟩

/-- The guard refuses the `J`th thing it is asked. -/
theorem blk_stuck {o : Mvmproof.BOp} {g k : Int} (ho : okBlk o) (hA : ARep c K B m) (hu : ∀ v ∈ o.uses, K v = false) (hf : o.fine B.s.reg)
    (hr : ∀ i : Nat, i < (o.rd B.s.reg).2 → c.O ((o.rd B.s.reg).1 + i.toUInt64))
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + (emitBlk g k o).length) < 2 ^ 64) (hc : emitBlk g k o <+: code.drop i)
    (hg : o.barrier = true → CallTo code base (i + guardAt o) g guardSub) (hz : c.lo + 32 ≤ m.sp.toNat) {J : Nat} (hJ : J < (blkPairs B.s.reg B.s.mem o).1)
    (hP : ∀ j, j < J → c.Lets m.tp B.s.mem ((blkPairs B.s.reg B.s.mem o).2 j).1 ((blkPairs B.s.reg B.s.mem o).2 j).2)
    (hR : c.Refuses m.tp B.s.mem ((blkPairs B.s.reg B.s.mem o).2 J).1 ((blkPairs B.s.reg B.s.mem o).2 J).2) :
    ∃ n, Reach code base n m (Refused code base (i + guardAt o + 1) c.toEnv K B.s m.tp) := by
  have w4 := hA.words.2.2.2
  have q5 := (Mvmproof.BOp.congr (o := o) (r := B.s.reg) (r' := vget m) fun v hv => (hA.regs v ((okBlk_ok ho).2 v hv) (hu v hv)).symm).2.2.2.2
  have E := fun M hM => hA.asked (fun _ => hz) (o := o) ho hu hr (M := M) hM
  unfold emitBlk at hb hc
  rw [List.length_append] at hb
  obtain ⟨n, h⟩ := core_stuck ho (q5 hf) hp (by omega) ((List.prefix_append _ _).trans hc) hA.r18 hg (by rw [w4]; exact hR.2.1) (by omega) (J := J)
    (by rw [(E _ (.refl m)).2.1]; exact hJ) (fun M hM => by
      obtain ⟨A, _, e2⟩ := E M hM
      exact ⟨fun j hj => by rw [e2 j (by omega)]; exact A.lets (hP j hj), by rw [e2 J hJ]; exact A.refuses hR⟩)
  refine ⟨n, h.mono fun m' ⟨h1, h2, M, h3, h4⟩ => ⟨h1, fun v p hp hk => ?_, fun a ha => ?_⟩⟩
  · have := phys_cases hp
    rw [h2 p (phys_live hp), ← hA.regs v (by unfold okReg; omega) hk]; unfold vget; rw [hp]
  · rw [h4]; exact write64_agree _ _ (write64_agree _ _ ((E M h3).1.heap a ha))

theorem blk_ok {o : Mvmproof.BOp} {g k : Int} (ho : okBlk o) (hA : ARep c K B m) (hu : ∀ v ∈ o.uses, K v = false) (hf : o.fine B.s.reg)
    (hw : ∀ i : Nat, i < (o.wr B.s.reg).2 → c.O ((o.wr B.s.reg).1 + i.toUInt64)) (hr : ∀ i : Nat, i < (o.rd B.s.reg).2 → c.O ((o.rd B.s.reg).1 + i.toUInt64))
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + (emitBlk g k o).length) < 2 ^ 64) (hc : emitBlk g k o <+: code.drop i)
    (hl : o.barrier = true → Linked code base (i + (emitBlk g k o).length - 1) 116 k)
    (hg : o.barrier = true → CallTo code base (i + guardAt o) g guardSub) (hz : o.barrier = true → readZ c.g thr 4 ≠ 0 → c.lo + 32 ≤ m.sp.toNat)
    (hP : ∀ j, j < (blkPairs B.s.reg B.s.mem o).1 → c.Lets m.tp B.s.mem ((blkPairs B.s.reg B.s.mem o).2 j).1 ((blkPairs B.s.reg B.s.mem o).2 j).2) :
    Reach code base (i + (emitBlk g k o).length) m (fun m' => ARep c K { B with s := Mvmproof.stepB B.s o } m' ∧ BlkMem o B.s.reg m m') := by
  have hok := okBlk_ok ho
  have hst : Mvmproof.stepB B.s o = { B.s with mem := o.mem B.s.reg B.s.mem }.clobber := by cases o <;> first | (cases ho; done) | rfl
  obtain ⟨q1, q2, q3, _, q5⟩ := Mvmproof.BOp.congr (o := o) (r := B.s.reg) (r' := vget m) fun v hv => (hA.regs v (hok.2 v hv) (hu v hv)).symm
  obtain ⟨w1, w2, w3, w4⟩ := hA.words
  have CO : Reach code base (i + (blkCore g o).length) m (CoreB o m) := by
    unfold emitBlk at hb hc
    rw [List.length_append] at hb
    refine core_ok ho (q5 hf) hp (by omega) ((List.prefix_append _ _).trans hc) hA.r18 hg (fun hB ht => by have := hz hB (by rw [← w4]; exact ht); omega) fun M hM j hj => ?_
    by_cases hB : o.barrier = true
    · obtain ⟨A, e1, e2⟩ := hA.asked (hz hB) ho hu hr hM
      rw [e1] at hj; rw [e2 j hj]; exact A.lets (hP j hj)
    · have : (blkPairs (vget m) M o).1 = 0 := by
        cases o with
        | kern => rfl
        | move d di s si n k => have : k ≠ 0 := by simpa [Mvmproof.BOp.barrier] using hB
                                simp only [blkPairs, if_neg this]
        | fill a i n v k => have : k ≠ 0 := by simpa [Mvmproof.BOp.barrier] using hB
                            simp only [blkPairs, if_neg this]
      omega
  have core : ∀ m1, CoreB o m m1 → ARep c K { B with s := Mvmproof.stepB B.s o } m1 ∧ ∃ M, Near m M ∧ (∀ x : UInt64, c.O x → M x.toNat = m.mem x.toNat) ∧ m1.mem = o.mem B.s.reg M := fun m1 ⟨a1, a2, M, a3, a4, a5⟩ => by
    have near : ∀ x : UInt64, x.toNat < c.lo ∨ m.sp.toNat ≤ x.toNat → M x.toNat = m.mem x.toNat := fun x hx => by
      by_cases ht : readZ c.g thr 4 = 0
      · rw [a3.2 (w4.trans ht)]
      cases hB : o.barrier with
      | false => rw [a4 hB]
      | true => have := hz hB ht; exact a3.1 _ (by omega)
    have hh : m.sp.toNat ≤ c.hi := by
      have f1 := hA.fp; have f2 := hA.top; have f3 := hA.geo
      have f2 : c.e.sp.toNat + 16 * B.up.length ≤ c.hi := f2
      omega
    have nO : ∀ x : UInt64, c.O x → M x.toNat = m.mem x.toNat := fun x hx => near x (by have := hx.1; omega)
    have out : ∀ x : UInt64, ¬ c.O x → o.mem B.s.reg M x.toNat = M x.toNat := fun x hx =>
      Mvmproof.BOp.mem_out hok.1 x.toNat_lt fun i hi e => hx (UInt64.toNat_inj.mp e ▸ hw i hi)
    have agr : ∀ x : UInt64, c.O x → o.mem B.s.reg M x.toNat = o.mem B.s.reg B.s.mem x.toNat :=
      Mvmproof.BOp.mem_agree hok.1 (fun y hy => (nO y hy).trans (hA.heap y hy)) hr
    rw [← q3] at a5
    rw [hst]
    exact ⟨hA.memO a1 a2 (fun x hx => by rw [a5]; exact agr x hx) (fun x hx _ hx' => by rw [a5]; exact (out x hx).trans (near x hx')) (flagsOk_none _ rfl rfl) rfl, M, a3.1, nO, a5⟩
  -- where nothing was pushed, the bytes are those of the operation on the machine's memory
  have same : ∀ {M : Nat → UInt8}, Near m M → (∀ x : UInt64, c.O x → M x.toNat = m.mem x.toNat) → ∀ x : UInt64, ¬ (m.sp.toNat ≤ x.toNat + 32 ∧ x.toNat < m.sp.toNat) →
      o.mem B.s.reg M x.toNat = o.mem B.s.reg m.mem x.toNat := fun {M} h1 h2 x hx =>
    Mvmproof.BOp.mem_agree (O := fun y => M y.toNat = m.mem y.toNat) hok.1 (fun y hy => hy) (fun i hi => h2 _ (hr i hi)) x (h1 _ hx)
  unfold emitBlk at hb hc hl ⊢
  by_cases hB : o.barrier = true
  · rw [if_pos hB, List.length_append] at hb hl ⊢; rw [if_pos hB] at hc
    rw [← Nat.add_assoc] at hb hl ⊢
    refine CO.trans fun m1 hp1 h1 => ?_
    obtain ⟨A1, M, nM, nO, e1⟩ := core m1 h1
    have um : ∀ v ∈ [(blkMark o).1, (blkMark o).2.1, (blkMark o).2.2], v ∈ o.uses := by
      cases o <;> first | (cases ho; done) | (simp [blkMark, Mvmproof.BOp.uses])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at um
    obtain ⟨u1, u2, u3⟩ := um
    have er : (Mvmproof.stepB B.s o).reg = B.s.reg := by rw [hst]; rfl
    have v : ∀ v ∈ o.uses, vget m1 v = B.s.reg v := fun v hv => by rw [A1.regs v (hok.2 v hv) (hu v hv)]; show (Mvmproof.stepB B.s o).reg v = _; rw [er]
    obtain ⟨z1, z2, z3, _⟩ := A1.words
    refine (reach_cards (hok.2 _ u1) (hok.2 _ u2) (hok.2 _ u3) hp1 hb (prefix_right hc) A1.r18 (hl hB) fun ht => by
      rw [z1] at ht; rw [z3]; exact (hA.env.tab ht).1).mono fun m2 ⟨d1, d2, d3⟩ => ?_
    rw [v _ u1, v _ u2, v _ u3] at d3
    have hlo : elW (B.s.reg (blkMark o).1) (B.s.reg (blkMark o).2.1) = (o.wr B.s.reg).1 := by
      cases o with
      | kern => cases ho
      | move d di s si n k => have : k = 0 := by simpa [Mvmproof.BOp.barrier] using hB
                              subst this; rfl
      | fill a i n v k => have : k = 0 := by simpa [Mvmproof.BOp.barrier] using hB
                          subst this; rfl
    rw [hlo] at d3
    have hcb : ∀ {lo hi x}, Marked m1.mem lo hi x → CardB c.g x := fun h => by
      have a := h.1; have b := h.2.2.1; rw [z1] at a b; rw [z3] at b; exact ⟨a, b⟩
    refine ⟨?_, fun x hx => ?_⟩
    · have := A1.memO (m' := m2) (s' := Mvmproof.stepB B.s o) d1 d2 (fun x hx => ?_) (fun x _ hx _ => ?_) (flagsOk_none _ (by rw [hst]; rfl) (by rw [hst]; rfl)) rfl
      · exact this
      · rw [d3, if_neg fun h => hx.2 ((hA.env.tab (hcb h.2).1).2 x (hcb h.2).2).1]; exact A1.heap x hx
      · rw [d3, if_neg fun h => hx (hcb h.2)]
    · have hM : ∀ lo hi, Marked m1.mem lo hi x ↔ Marked m.mem lo hi x := fun lo hi => by
        unfold Marked card; rw [z1, z2, z3, w1, w2, w3]
      have e2 := same nM nO x hx
      rw [← e1] at e2
      rw [d3, e2]
      by_cases hh : slt 0 (B.s.reg (blkMark o).2.2) = true ∧ Marked m1.mem (o.wr B.s.reg).1 ((o.wr B.s.reg).1 + (B.s.reg (blkMark o).2.2 <<< 2) - 1) x
      · rw [if_pos hh, if_pos ⟨hB, hh.1, (hM _ _).mp hh.2⟩]
      · rw [if_neg hh, if_neg fun h => hh ⟨h.2.1, (hM _ _).mpr h.2.2⟩]
  · rw [if_neg hB, List.append_nil] at hb hc ⊢
    refine CO.mono fun m1 h1 => ?_
    obtain ⟨A1, M, nM, nO, e1⟩ := core m1 h1
    exact ⟨A1, fun x hx => by rw [e1, if_neg fun h => hB h.1]; exact same nM nO x hx⟩

theorem CInv.blk {C : Cache} {o : Mvmproof.BOp} (ho : okBlk o) (h : CInv C B K) : CInv C { B with s := Mvmproof.stepB B.s o } K := by
  have e : (Mvmproof.stepB B.s o).reg = B.s.reg := by cases o <;> first | (cases ho; done) | rfl
  intro e' he x hx
  obtain ⟨h1, h2⟩ := h e' he x hx
  exact ⟨h1, by show (Mvmproof.stepB B.s o).reg _ = _; rw [e]; exact h2⟩

end A64proof
