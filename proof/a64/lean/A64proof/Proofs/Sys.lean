import A64proof.Proofs.Kernel

/-!
# The system-call traps' words, run

`Front`: at the `svc`, V11-V13 are in the two pushed pairs and nothing else the program can see has changed.  `back_ok`:
after the `svc` and the pops the activation is there again, with the result and what the kernel wrote.
-/
namespace A64proof
open Mvmproof

variable [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A} {code : List UInt32} {base : Nat}

/-- The bytes of the pushed pairs. -/
structure Front (X : List Nat) (m m1 : A) : Prop where
  regs : ∀ r, r ∉ X → m1.reg r = m.reg r
  sp : m1.sp = m.sp - 32
  mem : ∀ x : Nat, x + 32 < m.sp.toNat ∨ m.sp.toNat ≤ x → m1.mem x = m.mem x
  x4 : read64 m1.mem (m.sp - 32) = m.reg 4
  x5 : read64 m1.mem (m.sp - 32 + 8) = m.reg 5
  x8 : read64 m1.mem (m.sp - 32 + 16) = m.reg 8

omit [Loc] in
theorem sp32 (h : 32 ≤ m.sp.toNat) : (m.sp - 32).toNat = m.sp.toNat - 32 := by
  rw [toNat_sub, show (32 : UInt64).toNat = 32 from rfl]; have := m.sp.toNat_lt; omega

omit [Loc] in
theorem Front.trans {X Y Z : List Nat} {m1 m2 : A} (h : Front X m m1) (h2 : Fx Y m1 m2) (hm : m2.mem = m1.mem) (hx : ∀ r ∈ X, r ∈ Z) (hy : ∀ r ∈ Y, r ∈ Z) :
    Front Z m m2 :=
  ⟨fun r hr => (h2.1 r fun h => hr (hy r h)).trans (h.regs r fun h => hr (hx r h)), h2.2.trans h.sp, by rw [hm]; exact h.mem, by rw [hm]; exact h.x4,
    by rw [hm]; exact h.x5, by rw [hm]; exact h.x8⟩

theorem seg_save : Seg saveT (fun m m' => 32 ≤ m.sp.toNat → Front [] m m') := by
  refine (seg_cons (i := .stpPre 4 5 31 (-32)) (by decide) (seg_w (i := .stp 8 31 31 16) (by decide))).mono fun m m' h hs => ?_
  have e : m.sp + UInt64.ofInt (-32) = m.sp - 32 := by rw [show UInt64.ofInt (-32) = -32 by decide, UInt64.sub_eq_add_neg]
  have h : m' = { m with pc := m.pc + 4 + 4, sp := m.sp - 32, mem := write64 (write64 (write64 (write64 m.mem (m.sp - 32) (m.reg 4)) (m.sp - 32 + 8) (m.reg 5)) (m.sp - 32 + 16) (m.reg 8)) (m.sp - 32 + 16 + 8) 0 } := by
    rw [h, ← e]; rfl
  have n0 := sp32 hs
  have hl := m.sp.toNat_lt
  have a8 : (m.sp - 32 + 8).toNat = m.sp.toNat - 24 := by rw [toNat_add, n0]; simp only [UInt64.reduceToNat]; omega
  have a16 : (m.sp - 32 + 16).toNat = m.sp.toNat - 16 := by rw [toNat_add, n0]; simp only [UInt64.reduceToNat]; omega
  have a24 : (m.sp - 32 + 16 + 8).toNat = m.sp.toNat - 8 := by rw [toNat_add, a16]; simp only [UInt64.reduceToNat]; omega
  subst h
  refine ⟨fun _ _ => rfl, rfl, fun x hx => ?_, ?_, ?_, ?_⟩
  · show write64 _ _ _ x = _
    rw [wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega)]
  · show read64 (write64 _ _ _) _ = _
    rw [rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  · show read64 (write64 _ _ _) _ = _
    rw [rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  · show read64 (write64 _ _ _) _ = _
    rw [rd_other _ _ (by omega) (by omega) (by omega), read64_write64]

theorem seg_rest : Seg restT (fun m m' => m'.reg = upd (upd (upd m.reg 8 (read64 m.mem (m.sp + 16))) 4 (read64 m.mem m.sp)) 5 (read64 m.mem (m.sp + 8)) ∧
    m'.sp = m.sp + 32 ∧ m'.mem = m.mem) := by
  refine (seg_cons (i := .ldr 8 31 16) (by decide) (seg_w (i := .ldpPost 4 5 31 32) (by decide))).mono fun m m' h => ?_
  subst h; exact ⟨rfl, rfl, rfl⟩

/-! ## The number -/

theorem ex_mvR {d n : Nat} (hd : d < 31) : exec (.logic .orr d 31 (.reg n)) m = m.put d (m.rz n) := by
  rw [ex_orrR hd, show m.rz 31 = 0 from rfl, UInt64.zero_or]

theorem seg_mapT : ∀ (l : List (Nat × Nat)), (∀ p ∈ l, p.1 < 4096 ∧ p.2 < 65536) →
    Seg (mapT l) (fun m m' => Fx [8, 11] m m' ∧ m'.mem = m.mem ∧
      m'.reg 8 = l.foldl (fun x p => if m.reg 17 = UInt64.ofNat p.1 then UInt64.ofNat p.2 else x) (m.reg 8))
  | [], _ => seg_nil.mono fun m m' h => by subst h; exact ⟨⟨fun _ _ => rfl, rfl⟩, rfl, rfl⟩
  | p :: l, h => by
    obtain ⟨h1, h2⟩ := h p (List.mem_cons_self ..)
    refine ((seg_cons (dec_subsImm (d := 31) (n := 17) (i := p.1) (by decide) (by decide) h1) <|
      seg_cons (dec_movz (d := 11) (i := p.2) (hw := 0) (by decide) h2 (by decide)) <|
      seg_w (dec_csel (d := 8) (n := 11) (m := 8) (c := 0) (by decide) (by decide) (by decide) (by decide))).seq
      (seg_mapT l fun q hq => h q (List.mem_cons_of_mem _ hq))).mono fun m m' ⟨m1, e, ⟨a1, a2⟩, b, r⟩ => ?_
    rw [ex_cmpI (by decide), ex_movz (by decide), ex_csel (by decide)] at e
    have hc : (m.next.setNZCV (subF (m.reg 17) (UInt64.ofNat p.1))).cond 0 = (m.reg 17 == UInt64.ofNat p.1) := cond_0 rfl
    have hc : ((m.next.setNZCV (subF (m.reg 17) (UInt64.ofNat p.1))).put 11 (UInt64.ofNat (p.2 * 2 ^ (16 * 0)))).cond 0 = (m.reg 17 == UInt64.ofNat p.1) := hc
    have q : ∀ r, r ∉ [8, 11] → m1.reg r = m.reg r := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [e]; simp [A.put, A.next, A.setNZCV, upd, hr]
    have q8 : m1.reg 8 = if m.reg 17 = UInt64.ofNat p.1 then UInt64.ofNat p.2 else m.reg 8 := by
      rw [e, hc]
      by_cases hh : m.reg 17 = UInt64.ofNat p.1
      · rw [if_pos hh, if_pos (by simpa using hh)]; simp [A.put, A.next, A.setNZCV, upd, A.rz]
      · rw [if_neg hh, if_neg (by simpa using hh)]; simp [A.put, A.next, A.setNZCV, upd, A.rz]
    refine ⟨⟨fun r hr => (a1 r hr).trans (q r hr), a2.trans (by rw [e]; rfl)⟩, b.trans (by rw [e]; rfl), ?_⟩
    rw [r, q8, q 17 (by decide)]; rfl

theorem sysMap_ok : ∀ p ∈ sysMap, p.1 < 4096 ∧ p.2 < 65536 := by decide

theorem seg_remap : Seg remapT (fun m m' => Fx [8, 11, 17] m m' ∧ m'.mem = m.mem ∧ m'.reg 8 = remap (m.reg 8)) := by
  refine (seg_cons (dec_orrReg (d := 17) (n := 31) (m := 8) (by decide) (by decide) (by decide)) (seg_mapT sysMap sysMap_ok)).mono fun m m' ⟨⟨a1, a2⟩, b, r⟩ => ?_
  rw [ex_mvR (by decide)] at a1 a2 b r
  refine ⟨⟨fun r hr => (a1 r fun h => hr ?_).trans ?_, a2⟩, b, r.trans ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega
  · have : r ≠ 17 := fun h => hr (by rw [h]; decide)
    simp [A.put, upd, this]
  · simp [A.put, upd, A.rz]; rfl

attribute [local irreducible] remap remapT saveT

theorem ex_strbSp {t off : Nat} (ht : t < 31) : exec (.strb t 31 off) m = m.st (writeN m.mem (m.sp + UInt64.ofNat off) (m.reg t) 1) := by
  simp only [exec, rz_of ht]; rfl

/-! ## Up to the `svc` -/

/-- The registers the words before the `svc` use. -/
def sysX : List Nat := [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17]

theorem seg_sysFront {k : SysK} (hk : sysOk k = true) : Seg (sysFrontT k) (fun m m' => 32 ≤ m.sp.toNat → Front sysX m m' ∧
    m'.reg 8 = remap (sarW (m.reg 0) 1) ∧ m'.reg 0 = sarW (m.reg 1) 1 ∧ m'.reg 1 = sarW (m.reg 2) 1 ∧ m'.reg 2 = sarW (m.reg 3) 1 ∧
    (k = .three → m'.reg 3 = 0 ∧ m'.reg 4 = 0 ∧ m'.reg 5 = 0) ∧
    (k = .six → m'.reg 3 = sarW (m.reg 19) 1 ∧ m'.reg 4 = sarW (m.reg 20) 1 ∧ m'.reg 5 = sarW (m.reg 21) 1)) := by
  cases k with
  | three =>
    refine (seg_save.seq ((seg_cons (dec_asr (d := 10) (n := 3) (k := 1) (by decide) (by decide) (by decide)) <|
      seg_cons (dec_asr (d := 9) (n := 2) (k := 1) (by decide) (by decide) (by decide)) <|
      seg_cons (dec_asr (d := 8) (n := 0) (k := 1) (by decide) (by decide) (by decide)) <|
      seg_cons (dec_asr (d := 0) (n := 1) (k := 1) (by decide) (by decide) (by decide)) <|
      seg_cons (dec_orrReg (d := 1) (n := 31) (m := 9) (by decide) (by decide) (by decide)) <|
      seg_cons (dec_orrReg (d := 2) (n := 31) (m := 10) (by decide) (by decide) (by decide)) <|
      seg_cons (dec_orrReg (d := 3) (n := 31) (m := 31) (by decide) (by decide) (by decide)) <|
      seg_cons (dec_orrReg (d := 4) (n := 31) (m := 31) (by decide) (by decide) (by decide)) <|
      seg_w (dec_orrReg (d := 5) (n := 31) (m := 31) (by decide) (by decide) (by decide))).seq (seg_remap.seq seg_nil))).mono
      fun m m' ⟨m1, h1, m2, e2, m3, ⟨a1, a2, a3⟩, e4⟩ hs => ?_
    subst e4
    have F := h1 hs
    have q : ∀ r, m1.reg r = m.reg r := fun r => F.regs r (by simp)
    rw [ex_asr (by decide), ex_asr (by decide), ex_asr (by decide), ex_asr (by decide), ex_mvR (by decide), ex_mvR (by decide), ex_mvR (by decide),
      ex_mvR (by decide), ex_mvR (by decide)] at e2
    have F2 : Fx [0, 1, 2, 3, 4, 5, 8, 9, 10] m1 m2 := ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [e2]; simp [A.put, upd, hr], by rw [e2]; simp only [A.put]⟩
    have M2 : m2.mem = m1.mem := by rw [e2]; simp only [A.put]
    have b : m2.reg 0 = sarW (m.reg 1) 1 ∧ m2.reg 1 = sarW (m.reg 2) 1 ∧ m2.reg 2 = sarW (m.reg 3) 1 ∧ m2.reg 3 = 0 ∧ m2.reg 4 = 0 ∧ m2.reg 5 = 0 ∧
        m2.reg 8 = sarW (m.reg 0) 1 := by
      rw [e2]; simp [A.put, upd, A.rz, q]
    have G2 : Front sysX m m2 := F.trans F2 M2 (fun _ h => nomatch h) (by decide)
    have G3 : Front sysX m m' := G2.trans a1 a2 (fun _ h => h) (by decide)
    refine ⟨G3, by rw [a3, b.2.2.2.2.2.2], ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩, fun h => nomatch h⟩
    · rw [a1.1 0 (by decide)]; exact b.1
    · rw [a1.1 1 (by decide)]; exact b.2.1
    · rw [a1.1 2 (by decide)]; exact b.2.2.1
    · rw [a1.1 3 (by decide)]; exact b.2.2.2.1
    · rw [a1.1 4 (by decide)]; exact b.2.2.2.2.1
    · rw [a1.1 5 (by decide)]; exact b.2.2.2.2.2.1
  | six =>
    refine (seg_save.seq ((seg_cons (dec_asr (d := 9) (n := 1) (k := 1) (by decide) (by decide) (by decide)) <|
      seg_cons (dec_asr (d := 10) (n := 2) (k := 1) (by decide) (by decide) (by decide)) <|
      seg_cons (dec_asr (d := 12) (n := 3) (k := 1) (by decide) (by decide) (by decide)) <|
      seg_cons (dec_asr (d := 13) (n := 19) (k := 1) (by decide) (by decide) (by decide)) <|
      seg_cons (dec_asr (d := 14) (n := 20) (k := 1) (by decide) (by decide) (by decide)) <|
      seg_cons (dec_asr (d := 15) (n := 21) (k := 1) (by decide) (by decide) (by decide)) <|
      seg_w (dec_asr (d := 8) (n := 0) (k := 1) (by decide) (by decide) (by decide))).seq (seg_remap.seq
      (seg_cons (dec_orrReg (d := 0) (n := 31) (m := 9) (by decide) (by decide) (by decide)) <|
      seg_cons (dec_orrReg (d := 1) (n := 31) (m := 10) (by decide) (by decide) (by decide)) <|
      seg_cons (dec_orrReg (d := 2) (n := 31) (m := 12) (by decide) (by decide) (by decide)) <|
      seg_cons (dec_orrReg (d := 3) (n := 31) (m := 13) (by decide) (by decide) (by decide)) <|
      seg_cons (dec_orrReg (d := 4) (n := 31) (m := 14) (by decide) (by decide) (by decide)) <|
      seg_w (dec_orrReg (d := 5) (n := 31) (m := 15) (by decide) (by decide) (by decide)))))).mono
      fun m m' ⟨m1, h1, m2, e2, m3, ⟨a1, a2, a3⟩, e4⟩ hs => ?_
    have F := h1 hs
    have q : ∀ r, m1.reg r = m.reg r := fun r => F.regs r (by simp)
    rw [ex_asr (by decide), ex_asr (by decide), ex_asr (by decide), ex_asr (by decide), ex_asr (by decide), ex_asr (by decide), ex_asr (by decide)] at e2
    rw [ex_mvR (by decide), ex_mvR (by decide), ex_mvR (by decide), ex_mvR (by decide), ex_mvR (by decide), ex_mvR (by decide)] at e4
    have F2 : Fx [8, 9, 10, 12, 13, 14, 15] m1 m2 := ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [e2]; simp [A.put, upd, hr], by rw [e2]; simp only [A.put]⟩
    have F4 : Fx [0, 1, 2, 3, 4, 5] m3 m' := ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [e4]; simp [A.put, upd, hr], by rw [e4]; simp only [A.put]⟩
    have M2 : m2.mem = m1.mem := by rw [e2]; simp only [A.put]
    have M4 : m'.mem = m3.mem := by rw [e4]; simp only [A.put]
    have b : m2.reg 9 = sarW (m.reg 1) 1 ∧ m2.reg 10 = sarW (m.reg 2) 1 ∧ m2.reg 12 = sarW (m.reg 3) 1 ∧ m2.reg 13 = sarW (m.reg 19) 1 ∧
        m2.reg 14 = sarW (m.reg 20) 1 ∧ m2.reg 15 = sarW (m.reg 21) 1 ∧ m2.reg 8 = sarW (m.reg 0) 1 := by
      rw [e2]; simp [A.put, upd, A.rz, q]
    have d : m'.reg 0 = m3.reg 9 ∧ m'.reg 1 = m3.reg 10 ∧ m'.reg 2 = m3.reg 12 ∧ m'.reg 3 = m3.reg 13 ∧ m'.reg 4 = m3.reg 14 ∧ m'.reg 5 = m3.reg 15 := by
      rw [e4]; simp [A.put, upd, A.rz]
    have G2 : Front sysX m m2 := F.trans F2 M2 (fun _ h => nomatch h) (by decide)
    have G3 : Front sysX m m3 := G2.trans a1 a2 (fun _ h => h) (by decide)
    have G4 : Front sysX m m' := G3.trans F4 M4 (fun _ h => h) (by decide)
    refine ⟨G4,
      by rw [F4.1 8 (by decide), a3, b.2.2.2.2.2.2], ?_, ?_, ?_, (fun h => nomatch h), fun _ => ⟨?_, ?_, ?_⟩⟩
    · rw [d.1, a1.1 9 (by decide)]; exact b.1
    · rw [d.2.1, a1.1 10 (by decide)]; exact b.2.1
    · rw [d.2.2.1, a1.1 12 (by decide)]; exact b.2.2.1
    · rw [d.2.2.2.1, a1.1 13 (by decide)]; exact b.2.2.2.1
    · rw [d.2.2.2.2.1, a1.1 14 (by decide)]; exact b.2.2.2.2.1
    · rw [d.2.2.2.2.2, a1.1 15 (by decide)]; exact b.2.2.2.2.2.1
  | mapS => cases hk
  | raw => cases hk

theorem seg_serialFront : Seg serialFrontT (fun m m' => 32 ≤ m.sp.toNat → Front [0, 1, 2, 4, 5, 8, 16] m m' ∧
    m'.reg 8 = 64 ∧ m'.reg 0 = 1 ∧ m'.reg 2 = 1 ∧ m'.mem (m'.reg 1).toNat = (sarW (m.reg 0) 1).toUInt8) := by
  refine (seg_save.seq (seg_cons (dec_asr (d := 16) (n := 0) (k := 1) (by decide) (by decide) (by decide)) <|
    seg_cons (i := .strb 16 31 24) (by decide) <|
    seg_cons (dec_movz (d := 0) (i := 1) (hw := 0) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_addImm (d := 1) (n := 31) (i := 24) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_movz (d := 2) (i := 1) (hw := 0) (by decide) (by decide) (by decide)) <|
    seg_w (dec_movz (d := 8) (i := 64) (hw := 0) (by decide) (by decide) (by decide)))).mono fun m m' ⟨m1, h1, e⟩ hs => ?_
  have F := h1 hs
  have q : ∀ r, m1.reg r = m.reg r := fun r => F.regs r (by simp)
  rw [ex_asr (by decide), ex_strbSp (by decide), ex_movz (by decide), ex_fromSp (by decide), ex_movz (by decide), ex_movz (by decide)] at e
  have n0 := sp32 hs
  have hl := m.sp.toNat_lt
  have a24 : (m.sp - 32 + UInt64.ofNat 24).toNat = m.sp.toNat - 8 := by rw [off_nat (by omega)]; omega
  have hm : m'.mem = writeN m1.mem (m.sp - 32 + UInt64.ofNat 24) (sarW (m.reg 0) 1) 1 := by
    rw [e]; simp only [A.put, A.st, upd, if_true]; rw [F.sp, show m1.rz 0 = m.reg 0 from q 0]
  have hsp : m'.sp = m.sp - 32 := by rw [e]; exact F.sp
  have r1 : m'.reg 1 = m.sp - 32 + UInt64.ofNat 24 := by rw [e]; simp only [A.put, A.st, upd, if_true, Nat.reduceEqDiff, if_false]; rw [F.sp]
  have out : ∀ x : Nat, x < 2 ^ 64 → x ≠ m.sp.toNat - 8 → m'.mem x = m1.mem x := fun x hx h => by
    rw [hm]; unfold writeN; rw [if_neg]
    rintro ⟨h1, -⟩
    rw [toNat_sub, UInt64.toNat_ofNat', a24] at h1; omega
  have rd : ∀ a : UInt64, a.toNat + 16 ≤ m.sp.toNat → read64 m'.mem a = read64 m1.mem a := fun a ha =>
    rd_congr (by omega) fun x x1 x2 => out x (by omega) (by omega)
  have a8 : (m.sp - 32 + 8).toNat = m.sp.toNat - 24 := by rw [toNat_add, n0]; simp only [UInt64.reduceToNat]; omega
  have a16 : (m.sp - 32 + 16).toNat = m.sp.toNat - 16 := by rw [toNat_add, n0]; simp only [UInt64.reduceToNat]; omega
  refine ⟨⟨fun r hr => ?_, hsp, fun x hx => ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [e]; simp [A.put, A.st, upd, hr, q]
  · by_cases h : x < 2 ^ 64
    · rw [out x h (by omega)]; exact F.mem x hx
    · rw [hm]; unfold writeN; rw [if_neg (fun h' => h h'.2)]; exact F.mem x hx
  · rw [rd _ (by omega)]; exact F.x4
  · rw [rd _ (by omega)]; exact F.x5
  · rw [rd _ (by omega)]; exact F.x8
  · rw [e]; simp [A.put, upd]
  · rw [e]; simp [A.put, upd]
  · rw [e]; simp [A.put, upd]
  · rw [hm, r1]; unfold writeN
    rw [if_pos ⟨by rw [UInt64.ofNat_toNat]; simp, UInt64.toNat_lt _⟩, UInt64.ofNat_toNat]; simp

theorem seg_exitFront : Seg exitFrontT (fun m m' => 32 ≤ m.sp.toNat → Front [0, 4, 5, 8] m m' ∧ m'.reg 8 = 94 ∧ m'.reg 0 = sarW (m.reg 0) 1) := by
  refine (seg_save.seq (seg_cons (dec_asr (d := 0) (n := 0) (k := 1) (by decide) (by decide) (by decide)) <|
    seg_w (dec_movz (d := 8) (i := 94) (hw := 0) (by decide) (by decide) (by decide)))).mono fun m m' ⟨m1, h1, e⟩ hs => ?_
  have F := h1 hs
  have q : ∀ r, m1.reg r = m.reg r := fun r => F.regs r (by simp)
  rw [ex_asr (by decide), ex_movz (by decide)] at e
  refine ⟨F.trans (Y := [0, 8]) ⟨fun r hr => ?_, by rw [e]; rfl⟩ (by rw [e]; rfl) (fun _ h => nomatch h) (by decide), by rw [e]; simp [A.put, upd], by rw [e]; simp [A.put, upd, A.rz, q]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  rw [e]; simp [A.put, upd, hr]

/-! ## Back -/

/-- What the kernel may write: bytes of the program. -/
def WrOk (O : UInt64 → Prop) (a : Ans) : Prop := ∀ x, a.wr x ≠ none → ∃ y, O y ∧ y.toNat = x

omit [Loc] in
theorem WrOk.out {O : UInt64 → Prop} {a : Ans} (h : WrOk O a) {M : Nat → UInt8} {x : UInt64} (hx : ¬ O x) : a.put M x.toNat = M x.toNat := by
  unfold Ans.put
  cases hw : a.wr x.toNat with
  | none => rfl
  | some b =>
    obtain ⟨y, hy, e⟩ := h x.toNat (by rw [hw]; exact nofun)
    exact absurd (UInt64.toNat_inj.mp e ▸ hy) hx

/-- From the machine back from the `svc`, `m2`, the pops give the activation again.  `m1`: the machine at the `svc`; `m3`: before the pops. -/
theorem sys_back {X : List Nat} {m1 m3 : A} {a : Ans} {s' : S} {K' : Nat → Bool} (hA : ARep c K B m) (hz : c.lo + 32 ≤ m.sp.toNat) (hF : Front X m m1)
    (hX : ∀ r ∈ X, r ≠ 18 ∧ r < 27) (hw : WrOk c.O a) (h3 : ∀ r, r ≠ 0 → m3.reg r = m1.reg r) (s3 : m3.sp = m1.sp) (mm3 : m3.mem = a.put m1.mem)
    (e' : m'.reg = upd (upd (upd m3.reg 8 (read64 m3.mem (m3.sp + 16))) 4 (read64 m3.mem m3.sp)) 5 (read64 m3.mem (m3.sp + 8)) ∧ m'.sp = m3.sp + 32 ∧ m'.mem = m3.mem)
    (f1 : s'.cc = none) (f2 : s'.v = none) (hm : s'.mem = a.put B.s.mem)
    (hv0 : ∀ v, v = 0 ∨ v = 16 → K' v = false → m3.reg 0 = s'.reg v)
    (hv : ∀ v, okReg v → v ≠ 0 → v ≠ 16 → K' v = false → K v = false ∧ s'.reg v = B.s.reg v ∧ ∀ p, phys v = some p → p ∉ X ∨ p = 4 ∨ p = 5 ∨ p = 8) :
    ARep c K' { B with s := s' } m' := by
  obtain ⟨e1, e2, e3⟩ := e'
  have g3 := hA.geo; have g1 := hA.fp; have g2 := hA.top; have g4 := hA.env.hi; have g5 := Loc.lo
  have n0 := sp32 (m := m) (by omega)
  have a8 : (m.sp - 32 + 8).toNat = m.sp.toNat - 24 := by rw [toNat_add, n0]; simp only [UInt64.reduceToNat]; omega
  have a16 : (m.sp - 32 + 16).toNat = m.sp.toNat - 16 := by rw [toNat_add, n0]; simp only [UInt64.reduceToNat]; omega
  have stay : ∀ x : UInt64, ¬ c.O x → m'.mem x.toNat = m1.mem x.toNat := fun x hx => by rw [e3, mm3]; exact hw.out hx
  have rd : ∀ y : UInt64, c.lo ≤ y.toNat → y.toNat + 8 ≤ c.hi → read64 m3.mem y = read64 m1.mem y := fun y y1 y2 =>
    rd_congr (by omega) fun x x1 x2 => by
      have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
      have := stay (UInt64.ofNat x) fun h => by have := h.1; omega
      rwa [e, e3] at this
  have sp3 : m3.sp = m.sp - 32 := s3.trans hF.sp
  rw [sp3] at e1 e2
  rw [rd _ (by omega) (by omega), rd _ (by omega) (by omega), rd _ (by omega) (by omega), hF.x4, hF.x5, hF.x8] at e1
  have sp' : m'.sp = m.sp := by rw [e2]; exact UInt64.sub_add_cancel _ _
  have rg : ∀ r, r ≠ 0 → (r ∉ X ∨ r = 4 ∨ r = 5 ∨ r = 8) → m'.reg r = m.reg r := fun r h0 h => by
    rw [e1]; simp only [upd]
    by_cases h5 : r = 5
    · rw [if_pos h5, h5]
    by_cases h4 : r = 4
    · rw [if_neg h5, if_pos h4, h4]
    by_cases h8 : r = 8
    · rw [if_neg h5, if_neg h4, if_pos h8, h8]
    rw [if_neg h5, if_neg h4, if_neg h8, h3 r h0]; exact hF.regs r (h.resolve_right (by omega))
  have r0 : m'.reg 0 = m3.reg 0 := by rw [e1]; simp [upd]
  have hi' : ∀ x : UInt64, m.sp.toNat ≤ x.toNat → x.toNat < c.hi → m'.mem x.toNat = m.mem x.toNat := fun x x1 x2 => by
    rw [stay x fun h => by have := h.1; omega]; exact hF.mem _ (.inr x1)
  have sys : ∀ x : UInt64, c.T x → m'.mem x.toNat = m.mem x.toNat := fun x hx => by
    rw [stay x fun h => h.2 hx]; exact hF.mem _ (by have := hA.env.apart x hx; omega)
  have r29 : m'.reg 29 = m.reg 29 := rg 29 (by decide) (.inl fun h => absurd (hX 29 h).2 (by decide))
  refine hA.finish (fun v hv1 hk => ?_) (flagsOk_none _ f1 f2)
    (fun r hr => rg r (by omega) (.inl fun h => by have := hX r h; omega)) sp' (fun x hx => ?_) (fun x x1 x2 _ => hi' x x1 x2) (fun x hx => sys x (hA.env.fixT hx))
  · by_cases h0 : v = 0 ∨ v = 16
    · have hp : phys v = some 0 := by rcases h0 with rfl | rfl <;> rfl
      unfold vget; rw [hp]; exact r0.trans (hv0 v h0 hk)
    · obtain ⟨k1, k2, k3⟩ := hv v hv1 (fun h => h0 (.inl h)) (fun h => h0 (.inr h)) hk
      rw [k2, ← hA.regs v hv1 k1]
      unfold vget
      cases hp : phys v with
      | some p => exact rg p (by have := phys_cases hp; omega) (k3 p hp)
      | none =>
        have hv' := phys_none hv1 hp
        have := vslot_nat hA.big hv'
        simp only
        rw [vslot_eq r29]
        refine rd_congr (by omega) fun x x1 x2 => ?_
        have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
        have := hi' (UInt64.ofNat x) (by omega) (by omega)
        rwa [e] at this
  · rw [e3, mm3, hm]; unfold Ans.put; rw [hF.mem _ (by have := hx.1; omega), hA.heap x hx]

/-! ## The traps -/

theorem HasAt.split {i j : Nat} {t w : List UInt32} (h : HasAt code i (t ++ w) j) (hb : base + 4 * j < 2 ^ 64) :
    t <+: code.drop i ∧ w <+: code.drop (i + t.length) ∧ j = i + t.length + w.length ∧ base + 4 * (i + t.length) < 2 ^ 64 := by
  obtain ⟨rfl, h⟩ := h
  rw [List.length_append] at hb ⊢
  exact ⟨(List.prefix_append _ _).trans h, prefix_right h, by omega, by omega⟩

/-- The representation says nothing of the log. -/
theorem ARep.log (h : ARep c K B m) (w : List Ev) : ARep c K { B with w := w } m :=
  ⟨h.env, h.regs, h.flags, h.r18, h.r28, h.fp, h.geo, h.low, h.top, h.heap, h.cfg, h.stk, h.slots, h.save, h.up, h.args, h.cenv, h.win, h.park⟩

theorem dbl (x : UInt64) : x <<< (1 : Nat).toUInt64 = x + x := by
  apply UInt64.toNat_inj.mp
  rw [shl_n _ _ (by decide), toNat_add]; omega

/-- The call the machine makes is the program's. -/
theorem kcall_eq {k : SysK} (hA : ARep c K B m) (hk : sysOk k = true) (hu : ∀ v, v < k.nargs → K v = false) {m1 : A}
    (r8 : m1.reg 8 = remap (sarW (m.reg 0) 1)) (r0 : m1.reg 0 = sarW (m.reg 1) 1) (r1 : m1.reg 1 = sarW (m.reg 2) 1) (r2 : m1.reg 2 = sarW (m.reg 3) 1)
    (h3 : k = .three → m1.reg 3 = 0 ∧ m1.reg 4 = 0 ∧ m1.reg 5 = 0)
    (h6 : k = .six → m1.reg 3 = sarW (m.reg 19) 1 ∧ m1.reg 4 = sarW (m.reg 20) 1 ∧ m1.reg 5 = sarW (m.reg 21) 1) :
    m1.kcall = { k.call B.s.reg with nr := remap (k.call B.s.reg).nr } := by
  have a : ∀ v p, phys v = some p → v < k.nargs → m.reg p = B.s.reg v := fun v p hp hv => by
    have := hA.regs v (by unfold okReg; have := phys_cases hp; omega) (hu v hv)
    rw [← this]; unfold vget; rw [hp]
  cases k with
  | three =>
    obtain ⟨b1, b2, b3⟩ := h3 rfl
    unfold A.kcall
    rw [r8, r0, r1, r2, b1, b2, b3, a 0 0 rfl (by decide), a 1 1 rfl (by decide), a 2 2 rfl (by decide), a 3 3 rfl (by decide)]; rfl
  | six =>
    obtain ⟨b1, b2, b3⟩ := h6 rfl
    unfold A.kcall
    rw [r8, r0, r1, r2, b1, b2, b3, a 0 0 rfl (by decide), a 1 1 rfl (by decide), a 2 2 rfl (by decide), a 3 3 rfl (by decide), a 4 19 rfl (by decide),
      a 5 20 rfl (by decide), a 6 21 rfl (by decide)]; rfl
  | mapS => cases hk
  | raw => cases hk

/-- The bytes of the program at the `svc`. -/
theorem Front.heap {X : List Nat} {m1 : A} (hF : Front X m m1) (hA : ARep c K B m) (hz : c.lo + 32 ≤ m.sp.toNat) (x : UInt64) (hx : c.O x) :
    m1.mem x.toNat = B.s.mem x.toNat := by
  have g3 := hA.geo; have g1 := hA.fp; have g2 := hA.top
  rw [hF.mem _ (by have := hx.1; omega)]; exact hA.heap x hx

theorem sys_ok {k : SysK} {i j : Nat} {l : List KEv} (hA : ARep c K B m) (hz : c.lo + 32 ≤ m.sp.toNat) (hk : sysOk k = true) (hu : ∀ v, v < k.nargs → K v = false)
    (hn : nrOkA (remap (k.call B.s.reg).nr) = true) (hw : WrOk c.O (c.kern B.w.length)) (hlog : LogOkA c.O B.w l)
    (hI : HasAt code i (sysT k) j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    GoesK c.kern code base m l (fun m' l' => m'.pc.toNat = base + 4 * j ∧ ARep c (kSys K) (sysdA B k (c.kern B.w.length)) m' ∧
      LogOkA c.O (sysdA B k (c.kern B.w.length)).w l') := by
  obtain ⟨p0, p1, hj, hb1⟩ := hI.split hb
  refine ((seg_sysFront hk).reach hp hb1 p0).goesK fun m1 hp1 h => ?_
  obtain ⟨F, r8, r0, r1, r2, h3, h6⟩ := h (by omega)
  have hc := kcall_eq hA hk hu r8 r0 r1 r2 h3 h6
  refine (svc_goes hp1 p1 (by have := congrArg KCall.nr hc; rw [show m1.reg 8 = _ from this]; exact hn)).bind fun m2 l2 ⟨e2, el⟩ => ?_
  have p2 := prefix_right (t := [wSvc]) p1
  have hl : (wSvc :: (eLsl 0 0 1 :: restT)).length = 4 := rfl
  rw [hl] at hj
  refine (((seg_w (dec_lsl (d := 0) (n := 0) (k := 1) (by decide) (by decide) (by decide) (by decide))).seq seg_rest).reach (i := i + (sysFrontT k).length + 1) (by
      rw [e2]; exact pc_next hp1 (by omega)) (by show base + 4 * (_ + 3) < _; omega) p2).goesK fun m4 hp4 ⟨m3, e3, h4⟩ => .here ?_
  rw [ex_lsl (by decide), hlog.length] at *
  refine ⟨by rw [hp4]; show base + 4 * (_ + 3) = _; omega, ?_, ?_⟩
  · refine ARep.log ((sys_back (s' := (sysdA B k (c.kern B.w.length)).s) hA hz F (X := sysX) (by decide) hw (a := c.kern B.w.length) (m3 := m3) (fun r hr => ?_) ?_ ?_ h4 rfl rfl rfl (fun v hv _ => ?_) (fun v hv v0 v16 hk' => ?_)).fpv _) _
    · rw [e3, e2]; simp [A.put, A.sysret, upd, hr]
    · rw [e3, e2]; rfl
    · rw [e3, e2]; rfl
    · rw [e3, e2]; show (c.kern B.w.length).ret <<< (1 : Nat).toUInt64 = (if v = 0 ∨ v = 16 then _ else _)
      rw [if_pos hv]; exact dbl _
    · unfold kSys at hk'
      rw [if_neg (by omega)] at hk'
      split at hk'
      · cases hk'
      · refine ⟨hk', by show (if v = 0 ∨ v = 16 then _ else _) = _; rw [if_neg (by omega)], fun p hp => ?_⟩
        have := phys_cases hp
        simp only [sysX, List.mem_cons, List.not_mem_nil, or_false]; omega
  · rw [el]; exact ⟨.inl ⟨congrArg KCall.nr hc, fun i _ => by show argOf m1.kcall i = _; rw [hc]; unfold argOf; split <;> rfl, fun x hx => F.heap hA hz x hx⟩, hlog⟩

theorem sysX_ok {k : SysK} {i j : Nat} (hA : ARep c K B m) (hz : c.lo + 32 ≤ m.sp.toNat) (hk : sysOk k = true) (hu : ∀ v, v < k.nargs → K v = false)
    (hn : remap (k.call B.s.reg).nr = 94) (hI : HasAt code i (sysT k) j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    Goes code base m (fun m' => (m'.reg 8 = 94 ∧ m'.reg 0 = (k.call B.s.reg).a1 ∧ ∀ x : UInt64, c.O x → m'.mem x.toNat = B.s.mem x.toNat) ∧
      fetch code base m'.pc.toNat = some wSvc) := by
  obtain ⟨p0, p1, hj, hb1⟩ := hI.split hb
  refine ((seg_sysFront hk).reach hp hb1 p0).goes fun m1 hp1 h => ?_
  obtain ⟨F, r8, r0, r1, r2, h3, h6⟩ := h (by omega)
  have hc := kcall_eq hA hk hu r8 r0 r1 r2 h3 h6
  exact ⟨0, m1, rfl, ⟨(show m1.reg 8 = _ from congrArg KCall.nr hc).trans hn, congrArg KCall.a1 hc, fun x hx => F.heap hA hz x hx⟩, fetch_at hp1 p1⟩

theorem exit_ok {i j : Nat} (hA : ARep c K B m) (hz : c.lo + 32 ≤ m.sp.toNat) (h0 : K 0 = false)
    (hI : HasAt code i exitT j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    Goes code base m (fun m' => (m'.reg 8 = 94 ∧ m'.reg 0 = sarW (B.s.reg 0) 1 ∧ ∀ x : UInt64, c.O x → m'.mem x.toNat = B.s.mem x.toNat) ∧
      fetch code base m'.pc.toNat = some wSvc) := by
  obtain ⟨p0, p1, hj, hb1⟩ := hI.split hb
  refine (seg_exitFront.reach hp hb1 p0).goes fun m1 hp1 h => ?_
  obtain ⟨F, r8, r0⟩ := h (by omega)
  have e : m.reg 0 = B.s.reg 0 := hA.regs 0 (by decide) h0
  exact ⟨0, m1, rfl, ⟨r8, by rw [r0, e], fun x hx => F.heap hA hz x hx⟩, fetch_at hp1 p1⟩

theorem serial_ok {i j : Nat} {l : List KEv} (hA : ARep c K B m) (hz : c.lo + 32 ≤ m.sp.toNat) (h0 : K 0 = false)
    (hw : ∀ x, (c.kern B.w.length).wr x = none) (hlog : LogOkA c.O B.w l)
    (hI : HasAt code i serialT j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    GoesK c.kern code base m l (fun m' l' => m'.pc.toNat = base + 4 * j ∧
      ARep c (kOut K) { B with s := B.s.clobber, w := .out (sarW (B.s.reg 0) 1).toUInt8 :: B.w, fp := fun _ => none } m' ∧
      LogOkA c.O (.out (sarW (B.s.reg 0) 1).toUInt8 :: B.w) l') := by
  obtain ⟨p0, p1, hj, hb1⟩ := hI.split hb
  refine (seg_serialFront.reach hp hb1 p0).goesK fun m1 hp1 h => ?_
  obtain ⟨F, r8, r0, r2, hbyte⟩ := h (by omega)
  have e : m.reg 0 = B.s.reg 0 := hA.regs 0 (by decide) h0
  refine (svc_goes hp1 p1 (by rw [r8]; rfl)).bind fun m2 l2 ⟨e2, el⟩ => ?_
  have p2 := prefix_right (t := [wSvc]) p1
  have hl : (wSvc :: restT).length = 3 := rfl
  rw [hl] at hj
  refine (seg_rest.reach (i := i + serialFrontT.length + 1) (by rw [e2]; exact pc_next hp1 (by omega)) (by show base + 4 * (_ + 2) < _; omega) p2).goesK
    fun m4 hp4 h4 => .here ?_
  rw [hlog.length] at e2
  have hput : ∀ M, (c.kern B.w.length).put M = M := fun M => by funext x; unfold Ans.put; rw [hw]; rfl
  refine ⟨by rw [hp4]; show base + 4 * (_ + 2) = _; omega, ?_, ?_⟩
  · refine ARep.log ((sys_back (s' := B.s.clobber) hA hz F (by decide) (a := c.kern B.w.length) (fun x hx => absurd (hw x) hx) (m3 := m2) (fun r hr => ?_) ?_ ?_ h4 rfl rfl
      (hput _).symm (fun v hv hk => ?_) (fun v hv v0 v16 hk' => ?_)).fpv _) _
    · rw [e2]; simp [A.sysret, upd, hr]
    · rw [e2]; rfl
    · rw [e2]; rfl
    · unfold kOut at hk; rcases hv with rfl | rfl <;> simp at hk
    · simp only [kOut, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hk'
      refine ⟨hk'.1.1.1.1, rfl, fun p hp => ?_⟩
      have := phys_cases hp
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · rw [el]; exact ⟨⟨r8, r0, r2, by rw [← e]; exact hbyte⟩, hlog⟩

end A64proof
