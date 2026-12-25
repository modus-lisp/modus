import Mvmproof.Proofs.Ghash
import Mvmproof.Proofs.BlkRep
import Mvmproof.Proofs.Ask

/-! # A crypto kernel from the program's state to the program's state -/
namespace Mvmproof
variable [Gca]

theorem COp.ok.uses {o : COp} (h : o.ok) : ∀ u ∈ [o.s, o.i, o.v, o.n], okReg u := by
  obtain ⟨_, h1, h2, h3, h4⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨h1, h2, h3, h4⟩

/-! ## What the spec reads -/

section
variable {N N' : Nat → UInt8} {O : UInt64 → Prop}

theorem InO.sub {O : UInt64 → Prop} {a : UInt64} {n : Nat} (h : InO O a n) {k w : Nat} (hk : k + w ≤ n) : InO O (a + UInt64.ofNat k) w := fun i hi => by
  have := h (k + i) (by omega)
  rwa [show (k + i).toUInt64 = UInt64.ofNat (k + i) from rfl, ← ofNat_addN] at this

theorem AgreeOn.r128 (h : AgreeOn O N N') {a : UInt64} (hs : InO O a 16) : read128 N a = read128 N' a :=
  read128_congr fun i hi => h _ (hs i hi)

theorem ctrByte_congr (h : AgreeOn O N N') {k : UInt64} {R : Nat} (h2 : 2 ≤ R) (hs : InO O k (16 * (R + 2))) (i : Nat) : ctrByte N k R i = ctrByte N' k R i := by
  unfold ctrByte aesBlock
  have e0 : read128 N k = read128 N' k := h.r128 fun i hi => hs i (by omega)
  have e1 : read128 N (k + 16) = read128 N' (k + 16) := h.r128 (hs.sub (k := 16) (w := 16) (by omega))
  dsimp only
  rw [e0, e1]
  refine congrArg (fun x => XV.b x _) (aesFrom_congr fun j hj => ?_)
  have := h _ (hs (32 + j) (by omega))
  rwa [show (32 + j).toUInt64 = UInt64.ofNat (32 + j) from rfl, ← ofNat_addN, show k + UInt64.ofNat 32 = k + 16 + 16 by rw [UInt64.add_assoc]; rfl] at this

theorem ghashN_congr (h : AgreeOn O N N') {hk : Nat} : ∀ {n : Nat} {p : UInt64} {y : Nat}, InO O p (16 * n) → ghashN N hk p n y = ghashN N' hk p n y
  | 0, _, _, _ => rfl
  | n + 1, p, y, hs => by
    unfold ghashN
    rw [h.r128 fun i hi => hs i (by omega)]
    exact ghashN_congr h (hs.sub (k := 16) (w := 16 * n) (by omega))

/-- Its fields depend on its operands alone. -/
theorem COp.congr {o : COp} {r r' : Nat → UInt64} (h : ∀ v ∈ o.uses, r v = r' v) :
    o.cnt r = o.cnt r' ∧ r o.s = r' o.s ∧ r o.i = r' o.i ∧ r o.v = r' o.v :=
  ⟨by unfold COp.cnt; rw [h o.n (by simp [COp.uses])], h _ (by simp [COp.uses]), h _ (by simp [COp.uses]), h _ (by simp [COp.uses])⟩
end

theorem write128_ctr (M : Nat → UInt8) (a : UInt64) (h : a.toNat + 16 < 2 ^ 64) (w : XV) :
    write128 M a w = ctrM M a a (fun i => M (a + UInt64.ofNat i).toNat ^^^ w.b i) 16 := by
  have := ctrM_block (M := M) (op := a) (ip := a) (kb := fun i => M (a + UInt64.ofNat i).toNat ^^^ w.b i) (k := 0) (v := w) (by omega) fun i _ => by
    rw [Nat.zero_add, ← UInt8.xor_assoc, UInt8.xor_self, UInt8.zero_xor]
  rwa [ctrM_zero, show a + UInt64.ofNat 0 = a from UInt64.add_zero _] at this

section
variable {κ : Nat → Ans} {c : Ctx} {K : Nat → Bool} {A : Act} {m m' : X} {l : List KEv} {code : List UInt8} {base a b : Nat}

theorem ARep.spanN (h : ARep c K A m) {n : Nat} (hz : c.room m (8 * n)) {a : UInt64} {w : Nat} (ht : a.toNat + w < 2 ^ 64) (hO : InO c.O a w) : Span (m.reg 4) n a w :=
  ⟨ht, fun x h1 h2 => by
    have e : (a + (x - a.toNat).toUInt64).toNat = a.toNat + (x - a.toNat) := add_nat (by omega)
    have o := (hO (x - a.toNat) (by omega)).1
    rw [e, Nat.add_sub_cancel' h1] at o
    have := h.geo; have := h.top; unfold Env.room at hz; unfold Off; omega⟩

/-- More of the stack than was used. -/
theorem SAt.cap {sp : UInt64} {M : Nat → UInt8} {n n' : Nat} {x : SL} (h : SAt sp M n x m) (hn : n ≤ n') : SAt sp M n' x m :=
  ⟨h.regs, h.rsp, h.words, Nat.le_trans h.len hn, fun a ha => h.oth a (by omega)⟩
/-- From here on. -/
theorem SAt.now {sp : UInt64} {M : Nat → UInt8} {n n' : Nat} {R : Nat → UInt64} {st : List UInt64} (h : SAt sp M n (R, st) m) (hn : st.length ≤ n') : SAt sp m.mem n' (R, st) m :=
  ⟨h.regs, h.rsp, h.words, hn, fun _ _ => rfl⟩

/-- What a kernel's way in leaves in RSI, RAX, RDX and RCX, and saved. -/
structure COp.In (o : COp) (r : Nat → UInt64) (R : Nat → UInt64) : Prop where
  s : R 6 = r o.s
  i : R 0 = r o.i
  v : R 2 = r o.v
  n : R 1 = r o.n

/-- The bytes a kernel writes, on the machine's memory. -/
theorem COp.put_ctr {o : COp} {r : Nat → UInt64} {M N : Nat → UInt8} {ip : UInt64} {kb : Nat → UInt8}
    (hv : ∀ i, i < (o.wr r).2 → M (ip + UInt64.ofNat i).toNat ^^^ kb i = o.val r N i) (x : Nat) :
    ctrM M (o.wr r).1 ip kb (o.wr r).2 x = (o.out r N x).getD (M x) := by
  unfold ctrM COp.out
  dsimp only
  split
  · rename_i h; have := hv _ h.1; rw [UInt64.ofNat_toNat] at this; exact this
  · rfl

set_option maxRecDepth 8000 in
/-- The kernel itself: from `emitC`'s way in to its way out. -/
theorem kernel_ok {o : COp} (hA : ARep c K A m) (hz : c.room m 272) (hu : ∀ v ∈ o.uses, K v = false) (hf : o.fine A.s.reg A.s.mem)
    (hw : InO c.O (o.wr A.s.reg).1 (o.wr A.s.reg).2) (hr1 : InO c.O (o.rdS A.s.reg).1 (o.rdS A.s.reg).2) (hr2 : InO c.O (o.rdI A.s.reg).1 (o.rdI A.s.reg).2)
    {rest : List UInt8} (hb : base ≤ a) (hd : code.drop (a - base) = (if o.gh then ghashT else aesCtrT) ++ rest) {st : List UInt64} (hst : st.length ≤ 12)
    {R : Nat → UInt64} (hR : o.In A.s.reg R) {m1 : X} (hm : m1.rip = a) (hx : Same m m1) (h1 : SAt (m.reg 4) m.mem 34 (R, st) m1) :
    ReachesK κ code base (fun m' l' => m'.rip = a + (if o.gh then ghashT else aesCtrT).length ∧ Same m m' ∧ l' = l ∧
      ∃ M' R', SAt (m.reg 4) M' 34 (R', st) m' ∧ (∀ x, M' x = (o.out A.s.reg A.s.mem x).getD (m.mem x)) ∧ R' 0 = 0 ∧
        ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 6 → p ≠ 8 → p ≠ 9 → p ≠ 10 → p ≠ 11 → R' p = R p) m1 l := by
  have hh : AgreeOn c.O m.mem A.s.mem := fun y hy => hA.heap y hy.1 hy.2
  have hsp : 8 * 34 ≤ (m.reg 4).toNat := by unfold Env.room at hz; omega
  obtain ⟨gh, d, s, i, v, n⟩ := o
  obtain ⟨R6, R0, R2, R1⟩ := hR
  dsimp only at R6 R0 R2 R1
  cases gh with
  | false =>
    obtain ⟨f1, f2, f3, r2, dj, up⟩ := hf
    simp only [COp.wr, COp.rdS, COp.rdI, COp.len, COp.rounds, COp.cnt, Bool.false_eq_true, ↓reduceIte] at f1 f2 f3 r2 dj up hw hr1 hr2 hd ⊢
    have h15 : (sarW (A.s.reg n) 1 &&& 15).toNat < 16 := by
      rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    refine aes_h hd hb hsp (by omega) hm h1 ?_ fun m' R' g1 g2 g3 g4 g5 g6 => .done ⟨g1, ⟨(congrArg Bases.fs g2).trans hx.1, g3.trans hx.2.1, (congrArg Bases.gs g2).trans hx.2.2⟩, rfl, _, R', g4, fun x => ?_, g5, g6⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [aesP, R6, R0, R2, R1]
      · exact hA.spanN hz f2 hr1
      · exact hA.spanN hz f3 hr2
      · exact hA.spanN hz f1 hw
      · exact r2
      · exact h15
      · exact dj
      · exact up
    · rw [R6, R0, R2, R1]
      refine COp.put_ctr (o := ⟨false, d, s, i, v, n⟩) (r := A.s.reg) (N := A.s.mem) (fun j hj => ?_) x
      show _ = A.s.mem _ ^^^ ctrByte A.s.mem _ _ _
      rw [ctrByte_congr hh r2 hr1]
      exact congrArg (· ^^^ _) (hh _ (hr2 j hj))
  | true =>
    obtain ⟨f1, f2, f3, h16, hmask⟩ := hf
    simp only [COp.wr, COp.rdS, COp.rdI, COp.len, COp.cnt, ↓reduceIte] at f1 f2 f3 h16 hmask hw hr1 hr2 hd ⊢
    have e16 : 16 * ((sarW (A.s.reg n) 1).toNat / 16) = (sarW (A.s.reg n) 1).toNat := by omega
    refine gh_h hd hb hsp (by omega) hm h1 (by rw [R1]; exact h16) ?_ fun m' R' w g1 g2 g3 g4 g5 g6 g7 =>
      .done ⟨g1, ⟨(congrArg Bases.fs g2).trans hx.1, g3.trans hx.2.1, (congrArg Bases.gs g2).trans hx.2.2⟩, rfl, _, R', g4, fun x => ?_, g6, fun p p0 p1 _ p6 _ _ _ _ => g7 p p0 p1 p6⟩
    · refine ⟨?_, ?_, ?_⟩ <;> simp only [ghP, R6, R0, R1]
      · exact hA.spanN hz f2 hr1
      · rw [e16]; exact hA.spanN hz f3 hr2
      · exact (hh.r128 (hr1.sub (k := 32) (w := 16) (by decide))).trans hmask
    · rw [R6]
      rw [write128_ctr _ _ f1]
      refine COp.put_ctr (o := ⟨true, d, s, i, v, n⟩) (r := A.s.reg) (N := A.s.mem) (ip := A.s.reg s + 7 + 16) (fun j hj => ?_) x
      have hj : j < 16 := hj
      rw [← UInt8.xor_assoc, UInt8.xor_self, UInt8.zero_xor, g5 j hj]
      show UInt8.ofNat ((ghP R m.mem m1.xmm).y >>> _) = UInt8.ofNat (ghashN A.s.mem (read128 A.s.mem (A.s.reg s + 7)).be (A.s.reg i + 7) ((sarW (A.s.reg n) 1).toNat / 16) (read128 A.s.mem (A.s.reg s + 7 + 16)).be >>> _)
      simp only [GP.y, GP.h, ghP, R6, R0, R1]
      rw [hh.r128 (a := A.s.reg s + 7) (fun i hi => hr1 i (Nat.lt_of_lt_of_le hi (by decide))), hh.r128 (show InO c.O (A.s.reg s + 7 + 16) 16 from hr1.sub (k := 16) (w := 16) (by decide)), ghashN_congr hh (by rw [e16]; exact hr2)]

/-- A crypto kernel, from the program's state to the program's state. -/
theorem crypt_ok {o : COp} (ho : o.ok) (hA : ARep c K A m) (hz : c.room m 272) (hu : ∀ v ∈ o.uses, K v = false) (hf : o.fine A.s.reg A.s.mem)
    (hw : InO c.O (o.wr A.s.reg).1 (o.wr A.s.reg).2) (hr1 : InO c.O (o.rdS A.s.reg).1 (o.rdS A.s.reg).2) (hr2 : InO c.O (o.rdI A.s.reg).1 (o.rdI A.s.reg).2)
    (hc : HasAt code base a (emitC o) b) (hm : m.rip = a) :
    ReachesK κ code base (fun m' l' => m'.rip = b ∧ Same m m' ∧ l' = l ∧ ARep c (kCr o K) { A with s := stepCr A.s o } m') m l := by
  obtain ⟨hb, rfl, rest, hd⟩ := hc
  have hsp : 8 * 12 ≤ (m.reg 4).toNat := by unfold Env.room at hz; omega
  have hrg : ∀ v ∈ o.uses, vget m v = A.s.reg v := fun v hv => hA.regs v (ho.uses v hv) (hu v hv)
  unfold emitC at hd ⊢
  generalize hO : pushT [1, 2, 6, 7, 8, 9, 10, 11] ++ stageB [o.s, o.i, o.v, o.n] ++ popT [1, 2, 0, 6] = lO at hd ⊢
  generalize hE : (if o.gh then ghashT else aesCtrT) = lE at hd ⊢
  generalize hC : [0x48, 0xD1, 0xE0] ++ popT [11, 10, 9, 8, 7, 6, 2, 1] = lC at hd ⊢
  rw [List.append_assoc, List.append_assoc] at hd
  have hd1 := drop_at hb hd
  rw [List.append_assoc] at hd1
  have hd2 := drop_at (by omega) hd1
  have hd3 := drop_at (by omega) hd2
  have hopen := kn_open hsp hA.slotsUp ho.uses
  rw [hO] at hopen
  refine (hopen code _ base a hb hd m hm (.start m 12)).keepX.transK fun m1 ⟨⟨r1, s1⟩, x1⟩ => ?_
  have hR : o.In A.s.reg (knR m.reg (vget m o.s) (vget m o.i) (vget m o.v) (vget m o.n)) := by
    rw [hrg o.s (by simp [COp.uses]), hrg o.i (by simp [COp.uses]), hrg o.v (by simp [COp.uses]), hrg o.n (by simp [COp.uses])]
    exact ⟨by simp [knR, upd], by simp [knR, upd], by simp [knR, upd], by simp [knR, upd]⟩
  refine (kernel_ok (κ := κ) (l := l) hA hz hu hf hw hr1 hr2 (by omega) (by rw [hE]; exact hd1) (by simp [knS]) hR r1 x1 (s1.cap (by decide))).trans
    fun m2 l2 ⟨r2, x2, el, M', R', s2, hM, z2, k2⟩ => ?_
  subst el
  rw [hE] at r2
  have hclose := kn_close (M := m2.mem) (R := m.reg) (R2 := R') (sp := m.reg 4) hsp z2 fun p _ p0 p1 p2 p6 _ p8 p9 p10 p11 => (k2 p p0 p1 p2 p6 p8 p9 p10 p11).trans (knR_kept p0 p1 p2 p6)
  rw [hC] at hclose
  refine (hclose code _ base _ (by omega) hd2 m2 r2 (s2.now (by simp [knS]))).keepX.transK fun m3 ⟨⟨r3, s3⟩, x3⟩ => ?_
  have mem3 : ∀ x, Below m 272 x → m3.mem x = ({ ret := 0, wr := o.out A.s.reg A.s.mem } : Ans).put m.mem x := fun x hx => by
    unfold Below at hx
    rw [s3.oth x (by omega), s2.oth x (by omega), hM]; rfl
  have r0 : m3.reg 0 = 0 := by rw [s3.regs 0 (by decide)]; rfl
  have hB : ARep c (fun u => K u || u == 16) { A with s := ⟨A.s.reg, none, none, fun x => (o.out A.s.reg A.s.mem x).getD (A.s.mem x)⟩ } m3 :=
    hA.io (n := 272) hz (an := { ret := 0, wr := o.out A.s.reg A.s.mem }) (r' := A.s.reg) (sb := A.sb) (w := A.w) (fp := A.fp)
      (fun x hx => by
        have hx : o.out A.s.reg A.s.mem x ≠ none := hx
        unfold COp.out at hx
        dsimp only at hx
        split at hx
        · rename_i h
          refine ⟨UInt64.ofNat x, ?_, by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h.2⟩
          have := hw _ h.1
          rwa [show ((UInt64.ofNat x - (o.wr A.s.reg).1).toNat).toUInt64 = UInt64.ofNat x - (o.wr A.s.reg).1 from UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel] at this
        · exact absurd rfl hx)
      (fun p p0 _ => by
        by_cases p4 : p = 4
        · subst p4; have := s3.rsp; simpa using this
        · exact (s3.regs p p4).trans (upd_ne p0 _)) mem3
      (fun hk => by
        rw [s3.regs 6 (by decide)]
        refine (upd_ne (f := m.reg) (show (6 : Nat) ≠ 0 by decide) ((0 : UInt64) <<< 1)).trans ?_
        rw [← vget_phys (m := m) (show phys 0 = some 6 from rfl)]
        exact hA.regs 0 (by decide) (by simpa using hk))
      (fun hk => by simp at hk) fun u _ h16 hk => ⟨by simpa [h16] using hk, rfl⟩
  have xx := x3.next x2
  have done : ∀ {R : X → X → Prop}, Seg (storeV o.d 0) R → (∀ m', R m3 m' → ARep c (kCr o K) { A with s := stepCr A.s o } m') →
      ReachesK κ code base (fun m' l' => m'.rip = a + (lO ++ (lE ++ lC) ++ storeV o.d 0).length ∧ Same m m' ∧ l' = l2 ∧ ARep c (kCr o K) { A with s := stepCr A.s o } m') m3 l2 := fun h1 h2 =>
    (h1 code rest base _ (by omega) hd3 m3 r3).keepX.monoK fun m' ⟨⟨q1, q2⟩, f⟩ => ⟨by rw [q1]; simp only [List.length_append]; omega, f.next xx, rfl, h2 m' q2⟩
  cases hpd : phys o.d with
  | some p =>
    by_cases p0 : p = 0
    · subst p0
      refine done (R := fun m m' => m' = m) (by rw [show storeV o.d 0 = [] by simp [storeV, hpd]]; exact Seg.nil) fun m' e => ?_
      subst e
      exact hB.setRegF hpd (by rw [← r0, upd_self]) rfl
    · refine done (by rw [show storeV o.d 0 = eMovRR p 0 by simp [storeV, hpd, p0]]; exact seg_movRR (phys_lt hpd) (by decide)) fun m' e => ?_
      exact hB.setRegF hpd (by rw [e, ← r0]) (by rw [e])
  | none =>
    refine done (seg_storeScratch_spilled ho.1 hpd) fun m' e => ?_
    exact hB.setSlot (d := o.d) (w := 0) (phys_none ho.1 hpd) (by rw [e]) (by rw [e]; show write64 m3.mem (vslot m3 o.d) (m3.reg 0) = write64 m3.mem (vslot m3 o.d) 0; rw [r0]) (by rw [e]; rfl)

end
end Mvmproof
