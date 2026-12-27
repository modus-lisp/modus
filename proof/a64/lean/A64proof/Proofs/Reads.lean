import A64proof.Proofs.Heap

/-!
# Slice 2: `car cdr obj-ref aref load`, `obj-tag consp atom obj-subtag array-len`

`ImplH o rd d`: from a state that represents `s`, memory included, and in which every address
the op reads is `Readable`, the template runs to a state that represents `step s o`.
-/

namespace A64proof
open Mvmproof

variable [Loc]

/-- The addresses an instruction reads, with their widths in bytes. -/
def reads (s : S) : Op → List (UInt64 × Nat)
  | .car _ r => [(s.reg r - 1, 8)]
  | .cdr _ r => [(s.reg r + 7, 8)]
  | .objRef _ o idx => [(s.reg o + UInt64.ofNat (8 * idx + 7), 8)]
  | .aref _ o i => [(s.reg o + (s.reg i <<< 2) + 7, 8)]
  | .load _ a w => [(s.reg a, 2 ^ w)]
  | .objSubtag _ r | .arrayLen _ r => if isObj (s.reg r) then [(s.reg r - 9, 8)] else []
  | _ => []

def ImplH (o : Op) (rd : List Nat) (d : Nat) : Prop :=
  ∀ (k : Nat → Bool) (s s' : S), Mvmproof.step s o = .next s' → (∀ r ∈ rd, k r = false) →
    Seg (emit o) (fun m m' => VRep k s m → MemRep s m → (∀ p ∈ reads s o, Readable m p.1 p.2) → FlagsOk s m →
      VRep (kill k d) s' m' ∧ FlagsOk s' m' ∧ FrameH m m' ∧ MemRep s' m')

/-- Flags kept, or free to change. -/
def FlK (kf : Bool) (m m' : A) : Prop := kf = true → m'.fl = m.fl

/-- What `step` gives: `w` in Vd, memory as it was, the flags kept or undefined. -/
def Sets (kf : Bool) (d : Nat) (w : UInt64) (s s' : S) : Prop :=
  s'.reg = (s.set d w).reg ∧ s'.mem = s.mem ∧
  (if kf then s'.cc = s.cc ∧ s'.v = s.v else s'.cc = none ∧ s'.v = none)

theorem Sets.flags {kf : Bool} {d : Nat} {w : UInt64} {s s' : S} {m m' : A} (h : Sets kf d w s s')
    (hf : FlK kf m m') (ho : FlagsOk s m) : FlagsOk s' m' := by
  obtain ⟨_, _, h⟩ := h
  cases kf with
  | true => exact flagsOk_keep h.1 h.2 (hf rfl) ho
  | false => exact flagsOk_none _ h.1 h.2

theorem arm_impl {o : Op} {rd : List Nat} {d r sc : Nat} {body : Nat → Nat → List UInt32} {w : Nat → A → UInt64}
    {w' : S → UInt64} (kf : Bool) (hsc : sc = 16 ∨ sc = 17) (hd : okReg d) (hr : okReg r)
    (hem : emit o = rrB sc body d r)
    (hb : ∀ pd p, Dst pd → Src p → Seg (body pd p) (fun m m' => BodyOut pd (w p m) m m' ∧ FlK kf m m'))
    (hs : ∀ s, ∃ s1, Mvmproof.step s o = .next s1 ∧ Sets kf d (w' s) s s1)
    (hw : ∀ k s m m1 p, VRep k s m → (∀ r ∈ rd, k r = false) → MemRep s m →
      (∀ p ∈ reads s o, Readable m p.1 p.2) → m1.reg p = vget m r → (∀ q, q ≠ 16 → m1.reg q = m.reg q) →
      m1.mem = m.mem → w p m1 = w' s) : ImplH o rd d := by
  intro k s s' hst hk
  obtain ⟨s1, h1, h2⟩ := hs s
  rw [h1] at hst; cases hst
  rw [hem]
  refine (seg_rrB hsc hd hr (fun m m1 m2 m' e1 e2 h hkf => by rw [e2, h hkf, e1]) hb).mono ?_
  rintro m m' ⟨m1, p, a1, a2, a3, hW, hF⟩ hv hm hrd hfl
  rw [hw k s m m1 p hv hk hm hrd a1 a2 a3] at hW
  obtain ⟨r1, r2, r3⟩ := hW.rep hd hv hm h2.1 h2.2.1
  exact ⟨r1, h2.flags hF hfl, r2, r3⟩

/-! ## Single loads -/

theorem put_out {m : A} {pd : Nat} {w : UInt64} : BodyOut pd w m (m.put pd w) :=
  ⟨by simp [A.put, upd], fun r _ h => by simp [A.put, upd, h], rfl, rfl⟩

theorem seg_ldur {sz pd p o : Nat} {off : UInt64} (hs : sz < 4) (hd : Dst pd) (hp : Src p) (ho : o < 512)
    (e : UInt64.ofInt (sext o 9) = off) :
    Seg [eLdur sz pd p o] (fun m m' => BodyOut pd (readZ m.mem (m.reg p + off) (2 ^ sz)) m m' ∧ FlK true m m') := by
  have := hd.1; have := hp.1
  refine (seg_w (dec_ldur hs (by omega) (by omega) ho)).mono fun m m' h => ?_
  subst h; rw [ex_ldur (by omega) (by omega), e]
  exact ⟨put_out, fun _ => rfl⟩

theorem car_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : ImplH (.car d r) [r] d :=
  arm_impl (body := fun pd p => [eLdur 3 pd p 511]) (w' := fun s => read64 s.mem (s.reg r - 1)) true (Or.inl rfl) hd hr rfl
    (fun pd p h1 h2 => seg_ldur (off := UInt64.ofInt (-1)) (by decide) h1 h2 (by decide) (by decide))
    (fun s => ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
    fun k s m m1 p hv hk hm hrd a1 _ a3 => by
      have h := hrd _ (List.mem_singleton.mpr rfl)
      rw [a1, a3, hv r hr (hk r (by simp)), show UInt64.ofInt (-1) = -1 by decide, ← UInt64.sub_eq_add_neg]
      exact hm.read h

theorem cdr_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : ImplH (.cdr d r) [r] d :=
  arm_impl (body := fun pd p => [eLdur 3 pd p 7]) (w' := fun s => read64 s.mem (s.reg r + 7)) true (Or.inl rfl) hd hr rfl
    (fun pd p h1 h2 => seg_ldur (off := 7) (by decide) h1 h2 (by decide) (by decide))
    (fun s => ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
    fun k s m m1 p hv hk hm hrd a1 _ a3 => by
      have h := hrd _ (List.mem_singleton.mpr rfl)
      rw [a1, a3, hv r hr (hk r (by simp))]
      exact hm.read h

theorem load_impl {d a w : Nat} (hd : okReg d) (ha : okReg a) (hw : w < 4) : ImplH (.load d a w) [a] d :=
  arm_impl (body := fun pd p => [eLdur w pd p 0]) (w' := fun s => readZ s.mem (s.reg a) (2 ^ w)) true (Or.inr rfl) hd ha rfl
    (fun pd p h1 h2 => seg_ldur (off := 0) hw h1 h2 (by decide) (by decide))
    (fun s => ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
    fun k s m m1 p hv hk hm hrd a1 _ a3 => by
      have h := hrd _ (List.mem_singleton.mpr rfl)
      rw [a1, a3, hv a ha (hk a (by simp)), UInt64.add_zero]
      exact hm.readZ h

theorem seg_objRef {idx pd p : Nat} (hi : idx < 256) (hd : Dst pd) (hp : Src p) :
    Seg (objRefBody idx pd p) (fun m m' =>
      BodyOut pd (readZ m.mem (m.reg p + UInt64.ofNat (8 * idx + 7)) 8) m m' ∧ FlK true m m') := by
  unfold objRefBody
  split
  · exact seg_ldur (sz := 3) (by decide) hd hp (by omega) (by
      unfold sext; rw [if_pos (by omega)]; exact ofInt_nat _)
  · have := hd.1; have := hp.1
    refine ((seg_loadImm (rd := 17) (v := 8 * idx + 7) (by decide) (by omega)).seq
      (seg_cons (dec_addReg (by decide) (by omega) (by decide))
        (seg_w (dec_ldur (by decide) (by omega) (by decide) (by decide))))).mono ?_
    rintro m m' ⟨m1, ⟨a1, a2, a3, a4⟩, rfl⟩
    rw [ex_addR (by decide), rz_of (by omega), rz_of (by decide), ex_ldur (by omega) (by decide)]
    have e : m1.reg p = m.reg p := by rw [a1]; simp [upd, hp.2.1]
    have e' : m1.reg 17 = UInt64.ofNat (8 * idx + 7) := by rw [a1]; simp [upd]
    refine ⟨⟨?_, fun r hf hne => ?_, a2, a3⟩, fun _ => a4⟩
    · simp only [A.put, upd, if_true]
      rw [e, e', a2, show UInt64.ofInt (sext 0 9) = 0 by decide, UInt64.add_zero]
    · have h17 : r ≠ 17 := fun h => hf (by unfold free; omega)
      simp only [A.put, upd, if_neg hne, if_neg h17]; rw [a1]; simp [upd, h17]

theorem objRef_impl {d o idx : Nat} (hd : okReg d) (ho : okReg o) (hi : idx < 256) :
    ImplH (.objRef d o idx) [o] d :=
  arm_impl (body := objRefBody idx) (w' := fun s => read64 s.mem (s.reg o + UInt64.ofNat (8 * idx + 7))) true (Or.inr rfl) hd ho rfl
    (fun pd p h1 h2 => seg_objRef hi h1 h2) (fun s => ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
    fun k s m m1 p hv hk hm hrd a1 _ a3 => by
      have h := hrd _ (List.mem_singleton.mpr rfl)
      rw [a1, a3, hv o ho (hk o (by simp))]
      exact hm.read h

/-! ## Tags -/

theorem and_mask (w : UInt64) (n : Nat) (hn : n < 64) :
    (w &&& UInt64.ofNat (2 ^ n - 1)).toNat = w.toNat % 2 ^ n := by
  have : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hn
  rw [UInt64.toNat_and, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]

/-- UBFIZ #1, #n is the low `n` bits, tagged. -/
theorem tagBits_eq (w : UInt64) (n : Nat) (hn : n < 63) :
    UInt64.ofNat (w.toNat % 2 ^ n * 2 ^ 1) = (w &&& UInt64.ofNat (2 ^ n - 1)) <<< 1 := by
  have h1 : 2 ^ n ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : w.toNat % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftLeft, and_mask w n (by omega), UInt64.toNat_ofNat', Nat.shiftLeft_eq]; rfl

theorem objTag_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : ImplH (.objTag d r) [r] d :=
  arm_impl (body := fun pd p => [eTagBits pd p 4]) (w := fun p m => (m.reg p &&& 0xF) <<< 1) (w' := fun s => (s.reg r &&& 0xF) <<< 1)
    false (Or.inl rfl) hd hr rfl
    (fun pd p h1 h2 => (seg_w (dec_tagBits (by have := h1.1; omega) (by have := h2.1; omega) (by decide) (by decide))).mono
      fun m m' e => by
        subst e; rw [ex_ubfiz (by have := h1.1; omega) (by have := h2.1; omega), tagBits_eq _ 4 (by decide)]
        exact ⟨put_out, fun h => by cases h⟩)
    (fun s => ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
    fun k s m m1 p hv hk hm hrd a1 _ a3 => by rw [a1, hv r hr (hk r (by simp))]

theorem sub_z (x y : UInt64) : (subF x y).2.1 = (x == y) := by
  simp only [subF, awc_sub]; exact sub_eq_zero_beq x y

theorem isObj_split (w : UInt64) :
    isObj w = ((w &&& 0xF) <<< 1 == 18 && w != tWord) := by
  unfold isObj; congr 1
  have h : (w &&& 0xF).toNat < 16 := by
    have := and_mask w 4 (by decide)
    rw [show UInt64.ofNat (2 ^ 4 - 1) = 0xF from rfl] at this; omega
  generalize w &&& 0xF = a at h
  by_cases e : a = 9
  · rw [e]; decide
  · have : a <<< 1 ≠ 18 := fun h' => e (by
      have := congrArg UInt64.toNat h'
      rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq] at this
      apply UInt64.toNat_inj.mp
      simp at this ⊢; omega)
    rw [beq_false_of_ne e, beq_false_of_ne this]

theorem tWord_movk {m : A} {r : Nat} (hr : r < 31) (e : (m.reg r).toNat = 0x1009) :
    exec (.movk r 0xDEAD 1) m = m.put r tWord := by
  rw [ex_movk hr, e]; rfl

/-- The guard: `rd` (which starts from the header in x17) for an object, 0 for anything else. -/
theorem seg_objBody {rd : Nat → List UInt32} {f : UInt64 → UInt64} {pd p : Nat} (hd : Dst pd) (hp : Src p)
    (hlen : (rd pd).length < 100)
    (hr : Seg (rd pd) (fun m m' => BodyOut pd (f (m.reg 17)) m m')) :
    Seg (objBody rd pd p) (fun m m' =>
      BodyOut pd (if isObj (m.reg p) then f (readZ m.mem (m.reg p - 9) 8) else 0) m m' ∧ FlK false m m') := by
  have hd1 := hd.1; have hp1 := hp.1; have hp17 := hp.2.1
  have hE : Seg [eMovz pd 0 0] (fun m m' => BodyOut pd 0 m m') :=
    (seg_w (dec_movz (by omega) (by decide) (by decide))).mono fun m m' e => by
      subst e; rw [ex_movz (by omega)]; exact put_out
  have hJ := seg_skip (e := [eMovz pd 0 0]) (dec_bTo (k := 2) (by decide)) rfl
  -- header read, `rd`, then over the failure arm
  have hT := (seg_cons (dec_ldur (sz := 3) (t := 17) (n := p) (o := 503) (by decide) (by decide) (by omega) (by decide)) hr).seq hJ
  have hB2 := seg_bif (t := eLdur 3 17 p 503 :: (rd pd ++ [eBTo 2])) (e := [eMovz pd 0 0])
    (dec_bcondTo (c := 0) (k := (rd pd).length + 3) (by decide) (by omega)) (by simp)
    (by simpa [List.append_assoc] using hT) hE
  have h1 := seg_cons (dec_movz (d := 17) (i := 0x1009) (hw := 0) (by decide) (by decide) (by decide))
    (seg_cons (dec_movk (d := 17) (i := 0xDEAD) (hw := 1) (by decide) (by decide) (by decide))
      (seg_cons (dec_subsReg (d := 31) (n := p) (m := 17) (by decide) (by omega) (by decide)) hB2))
  have hB1 := seg_bif (t := [eMovz 17 0x1009 0, eMovk 17 0xDEAD 1, eSubsReg 31 p 17, eBcondTo 0 ((rd pd).length + 3),
      eLdur 3 17 p 503] ++ rd pd ++ [eBTo 2]) (e := [eMovz pd 0 0])
    (dec_bcondTo (c := 1) (k := (rd pd).length + 7) (by decide) (by omega)) (by simp)
    (by simpa [List.append_assoc] using h1) hE
  have h0 := seg_cons (dec_tagBits (d := 17) (n := p) (w := 4) (by decide) (by omega) (by decide) (by decide))
    (seg_cons (dec_subsImm (d := 31) (n := 17) (i := 18) (by decide) (by decide) (by decide)) hB1)
  have hc : objBody rd pd p = eTagBits 17 p 4 :: eSubsImm 31 17 18 :: eBcondTo 1 ((rd pd).length + 7) ::
      (([eMovz 17 0x1009 0, eMovk 17 0xDEAD 1, eSubsReg 31 p 17, eBcondTo 0 ((rd pd).length + 3),
        eLdur 3 17 p 503] ++ rd pd ++ [eBTo 2]) ++ [eMovz pd 0 0]) := by simp [objBody]
  rw [hc]
  refine h0.mono fun m m' ⟨pc, h⟩ => ⟨?_, fun h => by cases h⟩
  rw [ex_ubfiz (by decide) (by omega), tagBits_eq _ 4 (by decide), ex_cmpI (by decide)] at h
  rw [isObj_split]
  -- a state that differs from `m` in x17, the flags and the PC only
  have key : ∀ {m0 : A} {v : UInt64}, (∀ q, q ≠ 17 → m0.reg q = m.reg q) → m0.mem = m.mem → m0.sp = m.sp →
      BodyOut pd v m0 m' → BodyOut pd v m m' := fun e1 e2 e3 ⟨b1, b2, b3, b4⟩ =>
    ⟨b1, fun q hq hn => by rw [b2 q hq hn, e1 q fun e => hq (by unfold free; omega)], by rw [b3, e2], by rw [b4, e3]⟩
  have hcond : ∀ (a : A) (x y : UInt64), (a.setNZCV (subF x y)).cond 1 = !(x == y) ∧
      (a.setNZCV (subF x y)).cond 0 = (x == y) := fun a x y => by
    have := sub_z x y; constructor <;> simp [A.cond, A.setNZCV, this]
  have e17 : (A.put m 17 ((m.reg p &&& UInt64.ofNat (2 ^ 4 - 1)) <<< 1)).reg 17 = (m.reg p &&& 0xF) <<< 1 := by
    simp [A.put, upd]
  rw [e17, (hcond _ _ _).1, show UInt64.ofNat 18 = 18 from rfl] at h
  cases g : ((m.reg p &&& 0xF) <<< 1 == 18) with
  | false =>
    rw [g] at h; simp only [Bool.not_false, if_true] at h
    simp only [Bool.false_and, Bool.false_eq_true, if_false]
    refine key ?_ ?_ ?_ h
    · exact fun q hq => by simp [A.next, A.setNZCV, A.put, upd, hq]
    · rfl
    · rfl
  | true =>
    rw [g] at h; simp only [Bool.not_true, Bool.false_eq_true, if_false] at h
    obtain ⟨pc2, h⟩ := h
    rw [ex_movz (by decide), tWord_movk (by decide) (by simp [A.put, upd]), ex_cmpR, rz_of (by omega), rz_of (by decide),
      (hcond _ _ _).2] at h
    have ep : ((A.put (A.put { (A.next (A.put m 17 ((m.reg p &&& UInt64.ofNat (2 ^ 4 - 1)) <<< 1))).setNZCV
        (subF ((m.reg p &&& 0xF) <<< 1) 18) with pc := pc } 17 (UInt64.ofNat (0x1009 * 2 ^ (16 * 0)))) 17 tWord).reg p) =
        m.reg p := by simp [A.put, A.next, A.setNZCV, upd, hp17]
    have et : ∀ a : A, (A.put a 17 tWord).reg 17 = tWord := fun a => by simp [A.put, upd]
    rw [ep, et] at h
    cases g2 : (m.reg p == tWord) with
    | true =>
      rw [g2] at h; simp only [if_true] at h
      simp only [bne, g2, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]
      refine key ?_ ?_ ?_ h
      · exact fun q hq => by simp [A.next, A.setNZCV, A.put, upd, hq]
      · rfl
      · rfl
    | false =>
      rw [g2] at h; simp only [Bool.false_eq_true, if_false] at h
      simp only [bne, g2, Bool.not_false, Bool.and_true, if_true]
      obtain ⟨m2, hb, pc3, rfl⟩ := h
      rw [ex_ldur (by decide) (by omega)] at hb
      have hval : ∀ a : A, a.reg p = m.reg p → a.mem = m.mem →
          (A.put a 17 (readZ a.mem (a.reg p + UInt64.ofInt (sext 503 9)) (2 ^ 3))).reg 17 =
            readZ m.mem (m.reg p - 9) 8 := fun a e1 e2 => by
        simp only [A.put, upd, if_true]
        rw [e1, e2, show UInt64.ofInt (sext 503 9) = -9 by decide, ← UInt64.sub_eq_add_neg]
      obtain ⟨b1, hb⟩ := hb
      have b1' : m2.reg pd = f (readZ m.mem (m.reg p - 9) 8) := by
        refine b1.trans (congrArg f ?_)
        refine hval _ ?_ ?_
        · simp [A.put, A.next, A.setNZCV, upd, hp17]
        · rfl
      have hb2 : BodyOut pd (f (readZ m.mem (m.reg p - 9) 8)) m m2 := by
        refine key ?_ ?_ ?_ ⟨b1', hb⟩
        · exact fun q hq => by simp [A.next, A.setNZCV, A.put, upd, hq]
        · rfl
        · rfl
      exact hb2

theorem objVal_read {k : Nat → Bool} {s : S} {m m1 : A} {p r : Nat} {f : UInt64 → UInt64} (hr : okReg r)
    (hv : VRep k s m) (hk : k r = false) (hm : MemRep s m)
    (hrd : ∀ q ∈ (if isObj (s.reg r) then [(s.reg r - 9, 8)] else []), Readable m q.1 q.2)
    (a1 : m1.reg p = vget m r) (a3 : m1.mem = m.mem) :
    (if isObj (m1.reg p) then f (readZ m1.mem (m1.reg p - 9) 8) else 0) =
      if isObj (s.reg r) then f (header s.mem (s.reg r)) else 0 := by
  rw [a1, a3, hv r hr hk]
  cases h : isObj (s.reg r) with
  | false => simp
  | true =>
    rw [h] at hrd; simp only [if_true]
    rw [hm.read (hrd _ (List.mem_singleton.mpr rfl))]; rfl

theorem objSubtag_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : ImplH (.objSubtag d r) [r] d :=
  arm_impl (body := objBody fun pd => [eTagBits pd 17 8])
    (w := fun p m => if isObj (m.reg p) then (readZ m.mem (m.reg p - 9) 8 &&& 0xFF) <<< 1 else 0)
    (w' := fun s => if isObj (s.reg r) then (header s.mem (s.reg r) &&& 0xFF) <<< 1 else 0)
    false (Or.inl rfl) hd hr rfl
    (fun pd p h1 h2 => seg_objBody (f := fun h => (h &&& 0xFF) <<< 1) h1 h2 (by simp)
      ((seg_w (dec_tagBits (by have := h1.1; omega) (by decide) (by decide) (by decide))).mono fun m m' e => by
        subst e; rw [ex_ubfiz (by have := h1.1; omega) (by decide), tagBits_eq _ 8 (by decide)]; exact put_out))
    (fun s => ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
    fun k s m m1 p hv hk hm hrd a1 _ a3 =>
      objVal_read (f := fun h => (h &&& 0xFF) <<< 1) hr hv (hk r (by simp)) hm hrd a1 a3

theorem arrayLen_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : ImplH (.arrayLen d r) [r] d :=
  arm_impl (body := objBody fun pd => [eLsr 17 17 8, eLsl pd 17 1])
    (w := fun p m => if isObj (m.reg p) then (readZ m.mem (m.reg p - 9) 8 >>> 8) <<< 1 else 0)
    (w' := fun s => if isObj (s.reg r) then (header s.mem (s.reg r) >>> 8) <<< 1 else 0)
    false (Or.inl rfl) hd hr rfl
    (fun pd p h1 h2 => seg_objBody (f := fun h => (h >>> 8) <<< 1) h1 h2 (by simp)
      ((seg_cons (dec_lsr (d := 17) (n := 17) (k := 8) (by decide) (by decide) (by decide))
        (seg_w (dec_lsl (n := 17) (k := 1) (by have := h1.1; omega) (by decide) (by decide) (by decide)))).mono
          fun m m' e => by
        subst e
        rw [ex_lsr (by decide), rz_of (by decide), ex_lsl (by have := h1.1; omega), rz_of (by decide)]
        refine ⟨by simp [A.put, upd], fun q hq hn => ?_, rfl, rfl⟩
        have : q ≠ 17 := fun e => hq (by unfold free; omega)
        simp [A.put, upd, hn, this]))
    (fun s => ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
    fun k s m m1 p hv hk hm hrd a1 _ a3 =>
      objVal_read (f := fun h => (h >>> 8) <<< 1) hr hv (hk r (by simp)) hm hrd a1 a3

/-! ## `aref` -/

theorem aref_impl {d o i : Nat} (hd : okReg d) (ho : okReg o) (hi : okReg i) : ImplH (.aref d o i) [o, i] d := by
  intro k s s' hst hk
  cases hst
  have hpi : (ensureSrc i 17).2 < 31 ∧ (ensureSrc i 17).2 ≠ 16 := by
    rcases ensure_reg i 17 with h | h
    · rw [h]; decide
    · have := phys_ok h; exact ⟨by omega, this.2.1⟩
  generalize hq : (ensureSrc i 17).2 = pi at hpi
  have hB : ∀ pd p, Dst pd → Src p → Seg [eAddLsl 16 p pi 2, eLdur 3 pd 16 7] (fun m m' =>
      BodyOut pd (readZ m.mem (m.reg p + (m.reg pi <<< 2) + 7) 8) m m' ∧ FlK true m m') := fun pd p h1 h2 => by
    have := h1.1; have := h2.1
    refine (seg_cons (dec_addLsl (by decide) (by omega) (by omega) (by decide) (by decide))
      (seg_w (dec_ldur (sz := 3) (by decide) (by omega) (by decide) (by decide)))).mono fun m m' e => ?_
    subst e
    rw [ex_addlsl (by decide) (by omega) hpi.1, ex_ldur (by omega) (by decide)]
    refine ⟨⟨?_, fun r hf hne => ?_, rfl, rfl⟩, fun _ => rfl⟩
    · simp only [A.put, upd, if_true]
      rw [show UInt64.ofInt (sext 7 9) = 7 by decide]; rfl
    · have : r ≠ 16 := fun h => hf (by unfold free; omega)
      simp [A.put, upd, hne, this]
  have hem : emit (.aref d o i) = (ensureSrc i 17).1 ++ rrB 16 (fun pd p => [eAddLsl 16 p pi 2, eLdur 3 pd 16 7]) d o := by
    rw [← hq]; rfl
  rw [hem]
  refine ((seg_ensure hi (Or.inr rfl)).seq
    (seg_rrB (Or.inl rfl) hd ho (F := FlK true) (fun m m1 m2 m' e1 e2 h hkf => by rw [e2, h hkf, e1]) hB)).mono ?_
  rintro m m' ⟨m0, ⟨c1, c2, c3, c4, c5⟩, m1, p, a1, a2, a3, hW, hF⟩ hv hm hrd _
  have e29 : m0.reg 29 = m.reg 29 := c2 29 (by decide)
  have hvo : vget m0 o = vget m o := by
    unfold vget
    cases h : phys o with
    | some q => exact c2 q (phys_ok h).2.2.1
    | none => simp only; rw [vslot_eq e29, c3]
  rw [hq] at c1
  have hR := hrd _ (List.mem_singleton.mpr rfl)
  have ew : readZ m1.mem (m1.reg p + (m1.reg pi <<< 2) + 7) 8 = read64 s.mem (s.reg o + (s.reg i <<< 2) + 7) := by
    rw [a1, a2 pi hpi.2, a3, c1, c3, hvo, hv o ho (hk o (by simp)), hv i hi (hk i (by simp))]
    exact hm.read hR
  rw [ew] at hW
  have hW' : WrH d (read64 s.mem (s.reg o + (s.reg i <<< 2) + 7)) m m' :=
    ⟨fun r hr hn => by rw [hW.1 r hr hn, c2 r fun e => hr (by unfold free; omega)], by rw [hW.2.1, c4],
      fun p hp => by rw [← c3]; exact hW.2.2.1 p hp, fun hp => by rw [← c3, ← vslot_eq e29]; exact hW.2.2.2 hp⟩
  obtain ⟨r1, r2, r3⟩ := hW'.rep hd hv hm rfl rfl
  exact ⟨r1, flagsOk_none _ rfl rfl, r2, r3⟩

/-! ## `consp`, `atom` -/

theorem seg_type {c pd p : Nat} (hc : c = 0 ∨ c = 1) (hd : Dst pd) (hp : Src p) :
    Seg (typeBody c pd p) (fun m m' =>
      BodyOut pd (if isCons (m.reg p) (m.reg 26) == (c == 0) then tWord else m.reg 26) m m' ∧ FlK false m m') := by
  have hd1 := hd.1
  have ⟨p9, p10, p14, hp1⟩ : p ≠ 9 ∧ p ≠ 10 ∧ p ≠ 14 ∧ p < 27 := by
    obtain ⟨h1, _, h3⟩ := hp; unfold keep at h3; omega
  unfold typeBody
  refine (seg_cons (dec_movz (d := 10) (i := 15) (hw := 0) (by decide) (by decide) (by decide))
    (seg_cons (dec_andReg (d := 9) (n := p) (m := 10) (by decide) (by omega) (by decide))
    (seg_cons (dec_subsReg (d := 31) (n := p) (m := 26) (by decide) (by omega) (by decide))
    (seg_cons (dec_csel (d := 9) (n := 31) (m := 9) (c := 0) (by decide) (by decide) (by decide) (by decide))
    (seg_cons (dec_subsImm (d := 31) (n := 9) (i := 1) (by decide) (by decide) (by decide))
    (seg_cons (dec_movz (d := 14) (i := 0x1009) (hw := 0) (by decide) (by decide) (by decide))
    (seg_cons (dec_movk (d := 14) (i := 0xDEAD) (hw := 1) (by decide) (by decide) (by decide))
    (seg_w (dec_csel (d := pd) (n := 14) (m := 26) (c := c) (by omega) (by decide) (by decide) (by omega)))))))))).mono ?_
  intro m m' e
  rw [ex_movz (by decide), ex_andR (by decide), ex_cmpR, ex_csel (d := 9) (by decide), ex_cmpI (by decide),
    ex_movz (by decide), tWord_movk (by decide) (by simp [A.put, upd]), ex_csel (by omega)] at e
  rw [rz_of (m := A.put m 10 _) (r := p) (by omega), rz_of (m := A.put m 10 _) (r := 10) (by decide)] at e
  subst e
  refine ⟨⟨?_, fun r hf hne => ?_, rfl, rfl⟩, fun h => by cases h⟩
  · have hz := sub_z (m.reg p) (m.reg 26)
    have e15 : UInt64.ofNat (15 * 2 ^ (16 * 0)) = 0xF := by decide
    have h1 := sub_z (if m.reg p == m.reg 26 then 0 else m.reg p &&& 0xF) 1
    have hi : ((if m.reg p == m.reg 26 then 0 else m.reg p &&& 0xF) == 1) = isCons (m.reg p) (m.reg 26) := by
      unfold isCons; cases h : m.reg p == m.reg 26 <;> simp [bne, h]
    rw [hi] at h1; simp only [beq_iff_eq] at h1
    rw [show UInt64.ofNat 1 = 1 from rfl]
    rcases hc with rfl | rfl <;>
      simp [A.put, A.next, A.setNZCV, A.cond, A.rz, upd, p9, p10, p14, hz, h1, e15, show p ≠ 31 by omega]
  · have : r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 14 := by unfold free at hf; omega
    simp [A.put, A.next, A.setNZCV, upd, hne, this]

theorem nil_read {k : Nat → Bool} {s : S} {m m1 : A} (hv : VRep k s m) (hk : k 19 = false)
    (a2 : ∀ q, q ≠ 16 → m1.reg q = m.reg q) : m1.reg 26 = s.reg 19 := by
  rw [a2 26 (by decide)]; exact hv 19 (by decide) hk

theorem consp_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : ImplH (.consp d r) [r, 19] d :=
  arm_impl (body := typeBody 0)
    (w := fun p m => if isCons (m.reg p) (m.reg 26) == (0 == 0) then tWord else m.reg 26)
    (w' := fun s => if isCons (s.reg r) (s.reg 19) then tWord else s.reg 19)
    false (Or.inr rfl) hd hr rfl (fun _ _ => seg_type (Or.inl rfl)) (fun s => ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
    fun k s m m1 p hv hk _ _ a1 a2 _ => by
      rw [a1, nil_read hv (hk 19 (by simp)) a2, hv r hr (hk r (by simp))]; simp

theorem atom_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : ImplH (.atom d r) [r, 19] d :=
  arm_impl (body := typeBody 1)
    (w := fun p m => if isCons (m.reg p) (m.reg 26) == (1 == 0) then tWord else m.reg 26)
    (w' := fun s => if isCons (s.reg r) (s.reg 19) then s.reg 19 else tWord)
    false (Or.inr rfl) hd hr rfl (fun _ _ => seg_type (Or.inr rfl)) (fun s => ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
    fun k s m m1 p hv hk _ _ a1 a2 _ => by
      rw [a1, nil_read hv (hk 19 (by simp)) a2, hv r hr (hk r (by simp))]
      cases isCons (s.reg r) (s.reg 19) <;> simp

end A64proof
