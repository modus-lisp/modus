import Mvmproof.Proofs.Stack
import Mvmproof.Proofs.BlkAgree

/-!
# The clearing of the frame

`zeroT`, which on bare metal follows the prologue of a function with many slots that may collect: registers as they were,
memory changed only between the 24 bytes below RSP and the saved RBX.  The abstract frame says nothing yet of what it
clears, so the frame that the prologue made still stands.
-/

namespace Mvmproof
variable [Gca]

theorem read64_eqOn {M M' : Nat → UInt8} {a : UInt64} (ha : a.toNat + 8 ≤ 2 ^ 64) (h : ∀ b, a.toNat ≤ b → b < a.toNat + 8 → M b = M' b) :
    read64 M a = read64 M' a :=
  read64_agree fun i hi => by
    have : (a + i.toUInt64).toNat = a.toNat + i := by
      rw [UInt64.toNat_add, show (i.toUInt64).toNat = i from by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega]; omega
    rw [this]; exact h _ (by omega) (by omega)

theorem upd_77 (R : Nat → UInt64) (a b c d b' c' : UInt64) :
    upd (upd (upd (upd (upd (upd R 4 a) 7 b) 1 c) 0 d) 7 b') 1 c' = upd (upd (upd (upd R 4 a) 7 b') 1 c') 0 d := by
  funext p; simp only [upd]
  by_cases p0 : p = 0
  · subst p0; rfl
  by_cases p1 : p = 1
  · subst p1; rfl
  by_cases p7 : p = 7
  · subst p7; rfl
  simp only [if_neg p0, if_neg p1, if_neg p7]

theorem upd_back (R : Nat → UInt64) (a b c d a1 a2 : UInt64) :
    upd (upd (upd (upd (upd (upd (upd (upd (upd (upd R 4 a) 7 b) 1 c) 0 d) 4 a1) 1 (R 1)) 4 a2) 7 (R 7)) 4 (R 4)) 0 (R 0) = R := by
  funext p; simp only [upd]
  by_cases p0 : p = 0
  · subst p0; rfl
  by_cases p1 : p = 1
  · subst p1; rfl
  by_cases p7 : p = 7
  · subst p7; rfl
  by_cases p4 : p = 4
  · subst p4; rfl
  simp only [if_neg p0, if_neg p1, if_neg p7, if_neg p4]

theorem seg_movz1 (v : Int) : Seg (0xB9 :: le32 v) (fun m m' =>
    m' = { m with rip := m'.rip, reg := upd m.reg 1 (UInt32.ofNat (v % 2 ^ 32).toNat).toUInt64 }) := by
  intro code rest base a hb hd m hm
  refine Reaches.atF hm hb (by rw [hd]; exact fetch_movZ a rest (r := 1) (by decide) v) ⟨_, .movImmZ⟩ fun m' hx => ?_
  cases hx
  exact .done ⟨rfl, rfl⟩

theorem seg_xor0 : Seg [0x31, 0xC0] (fun m m' => m'.reg = upd m.reg 0 0 ∧ m'.mem = m.mem) :=
  Seg.one (i := .xor32 0 0) (fun h r => by rfl) (fun _ => ⟨_, .xor32⟩) (fun _ _ hx => by cases hx; rfl) (fun m _ hx => by
    cases hx
    refine ⟨?_, rfl⟩
    show upd m.reg 0 _ = _
    congr 1
    apply UInt64.toNat_inj.mp; simp)

theorem seg_stos8 : Seg [0xF3, 0x48, 0xAB] (fun m m' =>
    m' = { m with rip := m'.rip, reg := upd (upd m.reg 7 (m.reg 7 + UInt64.ofNat 8 * m.reg 1)) 1 0,
                  mem := stosUp m.mem (m.reg 7) (m.reg 0) 8 (m.reg 1).toNat }) := by
  intro code rest base a hb hd m hm
  refine Reaches.atF (i := .repStos 8) (len := 3) hm hb (by rw [hd]; rfl) ⟨_, .repStos⟩ fun m' hx => ?_
  cases hx
  exact .done ⟨rfl, rfl⟩

theorem zero_ok {n : Nat} (hn : n ≤ 504) : Seg (zeroT n) (fun m m' => 24 ≤ (m.reg 4).toNat → (m.reg 4).toNat + 8 * (n + 11) < 2 ^ 64 →
    m'.reg = m.reg ∧ ∀ x, x < 2 ^ 64 → x + 24 < (m.reg 4).toNat ∨ (m.reg 4).toNat + 8 * (n + 11) ≤ x → m'.mem x = m.mem x) := by
  unfold zeroT
  refine ((((((((((seg_push (by decide : R16 0)).seq (seg_push (by decide : R16 7))).seq (seg_push (by decide : R16 1))).seq
    (seg_lea (d := 7) (base := 4) (by decide) (by decide) (off := 24) (by decide) (by decide) (by decide))).seq (seg_movz1 _)).seq seg_xor0).seq seg_stos8).seq
    (seg_pop (by decide : R16 1) (by decide))).seq (seg_pop (by decide : R16 7) (by decide))).seq (seg_pop (by decide : R16 0) (by decide))).mono
    fun m m' ⟨m9, ⟨m8, ⟨m7, ⟨m6, ⟨m5, ⟨m4, ⟨m3, ⟨m2, ⟨m1, h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ hlo hhi => ?_
  have a1 := sub8_toNat (r := m.reg 4) (by omega)
  have a2 := sub8_toNat (r := m.reg 4 - 8) (by omega)
  have a3 := sub8_toNat (r := m.reg 4 - 8 - 8) (by omega)
  have l4 := toNat_lt64 (m.reg 4)
  generalize hM : write64 (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 0)) (m.reg 4 - 8 - 8) (m.reg 7)) (m.reg 4 - 8 - 8 - 8) (m.reg 1) = M
  have g3 : m3.reg = upd m.reg 4 (m.reg 4 - 8 - 8 - 8) ∧ m3.mem = M := by
    have g1 : m1.reg = upd m.reg 4 (m.reg 4 - 8) ∧ m1.mem = write64 m.mem (m.reg 4 - 8) (m.reg 0) := by rw [h1]; exact ⟨rfl, rfl⟩
    have g2 : m2.reg = upd m.reg 4 (m.reg 4 - 8 - 8) ∧ m2.mem = write64 (write64 m.mem (m.reg 4 - 8) (m.reg 0)) (m.reg 4 - 8 - 8) (m.reg 7) := by
      rw [h2]; constructor
      · show upd m1.reg 4 (m1.reg 4 - 8) = _; rw [g1.1, upd_eq, upd_upd]
      · show write64 m1.mem (m1.reg 4 - 8) (m1.reg 7) = _; rw [g1.1, g1.2, upd_eq, upd_ne (by decide)]
    subst hM; rw [h3]; constructor
    · show upd m2.reg 4 (m2.reg 4 - 8) = _; rw [g2.1, upd_eq, upd_upd]
    · show write64 m2.mem (m2.reg 4 - 8) (m2.reg 1) = _; rw [g2.1, g2.2, upd_eq, upd_ne (by decide)]
  have g7 : m7.reg = upd (upd (upd (upd m.reg 4 (m.reg 4 - 8 - 8 - 8)) 7 (m.reg 4 + UInt64.ofNat 8 * UInt64.ofNat (n + 11))) 1 0) 0 0 ∧
      m7.mem = stosUp M (m.reg 4) 0 8 (n + 11) := by
    have c1 : (UInt32.ofNat (((n + 11 : Nat) : Int) % 2 ^ 32).toNat).toUInt64 = UInt64.ofNat (n + 11) := by
      apply UInt64.toNat_inj.mp; simp only [UInt32.toNat_toUInt64, UInt32.toNat_ofNat', UInt64.toNat_ofNat']; omega
    have c2 : (UInt64.ofNat (n + 11)).toNat = n + 11 := by rw [UInt64.toNat_ofNat']; omega
    have c3 : m.reg 4 - 8 - 8 - 8 + wOfInt 24 = m.reg 4 := by
      apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add, a3, a2, a1, show (wOfInt 24).toNat = 24 from rfl]; omega
    have e6 : m6.reg = upd (upd (upd (upd m.reg 4 (m.reg 4 - 8 - 8 - 8)) 7 (m.reg 4)) 1 (UInt64.ofNat (n + 11))) 0 0 := by
      rw [h6.1, h5, h4.1, g3.1, c1]; simp only [upd_eq, c3]
    have f6 : m6.mem = M := by rw [h6.2, h5]; show m4.mem = _; rw [h4.2, g3.2]
    rw [h7]; constructor
    · show upd (upd m6.reg 7 _) 1 0 = _
      rw [e6, upd_77]; rfl
    · show stosUp m6.mem (m6.reg 7) (m6.reg 0) 8 (m6.reg 1).toNat = _
      rw [f6, e6]; show stosUp M (m.reg 4) 0 8 (UInt64.ofNat (n + 11)).toNat = _; rw [c2]
  -- what the clearing leaves
  have out : ∀ x, x < (m.reg 4).toNat ∨ (m.reg 4).toNat + 8 * (n + 11) ≤ x → x < 2 ^ 64 → m7.mem x = M x := fun x hx hl => by
    rw [g7.2]
    refine stos_out hl fun i hi => ?_
    rw [UInt64.toNat_add, show (i.toUInt64).toNat = i from by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega]; omega
  have rd : ∀ a : UInt64, a.toNat + 8 ≤ (m.reg 4).toNat → read64 m7.mem a = read64 M a := fun a ha => by
    refine read64_eqOn (by omega) fun b p1 p2 => out b (.inl (by omega)) (by omega)
  have r1 : read64 m7.mem (m.reg 4 - 8 - 8 - 8) = m.reg 1 := by rw [rd _ (by omega), ← hM, read64_write64]
  have r7 : read64 m7.mem (m.reg 4 - 8 - 8) = m.reg 7 := by
    rw [rd _ (by omega), ← hM, rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  have r0 : read64 m7.mem (m.reg 4 - 8) = m.reg 0 := by
    rw [rd _ (by omega), ← hM, rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  have s3 : m.reg 4 - 8 - 8 - 8 + 8 = m.reg 4 - 8 - 8 := UInt64.sub_add_cancel ..
  have s2 : m.reg 4 - 8 - 8 + 8 = m.reg 4 - 8 := UInt64.sub_add_cancel ..
  have s1 : m.reg 4 - 8 + 8 = m.reg 4 := UInt64.sub_add_cancel ..
  have f7 : m7.reg 4 = m.reg 4 - 8 - 8 - 8 := by rw [g7.1]; rfl
  have e8 : m8.reg = upd (upd m7.reg 4 (m.reg 4 - 8 - 8)) 1 (m.reg 1) ∧ m8.mem = m7.mem := by
    rw [h8]; exact ⟨by show upd (upd m7.reg 4 (m7.reg 4 + 8)) 1 (read64 m7.mem (m7.reg 4)) = _; rw [f7, s3, r1], rfl⟩
  have f8 : m8.reg 4 = m.reg 4 - 8 - 8 := by rw [e8.1]; rfl
  have e9 : m9.reg = upd (upd m8.reg 4 (m.reg 4 - 8)) 7 (m.reg 7) ∧ m9.mem = m7.mem := by
    rw [h9]; exact ⟨by show upd (upd m8.reg 4 (m8.reg 4 + 8)) 7 (read64 m8.mem (m8.reg 4)) = _; rw [f8, s2, e8.2, r7], e8.2⟩
  have f9 : m9.reg 4 = m.reg 4 - 8 := by rw [e9.1]; rfl
  have e10 : m'.reg = upd (upd m9.reg 4 (m.reg 4)) 0 (m.reg 0) ∧ m'.mem = m7.mem := by
    rw [h10]; exact ⟨by show upd (upd m9.reg 4 (m9.reg 4 + 8)) 0 (read64 m9.mem (m9.reg 4)) = _; rw [f9, s1, e9.2, r0], e9.2⟩
  constructor
  · rw [e10.1, e9.1, e8.1, g7.1]; exact upd_back ..
  · intro x hl hx
    rw [e10.2, out x (by omega) hl, ← hM, wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega)]

/-- The frame as the prologue made it, still there after the clearing. -/
theorem ARep.zeroed {c : Ctx} {k : Nat → Bool} {s : S} {up : List (Option UInt64)} {cv : Option UInt64} {h h0 : Nat} {lg : List Ev}
    {fp : Nat → Option FV} {b : Bases} {m m' : X} (H : ARep c k ⟨s.clobber, [], fun _ => none, up, cv, h, h0, lg, fp, b⟩ m)
    (hsp : ∀ v, spilled v = true → k v = true) (hr : m'.reg = m.reg) (hlo : c.lo + 24 ≤ (m.reg 4).toNat)
    (hm : ∀ x, x < 2 ^ 64 → x + 24 < (m.reg 4).toNat ∨ (m.reg 4).toNat + 8 * (c.n + 11) ≤ x → m'.mem x = m.mem x) :
    ARep c k ⟨s.clobber, [], fun _ => none, up, cv, h, h0, lg, fp, b⟩ m' := by
  have hg := H.geo; have ht := H.top; have hh := H.hi
  have hg : (m.reg 4).toNat + (96 + 8 * c.n) + 8 * 0 = c.bp.toNat := hg
  refine ⟨fun v hv hk => ?_, clobbered _ _, by rw [hr]; exact H.bp, by rw [hr]; exact H.geo, by rw [hr]; exact H.low, H.top, H.hi, fun x hx hT => ?_,
    fun j w hj => by simp at hj, fun i w _ hw => by simp at hw, fun a ha => ?_, fun x hx1 hx2 => ?_, H.args, by rw [hr]; exact H.cenv, fun x hx => ?_⟩
  · rw [← H.regs v hv hk]
    cases hp : phys v with
    | some p => rw [vget_phys hp, vget_phys hp, hr]
    | none => rw [hsp v (phys_none hv hp)] at hk; cases hk
  · rw [hm _ (toNat_lt64 x) (by omega)]; exact H.heap x hx hT
  · rw [← H.rbx a ha]; exact read64_eqOn (by omega) fun b p1 p2 => hm b (by omega) (by omega)
  · rw [hm x (by omega) (by omega)]; exact H.up x hx1 hx2
  · have h2 : x.toNat < c.lo ∨ c.hi ≤ x.toNat := hx.2.2
    rw [hm _ (toNat_lt64 x) (by omega)]; exact H.hw x hx

end Mvmproof
