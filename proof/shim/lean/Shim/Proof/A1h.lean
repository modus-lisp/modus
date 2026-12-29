import Shim.Proof.A1g

/-! # A1: the descriptor tables (LGDT 0x160, LTR 0x16D, LIDT 0x170)

The GDTR's and IDTR's operands, and the TSS's descriptor, are in LOW-IMAGE's copy (step 1), read as the blob's bytes
(`low_bytes`).  LTR marks the descriptor busy: a store of 0x8B at 0x1A225 (`m4`). -/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

/-- A step from `p` to `p'` that may change the control registers as the points say, memory, and the record with loads and
private stores. -/
theorem inv_any {H : Hw} {s0 s s' : S} {p p' : Pt} (hs : SF H s0) (hI : Inv H s0 p s)
    (hmem : ∀ x : UInt64, ¬ GhcbPage x → s'.st.mem x = memAt H.cpos p' s0.st.mem x) (hp2 : posOf p' ≤ 0x1DA)
    (hst : s'.st.rmp = s.st.rmp ∧ s'.st.shared = s.st.shared ∧ s'.st.trace = s.st.trace ∧
      s'.st.host = s.st.host ∧ s'.st.hostMem = s.st.hostMem)
    (hc0 : s'.cr0 = s.cr0) (hc4 : s'.cr4 = s.cr4) (hc3 : s'.cr3 = s.cr3)
    (hgdtr : s'.gdtr = if 0x160 < posOf p' then ⟨0x1A200, 47⟩ else s0.gdtr)
    (htr : s'.tr = if 0x16D < posOf p' then ⟨0x20, 0x1A240, 0x67, 0x8B, false⟩ else s0.tr)
    (hidtr : s'.idtr = if 0x170 < posOf p' then ⟨0x18000, 0xFFF⟩ else s0.idtr)
    (hsame : s'.cs = s.cs ∧ s'.efer = s.efer ∧ s'.tf = s.tf ∧ s'.cr2 = s.cr2 ∧ s'.xmm = s.xmm)
    (hlog : ∃ l, s'.log = s.log ++ l ∧ ∀ r ∈ l, (r.write = true → r.shared = false) ∧ (r.write = false → ¬ Secret0 r.addr.toNat ∧ ¬ CopyPage r.addr.toNat))
    (hv : p'.valid = true) (hrip : s'.rip = .ofNat (addrOf p'))
    (hrsp : p' ≠ .main 0 → s'.reg 4 = .ofNat (stkTop - 8 * depthOf p'))
    (hr15 : 0x7 < posOf p' → posOf p' ≤ 0x1DA → s'.reg 15 = cbit H.cpos)
    (hregs : RegsAt H s0 p' s')
    (hr : rmpAt p' s0.st.rmp = rmpAt p s0.st.rmp)
    (hsh : sharedAt p' s0.st.shared = sharedAt p s0.st.shared)
    (hk : kOf p' = kOf p) (he : extraAt p' = extraAt p) (hsec : secAt p' = secAt p)
    (hintr : s'.intr = if 0x5 < posOf p' then false else s0.intr) (hdf : s'.df = if 0x6 < posOf p' then false else s0.df)
    (hpos : ∀ b ∈ [0x14, 0x1F, 0x15D], b < posOf p' ↔ b < posOf p) : Inv H s0 p' s' := by
  obtain ⟨m2, m3, m4, m5, m6⟩ := hst
  obtain ⟨c9, c10, c11, c12, c13⟩ := hsame
  have t : ∀ b ∈ [0x14, 0x1F, 0x15D], ∀ {α : Type} (u v : α),
      (if b < posOf p' then u else v) = (if b < posOf p then u else v) := fun b hb _ u v => by
    by_cases h1 : b < posOf p <;> simp [h1, (hpos b hb)]
  refine ⟨hv, hrip, hrsp, hr15, hregs, hmem, by rw [m2, hr]; exact hI.rmp,
    by rw [m3, hsh]; exact hI.shared, by rw [m4, hk, he]; exact hI.trace, by rw [m5, m6]; exact hI.host, ?_,
    by rw [hc0, t _ (by simp)]; exact hI.cr0, by rw [hc4, t _ (by simp)]; exact hI.cr4, by rw [hc3, t _ (by simp)]; exact hI.cr3,
    hgdtr, htr, hidtr, hintr, hdf,
    by rw [c9, c10, c11, c12, c13]; exact hI.same, ?_, ?_, ?_⟩
  · refine mapped_of hs hv hp2 hmem (by rw [m3, hsh]; exact hI.shared) ?_
    rw [hc3, t _ (by simp)]; exact hI.cr3
  · obtain ⟨l, e, hl⟩ := hlog
    intro r hr hw hsr
    rw [e] at hr
    rcases List.mem_append.mp hr with h | h
    · exact hI.shStores r h hw hsr
    · rw [(hl r h).1 hw] at hsr; cases hsr
  · obtain ⟨l, e, hl⟩ := hlog
    obtain ⟨g1, g2, g3⟩ := hI.secrets
    refine ⟨fun r hr hw hs => ?_, fun r hr hw hs => ?_, ?_⟩
    · rw [e] at hr
      rcases List.mem_append.mp hr with h | h
      · exact g1 r h hw hs
      · exact absurd hs ((hl r h).2 hw).1
    · rw [e] at hr
      rcases List.mem_append.mp hr with h | h
      · exact g2 r h hw hs
      · exact absurd hs ((hl r h).2 hw).2
    · have hf : l.filter (fun r => !r.write && decide (Secret0 r.addr.toNat)) = [] :=
        List.filter_eq_nil_iff.mpr (fun r h => by cases hw : r.write with | false => simp [((hl r h).2 hw).1] | true => simp [hw])
      rw [e, List.filter_append, hf, List.append_nil]; exact g3
  · obtain ⟨l, e, hl⟩ := hlog
    unfold secLoaded
    have hf : l.filter (fun r => !r.write && decide (Secret0 r.addr.toNat)) = [] :=
      List.filter_eq_nil_iff.mpr (fun r h => by cases hw : r.write with | false => simp [((hl r h).2 hw).1] | true => simp [hw])
    rw [e, List.filter_append, hf, List.append_nil, hsec]
    exact hI.secLoads

/-- LOW-IMAGE's page with the GDT and the TSS, as step 1 copied it, until LTR. -/
theorem m3_1A {m0 : UInt64 → UInt8} {x : UInt64} (h1 : 0x1A000 ≤ x.toNat) (h2 : x.toNat < 0x1B000) :
    m3 m0 x = Bytes.byte (x.toNat - 0x17000) := by
  unfold m3 mC
  rw [ovl_out (by omega)]
  unfold m3b mZ zr
  rw [ovl_out (by omega)]
  unfold m3a mS
  rw [ovl_out (by omega)]
  unfold m2 mL
  rw [ovl_in (by omega)]
  rw [show 0x1000 + (x.toNat - 0x18000) = x.toNat - 0x17000 by omega]

theorem mTb_1A {c : Nat} {m0 : UInt64 → UInt8} {t : Nat} {x : UInt64} (h1 : 0x1A000 ≤ x.toNat) (h2 : x.toNat < 0x1B000) :
    mTb c m0 t x = Bytes.byte (x.toNat - 0x17000) := by
  unfold mTb; rw [if_neg (by omega)]; exact m3_1A h1 h2

theorem m4_1A {c : Nat} {m0 : UInt64 → UInt8} {x : UInt64} (h1 : 0x1A000 ≤ x.toNat) (h2 : x.toNat < 0x1B000) :
    m4 c m0 x = if x.toNat = 0x1A225 then 0x8B else Bytes.byte (x.toNat - 0x17000) := by
  unfold m4 ovl
  split
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]; exact mTb_1A h1 h2

variable {H : Hw} {s0 s s' : S}

/-- Memory at 0x1A000 .. 0x1B000 at the points 0x160 to 0x16D. -/
theorem low_bytes {o : Nat} (hI : Inv H s0 (.main o) s) (ho : 0x13E < o ∧ o ≤ 0x16D) {x : UInt64} (h1 : 0x1A000 ≤ x.toNat)
    (h2 : x.toNat < 0x1B000) : s.st.mem x = Bytes.byte (x.toNat - 0x17000) := by
  rw [hI.mem x (ghcb_out (by unfold ghcb; omega))]
  rw [memAt_of (by simp [posOf]; omega)]
  rw [stkOv_out _ _ (by unfold stkTop; omega)]
  simp only [phaseMem, mainMem]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega)]
  exact mTb_1A h1 h2

/-- A load of `n` bytes of low RAM that are the guest's and hold the blob's bytes. -/
theorem ld_low {s : S} {a n : Nat} (hp : ∀ i < n, s.priv (.ofNat (a + i)) = true)
    (hm : ∀ i < n, s.st.mem (.ofNat (a + i)) = Bytes.byte (a + i - 0x17000)) :
    s.ld (.ofNat a) n = some ((List.range n).foldr (fun i acc => (Bytes.byte (a + i - 0x17000)).toNat + 256 * acc) 0,
      (List.range n).map fun i => ⟨.ofNat a + .ofNat i, false, 0⟩) := by
  unfold S.ld
  rw [ld_priv rfl rfl (fun i hi => by rw [u64_ofNat_add]; exact hp i hi)]
  rw [foldr_congr (g := fun i acc => (Bytes.byte (a + i - 0x17000)).toNat + 256 * acc)
    fun i hi acc => by rw [u64_ofNat_add, hm i (List.mem_range.mp hi)]]

theorem gdtr_lim : (List.range 2).foldr (fun i acc => (Bytes.byte (0x1A2B0 + i - 0x17000)).toNat + 256 * acc) 0 = 47 := by
  decide +kernel
theorem gdtr_base : (List.range 8).foldr (fun i acc => (Bytes.byte (0x1A2B2 + i - 0x17000)).toNat + 256 * acc) 0 = 0x1A200 := by
  decide +kernel
theorem idtr_lim : (List.range 2).foldr (fun i acc => (Bytes.byte (0x1A2C0 + i - 0x17000)).toNat + 256 * acc) 0 = 0xFFF := by
  decide +kernel
theorem idtr_base : (List.range 8).foldr (fun i acc => (Bytes.byte (0x1A2C2 + i - 0x17000)).toNat + 256 * acc) 0 = 0x18000 := by
  decide +kernel

/-- The loads' record: not of the secrets page or its copy. -/
theorem lds_ok (a n : Nat) (h : 0x1A000 ≤ a ∧ a + n ≤ 0x1B000) (s : S) :
    ∀ r ∈ ((List.range n).map fun i => (⟨.ofNat a + .ofNat i, false, 0⟩ : Keyproof.Acc)).map
        (fun a => (⟨s.rip, a.addr, a.write, a.val, s.st.shared a.addr⟩ : Rec)),
      (r.write = true → r.shared = false) ∧ (r.write = false → ¬ Secret0 r.addr.toNat ∧ ¬ CopyPage r.addr.toNat) := by
  intro r hr
  obtain ⟨acc, hacc, rfl⟩ := List.mem_map.mp hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hacc
  have hi := List.mem_range.mp hi
  refine ⟨fun h => by simp at h, fun _ => ?_⟩
  simp only [u64_ofNat_add, UInt64.toNat_ofNat']
  unfold Secret0 CopyPage; omega

theorem priv_1A (hs : SF H s0) {o : Nat} (hI : Inv H s0 (.main o) s) (ho : 0x2B < o) {a n : Nat}
    (h : 0x1A000 ≤ a ∧ a + n ≤ 0x1B000) : ∀ i < n, s.priv (.ofNat (a + i)) = true := fun i hi =>
  priv_low hs hI (by simp [posOf]; omega) (by rw [UInt64.toNat_ofNat']; omega)

/-- **LGDT**: the shim's GDT, at 0x1A200, 47. -/
theorem a1_0160 (hs : SF H s0) (hI : Inv H s0 (.main 0x160) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x168) s' := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_0160]; exact dec_b_0160 f)
  have he := known_exec hd (by intro q; simp) hk
  have l1 := ld_low (priv_1A hs hI (by decide) (a := 0x1A2B0) (n := 2) (by omega))
    (fun i hi => by rw [low_bytes hI (by omega) (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat']; omega),
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
  have l2 := ld_low (priv_1A hs hI (by decide) (a := 0x1A2B2) (n := 8) (by omega))
    (fun i hi => by rw [low_bytes hI (by omega) (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat']; omega),
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
  rw [gdtr_lim] at l1
  rw [gdtr_base] at l2
  have ea : s.kc.ea (s.rip + UInt64.ofNat 8) ⟨none, none, 107184, false⟩ = .ofNat 0x1A2B0 := by
    simp only [Keyproof.C.ea, Bool.false_eq_true, ite_false]; rfl
  simp only [exec] at he
  rw [ea, l1, show UInt64.ofNat 0x1A2B0 + 2 = UInt64.ofNat 0x1A2B2 from rfl, l2] at he
  simp only [Option.some.injEq] at he
  subst he
  refine inv_any hs hI (fun x hx => ?_) (by simp [posOf]) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl (by simp [posOf])
    (by have := hI.tr; simp only [posOf] at this ⊢; exact this) (by have := hI.idtr; simp only [posOf] at this ⊢; exact this)
    ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨_, rfl, ?_⟩ (by simp [Pt.valid, mainOffs]) ?_ (fun _ => hI.rsp (by simp))
    (fun _ _ => hI.r15 (by simp [posOf]) (by simp [posOf])) (by simp [RegsAt, mainRegs]) rfl
    (by simp [sharedAt, posOf]) rfl rfl (by simp [secAt, posOf]) (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
  · rw [S.after_mem_off (fun a ha hw => by
      rcases List.mem_append.mp ha with h | h <;> (obtain ⟨i, -, rfl⟩ := List.mem_map.mp h; simp at hw)), hI.mem x hx]
    simp (config := { decide := true }) only [memAt, phaseMem, stkAt, mainMem, if_true, if_false]
  · intro r hr
    rw [List.map_append] at hr
    rcases List.mem_append.mp hr with h | h
    · exact lds_ok 0x1A2B0 2 (by omega) s r h
    · exact lds_ok 0x1A2B2 8 (by omega) s r h
  · show s.rip + _ = _; rw [hI.rip]; simp only [addrOf]; rw [u64_ofNat_add]

theorem a1_0168 (hs : SF H s0) (hI : Inv H s0 (.main 0x168) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x16D) s' := by
  rstep (fun f => by rw [code_0168]; exact dec_b_0168 f)

theorem tss_lo_b : ∀ i < 8, Bytes.byte (0x3220 + i) = wb 0x8901A2400067 i := by decide +kernel
theorem tss_hi_b : ∀ i < 8, Bytes.byte (0x3228 + i) = wb 0 i := by decide +kernel
theorem tss_lo : Stage0.word (fun x : UInt64 => Bytes.byte (x.toNat - 0x17000)) 0x1A220 = 0x8901A2400067 :=
  word_wb (by decide) fun i hi => by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), show 0x1A220 + i - 0x17000 = 0x3220 + i by omega]
    exact tss_lo_b i hi
theorem tss_hi : Stage0.word (fun x : UInt64 => Bytes.byte (x.toNat - 0x17000)) 0x1A228 = 0 :=
  word_wb (by decide) fun i hi => by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), show 0x1A228 + i - 0x17000 = 0x3228 + i by omega]
    exact tss_hi_b i hi

theorem pword_low {o : Nat} (hs : SF H s0) (hI : Inv H s0 (.main o) s) (ho : 0x13E < o ∧ o ≤ 0x16D) {a : Nat}
    (h : 0x1A000 ≤ a ∧ a + 8 ≤ 0x1B000) :
    s.pword (.ofNat a) = some (Stage0.word (fun x : UInt64 => Bytes.byte (x.toNat - 0x17000)) a) := by
  unfold S.pword
  rw [if_pos (List.all_eq_true.mpr fun i hi => by
    rw [u64_ofNat_add]; exact priv_1A hs hI (by omega) h i (List.mem_range.mp hi))]
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact congrArg some (word_congr' fun i hi => by
    rw [low_bytes hI ho (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat']; omega)])

/-- **LTR AX**: the TSS's descriptor, at 0x1A220, marked busy. -/
theorem a1_016D (hs : SF H s0) (hI : Inv H s0 (.main 0x16D) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x170) s' := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_016D]; exact dec_b_016D f)
  have he := known_exec hd (by intro q; simp) hk
  have h0 : s.reg 0 = 0x20 := by have := hI.regs; simp [RegsAt, mainRegs] at this; exact this
  have hg : s.gdtr = ⟨0x1A200, 47⟩ := by have := hI.gdtr; simp only [posOf] at this; exact this
  have hw1 := pword_low hs hI (by omega) (a := 0x1A220) (by omega)
  have hw2 := pword_low hs hI (by omega) (a := 0x1A228) (by omega)
  rw [tss_lo] at hw1
  rw [tss_hi] at hw2
  have hp5 : s.priv (.ofNat 0x1A225) = true := priv_1A hs hI (by decide) (a := 0x1A225) (n := 1) (by omega) 0 (by omega)
  have hwr : s.wr (.ofNat 0x1A225) 1 0x8B = some (stAcc (.ofNat 0x1A225) 1 0x8B) := by
    unfold S.wr; rw [if_pos (List.all_eq_true.mpr fun j hj => by
      rw [show j = 0 by simpa using hj]; exact ok_priv (by simpa using hp5))]; rfl
  simp only [exec, h0, hg] at he
  rw [show UInt64.toNat 32 % 65536 = 32 from rfl, if_neg (by decide), show UInt64.ofNat (107008 + 32) = UInt64.ofNat 107040 from rfl,
    show UInt64.ofNat 107040 + 8 = UInt64.ofNat 107048 from rfl, hw1, hw2] at he
  simp only at he
  rw [if_neg (by decide), show UInt64.ofNat 107040 + 5 = UInt64.ofNat 107045 from rfl, hwr] at he
  simp only [Option.map_some, Option.some.injEq] at he
  subst he
  refine inv_any hs hI (fun x hx => ?_) (by simp [posOf]) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
    (by have := hI.gdtr; simp only [posOf] at this ⊢; exact this) (by simp [posOf])
    (by have := hI.idtr; simp only [posOf] at this ⊢; exact this) ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨_, rfl, ?_⟩ (by simp [Pt.valid, mainOffs]) ?_ (fun _ => hI.rsp (by simp))
    (fun _ _ => hI.r15 (by simp [posOf]) (by simp [posOf])) (by simp [RegsAt, mainRegs]) rfl
    (by simp [sharedAt, posOf]) rfl rfl (by simp [secAt, posOf]) (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
  · show (s.after (stAcc (UInt64.ofNat 107045) 1 139)).st.mem x = _
    rw [after_store1]
    by_cases h : x = UInt64.ofNat 107045
    · subst h
      rw [if_pos rfl, memAt_of (by simp [posOf]), stkOv_out _ _ (by unfold stkTop; decide)]
      simp (config := { decide := true }) only [phaseMem, mainMem, if_true, if_false]
      rw [m4_1A (by decide) (by decide)]; rfl
    · rw [if_neg h, hI.mem x hx]
      have hx' : x.toNat ≠ 0x1A225 := fun e => h (UInt64.toNat_inj.mp (by rw [e]; rfl))
      simp (config := { decide := true }) only [memAt, phaseMem, stkAt, mainMem, if_true, if_false]
      by_cases g : x.toNat < stkTop - 24 ∨ stkTop ≤ x.toNat
      · rw [stkOv_out _ _ g, stkOv_out _ _ g]; unfold m4; rw [ovl_out (by omega)]
      · exact stkOv_in _ _ _ (by omega)
  · intro r hr
    obtain ⟨acc, hacc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hacc
    have := List.mem_range.mp hi
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    rw [show i = 0 by omega]; unfold S.priv at hp5; simp at hp5; simpa using hp5.1
  · show s.rip + _ = _; rw [hI.rip]; simp only [addrOf]; rw [u64_ofNat_add]

/-- Memory at 0x1A000 .. 0x1B000 but the TSS's access byte, at the points after LTR to step 5's first TAKE. -/
theorem low_bytes4 {o : Nat} (hI : Inv H s0 (.main o) s) (ho : 0x16D < o ∧ o ≤ 0x184) {x : UInt64} (h1 : 0x1A000 ≤ x.toNat)
    (h2 : x.toNat < 0x1B000) (h3 : x.toNat ≠ 0x1A225) : s.st.mem x = Bytes.byte (x.toNat - 0x17000) := by
  rw [hI.mem x (ghcb_out (by unfold ghcb; omega))]
  rw [memAt_of (by simp [posOf]; omega)]
  rw [stkOv_out _ _ (by unfold stkTop; omega)]
  simp only [phaseMem, mainMem]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  rw [m4_1A h1 h2, if_neg h3]

/-- **LIDT**: the shim's interrupt table, at 0x18000, 0xFFF.  STOP is armed from here on. -/
theorem a1_0170 (hs : SF H s0) (hI : Inv H s0 (.main 0x170) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x178) s' := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_0170]; exact dec_b_0170 f)
  have he := known_exec hd (by intro q; simp) hk
  have l1 := ld_low (priv_1A hs hI (by decide) (a := 0x1A2C0) (n := 2) (by omega))
    (fun i hi => by rw [low_bytes4 hI (by omega) (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat']; omega)
      (by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
  have l2 := ld_low (priv_1A hs hI (by decide) (a := 0x1A2C2) (n := 8) (by omega))
    (fun i hi => by rw [low_bytes4 hI (by omega) (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat']; omega)
      (by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
  rw [idtr_lim] at l1
  rw [idtr_base] at l2
  have ea : s.kc.ea (s.rip + UInt64.ofNat 8) ⟨none, none, 107200, false⟩ = .ofNat 0x1A2C0 := by
    simp only [Keyproof.C.ea, Bool.false_eq_true, ite_false]; rfl
  simp only [exec] at he
  rw [ea, l1, show UInt64.ofNat 0x1A2C0 + 2 = UInt64.ofNat 0x1A2C2 from rfl, l2] at he
  simp only [Option.some.injEq] at he
  subst he
  refine inv_any hs hI (fun x hx => ?_) (by simp [posOf]) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
    (by have := hI.gdtr; simp only [posOf] at this ⊢; exact this) (by have := hI.tr; simp only [posOf] at this ⊢; exact this)
    (by simp [posOf])
    ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨_, rfl, ?_⟩ (by simp [Pt.valid, mainOffs]) ?_ (fun _ => hI.rsp (by simp))
    (fun _ _ => hI.r15 (by simp [posOf]) (by simp [posOf])) (by simp [RegsAt, mainRegs]) rfl
    (by simp [sharedAt, posOf]) rfl rfl (by simp [secAt, posOf]) (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
  · rw [S.after_mem_off (fun a ha hw => by
      rcases List.mem_append.mp ha with h | h <;> (obtain ⟨i, -, rfl⟩ := List.mem_map.mp h; simp at hw)), hI.mem x hx]
    simp (config := { decide := true }) only [memAt, phaseMem, stkAt, mainMem, if_true, if_false]
  · intro r hr
    rw [List.map_append] at hr
    rcases List.mem_append.mp hr with h | h
    · exact lds_ok 0x1A2C0 2 (by omega) s r h
    · exact lds_ok 0x1A2C2 8 (by omega) s r h
  · show s.rip + _ = _; rw [hI.rip]; simp only [addrOf]; rw [u64_ofNat_add]

end Shim.Proof
