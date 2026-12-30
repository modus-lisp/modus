theorem k_low {i : Nat} (hs : SF H s0) (hI : Inv H s0 (.low i) s) : ∃ w, Known H (.run s) w := by
  have hR := hI.regs; simp only [RegsAt] at hR; obtain ⟨h6, h7, h1⟩ := hR
  kpre (fun f => by rw [code_003F]; exact dec_b_003F f)
  refine rep_ex _ (hI.df_false hs) (fun hn _ j hj => ?_) (fun hn j hj => ?_)
  · have := ofNat_ne0 (h1 ▸ hn) (by decide); simp [Str.size] at hj; subst hj; rw [h6]
    exact priv_blob hs hI (by bnd) (by bnd)
  · have := ofNat_ne0 (h1 ▸ hn) (by decide); simp [Str.size] at hj; subst hj; rw [h7]
    exact priv_low hs hI (by simp [posOf]) (by bnd)

theorem k_sec {i : Nat} (hs : SF H s0) (hI : Inv H s0 (.sec i) s) : ∃ w, Known H (.run s) w := by
  have hR := hI.regs; simp only [RegsAt] at hR; obtain ⟨h6, h7, h1⟩ := hR
  kpre (fun f => by rw [code_0093]; exact dec_b_0093 f)
  refine rep_ex _ (hI.df_false hs) (fun hn _ j hj => ?_) (fun hn j hj => ?_)
  · have := ofNat_ne0 (h1 ▸ hn) (by decide); simp [Str.size] at hj; rw [h6]
    exact priv_stage0 hs hI (by simp [posOf]) (by bnd) (by bnd)
  · have := ofNat_ne0 (h1 ▸ hn) (by decide); simp [Str.size] at hj; rw [h7]
    exact priv_low hs hI (by simp [posOf]) (by bnd)

theorem k_zsec {i : Nat} (hs : SF H s0) (hI : Inv H s0 (.zsec i) s) : ∃ w, Known H (.run s) w := by
  have hR := hI.regs; simp only [RegsAt] at hR; obtain ⟨h7, h0, h1⟩ := hR
  kpre (fun f => by rw [code_00A2]; exact dec_b_00A2 f)
  refine rep_ex _ (hI.df_false hs) (fun _ h => by simp [Str.moves] at h) (fun hn j hj => ?_)
  have := ofNat_ne0 (h1 ▸ hn) (by decide); simp [Str.size] at hj; rw [h7]
  exact priv_stage0 hs hI (by simp [posOf]) (by bnd) (by bnd)

theorem k_cpuid {i : Nat} (hs : SF H s0) (hI : Inv H s0 (.cpuid i) s) : ∃ w, Known H (.run s) w := by
  have hR := hI.regs; simp only [RegsAt] at hR; obtain ⟨h6, h7, h1⟩ := hR
  kpre (fun f => by rw [code_00B4]; exact dec_b_00B4 f)
  refine rep_ex _ (hI.df_false hs) (fun hn _ j hj => ?_) (fun hn j hj => ?_)
  · have := ofNat_ne0 (h1 ▸ hn) (by decide); simp [Str.size] at hj; rw [h6]
    exact priv_stage0 hs hI (by simp [posOf]) (by bnd) (by bnd)
  · have := ofNat_ne0 (h1 ▸ hn) (by decide); simp [Str.size] at hj; rw [h7]
    exact priv_low hs hI (by simp [posOf]) (by bnd)


theorem k_take_0204 {t : TakeC} {k : Nat} (hs : SF H s0) (hI : Inv H s0 (.take t k 0x204) s) : ∃ w, Known H (.run s) w := by
  have hv := hI.valid; vsimp hv
  have h12 : s.reg 12 = .ofNat (t.lo + 0x1000 * k) := by have := hI.regs; simp only [RegsAt] at this; exact this.1
  have hb := take_bounds t
  kpre (fun f => by rw [code_0204]; exact dec_b_0204 f)
  obtain ⟨r, hr⟩ := sld_some (s := s) (a := s.kc.ea (s.rip + .ofNat 5) ⟨some 12, none, 0, false⟩) (n := 1) fun i hi => by
    refine ok_priv (priv_tpage hs hI hv (by simp [vAt]) (by cases t <;> simp [posOf, TakeC.at]) ?_ ?_)
    all_goals simp [Keyproof.C.ea, S.kc, h12]; omega
  simp only [exec, hr]; exact ⟨_, rfl⟩

theorem k_take_0209 {t : TakeC} {k : Nat} (hs : SF H s0) (hI : Inv H s0 (.take t k 0x209) s) : ∃ w, Known H (.run s) w := by
  have hv := hI.valid; vsimp hv
  have h12 : s.reg 12 = .ofNat (t.lo + 0x1000 * k) := by have := hI.regs; simp only [RegsAt] at this; exact this.1
  have hb := take_bounds t
  kpre (fun f => by rw [code_0209]; exact dec_b_0209 f)
  obtain ⟨r, hr⟩ := sld_some (s := s) (a := s.kc.ea (s.rip + .ofNat 9) ⟨some 12, none, 4095, false⟩) (n := 1) fun i hi => by
    refine ok_priv (priv_tpage hs hI hv (by simp [vAt]) (by cases t <;> simp [posOf, TakeC.at]) ?_ ?_)
    all_goals simp [Keyproof.C.ea, S.kc, h12]; omega
  simp only [exec, hr]; exact ⟨_, rfl⟩

theorem k_zpage {t : TakeC} {k i : Nat} (hs : SF H s0) (hI : Inv H s0 (.zpage t k i) s) : ∃ w, Known H (.run s) w := by
  have hv := hI.valid; vsimp hv
  have hR := hI.regs; simp only [RegsAt] at hR; obtain ⟨h12, h13, h7, h0, h1⟩ := hR
  have hb := take_bounds t
  kpre (fun f => by rw [code_021C]; exact dec_b_021C f)
  refine rep_ex _ (hI.df_false hs) (fun _ h => by simp [Str.moves] at h) (fun hn j hj => ?_)
  have := ofNat_ne0 (h1 ▸ hn) (by decide); simp [Str.size] at hj
  refine priv_tpage hs hI hv.1 (by simp [vAt]) (by cases t <;> simp [posOf, TakeC.at]) ?_ ?_
  all_goals rw [h7, u64_ofNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega

/-- PVALIDATE at TAKE's 0x1F2: the page is aligned, private, not validated, never asked for. -/
theorem k_take_01F2 {t : TakeC} {k : Nat} (hs : SF H s0) (hI : Inv H s0 (.take t k 0x1F2) s) : ∃ w, Known H (.run s) w := by
  have hv := hI.valid; vsimp hv
  have hR := hI.regs
  simp (config := { decide := true }) only [RegsAt, false_implies, true_implies, true_and, and_true, imp_self] at hR
  obtain ⟨h12, h13, h0, h1, h2, hb⟩ := hR
  have hb := take_bounds t
  have hpn : (s.reg 0).toNat = t.lo + 0x1000 * k := by
    rw [h0, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hpg : ¬ (blobAt ≤ t.lo + 0x1000 * k ∧ t.lo + 0x1000 * k < validEnd) := by
    rw [validEnd_eq]; cases t <;> simp [TakeC.lo, TakeC.hi, TakeC.pages, kernelAt, blobAt, validEnd_eq] at hv ⊢ <;> omega
  have hfresh : Fresh s .pvalidate := by
    show s.st.trace.all _ = true
    rw [List.all_eq_true]
    intro e he
    simp only [ne_eq, decide_eq_true_eq]
    rintro rfl
    rw [hI.trace] at he
    simp only [extraAt, List.append_nil] at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨-, h1', h2'⟩ := hs.asked _ he
      exact hpg ⟨by rw [← hpn]; exact h1', by rw [← hpn]; exact h2'⟩
    · obtain ⟨i, hie⟩ := List.mem_iff_getElem?.mp he
      rw [List.getElem?_take] at hie
      split at hie
      · rename_i hi'
        have := req_pv_below hv (by simp [kOf] at hi'; omega) hie
        rw [hpn] at this; omega
      · cases hie
  refine kn hs hI (Nat.le_trans (A2.pos_le hI.valid rfl) (by decide)) hI.rip (by decide)
    (fun f => by rw [code_01F2]; exact dec_b_01F2 f) (by decide) hfresh ?_
  have ha : s.reg 0 &&& 0xFFF = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (0xFFF : UInt64).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hpn]
    show _ = 0; omega
  have hsh : s.st.shared (s.reg 0) = false := by
    rw [hI.shared]; unfold sharedAt
    cases t
    · simp only [posOf, TakeC.at, show ¬ (0x15D < 0x2B) by decide, if_false]
      rw [Bool.eq_false_iff]; intro e; have := (hs.shared _ (by omega)).mp e
      simp [TakeC.lo, TakeC.hi, TakeC.pages] at hv hpn; omega
    all_goals rw [if_pos (by simp [posOf, TakeC.at])]
    all_goals simp only [decide_eq_false_iff_not]; unfold SharedRegion ramEnd; rw [hpn]
    all_goals simp [TakeC.lo, TakeC.hi, TakeC.pages, kernelAt, blobAt, validEnd_eq] at hv ⊢; omega
  have hrmp : s.st.rmp (s.reg 0) = false := by
    rw [hI.rmp]; unfold rmpAt
    have hr0 : s0.st.rmp (s.reg 0) = false := by
      rw [Bool.eq_false_iff]; intro e
      rcases (hs.pages _).mp e with ⟨-, h⟩ | ⟨-, h1', h2'⟩
      · rw [hpn] at h; cases t <;> simp [TakeC.lo, TakeC.hi, TakeC.pages, kernelAt, blobAt, validEnd_eq] at hv h <;> omega
      · rw [hpn] at h1' h2'; exact hpg ⟨h1', h2'⟩
    rw [hr0, hpn]
    cases t <;> simp [vAt, takes, TakeC.rank, TakeC.lo, TakeC.hi, TakeC.pages, kernelAt, blobAt, validEnd_eq] at hv ⊢ <;> omega
  unfold exec
  simp only [S.set]
  rw [if_pos ⟨ha, by rw [hpn]; omega, h1, h2, hsh, hrmp⟩]
  split <;> exact ⟨_, rfl⟩


theorem k_main_0160 (hs : SF H s0) (hI : Inv H s0 (.main 0x160) s) : ∃ w, Known H (.run s) w := by
  kpre (fun f => by rw [code_0160]; exact dec_b_0160 f)
  obtain ⟨r1, e1⟩ := sld_some (s := s) (a := s.kc.ea (s.rip + .ofNat 8) ⟨none, none, 107184, false⟩) (n := 2) fun i hi => by
    simp only [Keyproof.C.ea, S.kc]; exact ok_priv (priv_low hs hI (by simp [posOf]) (by bnd))
  obtain ⟨r2, e2⟩ := sld_some (s := s) (a := s.kc.ea (s.rip + .ofNat 8) ⟨none, none, 107184, false⟩ + 2) (n := 8) fun i hi => by
    simp only [Keyproof.C.ea, S.kc]; exact ok_priv (priv_low hs hI (by simp [posOf]) (by bnd))
  simp only [exec, e1, e2]; exact ⟨_, rfl⟩

theorem k_main_0170 (hs : SF H s0) (hI : Inv H s0 (.main 0x170) s) : ∃ w, Known H (.run s) w := by
  kpre (fun f => by rw [code_0170]; exact dec_b_0170 f)
  obtain ⟨r1, e1⟩ := sld_some (s := s) (a := s.kc.ea (s.rip + .ofNat 8) ⟨none, none, 107200, false⟩) (n := 2) fun i hi => by
    simp only [Keyproof.C.ea, S.kc]; exact ok_priv (priv_low hs hI (by simp [posOf]) (by bnd))
  obtain ⟨r2, e2⟩ := sld_some (s := s) (a := s.kc.ea (s.rip + .ofNat 8) ⟨none, none, 107200, false⟩ + 2) (n := 8) fun i hi => by
    simp only [Keyproof.C.ea, S.kc]; exact ok_priv (priv_low hs hI (by simp [posOf]) (by bnd))
  simp only [exec, e1, e2]; exact ⟨_, rfl⟩

theorem k_main_012E (hs : SF H s0) (hI : Inv H s0 (.main 0x12E) s) : ∃ w, Known H (.run s) w := by
  kpre (fun f => by rw [code_012E]; exact dec_b_012E f)
  xsimp
  refine st_ex (okc (fun i hi => ?_) (by bnd) (by bnd)) (fun r => by simp)
  apply priv_low hs hI (by simp [posOf]); bnd

theorem k_main_01CD (hs : SF H s0) (hI : Inv H s0 (.main 0x1CD) s) : ∃ w, Known H (.run s) w := by
  kpre (fun f => by rw [code_01CD]; exact dec_b_01CD f)
  xsimp
  refine st_ex (okc (fun i hi => ?_) (by bnd) (by bnd)) (fun r => by simp)
  apply priv_low hs hI (by simp [posOf]); bnd

theorem k_pd_0119 {j : Nat} (hs : SF H s0) (hI : Inv H s0 (.pd j 0x119) s) : ∃ w, Known H (.run s) w := by
  have hv := hI.valid; simp only [Pt.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  have h7 : s.reg 7 = .ofNat (0x12000 + 8 * j) := by
    have := hI.regs; simp (config := { decide := true }) only [RegsAt, if_false, Nat.add_zero] at this; exact this.1
  kpre (fun f => by rw [code_0119]; exact dec_b_0119 f)
  xsimp
  rw [h7]
  refine st_ex (okc (fun i hi => ?_) (by bnd) (by bnd)) (fun r => by simp)
  apply priv_low hs hI (by simp [posOf]); bnd

theorem k_zap_0143 {j : Nat} (hs : SF H s0) (hI : Inv H s0 (.zap j 0x143) s) : ∃ w, Known H (.run s) w := by
  have hv := hI.valid; simp only [Pt.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  have h7 : s.reg 7 = .ofNat (0x14A04 + 8 * j) := by
    have := hI.regs; simp (config := { decide := true }) only [RegsAt, if_false, Nat.add_zero] at this; exact this.1
  kpre (fun f => by rw [code_0143]; exact dec_b_0143 f)
  xsimp
  rw [h7]
  refine st_ex (okc (fun i hi => ?_) (by bnd) (by bnd)) (fun r => by simp)
  apply priv_low hs hI (by simp [posOf]); bnd

theorem k_puts_29BC {n : Nat} (hs : SF H s0) (hI : Inv H s0 (.puts n 0x29BC) s) : ∃ w, Known H (.run s) w := by
  have hv := hI.valid; vsimp hv
  have h6 : s.reg 6 = .ofNat (blobAt + msgAt + n) := by
    have := hI.regs; simp (config := { decide := true }) only [RegsAt, if_false, Nat.sub_zero] at this; exact this.1
  kpre (fun f => by rw [code_29BC]; exact dec_b_29BC f)
  obtain ⟨r, hr⟩ := sld_some (s := s) (a := s.kc.ea (s.rip + .ofNat 3) ⟨some 6, none, 0, false⟩) (n := 1) fun i hi => by
    simp only [Keyproof.C.ea, S.kc, h6]
    exact ok_priv (priv_blob hs hI (by bnd) (by bnd))
  simp only [exec, hr]; exact ⟨_, rfl⟩

/-- ECX, as the invariant has it, from the registers' conjunction. -/
syntax "ecx" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| ecx) => `(tactic| (
  have hR := hI.regs
  simp (config := { decide := true }) only [RegsAt, false_implies, true_implies, true_and, and_true, imp_self] at hR
  pick hR))

theorem k_msr_0274 {c : MsrC} {k : Nat} (hs : SF H s0) (hI : Inv H s0 (.msr c k 0x274) s) : ∃ w, Known H (.run s) w := by
  have h1 : s.reg 1 &&& 0xFFFFFFFF = 0xC0010130 := by rcases c with c | _ <;> ecx
  kpre (fun f => by rw [code_0274]; exact dec_b_0274 f)
  simp [exec, h1]

theorem k_msr_027A {c : MsrC} {k : Nat} (hs : SF H s0) (hI : Inv H s0 (.msr c k 0x27A) s) : ∃ w, Known H (.run s) w := by
  have h1 : s.reg 1 &&& 0xFFFFFFFF = 0xC0010130 := by rcases c with c | _ <;> ecx
  kpre (fun f => by rw [code_027A]; exact dec_b_027A f)
  simp [exec, h1]

theorem k_exit_28EC {n : Nat} (hs : SF H s0) (hI : Inv H s0 (.exit n 0x28EC) s) : ∃ w, Known H (.run s) w := by
  have h1 : s.reg 1 &&& 0xFFFFFFFF = 0xC0010130 := by ecx
  kpre (fun f => by rw [code_28EC]; exact dec_b_28EC f)
  simp [exec, h1]

theorem k_refuse_284E {q : Pt} {c : Nat} (hs : SF H s0) (hI : Inv H s0 (.refuse q c 0x284E) s) : ∃ w, Known H (.run s) w := by
  have h1 : s.reg 1 &&& 0xFFFFFFFF = 0xC0010130 := by ecx
  kpre (fun f => by rw [code_284E]; exact dec_b_284E f)
  simp [exec, h1]

/-- A store to the GHCB's page: `kghcb DEC`. -/
syntax "kghcb " term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| kghcb $h) => `(tactic| (
      kpre $h
      xsimp
      exact st_ex (okg hI (by simp [posOf]) (by bnd) (by bnd)) (fun r => by simp)))

/-- A load from the GHCB's page: `kghcbl DEC`. -/
syntax "kghcbl " term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| kghcbl $h) => `(tactic| (
      kpre $h
      xsimp
      exact ld_ex (fun i hi => (okg (n := 8) hI (by simp [posOf]) (by bnd) (by bnd) i hi).1) (fun r => by simp)))

theorem k_io_285B {n : Nat} (hs : SF H s0) (hI : Inv H s0 (.io n 0x285B) s) : ∃ w, Known H (.run s) w := by
  kghcb (fun f => by rw [code_285B]; exact dec_b_285B f)
theorem k_io_2867 {n : Nat} (hs : SF H s0) (hI : Inv H s0 (.io n 0x2867) s) : ∃ w, Known H (.run s) w := by
  kghcb (fun f => by rw [code_2867]; exact dec_b_2867 f)
theorem k_io_2873 {n : Nat} (hs : SF H s0) (hI : Inv H s0 (.io n 0x2873) s) : ∃ w, Known H (.run s) w := by
  kghcb (fun f => by rw [code_2873]; exact dec_b_2873 f)
theorem k_io_287B {n : Nat} (hs : SF H s0) (hI : Inv H s0 (.io n 0x287B) s) : ∃ w, Known H (.run s) w := by
  kghcb (fun f => by rw [code_287B]; exact dec_b_287B f)
theorem k_io_2887 {n : Nat} (hs : SF H s0) (hI : Inv H s0 (.io n 0x2887) s) : ∃ w, Known H (.run s) w := by
  kghcb (fun f => by rw [code_2887]; exact dec_b_2887 f)
theorem k_io_288F {n : Nat} (hs : SF H s0) (hI : Inv H s0 (.io n 0x288F) s) : ∃ w, Known H (.run s) w := by
  kghcb (fun f => by rw [code_288F]; exact dec_b_288F f)
theorem k_io_28B5 {n : Nat} (hs : SF H s0) (hI : Inv H s0 (.io n 0x28B5) s) : ∃ w, Known H (.run s) w := by
  kghcb (fun f => by rw [code_28B5]; exact dec_b_28B5 f)
theorem k_io_28C5 {n : Nat} (hs : SF H s0) (hI : Inv H s0 (.io n 0x28C5) s) : ∃ w, Known H (.run s) w := by
  kghcbl (fun f => by rw [code_28C5]; exact dec_b_28C5 f)
theorem k_io_28D7 {n : Nat} (hs : SF H s0) (hI : Inv H s0 (.io n 0x28D7) s) : ∃ w, Known H (.run s) w := by
  kghcbl (fun f => by rw [code_28D7]; exact dec_b_28D7 f)

/-- MOV m8/m16, imm to the GHCB's page: `kimm DEC LEN`. -/
syntax "kimm " term "," term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| kimm $h, $l) => `(tactic| (
      kpre $h
      simp only [exec]
      exact wr_ex fun i hi => (okg (n := $l) hI (by simp [posOf]) (by simp [Keyproof.C.ea, S.kc]; bnd)
        (by simp [Keyproof.C.ea, S.kc]; bnd) i hi).1))

theorem k_io_289B {n : Nat} (hs : SF H s0) (hI : Inv H s0 (.io n 0x289B) s) : ∃ w, Known H (.run s) w := by
  kimm (fun f => by rw [code_289B]; exact dec_b_289B f), 1
theorem k_io_28A3 {n : Nat} (hs : SF H s0) (hI : Inv H s0 (.io n 0x28A3) s) : ∃ w, Known H (.run s) w := by
  kimm (fun f => by rw [code_28A3]; exact dec_b_28A3 f), 1
theorem k_io_28AB {n : Nat} (hs : SF H s0) (hI : Inv H s0 (.io n 0x28AB) s) : ∃ w, Known H (.run s) w := by
  kimm (fun f => by rw [code_28AB]; exact dec_b_28AB f), 2

/-- MOV CR3, RAX: the new tables are the shim's, and say the two regions are shared. -/
theorem k_main_015D (hs : SF H s0) (hI : Inv H s0 (.main 0x15D) s) : ∃ w, Known H (.run s) w := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_015D]; exact dec_b_015D f)
  have h0 : s.reg 0 = 0x10000 ||| cbit H.cpos := by have := hI.regs; simp [RegsAt, mainRegs] at this; exact this
  have hmem : memAt H.cpos (.main 0x160) s0.st.mem = memAt H.cpos (.main 0x15D) s0.st.mem := by
    simp (config := { decide := true }) only [memAt, phaseMem, stkAt, mainMem, if_true, if_false]
  have hm : ∀ x : UInt64, 0x10000 ≤ x.toNat → x.toNat < 0x16000 →
      s.st.mem x = wb (tbWord H.cpos tbDone (x.toNat / 8 * 8)) (x.toNat % 8) := fun x h1 h2 => by
    rw [hI.mem x (ghcb_out (by unfold ghcb; omega)), ← hmem, memAt_t ⟨h1, h2⟩ (by simp [Pt.valid, mainOffs]) (by simp [posOf])
      (by simp [posOf])]
  have tT : ShimTables H.cpos s.st.mem := shimTables_of hs.cpos hm
  have hc := hs.cpos
  have hp : 2 ^ H.cpos < 2 ^ 52 := Nat.pow_lt_pow_right (by decide : 1 < 2) hc.2
  have hp2 : 2 ^ 32 ≤ 2 ^ H.cpos := Nat.pow_le_pow_right (by decide) hc.1
  have hn : (s.reg 0).toNat = 0x10000 + 2 ^ H.cpos := by
    rw [h0, UInt64.toNat_or, show (0x10000 : UInt64).toNat = 0x10000 from rfl]; unfold cbit
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 2 ^ H.cpos < 2 ^ 64), Nat.or_two_pow_eq_add_of_lt (by omega)]
  have hmod : (s.reg 0).toNat % 2 ^ H.cpos = 0x10000 := by rw [hn, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨_, Known.cr3 (sh := fun x => decide (SharedRegion x.toNat)) hI.mapped hd (priv_at hs hI hI.rip (by decide))
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hn, Nat.add_div_right _ (by omega), Nat.div_eq_of_lt (by omega)]; omega
  · rw [hmod]
  · rw [hmod]; decide
  · intro x hx; simp only [decide_eq_false_iff_not]; unfold SharedRegion ramEnd; omega
  · intro x hx
    rw [hmod]
    exact walk_shim hc.1 tT hx

theorem m3_low {m0 : UInt64 → UInt8} {x : UInt64} (h1 : 0x18000 ≤ x.toNat) (h2 : x.toNat < 0x1C000) :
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

/-- At LTR, the GDT is LOW-IMAGE's. -/
theorem mem_016D (hI : Inv H s0 (.main 0x16D) s) {x : UInt64} (h1 : 0x18000 ≤ x.toNat) (h2 : x.toNat < 0x1C000) :
    s.st.mem x = Bytes.byte (x.toNat - 0x17000) := by
  rw [hI.mem x (ghcb_out (by unfold ghcb; omega)), memAt_of (by simp [posOf]), stkOv_out _ _ (by unfold stkTop; omega)]
  simp (config := { decide := true }) only [phaseMem, mainMem, if_true, if_false]
  unfold mTb; rw [if_neg (by omega)]
  exact m3_low h1 h2

theorem pword_some {s : S} {a : UInt64} (h : ∀ i < 8, s.priv (a + .ofNat i) = true) :
    s.pword a = some (Stage0.word s.st.mem a.toNat) := by
  unfold S.pword; rw [if_pos (List.all_eq_true.mpr fun i hi => h i (List.mem_range.mp hi))]

/-- The TSS's descriptor in LOW-IMAGE, as the blob has it. -/
def tssLo : Nat := Stage0.word (fun x => Bytes.byte (x.toNat - 0x17000)) 0x1A220

theorem tss_lo (hI : Inv H s0 (.main 0x16D) s) : Stage0.word s.st.mem 0x1A220 = tssLo :=
  word_congr' fun i hi => mem_016D hI (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat']; omega)

theorem tss_ok : ¬ (tssLo / 2 ^ 40 % 256 ≠ 0x89 ∨
    (if tssLo / 2 ^ 55 % 2 = 1 then 4096 * (tssLo % 65536 + 65536 * (tssLo / 2 ^ 48 % 16)) + 4095
      else tssLo % 65536 + 65536 * (tssLo / 2 ^ 48 % 16)) < 0x67) := by decide +kernel

/-- LTR AX: the TSS's descriptor in the GDT, an available 64-bit TSS; the CPU marks it busy. -/
theorem k_main_016D (hs : SF H s0) (hI : Inv H s0 (.main 0x16D) s) : ∃ w, Known H (.run s) w := by
  have h0 : s.reg 0 = 0x20 := by have := hI.regs; simp [RegsAt, mainRegs] at this; exact this
  have hg : s.gdtr = ⟨0x1A200, 47⟩ := by rw [hI.gdtr]; simp [posOf]
  have hp : ∀ j, j < 16 → s.priv (UInt64.ofNat 0x1A220 + .ofNat j) = true := fun j hj =>
    priv_low hs hI (by simp [posOf]) (by bnd)
  have hlo : s.pword (UInt64.ofNat 0x1A220) = some tssLo := by
    rw [pword_some (fun i hi => hp i (by omega)), ← tss_lo hI]; rfl
  have hhi : ∃ v, s.pword (UInt64.ofNat 0x1A220 + 8) = some v := ⟨_, pword_some fun i hi => by
    have e : UInt64.ofNat 0x1A220 + 8 + UInt64.ofNat i = UInt64.ofNat 0x1A220 + UInt64.ofNat (8 + i) := by
      apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
    rw [e]; exact hp (8 + i) (by omega)⟩
  obtain ⟨v, hv⟩ := hhi
  kpre (fun f => by rw [code_016D]; exact dec_b_016D f)
  unfold exec
  simp only [h0, hg]
  have e : UInt64.ofNat (0x1A200 + (0x20 : UInt64).toNat % 65536) = UInt64.ofNat 0x1A220 := rfl
  simp only [show (0x20 : UInt64).toNat % 65536 = 32 from rfl, show ¬ (32 % 8 ≠ 0 ∨ 32 < 8 ∨ 47 < 32 + 15) by decide,
    if_false]
  rw [show (107008 + 32 : Nat) = 0x1A220 from rfl, hlo, hv]
  simp only
  rw [if_neg tss_ok]
  refine wr_ex fun i hi => ok_priv ?_
  have e : UInt64.ofNat 0x1A220 + 5 + UInt64.ofNat i = UInt64.ofNat 0x1A220 + UInt64.ofNat (5 + i) := by
    apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
  rw [e]; exact hp (5 + i) (by omega)

theorem k_kmov {i : Nat} (hs : SF H s0) (hI : Inv H s0 (.kmov i) s) : ∃ w, Known H (.run s) w := by
  have hR := hI.regs; simp only [RegsAt] at hR; obtain ⟨h6, h7, h1⟩ := hR
  have hks := kernelSize_eq
  refine knt hs rfl hI hI.rip (by decide) (fun f => by rw [code_900F]; exact dec_l_900F f) (by decide) (by trivial) ?_
  refine rep_ex _ (hI.df_false hs) (fun hn _ j hj => ?_) (fun hn j hj => ?_)
  · have := ofNat_ne0 (h1 ▸ hn) (by rw [hks]; decide); simp [Str.size] at hj; subst hj; rw [h6]
    exact priv_hi hs rfl hI (by rw [hks] at this; bnd) (by rw [hks] at this; rw [validEnd_eq]; bnd)
  · have := ofNat_ne0 (h1 ▸ hn) (by rw [hks]; decide); simp [Str.size] at hj; subst hj; rw [h7]
    exact priv_hi hs rfl hI (by rw [hks] at this; bnd) (by rw [hks] at this; rw [validEnd_eq]; bnd)

theorem k_kzero {i : Nat} (hs : SF H s0) (hI : Inv H s0 (.kzero i) s) : ∃ w, Known H (.run s) w := by
  have hR := hI.regs; simp only [RegsAt] at hR; obtain ⟨h0, h7, h1⟩ := hR
  have hks := kernelSize_eq
  have hkz := kzeroLen_eq
  refine knt hs rfl hI hI.rip (by decide) (fun f => by rw [code_9018]; exact dec_l_9018 f) (by decide) (by trivial) ?_
  refine rep_ex _ (hI.df_false hs) (fun _ h => by simp [Str.moves] at h) (fun hn j hj => ?_)
  have := ofNat_ne0 (h1 ▸ hn) (by rw [hkz]; decide); simp [Str.size] at hj; subst hj; rw [h7]
  rw [hkz] at this
  exact priv_hi hs rfl hI (by rw [hks]; bnd) (by rw [hks, validEnd_eq]; bnd)
