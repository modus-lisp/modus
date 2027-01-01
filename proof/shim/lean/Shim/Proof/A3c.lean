import Shim.Proof.A3b

/-! # A3: the last step's two REPs: the kernel copied down to 1 MB (an overlapping forward copy), the rest of the blob's pages
zeroed

The copy goes forward, from 0x1010000 to 0x100000: a source byte is read before anything is stored at it (the stores so far are
all below it), so each byte moved is the blob's (`mK_src`). -/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

/-! ## The tables, at the last step's points -/

theorem memAt_t_tail {c : Nat} {m0 : UInt64 → UInt8} {p : Pt} (hp : p.isTail = true) {x : UInt64}
    (h : 0x10000 ≤ x.toNat ∧ x.toNat < 0x16000) : memAt c p m0 x = wb (tbWord c tbDone (x.toNat / 8 * 8)) (x.toNat % 8) := by
  have hE : mE c m0 x = wb (tbWord c tbDone (x.toNat / 8 * 8)) (x.toNat % 8) := by
    unfold mE; rw [stkOv_t h, mW_t h, mTbD_t h]
  have hK : ∀ i, mK c m0 i x = wb (tbWord c tbDone (x.toNat / 8 * 8)) (x.toNat % 8) := fun i => by
    unfold mK; rw [ovl_out (by unfold kernelAt; omega)]; exact hE
  have hKZ : ∀ i, mKZ c m0 i x = wb (tbWord c tbDone (x.toNat / 8 * 8)) (x.toNat % 8) := fun i => by
    unfold mKZ zr; rw [ovl_out (by unfold kernelAt; omega)]; exact hK _
  cases p <;> simp [Pt.isTail] at hp
  · simp only [memAt]; split
    · exact hE
    · split
      · exact hK _
      · exact hKZ _
  · exact hK _
  · exact hKZ _

variable {H : Hw} {s0 s s' : S}

theorem mapped_tail (hs : SF H s0) {p : Pt} (hp : p.isTail = true)
    (hmem : ∀ x : UInt64, ¬ GhcbPage x → s.st.mem x = memAt H.cpos p s0.st.mem x)
    (hsh : s.st.shared = sharedAt p s0.st.shared)
    (hcr3 : s.cr3 = if 0x15D < posOf p then 0x10000 ||| cbit H.cpos else s0.cr3) : Mapped H s := by
  rw [posOf_tail hp, if_pos (by decide)] at hcr3
  refine mapped_shim hs.cpos (fun x h1 h2 => ?_) hcr3 (by rw [hsh]; unfold sharedAt; rw [posOf_tail hp, if_pos (by decide)])
  rw [hmem x (ghcb_out (by unfold ghcb; omega)), memAt_t_tail hp ⟨h1, h2⟩]

/-- A step between points of the last step that changes registers, flags and memory (but not the tables), and records loads
not of the secret pages and stores to private bytes. -/
theorem inv_store_t {p p' : Pt} (hs : SF H s0) (hI : Inv H s0 p s) (hp : p.isTail = true) (hp' : p'.isTail = true)
    (hmem : ∀ x : UInt64, ¬ GhcbPage x → s'.st.mem x = memAt H.cpos p' s0.st.mem x)
    (hst : s'.st.rmp = s.st.rmp ∧ s'.st.shared = s.st.shared ∧ s'.st.trace = s.st.trace ∧
      s'.st.host = s.st.host ∧ s'.st.hostMem = s.st.hostMem)
    (hctl : s'.cr0 = s.cr0 ∧ s'.cr4 = s.cr4 ∧ s'.cr3 = s.cr3 ∧ s'.gdtr = s.gdtr ∧ s'.tr = s.tr ∧ s'.idtr = s.idtr ∧
      s'.cs = s.cs ∧ s'.efer = s.efer ∧ s'.tf = s.tf ∧ s'.cr2 = s.cr2 ∧ s'.xmm = s.xmm)
    (hlog : ∃ l, s'.log = s.log ++ l ∧ ∀ r ∈ l, (r.write = true → r.shared = false) ∧ (r.write = false → ¬ Secret0 r.addr.toNat ∧ ¬ CopyPage r.addr.toNat))
    (hv : p'.valid = true) (hrip : s'.rip = .ofNat (addrOf p'))
    (hrsp : p' ≠ .main 0 → s'.reg 4 = .ofNat (rspOf p'))
    (hregs : RegsAt H s0 p' s') (hintr : s'.intr = s.intr) (hdf : s'.df = s.df) : Inv H s0 p' s' := by
  have e1 := posOf_tail hp
  have e2 := posOf_tail hp'
  have hr : rmpAt p' s0.st.rmp = rmpAt p s0.st.rmp := by
    cases p <;> simp [Pt.isTail] at hp <;> cases p' <;> simp [Pt.isTail] at hp' <;> rfl
  have hk : kOf p' = kOf p := by cases p <;> simp [Pt.isTail] at hp <;> cases p' <;> simp [Pt.isTail] at hp' <;> rfl
  have he : extraAt p' = extraAt p := by cases p <;> simp [Pt.isTail] at hp <;> cases p' <;> simp [Pt.isTail] at hp' <;> rfl
  have hsec : secAt p' = secAt p := by
    cases p <;> simp [Pt.isTail] at hp <;> cases p' <;> simp [Pt.isTail] at hp' <;> simp [secAt, posOf]
  have hsh : sharedAt p' s0.st.shared = sharedAt p s0.st.shared := by unfold sharedAt; rw [e1, e2]
  obtain ⟨m2, m3, m4, m5, m6⟩ := hst
  obtain ⟨c1, c2, c3, c4, c5, c6, c9, c10, c11, c12, c13⟩ := hctl
  refine ⟨hv, hrip, hrsp, fun _ h => by omega, hregs, hmem, by rw [m2, hr]; exact hI.rmp,
    by rw [m3, hsh]; exact hI.shared, by rw [m4, hk, he]; exact hI.trace, by rw [m5, m6]; exact hI.host, ?_,
    by rw [c1, e2, ← e1]; exact hI.cr0, by rw [c2, e2, ← e1]; exact hI.cr4, by rw [c3, e2, ← e1]; exact hI.cr3,
    by rw [c4, e2, ← e1]; exact hI.gdtr, by rw [c5, e2, ← e1]; exact hI.tr, by rw [c6, e2, ← e1]; exact hI.idtr,
    by rw [hintr, e2, ← e1]; exact hI.intr, by rw [hdf, e2, ← e1]; exact hI.df,
    by rw [c9, c10, c11, c12, c13]; exact hI.same, ?_, ?_, ?_⟩
  · refine mapped_tail hs hp' hmem (by rw [m3, hsh]; exact hI.shared) ?_
    rw [c3, e2, ← e1]; exact hI.cr3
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

/-- From 1 MB to the end of the blob's pages, all private RAM is the guest's at the last step: TAKE has validated 1 MB to 8 MB
and 0x812000 to the blob, stage 0 the rest. -/
theorem priv_hi (hs : SF H s0) {p : Pt} (hp : p.isTail = true) (hI : Inv H s0 p s) {x : UInt64}
    (h1 : kernelAt ≤ x.toNat) (h2 : x.toNat < validEnd) : s.priv x = true := by
  have e := posOf_tail hp
  unfold S.priv
  have hsh : s.st.shared x = false := by
    rw [hI.shared]; unfold sharedAt; rw [e, if_pos (by decide)]
    simp only [decide_eq_false_iff_not]; unfold SharedRegion ramEnd; rw [validEnd_eq] at h2; omega
  have hv : ∀ u : TakeC, vAt p u = u.hi - u.lo := fun u => by
    cases p <;> simp [Pt.isTail] at hp <;> simp [vAt] <;> cases u <;> simp [TakeC.rank]
  have hrmp : s.st.rmp (pageOf x) = true := by
    rw [hI.rmp]; unfold rmpAt
    have hpg := pageOf_toNat x
    rw [validEnd_eq] at h2
    by_cases g1 : x.toNat < 0x800000
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq]
      refine .inr ⟨by rw [hpg]; omega, .r1, by simp [takes], ?_⟩
      rw [hv, hpg]; simp [TakeC.lo, TakeC.hi, kernelAt] at *; omega
    by_cases g2 : x.toNat < 0x812000
    · rw [(hs.pages _).mpr (.inl ⟨by rw [hpg]; omega, .inr ⟨by rw [hpg]; omega, by rw [hpg]; omega⟩⟩)]; rfl
    by_cases g3 : x.toNat < blobAt
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq]
      refine .inr ⟨by rw [hpg]; omega, .r2, by simp [takes], ?_⟩
      rw [hv, hpg]; simp [TakeC.lo, TakeC.hi] at *; omega
    · rw [(hs.pages _).mpr (.inr ⟨by rw [hpg]; omega, by rw [hpg]; unfold blobAt at *; omega, by rw [hpg, validEnd_eq]; omega⟩)]; rfl
  simp [hsh, hrmp]; rw [validEnd_eq] at h2; omega

theorem kernelSize_eq : kernelSize = 0x26F4400 := by decide
theorem kzeroLen_eq : kzeroLen = 0xF1BC00 := by decide

theorem mK_succ (c : Nat) (m0 : UInt64 → UInt8) (i : Nat) (hi : i < kernelSize) :
    mK c m0 (i + 1) = fun y => if y = .ofNat (kernelAt + i) then m0 (.ofNat (blobAt + 0x10000 + i)) else mK c m0 i y := by
  rw [kernelSize_eq] at hi
  funext y
  unfold mK ovl
  by_cases h : y = .ofNat (kernelAt + i)
  · subst h; rw [if_pos rfl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold kernelAt; omega), if_pos (by omega),
      show kernelAt + i - kernelAt = i by omega]
  · rw [if_neg h]
    have : y.toNat ≠ kernelAt + i := fun e => h (by apply UInt64.toNat_inj.mp; rw [e, UInt64.toNat_ofNat']; unfold kernelAt; omega)
    by_cases g : kernelAt ≤ y.toNat ∧ y.toNat < kernelAt + i
    · rw [if_pos (by omega), if_pos g]
    · rw [if_neg (by omega), if_neg g]

theorem mK_src (c : Nat) (m0 : UInt64 → UInt8) (i : Nat) (hi : i < kernelSize) :
    mK c m0 i (.ofNat (blobAt + 0x10000 + i)) = m0 (.ofNat (blobAt + 0x10000 + i)) := by
  rw [kernelSize_eq] at hi
  have hx : (UInt64.ofNat (blobAt + 0x10000 + i)).toNat = blobAt + 0x10000 + i := by
    rw [UInt64.toNat_ofNat']; unfold blobAt; omega
  unfold mK; rw [ovl_out (by rw [hx]; unfold blobAt kernelAt; omega)]
  unfold mE; rw [stkOv_out _ _ (by rw [hx]; unfold blobAt stkTop; omega)]
  exact mW_q (by unfold Quiet; rw [hx, validEnd_eq]; unfold blobAt stkTop; omega)

theorem mKZ_succ (c : Nat) (m0 : UInt64 → UInt8) (i : Nat) (hi : i < kzeroLen) :
    mKZ c m0 (i + 1) = fun y => if y = .ofNat (kernelAt + kernelSize + i) then 0 else mKZ c m0 i y := by
  rw [kzeroLen_eq] at hi
  funext y
  unfold mKZ zr ovl
  rw [kernelSize_eq]
  by_cases h : y = .ofNat (kernelAt + 0x26F4400 + i)
  · subst h; rw [if_pos rfl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold kernelAt; omega), if_pos (by omega)]
  · rw [if_neg h]
    have : y.toNat ≠ kernelAt + 0x26F4400 + i := fun e => h (by apply UInt64.toNat_inj.mp; rw [e, UInt64.toNat_ofNat']; unfold kernelAt; omega)
    by_cases g : kernelAt + 0x26F4400 ≤ y.toNat ∧ y.toNat < kernelAt + 0x26F4400 + i
    · rw [if_pos (by omega), if_pos g]
    · rw [if_neg (by omega), if_neg g]

/-- One byte of the kernel moved down. -/
theorem a3_kmov (hs : SF H s0) {i : Nat} (hi : i < kernelSize) (hI : Inv H s0 (.kmov i) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.kmov (i + 1)) s' := by
  have hd := decode_tail (by rfl) hI hI.rip (by decide) (fun f => by rw [code_900F]; exact dec_l_900F f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h6, h7, h1⟩ := hR
  have hK := hi; rw [kernelSize_eq] at hK
  have e6 : (s.reg 6 + UInt64.ofNat 0).toNat = blobAt + 0x10000 + i := by
    rw [h6, u64_ofNat_add, UInt64.toNat_ofNat']; unfold blobAt; omega
  have e7 : (s.reg 7 + UInt64.ofNat 0).toNat = kernelAt + i := by
    rw [h7, u64_ofNat_add, UInt64.toNat_ofNat']; unfold kernelAt; omega
  have hld : ∀ j < Str.movsb.size, s.priv (s.reg 6 + .ofNat j) = true := fun j hj => by
    have : j = 0 := by simp [Str.size] at hj; omega
    subst this; exact priv_hi hs (by rfl) hI (by rw [e6]; unfold blobAt kernelAt; omega) (by rw [e6, validEnd_eq]; unfold blobAt; omega)
  have hst : ∀ j < Str.movsb.size, s.priv (s.reg 7 + .ofNat j) = true := fun j hj => by
    have : j = 0 := by simp [Str.size] at hj; omega
    subst this; exact priv_hi hs (by rfl) hI (by rw [e7]; omega) (by rw [e7, validEnd_eq]; unfold kernelAt; omega)
  rw [exec_rep _ (hI.df_false hs) (by rw [h1]; intro e; have := congrArg UInt64.toNat e; simp [kernelSize_eq] at this; omega)
    (fun _ => hld) hst] at he
  cases he
  have hv : ldVal s (s.reg 6) 1 = (s0.st.mem (.ofNat (blobAt + 0x10000 + i))).toNat := by
    unfold ldVal; simp only [List.range, List.range.loop, List.foldr, Nat.mul_zero, Nat.add_zero]
    have hx : s.reg 6 + UInt64.ofNat 0 = .ofNat (blobAt + 0x10000 + i) := by
      apply UInt64.toNat_inj.mp; rw [e6, UInt64.toNat_ofNat']; unfold blobAt; omega
    rw [hx, hI.mem _ (ghcb_out (by rw [UInt64.toNat_ofNat']; unfold ghcb blobAt; omega))]
    simp only [memAt]; rw [mK_src _ _ _ hi]
  refine inv_store_t hs hI (by rfl) (by rfl) (fun x hx => ?_) ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, fun r hr => ?_⟩ (by simp [Pt.valid]; omega) ?_ ?_ ?_
    rfl rfl
  · simp only [repNext, repVal, Str.moves, Str.size, if_true, S.set_st]
    rw [after_loads (ldAcc_reads _ _), after_store1]
    simp only [memAt]; rw [mK_succ _ _ _ hi, hv, UInt8.ofNat_toNat]
    have h7' : s.reg 7 = UInt64.ofNat (kernelAt + i) := h7
    rw [h7']
    by_cases hx' : x = UInt64.ofNat (kernelAt + i)
    · simp only [if_pos hx']
    · simp only [if_neg hx']; rw [hI.mem x hx]; rfl
  · obtain ⟨acc, hacc, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp hacc with h | h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      have : j = 0 := by simp [Str.size] at hj; omega
      subst this
      refine ⟨fun h => by simp at h, fun _ => ?_⟩
      simp only [Secret0, CopyPage]; rw [e6]; unfold blobAt; omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      refine ⟨fun _ => ?_, fun h => by simp at h⟩
      have := hst j (List.mem_range.mp hj); unfold S.priv at this; simp at this; exact this.1.2
  · simp only [repNext, S.set_rip, S.after_rip]; exact hI.rip
  · intro _; simp [repNext, depthOf]; exact hI.rsp (by simp)
  · simp [RegsAt, repNext, h6, h7, h1, Str.size, Str.moves]
    refine ⟨?_, ?_, ?_⟩ <;> apply UInt64.toNat_inj.mp <;>
      simp only [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_one, blobAt, kernelAt, kernelSize_eq] <;> omega

/-- The kernel moved: RCX 0. -/
theorem a3_kmov_done (hs : SF H s0) (hI : Inv H s0 (.kmov kernelSize) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.tail 0x9011) s' := by
  have hd := decode_tail (by rfl) hI hI.rip (by decide) (fun f => by rw [code_900F]; exact dec_l_900F f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h6, h7, h1⟩ := hR
  rw [exec_rep_done _ (hI.df_false hs) (by rw [h1]; simp)] at he
  cases he
  refine inv_reg hI ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨[], by simp, by simp⟩
    (by simp [Pt.valid, tailOffs]) ?_ ?_ (fun _ h => by simp [posOf] at h) (by simp [RegsAt, tailRegs, h7])
    (by simp (config := { decide := true }) only [memAt, if_true, if_false]) rfl rfl rfl rfl rfl
    (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
  · show s.rip + _ = _; rw [hI.rip]; decide
  · intro _; simpa [depthOf] using hI.rsp (by simp)

/-- One byte past the kernel zeroed. -/
theorem a3_kzero (hs : SF H s0) {i : Nat} (hi : i < kzeroLen) (hI : Inv H s0 (.kzero i) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.kzero (i + 1)) s' := by
  have hd := decode_tail (by rfl) hI hI.rip (by decide) (fun f => by rw [code_9018]; exact dec_l_9018 f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h0, h7, h1⟩ := hR
  have hK := hi; rw [kzeroLen_eq] at hK
  have e7 : (s.reg 7 + UInt64.ofNat 0).toNat = kernelAt + kernelSize + i := by
    rw [h7, u64_ofNat_add, UInt64.toNat_ofNat', kernelSize_eq]; unfold kernelAt; omega
  have hst : ∀ j < Str.stosb.size, s.priv (s.reg 7 + .ofNat j) = true := fun j hj => by
    have : j = 0 := by simp [Str.size] at hj; omega
    subst this; exact priv_hi hs (by rfl) hI (by rw [e7]; omega) (by rw [e7, validEnd_eq, kernelSize_eq]; unfold kernelAt; omega)
  rw [exec_rep _ (hI.df_false hs) (by rw [h1]; intro e; have := congrArg UInt64.toNat e; simp [kzeroLen_eq] at this; omega)
    (fun h => by simp [Str.moves] at h) hst] at he
  cases he
  refine inv_store_t hs hI (by rfl) (by rfl) (fun x hx => ?_) ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, fun r hr => ?_⟩ (by simp [Pt.valid]; omega) ?_ ?_ ?_
    rfl rfl
  · simp only [repNext, repVal, Str.moves, Str.size, Bool.false_eq_true, if_false, S.set_st, List.nil_append]
    rw [after_store1]
    simp only [memAt]; rw [mKZ_succ _ _ _ hi, h0]
    have h7' : s.reg 7 = UInt64.ofNat (kernelAt + kernelSize + i) := h7
    rw [h7']
    by_cases hx' : x = UInt64.ofNat (kernelAt + kernelSize + i)
    · simp only [if_pos hx']; rfl
    · simp only [if_neg hx']; rw [hI.mem x hx]; rfl
  · obtain ⟨acc, hacc, rfl⟩ := List.mem_map.mp hr
    simp only [repVal, Str.moves, Bool.false_eq_true, if_false, List.nil_append] at hacc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hacc
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    have := hst j (List.mem_range.mp hj); unfold S.priv at this; simp at this; exact this.1.2
  · simp only [repNext, S.set_rip, S.after_rip]; exact hI.rip
  · intro _; simp [repNext, depthOf]; exact hI.rsp (by simp)
  · simp [RegsAt, repNext, h0, h7, h1, Str.size, Str.moves]
    refine ⟨?_, ?_⟩ <;> apply UInt64.toNat_inj.mp <;>
      simp only [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_one, kernelAt, kernelSize_eq,
        kzeroLen_eq] <;> omega

/-- The zeroing done: RCX 0. -/
theorem a3_kzero_done (hs : SF H s0) (hI : Inv H s0 (.kzero kzeroLen) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.tail 0x901A) s' := by
  have hd := decode_tail (by rfl) hI hI.rip (by decide) (fun f => by rw [code_9018]; exact dec_l_9018 f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h0, h7, h1⟩ := hR
  rw [exec_rep_done _ (hI.df_false hs) (by rw [h1]; simp)] at he
  cases he
  refine inv_reg hI ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨[], by simp, by simp⟩
    (by simp [Pt.valid, tailOffs]) ?_ ?_ (fun _ h => by simp [posOf] at h) (by simp [RegsAt, tailRegs])
    (by simp (config := { decide := true }) only [memAt, if_true, if_false]) rfl rfl rfl rfl rfl
    (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
  · show s.rip + _ = _; rw [hI.rip]; decide
  · intro _; simpa [depthOf] using hI.rsp (by simp)

end Shim.Proof
