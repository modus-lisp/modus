import Shim.Proof.A1h

/-! # A1: the four instructions between the calls of SHARE and of GHCB-MSR, and `a1_next`, the dispatch over A1's points -/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

variable {H : Hw} {s0 s s' : S}

theorem a1_0052 (hs : SF H s0) (hI : Inv H s0 (.main 0x52) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x58) s' := by
  rstep (fun f => by rw [code_0052]; exact dec_b_0052 f)
theorem a1_0058 (hs : SF H s0) (hI : Inv H s0 (.main 0x58) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x5E) s' := by
  rstep (fun f => by rw [code_0058]; exact dec_b_0058 f)
theorem a1_0063 (hs : SF H s0) (hI : Inv H s0 (.main 0x63) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x68) s' := by
  rstep (fun f => by rw [code_0063]; exact dec_b_0063 f)
theorem a1_0068 (hs : SF H s0) (hI : Inv H s0 (.main 0x68) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x6A) s' := by
  rstep (fun f => by rw [code_0068]; exact dec_b_0068 f)

namespace A1

/-- **A1**: from a point of steps 0 to 4, the step the model has a rule for goes to a point (Closure.lean's `a1_next`, the same statement; integration proves that one by this). -/
theorem a1_next {p : Pt} (hS : Start H s0) (hp : p.isA1 = true) (hI : Inv H s0 p s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := by
  have hs := sf_of_start hS
  have hv := hI.valid
  cases p with
  | main o =>
    simp only [Pt.isA1, decide_eq_true_eq] at hp
    simp only [Pt.valid, mainOffs, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, a1_0000 hs hI hk⟩
    · exact ⟨_, a1_0005 hs hI hk⟩
    · exact ⟨_, a1_0006 hs hI hk⟩
    · exact ⟨_, a1_0007 hs hI hk⟩
    · exact ⟨_, a1_000B hs hI hk⟩
    · exact ⟨_, a1_000E hs hI hk⟩
    · exact ⟨_, a1_0011 hs hI hk⟩
    · exact ⟨_, a1_0014 hs hI hk⟩
    · exact ⟨_, a1_0017 hs hI hk⟩
    · exact ⟨_, a1_001A hs hI hk⟩
    · exact ⟨_, a1_001F hs hI hk⟩
    · exact ⟨_, a1_0022 hs hI hk⟩
    · exact ⟨_, a1_0025 hs hI hk⟩
    · exact ⟨_, a1_002B hs hI hk⟩
    · exact ⟨_, a1_0030 hs hI hk⟩
    · exact ⟨_, a1_0035 hs hI hk⟩
    · exact ⟨_, a1_003A hs hI hk⟩
    · exact ⟨_, a1_0041 hs hI hk⟩
    · exact ⟨_, a1_0047 hs hI hk⟩
    · exact ⟨_, a1_004D hs hI hk⟩
    · exact ⟨_, a1_0052 hs hI hk⟩
    · exact ⟨_, a1_0058 hs hI hk⟩
    · exact ⟨_, a1_005E hs hI hk⟩
    · exact ⟨_, a1_0063 hs hI hk⟩
    · exact ⟨_, a1_0068 hs hI hk⟩
    · exact ⟨_, a1_006A hs hI hk⟩
    · exact ⟨_, a1_006F hs hI hk⟩
    · exact ⟨_, a1_0071 hs hI hk⟩
    · rcases a1_0076 hs hI hk with h | h <;> exact ⟨_, h⟩
    · exact ⟨_, a1_007C hs hI hk⟩
    · rcases a1_007E hs hI hk with h | h <;> exact ⟨_, h⟩
    · exact ⟨_, a1_0084 hs hI hk⟩
    · exact ⟨_, a1_0089 hs hI hk⟩
    · exact ⟨_, a1_008E hs hI hk⟩
    · exact ⟨_, a1_0096 hs hI hk⟩
    · exact ⟨_, a1_009B hs hI hk⟩
    · exact ⟨_, a1_009D hs hI hk⟩
    · exact ⟨_, a1_00A5 hs hI hk⟩
    · exact ⟨_, a1_00AA hs hI hk⟩
    · exact ⟨_, a1_00AF hs hI hk⟩
    · exact ⟨_, a1_00B7 hs hI hk⟩
    · exact ⟨_, a1_00BC hs hI hk⟩
    · exact ⟨_, a1_00BF hs hI hk⟩
    · exact ⟨_, a1_00C7 hs hI hk⟩
    · exact ⟨_, a1_00CC hs hI hk⟩
    · exact ⟨_, a1_00CF hs hI hk⟩
    · exact ⟨_, a1_00D7 hs hI hk⟩
    · exact ⟨_, a1_00DC hs hI hk⟩
    · exact ⟨_, a1_00DF hs hI hk⟩
    · exact ⟨_, a1_00E7 hs hI hk⟩
    · exact ⟨_, a1_00EC hs hI hk⟩
    · exact ⟨_, a1_00EF hs hI hk⟩
    · exact ⟨_, a1_00F7 hs hI hk⟩
    · exact ⟨_, a1_00FC hs hI hk⟩
    · exact ⟨_, a1_00FF hs hI hk⟩
    · exact ⟨_, a1_0107 hs hI hk⟩
    · exact ⟨_, a1_010C hs hI hk⟩
    · exact ⟨_, a1_0111 hs hI hk⟩
    · exact ⟨_, a1_0114 hs hI hk⟩
    · exact ⟨_, a1_012E hs hI hk⟩
    · exact ⟨_, a1_0139 hs hI hk⟩
    · exact ⟨_, a1_013E hs hI hk⟩
    · exact ⟨_, a1_0155 hs hI hk⟩
    · exact ⟨_, a1_015A hs hI hk⟩
    · exact ⟨_, a1_015D hs hI hk⟩
    · exact ⟨_, a1_0160 hs hI hk⟩
    · exact ⟨_, a1_0168 hs hI hk⟩
    · exact ⟨_, a1_016D hs hI hk⟩
    · exact ⟨_, a1_0170 hs hI hk⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  | low i =>
    simp only [Pt.valid, decide_eq_true_eq] at hv
    by_cases h : i < 0xA000
    · exact ⟨_, a1_low hs h hI hk⟩
    · obtain rfl : i = 0xA000 := by omega
      exact ⟨_, a1_low_done hs hI hk⟩
  | sec i =>
    simp only [Pt.valid, decide_eq_true_eq] at hv
    by_cases h : i < 512
    · exact ⟨_, a1_sec hs h hI hk⟩
    · obtain rfl : i = 512 := by omega
      exact ⟨_, a1_sec_done hs hI hk⟩
  | zsec i =>
    simp only [Pt.valid, decide_eq_true_eq] at hv
    by_cases h : i < 512
    · exact ⟨_, a1_zsec hs h hI hk⟩
    · obtain rfl : i = 512 := by omega
      exact ⟨_, a1_zsec_done hs hI hk⟩
  | cpuid i =>
    simp only [Pt.valid, decide_eq_true_eq] at hv
    by_cases h : i < 512
    · exact ⟨_, a1_cpuid hs h hI hk⟩
    · obtain rfl : i = 512 := by omega
      exact ⟨_, a1_cpuid_done hs hI hk⟩
  | pd j o =>
    simp only [Pt.valid, pdOffs, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    obtain ⟨hj, ho⟩ := hv
    rcases ho with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, a1_pd_119 hs hj hI hk⟩
    · exact ⟨_, a1_pd_11C hs hj hI hk⟩
    · exact ⟨_, a1_pd_120 hs hj hI hk⟩
    · exact ⟨_, a1_pd_126 hs hj hI hk⟩
    · rcases a1_pd_128 hs hj hI hk with ⟨-, h⟩ | ⟨-, h⟩ <;> exact ⟨_, h⟩
  | zap j o =>
    simp only [Pt.valid, zapOffs, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    obtain ⟨hj, ho⟩ := hv
    rcases ho with rfl | rfl | rfl | rfl
    · exact ⟨_, a1_zap_143 hs hj hI hk⟩
    · exact ⟨_, a1_zap_149 hs hj hI hk⟩
    · exact ⟨_, a1_zap_14D hs hj hI hk⟩
    · rcases a1_zap_14F hs hj hI hk with ⟨-, h⟩ | ⟨-, h⟩ <;> exact ⟨_, h⟩
  | _ => simp [Pt.isA1] at hp

end A1

end Shim.Proof
