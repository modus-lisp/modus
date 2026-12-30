import Shim.Proof.C.HGen

/-!
# C: the host twins, facts of a point

`pt_inv`: what a point at a blob offset can be.  `nsh_A`: in steps 0 to 5 the bytes below 0x600000, and from 0x800000 to
0xC000000, are not shared; after the change of tables (0x15D) nothing outside the shared regions is.  `rsp_A`: the stack of
steps 0 to 5 is at 0x1010000, three words deep at most.
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

variable {H : Hw} {s0 s : S}

/-- **A point at a blob offset**, by its constructor. -/
theorem pt_inv {p : Pt} (hv : p.valid = true) {o : Nat} (ho : addrOf p = blobAt + o) :
    p = .main o ∨ (∃ i, p = .low i ∧ o = 0x3F) ∨ (∃ i, p = .sec i ∧ o = 0x93) ∨ (∃ i, p = .zsec i ∧ o = 0xA2) ∨
    (∃ i, p = .cpuid i ∧ o = 0xB4) ∨ (∃ j, p = .pd j o) ∨ (∃ j, p = .zap j o) ∨ (∃ t k, p = .take t k o) ∨
    (∃ t k b, p = .pv t k o b) ∨ (∃ t k i, p = .zpage t k i ∧ o = 0x21C) ∨ (∃ c k, p = .share c k o) ∨
    (∃ c k, p = .psc c k o) ∨ (∃ c k, p = .msr c k o) ∨ (∃ n, p = .puts n o) ∨ (∃ n, p = .putc n o) ∨
    (∃ n, p = .io n o) ∨ (∃ n, p = .exit n o) ∨ (∃ q c, p = .refuse q c o) := by
  cases p with
  | main o' => simp only [addrOf] at ho; exact .inl (by rw [show o' = o by omega])
  | low i => simp only [addrOf] at ho; exact .inr (.inl ⟨i, rfl, by omega⟩)
  | sec i => simp only [addrOf] at ho; exact .inr (.inr (.inl ⟨i, rfl, by omega⟩))
  | zsec i => simp only [addrOf] at ho; exact .inr (.inr (.inr (.inl ⟨i, rfl, by omega⟩)))
  | cpuid i => simp only [addrOf] at ho; exact .inr (.inr (.inr (.inr (.inl ⟨i, rfl, by omega⟩))))
  | pd j o' => simp only [addrOf] at ho; obtain rfl : o' = o := by omega
               exact .inr (.inr (.inr (.inr (.inr (.inl ⟨j, rfl⟩)))))
  | zap j o' => simp only [addrOf] at ho; obtain rfl : o' = o := by omega
                exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, rfl⟩))))))
  | take t k o' => simp only [addrOf] at ho; obtain rfl : o' = o := by omega
                   exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨t, k, rfl⟩)))))))
  | pv t k o' b => simp only [addrOf] at ho; obtain rfl : o' = o := by omega
                   exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨t, k, b, rfl⟩))))))))
  | zpage t k i => simp only [addrOf] at ho
                   exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨t, k, i, rfl, by omega⟩)))))))))
  | share c k o' => simp only [addrOf] at ho; obtain rfl : o' = o := by omega
                    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨c, k, rfl⟩))))))))))
  | psc c k o' => simp only [addrOf] at ho; obtain rfl : o' = o := by omega
                  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨c, k, rfl⟩)))))))))))
  | msr c k o' => simp only [addrOf] at ho; obtain rfl : o' = o := by omega
                  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨c, k, rfl⟩))))))))))))
  | puts n o' => simp only [addrOf] at ho; obtain rfl : o' = o := by omega
                 exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨n, rfl⟩)))))))))))))
  | putc n o' => simp only [addrOf] at ho; obtain rfl : o' = o := by omega
                 exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨n, rfl⟩))))))))))))))
  | io n o' => simp only [addrOf] at ho; obtain rfl : o' = o := by omega
               exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨n, rfl⟩)))))))))))))))
  | exit n o' => simp only [addrOf] at ho; obtain rfl : o' = o := by omega
                 exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨n, rfl⟩))))))))))))))))
  | refuse q c o' => simp only [addrOf] at ho; obtain rfl : o' = o := by omega
                     exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨q, c, rfl⟩))))))))))))))))
  | tail o' =>
    have hb : o' < 0x10000 := (show ∀ x ∈ tailOffs, x < 0x10000 by decide) o' (mem_of_contains (by simpa [Pt.valid] using hv))
    simp only [addrOf, low, blobAt] at ho; omega
  | kmov i => simp only [addrOf, low, blobAt] at ho; omega
  | kzero i => simp only [addrOf, low, blobAt] at ho; omega

/-- **Not shared in steps 0 to 5**: below 0x600000, and from 0x800000 to 0xC000000. -/
theorem nsh_A (hs : SF H s0) {p : Pt} (hI : Inv H s0 p s) {x : UInt64}
    (hx : x.toNat < 0x600000 ∨ (0x800000 ≤ x.toNat ∧ x.toNat < 0xC000000)) : s.st.shared x = false := by
  rw [hI.shared]; unfold sharedAt
  split
  · simp only [decide_eq_false_iff_not]; unfold SharedRegion; omega
  · cases h : s0.st.shared x
    · rfl
    · have := (hs.shared x (by omega)).mp h; omega

/-- After the change of tables, nothing outside the shared regions. -/
theorem nsh_A2 {p : Pt} (hI : Inv H s0 p s) (hp : 0x15D < posOf p) {x : UInt64} (hx : ¬ SharedRegion x.toNat) :
    s.st.shared x = false := by
  rw [hI.shared]; unfold sharedAt; rw [if_pos hp]; simpa using hx

theorem depth_le : ∀ p : Pt, depthOf p ≤ 3
  | .refuse q _ _ => by simp only [depthOf]; exact depth_le q
  | .main _ | .low _ | .sec _ | .zsec _ | .cpuid _ | .pd _ _ | .zap _ _ | .tail _ | .kmov _ | .kzero _ => by simp [depthOf]
  | .take _ _ _ | .pv _ _ _ _ | .zpage _ _ _ | .share _ _ _ | .puts _ _ | .putc _ _ | .io _ _ | .exit _ _ => by simp [depthOf]
  | .psc _ _ _ => by simp [depthOf]
  | .msr .ghcb _ _ => by simp [depthOf]
  | .msr (.psc _) _ _ => by simp [depthOf]

/-- **The stack of steps 0 to 5.** -/
theorem rsp_A {p : Pt} (hI : Inv H s0 p s) (hp : p ≠ .main 0) (ht : p.isTail = false) :
    ∃ d ≤ 3, s.reg 4 = .ofNat (0x1010000 - 8 * d) := by
  refine ⟨depthOf p, depth_le p, ?_⟩
  rw [hI.rsp hp]
  cases p <;> simp_all [rspOf, Pt.isTail, stkTop]

/-- A load of 8 bytes at RSP, in steps 0 to 5: not of shared bytes. -/
theorem nsh_stk (hs : SF H s0) {p : Pt} (hI : Inv H s0 p s) (hp : p ≠ .main 0) (ht : p.isTail = false) :
    ∀ i < 8, s.st.shared (s.reg 4 + .ofNat i) = false := by
  obtain ⟨d, hd, e⟩ := rsp_A hI hp ht
  rw [e]
  exact nsh_range (lo := 0x800000) (hi := 0xC000000) (by rw [tn (by omega)]; omega) (by rw [tn (by omega)]; omega) (by decide)
    (fun x h1 h2 => nsh_A hs hI (.inr ⟨h1, h2⟩))

end Shim.Proof.C
