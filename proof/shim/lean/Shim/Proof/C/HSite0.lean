import Shim.Proof.C.HDecE
import Shim.Proof.C.HGen

/-!
# C: the host twins, what the sites need

The conditional jumps to TERMINATE (each, taken, ends the guest; not taken, says what the check it follows found), steps that
keep the flags, where the shim's returns go, its two jumps through RAX, and the stubs.
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

variable {H : Hw} {pv : Nat → UInt64} {s0 sa t1 t2 t1' t2' : S}

theorem termT : (16787516 : UInt64).toNat ∈ termL := term_283C
theorem termS : (104508 : UInt64).toNat ∈ termL := term_1983C

theorem jz_c3 {s1 s2 : S} (z1 : s1.fl.zf = true) (z2 : s2.fl.zf = true) (h : Kd.c3.holds s1 s2) : Kd.c4.holds s1 s2 :=
  ⟨h.1, (h.2 z1 z2).1, (h.2 z1 z2).2⟩
theorem jz_c5 {s1 s2 : S} (z1 : s1.fl.zf = true) (z2 : s2.fl.zf = true) (h : Kd.c5.holds s1 s2) : Kd.eq.holds s1 s2 :=
  ⟨h.1, (h.2 z1 z2).1, (h.2 z1 z2).2⟩
theorem jz_r0j {s1 s2 : S} (z1 : s1.fl.zf = true) (z2 : s2.fl.zf = true) (h : Kd.r0j.holds s1 s2) : Kd.r0.holds s1 s2 :=
  ⟨h.1, h.2 z1 z2⟩

/-- A step that keeps RAX and RDX and whose flags are of what both runs have: kind `r0` to `r0`. -/
theorem s_flk (c : Ctx H pv t1 t2 t1' t2') {N len : Nat} {i : I} (hr : t1.rip = .ofNat N) (hN : N + len < 2 ^ 64)
    (hd : decode t1.rip t1.fetch = some (i, len)) (hi : noLoad i = true ∧ isCF i = false) (hw : ∀ q, i ≠ .wrcr 3 q)
    (hn : i ≠ .rdmsr ∧ i ≠ .vmgexit ∧ i ≠ .pvalidate) (hnw : i ≠ .wrmsr)
    (hfr : ∀ a b, exec H (t1.rip + .ofNat len) (t1.rf a b t1.fl) i =
      (exec H (t1.rip + .ofNat len) t1 i).map (fun s' => s'.rf a b s'.fl))
    (hkN : kindAt N = .r0) (hk2 : kindAt (N + len) = .r0) : Goal t1' t2' := by
  have hk := hk_at c.k hr (by omega) hkN
  obtain ⟨h2, hf⟩ := hk
  have x1 := known_exec hd hw c.h1
  have hfr' := hfr (t2.reg 0) (t2.reg 2)
  rw [← hf] at hfr'
  obtain ⟨-, hag, -, e2, ef⟩ := fr_step c.ag hd hw hn hnw c.h1 c.h2 (ldp_noLoad _ _ _ x1 hi.1) hfr'
  obtain ⟨-, s2, -⟩ := fr_self (hfr (t1.reg 0) (t1.reg 2)) x1
  refine ⟨hag, ?_⟩
  rw [nxt hr (exec_rip _ _ _ x1 hi.2) hN, hk2]
  exact ⟨by rw [e2, s2, h2], ef⟩

theorem kind_at {p : Pt} (hI : Inv H s0 p t1') : kindAt t1'.rip.toNat = kindAt (addrOf p) := by
  rw [hI.rip, tn (by have := addrOf_lt hI.valid; omega)]

theorem ne_main0 {p : Pt} (hI : Inv H s0 p t1) {o : Nat} (hr : t1.rip = .ofNat (bA o)) (ho : 0 < o ∧ bA o < 2 ^ 64) :
    p ≠ .main 0 := by
  rintro rfl
  have := rip_eq hI ho.2 hr
  simp [addrOf, bA] at this; omega

/-! ## Where the returns of steps 0 to 5 go -/

theorem ret_22F (hs : SF H s0) {p : Pt} (hI : Inv H s0 p t1) (hr : t1.rip = .ofNat (bA 0x22F)) (hk : Known H (.run t1) (.run t1')) :
    (kindAt t1'.rip.toNat).impl = true := by
  have ha := rip_eq hI (by decide) hr
  have hv := hI.valid
  ptsel hv ha
  rename_i t k
  exact impl_at (A2.take_22F hs hI hk) (by cases t <;> decide)

theorem ret_24A (hs : SF H s0) {p : Pt} (hI : Inv H s0 p t1) (hr : t1.rip = .ofNat (bA 0x24A)) (hk : Known H (.run t1) (.run t1')) :
    (kindAt t1'.rip.toNat).impl = true := by
  have ha := rip_eq hI (by decide) hr
  have hv := hI.valid
  ptsel hv ha
  rename_i c k
  exact impl_at (A2.share_24A hs hI hk) (by cases c <;> decide)

theorem ret_26E (hs : SF H s0) {p : Pt} (hI : Inv H s0 p t1) (hr : t1.rip = .ofNat (bA 0x26E)) (hk : Known H (.run t1) (.run t1')) :
    (kindAt t1'.rip.toNat).impl = true := by
  have ha := rip_eq hI (by decide) hr
  have hv := hI.valid
  ptsel hv ha
  rename_i c k
  cases c
  · exact impl_at (A2.psc_26E_t hs hI hk) (by simp only [addrOf]; decide)
  · exact impl_at (A2.psc_26E_s hs hI hk) (by simp only [addrOf]; decide)

theorem ret_28F2 (hs : SF H s0) {p : Pt} (hI : Inv H s0 p t1) (hr : t1.rip = .ofNat (bA 0x28F2)) (hk : Known H (.run t1) (.run t1')) :
    (kindAt t1'.rip.toNat).impl = true := by
  have ha := rip_eq hI (by decide) hr
  have hv := hI.valid
  ptsel hv ha
  exact impl_at (A2.exit_28F2 hs hI hk) (by simp only [addrOf]; decide)

theorem ret_29D4 (hs : SF H s0) {p : Pt} (hI : Inv H s0 p t1) (hr : t1.rip = .ofNat (bA 0x29D4)) (hk : Known H (.run t1) (.run t1')) :
    (kindAt t1'.rip.toNat).impl = true := by
  have ha := rip_eq hI (by decide) hr
  have hv := hI.valid
  ptsel hv ha
  exact impl_at (A2.puts_29D4 hs hI hk) (by decide)

/-- 0x27C, GHCB-MSR's return, with its answer in EAX and EDX: `c1` to `c1`. -/
theorem s_27C (hs : SF H s0) {p : Pt} (hI : Inv H s0 p t1) (hr : t1.rip = .ofNat (bA 0x27C)) (c : Ctx H pv t1 t2 t1' t2')
    (hd : decode t1.rip t1.fetch = some (.k .ret, 1)) : Goal t1' t2' := by
  have ha := rip_eq hI (by decide) hr
  have hv := hI.valid
  ptsel hv ha
  rename_i c' k
  refine keep_site c hd (by simp) (by simp) (by simp) (fun x => ld_ret hs hI (by simp) rfl x) (fun _ _ _ => fr_ret)
    .c1 .c1 hr (by decide) (by decide) (by decide) (fun _ _ h => h) (fun _ => ?_)
  cases c'
  · rw [kind_at (A2.msr_27C_p hs hI c.h1)]; simp only [addrOf]; decide
  · rw [kind_at (A2.msr_27C_g hs hI c.h1)]; simp only [addrOf]; decide

/-- 0x28DF, IO-INFO's return, with the GHCB's words in RAX: `r0` to `r0`. -/
theorem s_28DF (hs : SF H s0) {p : Pt} (hI : Inv H s0 p t1) (hr : t1.rip = .ofNat (bA 0x28DF)) (c : Ctx H pv t1 t2 t1' t2')
    (hd : decode t1.rip t1.fetch = some (.k .ret, 1)) : Goal t1' t2' := by
  have ha := rip_eq hI (by decide) hr
  have hv := hI.valid
  ptsel hv ha
  refine keep_site c hd (by simp) (by simp) (by simp) (fun x => ld_ret hs hI (by simp) rfl x) (fun _ _ _ => fr_ret)
    .r0 .r0 hr (by decide) (by decide) (by decide) (fun _ _ h => h) (fun _ => ?_)
  rw [kind_at (A2.io_28DF hs hI c.h1)]; simp only [addrOf]; decide

/-- 0x1DA, JMP RAX to the last step. -/
theorem s_1DA (hs : SF H s0) {p : Pt} (hI : Inv H s0 p t1) (hr : t1.rip = .ofNat (bA 0x1DA)) (c : Ctx H pv t1 t2 t1' t2')
    (hd : decode t1.rip t1.fetch = some (.jmpR 0, 2)) : Goal t1' t2' := by
  have ha := rip_eq hI (by decide) hr
  have hv := hI.valid
  ptsel hv ha
  have x1 := known_exec hd (by simp) c.h1
  exact gen_step c.ag c.k (by rw [hr, tn (by decide)]; decide) hd (by simp) (by simp) c.h1 c.h2 (ldp_noLoad _ _ _ x1 rfl)
    (.inl (impl_at (a3_01DA hs hI c.h1) (by decide)))

/-- 0x9039 of the last step, JMP RAX to the kernel. -/
theorem s_9039 (hs : SF H s0) {p : Pt} (hI : Inv H s0 p t1) (hr : t1.rip = .ofNat (low 0x9039)) (c : Ctx H pv t1 t2 t1' t2')
    (hd : decode t1.rip t1.fetch = some (.jmpR 0, 2)) : Goal t1' t2' := by
  have ha := rip_eq hI (by decide) hr
  have hv := hI.valid
  have e : p = .tail 0x9039 := by
    cases p <;> simp only [addrOf, low, blobAt] at ha <;> try omega
    all_goals (try (rename_i o'; have : o' = 0x9039 := by omega
                    subst this; rfl))
    all_goals (rename_i i; simp [Pt.valid, kernelSize] at hv <;> omega)
  subst e
  have x1 := known_exec hd (by simp) c.h1
  exact gen_step c.ag c.k (by rw [hr, tn (by decide)]; decide) hd (by simp) (by simp) c.h1 c.h2 (ldp_noLoad _ _ _ x1 rfl)
    (.inl (by rw [(a3_9039 hs hI c.h1).rip, tn (by decide)]; decide))

/-! ## STOP's returns, and the stubs -/

theorem retS_go {next : UInt64} (hb : Shim.Stop.Base H sa t1) {r : Nat} {l : List Nat} (hk : Shim.Stop.Stk t1 (r :: l))
    (hl : (r :: l).length ≤ 3) (hr : r < 2 ^ 64) (x : exec H next t1 (.k .ret) = some t1') : t1'.rip.toNat = r := by
  rw [(Shim.Stop.ret_post hb hk (by simp at hl; omega)).1, Option.some.injEq] at x
  subst x; exact tn hr

/-- A stub's first instruction, MOV AL, v. -/
theorem s_st0 (hA : Armed H t1) {v : Nat} (hr : t1.rip = .ofNat (0x19000 + 7 * v)) (hv : v < 256) (c : Ctx H pv t1 t2 t1' t2') :
    Goal t1' t2' := by
  have hf := Shim.Stop.fetch_ov hA hr (by omega) (by unfold stoppingAt low; omega) (n := 2)
  have hd := (dec_of (s := t1) (L := Shim.Stop.codeL (0x19000 + 7 * v) 2) (by simp [Shim.Stop.codeL])
    (fun i hi => fetch_getD hf hi) (by rw [hr, Shim.Stop.codeL_stub0 hv]; exact Shim.Stop.dec_stub0 v)).2
  exact s_stub0 c hr (by omega) hd (by rw [show 0x19000 + 7 * v + 2 = 0x19002 + 7 * v by omega]; exact kind_stub1 v hv)

/-- Its second, JMP STOP. -/
theorem s_st1 (hA : Armed H t1) {v : Nat} (hr : t1.rip = .ofNat (0x19002 + 7 * v)) (hv : v < 256) (c : Ctx H pv t1 t2 t1' t2') :
    Goal t1' t2' := by
  have hf := Shim.Stop.fetch_ov hA hr (by omega) (by unfold stoppingAt low; omega) (n := 5)
  have hd := (dec_of (s := t1) (L := Shim.Stop.codeL (0x19002 + 7 * v) 5) (by simp [Shim.Stop.codeL])
    (fun i hi => fetch_getD hf hi) (by rw [hr, Shim.Stop.codeL_stub1 hv]; exact Shim.Stop.dec_stub1 hv)).2
  exact keep_site c hd (by simp) (by simp) (by simp) (fun x => ldp_noLoad _ _ _ x rfl) (fun _ _ _ => fr_jmp _) .xa .xa hr
    (by omega) (kind_stub1 v hv) (by decide) (fun _ _ h => h) (fun x => by rw [jmp_rip x]; decide)

end Shim.Proof.C
