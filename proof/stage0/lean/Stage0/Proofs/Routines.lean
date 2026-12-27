import Stage0.Proofs.Safe

/-!
# The routines after the compiled code

What each of the few instructions the compiled code calls for its primitives does, on the CPU, from its first instruction to after
its `ret`; and the stop, which never leaves its last two.
-/

namespace Stage0.Proofs
open Snpfw Snpfw.Fwl

set_option autoImplicit false
set_option linter.unusedVariables false

variable {H : Hw}

/-! ## What may be touched -/

/-- The `n` bytes at `a` may be loaded, or stored if `w`. -/
def Acc (c : C) (a : UInt64) (n : Nat) (w : Bool) : Prop := ∀ i < n, AOK ⟨a + .ofNat i, w, c.st.rmp (pageOf (a + .ofNat i))⟩

theorem Acc.bound {c : C} {a : UInt64} {n : Nat} {w : Bool} (h : Acc c a n w) (h0 : 0 < n) (hn : n ≤ 8) :
    a.toNat + n ≤ 2 ^ 32 ∧ ∀ i < n, (a + .ofNat i : UInt64).toNat = a.toNat + i := by
  have b : ∀ i < n, (a + .ofNat i : UInt64).toNat < 0xFFFFFF20 := fun i hi => by
    have := h i hi
    unfold AOK In at this
    simp only at this; omega
  have b0 := b 0 h0
  rw [show a + .ofNat 0 = a from UInt64.add_zero a] at b0
  have o : ∀ i < n, (a + .ofNat i : UInt64).toNat = a.toNat + i := fun i hi => by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
  have := b (n - 1) (by omega)
  rw [o _ (by omega)] at this
  exact ⟨by omega, o⟩

theorem Acc.fine {c : C} (inv : Inv H c) {a : UInt64} {n : Nat} {w : Bool} (h : Acc c a n w) (h0 : 0 < n) (hn : n ≤ 8) : Stage0.fine c.st a n = true := by
  obtain ⟨b, o⟩ := h.bound h0 hn
  refine fine_of b fun i hi => ?_
  have := h i hi
  have oi := o i hi
  rcases this with h' | h'
  · exact .inl ((inv.shared _ (by omega)).mpr (by unfold In at *; simp only at h'; omega))
  · exact .inr h'.1

theorem Acc.place {c : C} {a : UInt64} {n : Nat} {w : Bool} (h : Acc c a n w) (h0 : 0 < n) (hn : n ≤ 8) :
    ∀ i < n, ¬ Secret (a + .ofNat i : UInt64).toNat ∧ ¬ In 0x808000 0x8000 (a + .ofNat i) ∧ (w = true → Free (a + .ofNat i)) := by
  intro i hi
  have := h i hi
  unfold AOK at this
  unfold Secret Free
  unfold In at *
  cases w <;> simp only [Bool.false_eq_true, false_implies, true_implies, and_true, false_and, true_and, or_false, reduceCtorEq] at this ⊢ <;> omega

theorem Acc.below {c : C} {a : UInt64} {n : Nat} (h : Acc c a n true) (h0 : 0 < n) (hn : n ≤ 8) : a.toNat + n ≤ Rom.base := by
  have o := (h.bound h0 hn).2
  have p := (h.place h0 hn (n - 1) (by omega)).2.2 rfl
  have := h (n - 1) (by omega)
  rw [show n = n - 1 + 1 by omega]
  have o' := o (n - 1) (by omega)
  unfold AOK In at this
  simp only [Bool.true_eq_false, false_and, or_false] at this
  unfold Rom.base; omega

/-! ## Back from a routine -/

/-- `c'` is `c` after a routine that leaves the memory `m`: back at the address that was at RSP. -/
structure Back (c c' : C) (m : UInt64 → UInt8) : Prop where
  rip : c'.rip = (rd m (c.reg 4)).toNat
  sp : c'.reg 4 = c.reg 4 + 8
  regs : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 4 → c'.reg r = c.reg r
  mem : c'.st.mem = m
  shared : c'.st.shared = c.st.shared

/-- `ret`. -/
theorem ret_go (hp : 32 ≤ H.cpos) {n k : Nat} {c : C} (inv : Inv H c) (hr : c.rip = Rom.base + k) (hk : k < 0x10000) (hd : At H k (.known .ret) 1) (hs : Stk (c.reg 4))
    (h : ∀ c', Inv H c' → c'.rip = (rd c.st.mem (c.reg 4)).toNat → c'.reg = (c.set 4 (c.reg 4 + 8)).reg → c'.st.mem = c.st.mem → c'.st.shared = c.st.shared →
      c'.st.rmp = c.st.rmp → c'.st.trace = c.st.trace → Safe H n (.high c')) : Safe H n (.high c) := by
  have e : ({ c with rip := Rom.base + k + 1 } : C).load64 (c.reg 4) = some (rd c.st.mem (c.reg 4), loaded { c with rip := Rom.base + k + 1 } (c.reg 4) 8) :=
    load_mine (c := { c with rip := Rom.base + k + 1 }) (inv.regs rfl rfl rfl) hs.mine
  refine high_go hp (F := fun _ => { (loaded { c with rip := Rom.base + k + 1 } (c.reg 4) 8).set 4 (c.reg 4 + 8) with rip := (rd c.st.mem (c.reg 4)).toNat })
    inv hr hk hd (fun u => ?_) fun u => ?_
  · show Option.map _ (({ c with rip := Rom.base + k + 1 } : C).load64 (c.reg 4)) = _
    rw [e]; rfl
  · refine h _ ?_ rfl rfl rfl rfl rfl rfl
    exact ((inv.regs (c' := { c with rip := Rom.base + k + 1 }) rfl rfl rfl).loaded hs.mine).regs rfl rfl rfl

/-- `c` with another RIP, registers, flags, MSR and memory. -/
def cpu (c : C) (k : Nat) (r : Nat → UInt64) (f : Bool × Bool) (msr : UInt64) (s : St) : C := ⟨Rom.base + k, r, f.1, f.2, msr, c.cr3, c.idtr, s⟩

theorem mk_step (hp : 32 ≤ H.cpos) {n k len : Nat} {c : C} (i : I) {r : Nat → UInt64} (r' : Nat → UInt64) {f : Bool × Bool} (f' : Bool × Bool → Bool × Bool) {m : UInt64} (m' : UInt64)
    {s : St} (s' : St)
    (inv : Inv H (cpu c (10502 + k) r f m s)) (hk : k ≤ 114) (hd : ∀ rest, decode64 (Rom.base + (10502 + k)) ((bytes routines).drop k ++ rest) = some (i, len))
    (hx : ∀ u, exec H (Rom.base + (10502 + k) + len) u (cpu c (10502 + k) r f m s) i = some (cpu c (10502 + (k + len)) r' (f' u) m' s'))
    (h : ∀ u, Safe H n (.high (cpu c (10502 + (k + len)) r' (f' u) m' s'))) : Safe H (n + 1) (.high (cpu c (10502 + k) r f m s)) :=
  high_step hp inv rfl (by omega) (rout_dec H hk hd) hx h

theorem mk_go (hp : 32 ≤ H.cpos) {n k len : Nat} {c : C} (i : I) {r : Nat → UInt64} (r' : Nat → UInt64) {f : Bool × Bool} (f' : Bool × Bool → Bool × Bool) {m : UInt64} (m' : UInt64)
    {s : St} (s' : St)
    (inv : Inv H (cpu c (10502 + k) r f m s)) (hk : k ≤ 114) (hd : ∀ rest, decode64 (Rom.base + (10502 + k)) ((bytes routines).drop k ++ rest) = some (i, len))
    (hx : ∀ u, exec H (Rom.base + (10502 + k) + len) u (cpu c (10502 + k) r f m s) i = some (cpu c (10502 + (k + len)) r' (f' u) m' s'))
    (h : ∀ u, Safe H n (.high (cpu c (10502 + (k + len)) r' (f' u) m' s'))) : Safe H n (.high (cpu c (10502 + k) r f m s)) :=
  (mk_step hp i r' f' m' s' inv hk hd hx h).pred

theorem mk_self {c : C} {k : Nat} (h : c.rip = Rom.base + k) : c = cpu c k c.reg (c.zf, c.cf) c.msr c.st := by
  cases c; cases h; rfl

/-- The invariant is about none of what `cpu` changes but the memory. -/
theorem Inv.to {c : C} (inv : Inv H c) (k : Nat) (r : Nat → UInt64) (f : Bool × Bool) (msr : UInt64) : Inv H (cpu c k r f msr c.st) := inv.regs rfl rfl rfl

/-! ## The routines -/

theorem load8_go (hp : 32 ≤ H.cpos) {n : Nat} {c : C} (inv : Inv H c) (hr : c.rip = Rom.base + 10567) (hs : Stk (c.reg 4)) (ha : Acc c (c.reg 7) 1 false)
    (h : ∀ c', Inv H c' → Back c c' c.st.mem → c'.st.rmp = c.st.rmp → c'.st.trace = c.st.trace → c'.reg 0 = (Prim.byteSeen c.st (c.reg 7)).toUInt64 → Safe H n (.high c')) :
    Safe H n (.high c) := by
  let c1 := { c with rip := Rom.base + 10567 + 4 }
  have e : c1.load8 (c.reg 7) = some ((Prim.byteSeen c.st (c.reg 7)).toUInt64, loaded c1 (c.reg 7) 1) := by
    unfold C.load8
    rw [show Stage0.fine c1.st (c.reg 7) 1 = true from ha.fine inv (by decide) (by decide), ite_eq_left rfl]; rfl
  refine high_go hp (F := fun _ => (loaded c1 (c.reg 7) 1).set 0 (Prim.byteSeen c.st (c.reg 7)).toUInt64) inv hr (by decide)
    (rout_dec H (k := 65) (i := .known .loadZx8) (len := 4) (by decide) fun _ => rfl) (fun u => ?_) fun u => ?_
  · show Option.map _ (c1.load8 (c.reg 7)) = _
    rw [e]; rfl
  · have inv1 : Inv H ((loaded c1 (c.reg 7) 1).set 0 (Prim.byteSeen c.st (c.reg 7)).toUInt64) := by
      refine inv.next rfl rfl (fun _ _ => rfl) (fun _ h => h) rfl ⟨_, rfl, fun x hx _ => ?_⟩
      obtain ⟨i, hi, rfl⟩ := mem_touch hx
      exact (ha.place (by decide) (by decide) i hi).1
    refine ret_go hp inv1 (k := 10502 + 69) rfl (by decide) (rout_dec H (k := 69) (by decide) fun _ => rfl) hs fun c' i' r1 r2 m sh rm tr => ?_
    refine h c' i' ⟨r1, by rw [r2]; rfl, fun r h0 _ _ h4 => ?_, m, sh⟩ rm tr (by rw [r2]; rfl)
    rw [r2]; simp only [C.set, h0, h4, ite_false]; rfl

/-- Memory after `store8 a v`. -/
def wr8 (m : UInt64 → UInt8) (a v : UInt64) : UInt64 → UInt8 := fun x => if x == a then v.toUInt8 else m x

theorem store8_go (hp : 32 ≤ H.cpos) {n : Nat} {c : C} (inv : Inv H c) (hr : c.rip = Rom.base + 10572) (hs : Stk (c.reg 4)) (ha : Acc c (c.reg 7) 1 true)
    (h : ∀ c', Inv H c' → Back c c' (wr8 c.st.mem (c.reg 7) (c.reg 6)) → c'.st.rmp = c.st.rmp → c'.st.trace = c.st.trace ++ [.store (c.reg 7) 1] → Safe H n (.high c')) :
    Safe H n (.high c) := by
  let c1 := { c with rip := Rom.base + 10572 + 3 }
  let c2 : C := { c1 with st := { c.st with mem := wr8 c.st.mem (c.reg 7) (c.reg 6), trace := c.st.trace ++ [.store (c.reg 7) 1], seen := c.st.seen ++ Prim.touch c.st true (c.reg 7) 1 } }
  have pl := ha.place (by decide) (by decide) 0 (by decide)
  rw [show c.reg 7 + .ofNat 0 = c.reg 7 from UInt64.add_zero _] at pl
  have e : c1.store8 (c.reg 7) (c.reg 6) = some c2 := by
    unfold C.store8
    rw [show Stage0.fine c1.st (c.reg 7) 1 = true from ha.fine inv (by decide) (by decide), decide_eq_true (ha.below (by decide) (by decide))]; rfl
  refine high_go hp (F := fun _ => c2) inv hr (by decide)
    (rout_dec H (k := 70) (i := .known .store8Rdi) (len := 3) (by decide) fun _ => rfl) (fun u => e) fun u => ?_
  have inv1 : Inv H c2 := by
    refine inv.next rfl rfl (fun x hx => ?_) (fun _ h => h) rfl ⟨_, rfl, fun x hx hw => ?_⟩
    · show (if x == c.reg 7 then _ else _) = _
      rw [ite_eq_right]
      intro e; rw [beq_iff_eq] at e; subst e; exact hx (pl.2.2 rfl)
    · obtain ⟨i, _, rfl⟩ := mem_touch hx; cases hw
  refine ret_go hp inv1 (k := 10502 + 73) rfl (by decide) (rout_dec H (k := 73) (by decide) fun _ => rfl) hs fun c' i' r1 r2 m sh rm tr => ?_
  refine h c' i' ⟨r1, by rw [r2]; rfl, fun r h0 _ _ h4 => ?_, m, sh⟩ rm tr
  rw [r2]; simp only [C.set, h4, ite_false]; rfl

theorem store64_go (hp : 32 ≤ H.cpos) {n : Nat} {c : C} (inv : Inv H c) (hr : c.rip = Rom.base + 10576) (hs : Stk (c.reg 4)) (ha : Acc c (c.reg 7) 8 true)
    (h : ∀ c', Inv H c' → Back c c' (wr c.st.mem (c.reg 7) (c.reg 6)) → c'.st.rmp = c.st.rmp → c'.st.trace = c.st.trace ++ [.store (c.reg 7) 8] → Safe H n (.high c')) :
    Safe H n (.high c) := by
  let c1 := { c with rip := Rom.base + 10576 + 3 }
  obtain ⟨b, o⟩ := ha.bound (by decide) (by decide)
  have pl := ha.place (by decide) (by decide)
  have e : c1.store64 (c.reg 7) (c.reg 6) = some (stored c1 (c.reg 7) (c.reg 6)) := by
    unfold C.store64
    rw [show Stage0.fine c1.st (c.reg 7) 8 = true from ha.fine inv (by decide) (by decide), decide_eq_true (ha.below (by decide) (by decide))]; rfl
  refine high_go hp (F := fun _ => stored c1 (c.reg 7) (c.reg 6)) inv hr (by decide)
    (rout_dec H (k := 74) (i := .known .storeRdi) (len := 3) (by decide) fun _ => rfl) (fun u => e) fun u => ?_
  have inv1 : Inv H (stored c1 (c.reg 7) (c.reg 6)) := by
    refine inv.next rfl rfl (fun x hx => wr_off (by omega) ?_) (fun _ h => h) rfl ⟨_, rfl, fun x hx hw => ?_⟩
    · refine Classical.byContradiction fun hn => hx ?_
      have := (pl (x.toNat - (c.reg 7).toNat) (by omega)).2.2 rfl
      rwa [show c.reg 7 + UInt64.ofNat (x.toNat - (c.reg 7).toNat) = x by
        apply UInt64.toNat_inj.mp; rw [o _ (by omega)]; omega] at this
    · obtain ⟨i, _, rfl⟩ := mem_touch hx; cases hw
  refine ret_go hp inv1 (k := 10502 + 77) rfl (by decide) (rout_dec H (k := 77) (by decide) fun _ => rfl) hs fun c' i' r1 r2 m sh rm tr => ?_
  refine h c' i' ⟨r1, by rw [r2]; rfl, fun r h0 _ _ h4 => ?_, m, sh⟩ rm tr
  rw [r2]; simp only [C.set, h4, ite_false]; rfl

/-- The two halves of an MSR's value, put together. -/
theorem halves (v : UInt64) : (v >>> (32 : UInt64)) <<< (32 : UInt64) ||| low32 v = v := by
  apply UInt64.toNat_inj.mp
  unfold low32
  have hv := v.toNat_lt
  have h1 : ((v >>> (32 : UInt64)) <<< (32 : UInt64)).toNat = 2 ^ 32 * (v.toNat / 2 ^ 32) := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  have h2 : (v &&& 0xFFFFFFFF).toNat = v.toNat % 2 ^ 32 := by
    rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [UInt64.toNat_or, h1, h2, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]; omega

theorem msr_ok : low32 0xC0010130 = 0xC0010130 := by decide

theorem vmgexit_go (hp : 32 ≤ H.cpos) {n : Nat} {c : C} (inv : Inv H c) (hr : c.rip = Rom.base + 10502) (hs : Stk (c.reg 4))
    (h : ∀ c' q, Inv H c' → Back c c' c.st.mem → c'.st.rmp = c.st.rmp → c'.st.trace = c.st.trace ++ [.msr q] → c'.reg 0 = c.st.host c.st.nexit → Safe H n (.high c')) :
    Safe H n (.high c) := by
  let a := c.reg 7
  let q := ((a >>> (32 : UInt64)) <<< (32 : UInt64)) ||| low32 a
  let v := c.st.host c.st.nexit
  let s1 : St := { c.st with nexit := c.st.nexit + 1, trace := c.st.trace ++ [.msr q] }
  have inv1 : ∀ k r f m, Inv H (cpu c k r f m s1) := fun k r f m => inv.next rfl rfl (fun _ _ => rfl) (fun _ h => h) rfl ⟨[], (List.append_nil _).symm, fun _ h => nomatch h⟩
  let r1 := updN c.reg 0 a
  let r2 := updN r1 2 a
  let r3 := updN r2 2 (a >>> (32 : UInt64))
  let r4 := updN r3 1 0xC0010130
  let r5 := updN (updN r4 0 (low32 v)) 2 (v >>> (32 : UInt64))
  let r6 := updN r5 1 (low32 v)
  let r7 := updN r6 0 (v >>> (32 : UInt64))
  let r8 := updN r7 0 ((v >>> (32 : UInt64)) <<< (32 : UInt64))
  let r9 := updN r8 0 ((v >>> (32 : UInt64)) <<< (32 : UInt64) ||| low32 v)
  rw [mk_self hr]
  refine mk_go hp (k := 0) (len := 3) (.known (.movRR 0 7)) r1 (fun _ => (c.zf, c.cf)) c.msr c.st (inv.to ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun _ => ?_
  refine mk_go hp (len := 3) (.known (.movRR 2 7)) r2 (fun _ => (c.zf, c.cf)) c.msr c.st (inv.to ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun _ => ?_
  refine mk_go hp (len := 4) (.known (.shrImm 2 32)) r3 id c.msr c.st (inv.to ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun u => ?_
  refine mk_go hp (len := 5) (.known (.movR32Imm 1 0xC0010130)) r4 (fun _ => u) c.msr c.st (inv.to ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun _ => ?_
  refine mk_go hp (len := 2) .wrmsr r4 (fun _ => u) q c.st (inv.to ..) (by decide) (fun _ => rfl) (fun _ => ite_eq_left msr_ok) fun _ => ?_
  refine mk_go hp (len := 4) .vmgexit r4 (fun _ => u) v s1 (inv.to ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun _ => ?_
  refine mk_go hp (len := 2) .rdmsr r5 (fun _ => u) v s1 (inv1 ..) (by decide) (fun _ => rfl) (fun _ => ite_eq_left msr_ok) fun _ => ?_
  refine mk_go hp (len := 3) (.known (.movRR 1 0)) r6 (fun _ => u) v s1 (inv1 ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun _ => ?_
  refine mk_go hp (len := 3) (.known (.movRR 0 2)) r7 (fun _ => u) v s1 (inv1 ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun _ => ?_
  refine mk_go hp (len := 4) (.shlImm 0 32) r8 id v s1 (inv1 ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun u => ?_
  refine mk_go hp (len := 3) (.known (.alu .or)) r9 id v s1 (inv1 ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun u => ?_
  refine ret_go hp (inv1 ..) (k := 10502 + 36) rfl (by decide) (rout_dec H (k := 36) (by decide) fun _ => rfl) hs fun c' i' e1 e2 m sh rm tr => ?_
  refine h c' q i' ⟨e1, by rw [e2]; rfl, fun r h0 h1 h2 h4 => ?_, m, sh⟩ rm tr (by rw [e2]; exact halves v)
  rw [e2]
  show (if r = 4 then _ else r9 r) = _
  simp only [r9, r8, r7, r6, r5, r4, r3, r2, r1, updN, h0, h1, h2, h4, ite_false]

theorem low32_idem (v : UInt64) : low32 (low32 v) = low32 v := by
  unfold low32; rw [UInt64.and_assoc, UInt64.and_self]

/-- What PVALIDATE's routine answers: a code; or 0x100, if the page was validated before; or 0. -/
def pvAnswer (w : UInt64) (old : Bool) : UInt64 := if low32 w ≠ 0 then low32 w else if old = true then 0x100 else 0
/-- And the RMP after it. -/
def pvRmp (w : UInt64) (old : UInt64 → Bool) (a : UInt64) : UInt64 → Bool :=
  if low32 w ≠ 0 ∨ old a = true then old else fun g => g == a || old g

/-- PVALIDATE of a page not asked for before.  `w` is what the host makes of it: a code, or nothing. -/
theorem pvalidate_go (hp : 32 ≤ H.cpos) {n : Nat} {c : C} (inv : Inv H c) (hr : c.rip = Rom.base + 10539) (hs : Stk (c.reg 4))
    (h2 : c.reg 2 = 1) (h6 : c.reg 6 = 0) (hpage : c.reg 7 &&& 0xFFF = 0) (h32 : (c.reg 7).toNat < 2 ^ 32) (hsh : c.st.shared (c.reg 7) = false)
    (hnew : Ev.pvalidate (c.reg 7) 0 1 ∉ c.st.trace)
    (h : ∀ c' w, Inv H c' → Back c c' c.st.mem → c'.st.trace = c.st.trace ++ [.pvalidate (c.reg 7) 0 1] →
      c'.st.rmp = pvRmp w c.st.rmp (c.reg 7) → c'.reg 0 = pvAnswer w (c.st.rmp (c.reg 7)) → Safe H n (.high c')) :
    Safe H n (.high c) := by
  let a := c.reg 7
  let w := H.pvalidate c.st.trace.length
  let s1 : St := { c.st with trace := c.st.trace ++ [.pvalidate a 0 1], rmp := pvRmp w c.st.rmp a }
  let v := if low32 w ≠ 0 then low32 w else 0
  let cf := fun u : Bool × Bool => if low32 w ≠ 0 then u else (u.1, c.st.rmp a)
  have inv1 : ∀ k r f m, Inv H (cpu c k r f m s1) := fun k r f m => inv.next rfl rfl (fun _ _ => rfl) (fun p h => by
    show pvRmp w c.st.rmp a p = true
    unfold pvRmp; split
    · exact h
    · show (p == a || c.st.rmp p) = true
      rw [h, Bool.or_true]) rfl ⟨[], (List.append_nil _).symm, fun _ h => nomatch h⟩
  let r1 := updN c.reg 0 a
  let r2 := updN r1 1 (low32 (c.reg 6))
  let r3 := updN r2 0 v
  have lv : low32 v = v := by
    simp only [v]; split
    · exact low32_idem _
    · rfl
  let r4 := updN r3 0 (low32 v)
  rw [mk_self hr]
  refine mk_go hp (k := 37) (len := 3) (.known (.movRR 0 7)) r1 (fun _ => (c.zf, c.cf)) c.msr c.st (inv.to ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun _ => ?_
  refine mk_go hp (len := 2) (.known (.movR32 1 6)) r2 (fun _ => (c.zf, c.cf)) c.msr c.st (inv.to ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun _ => ?_
  refine mk_go hp (len := 4) .pvalidate r3 cf c.msr s1 (inv.to ..) (by decide) (fun _ => rfl) (fun u => ?_) fun u => ?_
  · have g : (a &&& 0xFFF = 0 ∧ a.toNat < 2 ^ 32 ∧ low32 (r2 1) = 0 ∧ low32 (r2 2) = 1 ∧ c.st.shared a = false ∧ c.st.trace.all (· ≠ .pvalidate a 0 1) = true) := by
      refine ⟨hpage, h32, ?_, ?_, hsh, ?_⟩
      · show low32 (low32 (c.reg 6)) = 0; rw [h6]; rfl
      · show low32 (c.reg 2) = 1; rw [h2]; rfl
      · rw [List.all_eq_true]; intro e he; rw [decide_eq_true_eq]; rintro rfl; exact hnew he
    refine (ite_eq_left g).trans ?_
    by_cases hw : low32 w ≠ 0
    · refine (ite_eq_left hw).trans ?_
      simp only [s1, pvRmp, r3, v, cf, ite_eq_left hw, ite_eq_left (Or.inl hw : low32 w ≠ 0 ∨ c.st.rmp a = true)]; rfl
    · refine (ite_eq_right hw).trans ?_
      by_cases hb : c.st.rmp a = true
      · refine (ite_eq_left hb).trans ?_
        simp only [s1, pvRmp, r3, v, cf, ite_eq_right hw, ite_eq_left (Or.inr hb : low32 w ≠ 0 ∨ c.st.rmp a = true)]
        simp only [hb]; rfl
      · refine (ite_eq_right hb).trans ?_
        have hb' : c.st.rmp a = false := by simpa using hb
        simp only [s1, pvRmp, r3, v, cf, ite_eq_right hw, ite_eq_right (fun h => h.elim hw hb : ¬ (low32 w ≠ 0 ∨ c.st.rmp a = true))]
        simp only [hb']; rfl
  refine mk_go hp (len := 2) (.known (.movR32 0 0)) r4 (fun _ => cf u) c.msr s1 (inv1 ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun _ => ?_
  have fin : ∀ k (r : Nat → UInt64) f, k ≤ 114 → (∀ rest, decode64 (Rom.base + (10502 + k)) ((bytes routines).drop k ++ rest) = some (.known .ret, 1)) →
      (∀ q, q ≠ 0 → q ≠ 1 → r q = c.reg q) → r 0 = pvAnswer w (c.st.rmp a) → Safe H n (.high (cpu c (10502 + k) r f c.msr s1)) := by
    intro k r f hk hd hr h0
    have r4 : r 4 = c.reg 4 := hr 4 (by decide) (by decide)
    refine ret_go hp (inv1 ..) (k := 10502 + k) rfl (by omega) (rout_dec H hk hd) (by show Stk (r 4); rw [r4]; exact hs) fun c' i' e1 e2 m sh rm tr => ?_
    refine h c' w i' ⟨?_, ?_, fun q h0 h1 _ h4 => ?_, m, sh⟩ tr rm (by rw [e2]; exact h0)
    · rw [e1]; show (rd c.st.mem (r 4)).toNat = _; rw [r4]
    · rw [e2]; show r 4 + 8 = _; rw [r4]
    · rw [e2]; show (if q = 4 then _ else r q) = _; rw [ite_eq_right h4]; exact hr q h0 h1
  have rs : ∀ q, q ≠ 0 → q ≠ 1 → r4 q = c.reg q := fun q h0 h1 => by simp only [r4, r3, r2, r1, updN, h0, h1, ite_false]
  have r0 : r4 0 = v := lv
  -- `jb`: CF says it was validated before
  cases hcb : (cf u).2 with
  | false =>
    refine high_go hp (k := 10502 + 48) (len := 2) (i := .known (.jb ((Rom.base + (10502 + 51) : Nat) : Int))) (F := fun _ => cpu c (10502 + 50) r4 (cf u) c.msr s1)
      (inv1 ..) rfl (by decide) (rout_dec H (by decide) fun _ => rfl) (fun _ => ?_) fun _ => ?_
    · show some ({ cpu c (10502 + 48) r4 (cf u) c.msr s1 with rip := if (cf u).2 = true then _ else _ } : C) = _
      rw [hcb]; rfl
    · refine fin 50 r4 _ (by decide) (fun _ => rfl) rs ?_
      rw [r0]; unfold pvAnswer
      simp only [cf] at hcb
      by_cases hw : low32 w ≠ 0
      · simp only [v, ite_eq_left hw]
      · rw [ite_eq_right hw] at hcb
        have hcb : c.st.rmp a = false := hcb
        simp only [v, ite_eq_right hw, hcb]; rfl
  | true =>
    refine high_go hp (k := 10502 + 48) (len := 2) (i := .known (.jb ((Rom.base + (10502 + 51) : Nat) : Int))) (F := fun _ => cpu c (10502 + 51) r4 (cf u) c.msr s1)
      (inv1 ..) rfl (by decide) (rout_dec H (by decide) fun _ => rfl) (fun _ => ?_) fun _ => ?_
    · show some ({ cpu c (10502 + 48) r4 (cf u) c.msr s1 with rip := if (cf u).2 = true then _ else _ } : C) = _
      rw [hcb]; rfl
    refine mk_go hp (len := 2) (.known .testEax) r4 (fun _ => (low32 v == 0, false)) c.msr s1 (inv1 ..) (by decide) (fun _ => rfl) (fun _ => ?_) fun _ => ?_
    · show some (cpu c (10502 + (51 + 2)) r4 (low32 (low32 v) == 0, false) c.msr s1) = _
      rw [low32_idem]
    by_cases hw : low32 w ≠ 0
    · have z : (low32 v == 0) = false := by rw [lv, beq_eq_false_iff_ne]; simp only [v, ite_eq_left hw]; exact hw
      refine high_go hp (k := 10502 + 53) (len := 6) (i := .known (.jcc .nz ((Rom.base + (10502 + 64) : Nat) : Int))) (F := fun _ => cpu c (10502 + 64) r4 (low32 v == 0, false) c.msr s1)
        (inv1 ..) rfl (by decide) (rout_dec H (by decide) fun _ => rfl) (fun _ => ?_) fun _ => ?_
      · show some ({ cpu c (10502 + 53) r4 (low32 v == 0, false) c.msr s1 with rip := if (low32 v == 0) = true then _ else _ } : C) = _
        rw [z]; rfl
      · refine fin 64 r4 _ (by decide) (fun _ => rfl) rs ?_
        rw [r0]; unfold pvAnswer; simp only [v, ite_eq_left hw]
    · have z : (low32 v == 0) = true := by rw [lv, beq_iff_eq]; simp only [v, ite_eq_right hw]
      have hb : c.st.rmp a = true := by simp only [cf, ite_eq_right hw] at hcb; exact hcb
      refine high_go hp (k := 10502 + 53) (len := 6) (i := .known (.jcc .nz ((Rom.base + (10502 + 64) : Nat) : Int))) (F := fun _ => cpu c (10502 + 59) r4 (low32 v == 0, false) c.msr s1)
        (inv1 ..) rfl (by decide) (rout_dec H (by decide) fun _ => rfl) (fun _ => ?_) fun _ => ?_
      · show some ({ cpu c (10502 + 53) r4 (low32 v == 0, false) c.msr s1 with rip := if (low32 v == 0) = true then _ else _ } : C) = _
        rw [z]; rfl
      refine mk_go hp (len := 5) (.known (.movR32Imm 0 0x100)) (updN r4 0 0x100) (fun _ => (low32 v == 0, false)) c.msr s1 (inv1 ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun _ => ?_
      refine fin 64 _ _ (by decide) (fun _ => rfl) (fun q h0 h1 => ?_) ?_
      · simp only [updN, h0, ite_false]; exact rs q h0 h1
      · unfold pvAnswer; rw [ite_eq_right hw, ite_eq_left hb]; rfl

/-- The stop: it tells the host, and halts for ever. -/
theorem fail_safe (hp : 32 ≤ H.cpos) {c : C} (inv : Inv H c) (hr : c.rip = Rom.base + 10582) : ∀ n, Safe H n (.high c) := by
  intro n
  let a := c.reg 7
  let r1 := updN c.reg 0 a
  let r2 := updN r1 0 (a <<< (16 : UInt64))
  let r3 := updN r2 1 0xA100
  let r4 := updN r3 0 (a <<< (16 : UInt64) ||| 0xA100)
  let r5 := updN r4 2 0
  let r6 := updN r5 1 0xC0010130
  let q := ((0 : UInt64) <<< (32 : UInt64)) ||| low32 (a <<< (16 : UInt64) ||| 0xA100)
  let v := c.st.host c.st.nexit
  let s1 : St := { c.st with nexit := c.st.nexit + 1, trace := c.st.trace ++ [.msr q] }
  have inv1 : ∀ k r f m, Inv H (cpu c k r f m s1) := fun k r f m => inv.next rfl rfl (fun _ _ => rfl) (fun _ h => h) rfl ⟨[], (List.append_nil _).symm, fun _ h => nomatch h⟩
  have loop : ∀ n f, Safe H n (.high (cpu c (10502 + 111) r6 f v s1)) := by
    intro n
    induction n with
    | zero => intro _; trivial
    | succ n ih =>
      intro f
      refine mk_step hp (len := 1) (.known .hlt) r6 (fun _ => f) v s1 (inv1 ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun _ => ?_
      exact high_go hp (k := 10502 + 112) (len := 2) (i := .jmp8 ((Rom.base + (10502 + 111) : Nat) : Int)) (F := fun _ => cpu c (10502 + 111) r6 f v s1)
        (inv1 ..) rfl (by decide) (rout_dec H (by decide) fun _ => rfl) (fun _ => rfl) fun _ => ih f
  rw [mk_self hr]
  refine mk_go hp (k := 80) (len := 3) (.known (.movRR 0 7)) r1 (fun _ => (c.zf, c.cf)) c.msr c.st (inv.to ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun _ => ?_
  refine mk_go hp (len := 4) (.shlImm 0 16) r2 id c.msr c.st (inv.to ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun u => ?_
  refine mk_go hp (len := 5) (.known (.movR32Imm 1 0xA100)) r3 (fun _ => u) c.msr c.st (inv.to ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun _ => ?_
  refine mk_go hp (len := 3) (.known (.alu .or)) r4 id c.msr c.st (inv.to ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun u => ?_
  refine mk_go hp (len := 5) (.known (.movR32Imm 2 0)) r5 (fun _ => u) c.msr c.st (inv.to ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun _ => ?_
  refine mk_go hp (len := 5) (.known (.movR32Imm 1 0xC0010130)) r6 (fun _ => u) c.msr c.st (inv.to ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun _ => ?_
  refine mk_go hp (len := 2) .wrmsr r6 (fun _ => u) q c.st (inv.to ..) (by decide) (fun _ => rfl) (fun _ => ite_eq_left msr_ok) fun _ => ?_
  refine mk_go hp (len := 4) .vmgexit r6 (fun _ => u) v s1 (inv.to ..) (by decide) (fun _ => rfl) (fun _ => rfl) fun _ => ?_
  exact loop _ _

end Stage0.Proofs
