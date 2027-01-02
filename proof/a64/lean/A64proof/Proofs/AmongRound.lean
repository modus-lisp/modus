import A64proof.Proofs.AmongTrapEx
import A64proof.Proofs.AmongCollC

/-!
# A run in which the first thread goes into a safe region and comes out of it, among others

`roundT`: **a whole run**, of the threads of `WayEx.lean`, a step of the first one's and a step of the second one's in turn.  The first one goes into 0x542 with step 0, is in its program again when it has made 64 steps, goes into 0x543 at once, and is in its program again when it has made 123; from then on it is at a RET to itself.  The second one is in a safe region, too, and counts all the while in a word of its stack below the SP that it has published (`DemoCo.u`, `Q`).  All that `Pth.Alone` asks holds of it, and each time the bytes that the program takes to be left alone are what they were.

How: the first thread alone is computed (`a t`, `pcs` the words that it goes through).  None of its steps looks at the second one's word (`offA`), so each is where it would be alone, but for the other's bytes in memory (`thr`).  Where it is in the run is `J`: in its program at the first word of a trap or behind them, in a trap from its first word to its end.  That it leaves a trap at the end and not later is what `Sf.At` says of a machine: that it comes to a word where the trap is cut, which is one of its own (`in_le`).
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoRd
open DemoAm (L mc R0 off_of apl apl_ok nshA gb)
open DemoSt (env s1)
open DemoTr (goW_eq)
open DemoCo (Q u iu u_at offb offb_ok q_wS q_Shd q_Prg lay_not)
attribute [local instance] Gcr.anyLoc

/-! ## The code, and the first thread alone -/

/-- Words 2 to 4 are the second thread's loop. -/
def code : List UInt32 := trampW :: 0 :: 0x91000421 :: 0xF9000041 :: 0x17FFFFFE :: (List.replicate 1295 0 ++ (safeInT ++ (safeOutT ++ [0xD65F03C0, 0xD65F03C0])))
def Lt : Wl := { L with code := code }
theorem okL : Lt.Ok := ⟨DemoAm.ok.sep, DemoAm.ok.ln, DemoAm.ok.rb⟩
def io (out : Bool) : Nat := if out then 1385 else 1300
def code' : List UInt32 := blanks code [0, 1279, 1300, 1385]
theorem cut_ : Cut Lt.code code' Lt.base 0x400000 := cut_blank (k := 0) (ks := [1300, 1385]) (by decide) (by decide) (by decide +kernel)

/-- The first thread at the first trap; it goes to word 1588 in the end, and stays there. -/
def a0 : A := { mc with pc := 0x401450, mem := s1.mem, reg := fun i => if i = 30 then 0x4018D0 else mc.reg i }
/-- The words that it goes through, by number: the first trap from 1300 on, the second one from 1385 on, and 1587 and 1588. -/
def pcs : List Nat := List.range' 1300 45 ++ (List.range' 1347 3 ++ (List.range' 1352 13 ++ (List.range' 1382 30 ++ (List.range' 1545 16 ++ (List.range' 1563 3 ++ (List.range' 1568 12 ++ [1586, 1587, 1588]))))))
def wd (t : Nat) : Nat := pcs.getD t 1588
def tabI : List I := sfiH ++ (sfoH ++ [.ret 30, .ret 30])
def ins (t : Nat) : I := tabI.getD (wd t - 1300) (.ret 30)
/-- The thread after `t` steps. -/
def a : Nat → A | 0 => a0 | t + 1 => exec (ins t) (a t)
theorem a_0 : a 0 = a0 := rfl
theorem a_s (t : Nat) : a (t + 1) = exec (ins t) (a t) := rfl
attribute [local irreducible] a
/-- When it goes into the second trap, and when it comes out of it. -/
def N1 : Nat := 64
def N2 : Nat := 123

/-! ### What the kernel computes of it -/

theorem pcT : ∀ t, t ≤ N2 + 1 → (a t).pc = UInt64.ofNat (0x400000 + 4 * wd t) := by decide +kernel
def InsAt (t : Nat) : Prop := (fetch code 0x400000 (UInt64.ofNat (0x400000 + 4 * wd t)).toNat).bind (fun w => decode w.toNat) = some (ins t) ∧ isEx (ins t) = false
instance (t : Nat) : Decidable (InsAt t) := inferInstanceAs (Decidable (_ ∧ _))
theorem insT0 : ∀ t, t < 32 → InsAt t := by decide +kernel
theorem insT1 : ∀ t, t < 32 → InsAt (32 + t) := by decide +kernel
theorem insT2 : ∀ t, t < 32 → InsAt (64 + t) := by decide +kernel
theorem insT3 : ∀ t, t < 29 → InsAt (96 + t) := by decide +kernel
theorem insT (t : Nat) (h : t ≤ N2 + 1) : InsAt t := by
  unfold N2 at h
  by_cases c : t < 32
  · exact insT0 t c
  by_cases c : t < 64
  · have := insT1 (t - 32) (by omega); rwa [show 32 + (t - 32) = t by omega] at this
  by_cases c : t < 96
  · have := insT2 (t - 64) (by omega); rwa [show 64 + (t - 64) = t by omega] at this
  · have := insT3 (t - 96) (by omega); rwa [show 96 + (t - 96) = t by omega] at this
theorem loop_ : (a (N2 + 1)).pc = (a (N2 + 1)).reg 30 := by decide +kernel
theorem wdT : ∀ t, t ≤ N2 + 1 → (t < N1 → 1300 ≤ wd t ∧ wd t < 1385) ∧ (N1 < t → 1385 < wd t) ∧ (N1 ≤ t → t < N2 → wd t < 1587) ∧ (t ≤ N2 → wd (t + 1) ≠ wd t) ∧ wd t < 1589 ∧ (0 < t → 1300 < wd t) := by decide +kernel
theorem wd_ : (wd 0 = 1300 ∧ wd N1 = 1385) ∧ wd N2 = 1587 := by decide +kernel
theorem end_ {t : Nat} (h : N2 < t) : wd t = 1588 := by
  unfold wd
  by_cases c : t = 124
  · subst c; decide +kernel
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]; · rfl
    rw [(by decide +kernel : pcs.length = 125)]; unfold N2 at h; omega
/-- There it stays. -/
theorem stay (d : Nat) : a (N2 + 1 + d) = a (N2 + 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have e : a (N2 + 1 + (d + 1)) = exec (ins (N2 + 1 + d)) (a (N2 + 1 + d)) := a_s _
    have i : ins (N2 + 1 + d) = .ret 30 := by unfold ins; rw [end_ (by omega)]; decide +kernel
    rw [e, ih, i]
    generalize ha : a (N2 + 1) = b
    have q := loop_; rw [ha] at q
    show ({ b with pc := b.reg 30 } : A) = _
    rw [← q]
theorem pc_ (t : Nat) : (a t).pc = UInt64.ofNat (0x400000 + 4 * wd t) := by
  by_cases h : t ≤ N2 + 1
  · exact pcT t h
  · obtain ⟨d, rfl⟩ : ∃ d, t = N2 + 1 + d := ⟨t - (N2 + 1), by omega⟩
    rw [stay d, end_ (t := N2 + 1 + d) (by omega), pcT _ (Nat.le_refl _), end_ (Nat.lt_succ_self _)]
theorem wd_lt (t : Nat) : wd t < 1589 := by
  by_cases h : t ≤ N2 + 1
  · exact (wdT t h).2.2.2.2.1
  · rw [end_ (by omega)]; decide
theorem pcN (t : Nat) : (a t).pc.toNat = 0x400000 + 4 * wd t := by
  rw [pc_, UInt64.toNat_ofNat']; have := wd_lt t; omega
theorem insA (t : Nat) : insAt code 0x400000 (a t) = some (ins t) ∧ isEx (ins t) = false := by
  unfold insAt; rw [pc_]
  by_cases h : t ≤ N2 + 1
  · exact insT t h
  · have q := insT (N2 + 1) (Nat.le_refl _)
    have e : ins t = ins (N2 + 1) := by unfold ins; rw [end_ (t := t) (by omega), end_ (Nat.lt_succ_self _)]
    unfold InsAt at q
    rw [e, end_ (t := t) (by omega)]; rw [end_ (Nat.lt_succ_self _)] at q; exact q
theorem lo_ {t : Nat} (h : t < N1) : 1300 ≤ wd t ∧ wd t < 1385 := (wdT t (by unfold N1 at h; unfold N2; omega)).1 h
/-- Word 1385, where the first trap ends and the second one begins, is there once; before it are the first one's words, after it the second one's. -/
theorem hi_ {t : Nat} (h : N1 < t) : 1385 < wd t := by
  by_cases c : t ≤ N2 + 1
  · exact (wdT t c).2.1 h
  · rw [end_ (by omega)]; decide
theorem at0 {t : Nat} (h : wd t = 1300) : t = 0 := by
  by_cases c : t ≤ N2 + 1
  · exact Nat.eq_zero_of_not_pos fun q => by have := (wdT t c).2.2.2.2.2 q; omega
  · have := end_ (t := t) (by omega); omega
theorem at1 {t : Nat} (h : wd t = 1385) : t = N1 := by
  rcases Nat.lt_trichotomy t N1 with c | c | c
  · have := (lo_ c).2; omega
  · exact c
  · have := hi_ c; omega
theorem at2 {t : Nat} (h : wd t = 1587) : t = N2 := by
  rcases Nat.lt_trichotomy t N2 with c | c | c
  · by_cases q : t < N1
    · have := (lo_ q).2; omega
    · have := (wdT t (by omega)).2.2.1 (by omega) c; omega
  · exact c
  · have := end_ c; omega
/-- While it is not in the loop each step takes it elsewhere. -/
theorem mv_ {t : Nat} (h : t ≤ N2) : (a (t + 1)).pc ≠ (a t).pc := fun e => by
  have e : (a (t + 1)).pc.toNat = (a t).pc.toNat := by rw [e]
  rw [pcN, pcN] at e
  exact (wdT t (by omega)).2.2.2.1 h (by omega)
theorem mstepA (t : Nat) : mstep code 0x400000 (a t) = some (a (t + 1)) := by rw [a_s]; exact mstep_ins (insA t).1

theorem ret_ {t : Nat} (h : N2 ≤ t) : ins t = .ret 30 := by
  unfold ins
  rcases Nat.lt_or_eq_of_le h with h | h
  · rw [end_ h]; decide +kernel
  · rw [← h, wd_.2]; decide +kernel
theorem offT : ∀ t, t ≤ N2 → offb ((ins t).touch (a t)) = true := by decide +kernel
/-- **None of its steps looks at the second thread's word.** -/
theorem offA (t : Nat) : Off Q ((ins t).touch (a t)) := by
  by_cases h : t ≤ N2
  · exact offb_ok (offT t h)
  · rw [ret_ (by omega)]; exact fun _ h => by cases h

/-! ## The traps -/

/-- The trap in, or out; the registers are those that the thread has when it goes into it. -/
def Ct (out : Bool) : Sf := ⟨if out then 1 else 0, code, 0x400000, if out then 0x400000 + 4 * 1285 else 0x400000 + 4 * 1300, (0, mc.q), 0x23000000, 0x10000040, 0x21000000, 0x40080000, 0, if out then (a N1).reg else (a 0).reg⟩
theorem w_eq {C C' : Sf} (h : (C.z, C.da, C.rb, C.cb, C.sp, C.me) = (C'.z, C'.da, C'.rb, C'.cb, C'.sp, C'.me)) (i : Nat) : C.w i = C'.w i := by
  obtain ⟨_, _, _, _, z, da, rb, cb, sp, me, _⟩ := C
  obtain ⟨_, _, _, _, z', da', rb', cb', sp', me', _⟩ := C'
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl
theorem ctw (out : Bool) (i : Nat) : (Ct out).w i = (DemoTr.Ct out).w i := w_eq (by unfold Ct DemoTr.Ct; rfl) i
theorem okC : ∀ out, (Ct out).Ok := fun out => by
  have h : ∀ out, ∀ j, j < (Sf.wds (Ct out).u).length → fetch (Ct out).code (Ct out).base ((Ct out).P + 4 * (Sf.be (Ct out).u + j)) = (Sf.wds (Ct out).u)[j]? := by decide +kernel
  obtain ⟨a, b⟩ := Sf.lies_of (C := Ct out) (by cases out <;> decide) (by cases out <;> decide) (h out)
  have q := DemoTr.okC (out := out)
  exact ⟨a, b, q.me, fun i h => by rw [ctw]; exact q.ln i h, fun i hi j hj n => by rw [ctw, ctw]; exact q.ap i hi j hj n, q.rb0, q.da0⟩
theorem ofC : ∀ out, (Ct out).Of Lt 0 := by intro out; cases out <;> exact ⟨rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
/-- When it goes into the trap. -/
def ti (out : Bool) : Nat := if out then N1 else 0
/-- And when it is at the end. -/
def te (out : Bool) : Nat := if out then N2 else N1
/-- What is there of memory when it goes into the trap: what `Sf.Fix` and `Sf.Start` ask, and that SP is not above that in its record. -/
def MemAt (out : Bool) : Prop := (read64 (a (ti out)).mem ((Ct out).w 8) = (Ct out).da ∧ read64 (a (ti out)).mem ((Ct out).w 9) = (Ct out).cb ∧ read64 (a (ti out)).mem ((Ct out).w 10) = (Ct out).cpu ∧
    read64 (a (ti out)).mem ((Ct out).w 11) = (Ct out).rb ∧ readZ (a (ti out)).mem ((Ct out).w 12) 4 ≠ 0 ∧ read64 (a (ti out)).mem ((Ct out).w 13) ≠ 0) ∧
    ((a (ti out)).tp = 0 ∧ (a (ti out)).sp = (Ct out).sp ∧ read64 (a (ti out)).mem ((Ct out).w 25) = UInt64.ofNat (if out then 2 else 3)) ∧
    (out = true → (Ct out).sp.toNat ≤ (read64 (a (ti out)).mem (L.ad (.mi 0 1))).toNat)
instance (out : Bool) : Decidable (MemAt out) := inferInstanceAs (Decidable (_ ∧ _))
theorem mem0 : MemAt false := by decide +kernel
theorem mem1 : MemAt true := by decide +kernel
theorem mem_ : ∀ out, MemAt out | false => mem0 | true => mem1
theorem fixC (out : Bool) : (Ct out).Fix (a (ti out)).mem := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, -⟩ := mem_ out; exact ⟨h1, h2, h3, h4, h5, h6⟩
theorem q_ (t : Nat) : (a t).q = mc.q := by
  induction t with
  | zero => rw [a_0]; rfl
  | succ t ih => rw [a_s, exec_q]; exact ih
theorem startC (out : Bool) (v : UInt64) : (Ct out).Start ⟨v, (a (ti out)).reg 24, (a (ti out)).reg 25⟩ (if out then 100 else 0) (if out then 2 else 3) (a (ti out)) := by
  obtain ⟨-, ⟨h1, h2, h3⟩, -⟩ := mem_ out
  refine ⟨?_, by rw [h1, q_]; rfl, h2, fun i _ => ?_, ⟨rfl, rfl⟩, h3⟩
  · cases out
    · exact (pcT 0 (by decide)).trans (by decide +kernel)
    · exact (pcT N1 (by decide)).trans (by decide +kernel)
  · cases out <;> rfl

/-- **On the way to a place, the thread alone comes there.** -/
theorem way_run {D K : Nat → Prop} {Q : A → Prop} {t : Nat} (h : Way D K code 0x400000 Q (a t)) : ∃ n, t ≤ n ∧ Q (a n) := by
  obtain ⟨k, m', q, f⟩ := h
  have : ∀ {k : Nat} {m m' : A}, Quiet D K code 0x400000 k m m' → ∀ t, m = a t → ∃ n, t ≤ n ∧ m' = a n := by
    intro k m m' q
    induction q with
    | refl => exact fun t e => ⟨t, Nat.le_refl _, e⟩
    | step _ _ e _ _ ih =>
      intro t et
      rw [et, mstepA] at e
      obtain ⟨n, h, q⟩ := ih (t + 1) (Option.some.inj e).symm
      exact ⟨n, by omega, q⟩
  obtain ⟨n, h, e⟩ := this q t rfl
  have := f m'.mem
  rw [A.lay_self, e] at this
  exact ⟨n, h, this⟩
/-- **So it is in a trap until it is at the end of that, not longer.** -/
theorem in_le {out : Bool} {p : Stw.Pc} {g : Gh} {t : Nat} (h : (Ct out).At p g (a t)) : t ≤ te out := by
  obtain ⟨c, -, h, -⟩ := h
  have hc := Sf.To.cut h
  obtain ⟨n, hn, R, H, hu, -⟩ := way_run h
  have e := congrArg UInt64.toNat H.pc
  rw [UInt64.toNat_ofNat', pcN] at e
  cases out with
  | false =>
    have hu : knd c = 0 := hu
    have b := (by decide : ∀ c ∈ sfCuts, knd c = 0 → c ≤ 85) c hc hu
    have e : 0x400000 + 4 * wd n = (0x400000 + 4 * 1300 + 4 * c) % 2 ^ 64 := e
    show t ≤ N1
    refine Nat.le_of_not_lt fun l => ?_
    have := hi_ (Nat.lt_of_lt_of_le l hn); omega
  | true =>
    have hu : knd c = 1 := hu
    have b := (by decide : ∀ c ∈ sfCuts, knd c = 1 → c ≤ 302) c hc hu
    have e : 0x400000 + 4 * wd n = (0x400000 + 4 * 1285 + 4 * c) % 2 ^ 64 := e
    show t ≤ N2
    refine Nat.le_of_not_lt fun l => ?_
    have := end_ (Nat.lt_of_lt_of_le l hn); omega
theorem out_eq {out : Bool} {p : Stw.Pc} {g : Gh} {t : Nat} {G : Nat → UInt8} (h : (Ct out).Out p g ((a t).lay Q G)) : t = te out := by
  have e : (a t).pc.toNat = _ := congrArg UInt64.toNat (h.regs (by cases out <;> decide)).1
  rw [UInt64.toNat_ofNat', pcN] at e
  cases out with
  | false => have e : 0x400000 + 4 * wd t = (0x400000 + 4 * 1300 + 4 * 85) % 2 ^ 64 := e; exact at1 (by omega)
  | true => have e : 0x400000 + 4 * wd t = (0x400000 + 4 * 1285 + 4 * 302) % 2 ^ 64 := e; exact at2 (by omega)

/-- None of the words that say how things stand is the second thread's. -/
theorem wQ (out : Bool) {i : Nat} (hi : i < 26) {y : Nat} (b : Bw ((Ct out).w i) y) : ¬ Q y := fun q => by
  have := (by decide +kernel : ∀ out, ∀ i, i < 26 → ((Ct out).w i).toNat + 8 ≤ 0x24FFFF00 ∨ 0x24FFFF08 ≤ ((Ct out).w i).toNat) out i hi
  unfold Bw at b; unfold Q at q; omega
section
variable {G : Nat → UInt8} {m : A}
theorem rdQ (out : Bool) {i : Nat} (hi : i < 26) : read64 (A64proof.lay Q G m.mem) ((Ct out).w i) = read64 m.mem ((Ct out).w i) :=
  read64_lay fun _ hk => wQ out hi (Bw.of ((okC out).ln i hi) hk)
theorem fixQ {out : Bool} (h : (Ct out).Fix m.mem) : (Ct out).Fix (m.lay Q G).mem :=
  ⟨(rdQ out (by decide)).trans h.tab, (rdQ out (by decide)).trans h.tls, (rdQ out (by decide)).trans h.num, (rdQ out (by decide)).trans h.blk,
    by show readZ (A64proof.lay Q G m.mem) _ 4 ≠ 0; rw [readZ_lay fun _ hk => wQ out (show 12 < 26 by decide) (Bw.of ((okC out).ln 12 (by decide)) (by omega))]; exact h.gate,
    by show read64 (A64proof.lay Q G m.mem) _ ≠ 0; rw [rdQ out (by decide)]; exact h.arm⟩
theorem startQ {out : Bool} {g : Gh} {c s : Nat} (h : (Ct out).Start g c s m) : (Ct out).Start g c s (m.lay Q G) :=
  ⟨h.pc, h.fx, h.sp, h.reg, h.heap, (rdQ out (by decide)).trans h.st⟩
/-- It is in the trap with the other's bytes in memory: then it is without them. -/
theorem atQ {out : Bool} {p : Stw.Pc} {g : Gh} (h : (Ct out).At p g (m.lay Q G)) : (Ct out).At p g m := by
  have o : Sf.own p ≤ 20 := by unfold Sf.own; split <;> decide
  have q := Sf.At.oth (M' := m.mem) (okC out) h fun i hi y b => (lay_out (wQ out (show i < 26 by omega) b)).symm
  exact q
end

/-! ## The run: the first thread and the second one in turn -/

def ks (n : Nat) : Nat := n % 2
/-- How many steps the first one has made. -/
def tm (n : Nat) : Nat := (n + 1) / 2
/-- And the second one. -/
def cn (n : Nat) : Nat := n / 2
def is_ (n : Nat) : I := if n % 2 = 0 then ins (tm n) else iu (cn n)
def rs : Nat → Ws
  | 0 => ⟨s1.mem, fun i => if i = 0 then a0 else DemoCo.t2, fun _ => 0, fun _ => []⟩
  | n + 1 => (rs n).put (ks n) ((exec (is_ n) ((rs n).m (ks n)), (rs n).lg (ks n)), (rs n).v (ks n))
theorem rs_s (n : Nat) : rs (n + 1) = (rs n).put (ks n) ((exec (is_ n) ((rs n).m (ks n)), (rs n).lg (ks n)), (rs n).v (ks n)) := rfl
theorem tm0 {n : Nat} (h : n % 2 = 0) : ks n = 0 ∧ is_ n = ins (tm n) ∧ tm (n + 1) = tm n + 1 ∧ cn (n + 1) = cn n := ⟨h, ite_eq_left h, by unfold tm cn; omega⟩
theorem tm1 {n : Nat} (h : n % 2 ≠ 0) : ks n = 1 ∧ is_ n = iu (cn n) ∧ tm (n + 1) = tm n ∧ cn (n + 1) = cn n + 1 := ⟨by unfold ks; omega, ite_eq_right h, by unfold tm cn; omega⟩
theorem put0 {w : Ws} {k : Nat} {m : A} {l : List KEv} {v : UInt64} : (w.put k ((m, l), v)).m k = m := Ws.put_eq.1
theorem lay_cg {m : A} {D : Nat → Prop} {g g' : Nat → UInt8} (h : ∀ y, D y → g y = g' y) : m.lay D g = m.lay D g' := by
  have e : A64proof.lay D g m.mem = A64proof.lay D g' m.mem := by
    funext y
    by_cases c : D y
    · rw [lay_in c, lay_in c]; exact h y c
    · rw [lay_out c, lay_out c]
  unfold A64proof.A.lay; rw [e]
theorem lay_put {m : A} {D : Nat → Prop} {g N : Nat → UInt8} (h : ∀ y, ¬ D y → N y = m.mem y) : ({ m.lay D g with mem := N } : A) = m.lay D N := by
  have e : A64proof.lay D N m.mem = N := by
    funext y
    by_cases c : D y
    · exact lay_in c
    · rw [lay_out c]; exact (h y c).symm
  unfold A64proof.A.lay; rw [e]
/-- **Each is where it would be alone**, but for the other's bytes in memory. -/
theorem thr (n : Nat) : (rs n).m 0 = (a (tm n)).lay Q (u (cn n)).mem ∧ (rs n).m 1 = (u (cn n)).lay (fun y => ¬ Q y) (rs n).mem := by
  induction n with
  | zero =>
    have um : (u (cn 0)).mem = a0.mem := rfl
    refine ⟨?_, (A64proof.A.lay_self DemoCo.t2).symm⟩
    rw [show tm 0 = 0 from rfl, a_0, um]; exact (A64proof.A.lay_self a0).symm
  | succ n ih =>
    obtain ⟨i0, i1⟩ := ih
    have mm : (rs n).mem = A64proof.lay Q (u (cn n)).mem (a (tm n)).mem := congrArg A.mem i0
    rw [rs_s]
    by_cases h : n % 2 = 0
    · obtain ⟨e1, e2, e3, e4⟩ := tm0 h
      have ex : exec (ins (tm n)) ((rs n).m 0) = (a (tm n + 1)).lay Q (u (cn n)).mem := by rw [i0, a_s]; exact exec_lay _ _ (offA _)
      rw [e1, e2, e3, e4, ex]
      refine ⟨put0, (Ws.put_ne (by decide)).1.trans ?_⟩
      rw [i1]
      exact lay_put fun y c => lay_in (D := Q) (Classical.not_not.mp c)
    · obtain ⟨e1, e2, e3, e4⟩ := tm1 h
      have ex : exec (iu (cn n)) ((rs n).m 1) = (u (cn n + 1)).lay (fun y => ¬ Q y) (rs n).mem := by rw [i1, DemoCo.u_s]; exact exec_lay _ _ (DemoCo.iu_off _ (u_at _).x2)
      have mm' : A64proof.lay (fun y => ¬ Q y) (rs n).mem (u (cn n + 1)).mem = A64proof.lay Q (u (cn n + 1)).mem (a (tm n)).mem := by
        funext y
        by_cases c : Q y
        · rw [lay_out (fun n => n c), lay_in c]
        · rw [lay_in (D := fun y => ¬ Q y) c, lay_out c, mm, lay_out c]
      rw [e1, e2, e3, e4, ex]
      refine ⟨(Ws.put_ne (by decide)).1.trans ?_, put0.trans ?_⟩
      · rw [i0]; show A.mk .. = A.mk ..
        have mm' : ((u (cn n + 1)).lay (fun y => ¬ Q y) (rs n).mem).mem = _ := mm'
        rw [mm']; rfl
      · exact lay_cg fun y c => (lay_in (D := fun y => ¬ Q y) c).symm
theorem mem_eq (n : Nat) : (rs n).mem = A64proof.lay Q (u (cn n)).mem (a (tm n)).mem := congrArg A.mem (thr n).1
/-- The second thread's step writes its word and no other byte. -/
theorem mem_1 {n : Nat} (h : ks n ≠ 0) {y : Nat} (q : ¬ Q y) : (rs (n + 1)).mem y = (rs n).mem y := by rw [mem_eq, mem_eq, (tm1 h).2.2.1, lay_out q, lay_out q]
theorem iu_at {m : A} {c : Nat} (h : m.pc = UInt64.ofNat (0x400008 + 4 * ((c + 1) % 3))) : insAt code 0x400000 m = some (iu c) := by
  have q : insAt code 0x400000 m = insAt code 0x400000 { mc with pc := UInt64.ofNat (0x400008 + 4 * ((c + 1) % 3)) } := DemoCo.insAt_pc h
  rw [q, show (c + 1) % 3 = (c % 3 + 1) % 3 by omega]
  have k := (by decide +kernel : ∀ r, r < 3 → insAt code 0x400000 { mc with pc := UInt64.ofNat (0x400008 + 4 * ((r + 1) % 3)) } = some (iu r)) (c % 3) (Nat.mod_lt _ (by decide))
  rw [k]; unfold iu; rw [Nat.mod_mod]
theorem ins_ (n : Nat) : insAt Lt.code Lt.base ((rs n).m (ks n)) = some (is_ n) ∧ isEx (is_ n) = false := by
  by_cases h : n % 2 = 0
  · rw [(tm0 h).1, (tm0 h).2.1, (thr n).1]; exact insA _
  · rw [(tm1 h).1, (tm1 h).2.1, (thr n).2]
    exact ⟨iu_at (m := (u (cn n)).lay _ _) (u_at (cn n)).pc, DemoCo.iu_x _⟩
/-- What its word says. -/
theorem word_ (n : Nat) : read64 (rs n).mem 0x24FFFF00 = UInt64.ofNat ((cn n - 1) / 3) := by
  rw [← (u_at (cn n)).wd]
  refine rd_bytes (by decide) fun y hy => ?_
  rw [mem_eq]; exact lay_in (D := Q) hy
/-- **It goes on all the while**: after any six steps of the run, once it has stored for the first time, its word is one more. -/
theorem counts (n : Nat) (h : 2 ≤ n) : read64 (rs (n + 6)).mem 0x24FFFF00 = read64 (rs n).mem 0x24FFFF00 + 1 := by
  rw [word_, word_, show (cn (n + 6) - 1) / 3 = (cn n - 1) / 3 + 1 by unfold cn; omega, UInt64.ofNat_add]; rfl
variable {κ : Nat → Ans} {x y : Tst} {n t t' : Nat} {w w' : Ws}
/-- **Each step is one of the machine's.** -/
theorem own_ (n : Nat) : (rs n).Own κ Lt (ks n) (rs (n + 1)) :=
  ⟨_, .other (stepK_m (mstep_ins (ins_ n).1)) fun i h => by rw [(ins_ n).1] at h; cases h; exact (ins_ n).2, rfl⟩

/-- What the threads are about to do. -/
def Zt : Su := ⟨fun w k => if k = 0 ∧ (w.m 0).pc = UInt64.ofNat (0x400000 + 4 * 1300) then goW (Ct false) false else if k = 0 ∧ (w.m 0).pc = UInt64.ofNat (0x400000 + 4 * 1385) then goW (Ct true) true else .on, fun _ => gb⟩
theorem wd_pc {i : Nat} (h : (a t).pc = UInt64.ofNat (0x400000 + 4 * i)) (hi : i < 1589) : wd t = i := by
  have h := congrArg UInt64.toNat h
  rw [pcN, UInt64.toNat_ofNat'] at h; omega
/-- The first one goes into a trap at two moments. -/
theorem act_ (h : (w.m 0).pc = (a t).pc) : (∃ out, t = ti out ∧ Zt.act w 0 = goW (Ct out) out) ∨ ((t ≠ 0 ∧ t ≠ N1) ∧ Zt.act w 0 = .on) := by
  unfold Zt; dsimp only; rw [h]
  by_cases c : t = 0
  · subst c; exact .inl ⟨false, rfl, ite_eq_left ⟨rfl, by rw [pc_, wd_.1.1]⟩⟩
  · by_cases c' : t = N1
    · subst c'
      refine .inl ⟨true, rfl, (ite_eq_right fun q => ?_).trans (ite_eq_left ⟨rfl, by rw [pc_, wd_.1.2]⟩)⟩
      have := wd_pc q.2 (by decide); rw [wd_.1.2] at this; cases this
    · exact .inr ⟨⟨c, c'⟩, (ite_eq_right fun q => c (at0 (wd_pc q.2 (by decide)))).trans (ite_eq_right fun q => c' (at1 (wd_pc q.2 (by decide))))⟩
theorem act_t {out : Bool} (h : (w.m 0).pc = (a (ti out)).pc) : Zt.act w 0 = goW (Ct out) out := by
  rcases act_ h with ⟨o, e, q⟩ | ⟨⟨c, c'⟩, -⟩
  · cases o <;> cases out <;> first | exact q | cases e
  · cases out
    · exact absurd rfl c
    · exact absurd rfl c'
theorem act1 : Zt.act w 1 = .on := by
  unfold Zt; dsimp only
  exact (ite_eq_right fun q => absurd q.1 (by decide)).trans (ite_eq_right fun q => absurd q.1 (by decide))

theorem pc0 (n : Nat) : ((rs n).m 0).pc = (a (tm n)).pc := by rw [(thr n).1]; rfl

/-! ## Where the first one is -/

/-- After `t` steps it is in its program, at the first word of a trap or behind them; or in a trap, that it is in from its first word to its end. -/
def J (t : Nat) (x : Tst) : Prop := x.p = .prog ∧ ((∃ g, x.R 0 = .prog g ∧ (t = 0 ∨ t = N1 ∨ N2 ≤ t)) ∨ ∃ out g, x.R 0 = .sf (Ct out) g ∧ ti out ≤ t ∧ t ≤ te out)
theorem te_le (out : Bool) : te out ≤ N2 := by cases out <;> decide
theorem J.nx0 (h : J t x) (N : Nx Zt 0 x w y w') (T : Tour Lt 0 κ y w') (e : ∃ G, w.m 0 = (a t).lay Q G) (e' : ∃ G, w'.m 0 = (a t').lay Q G) (ht : t' = t ∨ t' = t + 1) : J t' y := by
  obtain ⟨hp, h⟩ := h
  obtain ⟨G, e⟩ := e
  obtain ⟨G', e'⟩ := e'
  have pe : (w.m 0).pc = (a t).pc := by rw [e]; rfl
  have same : t ≤ N2 → w' = w → t' = t := fun l q => ht.resolve_right fun c => by
    subst c; rw [q, e] at e'; exact mv_ l (congrArg A.pc e').symm
  have at_ := T.all.is 0 (by decide)
  rcases h with ⟨g, hr, l⟩ | ⟨out, g, hr, l1, l2⟩
  · have hp' : y.p = .prog := by
      rcases N.p with ⟨q, -⟩ | ⟨-, tu⟩
      · exact q.trans hp
      · rw [hp] at tu
        generalize y.p = p at tu ⊢; generalize y.H = H at tu; generalize x.H = H' at tu
        cases tu with
        | call q => 
          rcases act_ pe with ⟨o, -, q'⟩ | ⟨-, q'⟩ <;> rw [q'] at q
          · cases o <;> cases q
          · cases q
    refine ⟨hp', ?_⟩
    have tr := (N.tr rfl hp).1 (by rw [hr]; trivial) hp'
    have nt := N.nt (.inr ⟨hp, hp'⟩)
    rw [hr] at nt
    generalize hq : y.R 0 = q at nt tr
    cases nt with
    | to z =>
      obtain rfl : q = _ := z
      refine .inl ⟨g, rfl, .inr (.inr ?_)⟩
      rcases act_ pe with ⟨o, -, q'⟩ | ⟨⟨c, c'⟩, -⟩
      · have := tr.1 trivial (Ct o); rw [q'] at this
        cases o
        · exact absurd rfl this.1
        · exact absurd rfl this.2
      · omega
    | «fin» z => exact absurd trivial z
    | enter z | leave z =>
      rcases act_ pe with ⟨o, e1, q'⟩ | ⟨-, q'⟩ <;> rw [q'] at z
      · have := same (by subst e1; cases o <;> decide) (tr.2 id)
        cases o <;> cases z
        exact .inr ⟨_, _, rfl, by omega, by rw [this, e1]; decide⟩
      · cases z
    | look z =>
      rcases act_ pe with ⟨o, e1, q'⟩ | ⟨-, q'⟩ <;> rw [q'] at z
      · cases o <;> cases z
      · cases z
  · obtain ⟨hp', -, f⟩ := (N.tr rfl hp).2 _ _ hr
    refine ⟨hp', ?_⟩
    have nt := N.nt (.inr ⟨hp, hp'⟩)
    rw [hr] at nt
    generalize hq : y.R 0 = q at nt f at_
    cases nt with
    | to z =>
      obtain ⟨g', rfl, -⟩ := z
      obtain ⟨-, -, -, z, -⟩ := at_
      rw [e'] at z
      exact .inr ⟨out, g', rfl, by omega, in_le (atQ z)⟩
    | «fin» z =>
      obtain ⟨q, o⟩ := f trivial
      rw [e] at o
      have o := out_eq (t := t) (G := G) o
      have := same (by rw [o]; exact te_le out) q
      refine .inl ⟨_, rfl, .inr ?_⟩
      rw [this, o]; cases out
      · exact .inl rfl
      · exact .inr (Nat.le_refl _)
theorem J.nx1 (h : J t x) (N : Nx Zt 1 x w y w') : J t y := by
  obtain ⟨hp, h⟩ := h
  obtain ⟨r, e⟩ := N.R
  have e : y.R 0 = x.R 0 := by rw [e]; exact upt_ne (by decide)
  exact ⟨((N.p.resolve_right fun q => absurd q.1 (by decide)).1).trans hp, by rw [e]; exact h⟩
theorem J.nx (h : J (tm n) x) (N : Nx Zt (ks n) x (rs n) y (rs n)) (T : Tour Lt 0 κ y (rs n)) : J (tm n) y := by
  by_cases c : n % 2 = 0
  · rw [(tm0 c).1] at N; exact h.nx0 N T ⟨_, (thr n).1⟩ ⟨_, (thr n).1⟩ (.inl rfl)
  · rw [(tm1 c).1] at N; exact h.nx1 N
theorem J.go (h : J (tm n) x) (N : Nx Zt (ks n) x (rs n) y (rs (n + 1))) (T : Tour Lt 0 κ y (rs (n + 1))) : J (tm (n + 1)) y := by
  by_cases c : n % 2 = 0
  · rw [(tm0 c).1] at N; exact h.nx0 N T ⟨_, (thr n).1⟩ ⟨_, (thr _).1⟩ (.inr (tm0 c).2.2.1)
  · rw [(tm1 c).1] at N; rw [(tm1 c).2.2.1]; exact h.nx1 N
theorem J.tns (h : J (tm n) x) (T : Tns Lt 0 κ Zt (ks n) (rs n) w' x y) : J (tm n) y := by
  induction T with
  | nil => exact h
  | cons _ N T _ ih => exact ih (h.nx N T)
theorem J.p0 (h : J t y) (p : y.P0) : t = 0 ∨ t = N1 ∨ N2 ≤ t := by
  obtain ⟨-, g, e⟩ := p
  rcases h.2 with ⟨_, _, q⟩ | ⟨_, _, e', _⟩
  · exact q
  · rw [e] at e'; cases e'

/-! ## It begins in order -/

theorem all_ : All Lt 0 (DemoTr.st false) (rs 0) R0 where
  flag := (DemoTr.wd false).2.1.trans (by rw [(DemoTr.at_ false).2.2.2.1]; rfl)
  cnt _ := (DemoTr.wd false).2.2.1.trans (by rw [(DemoTr.at_ false).2.2.2.2.1]; rfl)
  cntB := by rw [(DemoTr.at_ false).2.2.2.2.1]; decide
  snapB i hi := by rw [(DemoTr.at_ false).2.2.2.2.2 i hi]; decide
  is i hi := by
    refine ⟨?_, (DemoTr.wd false).1 i hi, fun e => ?_⟩
    · by_cases e : i = 0
      · subst e; exact .inl (DemoTr.at_ false).1
      · by_cases e' : i = 1
        · subst e'; exact .inr (.inl (DemoTr.at_ false).2.1)
        · exact .inr (.inr (by rw [(DemoTr.at_ false).2.2.1 i hi e e']; rfl))
    · by_cases e0 : i = 0
      · subst e0; exact (DemoTr.wd false).2.2.2.2
      · by_cases e' : i = 1
        · subst e'; exact (DemoTr.wd false).2.2.2.1
        · rw [(DemoTr.at_ false).2.2.1 i hi e0 e'] at e; cases e
  note i hi g h := by
    unfold R0 Rl.gh at h; dsimp only at h
    split at h
    · cases h; rw [(DemoTr.at_ false).2.2.2.2.2 i hi]; rfl
    · cases h
theorem start_ : Tour Lt 0 κ (DemoTr.xs false) (rs 0) where
  reach := DemoTr.reachT false
  all := all_
  at_ := ⟨rfl, .inl ⟨_, rfl⟩⟩
  rest := ⟨fun _ _ _ => trivial, fun _ _ _ _ => rfl⟩
  tal _ := ⟨by decide +kernel, 0, by decide +kernel⟩
  hist _ h := by cases h
theorem J0 : J 0 (DemoTr.xs false) := ⟨rfl, .inl ⟨_, rfl, .inl rfl⟩⟩
theorem J.rea (h : Rea Lt 0 κ Zt rs ks (DemoTr.xs false) n x) : J (tm n) x := by
  induction h with
  | start => exact J0
  | turn _ N T ih => exact ih.nx N T
  | go _ N T _ ih => exact ih.go N T

/-! ## What is asked of the traps -/

theorem flagT : ∀ t, t ≤ N2 + 1 → read64 (a t).mem (L.ad (.sh 0)) = 0 := by decide +kernel
/-- The flag is free all the time. -/
theorem flag_ (t : Nat) : read64 (a t).mem (L.ad (.sh 0)) = 0 := by
  by_cases h : t ≤ N2 + 1
  · exact flagT t h
  · obtain ⟨d, rfl⟩ : ∃ d, t = N2 + 1 + d := ⟨t - (N2 + 1), by omega⟩
    rw [stay d]; exact flagT _ (Nat.le_refl _)
theorem free_ (T : Tour Lt 0 κ x (rs n)) : x.s.flag = none := by
  refine (Tk.fv0 fun k h => ?_).mpr (T.all.flag.symm.trans (by rw [mem_eq]; exact (read64_lay (offb_ok (l := [(L.ad (.sh 0), 8)]) (by decide +kernel) _ List.mem_cons_self)).trans (flag_ _)))
  by_cases c : k < 16
  · exact c
  · have := (T.inv.hold k).mpr h
    rw [T.inv.far k (by omega)] at this; cases this
theorem goW_l {C C' : Sf} {out : Bool} (h : goW C out = .leave C') : C' = C ∧ out = true := by cases out <;> cases h; exact ⟨rfl, rfl⟩
theorem goW_e {C C' : Sf} {out : Bool} (h : goW C out = .enter C') : C' = C ∧ out = false := by cases out <;> cases h; exact ⟨rfl, rfl⟩
theorem goW_n {C : Sf} {out : Bool} : goW C out ≠ .on ∧ (∀ C', goW C out ≠ .look C') ∧ ∀ X, goW C out ≠ .call X := by
  cases out <;> exact ⟨fun h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
theorem visC {out : Bool} {v : UInt64} (h : Vis env (Ct out).sp.toNat v) : (Ct out).Kp v.toNat ∧ ¬ L.wS 0 v.toNat := by
  obtain ⟨p, q⟩ := DemoTr.visC (out := out) h
  exact ⟨fun i hi w n b => p i hi w n (by rw [← ctw]; exact b), q⟩
/-- The word of the first one's state where it goes into a trap. -/
theorem st_ (out : Bool) : read64 (a (ti out)).mem (L.ad (.st 0)) = UInt64.ofNat (if out then 2 else 3) := by
  have h := (mem_ out).2.1.2.2
  cases out <;> exact h

/-- **What is asked of each step holds.** -/
theorem asks_ (n : Nat) (x : Tst) (hx : Rea Lt 0 κ Zt rs ks (DemoTr.xs false) n x) (T : Tour Lt 0 κ x (rs n)) : Asks Lt 0 Zt x (rs n) (ks n) (rs (n + 1)) := by
  have calm : ∀ k a, Stw.Calm x.s k a := fun _ _ h => absurd (free_ T) h.1
  by_cases c : n % 2 = 0
  · obtain ⟨hp, h⟩ := J.rea hx
    obtain ⟨e1, e2, e3, e4⟩ := tm0 c
    have hm := (thr n).1
    have hp0 := pc0 n
    have i := T.all.is 0 (by decide)
    have μ0 : x.μ 0 = 0 := by have q := T.at_; rw [hp] at q; exact q.1
    rw [e1]
    have np : ∀ {X m0 r} {Q : Prop}, x.p = .flag X m0 r → Q := fun q => by rw [hp] at q; cases q
    rcases h with ⟨g, hr, l⟩ | ⟨out, g, hr, -⟩
    · rw [hr] at i
      obtain ⟨i1, i2, -⟩ := i
      rcases act_ hp0 with ⟨out, e, q⟩ | ⟨⟨n0, n1⟩, q⟩
      · have M : (rs n).mem = ((a (ti out)).lay Q (u (cn n)).mem).mem := by rw [mem_eq, e]; rfl
        have sQ : read64 ((a (ti out)).lay Q (u (cn n)).mem).mem (L.ad (.st 0)) = read64 (a (ti out)).mem (L.ad (.st 0)) := read64_lay (offb_ok (l := [(L.ad (.st 0), 8)]) (by decide +kernel) _ List.mem_cons_self)
        have mQ : read64 ((a (ti out)).lay Q (u (cn n)).mem).mem (L.ad (.mi 0 1)) = read64 (a (ti out)).mem (L.ad (.mi 0 1)) := read64_lay (offb_ok (l := [(L.ad (.mi 0 1), 8)]) (by decide +kernel) _ List.mem_cons_self)
        have i2 : read64 (rs n).mem (L.ad (.st 0)) = _ := i2
        rw [M, sQ, st_ out] at i2
        refine ⟨calm 0, fun _ _ _ o => ?_, fun _ g' C hr' o => ?_, fun _ g' C hr' o => ?_, fun _ _ _ _ o => ?_, fun _ _ _ _ o => ?_, fun _ _ _ _ q => np q⟩
        · rw [q] at o; exact absurd o goW_n.1
        · obtain ⟨rfl, rfl⟩ := goW_e (q.symm.trans o)
          refine ⟨?_, μ0, okC _, ofC _, rfl, by rw [M]; exact fixQ (fixC _), _, _, fun v => by rw [hm, e]; exact startQ (startC false v)⟩
          rcases i1 with a | a | a
          · exact a
          · rw [a] at i2; exact absurd i2 (by decide)
          · rw [a] at i2; exact absurd i2 (by decide)
        · obtain ⟨rfl, rfl⟩ := goW_l (q.symm.trans o)
          refine ⟨?_, .inl (free_ T), okC _, ofC _, rfl, by rw [M]; exact fixQ (fixC _), ⟨_, _, by rw [hm, e]; exact startQ (startC true g'.n)⟩, by rw [M]; show _ ≤ (read64 _ (L.ad (.mi 0 1))).toNat; rw [mQ]; exact (mem_ true).2.2 rfl⟩
          rcases i1 with a | a | a
          · rw [a] at i2; exact absurd i2 (by decide)
          · exact a
          · rw [a] at i2; exact absurd i2 (by decide)
        · rw [q] at o; exact absurd o (goW_n.2.1 _)
        · rw [q] at o; exact absurd o (goW_n.2.2 _)
      · have m : (rs (n + 1)).mem = (rs n).mem := by
          rw [mem_eq, mem_eq, e3, e4, a_s, ret_ (by omega)]; rfl
        refine ⟨calm 0, fun _ _ _ _ => ⟨fun _ _ _ _ _ => by rw [m], ⟨x.μ 0, .same fun _ _ => by rw [m], fun _ => μ0⟩, fun _ _ _ => by rw [m]⟩, fun _ _ _ _ o => ?_, fun _ _ _ _ o => ?_, fun _ _ _ _ o => ?_, fun _ _ _ _ o => ?_, fun _ _ _ _ q => np q⟩
        all_goals rw [q] at o; cases o
    · refine ⟨calm 0, fun _ _ q => ?_, fun _ _ _ q => ?_, fun _ _ _ q => ?_, fun _ _ _ q => ?_, fun _ _ _ q => ?_, fun _ _ _ _ q => np q⟩
      all_goals rw [hr] at q; cases q
  · obtain ⟨e1, -⟩ := tm1 c
    have h1 : ks n ≠ 0 := c
    have hp := (J.rea hx).1
    rw [e1]
    refine ⟨calm 1, fun _ g hr q => ⟨q_Prg fun _ => mem_1 h1, ⟨x.μ 1, .same fun _ s => mem_1 h1 fun q => q_Shd q s, fun c => ?_⟩, fun _ _ d => absurd (by rw [hp]; trivial) d⟩, fun _ _ _ _ q => ?_, fun _ _ _ _ q => ?_, fun _ _ _ _ q => ?_, fun _ _ _ _ q => ?_, fun _ _ _ q => by cases q⟩
    · exact T.rest.z 1 (by decide) (by decide) (.inr (c.resolve_left (by decide)))
    all_goals rw [act1] at q; cases q

/-! ## All of it -/

/-- What there is to say of the words at which it is in its program: none of them touches memory, asks the kernel or is a call; the traps begin at the two, and at no other. -/
theorem p0T : ∀ t ∈ [0, N1, N2, N2 + 1], tch code 0x400000 (a t) = [] ∧ fetch code 0x400000 (a t).pc.toNat ≠ some wClrex ∧ fetch code 0x400000 (a t).pc.toNat ≠ some wSvc ∧ (a t).pc ≠ 0x400000 ∧ (a t).pc ≠ P1 0x400000 := by decide +kernel
theorem trT : ∀ out, trapT out <+: code'.drop (io out) ∧ (trapT out <+: code'.drop (io (!out)) → False) ∧ (trapT out <+: code'.drop 1587 → False) ∧ (trapT out <+: code'.drop 1588 → False) := by decide +kernel
theorem p0_ (h : t = 0 ∨ t = N1 ∨ N2 ≤ t) : tch code 0x400000 (a t) = [] ∧ fetch code 0x400000 (a t).pc.toNat ≠ some wClrex ∧ fetch code 0x400000 (a t).pc.toNat ≠ some wSvc ∧ (a t).pc ≠ 0x400000 ∧ (a t).pc ≠ P1 0x400000 := by
  rcases h with rfl | rfl | h
  · exact p0T _ (by decide)
  · exact p0T _ (by decide)
  · rcases Nat.lt_or_eq_of_le h with h | rfl
    · obtain ⟨d, rfl⟩ : ∃ d, t = N2 + 1 + d := ⟨t - (N2 + 1), by omega⟩
      rw [stay d]; exact p0T _ (by decide)
    · exact p0T _ (by decide)
theorem wdi (out : Bool) : wd (ti out) = io out := match out with | false => wd_.1.1 | true => wd_.1.2
theorem tpI (out : Bool) : Tp code' Lt.base (a (ti out)).pc out := ⟨io out, by rw [pcN, wdi]; rfl, (trT out).1⟩
theorem tp_eq {out : Bool} (h : t = 0 ∨ t = N1 ∨ N2 ≤ t) (p : Tp code' Lt.base (a t).pc out) : t = ti out := by
  obtain ⟨i, e, q⟩ := p
  have e : 0x400000 + 4 * wd t = 0x400000 + 4 * i := (pcN t).symm.trans e
  obtain rfl : wd t = i := by omega
  obtain ⟨-, b, c, d⟩ := trT out
  rcases h with rfl | rfl | h
  · cases out
    · rfl
    · rw [wd_.1.1] at q; exact (b q).elim
  · cases out
    · rw [wd_.1.2] at q; exact (b q).elim
    · rfl
  · rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [end_ h] at q; exact (d q).elim
    · rw [wd_.2] at q; exact (c q).elim
theorem JX (P : Pth Lt 0 κ Zt rs ks) (e : P.X 0 = DemoTr.xs false) (n : Nat) : J (tm n) (P.X n) := by
  induction n with
  | zero => rw [e]; exact J0
  | succ n ih => exact (ih.tns (P.tn n)).go (P.go n) (P.tX _)

/-- What the program takes to be left alone is not the second thread's word. -/
theorem visQ {out : Bool} {v : UInt64} (h : Vis env (Ct out).sp.toNat v) : ¬ Q v.toNat := fun q => (visC h).2 (q_wS q)
theorem alone_ (P : Pth Lt 0 κ Zt rs ks) (e : P.X 0 = DemoTr.xs false) : P.Alone code' (fun _ => L.wS 0) env 0x400000 := by
  have jy : ∀ n, J (tm n) (P.Y n) := fun n => (JX P e n).tns (P.tn n)
  have jb : ∀ n y, P.Bt n y → J (tm n) y := fun n y b => (JX P e n).tns b.1
  exact {
    env := DemoSt.ok
    tr := by decide +kernel
    off := fun n _ p => by rw [(thr n).1, tch_lay, show tch Lt.code Lt.base (a (tm n)) = [] from (p0_ ((jy n).p0 p)).1]; intro _ h; cases h
    oth := fun n k0 _ z d => mem_1 k0 fun q => d (q_wS q)
    ex := fun n k0 _ i h => by
      have q := ins_ n; rw [k0] at q
      rw [q.1] at h; cases h; exact q.2
    clr := fun n _ p => by rw [pc0]; exact (p0_ ((jy n).p0 p)).2.1
    svc := fun n _ p h => by rw [pc0] at h; exact absurd h (p0_ ((jy n).p0 p)).2.2.1
    on := fun n y _ b p h => by
      rw [pc0] at h
      have p := (jb n y b).p0 p
      rcases act_ (pc0 n) with ⟨out, e, -⟩ | ⟨-, q⟩
      · rcases h with h | ⟨-, h⟩
        · exact absurd h (p0_ p).2.2.2.1
        · rw [e] at h; exact absurd (tpI out) (h out)
      · exact q
    call := fun n y _ b p h => by rw [pc0] at h; exact absurd h (p0_ ((jb n y b).p0 p)).2.2.2.2
    trap := fun n y out _ b p h => by
      rw [pc0] at h
      exact ⟨Ct out, act_t ((pc0 n).trans (by rw [tp_eq ((jb n y b).p0 p) h]))⟩
    vis := fun n y X _ _ _ q => by
      rcases act_ (pc0 n) with ⟨out, -, q'⟩ | ⟨-, q'⟩ <;> rw [q'] at q
      · exact absurd q (goW_n.2.2 _)
      · cases q
    gb := fun n y X m0 ρ _ b h => by rw [(jb n y b).1] at h; cases h
    tvis := fun n y C out _ _ _ q v hv => by
      rcases act_ (pc0 n) with ⟨out', -, q'⟩ | ⟨-, q'⟩ <;> rw [q'] at q
      · obtain rfl : C = Ct out' := by cases out <;> cases out' <;> cases q <;> rfl
        exact visC hv
      · cases out <;> cases q
    toth := fun n C g k0 _ hr x hv => by
      rcases (jy n).2 with ⟨_, q, -⟩ | ⟨out, _, q, -⟩ <;> rw [hr] at q <;> cases q
      exact mem_1 k0 (visQ hv) }

theorem lay_mem {m m' : A} {G : Nat → UInt8} (h : m = m'.lay Q G) : m = m'.lay Q m.mem := by
  subst h
  show A.mk .. = A.mk ..
  unfold A64proof.A.lay; dsimp only
  congr 1; funext y
  by_cases c : Q y
  · rw [lay_in c, lay_in c, lay_in c]
  · rw [lay_out c, lay_out c]
/-- **It goes into a trap and comes out at the end**, `te out` steps after the first; the bytes that its program takes to be left alone are what they were. -/
theorem trip (P : Pth Lt 0 κ Zt rs ks) (e : P.X 0 = DemoTr.xs false) {out : Bool} (k0 : ks n = 0) (hy : P.Pos n y) (p : y.P0) (ht : tm n = ti out) :
    P.Ent n ∧ ∃ n', P.Bkt n n' ∧ tm n' = te out ∧ (rs n').m 0 = (a (te out)).lay Q (rs n').mem ∧ ∀ v, Vis env (Ct out).sp.toNat v → (rs n').mem v.toNat = (rs n).mem v.toNat := by
  have ha : Zt.act (rs n) 0 = goW (Ct out) out := act_t ((pc0 n).trans (by rw [ht]))
  refine ⟨⟨k0, y, hy.2, p, Ct out, by rw [ha]; exact match out with | false => .inl rfl | true => .inr rfl⟩, ?_⟩
  have kp : ∀ v, Vis env (Ct out).sp.toNat v → (Ct out).Kp v.toNat := fun v h => (visC h).1
  obtain ⟨-, I, -⟩ := P.goT (E := env) k0 hy p ha kp
  rcases P.outT kp (fun _ _ k1 _ _ _ hv => mem_1 k1 (visQ hv)) I with ⟨n', x, b, -, -, -, -, ⟨pc, g, o⟩, h⟩ | h
  · rw [(thr n').1] at o
    have o := out_eq o
    exact ⟨n', b, o, by rw [← o]; exact lay_mem (thr n').1, h⟩
  · -- a moment later than the end
    exfalso
    let i := n + (2 * N2 + 2)
    have l : N2 < tm i := by show N2 < (n + (2 * N2 + 2) + 1) / 2; omega
    have q := (JX P e i).tns (P.tn i)
    refine h i (by show n < n + _; omega) ⟨q.1, ?_⟩
    rcases q.2 with ⟨g, q, -⟩ | ⟨out, -, -, -, q⟩
    · exact ⟨g, q⟩
    · have := te_le out; omega

/-- A step of the second one's, or a turn, leaves the first one in its program. -/
theorem one (N : Nx Zt 1 x w y w') (h : x.P0) : y.P0 := by
  obtain ⟨hp, g, e⟩ := h
  obtain ⟨r, q⟩ := N.R
  exact ⟨((N.p.resolve_right fun q => absurd q.1 (by decide)).1).trans hp, g, by rw [q]; exact (upt_ne (by decide)).trans e⟩
theorem tour_ (P : Pth Lt 0 κ Zt rs ks) (b : P.Bt n y) : Tour Lt 0 κ y (rs n) := by
  have : ∀ {x z w'}, Tns Lt 0 κ Zt (ks n) (rs n) w' x z → Tour Lt 0 κ x (rs n) → Tour Lt 0 κ z (rs n) := fun T => by
    induction T with
    | nil => exact id
    | cons _ _ B _ ih => exact fun _ => ih B
  exact this b.1 (P.tX n)

/-- Between a trap's first word and its end it is in the trap. -/
theorem mid_ {out : Bool} (h : J t x) (l : ti out < t) (l' : t < te out) : ∃ g, x.R 0 = .sf (Ct out) g := by
  rcases h.2 with ⟨_, _, q⟩ | ⟨o, g, e, q, q'⟩
  · exfalso; unfold N1 N2 at q
    cases out
    · have l' : t < 64 := l'; have l : 0 < t := l; omega
    · have l' : t < 123 := l'; have l : 64 < t := l; omega
  · cases out <;> cases o
    · exact ⟨g, e⟩
    · have l' : t < 64 := l'; have q : 64 ≤ t := q; omega
    · have l : 64 < t := l; have q' : t ≤ 64 := q'; omega
    · exact ⟨g, e⟩

/-- **A run in which the first thread goes into a safe region and comes out of it**, while the second one writes, and all that is asked holds of it (`Pth.Alone`): it goes into 0x542 with step 0, is back when it has made 64 steps, goes into 0x543 at once, and is back when it has made 123.
Every other step is the second one's, which counts in a word of its stack all the while (`counts`); two of its stores are named, step 7 of the run, where the first one is in 0x542, and step 151, where it is in 0x543.  The first one is back as if it had been alone, but for that word, and the bytes that its program takes to be left alone are what they were. -/
theorem roundT (hκ : ∀ j M, (κ j).put M = M) : ∃ P : Pth Lt 0 κ Zt rs ks, P.X 0 = DemoTr.xs false ∧ P.Alone code' (fun _ => L.wS 0) env 0x400000 ∧
    (P.Ent 0 ∧ ∃ n, P.Bkt 0 n ∧ (rs n).m 0 = (a N1).lay Q (rs n).mem ∧ ∀ v, Vis env 0x40080000 v → (rs n).mem v.toNat = (rs 0).mem v.toNat) ∧
    (P.Ent (2 * N1) ∧ ∃ n, P.Bkt (2 * N1) n ∧ (rs n).m 0 = (a N2).lay Q (rs n).mem ∧ ∀ v, Vis env 0x40080000 v → (rs n).mem v.toNat = (rs (2 * N1)).mem v.toNat) ∧
    ((∃ g, (P.X 7).R 0 = .sf (Ct false) g) ∧ ks 7 = 1 ∧ read64 (rs 7).mem 0x24FFFF00 = 0 ∧ read64 (rs 8).mem 0x24FFFF00 = 1) ∧
    ((∃ g, (P.X 151).R 0 = .sf (Ct true) g) ∧ ks 151 = 1 ∧ read64 (rs 151).mem 0x24FFFF00 = 24 ∧ read64 (rs 152).mem 0x24FFFF00 = 25) := by
  obtain ⟨P, e⟩ := Tour.path okL hκ nshA start_ (fun n => by unfold ks; omega) own_ asks_
  have b := fun n => (P.pos n)
  obtain ⟨e1, n1, b1, t1, m1, v1⟩ := trip (n := 0) (out := false) P e rfl (b 0) (by rw [e]; exact ⟨rfl, _, rfl⟩) rfl
  refine ⟨P, e, alone_ P e, ⟨e1, n1, b1, m1, v1⟩, ?_, ⟨?_, rfl, by rw [word_]; decide, by rw [word_]; decide⟩, ⟨?_, rfl, by rw [word_]; decide, by rw [word_]; decide⟩⟩
  rotate_left
  · exact mid_ (JX P e 7) (by decide) (by decide)
  · exact mid_ (JX P e 151) (by decide) (by decide)
  -- in its program again before the second trap
  have w : ∃ y, P.Pos (2 * N1) y ∧ y.P0 := by
    obtain ⟨-, ⟨y, by_, p⟩, -⟩ := b1
    have t1 : (n1 + 1) / 2 = 64 := t1
    by_cases c : n1 = 2 * N1
    · subst c; exact ⟨y, ⟨tour_ P by_, by_⟩, p⟩
    · obtain rfl : n1 = 127 := by unfold N1 at c; omega
      refine ⟨P.X 128, b 128, ?_⟩
      have g := P.go 127
      have s1 : ∀ {x z w'}, Tns Lt 0 κ Zt 1 (rs 127) w' x z → x.P0 → z.P0 := fun T => by
        induction T with
        | nil => exact id
        | cons _ N _ _ ih => exact fun h => ih (one N h)
      exact one g (s1 by_.2 p)
  obtain ⟨y, h, p⟩ := w
  obtain ⟨e2, n2, b2, -, m2, v2⟩ := trip (n := 2 * N1) (out := true) P e rfl h p rfl
  exact ⟨e2, n2, b2, m2, v2⟩

end DemoRd
end A64proof
