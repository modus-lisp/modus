import A64proof.Proofs.Handler
import A64proof.Proofs.Entry

/-!
# The handler traps

`setjmp_ok`, `clear_ok`: the activation and the handler stack after the trap.  (`longjmp` is in `Jump`.)
-/
namespace A64proof
open Mvmproof

variable [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A} {code : List UInt32} {base : Nat}

/-- The system's bytes are not the stack's, the program's or the configuration's. -/
theorem Env.Ok.sys {c : Env} (h : c.Ok) {x : UInt64} (hx : Hw c.fs x ∨ Hs c.fs x) : (x.toNat < c.lo ∨ c.hi ≤ x.toNat) ∧ ¬ c.O x ∧ ¬ Cfg x :=
  ⟨h.apart x (h.hT x hx).1, fun ho => ho.2 (h.hT x hx).1, (h.hT x hx).2⟩

/-- Nothing but scratch registers, the flags, and the handler traps' bytes. -/
theorem ARep.sys (h : ARep c K B m) {hd : Nat} (hr : ∀ r, Live r → m'.reg r = m.reg r) (hsp : m'.sp = m.sp)
    (hm : ∀ x : UInt64, ¬ (Hw c.fs x ∨ Hs c.fs x) → m'.mem x.toNat = m.mem x.toNat) :
    ARep { c with w := m'.mem } K { B with s := B.s.clobber, hd := hd } m' := by
  have r29 := hr 29 (by unfold Live; omega)
  have so : ∀ {x : UInt64}, c.lo ≤ x.toNat → x.toNat < c.hi → m'.mem x.toNat = m.mem x.toNat := fun h1 h2 => hm _ fun hx => by
    have := (h.env.sys hx).1; omega
  have A := h.finishW (s' := B.s.clobber) (K' := K) (w' := m'.mem) (m' := m') (fun v hv hk => ?_) (flagsOk_none _ rfl rfl) (fun r hr' => hr r (by unfold Live; omega)) hsp
    (fun x hx => (hm x fun h' => (h.env.sys h').2.1 hx).trans (h.heap x hx)) (fun x h1 h2 _ => so (by have := h.low; omega) h2)
    (fun x hx => hm x fun h' => (h.env.sys h').2.2 hx) (fun x _ => rfl)
  · exact { A with regs := A.regs, flags := A.flags, heap := A.heap, stk := A.stk, slots := A.slots, args := A.args, geo := A.geo, top := A.top, cenv := A.cenv, park := A.park }
  · show vget m' v = B.s.reg v
    rw [← h.regs v hv hk]
    unfold vget
    cases hp : phys v with
    | some p => exact hr p (phys_live hp)
    | none =>
      have := vslot_nat h.big (phys_none hv hp); have := phys_none hv hp
      have h1 := h.fp; have h2 := h.top; have h3 := h.geo; have h4 := h.env.hi; have h5 := Loc.lo; have h6 := h.low
      simp only
      rw [vslot_eq r29]
      refine rd_congr (by omega) fun x x1 x2 => ?_
      have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
      have := so (x := UInt64.ofNat x) (by omega) (by omega)
      rwa [e] at this

theorem fx_live {X : List Nat} (h : Fx X m m') (hX : ∀ r ∈ X, 9 ≤ r ∧ r < 18 := by decide) : ∀ r, Live r → m'.reg r = m.reg r :=
  fun r hr => h.1 r fun hx => by have := hX r hx; unfold Live at hr; omega

/-- x30's word. -/
theorem hs30 {fs : UInt64} {M : Nat → UInt8} {v : UInt64} {x : UInt64} (h : ¬ Hs fs x) : write64 M (at' fs 0x1000FFF0) v x.toNat = M x.toNat := by
  rw [hs_iff] at h; exact at_out M (by omega) (by omega)

theorem hw_hs {fs x : UInt64} (h : Hw fs x) : ¬ Hs fs x := by
  rw [hw_iff] at h; rw [hs_iff]; omega

theorem Stored.congr {fs : UInt64} {L : List Hfr} {M M' : Nat → UInt8} (h : Stored fs L M) (e : ∀ x : UInt64, Hw fs x → M' x.toNat = M x.toNat)
    (hL : L.length ≤ 170) : Stored fs L M' :=
  ⟨(read_hw e (by unfold hDep; omega)).trans h.1, fun i g hg => by
    have hi := (List.getElem?_eq_some_iff.mp hg).1
    exact (h.2 i g hg).keep fun p p1 p2 => read_hw e (by unfold hFrm at p1 p2; omega)⟩

/-- What the word holds, in memory that differs from the program's in the system's bytes at most. -/
theorem ARep.via (h : ARep c K B m) {a : UInt64} {v : Option UInt64} (hv : Via c.toEnv B.s a v) {M : Nat → UInt8} (hM : ∀ x : UInt64, ¬ Hs c.fs x → M x.toNat = m.mem x.toNat) :
    ∀ w, v = some w → read64 M a = w := fun w e => by
  obtain ⟨hO, hw⟩ := hv w e
  rw [← hw, readZ_8]
  exact read64_agree fun j hj => (hM _ fun hs => (h.env.sys (.inr hs)).2.1 (hO j hj)).trans (h.heap _ (hO j hj))

theorem keep_len (H : List UInt32) : (keepT H).length = 5 + H.length + 5 := by
  simp only [keepT, tlsT, List.length_append, List.length_cons, List.length_nil]

/-! ## `clear-handler` -/

theorem clear_ok {L : List Hfr} {f : Hfr} {i j : Nat} {v : Option UInt64} {H : List UInt32} (hA : ARep c K B m) (hv : Via c.toEnv B.s popV v) (ht : m.tp = c.fs) (hW : Win c.fs (L ++ [f]) c.w) (hL : L.length = B.hd) (h0 : 0 < B.hd)
    (hK : CallH code base (i + 5) 0xF98 hPopT v H) (hI : HasAt code i (clearT H) j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    Reach code base j m (fun m' => ARep { c with w := m'.mem } K { B with s := B.s.clobber, hd := B.hd - 1 } m' ∧ Win c.fs L m'.mem) := by
  obtain ⟨hj, hI⟩ := hI
  obtain rfl : j = i + 5 + H.length + 5 := by rw [hj]; have := keep_len H; unfold clearT; omega
  obtain ⟨n, hn⟩ : ∃ n, B.hd = n + 1 := ⟨B.hd - 1, by omega⟩
  have W1 : Win c.fs (L ++ [f]) (write64 m.mem (at' c.fs 0x1000FFF0) (m.reg 30)) := hW.congr fun x hx => (hs30 (hw_hs hx)).trans (hA.win x hx)
  obtain ⟨hk, hd⟩ := W1.dep (k := n + 1) (by simp [hL, hn])
  refine (keep_ok (popM m.tp n) (fun M x hx => popM_out hx) hK hI hb hp (by decide) hA.r18 (hA.via hv fun x hx => by rw [ht]; exact hs30 hx) fun s b m1 h1 h2 h3 h4 h5 h6 => ?_).mono fun m' ⟨a1, a2⟩ => ?_
  · have := pop_ok (k := n) h1 h2 h3 h4 (by omega) (by rw [h6, h5, ht]; exact hd)
    rwa [h5] at this
  · rw [ht] at a2
    refine ⟨hA.sys (fx_live a1) a1.2 fun x hx => ?_, by rw [a2]; exact W1.pop (by omega)⟩
    rw [a2, popM_out fun h => hx (.inl h), hs30 fun h => hx (.inr h)]

/-! ## `setjmp` -/

theorem park_off {v : Nat} (h : 9 ≤ v ∧ v ≤ 15) : slotOff v < 32768 ∧ slotOff v % 8 = 0 ∧ slotOff v + 8 + 8 * (v - 9) = Loc.L := by
  have := Loc.lo; have := Loc.hi; have := Loc.al
  unfold slotOff; omega

/-- The parked words' bytes. -/
def Pk (m : A) (x : Nat) : Prop := (m.reg 29).toNat + Loc.L ≤ x + 40 ∧ x < (m.reg 29).toNat + Loc.L

/-- The word V`v` is parked in. -/
def pslot (m : A) (v : Nat) : UInt64 := m.reg 29 + UInt64.ofNat (slotOff v)

theorem pslot_nat (h : (m.reg 29).toNat + Loc.L < 2 ^ 64) {v : Nat} (hv : 9 ≤ v ∧ v ≤ 15) : (pslot m v).toNat + 8 + 8 * (v - 9) = (m.reg 29).toNat + Loc.L := by
  have := park_off hv; unfold pslot; rw [off_nat (by omega)]; omega

theorem seg_park : Seg parkT (fun m m' => (m.reg 29).toNat + Loc.L < 2 ^ 64 → m'.reg = m.reg ∧ m'.sp = m.sp ∧ m'.fl = m.fl ∧
    (∀ x, ¬ Pk m x → m'.mem x = m.mem x) ∧ ∀ p ∈ parks, read64 m'.mem (pslot m p.1) = m.reg p.2) := by
  have T : ∀ {v p}, p < 32 → 9 ≤ v ∧ v ≤ 15 → decode (eStr p 29 (slotOff v)).toNat = some (.str p 29 (slotOff v)) := fun h1 h2 =>
    dec_str h1 (by decide) (park_off h2).1 (park_off h2).2.1
  refine (seg_cons (T (v := 9) (p := 6) (by decide) (by decide)) <| seg_cons (T (v := 10) (p := 7) (by decide) (by decide)) <|
    seg_cons (T (v := 11) (p := 4) (by decide) (by decide)) <| seg_cons (T (v := 12) (p := 5) (by decide) (by decide)) <|
    seg_w (T (v := 13) (p := 8) (by decide) (by decide))).mono fun m m' h hb => ?_
  simp only [ex_str' (show 6 < 31 by decide) (show 29 < 31 by decide), ex_str' (show 7 < 31 by decide) (show 29 < 31 by decide),
    ex_str' (show 4 < 31 by decide) (show 29 < 31 by decide), ex_str' (show 5 < 31 by decide) (show 29 < 31 by decide), ex_str' (show 8 < 31 by decide) (show 29 < 31 by decide)] at h
  subst h
  have hL := Loc.lo
  have n9 := pslot_nat hb (v := 9) (by decide); have n10 := pslot_nat hb (v := 10) (by decide); have n11 := pslot_nat hb (v := 11) (by decide)
  have n12 := pslot_nat hb (v := 12) (by decide); have n13 := pslot_nat hb (v := 13) (by decide)
  refine ⟨rfl, rfl, rfl, fun x hx => ?_, fun p hp => ?_⟩
  · unfold Pk at hx
    show write64 (write64 (write64 (write64 (write64 m.mem (pslot m 9) _) (pslot m 10) _) (pslot m 11) _) (pslot m 12) _) (pslot m 13) _ x = _
    rw [wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega)]
  · show read64 (write64 (write64 (write64 (write64 (write64 m.mem (pslot m 9) (m.reg 6)) (pslot m 10) (m.reg 7)) (pslot m 11) (m.reg 4)) (pslot m 12) (m.reg 5)) (pslot m 13) (m.reg 8)) _ = _
    simp only [parks, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp only
    · rw [rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
    · rw [rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
    · rw [rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
    · rw [rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
    · rw [read64_write64]

/-- The landing's words. -/
theorem seg_land : Seg landT (fun m m' => (∀ r, r ∉ [18, 6, 7, 4, 5, 8] → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.fl = m.fl ∧ m'.reg 18 = 0x10000000 ∧
    ∀ p ∈ parks, m'.reg p.2 = read64 m.mem (pslot m p.1)) := by
  have T : ∀ {v p}, p < 32 → 9 ≤ v ∧ v ≤ 15 → decode (eLdr p 29 (slotOff v)).toNat = some (.ldr p 29 (slotOff v)) := fun h1 h2 =>
    dec_ldr h1 (by decide) (park_off h2).1 (park_off h2).2.1
  refine (seg_cons (dec_movz (d := 18) (i := 0x1000) (hw := 1) (by decide) (by decide) (by decide)) <|
    seg_cons (T (v := 9) (p := 6) (by decide) (by decide)) <| seg_cons (T (v := 10) (p := 7) (by decide) (by decide)) <|
    seg_cons (T (v := 11) (p := 4) (by decide) (by decide)) <| seg_cons (T (v := 12) (p := 5) (by decide) (by decide)) <|
    seg_w (T (v := 13) (p := 8) (by decide) (by decide))).mono fun m m' h => ?_
  simp only [ex_movz (show 18 < 31 by decide), ex_ldr (show 6 < 31 by decide) (show 29 < 31 by decide), ex_ldr (show 7 < 31 by decide) (show 29 < 31 by decide),
    ex_ldr (show 4 < 31 by decide) (show 29 < 31 by decide), ex_ldr (show 5 < 31 by decide) (show 29 < 31 by decide), ex_ldr (show 8 < 31 by decide) (show 29 < 31 by decide)] at h
  subst h
  refine ⟨fun r hr => ?_, rfl, rfl, rfl, ?_, fun p hp => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [A.put, upd, hr]
  · simp [A.put, upd]
  · simp only [parks, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [A.put, upd, pslot]

/-- V9-V13 parked. -/
theorem ARep.parked (h : ARep c K B m) (hr : m'.reg = m.reg) (hsp : m'.sp = m.sp) (hf : m'.fl = m.fl) (hm : ∀ x, ¬ Pk m x → m'.mem x = m.mem x)
    (hp : ∀ p ∈ parks, read64 m'.mem (pslot m p.1) = m.reg p.2) :
    ARep c K { B with slot := fun i => if 265 ≤ i ∧ i ≤ 269 then Mvmproof.known K B.s (i - 256) else B.slot i } m' := by
  have h1 := h.fp; have h2 := h.top; have h3 := h.geo; have h4 := h.env.hi; have h5 := Loc.lo; have h5' := Loc.hi; have h6 := h.low
  have rd : ∀ a : UInt64, a.toNat + 8 ≤ 2 ^ 64 → a.toNat + 48 ≤ (m.reg 29).toNat + Loc.L ∨ (m.reg 29).toNat + Loc.L ≤ a.toNat → read64 m'.mem a = read64 m.mem a :=
    fun a a1 a2 => rd_congr a1 fun x x1 x2 => hm x (by unfold Pk; omega)
  have out : ∀ x : UInt64, x.toNat < c.lo ∨ c.hi ≤ x.toNat → m'.mem x.toNat = m.mem x.toNat := fun x hx => hm _ (by unfold Pk; omega)
  refine ⟨h.env, fun v hv hk => ?_, flagsOk_keep rfl rfl hf h.flags, by rw [hr]; exact h.r18, by rw [hr]; exact h.r28, by rw [hr]; exact h.fp, by rw [hr, hsp]; exact h.geo,
    by rw [hsp]; exact h.low, h.top, fun x hx => (out x hx.1).trans (h.heap x hx), fun x hx => (out x (h.env.apart x (h.env.cfg x hx))).trans (h.cfg x hx),
    fun j w hj a e => ?_, fun i w hi hw a e => ?_, fun p hp a e => ?_, fun x x1 x2 => (hm x (by unfold Pk; omega)).trans (h.up x x1 x2), h.args,
    fun w hw => by rw [hr]; exact h.cenv w hw, fun x hx => (out x (h.env.apart x (h.env.fixT (.inr hx)))).trans (h.win x hx), fun v w v1 v2 hw a e => ?_⟩
  · rw [← h.regs v hv hk]
    unfold vget
    cases hq : phys v with
    | some p => simp only; rw [hr]
    | none =>
      have := vslot_nat h.big (phys_none hv hq); have := phys_none hv hq
      simp only
      rw [vslot_eq (m := m) (m' := m') (by rw [hr]), rd _ (by omega) (by omega)]
  · have hj' : j < B.stack.length := (List.getElem?_eq_some_iff.mp hj).1
    rw [hsp] at e
    rw [rd a (by omega) (by omega)]; exact h.stk j w hj a e
  · rw [hr] at e
    have : 8 * i + 80 < Loc.L := by unfold nslots at hi; omega
    have hw : B.slot i = some w := by
      have hn : ¬ (265 ≤ i ∧ i ≤ 269) := by omega
      simpa only [if_neg hn] using hw
    rw [rd a (by omega) (by omega)]; exact h.slots i w hi hw a e
  · rw [hr] at e
    have := saves_le p hp
    rw [rd a (by omega) (by omega)]; exact h.save p hp a e
  · rw [hr] at e
    have hw : Mvmproof.known K B.s v = some w := by
      have hn : 265 ≤ 256 + v ∧ 256 + v ≤ 269 := by omega
      simp only [if_pos hn] at hw
      rwa [show 256 + v - 256 = v by omega] at hw
    have ea : a = pslot m v := u64_eq (by have := pslot_nat h.big (v := v) (by omega); omega)
    have ov : okReg v := by unfold okReg; omega
    have key : ∀ p, (v, p) ∈ parks → phys v = some p → read64 m'.mem a = w := fun p h1 h2 => by
      rw [ea, hp _ h1, h.known ov w hw]; unfold vget; rw [h2]
    have : v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact key 6 (by decide) rfl
    · exact key 7 (by decide) rfl
    · exact key 4 (by decide) rfl
    · exact key 5 (by decide) rfl
    · exact key 8 (by decide) rfl

/-- The frame armed, VR NIL. -/
theorem arm_ok {i : Nat} (hc : armT <+: code.drop i) (hb : base + 4 * (i + 9) < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) (h18 : m.reg 18 = 0x10000000) :
    Reach code base (i + 9) m (fun m' => (∀ r, r ∉ [0, 16, 17] → m'.reg r = m.reg r) ∧ m'.reg 0 = m.reg 26 ∧ m'.sp = m.sp ∧
      (∀ x : UInt64, ¬ (0x10000180 ≤ (x - m.tp).toNat ∧ (x - m.tp).toNat < 0x10000198) → m'.mem x.toNat = m.mem x.toNat) ∧
      ∃ ip : UInt64, ip.toNat = base + 4 * (i + 9) ∧ FrAt m.tp m'.mem hArm ⟨m.sp, m.reg 29, ip⟩) := by
  have p0 : tls18T 16 17 0x180 ++ ([eAddImm 17 31 0, eStr 17 16 0, eStr 29 16 8] ++ ([eAdr 17 3] ++ [eStr 17 16 16, eMovReg 0 26])) <+: code.drop i := by simpa [armT] using hc
  have p1 := prefix_right p0
  have p2 := prefix_right p1
  have p3 := prefix_right p2
  refine ((seg_tls18 (d := 16) (sc := 17) (off := 0x180) (by decide) (by decide) (by decide) (by decide) (by decide)).reach hp
    (by simp only [tls18T, List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans p0)).trans' fun m1 hp1 h t1 => ?_
  obtain ⟨a1, a2, -, a3⟩ := h h18
  refine ((seg_cons (dec_addImm (d := 17) (n := 31) (i := 0) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_str (t := 17) (n := 16) (off := 0) (by decide) (by decide) (by decide) (by decide)) <|
    seg_w (dec_str (t := 29) (n := 16) (off := 8) (by decide) (by decide) (by decide) (by decide))).reach (i := i + 3) hp1
    (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans p1)).trans' fun m2 hp2 e2 t2 => ?_
  have ex17 : exec (.addsub false false 17 31 (.imm (UInt64.ofNat 0))) m1 = m1.put 17 m1.sp := by
    simp only [exec, A.ws, A.rs, Op2.val, awc_add]; simp [A.put]
  rw [ex17, ex_str' (by decide) (by decide), ex_str' (by decide) (by decide)] at e2
  refine (reach_1 (j := i + 7) dec_adr17 (i := i + 6) hp2 p2 (by simp only [exec, A.wz]; exact pc_next hp2 (by omega))).trans' fun m3 hp3 e3 t3 => ?_
  have ex3 : exec (.adr 17 12) m2 = m2.put 17 (m2.pc + UInt64.ofInt 12) := by simp only [exec, A.wz]; rfl
  rw [ex3] at e3
  have ip : (m2.pc + UInt64.ofInt 12).toNat = base + 4 * (i + 9) :=
    pc_off (off := 3) (i := i + 6) (j := i + 9) hp2 (by omega) hb
  refine ((seg_cons (dec_str (t := 17) (n := 16) (off := 16) (by decide) (by decide) (by decide) (by decide)) <|
    seg_w (dec_orrReg (d := 0) (n := 31) (m := 26) (by decide) (by decide) (by decide))).reach (i := i + 7) hp3
    (by simp only [List.length_cons, List.length_nil]; omega) p3).mono fun m4 e4 => ?_
  rw [ex_str' (by decide) (by decide), ex_mov (by decide) (by decide)] at e4
  generalize m2.pc + UInt64.ofInt 12 = ipw at *
  have r16 : m1.reg 16 = at' m.tp hArm := a3
  have mm : m4.mem = write64 (write64 (write64 m.mem (at' m.tp hArm) m.sp) (at' m.tp (hArm + 8)) (m.reg 29)) (at' m.tp (hArm + 16)) ipw := by
    rw [e4, e3, e2]; simp only [A.put, A.st, upd, if_true, Nat.reduceEqDiff, if_false]
    rw [r16, at_0, at_at, at_at, a2, a1.2, a1.1 29 (by decide)]
  refine ⟨fun r hr => ?_, ?_, ?_, fun x hx => ?_, ipw, ip, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [e4, e3, e2]; simp only [A.put, A.st, upd, if_neg hr.1, if_neg hr.2.2]
    exact a1.1 r (by simp [hr.2.1, hr.2.2])
  · rw [e4, e3, e2]; simp only [A.put, A.st, upd, if_true, Nat.reduceEqDiff, if_false]; exact a1.1 26 (by decide)
  · rw [e4, e3, e2]; exact a1.2
  · rw [mm, at_out _ (by unfold hArm; omega) (by unfold hArm; omega), at_out _ (by unfold hArm; omega) (by unfold hArm; omega), at_out _ (by unfold hArm; omega) (by unfold hArm; omega)]
  · rw [mm, at_ne _ (by unfold hArm; omega) (by unfold hArm; omega) (by omega), at_ne _ (by unfold hArm; omega) (by unfold hArm; omega) (by omega), read64_write64]
  · rw [mm, at_ne _ (by unfold hArm; omega) (by unfold hArm; omega) (by omega), read64_write64]
  · rw [mm, read64_write64]

theorem setjmp_ok {L : List Hfr} {i j : Nat} {v : Option UInt64} {H : List UInt32} (hA : ARep c K B m) (hv : Via c.toEnv B.s pushV v) (ht : m.tp = c.fs) (hW : Win c.fs L c.w) (hL : L.length = B.hd + 1) (h0 : B.hd < 170) (h19 : K 19 = false)
    (hK : CallH code base (i + 5) 0xF90 hPushT v H) (hI : HasAt code i (setjmpT H) j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    Reach code base j m (fun m' => ARep { c with w := m'.mem } (kill K 16) (arm K B) m' ∧
      ∃ ip : UInt64, ip.toNat = base + 4 * (i + 5 + H.length + 19) ∧ Win c.fs (L ++ [⟨m.sp, m.reg 29, ip⟩]) m'.mem) := by
  obtain ⟨hj, hI⟩ := hI
  obtain rfl : j = i + 5 + H.length + 25 := by
    rw [hj]; have := keep_len H; have : (parkT ++ (armT ++ landT)).length = 20 := rfl
    unfold setjmpT; rw [List.length_append]; omega
  have p1 : parkT ++ (armT ++ landT) <+: code.drop (i + 5 + H.length + 5) := by
    have := prefix_right hI; rwa [keep_len, show i + (5 + H.length + 5) = i + 5 + H.length + 5 by omega] at this
  have p2 := prefix_right p1
  have p3 := prefix_right p2
  have W1 : Win c.fs L (write64 m.mem (at' c.fs 0x1000FFF0) (m.reg 30)) := hW.congr fun x hx => (hs30 (hw_hs hx)).trans (hA.win x hx)
  obtain ⟨-, hd⟩ := W1.dep hL
  refine (keep_ok (pushM m.tp B.hd) (fun M x hx => pushM_out h0 hx) hK ((List.prefix_append _ _).trans hI) (by omega) hp (by decide) hA.r18 (hA.via hv fun x hx => by rw [ht]; exact hs30 hx) fun s b m1 h1 h2 h3 h4 h5 h6 => ?_).trans' fun m1 hp1 ⟨a1, a2⟩ t1 => ?_
  · have h2 : base + 4 * (s + 22) < 2 ^ 64 := h2
    have := push_ok h1 (by omega) h3 h4 h0 (by rw [h6, h5, ht]; exact hd)
    rwa [h5] at this
  rw [ht] at a2
  have St := W1.push hL h0
  rw [← a2] at St
  have A1 : ARep { c with w := m1.mem } K { B with s := B.s.clobber, hd := B.hd + 1 } m1 := hA.sys (fx_live a1) a1.2 fun x hx => by
    rw [a2, pushM_out h0 fun h => hx (.inl h), hs30 fun h => hx (.inr h)]
  -- V9-V13 parked
  refine (seg_park.reach (i := i + 5 + H.length + 5) hp1 (by simp only [parkT, parks, List.map_cons, List.map_nil, List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans p1)).trans'
    fun m2 hp2 h t2 => ?_
  obtain ⟨b1, b2, b3, b4, b5⟩ := h A1.big
  have A2 := A1.parked b1 b2 b3 b4 b5
  have ht2 : m2.tp = c.fs := t2.trans (t1.trans ht)
  -- the frame armed
  refine (arm_ok (i := i + 5 + H.length + 10) ((List.prefix_append _ _).trans p2) (by omega) hp2 A2.r18).trans' fun m3 hp3 ⟨c1, c2, c3, c4, ip, c5, c6⟩ t3 => ?_
  rw [ht2] at c4 c6
  have stk : ∀ x : UInt64, c.lo ≤ x.toNat → x.toNat < c.hi → m3.mem x.toNat = m2.mem x.toNat := fun x h1 h2 => c4 x fun h => by
    have := (A2.env.sys (c := c.toEnv) (x := x) (.inl ((hw_iff _ _).mpr (.inl h)))).1; omega
  have hm3 : ∀ x : UInt64, ¬ Hw c.fs x → m3.mem x.toNat = m2.mem x.toNat := fun x hx => c4 x fun h => hx ((hw_iff _ _).mpr (.inl h))
  have f1 := A2.fp; have f2 := A2.top; have f3 := A2.geo; have f4 := A2.env.hi; have f5 := Loc.lo; have f6 := A2.low
  have f2 : c.e.sp.toNat + 16 * B.up.length ≤ c.hi := f2
  have f1 : (m2.reg 29).toNat + Loc.L + 112 = c.e.sp.toNat := f1
  have f4 : c.hi < 2 ^ 64 := f4
  have f6 : c.lo ≤ m2.sp.toNat := f6
  have r29 : m3.reg 29 = m2.reg 29 := c1 29 (by decide)
  have rds : ∀ a : UInt64, c.lo ≤ a.toNat → a.toNat + 8 ≤ c.hi → read64 m3.mem a = read64 m2.mem a := fun a h1 h2 => rd_congr (by omega) fun x x1 x2 => by
    have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
    have := stk (UInt64.ofNat x) (by omega) (by omega)
    rwa [e] at this
  have W3 : Win c.fs (L ++ [⟨m2.sp, m2.reg 29, ip⟩]) m3.mem :=
    Stored.arm (St.congr (M' := m2.mem) (fun x hx => A2.win x hx) (by omega)) (by omega) c6 fun x _ hn => c4 x hn
  have A3 := A2.finishW (s' := (B.s.set 16 (B.s.reg 19)).clobber) (K' := kill K 16) (w' := m3.mem) (m' := m3) (fun v hv hk => by
      show vget m3 v = upd B.s.reg 16 (B.s.reg 19) v
      by_cases h16 : v = 16
      · subst h16
        have h := A2.regs 19 (by decide) h19
        simp only [upd, if_true]
        rw [show vget m3 16 = m3.reg 0 from rfl, c2]; exact h
      · have h0' : v ≠ 0 ∧ K v = false := by
          unfold kill at hk; rw [if_neg h16] at hk; split at hk
          · cases hk
          · rename_i h; exact ⟨h, hk⟩
        simp only [upd, if_neg h16]
        have hrv : vget m2 v = B.s.reg v := A2.regs v hv h0'.2
        rw [← hrv]
        unfold vget
        cases hq : phys v with
        | some p =>
          have := phys_cases hq
          exact c1 p (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        | none =>
          have := vslot_nat A2.big (phys_none hv hq); have := phys_none hv hq
          simp only; rw [vslot_eq r29, rds _ (by omega) (by omega)])
    (flagsOk_none _ rfl rfl) (fun r hr => c1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) c3
    (fun x hx => (hm3 x fun h => (A2.env.sys (c := c.toEnv) (.inl h)).2.1 hx).trans (A2.heap x hx)) (fun x h1 h2 _ => stk x (by omega) h2)
    (fun x hx => hm3 x fun h => (A2.env.sys (c := c.toEnv) (.inl h)).2.2 hx) fun x _ => rfl
  -- the landing's words, on the way in
  refine (seg_land.reach (i := i + 5 + H.length + 19) hp3 (by simp only [landT, parks, List.map_cons, List.map_nil, List.length_cons, List.length_nil]; omega) p3).mono
    fun m4 ⟨d1, d2, d3, d4, d5, d6⟩ => ?_
  have A4 := A3.same (m' := m4) (s' := (B.s.set 16 (B.s.reg 19)).clobber) (fun r _ => ?_) d2 d3 (flagsOk_none _ rfl rfl) rfl rfl
  · refine ⟨?_, ip, c5, ?_⟩
    · rw [d3]; exact A4.fpv _
    · rw [d3]
      have : m2.reg 29 = m.reg 29 := by rw [b1]; exact a1.1 29 (by decide)
      rw [b2, a1.2, this] at W3; exact W3
  · by_cases h18 : r = 18
    · subst h18; exact d5.trans A3.r18.symm
    · by_cases hq : r ∈ [6, 7, 4, 5, 8]
      · have key : ∀ v, (v, r) ∈ parks → 9 ≤ v ∧ v ≤ 15 → m4.reg r = m3.reg r := fun v hv h9 => by
          have n := pslot_nat A2.big h9
          have e1 : m4.reg r = read64 m3.mem (pslot m3 v) := d6 (v, r) hv
          have e2 : read64 m2.mem (pslot m1 v) = m1.reg r := b5 (v, r) hv
          have p3 : pslot m3 v = pslot m2 v := by unfold pslot; rw [r29]
          have p2 : pslot m2 v = pslot m1 v := by unfold pslot; rw [b1]
          have e3 : m3.reg r = m2.reg r := c1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega)
          have e4 : m2.reg r = m1.reg r := congrFun b1 r
          have e5 := rds (pslot m2 v) (by omega) (by omega)
          exact e1.trans ((congrArg _ p3).trans (e5.trans ((congrArg _ p2).trans (e2.trans (e3.trans e4).symm))))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact key 9 (by decide) (by decide)
        · exact key 10 (by decide) (by decide)
        · exact key 11 (by decide) (by decide)
        · exact key 12 (by decide) (by decide)
        · exact key 13 (by decide) (by decide)
      · exact d1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega)

end A64proof
