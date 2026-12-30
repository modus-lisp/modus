import Stage0.Proofs.Simulate

/-!
# The 64-bit code, from its entry to the jump

`instr_safe`: one instruction of the compiled code, a call of a primitive with its routine included.  `program_safe`: all of a run.
-/

namespace Stage0.Proofs
open Snpfw Snpfw.Fwl

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false

variable {H : Hw} {Z : Mode}

theorem leaves_re {s0 : St} (x : X) (h : Nat → UInt64) (m : Nat → UInt64 → UInt8) (l : Leaves s0 (re x h m)) : Leaves s0 x := by
  obtain ⟨a, b, l⟩ := l
  refine ⟨a, ⟨b.seen, b.nodup, b.pages⟩, l.imp id ?_⟩
  rintro ⟨h1, h2, h3, h4, size, hh⟩
  exact ⟨h1, h2, h3, h4, size, hh.fits, hh.hash, hh.digest, hh.pages, hh.words, hh.asked⟩

/-- `call`, of the bytes `k` into the ROM. -/
theorem call_step (hp : 32 ≤ H.cpos) {n : Nat} {x : X} {c : C} (inv : Inv H Z c) (R : Rel x c) (hpc : x.pc < code.length) (hs : InStk (x.reg .rsp - 8)) {t : Nat}
    (ht : Rom.base + t < 2 ^ 64) (hd : At H (codeAt code x.pc) (.known (.call ((Rom.base + t : Nat) : Int))) 5)
    (h : ∀ c1, Inv H Z c1 → c1.rip = Rom.base + t → c1.reg = (c.set 4 (c.reg 4 - 8)).reg → c1.zf = c.zf → c1.cf = c.cf →
      c1.st.mem = wr c.st.mem (c.reg 4 - 8) (.ofNat (Rom.base + codeAt code x.pc + 5)) → c1.st.rmp = c.st.rmp → c1.st.shared = c.st.shared → c1.st.host = c.st.host →
      c1.st.nexit = c.st.nexit → c1.st.hostMem = c.st.hostMem → c1.st.nload = c.st.nload →
      c1.st.trace = c.st.trace ++ [.store (c.reg 4 - 8) 8] → Safe H Z n (.high c1)) : Safe H Z (n + 1) (.high c) := by
  obtain ⟨h1, h2, h3⟩ := pc_ok R hpc
  have h4 : c.reg 4 = x.reg .rsp := R.reg .rsp
  have hs : Stk (c.reg 4 - 8) := by rw [h4]; exact (stkOf hs)
  let c0 := { c with rip := Rom.base + codeAt code x.pc + 5 }
  have inv0 : Inv H Z c0 := inv.regs rfl rfl rfl
  have hr : ripOf ((Rom.base + t : Nat) : Int) = Rom.base + t := by unfold ripOf; omega
  refine high_step hp (F := fun _ => { (stored c0 (c.reg 4 - 8) (.ofNat (Rom.base + codeAt code x.pc + 5))).set 4 (c.reg 4 - 8) with rip := ripOf ((Rom.base + t : Nat) : Int) })
    inv h1 (by omega) hd (fun u => ?_) fun u => ?_
  · show Option.map _ (c0.store64 (c.reg 4 - 8) (.ofNat (Rom.base + codeAt code x.pc + 5))) = _
    rw [store_stk inv0 hs]; rfl
  · exact h _ ((inv0.stored hs).regs rfl rfl rfl) hr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem rd_congr {m m' : UInt64 → UInt8} {a : UInt64} (h : ∀ i < 8, m (.ofNat (a.toNat + i)) = m' (.ofNat (a.toNat + i))) : rd m a = rd m' a := by
  unfold rd; rw [word_congr h]

/-- Back from a primitive's routine: the model has done the primitive too. -/
theorem prim_safe {s0 : St} {n : Nat} {x x1 : X} {c c1 c' : C} (R : Rel x c) (hpc : x.pc < code.length) {p : PrimOp} (hi : code[x.pc]'hpc = .callPrim p)
    (ih : ∀ x' c', Inv H Z c' → Rel x' c' → All (Leaves s0) x' → Safe H Z n (.high c'))
    (A1 : All (Leaves s0) x1) (hn1 : ¬ Leaves s0 x1) (e1 : x1.pc = x.pc) (e2 : x1.reg = x.reg) (e3 : x1.stk = x.stk)
    (h8 : Room 1 (x.reg .rsp)) {m : UInt64 → UInt8} (h1r : c1.reg = (c.set 4 (c.reg 4 - 8)).reg) (h1s : c1.st.shared = c.st.shared) (B : Back c1 c' m) (inv : Inv H Z c')
    {v : UInt64} {s' : St} (hrun : p.run (argRegs.map x.reg) x1.st = .ok v s') (hv : p.hasValue = true → c'.reg 0 = v)
    (hst : ∀ a, InStk a → rd m a = updS x.stk (x.reg .rsp - 8) (.ofNat (Rom.base + codeAt code x.pc + 5)) a) (hm : ∀ a, ¬ In 0x808000 0x8000 a → m a = s'.mem a)
    (hr : c'.st.rmp = s'.rmp) (hsh : s'.shared = x.st.shared) (hpv : ∀ p, Ev.pvalidate p 0 1 ∈ c'.st.trace → Ev.pvalidate p 0 1 ∈ s'.trace) : Safe H Z n (.high c') := by
  obtain ⟨h9, h10⟩ := sub8 h8
  have h4 : c.reg 4 = x.reg .rsp := R.reg .rsp
  obtain ⟨R', a, b⟩ := R.back hpc h8 (by rw [hi]; rfl) h1r h1s B c'.zf c'.cf rfl rfl (by rw [h4, hst _ h9]; simp only [updS, ite_true])
    (fun a ha hle => by
      rw [hst a ha]; unfold updS
      rw [ite_eq_right]; rintro rfl; unfold Room at h8; omega) hm hr hsh hpv
  refine ih _ _ inv R' ?_
  have := A1.next (y := ⟨x1.pc + 1, fun r => c'.reg r.num, c'.zf, c'.cf, fun a => if InStk a then rd m a else x.stk a, s'⟩) leaves_re hn1 (i := .callPrim p)
    (by rw [e1, List.getElem?_toArray, List.getElem?_eq_getElem hpc, hi])
    (.callPrim (by rw [e2]; exact h8) (by rw [e2]; exact hrun) (fun r hr => by rw [e2]; exact a r hr) hv (fun q hq => by rw [e3]; exact b q (by rw [e2] at hq; exact hq)))
  rw [e1] at this; exact this

/-- What the routine answers to PVALIDATE is what the model's primitive answers. -/
theorem pv_run {s : St} {a w : UInt64} (ha : a &&& 0xFFF = 0) (hw : s.host s.nexit = w) :
    Prim.pvalidate a 0 1 s = .ok (pvAnswer w (s.rmp a)) { s with nexit := s.nexit + 1, trace := s.trace ++ [.pvalidate a 0 1], rmp := pvRmp w s.rmp a } := by
  unfold Prim.pvalidate
  simp only [hw]
  have al : (a &&& 0xFFF != 0 || (0 : UInt64) != 0) = false := by rw [ha]; rfl
  rw [al, ite_eq_right (by decide)]
  unfold pvAnswer pvRmp
  by_cases h : low32 w = 0
  · have h' : (w &&& 0xFFFFFFFF != 0) = false := by rw [show w &&& 0xFFFFFFFF = 0 from h]; rfl
    rw [h', ite_eq_right (by decide), ite_eq_right (not_not_intro h)]
    cases hr : s.rmp a
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by rintro (g | g); exacts [g h, absurd g (by decide)])]
      congr 1
      congr 1
      funext g
      cases hg : g == a <;> simp
    · rw [ite_eq_left (by decide), ite_eq_left rfl, ite_eq_left (.inr rfl)]
  · have h' : (w &&& 0xFFFFFFFF != 0) = true := by rw [bne_iff_ne]; exact h
    rw [h', ite_eq_left rfl, ite_eq_left h, ite_eq_left (.inl h)]; rfl

set_option maxHeartbeats 2000000 in
/-- **One instruction**, not at the model's end: the CPU has a rule for it, and where that leads, the model gets to. -/
theorem instr_safe (hp : 32 ≤ H.cpos) {s0 : St} {n : Nat} {x : X} {c : C} (inv : Inv H Z c) (R : Rel x c) (A : All (Leaves s0) x) (hn : ¬ Leaves s0 x)
    (ih : ∀ x' c', Inv H Z c' → Rel x' c' → All (Leaves s0) x' → Safe H Z n (.high c')) : Safe H Z (n + 1) (.high c) := by
  obtain ⟨hnh, i, y0, hc, h0⟩ := A.exists hn
  have hpc : x.pc < code.length := by
    have := (Array.getElem?_eq_some_iff.mp hc).1; simpa using this
  have hi : code[x.pc]'hpc = i := by
    have := hc; rw [List.getElem?_toArray, List.getElem?_eq_getElem hpc] at this
    exact Option.some.inj this
  have N : ∀ {y}, IStep i x y → All (Leaves s0) y := fun e => A.next leaves_re hn hc e
  have J : ∀ {y}, IStep i x y → ∀ c', Inv H Z c' → Rel y c' → Safe H Z n (.high c') := fun e c' i r => ih _ c' i r (N e)
  obtain ⟨hrip, hk, hnx⟩ := pc_ok R hpc
  rw [hi] at hnx
  have hk : codeAt code x.pc < 0x10000 := by omega
  have ht := by
    have := targetsGo_at code.length code 0 code_tgt x.pc hpc
    rw [Nat.zero_add, hi] at this
    exact this
  have hr0 : c.reg 0 = x.reg .rax := R.reg .rax
  have hr1 : c.reg 1 = x.reg .rcx := R.reg .rcx
  have hr4 : c.reg 4 = x.reg .rsp := R.reg .rsp
  have hr5 : c.reg 5 = x.reg .rbp := R.reg .rbp
  have D1 : ∀ {mi len}, i.mach x.pc (fun t => Rom.base + codeAt code t) (fun nm => Rom.base + tabAt code nm) = [mi] → i.lens = [len] → At H (codeAt code x.pc) (.known mi) len :=
    fun h1 h2 => code_dec1 H hpc (by rw [hi]; exact h1) (by rw [hi]; exact h2)
  have D2 : ∀ {mi mi' len len'}, i.mach x.pc (fun t => Rom.base + codeAt code t) (fun nm => Rom.base + tabAt code nm) = [mi, mi'] → i.lens = [len, len'] →
      At H (codeAt code x.pc) (.known mi) len ∧ At H (codeAt code x.pc + len) (.known mi') len' :=
    fun h1 h2 => code_dec2 H hpc (by rw [hi]; exact h1) (by rw [hi]; exact h2)
  -- the CPU with the RIP after the instruction
  let nx := Rom.base + codeAt code x.pc + i.size
  have hnx : nx = bpos code Rom.base (x.pc + 1) := by rw [hnx]; exact Nat.add_assoc ..
  have inv0 : ∀ r, Inv H Z { c with rip := r } := fun r => inv.regs rfl rfl rfl
  have stkO : ∀ (r : Nat) {a}, InStk a → ({ c with rip := r } : C).load64 a = some (x.stk a, loaded { c with rip := r } a 8) := fun r a ha => by
    rw [load_mine (inv0 r) (stkOf ha).mine]; exact congrArg (fun v => some (v, loaded _ a 8)) (R.stk a ha)
  cases h0 with
  | movImm =>
    exact high_step hp inv hrip hk (D1 rfl rfl) (fun _ => rfl) fun u => J .movImm _ (inv.regs rfl rfl rfl)
      ⟨hnx, updN_agree R.reg _ rfl, R.zf, R.cf, R.stk, R.mem, R.rmp, R.shared, R.pv⟩
  | mov =>
    exact high_step hp inv hrip hk (D1 rfl rfl) (fun _ => rfl) fun u => J .mov _ (inv.regs rfl rfl rfl)
      ⟨hnx, updN_agree R.reg _ (R.reg _), R.zf, R.cf, R.stk, R.mem, R.rmp, R.shared, R.pv⟩
  | @load _ d disp hs =>
    refine high_step hp (F := fun _ => (loaded { c with rip := nx } (c.reg 5 + disp) 8).set d.num (x.stk (x.reg .rbp + disp))) inv hrip hk (D1 rfl rfl)
      (fun _ => ?_) fun u => J (.load hs) _ (((inv0 nx).loaded (by rw [hr5]; exact (stkOf hs).mine)).regs rfl rfl rfl)
      ⟨hnx, updN_agree R.reg _ rfl, R.zf, R.cf, R.stk, R.mem, R.rmp, R.shared, R.pv⟩
    show Option.map _ (({ c with rip := nx } : C).load64 (c.reg 5 + disp)) = _
    rw [hr5, stkO nx hs]; rfl
  | @store _ disp s hs =>
    refine high_step hp (F := fun _ => stored { c with rip := nx } (c.reg 5 + disp) (c.reg s.num)) inv hrip hk (D1 rfl rfl)
      (fun _ => store_stk (inv0 nx) (by rw [hr5]; exact (stkOf hs))) fun u => J (.store hs) _ ((inv0 nx).stored (by rw [hr5]; exact (stkOf hs)))
      ⟨hnx, R.reg, R.zf, R.cf, ?_, ?_, R.rmp, R.shared, fun p h => R.pv p (by simpa [stored] using h)⟩
    · rw [show c.reg 5 + disp = x.reg .rbp + disp by rw [hr5], show c.reg s.num = x.reg s from R.reg s]; exact stk_wr R.stk hs _
    · rw [show c.reg 5 + disp = x.reg .rbp + disp by rw [hr5]]; exact off_wr R.mem hs _
  | @push _ s hs hk' =>
    have e4 : c.reg 4 - 8 = x.reg .rsp - 8 := by rw [hr4]
    refine high_step hp (F := fun _ => (stored { c with rip := nx } (c.reg 4 - 8) (c.reg s.num)).set 4 (c.reg 4 - 8)) inv hrip hk (D1 rfl rfl)
      (fun _ => ?_) fun u => J (.push hs hk') _ (((inv0 nx).stored (by rw [e4]; exact (stkOf hk'))).regs rfl rfl rfl)
      ⟨hnx, updN_agree R.reg .rsp e4, R.zf, R.cf, ?_, ?_, R.rmp, R.shared, fun p h => R.pv p (by simpa [stored, C.set] using h)⟩
    · show Option.map _ (({ c with rip := nx } : C).store64 (c.reg 4 - 8) (c.reg s.num)) = _
      rw [store_stk (inv0 nx) (by rw [e4]; exact (stkOf hk'))]; rfl
    · rw [e4, show c.reg s.num = x.reg s from R.reg s]; exact stk_wr R.stk hk' _
    · rw [e4]; exact off_wr R.mem hk' _
  | @pop _ d hd hs =>
    refine high_step hp (F := fun _ => ((loaded { c with rip := nx } (c.reg 4) 8).set 4 (c.reg 4 + 8)).set d.num (x.stk (x.reg .rsp))) inv hrip hk (D1 rfl rfl)
      (fun _ => ?_) fun u => J (.pop hd hs) _ (((inv0 nx).loaded (by rw [hr4]; exact (stkOf hs).mine)).regs rfl rfl rfl)
      ⟨hnx, updN_agree (updN_agree R.reg .rsp (by rw [hr4])) _ rfl, R.zf, R.cf, R.stk, R.mem, R.rmp, R.shared, R.pv⟩
    show Option.map _ (({ c with rip := nx } : C).load64 (c.reg 4)) = _
    rw [hr4, stkO nx hs]; rfl
  | alu =>
    exact high_step hp inv hrip hk (D1 rfl rfl) (fun _ => rfl) fun u => J .alu _ (inv.regs rfl rfl rfl)
      ⟨hnx, updN_agree R.reg .rax (by rw [aluVal_eval, hr0, hr1]), rfl, rfl, R.stk, R.mem, R.rmp, R.shared, R.pv⟩
  | subRsp =>
    exact high_step hp inv hrip hk (D1 rfl rfl) (fun _ => rfl) fun u => J .subRsp _ (inv.regs rfl rfl rfl)
      ⟨hnx, updN_agree R.reg .rsp (by rw [hr4]), rfl, rfl, R.stk, R.mem, R.rmp, R.shared, R.pv⟩
  | addRsp =>
    exact high_step hp inv hrip hk (D1 rfl rfl) (fun _ => rfl) fun u => J .addRsp _ (inv.regs rfl rfl rfl)
      ⟨hnx, updN_agree R.reg .rsp (by rw [hr4]), rfl, rfl, R.stk, R.mem, R.rmp, R.shared, R.pv⟩
  | cmp =>
    exact high_step hp inv hrip hk (D1 rfl rfl) (fun _ => rfl) fun u => J .cmp _ (inv.regs rfl rfl rfl)
      ⟨hnx, R.reg, by show (c.reg 0 == c.reg 1) = _; rw [hr0, hr1], by show decide (c.reg 0 < c.reg 1) = _; rw [hr0, hr1], R.stk, R.mem, R.rmp, R.shared, R.pv⟩
  | cmpImm =>
    exact high_step hp inv hrip hk (D1 rfl rfl) (fun _ => rfl) fun u => J .cmpImm _ (inv.regs rfl rfl rfl)
      ⟨hnx, R.reg, by show (c.reg 0 == _) = _; rw [hr0], by show decide (c.reg 0 < _) = _; rw [hr0], R.stk, R.mem, R.rmp, R.shared, R.pv⟩
  | xor1 =>
    exact high_step hp inv hrip hk (D1 rfl rfl) (fun _ => rfl) fun u => J .xor1 _ (inv.regs rfl rfl rfl)
      ⟨hnx, updN_agree R.reg .rax (by rw [hr0]; rfl), rfl, rfl, R.stk, R.mem, R.rmp, R.shared, R.pv⟩
  | test =>
    exact high_step hp inv hrip hk (D1 rfl rfl) (fun _ => rfl) fun u => J .test _ (inv.regs rfl rfl rfl)
      ⟨hnx, R.reg, by show (low32 (c.reg 0) == 0) = _; rw [hr0]; rfl, rfl, R.stk, R.mem, R.rmp, R.shared, R.pv⟩
  | @setcc _ cc =>
    obtain ⟨d1, d2⟩ := D2 rfl rfl
    refine high_step hp inv hrip hk d1 (fun _ => rfl) fun u => ?_
    refine high_go hp (inv.regs rfl rfl rfl) (Nat.add_assoc ..) (by omega) d2 (fun _ => rfl) fun u => J .setcc _ (inv.regs rfl rfl rfl)
      ⟨?_, updN_agree2 R.reg .rax ?_, R.zf, R.cf, R.stk, R.mem, R.rmp, R.shared, R.pv⟩
    · rw [← hnx]; show Rom.base + (codeAt code x.pc + 3) + 3 = Rom.base + codeAt code x.pc + 6; omega
    · show ((c.reg 0 &&& 0xFFFFFFFFFFFFFF00) ||| (if cc.flags c.zf c.cf = true then 1 else 0)) &&& 0xFF = _
      rw [setcc_movzx, R.zf, R.cf]
  | @jz _ off =>
    simp only [tgtOk, decide_eq_true_eq] at ht
    refine high_step hp inv hrip hk (D1 rfl rfl) (fun _ => rfl) fun u => J .jz _ (inv.regs rfl rfl rfl)
      ⟨?_, R.reg, R.zf, R.cf, R.stk, R.mem, R.rmp, R.shared, R.pv⟩
    show (if c.zf = true then ripOf ((Rom.base + codeAt code (jumpTo x.pc off) : Nat) : Int) else nx) = bpos code Rom.base (if x.zf = true then _ else _)
    rw [R.zf]; cases x.zf
    · exact hnx
    · exact target_ok ht
  | @jnz _ off =>
    simp only [tgtOk, decide_eq_true_eq] at ht
    refine high_step hp inv hrip hk (D1 rfl rfl) (fun _ => rfl) fun u => J .jnz _ (inv.regs rfl rfl rfl)
      ⟨?_, R.reg, R.zf, R.cf, R.stk, R.mem, R.rmp, R.shared, R.pv⟩
    show (if c.zf = true then nx else ripOf ((Rom.base + codeAt code (jumpTo x.pc off) : Nat) : Int)) = bpos code Rom.base (if x.zf = true then _ else _)
    rw [R.zf]; cases x.zf
    · exact target_ok ht
    · exact hnx
  | @jae _ off =>
    simp only [tgtOk, decide_eq_true_eq] at ht
    refine high_step hp inv hrip hk (D1 rfl rfl) (fun _ => rfl) fun u => J .jae _ (inv.regs rfl rfl rfl)
      ⟨?_, R.reg, R.zf, R.cf, R.stk, R.mem, R.rmp, R.shared, R.pv⟩
    show (if c.cf = true then nx else ripOf ((Rom.base + codeAt code (jumpTo x.pc off) : Nat) : Int)) = bpos code Rom.base (if x.cf = true then _ else _)
    rw [R.cf]; cases x.cf
    · exact target_ok ht
    · exact hnx
  | @jmp _ off =>
    simp only [tgtOk, decide_eq_true_eq] at ht
    exact high_step hp inv hrip hk (D1 rfl rfl) (fun _ => rfl) fun u => J .jmp _ (inv.regs rfl rfl rfl)
      ⟨target_ok ht, R.reg, R.zf, R.cf, R.stk, R.mem, R.rmp, R.shared, R.pv⟩
  | @cmpMem _ disp hs =>
    refine high_step hp (F := fun _ => (loaded { c with rip := nx } (c.reg 5 + disp) 8).flags (c.reg 0 == x.stk (x.reg .rbp + disp), decide (c.reg 0 < x.stk (x.reg .rbp + disp))))
      inv hrip hk (D1 rfl rfl)
      (fun _ => ?_) fun u => J (.cmpMem hs) _ (((inv0 nx).loaded (by rw [hr5]; exact (stkOf hs).mine)).regs rfl rfl rfl)
      ⟨hnx, R.reg, by show (c.reg 0 == _) = _; rw [hr0], by show decide (c.reg 0 < _) = _; rw [hr0], R.stk, R.mem, R.rmp, R.shared, R.pv⟩
    show Option.map _ (({ c with rip := nx } : C).load64 (c.reg 5 + disp)) = _
    rw [hr5, stkO nx hs]; rfl
  | @incMem _ disp _ _ hs =>
    have e5 : c.reg 5 + disp = x.reg .rbp + disp := by rw [hr5]
    have m : Mine (c.reg 5 + disp) 8 := by rw [e5]; exact (stkOf hs).mine
    refine high_step hp (F := fun u => (stored (loaded { c with rip := nx } (c.reg 5 + disp) 8) (c.reg 5 + disp) (x.stk (x.reg .rbp + disp) + 1)).flags u) inv hrip hk (D1 rfl rfl)
      (fun _ => ?_) fun u => J (.incMem hs) _ ((((inv0 nx).loaded m).stored (by rw [e5]; exact (stkOf hs))).regs rfl rfl rfl)
      ⟨hnx, R.reg, rfl, rfl, ?_, ?_, R.rmp, R.shared, fun p h => R.pv p (by simpa [stored, loaded, C.flags] using h)⟩
    · show Option.bind (({ c with rip := nx } : C).load64 (c.reg 5 + disp)) _ = _
      rw [show ({ c with rip := nx } : C).load64 (c.reg 5 + disp) = some (x.stk (x.reg .rbp + disp), loaded { c with rip := nx } (c.reg 5 + disp) 8) by rw [e5]; exact stkO nx hs]
      show Option.map _ ((loaded { c with rip := nx } (c.reg 5 + disp) 8).store64 (c.reg 5 + disp) (x.stk (x.reg .rbp + disp) + 1)) = _
      rw [store_stk ((inv0 nx).loaded m) (by rw [e5]; exact (stkOf hs))]; rfl
    · rw [e5]; exact stk_wr R.stk hs _
    · rw [e5]; exact off_wr R.mem hs _
  | @ret _ hs =>
    have b : (bpos code Rom.base (AddrMap.dec (x.stk (x.reg .rsp)))) = (x.stk (x.reg .rsp)).toNat := bpos_bdec code Rom.base _
    refine high_step hp (F := fun _ => { (loaded { c with rip := nx } (c.reg 4) 8).set 4 (c.reg 4 + 8) with rip := (x.stk (x.reg .rsp)).toNat }) inv hrip hk (D1 rfl rfl)
      (fun _ => ?_) fun u => J (.ret hs) _ (((inv0 nx).loaded (by rw [hr4]; exact (stkOf hs).mine)).regs rfl rfl rfl)
      ⟨b.symm, updN_agree R.reg .rsp (by rw [hr4]), R.zf, R.cf, R.stk, R.mem, R.rmp, R.shared, R.pv⟩
    show Option.map _ (({ c with rip := nx } : C).load64 (c.reg 4)) = _
    rw [hr4, stkO nx hs]; rfl
  | @callProc _ t hs =>
    simp only [tgtOk, decide_eq_true_eq] at ht
    have e4 : c.reg 4 - 8 = x.reg .rsp - 8 := by rw [hr4]
    refine call_step hp inv R hpc hs (t := codeAt code t) (by have := codeAt_le code t; rw [code_size] at this; unfold Rom.base; omega) (D1 rfl rfl)
      fun c1 i1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => J (.callProc hs) _ i1 ⟨h1.trans (bpos_le ht).symm, ?_, h3.trans R.zf, h4.trans R.cf, ?_, ?_, h6.trans R.rmp,
        fun a ha => (congrFun h7 a).trans (R.shared a ha), fun p h => R.pv p (by simpa [h12] using h)⟩
    · rw [h2]; exact updN_agree R.reg .rsp e4
    · rw [h5, e4]
      rw [show (.ofNat (Rom.base + codeAt code x.pc + 5) : UInt64) = AddrMap.ra (x.pc + 1) from congrArg UInt64.ofNat hnx]
      exact stk_wr R.stk hs _
    · rw [h5, e4]; exact off_wr R.mem hs _
  | @loadTab _ nm t w hr =>
    obtain ⟨d1, d2⟩ := D2 rfl rfl
    have hw := table_bytes code code_tab x.pc hpc nm t hi _ hr
    have hl := rd64_length hw
    rw [List.length_drop, image_code_length] at hl
    have ea : (UInt64.ofInt ((Rom.base + tabAt code nm : Nat) : Int) + c.reg 0 * 8).toNat = Rom.base + (tabAt code nm + 8 * (x.reg .rax).toNat) := by
      rw [addr_toNat _ _ (by rw [hr0]; unfold Rom.base; omega), hr0]; omega
    have m : Mine (UInt64.ofInt ((Rom.base + tabAt code nm : Nat) : Int) + c.reg 0 * 8) 8 := by
      unfold Mine; rw [ea]; unfold Rom.base; omega
    refine high_step hp inv hrip hk d1 (fun _ => rfl) fun u => ?_
    have inv1 : Inv H Z { c.set 1 (.ofInt ((Rom.base + tabAt code nm : Nat) : Int)) with rip := nx } := inv.regs rfl rfl rfl
    refine high_go hp (F := fun _ => (loaded { c.set 1 (.ofInt ((Rom.base + tabAt code nm : Nat) : Int)) with rip := nx } (UInt64.ofInt ((Rom.base + tabAt code nm : Nat) : Int) + c.reg 0 * 8) 8).set 0
        (t.getD (x.reg .rax).toNat 0)) (inv.regs rfl rfl rfl) (Nat.add_assoc ..) (by omega) d2 (fun _ => ?_)
      fun u => J (.loadTab (w := .ofInt ((Rom.base + tabAt code nm : Nat) : Int)) hr) _ ((inv1.loaded m).regs rfl rfl rfl)
      ⟨hnx, updN_agree (updN_agree R.reg .rcx rfl) .rax rfl, R.zf, R.cf, R.stk, R.mem, R.rmp, R.shared, R.pv⟩
    have en : Rom.base + (codeAt code x.pc + 7) + 4 = nx := by show _ = Rom.base + codeAt code x.pc + 11; omega
    show Option.map _ (({ c.set 1 (.ofInt ((Rom.base + tabAt code nm : Nat) : Int)) with rip := Rom.base + (codeAt code x.pc + 7) + 4 } : C).load64
      (UInt64.ofInt ((Rom.base + tabAt code nm : Nat) : Int) + c.reg 0 * 8)) = _
    rw [en, load_mine inv1 m]
    have v : rd c.st.mem (UInt64.ofInt ((Rom.base + tabAt code nm : Nat) : Int) + c.reg 0 * 8) = t.getD (x.reg .rax).toNat 0 := by
      have := rom_rd inv (by omega) hw
      rw [show UInt64.ofInt ((Rom.base + tabAt code nm : Nat) : Int) + c.reg 0 * 8 = .ofNat (Rom.base + (tabAt code nm + 8 * (x.reg .rax).toNat)) by
        apply UInt64.toNat_inj.mp; rw [ea, UInt64.toNat_ofNat']; unfold Rom.base; omega, this, UInt64.ofNat_toNat, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hr, Option.getD_some]
    show some ((loaded _ _ 8).set 0 (rd c.st.mem _)) = _
    rw [v]
  | @callPrim _ p v s' reg' stk' zf cf h8 hrun hcs hv hsk =>
    have S : Sound s' := (N (.callPrim (zf := zf) (cf := cf) h8 hrun hcs hv hsk)).sound fun _ l => l.2.1
    have hp' : p.routine.isSome = true := by
      have := List.all_eq_true.mp prims_ok _ (List.getElem_mem hpc)
      rw [hi] at this; exact this
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := prim_at
    obtain ⟨h9, h10⟩ := sub8 h8
    have h4 : c.reg 4 - 8 = x.reg .rsp - 8 := by rw [hr4]
    have h7 : c.reg 7 = x.reg .rdi := R.reg .rdi
    have h6 : c.reg 6 = x.reg .rsi := R.reg .rsi
    have h2 : c.reg 2 = x.reg .rdx := R.reg .rdx
    have ms := stk_wr R.stk h9 (.ofNat (Rom.base + codeAt code x.pc + 5))
    have mo := off_wr R.mem h9 (.ofNat (Rom.base + codeAt code x.pc + 5))
    have hd : At H (codeAt code x.pc) (.known (.call ((Rom.base + tabAt code p.sym : Nat) : Int))) 5 := D1 (by simp only [Instr.mach, hp', ite_true]) rfl
    have ht8 : tabAt code p.sym < 10680 := by have := tabAt_lt code code_enc p.sym; cases p <;> first | omega | cases hp'
    refine call_step hp inv R hpc h9 (by unfold Rom.base; omega) hd fun c1 i1 r1 r2 _ _ r5 r6 r7 r8 r9 r10 r11 r12 => ?_
    rw [h4] at r5
    have s1 : Stk (c1.reg 4) := by rw [r2]; show Stk (c.reg 4 - 8); rw [h4]; exact stkOf h9
    have g7 : c1.reg 7 = x.reg .rdi := by rw [r2]; exact h7
    have g6 : c1.reg 6 = x.reg .rsi := by rw [r2]; exact h6
    have g2 : c1.reg 2 = x.reg .rdx := by rw [r2]; exact h2
    have pvs : ∀ p, Ev.pvalidate p 0 1 ∈ c1.st.trace → Ev.pvalidate p 0 1 ∈ x.st.trace := fun p h => R.pv p (by simpa [r12] using h)
    have acc : ∀ {a n w}, s'.seen = x.st.seen ++ Prim.touch x.st w a n → Acc c1 a n w := fun e i hi => by rw [r6]; exact acc_of R S e i hi
    cases p with
    | load64 => cases hp'
    | ioOut => cases hp'
    | ioIn => cases hp'
    | handover => exact absurd hc hnh
    | vmgexitMsr =>
      rw [a1] at r1
      refine vmgexit_go hp i1 r1 s1 fun c' q i' B rm tr v0 => ?_
      refine prim_safe R hpc hi ih (A.ask (c1.st.host c1.st.nexit)) (fun l => hn (leaves_re _ _ _ l)) rfl rfl rfl h8 r2 r7 B i'
        (v := c1.st.host c1.st.nexit) (s' := { (ask x (c1.st.host c1.st.nexit)).st with nexit := x.st.nexit + 1, trace := x.st.trace ++ [.msr (x.reg .rdi)] })
        ?_ (fun _ => v0) (by rw [r5]; exact ms) (by rw [r5]; exact mo) (by rw [rm, r6]; exact R.rmp) rfl fun p h => ?_
      · show EStateM.Result.ok (if x.st.nexit = x.st.nexit then _ else _) _ = _
        rw [ite_eq_left rfl]; rfl
      · rw [tr] at h
        exact List.mem_append_left _ (pvs p (by simpa using h))
    | load8 =>
      rw [a3] at r1
      have e : s' = { x.st with nload := x.st.nload + 1, seen := x.st.seen ++ Prim.touch x.st false (x.reg .rdi) 1 } := by cases hrun; rfl
      have ac : Acc c1 (c1.reg 7) 1 false := by rw [g7]; exact acc (by rw [e])
      have pl := ac.place (by decide) (by decide) 0 (by decide)
      have bd := (ac.bound (by decide) (by decide)).1
      rw [show c1.reg 7 + .ofNat 0 = x.reg .rdi by rw [g7]; exact UInt64.add_zero _] at pl
      rw [g7] at bd
      refine load8_go hp i1 r1 s1 ac fun c' i' B rm tr v0 => ?_
      refine prim_safe R hpc hi ih (A.see (c1.st.hostMem c1.st.nload)) (fun l => hn (leaves_re _ _ _ l)) rfl rfl rfl h8 r2 r7 B i'
        (v := (Prim.byteSeen c1.st (c1.reg 7)).toUInt64)
        (s' := { (see x (c1.st.hostMem c1.st.nload)).st with nload := x.st.nload + 1, seen := x.st.seen ++ Prim.touch x.st false (x.reg .rdi) 1 })
        ?_ (fun _ => v0) (by rw [r5]; exact ms) (by rw [r5]; exact mo) (by rw [rm, r6]; exact R.rmp) rfl fun p h => pvs p (by rw [tr] at h; exact h)
      have : Prim.byteSeen (see x (c1.st.hostMem c1.st.nload)).st (x.reg .rdi) = Prim.byteSeen c1.st (c1.reg 7) := by
        unfold Prim.byteSeen
        rw [g7, r7, R.shared _ (by omega), r5, mo _ pl.2.1]
        show (if _ then (if x.st.nload = x.st.nload then c1.st.hostMem c1.st.nload else x.st.hostMem x.st.nload) (x.reg .rdi) else _) = _
        rw [ite_eq_left rfl]; rfl
      rw [← this]; rfl
    | store8 =>
      rw [a4] at r1
      have e : s' = { x.st with mem := wr8 x.st.mem (x.reg .rdi) (x.reg .rsi), trace := x.st.trace ++ [.store (x.reg .rdi) 1], seen := x.st.seen ++ Prim.touch x.st true (x.reg .rdi) 1 } := by
        cases hrun; rfl
      have ac : Acc c1 (c1.reg 7) 1 true := by rw [g7]; exact acc (by rw [e])
      have pl := ac.place (by decide) (by decide) 0 (by decide)
      rw [show c1.reg 7 + .ofNat 0 = x.reg .rdi by rw [g7]; exact UInt64.add_zero _] at pl
      have ne : ∀ {b}, In 0x808000 0x8000 b → ∀ m : UInt64 → UInt8, wr8 m (x.reg .rdi) (x.reg .rsi) b = m b := fun hb m => by
        unfold wr8; rw [ite_eq_right]; intro h; rw [beq_iff_eq] at h; subst h; exact pl.2.1 hb
      refine store8_go hp i1 r1 s1 ac fun c' i' B rm tr => ?_
      rw [g7, g6] at B
      refine prim_safe R hpc hi ih A hn rfl rfl rfl h8 r2 r7 B i' hrun (fun h => by cases h) (fun a ha => ?_) (fun a ha => ?_) (by rw [rm, r6, e]; exact R.rmp) (by rw [e]) fun p h => ?_
      · rw [← ms a ha, r5]
        exact rd_congr fun i hi => ne (by unfold InStk at ha; unfold In; rw [UInt64.toNat_ofNat']; omega) _
      · rw [e, r5]
        show (if a == _ then _ else _) = (if a == _ then _ else _)
        rw [mo a ha]
      · rw [e]; rw [tr] at h
        exact List.mem_append_left _ (pvs p (by simpa using h))
    | store64 =>
      rw [a5] at r1
      have e : s' = { x.st with mem := wr x.st.mem (x.reg .rdi) (x.reg .rsi), trace := x.st.trace ++ [.store (x.reg .rdi) 8], seen := x.st.seen ++ Prim.touch x.st true (x.reg .rdi) 8 } := by
        cases hrun; rfl
      have ac : Acc c1 (c1.reg 7) 8 true := by rw [g7]; exact acc (by rw [e])
      have pl := ac.place (by decide) (by decide)
      obtain ⟨bd, o⟩ := ac.bound (by decide) (by decide)
      rw [g7] at bd pl o
      have ne : ∀ {b}, In 0x808000 0x8000 b → b.toNat < (x.reg .rdi).toNat ∨ (x.reg .rdi).toNat + 8 ≤ b.toNat := fun {b} hb => by
        refine Classical.byContradiction fun h => ?_
        have := (pl (b.toNat - (x.reg .rdi).toNat) (by omega)).2.1
        rw [show x.reg .rdi + UInt64.ofNat (b.toNat - (x.reg .rdi).toNat) = b by apply UInt64.toNat_inj.mp; rw [o _ (by omega)]; omega] at this
        exact this hb
      refine store64_go hp i1 r1 s1 ac fun c' i' B rm tr => ?_
      rw [g7, g6] at B
      refine prim_safe R hpc hi ih A hn rfl rfl rfl h8 r2 r7 B i' hrun (fun h => by cases h) (fun a ha => ?_) (fun a ha => ?_) (by rw [rm, r6, e]; exact R.rmp) (by rw [e]) fun p h => ?_
      · rw [← ms a ha, r5]
        exact rd_congr fun i hi => wr_off (by omega) (ne (by unfold InStk at ha; unfold In; rw [UInt64.toNat_ofNat']; omega))
      · rw [e, r5]
        show (if _ then _ else _) = (if _ then _ else _)
        rw [mo a ha]
      · rw [e]; rw [tr] at h
        exact List.mem_append_left _ (pvs p (by simpa using h))
    | pvalidate =>
      rw [a2] at r1
      have e : s'.trace = x.st.trace ++ [.pvalidate (x.reg .rdi) (x.reg .rsi) (x.reg .rdx)] := by
        simp only [PrimOp.run, Prim.pvalidate, argRegs, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hrun
        (repeat' split at hrun) <;> (cases hrun; rfl)
      obtain ⟨j, hj, ej⟩ := S.pages (.pvalidate (x.reg .rdi) (x.reg .rsi) (x.reg .rdx)) (by rw [e]; simp) rfl
      unfold pv at ej
      injection ej with e7 e6 e2
      have pn := pageAt_toNat hj
      rw [← e7] at pn
      have pg : x.reg .rdi &&& 0xFFF = 0 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_and, show (0xFFF : UInt64).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, pn]
        show _ = 0; omega
      have new : Ev.pvalidate (x.reg .rdi) 0 1 ∉ x.st.trace := fun h => by
        have := S.nodup
        rw [e, e6, e2, List.filter_append] at this
        exact (List.nodup_append.mp this).2.2 _ (List.mem_filter.mpr ⟨h, rfl⟩) _ (List.mem_filter.mpr ⟨List.mem_singleton_self _, rfl⟩) rfl
      refine pvalidate_go hp i1 r1 s1 (by rw [g2]; exact e2) (by rw [g6]; exact e6) (by rw [g7]; exact pg) (by rw [g7]; omega)
        (i1.unshared (by rw [g7]; omega) (by rw [g7]; unfold In; omega)) (by rw [g7]; exact fun h => new (pvs _ h)) (by
          rw [g7, Bool.eq_false_iff]
          intro h
          rcases i1.only _ h with h | h
          · unfold launched at h; omega
          · exact new (pvs _ h)) fun c' w i' B tr rm v0 => ?_
      rw [g7, r6, R.rmp] at rm v0
      refine prim_safe R hpc hi ih (A.ask w) (fun l => hn (leaves_re _ _ _ l)) rfl rfl rfl h8 r2 r7 B i'
        (v := pvAnswer w (x.st.rmp (x.reg .rdi)))
        (s' := { (ask x w).st with nexit := x.st.nexit + 1, trace := x.st.trace ++ [.pvalidate (x.reg .rdi) 0 1], rmp := pvRmp w x.st.rmp (x.reg .rdi) })
        ?_ (fun _ => v0) (by rw [r5]; exact ms) (by rw [r5]; exact mo) rm rfl fun p h => ?_
      · show Prim.pvalidate (x.reg .rdi) (x.reg .rsi) (x.reg .rdx) (ask x w).st = _
        rw [e6, e2]
        exact pv_run pg (ite_eq_left rfl)
      · rw [tr, g7] at h
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ (pvs p h)
        · exact List.mem_append_right _ h

/-! ## All of it -/

/-- **The 64-bit code is safe**: from any state of a run of the model, whatever the host does. -/
theorem program_safe (hp : 32 ≤ H.cpos) (hp2 : H.cpos < 52) {s0 : St} (told : Told H s0) : ∀ (n : Nat) (x : X) (c : C), Inv H Z c → Rel x c → All (Leaves s0) x → Safe H Z n (.high c) := by
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro x c inv R A
    refine Classical.byCases (fun l : Leaves s0 x => ?_) fun hn => instr_safe hp inv R A hn ih
    obtain ⟨hs, _, l⟩ := l
    have hpc : x.pc < code.length := by
      rcases l with h | ⟨h, _⟩ <;> (have := (Array.getElem?_eq_some_iff.mp h).1; simpa using this)
    have hi : ∀ {i}, code.toArray[x.pc]? = some i → code[x.pc]'hpc = i := fun h => by
      rw [List.getElem?_toArray, List.getElem?_eq_getElem hpc] at h
      exact Option.some.inj h
    obtain ⟨-, -, -, -, -, a6, a7⟩ := prim_at
    rcases l with h | ⟨h, h8, h7, h6, size, hh⟩
    · refine call_step hp inv R hpc hs (t := tabAt code "fw_prim_fail") (by rw [a7]; decide) (code_dec1 H hpc (by rw [hi h]; rfl) (by rw [hi h]; rfl))
        fun c1 i1 r1 _ _ _ _ _ _ _ _ _ _ _ => fail_safe hp i1 (by rw [r1, a7]) n
    · refine call_step hp inv R hpc hs (t := tabAt code PrimOp.handover.sym) (by rw [a6]; decide) (code_dec1 H hpc (by rw [hi h]; rfl) (by rw [hi h]; rfl))
        fun c1 i1 r1 r2 _ _ r5 r6 _ _ _ _ _ r13 => ?_
      rw [a6] at r1
      have g6 : c1.reg 6 = 0x1000000 := by rw [r2]; exact (R.reg .rsi).trans h6
      have g7 : c1.reg 7 = 0x806000 := by rw [r2]; exact (R.reg .rdi).trans h7
      have h4 : c.reg 4 - 8 = x.reg .rsp - 8 := by rw [show c.reg 4 = _ from R.reg .rsp]
      refine high_go hp (F := fun _ => { c1 with rip := blobAt }) i1 r1 (by decide) (rout_dec H (k := 78) (i := .known (.jmpR 6)) (len := 2) (by decide) fun _ => rfl) (fun u => ?_) fun u => ?_
      · show some ({ c1 with rip := (c1.reg 6).toNat } : C) = _
        rw [g6]; rfl
      · have i2 : Inv H Z { c1 with rip := blobAt } := i1.regs rfl rfl rfl
        have at_ : AtBlob H Z size { c1 with rip := blobAt } := at_blob hp hp2 told i2 hh (fun p hq => R.pv p (by
          rw [show ({ c1 with rip := blobAt } : C).st.trace = _ from r13] at hq
          rcases List.mem_append.mp hq with hq | hq
          · exact hq
          · simp at hq)) (by
          show ∀ a, _ → c1.st.mem a = _
          rw [r5, h4]; exact off_wr R.mem hs _) (r6.trans R.rmp) rfl g7 (by
          show Room 1 (c1.reg 4 + 8)
          rw [r2]; show Room 1 (c.reg 4 - 8 + 8)
          rw [UInt64.sub_add_cancel, show c.reg 4 = _ from R.reg .rsp]; exact h8)
        cases n with
        | zero => trivial
        | succ n => exact ⟨⟨.inr ⟨size, _, rfl, at_⟩, i2.secret⟩, fun h => absurd h.1 (by unfold Rom.base; show ¬ _ ≤ blobAt; unfold blobAt; omega)⟩

end Stage0.Proofs
