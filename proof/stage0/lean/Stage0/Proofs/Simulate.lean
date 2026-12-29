import Stage0.Proofs.Routines
import Stage0.Proofs.Oracle

/-!
# The CPU runs the model

`instr_safe`: at any state of a run of the compiled code (`Rel`: the CPU's state is the model's, with one memory for the stack and the
rest), the CPU has a rule for its next instruction, and all it can do is a step of the model; at the model's end it is the
stop, or the jump to the blob.  As snpfw's `Fwl/Simulate.lean` and `Proofs/OneMemory.lean`, on this CPU.
-/

namespace Stage0.Proofs
open Snpfw Snpfw.Fwl

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false

variable {H : Hw} {Z : Mode}

structure Rel (x : X) (c : C) : Prop where
  rip : c.rip = bpos code Rom.base x.pc
  reg : ∀ r : Reg, c.reg r.num = x.reg r
  zf : c.zf = x.zf
  cf : c.cf = x.cf
  stk : ∀ a, InStk a → rd c.st.mem a = x.stk a
  mem : ∀ a, ¬ In 0x808000 0x8000 a → c.st.mem a = x.st.mem a
  rmp : c.st.rmp = x.st.rmp
  shared : ∀ a : UInt64, a.toNat < 2 ^ 32 → c.st.shared a = x.st.shared a
  pv : ∀ p, Ev.pvalidate p 0 1 ∈ c.st.trace → Ev.pvalidate p 0 1 ∈ x.st.trace

theorem stkOf {a : UInt64} (h : InStk a) : Stk a := by unfold InStk at h; unfold Stk; omega

/-- A store of a stack word is one of the CPU's memory. -/
theorem stk_wr {m : UInt64 → UInt8} {f : UInt64 → UInt64} (h : ∀ b, InStk b → rd m b = f b) {a : UInt64} (ha : InStk a) (v : UInt64) :
    ∀ b, InStk b → rd (wr m a v) b = updS f a v b := by
  intro b hb
  unfold updS
  split
  · rename_i e; subst e; exact rd_wr (by unfold InStk at ha; omega)
  · rename_i e
    have : b.toNat ≠ a.toNat := fun h => e (UInt64.toNat_inj.mp h)
    rw [rd_wr_ne (by unfold InStk at ha; omega) (by unfold InStk at hb; omega) (by unfold InStk at ha hb; omega)]; exact h b hb

theorem off_wr {m m' : UInt64 → UInt8} (h : ∀ b, ¬ In 0x808000 0x8000 b → m b = m' b) {a : UInt64} (ha : InStk a) (v : UInt64) :
    ∀ b, ¬ In 0x808000 0x8000 b → wr m a v b = m' b := by
  intro b hb
  rw [wr_off (by unfold InStk at ha; omega) (by unfold InStk at ha; unfold In at hb; omega)]; exact h b hb

theorem aluVal_eval (op : BinOp) (a c : UInt64) : aluVal op a c = op.eval a c := by
  cases op <;> simp only [aluVal, BinOp.eval] <;> apply UInt64.eq_of_toBitVec_eq <;> simp

theorem bpos_le {t : Nat} (h : t ≤ code.length) : bpos code Rom.base t = Rom.base + codeAt code t := ite_eq_left h

theorem pc_ok {x : X} {c : C} (R : Rel x c) (h : x.pc < code.length) :
    c.rip = Rom.base + codeAt code x.pc ∧ codeAt code x.pc < 10566 ∧ bpos code Rom.base (x.pc + 1) = Rom.base + (codeAt code x.pc + code[x.pc].size) := by
  have h1 := codeAt_succ code x.pc h
  have h2 := codeAt_le code (x.pc + 1)
  have h3 := Instr.size_pos (code[x.pc]'h)
  rw [code_size] at h2
  exact ⟨R.rip.trans (bpos_le (Nat.le_of_lt h)), by omega, (bpos_le h).trans (congrArg _ h1)⟩

theorem target_ok {t : Nat} (h : t ≤ code.length) : ripOf ((Rom.base + codeAt code t : Nat) : Int) = bpos code Rom.base t := by
  have := codeAt_le code t
  rw [code_size] at this
  rw [bpos_le h]
  unfold ripOf Rom.base; omega

/-- Where the primitives' routines are. -/
theorem prim_at : tabAt code PrimOp.vmgexitMsr.sym = 10566 ∧ tabAt code PrimOp.pvalidate.sym = 10603 ∧ tabAt code PrimOp.load8.sym = 10631 ∧
    tabAt code PrimOp.store8.sym = 10636 ∧ tabAt code PrimOp.store64.sym = 10640 ∧ tabAt code PrimOp.handover.sym = 10644 ∧ tabAt code "fw_prim_fail" = 10646 := by
  decide +kernel

/-- Every primitive the code calls has a routine. -/
theorem prims_ok : code.all (fun i => match i with | .callPrim p => p.routine.isSome | _ => true) = true := by decide +kernel

theorem sub8 {a : UInt64} (h : Room 1 a) : InStk (a - 8) ∧ (a - 8).toNat = a.toNat - 8 := by
  unfold Room at h
  have e : (a - 8).toNat = a.toNat - 8 := UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; show 8 ≤ _; omega)
  exact ⟨by unfold InStk; rw [e]; omega, e⟩

/-! ## What the start leaves for the end -/

/-- Of the state in which the program starts: the hash in the ROM, and the C-bit in the hand-off. -/
structure Told (H : Hw) (s0 : St) : Prop where
  hash : bytesAt s0.mem 0xFFFFFF00 32 = H.hash
  cbit : word s0.mem (handoffAt + 16) = 2 ^ H.cpos
  pages : ∀ p, s0.rmp p = true ↔ launched p

/-- The jump to the blob is what the statement asks for. -/
theorem at_blob (hp : 32 ≤ H.cpos) (hp2 : H.cpos < 52) {s0 : St} (told : Told H s0) {x : X} {c' : C} {size : Nat} (inv : Inv H Z c') (hh : Handed s0 x.st size)
    (hpv : ∀ p, Ev.pvalidate p 0 1 ∈ c'.st.trace → Ev.pvalidate p 0 1 ∈ x.st.trace)
    (hm : ∀ a, ¬ In 0x808000 0x8000 a → c'.st.mem a = x.st.mem a) (hr : c'.st.rmp = x.st.rmp) (h1 : c'.rip = blobAt) (h7 : c'.reg 7 = 0x806000)
    (h4 : Room 1 (c'.reg 4 + 8)) : AtBlob H Z size c' := by
  have fits := hh.fits
  have pages : ∀ p, c'.st.rmp p = true ↔ launched p ∨ (p.toNat % 0x1000 = 0 ∧ blobAt ≤ p.toNat ∧ p.toNat < limitOf size) := fun p => by
    rw [hr, hh.pages, told.pages]
    refine or_congr Iff.rfl ⟨?_, fun ⟨g1, g2, g3⟩ => ⟨(p.toNat - 0x1000000) / 0x1000, ?_, ?_⟩⟩
    · rintro ⟨j, hj, rfl⟩
      rw [pageAt_toNat (by omega)]; unfold blobAt limitOf blobAt; omega
    · unfold blobAt at g2; unfold limitOf blobAt at g3; omega
    · unfold blobAt at g2; unfold limitOf blobAt at g3
      apply UInt64.toNat_inj.mp; rw [pageAt_toNat (by omega)]; omega
  have w : ∀ i < 14, word c'.st.mem (handoffAt + 8 * i) = word x.st.mem (handoffAt + 8 * i) := fun i hi =>
    word_congr fun j hj => hm _ (by unfold In handoffAt; rw [UInt64.toNat_ofNat']; omega)
  refine ⟨h1, fits, ?_, fun i hi => ⟨inv.unshared ?_ ?_, ?_⟩, pages, ?_, inv.mode, h7, fun i hi => ?_, ?_, inv.cr3, inv.mapped hp, fun x hx => ?_, inv.idt, fun p hq => ?_, ⟨hp, hp2⟩, inv.tables⟩
  rotate_left 8
  · have hm' : Ev.pvalidate p 0 1 ∈ x.st.trace.filter isPv := List.mem_filter.mpr ⟨hpv p hq, rfl⟩
    rw [hh.asked] at hm'
    obtain ⟨j, hj, e⟩ := List.mem_map.mp hm'
    have hj := List.mem_range.mp hj
    unfold pv at e
    injection e with e
    subst e
    have : (size + 0xFFFF) / 0x10000 ≤ 0x600 := by omega
    rw [pageAt_toNat (by omega)]
    unfold blobAt limitOf blobAt; omega
  · rw [← told.hash, ← hh.hash]
    congr 1
    unfold bytesAt
    refine List.map_congr_left fun i hi => hm _ ?_
    have := List.mem_range.mp hi
    unfold In blobAt; rw [UInt64.toNat_ofNat']; omega
  · unfold blobAt; rw [UInt64.toNat_ofNat']; omega
  · unfold In blobAt; rw [UInt64.toNat_ofNat']; omega
  · rw [pages, page_toNat, UInt64.toNat_ofNat']
    refine .inr ?_
    unfold limitOf blobAt; omega
  · unfold Room at h4
    have e : (c'.reg 4 + 8 : UInt64).toNat = ((c'.reg 4).toNat + 8) % 2 ^ 64 := UInt64.toNat_add ..
    rw [e] at h4; have := (c'.reg 4).toNat_lt
    omega
  · rw [w i hi, hh.words i hi]
    split
    · rename_i h; subst h; exact told.cbit
    · rename_i h2
      have : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [← told.hash, ← hh.digest]
    unfold bytesAt
    refine List.map_congr_left fun i hi => hm _ ?_
    have := List.mem_range.mp hi
    unfold In handoffAt; rw [UInt64.toNat_ofNat']; omega
  · rw [inv.shared x hx]; unfold In; omega

/-! ## One instruction -/

/-- What a primitive touches is allowed, by what holds of the state after it. -/
theorem acc_of {x : X} {c : C} (R : Rel x c) {s' : St} (hs : Sound s') {a : UInt64} {n : Nat} {w : Bool} (e : s'.seen = x.st.seen ++ Prim.touch x.st w a n) : Acc c a n w := by
  intro i hi
  have := hs.seen ⟨a + .ofNat i, w, x.st.rmp (pageOf (a + .ofNat i))⟩ (by
    rw [e]; exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  rw [R.rmp]; exact this

/-- After a primitive's routine, the CPU's state is the model's after the primitive. -/
theorem Rel.back {x : X} {c c1 c' : C} (R : Rel x c) (hpc : x.pc < code.length) (h8 : Room 1 (x.reg .rsp)) (hsz : code[x.pc].size = 5) {m : UInt64 → UInt8}
    (h1r : c1.reg = (c.set 4 (c.reg 4 - 8)).reg) (h1s : c1.st.shared = c.st.shared) (B : Back c1 c' m) {s' : St} (zf cf : Bool) (hz : c'.zf = zf) (hc : c'.cf = cf)
    (hra : rd m (c.reg 4 - 8) = .ofNat (Rom.base + codeAt code x.pc + 5))
    (hs : ∀ a, InStk a → (x.reg .rsp).toNat ≤ a.toNat → rd m a = x.stk a) (hm : ∀ a, ¬ In 0x808000 0x8000 a → m a = s'.mem a) (hr : c'.st.rmp = s'.rmp)
    (hsh : s'.shared = x.st.shared) (hpv : ∀ p, Ev.pvalidate p 0 1 ∈ c'.st.trace → Ev.pvalidate p 0 1 ∈ s'.trace) :
    Rel { pc := x.pc + 1, reg := fun r => c'.reg r.num, zf := zf, cf := cf, stk := fun a => if InStk a then rd m a else x.stk a, st := s' } c' ∧
      (∀ r : Reg, r.calleeSaved = true → c'.reg r.num = x.reg r) ∧ ∀ a : UInt64, (x.reg .rsp).toNat ≤ a.toNat → (if InStk a then rd m a else x.stk a) = x.stk a := by
  have h4 : c1.reg 4 = c.reg 4 - 8 := by rw [h1r]; rfl
  refine ⟨⟨?_, fun _ => rfl, hz, hc, fun a ha => ?_, fun a ha => by rw [B.mem]; exact hm a ha, hr, fun a ha => ?_, hpv⟩, fun r hr => ?_, fun a ha => ?_⟩
  · obtain ⟨_, h2, h3⟩ := pc_ok R hpc
    rw [B.rip, h4, hra, h3, hsz, UInt64.toNat_ofNat']
    unfold Rom.base; omega
  · rw [B.mem]; exact (ite_eq_left ha).symm
  · rw [B.shared, h1s, R.shared a ha]; exact (congrFun hsh a).symm
  · by_cases h : r = .rsp
    · subst h; show c'.reg 4 = _
      rw [B.sp, h4, UInt64.sub_add_cancel]; exact R.reg .rsp
    · have h0 : r.num ≠ 0 := fun e => by cases Reg.num_inj (q := .rax) e; cases hr
      have h1 : r.num ≠ 1 := fun e => by cases Reg.num_inj (q := .rcx) e; cases hr
      have h2 : r.num ≠ 2 := fun e => by cases Reg.num_inj (q := .rdx) e; cases hr
      have h4 : r.num ≠ 4 := fun e => h (Reg.num_inj (q := .rsp) e)
      rw [B.regs _ h0 h1 h2 h4, h1r]
      show (if r.num = 4 then _ else _) = _
      rw [ite_eq_right h4]; exact R.reg r
  · split
    · rename_i h; exact hs a h ha
    · rfl

end Stage0.Proofs
