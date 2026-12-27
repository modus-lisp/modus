import A64proof.Proofs.Entry
import Mvmproof.Program
import A64proof.Proofs.Marked
import A64proof.Proofs.Slice2

/-!
# Slice 6: the earlier theorems, inside an activation

`op_ok`, `br_ok`: every instruction of slices 1-5, run from a machine that represents an activation
(`ARep`), ends in one that represents the activation after it.  No template is proved again: the
earlier theorems are applied to the spec state that knows everything (`full`: its registers are
`vget m`, its memory is the machine's), and mvmproof's `step_local` carries the result to the
program's state, which knows less.

`outS` is the state the program goes on with, where that is not `step`'s: a store with its barrier
loses the flags, and a new object holds what the template writes, which for `:alloc-cons`, strings
and the alignment word is not what the spec says (slice 5).
-/

namespace A64proof
open Mvmproof

variable [Loc]

/-- A move between the two names of x0. -/
def aliasMov : Op → Bool
  | .mov d a => a == other d
  | _ => false

/-- The vregs a template loses: the other name of Vd's register, unless it was moved from there. -/
def kO (o : Op) : Nat → Bool :=
  match defs o with
  | d :: _ => if aliasMov o then fun _ => false else kill (fun _ => false) d
  | [] => fun _ => false

def kAfter (o : Op) (K : Nat → Bool) : Nat → Bool := fun v => kdef (defs o) K v || kO o v

def outS (o : Op) (s s' : S) : S :=
  if InBarrier o then s'.clobber else if InAlloc o then { s' with mem := objA s s.mem o } else s'

/-- The ops of slices 1-3 that are one plain template, but the branches. -/
def Plain (o : Op) : Bool := !o.isBr && (InSlice o || InSlice2 o) || match o with | .store .. => true | _ => false

/-- The ops the proofs speak about: all but the branches, `mul div mod`. -/
def Covered (o : Op) : Bool := Plain o || InBarrier o || InAlloc o || InCheck o

/-- `o` may run in `s`: what it reads is known, and the memory it touches is the program's. -/
structure Can (c : Env) (K : Nat → Bool) (s : S) (o : Op) : Prop where
  ok : o.ok
  cov : Covered o = true
  uses : ∀ v ∈ uses o, K v = false
  rd : ∀ p ∈ Mvmproof.reads s o, ∀ i : Nat, i < p.2 → c.O (p.1 + i.toUInt64)
  wr : ∀ p ∈ Mvmproof.writes s o, ∀ i : Nat, i < p.2 → c.O (p.1 + i.toUInt64)
  /-- a new object: at an allocation pointer in the heap, all of it the program's -/
  new : InAlloc o = true → c.H (s.reg 17) ∧ (s.reg 17).toNat % 16 = 0 ∧ ∀ j : Nat, j < sizeA s o → c.O (s.reg 17 + j.toUInt64)
  /-- a check: addresses below 2^63, a count that is one -/
  chk : InCheck o = true → (endC s o).toNat < 2 ^ 63 ∧ (s.reg 18).toNat < 2 ^ 63 ∧
    ∀ r kind ex, o = .gcCheckR r kind ex → kind < 2 ∧ (kind = 1 → (s.reg r).toNat < 2 ^ 63)

/-! ## An allocation whose marks are the program's own bytes -/

/-- `a`'s bit set in `M`, the config words being those of `g` (`mark` takes them from `M`). -/
def markG (g : Nat → UInt8) (cfg : Nat) (M : Nat → UInt8) (a : UInt64) : Nat → UInt8 :=
  if cw g cfg = 0 then M else writeN M (bitAt g cfg a) (readZ M (bitAt g cfg a) 1 ||| bitMask g a) 1
/-- The marks of the object that `o` makes at `a`. -/
def marksG (g : Nat → UInt8) (o : Op) (M : Nat → UInt8) (a : UInt64) : Nat → UInt8 :=
  if isConsA o then markG g 0xE40 (markG g 0xE18 M a) a else markG g 0xE18 M a

/-- `outS` of an allocation, with its marks; `g` is what the config words hold. -/
def outM (g : Nat → UInt8) (o : Op) (s s' : S) : S := { s' with mem := objA s (marksG g o s.mem (s.reg 17)) o }

/-- The bytes that have `a`'s bits. -/
def Bt (g : Nat → UInt8) (a x : UInt64) : Prop := ∃ cfg, (cfg = 0xE18 ∨ cfg = 0xE40) ∧ cw g cfg ≠ 0 ∧ x = bitAt g cfg a

/-- For one allocation, at `a`, the bytes with its marks are the system's. -/
def Env.lend (c : Env) (a : UInt64) : Env := { c with T := fun x => c.T x ∨ Bt c.g a x, C := Bt c.g a, H := fun x => x = a }

/-! ## The state that knows everything -/

def full (s : S) (m : A) : S := ⟨vget m, s.cc, s.v, m.mem⟩

variable {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A} {o : Op}

theorem full_rep (s : S) (m : A) : VRep (fun _ => false) (full s m) m := fun _ _ _ => rfl

theorem ARep.agree (h : ARep c K B m) : Agree K c.O B.s (full B.s m) :=
  ⟨fun v hv hk => h.regs v hv hk, fun x hx => h.heap x hx, rfl, rfl⟩

/-- The full state's step, and that it touches the program's memory only. -/
theorem full_step {s' : S} (hA : ARep c K B m) (hc : Can c.toEnv K B.s o) (hs : step B.s o = .next s') :
    ∃ s0', step (full B.s m) o = .next s0' ∧ Agree (kdef (defs o) K) c.O s' s0' ∧
      Mvmproof.reads (full B.s m) o = Mvmproof.reads B.s o ∧ Mvmproof.writes (full B.s m) o = Mvmproof.writes B.s o ∧
      ∀ x : UInt64, ¬ c.O x → s0'.mem x.toNat = m.mem x.toNat := by
  have hl := step_local hA.agree hc.ok hc.uses hc.rd
  obtain ⟨r1, r2⟩ := reads_local hA.agree hc.ok hc.uses
  rw [hs] at hl
  cases h0 : step (full B.s m) o with
  | next s0' =>
    rw [h0] at hl
    exact ⟨s0', rfl, hl, r1, r2, fun x hx => step_writes h0 fun p hp => outside fun i hi e => hx (e ▸ hc.wr p (r2 ▸ hp) i hi)⟩
  | jump _ => rw [h0] at hl; exact hl.elim
  | gc _ => rw [h0] at hl; exact hl.elim
  | undef => rw [h0] at hl; exact hl.elim

/-- The registers of the state after, from the full one's. -/
theorem regs_after {s' s0' : S} (ag : ∀ v, okReg v → kdef (defs o) K v = false → s0'.reg v = s'.reg v) (hv : VRep (kO o) s0' m') :
    VRep (kAfter o K) s' m' := fun v hv' hk => by
  simp only [kAfter, Bool.or_eq_false_iff] at hk
  rw [hv v hv' hk.2, ag v hv' hk.1]

theorem FlagsOk.sub {s s0 : S} (h : FlagsOk s0 m) (hc : s0.cc = s.cc) (hv : s0.v = s.v) : FlagsOk s m :=
  ⟨fun c h' => h.1 c (hc.trans h'), fun b h' => h.2 b (hv.trans h')⟩

theorem ARep.stackNotO (h : ARep c K B m) {x : UInt64} (h1 : m.sp.toNat ≤ x.toNat) (h2 : x.toNat < c.hi) : ¬ c.O x := fun hx => by
  have := h.low; have := hx.1; omega
theorem ARep.cfgNotO (h : ARep c K B m) {x : UInt64} (hx : c.Fix x) : ¬ c.O x := fun ho => ho.2 (h.env.fixT hx)
theorem ARep.cfgOut (h : ARep c K B m) {x : UInt64} (hx : c.Fix x) : Out m x := h.outO (h.env.apart x (h.env.fixT hx))

/-! ## The plain templates -/

/-- What a plain template does, in the state that knows everything. -/
def Eff (o : Op) (s' : S) (m m' : A) : Prop :=
  VRep (kO o) s' m' ∧ FlagsOk s' m' ∧ (∀ r, r = 18 ∨ 27 ≤ r ∧ r ≤ 29 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ MemRep s' m'

theorem r3 {r : Nat} (h : r = 18 ∨ 27 ≤ r ∧ r ≤ 29) : keep r ∧ ¬ free r := by unfold keep free; omega

theorem out_eq (h : m'.reg 29 = m.reg 29) (x : UInt64) : Out m' x ↔ Out m x := by unfold Out; rw [vslot_eq h, vslot_eq h]

theorem plain_eff (hpl : Plain o = true) (hok : o.ok) {s s' : S} (hst : step s o = .next s') :
    Seg (emit o) (fun m m' => VRep (fun _ => false) s m → s.mem = m.mem → FlagsOk s m →
      (∀ p ∈ Mvmproof.reads s o, Readable m p.1 p.2) → (∀ p ∈ Mvmproof.writes s o, Readable m p.1 p.2) → Eff o s' m m') := by
  have F : ∀ {d : Option Nat} {rd}, o.isStore = false → (match d with | some d => kill (fun _ => false) d | none => fun _ => false) = kO o →
      Impl o rd d → Seg (emit o) (fun m m' => VRep (fun _ => false) s m → s.mem = m.mem → FlagsOk s m →
      (∀ p ∈ Mvmproof.reads s o, Readable m p.1 p.2) → (∀ p ∈ Mvmproof.writes s o, Readable m p.1 p.2) → Eff o s' m m') :=
    fun hn hk h => (h _ s s' hst fun _ _ => rfl).mono fun m m' h hv hm hf _ _ => by
      obtain ⟨a, b, f⟩ := h hv hf
      have e29 := f.1 29 (by decide)
      exact ⟨hk ▸ a, b, fun r hr => f.1 r (r3 hr).1, f.2.1, fun x hx => by
        rw [step_mem hn hst, hm]; rw [out_eq e29] at hx; exact f.2.2 x hx.1 hx.2⟩
  have G : ∀ {rd}, o.isStore = false → (fun _ => false) = kO o → ImplC o rd → Seg (emit o) (fun m m' => VRep (fun _ => false) s m →
      s.mem = m.mem → FlagsOk s m → (∀ p ∈ Mvmproof.reads s o, Readable m p.1 p.2) →
      (∀ p ∈ Mvmproof.writes s o, Readable m p.1 p.2) → Eff o s' m m') :=
    fun hn hk h => (h _ s s' hst fun _ _ => rfl).mono fun m m' h hv hm hf _ _ => by
      obtain ⟨a, b, f⟩ := h hv
      have e29 := f.1 29 (by decide)
      exact ⟨hk ▸ a, b, fun r hr => f.1 r (r3 hr).1, f.2.1, fun x hx => by
        rw [step_mem hn hst, hm]; rw [out_eq e29] at hx; exact f.2.2 x hx.1 hx.2⟩
  have R : InSlice2 o = true → A64proof.reads s o = Mvmproof.reads s o → kill (fun _ => false) (dst2 o) = kO o →
      Seg (emit o) (fun m m' => VRep (fun _ => false) s m →
      s.mem = m.mem → FlagsOk s m → (∀ p ∈ Mvmproof.reads s o, Readable m p.1 p.2) →
      (∀ p ∈ Mvmproof.writes s o, Readable m p.1 p.2) → Eff o s' m m') :=
    fun h2 hr hk => (slice2 o h2 hok _ s s' hst fun _ _ => rfl).mono fun m m' h hv hm hf hrd _ => by
      obtain ⟨a, b, f, g⟩ := h hv (fun x _ => by rw [hm]) (by rw [hr]; exact hrd) hf
      exact ⟨hk ▸ a, b, fun r hr => f.1 r (r3 hr).1 (r3 hr).2, f.2.1, g⟩
  cases o with
  | mov d a =>
    by_cases ha : a = other d
    · refine ((mov_impl hok.1 hok.2) (fun _ => false) s s' hst fun _ _ => rfl).mono fun m m' h hv hm hf _ _ => ?_
      obtain ⟨x, b, f⟩ := h hv hf
      have e29 := f.1 29 (by decide)
      refine ⟨fun v hv' _ => ?_, b, fun r hr => f.1 r (r3 hr).1, f.2.1, fun x hx => by
        rw [step_mem rfl hst, hm]; rw [out_eq e29] at hx; exact f.2.2 x hx.1 hx.2⟩
      by_cases hvo : v = other d
      · -- the other name: the same register, and the word was there
        have hd := x d hok.1 (by simp [kill])
        have e1 : vget m' v = vget m' d := by
          have := hok.2
          unfold okReg at this
          subst hvo; subst ha
          unfold other at this ⊢
          split at this
          · subst d; rfl
          · split at this
            · subst d; rfl
            · omega
        simp only [step, Res.next.injEq] at hst; subst hst
        rw [e1, hd]
        have hne : v ≠ d := by
          intro e
          have h1 : d = other d := e ▸ hvo
          have : ∀ d, d < 100 → d = other d → d = 99 := by decide
          have h2 := hok.1; unfold okReg at h2
          have := this d (by omega) h1; omega
        simp [S.set, upd, hne, hvo, ha]
      · exact x v hv' (by simp [kill, hvo])
    · exact F (d := some _) rfl (by simp [kO, defs, aliasMov, ha]) (mov_impl hok.1 hok.2)
  | li d i => exact F (d := some _) rfl rfl (li_impl hok i)
  | add d a b => exact F (d := some _) rfl rfl (add_impl hok.1 hok.2.1 hok.2.2)
  | sub d a b => exact F (d := some _) rfl rfl (sub_impl hok.1 hok.2.1 hok.2.2)
  | adds d a b => exact F (d := some _) rfl rfl (adds_impl hok.1 hok.2.1 hok.2.2)
  | subs d a b => exact F (d := some _) rfl rfl (subs_impl hok.1 hok.2.1 hok.2.2)
  | band d a b => exact F (d := some _) rfl rfl (band_impl hok.1 hok.2.1 hok.2.2)
  | bor d a b => exact F (d := some _) rfl rfl (bor_impl hok.1 hok.2.1 hok.2.2)
  | bxor d a b => exact F (d := some _) rfl rfl (bxor_impl hok.1 hok.2.1 hok.2.2)
  | neg d a => exact F (d := some _) rfl rfl (neg_impl hok.1 hok.2)
  | shl d a n => exact F (d := some _) rfl rfl (shl_impl hok.1 hok.2 n)
  | shr d a n => exact F (d := some _) rfl rfl (shr_impl hok.1 hok.2 n)
  | sar d a n => exact F (d := some _) rfl rfl (sar_impl hok.1 hok.2 n)
  | inc d => exact F (d := some _) rfl rfl (inc_impl hok)
  | dec d => exact F (d := some _) rfl rfl (dec_impl hok)
  | cmp a b => exact G rfl rfl (cmp_impl hok.1 hok.2)
  | test a b => exact G rfl rfl (test_impl hok.1 hok.2)
  | cmpImm a i => exact G rfl rfl (cmpImm_impl hok i)
  | testImm a i => exact G rfl rfl (testImm_impl hok i)
  | car d a => exact R rfl rfl rfl
  | cdr d a => exact R rfl rfl rfl
  | objRef d a i => exact R rfl rfl rfl
  | aref d a i => exact R rfl rfl rfl
  | load d a w => exact R rfl rfl rfl
  | objTag d a => exact R rfl rfl rfl
  | consp d a => exact R rfl rfl rfl
  | atom d a => exact R rfl rfl rfl
  | objSubtag d a => exact R rfl rfl rfl
  | arrayLen d a => exact R rfl rfl rfl
  | store a r w =>
    refine (slice3 _ rfl hok _ s s' hst fun _ _ => rfl).mono fun m m' h hv hm hf _ hw => ?_
    obtain ⟨a, b, f, g⟩ := h hv (fun x _ => by rw [hm]) hw hf
    exact ⟨a, b, fun r hr => f.1 r (r3 hr).1 (r3 hr).2, f.2.1, g⟩
  | _ => cases hpl

/-! ## Where the words are -/

/-- The words `t` are at word `i` of the code, and `j` is the word after them. -/
def HasAt (code : List UInt32) (i : Nat) (t : List UInt32) (j : Nat) : Prop := j = i + t.length ∧ t <+: code.drop i

/-- The words of an op, `g` and `k` being the offsets of the calls it makes. -/
def opT (g k : Int) (o : Op) : List UInt32 :=
  if InBarrier o then emitG g k o else if InAlloc o then emitA g k o else if InCheck o then emitC o else emit o

def OpAt (code : List UInt32) (base i j : Nat) (o : Op) : Prop :=
  ∃ g k, HasAt code i (opT g k o) j ∧ (InBarrier o = true → Linked code base (j - 1) (cardTarget o) k) ∧
    (InAlloc o = true → LinkedA code base i g k o) ∧ (InBarrier o = true → CallTo code base (i + gEnd o - 1) g guardSub)

variable {code : List UInt32} {base i j : Nat}

theorem read_ok (hA : ARep c K B m) {a : UInt64} {w : Nat} (h : ∀ i : Nat, i < w → c.O (a + i.toUInt64)) : Readable m a w :=
  fun i hi => hA.outO (h i hi).1

theorem plain_ok (hpl : Plain o = true) (hA : ARep c K B m) {s' : S} (hc : Can c.toEnv K B.s o) (hst : step B.s o = .next s')
    (hI : HasAt code i (emit o) j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    Reach code base j m (ARep c (kAfter o K) { B with s := s' }) := by
  obtain ⟨rfl, hI⟩ := hI
  obtain ⟨s0', h0, ag, r1, r2, hn⟩ := full_step hA hc hst
  refine ((plain_eff hpl hc.ok h0).reach hp hb hI).mono fun m' h => ?_
  obtain ⟨V, F, R, P, M⟩ := h (full_rep _ _) rfl hA.flags (fun p hp => read_ok hA (hc.rd p (r1 ▸ hp)))
    (fun p hp => read_ok hA (hc.wr p (r2 ▸ hp)))
  have eo := out_eq (R 29 (by decide))
  exact hA.finish (regs_after ag.reg V) (F.sub ag.cc ag.v) R P
    (fun x hx => by rw [M x ((eo x).mpr (hA.outO hx.1))]; exact ag.mem x hx)
    (fun x h1 h2 hx => by rw [M x ((eo x).mpr hx)]; exact hn x (hA.stackNotO h1 h2))
    (fun x hx => by rw [M x ((eo x).mpr (hA.cfgOut hx))]; exact hn x (hA.cfgNotO hx))

/-! ## The stores with their barriers -/

theorem ARep.words (h : ARep c K B m) : tbl m.mem = tbl c.g ∧ area m.mem = area c.g ∧ ncard m.mem = ncard c.g ∧
    readZ m.mem thr 4 = readZ c.g thr 4 := words_eq fun x hx => h.cfg x (hx.imp_right .inl)

theorem ARep.barOk (h : ARep c K B m) : BarOk m := by
  obtain ⟨w1, _, w3, _⟩ := h.words
  refine ⟨h.r18, fun ht => ?_⟩
  rw [w1] at ht; rw [w1, w3]
  obtain ⟨t1, t2⟩ := h.env.tab ht
  refine ⟨t1, fun x hx => ?_⟩
  obtain ⟨a, b⟩ := t2 x hx
  unfold Env.Fix Cfg at b
  exact ⟨by omega, by omega, h.outO (h.env.apart x a)⟩

theorem ARep.sysT (h : ARep c K B m) {x : UInt64} (hx : Sys m.mem x) : c.T x := by
  obtain ⟨w1, _, w3, _⟩ := h.words
  rcases hx with hx | hx | ⟨h1, h2⟩
  · exact h.env.cfg x (.inl hx)
  · exact h.env.cfg x (.inr (.inl hx))
  · rw [w1] at h1 h2; rw [w3] at h2; exact ((h.env.tab h1).2 x h2).1

theorem in24 {c : Env} {tp : UInt64} (h : ∀ i : Nat, i < 24 → c.O (gwin tp + i.toUInt64)) (o : Nat) (ho : o + 8 ≤ 24) (i : Nat) (hi : i < 8) :
    c.O (gwin tp + UInt64.ofNat o + i.toUInt64) := by
  have := h (o + i) (by omega)
  rwa [show (o + i).toUInt64 = UInt64.ofNat o + i.toUInt64 from UInt64.ofNat_add .., ← UInt64.add_assoc] at this

/-- The thread's three words are the same in the machine and the program. -/
theorem ARep.mine (h : ARep c K B m) {tp : UInt64} (hO : ∀ i : Nat, i < 24 → c.O (gwin tp + i.toUInt64)) (v : UInt64) : Mine m.mem tp v ↔ Mine B.s.mem tp v := by
  have e0 : read64 m.mem (gwin tp) = read64 B.s.mem (gwin tp) := read64_agree fun i hi => h.heap _ (hO i (by omega))
  have e1 : read64 m.mem (gwin tp + 8) = read64 B.s.mem (gwin tp + 8) := read64_agree fun i hi => h.heap _ (in24 hO 8 (by decide) i hi)
  have e2 : read64 m.mem (gwin tp + 16) = read64 B.s.mem (gwin tp + 16) := read64_agree fun i hi => h.heap _ (in24 hO 16 (by decide) i hi)
  unfold Mine; rw [e0, e1, e2]

theorem ARep.lets (h : ARep c K B m) {tp v t : UInt64} (hp : c.Lets tp B.s.mem v t) : Pass m.mem tp v t := by
  rcases hp with hp | hp | hp | ⟨hO, hp⟩
  · exact .inl (h.words.2.2.2.trans hp)
  · exact .inr (.inl hp)
  · exact .inr (.inr (.inl hp))
  · exact .inr (.inr (.inr (hp.imp (fun x y => x ((h.mine hO v).mp y)) (h.mine hO t).mpr)))

theorem ARep.refuses (h : ARep c K B m) {tp v t : UInt64} (hp : c.Refuses tp B.s.mem v t) : ¬ Pass m.mem tp v t := by
  obtain ⟨hO, h1, h2, h3, h4, h5⟩ := hp
  have hO : ∀ i : Nat, i < 24 → c.O (gwin tp + i.toUInt64) := fun i hi => hO i (by omega)
  rintro (h' | h' | h' | h' | h')
  · exact h1 (h.words.2.2.2.symm.trans h')
  · exact h' h2
  · exact h3 h'
  · exact h' ((h.mine hO v).mpr h4)
  · exact h5 ((h.mine hO t).mp h')

theorem ARep.pair (h : ARep c K B m) (hin : InBarrier o = true) (ho : o.ok) (hu : ∀ v ∈ uses o, K v = false) : pairOf (vget m) o = pairOf B.s.reg o := by
  have e : ∀ v, okReg v → v ∈ uses o → vget m v = B.s.reg v := fun v h1 h2 => h.regs v h1 (hu v h2)
  cases o with
  | setcar d r | setcdr d r => simp only [pairOf]; rw [e d ho.1 (by simp [uses]), e r ho.2 (by simp [uses])]
  | aset d i r => simp only [pairOf]; rw [e d ho.1 (by simp [uses]), e r ho.2.2 (by simp [uses])]
  | objSet d i r => simp only [pairOf]; rw [e d ho.1 (by simp [uses]), e r ho.2.1 (by simp [uses])]
  | _ => cases hin

/-- At a refusal's word 0 the program's registers are what they were, and its memory but for the two words. -/
def Refused (code : List UInt32) (base j : Nat) (c : Env) (K : Nat → Bool) (s : S) (tp : UInt64) (m' : A) : Prop := fetch code base m'.pc.toNat = some 0 ∧
  (∀ v p, phys v = some p → K v = false → m'.reg p = s.reg v) ∧ ∀ a : UInt64, c.O a → m'.mem a.toNat = refMem s.mem tp (UInt64.ofNat (base + 4 * j)) a.toNat

theorem ARep.refused (h : ARep c K B m) (hs : StuckR code base j m m') : Refused code base j c.toEnv K B.s m.tp m' := by
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨h1, fun v p hp hk => ?_, fun a ha => ?_⟩
  · have := phys_cases hp
    rw [h2 p (by omega) (by omega), ← h.regs v (by unfold okReg; omega) hk]; unfold vget; rw [hp]
  · rw [h3]; exact write64_agree _ _ (write64_agree _ _ (h.heap a ha))

theorem barrier_stuck (hin : InBarrier o = true) (hA : ARep c K B m) (ho : o.ok) (hu : ∀ v ∈ uses o, K v = false) {p : UInt64 × UInt64} (hpr : pairOf B.s.reg o = some p)
    (hR : c.Refuses m.tp B.s.mem p.1 p.2) {g k : Int} (hI : HasAt code i (emitG g k o) j) (hg : CallTo code base (i + gEnd o - 1) g guardSub)
    (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) : ∃ n, Reach code base n m (Refused code base (i + gEnd o) c.toEnv K B.s m.tp) := by
  obtain ⟨rfl, hI⟩ := hI
  obtain ⟨n, h⟩ := emitG_stuck (s := full B.s m) hin ho g k (k := fun _ => false) (fun _ _ => rfl) (full_rep _ _) hp hb hI hA.r18 hg
    ((hA.pair hin ho hu).trans hpr) (hA.refuses hR)
  exact ⟨n, h.mono fun _ h => hA.refused h⟩

theorem barrier_ok (hin : InBarrier o = true) (hA : ARep c K B m) {s' : S} (hc : Can c.toEnv K B.s o) (hst : step B.s o = .next s')
    {g k : Int} (hI : HasAt code i (emitG g k o) j) (hl : Linked code base (j - 1) (cardTarget o) k)
    (hg : CallTo code base (i + gEnd o - 1) g guardSub) (hP : ∀ p ∈ pairOf B.s.reg o, c.Lets m.tp B.s.mem p.1 p.2)
    (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    Reach code base j m (ARep c (kAfter o K) { B with s := s'.clobber }) := by
  obtain ⟨rfl, hI⟩ := hI
  obtain ⟨s0', h0, ag, r1, r2, hn⟩ := full_step hA hc hst
  have hw : Mvmproof.writes (full B.s m) o = [(slotOf (full B.s m) o, 8)] := by cases o <;> first | rfl | cases hin
  have hO : ∀ j : Nat, j < 8 → c.O (slotOf (full B.s m) o + j.toUInt64) := fun j hj =>
    hc.wr (slotOf (full B.s m) o, 8) (by rw [← r2, hw]; exact .head _) j hj
  have hk : (fun _ => false) = kO o := by cases o <;> first | rfl | cases hin
  refine (barrier_impl hin hc.ok g k h0 (fun _ _ => rfl) (full_rep _ _) (fun x _ _ => rfl) hA.flags hA.barOk
    (fun j hj => ⟨hA.outO (hO j hj).1, fun h => (hO j hj).2 (hA.sysT h)⟩) hp hb hI (fun _ => hl) hg fun p hp => ?_).mono fun m' ⟨V, M, _, F, _, R, P, X⟩ => ?_
  · rw [show (full B.s m).reg = vget m from rfl, hA.pair hin hc.ok hc.uses] at hp; exact hA.lets (hP p hp)
  -- a byte that is not the program's, nor of the table, is as it was
  have ho : ∀ x : UInt64, ¬ c.O x → ¬ (tbl m.mem ≠ 0 ∧ (x - tbl m.mem).toNat < (ncard m.mem).toNat) → m'.mem x.toNat = m.mem x.toNat :=
    fun x h1 h2 => by
      rw [X, if_neg fun h => h2 ⟨h.1, h.2.2.1⟩]
      exact writeN_out _ (outside fun i hi e => h1 (e ▸ hO i hi))
  obtain ⟨w1, _, w3, _⟩ := hA.words
  have hcf : ∀ x : UInt64, c.Fix x → m'.mem x.toNat = m.mem x.toNat := fun x hx => ho x (hA.cfgNotO hx) fun h => by
    rw [w1, w3] at h; exact ((hA.env.tab h.1).2 x h.2).2 hx
  obtain ⟨u1, _, u3, _⟩ := words_eq (g := m.mem) (g' := m'.mem) fun x hx => hcf x (.inl (hx.imp_right .inl))
  refine hA.finish (regs_after ag.reg (hk ▸ V)) (flagsOk_none _ rfl rfl) (fun r hr => R r (by omega)) P (fun x hx => ?_)
    (fun x h1 h2 hx => ho x (hA.stackNotO h1 h2) fun h => ?_) hcf
  · rw [M x ((out_eq (R 29 (by decide)) x).mpr (hA.outO hx.1)) fun h => hx.2 (hA.sysT (by unfold Sys at h ⊢; rwa [u1, u3] at h))]
    exact ag.mem x hx
  · rw [w1, w3] at h
    have := h.1; have := hA.env.apart x ((hA.env.tab h.1).2 x h.2).1; have := hA.low; omega

/-! ## The allocators -/

theorem notCfg_of {x : UInt64} (h : ¬ Cfg x) : NotCfg x := Classical.byContradiction fun hn => h (.inr (.inr hn))

theorem ARep.gcOk (h : ARep c K B m) : GcOk c.C c.H m := by
  have e : ∀ {cfg}, cfg = 0xE00 ∨ cfg = 0xE18 ∨ cfg = 0xE40 → cw m.mem cfg = cw c.g cfg := fun hc =>
    cw_eq (fun x hx => h.cfg x (.inr (.inr hx))) hc
  refine ⟨h.r18, fun x hx => ?_, fun x hx => h.cfgOut (.inl (.inr (.inr hx))), fun cfg hc h0 a ha => ?_⟩
  · obtain ⟨a, b⟩ := h.env.bitsT x hx
    exact ⟨h.outO (h.env.apart x a), notCfg_of fun h => b (.inl h)⟩
  · have e1 := e (cfg := cfg) (.inr hc)
    rw [e1] at h0
    unfold bitAt; rw [e1, e (.inl rfl)]; exact h.env.bits cfg hc h0 a ha

/-- What is written depends on the operands and on the byte below. -/
theorem objA_congr {s s0 : S} {g g0 : Nat → UInt8} {x : UInt64} (hin : InAlloc o = true)
    (hr : ∀ v ∈ uses o, s0.reg v = s.reg v) (h : g0 x.toNat = g x.toNat) : objA s0 g0 o x.toNat = objA s g o x.toNat := by
  have z : ∀ (a : UInt64) (k : Nat) {f f0 : Nat → UInt8}, f0 x.toNat = f x.toNat → zeroW f0 a k x.toNat = zeroW f a k x.toNat :=
    fun a k f f0 h => zeroW_congr a x h k
  cases o with
  | cons d a b =>
    have e1 := hr a (by simp [uses]); have e2 := hr b (by simp [uses]); have e3 := hr 17 (by simp [uses])
    simp only [objA, e1, e2, e3]; exact write64_agree _ _ (write64_agree _ _ h)
  | allocCons d =>
    have e3 := hr 17 (by simp [uses])
    simp only [objA, e3]; exact write64_agree _ _ (write64_agree _ _ h)
  | allocObj d n st =>
    have e3 := hr 17 (by simp [uses])
    simp only [objA, e3]; exact z _ _ (write64_agree _ _ h)
  | allocVec k d r =>
    have e1 := hr r (by simp [uses]); have e3 := hr 17 (by simp [uses])
    simp only [objA, e1, e3, vecM]; exact z _ _ (write64_agree _ _ h)
  | _ => cases hin

theorem alloc_ok (hin : InAlloc o = true) (hA : ARep c K B m) {s' : S} (hc : Can c.toEnv K B.s o) (hst : step B.s o = .next s')
    {g k : Int} (hI : HasAt code i (emitA g k o) j) (hl : LinkedA code base i g k o)
    (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    Reach code base j m (fun m' => ARep c (kAfter o K) { B with s := { s' with mem := objA B.s B.s.mem o } } m' ∧
      ∀ x : UInt64, c.C x → m'.mem x.toNat = marksA o m.mem (B.s.reg 17) x.toNat) := by
  obtain ⟨rfl, hI⟩ := hI
  obtain ⟨s0', h0, ag, r1, r2, hn⟩ := full_step hA hc hst
  have hu : ∀ v ∈ uses o, okReg v := by
    have := hc.ok
    cases o with
    | cons d a b => simp only [uses, List.mem_cons, List.not_mem_nil, or_false]; intro v hv; rcases hv with rfl | rfl | rfl; exact this.2.2.1; exact this.2.2.2; decide
    | allocCons d | allocObj d _ _ => simp only [uses, List.mem_cons, List.not_mem_nil, or_false]; rintro v rfl; decide
    | allocVec k d r => simp only [uses, List.mem_cons, List.not_mem_nil, or_false]; intro v hv; rcases hv with rfl | rfl; exact this.2.2; decide
    | _ => cases hin
  have er : ∀ v ∈ uses o, (full B.s m).reg v = B.s.reg v := fun v hv => hA.regs v (hu v hv) (hc.uses v hv)
  have u17 : 17 ∈ uses o := by cases o <;> first | (cases hin; done) | simp [uses]
  have e17 := er 17 u17
  have esz : sizeA (full B.s m) o = sizeA B.s o := by
    cases o with
    | allocVec k d r => have e1 := er r (by simp [uses]); simp only [sizeA, e1]
    | _ => rfl
  obtain ⟨n1, n2, n3⟩ := hc.new hin
  have hk : kill (fun _ => false) (dstA o) = kO o := by cases o <;> first | rfl | cases hin
  have hG := hA.gcOk
  refine (alloc_impl hin hc.ok g k h0 (fun _ _ => rfl) rfl (full_rep _ _) (fun x _ _ => rfl) hG (by rw [e17]; exact n1) (by rw [e17]; exact n2)
    (fun j hj => by
      rw [esz] at hj; rw [e17]
      have := n3 j hj
      exact ⟨hA.outO this.1, fun h => this.2 (hA.env.bitsT _ h).1, notCfg_of fun h => this.2 (hA.env.cfg _ h)⟩)
    hp hb hI hl).mono fun m' ⟨V, F, _, _, R, P, X⟩ => ?_
  -- a byte that is not the program's is as the marks leave it
  have hmk : ∀ x : UInt64, Out m x → ¬ c.O x → m'.mem x.toNat = marksA o m.mem ((full B.s m).reg 17) x.toNat := fun x h1 h2 => by
    rw [X x h1, objA_out hin hc.ok ?_ ?_]
    · rintro vk d r rfl
      have := h0
      simp only [Mvmproof.step] at this
      split at this
      · rename_i h; exact h.2
      · cases this
    · exact outside fun i hi e => h2 (by rw [← e, e17]; exact n3 i (by rw [← esz]; exact hi))
  -- one that is not of the bitmaps either is as it was
  have ho : ∀ x : UInt64, Out m x → ¬ c.O x → ¬ c.C x → m'.mem x.toNat = m.mem x.toNat := fun x h1 h2 h3 => by
    rw [hmk x h1 h2, marksA_out hG (by rw [e17]; exact n1) h3]
  refine ⟨?_, fun x hx => by
    have t := hA.env.bitsT x hx
    rw [hmk x (hA.outO (hA.env.apart x t.1)) fun h => h.2 t.1, e17]⟩
  refine hA.finish (s' := { s' with mem := objA B.s B.s.mem o }) (regs_after ag.reg (hk ▸ V)) (F.sub ag.cc ag.v) (fun r hr => R r (by omega)) P
    (fun x hx => ?_) (fun x h1 h2 hx => ho x hx (hA.stackNotO h1 h2) fun h => ?_)
    (fun x hx => ho x (hA.cfgOut hx) (hA.cfgNotO hx) fun h => (hA.env.bitsT x h).2 hx)
  · rw [X x (hA.outO hx.1)]
    refine objA_congr hin er ?_
    rw [marksA_out hG (by rw [e17]; exact n1) fun h => hx.2 (hA.env.bitsT x h).1]
    exact hA.heap x hx
  · have := hA.env.apart x (hA.env.bitsT x h).1; have := hA.low; omega

/-! ## The checks that go on -/

theorem check_ok (hin : InCheck o = true) (hA : ARep c K B m) {s' : S} (hc : Can c.toEnv K B.s o) (hst : step B.s o = .next s')
    (hI : HasAt code i (emitC o) j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    Reach code base j m (ARep c (kAfter o K) { B with s := s' }) := by
  obtain ⟨rfl, hI⟩ := hI
  obtain ⟨s0', h0, ag, r1, r2, hn⟩ := full_step hA hc hst
  obtain ⟨c1, c2, c3⟩ := hc.chk hin
  have hu : ∀ v ∈ uses o, okReg v := by
    have := hc.ok
    cases o with
    | gcCheck | gcCheckN _ _ => simp only [uses, List.mem_cons, List.not_mem_nil, or_false]; rintro v (rfl | rfl) <;> decide
    | gcCheckR r _ _ => simp only [uses, List.mem_cons, List.not_mem_nil, or_false]; intro v hv; rcases hv with rfl | rfl | rfl; exact this; decide; decide
    | _ => cases hin
  have er : ∀ v ∈ uses o, (full B.s m).reg v = B.s.reg v := fun v hv => hA.regs v (hu v hv) (hc.uses v hv)
  have u17 : 17 ∈ uses o ∧ 18 ∈ uses o := by cases o <;> first | (cases hin; done) | simp [uses]
  have e17 := er 17 u17.1; have e18 := er 18 u17.2
  have ee : endC (full B.s m) o = endC B.s o := by
    cases o with
    | gcCheckR r kind ex => simp only [endC, e17, er r (by simp [uses])]
    | gcCheckN n ex => simp only [endC, e17]
    | gcCheck => exact e17
    | _ => cases hin
  have hk : (fun _ => false) = kO o := by cases o <;> first | rfl | cases hin
  rcases check_impl hin hc.ok (fun _ _ => rfl) rfl rfl (full_rep B.s m) (by rw [ee]; exact c1) (by rw [e18]; exact c2)
    (fun r ex h => by subst h; rw [er r (by simp [uses])]; exact (c3 r 1 ex rfl).2 rfl) (fun r kind ex h => (c3 r kind ex h).1) hp hb hI with
    ⟨s1, h1, _, H⟩ | ⟨s1, h1, _⟩
  · rw [h0] at h1; cases h1
    refine H.mono fun m' ⟨V, F, M, R⟩ => ?_
    refine hA.finish (regs_after ag.reg (hk ▸ V)) (F.sub ag.cc ag.v) (fun r hr => R.1 r (by omega) (by omega)) R.2.2 (fun x hx => ?_)
      (fun x _ _ _ => by rw [R.2.1]) (fun x _ => by rw [R.2.1])
    rw [R.2.1, ← ag.mem x hx, M]; rfl
  · rw [h0] at h1; cases h1

/-! ## A check without room -/

/-- What a check says, addresses being below 2^63. -/
theorem step_check {s : S} (hin : InCheck o = true) (h1 : (endC s o).toNat < 2 ^ 63) (h2 : (s.reg 18).toNat < 2 ^ 63) :
    step s o = if (endC s o).toNat < (s.reg 18).toNat then .next s.clobber else .gc s.clobber := by
  have h : step s o = if slt (endC s o) (s.reg 18) then .next s.clobber else .gc s.clobber := by
    cases o <;> first | rfl | cases hin
  rw [h, slt_lt h1 h2]; simp

/-- **A check without room**: the machine is where x28 says, at the collector; x30 is the way back, to the next instruction. -/
theorem check_gc (hin : InCheck o = true) (hA : ARep c K B m) {s' : S} (hc : Can c.toEnv K B.s o) (hst : step B.s o = .gc s')
    (hI : HasAt code i (emitC o) j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    (B.s.reg 18).toNat ≤ (endC B.s o).toNat ∧ ∃ n m', run code base n m = some m' ∧ m'.pc = c.e.reg 28 ∧ (m'.reg 30).toNat = base + 4 * j ∧
      (∀ r, r ≠ 16 → r ≠ 17 → r ≠ 30 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp := by
  obtain ⟨rfl, hI⟩ := hI
  obtain ⟨c1, c2, c3⟩ := hc.chk hin
  have hu : ∀ v ∈ uses o, okReg v := by
    have := hc.ok
    cases o with
    | gcCheck | gcCheckN _ _ => simp only [uses, List.mem_cons, List.not_mem_nil, or_false]; rintro v (rfl | rfl) <;> decide
    | gcCheckR r _ _ => simp only [uses, List.mem_cons, List.not_mem_nil, or_false]; intro v hv; rcases hv with rfl | rfl | rfl; exact this; decide; decide
    | _ => cases hin
  have er : ∀ v ∈ uses o, (full B.s m).reg v = B.s.reg v := fun v hv => hA.regs v (hu v hv) (hc.uses v hv)
  have u17 : 17 ∈ uses o ∧ 18 ∈ uses o := by cases o <;> first | (cases hin; done) | simp [uses]
  have e17 := er 17 u17.1; have e18 := er 18 u17.2
  have ee : endC (full B.s m) o = endC B.s o := by
    cases o with
    | gcCheckR r kind ex => simp only [endC, e17, er r (by simp [uses])]
    | gcCheckN n ex => simp only [endC, e17]
    | gcCheck => exact e17
    | _ => cases hin
  have no : ¬ (endC B.s o).toNat < (B.s.reg 18).toNat := fun q => by
    rw [step_check hin c1 c2, ite_eq_left q] at hst; cases hst
  rcases check_impl hin hc.ok (fun _ _ => rfl) rfl rfl (full_rep B.s m) (by rw [ee]; exact c1) (by rw [e18]; exact c2)
    (fun r ex h => by subst h; rw [er r (by simp [uses])]; exact (c3 r 1 ex rfl).2 rfl) (fun r kind ex h => (c3 r kind ex h).1) hp hb hI with
    ⟨_, _, h, _⟩ | ⟨_, _, _, n, m', h1, h2, h3, _, _, _, _, h4, h5, h6⟩
  · rw [ee, e18] at h; exact absurd h no
  · exact ⟨by omega, n, m', h1, h2.trans hA.r28, h3, h4, h5, h6⟩

/-! ## Every op -/

theorem op_ok (hI : OpAt code base i j o) (hb : base + 4 * j < 2 ^ 64) (hA : ARep c K B m) {s' : S} (hc : Can c.toEnv K B.s o)
    (hst : step B.s o = .next s') (hP : ∀ p ∈ pairOf B.s.reg o, c.Lets m.tp B.s.mem p.1 p.2) (hp : m.pc.toNat = base + 4 * i) :
    Reach code base j m (ARep c (kAfter o K) { B with s := outS o B.s s' }) := by
  obtain ⟨g, k, hh, hl, hla, hg⟩ := hI
  have hcov := hc.cov
  unfold opT at hh; unfold outS
  by_cases h1 : InBarrier o = true
  · rw [if_pos h1] at hh ⊢; exact barrier_ok h1 hA hc hst hh (hl h1) (hg h1) hP hb hp
  · rw [if_neg h1] at hh ⊢
    by_cases h2 : InAlloc o = true
    · rw [if_pos h2] at hh ⊢; exact (alloc_ok h2 hA hc hst hh (hla h2) hb hp).mono fun _ h => h.1
    · rw [if_neg h2] at hh ⊢
      by_cases h3 : InCheck o = true
      · rw [if_pos h3] at hh; exact check_ok h3 hA hc hst hh hb hp
      · rw [if_neg h3] at hh
        simp only [Covered, h1, h2, h3, Bool.or_false] at hcov
        exact plain_ok hcov hA hc hst hh hb hp

/-! ## An allocation, its marks in the program's memory -/

section
variable {a : UInt64}

theorem ARep.cwE (h : ARep c K B m) {cfg : Nat} (hc : cfg = 0xE00 ∨ cfg = 0xE18 ∨ cfg = 0xE40) : cw m.mem cfg = cw c.g cfg :=
  cw_eq (fun x hx => h.cfg x (.inr (.inr hx))) hc

theorem ARep.lend (h : ARep c K B m) (hO : ∀ x, Bt c.g a x → c.O x) : ARep { c with toEnv := c.toEnv.lend a } K B m :=
  { h with
    env := ⟨h.env.hi, fun x hx => .inl (h.env.cfg x hx), fun x hx => hx.elim (h.env.apart x) fun q => (hO x q).1,
      fun h0 => ⟨(h.env.tab h0).1, fun x hx => ⟨.inl ((h.env.tab h0).2 x hx).1, ((h.env.tab h0).2 x hx).2⟩⟩,
      fun x hx => ⟨.inr hx, fun f => (hO x hx).2 (h.env.fixT f)⟩, fun x hx => ⟨.inl (h.env.hT x hx).1, (h.env.hT x hx).2⟩,
      fun cfg hc h0 y hy => ⟨cfg, hc, h0, by rw [show y = a from hy]; rfl⟩⟩
    heap := fun x hx => h.heap x ⟨hx.1, fun t => hx.2 (.inl t)⟩ }

/-- Given back: the program's memory is `N`, which has the marks. -/
theorem ARep.got (h : ARep { c with toEnv := c.toEnv.lend a } K B m) (h0 : c.Ok) {N : Nat → UInt8}
    (h1 : ∀ x : UInt64, c.O x → ¬ Bt c.g a x → N x.toNat = B.s.mem x.toNat) (h2 : ∀ x : UInt64, Bt c.g a x → m.mem x.toNat = N x.toNat) :
    ARep c K { B with s := { B.s with mem := N } } m :=
  { h with
    env := h0
    regs := h.regs
    flags := h.flags
    heap := fun x hx => by
      by_cases q : Bt c.g a x
      · exact h2 x q
      · exact (h.heap x ⟨hx.1, fun t => t.elim hx.2 q⟩).trans (h1 x hx q).symm }

theorem mark_same {g N M : Nat → UInt8} {cfg : Nat} {x : UInt64} (h0 : cw N 0xE00 = cw g 0xE00) (h1 : cw N cfg = cw g cfg)
    (hb : cw g cfg ≠ 0 → N (bitAt g cfg a).toNat = M (bitAt g cfg a).toNat) (hx : N x.toNat = M x.toNat) :
    mark cfg N a x.toNat = markG g cfg M a x.toNat := by
  have e1 : bitAt N cfg a = bitAt g cfg a := by unfold bitAt; rw [h0, h1]
  have e2 : bitMask N a = bitMask g a := by unfold bitMask; rw [h0]
  unfold mark markG
  rw [h1, e1, e2]
  split
  · exact hx
  · rename_i q
    have : readZ N (bitAt g cfg a) 1 = readZ M (bitAt g cfg a) 1 := by
      unfold Mvmproof.readZ; simp only [List.range, List.range.loop, List.foldr]
      rw [show (bitAt g cfg a) + (0 : Nat).toUInt64 = bitAt g cfg a from UInt64.add_zero _, hb q]
    rw [this]; exact writeN_agree _ _ _ hx

/-- The machine's marks are the program's. -/
theorem ARep.marks (h : ARep c K B m) (hO : ∀ x, Bt c.g a x → c.O x) {o : Op} {x : UInt64} (hx : c.O x) : marksA o m.mem a x.toNat = marksG c.g o B.s.mem a x.toNat := by
  have b : ∀ cfg, cfg = 0xE18 ∨ cfg = 0xE40 → cw c.g cfg ≠ 0 → c.O (bitAt c.g cfg a) := fun cfg hc h0 => hO _ ⟨cfg, hc, h0, rfl⟩
  have s1 : ∀ y : UInt64, c.O y → mark 0xE18 m.mem a y.toNat = markG c.g 0xE18 B.s.mem a y.toNat := fun y hy =>
    mark_same (h.cwE (.inl rfl)) (h.cwE (.inr (.inl rfl))) (fun h0 => h.heap _ (b _ (.inl rfl) h0)) (h.heap y hy)
  have k : ∀ cfg, cfg = 0xE00 ∨ cfg = 0xE18 ∨ cfg = 0xE40 → cw (mark 0xE18 m.mem a) cfg = cw c.g cfg := fun cfg hc => by
    refine (cw_eq (fun x hx => mark_out fun h0 e => ?_) hc).trans (h.cwE hc)
    have e' : bitAt m.mem 0xE18 a = bitAt c.g 0xE18 a := by unfold bitAt; rw [h.cwE (.inl rfl), h.cwE (.inr (.inl rfl))]
    rw [h.cwE (.inr (.inl rfl))] at h0
    exact (b _ (.inl rfl) h0).2 (h.env.cfg x (.inr (.inr hx)) |> fun t => by rw [← e', ← e]; exact t)
  unfold marksA marksG
  split
  · exact mark_same (k _ (.inl rfl)) (k _ (.inr (.inr rfl))) (fun h0 => s1 _ (b _ (.inr rfl) h0)) (s1 x hx)
  · exact s1 x hx

theorem markG_out {g M : Nat → UInt8} {cfg : Nat} {x : UInt64} (h : cw g cfg ≠ 0 → x ≠ bitAt g cfg a) : markG g cfg M a x.toNat = M x.toNat := by
  unfold markG; split
  · rfl
  · rename_i h0
    refine writeN_out _ (Nat.le_of_not_lt fun hlt => h h0 ?_)
    apply UInt64.toNat_inj.mp
    rw [toNat_sub] at hlt
    have := x.toNat_lt; have := (bitAt g cfg a).toNat_lt; omega

theorem marksG_out {g M : Nat → UInt8} {o : Op} {x : UInt64} (h : ¬ Bt g a x) : marksG g o M a x.toNat = M x.toNat := by
  have k : ∀ N cfg, cfg = 0xE18 ∨ cfg = 0xE40 → markG g cfg N a x.toNat = N x.toNat := fun N cfg hc => markG_out fun h0 e => h ⟨cfg, hc, h0, e⟩
  unfold marksG; split
  · rw [k _ _ (.inr rfl), k _ _ (.inl rfl)]
  · exact k _ _ (.inl rfl)
end

/-- **An allocation, when the bitmaps count among the program's bytes**: its memory has the marks after it. -/
theorem opM_ok (hI : OpAt code base i j o) (hb : base + 4 * j < 2 ^ 64) (hin : InAlloc o = true) (hA : ARep c K B m) {s' : S} (hO : ∀ x, Bt c.g (B.s.reg 17) x → c.O x)
    (hc : Can (c.toEnv.lend (B.s.reg 17)) K B.s o) (hst : step B.s o = .next s') (hp : m.pc.toNat = base + 4 * i) :
    Reach code base j m (ARep c (kAfter o K) { B with s := outM c.g o B.s s' }) := by
  obtain ⟨g, k, hh, _, hla, _⟩ := hI
  have nb : InBarrier o ≠ true := by cases o <;> first | (cases hin; done) | nofun
  unfold opT at hh; rw [if_neg nb, if_pos hin] at hh
  refine (alloc_ok hin (hA.lend hO) hc hst hh (hla hin) hb hp).mono fun m' ⟨h1, h2⟩ => ?_
  have hv : ∀ k d r, o = .allocVec k d r → (B.s.reg 17).toNat + sizeA B.s o < 2 ^ 64 := by
    rintro vk d r rfl
    have := hst
    simp only [Mvmproof.step] at this
    split at this
    · rename_i h; exact h.2
    · cases this
  refine h1.got hA.env (N := objA B.s (marksG c.g o B.s.mem (B.s.reg 17)) o) (fun x hx q => ?_) fun x q => ?_
  · exact objA_congr hin (fun _ _ => rfl) (marksG_out q)
  · rw [h2 x q, hA.marks hO (hO x q), objA_out hin hc.ok hv (outside fun i hi e => (e ▸ (hc.new hin).2.2 i hi).2 (.inr q))]

/-! ## The branches -/

/-- A conditional branch's compare and its condition. -/
def brParts : Op → List UInt32 × Nat
  | .beq => ([], 0) | .bne => ([], 1) | .blt => ([], 11) | .bge => ([], 10) | .ble => ([], 13) | .bgt => ([], 12) | .bvs => ([], 6)
  | .bnull r => ((ensureSrc r 16).1 ++ [eSubsReg 31 (ensureSrc r 16).2 26], 0)
  | .bnnull r => ((ensureSrc r 16).1 ++ [eSubsReg 31 (ensureSrc r 16).2 26], 1)
  | _ => ([], 0)

/-- `b.c` by `off` words. -/
def eBcondOff (c : Nat) (off : Int) : UInt32 := enc (0x54000000 + (off % 2 ^ 19).toNat * 32 + c)

/-- A branch's words, with its offset. -/
def brT (o : Op) (off : Int) : List UInt32 := if o = .br then [eB26 off] else (brParts o).1 ++ [eBcondOff (brParts o).2 off]

theorem dec_bcondOff {c : Nat} {off : Int} (hc : c < 16) (h1 : -2 ^ 18 ≤ off) (h2 : off < 2 ^ 18) :
    decode (eBcondOff c off).toNat = some (.bcond c off) := by
  unfold eBcondOff
  have h3 : (off % 2 ^ 19).toNat < 2 ^ 19 := by omega
  have h4 : ((off % 2 ^ 19).toNat : Int) = off % 2 ^ 19 := by omega
  generalize (off % 2 ^ 19).toNat = k at *
  dec1
  rw [show fld (0x54000000 + k * 32 + c) 5 19 = k by simp only [fld_def]; omega,
    show fld (0x54000000 + k * 32 + c) 0 4 = c by simp only [fld_def]; omega]
  congr 2; unfold sext; split <;> omega

theorem brParts_impl (hbr : o.isBr = true) (hn : o ≠ .br) (ho : o.ok) : ∃ rs, BImpl o (brParts o).1 (brParts o).2 rs := by
  cases o <;> first | (cases hbr; done) | skip
  · exact absurd rfl hn
  · exact ⟨_, beq_impl⟩
  · exact ⟨_, bne_impl⟩
  · exact ⟨_, blt_impl⟩
  · exact ⟨_, bge_impl⟩
  · exact ⟨_, ble_impl⟩
  · exact ⟨_, bgt_impl⟩
  · exact ⟨_, bvs_impl⟩
  · exact ⟨_, bnull_impl ho⟩
  · exact ⟨_, bnnull_impl ho⟩

theorem branch_mem {s s' : S} (hbr : o.isBr = true) (h : step s o = .next s' ∨ step s o = .jump s') : s'.mem = s.mem := by
  rcases h with h | h <;> cases o <;> first | (cases hbr; done) | skip
  all_goals simp only [step, branch] at h <;> (try split at h) <;> cases h <;> rfl

/-- The branch at word `i`, `j` the word after it: on, or to the target. -/
theorem br_ok {t : Nat} {off : Int} (hI : HasAt code i (brT o off) j) (ht : (j : Int) - 1 + off = t)
    (h1 : -2 ^ 18 ≤ off) (h2 : off < 2 ^ 18) (hbr : o.isBr = true) (ho : o.ok)
    (hb : base + 4 * j < 2 ^ 64) (hbt : base + 4 * t < 2 ^ 64)
    (hA : ARep c K B m) (hu : ∀ v ∈ uses o, K v = false) (hp : m.pc.toNat = base + 4 * i) :
    (∀ s', step B.s o = .next s' → Reach code base j m (ARep c (kAfter o K) { B with s := s' })) ∧
    (∀ s', step B.s o = .jump s' → Reach code base t m (ARep c (kAfter o K) { B with s := s' })) := by
  obtain ⟨rfl, hI⟩ := hI
  have hr : Mvmproof.reads B.s o = [] := by cases o <;> first | rfl | cases hbr
  have hk : (fun _ => false) = kO o := by cases o <;> first | rfl | cases hbr
  have hd : defs o = [] := by cases o <;> first | rfl | cases hbr
  have hl := step_local hA.agree ho hu (by rw [hr]; intro p hp; cases hp)
  -- the state after, whichever way
  have fin : ∀ {s' s0' : S} {m' : A}, Agree (kdef (defs o) K) c.O s' s0' → s0'.mem = m.mem → VRep (fun _ => false) s0' m' →
      FlagsOk s0' m' → Frame m m' → ARep c (kAfter o K) { B with s := s' } m' := fun ag hm V F Fr =>
    hA.finish (regs_after ag.reg (hk ▸ V)) (F.sub ag.cc ag.v) (fun r hr => Fr.1 r (r3 hr).1) Fr.2.1
      (fun x hx => by have o := hA.outO hx.1; rw [Fr.2.2 x o.1 o.2, ← hm]; exact ag.mem x hx) (fun x _ _ hx => Fr.2.2 x hx.1 hx.2)
      (fun x hx => Fr.2.2 x (hA.cfgOut hx).1 (hA.cfgOut hx).2)
  by_cases h : o = .br
  · subst h
    unfold brT at hI ht hb; rw [if_pos rfl] at hI ht hb
    simp only [List.length_singleton] at ht hb
    refine ⟨fun s' h => (by cases h), fun s' h => ?_⟩
    cases h
    refine (reach_1 (j := t) (dec_b26 (by omega) (by omega)) hp hI (pc_off hp (by omega) hbt)).mono fun m' e => ?_
    subst e
    exact fin (s0' := full B.s m) (hA.agree.none) rfl (fun _ _ _ => rfl) hA.flags ⟨fun _ _ => rfl, rfl, fun _ _ _ => rfl⟩
  · unfold brT at hI ht hb; rw [if_neg h] at hI ht hb
    simp only [List.length_append, List.length_singleton] at ht hb
    have hlen : i + (brT o off).length = i + (brParts o).1.length + 1 := by
      unfold brT; rw [if_neg h, List.length_append]; rfl
    obtain ⟨rs, _, H⟩ := brParts_impl hbr h ho
    have hcc : (brParts o).2 < 16 := by cases o <;> simp [brParts]
    have core : ∀ {s' s0' : S} {jt : Nat}, resState (step (full B.s m) o) = some s0' → s0'.mem = m.mem →
        Agree (kdef (defs o) K) c.O s' s0' → base + 4 * jt < 2 ^ 64 →
        (if resJumps (step (full B.s m) o) then t else i + (brParts o).1.length + 1) = jt →
        Reach code base jt m (ARep c (kAfter o K) { B with s := s' }) := fun {s' s0' jt} h0 hm ag hjb hj => by
      refine ((H _ _ _ h0 fun _ _ => rfl).reach hp (by omega) ((List.prefix_append _ _).trans hI)).trans fun m1 hp1 h => ?_
      obtain ⟨V, F, Fr, C⟩ := h (full_rep _ _) hA.flags
      refine (reach_bcond (j := jt) (dec_bcondOff hcc h1 h2) hp1 (prefix_right hI) (by rw [C]; split at hj <;> rename_i hh <;> simp only [hh, if_true] <;> simp <;> omega) hjb).mono fun m' e => ?_
      have A1 := fin ag hm V F Fr
      rw [e]
      exact { A1 with regs := A1.regs, flags := A1.flags, r18 := A1.r18, r28 := A1.r28, fp := A1.fp, geo := A1.geo, low := A1.low, heap := A1.heap, cfg := A1.cfg, stk := A1.stk, slots := A1.slots, save := A1.save, up := A1.up }
    refine ⟨fun s' hs => ?_, fun s' hs => ?_⟩ <;> rw [hs] at hl <;> cases h0 : step (full B.s m) o with
    | next s0' =>
      rw [h0] at hl
      first
      | exact hl.elim
      | (rw [hlen]; exact core (by rw [h0]; rfl) (branch_mem hbr (.inl h0)) hl (by omega) (by rw [h0]; rfl))
    | jump s0' =>
      rw [h0] at hl
      first
      | exact hl.elim
      | exact core (by rw [h0]; rfl) (branch_mem hbr (.inr h0)) hl hbt (by rw [h0]; rfl)
    | gc s0' => rw [h0] at hl; exact hl.elim
    | undef => rw [h0] at hl; exact hl.elim

end A64proof
