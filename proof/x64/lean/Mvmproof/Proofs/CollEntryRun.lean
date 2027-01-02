import Mvmproof.Proofs.CollEntry

/-!
# The collector's entry: the registers are pushed, the flag is taken
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Hosted]

-- to where the four words are taken from the stack
-- `sub rsp, 64`
set_option maxRecDepth 100000 in
theorem enT1079 : ∃ t, Rt.from enT 1079 = some (([0x48, 0x83, 0xec, 0x40], .i (.aluImm .sub 4 64)) :: t) := ⟨_, rfl⟩
-- (the space is no full slice of the lock arena, so none is given a new chunk)
goes_def enA := Cs.goes enT 12 [1079] 0 (Cs.at 0) [false, false, true, true, false, false, true, true, true]
goes_def enA' := Cs.goes enT 12 [1079] 0 (Cs.at 0) [false, false, true, true, true, false, true, true, true]
-- R14 is 0, but R12 is not below the limit that region 0's block has
goes_def enG := Cs.goes enT 12 [1079] 0 (Cs.at 0) [false, false, true, false, false, false, true, false, false, true, true, true]
goes_def enG' := Cs.goes enT 12 [1079] 0 (Cs.at 0) [false, false, true, false, true, false, true, true, false, true, true, true]
-- or it is, but the call is not from a comparison
goes_def enS := Cs.goes enT 12 [1079] 0 (Cs.at 0) [false, false, true, false, false, false, false, false, true, false, false, true, true, true]
goes_def enS' := Cs.goes enT 12 [1079] 0 (Cs.at 0) [false, false, true, false, true, false, false, false, true, true, false, true, true, true]
-- the flag is taken
goes_def enB := Cs.goes enT 15 [1310] 1083 (Cs.at 0) [false, false, false, false, true]
goes_def enB' := Cs.goes enT 15 [1310] 1083 (Cs.at 0) [false, false, true, false, true]

/-- The machine when the collector has been called. -/
def called (m0 : X) : X :=
  { m0 with rip := gcA, reg := upd m0.reg 4 (m0.reg 4 - 8), mem := write64 m0.mem (m0.reg 4 - 8) (UInt64.ofNat (m0.rip + 5)) }

/-- What is in the words that are written, those of `S` having been. -/
def Rcx.vat (C : Rcx) (m0 : X) (S : List Nat) (i : Nat) : UInt64 := if i ∈ S then C.ev m0 i else read64 m0.mem (C.ea i)

section
variable {C : Rcx} {M M' : Nat → UInt8} {V V' : Nat → UInt64} {ρ : Vl} {m0 m : X} {B : Nat} {R : Nat → UInt64} {S S' : List Nat}

theorem Em.eqv {P : Nat → UInt8} (h : Em C P V M) (e : ∀ i, i < 24 → V i = V' i) : Em C P V' M := ⟨h.fr, fun i hi => (h.v i hi).trans (e i hi)⟩

/-- A word that is only read. -/
theorem Em.ld [Oth] (h : Em C m0.mem V M) (E : EntR C m0) (hρ : ρ.m 0 = M) (i : Nat) (h1 : 24 ≤ i) (h2 : i < 41) {e : Ex} (he : e.w ρ = C.ea i) : (Ex.ld (.mem 0) e 8).w ρ = C.r (C.ea i) := by
  show readZ (ρ.m 0) (e.w ρ) 8 = _
  rw [he, readZ_8, hρ]; exact h.rd E.em E.loc h1 h2
theorem Em.ld4 [Oth] (h : Em C m0.mem V M) (E : EntR C m0) (hρ : ρ.m 0 = M) (i : Nat) (h1 : 24 ≤ i) (h2 : i < 41) {e : Ex} (he : e.w ρ = C.ea i) : (Ex.ld (.mem 0) e 4).w ρ = readZ C.M0 (C.ea i) 4 := by
  show readZ (ρ.m 0) (e.w ρ) 4 = _
  rw [he, hρ]; exact h.rd4 E.em E.loc h1 h2
/-- The same, whatever is said of those that are written. -/
theorem Em.ldl {P : Nat → UInt8} (h : Em C P V M) (hl : C.Loc) (h' : Em C P V' C.M0) (hρ : ρ.m 0 = M) (i : Nat) (h1 : 24 ≤ i) (h2 : i < 41) {e : Ex} (he : e.w ρ = C.ea i) : (Ex.ld (.mem 0) e 8).w ρ = C.r (C.ea i) := by
  show readZ (ρ.m 0) (e.w ρ) 8 = _
  rw [he, readZ_8, hρ]; exact h.rd h' hl h1 h2
theorem Em.ldl4 {P : Nat → UInt8} (h : Em C P V M) (hl : C.Loc) (h' : Em C P V' C.M0) (hρ : ρ.m 0 = M) (i : Nat) (h1 : 24 ≤ i) (h2 : i < 41) {e : Ex} (he : e.w ρ = C.ea i) : (Ex.ld (.mem 0) e 4).w ρ = readZ C.M0 (C.ea i) 4 := by
  show readZ (ρ.m 0) (e.w ρ) 4 = _
  rw [he, hρ]; exact h.rd4 h' hl h1 h2
/-- One that is written. -/
theorem Em.ldw {P : Nat → UInt8} (h : Em C P V M) (hρ : ρ.m 0 = M) (i : Nat) (h2 : i < 24) {e : Ex} (he : e.w ρ = C.ea i) : (Ex.ld (.mem 0) e 8).w ρ = V i := by
  show readZ (ρ.m 0) (e.w ρ) 8 = _
  rw [he, readZ_8, hρ]; exact h.v i h2

omit [Hosted] [Gca] in
theorem five (w : UInt64) (k : UInt64) (hk : k.toNat < 2 ^ 40) : ((w <<< (UInt64.ofNat 24 &&& 63)) >>> (UInt64.ofNat 24 &&& 63) = k) = (w.toNat % 2 ^ 40 = k.toNat) := by
  have e : ((w <<< (UInt64.ofNat 24 &&& 63)) >>> (UInt64.ofNat 24 &&& 63)).toNat = w.toNat % 2 ^ 40 := by
    show ((w <<< (24 : UInt64)) >>> (24 : UInt64)).toNat = _
    rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft]
    show (w.toNat <<< 24 % 2 ^ 64) >>> 24 = _
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [← e]
  exact propext ⟨congrArg _, fun h => UInt64.toNat_inj.mp h⟩

theorem l8 {ρ : Vl} {e : Ex} {a : UInt64} (he : e.w ρ = a) (hm : ρ.m 0 = M) : (Ex.ld (.mem 0) e 8).w ρ = read64 M a := by
  show readZ (ρ.m 0) (e.w ρ) 8 = _
  rw [he, hm, readZ_8]

theorem Ent.topb (hf : C.Fin) (ho : C.Ok) : C.bp.toNat + 104 < 2 ^ 64 := by have := (ho.rt _ (hf.fr 12 (by decide))).2.1; omega

theorem al1 {α : Type} {p : α → Prop} {a : α} {l : List α} (h : p a) (h' : ∀ q ∈ l, p q) : ∀ q ∈ a :: l, p q := List.forall_mem_cons.mpr ⟨h, h'⟩

theorem Pt.own [Oth] {A : Nat} {sp : UInt64} {cap pc : Nat} {z : Sgt} (H : Pt A sp cap z pc M R [] m) : Pt A sp cap z pc m.mem R [] m :=
  .mkh Hosted.no (H.riph Hosted.no) ⟨fun _ _ => rfl, H.stk.rsp, trivial, Nat.zero_le _, fun _ _ => rfl⟩ H.reg H.sg

/-! ## To where the four words are taken from the stack -/

abbrev xT (n : UInt64) : Ex := .add (.ld (.mem 0) (.k 0x10000DA8) 8) (.k n)
/-- The words this piece reads, by their numbers; with the gate on, one more. -/
abbrev nmA : Nms := [(.k 0x10000DA8, 24), (xT 77904, 25), (.add .gs (.k 16), 26), (.k 0x10000FC8, 19), (.add (.x 41) (.k 268457512), 17), (.k 0x10000EE0, 18), (.k 0x10000EF0, 27), (.k 0x10000FF8, 28), (.k 0x10000F08, 29), (.k 0x10000040, 36), (.k 0x10000048, 37)]
abbrev nmA' : Nms := nmA ++ [(pcE, 29)]
/-- What it leaves: memory, and the registers on the stack. -/
abbrev enAm : Ex := nest [(18, .k 0x10000EE0, .add (.ld (.mem 0) (.k 0x10000EE0) 8) (.k 1)), (17, .add (.x 41) (.k 268457512), .k 1)]
abbrev enAst : List Ex := [.x 5, .x 13, .x 11, .x 10, .x 2, .x 1, .x 3, .x 9, .x 8, .x 7, .x 6, .x 0]
/-- The five bytes before the way back, as the entry takes them. -/
abbrev siT (e : Ex) : Ex := .shr (.shl (.ld (.mem 0) (.add e (.k 18446744073709551602)) 8) 24) 24
/-- What this piece asks in any case, but of the thread's block. -/
abbrev qsA : List Cn := [.q (.eq (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (xT 77904) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (.k 0x10000FC8) 8) (.k 0)) true,
  .q (.eq (.ld (.mem 0) (.k 0x10000040) 8) (.ld (.mem 0) (.k 0x10000048) 8)) false, .q (.lt (.add (.ld (.mem 0) (.k 0x10000EE0) 8) (.k 1)) (.k 2)) true, .q (.eq (.ld (.mem 0) (.k 0x10000EF0) 8) (.k 0)) true]
abbrev limE : Ex := .ld (.mem 0) (.k 0x10000078) 8

/-- The word with region 0's limit is not on the stack. -/
theorem lim_off (hf : C.Fin) (ho : C.Ok) : Fre C.bp 0x10000078 8 := by
  have t := Ent.topb hf ho
  refine ⟨by decide, ?_⟩
  show (268435576 : Nat) + 8 ≤ _ ∨ _ ≤ (268435576 : Nat)
  refine Classical.byContradiction fun q => ?_
  have K : ∀ y, 268435576 ≤ y → y < 268435584 → C.K y := fun y h1 h2 => by
    have k := (hf.kw 5 (nW_i Hosted.no (by decide))).1 (y - 268435576) (by omega)
    have e := an (a := 268435576) (i := y - 268435576) (by omega)
    rw [show UInt64.ofNat 268435576 = C.wd 5 from rfl] at e
    rwa [e, show 268435576 + (y - 268435576) = y by omega] at k
  obtain ⟨y, h1, h2, h3, h4⟩ : ∃ y, 268435576 ≤ y ∧ y < 268435584 ∧ C.bp.toNat ≤ y ∧ y < C.bp.toNat + 104 := by
    by_cases c : C.bp.toNat ≤ 268435576
    · exact ⟨268435576, by omega, by omega, c, by omega⟩
    · exact ⟨C.bp.toNat, by omega, by omega, Nat.le_refl _, by omega⟩
  have := ((ho.rt _ (hf.fr ((y - C.bp.toNat) / 8) (by omega))).2.2 ((y - C.bp.toNat) % 8) (by omega)).2.2.1
  rw [show C.bp.toNat + 8 * ((y - C.bp.toNat) / 8) + (y - C.bp.toNat) % 8 = y by omega] at this
  exact this (K y h1 h2)

/-- The words that the first part of the entry reads, but for those on the stack. -/
abbrev rdA : List Nat := [17, 18, 19, 24, 25, 26, 27, 28, 29, 36, 37, 38]
/-- What the first part of the entry asks for: there may be other threads that run (`Oth`), but none of those writes the words that are read here, or needs those that are written; and none of them collects.  `C.M0`: memory at the call, but for the words that the entry writes. -/
structure EntA [Oth] (C : Rcx) (m0 : X) : Prop where
  loc : C.Loc
  em : ∃ V, Em C m0.mem V C.M0
  sp : C.sp + 64 = C.bp
  rsp : m0.reg 4 = C.bp + 104
  sg : Sgs m0 = C.z
  rip : m0.rip + 5 < 2 ^ 64
  /-- as in `Ent` -/
  r14 : m0.reg 14 ≠ 0 ∨ read64 m0.mem 0x10000078 ≤ m0.reg 12 ∨ ((kin m0 ≠ szR ∧ kin m0 ≠ szK) ∧ Fre C.bp (bck m0 + 18446744073709551602) 8 ∧ ∀ y, Bw (bck m0 + 18446744073709551602) y → ¬ Oth.D y)
  da : C.r 0x10000DA8 ≠ 0
  tb : C.tb = C.r 0x10000DA8 + 77824
  arm : C.r (C.tb + 80) ≠ 0
  fl : read64 m0.mem 0x10000FC8 = 0
  cnt : read64 m0.mem 0x10000EE0 = 0
  sn : C.r 0x10000EF0 = 0
  /-- its region is region 0, and that is no full slice of the lock arena -/
  gate : readZ C.M0 0x10000FF8 4 = 0 ∨ C.r (C.z.2.1 + 16) = 0
  reg : C.r 0x10000F08 = 0
  lots : C.r 0x10000040 ≠ C.r 0x10000048
  top : C.bp.toNat + 104 < 2 ^ 64
  lim : Fre C.bp 0x10000078 8
  /-- none of the words is others' to write, and its own are none that they read; nor is its stack -/
  lO : ∀ y, Bw 0x10000078 y → ¬ Oth.D y := by exact fun _ _ => id
  rO : ∀ i ∈ rdA, ∀ y, Bw (C.ea i) y → ¬ Oth.D y := by exact fun _ _ _ _ => id
  wO : ∀ i, i = 15 ∨ i = 17 ∨ i = 18 → ∀ y, Bw (C.ea i) y → Oth.Free y := by exact fun _ _ _ _ => ⟨id, id⟩
  fit : 120 ≤ C.sp.toNat
  stk : ∀ y, C.bp.toNat ≤ y + 184 ∧ y < C.bp.toNat + 104 ∨ ¬ Off C.sp 15 y → Oth.Free y := by exact fun _ _ => ⟨id, id⟩

theorem Ent.lots (E : Ent C m0) (hf : C.Fin) (ho : C.Ok) (hA : C.G.At C.M0) : C.r 0x10000040 ≠ C.r 0x10000048 := by
  have t := hA.ts
  unfold rgn at t
  rw [ite_eq_left hf.reg] at t
  intro e
  have q := congrArg UInt64.toNat ((E.lo.symm.trans e).trans t)
  have := hf.big; have := hf.te; have := ho.ok.ft; have := ho.ok.lim; have := ho.wf.lt
  rw [on (by omega), on (by omega)] at q
  omega
/-- With no other that runs, it is so. -/
theorem Ent.toA (E : Ent C m0) (hf : C.Fin) (ho : C.Ok) (hA : C.G.At C.M0) : EntA C m0 where
  loc := E.loc
  em := ⟨_, E.em⟩
  sp := E.sp
  rsp := E.rsp
  sg := E.sg
  rip := E.rip
  r14 := E.r14.imp_right fun h => h.imp_right fun h => ⟨h.1, h.2, fun _ _ => id⟩
  da := E.da
  tb := hf.tb Hosted.no
  arm := E.arm
  fl := E.fl
  cnt := E.cnt
  sn := E.sn
  gate := hA.gate.imp_right fun h => by rw [← ho.gs] at h; exact h
  reg := hf.reg
  lots := E.lots hf ho hA
  top := Ent.topb hf ho
  lim := lim_off hf ho
  fit := ho.fit

section
variable [Oth]
/-- Which of the words are written then. -/
def wrA (i : Nat) : Bool := i == 17 || i == 18
theorem EntA.pushes (E : EntA C m0) (hT : CAt C.code C.base gcA none enT) :
    Rch C.code C.base (fun m' => Em C m0.mem (C.vat m0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18]) m'.mem ∧ ∃ R, R 5 = C.bp ∧ R 12 = m0.reg 12 ∧ Pt gcA C.sp 15 C.z 1083 m'.mem R [] m') (called m0) := by
  have hl := E.loc
  obtain ⟨V0, em⟩ := E.em
  have top := E.top
  have rs : m0.reg 4 - 8 = C.bp + 96 := by rw [E.rsp, UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
  have b96 : (C.bp + 96).toNat = C.bp.toNat + 96 := by rw [UInt64.toNat_add]; show (_ + 96) % 2 ^ 64 = _; omega
  have e12 : C.bp + 96 = C.ea 12 := UInt64.toNat_inj.mp (by rw [b96, ea_fp (by omega), on (by omega)])
  -- the call
  have h0 : Em C m0.mem (C.vat m0 [12]) (called m0).mem := by
    refine (Em.start.wr hl (i := 12) (by omega) (rs.trans e12) _).eqv fun i _ => ?_
    unfold set Rcx.vat; simp only [List.mem_singleton]; split
    · rename_i e; subst e; rfl
    · rfl
  have H : Pt gcA (C.bp + 96) 12 C.z 0 (called m0).mem (called m0).reg [] (called m0) := by
    have := SAt.start (called m0) 12
    rw [show (called m0).reg 4 = C.bp + 96 by show upd m0.reg 4 (m0.reg 4 - 8) 4 = _; rw [upd_eq]; exact rs] at this
    exact .mkh Hosted.no rfl this (fun _ _ _ => rfl) ((Sgs.upd (m := m0) (m' := called m0) rfl fun p hp => upd_ne (show p ≠ 4 by omega) _).trans E.sg)
  have fs : (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)).x 41 = C.z.1 := congrArg Prod.fst H.sg
  have gs : (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)).z.1 = C.z.2.1 := congrArg (·.2.1) H.sg
  have r24 := h0.ldl hl em (ρ := Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) rfl 24 (by omega) (by omega) (e := .k 0x10000DA8) rfl
  have n25 : (xT 77904).w (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) = C.ea 25 := by
    show (Ex.ld _ _ _).w _ + (77904 : UInt64) = C.tb + 80
    rw [r24, E.tb, UInt64.add_assoc]; rfl
  have r25 := h0.ldl hl em rfl 25 (by omega) (by omega) n25
  have r27 := h0.ldl hl em (ρ := Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) rfl 27 (by omega) (by omega) (e := .k 0x10000EF0) rfl
  have r18 := h0.ldw (ρ := Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) rfl 18 (by omega) (e := .k 0x10000EE0) rfl
  have r19 := h0.ldw (ρ := Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) rfl 19 (by omega) (e := .k 0x10000FC8) rfl
  have r18 : (Ex.ld (.mem 0) (.k 0x10000EE0) 8).w (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) = 0 := r18.trans E.cnt
  have r19 : (Ex.ld (.mem 0) (.k 0x10000FC8) 8).w (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) = 0 := r19.trans E.fl
  have n17 : (Ex.add (.x 41) (.k 268457512)).w (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) = C.ea 17 := congrArg (· + (268457512 : UInt64)) fs
  have n26 : (Ex.add .gs (.k 16)).w (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) = C.ea 26 := congrArg (· + (16 : UInt64)) gs
  have a18 : (Ex.add (.ld (.mem 0) (.k 0x10000EE0) 8) (.k 1)).w (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) = 1 := by
    show (Ex.ld _ _ _).w _ + (1 : UInt64) = 1
    rw [r18]; rfl
  have L : ∀ p ∈ nmA, p.2 < 41 ∧ p.1.w (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) = C.ea p.2 :=
    (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, n25⟩ (al1 ⟨by decide, n26⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, n17⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ nofun)))))))))))
  have r28 := h0.ldl4 hl em (ρ := Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) rfl 28 (by omega) (by omega) (e := .k 0x10000FF8) rfl
  have r29 := h0.ldl hl em (ρ := Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) rfl 29 (by omega) (by omega) (e := .k 0x10000F08) rfl
  have r36 := h0.ldl hl em (ρ := Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) rfl 36 (by omega) (by omega) (e := .k 0x10000040) rfl
  have r37 := h0.ldl hl em (ρ := Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) rfl 37 (by omega) (by omega) (e := .k 0x10000048) rfl
  have lots := E.lots
  have O : ∀ p ∈ nmA', p.1.w (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) = C.ea p.2 → ∀ y, Bw (C.ea p.2) y → Ofr (C.bp + 96) 12 y := fun p hp _ y hy => by
    have q : p.2 < 41 ∧ 16 < p.2 ∧ p.2 ∈ rdA := (by decide : ∀ p ∈ (nmA' : Nms), p.2 < 41 ∧ 16 < p.2 ∧ p.2 ∈ rdA) p hp
    refine ⟨?_, E.rO _ q.2.2 y hy⟩
    refine Classical.byContradiction fun c => ?_
    unfold Off at c; rw [b96] at c
    have := (hl.apn q.1 (j := (y - C.bp.toNat) / 8) (by omega) (by omega)).not hy
    unfold Bw at this; rw [ea_fp (by omega), on (by omega)] at this; omega
  have fin : ∀ {s' : Cs} {m1 : X}, Pt gcA (C.bp + 96) 12 C.z 1079 (s'.m.mm (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0))) (fun p => (s'.g p).w (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0))) (s'.st.map (·.w (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)))) m1 →
      s'.m = enAm → s'.st = enAst → s'.g 5 = .add (.x 4) (.k 18446744073709551520) → s'.g 12 = .x 12 →
      Rch C.code C.base (fun m' => Em C m0.mem (C.vat m0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18]) m'.mem ∧ ∃ R, R 5 = C.bp ∧ R 12 = m0.reg 12 ∧ Pt gcA C.sp 15 C.z 1083 m'.mem R [] m') m1 := by
    intro s' m1 H1 a0 a1 a5 a12
    rw [a0, a1] at H1
    -- memory
    have h1 := (h0.nest (ρ := Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) hl rfl [(18, .k 0x10000EE0, .add (.ld (.mem 0) (.k 0x10000EE0) 8) (.k 1)), (17, .add (.x 41) (.k 268457512), .k 1)]
      (List.forall_mem_cons.mpr ⟨⟨by decide, rfl⟩, List.forall_mem_cons.mpr ⟨⟨by decide, n17⟩, nofun⟩⟩)).pushed hl top rfl H1.stk rfl
    have h2 : Em C m0.mem (C.vat m0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18]) m1.mem := h1.eqv fun i hi => by
      split
      · rename_i c
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · rename_i c
        simp only [sets, set]; split
        · rename_i e; subst e; exact congrArg (· + (1 : UInt64)) r18
        split
        · rename_i e; subst e; rfl
        · unfold Rcx.vat; congr 1; simp only [List.mem_cons, List.not_mem_nil, or_false, eq_iff_iff]; omega
    -- `sub rsp, 64`
    obtain ⟨t, ht⟩ := enT1079
    have tl := from_tail (Tail.start hT.rt.ok) ht
    rw [Nat.zero_add] at tl
    refine Rch.atF (H1.riph Hosted.no) (by have := hT.rt.ge; omega) (tl.fetch hT.rt) (tame_of rfl ⟨nofun, nofun, nofun⟩) ⟨_, .aluImm (by decide)⟩ fun m2 h => .done ?_
    have hr : m2.reg = upd m1.reg 4 (m1.reg 4 - 64) := by cases h; rfl
    have hm : m2.mem = m1.mem := by cases h; rfl
    have hi : m2.rip = gcA + 1083 := by cases h; exact Nat.add_assoc gcA 1079 4
    have hs : Sg3 m2 = Sg3 m1 := by cases h; rfl
    have r4 : m1.reg 4 = C.bp := by
      rw [H1.stk.rsp]; show C.bp + 96 - UInt64.ofNat (8 * 12) = _; exact UInt64.add_sub_cancel _ _
    have r (p : Nat) (h : p ≠ 4) : m2.reg p = m1.reg p := by rw [hr]; exact upd_ne h _
    rw [← hm] at h2
    refine ⟨h2, m2.reg, ?_, ?_, .mkh Hosted.no hi ⟨fun _ _ => rfl, ?_, trivial, Nat.zero_le _, fun _ _ => rfl⟩ (fun _ _ _ => rfl) ((Sgs.upd hs fun p hp => r p (by omega)).trans H1.sg)⟩
    · have q := H1.reg 5 (by decide) (by decide)
      rw [a5] at q
      have q : m2.reg 5 = (C.bp + 96) + 18446744073709551520 := (r 5 (by decide)).trans q
      rw [q, UInt64.add_assoc]; exact UInt64.add_zero _
    · have q := H1.reg 12 (by decide) (by decide)
      rw [a12] at q
      exact (r 12 (by decide)).trans q
    · show m2.reg 4 = C.sp - 0
      rw [hr, upd_eq, r4, ← E.sp, UInt64.add_sub_cancel, UInt64.sub_zero]
  -- the words asked of when R14 is 0
  have cm : (called m0).mem = write64 m0.mem (C.bp + 96) (UInt64.ofNat (m0.rip + 5)) := by show write64 _ (m0.reg 4 - 8) _ = _; rw [rs]
  have out {a : UInt64} (h : Fre C.bp a 8) : read64 (called m0).mem a = read64 m0.mem a := by
    rw [cm]; exact rd_apart (by omega) h.1 (by have := h.2; unfold Ap; omega)
  have offF {a : UInt64} (h : Fre C.bp a 8) (hO : ∀ y, Bw a y → ¬ Oth.D y) : ∀ i : Nat, i < 8 → Ofr (C.bp + 96) 12 (a + i.toUInt64).toNat := fun i hi => by
    have b := Bw.of h.1 hi; have := h.2; refine ⟨?_, hO _ b⟩; unfold Bw at b; unfold Off; omega
  have LF := E.lim
  have rl : limE.w (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) = read64 m0.mem 0x10000078 := (l8 rfl rfl).trans (out LF)
  have ol : (Cn.off (.k 0x10000078) 8).holds (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) (C.bp + 96) 12 := offF LF E.lO
  have o0 : (Cn.off (.x 4) 8).holds (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) (C.bp + 96) 12 := fun i hi => by
    have := Bw.of (a := C.bp + 96) (by omega) hi
    unfold Bw at this
    refine ⟨?_, (E.stk ((C.bp + 96) + i.toUInt64).toNat (.inl ⟨?_, by omega⟩)).1⟩
    · show Off _ _ ((C.bp + 96) + i.toUInt64).toNat
      unfold Off; omega
    · omega
  have ra : (Ex.ld (.mem 0) (.x 4) 8).w (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) = bck m0 := (l8 (a := C.bp + 96) rfl rfl).trans (by rw [cm]; exact read64_write64 _ _ _)
  have rs1 : (Ex.add (.ld (.mem 0) (.x 4) 8) (.k 18446744073709551602)).w (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) = bck m0 + 18446744073709551602 := congrArg (· + (18446744073709551602 : UInt64)) ra
  have r12 : (Ex.x 12).w (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) = m0.reg 12 := rfl
  have r14 : (Ex.x 14).w (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) = m0.reg 14 := rfl
  have QA : ∀ c ∈ qsA, c.holds (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) (C.bp + 96) 12 :=
    al_mem (q_eq r24 rfl false (f1 E.da)) (al_mem (q_eq r25 rfl false (f1 E.arm)) (al_mem (q_eq r19 rfl true (t1 rfl)) (al_mem (q_eq r36 r37 false (f1 lots)) (al_mem (q_lt a18 (v := 2) rfl true (t1 (by decide))) (al_mem (q_eq r27 rfl true (t1 E.sn)) nofun)))))
  have F : Fit (C.bp + 96) 12 := ⟨by show 8 * 12 ≤ _; omega, fun y hy => by
    unfold Off at hy; rw [b96] at hy
    exact E.stk y (.inl ⟨by omega, by omega⟩)⟩
  have hl3 : ∀ l : Nms, (∀ p ∈ l, ∀ y, Bw (C.ea p.2) y → Ofr (C.bp + 96) 12 y) → ∀ p ∈ l, wrA p.2 = true → ∀ y, Bw (C.ea p.2) y → Ofw (C.bp + 96) 12 y := fun l h p hp hw y hy =>
    ⟨(h p hp y hy).1, E.wO _ (.inr ((Bool.or_eq_true_iff.mp hw).imp beq_iff_eq.mp beq_iff_eq.mp)) y hy⟩
  -- it goes one of three ways, whatever `Q` says of the thread's block
  have way : ∀ (Q : List Cn) (l : Nms) {s1 s2 s3 : Cs} {c1 c2 c3 : List Cn} {o1 o2 o3 : List Bool}, (∀ c ∈ Q, c.holds (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) (C.bp + 96) 12) →
      (∀ p ∈ l, p.2 < 41 ∧ p.1.w (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) = C.ea p.2) → (∀ p ∈ l, ∀ y, Bw (C.ea p.2) y → Ofr (C.bp + 96) 12 y) →
      Goes none enT 12 [1079] 0 (Cs.at 0) o1 (1079, s1, c1) → Goes none enT 12 [1079] 0 (Cs.at 0) o2 (1079, s2, c2) → Goes none enT 12 [1079] 0 (Cs.at 0) o3 (1079, s3, c3) →
      c1.all (fun c => Cn.ez l wrA c || (.q (.eq (.x 14) (.k 0)) false :: (Q ++ qsA)).contains c) = true →
      c2.all (fun c => Cn.ez l wrA c || (.q (.eq (.x 14) (.k 0)) true :: .off (.k 0x10000078) 8 :: .q (.lt (.x 12) limE) false :: (Q ++ qsA)).contains c) = true →
      c3.all (fun c => Cn.ez l wrA c || (.q (.eq (.x 14) (.k 0)) true :: .off (.k 0x10000078) 8 :: .q (.lt (.x 12) limE) true :: .off (.x 4) 8 :: .off (.add (.ld (.mem 0) (.x 4) 8) (.k 18446744073709551602)) 8 ::
        .q (.eq (siT (.ld (.mem 0) (.x 4) 8)) (.k 601563085133)) false :: .q (.eq (siT (.ld (.mem 0) (.x 4) 8)) (.k 601562822988)) false :: (Q ++ qsA)).contains c) = true →
      (∀ s ∈ [s1, s2, s3], s.m = enAm ∧ s.st = enAst ∧ s.g 5 = .add (.x 4) (.k 18446744073709551520) ∧ s.g 12 = .x 12) →
      Rch C.code C.base (fun m' => Em C m0.mem (C.vat m0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18]) m'.mem ∧ ∃ R, R 5 = C.bp ∧ R 12 = m0.reg 12 ∧ Pt gcA C.sp 15 C.z 1083 m'.mem R [] m') (called m0) := by
    intro Q l s1 s2 s3 c1 c2 c3 o1 o2 o3 hQ hl1 hl2 g1 g2 g3 k1 k2 k3 hs
    have QQ : ∀ c ∈ Q ++ qsA, c.holds (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) (C.bp + 96) 12 := fun c h => (List.mem_append.mp h).elim (hQ c) (QA c)
    by_cases z : m0.reg 14 = 0
    · have q14 := q_eq (sp := C.bp + 96) (cap := 12) r14 (Ex.w_k 0) true (t1 z)
      by_cases c : m0.reg 12 < read64 m0.mem 0x10000078
      · obtain ⟨⟨n1, n2⟩, fk, fo⟩ := (E.r14.resolve_left (fun q => q z)).resolve_left (UInt64.not_le.mpr c)
        have si : (siT (.ld (.mem 0) (.x 4) 8)).w (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) = (read64 m0.mem (bck m0 + 18446744073709551602) <<< (UInt64.ofNat 24 &&& 63)) >>> (UInt64.ofNat 24 &&& 63) :=
          congrArg (fun w : UInt64 => (w <<< (UInt64.ofNat 24 &&& 63)) >>> (UInt64.ofNat 24 &&& 63)) ((l8 rs1 rfl).trans (out fk))
        have H4 := hs s3 (by simp)
        exact (seg g3 hT F rfl H (cs_okO hl l wrA _ k3 hl1 hl2 (hl3 l hl2) (al_mem q14 (al_mem ol (al_mem (q_lt r12 rl true (t1 c)) (al_mem o0 (al_mem (fun i hi => by rw [rs1]; exact offF fk fo i hi)
          (al_mem (q_eq si (Ex.w_k _) false (f1 fun h => n2 ((five _ 601563085133 (by decide)).mp h))) (al_mem (q_eq si (Ex.w_k _) false (f1 fun h => n1 ((five _ 601562822988 (by decide)).mp h))) QQ))))))))).trans
          fun m1 H1 => fin H1 H4.1 H4.2.1 H4.2.2.1 H4.2.2.2
      · have H4 := hs s2 (by simp)
        exact (seg g2 hT F rfl H (cs_okO hl l wrA _ k2 hl1 hl2 (hl3 l hl2) (al_mem q14 (al_mem ol (al_mem (q_lt r12 rl false (f1 c)) QQ))))).trans fun m1 H1 => fin H1 H4.1 H4.2.1 H4.2.2.1 H4.2.2.2
    · have H4 := hs s1 (by simp)
      exact (seg g1 hT F rfl H (cs_okO hl l wrA _ k1 hl1 hl2 (hl3 l hl2) (al_mem (q_eq r14 (Ex.w_k 0) false (f1 z)) QQ))).trans fun m1 H1 => fin H1 H4.1 H4.2.1 H4.2.2.1 H4.2.2.2
  by_cases g : readZ C.M0 0x10000FF8 4 = 0
  · exact way [.q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) true, .q (.eq (.ld (.mem 0) (.k 0x10000F08) 8) (.k 0)) true] nmA (al_mem (q_eq r28 rfl true (t1 g)) (al_mem (q_eq r29 rfl true (t1 E.reg)) nofun))
      L (fun p hp => O p (List.mem_append_left _ hp) (L p hp).2) enA enG enS (by decide +kernel) (by decide +kernel) (by decide +kernel) (al1 ⟨rfl, rfl, rfl, rfl⟩ (al1 ⟨rfl, rfl, rfl, rfl⟩ (al1 ⟨rfl, rfl, rfl, rfl⟩ nofun)))
  · have r26 := h0.ldl hl em rfl 26 (by omega) (by omega) n26
    have g' : pcE.w (Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) = C.ea 29 := pcE_w (r26.trans (E.gate.resolve_left g))
    have r29' := h0.ldl hl em (ρ := Vl.at gcA (C.bp + 96) (called m0).mem (called m0).reg [] (called m0)) rfl 29 (by omega) (by omega) (e := pcE) g'
    exact way [.q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) false, .q (.eq (.ld (.mem 0) pcE 8) (.k 0)) true] ((pcE, 29) :: nmA) (al_mem (q_eq r28 rfl false (f1 g)) (al_mem (q_eq r29' rfl true (t1 E.reg)) nofun))
      (al1 ⟨by decide, g'⟩ L) (al1 (O _ (List.mem_append_right _ (.head _)) g') fun p hp => O p (List.mem_append_left _ hp) (L p hp).2) enA' enG' enS' (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (al1 ⟨rfl, rfl, rfl, rfl⟩ (al1 ⟨rfl, rfl, rfl, rfl⟩ (al1 ⟨rfl, rfl, rfl, rfl⟩ nofun)))
end
theorem Ent.pushes (E : Ent C m0) (hf : C.Fin) (ho : C.Ok) (hA : C.G.At C.M0) (hT : CAt C.code C.base gcA none enT) :
    Reaches C.code C.base (fun m' => Em C m0.mem (C.vat m0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18]) m'.mem ∧ ∃ R, R 5 = C.bp ∧ R 12 = m0.reg 12 ∧ Pt gcA C.sp 15 C.z 1083 m'.mem R [] m') (called m0) :=
  ((E.toA hf ho hA).pushes hT).reaches

/-! ## The flag is taken -/

abbrev bE (n : UInt64) : Ex := .add (.x 5) (.k n)
/-- The words this piece reads and writes, by their numbers; and what it writes, the last first. -/
abbrev nmB : Nms := [(bE 18446744073709551592, 15), (.k 0x10000DA8, 24), (xT 77904, 25), (.k 0x10000FF8, 28), (.k 0x10000F08, 29), (bE 18446744073709551608, 13), (.add .gs (.k 16), 26), (bE 18446744073709551600, 14), (bE 18446744073709551568, 16), (.k 0x10000FC8, 19)]
abbrev wrB : List (Nat × Ex × Ex) := [(15, bE 18446744073709551592, .k 1), (19, .k 0x10000FC8, .add (.ld (.mem 0) (.add .gs (.k 16)) 8) (.k 2)),
      (16, bE 18446744073709551568, .add (.add (.shl (.ld (.mem 0) (.add .gs (.k 16)) 8) 6) (xT 77824)) (.k 256)), (14, bE 18446744073709551600, .add (.ld (.mem 0) (.add .gs (.k 16)) 8) (.k 2)),
      (13, bE 18446744073709551608, xT 77824), (15, bE 18446744073709551592, .k 0)]

section
variable [Oth]
-- to where the flag is to be taken (0x4b6)
goes_def enP := Cs.goes enT 15 [1206] 1083 (Cs.at 0) [false, false, false, false]
goes_def enP' := Cs.goes enT 15 [1206] 1083 (Cs.at 0) [false, false, true, false]
abbrev nmP : Nms := [(bE 18446744073709551592, 15), (.k 0x10000DA8, 24), (xT 77904, 25), (.k 0x10000FF8, 28), (.k 0x10000F08, 29)]
def wrP (i : Nat) : Bool := i == 15
/-- Its frame, but for what the taking of the flag writes: that the flag has not been taken is there. -/
def Rcx.va (C : Rcx) (m0 : X) (i : Nat) : UInt64 := if i = 15 then 0 else C.vat m0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18] i
/-- **On to where the flag is to be taken**, with RAX the thread table. -/
theorem EntA.upto (E : EntA C m0) (hT : CAt C.code C.base gcA none enT) (h1 : Em C m0.mem (C.vat m0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18]) m.mem)
    (h5 : R 5 = C.bp) (h12 : R 12 = m0.reg 12) (H : Pt gcA C.sp 15 C.z 1083 m.mem R [] m) :
    Rch C.code C.base (fun m' => Em C m0.mem (C.va m0) m'.mem ∧ ∃ R, R 5 = C.bp ∧ R 12 = m0.reg 12 ∧ R 0 = C.tb ∧ Pt gcA C.sp 15 C.z 1206 m'.mem R [] m') m := by
  have hl := E.loc
  obtain ⟨V0, em⟩ := E.em
  have gs : (Vl.at gcA C.sp m.mem R [] m).z.1 = C.z.2.1 := congrArg (·.2.1) H.sg
  have b (n : UInt64) : (bE n).w (Vl.at gcA C.sp m.mem R [] m) = C.bp + n := congrArg (· + n) h5
  have r24 := h1.ldl hl em (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 24 (by omega) (by omega) (e := .k 0x10000DA8) rfl
  have n25 : (xT 77904).w (Vl.at gcA C.sp m.mem R [] m) = C.ea 25 := by
    show (Ex.ld _ _ _).w _ + (77904 : UInt64) = C.tb + 80
    rw [r24, E.tb, UInt64.add_assoc]; rfl
  have r25 := h1.ldl hl em rfl 25 (by omega) (by omega) n25
  have r28 := h1.ldl4 hl em (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 28 (by omega) (by omega) (e := .k 0x10000FF8) rfl
  have r29 := h1.ldl hl em (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 29 (by omega) (by omega) (e := .k 0x10000F08) rfl
  have n26 : (Ex.add .gs (.k 16)).w (Vl.at gcA C.sp m.mem R [] m) = C.ea 26 := congrArg (· + (16 : UInt64)) gs
  have r26 := h1.ldl hl em rfl 26 (by omega) (by omega) n26
  have tb : (xT 77824).w (Vl.at gcA C.sp m.mem R [] m) = C.tb := by
    show (Ex.ld _ _ _).w _ + (77824 : UInt64) = C.tb
    rw [r24, E.tb]; rfl
  have L : ∀ p ∈ nmP, p.2 < 41 ∧ p.1.w (Vl.at gcA C.sp m.mem R [] m) = C.ea p.2 :=
    al1 ⟨by decide, b _⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, n25⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ nofun))))
  have F : Fit C.sp 15 := ⟨E.fit, fun y hy => E.stk y (.inr hy)⟩
  have w15 : ∀ y, Bw (C.ea 15) y → Ofw C.sp 15 y := fun y hy => ⟨hl.off (by decide) hy, E.wO _ (.inl rfl) y hy⟩
  have O : ∀ p ∈ (nmP ++ [(pcE, 29), (.add .gs (.k 16), 26)] : Nms), ∀ y, Bw (C.ea p.2) y → Ofr C.sp 15 y := fun p hp y hy => by
    have q : p.2 < 41 ∧ (p.2 = 15 ∨ p.2 ∈ rdA) := (by decide : ∀ p ∈ (nmP ++ [(pcE, 29), (.add .gs (.k 16), 26)] : Nms), p.2 < 41 ∧ (p.2 = 15 ∨ p.2 ∈ rdA)) p hp
    rcases q with ⟨q1, q | q⟩
    · rw [q] at hy; exact (w15 y hy).r
    · exact ⟨hl.off q1 hy, E.rO _ q y hy⟩
  have W : ∀ {l : Nms}, ∀ p ∈ l, wrP p.2 = true → ∀ y, Bw (C.ea p.2) y → Ofw C.sp 15 y := fun p _ hw y hy => by rw [beq_iff_eq.mp hw] at hy; exact w15 y hy
  have h2 := h1.wr hl (i := 15) (by omega) (b 18446744073709551592) 0
  have q0 := q_eq (sp := C.sp) (cap := 15) (b := .k 0) r24 rfl false (f1 E.da)
  have q1 := q_eq (sp := C.sp) (cap := 15) (b := .k 0) r25 rfl false (f1 E.arm)
  have fin : ∀ {s' : Cs} {m1 : X}, Pt gcA C.sp 15 C.z 1206 (s'.m.mm (Vl.at gcA C.sp m.mem R [] m)) (fun p => (s'.g p).w (Vl.at gcA C.sp m.mem R [] m)) (s'.st.map (·.w (Vl.at gcA C.sp m.mem R [] m))) m1 → s'.m = nest [(15, bE 18446744073709551592, .k 0)] → s'.st = [] →
      s'.g 5 = .x 5 → s'.g 12 = .x 12 → s'.g 0 = xT 77824 →
      Em C m0.mem (C.va m0) m1.mem ∧ ∃ R, R 5 = C.bp ∧ R 12 = m0.reg 12 ∧ R 0 = C.tb ∧ Pt gcA C.sp 15 C.z 1206 m1.mem R [] m1 := by
    intro s' m1 H1 a0 a1 a5 a12 a7
    rw [a0, a1] at H1
    refine ⟨(h2.mch hl H1.stk).eqv fun i hi => rfl, _, ?_, ?_, ?_, H1.own⟩
    · show (s'.g _).w _ = _; rw [a5]; exact h5
    · show (s'.g _).w _ = _; rw [a12]; exact h12
    · show (s'.g _).w _ = _; rw [a7]; exact tb
  by_cases g : readZ C.M0 0x10000FF8 4 = 0
  · exact (seg enP hT F rfl H (cs_okO hl nmP wrP
      [.q (.eq (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (xT 77904) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) true, .q (.eq (.ld (.mem 0) (.k 0x10000F08) 8) (.k 0)) true]
      (by decide +kernel) L (fun p hp => O p (List.mem_append_left _ hp)) W (al_mem q0 (al_mem q1 (al_mem (q_eq r28 rfl true (t1 g)) (al_mem (q_eq r29 rfl true (t1 E.reg)) nofun)))))).mono fun m1 H1 => fin H1 rfl rfl rfl rfl rfl
  · have g' : pcE.w (Vl.at gcA C.sp m.mem R [] m) = C.ea 29 := pcE_w (r26.trans (E.gate.resolve_left g))
    have r29' := h1.ldl hl em (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 29 (by omega) (by omega) (e := pcE) g'
    exact (seg enP' hT F rfl H (cs_okO hl (nmP ++ [(pcE, 29), (.add .gs (.k 16), 26)]) wrP
      [.q (.eq (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (xT 77904) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) false, .q (.eq (.ld (.mem 0) pcE 8) (.k 0)) true]
      (by decide +kernel) (List.forall_mem_append.mpr ⟨L, al1 ⟨by decide, g'⟩ (al1 ⟨by decide, n26⟩ nofun)⟩) O W (al_mem q0 (al_mem q1 (al_mem (q_eq r28 rfl false (f1 g)) (al_mem (q_eq r29' rfl true (t1 E.reg)) nofun)))))).mono fun m1 H1 => fin H1 rfl rfl rfl rfl rfl
end

theorem Ent.flag (E : Ent C m0) (hf : C.Fin) (ho : C.Ok) (hA : C.G.At C.M0) (hT : CAt C.code C.base gcA none enT) (h1 : Em C m0.mem (C.vat m0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18]) m.mem)
    (h5 : R 5 = C.bp) (h12 : R 12 = m0.reg 12) (H : Pt gcA C.sp 15 C.z 1083 m.mem R [] m) :
    Reaches C.code C.base (fun m' => Em C m0.mem (C.vat m0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]) m'.mem ∧ ∃ R, R 5 = C.bp ∧ R 12 = m0.reg 12 ∧ R 7 = 0 ∧ Pt gcA C.sp 15 C.z 1310 m'.mem R [] m') m := by
  have hl := E.loc
  have gs : (Vl.at gcA C.sp m.mem R [] m).z.1 = C.z.2.1 := congrArg (·.2.1) H.sg
  have b (n : UInt64) : (bE n).w (Vl.at gcA C.sp m.mem R [] m) = C.bp + n := congrArg (· + n) h5
  have r24 := h1.ld E.toEntR (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 24 (by omega) (by omega) (e := .k 0x10000DA8) rfl
  have n25 : (xT 77904).w (Vl.at gcA C.sp m.mem R [] m) = C.ea 25 := by
    show (Ex.ld _ _ _).w _ + (77904 : UInt64) = C.tb + 80
    rw [r24, hf.tb Hosted.no, UInt64.add_assoc]; rfl
  have r25 := h1.ld E.toEntR rfl 25 (by omega) (by omega) n25
  have r28 := h1.ld4 E.toEntR (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 28 (by omega) (by omega) (e := .k 0x10000FF8) rfl
  have r29 := h1.ld E.toEntR (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 29 (by omega) (by omega) (e := .k 0x10000F08) rfl
  have n26 : (Ex.add .gs (.k 16)).w (Vl.at gcA C.sp m.mem R [] m) = C.ea 26 := congrArg (· + (16 : UInt64)) gs
  have r26 := h1.ld E.toEntR rfl 26 (by omega) (by omega) n26
  have r19 : (Ex.ld (.mem 0) (.k 0x10000FC8) 8).w (Vl.at gcA C.sp m.mem R [] m) = 0 := (h1.ldw (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 19 (by omega) (e := .k 0x10000FC8) rfl).trans E.fl
  have tb : (xT 77824).w (Vl.at gcA C.sp m.mem R [] m) = C.tb := by
    show (Ex.ld _ _ _).w _ + (77824 : UInt64) = C.tb
    rw [r24, hf.tb Hosted.no]; rfl
  have me : (Ex.add (.ld (.mem 0) (.add .gs (.k 16)) 8) (.k 2)).w (Vl.at gcA C.sp m.mem R [] m) = C.me + 2 := congrArg (· + (2 : UInt64)) r26
  have sl : (Ex.add (.add (.shl (.ld (.mem 0) (.add .gs (.k 16)) 8) 6) (xT 77824)) (.k 256)).w (Vl.at gcA C.sp m.mem R [] m) = C.me <<< 6 + C.tb + 256 := by
    rw [Ex.w_add, Ex.w_add, Ex.w_shl, tb, r26]; rfl
  have L : ∀ p ∈ nmB, p.2 < 41 ∧ p.1.w (Vl.at gcA C.sp m.mem R [] m) = C.ea p.2 :=
    al1 ⟨by decide, b _⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, n25⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, b _⟩ (al1 ⟨by decide, n26⟩ (al1 ⟨by decide, b _⟩ (al1 ⟨by decide, b _⟩ (al1 ⟨by decide, rfl⟩ nofun)))))))))
  have hc : 8 * 15 ≤ C.sp.toNat := by have := ho.fit; omega
  have h2 := h1.nest (ρ := Vl.at gcA C.sp m.mem R [] m) hl rfl wrB
    (al1 ⟨by decide, b _⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, b _⟩ (al1 ⟨by decide, b _⟩ (al1 ⟨by decide, b _⟩ (al1 ⟨by decide, b _⟩ nofun))))))
  have fin : ∀ {s' : Cs} {m1 : X}, Pt gcA C.sp 15 C.z 1310 (s'.m.mm (Vl.at gcA C.sp m.mem R [] m)) (fun p => (s'.g p).w (Vl.at gcA C.sp m.mem R [] m)) (s'.st.map (·.w (Vl.at gcA C.sp m.mem R [] m))) m1 → s'.m = nest wrB → s'.st = [] →
      s'.g 5 = .x 5 → s'.g 12 = .x 12 → s'.g 7 = .k 0 →
      Em C m0.mem (C.vat m0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]) m1.mem ∧ ∃ R, R 5 = C.bp ∧ R 12 = m0.reg 12 ∧ R 7 = 0 ∧ Pt gcA C.sp 15 C.z 1310 m1.mem R [] m1 := by
    intro s' m1 H1 a0 a1 a5 a12 a7
    rw [a0, a1] at H1
    refine ⟨(h2.mch hl H1.stk).eqv fun i hi => ?_, _, ?_, ?_, ?_, H1.own⟩
    · simp only [sets, set]; split
      · rename_i e; subst e; rfl
      split
      · rename_i e; subst e; exact me
      split
      · rename_i e; subst e; exact sl
      split
      · rename_i e; subst e; exact me
      split
      · rename_i e; subst e; exact tb
      · unfold Rcx.vat; congr 1; simp only [List.mem_cons, List.not_mem_nil, or_false, eq_iff_iff]; omega
    · show (s'.g _).w _ = _; rw [a5]; exact h5
    · show (s'.g _).w _ = _; rw [a12]; exact h12
    · show (s'.g _).w _ = _; rw [a7]; rfl
  have q0 := q_eq (sp := C.sp) (cap := 15) (b := .k 0) r24 rfl false (f1 E.da)
  have q1 := q_eq (sp := C.sp) (cap := 15) (b := .k 0) r25 rfl false (f1 E.arm)
  have q3 := q_eq (sp := C.sp) (cap := 15) (a := .k 0) rfl r19 true (t1 rfl)
  have O := fun p (hp : p ∈ nmB) y hy => hl.off (L p hp).1 (y := y) hy
  by_cases g : readZ C.M0 0x10000FF8 4 = 0
  · exact (seg enB hT (.mk hc) rfl H (cs_ok hl nmB
      [.q (.eq (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (xT 77904) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) true, .q (.eq (.ld (.mem 0) (.k 0x10000F08) 8) (.k 0)) true,
        .q (.eq (.k 0) (.ld (.mem 0) (.k 0x10000FC8) 8)) true]
      (by decide +kernel) L O (al_mem q0 (al_mem q1 (al_mem (q_eq r28 rfl true (t1 g)) (al_mem (q_eq r29 rfl true (t1 hf.reg)) (al_mem q3 nofun))))))).reaches.mono fun m1 H1 => fin H1 rfl rfl rfl rfl rfl
  · have g' : pcE.w (Vl.at gcA C.sp m.mem R [] m) = C.ea 29 := pcE_w (r26.trans (by have := hA.gate.resolve_left g; rw [← ho.gs] at this; exact this))
    have r29' := h1.ld E.toEntR (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 29 (by omega) (by omega) (e := pcE) g'
    exact (seg enB' hT (.mk hc) rfl H (cs_ok hl ((pcE, 29) :: nmB)
      [.q (.eq (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (xT 77904) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) false, .q (.eq (.ld (.mem 0) pcE 8) (.k 0)) true,
        .q (.eq (.k 0) (.ld (.mem 0) (.k 0x10000FC8) 8)) true]
      (by decide +kernel) (al1 ⟨by decide, g'⟩ L) (al1 (fun y hy => hl.off (i := 29) (by decide) hy) O) (al_mem q0 (al_mem q1 (al_mem (q_eq r28 rfl false (f1 g)) (al_mem (q_eq r29' rfl true (t1 hf.reg)) (al_mem q3 nofun))))))).reaches.mono fun m1 H1 => fin H1 rfl rfl rfl rfl rfl
end
end Mvmproof.Gcp
