import Mvmproof.Raise
import Mvmproof.Proofs.CollSwapSt
import Mvmproof.Proofs.CollFull

/-!
# When only the budget is in the way

A check that finds no room calls the collector and asks again.  If there is still no room it calls the routine of `Raise.lean`, with the place where the free pointer would be in RAX.  The limit in R14 may be below the
end of the space, where the budget has put it (`Rcx.lm`).  `raise_ok`: below the end of the space (`gEnd`, what is kept for the collector left out) the routine moves the limit up, past what is asked for, and
returns with everything else as it was; otherwise it writes a message and ends the process.
-/
namespace Mvmproof.Gcp
open Mvmproof

goes_def ra0 := Cs.goes raT 3 [69] 0 (Cs.at 1) [false, true]
goes_def ra1 := Cs.goes raT 3 [69] 0 (Cs.at 1) [false, false]
goes_def ra2 := Cs.goes raT 3 [69] 0 (Cs.at 1) [true, true]
goes_def ra3 := Cs.goes raT 3 [69] 0 (Cs.at 1) [true, false]
goes_def rb0 := Cs.goes raT 3 [145, 146] 69 (Cs.at 3) [true, true]
goes_def rb1 := Cs.goes raT 3 [145, 146] 69 (Cs.at 3) [true, false, true]
goes_def rb2 := Cs.goes raT 3 [145, 146] 69 (Cs.at 3) [true, false, false]
goes_def rb3 := Cs.goes raT 3 [145, 146] 69 (Cs.at 3) [false, true]
goes_def rb4 := Cs.goes raT 3 [145, 146] 69 (Cs.at 3) [false, false, true]
goes_def rb5 := Cs.goes raT 3 [145, 146] 69 (Cs.at 3) [false, false, false]
goes_def rc0 := Cs.goes raT 3 [] 146 (Cs.at 3) []
goes_def rc1 := Cs.goes raT 0 [] 277 (Cs.at 0) []

/-- The word with the address of the thread's region: there is one for each CPU if the gate, the word at 0x10000FF8, is not 0. -/
def rgP (M : Nat → UInt8) (gs : UInt64) : UInt64 := if readZ M 0x10000FF8 4 = 0 then 0x10000F08 else read64 M (gs + 16) <<< 2 + 0x10000F08
/-- The thread's region: its block; 0 stands for the first one. -/
def rgB (M : Nat → UInt8) (gs : UInt64) : UInt64 := if read64 M (rgP M gs) = 0 then 0x10000040 else read64 M (rgP M gs)
/-- Where a space of `n` bytes from `f` up ends for the program: below what is kept for the collector. -/
def gEnd (f n : Nat) : Nat := f + n - rsv n
theorem Rcx.gEnd (C : Rcx) : Gcp.gEnd C.G.ts (C.G.hi - C.G.lo) = C.lim := rfl

/-- "Modus: heap exhausted -- an allocation does not fit after a full collection (raise --dynamic-space-size)", a line of its own. -/
def fitMsg : List UInt8 := (raB.drop 153).take 106
theorem fitMsg_ : fitMsg = "\nModus: heap exhausted -- an allocation does not fit after a full collection (raise --dynamic-space-size)\n".toList.map fun c => c.toNat.toUInt8 := by decide +kernel
/-- The machine is at the system call that writes that to the standard error output, and goes on to the one that ends the process with the code 137, whatever the kernel answers and whatever is in memory then. -/
structure Unfit [Gca] (code : List UInt8) (base : Nat) (m : X) : Prop where
  at_ : SysAt code base m 2
  nr : m.reg 0 = 1
  fd : m.reg 7 = 2
  len : m.reg 2 = 106
  txt : base ≤ (m.reg 6).toNat ∧ (code.drop ((m.reg 6).toNat - base)).take 106 = fitMsg
  next : ∀ g a r11 zf sf cf of, Reaches code base (Exits code base) ({ m with mem := g }.back 2 a r11 zf sf cf of)

theorem Unfit.lay [Gca] [Oth] {code : List UInt8} {base : Nat} {m : X} {g : Nat → UInt8} (h : Unfit code base m) : Unfit code base (m.lay g) := ⟨h.at_, h.nr, h.fd, h.len, h.txt, h.next⟩

variable [Gca] [Oth]

/-- What the routine asks of memory: its three words of stack are apart from the words it reads, and the region is `n` bytes from `f` up. -/
structure Rgd (M : Nat → UInt8) (sp gs : UInt64) (f n : Nat) : Prop where
  fit : Fit sp 3
  gate : ∀ i : Nat, i < 4 → Ofr sp 3 (0x10000FF8 + i.toUInt64).toNat
  gsw : readZ M 0x10000FF8 4 ≠ 0 → ∀ i : Nat, i < 8 → Ofr sp 3 (gs + 16 + i.toUInt64).toNat
  ptr : ∀ i : Nat, i < 8 → Ofr sp 3 (rgP M gs + i.toUInt64).toNat
  blk : ∀ o : UInt64, o = 0 ∨ o = 16 → ∀ i : Nat, i < 8 → Ofr sp 3 (rgB M gs + o + i.toUInt64).toNat
  from_ : read64 M (rgB M gs) = UInt64.ofNat f
  size : read64 M (rgB M gs + 16) = UInt64.ofNat n
  lt : f + n < 2 ^ 63

section
variable {code : List UInt8} {base B : Nat} {sp : UInt64} {z : Sgt} {M : Nat → UInt8} {R : Nat → UInt64} {m : X} {ret : UInt64} {f n : Nat}

/-- The region's block is in RCX. -/
theorem raise_rgn (hT : CAt code base B none raT) (h : Rgd M sp z.2.1 f n) (H : Pt B sp 3 z 0 M R [ret] m) :
    Rch code base (Pt B sp 3 z 69 M (upd R 1 (rgB M z.2.1)) [R 2, R 1, ret]) m := by
  have gs : m.gs = z.2.1 := congrArg (fun z : Sgt => z.2.1) H.sg
  have fin : ∀ {or s' cs}, Goes none raT 3 [69] 0 (Cs.at 1) or (69, s', cs) → s'.m = .mem 0 → s'.st = [.x 2, .x 1, .x 60] → (∀ p, p < 16 → p ≠ 1 → s'.g p = .x p) →
      (s'.g 1).w (Vl.at B sp M R [ret] m) = rgB M z.2.1 → (∀ c ∈ cs, c.holds (Vl.at B sp M R [ret] m) sp 3) → Rch code base (Pt B sp 3 z 69 M (upd R 1 (rgB M z.2.1)) [R 2, R 1, ret]) m := by
    intro or s' cs g e1 e2 e3 e4 hc
    refine (seg g hT h.fit rfl H hc).mono fun m' H' => .mkh hT.hb (H'.riph hT.hb) ?_ (fun p h1 h2 => ?_) H'.sg
    · have := H'.stk; rw [e1, e2] at this; exact this
    · rw [H'.reg p h1 h2]
      by_cases p1 : p = 1
      · subst p1; rw [upd_eq]; exact e4
      · rw [upd_ne p1, e3 p h1 p1, Ex.w_x]
        show (if p = 4 then _ else if p < 16 then _ else _) = _
        rw [ite_eq_right h2, ite_eq_left h1]
  have egs : (Ex.add .gs (.k 16)).w (Vl.at B sp M R [ret] m) = z.2.1 + 16 := congrArg (· + (16 : UInt64)) gs
  have q0 : ∀ t : Bool, ((t = true) = (readZ M 0x10000FF8 4 = 0)) → (Cn.q (.eq (.ld (.mem 0) (.k 268439544) 4) (.k 0)) t).holds (Vl.at B sp M R [ret] m) sp 3 := fun t h =>
    q_eq (u := readZ M 0x10000FF8 4) (v := 0) rfl rfl t h
  have q1 : ∀ (e : Ex) (a : UInt64), e.w (Vl.at B sp M R [ret] m) = a → ∀ t : Bool, ((t = true) = (read64 M a = 0)) → (Cn.q (.eq (.ld (.mem 0) e 8) (.k 0)) t).holds (Vl.at B sp M R [ret] m) sp 3 := fun e a he t h =>
    q_eq (u := read64 M a) (v := 0) (by show readZ M (e.w _) 8 = _; rw [he, readZ_8]) rfl t h
  by_cases g : readZ M 0x10000FF8 4 = 0
  · have eP : rgP M z.2.1 = 0x10000F08 := ite_eq_left g
    have hp := h.ptr; rw [eP] at hp
    by_cases w : read64 M 0x10000F08 = 0
    · refine fin ra1 rfl rfl (by decide) ?_ (al_mem h.gate (al_mem (q0 true (t1 g)) (al_mem hp (al_mem (q1 (.k 0x10000F08) _ rfl true (t1 w)) nofun))))
      unfold rgB; rw [eP, ite_eq_left w]; rfl
    · refine fin ra0 rfl rfl (by decide) ?_ (al_mem h.gate (al_mem (q0 true (t1 g)) (al_mem hp (al_mem (q1 (.k 0x10000F08) _ rfl false (f1 w)) nofun))))
      unfold rgB; rw [eP, ite_eq_right w]; exact readZ_8 _ _
  · have eP : rgP M z.2.1 = read64 M (z.2.1 + 16) <<< 2 + 0x10000F08 := ite_eq_right g
    have hp := h.ptr
    have ep : (Ex.add (.shl (.ld (.mem 0) (.add .gs (.k 16)) 8) 2) (.k 268439304)).w (Vl.at B sp M R [ret] m) = rgP M z.2.1 := by
      rw [eP, Ex.w_add, Ex.w_shl]
      show readZ M (Ex.w _ _) 8 <<< _ + _ = _
      rw [egs, readZ_8]; rfl
    have a1 : (Cn.off (.add .gs (.k 16)) 8).holds (Vl.at B sp M R [ret] m) sp 3 := fun i hi => by rw [egs]; exact h.gsw g i hi
    have a2 : (Cn.off (.add (.shl (.ld (.mem 0) (.add .gs (.k 16)) 8) 2) (.k 268439304)) 8).holds (Vl.at B sp M R [ret] m) sp 3 := fun i hi => by rw [ep]; exact hp i hi
    by_cases w : read64 M (rgP M z.2.1) = 0
    · refine fin ra3 rfl rfl (by decide) ?_ (al_mem h.gate (al_mem (q0 false (f1 g)) (al_mem a1 (al_mem a2 (al_mem (q1 _ _ ep true (t1 w)) nofun)))))
      unfold rgB; rw [ite_eq_left w]; rfl
    · refine fin ra2 rfl rfl (by decide) ?_ (al_mem h.gate (al_mem (q0 false (f1 g)) (al_mem a1 (al_mem a2 (al_mem (q1 _ _ ep false (f1 w)) nofun)))))
      unfold rgB; rw [ite_eq_right w]
      show readZ M (Ex.w _ _) 8 = _
      rw [ep, readZ_8]

/-- **The limit**: moved past what is asked for, if that ends below the end of the space.  RCX and RDX are as they were. -/
theorem raise_lim (hT : CAt code base B none raT) (h : Rgd M sp z.2.1 f n) (he : (R 0).toNat < 2 ^ 63) {c d : UInt64} (H : Pt B sp 3 z 69 M (upd R 1 (rgB M z.2.1)) [d, c, ret] m) :
    Rch code base (fun m' => ((R 0).toNat < gEnd f n ∧ Pt B sp 3 z 145 M (upd (upd (upd R 1 c) 2 d) 14 (UInt64.ofNat (min ((R 0).toNat + 0x20000000) (gEnd f n)))) [ret] m') ∨
      gEnd f n ≤ (R 0).toNat ∧ ∃ R', Pt B sp 3 z 146 M R' [d, c, ret] m') m := by
  have lt := h.lt
  have rn : rsv n ≤ n := Nat.le_trans (Nat.min_le_left _ _) (Nat.div_le_self _ _)
  have e0 : R 0 = UInt64.ofNat (R 0).toNat := UInt64.ofNat_toNat.symm
  have x1 : (Ex.x 1).w (Vl.at B sp M (upd R 1 (rgB M z.2.1)) [d, c, ret] m) = rgB M z.2.1 := rfl
  have x0 : (Ex.x 0).w (Vl.at B sp M (upd R 1 (rgB M z.2.1)) [d, c, ret] m) = UInt64.ofNat (R 0).toNat := e0
  have a0 : (Cn.off (.x 1) 8).holds (Vl.at B sp M (upd R 1 (rgB M z.2.1)) [d, c, ret] m) sp 3 := fun i hi => by
    rw [x1]; have := h.blk 0 (.inl rfl) i hi; rwa [UInt64.add_zero] at this
  have a1 : (Cn.off (.add (.x 1) (.k 16)) 8).holds (Vl.at B sp M (upd R 1 (rgB M z.2.1)) [d, c, ret] m) sp 3 := fun i hi => h.blk 16 (.inr rfl) i hi
  have b0 : (Ex.ld (.mem 0) (.x 1) 8).w (Vl.at B sp M (upd R 1 (rgB M z.2.1)) [d, c, ret] m) = UInt64.ofNat f := (readZ_8 _ _).trans h.from_
  have b1 : (Ex.ld (.mem 0) (.add (.x 1) (.k 16)) 8).w (Vl.at B sp M (upd R 1 (rgB M z.2.1)) [d, c, ret] m) = UInt64.ofNat n := (readZ_8 _ _).trans h.size
  have en : (Ex.shr (.ld (.mem 0) (.add (.x 1) (.k 16)) 8) 4).w (Vl.at B sp M (upd R 1 (rgB M z.2.1)) [d, c, ret] m) = UInt64.ofNat (n / 16) := by
    rw [Ex.w_shr, b1]; apply UInt64.toNat.inj
    rw [UInt64.toNat_shiftRight, on (by omega), on (by omega), show (UInt64.ofNat 4 &&& 63).toNat % 64 = 4 from rfl, Nat.shiftRight_eq_div_pow]
  have eB : (Ex.add (.x 0) (.k 536870912)).w (Vl.at B sp M (upd R 1 (rgB M z.2.1)) [d, c, ret] m) = UInt64.ofNat ((R 0).toNat + 0x20000000) := by
    rw [Ex.w_add, x0, UInt64.ofNat_add]; rfl
  -- what the four ways have in common; `L`: the end of the space
  have go : ∀ (b : Bool) (L : Ex), L.w (Vl.at B sp M (upd R 1 (rgB M z.2.1)) [d, c, ret] m) = UInt64.ofNat (gEnd f n) → decide (n / 16 ≤ 0x1000000) = b →
      (∃ s' : Cs, Goes none raT 3 [145, 146] 69 (Cs.at 3) [b, true] (146, s', [.off (.x 1) 8, .off (.add (.x 1) (.k 16)) 8, .q (.le (.shr (.ld (.mem 0) (.add (.x 1) (.k 16)) 8) 4) (.k 16777216)) b, .q (.lt (.x 0) L) false]) ∧ s'.st = [.x 60, .x 61, .x 62] ∧ s'.m = .mem 0) →
      (∃ s' : Cs, Goes none raT 3 [145, 146] 69 (Cs.at 3) [b, false, true] (145, s', [.off (.x 1) 8, .off (.add (.x 1) (.k 16)) 8, .q (.le (.shr (.ld (.mem 0) (.add (.x 1) (.k 16)) 8) 4) (.k 16777216)) b, .q (.lt (.x 0) L) true, .q (.le (.add (.x 0) (.k 536870912)) L) true]) ∧
        s'.st = [.x 62] ∧ s'.m = .mem 0 ∧ s'.g 1 = .x 61 ∧ s'.g 2 = .x 60 ∧ s'.g 14 = .add (.x 0) (.k 536870912) ∧ ∀ p, p < 16 → p ≠ 1 → p ≠ 2 → p ≠ 14 → s'.g p = .x p) →
      (∃ s' : Cs, Goes none raT 3 [145, 146] 69 (Cs.at 3) [b, false, false] (145, s', [.off (.x 1) 8, .off (.add (.x 1) (.k 16)) 8, .q (.le (.shr (.ld (.mem 0) (.add (.x 1) (.k 16)) 8) 4) (.k 16777216)) b, .q (.lt (.x 0) L) true, .q (.le (.add (.x 0) (.k 536870912)) L) false]) ∧
        s'.st = [.x 62] ∧ s'.m = .mem 0 ∧ s'.g 1 = .x 61 ∧ s'.g 2 = .x 60 ∧ s'.g 14 = L ∧ ∀ p, p < 16 → p ≠ 1 → p ≠ 2 → p ≠ 14 → s'.g p = .x p) →
      Rch code base (fun m' => ((R 0).toNat < gEnd f n ∧ Pt B sp 3 z 145 M (upd (upd (upd R 1 c) 2 d) 14 (UInt64.ofNat (min ((R 0).toNat + 0x20000000) (gEnd f n)))) [ret] m') ∨
        gEnd f n ≤ (R 0).toNat ∧ ∃ R', Pt B sp 3 z 146 M R' [d, c, ret] m') m := by
    intro b L eL hb ⟨s0, g0, h01, h02⟩ ⟨s1, g1, h11, h12, h13, h14, h15, h16⟩ ⟨s2, g2, h21, h22, h23, h24, h25, h26⟩
    have gl : gEnd f n < 2 ^ 63 := by unfold gEnd; omega
    have qb : (Cn.q (.le (.shr (.ld (.mem 0) (.add (.x 1) (.k 16)) 8) 4) (.k 16777216)) b).holds (Vl.at B sp M (upd R 1 (rgB M z.2.1)) [d, c, ret] m) sp 3 := by
      show decide (Ex.w _ _ ≤ (0x1000000 : UInt64)) = b
      rw [en, ← hb]
      exact decide_eq_decide.mpr (by rw [UInt64.le_iff_toNat_le, on (by omega)]; rfl)
    have ql : ∀ t, ((t = true) = ((R 0).toNat < gEnd f n)) → (Cn.q (.lt (.x 0) L) t).holds (Vl.at B sp M (upd R 1 (rgB M z.2.1)) [d, c, ret] m) sp 3 := fun t ht => q_lt x0 eL t (by
      rw [ht, UInt64.lt_iff_toNat_lt, on (by omega), on (by omega)])
    have regs : ∀ {s' : Cs} {w : UInt64}, s'.g 1 = .x 61 → s'.g 2 = .x 60 → (s'.g 14).w (Vl.at B sp M (upd R 1 (rgB M z.2.1)) [d, c, ret] m) = w → (∀ p, p < 16 → p ≠ 1 → p ≠ 2 → p ≠ 14 → s'.g p = .x p) →
        ∀ p, p < 16 → p ≠ 4 → (s'.g p).w (Vl.at B sp M (upd R 1 (rgB M z.2.1)) [d, c, ret] m) = upd (upd (upd R 1 c) 2 d) 14 w p := by
      intro s' w e1 e2 e3 e4 p h1 h2
      by_cases p14 : p = 14
      · subst p14; rw [upd_eq]; exact e3
      rw [upd_ne p14]
      by_cases p2 : p = 2
      · subst p2; rw [upd_eq, e2]; rfl
      rw [upd_ne p2]
      by_cases p1 : p = 1
      · subst p1; rw [upd_eq, e1]; rfl
      rw [upd_ne p1, e4 p h1 p1 p2 p14, Ex.w_x]
      show (if p = 4 then _ else if p < 16 then upd R 1 _ p else _) = _
      rw [ite_eq_right h2, ite_eq_left h1, upd_ne p1]
    by_cases l : (R 0).toNat < gEnd f n
    · by_cases l2 : (R 0).toNat + 0x20000000 ≤ gEnd f n
      · refine (seg g1 hT h.fit rfl H (al_mem a0 (al_mem a1 (al_mem qb (al_mem (ql true (t1 l)) (al_mem ?_ nofun)))))).mono fun m' H' => .inl ⟨l, .mkh hT.hb (H'.riph hT.hb) ?_ (fun p h1 h2 => ?_) H'.sg⟩
        · show decide (Ex.w _ _ ≤ Ex.w _ _) = true
          rw [eB, eL]; exact decide_eq_true (by rw [UInt64.le_iff_toNat_le, on (by omega), on (by omega)]; exact l2)
        · have := H'.stk; rw [h11, h12] at this; exact this
        · rw [H'.reg p h1 h2]; exact regs h13 h14 (by rw [h15, eB, Nat.min_eq_left l2]) h16 p h1 h2
      · refine (seg g2 hT h.fit rfl H (al_mem a0 (al_mem a1 (al_mem qb (al_mem (ql true (t1 l)) (al_mem ?_ nofun)))))).mono fun m' H' => .inl ⟨l, .mkh hT.hb (H'.riph hT.hb) ?_ (fun p h1 h2 => ?_) H'.sg⟩
        · show decide (Ex.w _ _ ≤ Ex.w _ _) = false
          rw [eB, eL]; exact decide_eq_false (by rw [UInt64.le_iff_toNat_le, on (by omega), on (by omega)]; exact l2)
        · have := H'.stk; rw [h21, h22] at this; exact this
        · rw [H'.reg p h1 h2]; exact regs h23 h24 (by rw [h25, eL, Nat.min_eq_right (by omega)]) h26 p h1 h2
    · refine (seg g0 hT h.fit rfl H (al_mem a0 (al_mem a1 (al_mem qb (al_mem (ql false (f1 l)) nofun))))).mono fun m' H' => .inr ⟨by omega, _, .mkh hT.hb (H'.riph hT.hb) ?_ H'.reg H'.sg⟩
      have := H'.stk; rw [h01, h02] at this; exact this
  by_cases e : n / 16 ≤ 0x1000000
  · refine go true _ ?_ (decide_eq_true e) ⟨_, rb0, rfl, rfl⟩ ⟨_, rb1, rfl, rfl, rfl, rfl, rfl, by decide⟩ ⟨_, rb2, rfl, rfl, rfl, rfl, rfl, by decide⟩
    rw [Ex.w_sub, Ex.w_add, b0, b1, en, ← UInt64.ofNat_add, (UInt64.ofNat_sub (by omega)).symm, gEnd, rsv, Nat.min_eq_left e]
  · refine go false _ ?_ (decide_eq_false e) ⟨_, rb3, rfl, rfl⟩ ⟨_, rb4, rfl, rfl, rfl, rfl, rfl, by decide⟩ ⟨_, rb5, rfl, rfl, rfl, rfl, rfl, by decide⟩
    rw [Ex.w_add, Ex.w_add, b0, b1, ← UInt64.ofNat_add, show ∀ x : UInt64, x + (Ex.k 18446744073692774400).w (Vl.at B sp M (upd R 1 (rgB M z.2.1)) [d, c, ret] m) = x - UInt64.ofNat 0x1000000 from fun x => by rw [UInt64.sub_eq_add_neg]; rfl,
      (UInt64.ofNat_sub (by omega)).symm, gEnd, rsv, Nat.min_eq_right (by omega)]

omit [Oth] in
theorem raT_sys (hT : CAt code base B none raT) {o : Nat} (h : ∃ t, Rt.from raT o = some (([0x0f, 0x05], .i .syscall) :: t)) (e : m.rip = B + o) : SysAt code base m 2 := by
  obtain ⟨t, h⟩ := h
  have tl := from_tail (Tail.start hT.rt.ok) h
  rw [Nat.zero_add] at tl
  have := hT.rt.ge
  exact ⟨by omega, by rw [e]; exact tl.fetch hT.rt⟩

set_option maxRecDepth 100000 in
/-- **There is no room at all**: the message, and the end. -/
theorem raise_no (hT : CAt code base B none raT) (hc : Fit sp 3) {c d : UInt64} (H : Pt B sp 3 z 146 M R [d, c, ret] m) : Rch code base (Unfit code base) m :=
  (seg rc0 hT hc rfl H nofun).mono fun m1 H1 => by
    have hb := hT.rt.ge; have ht := hT.rt.top
    have ht : B + 289 < 2 ^ 64 := ht
    have r6 : (m1.reg 6).toNat = B + 153 := by
      have e : m1.reg 6 = UInt64.ofNat (loc (B + 153)) := (H1.reg 6 (by decide) (by decide)).trans (vl_at (A := B) (sp := sp) (M := M) (R := R) (st := [d, c, ret]) (m := m) 153)
      rw [e, loc_h hT.hb]; exact on (by omega)
    refine ⟨raT_sys hT ⟨_, rfl⟩ (H1.riph hT.hb), H1.reg 0 (by decide) (by decide), H1.reg 7 (by decide) (by decide), H1.reg 2 (by decide) (by decide), ⟨by omega, ?_⟩, fun g a r11 zf sf cf of => ?_⟩
    · obtain ⟨rest, hr⟩ := hT.rt.at_
      rw [r6, show B + 153 - base = (B - base) + 153 by omega, ← List.drop_drop, hr]
      rfl
    · have F : Fit (m1.reg 4) 0 := ⟨Nat.zero_le _, fun y hy => absurd (by unfold Off; omega) hy⟩
      have H2 : Pt B (m1.reg 4) 0 (Sgs ({ m1 with mem := g }.back 2 a r11 zf sf cf of)) 277 ({ m1 with mem := g }.back 2 a r11 zf sf cf of).mem ({ m1 with mem := g }.back 2 a r11 zf sf cf of).reg [] ({ m1 with mem := g }.back 2 a r11 zf sf cf of) :=
        .mkh hT.hb (by show m1.rip + 2 = _; rw [H1.riph hT.hb]) ⟨fun _ _ => rfl, (UInt64.sub_zero _).symm, trivial, Nat.zero_le _, fun _ _ => rfl⟩ (fun _ _ _ => rfl) rfl
      exact (seg rc1 hT F rfl H2 nofun).reaches.mono fun m2 H3 => ⟨raT_sys hT ⟨_, rfl⟩ (H3.riph hT.hb), H3.reg 0 (by decide) (by decide), H3.reg 7 (by decide) (by decide)⟩

/-- **The routine**, called with the place where the free pointer would be in RAX: if that is below the end of the space it returns with the limit past it, 512 MB more or at the end, and all else as it was.  If not, the process ends. -/
theorem raise_ok (hT : CAt code base B none raT) (h : Rgd M sp z.2.1 f n) (he : (R 0).toNat < 2 ^ 63) (H : Pt B sp 3 z 0 M R [ret] m) :
    Rch code base (fun m' => ((R 0).toNat < gEnd f n ∧ m'.rip = ret.toNat ∧ m'.reg 4 = sp ∧ m'.reg 14 = UInt64.ofNat (min ((R 0).toNat + 0x20000000) (gEnd f n)) ∧ (∀ p, p < 16 → p ≠ 4 → p ≠ 14 → m'.reg p = R p) ∧
      (∀ y, Off sp 3 y → m'.mem y = M y) ∧ Sgs m' = z) ∨ gEnd f n ≤ (R 0).toNat ∧ Unfit code base m') m := by
  refine (raise_rgn hT h H).trans fun m1 H1 => (raise_lim hT h he H1).trans fun m2 H2 => ?_
  rcases H2 with ⟨l, H2⟩ | ⟨l, R', H2⟩
  rotate_left
  · exact (raise_no hT h.fit H2).mono fun _ q => .inr ⟨l, q⟩
  obtain ⟨t, ht⟩ : ∃ t, Rt.from raT 145 = some (([0xc3], .ret) :: t) := ⟨_, rfl⟩
  have tl := from_tail (Tail.start hT.rt.ok) ht
  rw [Nat.zero_add] at tl
  have := hT.rt.ge
  have K := H2.stk
  have rsp := K.rsp
  refine Rch.atF (H2.riph hT.hb) (Nat.le_trans hT.rt.ge (Nat.le_add_right _ _)) (tl.fetch hT.rt) (tameR (q := (m2.reg 4, 8)) rfl fun k hk => (stk_free h.fit (k := 0) (by decide) rsp k hk).1) ⟨_, .ret⟩ fun m' h' => .done ?_
  cases h'
  have rg := fun q (h1 : q < 16) (h2 : q ≠ 4) => (upd_ne (f := m2.reg) h2 (m2.reg 4 + 8)).trans (H2.reg q h1 h2)
  refine .inl ⟨l, ?_, ?_, (rg 14 (by decide) (by decide)).trans (upd_eq ..), fun p h1 h2 h3 => (rg p h1 h2).trans ?_, fun y hy => K.oth y hy, ?_⟩
  · have w := K.words.1
    show (read64 m2.mem (m2.reg 4)).toNat = _
    rw [rsp]; exact congrArg UInt64.toNat w
  · show upd m2.reg 4 (m2.reg 4 + 8) 4 = _
    rw [upd_eq, rsp]
    show sp - UInt64.ofNat 8 + 8 = _
    exact UInt64.sub_add_cancel _ _
  · rw [upd_ne h3]
    by_cases p2 : p = 2
    · subst p2; rw [upd_eq]
    rw [upd_ne p2]
    by_cases p1 : p = 1
    · subst p1; rw [upd_eq]
    rw [upd_ne p1]
  · exact H2.sg
end
end Mvmproof.Gcp
