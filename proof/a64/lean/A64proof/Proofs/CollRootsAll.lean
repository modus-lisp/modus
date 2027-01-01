import A64proof.Proofs.CollRs
import A64proof.Proofs.GcCheck

/-!
# From the first root to the end of the scan loop

`roots_ok`: with no other thread stopped and no old space, the collector's code from 0x211b4bc to 0x211c278 looks at every root and at every word of what it copies.  What it leaves
(`Ended`): the copies, each word of theirs and each root as what it becomes, and the rest of memory as it was.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-! ## Which words are roots -/

/-- A count, 0 if it is negative. -/
def nn (s : UInt64) : Nat := if slt 0 s then s.toNat else 0

/-- Where the scan of the stack begins: at the word that the block has for it, if that is near enough. -/
def Rcx.stw (C : Rcx) : UInt64 := sarW (C.r (C.rb + 40)) 1
def Rcx.st (C : Rcx) : Nat := if C.stw = 0 then C.sp else if 16777216 < (UInt64.ofNat C.sb - C.stw).toNat then C.sb else C.stw.toNat
def Rcx.RS (C : Rcx) (c : Nat) : Prop := ∃ i, c = C.st + 8 * i ∧ c < C.sb

/-- The words that are always roots, in order. -/
def fixR : List Nat := [0x10000FA0, 0x10000FB0, 0x10000080, 0x10000088, 0x10000148, 0x10000170, 0x10000FD0, 0x10000D88]

/-- The values beyond the first. -/
def Rcx.xw (C : Rcx) : UInt64 := sarW (C.r (268435600 + C.z.1)) 1 + 18446744073709551615
def Rcx.xn (C : Rcx) : Nat := if slt 16 C.xw then 0 else nn C.xw
def Rcx.RX (C : Rcx) (c : Nat) : Prop := ∃ i, i < C.xn ∧ c = (268435608 + C.z.1 + UInt64.ofNat (8 * i)).toNat

/-- The bindings.  Their window: the thread's, or for 0 the first thread's. -/
def Rcx.hb (C : Rcx) : UInt64 := if C.z.1 = 0 then C.r 268438880 >>> 8 <<< 8 else C.z.1
def Rcx.hw (C : Rcx) : UInt64 := sarW (C.r (268435456 + C.hb + 3160)) 1
def Rcx.hn (C : Rcx) : Nat := if C.hb = 0 then 0 else nn C.hw
/-- The first of them: in the window, or in a block of their own. -/
def Rcx.hs (C : Rcx) : UInt64 := if sarW (C.r (268435456 + C.hb + 3168)) 1 = 0 then 268435456 + C.hb + 3192 else sarW (C.r (268435456 + C.hb + 3168)) 1 + 8
def Rcx.RB (C : Rcx) (c : Nat) : Prop := ∃ i, i < C.hn ∧ c = (C.hs + UInt64.ofNat (16 * i)).toNat

/-- What must be so of memory when the first root is looked at, other threads stopped or not. -/
structure Rcx.Alb [Oth] (C : Rcx) : Prop where
  ok : C.Ok
  /-- which block has the space's bounds -/
  look : C.Look C.M0
  kg : ∀ i : Nat, i < 4 → C.K (0x10000FF8 + i.toUInt64 : UInt64).toNat
  kr : C.Kw 0x10000F08
  kt : C.Thr C.M0 → ∀ j, j < 3 → C.Kw (C.xa j)
  ks : C.Kw (C.rb + 40)
  /-- the collector's own word that says how many threads it has stopped -/
  kz : C.Kw (UInt64.ofNat C.sp + 16) ∨ (C.D (UInt64.ofNat C.sp + 16).toNat ∧ ¬ C.W (UInt64.ofNat C.sp + 16).toNat)
  kx : C.Kw (268435600 + C.z.1)
  kd : C.z.1 = 0 → C.Kw 268438880
  kc : C.hb ≠ 0 → C.Kw (268435456 + C.hb + 3160)
  ke : 0 < C.hn → C.Kw (268435456 + C.hb + 3168)
  /-- no old space; only the first block's could be -/
  ko : C.Kw 0x10000CC8
  old : C.rb = 0x10000040 → C.r 0x10000CC8 = 0
  dx : ∀ c ∈ fixR, C.D c ∧ ¬ C.W c

/-- No thread is stopped: the roots are the caller's and the fixed ones. -/
structure Rcx.All [Oth] (C : Rcx) : Prop extends C.Alb where
  z0 : C.r (UInt64.ofNat C.sp + 16) = 0
  nw : ∀ c, ¬ C.W c
  rt : ∀ c, C.D c ↔ C.RS c ∨ c ∈ fixR ∨ C.RX c ∨ C.RB c

/-- Where the pieces are; `A` is where `scan_word` is. -/
structure Rcx.Code (C : Rcx) : Prop where
  s : RtAt C.code C.base C.A scanW scanT
  r : RtAt C.code C.base (C.A + 4 * 1708) rootW rootT
  g : RtAt C.code C.base (C.A + 4 * 2126) gapW gapT
  l : RtAt C.code C.base (C.A + 4 * 2487) loopW loopT

theorem q_s {ρ : Vl} {a b : Ex} {u v : UInt64} {t : Bool} (ha : a.w ρ = u) (hb : b.w ρ = v) (h : slt u v = t) : (Cn.q (.sl a b) t).holds ρ := by
  show slt (a.w ρ) (b.w ρ) = t; rw [ha, hb]; exact h

theorem slt0 {s : UInt64} (h : slt 0 s = true) : 0 < s.toNat ∧ s.toNat < 2 ^ 63 := by
  rw [slt_ival] at h
  have h := of_decide_eq_true h
  have := u64 s
  rw [ival_eq, ival_eq] at h
  by_cases c : s.toNat < 2 ^ 63
  · refine ⟨?_, c⟩
    apply Classical.byContradiction; intro q
    have : s = 0 := UInt64.toNat_inj.mp (by show s.toNat = 0; omega)
    subst this; exact absurd h (by decide)
  · rw [ite_eq_left (by decide), ite_eq_right c] at h; exfalso; have : (0 : UInt64).toNat = 0 := rfl; omega
theorem slt0_nat {s : UInt64} (h : s.toNat < 2 ^ 63) : slt 0 s = decide (0 < s.toNat) := slt_lt (by decide) h

section
variable {C : Rcx} {T : Nat → Prop} {B : Nat} {R : Nat → UInt64} {m : A64proof.A}

variable [Oth]

/-- A word that stays is none of the others'. -/
theorem Rcx.Alb.dw (hC : C.Alb) {a : UInt64} (h : C.Kw a) : ∀ i : Nat, i < 8 → ¬ Oth.D (a + i.toUInt64).toNat := fun i hi => hC.ok.oK _ (h i hi)
theorem Rcx.Alb.dz (hC : C.Alb) : ∀ i : Nat, i < 8 → ¬ Oth.D (UInt64.ofNat C.sp + 16 + i.toUInt64).toNat := fun i hi => by
  rcases hC.kz with h | ⟨h, -⟩
  · exact hC.dw h i hi
  · have r := hC.ok.rt _ h
    have := hC.ok.oD _ h i hi
    rwa [← an (by omega), UInt64.ofNat_toNat] at this
/-- The block is found, as long as the words that stay have stayed. -/
theorem Rcx.Alb.lk {M : Nat → UInt8} (hC : C.Alb) (h : ∀ a, C.K a → M a = C.M0 a) : C.Look M :=
  hC.look.keep (readZ_agree fun i hi => h _ (hC.kg i hi)) (read64_agree fun i hi => h _ (hC.kr i hi)) fun e j hj => read64_agree fun i hi => h _ (hC.kt e j hj i hi)
/-- What the code asks to find the block, what it touches, what it gets. -/
theorem Rcx.Look.askO {M : Nat → UInt8} (h : C.Look M) (dg : ∀ i : Nat, i < 4 → ¬ Oth.D ((268439544 : UInt64) + i.toUInt64).toNat) (dr : ∀ i : Nat, i < 8 → ¬ Oth.D ((268439304 : UInt64) + i.toUInt64).toNat)
    (dx : C.Thr M → ∀ j, j < 3 → ∀ i : Nat, i < 8 → ¬ Oth.D (C.xa j + i.toUInt64).toNat) (B : Nat) (R : Nat → UInt64) :
    ((∀ c ∈ [gtQ true, .q (.eq (.ld (.mem 0) (.k 0x10000F08) 8) (.k 0)) true], c.holds (Vl.at B C.z M R)) ∧ OffE Oth.D (Vl.at B C.z M R) [(.k 268439544, 4), (.k 268439304, 8)] ∧ C.rb = 0x10000040) ∨
    ((∀ c ∈ [gtQ false, .q (.eq lkE (.k 0)) false], c.holds (Vl.at B C.z M R)) ∧
      OffE Oth.D (Vl.at B C.z M R) [(.k 268439544, 4), (.add (.k 268500968) (.x 41), 8), (.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16), 8),
        (.add (.k 268439304) (.shl (.ld (.mem 0) (.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16)) 8) 2), 8)] ∧ lkE.w (Vl.at B C.z M R) = C.rb) := by
  rcases h with l | l
  · exact .inl ⟨l.ask B R, off_w rfl dg (off_w rfl dr off_nil), l.rb⟩
  · have a := l.ask B R
    refine .inr ⟨a.1, off_w rfl dg (off_w (a := C.xa 0) rfl (dx l 0 (by decide)) (off_w (a := C.xa 1) ?_ (dx l 1 (by decide)) (off_w (a := C.xa 2) ?_ (dx l 2 (by decide)) off_nil))), a.2⟩
    · show readZ M (0x1000FFE8 + C.z.1) 8 + 16 = _
      rw [readZ_8, show read64 M (0x1000FFE8 + C.z.1) = C.cb from l.v0]; rfl
    · show 0x10000F08 + readZ M (readZ M (0x1000FFE8 + C.z.1) 8 + 16) 8 <<< (2 : Nat).toUInt64 = _
      rw [readZ_8, readZ_8, show read64 M (0x1000FFE8 + C.z.1) = C.cb from l.v0, show read64 M (C.cb + 16) = C.cpu from l.v1]; rfl
theorem Rcx.Alb.ask {M : Nat → UInt8} (hC : C.Alb) (h : ∀ a, C.K a → M a = C.M0 a) (B : Nat) (R : Nat → UInt64) :
    ((∀ c ∈ [gtQ true, .q (.eq (.ld (.mem 0) (.k 0x10000F08) 8) (.k 0)) true], c.holds (Vl.at B C.z M R)) ∧ OffE Oth.D (Vl.at B C.z M R) [(.k 268439544, 4), (.k 268439304, 8)] ∧ C.rb = 0x10000040) ∨
    ((∀ c ∈ [gtQ false, .q (.eq lkE (.k 0)) false], c.holds (Vl.at B C.z M R)) ∧
      OffE Oth.D (Vl.at B C.z M R) [(.k 268439544, 4), (.add (.k 268500968) (.x 41), 8), (.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16), 8),
        (.add (.k 268439304) (.shl (.ld (.mem 0) (.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16)) 8) 2), 8)] ∧ lkE.w (Vl.at B C.z M R) = C.rb) := by
  have g : readZ M 0x10000FF8 4 = readZ C.M0 0x10000FF8 4 := readZ_agree fun i hi => h _ (hC.kg i hi)
  exact (hC.lk h).askO (fun i hi => hC.ok.oK _ (hC.kg i hi)) (hC.dw hC.kr) (fun l j hj => hC.look.elim (fun q => absurd (g.trans q.gate) l.gate) fun q => hC.dw (hC.kt q j hj)) B R
theorem On0.look {pc : Nat} (h : On0 C T B pc R m) (hC : C.Alb) : C.Look m.mem := by obtain ⟨L, p, hR, -⟩ := h.rs; exact hC.lk fun a hk => hC.ok.kM hR hk
theorem On0.kM {pc : Nat} (h : On0 C T B pc R m) (hC : C.Alb) : ∀ a, C.K a → m.mem a = C.M0 a := by obtain ⟨L, p, hR, -⟩ := h.rs; exact fun a hk => hC.ok.kM hR hk

omit [Oth] in
/-- One word fewer. -/
theorem dec1 {w : UInt64} {j : Nat} (h : w.toNat = j + 1) : (w + 18446744073709551615).toNat = j := by
  rw [UInt64.toNat_add, h]; show (j + 1 + 18446744073709551615) % 2 ^ 64 = j; have := u64 w; omega

/-- **The stack**, from the word at x26. -/
theorem On.stack (ho : C.Ok) (hT : RtAt C.code C.base B rootW rootT) (hB : B = C.A + 4 * 1708) (hd : ∀ c, C.RS c → C.D c) (hW : ∀ c, ¬ C.W c) : ∀ (n i : Nat) (T : Nat → Prop) (R : Nat → UInt64) (m : A64proof.A),
    C.sb - (C.st + 8 * i) ≤ n → On C T B 43 R m → (R 26).toNat = C.st + 8 * i → (∀ j, j < i → C.st + 8 * j < C.sb → T (C.st + 8 * j)) →
    Rch C.code C.base (fun m' => ∃ R', On C (fun c => T c ∨ C.RS c) B 49 R' m') m
  | n, i, T, R, m, hn, h, h26, ht => by
    by_cases l : C.st + 8 * i < C.sb
    · have hD := hd _ ⟨i, rfl, l⟩
      have r := ho.rt _ hD
      refine (h.runQ rtS1 rtS1T hT (by decide) (al_mem (q_lt h26 h.sb (dT l)) nofun) off_nil).trans fun m1 h1 => ?_
      refine (h1.scan ho hT hB (by rfl) h26 hD (hW _)).trans fun m2 ⟨R2, h2, k2⟩ => ?_
      refine (h2.runQ rtS2 rtS2T hT (by decide) nofun off_nil).trans fun m3 h3 => ?_
      have b26 : (R2 26).toNat = C.st + 8 * i := by rw [k2.kp 26 (by decide)]; exact h26
      have a26 : (R2 26 + 8).toNat = C.st + 8 * (i + 1) := (addN (b := 8) b26 rfl (by omega)).trans (by omega)
      cases n with
      | zero => omega
      | succ n =>
        refine (On.stack ho hT hB hd hW n (i + 1) _ _ m3 (by omega) h3 a26 fun j hj hl => ?_).mono fun m4 ⟨R4, h4⟩ => ⟨R4, h4.mono fun c q => q.imp .inl id⟩
        by_cases e : j = i
        · subst e; exact .inr rfl
        · exact .inl (ht j (by omega) hl)
    · refine (h.runQ rtS0 rtS0T hT (by decide) (al_mem (q_lt h26 h.sb (dF l)) nofun) off_nil).mono fun m1 h1 => ⟨_, h1.mono fun c q => q.elim id ?_⟩
      rintro ⟨j, rfl, hl⟩
      exact ht j (by omega) hl

/-- To the stack. -/
theorem On.start (h : On C T B 0 R m) (hC : C.All) (hT : RtAt C.code C.base B rootW rootT) : Rch C.code C.base (fun m' => ∃ R', On C T B 43 R' m' ∧ (R' 26).toNat = C.st) m := by
  have ho := hC.ok; have HC := hC.toAlb
  have s1 : Rch C.code C.base (fun m' => ∃ R', On C T B 23 R' m' ∧ R' 17 = C.rb) m := by
    rcases HC.ask (h.kM HC) B R with ⟨q, o, e⟩ | ⟨q, o, w⟩
    · exact (h.runQ rtG0 rtG0T hT (by decide) q o).mono fun m1 h1 => ⟨_, h1, e.symm⟩
    · exact (h.runQ rtG1 rtG1T hT (by decide) q o).mono fun m1 h1 => ⟨_, h1, w⟩
  refine s1.trans fun m1 ⟨R1, h1, e17⟩ => ?_
  have e31 : R1 31 = UInt64.ofNat C.sp := of_n h1.hsp
  have e23 : R1 23 = UInt64.ofNat C.sb := of_n h1.sb
  have z : (Cn.q (.eq (.ld (.mem 0) (.add (.x 31) (.k 16)) 8) (.k 0)) true).holds (Vl.at B C.z m1.mem R1) := q_e true (by
    show readZ m1.mem (R1 31 + 16) 8 = 0; rw [e31]; exact h1.rd0 ho hC.kz hC.z0) rfl rfl
  have oB : OffE Oth.D (Vl.at B C.z m1.mem R1) [(.add (.x 31) (.k 16), 8), (.add (.x 17) (.k 40), 8)] :=
    off_w (by show R1 31 + 16 = _; rw [e31]) HC.dz (off_w (by show R1 17 + 40 = _; rw [e17]) (HC.dw hC.ks) off_nil)
  have w : (Ex.sar (.ld (.mem 0) (.add (.x 17) (.k 40)) 8) 1).w (Vl.at B C.z m1.mem R1) = C.stw := by
    show sarW (readZ m1.mem (R1 17 + 40) 8) 1 = _; rw [e17, h1.rd ho hC.ks]; rfl
  have w9 : (Ex.sub (.x 23) (.sar (.ld (.mem 0) (.add (.x 17) (.k 40)) 8) 1)).w (Vl.at B C.z m1.mem R1) = UInt64.ofNat C.sb - C.stw := by rw [Ex.w_sub, w, ← e23]; rfl
  unfold Rcx.st
  by_cases e : C.stw = 0
  · rw [ite_eq_left e]
    exact (h1.runQ rtB0 rtB0T hT (by decide) (al_mem z (al_mem (q_e true w rfl (dT e)) nofun)) oB).mono fun m2 h2 => ⟨_, h2, h1.hsp⟩
  · rw [ite_eq_right e]
    have z2 := q_e false w (b := .k 0) rfl (dF e)
    by_cases l : 16777216 < (UInt64.ofNat C.sb - C.stw).toNat
    · rw [ite_eq_left l]
      exact (h1.runQ rtB2 rtB2T hT (by decide) (al_mem z (al_mem z2 (al_mem (q_lt (a := .k 16777216) rfl (congrArg UInt64.toNat w9) (dT l)) nofun))) oB).mono fun m2 h2 => ⟨_, h2, h1.sb⟩
    · rw [ite_eq_right l]
      exact (h1.runQ rtB1 rtB1T hT (by decide) (al_mem z (al_mem z2 (al_mem (q_lt (a := .k 16777216) rfl (congrArg UInt64.toNat w9) (dF l)) nofun))) oB).mono fun m2 h2 => ⟨_, h2, congrArg UInt64.toNat w⟩

/-- **The eight fixed words.** -/
theorem On.fixed (h : On C T B 49 R m) (ho : C.Ok) (hT : RtAt C.code C.base B rootW rootT) (hB : B = C.A + 4 * 1708) (hd : ∀ c ∈ fixR, C.D c) (hn : ∀ c, ¬ C.W c) :
    Rch C.code C.base (fun m' => ∃ R', On C (fun c => T c ∨ c ∈ fixR) B 73 R' m') m := by
  refine (h.runQ rtF0 rtF0T hT (by decide) nofun off_nil).trans fun m h => (h.scan ho hT hB (by rfl) (c := 0x10000FA0) rfl (hd _ (by decide)) (hn _)).trans fun m ⟨R, h, _⟩ => ?_
  refine (h.runQ rtF1 rtF1T hT (by decide) nofun off_nil).trans fun m h => (h.scan ho hT hB (by rfl) (c := 0x10000FB0) rfl (hd _ (by decide)) (hn _)).trans fun m ⟨R, h, _⟩ => ?_
  refine (h.runQ rtF2 rtF2T hT (by decide) nofun off_nil).trans fun m h => (h.scan ho hT hB (by rfl) (c := 0x10000080) rfl (hd _ (by decide)) (hn _)).trans fun m ⟨R, h, _⟩ => ?_
  refine (h.runQ rtF3 rtF3T hT (by decide) nofun off_nil).trans fun m h => (h.scan ho hT hB (by rfl) (c := 0x10000088) rfl (hd _ (by decide)) (hn _)).trans fun m ⟨R, h, _⟩ => ?_
  refine (h.runQ rtF4 rtF4T hT (by decide) nofun off_nil).trans fun m h => (h.scan ho hT hB (by rfl) (c := 0x10000148) rfl (hd _ (by decide)) (hn _)).trans fun m ⟨R, h, _⟩ => ?_
  refine (h.runQ rtF5 rtF5T hT (by decide) nofun off_nil).trans fun m h => (h.scan ho hT hB (by rfl) (c := 0x10000170) rfl (hd _ (by decide)) (hn _)).trans fun m ⟨R, h, _⟩ => ?_
  refine (h.runQ rtF6 rtF6T hT (by decide) nofun off_nil).trans fun m h => (h.scan ho hT hB (by rfl) (c := 0x10000FD0) rfl (hd _ (by decide)) (hn _)).trans fun m ⟨R, h, _⟩ => ?_
  refine (h.runQ rtF7 rtF7T hT (by decide) nofun off_nil).trans fun m h => (h.scan ho hT hB (by rfl) (c := 0x10000D88) rfl (hd _ (by decide)) (hn _)).mono fun m ⟨R, h, _⟩ => ⟨R, h.mono fun c q => ?_⟩
  rcases q with q | q
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl q)))))))
  · simp only [fixR, List.mem_cons, List.not_mem_nil, or_false] at q
    rcases q with q | q | q | q | q | q | q | q <;> subst q <;> simp

/-- The extra values from the one at x9: `j` are left. -/
theorem On.xs (ho : C.Ok) (hT : RtAt C.code C.base B rootW rootT) (hB : B = C.A + 4 * 1708) (hd : ∀ c, C.RX c → C.D c) (hn : ∀ c, ¬ C.W c) : ∀ (j i : Nat) (T : Nat → Prop) (R : Nat → UInt64) (m : A64proof.A),
    i + j = C.xn → j ≤ 16 → On C T B 88 R m → (R 26).toNat = j → R 9 = 268435608 + C.z.1 + UInt64.ofNat (8 * i) → (∀ k, k < i → T (268435608 + C.z.1 + UInt64.ofNat (8 * k)).toNat) →
    Rch C.code C.base (fun m' => ∃ R', On C (fun c => T c ∨ C.RX c) B 94 R' m') m
  | 0, i, T, R, m, hi, _, h, h26, h9, ht => by
    refine (h.runQ rtX3 rtX3T hT (by decide) (al_mem (q_s (a := .k 0) (b := .x 26) (u := 0) (v := R 26) rfl rfl (by rw [slt0_nat (by omega), h26]; rfl)) nofun) off_nil).mono fun m1 h1 => ⟨_, h1.mono fun c q => q.elim id ?_⟩
    rintro ⟨k, hk, rfl⟩; exact ht k (by omega)
  | j + 1, i, T, R, m, hi, hj, h, h26, h9, ht => by
    refine (h.runQ rtX4 rtX4T hT (by decide) (al_mem (q_s (a := .k 0) (b := .x 26) (u := 0) (v := R 26) rfl rfl (by rw [slt0_nat (by omega), h26]; exact dT (by omega))) nofun) off_nil).trans fun m1 h1 => ?_
    refine (h1.scan ho hT hB (by rfl) (c := (268435608 + C.z.1 + UInt64.ofNat (8 * i)).toNat) (congrArg UInt64.toNat h9) (hd _ ⟨i, by omega, rfl⟩) (hn _)).trans fun m2 ⟨R2, h2, k2⟩ => ?_
    refine (h2.runQ rtX5 rtX5T hT (by decide) nofun off_nil).trans fun m3 h3 => ?_
    have b26 : (R2 26).toNat = j + 1 := by rw [k2.kp 26 (by decide)]; exact h26
    have b9 : R2 9 = 268435608 + C.z.1 + UInt64.ofNat (8 * i) := (k2.sm 9 (by decide)).trans h9
    refine (On.xs ho hT hB hd hn j (i + 1) _ _ m3 (by omega) (by omega) h3 (dec1 b26) ?_ fun k hk => ?_).mono fun m4 ⟨R4, h4⟩ => ⟨R4, h4.mono fun c q => q.imp .inl id⟩
    · show R2 9 + 8 = _
      rw [b9, show 8 * (i + 1) = 8 * i + 8 from rfl, UInt64.ofNat_add, ← UInt64.add_assoc]; rfl
    · by_cases e : k = i
      · subst e; exact .inr rfl
      · exact .inl (ht k (by omega))

/-- **The extra values.** -/
theorem On.extra (h : On C T B 73 R m) (hC : C.Alb) (hT : RtAt C.code C.base B rootW rootT) (hB : B = C.A + 4 * 1708) (hd : ∀ c, C.RX c → C.D c) (hn : ∀ c, ¬ C.W c) :
    Rch C.code C.base (fun m' => ∃ R', On C (fun c => T c ∨ C.RX c) B 94 R' m') m := by
  have w : (Ex.add (.sar (.ld (.mem 0) (.add (.k 268435600) (.x 41)) 8) 1) (.k 18446744073709551615)).w (Vl.at B C.z m.mem R) = C.xw := by
    show sarW (readZ m.mem (268435600 + C.z.1) 8) 1 + 18446744073709551615 = _; rw [h.rd hC.ok hC.kx]; rfl
  have oX : OffE Oth.D (Vl.at B C.z m.mem R) [(.add (.k 268435600) (.x 41), 8)] := off_w rfl (hC.dw hC.kx) off_nil
  have none : C.xn = 0 → ∀ c, T c ∨ C.RX c → T c := fun e c q => q.elim id fun ⟨i, hi, _⟩ => by omega
  cases a : slt 0 C.xw with
  | false =>
    exact (h.runQ rtX0 rtX0T hT (by decide) (al_mem (q_s (a := .k 0) rfl w a) nofun) oX).mono fun m1 h1 => ⟨_, h1.mono (none (by unfold Rcx.xn nn; rw [a]; split <;> rfl))⟩
  | true =>
    cases b : slt 16 C.xw with
    | true =>
      exact (h.runQ rtX1 rtX1T hT (by decide) (al_mem (q_s (a := .k 0) rfl w a) (al_mem (q_s (a := .k 16) rfl w b) nofun)) oX).mono fun m1 h1 => ⟨_, h1.mono (none (by unfold Rcx.xn; rw [b]; rfl))⟩
    | false =>
      have e : C.xn = C.xw.toNat := (ite_eq_right (by rw [b]; exact Bool.false_ne_true)).trans (ite_eq_left a)
      have q := slt0 a
      have le : C.xw.toNat ≤ 16 := by
        rw [slt_lt (by decide) q.2] at b; have := of_decide_eq_false b; exact Nat.le_of_not_lt this
      refine (h.runQ rtX2 rtX2T hT (by decide) (al_mem (q_s (a := .k 0) rfl w a) (al_mem (q_s (a := .k 16) rfl w b) nofun)) oX).trans fun m1 h1 => ?_
      exact On.xs hC.ok hT hB hd hn _ 0 T _ m1 (Nat.zero_add _) (by omega) h1 ((congrArg UInt64.toNat w).trans e.symm) (UInt64.add_zero _).symm nofun

/-- The bindings from the one at x9: `j + 1` are left. -/
theorem On.bs (ho : C.Ok) (hT : RtAt C.code C.base B rootW rootT) (hB : B = C.A + 4 * 1708) (hd : ∀ c, C.RB c → C.D c) (hn : ∀ c, ¬ C.W c) : ∀ (j i : Nat) (T : Nat → Prop) (R : Nat → UInt64) (m : A64proof.A),
    i + (j + 1) = C.hn → j + 1 < 2 ^ 63 → On C T B 117 R m → (R 26).toNat = j + 1 → R 9 = C.hs + UInt64.ofNat (16 * i) → (∀ k, k < i → T (C.hs + UInt64.ofNat (16 * k)).toNat) →
    Rch C.code C.base (fun m' => ∃ R', On C (fun c => T c ∨ C.RB c) B 122 R' m') m
  | j, i, T, R, m, hi, hj, h, h26, h9, ht => by
    refine (h.scan ho hT hB (by rfl) (c := (C.hs + UInt64.ofNat (16 * i)).toNat) (congrArg UInt64.toNat h9) (hd _ ⟨i, by omega, rfl⟩) (hn _)).trans fun m2 ⟨R2, h2, k2⟩ => ?_
    have b26 : (R2 26).toNat = j + 1 := by rw [k2.kp 26 (by decide)]; exact h26
    have b9 : R2 9 = C.hs + UInt64.ofNat (16 * i) := (k2.sm 9 (by decide)).trans h9
    have d := dec1 b26
    have ht' : ∀ k, k < i + 1 → T (C.hs + UInt64.ofNat (16 * k)).toNat ∨ (C.hs + UInt64.ofNat (16 * k)).toNat = (C.hs + UInt64.ofNat (16 * i)).toNat := fun k hk => by
      by_cases e : k = i
      · subst e; exact .inr rfl
      · exact .inl (ht k (by omega))
    have q : ∀ t, decide (0 < j) = t → (Cn.q (.sl (.k 0) (.add (.x 26) (.k 18446744073709551615))) t).holds (Vl.at B C.z m2.mem R2) := fun t e =>
      q_s (u := 0) (v := R2 26 + 18446744073709551615) rfl rfl (by rw [slt0_nat (by omega), d]; exact e)
    cases j with
    | zero =>
      refine (h2.runQ rtV4 rtV4T hT (by decide) (al_mem (q _ rfl) nofun) off_nil).mono fun m3 h3 => ⟨_, h3.mono fun c q => q.elim .inl ?_⟩
      rintro ⟨k, hk, rfl⟩; exact ht' k (by omega)
    | succ j =>
      refine (h2.runQ rtV3 rtV3T hT (by decide) (al_mem (q _ (dT (by omega))) nofun) off_nil).trans fun m3 h3 => ?_
      refine (On.bs ho hT hB hd hn j (i + 1) _ _ m3 (by omega) (by omega) h3 d ?_ ht').mono fun m4 ⟨R4, h4⟩ => ⟨R4, h4.mono fun c q => q.imp .inl id⟩
      show R2 9 + 16 = _
      rw [b9, show 16 * (i + 1) = 16 * i + 16 from rfl, UInt64.ofNat_add, ← UInt64.add_assoc]; rfl

/-- **The bindings.** -/
theorem On.binds (h : On C T B 94 R m) (hC : C.Alb) (hT : RtAt C.code C.base B rootW rootT) (hB : B = C.A + 4 * 1708) (hd : ∀ c, C.RB c → C.D c) (hn : ∀ c, ¬ C.W c) :
    Rch C.code C.base (fun m' => ∃ R', On C (fun c => T c ∨ C.RB c) B 122 R' m') m := by
  have ho := hC.ok
  have none : C.hn = 0 → ∀ c, T c ∨ C.RB c → T c := fun e c q => q.elim id fun ⟨i, hi, _⟩ => by omega
  have s1 : Rch C.code C.base (fun m' => ∃ R', (C.hb = 0 ∧ On C T B 122 R' m') ∨ (C.hb ≠ 0 ∧ R' 10 = C.hb ∧ On C T B 104 R' m')) m := by
    by_cases e : C.z.1 = 0
    · have q1 := q_e (ρ := Vl.at B C.z m.mem R) true (a := .x 41) (b := .k 0) (u := C.z.1) (v := 0) rfl rfl (dT e)
      have oW : OffE Oth.D (Vl.at B C.z m.mem R) [(.k 268438880, 8)] := off_w rfl (hC.dw (hC.kd e)) off_nil
      have w : (Ex.shl (.shr (.ld (.mem 0) (.k 268438880) 8) 8) 8).w (Vl.at B C.z m.mem R) = C.hb := by
        show readZ m.mem 268438880 8 >>> 8 <<< 8 = _; rw [h.rd ho (hC.kd e)]; unfold Rcx.hb; rw [ite_eq_left e]
      by_cases f : C.hb = 0
      · exact (h.runQ rtW1 rtW1T hT (by decide) (al_mem q1 (al_mem (q_e true w rfl (dT f)) nofun)) oW).mono fun m1 h1 => ⟨_, .inl ⟨f, h1⟩⟩
      · exact (h.runQ rtW2 rtW2T hT (by decide) (al_mem q1 (al_mem (q_e false w rfl (dF f)) nofun)) oW).mono fun m1 h1 => ⟨_, .inr ⟨f, w, h1⟩⟩
    · have w : C.hb = C.z.1 := ite_eq_right e
      exact (h.runQ rtW0 rtW0T hT (by decide) (al_mem (q_e (a := .x 41) (b := .k 0) (u := C.z.1) (v := 0) false rfl rfl (dF e)) nofun) off_nil).mono fun m1 h1 => ⟨_, .inr ⟨by rw [w]; exact e, w.symm, h1⟩⟩
  refine s1.trans fun m1 ⟨R1, h1⟩ => ?_
  rcases h1 with ⟨f, h1⟩ | ⟨f, e10, h1⟩
  · exact .done ⟨_, h1.mono (none (ite_eq_left f))⟩
  have w : (Ex.sar (.ld (.mem 0) (.add (.add (.k 268435456) (.x 10)) (.k 3160)) 8) 1).w (Vl.at B C.z m1.mem R1) = C.hw := by
    show sarW (readZ m1.mem (268435456 + R1 10 + 3160) 8) 1 = _; rw [e10, h1.rd ho (hC.kc f)]; rfl
  have en : C.hn = nn C.hw := ite_eq_right f
  have oV : OffE Oth.D (Vl.at B C.z m1.mem R1) [(.add (.add (.k 268435456) (.x 10)) (.k 3160), 8)] := off_w (by show 268435456 + R1 10 + 3160 = _; rw [e10]) (hC.dw (hC.kc f)) off_nil
  cases a : slt 0 C.hw with
  | false => exact (h1.runQ rtV0 rtV0T hT (by decide) (al_mem (q_s (a := .k 0) rfl w a) nofun) oV).mono fun m2 h2 => ⟨_, h2.mono (none (by rw [en]; unfold nn; rw [a]; rfl))⟩
  | true =>
    have q := slt0 a
    have en : C.hn = C.hw.toNat := by rw [en]; unfold nn; rw [a]; rfl
    have w' : (Ex.sar (.ld (.mem 0) (.add (.add (.k 268435456) (.x 10)) (.k 3168)) 8) 1).w (Vl.at B C.z m1.mem R1) = sarW (C.r (268435456 + C.hb + 3168)) 1 := by
      show sarW (readZ m1.mem (268435456 + R1 10 + 3168) 8) 1 = _; rw [e10, h1.rd ho (hC.ke (by omega))]
    have oV2 : OffE Oth.D (Vl.at B C.z m1.mem R1) [(.add (.add (.k 268435456) (.x 10)) (.k 3160), 8), (.add (.add (.k 268435456) (.x 10)) (.k 3168), 8)] :=
      off_app (l := [_]) oV (off_w (by show 268435456 + R1 10 + 3168 = _; rw [e10]) (hC.dw (hC.ke (by omega))) off_nil)
    obtain ⟨j, hj⟩ : ∃ j, C.hn = j + 1 := ⟨C.hn - 1, by omega⟩
    have s2 : Rch C.code C.base (fun m' => ∃ R', On C T B 117 R' m' ∧ R' 26 = C.hw ∧ R' 9 = C.hs) m1 := by
      unfold Rcx.hs
      by_cases g : sarW (C.r (268435456 + C.hb + 3168)) 1 = 0
      · rw [ite_eq_left g]
        refine (h1.runQ rtV1 rtV1T hT (by decide) (al_mem (q_s (a := .k 0) rfl w a) (al_mem (q_e true w' rfl (dT g)) nofun)) oV2).mono fun m2 h2 => ⟨_, h2, w, ?_⟩
        show 268435456 + R1 10 + 3192 = _; rw [e10]
      · rw [ite_eq_right g]
        exact (h1.runQ rtV2 rtV2T hT (by decide) (al_mem (q_s (a := .k 0) rfl w a) (al_mem (q_e false w' rfl (dF g)) nofun)) oV2).mono fun m2 h2 => ⟨_, h2, w, congrArg (· + (8 : UInt64)) w'⟩
    refine s2.trans fun m2 ⟨R2, h2, e26, e9⟩ => ?_
    exact On.bs ho hT hB hd hn j 0 T R2 m2 (by omega) (by omega) h2 (by rw [e26]; omega) (by rw [e9]; exact (UInt64.add_zero _).symm) nofun

theorem On0.next {pc B' pc' : Nat} (h : On0 C T B pc R m) (e : B + 4 * pc = B' + 4 * pc') : On0 C T B' pc' R m := ⟨h.rs, h.cx, h.hsp, h.r18, ⟨by rw [← e]; exact h.pt.pc, h.pt.reg, h.pt.mem, h.pt.fx⟩⟩

/-- **No old space.** -/
theorem On0.gap (h : On0 C T B 0 R m) (hC : C.Alb) (hT : RtAt C.code C.base B gapW gapT) : Rch C.code C.base (fun m' => ∃ R', On0 C T B 361 R' m') m := by
  have ho := hC.ok
  have s1 : Rch C.code C.base (fun m' => ∃ R', On0 C T B 23 R' m' ∧ R' 16 = C.rb) m := by
    rcases hC.ask (h.kM hC) B R with ⟨q, o, e⟩ | ⟨q, o, w⟩
    · exact (h.runQ gpA0 gpA0T hT (by decide) q o).mono fun m1 h1 => ⟨_, h1.1, e.symm⟩
    · exact (h.runQ gpA1 gpA1T hT (by decide) q o).mono fun m1 h1 => ⟨_, h1.1, w⟩
  refine s1.trans fun m1 ⟨R1, h1, e16⟩ => ?_
  by_cases e : R1 16 = 268435520
  · refine (h1.runQ gpB1 gpB1T hT (by decide) (al_mem (q_e (a := .x 16) (u := R1 16) true rfl rfl (dT e)) (al_mem (q_e (u := 0) true ?_ rfl rfl) nofun)) (off_w rfl (hC.dw hC.ko) off_nil)).mono fun m2 h2 => ⟨_, h2.1⟩
    show sarW (readZ m1.mem 268438728 8) 1 = 0
    rw [show readZ m1.mem 268438728 8 = 0 from (h1.rd ho hC.ko).trans (hC.old (e16.symm.trans e))]; decide
  · exact (h1.runQ gpB0 gpB0T hT (by decide) (al_mem (q_e (a := .x 16) (u := R1 16) false rfl rfl (dF e)) nofun) off_nil).mono fun m2 h2 => ⟨_, h2.1⟩

/-- What the roots and the loop leave. -/
structure Ended (C : Rcx) (L : List Ob) (S : Nat → Prop) (p : Nat) (M : Nat → UInt8) : Prop where
  inv : Inv C.G C.M0 L S p M
  cur : Cur C.M0 L S p
  rt : ∀ c, C.D c → ¬ C.W c → Sc C.G C.M0 L (C.r (UInt64.ofNat c)) (read64 M (UInt64.ofNat c))
  rest : ∀ a, ¬ C.G.H a → ¬ C.G.In a → ¬ SB C.sp a → (∀ c, C.D c → ¬ (c ≤ a ∧ a < c + 8)) → M a = C.M0 a

/-- **The loop, from the roots on.** -/
theorem On0.loop (h : On0 C T (C.A + 4 * 2487) 0 R m) (hT : RtAt C.code C.base (C.A + 4 * 2487) loopW loopT) (ho : C.Ok) (hall : ∀ c, C.D c → ¬ C.W c → T c) :
    Rch C.code C.base (fun m' => ∃ L S p R', Ended C L S p m'.mem ∧ Cpx C.code C.base C.A C.G C.sp m'.mem R' ∧ (R' 31).toNat = C.sp ∧ (R' 21).toNat = p ∧ (R' 26).toNat = p ∧ R' 1 = 0 ∧ R' 18 = C.x18 ∧
      Pt (C.A + 4 * 2487) C.z 100 m'.mem R' m') m := by
  obtain ⟨L, p, hR, hp⟩ := h.rs
  have hC : Cur C.M0 L (fun _ => False) C.G.ts := fun o ho i _ => ⟨False.elim, fun q => by have := (hR.inv.lay.le.2 o ho).1; omega⟩
  refine (lp_all ⟨h.cx, hT, rfl, h.hsp, hp, hR.inv, hC⟩ ho.wf h.pt).mono fun m1 ⟨L1, S', p', R', i, c, l, ag, pp, e1, kk, e26, H⟩ => ?_
  refine ⟨_, _, p', R', ⟨i, c, fun c hd hn => ?_, fun a h1 h2 h3 h4 => (ag a h1 h2 h3).trans (hR.rest a h1 h2 h3 h4)⟩, l.cx, l.hsp, l.hp, e26, e1, (kk 18 (by decide)).trans h.r18, H⟩
  have r := ho.rt c hd
  rw [rd_agree (M' := m.mem) (Nat.le_of_lt r.2.1) fun b h1 h2 => by
    have := r.2.2 (b - c) (by omega); rw [show c + (b - c) = b by omega] at this
    exact ag b this.1 this.2.1 this.2.2.2]
  exact ((hR.rt c hd hn).1 (hall c hd hn)).mono fun _ => List.mem_append_left _

omit [Oth] in
/-- Before anything is copied. -/
theorem Inv.init {G : Geo} {M0 : Nat → UInt8} : Inv G M0 [] (fun _ => False) G.ts M0 where
  lay := rfl
  src := nofun
  nd := .nil
  bit k z _ _ := by simp
  fwd := nofun
  old _ _ _ := rfl
  wd := nofun
  sc := nofun
  liv := nofun

/-- The same, but that all the roots are the program's: so it is until the collector uses its four words, which is after the caller's own roots. -/
def Rcx.nW (C : Rcx) : Rcx := { C with W := fun _ => False }
theorem Rcx.Ok.nW (h : C.Ok) : C.nW.Ok := ⟨h.ok, h.wf, h.stk, h.kp, h.rt, h.k1, h.k2, h.k3, h.lv, h.oH, h.oI, h.oS, h.oK, h.oD, h.oR⟩
theorem Rcx.Alb.nW (h : C.Alb) : C.nW.Alb :=
  { ok := h.ok.nW, look := h.look.elim (fun q => .inl ⟨q.gate, q.reg, q.rb⟩) fun q => .inr ⟨q.gate, q.v0, q.v1, q.v2, q.n0⟩, kg := h.kg, kr := h.kr, kt := fun q => h.kt ⟨q.gate, q.v0, q.v1, q.v2, q.n0⟩, ks := h.ks
    kz := h.kz.imp id fun q => ⟨q.1, id⟩, kx := h.kx, kd := h.kd, kc := h.kc, ke := h.ke, ko := h.ko, old := h.old, dx := fun c q => ⟨(h.dx c q).1, id⟩ }
/-- What is so of all the roots is so of those that count. -/
theorem On.ofW (h : On C.nW T B pc R m) : On C T B pc R m :=
  ⟨⟨let ⟨L, p, r, e⟩ := h.rs; ⟨L, p, ⟨r.inv, r.rest, fun c hd _ => r.rt c hd id⟩, e⟩, h.cx, h.hsp, h.r18, h.pt⟩, h.sb⟩

/-- **From the first root to the end of the loop.** -/
theorem roots_ok (hC : C.All) (hc : C.Code) (hr : Rg C.G R) (hA : C.G.At C.M0) (h21 : (R 21).toNat = C.G.ts) (h31 : (R 31).toNat = C.sp) (h23 : (R 23).toNat = C.sb) (h18 : R 18 = C.x18) (H : Pt (C.A + 4 * 1708) C.z 0 C.M0 R m) :
    Rch C.code C.base (fun m' => ∃ L S p R', Ended C L S p m'.mem ∧ Cpx C.code C.base C.A C.G C.sp m'.mem R' ∧ (R' 31).toNat = C.sp ∧ (R' 21).toNat = p ∧ (R' 26).toNat = p ∧ R' 1 = 0 ∧ R' 18 = C.x18 ∧
      Pt (C.A + 4 * 2487) C.z 100 m'.mem R' m') m := by
  have ho := hC.ok
  have em := H.mem
  have h0 : On C (fun _ => False) (C.A + 4 * 1708) 0 R m := ⟨⟨⟨[], C.G.ts, by rw [em]; exact ⟨.init, fun _ _ _ _ _ => rfl, fun _ _ _ => ⟨False.elim, .inl rfl⟩⟩, h21⟩,
    by rw [em]; exact ⟨hc.s, ho.ok, hr, hA, ho.stk, ho.dj⟩, h31, h18, H.me⟩, h23⟩
  refine (h0.start hC hc.r).trans fun m1 ⟨R1, h1, a26⟩ => ?_
  refine (On.stack ho hc.r rfl (fun c q => (hC.rt c).mpr (.inl q)) hC.nw _ 0 _ R1 m1 (Nat.le_refl _) h1 a26 nofun).trans fun m2 ⟨R2, h2⟩ => ?_
  refine (h2.fixed ho hc.r rfl (fun c q => (hC.rt c).mpr (.inr (.inl q))) hC.nw).trans fun m3 ⟨R3, h3⟩ => ?_
  refine (h3.extra hC.toAlb hc.r rfl (fun c q => (hC.rt c).mpr (.inr (.inr (.inl q)))) hC.nw).trans fun m4 ⟨R4, h4⟩ => ?_
  refine (h4.binds hC.toAlb hc.r rfl (fun c q => (hC.rt c).mpr (.inr (.inr (.inr q)))) hC.nw).trans fun m5 ⟨R5, h5⟩ => ?_
  have e31 : R5 31 = UInt64.ofNat C.sp := of_n h5.hsp
  refine (h5.runQ rtZ rtZT hc.r (by decide) (al_mem (q_e (u := 0) true (by show readZ m5.mem (R5 31 + 16) 8 = 0; rw [e31]; exact h5.rd0 ho hC.kz hC.z0) rfl rfl) nofun) (off_w (by show R5 31 + 16 = _; rw [e31]) hC.dz off_nil)).trans fun m6 h6 => ?_
  refine ((h6.toOn0.next (B' := C.A + 4 * 2126) (pc' := 0) (by omega)).gap hC.toAlb hc.g).trans fun m7 ⟨R7, h7⟩ => ?_
  refine (h7.next (B' := C.A + 4 * 2487) (pc' := 0) (by omega)).loop hc.l ho fun c hd _ => ?_
  rcases (hC.rt c).mp hd with q | q | q | q
  · exact .inl (.inl (.inl (.inr q)))
  · exact .inl (.inl (.inr q))
  · exact .inl (.inr q)
  · exact .inr q
end
end A64proof.Gcr
