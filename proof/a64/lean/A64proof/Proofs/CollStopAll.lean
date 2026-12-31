import A64proof.Proofs.CollStopWk

/-!
# Every root, with the other threads stopped

`Rcx.Als`: what must be so of memory when the first root is looked at.  `roots_stopped`: from the first root to the end of the scan loop, and what is left is `Ended`, as without other threads: each word of
theirs that is a root (`Rcx.Oth`) has become what it should.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- The thread table's part with the records and what the collector notes. -/
def Rcx.tb (C : Rcx) : UInt64 := C.da + 0x13000
/-- The word `d` of record `k`, from the table: 360 what it does, 368 its SP, 376 where its stack begins, 312 how far its window is from the first one. -/
def Rcx.rw_ (C : Rcx) (k : Nat) (d : UInt64) : UInt64 := UInt64.ofNat (128 * k) + C.tb + d
/-- Record `k` is that of a thread that has been stopped: not the caller's, not free, and it does not run by itself. -/
def Rcx.act (C : Rcx) (k : Nat) : Prop := (UInt64.ofNat k + 1) <<< (1 : Nat).toUInt64 ≠ C.tok ∧ C.r (C.rw_ k 360) ≠ 0 ∧ C.r (C.rw_ k 360) ≠ 3
instance {C : Rcx} {k : Nat} : Decidable (C.act k) := by unfold Rcx.act; infer_instance
def Rcx.win (C : Rcx) (k : Nat) : UInt64 := C.r (C.rw_ k 312)
/-- Its roots: its stack from its SP on, the values in its window, its bindings. -/
def Rcx.RT (C : Rcx) (k c : Nat) : Prop :=
  (∃ i, c = (C.r (C.rw_ k 368)).toNat + 8 * i ∧ c < (C.r (C.rw_ k 376)).toNat) ∨ (C.at_ (C.win k)).RX c ∨ (C.at_ (C.win k)).RB c

/-- The pieces that have been carved out for them: how many, the first word of one's description, from where to where it is in use (0 if not). -/
def Rcx.np (C : Rcx) : Nat := (C.r (C.tb + 96)).toNat
def Rcx.pw (C : Rcx) (j : Nat) : UInt64 := C.r (C.tb + 88) + 40960 + UInt64.ofNat j <<< (6 : Nat).toUInt64
def Rcx.ps (C : Rcx) (j : Nat) : UInt64 := sarW (C.r (C.pw j)) 1
def Rcx.pe (C : Rcx) (j : Nat) : UInt64 := sarW (C.r (C.pw j + 48)) 1
/-- The lock arena is looked at if it is not being emptied, and has begun. -/
def Rcx.anA (C : Rcx) : Prop := C.r (C.tb + 136) = 0 ∧ C.r (C.r (C.tb + 88) + 48128) ≠ 0

/-- The roots of the others; `PL j` are the objects of piece `j`, `AL` those of the arena. -/
def Rcx.Oth (C : Rcx) (PL : Nat → List Ob) (AL : List Ob) (c : Nat) : Prop :=
  (∃ k, k < 16 ∧ C.act k ∧ C.RT k c) ∨ (∃ j, j < C.np ∧ C.ps j ≠ 0 ∧ C.RO (PL j) c) ∨ (C.anA ∧ C.RO AL c)

/-- What must be so of memory when the first root is looked at, the other threads stopped. -/
structure Rcx.Als [_root_.A64proof.Gcr.Oth] (C : Rcx) (PL : Nat → List Ob) (AL : List Ob) : Prop extends C.Alb where
  lt : C.sp + 56 < 2 ^ 64
  ws : ∀ c, C.W c ↔ ∃ j, j < 4 ∧ c = (C.sw j).toNat
  /-- the collector's three words, and none of them looks like a pointer -/
  f0 : (C.Kw (UInt64.ofNat C.sp) ∨ (C.D (UInt64.ofNat C.sp).toNat ∧ ¬ C.W (UInt64.ofNat C.sp).toNat)) ∧ C.r (UInt64.ofNat C.sp) = C.tb ∧ ∀ x k, ¬ Isp C.G C.M0 C.tb x k
  f1 : (C.Kw (UInt64.ofNat C.sp + 8) ∨ (C.D (UInt64.ofNat C.sp + 8).toNat ∧ ¬ C.W (UInt64.ofNat C.sp + 8).toNat)) ∧ C.r (UInt64.ofNat C.sp + 8) = C.tok ∧ ∀ x k, ¬ Isp C.G C.M0 C.tok x k
  f2 : C.r (UInt64.ofNat C.sp + 16) = 1 ∧ ∀ x k, ¬ Isp C.G C.M0 1 x k
  /-- the caller's record says where its stack begins -/
  own : C.Kw (C.cpu <<< (6 : Nat).toUInt64 + C.tb + 376) ∧ (C.r (C.cpu <<< (6 : Nat).toUInt64 + C.tb + 376)).toNat = C.sb
  /-- the others' records, and the words that say where their roots are -/
  rs : ∀ k, k < 16 → C.Kw (C.rw_ k 360)
  rc : ∀ k, k < 16 → C.act k → C.Kw (C.rw_ k 368) ∧ C.Kw (C.rw_ k 376) ∧ C.Kw (C.rw_ k 312) ∧ C.Kw (268435600 + C.win k) ∧ (C.win k = 0 → C.Kw 268438880) ∧
    ((C.at_ (C.win k)).hb ≠ 0 → C.Kw (268435456 + (C.at_ (C.win k)).hb + 3160)) ∧ (0 < (C.at_ (C.win k)).hn → C.Kw (268435456 + (C.at_ (C.win k)).hb + 3168))
  /-- the pieces are filled with objects as far as they are in use, and so is the arena -/
  pn : C.Kw (C.tb + 96) ∧ C.Kw (C.tb + 88)
  pk : ∀ j, j < C.np → C.Kw (C.pw j) ∧ (C.ps j ≠ 0 → C.Kw (C.pw j + 48) ∧ C.Wlk (C.ps j).toNat (PL j) (C.pe j).toNat)
  ak : C.Kw (C.tb + 136) ∧ (C.r (C.tb + 136) = 0 → C.Kw (C.r (C.tb + 88) + 48128)) ∧
    (C.anA → C.Kw (C.r (C.tb + 88) + 48136) ∧ C.Wlk (C.r (C.r (C.tb + 88) + 48128)).toNat AL (C.r (C.r (C.tb + 88) + 48136)).toNat)
  /-- the others' roots are none of the collector's words -/
  nw : ∀ c, C.Oth PL AL c → ¬ C.W c
  rt : ∀ c, C.D c ↔ C.RS c ∨ c ∈ fixR ∨ C.RX c ∨ C.RB c ∨ C.W c ∨ C.Oth PL AL c
  wr : ∀ c, C.W c → ∀ i, i < 8 → ¬ _root_.A64proof.Gcr.Oth.R (c + i) := by exact fun _ _ _ _ => _root_.A64proof.Gcr.Oth.Nr.r _

/-- Where the pieces of code are. -/
structure Rcx.StrC (C : Rcx) : Prop where
  r : RtAt C.code C.base (C.A + 4 * 1833) recW recT
  a : RtAt C.code C.base (C.A + 4 * 1921) wkAW wkAT
  n : RtAt C.code C.base (C.A + 4 * 2022) arnW arnT
  b : RtAt C.code C.base (C.A + 4 * 2026) wkBW wkBT

section
variable {C : Rcx} {T : Nat → Prop} {B pc : Nat} {R : Nat → UInt64} {m : A64proof.A} {V : Nat → UInt64} {PL : Nat → List Ob} {AL : List Ob}
variable [_root_.A64proof.Gcr.Oth]

theorem Rcx.Als.wok (hC : C.Als PL AL) : C.Wok := ⟨hC.ok, hC.lt, hC.ws, fun c h => (hC.rt c).mpr (.inr (.inr (.inr (.inr (.inl h))))), hC.wr⟩
theorem Rcx.Als.od (hC : C.Als PL AL) {c : Nat} (h : C.Oth PL AL c) : C.D c ∧ ¬ C.W c := ⟨(hC.rt c).mpr (.inr (.inr (.inr (.inr (.inr h))))), hC.nw c h⟩

/-- The collector's words, read. -/
theorem On0.q0 (h : On0 C T B pc R m) (hC : C.Als PL AL) : readZ m.mem (R 31) 8 = C.tb := by
  rw [show R 31 = UInt64.ofNat C.sp from of_n h.hsp]; exact (h.rdn hC.ok hC.f0.1 (by rw [hC.f0.2.1]; exact hC.f0.2.2)).trans hC.f0.2.1
theorem On0.q1 (h : On0 C T B pc R m) (hC : C.Als PL AL) : readZ m.mem (R 31 + 8) 8 = C.tok := by
  rw [show R 31 = UInt64.ofNat C.sp from of_n h.hsp]; exact (h.rdn hC.ok hC.f1.1 (by rw [hC.f1.2.1]; exact hC.f1.2.2)).trans hC.f1.2.1
theorem On0.q2 (h : On0 C T B pc R m) (hC : C.Als PL AL) : readZ m.mem (R 31 + 16) 8 = 1 := by
  rw [show R 31 = UInt64.ofNat C.sp from of_n h.hsp]; exact (h.rdn hC.ok hC.kz (by rw [hC.f2.1]; exact hC.f2.2)).trans hC.f2.1

/-- The places of the collector's words. -/
theorem On0.o0 (h : On0 C T B pc R m) (hC : C.Als PL AL) {l : List (Ex × Nat)} (h' : OffE Oth.D (Vl.at B C.z m.mem R) l) : OffE Oth.D (Vl.at B C.z m.mem R) ((.x 31, 8) :: l) :=
  off_w (a := UInt64.ofNat C.sp) (of_n h.hsp) (hC.ok.nW' hC.f0.1) h'
theorem On0.o1 (h : On0 C T B pc R m) (hC : C.Als PL AL) {l : List (Ex × Nat)} (h' : OffE Oth.D (Vl.at B C.z m.mem R) l) : OffE Oth.D (Vl.at B C.z m.mem R) ((.add (.x 31) (.k 8), 8) :: l) :=
  off_w (a := UInt64.ofNat C.sp + 8) (congrArg (· + (8 : UInt64)) (of_n h.hsp)) (hC.ok.nW' hC.f1.1) h'
theorem On0.o2 (h : On0 C T B pc R m) (hC : C.Als PL AL) {l : List (Ex × Nat)} (h' : OffE Oth.D (Vl.at B C.z m.mem R) l) : OffE Oth.D (Vl.at B C.z m.mem R) ((.add (.x 31) (.k 16), 8) :: l) :=
  off_w (a := UInt64.ofNat C.sp + 16) (congrArg (· + (16 : UInt64)) (of_n h.hsp)) hC.toAlb.dz h'

/-- **To the caller's own stack**, which begins where its record says. -/
theorem On0.start (h : On0 C T B 0 R m) (hC : C.Als PL AL) (hT : RtAt C.code C.base B rootW rootT) : Rch C.code C.base (fun m' => ∃ R', On C T B 43 R' m' ∧ (R' 26).toNat = C.st ∧ m'.mem = m.mem) m := by
  have ho := hC.ok; have HC := hC.toAlb
  have s1 : Rch C.code C.base (fun m' => ∃ R', On0 C T B 23 R' m' ∧ R' 17 = C.rb ∧ m'.mem = m.mem) m := by
    rcases HC.ask (h.kM HC) B R with ⟨q, o, e⟩ | ⟨q, o, w⟩
    · exact (h.runQ rtG0 rtG0T hT (by decide) q o).mono fun m1 h1 => ⟨_, h1.1, e.symm, h1.2⟩
    · exact (h.runQ rtG1 rtG1T hT (by decide) q o).mono fun m1 h1 => ⟨_, h1.1, w, h1.2⟩
  refine s1.trans fun m1 ⟨R1, h1, e17, m17⟩ => ?_
  have z : (Cn.q (.eq (.ld (.mem 0) (.add (.x 31) (.k 16)) 8) (.k 0)) false).holds (Vl.at B C.z m1.mem R1) := q_e (u := 1) (v := 0) false (h1.q2 hC) rfl (by decide)
  have w : (Ex.sar (.ld (.mem 0) (.add (.x 17) (.k 40)) 8) 1).w (Vl.at B C.z m1.mem R1) = C.stw := by
    show sarW (readZ m1.mem (R1 17 + 40) 8) 1 = _; rw [e17, h1.rd ho hC.ks]; rfl
  have wo : (Ex.add (.add (.shl (.add (.ld (.mem 0) (.add (.x 31) (.k 8)) 8) (.k 18446744073709551614)) 6) (.ld (.mem 0) (.x 31) 8)) (.k 376)).w (Vl.at B C.z m1.mem R1) = C.cpu <<< (6 : Nat).toUInt64 + C.tb + 376 := by
    show (readZ m1.mem (R1 31 + 8) 8 + 18446744073709551614) <<< (6 : Nat).toUInt64 + readZ m1.mem (R1 31) 8 + 376 = _
    rw [h1.q0 hC, h1.q1 hC, show C.tok + 18446744073709551614 = C.cpu by unfold Rcx.tok; rw [UInt64.add_assoc]; exact UInt64.add_zero _]
  have oB : OffE Oth.D (Vl.at B C.z m1.mem R1) [(.add (.x 31) (.k 16), 8), (.x 31, 8), (.add (.x 31) (.k 8), 8),
      (.add (.add (.shl (.add (.ld (.mem 0) (.add (.x 31) (.k 8)) 8) (.k 18446744073709551614)) 6) (.ld (.mem 0) (.x 31) 8)) (.k 376), 8), (.add (.x 17) (.k 40), 8)] :=
    h1.o2 hC (h1.o0 hC (h1.o1 hC (off_w wo (ho.nK hC.own.1) (off_w (congrArg (· + (40 : UInt64)) e17) (ho.nK hC.ks) off_nil))))
  have w23 : (Ex.ld (.mem 0) (.add (.add (.shl (.add (.ld (.mem 0) (.add (.x 31) (.k 8)) 8) (.k 18446744073709551614)) 6) (.ld (.mem 0) (.x 31) 8)) (.k 376)) 8).w (Vl.at B C.z m1.mem R1) = UInt64.ofNat C.sb := by
    show readZ m1.mem (Ex.w _ _) 8 = _
    rw [wo, h1.rd ho hC.own.1]
    exact of_n hC.own.2
  have sbl : C.sb < 2 ^ 64 := by rw [← hC.own.2]; exact u64 _
  have w9 : (Ex.sub (.ld (.mem 0) (.add (.add (.shl (.add (.ld (.mem 0) (.add (.x 31) (.k 8)) 8) (.k 18446744073709551614)) 6) (.ld (.mem 0) (.x 31) 8)) (.k 376)) 8)
      (.sar (.ld (.mem 0) (.add (.x 17) (.k 40)) 8) 1)).w (Vl.at B C.z m1.mem R1) = UInt64.ofNat C.sb - C.stw := by rw [Ex.w_sub, w, w23]
  have s23 := (congrArg UInt64.toNat w23).trans (on sbl)
  unfold Rcx.st
  by_cases e : C.stw = 0
  · rw [ite_eq_left e]
    exact (h1.runQ rtB3 rtB3T hT (by decide) (al_mem z (al_mem (q_e true w rfl (dT e)) nofun)) oB).mono fun m2 h2 => ⟨_, ⟨h2.1, s23⟩, h1.hsp, h2.2.trans m17⟩
  · rw [ite_eq_right e]
    have z2 := q_e false w (b := .k 0) rfl (dF e)
    by_cases l : 16777216 < (UInt64.ofNat C.sb - C.stw).toNat
    · rw [ite_eq_left l]
      exact (h1.runQ rtB5 rtB5T hT (by decide) (al_mem z (al_mem z2 (al_mem (q_lt (a := .k 16777216) rfl (congrArg UInt64.toNat w9) (dT l)) nofun))) oB).mono fun m2 h2 => ⟨_, ⟨h2.1, s23⟩, s23, h2.2.trans m17⟩
    · rw [ite_eq_right l]
      exact (h1.runQ rtB4 rtB4T hT (by decide) (al_mem z (al_mem z2 (al_mem (q_lt (a := .k 16777216) rfl (congrArg UInt64.toNat w9) (dF l)) nofun))) oB).mono fun m2 h2 => ⟨_, ⟨h2.1, s23⟩, congrArg UInt64.toNat w, h2.2.trans m17⟩

/-- Nothing has been written: the collector's four words are still what the caller left there, and are roots like any others. -/
theorem On.toW (h : On C (fun _ => False) B pc R m) (e : m.mem = C.M0) : On C.nW (fun _ => False) B pc R m :=
  ⟨⟨let ⟨L, p, r, q⟩ := h.rs; ⟨L, p, ⟨r.inv, r.rest, fun _ _ _ => ⟨False.elim, .inl (by rw [e]; rfl)⟩⟩, q⟩, h.cx, h.hsp, h.r18, h.pt⟩, h.sb⟩

/-- **One record**, and to the next. -/
theorem Os.record (hC : C.Als PL AL) (hc : C.StrC) {k : Nat} (hk : k < 16) (h : Os C V T (C.A + 4 * 1833) 1 R m) (hv : V 0 = UInt64.ofNat k) :
    Rch C.code C.base (fun m' => ∃ R' V', Os C V' (fun c => T c ∨ (C.act k ∧ C.RT k c)) (C.A + 4 * 1833) 1 R' m' ∧ V' 0 = UInt64.ofNat (k + 1)) m := by
  have ho := hC.ok; have hW := hC.wok
  obtain ⟨k7, k1⟩ := k7 k hk
  have v0 : (Ex.ld (.mem 0) (.add (.x 31) (.k 24)) 8).w (Vl.at (C.A + 4 * 1833) C.z m.mem R) = UInt64.ofNat k := (h.rw (j := 0) (by decide)).trans hv
  have b : (Ex.ld (.mem 0) (.x 31) 8).w (Vl.at (C.A + 4 * 1833) C.z m.mem R) = C.tb := h.q0 hC
  have v0' : (Ex.add (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) (.k 1)).w (Vl.at (C.A + 4 * 1833) C.z m.mem R) = UInt64.ofNat (k + 1) := (congrArg (· + 1) v0).trans k1
  have ea : ∀ d, (Ex.add (.add (.shl (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) 7) (.ld (.mem 0) (.x 31) 8)) (.k d)).w (Vl.at (C.A + 4 * 1833) C.z m.mem R) = C.rw_ k d := fun d => by
    show (Ex.w _ _) <<< (7 : Nat).toUInt64 + Ex.w _ _ + d = _; rw [v0, b, k7]; rfl
  have c0 : (Cn.q (.lt (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) (.k 16)) true).holds (Vl.at (C.A + 4 * 1833) C.z m.mem R) := q_lt (congrArg UInt64.toNat v0) (v := 16) rfl (dT (by rw [on (by omega)]; exact hk))
  have c1 : ∀ t, decide ((UInt64.ofNat k + 1) <<< (1 : Nat).toUInt64 = C.tok) = t →
      (Cn.q (.eq (.shl (.add (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) (.k 1)) 1) (.ld (.mem 0) (.add (.x 31) (.k 8)) 8)) t).holds (Vl.at (C.A + 4 * 1833) C.z m.mem R) := fun t ht =>
    q_e t (congrArg (fun w => (w + 1) <<< (1 : Nat).toUInt64) v0) (h.q1 hC) ht
  have kw := hC.rs k hk
  have st : (Ex.ld (.mem 0) (.add (.add (.shl (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) 7) (.ld (.mem 0) (.x 31) 8)) (.k 360)) 8).w (Vl.at (C.A + 4 * 1833) C.z m.mem R) = C.r (C.rw_ k 360) := by
    show readZ m.mem (Ex.w _ _) 8 = _; rw [ea, h.rd ho kw]
  have d0 := hW.dj kw (ea 360) h.r31 (j := 0) (by decide)
  have oA : OffE Oth.D (Vl.at (C.A + 4 * 1833) C.z m.mem R) [(.add (.x 31) (.k 24), 8), (.x 31, 8), (.add (.x 31) (.k 24), 8), (.add (.x 31) (.k 8), 8)] :=
    h.o hW 0 (by decide) (h.o0 hC (h.o hW 0 (by decide) (h.o1 hC off_nil)))
  have oR : OffE Oth.D (Vl.at (C.A + 4 * 1833) C.z m.mem R) [(.add (.x 31) (.k 24), 8), (.x 31, 8), (.add (.x 31) (.k 24), 8), (.add (.x 31) (.k 8), 8),
      (.add (.add (.shl (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) 7) (.ld (.mem 0) (.x 31) 8)) (.k 360), 8)] := off_app (l := [_, _, _, _]) oA (off_w (ea 360) (ho.nK kw) off_nil)
  let l : List (Nat × Ex × Ex) := [(0, .add (.x 31) (.k 24), .add (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) (.k 1))]
  have no : ¬ C.act k → ∀ {R' m'}, Os C (sets (Vl.at (C.A + 4 * 1833) C.z m.mem R) V l) T (C.A + 4 * 1833) 1 R' m' →
      ∃ R' V', Os C V' (fun c => T c ∨ (C.act k ∧ C.RT k c)) (C.A + 4 * 1833) 1 R' m' ∧ V' 0 = UInt64.ofNat (k + 1) := fun n _ _ h => ⟨_, _, h.mono fun c q => q.elim id fun q => absurd q.1 n, v0'⟩
  by_cases e1 : (UInt64.ofNat k + 1) <<< (1 : Nat).toUInt64 = C.tok
  · exact (h.runW hW rcO rcOT hc.r l (by decide) (by decide) (al_mem c0 (al_mem (c1 _ (dT e1)) nofun)) oA).mono fun m1 h1 => no (fun q => q.1 e1) h1
  by_cases e2 : C.r (C.rw_ k 360) = 0
  · exact (h.runW hW rcF rcFT hc.r l (by decide) (by decide) (al_mem c0 (al_mem (c1 _ (dF e1)) (al_mem d0 (al_mem (q_e true st rfl (dT e2)) nofun)))) oR).mono fun m1 h1 => no (fun q => q.2.1 e2) h1
  by_cases e3 : C.r (C.rw_ k 360) = 3
  · exact (h.runW hW rcR rcRT hc.r l (by decide) (by decide) (al_mem c0 (al_mem (c1 _ (dF e1)) (al_mem d0 (al_mem (q_e false st rfl (dF e2)) (al_mem (q_e true st rfl (dT e3)) nofun))))) oR).mono fun m1 h1 => no (fun q => q.2.2 e3) h1
  have ac : C.act k := ⟨e1, e2, e3⟩
  obtain ⟨k368, k376, k312, x1, x2, x3, x4⟩ := hC.rc k hk ac
  have D : ∀ c, C.RT k c → C.D c ∧ ¬ C.W c := fun c q => hC.od (.inl ⟨k, hk, ac, q⟩)
  refine (h.runW hW rcS rcST hc.r [(3, .add (.x 31) (.k 48), .ld (.mem 0) (.add (.add (.shl (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) 7) (.ld (.mem 0) (.x 31) 8)) (.k 312)) 8),
      (1, .add (.x 31) (.k 32), .ld (.mem 0) (.add (.add (.shl (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) 7) (.ld (.mem 0) (.x 31) 8)) (.k 376)) 8),
      (0, .add (.x 31) (.k 24), .add (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) (.k 1))] (by decide) (by decide)
    (al_mem c0 (al_mem (c1 _ (dF e1)) (al_mem d0 (al_mem (q_e false st rfl (dF e2)) (al_mem (q_e false st rfl (dF e3)) (al_mem (hW.dj k368 (ea 368) h.r31 (j := 0) (by decide)) (al_mem (hW.dj k376 (ea 376) h.r31 (j := 0) (by decide))
      (al_mem (hW.dj k312 (ea 312) h.r31 (j := 1) (by decide)) (al_mem (hW.dj k312 (ea 312) h.r31 (j := 0) (by decide)) nofun))))))))) 
    (off_app (l := [_, _, _, _, _]) oR (off_w (ea 368) (ho.nK k368) (off_w (ea 376) (ho.nK k376) (h.o hW 1 (by decide) (off_w (ea 312) (ho.nK k312) (h.o hW 3 (by decide) off_nil))))))).trans fun m1 h1 => ?_
  have rd : ∀ {d}, C.Kw (C.rw_ k d) → (Ex.ld (.mem 0) (.add (.add (.shl (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) 7) (.ld (.mem 0) (.x 31) 8)) (.k d)) 8).w (Vl.at (C.A + 4 * 1833) C.z m.mem R) = C.r (C.rw_ k d) := fun {d} q => by
    show readZ m.mem (Ex.w _ _) 8 = _; rw [ea, h.rd ho q]
  refine (Os.stack hW hc.r rfl (s := (C.r (C.rw_ k 368)).toNat) (e := (C.r (C.rw_ k 376)).toNat) (fun i q => D _ (.inl ⟨i, rfl, q⟩)) (congrArg UInt64.toNat (rd k376)) _ 0 T _ m1 (Nat.le_refl _) h1
    (congrArg UInt64.toNat (rd k368)) nofun).trans fun m2 ⟨R2, h2⟩ => ?_
  refine (h2.extra hW hc.r rfl (δ := C.win k) (rd k312) x1 fun c q => D c (.inr (.inl q))).trans fun m3 ⟨R3, V3, h3, a0, a2⟩ => ?_
  refine (h3.binds hW hc.r rfl a2 x2 x3 x4 fun c q => D c (.inr (.inr q))).mono fun m4 ⟨R4, h4⟩ => ⟨R4, V3, h4.mono fun c q => ?_, a0.trans v0'⟩
  rcases q with q | ⟨-, q | q | q⟩
  · exact .inl (.inl (.inl q))
  · exact .inl (.inl (.inr q))
  · exact .inl (.inr q)
  · exact .inr q

/-- **The records**: `n` are left. -/
theorem Os.recs (hC : C.Als PL AL) (hc : C.StrC) : ∀ (n k : Nat) (T : Nat → Prop) (V R : Nat → UInt64) (m : A64proof.A), k + n = 16 → Os C V T (C.A + 4 * 1833) 1 R m → V 0 = UInt64.ofNat k →
    Rch C.code C.base (fun m' => ∃ R' V', Os C V' (fun c => T c ∨ ∃ i, k ≤ i ∧ i < 16 ∧ C.act i ∧ C.RT i c) (C.A + 4 * 1833) 77 R' m') m
  | 0, k, T, V, R, m, hk, h, hv => by
    have v0 : ((Ex.ld (.mem 0) (.add (.x 31) (.k 24)) 8).w (Vl.at (C.A + 4 * 1833) C.z m.mem R)).toNat = k := (congrArg UInt64.toNat ((h.rw (j := 0) (by decide)).trans hv)).trans (on (by omega))
    exact (h.runQ rcE rcET hc.r (by decide) (al_mem (q_lt v0 (v := 16) rfl (dF (by omega))) nofun) (h.o hC.wok 0 (by decide) off_nil)).mono fun m1 h1 => ⟨_, _, h1.mono fun c q => q.elim id fun ⟨i, _, _, _⟩ => by omega⟩
  | n + 1, k, T, V, R, m, hk, h, hv => (h.record hC hc (by omega) hv).trans fun m1 ⟨R1, V1, h1, v1⟩ => (Os.recs hC hc n (k + 1) _ V1 R1 m1 (by omega) h1 v1).mono fun m2 ⟨R2, V2, h2⟩ =>
    ⟨R2, V2, h2.mono fun c q => by
      rcases q with q | ⟨i, i1, i2, q⟩
      · exact .inl (.inl q)
      · by_cases e : i = k
        · subst e; exact .inl (.inr q)
        · exact .inr ⟨i, by omega, i2, q⟩⟩

/-- **The pieces**: `n` are left. -/
theorem Os.pieces (hC : C.Als PL AL) (hc : C.StrC) : ∀ (n k : Nat) (T : Nat → Prop) (V R : Nat → UInt64) (m : A64proof.A), k + n = C.np → Os C V T (C.A + 4 * 1833) 78 R m → V 0 = UInt64.ofNat k →
    Rch C.code C.base (fun m' => ∃ R' V', Os C V' (fun c => T c ∨ ∃ i, k ≤ i ∧ i < C.np ∧ C.ps i ≠ 0 ∧ C.RO (PL i) c) (C.A + 4 * 1833) 189 R' m') m
  | n, k, T, V, R, m, hk, h, hv => by
    have ho := hC.ok; have hW := hC.wok
    have np64 : C.np < 2 ^ 64 := u64 _
    have v0 : (Ex.ld (.mem 0) (.add (.x 31) (.k 24)) 8).w (Vl.at (C.A + 4 * 1833) C.z m.mem R) = UInt64.ofNat k := (h.rw (j := 0) (by decide)).trans hv
    have b : (Ex.ld (.mem 0) (.x 31) 8).w (Vl.at (C.A + 4 * 1833) C.z m.mem R) = C.tb := h.q0 hC
    have v0n : ((Ex.ld (.mem 0) (.add (.x 31) (.k 24)) 8).w (Vl.at (C.A + 4 * 1833) C.z m.mem R)).toNat = k := (congrArg UInt64.toNat v0).trans (on (by omega))
    have w96 : ((Ex.ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 96)) 8).w (Vl.at (C.A + 4 * 1833) C.z m.mem R)).toNat = C.np := by
      show (readZ m.mem (Ex.w _ _ + 96) 8).toNat = _; rw [b, h.rd ho hC.pn.1]; rfl
    have oE : OffE Oth.D (Vl.at (C.A + 4 * 1833) C.z m.mem R) [(.add (.x 31) (.k 24), 8), (.x 31, 8), (.add (.ld (.mem 0) (.x 31) 8) (.k 96), 8)] :=
      h.o hW 0 (by decide) (h.o0 hC (off_w (congrArg (· + (96 : UInt64)) b) (ho.nK hC.pn.1) off_nil))
    cases n with
    | zero => exact (h.runQ pcE pcET hc.r (by decide) (al_mem (q_lt v0n w96 (dF (by omega))) nofun) oE).mono fun m1 h1 => ⟨_, _, h1.mono fun c q => q.elim id fun ⟨i, _, _, _⟩ => by omega⟩
    | succ n =>
      have hj : k < C.np := by omega
      obtain ⟨kw, ku⟩ := hC.pk k hj
      have c0 := q_lt (ρ := Vl.at (C.A + 4 * 1833) C.z m.mem R) v0n w96 (dT hj)
      have ea : (Ex.add (.add (.ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 88)) 8) (.k 40960)) (.shl (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) 6)).w (Vl.at (C.A + 4 * 1833) C.z m.mem R) = C.pw k := by
        show readZ m.mem (Ex.w _ _ + 88) 8 + 40960 + Ex.w _ _ <<< (6 : Nat).toUInt64 = _; rw [b, v0, h.rd ho hC.pn.2]; rfl
      have ps : (Ex.sar (.ld (.mem 0) (.add (.add (.ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 88)) 8) (.k 40960)) (.shl (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) 6)) 8) 1).w (Vl.at (C.A + 4 * 1833) C.z m.mem R) = C.ps k := by
        show sarW (readZ m.mem (Ex.w _ _) 8) 1 = _; rw [ea, h.rd ho kw]; rfl
      have oF : OffE Oth.D (Vl.at (C.A + 4 * 1833) C.z m.mem R) [(.add (.x 31) (.k 24), 8), (.x 31, 8), (.add (.ld (.mem 0) (.x 31) 8) (.k 96), 8), (.add (.ld (.mem 0) (.x 31) 8) (.k 88), 8), (.add (.x 31) (.k 24), 8),
          (.add (.add (.ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 88)) 8) (.k 40960)) (.shl (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) 6), 8)] :=
        off_app (l := [_, _, _]) oE (off_w (congrArg (· + (88 : UInt64)) b) (ho.nK hC.pn.2) (h.o hW 0 (by decide) (off_w ea (ho.nK kw) off_nil)))
      have d0 := hW.dj kw ea h.r31 (j := 0) (by decide)
      have v0' : (Ex.add (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) (.k 1)).w (Vl.at (C.A + 4 * 1833) C.z m.mem R) = UInt64.ofNat (k + 1) := (congrArg (· + 1) v0).trans (UInt64.ofNat_add k 1).symm
      have go : ∀ {R1 V1 m1} {T1 : Nat → Prop}, Os C V1 T1 (C.A + 4 * 1833) 78 R1 m1 → V1 0 = UInt64.ofNat (k + 1) → (∀ c, (T c ∨ (C.ps k ≠ 0 ∧ C.RO (PL k) c)) → T1 c) →
          Rch C.code C.base (fun m' => ∃ R' V', Os C V' (fun c => T c ∨ ∃ i, k ≤ i ∧ i < C.np ∧ C.ps i ≠ 0 ∧ C.RO (PL i) c) (C.A + 4 * 1833) 189 R' m') m1 := fun {R1 V1 m1 T1} h1 v1 ht =>
        (Os.pieces hC hc n (k + 1) T1 V1 R1 m1 (by omega) h1 v1).mono fun m2 ⟨R2, V2, h2⟩ => ⟨R2, V2, h2.mono fun c q => by
          rcases q with q | ⟨i, i1, i2, q⟩
          · exact .inl (ht c (.inl q))
          · by_cases e : i = k
            · subst e; exact .inl (ht c (.inr q))
            · exact .inr ⟨i, by omega, i2, q⟩⟩
      by_cases e : C.ps k = 0
      · refine (h.runW hW pcF pcFT hc.r [(0, .add (.x 31) (.k 24), .add (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) (.k 1))] (by decide) (by decide) (al_mem c0 (al_mem d0 (al_mem (q_e true ps rfl (dT e)) nofun))) oF).trans fun m1 h1 => ?_
        exact go h1 v0' fun c q => q.elim id fun q => absurd e q.1
      · obtain ⟨k48, wl⟩ := ku e
        have ea48 : (Ex.add (.add (.add (.ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 88)) 8) (.k 40960)) (.shl (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) 6)) (.k 48)).w (Vl.at (C.A + 4 * 1833) C.z m.mem R) = C.pw k + 48 := congrArg (· + 48) ea
        have pe : (Ex.sar (.ld (.mem 0) (.add (.add (.add (.ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 88)) 8) (.k 40960)) (.shl (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) 6)) (.k 48)) 8) 1).w (Vl.at (C.A + 4 * 1833) C.z m.mem R) = C.pe k := by
          show sarW (readZ m.mem (Ex.w _ _) 8) 1 = _; rw [ea48, h.rd ho k48]; rfl
        refine (h.runW hW pcU pcUT hc.r [(1, .add (.x 31) (.k 32), .sar (.ld (.mem 0) (.add (.add (.add (.ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 88)) 8) (.k 40960)) (.shl (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) 6)) (.k 48)) 8) 1),
            (0, .add (.x 31) (.k 24), .add (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) (.k 1))] (by decide) (by decide)
          (al_mem c0 (al_mem d0 (al_mem (q_e false ps rfl (dF e)) (al_mem (hW.dj k48 ea48 h.r31 (j := 0) (by decide)) nofun)))) (off_app (l := [_, _, _, _, _, _]) oF (off_w ea48 (ho.nK k48) (h.o hW 1 (by decide) off_nil)))).trans fun m1 h1 => ?_
        refine (Os.walk hW wkA hc.a rfl (congrArg UInt64.toNat pe) (PL k) _ T _ m1 wl (fun c q => hC.od (.inr (.inl ⟨k, hj, e, q⟩))) (h1.next (B' := C.A + 4 * 1921) (pc' := 8) (by omega)) (congrArg UInt64.toNat ps)).trans
          fun m2 ⟨R2, h2⟩ => ?_
        refine ((h2.next (B' := C.A + 4 * 1833) (pc' := 188) (by omega)).runQ pcB pcBT hc.r (by decide) nofun off_nil).trans fun m3 h3 => ?_
        exact go h3 v0' fun c q => q.imp id And.right

/-- **The lock arena.** -/
theorem Os.arena (hC : C.Als PL AL) (hc : C.StrC) (h : Os C V T (C.A + 4 * 2022) 0 R m) : Rch C.code C.base (fun m' => ∃ R' V', Os C V' (fun c => T c ∨ (C.anA ∧ C.RO AL c)) (C.A + 4 * 2126) 0 R' m') m := by
  have ho := hC.ok; have hW := hC.wok
  have b : (Ex.ld (.mem 0) (.x 31) 8).w (Vl.at (C.A + 4 * 2022) C.z m.mem R) = C.tb := h.q0 hC
  have w1 : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 136)) 8).w (Vl.at (C.A + 4 * 2022) C.z m.mem R) = C.r (C.tb + 136) := by show readZ m.mem (Ex.w _ _ + 136) 8 = _; rw [b, h.rd ho hC.ak.1]
  have w2 : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 88)) 8).w (Vl.at (C.A + 4 * 2022) C.z m.mem R) = C.r (C.tb + 88) := by show readZ m.mem (Ex.w _ _ + 88) 8 = _; rw [b, h.rd ho hC.pn.2]
  have oE : OffE Oth.D (Vl.at (C.A + 4 * 2022) C.z m.mem R) [(.x 31, 8), (.add (.ld (.mem 0) (.x 31) 8) (.k 136), 8)] := h.o0 hC (off_w (congrArg (· + (136 : UInt64)) b) (ho.nK hC.ak.1) off_nil)
  by_cases e : C.r (C.tb + 136) = 0
  · have oF : OffE Oth.D (Vl.at (C.A + 4 * 2022) C.z m.mem R) [(.x 31, 8), (.add (.ld (.mem 0) (.x 31) 8) (.k 136), 8), (.add (.ld (.mem 0) (.x 31) 8) (.k 88), 8),
        (.add (.ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 88)) 8) (.k 48128), 8)] :=
      off_app (l := [_, _]) oE (off_w (congrArg (· + (88 : UInt64)) b) (ho.nK hC.pn.2) (off_w (congrArg (· + (48128 : UInt64)) w2) (ho.nK (hC.ak.2.1 e)) off_nil))
    have w3 : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 88)) 8) (.k 48128)) 8).w (Vl.at (C.A + 4 * 2022) C.z m.mem R) = C.r (C.r (C.tb + 88) + 48128) := by
      show readZ m.mem (Ex.w _ _ + 48128) 8 = _; rw [w2, h.rd ho (hC.ak.2.1 e)]
    by_cases f : C.r (C.r (C.tb + 88) + 48128) = 0
    · exact (h.runQ anF anFT hc.n (by decide) (al_mem (q_e true w1 rfl (dT e)) (al_mem (q_e true w3 rfl (dT f)) nofun)) oF).mono fun m1 h1 => ⟨_, _, (h1.next (by omega)).mono fun c q => q.elim id fun q => absurd f q.1.2⟩
    · obtain ⟨k8, wl⟩ := hC.ak.2.2 ⟨e, f⟩
      have w4 : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 88)) 8) (.k 48136)) 8).w (Vl.at (C.A + 4 * 2022) C.z m.mem R) = C.r (C.r (C.tb + 88) + 48136) := by
        show readZ m.mem (Ex.w _ _ + 48136) 8 = _; rw [w2, h.rd ho k8]
      refine (h.runW hW anU anUT hc.n [(1, .add (.x 31) (.k 32), .ld (.mem 0) (.add (.ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 88)) 8) (.k 48136)) 8)] (by decide) (by decide)
        (al_mem (q_e true w1 rfl (dT e)) (al_mem (q_e false w3 rfl (dF f)) nofun)) (off_app (l := [_, _, _, _]) oF (off_w (congrArg (· + (48136 : UInt64)) w2) (ho.nK k8) (h.o hW 1 (by decide) off_nil)))).trans fun m1 h1 => ?_
      refine (Os.walk hW wkB hc.b rfl (congrArg UInt64.toNat w4) AL _ T _ m1 wl (fun c q => hC.od (.inr (.inr ⟨⟨e, f⟩, q⟩))) (h1.next (B' := C.A + 4 * 2026) (pc' := 8) (by omega)) (congrArg UInt64.toNat w3)).mono
        fun m2 ⟨R2, h2⟩ => ⟨R2, _, (h2.next (by omega)).mono fun c q => q.imp id And.right⟩
  · exact (h.runQ anE anET hc.n (by decide) (al_mem (q_e false w1 rfl (dF e)) nofun) oE).mono fun m1 h1 => ⟨_, _, (h1.next (by omega)).mono fun c q => q.elim id fun q => absurd q.1.1 e⟩

/-- **From the first root to the end of the scan loop**, the other threads stopped. -/
theorem roots_stopped (hC : C.Als PL AL) (hc : C.Code) (hs : C.StrC) (hr : Rg C.G R) (hA : C.G.At C.M0) (h21 : (R 21).toNat = C.G.ts) (h31 : (R 31).toNat = C.sp) (h18 : R 18 = C.x18)
    (H : Pt (C.A + 4 * 1708) C.z 0 C.M0 R m) :
    Rch C.code C.base (fun m' => ∃ L S p R', Ended C L S p m'.mem ∧ Cpx C.code C.base C.A C.G C.sp m'.mem R' ∧ (R' 31).toNat = C.sp ∧ (R' 21).toNat = p ∧ (R' 26).toNat = p ∧ R' 1 = 0 ∧ R' 18 = C.x18 ∧
      Pt (C.A + 4 * 2487) C.z 100 m'.mem R' m') m := by
  have ho := hC.ok; have hW := hC.wok
  have em := H.mem
  have h0 : On0 C (fun _ => False) (C.A + 4 * 1708) 0 R m := ⟨⟨[], C.G.ts, by rw [em]; exact ⟨.init, fun _ _ _ _ _ => rfl, fun _ _ _ => ⟨False.elim, .inl rfl⟩⟩, h21⟩,
    by rw [em]; exact ⟨hc.s, ho.ok, hr, hA, ho.stk, ho.dj⟩, h31, h18, H.me⟩
  refine (h0.start hC hc.r).trans fun m1 ⟨R1, h1, a26, e1⟩ => ?_
  have hO := ho.nW; have hB := hC.toAlb.nW
  have h1 := h1.toW (e1.trans em)
  refine (On.stack hO hc.r rfl (fun c q => (hC.rt c).mpr (.inl q)) (fun _ => id) _ 0 _ R1 m1 (Nat.le_refl _) h1 a26 nofun).trans fun m2 ⟨R2, h2⟩ => ?_
  refine (h2.fixed hO hc.r rfl (fun c q => (hC.rt c).mpr (.inr (.inl q))) fun _ => id).trans fun m3 ⟨R3, h3⟩ => ?_
  refine (h3.extra hB hc.r rfl (fun c q => (hC.rt c).mpr (.inr (.inr (.inl q)))) fun _ => id).trans fun m4 ⟨R4, h4⟩ => ?_
  refine (h4.binds hB hc.r rfl (fun c q => (hC.rt c).mpr (.inr (.inr (.inr (.inl q))))) fun _ => id).trans fun m5 ⟨R5, h5⟩ => ?_
  have h5 := h5.ofW
  refine (h5.toOn0.runQ rtY rtYT hc.r (by decide) (al_mem (q_e (u := 1) (v := 0) false (h5.q2 hC) rfl (by decide)) nofun) (h5.toOn0.o2 hC off_nil)).trans fun m6 ⟨h6, _⟩ => ?_
  have o6 : Os C (fun j => read64 m6.mem (C.sw j)) _ (C.A + 4 * 1833) 0 _ m6 := ⟨h6.next (by omega), fun _ _ => rfl⟩
  refine (o6.runW hW rcI rcIT hs.r [(0, .add (.x 31) (.k 24), .k 0)] (by decide) (by decide) nofun (o6.o hW 0 (by decide) off_nil)).trans fun m7 h7 => ?_
  refine (Os.recs hC hs 16 0 _ _ _ m7 rfl h7 rfl).trans fun m8 ⟨R8, V8, h8⟩ => ?_
  refine (h8.runW hW pcI pcIT hs.r [(0, .add (.x 31) (.k 24), .k 0)] (by decide) (by decide) nofun (h8.o hW 0 (by decide) off_nil)).trans fun m9 h9 => ?_
  refine (Os.pieces hC hs _ 0 _ _ _ m9 (Nat.zero_add _) h9 rfl).trans fun m10 ⟨R10, V10, h10⟩ => ?_
  refine (Os.arena hC hs (h10.next (by omega))).trans fun m11 ⟨R11, V11, h11⟩ => ?_
  refine (h11.toOn0.gap hC.toAlb hc.g).trans fun m12 ⟨R12, h12⟩ => ?_
  refine (h12.next (B' := C.A + 4 * 2487) (pc' := 0) (by omega)).loop hc.l ho fun c hd hn => ?_
  rcases (hC.rt c).mp hd with q | q | q | q | q | q | q | q
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr q))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr q)))))
  · exact .inl (.inl (.inl (.inl (.inr q))))
  · exact .inl (.inl (.inl (.inr q)))
  · exact absurd q hn
  · obtain ⟨k, k1, k2⟩ := q; exact .inl (.inl (.inr ⟨k, Nat.zero_le _, k1, k2⟩))
  · obtain ⟨k, k1, k2⟩ := q; exact .inl (.inr ⟨k, Nat.zero_le _, k1, k2⟩)
  · exact .inr q
end
end A64proof.Gcr
