import Mvmproof.Proofs.CollSwept
import Mvmproof.CollEntry

/-!
# From the collector's entry to the first root: what is written and read

`Rcx.ea`: the words the entry writes, numbered, and after them those it only reads.  `Rcx.ev`: what is in the former when the first root is looked at.  `Em`: memory differs from what it was in
those words only, and what is in them is known.  `Ent`: what must be so at the call for the collector to go this way.
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Hosted]

/-- Which registers are pushed, the last first. -/
def frO : List Nat := [5, 13, 11, 10, 2, 1, 3, 9, 8, 7, 6, 0]

/-- The words the entry writes: 13 of the frame, its own four, seven more; and those it only reads (24 on). -/
def Rcx.ea (C : Rcx) : Nat → UInt64
  | 13 => C.bp + 18446744073709551608 | 14 => C.bp + 18446744073709551600 | 15 => C.bp + 18446744073709551592 | 16 => C.bp + 18446744073709551568
  | 17 => C.z.1 + 0x10005628 | 18 => 0x10000EE0 | 19 => 0x10000FC8 | 20 => C.tb + 192 | 21 => C.tb + 128 | 22 => C.tb + 136 | 23 => 0x10000D38
  | 24 => 0x10000DA8 | 25 => C.tb + 80 | 26 => C.z.2.1 + 16 | 27 => 0x10000EF0 | 28 => 0x10000FF8 | 29 => 0x10000F08 | 30 => C.tb + 248 | 31 => 0x10000DC0
  | 32 => C.tb + 88 | 33 => C.cb + 48128 | 34 => C.cb + 48136 | 35 => C.z.1 + 0x10005630 | 36 => 0x10000040 | 37 => 0x10000048 | 38 => 0x10000050 | 39 => 0x10000058 | 40 => 0x10000D88
  | i => C.fp i

/-- Twice this thread's number. -/
def Rcx.me (C : Rcx) : UInt64 := C.r (C.z.2.1 + 16)

/-- What the entry leaves in them, called at `m0`: the registers and the return address; the threads' block, this thread's number, that the others are stopped, its slot; it is collecting; one collection;
the flag; nobody waits; the arena's bounds, or 0 for its end if nothing is in it; the bytes consed. -/
def Rcx.ev (C : Rcx) (m0 : X) : Nat → UInt64
  | 12 => UInt64.ofNat (m0.rip + 5)
  | 13 => C.tb | 14 => C.me + 2 | 15 => 1 | 16 => C.me <<< 6 + C.tb + 256
  | 17 => 1 | 18 => 1 | 19 => C.me + 2 | 20 => 0
  | 21 => if C.r (C.cb + 48128) < C.r (C.cb + 48136) then C.r (C.cb + 48128) else read64 m0.mem (C.tb + 128) | 22 => if C.r (C.cb + 48128) < C.r (C.cb + 48136) then C.r (C.cb + 48136) else 0
  | 23 => read64 m0.mem 0x10000D38 + (m0.reg 12 - UInt64.ofNat C.G.lo) <<< 1
  | i => m0.reg (frO.getD i 0)

/-- Memory `M`, that was `P`; `V i` is in word `i`.  Where the collector pushes is left out. -/
structure Em (C : Rcx) (P : Nat → UInt8) (V : Nat → UInt64) (M : Nat → UInt8) : Prop where
  fr : ∀ a, Off C.sp 15 a → (∀ i, i < 24 → ¬ Bw (C.ea i) a) → M a = P a
  v : ∀ i, i < 24 → read64 M (C.ea i) = V i

/-- The words are apart, and none is where the collector pushes. -/
structure Rcx.Loc (C : Rcx) : Prop where
  tp : ∀ i, i < 41 → (C.ea i).toNat + 8 ≤ 2 ^ 64 ∧ ((C.ea i).toNat + 128 ≤ C.sp.toNat ∨ C.sp.toNat ≤ (C.ea i).toNat)
  ap : ∀ i, i < 41 → ∀ j, j < i → Ap (C.ea i) (C.ea j)

/-! What is before the call, for a call with R14 = 0 -/

/-- The five bytes before the call's branch offset: `cmp rax, r14` and `cmp r12, r14`, then `jl`. -/
def szR : Nat := 0x8C0FF0394C
def szK : Nat := 0x8C0FF4394D
/-- The way back is `ra`. -/
def sit (M : Nat → UInt8) (ra : UInt64) : Nat := (read64 M (ra + 18446744073709551602)).toNat % 2 ^ 40

/-- The `n` bytes at `a` are none of the frame's: 13 words from `bp` up. -/
def Fre (bp a : UInt64) (n : Nat) : Prop := a.toNat + n ≤ 2 ^ 64 ∧ (a.toNat + n ≤ bp.toNat ∨ bp.toNat + 104 ≤ a.toNat)
instance (bp a : UInt64) (n : Nat) : Decidable (Fre bp a n) := by unfold Fre; infer_instance

/-- Where the call returns to. -/
def bck (m0 : X) : UInt64 := UInt64.ofNat (m0.rip + 5)
/-- What is before the call: `cmp rax, r14; jl`, or `cmp r12, r14; jl`, or something else. -/
def kin (m0 : X) : Nat := sit m0.mem (bck m0)

/-- When all threads are at rest: the words of the entry are apart, and other threads leave them alone; there is an arena; no test is on. -/
structure EntR [Oth] (C : Rcx) (m0 : X) : Prop where
  loc : C.Loc
  /-- memory when the first root is looked at is that at the call, but for the words written (and where it pushes) -/
  em : Em C m0.mem (C.ev m0) C.M0
  dc : readZ C.M0 0x10000DC0 4 = 0
  cb : C.cb ≠ 0
  ar : C.r (C.cb + 48128) ≠ 0 ∧ C.r (C.cb + 48128) ≤ C.r (C.cb + 48136)
  ft : C.r (C.z.1 + 0x10005630) = 0
  lo : C.r 0x10000040 = UInt64.ofNat C.G.lo
  rO : ∀ i, i < 41 → i ≠ 20 → ∀ y, Bw (C.ea i) y → ¬ Oth.D y := by exact fun _ _ _ _ _ => id
  wO : ∀ i, 20 < i → i < 24 → ∀ y, Bw (C.ea i) y → Oth.Free y := by exact fun _ _ _ _ _ => ⟨id, id⟩

/-- At the call: threads are used, but no other runs, and nobody collects. -/
structure Ent (C : Rcx) (m0 : X) : Prop extends EntR C m0 where
  sp : C.sp + 64 = C.bp
  rsp : m0.reg 4 = C.bp + 104
  sg : Sgs m0 = C.z
  rip : m0.rip + 5 < 2 ^ 64
  /-- R14 is a limit.  Or it is the 0 that a poll or another collector puts there, and it is no use to put the limit back: R12 is not below the one that region 0's block has, or the call is not from a comparison -/
  r14 : m0.reg 14 ≠ 0 ∨ read64 m0.mem 0x10000078 ≤ m0.reg 12 ∨ ((kin m0 ≠ szR ∧ kin m0 ≠ szK) ∧ Fre C.bp (bck m0 + 18446744073709551602) 8)
  da : C.r 0x10000DA8 ≠ 0
  arm : C.r (C.tb + 80) ≠ 0
  fl : read64 m0.mem 0x10000FC8 = 0
  cnt : read64 m0.mem 0x10000EE0 = 0
  sn : C.r 0x10000EF0 = 0
  /-- a slot is this thread's, or one whose thread does not run -/
  sl : ∀ i, i < C.sN.toNat → UInt64.ofNat (i + 1) <<< 1 = C.me + 2 ∨
    (C.r (C.sl i + 104) ≠ 3 ∧ (C.sl i + 104).toNat + 8 ≤ 2 ^ 64 ∧ (∀ y, Bw (C.sl i + 104) y → Off C.sp 15 y) ∧ ∀ j, j < 24 → Ap (C.ea j) (C.sl i + 104))
  k : C.Kw (C.tb + 192)

section
variable {C : Rcx} {P M M' : Nat → UInt8} {V V' : Nat → UInt64} {ρ : Vl} {m0 m : X}

omit [Hosted] in
/-- A store leaves the other bytes alone. -/
theorem wr_out {a v : UInt64} {y : Nat} (l : a.toNat + 8 ≤ 2 ^ 64) (h : ¬ Bw a y) : write64 M a v y = M y := by
  by_cases c : y < 2 ^ 64
  · have := wr_other (M := M) (v := v) (a := a.toNat) (b := y) l c (by unfold Bw at h; omega)
    rwa [UInt64.ofNat_toNat] at this
  · unfold write64; rw [ite_eq_right fun q => c q.2]

omit [Hosted] in
theorem rd_bytes {a : UInt64} (l : a.toNat + 8 ≤ 2 ^ 64) (h : ∀ y, Bw a y → M y = M' y) : read64 M a = read64 M' a :=
  read64_agree fun _ hi => h _ (Bw.of l hi)

theorem Ap.not {a b : UInt64} (h : Ap a b) {y : Nat} (hy : Bw a y) : ¬ Bw b y := by unfold Ap at h; unfold Bw at *; omega

theorem Rcx.Loc.apn (h : C.Loc) {i j : Nat} (hi : i < 41) (hj : j < 41) (n : i ≠ j) : Ap (C.ea i) (C.ea j) := by
  rcases Nat.lt_or_gt_of_ne n with q | q
  · exact (h.ap j hj i q).symm
  · exact h.ap i hi j q

theorem Rcx.Loc.off (h : C.Loc) {i : Nat} (hi : i < 41) {y : Nat} (hy : Bw (C.ea i) y) : Off C.sp 15 y := by
  have := (h.tp i hi).2; unfold Bw at hy; unfold Off; omega

theorem Em.start : Em C P (fun i => read64 P (C.ea i)) P := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem Em.wr (h : Em C P V M) (hl : C.Loc) {i : Nat} (hi : i < 24) {a : UInt64} (ha : a = C.ea i) (v : UInt64) : Em C P (set V i v) (write64 M a v) := by
  subst ha
  have l := (hl.tp i (by omega)).1
  refine ⟨fun b h1 h2 => (wr_out l (h2 i hi)).trans (h.fr b h1 h2), fun j hj => ?_⟩
  unfold set; split
  · rename_i e; subst e; exact read64_write64 _ _ _
  · rename_i e; exact (rd_apart l (hl.tp j (by omega)).1 (hl.apn (by omega) (by omega) e)).trans (h.v j hj)

theorem Em.nest (hl : C.Loc) (hρ : ρ.m 0 = M) (h : Em C P V M) : ∀ (l : List (Nat × Ex × Ex)), (∀ q ∈ l, q.1 < 24 ∧ q.2.1.w ρ = C.ea q.1) → Em C P (sets ρ V l) ((nest l).mm ρ)
  | [], _ => by show Em C P V (ρ.m 0); rw [hρ]; exact h
  | (i, a, v) :: l, hq => (Em.nest hl hρ h l fun q hq' => hq q (List.mem_cons_of_mem _ hq')).wr hl (hq _ List.mem_cons_self).1 (hq _ List.mem_cons_self).2 _

/-- Two such memories are the same. -/
theorem Em.same (h : Em C P V M) (h' : Em C P V' M') (hl : C.Loc) (e : ∀ i, i < 24 → V i = V' i) {a : Nat} (o : Off C.sp 15 a) : M a = M' a := by
  by_cases c : ∃ i, i < 24 ∧ Bw (C.ea i) a
  · obtain ⟨i, hi, b⟩ := c
    have l := (hl.tp i (by omega)).1
    have w : ∀ {N : Nat → UInt8}, N a = write64 M (C.ea i) (read64 N (C.ea i)) a := fun {N} => by
      have := word_byte (M := N) (M' := M) (a := (C.ea i).toNat) (x := a) l b.1 b.2
      rwa [UInt64.ofNat_toNat] at this
    rw [w (N := M), w (N := M'), h.v i hi, h'.v i hi, e i hi]
  · have c' : ∀ i, i < 24 → ¬ Bw (C.ea i) a := fun i hi b => c ⟨i, hi, b⟩
    rw [h.fr a o c', h'.fr a o c']

/-- A word apart from those written. -/
theorem Em.far (h : Em C P V M) (h' : Em C P V' M') {a : UInt64} (l : a.toNat + 8 ≤ 2 ^ 64) (o : ∀ y, Bw a y → Off C.sp 15 y) (ha : ∀ i, i < 24 → Ap (C.ea i) a) : read64 M a = read64 M' a :=
  rd_bytes l fun y hy => by
    have : ∀ i, i < 24 → ¬ Bw (C.ea i) y := fun i hi => (ha i hi).symm.not hy
    rw [h.fr y (o y hy) this, h'.fr y (o y hy) this]

/-- One of those only read. -/
theorem Em.rd (h : Em C P V M) (h' : Em C P V' M') (hl : C.Loc) {i : Nat} (h1 : 24 ≤ i) (h2 : i < 41) : read64 M (C.ea i) = read64 M' (C.ea i) :=
  h.far h' (hl.tp i h2).1 (fun _ => hl.off h2) fun _ hj => hl.apn (by omega) h2 (by omega)
theorem Em.rd4 (h : Em C P V M) (h' : Em C P V' M') (hl : C.Loc) {i : Nat} (h1 : 24 ≤ i) (h2 : i < 41) : readZ M (C.ea i) 4 = readZ M' (C.ea i) 4 :=
  readZ_agree fun j hj => by
    have : ∀ k, k < 24 → ¬ Bw (C.ea k) (C.ea i + j.toUInt64).toNat := fun k hk => (hl.apn (by omega) (by omega) (by omega)).not (Bw.of (hl.tp i h2).1 (by omega))
    have o := hl.off h2 (Bw.of (hl.tp i h2).1 (i := j) (by omega))
    rw [h.fr _ o this, h'.fr _ o this]

/-- What is in the machine's memory. -/
theorem Em.mch (h : Em C P V M) (hl : C.Loc) {st : List UInt64} (H : Stk C.sp M 15 st m) : Em C P V m.mem :=
  ⟨fun a h1 h2 => (H.oth a h1).trans (h.fr a h1 h2), fun i hi => (rd_bytes (hl.tp i (by omega)).1 fun y hy => H.oth y (hl.off (by omega) hy)).trans (h.v i hi)⟩

/-! ## What a run asks, checked -/

/-- Expressions for some of the words. -/
abbrev Nms := List (Ex × Nat)
def Nms.ix (l : Nms) (e : Ex) : Option Nat := (l.find? (·.1 == e)).map (·.2)
/-- It asks that a word is off the stack, or that two are apart; `w`: which may be written. -/
def Cn.ez (l : Nms) (w : Nat → Bool) : Cn → Bool
  | .off a n => decide (n ≤ 8) && (l.ix a).isSome
  | .offw a n => decide (n ≤ 8) && (l.ix a).any w
  | .offz a _ => (l.ix a).isSome
  | .dj a n b m => decide (n ≤ 8) && m == 8 && match l.ix a, l.ix b with | some i, some j => i != j | _, _ => false
  | _ => false
def Cn.easy (l : Nms) : Cn → Bool := Cn.ez l fun _ => true

omit [Hosted] [Gca] in
theorem Nms.ix_ok {l : Nms} {e : Ex} {i : Nat} (h : l.ix e = some i) : (e, i) ∈ l := by
  obtain ⟨⟨e', i'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
  have := eq_of_beq (List.find?_some (p := fun x : Ex × Nat => x.1 == e) h1); dsimp only at this h2
  subst this; subst h2; exact List.mem_of_find?_eq_some h1

/-- What is left to show are the questions `qs`. -/
theorem cs_okO [Oth] (hl : C.Loc) {sp : UInt64} {cap : Nat} (l : Nms) (w : Nat → Bool) (qs : List Cn) {cs : List Cn} (hc : cs.all (fun c => Cn.ez l w c || qs.contains c) = true)
    (hn : ∀ p ∈ l, p.2 < 41 ∧ p.1.w ρ = C.ea p.2) (ho : ∀ p ∈ l, ∀ y, Bw (C.ea p.2) y → Ofr sp cap y) (hw : ∀ p ∈ l, w p.2 = true → ∀ y, Bw (C.ea p.2) y → Ofw sp cap y) (hq : ∀ c ∈ qs, c.holds ρ sp cap) : ∀ c ∈ cs, c.holds ρ sp cap := by
  intro c hc'
  have h := List.all_eq_true.mp hc c hc'
  rcases Bool.or_eq_true_iff.mp h with h | h
  · cases c with
    | off a n =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h2
      have p := Nms.ix_ok hi
      intro j hj
      have h1 := of_decide_eq_true h1
      rw [(hn _ p).2]
      exact ho _ p _ (Bw.of (hl.tp _ (hn _ p).1).1 (by omega))
    | offw a n =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨i, hi, wi⟩ := (Option.any_eq_true _ _).mp h2
      have p := Nms.ix_ok hi
      intro j hj
      have h1 := of_decide_eq_true h1
      rw [(hn _ p).2]
      exact hw _ p wi _ (Bw.of (hl.tp _ (hn _ p).1).1 (by omega))
    | offz a y =>
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
      have p := Nms.ix_ok hi
      have q : ∀ j : Nat, j < 8 → Ofr sp cap (a.w ρ + j.toUInt64).toNat := fun j hj => by
        rw [(hn _ p).2]; exact ho _ p _ (Bw.of (hl.tp _ (hn _ p).1).1 hj)
      exact ⟨fun j hj => (q j hj).1, .inl fun j hj => (q j hj).2⟩
    | dj a n b k =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h1
      have h0 := of_decide_eq_true h0; have h1 := eq_of_beq h1; subst h1
      cases ea : l.ix a with
      | none => rw [ea] at h2; exact absurd h2 Bool.false_ne_true
      | some i =>
        cases eb : l.ix b with
        | none => rw [ea, eb] at h2; exact absurd h2 Bool.false_ne_true
        | some j =>
          rw [ea, eb] at h2
          have pa := hn _ (Nms.ix_ok ea); have pb := hn _ (Nms.ix_ok eb)
          have ne : i ≠ j := fun e => by simp [e] at h2
          intro x hx
          rw [pa.2, pb.2]
          have A := hl.apn pa.1 pb.1 ne
          have ta := (hl.tp _ pa.1).1; have tb := (hl.tp _ pb.1).1
          have b := Bw.of ta (i := x) (by omega)
          unfold Bw at b; unfold Ap at A
          have := toNat_lt64 (C.ea j)
          simp only [UInt64.toNat_sub, Nat.reducePow] at *; omega
    | _ => exact absurd h Bool.false_ne_true
  · exact hq c (List.contains_iff_mem.mp h)

/-- With no other thread running. -/
theorem cs_ok (hl : C.Loc) {sp : UInt64} {cap : Nat} (l : Nms) (qs : List Cn) {cs : List Cn} (hc : cs.all (fun c => Cn.easy l c || qs.contains c) = true)
    (hn : ∀ p ∈ l, p.2 < 41 ∧ p.1.w ρ = C.ea p.2) (ho : ∀ p ∈ l, ∀ y, Bw (C.ea p.2) y → Off sp cap y) (hq : ∀ c ∈ qs, c.holds ρ sp cap) : ∀ c ∈ cs, c.holds ρ sp cap :=
  cs_okO hl l _ qs hc hn (fun p hp y hy => ⟨ho p hp y hy, id⟩) (fun p hp _ y hy => ⟨ho p hp y hy, id, id⟩) hq

/-! ## The frame -/

omit [Hosted] [Gca] in
theorem ea_fp : ∀ {k : Nat}, k < 13 → C.ea k = UInt64.ofNat (C.bp.toNat + 8 * k)
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ => rfl
  | k + 13, h => by omega

/-- The registers have been pushed. -/
theorem Em.pushed {sp : UInt64} {st : List UInt64} (h : Em C P V M) (hl : C.Loc) (top : C.bp.toNat + 104 < 2 ^ 64) (hs : sp = C.bp + 96) (H : Stk sp M 12 st m) (hn : st.length = 12) :
    Em C P (fun i => if i < 12 then st.getD i 0 else V i) m.mem := by
  have es : sp.toNat = C.bp.toNat + 96 := by rw [hs, UInt64.toNat_add]; show (_ + 96) % 2 ^ 64 = _; omega
  have en : ∀ k, k < 12 → (C.ea k).toNat = C.bp.toNat + 8 * k := fun k hk => by rw [ea_fp (by omega), on (by omega)]
  have off : ∀ y, (∀ k, k < 12 → ¬ Bw (C.ea k) y) → Off sp 12 y := fun y hy => by
    refine Classical.byContradiction fun c => ?_
    unfold Off at c
    have := hy ((y - C.bp.toNat) / 8) (by omega)
    unfold Bw at this; rw [en _ (by omega)] at this; omega
  refine ⟨fun a h1 ha => (H.oth a (off a fun k hk => ha k (by omega))).trans (h.fr a h1 ha), fun i hi => ?_⟩
  split
  · rename_i c
    have g : st[i]? = some (st.getD i 0) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have w := H.words.get (k := i) (by show 8 * st.length ≤ _; omega) g
    rw [← w, ea_fp (by omega)]
    congr 1
    dsimp only
    rw [hn, hs, UInt64.ofNat_add, UInt64.ofNat_toNat, show C.bp + 96 - UInt64.ofNat (8 * 12) = C.bp from UInt64.add_sub_cancel _ _]
  · rename_i c
    rw [← h.v i hi]
    exact rd_bytes (hl.tp i (by omega)).1 fun y hy => H.oth y (off y fun k hk => (hl.apn (by omega) (by omega) (by omega)).not hy)
end
end Mvmproof.Gcp
