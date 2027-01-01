import A64proof.CollStopF
import A64proof.Proofs.CollStopAll
import A64proof.Proofs.CollMoved

/-!
# The other threads are let go

`fin_stopped`: from the end of the scan loop to the return, the others having been stopped.  `Rcx.fa`: the words that the collector reads and writes for it, numbered.  `RetS`: what it leaves.  If the lock arena has been emptied,
its bytes are 0 and it has no marks, it and its slices begin anew; the first thread's space has the caller's frontier and limit in its block; the flag at 0x10000FC8 is 0.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-! ## Words with numbers -/

/-- `n` words, of which the first `w` are written: those are apart from the others. -/
structure Lw (a : Nat → UInt64) (w n : Nat) : Prop where
  le : w ≤ n
  tp : ∀ i, i < n → (a i).toNat + 8 ≤ 2 ^ 64
  ap : ∀ i, i < n → ∀ j, j < w → i ≠ j → Ap (a i) (a j)
/-- As `Em`: memory `M`, that was `P`; `V i` is in word `i`. -/
structure Ew (a : Nat → UInt64) (w n : Nat) (P : Nat → UInt8) (V : Nat → UInt64) (M : Nat → UInt8) : Prop where
  fr : ∀ y, (∀ i, i < w → ¬ Bw (a i) y) → M y = P y
  v : ∀ i, i < n → read64 M (a i) = V i
/-- Two words are apart by their numbers. -/
def Cn.easyW (w : Nat) (l : Nms) : Cn → Bool
  | .dj a n b m => decide (n ≤ 8) && m == 8 && match l.ix a, l.ix b with | some i, some j => i != j && decide (j < w) | _, _ => false
  | _ => false

section
variable {a : Nat → UInt64} {w n : Nat} {P M : Nat → UInt8} {V : Nat → UInt64} {ρ : Vl}

theorem Ew.start (P : Nat → UInt8) : Ew a w n P (fun i => read64 P (a i)) P := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem Ew.wr (hl : Lw a w n) (h : Ew a w n P V M) {i : Nat} (hi : i < w) {b : UInt64} (hb : b = a i) (v : UInt64) : Ew a w n P (set V i v) (write64 M b v) := by
  subst hb
  have l := hl.tp i (Nat.lt_of_lt_of_le hi hl.le)
  refine ⟨fun y h2 => (wr_out l (h2 i hi)).trans (h.fr y h2), fun j hj => ?_⟩
  unfold set; split
  · rename_i e; subst e; exact read64_write64 _ _ _
  · rename_i e; exact (rd_apart l (hl.tp j hj) (hl.ap j hj i hi e)).trans (h.v j hj)
theorem Ew.nest (hl : Lw a w n) (hρ : ρ.m 0 = M) (h : Ew a w n P V M) : ∀ (l : List (Nat × Ex × Ex)), (∀ q ∈ l, q.1 < w ∧ q.2.1.w ρ = a q.1) → Ew a w n P (sets ρ V l) ((nest l).mm ρ)
  | [], _ => by show Ew a w n P V (ρ.m 0); rw [hρ]; exact h
  | (i, b, v) :: l, hq => (Ew.nest hl hρ h l fun q hq' => hq q (List.mem_cons_of_mem _ hq')).wr hl (hq _ List.mem_cons_self).1 (hq _ List.mem_cons_self).2 _
theorem Ew.ld (h : Ew a w n P V M) (hρ : ρ.m 0 = M) (i : Nat) (hi : i < n) {e : Ex} (he : e.w ρ = a i) : (Ex.ld (.mem 0) e 8).w ρ = V i := by
  show readZ (ρ.m 0) (e.w ρ) 8 = _
  rw [he, readZ_8, hρ]; exact h.v i hi

/-- What is left to show are the questions `qs`. -/
theorem csw_ok (hl : Lw a w n) (l : Nms) (qs : List Cn) {cs : List Cn} (hc : cs.all (fun c => Cn.easyW w l c || qs.contains c) = true)
    (hn : ∀ p ∈ l, p.2 < n ∧ p.1.w ρ = a p.2) (hq : ∀ c ∈ qs, c.holds ρ) : ∀ c ∈ cs, c.holds ρ := by
  intro c hc'
  have h := List.all_eq_true.mp hc c hc'
  rcases Bool.or_eq_true_iff.mp h with h | h
  · cases c with
    | dj x n' y k =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h1
      have h0 := of_decide_eq_true h0; have h1 := eq_of_beq h1; subst h1
      cases ea : l.ix x with
      | none => rw [ea] at h2; exact absurd h2 Bool.false_ne_true
      | some i =>
        cases eb : l.ix y with
        | none => rw [ea, eb] at h2; exact absurd h2 Bool.false_ne_true
        | some j =>
          rw [ea, eb] at h2
          obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h2
          have pa : i < n ∧ x.w ρ = a i := hn _ (Nms.ix_ok ea)
          have pb : j < n ∧ y.w ρ = a j := hn _ (Nms.ix_ok eb)
          have ne : i ≠ j := fun e => by simp [e] at h2
          have A := hl.ap _ pa.1 _ (of_decide_eq_true h3) ne
          have ta := hl.tp _ pa.1; have tb := hl.tp _ pb.1
          exact c_dj (congrArg UInt64.toNat pa.2) (congrArg UInt64.toNat pb.2) (by omega) tb (by unfold Ap at A; omega)
    | q _ _ => exact absurd h Bool.false_ne_true
  · exact hq c (List.contains_iff_mem.mp h)
end

/-! ## Marks are cleared, and the arena -/

/-- The marks from `lo` to `hi` are cleared. -/
def Bm.clr (B : Bm) (lo hi : Nat) (M : Nat → UInt8) : Nat → UInt8 :=
  zf (zf M (B.base false + (lo - B.pb) / 128) (B.base false + (lo - B.pb) / 128 + (hi - lo) / 128)) (B.base true + (lo - B.pb) / 128) (B.base true + (lo - B.pb) / 128 + (hi - lo) / 128)
/-- And the lock arena. -/
def Rcx.ca (C : Rcx) (M : Nat → UInt8) : Nat → UInt8 := zf (C.G.clr C.G.la C.G.lb M) C.G.la C.G.lb

section
variable {B : Bm} {M : Nat → UInt8} {lo hi : Nat}
theorem Bm.clr_nil : B.clr lo lo M = M := by unfold Bm.clr; rw [Nat.sub_self, Nat.zero_div]; exact zf_nil.trans zf_nil
theorem Bm.clr_in (cv : B.pb ≤ lo ∧ hi ≤ B.pe) (ne : lo ≤ hi) (k : Bool) {y : Nat} (h1 : B.base k + (lo - B.pb) / 128 ≤ y) (h2 : y < B.base k + (lo - B.pb) / 128 + (hi - lo) / 128) : B.In y := by
  have : (lo - B.pb) / 128 + (hi - lo) / 128 ≤ B.len := by unfold Bm.len; omega
  unfold Bm.In; cases k
  · have : B.base false = B.b := rfl; exact .inl ⟨by omega, by omega⟩
  · have : B.base true = B.c := rfl; exact .inr ⟨by omega, by omega⟩
theorem Bm.clr_out (cv : B.pb ≤ lo ∧ hi ≤ B.pe) (ne : lo ≤ hi) {y : Nat} (h : ¬ B.In y) : B.clr lo hi M y = M y := by
  unfold Bm.clr zf
  rw [ite_eq_right fun q => h (Bm.clr_in cv ne true q.1 q.2), ite_eq_right fun q => h (Bm.clr_in cv ne false q.1 q.2)]
theorem Bm.clr_bit (bm : B.Ok) (a1 : 128 ∣ lo - B.pb) (a2 : 128 ∣ hi - lo) (cv : B.pb ≤ lo ∧ hi ≤ B.pe) (ne : lo ≤ hi) (k : Bool) {z : Nat} (h1 : B.pb ≤ z) (h2 : z < B.pe) :
    bitAt (B.clr lo hi M) (B.base k) B.pb z = if lo ≤ z ∧ z < hi then false else bitAt M (B.base k) B.pb z := by
  have dj := bm.dj
  have l := gr_lt (B := B) h1 h2
  have ln : (lo - B.pb) / 128 + (hi - lo) / 128 ≤ B.len := by unfold Bm.len; omega
  have g : gr B.pb z / 8 = (z - B.pb) / 128 := by unfold gr; omega
  have iff_ : (lo ≤ z ∧ z < hi) ↔ (lo - B.pb) / 128 ≤ gr B.pb z / 8 ∧ gr B.pb z / 8 < (lo - B.pb) / 128 + (hi - lo) / 128 := by rw [g]; omega
  have b0 : B.base false = B.b := rfl
  have b1 : B.base true = B.c := rfl
  unfold bitAt
  generalize gr B.pb z / 8 = j at *
  unfold Bm.clr zf
  rw [b0, b1]
  by_cases c : lo ≤ z ∧ z < hi
  · rw [ite_eq_left (t := false) c]
    have c := iff_.mp c
    cases k
    · rw [b0, ite_eq_right (by omega), ite_eq_left (by omega)]; exact Nat.zero_testBit _
    · rw [b1, ite_eq_left (by omega)]; exact Nat.zero_testBit _
  · rw [ite_eq_right (t := false) c]
    have c := fun h => c (iff_.mpr h)
    cases k
    · rw [b0, ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [b1, ite_eq_right (by omega), ite_eq_right (by omega)]
end

/-! ## The words -/

/-- The words it writes, 0 to 43: the space's frontier and limit, the thread's window, the flag, six words below its SP, the arena's end and frontier, and what the 16 slices say; and those that it reads. -/
def Rcx.fa (C : Rcx) (ac : UInt64) : Nat → UInt64
  | 0 => 0x10000070 | 1 => 0x10000078 | 2 => 0x10005010 + C.z.1 | 3 => 0x10000FC8
  | 4 => UInt64.ofNat C.sp + 18446744073709551600 | 5 => UInt64.ofNat C.sp + 18446744073709551608 | 6 => UInt64.ofNat C.sp + 18446744073709551584 | 7 => UInt64.ofNat C.sp + 18446744073709551592
  | 8 => UInt64.ofNat C.sp + 18446744073709551568 | 9 => UInt64.ofNat C.sp + 18446744073709551576
  | 10 => C.tb + 136 | 11 => ac + 48136
  | 44 => UInt64.ofNat C.sp | 45 => C.tb + 128 | 46 => C.tb + 88 | 47 => 0x10000E00 | 48 => 0x10000E18 | 49 => 0x10000E40 | 50 => 0x10000060 | 51 => C.tb + 200
  | i => ac + 47104 + UInt64.ofNat (64 * ((i - 12) / 2)) + UInt64.ofNat (48 + 8 * ((i - 12) % 2))

/-- Where the pieces are. -/
structure Rcx.RelC (C : Rcx) : Prop where
  e : RtAt C.code C.base (C.A + 4 * 3323) evaW evaT
  r : RtAt C.code C.base (C.A + 4 * 3390) relW relT
  p : RtAt C.code C.base (C.A + 4 * 3424) popW popT

/-- What the end needs when others are stopped, but for the last step, which gives the flag back. -/
structure Rcx.Fs0 (C : Rcx) (ac : UInt64) : Prop where
  lw : Lw (C.fa ac) 44 52
  /-- the words are none of the collector's others, but that word 50 is the count of collections; nor in the heap, nor among the marks; and those that are written are no roots -/
  ae : ∀ i, i < 52 → ∀ j, j < 52 → i < 44 ∨ (j < 40 ∧ (i = 50 → j ≠ 34)) → Ap (C.fa ac i) (C.ea j)
  nh : ∀ i, i < 52 → ∀ y, Bw (C.fa ac i) y → ¬ C.G.H y ∧ ¬ C.G.In y
  nd : ∀ i, i < 44 → ∀ c, C.D c → c + 8 ≤ (C.fa ac i).toNat ∨ (C.fa ac i).toNat + 8 ≤ c
  first : C.rb = 0x10000040
  tab : C.r 0x10000DA8 = C.da
  band : C.r (C.tb + 88) = ac
  flag : C.r 0x10000FC8 ≠ 0
  /-- where the bitmaps are -/
  bp : (sarW (C.r 0x10000E00) 1).toNat = C.G.pb ∧ (sarW (C.r 0x10000E18) 1).toNat = C.G.b
  /-- the arena is where the bitmaps have marks for, and grows by 1 KB at least -/
  ar : C.r (C.tb + 136) ≠ 0 → (C.G.pb ≤ C.G.la ∧ C.G.lb ≤ C.G.pe) ∧ 128 ∣ C.G.la - C.G.pb ∧ 1024 ∣ C.G.lb - C.G.la
/-- And no one waits for the flag. -/
structure Rcx.Fs (C : Rcx) (ac : UInt64) : Prop extends C.Fs0 ac where
  wt : C.Kw (C.tb + 200) ∧ C.r (C.tb + 200) = 0

section
variable {code : List UInt32} {base B q r s e : Nat} {z : Fx} {M : Nat → UInt8} {W : List UInt32} {t : List I} {f : Option Fg}

/-- The registers that count in the arena's part. -/
def keepR : List Nat := [9, 18, 24, 25, 31]
theorem keep32 : ∀ i ∈ keepR, i < 32 := by decide

/-- **A loop that clears 8 bytes a round**, to the end. -/
theorem zero8 [Oth] (hT : RtAt code base B W t)
    (r0 : Cs.goes t [r, q] q Cs.init [true] = (r, { Cs.init with fl := f }, [.q (.lt (.x 12) (.x 13)) false]))
    (r1 : Cs.goes t [r, q] q Cs.init [false] = (q, { Cs.init.ss 12 (.add (.x 12) (.k 8)) with fl := f, m := .wr (.mem 0) (.x 12) (.k 0) 8 }, [.q (.lt (.x 12) (.x 13)) true]))
    (t0 : Cs.goesT t [r, q] q Cs.init [true] = []) (t1 : Cs.goesT t [r, q] q Cs.init [false] = [(.x 12, 8)]) (e64 : e < 2 ^ 64) (hD : ∀ y, s ≤ y → y < e → ¬ Oth.W y) : ∀ (n a : Nat) (R : Nat → UInt64) (m : A64proof.A), a + 8 * n = e → s ≤ a → (R 12).toNat = a → (R 13).toNat = e → Pt B z q (zf M s a) R m →
    Rch code base (fun m' => ∃ R', (∀ i ∈ keepR, R' i = R i) ∧ Pt B z r (zf M s e) R' m') m
  | 0, a, R, m, hn, h1, h12, h13, H => by
    obtain rfl : a = e := by omega
    exact (segQ r0 t0 hT rfl rfl rfl init_ok H (al_mem (q_lt h12 h13 (dF (by omega))) nofun) off_nil).mono fun m1 H1 => ⟨_, fun i hi => init_ok (A := B) (z := z) (M := zf M s a) i (keep32 i hi), H1⟩
  | n + 1, a, R, m, hn, h1, h12, h13, H => by
    refine (segQ r1 t1 hT rfl rfl rfl init_ok H (al_mem (q_lt h12 h13 (dT (by omega))) nofun) (off_in h12 (by omega) (fun y a b => Oth.nd (hD y (by omega) (by omega))) off_nil) (off_in h12 (by omega) (fun y a b => Oth.nr (hD y (by omega) (by omega))) off_nil)).trans fun m1 H1 => ?_
    have H2 := H1
    rw [show (({ Cs.init.ss 12 (.add (.x 12) (.k 8)) with fl := f, m := .wr (.mem 0) (.x 12) (.k 0) 8 } : Cs)).m.mm (Vl.at B z (zf M s a) R) = zf M s (a + 8) by
      show write64 (zf M s a) (R 12) 0 = _
      rw [of_n h12]; exact zf_8 h1 (by omega)] at H2
    refine (zero8 hT r0 r1 t0 t1 e64 hD n (a + 8) _ m1 (by omega) (by omega) ?_ ?_ H2).mono fun m2 ⟨R', x1, x2⟩ => ⟨R', fun i hi => (x1 i hi).trans ?_, x2⟩
    · exact addN (x := R 12) (y := 8) h12 rfl (by have : (8 : UInt64).toNat = 8 := rfl; omega)
    · exact h13
    · revert i; exact al1 rfl (al1 rfl (al1 rfl (al1 rfl (al1 rfl nofun))))
end

section
variable {C : Rcx} {ac : UInt64} {p : Nat} {P M M1 : Nat → UInt8} {R R' V : Nat → UInt64} {m : A64proof.A} {L : List Ob} {S : Nat → Prop} {PL : Nat → List Ob} {AL : List Ob}

/-- The registers that count after the swap. -/
theorem Kt.of (h : Kt C p R) (e : ∀ i ∈ [18, 24, 25, 31], R' i = R i) : Kt C p R' :=
  ⟨(e 31 (by decide)).trans h.sp, (e 18 (by decide)).trans h.r18, (congrArg UInt64.toNat (e 24 (by decide))).trans h.r24, (congrArg UInt64.toNat (e 25 (by decide))).trans h.r25⟩

/-- **The counters**, as `fin_e`, when others are stopped: the end is not reached yet. -/
theorem fin_es [Oth] (hf : C.Fin) (hc : C.FinC) (h : Kt C p R) (he : Em C P V M) (h28 : V 28 = 1) (H : Pt (C.A + 4 * 3286) C.z 0 M R m) (o : C.Oe := by exact .none) (rw' : Unr (· < 40) C.ea := by exact .nr) :
    Rch C.code C.base (fun m' => ∃ R' V', Kt C p R' ∧ Em C P V' m'.mem ∧ (∀ i, i < 52 → i ≠ 29 → ¬ (35 ≤ i ∧ i ≤ 39) → V' i = V i) ∧ V' 29 = 0 ∧ Pt (C.A + 4 * 3323) C.z 0 m'.mem R' m') m := by
  have hl := hf.loc
  have n28 : (Ex.add (.x 31) (.k 16)).w (Vl.at (C.A + 4 * 3286) C.z M R) = C.ea 28 := by show R 31 + 16 = _; rw [h.sp]; rfl
  have q28 : (Ex.ld (.mem 0) (.add (.x 31) (.k 16)) 8).w (Vl.at (C.A + 4 * 3286) C.z M R) = 1 := (he.ld rfl 28 (by decide) n28).trans h28
  have hn : ∀ b, ∀ q ∈ cnL b, q.1 < 40 ∧ q.2.1.w (Vl.at (C.A + 4 * 3286) C.z M R) = C.ea q.1 := fun b => by
    cases b
    · exact al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ nofun))))
    · exact al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ nofun)))))
  have hfi : ∀ (b : Bool) {m1 : A64proof.A} {R1 : Nat → UInt64}, Pt (C.A + 4 * 3286) C.z 37 ((nest (cnL b)).mm (Vl.at (C.A + 4 * 3286) C.z M R)) R1 m1 → Kt C p R1 →
      ∃ R' V', Kt C p R' ∧ Em C P V' m1.mem ∧ (∀ i, i < 52 → i ≠ 29 → ¬ (35 ≤ i ∧ i ≤ 39) → V' i = V i) ∧ V' 29 = 0 ∧ Pt (C.A + 4 * 3323) C.z 0 m1.mem R' m1 := fun b {m1 R1} H1 k => by
    refine ⟨R1, _, k, by rw [H1.mem]; exact he.nest hl rfl _ (hn b), fun i hi a c => ?_, ?_, (Pt.me H1).next (by omega)⟩
    · refine sets_non ?_
      have : ∀ b, ∀ i, i < 52 → i ≠ 29 → ¬ (35 ≤ i ∧ i ≤ 39) → (cnL b).find? (fun q => q.1 == i) = none := by decide
      exact this b i hi a c
    · cases b <;> rfl
  have nm : ∀ x ∈ ([(.add (.x 31) (.k 16), 28), (wnA, 29), (.k 0x1000FF20, 38), (.k 0x1000FF28, 39), (.k 0x1000FF10, 36), (.k 0x1000FF08, 35), (.k 0x1000FF18, 37)] : Nms), x.2 < 52 ∧ x.1.w (Vl.at (C.A + 4 * 3286) C.z M R) = C.ea x.2 :=
    al1 ⟨by decide, n28⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ nofun))))))
  have on : ∀ {T : List (Ex × Nat)}, T.all (fun p => decide (p.2 ≤ 8) && (Nms.ix [(.k 0x1000FF00, 31), (.add (.x 31) (.k 16), 28), (wnA, 29), (.k 0x1000FF20, 38), (.k 0x1000FF28, 39), (.k 0x1000FF10, 36), (.k 0x1000FF08, 35), (.k 0x1000FF18, 37)] p.1).isSome) = true →
      OffE Oth.D (Vl.at (C.A + 4 * 3286) C.z M R) T := fun hT => o.at_ _ hT (al1 ⟨by decide, rfl⟩ nm)
  cases c : (Qn.lt (.ld (.mem 0) (.k 0x1000FF10) 8) tmD).val (Vl.at (C.A + 4 * 3286) C.z M R) with
  | false =>
    exact (segQ gHs gHsT hc.e rfl rfl rfl init_ok H (cs_ok hl _ [.q (.lt (.ld (.mem 0) (.k 0x1000FF10) 8) tmD) false, .q (.eq (.ld (.mem 0) (.add (.x 31) (.k 16)) 8) (.k 1)) true] (by decide) nm
      (al_mem c (al_mem (q_e (u := 1) (v := 1) true q28 rfl rfl) nofun))) (on (by decide)) (rw'.nest _ (hn false))).mono fun m1 H1 => hfi false H1 ⟨h.sp, h.r18, h.r24, h.r25⟩
  | true =>
    exact (segQ gIs gIsT hc.e rfl rfl rfl init_ok H (cs_ok hl _ [.q (.lt (.ld (.mem 0) (.k 0x1000FF10) 8) tmD) true, .q (.eq (.ld (.mem 0) (.add (.x 31) (.k 16)) 8) (.k 1)) true] (by decide) nm
      (al_mem c (al_mem (q_e (u := 1) (v := 1) true q28 rfl rfl) nofun))) (on (by decide)) (rw'.nest _ (hn true))).mono fun m1 H1 => hfi true H1 ⟨h.sp, h.r18, h.r24, h.r25⟩

/-! ## The arena -/

theorem fa_sl (k : Nat) (hk : k < 16) : C.fa ac (12 + 2 * k) = ac + 47104 + UInt64.ofNat (64 * k) + 48 ∧ C.fa ac (13 + 2 * k) = ac + 47104 + UInt64.ofNat (64 * k) + 56 := by
  have : ∀ i, 12 ≤ i → i < 44 → C.fa ac i = ac + 47104 + UInt64.ofNat (64 * ((i - 12) / 2)) + UInt64.ofNat (48 + 8 * ((i - 12) % 2)) := fun i h1 h2 => by
    unfold Rcx.fa; split <;> first | omega | rfl
  constructor
  · rw [this _ (by omega) (by omega), show (12 + 2 * k - 12) / 2 = k by omega, show (12 + 2 * k - 12) % 2 = 0 by omega]; rfl
  · rw [this _ (by omega) (by omega), show (13 + 2 * k - 12) / 2 = k by omega, show (13 + 2 * k - 12) % 2 = 1 by omega]; rfl

/-- **The slices are emptied**: `n + 1` are left. -/
theorem slices [Oth] (hl : Lw (C.fa ac) 44 52) (hT : RtAt C.code C.base (C.A + 4 * 3323) evaW evaT) (oF : Ow (C.fa ac) 51 := by exact .none) (rF : Unr (fun i => 10 ≤ i ∧ i < 44) (C.fa ac) := by exact .nr) : ∀ (n k : Nat) (V R : Nat → UInt64) (m : A64proof.A), k + n + 1 = 16 → R 10 = UInt64.ofNat (n + 1) →
    R 11 = ac + 47104 + UInt64.ofNat (64 * k) → Ew (C.fa ac) 44 52 P V m.mem → (∀ i, 12 ≤ i → i < 12 + 2 * k → V i = 0) → Pt (C.A + 4 * 3323) C.z 60 m.mem R m →
    Rch C.code C.base (fun m' => ∃ R' V', (∀ i ∈ keepR, R' i = R i) ∧ Ew (C.fa ac) 44 52 P V' m'.mem ∧ (∀ i, 12 ≤ i → i < 44 → V' i = 0) ∧ (∀ i, i < 12 ∨ 44 ≤ i → V' i = V i) ∧
      Pt (C.A + 4 * 3323) C.z 66 m'.mem R' m') m := by
  intro n
  induction n with
  | zero =>
    intro k V R m hk h10 h11 he hv H
    obtain ⟨s1, s2⟩ := fa_sl (C := C) (ac := ac) k (by omega)
    have h1 := he.nest hl (ρ := Vl.at (C.A + 4 * 3323) C.z m.mem R) rfl [(13 + 2 * k, .add (.x 11) (.k 56), .k 0), (12 + 2 * k, .add (.x 11) (.k 48), .k 0)]
      (al1 ⟨by show 13 + 2 * k < 44; omega, by show R 11 + 56 = _; rw [h11, s2]⟩ (al1 ⟨by show 12 + 2 * k < 44; omega, by show R 11 + 48 = _; rw [h11, s1]⟩ nofun))
    refine (segQ vS1 vS1T hT rfl rfl rfl init_ok H (al_mem (q_e (u := 0) (v := 0) true (by show R 10 + 18446744073709551615 = 0; rw [h10]; rfl) rfl rfl) nofun) (off_w (a := C.fa ac (12 + 2 * k)) (by show R 11 + 48 = _; rw [h11, s1]) (oF _ (by omega)) (off_w (a := C.fa ac (13 + 2 * k)) (by show R 11 + 56 = _; rw [h11, s2]) (oF _ (by omega)) off_nil)) (off_w (a := C.fa ac (13 + 2 * k)) (by show R 11 + 56 = _; rw [h11, s2]) (rF _ (by omega)) (off_w (a := C.fa ac (12 + 2 * k)) (by show R 11 + 48 = _; rw [h11, s1]) (rF _ (by omega)) off_nil))).mono fun m1 H1 =>
      ⟨_, _, ?_, by rw [H1.mem]; exact h1, fun i a b => ?_, fun i a => ?_, Pt.me H1⟩
    · exact al1 rfl (al1 rfl (al1 rfl (al1 rfl (al1 rfl nofun))))
    · show set (set V _ _) _ _ i = 0
      unfold set; split
      · rfl
      · split
        · rfl
        · exact hv i a (by omega)
    · show set (set V _ _) _ _ i = _
      unfold set; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ n ih =>
    intro k V R m hk h10 h11 he hv H
    obtain ⟨s1, s2⟩ := fa_sl (C := C) (ac := ac) k (by omega)
    have h1 := he.nest hl (ρ := Vl.at (C.A + 4 * 3323) C.z m.mem R) rfl [(13 + 2 * k, .add (.x 11) (.k 56), .k 0), (12 + 2 * k, .add (.x 11) (.k 48), .k 0)]
      (al1 ⟨by show 13 + 2 * k < 44; omega, by show R 11 + 56 = _; rw [h11, s2]⟩ (al1 ⟨by show 12 + 2 * k < 44; omega, by show R 11 + 48 = _; rw [h11, s1]⟩ nofun))
    have e10 : R 10 + 18446744073709551615 = UInt64.ofNat (n + 1) := by
      have := dec1 (w := R 10) (j := n + 1) (by rw [h10]; exact on (by omega))
      exact of_n this
    refine (segQ vS0 vS0T hT rfl rfl rfl init_ok H (al_mem (q_e (u := UInt64.ofNat (n + 1)) (v := 0) false e10 rfl (dF fun q => ?_)) nofun) (off_w (a := C.fa ac (12 + 2 * k)) (by show R 11 + 48 = _; rw [h11, s1]) (oF _ (by omega)) (off_w (a := C.fa ac (13 + 2 * k)) (by show R 11 + 56 = _; rw [h11, s2]) (oF _ (by omega)) off_nil)) (off_w (a := C.fa ac (13 + 2 * k)) (by show R 11 + 56 = _; rw [h11, s2]) (rF _ (by omega)) (off_w (a := C.fa ac (12 + 2 * k)) (by show R 11 + 48 = _; rw [h11, s1]) (rF _ (by omega)) off_nil))).trans fun m1 H1 => ?_
    · have := congrArg UInt64.toNat q; rw [on (by omega)] at this; exact absurd this (Nat.succ_ne_zero n)
    refine (ih (k + 1) (set (set V (12 + 2 * k) 0) (13 + 2 * k) 0) _ m1 (by omega) ?_ ?_ (by rw [H1.mem]; exact h1) (fun i a b => ?_) (Pt.me H1)).mono fun m2 ⟨R2, V2, x1, x2, x3, x4, x5⟩ => ⟨R2, V2, fun i hi => (x1 i hi).trans ?_, x2, x3, fun i a => (x4 i a).trans ?_, x5⟩
    · exact e10
    · show R 11 + 64 = _
      rw [h11, UInt64.add_assoc (ac + 47104), Nat.mul_add, UInt64.ofNat_add]; rfl
    · show set (set V _ _) _ _ i = 0
      unfold set; split
      · rfl
      · split
        · rfl
        · exact hv i a (by omega)
    · revert i; exact al1 rfl (al1 rfl (al1 rfl (al1 rfl (al1 rfl nofun))))
    · show set (set V _ _) _ _ i = _
      unfold set; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- What `eva_ok` needs of the words. -/
structure Rcx.Ev (C : Rcx) (ac : UInt64) (M : Nat → UInt8) : Prop where
  tb : read64 M (C.fa ac 44) = C.tb
  bd : read64 M (C.fa ac 46) = ac
  pb : (sarW (read64 M (C.fa ac 47)) 1).toNat = C.G.pb
  b : (sarW (read64 M (C.fa ac 48)) 1).toNat = C.G.b
  c : (sarW (read64 M (C.fa ac 49)) 1).toNat = C.G.c
  ar : (read64 M (C.fa ac 10) = 0 ∧ C.G.la = C.G.lb) ∨
    (read64 M (C.fa ac 10) ≠ 0 ∧ read64 M (C.fa ac 45) = UInt64.ofNat C.G.la ∧ read64 M (C.fa ac 10) = UInt64.ofNat C.G.lb ∧ (C.G.pb ≤ C.G.la ∧ C.G.lb ≤ C.G.pe) ∧ 128 ∣ C.G.la - C.G.pb ∧ 1024 ∣ C.G.lb - C.G.la)

/-- What is in the words after the arena's part, `u`: it was in use. -/
def evV (C : Rcx) (u : Prop) [Decidable u] (V : Nat → UInt64) (i : Nat) : UInt64 :=
  if u then (if i = 10 then 0 else if i = 11 then UInt64.ofNat C.G.la else if 12 ≤ i ∧ i < 44 then 0 else V i) else V i

/-- Clearing leaves the words alone. -/
theorem ca_out (ho : C.G.Ok) (cv : C.G.la = C.G.lb ∨ (C.G.pb ≤ C.G.la ∧ C.G.lb ≤ C.G.pe)) {y : Nat} (h : ¬ C.G.In y) (h' : ¬ (C.G.la ≤ y ∧ y < C.G.lb)) : C.ca M y = M y := by
  unfold Rcx.ca zf
  rw [ite_eq_right h']
  rcases cv with e | cv
  · rw [← e, Bm.clr_nil]
  · exact Bm.clr_out cv ho.ne.2.2 h

theorem Pt.zn {A pc : Nat} {z : Fx} (s : Nat) (H : Pt A z pc M R m) : Pt A z pc (zf M s s) R m := by rw [zf_nil]; exact H
theorem mk_ok {g b pb : Nat} {x y v : UInt64} (h1 : x.toNat = g) (h2 : y.toNat = pb) (h3 : v.toNat = b) (le : pb ≤ g) (lt : b + (g - pb) / 128 < 2 ^ 64) : ((x - y) >>> (7 : Nat).toUInt64 + v).toNat = b + (g - pb) / 128 := by
  have s7 : ∀ x : UInt64, (x >>> (7 : Nat).toUInt64).toNat = x.toNat / 128 := fun x => by rw [UInt64.toNat_shiftRight, show (7 : Nat).toUInt64.toNat % 64 = 7 from rfl, Nat.shiftRight_eq_div_pow]
  rw [addN (a := (g - pb) / 128) (b := b) ((s7 _).trans (congrArg (· / 128) (subN h1 h2 le))) h3 (by omega)]; omega
theorem dsp {b g l pb : Nat} (h : pb ≤ g) (h2 : g ≤ l) (d : 128 ∣ g - pb) : b + (l - pb) / 128 = b + (g - pb) / 128 + (l - g) / 128 := by omega
abbrev xA : Ex := .ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 128)) 8
abbrev xB : Ex := .ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 136)) 8
abbrev xA9 : Ex := .ld (.mem 0) (.add (.x 9) (.k 128)) 8
abbrev xB9 : Ex := .ld (.mem 0) (.add (.x 9) (.k 136)) 8
abbrev lsr1 (a : UInt64) : Ex := .sar (.ld (.mem 0) (.k a) 8) 1

set_option maxHeartbeats 1000000 in
/-- **The arena is cleared**, if it has been emptied. -/
theorem eva_ok [Oth] (ho : C.G.Ok) (hF : C.Fs0 ac) (hv : C.RelC) (h : Kt C p R) (E : C.Ev ac M) (H : Pt (C.A + 4 * 3323) C.z 0 M R m)
    (oH : ∀ y, C.G.H y → ¬ Oth.W y := by exact fun _ _ => Oth.nwn id) (oI : ∀ k y, C.G.H y → ¬ Oth.W (C.G.base k + gr C.G.pb y / 8) := by exact fun _ _ _ => Oth.nwn id) (oF : Ow (C.fa ac) 51 := by exact .none)
    (rF : Unr (fun i => 10 ≤ i ∧ i < 44) (C.fa ac) := by exact .nr) :
    Rch C.code C.base (fun m' => ∃ R', Kt C p R' ∧ Ew (C.fa ac) 44 52 (C.ca M) (evV C (read64 M (C.fa ac 10) ≠ 0) (fun i => read64 M (C.fa ac i))) m'.mem ∧ Pt (C.A + 4 * 3390) C.z 0 m'.mem R' m') m := by
  have hT := hv.e
  have hl := hF.lw
  have rd : ∀ {R : Nat → UInt64} {N : Nat → UInt8} {e : Ex} {i : Nat}, e.w (Vl.at (C.A + 4 * 3323) C.z N R) = C.fa ac i → (Ex.ld (.mem 0) e 8).w (Vl.at (C.A + 4 * 3323) C.z N R) = read64 N (C.fa ac i) := fun {R N e i} h => by
    show readZ N (e.w _) 8 = _; rw [h, readZ_8]
  have t0 : (Ex.ld (.mem 0) (.x 31) 8).w (Vl.at (C.A + 4 * 3323) C.z M R) = C.tb := (rd (R := R) (N := M) (e := .x 31) (i := 44) h.sp).trans E.tb
  have w10 : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 136)) 8).w (Vl.at (C.A + 4 * 3323) C.z M R) = read64 M (C.fa ac 10) := rd (i := 10) (congrArg (· + (136 : UInt64)) t0)
  have f0 : ∀ {l : List (Ex × Nat)}, OffE Oth.D (Vl.at (C.A + 4 * 3323) C.z M R) l → OffE Oth.D (Vl.at (C.A + 4 * 3323) C.z M R) ((.x 31, 8) :: (.add (.ld (.mem 0) (.x 31) 8) (.k 136), 8) :: l) := fun h' =>
    off_w (a := C.fa ac 44) h.sp (oF 44 (by decide)) (off_w (a := C.fa ac 10) (congrArg (· + (136 : UInt64)) t0) (oF 10 (by decide)) h')
  rcases E.ar with ⟨z, e⟩ | ⟨n, a1, a2, cv, d1, d2⟩
  · refine (segQ vF vFT hT rfl rfl rfl init_ok H (al_mem (q_e (v := 0) true w10 rfl (dT z)) nofun) (f0 off_nil)).mono fun m1 H1 => ⟨_, h.of ?_, ?_, (Pt.me H1).next (by omega)⟩
    · exact al1 rfl (al1 rfl (al1 rfl (al1 rfl nofun)))
    · have : C.ca M = M := by unfold Rcx.ca; rw [← e, Bm.clr_nil]; exact zf_nil
      rw [this, H1.mem]
      refine ⟨fun _ _ => rfl, fun i _ => ?_⟩
      unfold evV; rw [ite_eq_right (fun q => q z)]; rfl
  have ne := ho.ne.2.2; have lim := ho.lim
  have bk := ho.bm.bk
  have ln : (C.G.la - C.G.pb) / 128 + (C.G.lb - C.G.la) / 128 ≤ C.G.len := by unfold Bm.len; omega
  -- the words stay while the marks are cleared
  have wd : ∀ {N : Nat → UInt8} {i : Nat}, i < 52 → (∀ y, ¬ C.G.In y → ¬ (C.G.la ≤ y ∧ y < C.G.lb) → N y = M y) → read64 N (C.fa ac i) = read64 M (C.fa ac i) := fun {N i} hi g =>
    rd_bytes (hl.tp i hi) fun y hy => g y (hF.nh i hi y hy).2 fun q => (hF.nh i hi y hy).1 (.inr (.inr q))
  let e0 := C.G.base false + (C.G.la - C.G.pb) / 128
  let e1 := C.G.base true + (C.G.la - C.G.pb) / 128
  let n0 := (C.G.lb - C.G.la) / 128
  have b0 := bk false; have b1 := bk true
  have z1 : ∀ y, ¬ C.G.In y → zf M e0 (e0 + n0) y = M y := fun y h => by unfold zf; exact ite_eq_right fun q => h (Bm.clr_in cv ne false q.1 q.2)
  have z2 : ∀ y, ¬ C.G.In y → zf (zf M e0 (e0 + n0)) e1 (e1 + n0) y = M y := fun y h => Bm.clr_out cv ne h
  have n8 : n0 = 8 * ((C.G.lb - C.G.la) / 1024) := by show (C.G.lb - C.G.la) / 128 = _; omega
  have l0 : e0 + n0 < 2 ^ 64 := by show C.G.base false + (C.G.la - C.G.pb) / 128 + (C.G.lb - C.G.la) / 128 < _; omega
  have l1 : e1 + n0 < 2 ^ 64 := by show C.G.base true + (C.G.la - C.G.pb) / 128 + (C.G.lb - C.G.la) / 128 < _; omega
  -- where the marks begin and end
  have mk : ∀ {k : Bool} {x y v : UInt64}, x = UInt64.ofNat C.G.la → y.toNat = C.G.pb → v.toNat = C.G.base k → ((x - y) >>> (7 : Nat).toUInt64 + v).toNat = C.G.base k + (C.G.la - C.G.pb) / 128 := fun {k x y v} h1 h2 h3 =>
    mk_ok (by rw [h1]; exact on lim.2.2.1) h2 h3 cv.1 (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) ln) _) (bk k))
  have mk' : ∀ {k : Bool} {x y v : UInt64}, x = UInt64.ofNat C.G.lb → y.toNat = C.G.pb → v.toNat = C.G.base k → ((x - y) >>> (7 : Nat).toUInt64 + v).toNat = C.G.base k + (C.G.la - C.G.pb) / 128 + (C.G.lb - C.G.la) / 128 := fun {k x y v} h1 h2 h3 =>
    (mk_ok (g := C.G.lb) (by rw [h1]; exact on lim.2.2.2) h2 h3 (Nat.le_trans cv.1 ne) (by rw [dsp cv.1 ne d1, Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left ln _) (bk k))).trans (dsp cv.1 ne d1)
  have w45 : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 128)) 8).w (Vl.at (C.A + 4 * 3323) C.z M R) = UInt64.ofNat C.G.la := by
    have : xA.w (Vl.at (C.A + 4 * 3323) C.z M R) = read64 M (C.fa ac 45) := rd (R := R) (N := M) (e := .add (.ld (.mem 0) (.x 31) 8) (.k 128)) (i := 45) (congrArg (· + (128 : UInt64)) t0)
    exact this.trans a1
  have wpb : ∀ {N : Nat → UInt8} {R : Nat → UInt64}, (∀ y, ¬ C.G.In y → N y = M y) → ((Ex.sar (.ld (.mem 0) (.k 268439040) 8) 1).w (Vl.at (C.A + 4 * 3323) C.z N R)).toNat = C.G.pb := fun {N R} g => by
    show (sarW (readZ N 268439040 8) 1).toNat = _; rw [readZ_8]; exact (congrArg (fun w => (sarW w 1).toNat) (wd (i := 47) (by decide) fun y a _ => g y a)).trans E.pb
  -- no one else has the marks
  have oM : ∀ (k : Bool) y, C.G.base k + (C.G.la - C.G.pb) / 128 ≤ y → y < C.G.base k + (C.G.la - C.G.pb) / 128 + n0 → ¬ Oth.W y := fun k y h1 h2 => by
    have h2 : y < C.G.base k + (C.G.la - C.G.pb) / 128 + (C.G.lb - C.G.la) / 128 := h2
    have := oI k (C.G.pb + 128 * (y - C.G.base k)) (.inr (.inr ⟨by omega, by omega⟩))
    unfold gr at this
    rwa [show C.G.base k + (C.G.pb + 128 * (y - C.G.base k) - C.G.pb) / 16 / 8 = y by omega] at this
  have fb : ∀ {N : Nat → UInt8} {R : Nat → UInt64} {l : List (Ex × Nat)}, R 9 = C.tb → OffE Oth.D (Vl.at (C.A + 4 * 3323) C.z N R) l →
      OffE Oth.D (Vl.at (C.A + 4 * 3323) C.z N R) ((.add (.x 9) (.k 128), 8) :: (.add (.x 9) (.k 136), 8) :: l) := fun h9 h' =>
    off_w (a := C.fa ac 45) (congrArg (· + (128 : UInt64)) h9) (oF 45 (by decide)) (off_w (a := C.fa ac 10) (congrArg (· + (136 : UInt64)) h9) (oF 10 (by decide)) h')
  -- the start marks
  refine (segQ vU vUT hT rfl rfl rfl init_ok H (al_mem (q_e (v := 0) false w10 rfl (dF n)) nofun)
    (f0 (off_w (a := C.fa ac 45) (congrArg (· + (128 : UInt64)) t0) (oF 45 (by decide)) (off_w (a := C.fa ac 45) (congrArg (· + (128 : UInt64)) t0) (oF 45 (by decide)) (off_w (a := C.fa ac 10) (congrArg (· + (136 : UInt64)) t0) (oF 10 (by decide))
      (off_w (a := C.fa ac 47) rfl (oF 47 (by decide)) (off_w (a := C.fa ac 48) rfl (oF 48 (by decide)) off_nil))))))).trans fun m1 H1 => ?_
  have H1' := Pt.zn (M := M) e0 H1
  refine (zero8 (s := e0) (e := e0 + n0) hT vA0 vA1 vA0T vA1T l0 (oM false) ((C.G.lb - C.G.la) / 1024) e0 _ m1 (by rw [n8]) (Nat.le_refl _) ?_ ?_ H1').trans fun m2 ⟨R2, k2, H2⟩ => ?_
  · exact mk (x := xA.w (Vl.at (C.A + 4 * 3323) C.z M R)) (y := (lsr1 268439040).w (Vl.at (C.A + 4 * 3323) C.z M R)) (v := (lsr1 268439064).w (Vl.at (C.A + 4 * 3323) C.z M R)) w45 (wpb (R := R) fun _ _ => rfl) (by show (sarW (readZ M 268439064 8) 1).toNat = _; rw [readZ_8]; exact E.b)
  · exact mk' (x := xB.w (Vl.at (C.A + 4 * 3323) C.z M R)) (y := (lsr1 268439040).w (Vl.at (C.A + 4 * 3323) C.z M R)) (v := (lsr1 268439064).w (Vl.at (C.A + 4 * 3323) C.z M R)) (w10.trans a2) (wpb (R := R) fun _ _ => rfl) (by show (sarW (readZ M 268439064 8) 1).toNat = _; rw [readZ_8]; exact E.b)
  have K2 : (R2 9 = C.tb) ∧ Kt C p R2 := ⟨(k2 9 (by decide)).trans t0, h.of fun i hi => (k2 i (List.mem_cons_of_mem _ hi)).trans (by revert i; exact al1 rfl (al1 rfl (al1 rfl (al1 rfl nofun))))⟩
  -- the cons marks
  refine (segQ vV vVT hT rfl rfl rfl init_ok H2 nofun (fb K2.1 (off_w (a := C.fa ac 47) rfl (oF 47 (by decide)) (off_w (a := C.fa ac 49) rfl (oF 49 (by decide)) off_nil)))).trans fun m3 H3 => ?_
  have H3' := Pt.zn (M := zf M e0 (e0 + n0)) e1 H3
  have rb : ∀ {N : Nat → UInt8} {R : Nat → UInt64} (_ : R 9 = C.tb) (_ : ∀ y, ¬ C.G.In y → N y = M y), (Ex.ld (.mem 0) (.add (.x 9) (.k 128)) 8).w (Vl.at (C.A + 4 * 3323) C.z N R) = UInt64.ofNat C.G.la ∧
      (Ex.ld (.mem 0) (.add (.x 9) (.k 136)) 8).w (Vl.at (C.A + 4 * 3323) C.z N R) = UInt64.ofNat C.G.lb := fun {N R} h9 g =>
    ⟨(rd (R := R) (N := N) (e := .add (.x 9) (.k 128)) (i := 45) (congrArg (· + (128 : UInt64)) h9)).trans ((wd (by decide) fun y a _ => g y a).trans a1), (rd (R := R) (N := N) (e := .add (.x 9) (.k 136)) (i := 10) (congrArg (· + (136 : UInt64)) h9)).trans ((wd (by decide) fun y a _ => g y a).trans a2)⟩
  have wc : ((Ex.sar (.ld (.mem 0) (.k 268439104) 8) 1).w (Vl.at (C.A + 4 * 3323) C.z (zf M e0 (e0 + n0)) R2)).toNat = C.G.base true := by
    show (sarW (readZ _ 268439104 8) 1).toNat = _; rw [readZ_8]; exact (congrArg (fun w => (sarW w 1).toNat) (wd (i := 49) (by decide) fun y a _ => z1 y a)).trans E.c
  refine (zero8 (s := e1) (e := e1 + n0) hT vB0 vB1 vB0T vB1T l1 (oM true) ((C.G.lb - C.G.la) / 1024) e1 _ m3 (by rw [n8]) (Nat.le_refl _) ?_ ?_ H3').trans fun m4 ⟨R4, k4, H4⟩ => ?_
  · exact mk (x := xA9.w (Vl.at (C.A + 4 * 3323) C.z (zf M e0 (e0 + n0)) R2)) (y := (lsr1 268439040).w (Vl.at (C.A + 4 * 3323) C.z (zf M e0 (e0 + n0)) R2)) (v := (lsr1 268439104).w (Vl.at (C.A + 4 * 3323) C.z (zf M e0 (e0 + n0)) R2)) (rb K2.1 z1).1 (wpb (R := R2) z1) wc
  · exact mk' (x := xB9.w (Vl.at (C.A + 4 * 3323) C.z (zf M e0 (e0 + n0)) R2)) (y := (lsr1 268439040).w (Vl.at (C.A + 4 * 3323) C.z (zf M e0 (e0 + n0)) R2)) (v := (lsr1 268439104).w (Vl.at (C.A + 4 * 3323) C.z (zf M e0 (e0 + n0)) R2)) (rb K2.1 z1).2 (wpb (R := R2) z1) wc
  have K4 : (R4 9 = C.tb) ∧ Kt C p R4 := ⟨(k4 9 (by decide)).trans K2.1, K2.2.of fun i hi => (k4 i (List.mem_cons_of_mem _ hi)).trans (by revert i; exact al1 rfl (al1 rfl (al1 rfl (al1 rfl nofun))))⟩
  -- the arena itself
  refine (segQ vW vWT hT rfl rfl rfl init_ok H4 nofun (fb K4.1 off_nil)).trans fun m5 H5 => ?_
  have H5' := Pt.zn (M := C.G.clr C.G.la C.G.lb M) C.G.la H5
  refine (zero8 (s := C.G.la) (e := C.G.lb) hT vC0 vC1 vC0T vC1T lim.2.2.2 (fun y a b => oH y (.inr (.inr ⟨a, b⟩))) ((C.G.lb - C.G.la) / 8) C.G.la _ m5 (by omega) (Nat.le_refl _) ?_ ?_ H5').trans fun m6 ⟨R6, k6, H6⟩ => ?_
  · exact (congrArg UInt64.toNat (rb K4.1 z2).1).trans (on lim.2.2.1)
  · exact (congrArg UInt64.toNat (rb K4.1 z2).2).trans (on lim.2.2.2)
  have K6 : (R6 9 = C.tb) ∧ Kt C p R6 := ⟨(k6 9 (by decide)).trans K4.1, K4.2.of fun i hi => (k6 i (List.mem_cons_of_mem _ hi)).trans (by revert i; exact al1 rfl (al1 rfl (al1 rfl (al1 rfl nofun))))⟩
  have wd3 : ∀ {i : Nat}, i < 52 → read64 (C.ca M) (C.fa ac i) = read64 M (C.fa ac i) := fun hi => wd hi fun y a b => ca_out ho (.inr cv) a b
  -- its frontier, and the slices
  have r46 : (Ex.ld (.mem 0) (.add (.x 9) (.k 88)) 8).w (Vl.at (C.A + 4 * 3323) C.z (C.ca M) R6) = ac := (rd (R := R6) (N := C.ca M) (e := .add (.x 9) (.k 88)) (i := 46) (congrArg (· + (88 : UInt64)) K6.1)).trans ((wd3 (by decide)).trans E.bd)
  have r45 : (Ex.ld (.mem 0) (.add (.x 9) (.k 128)) 8).w (Vl.at (C.A + 4 * 3323) C.z (C.ca M) R6) = UInt64.ofNat C.G.la := (rd (R := R6) (N := C.ca M) (e := .add (.x 9) (.k 128)) (i := 45) (congrArg (· + (128 : UInt64)) K6.1)).trans ((wd3 (by decide)).trans a1)
  refine (segQ vX vXT hT rfl rfl rfl init_ok H6 nofun
    (off_w (a := C.fa ac 46) (congrArg (· + (88 : UInt64)) K6.1) (oF 46 (by decide)) (off_w (a := C.fa ac 45) (congrArg (· + (128 : UInt64)) K6.1) (oF 45 (by decide)) (off_w (a := C.fa ac 11) (congrArg (· + (48136 : UInt64)) r46) (oF 11 (by decide)) off_nil))) (off_w (a := C.fa ac 11) (congrArg (· + (48136 : UInt64)) r46) (rF 11 (by decide)) off_nil)).trans fun m7 H7 => ?_
  have E7 := (Ew.start (a := C.fa ac) (w := 44) (n := 52) (C.ca M)).nest hl (ρ := Vl.at (C.A + 4 * 3323) C.z (C.ca M) R6) rfl [(11, .add (.ld (.mem 0) (.add (.x 9) (.k 88)) 8) (.k 48136), .ld (.mem 0) (.add (.x 9) (.k 128)) 8)]
    (al1 ⟨by decide, congrArg (· + (48136 : UInt64)) r46⟩ nofun)
  refine (slices (P := C.ca M) hl hT oF rF 15 0 (set (fun i => read64 (C.ca M) (C.fa ac i)) 11 (xA9.w (Vl.at (C.A + 4 * 3323) C.z (C.ca M) R6))) _ m7 rfl ?_ ?_ (by rw [H7.mem]; exact E7) (fun i a b => by omega) (Pt.me H7)).trans fun m8 ⟨R8, V8, k8, E8, v0, v1, H8⟩ => ?_
  · rfl
  · exact (congrArg (· + (47104 : UInt64)) r46).trans (UInt64.add_zero _).symm
  have K8 : (R8 9 = C.tb) ∧ Kt C p R8 := ⟨(k8 9 (by decide)).trans K6.1, K6.2.of fun i hi => (k8 i (List.mem_cons_of_mem _ hi)).trans (by revert i; exact al1 rfl (al1 rfl (al1 rfl (al1 rfl nofun))))⟩
  refine (segQ vY vYT hT rfl rfl rfl init_ok H8 nofun (off_w (a := C.fa ac 10) (congrArg (· + (136 : UInt64)) K8.1) (oF 10 (by decide)) off_nil) (off_w (a := C.fa ac 10) (congrArg (· + (136 : UInt64)) K8.1) (rF 10 (by decide)) off_nil)).mono fun m9 H9 => ⟨_, K8.2.of ?_, ?_, (Pt.me H9).next (by omega)⟩
  · exact al1 rfl (al1 rfl (al1 rfl (al1 rfl nofun)))
  · rw [H9.mem]
    have E9 := E8.nest hl (ρ := Vl.at (C.A + 4 * 3323) C.z m8.mem R8) rfl [(10, .add (.x 9) (.k 136), .k 0)] (al1 ⟨by decide, congrArg (· + (136 : UInt64)) K8.1⟩ nofun)
    refine ⟨E9.fr, fun i hi => (E9.v i hi).trans ?_⟩
    unfold evV; rw [ite_eq_left n]
    show set V8 10 0 i = _
    unfold set; split
    · rfl
    · by_cases c : 12 ≤ i ∧ i < 44
      · rw [ite_eq_right (by omega), ite_eq_left c]; exact v0 i c.1 c.2
      · rw [v1 i (by omega)]
        show set _ 11 _ i = _
        unfold set; split
        · exact r45
        · exact wd3 hi

/-! ## The flag -/

abbrev relL : List (Nat × Ex × Ex) := [(9, .add (.x 31) (.k 18446744073709551576), .x 9), (8, .add (.x 31) (.k 18446744073709551568), .x 8), (7, .add (.x 31) (.k 18446744073709551592), .x 3),
  (6, .add (.x 31) (.k 18446744073709551584), .x 2), (5, .add (.x 31) (.k 18446744073709551608), .x 1), (4, .add (.x 31) (.k 18446744073709551600), .x 0), (3, .k 268439496, .k 0),
  (2, .add (.k 268455952) (.x 41), .ld (.mem 0) (.k 268435552) 8), (1, .k 268435576, .shl (.x 25) 1), (0, .k 268435568, .shl (.x 24) 1)]

theorem relL_v {ρ : Vl} (V : Nat → UInt64) : sets ρ V relL 0 = ρ.x 24 <<< (1 : Nat).toUInt64 ∧ sets ρ V relL 1 = ρ.x 25 <<< (1 : Nat).toUInt64 ∧ sets ρ V relL 2 = (Ex.ld (.mem 0) (.k 268435552) 8).w ρ ∧ sets ρ V relL 3 = 0 :=
  ⟨sets_get (l := relL) (q := (0, .k 268435568, .shl (.x 24) 1)) rfl, sets_get (l := relL) (q := (1, .k 268435576, .shl (.x 25) 1)) rfl, sets_get (l := relL) (q := (2, .add (.k 268455952) (.x 41), .ld (.mem 0) (.k 268435552) 8)) rfl,
    sets_get (l := relL) (q := (3, .k 268439496, .k 0)) rfl⟩

set_option maxRecDepth 10000 in
/-- **The first thread's space gets the caller's frontier and limit, and the flag is cleared.** -/
theorem rel_ok [Oth] (hF : C.Fs ac) (hv : C.RelC) (h : Kt C p R) (he : Ew (C.fa ac) 44 52 P V M) (h0 : V 44 = C.tb) (hw : V 51 = 0) (H : Pt (C.A + 4 * 3390) C.z 0 M R m) (oF : Ow (C.fa ac) 52 := by exact .none)
    (rF : Unr (· < 10) (C.fa ac) := by exact .nr) :
    Rch C.code C.base (fun m' => ∃ R' V', Kt C p R' ∧ Ew (C.fa ac) 44 52 P V' m'.mem ∧ (∀ i, 10 ≤ i → V' i = V i) ∧
      (V' 0 = R' 24 <<< (1 : Nat).toUInt64 ∧ V' 1 = R' 25 <<< (1 : Nat).toUInt64 ∧ V' 2 = V 50 ∧ V' 3 = 0) ∧ Pt (C.A + 4 * 3427) C.z 0 m'.mem R' m') m := by
  have hl := hF.lw
  have q31 : (Ex.ld (.mem 0) (.x 31) 8).w (Vl.at (C.A + 4 * 3390) C.z M R) = C.tb := (he.ld (ρ := Vl.at (C.A + 4 * 3390) C.z M R) rfl 44 (by decide) (e := .x 31) h.sp).trans h0
  have n51 : (Ex.add (.ld (.mem 0) (.x 31) 8) (.k 200)).w (Vl.at (C.A + 4 * 3390) C.z M R) = C.fa ac 51 := congrArg (· + (200 : UInt64)) q31
  have q51 : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 200)) 8).w (Vl.at (C.A + 4 * 3390) C.z M R) = 0 := (he.ld rfl 51 (by decide) n51).trans hw
  have sp : ∀ k : UInt64, (Ex.add (.x 31) (.k k)).w (Vl.at (C.A + 4 * 3390) C.z M R) = UInt64.ofNat C.sp + k := fun k => congrArg (· + k) h.sp
  have h1 := he.nest hl (ρ := Vl.at (C.A + 4 * 3390) C.z M R) rfl relL
    (al1 ⟨by decide, sp _⟩ (al1 ⟨by decide, sp _⟩ (al1 ⟨by decide, sp _⟩ (al1 ⟨by decide, sp _⟩ (al1 ⟨by decide, sp _⟩ (al1 ⟨by decide, sp _⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ nofun))))))))))
  have hn : ∀ p ∈ ((.x 31, 44) :: (.add (.ld (.mem 0) (.x 31) 8) (.k 200), 51) :: relL.map fun q => (q.2.1, q.1) : Nms), p.2 < 52 ∧ p.1.w (Vl.at (C.A + 4 * 3390) C.z M R) = C.fa ac p.2 :=
    al1 ⟨by decide, h.sp⟩ (al1 ⟨by decide, n51⟩ (al1 ⟨by decide, sp _⟩ (al1 ⟨by decide, sp _⟩ (al1 ⟨by decide, sp _⟩ (al1 ⟨by decide, sp _⟩ (al1 ⟨by decide, sp _⟩ (al1 ⟨by decide, sp _⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩
      (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ nofun)))))))))))
  refine (segQ vR vRT hv.r rfl rfl rfl init_ok H (csw_ok hl ((.x 31, 44) :: (.add (.ld (.mem 0) (.x 31) 8) (.k 200), 51) :: relL.map fun q => (q.2.1, q.1))
    [.q (.eq (.ld (.mem 0) (.add (.ld (.mem 0) (.x 31) 8) (.k 200)) 8) (.k 0)) true] (by decide) hn (al_mem (q_e (u := 0) (v := 0) true q51 rfl rfl) nofun))
    (oF.at_ ((.k 268435552, 50) :: (.x 31, 44) :: (.add (.ld (.mem 0) (.x 31) 8) (.k 200), 51) :: relL.map fun q => (q.2.1, q.1)) (by decide) (al1 ⟨by decide, rfl⟩ hn))
    (rF.nest relL fun q hq => ⟨(by decide : ∀ q ∈ relL, q.1 < 10) q hq, (hn (q.2.1, q.1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, hq, rfl⟩)))).2⟩)).trans fun m1 H1 => ?_
  have em : m1.mem = (nest relL).mm (Vl.at (C.A + 4 * 3390) C.z M R) := H1.mem
  obtain ⟨v0, v1, v2, v3⟩ := relL_v (ρ := Vl.at (C.A + 4 * 3390) C.z M R) V
  have H1' := (Pt.me H1).next (A' := C.A + 4 * 3424) (pc' := 0) (by omega)
  have sq : ∀ {k r : UInt64}, 18446744073709551568 + k = r → R 31 + 18446744073709551568 + k = UInt64.ofNat C.sp + r := fun e => by rw [UInt64.add_assoc, h.sp, e]
  refine (segQ vP vPT hv.p rfl rfl rfl init_ok H1' nofun (off_w (a := C.fa ac 8) (congrArg (· + (18446744073709551568 : UInt64)) h.sp) (oF 8 (by decide)) (off_w (a := C.fa ac 9) (sq (k := 8) (r := 18446744073709551576) (by decide)) (oF 9 (by decide)) (off_w (a := C.fa ac 6) (sq (k := 16) (r := 18446744073709551584) (by decide)) (oF 6 (by decide)) (off_w (a := C.fa ac 7) (sq (k := 24) (r := 18446744073709551592) (by decide)) (oF 7 (by decide))
    (off_w (a := C.fa ac 4) (sq (k := 32) (r := 18446744073709551600) (by decide)) (oF 4 (by decide)) (off_w (a := C.fa ac 5) (sq (k := 40) (r := 18446744073709551608) (by decide)) (oF 5 (by decide)) off_nil))))))).mono fun m2 H2 => ⟨_, sets (Vl.at (C.A + 4 * 3390) C.z M R) V relL, ?_, by rw [show m2.mem = m1.mem from H2.mem, em]; exact h1, fun i hi => ?_, ⟨?_, ?_, ?_, ?_⟩, (Pt.me H2).next (by omega)⟩
  · refine ⟨?_, h.r18, h.r24, h.r25⟩
    show R 31 + 18446744073709551568 + 48 = _
    rw [UInt64.add_assoc, h.sp, show (18446744073709551568 + 48 : UInt64) = 0 by decide]; exact UInt64.add_zero _
  · refine sets_non (List.find?_eq_none.mpr ?_)
    have : ∀ q ∈ relL, q.1 < 10 := by decide
    exact fun q hq e => by have := this q hq; have := eq_of_beq e; omega
  · exact v0
  · exact v1
  · exact v2.trans (he.ld (ρ := Vl.at (C.A + 4 * 3390) C.z M R) rfl 50 (by decide) (e := .k 268435552) rfl)
  · exact v3

/-! ## The whole end -/

/-- **What a collection leaves when others were stopped**: as `Ret`, and the words that let them go. -/
structure RetS (C : Rcx) (ac : UInt64) (p : Nat) (M1 : Nat → UInt8) (m : A64proof.A) : Prop where
  rh : Rh C M1 m.mem
  off : ∀ y, ¬ C.G.In y → ¬ (C.G.la ≤ y ∧ y < C.G.lb) → (∀ i, i < 40 → ¬ Bw (C.ea i) y) → (∀ i, i < 44 → ¬ Bw (C.fa ac i) y) → m.mem y = M1 y
  /-- the arena is empty: its bytes are 0, and it has no marks -/
  ar : ∀ y, C.G.la ≤ y → y < C.G.lb → m.mem y = 0 ∧ ∀ k, bitAt m.mem (C.G.base k) C.G.pb y = false
  w : read64 m.mem (C.ea 29) = 0 ∧ read64 m.mem (C.ea 30) = 0 ∧ read64 m.mem (C.ea 32) = UInt64.ofNat C.G.ts <<< (1 : Nat).toUInt64 ∧ read64 m.mem (C.ea 33) = UInt64.ofNat C.G.lo <<< (1 : Nat).toUInt64 ∧
    read64 m.mem (C.ea 34) = C.r (C.rb + 32) + 2 ∧ ∀ i, 40 ≤ i → i < 52 → i ≠ 50 → read64 m.mem (C.ea i) = C.r (C.ea i)
  /-- the flag is cleared -/
  flag : read64 m.mem 0x10000FC8 = 0
  /-- the space's block has where the next objects go, and the limit; the thread has seen this collection -/
  blk : read64 m.mem 0x10000070 = m.reg 24 <<< (1 : Nat).toUInt64 ∧ read64 m.mem 0x10000078 = m.reg 25 <<< (1 : Nat).toUInt64 ∧ read64 m.mem (0x10005010 + C.z.1) = C.r (C.rb + 32) + 2
  /-- if the arena was in use, it and its slices begin anew -/
  sl : read64 m.mem (C.tb + 136) = 0 ∧ (C.r (C.tb + 136) ≠ 0 → read64 m.mem (ac + 48136) = UInt64.ofNat C.G.la ∧ ∀ i, 12 ≤ i → i < 44 → read64 m.mem (C.fa ac i) = 0)
  /-- if not, the word with its end stays -/
  sl0 : C.r (C.tb + 136) = 0 → read64 m.mem (ac + 48136) = read64 M1 (ac + 48136)
  reg : ∀ i, i < 28 → m.reg (frO.getD i 0) = read64 M1 (C.ea i)
  x18 : m.reg 18 = C.x18
  x24 : (m.reg 24).toNat = p
  x25 : (m.reg 25).toNat = C.G.te - rsv (C.G.hi - C.G.lo)
  sp : m.sp = UInt64.ofNat C.sp + 304
  pc : m.pc = read64 M1 (C.ea 26)
  fx : (m.tp, m.q) = C.z

/-- A word that looks like no pointer has stayed. -/
theorem Ended.wn [Oth] (he : Ended C L S p M1) (hC : C.Alb) {a : UInt64} (hk : C.Kw a ∨ (C.D a.toNat ∧ ¬ C.W a.toNat)) (h0 : ∀ x k, ¬ Isp C.G C.M0 (C.r a) x k) : read64 M1 a = C.r a := by
  rcases hk with hk | ⟨hd, hn⟩
  · exact he.kw hC hk
  · have := he.rt _ hd hn; rw [UInt64.ofNat_toNat] at this; exact this.non h0

/-- None of the collector's words is in the heap. -/
theorem ea_nh' [Oth] (hC : C.Alb) (hf : C.Fin) (hg : C.Pg) {i : Nat} (hi : i < 52) {y : Nat} (h : Bw (C.ea i) y) : ¬ C.G.H y := by
  by_cases c : i < 40
  · exact ea_nh hC hf hg c h
  have tp := hf.loc.tp i hi
  unfold Bw at h
  by_cases c' : i = 50
  · subst c'
    have := (hC.ok.rt _ (hC.dx _ (by decide : 0x10000D88 ∈ fixR)).1).2.2 (y - 0x10000D88) (by have : (C.ea 50).toNat = 0x10000D88 := rfl; omega)
    rw [show 0x10000D88 + (y - 0x10000D88) = y by have : (C.ea 50).toNat = 0x10000D88 := rfl; omega] at this; exact this.1
  · have := hC.ok.kp _ (hf.kw i (by omega) hi c' (y - (C.ea i).toNat) (by omega))
    have a := an (a := (C.ea i).toNat) (i := y - (C.ea i).toNat) (by omega)
    rw [UInt64.ofNat_toNat] at a
    rw [a, show (C.ea i).toNat + (y - (C.ea i).toNat) = y by omega] at this; exact this.1

/-- **At word 3390**: all is done but what the block of region 0 gets, and that the flag is given back.  `M1` was memory at the end of the scan loop. -/
def Rcx.AtRel (C : Rcx) (ac : UInt64) (p : Nat) (M1 : Nat → UInt8) (m : A64proof.A) : Prop := ∃ M3 V3 R,
  Em C (C.cl M1) V3 M3 ∧ (∀ i, i < 52 → i ≠ 29 → ¬ (32 ≤ i ∧ i < 40) → V3 i = read64 M1 (C.ea i)) ∧ (V3 29 = 0 ∧ V3 32 = UInt64.ofNat C.G.ts <<< (1 : Nat).toUInt64 ∧ V3 33 = UInt64.ofNat C.G.lo <<< (1 : Nat).toUInt64 ∧ V3 34 = C.r (C.rb + 32) + 2) ∧
  C.Ev ac M3 ∧ Kt C p R ∧ Ew (C.fa ac) 44 52 (C.ca M3) (evV C (read64 M3 (C.fa ac 10) ≠ 0) (fun i => read64 M3 (C.fa ac i))) m.mem ∧ Pt (C.A + 4 * 3390) C.z 0 m.mem R m

theorem w3_of [Oth] (he : Ended C L S p M1) (hC : C.Alb) (hf : C.Fin) (hF : C.Fs0 ac) {M3 : Nat → UInt8} {V3 : Nat → UInt64} (e3 : Em C (C.cl M1) V3 M3) : (∀ y, ¬ C.G.In y → (∀ i, i < 40 → ¬ Bw (C.ea i) y) → M3 y = M1 y) ∧ ∀ i, i < 52 → i ≠ 50 → read64 M3 (C.fa ac i) = read64 M1 (C.fa ac i) := by
  have ce : ∀ y, ¬ C.G.In y → (∀ i, i < 40 → ¬ Bw (C.ea i) y) → M3 y = M1 y := fun y a b => (e3.fr y b).trans (cl_out hC hf a)
  exact ⟨ce, fun i hi n => rd_bytes (hF.lw.tp i hi) fun y hy => ce y (hF.nh i hi y hy).2 fun j hj => (hF.ae i hi j (by omega) (.inr ⟨hj, fun e => absurd e n⟩)).not hy⟩

set_option maxHeartbeats 1000000 in
/-- **From the end of the scan loop to where the flag is given back.**  The clock is read once. -/
theorem fin_rel [Oth] {κ : Nat → Ans} {l : List KEv} (he : Ended C L S p M1) (HC : C.Als PL AL) (hA : C.G.At C.M0) (hf : C.Fin) (hF : C.Fs0 ac) (hc : C.FinC) (hv : C.RelC) (h : Ks C p R) (h26 : (R 26).toNat = p)
    (H : Pt (C.A + 4 * 2487) C.z 100 M1 R m) (o : C.Oe := by exact .none)
    (oF : Ow (C.fa ac) 51 := by exact .none)
    (rE : Unr (· < 40) C.ea := by exact .nr) (rF : Unr (fun i => 10 ≤ i ∧ i < 44) (C.fa ac) := by exact .nr) : RchK κ C.code C.base m l (fun m' l' => (∃ N, l' = ⟨clkCall false, N⟩ :: l) ∧ C.AtRel ac p M1 m') := by
  have hC := HC.toAlb
  have ho := hC.ok.ok
  have w : ∀ i, i < 52 → read64 (C.cl M1) (C.ea i) = read64 M1 (C.ea i) := fun i hi => cl_word hC hf hi
  refine ((fin_clear he hC hf hc h h26 H o).trans fun m1 ⟨R1, k1, H1⟩ =>
    fin_d hC hf hc k1 (cl_kp he hC hf) Em.start H1 o rE).kt.bind fun m1 l1 ⟨⟨R1, V1, k1, e1, a1, a2, a3, a4, H1⟩, el⟩ => ?_
  subst el
  have lt : C.A + 4 * 3286 < 2 ^ 64 := by have := hc.e.top; omega
  refine (RchK.clk9 (κ := κ) (l := l1) (m := m1) (by rw [H1.pc, on (by omega)]; exact hc.t)).bind fun m2 l2 ⟨e2, e3⟩ => ?_
  subst e2; subst e3
  have k2 : Kt C p (upd R1 9 (κ l1.length).ret) := ⟨k1.sp, k1.r18, k1.r24, k1.r25⟩
  have v28 : V1 28 = 1 := by
    rw [a1 28 (by decide) (by decide) (by decide) (by decide)]
    exact (w 28 (by decide)).trans ((he.wn hC (a := C.ea 28) hC.kz (by rw [show C.r (C.ea 28) = 1 from HC.f2.1]; exact HC.f2.2)).trans HC.f2.1)
  refine (Rch.kt (Q := C.AtRel ac p M1) ((fin_es hf hc k2 e1 v28 ((H1.clk (κ l1.length)).next (A' := C.A + 4 * 3286) (pc' := 0) (by omega)) o rE).trans fun m3 ⟨R3, V3, k3, e3, b1, b2, H3⟩ => ?_)).mono fun m5 l5 ⟨x, y⟩ => ⟨⟨m1.mem, y⟩, x⟩
  obtain ⟨ce, w3⟩ := w3_of he hC hf hF e3
  have aw : arW C.M0 = C.tb + 128 := by unfold arW; rw [show read64 C.M0 0x10000DA8 = C.da from hF.tab]; show _ = C.da + 77824 + 128; rw [UInt64.add_assoc, show (77824 + 128 : UInt64) = 77952 by decide]
  have k45 : C.Kw (C.tb + 128) := fun i hi => by rw [← aw]; exact hC.ok.k3 i (by omega)
  have r10 : read64 m3.mem (C.fa ac 10) = C.r (C.tb + 136) := (w3 10 (by decide) (by decide)).trans (he.kw hC HC.ak.1)
  have r45 : read64 m3.mem (C.fa ac 45) = C.r (C.tb + 128) := (w3 45 (by decide) (by decide)).trans (he.kw hC k45)
  have r47 : ∀ i, 47 ≤ i → i < 50 → read64 m3.mem (C.ea i) = C.r (C.ea i) := fun i h1 h2 => (e3.v i (by omega)).trans ((b1 i (by omega) (by omega) (by omega)).trans ((a1 i (by omega) (by omega) (by omega) (by omega)).trans
    ((w i (by omega)).trans (he.wv hC hf (by omega) (by omega) (by omega)))))
  have ar := hA.ar
  rw [ite_eq_right hF.flag, aw, show C.tb + 128 + 8 = C.tb + 136 by rw [UInt64.add_assoc, show (128 + 8 : UInt64) = 136 by decide]] at ar
  have lim := ho.lim; have ne := ho.ne.2.2
  have E : C.Ev ac m3.mem := by
    refine ⟨(w3 44 (by decide) (by decide)).trans ((he.wn hC HC.f0.1 (by rw [HC.f0.2.1]; exact HC.f0.2.2)).trans HC.f0.2.1), (w3 46 (by decide) (by decide)).trans ((he.kw hC HC.pn.2).trans hF.band),
      (congrArg (fun w => (sarW w 1).toNat) (r47 47 (by decide) (by decide))).trans hF.bp.1, (congrArg (fun w => (sarW w 1).toNat) (r47 48 (by decide) (by decide))).trans hF.bp.2,
      (congrArg (fun w => (sarW w 1).toNat) (r47 49 (by decide) (by decide))).trans hf.c, ?_⟩
    by_cases z : C.r (C.tb + 136) = 0
    · refine .inl ⟨r10.trans z, ar.elim (fun q => ?_) And.right⟩
      have : UInt64.ofNat C.G.lb = 0 := q.2.symm.trans z
      have := congrArg UInt64.toNat this; rw [on lim.2.2.2] at this
      have : C.G.lb = 0 := this
      omega
    · obtain ⟨cv, d1, d2⟩ := hF.ar z
      rcases ar with ⟨q1, q2⟩ | ⟨q, -⟩
      · exact .inr ⟨by rw [r10]; exact z, r45.trans q1, r10.trans q2, cv, d1, d2⟩
      · exact absurd q z
  have cv : C.G.la = C.G.lb ∨ (C.G.pb ≤ C.G.la ∧ C.G.lb ≤ C.G.pe) := E.ar.elim (fun q => .inl q.2) fun q => .inr q.2.2.2.1
  refine (eva_ok ho hF hv k3 E H3 hC.ok.oH hC.ok.oI oF rF).mono fun m4 ⟨R4, k4, e4, H4⟩ => ?_
  exact ⟨m3.mem, V3, R4, e3, fun i hi n1 n2 => (b1 i hi n1 (by omega)).trans ((a1 i hi (by omega) (by omega) (by omega)).trans (w i hi)), ⟨b2, (b1 32 (by decide) (by decide) (by decide)).trans a2, (b1 33 (by decide) (by decide) (by decide)).trans a3,
    (b1 34 (by decide) (by decide) (by decide)).trans (a4.trans (by
      show read64 (C.cl M1) (C.ea 34) + 2 = _
      rw [w 34 (by decide), he.wv hC hf (by decide) (by decide) (by decide)]; rfl))⟩, E, k4, e4, H4⟩

/-- What is the same at the return, `m'`, as at word 3390, `m`: memory but for eleven words, and the frame has what the registers will be. -/
structure Rcx.Gv (C : Rcx) (ac : UInt64) (m m' : A64proof.A) : Prop where
  mem : ∀ y, (∀ i, i < 10 → ¬ Bw (C.fa ac i) y) → ¬ Bw (C.ea 30) y → m'.mem y = m.mem y
  fr : ∀ i, i < 28 → m'.reg (frO.getD i 0) = read64 m.mem (C.ea i)
  k : m'.reg 24 = m.reg 24 ∧ m'.reg 25 = m.reg 25

set_option maxHeartbeats 1000000 in
/-- **From there to the return.** -/
theorem rel_gives [Oth] [Oth.Nr] (he : Ended C L S p M1) (HC : C.Als PL AL) (hf : C.Fin) (hg : C.Pg) (hF : C.Fs ac) (hc : C.FinC) (hv : C.RelC) (H : C.AtRel ac p M1 m) (o : C.Oe := by exact .none)
    (oF : Ow (C.fa ac) 52 := by exact .none) : Rch C.code C.base (fun m' => RetS C ac p M1 m' ∧ C.Gv ac m m') m := by
  obtain ⟨M3, V3, R4, e3, v3, ⟨b2, a2, a3, cnt⟩, E, k4, e4, H4⟩ := H
  have hC := HC.toAlb
  have ho := hC.ok.ok
  obtain ⟨ce, w3⟩ := w3_of he hC hf hF.toFs0 e3
  have ne := ho.ne.2.2
  have cv : C.G.la = C.G.lb ∨ (C.G.pb ≤ C.G.la ∧ C.G.lb ≤ C.G.pe) := E.ar.elim (fun q => .inl q.2) fun q => .inr q.2.2.2.1
  have r10 : read64 M3 (C.fa ac 10) = C.r (C.tb + 136) := (w3 10 (by decide) (by decide)).trans (he.kw hC HC.ak.1)
  have ev : ∀ i, 44 ≤ i → evV C (read64 M3 (C.fa ac 10) ≠ 0) (fun i => read64 M3 (C.fa ac i)) i = read64 M3 (C.fa ac i) := fun i hi => by
    unfold evV; split
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rfl
  refine (rel_ok hF hv k4 e4 ((ev 44 (by decide)).trans E.tb) ((ev 51 (by decide)).trans ((w3 51 (by decide) (by decide)).trans ((he.kw hC hF.wt.1).trans hF.wt.2))) H4 oF).trans fun m5 ⟨R5, V5, k5, e5, c1, ⟨c2, c3, c4, c5⟩, H5⟩ => ?_
  -- the collector's words are as they were
  have x5 : ∀ y, ¬ C.G.In y → ¬ (C.G.la ≤ y ∧ y < C.G.lb) → (∀ i, i < 44 → ¬ Bw (C.fa ac i) y) → m5.mem y = M3 y := fun y a b c => (e5.fr y c).trans (ca_out ho cv a b)
  have r5 : ∀ i, i < 52 → read64 m5.mem (C.ea i) = V3 i := fun i hi => (rd_bytes (hf.loc.tp i hi) fun y hy =>
    x5 y (hf.off i hi y hy) (fun q => ea_nh' hC hf hg hi hy (.inr (.inr q))) fun j hj => (hF.ae j (by omega) i hi (.inl hj)).symm.not hy).trans (e3.v i hi)
  refine (fin_f hf hc k5 (Em.start (P := m5.mem)) H5 o).mono fun m6 ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ => ?_
  have lo : ∀ i, i < 28 → read64 m5.mem (C.ea i) = read64 M1 (C.ea i) := fun i hi => by
    rw [r5 i (by omega)]; exact v3 i (by omega) (by omega) (by omega)
  have f6 : ∀ i, i < 44 → read64 m6.mem (C.fa ac i) = V5 i := fun i hi => (rd_bytes (hF.lw.tp i (by omega)) fun y hy => d1.fr y fun j hj => (hF.ae i (by omega) j (by omega) (.inl hi)).not hy).trans (e5.v i (by omega))
  have v6 : ∀ i, i < 52 → i ≠ 30 → read64 m6.mem (C.ea i) = V3 i := fun i hi n => (d1.v i hi).trans ((ite_eq_right n).trans (r5 i hi))
  -- a byte of the bitmaps
  have inb : ∀ y, C.G.In y → m6.mem y = C.ca (C.cl M1) y := fun y hy => by
    refine (d1.fr y fun i hi q => hf.off i (by omega) y q hy).trans ((e5.fr y fun i hi q => (hF.nh i (by omega) y q).2 hy).trans ?_)
    have : M3 y = C.cl M1 y := e3.fr y fun i hi q => hf.off i (by omega) y q hy
    unfold Rcx.ca Bm.clr zf; rw [this]
  have na : ∀ y, C.G.In y → ¬ (C.G.la ≤ y ∧ y < C.G.lb) := fun y hy q => (ho.heap y (.inr (.inr q))).2 hy
  have cbit : ∀ k z, C.G.pb ≤ z → z < C.G.pe → bitAt m6.mem (C.G.base k) C.G.pb z = if C.G.la ≤ z ∧ z < C.G.lb then false else if C.G.lo ≤ z ∧ z < C.G.hi then false else bitAt M1 (C.G.base k) C.G.pb z := fun k z h1 h2 => by
    have cl : bitAt (C.cl M1) (C.G.base k) C.G.pb z = if C.G.lo ≤ z ∧ z < C.G.hi then false else bitAt M1 (C.G.base k) C.G.pb z := Bm.clr_bit ho.bm hg.al.1 hg.al.2 hf.cv ho.ne.1 k h1 h2
    rw [← cl]
    refine (bitAt_agree (M' := m6.mem) (M := C.G.clr C.G.la C.G.lb (C.cl M1)) k h1 h2 fun a ha => (inb a ha).trans ?_).trans ?_
    · unfold Rcx.ca zf; exact ite_eq_right (na a ha)
    · rcases E.ar with ⟨-, e⟩ | ⟨-, -, -, cv, x1, x2⟩
      · rw [← e, Bm.clr_nil, ite_eq_right (by omega)]
      · exact Bm.clr_bit ho.bm x1 (by omega) cv ne k h1 h2
  have off : ∀ y, ¬ C.G.In y → ¬ (C.G.la ≤ y ∧ y < C.G.lb) → (∀ i, i < 40 → ¬ Bw (C.ea i) y) → (∀ i, i < 44 → ¬ Bw (C.fa ac i) y) → m6.mem y = M1 y := fun y a b c d => (d1.fr y c).trans ((x5 y a b d).trans (ce y a c))
  have hh : ∀ y, C.G.H y → (∀ i, i < 40 → ¬ Bw (C.ea i) y) ∧ ∀ i, i < 44 → ¬ Bw (C.fa ac i) y := fun y hy => ⟨fun i hi q => ea_nh hC hf hg hi q hy, fun i hi q => (hF.nh i (by omega) y q).1 hy⟩
  have gv : ∀ y, (∀ i, i < 10 → ¬ Bw (C.fa ac i) y) → ¬ Bw (C.ea 30) y → m6.mem y = m.mem y := fun y n1 n2 => by
    have s1 : m6.mem y = m5.mem y := by
      by_cases q : ∃ i, i < 40 ∧ Bw (C.ea i) y
      · obtain ⟨i, hi, b⟩ := q
        exact word_eq (hf.loc.tp i (by omega)) ((d1.v i (by omega)).trans (ite_eq_right (by rintro rfl; exact n2 b))) b
      · exact d1.fr y fun i hi b => q ⟨i, hi, b⟩
    refine s1.trans ?_
    by_cases q : ∃ i, i < 44 ∧ Bw (C.fa ac i) y
    · obtain ⟨i, hi, b⟩ := q
      have h10 : 10 ≤ i := Nat.le_of_not_lt fun l => n1 i l b
      exact word_eq (hF.lw.tp i (by omega)) ((e5.v i (by omega)).trans ((c1 i h10).trans (e4.v i (by omega)).symm)) b
    · exact (e5.fr y fun i hi b => q ⟨i, hi, b⟩).trans (e4.fr y fun i hi b => q ⟨i, hi, b⟩).symm
  have g30 : ∀ i, i < 31 → m.reg i = R4 i := fun i hi => by
    have := H4.reg i (by omega); unfold A64proof.A.rs at this; rw [ite_eq_right (by omega)] at this; exact this
  refine ⟨?_, gv, fun i hi => ?_, d4.trans (UInt64.toNat_inj.mp (k5.r24.trans (k4.r24.symm.trans (congrArg _ (g30 24 (by decide)).symm)))), d5.trans (UInt64.toNat_inj.mp (k5.r25.trans (k4.r25.symm.trans (congrArg _ (g30 25 (by decide)).symm))))⟩
  rotate_left
  · refine (d2 i hi).trans ((r5 i (by omega)).trans ((v6 i (by omega) (by omega)).symm.trans (rd_bytes (hf.loc.tp i (by omega)) fun y hy => gv y (fun j hj => ?_) ?_)))
    · exact (hF.ae j (by omega) i (by omega) (.inl (by omega))).symm.not hy
    · exact (hf.loc.apn (i := i) (j := 30) (by omega) (by decide) (by omega)).not hy
  refine ⟨⟨fun y h1 h2 => ?_, fun k z h1 h2 => ?_, fun k z h1 h2 h3 h4 => ?_⟩, off, fun y h1 h2 => ⟨?_, fun k => ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, fun i h1 h2 h3 => ?_⟩, (f6 3 (by decide)).trans c5,
    ⟨(f6 0 (by decide)).trans (c2.trans (by rw [d4])), (f6 1 (by decide)).trans (c3.trans (by rw [d5])), (f6 2 (by decide)).trans (c4.trans ((ev 50 (by decide)).trans ?_))⟩, ⟨(f6 10 (by decide)).trans ((c1 10 (by decide)).trans ?_), fun q => ⟨(f6 11 (by decide)).trans ((c1 11 (by decide)).trans ?_), fun i h1 h2 => (f6 i h2).trans ((c1 i (by omega)).trans ?_)⟩⟩, fun q => (f6 11 (by decide)).trans ((c1 11 (by decide)).trans ?_),
    fun i hi => (d2 i hi).trans (lo i hi), d3, by rw [d4]; exact k5.r24, by rw [d5]; exact k5.r25, d6, d7.trans (lo 26 (by decide)), d8⟩
  · have hy : C.G.H y := .inr (.inl ⟨h1, h2⟩)
    exact off y (ho.heap y hy).2 (by have := ho.tl; omega) (hh y hy).1 (hh y hy).2
  · have c := ho.cov z (.inl ⟨h1, h2⟩)
    rw [cbit k z c.1 c.2, ite_eq_left (c := C.G.lo ≤ z ∧ z < C.G.hi) ⟨h1, h2⟩]; exact ite_self _
  · rw [cbit k z h1 h2, ite_eq_right h4, ite_eq_right h3]
  · have hy : C.G.H y := .inr (.inr ⟨h1, h2⟩)
    refine (d1.fr y (hh y hy).1).trans ((e5.fr y (hh y hy).2).trans ?_)
    unfold Rcx.ca zf; exact ite_eq_left ⟨h1, h2⟩
  · have c := ho.cov y (.inr (.inr ⟨h1, h2⟩))
    rw [cbit k y c.1 c.2]; exact ite_eq_left ⟨h1, h2⟩
  · exact (v6 29 (by decide) (by decide)).trans b2
  · refine (d1.v 30 (by decide)).trans ?_
    show read64 m5.mem (C.ea 30) + _ = 0
    rw [r5 30 (by decide), v3 30 (by decide) (by decide) (by decide)]
    show read64 M1 (C.ea 30) + 18446744073709551615 = 0
    rw [he.wv hC hf (by decide) (by decide) (by decide), show C.r (C.ea 30) = 1 from hf.col]; rfl
  · exact (v6 32 (by decide) (by decide)).trans a2
  · exact (v6 33 (by decide) (by decide)).trans a3
  · exact (v6 34 (by decide) (by decide)).trans cnt
  · rw [v6 i h2 (by omega), v3 i h2 (by omega) (by omega)]
    exact (he.wv hC hf (by omega) h2 h3)
  · have : C.fa ac 50 = C.ea 34 := by show (0x10000060 : UInt64) = C.rb + 32; rw [hF.first]; rfl
    show read64 M3 (C.fa ac 50) = _
    rw [this, e3.v 34 (by decide)]; exact cnt
  · unfold evV; split
    · rfl
    · rename_i z; exact Classical.not_not.mp z
  · unfold evV; rw [ite_eq_left (by rw [r10]; exact q)]; rfl
  · unfold evV; rw [ite_eq_left (by rw [r10]; exact q), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩]
  · unfold evV; rw [ite_eq_right (by rw [r10]; exact fun n => n q)]; exact w3 11 (by decide) (by decide)
theorem rel_stopped [Oth] [Oth.Nr] (he : Ended C L S p M1) (HC : C.Als PL AL) (hf : C.Fin) (hg : C.Pg) (hF : C.Fs ac) (hc : C.FinC) (hv : C.RelC) (H : C.AtRel ac p M1 m) (o : C.Oe := by exact .none)
    (oF : Ow (C.fa ac) 52 := by exact .none) : Rch C.code C.base (RetS C ac p M1) m := (rel_gives he HC hf hg hF hc hv H o oF).mono fun _ h => h.1

/-- **From the end of the scan loop to the return**, the others stopped: they are let go.  The clock is read once. -/
theorem fin_stopped [Oth] [Oth.Nr] {κ : Nat → Ans} {l : List KEv} (he : Ended C L S p M1) (HC : C.Als PL AL) (hA : C.G.At C.M0) (hf : C.Fin) (hg : C.Pg) (hF : C.Fs ac) (hc : C.FinC) (hv : C.RelC) (h : Ks C p R) (h26 : (R 26).toNat = p)
    (H : Pt (C.A + 4 * 2487) C.z 100 M1 R m) (o : C.Oe := by exact .none)
    (oF : Ow (C.fa ac) 52 := by exact .none) : RchK κ C.code C.base m l (fun m' l' => (∃ N, l' = ⟨clkCall false, N⟩ :: l) ∧ RetS C ac p M1 m') :=
  (fin_rel he HC hA hf hF.toFs0 hc hv h h26 H o fun i hi => oF i (by omega)).bind fun _ _ ⟨a, r⟩ => (rel_stopped he HC hf hg hF hc hv r o oF).kt.mono fun _ _ ⟨x, e⟩ => ⟨by rw [e]; exact a, x⟩
end
end A64proof.Gcr
