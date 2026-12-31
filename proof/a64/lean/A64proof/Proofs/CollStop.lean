import A64proof.CollStop
import A64proof.Proofs.CollEntry

/-!
# The other threads are stopped

A collection of the first thread's space, when there are other threads.  `Stops`: what must be so at the call: no one has the flag at 0x10000FC8, and no record of the thread table but the caller's says that its thread runs.
`stop_ok`: from the call to the first root.  The collector has the flag, and knows from where to where the lock arena is in use (`Rcx.sm` says what it has written).
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- The words it writes, 0 to 7, and those that it reads: which CPU it is, the lock, the arena's (`ac`: where the band is that they are in), and what each record says of its thread. -/
def Rcx.sa (C : Rcx) (ac : UInt64) : Nat → UInt64
  | 0 => UInt64.ofNat C.sp | 1 => UInt64.ofNat C.sp + 8 | 2 => 0x10000FC8 | 3 => UInt64.ofNat C.sp + 16 | 4 => UInt64.ofNat C.sp + 24
  | 5 => C.da + 0x130C0 | 6 => C.da + 0x13088 | 7 => C.da + 0x13080
  | 8 => C.xa 0 | 9 => C.xa 1 | 10 => C.xa 2 | 11 => 0x10000DC0 | 12 => C.da + 0x13058 | 13 => ac + 0xBC00 | 14 => ac + 0xBC08
  | i => C.da + 0x13168 + UInt64.ofNat (128 * (i - 15))

/-- What the flag gets: twice the thread's number, and 2. -/
def Rcx.tok (C : Rcx) : UInt64 := C.cpu + 2

section
variable (C : Rcx) (ac : UInt64) (P N : Nat → UInt8)
/-- The flag is taken. -/
def Rcx.sA : Nat → UInt8 := write64 (write64 (write64 N (C.sa ac 0) (C.da + 0x13000)) (C.sa ac 1) C.tok) (C.sa ac 2) C.tok
def Rcx.sB : Nat → UInt8 := write64 (C.sA ac N) (C.sa ac 3) 1
/-- `k` records have been looked at. -/
def Rcx.sK (k : Nat) : Nat → UInt8 := write64 (C.sB ac N) (C.sa ac 4) (UInt64.ofNat k)
def Rcx.sC : Nat → UInt8 := write64 (write64 (C.sK ac N 16) (C.sa ac 5) 0) (C.sa ac 6) 0
/-- No one has the lock, and there is something in the arena. -/
def Rcx.arU : Prop := readZ P 0x10000DC0 4 = 0 ∧ ac ≠ 0 ∧ read64 P (ac + 0xBC00) ≠ 0 ∧ (read64 P (ac + 0xBC00)).toNat < (read64 P (ac + 0xBC08)).toNat
instance : Decidable (Rcx.arU ac P) := by unfold Rcx.arU; infer_instance
/-- Memory when the first root is looked at; it was `N` before others were asked to stop, and `P` at the call. -/
def Rcx.sm : Nat → UInt8 :=
  if Rcx.arU ac P then write64 (write64 (C.sC ac N) (C.sa ac 7) (read64 P (ac + 0xBC00))) (C.sa ac 6) (read64 P (ac + 0xBC08)) else C.sC ac N
end

/-- At the call; `N` is memory once the entry has written its words. -/
structure Stops (C : Rcx) (m0 : A64proof.A) (t ac : UInt64) (N : Nat → UInt8) : Prop extends EntB C m0 t N where
  first : C.rb = 0x10000040
  tab : read64 m0.mem 0x10000DA8 ≠ 0
  band : read64 m0.mem (C.sa ac 12) = ac
  ln : ∀ i, i < 31 → (C.sa ac i).toNat + 8 ≤ 2 ^ 64
  ap : ∀ i, i < 31 → ∀ j, j < 8 → i ≠ j → Ap (C.sa ac i) (C.sa ac j)
  /-- those that are only read are none that the entry writes -/
  ae : ∀ i, i < 31 → 8 ≤ i → ∀ j, j < 40 → Ap (C.sa ac i) (C.ea j)
  ea : ∀ i, i < 52 → 32 ≤ i → ∀ j, j < 8 → Ap (C.ea i) (C.sa ac j)
  /-- the others do not run -/
  still : ∀ i, i < 16 → (UInt64.ofNat i + 1) <<< (1 : Nat).toUInt64 ≠ C.tok → read64 m0.mem (C.sa ac (15 + i)) ≠ 3
  mem : C.M0 = C.sm ac m0.mem N

/-- Where the pieces are. -/
structure Rcx.StpC (C : Rcx) : Prop where
  a : RtAx C.code C.base (C.A + 4 * 1492) stpAW stpAT
  b : RtAt C.code C.base (C.A + 4 * 1518) stpBW stpBT
  c : RtAt C.code C.base (C.A + 4 * 1583) stpCW stpCT

theorem wr_wr {M : Nat → UInt8} {a v w : UInt64} (ha : a.toNat + 8 ≤ 2 ^ 64) : write64 (write64 M a v) a w = write64 M a w := by
  funext y
  by_cases h : Bw a y
  · exact wr_in ha h
  · rw [wr_out ha h, wr_out ha h, wr_out ha h]

section
variable {C : Rcx} {M M' N : Nat → UInt8} {m0 m : A64proof.A} {t ac : UInt64} {R : Nat → UInt64}

/-- Memory that is as `N` but for the words that are written. -/
def Rcx.Skp (C : Rcx) (ac : UInt64) (N M : Nat → UInt8) : Prop := ∀ y, (∀ j, j < 8 → ¬ Bw (C.sa ac j) y) → M y = N y
theorem Rcx.Skp.wr (Q : Stops C m0 t ac M') (h : C.Skp ac N M) {j : Nat} (hj : j < 8) (v : UInt64) : C.Skp ac N (write64 M (C.sa ac j) v) := fun y hy => (wr_out (Q.ln j (by omega)) (hy j hj)).trans (h y hy)
theorem Rcx.Skp.rd (h : C.Skp ac N M) {a : UInt64} (la : a.toNat + 8 ≤ 2 ^ 64) (d : ∀ j, j < 8 → Ap a (C.sa ac j)) : read64 M a = read64 N a := rd_bytes la fun y hy => h y fun j hj => (d j hj).not hy

variable (Q : Stops C m0 t ac N)
include Q
theorem Stops.kA : C.Skp ac N (C.sA ac N) := Rcx.Skp.wr Q (Rcx.Skp.wr Q (Rcx.Skp.wr Q (fun _ _ => rfl) (by decide) _) (by decide) _) (by decide) _
theorem Stops.kK (k : Nat) : C.Skp ac N (C.sK ac N k) := Rcx.Skp.wr Q (Rcx.Skp.wr Q Q.kA (by decide) _) (by decide) _
theorem Stops.kC : C.Skp ac N (C.sC ac N) := Rcx.Skp.wr Q (Rcx.Skp.wr Q (Q.kK 16) (by decide) _) (by decide) _
theorem Stops.kM : C.Skp ac N C.M0 := by
  rw [Q.mem]; unfold Rcx.sm; split
  · exact Rcx.Skp.wr Q (Rcx.Skp.wr Q Q.kC (by decide) _) (by decide) _
  · exact Q.kC

theorem Stops.wrd (hM : C.Skp ac N M) {i : Nat} (h1 : 8 ≤ i) (h2 : i < 31) : read64 M (C.sa ac i) = read64 m0.mem (C.sa ac i) :=
  (hM.rd (Q.ln i h2) fun j hj => Q.ap i h2 j hj (by omega)).trans (Q.em.xw (Q.ln i h2) fun j hj => Q.ae i h2 h1 j hj)
theorem Stops.whoT : C.Thr m0.mem ∧ read64 m0.mem 0x10000DA8 = C.da ∧ C.da ≠ 0 ∧ read64 m0.mem (C.xa 3) ≠ 0 ∧ read64 m0.mem (C.xa 4) = 0 ∧ ∀ j, j < 5 → (C.xa j).toNat + 8 ≤ 2 ^ 64 ∧ ∀ i, i < 40 → Ap (C.xa j) (C.ea i) := by
  rcases Q.who with ⟨-, q⟩ | ⟨a, b, c, d, e, -, f⟩
  · exact absurd q Q.tab
  · exact ⟨a, b, c, d, e, f⟩
/-- What the entry has not written is there still, and the block is found. -/
theorem Stops.er {i : Nat} (h1 : 32 ≤ i) (h2 : i < 52) : read64 C.M0 (C.ea i) = read64 m0.mem (C.ea i) :=
  (Q.kM.rd (Q.loc.tp i h2) fun j hj => Q.ea i h2 h1 j hj).trans (Q.toEntB.r h1 h2)
theorem Stops.lk : C.Look C.M0 := by
  have a := Q.whoT.1
  refine .inr ⟨?_, (Q.wrd Q.kM (i := 8) (by decide) (by decide)).trans a.v0, (Q.wrd Q.kM (i := 9) (by decide) (by decide)).trans a.v1, (Q.wrd Q.kM (i := 10) (by decide) (by decide)).trans a.v2, a.n0⟩
  have e : readZ C.M0 0x10000FF8 4 = readZ m0.mem 0x10000FF8 4 := readZ_agree fun i hi => by
    have b := Bw.of (a := C.ea 42) (Q.loc.tp 42 (by decide)) (show i < 8 by omega)
    exact (Q.kM _ fun j hj => (Q.ea 42 (by decide) (by decide) j hj).not b).trans (Q.em.fr _ fun j hj => (Q.loc.apn (i := 42) (by decide) (by omega) (by omega)).not b)
  rw [e]; exact a.gate

/-- It is the first thread's space, and there are others; the flag is taken. -/
theorem stop_a [Oth] [Oth.Nr] (hc : C.EntC) (hs : C.StpC) (h31 : R 31 = UInt64.ofNat C.sp) (h18 : R 18 = C.x18) (h17 : R 17 = C.rb) (h16 : R 16 = 0x10000DA8) (H : Pt (C.A + 4 * 1450) C.z 31 N R m) (o : C.Oe := by exact .none) (os : Ow (C.sa ac) 31 := by exact .none) :
    Rch C.code C.base (fun m' => ∃ R, (R 31 = UInt64.ofNat C.sp ∧ R 18 = C.x18 ∧ R 17 = C.rb) ∧ Pt (C.A + 4 * 1518) C.z 0 (C.sA ac N) R m') m := by
  obtain ⟨T, da, n0, ar, fl, xp⟩ := Q.whoT
  have r40 : (Ex.ld (.mem 0) (.x 16) 8).w (Vl.at (C.A + 4 * 1450) C.z N R) = C.da := by
    have : (Ex.ld (.mem 0) (.x 16) 8).w (Vl.at (C.A + 4 * 1450) C.z N R) = read64 m0.mem 0x10000DA8 := Q.em.ld rfl 40 (by decide) h16
    exact this.trans da
  have w3 : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.x 16) 8) (.k 0x13050)) 8).w (Vl.at (C.A + 4 * 1450) C.z N R) = read64 m0.mem (C.xa 3) := by
    show readZ N (Ex.w _ _ + 0x13050) 8 = _; rw [r40, readZ_8]; exact Q.em.xw (xp 3 (by decide)).1 (xp 3 (by decide)).2
  have s1 : Rch C.code C.base (fun m' => ∃ R', (R' 31 = UInt64.ofNat C.sp ∧ R' 18 = C.x18 ∧ R' 17 = C.rb ∧ R' 9 = C.da + 0x13000) ∧ Pt (C.A + 4 * 1492) C.z 0 N R' m') m := by
    refine (segQ eEs eEsT hc.c rfl rfl rfl init_ok H (al_mem (q_e false r40 rfl (dF n0)) (al_mem (q_e false w3 rfl (dF ar)) (al_mem (q_e (a := .x 17) (b := .k 0x10000040) (u := R 17) (v := 0x10000040) true rfl rfl (dT (h17.trans Q.first))) nofun))) (off_w (a := C.ea 40) h16 (o.w 40 (by decide)) (off_w (a := C.xa 3) (congrArg (· + (0x13050 : UInt64)) r40) (o.x 3 (by decide)) off_nil))).mono
      fun m1 h => ?_
    refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, h.next (A' := C.A + 4 * 1492) (pc' := 0) (by omega)⟩
    · exact h31
    · exact h18
    · exact h17
    · exact congrArg (· + (0x13000 : UInt64)) r40
  refine s1.trans fun m1 ⟨R1, ⟨a31, a18, a17, a9⟩, H1⟩ => ?_
  have N0 : C.Skp ac N N := fun _ _ => rfl
  have v0 : read64 N (0x1000FFE8 + C.z.1) = C.cb := (Q.wrd N0 (i := 8) (by decide) (by decide)).trans T.v0
  have v1 : read64 N (C.cb + 16) = C.cpu := (Q.wrd N0 (i := 9) (by decide) (by decide)).trans T.v1
  have wt : (Ex.add (.ld (.mem 0) (.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16)) 8) (.k 2)).w (Vl.at (C.A + 4 * 1492) C.z N R1) = C.tok := by
    show readZ N (readZ N (0x1000FFE8 + C.z.1) 8 + 16) 8 + 2 = C.cpu + 2
    rw [readZ_8, readZ_8, v0, v1]
  have w9 : (Ex.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16)).w (Vl.at (C.A + 4 * 1492) C.z N R1) = C.sa ac 9 := by
    show readZ N (0x1000FFE8 + C.z.1) 8 + 16 = C.cb + 16; rw [readZ_8, v0]
  have w4 : (Ex.ld (.mem 0) (.k 268439496) 8).w (Vl.at (C.A + 4 * 1492) C.z N R1) = 0 := by
    show readZ N 0x10000FC8 8 = 0; rw [readZ_8]; exact (Q.em.xw (xp 4 (by decide)).1 (xp 4 (by decide)).2).trans fl
  have dj : ∀ {i j : Nat}, i < 31 → j < 8 → i ≠ j → ∀ {e f : Ex} {ρ : Vl}, e.w ρ = C.sa ac i → f.w ρ = C.sa ac j → (Cn.dj e 8 f 8).holds ρ := fun h1 h2 h3 _ _ _ h4 h5 =>
    c_dj (congrArg UInt64.toNat h4) (congrArg UInt64.toNat h5) (Q.ln _ h1) (Q.ln _ (by omega)) (Q.ap _ h1 _ h2 h3)
  refine (segX sA sAT hs.a rfl rfl rfl init_ok H1 (al_mem (dj (i := 2) (j := 1) (by decide) (by decide) (by decide) rfl (congrArg (· + (8 : UInt64)) a31)) (al_mem (dj (i := 2) (j := 0) (by decide) (by decide) (by decide) rfl a31)
    (al_mem (q_e (u := 0) (v := 0) true w4 rfl rfl) nofun))) (os.at_ [(.add (.k 268500968) (.x 41), 8), (.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16), 9), (.x 31, 0), (.add (.x 31) (.k 8), 1), (.k 268439496, 2)] (by decide)
    (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, w9⟩ (al1 ⟨by decide, a31⟩ (al1 ⟨by decide, congrArg (· + (8 : UInt64)) a31⟩ (al1 ⟨by decide, rfl⟩ nofun))))))).mono fun m2 H2 => ?_
  have em : m2.mem = C.sA ac N := by
    rw [H2.mem]
    show write64 (write64 (write64 N (R1 31) (R1 9)) (R1 31 + 8) (Ex.w _ _)) 0x10000FC8 (Ex.w _ _) = _
    rw [wt, a31, a9]; rfl
  have H3 := (Pt.me H2).next (A' := C.A + 4 * 1518) (pc' := 0) (by omega)
  rw [em] at H3
  refine ⟨_, ⟨?_, ?_, ?_⟩, H3⟩
  · exact a31
  · exact a18
  · exact a17

omit Q in
theorem sa_rec (k : Nat) : C.sa ac (15 + k) = C.da + 0x13168 + UInt64.ofNat (128 * k) := by rw [Nat.add_comm]; rfl
omit Q in
theorem k7 : ∀ k, k < 16 → UInt64.ofNat k <<< (7 : Nat).toUInt64 = UInt64.ofNat (128 * k) ∧ UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by decide

/-- **The records are looked at**: `n` are left. -/
theorem stop_loop [Oth] [Oth.Nr] (hs : C.StpC) (os : Ow (C.sa ac) 31 := by exact .none) : ∀ (n k : Nat) (R : Nat → UInt64) (m : A64proof.A), k + n = 16 → R 31 = UInt64.ofNat C.sp → R 18 = C.x18 → R 17 = C.rb → Pt (C.A + 4 * 1518) C.z 4 (C.sK ac N k) R m →
    Rch C.code C.base (fun m' => ∃ R, (R 31 = UInt64.ofNat C.sp ∧ R 18 = C.x18 ∧ R 17 = C.rb) ∧ Pt (C.A + 4 * 1583) C.z 0 (C.sK ac N 16) R m') m := by
  have dj : ∀ {i j : Nat}, i < 31 → j < 8 → i ≠ j → ∀ {e f : Ex} {ρ : Vl}, e.w ρ = C.sa ac i → f.w ρ = C.sa ac j → (Cn.dj e 8 f 8).holds ρ := fun h1 h2 h3 _ _ _ h4 h5 =>
    c_dj (congrArg UInt64.toNat h4) (congrArg UInt64.toNat h5) (Q.ln _ h1) (Q.ln _ (by omega)) (Q.ap _ h1 _ h2 h3)
  intro n
  induction n with
  | zero =>
    intro k R m hk h31 h18 h17 H
    obtain rfl : k = 16 := by omega
    have c : (Ex.ld (.mem 0) (.add (.x 31) (.k 24)) 8).w (Vl.at (C.A + 4 * 1518) C.z (C.sK ac N 16) R) = 16 := by
      show readZ _ (R 31 + 24) 8 = _; rw [readZ_8, h31]; exact read64_write64 _ _ _
    exact (segQ sLe sLeT hs.b rfl rfl rfl init_ok H (al_mem (q_lt (u := 16) (v := 16) (congrArg UInt64.toNat c) rfl rfl) nofun) (off_w (a := C.sa ac 4) (congrArg (· + (24 : UInt64)) h31) (os 4 (by decide)) off_nil)).mono fun m1 H1 => by
      refine ⟨_, ⟨?_, ?_, ?_⟩, H1.next (A' := C.A + 4 * 1583) (pc' := 0) (by omega)⟩; exact h31; exact h18; exact h17
  | succ n ih =>
    intro k R m hk h31 h18 h17 H
    have k16 : k < 16 := by omega
    have e7 := k7 k k16
    have c : (Ex.ld (.mem 0) (.add (.x 31) (.k 24)) 8).w (Vl.at (C.A + 4 * 1518) C.z (C.sK ac N k) R) = UInt64.ofNat k := by
      show readZ _ (R 31 + 24) 8 = _; rw [readZ_8, h31]; exact read64_write64 _ _ _
    have rdK : ∀ j, j < 2 → read64 (C.sK ac N k) (C.sa ac j) = read64 (C.sA ac N) (C.sa ac j) := fun j hj =>
      (rd_apart (Q.ln 4 (by decide)) (Q.ln j (by omega)) (Q.ap j (by omega) 4 (by decide) (by omega))).trans (rd_apart (Q.ln 3 (by decide)) (Q.ln j (by omega)) (Q.ap j (by omega) 3 (by decide) (by omega)))
    have d0 : (Ex.ld (.mem 0) (.x 31) 8).w (Vl.at (C.A + 4 * 1518) C.z (C.sK ac N k) R) = C.da + 0x13000 := by
      show readZ _ (R 31) 8 = _
      rw [readZ_8, h31]
      refine (rdK 0 (by decide)).trans ((rd_apart (Q.ln 2 (by decide)) (Q.ln 0 (by decide)) (Q.ap 0 (by decide) 2 (by decide) (by decide))).trans
        ((rd_apart (Q.ln 1 (by decide)) (Q.ln 0 (by decide)) (Q.ap 0 (by decide) 1 (by decide) (by decide))).trans (read64_write64 _ _ _)))
    have d1 : (Ex.ld (.mem 0) (.add (.x 31) (.k 8)) 8).w (Vl.at (C.A + 4 * 1518) C.z (C.sK ac N k) R) = C.tok := by
      show readZ _ (R 31 + 8) 8 = _
      rw [readZ_8, h31]
      exact (rdK 1 (by decide)).trans ((rd_apart (Q.ln 2 (by decide)) (Q.ln 1 (by decide)) (Q.ap 1 (by decide) 2 (by decide) (by decide))).trans (read64_write64 _ _ _))
    have q1 : (Cn.q (.lt (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) (.k 16)) true).holds (Vl.at (C.A + 4 * 1518) C.z (C.sK ac N k) R) := q_lt (u := k) (v := 16) (by rw [c]; exact on (by omega)) rfl (dT k16)
    have c2 : (Ex.shl (.add (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) (.k 1)) 1).w (Vl.at (C.A + 4 * 1518) C.z (C.sK ac N k) R) = (UInt64.ofNat k + 1) <<< (1 : Nat).toUInt64 := by
      show (Ex.w _ _ + 1) <<< _ = _; rw [c]
    have em : write64 (C.sK ac N k) (R 31 + 24) ((Ex.ld (.mem 0) (.add (.x 31) (.k 24)) 8).w (Vl.at (C.A + 4 * 1518) C.z (C.sK ac N k) R) + 1) = C.sK ac N (k + 1) := by
      rw [c, h31, e7.2]; exact wr_wr (Q.ln 4 (by decide))
    have n0 : (Ex.x 31).w (Vl.at (C.A + 4 * 1518) C.z (C.sK ac N k) R) = C.sa ac 0 := h31
    have n1 : (Ex.add (.x 31) (.k 8)).w (Vl.at (C.A + 4 * 1518) C.z (C.sK ac N k) R) = C.sa ac 1 := congrArg (· + (8 : UInt64)) h31
    have n4 : (Ex.add (.x 31) (.k 24)).w (Vl.at (C.A + 4 * 1518) C.z (C.sK ac N k) R) = C.sa ac 4 := congrArg (· + (24 : UInt64)) h31
    by_cases own : (UInt64.ofNat k + 1) <<< (1 : Nat).toUInt64 = C.tok
    · refine (segQ sLo sLoT hs.b rfl rfl rfl init_ok H (al_mem q1 (al_mem (q_e true c2 d1 (dT own)) nofun)) (off_w n4 (os 4 (by decide)) (off_w n0 (os 0 (by decide)) (off_w n4 (os 4 (by decide)) (off_w n1 (os 1 (by decide)) off_nil))))).trans fun m1 H1 => ?_
      have H2 := Pt.me H1
      rw [H1.mem.trans em] at H2
      refine ih (k + 1) _ m1 (by omega) ?_ ?_ ?_ H2
      · exact h31
      · exact h18
      · exact h17
    · have as : (Ex.add (.add (.shl (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) 7) (.ld (.mem 0) (.x 31) 8)) (.k 360)).w (Vl.at (C.A + 4 * 1518) C.z (C.sK ac N k) R) = C.sa ac (15 + k) := by
        rw [sa_rec]
        show Ex.w _ _ <<< _ + Ex.w _ _ + 360 = C.da + 0x13168 + UInt64.ofNat (128 * k)
        rw [c, d0, e7.1, UInt64.add_comm (UInt64.ofNat _), UInt64.add_assoc, UInt64.add_comm (UInt64.ofNat _), ← UInt64.add_assoc, UInt64.add_assoc C.da]; rfl
      have st : (Ex.ld (.mem 0) (.add (.add (.shl (.ld (.mem 0) (.add (.x 31) (.k 24)) 8) 7) (.ld (.mem 0) (.x 31) 8)) (.k 360)) 8).w (Vl.at (C.A + 4 * 1518) C.z (C.sK ac N k) R) = read64 m0.mem (C.sa ac (15 + k)) := by
        show readZ _ (Ex.w _ _) 8 = _; rw [as, readZ_8]; exact Q.wrd (Q.kK k) (by omega) (by omega)
      refine (segQ sLn sLnT hs.b rfl rfl rfl init_ok H (al_mem q1 (al_mem (q_e false c2 d1 (dF own)) (al_mem (dj (i := 15 + k) (j := 4) (by omega) (by decide) (by omega) as (congrArg (· + (24 : UInt64)) h31))
        (al_mem (q_e (b := .k 3) (v := 3) false st rfl (dF (Q.still k k16 own))) nofun))))
        (off_w n4 (os 4 (by decide)) (off_w n0 (os 0 (by decide)) (off_w n4 (os 4 (by decide)) (off_w n1 (os 1 (by decide)) (off_w as (os (15 + k) (by omega)) off_nil)))))).trans fun m1 H1 => ?_
      have H2 := Pt.me H1
      rw [H1.mem.trans em] at H2
      refine ih (k + 1) _ m1 (by omega) ?_ ?_ ?_ H2
      · exact h31
      · exact h18
      · exact h17

/-- What is in the collector's first word. -/
theorem Stops.d0 {M : Nat → UInt8} {A : Nat} (h31 : R 31 = UInt64.ofNat C.sp) (e : read64 M (C.sa ac 0) = read64 (C.sK ac N 16) (C.sa ac 0)) : (Ex.ld (.mem 0) (.x 31) 8).w (Vl.at A C.z M R) = C.da + 0x13000 := by
  show readZ _ (R 31) 8 = _
  rw [readZ_8, h31]
  refine e.trans ?_
  refine (rd_apart (Q.ln 4 (by decide)) (Q.ln 0 (by decide)) (Q.ap 0 (by decide) 4 (by decide) (by decide))).trans ((rd_apart (Q.ln 3 (by decide)) (Q.ln 0 (by decide)) (Q.ap 0 (by decide) 3 (by decide) (by decide))).trans
    ((rd_apart (Q.ln 2 (by decide)) (Q.ln 0 (by decide)) (Q.ap 0 (by decide) 2 (by decide) (by decide))).trans
    ((rd_apart (Q.ln 1 (by decide)) (Q.ln 0 (by decide)) (Q.ap 0 (by decide) 1 (by decide) (by decide))).trans (read64_write64 _ _ _))))

/-- **From where to where the arena is in use**, after the first of the words has been cleared: here the waits end. -/
theorem stop_c2 [Oth] (hs : C.StpC) (h31 : R 31 = UInt64.ofNat C.sp) (h18 : R 18 = C.x18) (h17 : R 17 = C.rb) (H : Pt (C.A + 4 * 1583) C.z 2 (write64 (C.sK ac N 16) (C.sa ac 5) 0) R m) (os : ∀ i, i < 31 → i ≠ 5 → ∀ j : Nat, j < 8 → ¬ Oth.D (C.sa ac i + j.toUInt64).toNat)
    (rs : Unr (fun i => i = 6 ∨ i = 7) (C.sa ac) := by exact .nr) :
    Rch C.code C.base (fun m' => ∃ R, (R 31 = UInt64.ofNat C.sp ∧ R 18 = C.x18 ∧ R 17 = C.rb) ∧ Pt (C.A + 4 * 1606) C.z 0 C.M0 R m') m := by
  have d0 := Q.d0 (A := C.A + 4 * 1583) h31 (rd_apart (v := 0) (Q.ln 5 (by decide)) (Q.ln 0 (by decide)) (Q.ap 0 (by decide) 5 (by decide) (by decide)))
  have p : ∀ k : UInt64, C.da + 0x13000 + k = C.da + (0x13000 + k) := fun k => UInt64.add_assoc _ _ _
  have s1 : Rch C.code C.base (fun m' => ∃ R', (R' 31 = UInt64.ofNat C.sp ∧ R' 18 = C.x18 ∧ R' 17 = C.rb ∧ R' 9 = C.da + 0x13000) ∧ Pt (C.A + 4 * 1583) C.z 4 (C.sC ac N) R' m') m := by
    refine (segQ sC sCT hs.c rfl rfl rfl init_ok H nofun (off_w (a := C.sa ac 0) h31 (os 0 (by decide) (by decide)) (off_w (a := C.sa ac 6) ((congrArg (· + (136 : UInt64)) d0).trans (p 136)) (os 6 (by decide) (by decide)) off_nil))
      (off_w (a := C.sa ac 6) ((congrArg (· + (136 : UInt64)) d0).trans (p 136)) (rs 6 (by decide)) off_nil)).mono fun m1 H1 => ?_
    have em : write64 (write64 (C.sK ac N 16) (C.sa ac 5) 0) ((Ex.ld (.mem 0) (.x 31) 8).w (Vl.at (C.A + 4 * 1583) C.z (write64 (C.sK ac N 16) (C.sa ac 5) 0) R) + 136) 0 = C.sC ac N := by
      rw [d0, p]; rfl
    have H2 := Pt.me H1
    rw [H1.mem.trans em] at H2
    refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, H2⟩
    · exact h31
    · exact h18
    · exact h17
    · exact d0
  refine s1.trans fun m1 ⟨R1, ⟨a31, a18, a17, a9⟩, H1⟩ => ?_
  have u0 : (Ex.ld (.mem 0) (.k 268438976) 4).w (Vl.at (C.A + 4 * 1583) C.z (C.sC ac N) R1) = readZ m0.mem 0x10000DC0 4 := readZ_agree fun i hi => by
    have b := Bw.of (a := C.sa ac 11) (Q.ln 11 (by decide)) (show i < 8 by omega)
    exact (Q.kC _ fun j hj => (Q.ap 11 (by decide) j hj (by omega)).not b).trans (Q.em.fr _ fun j hj => (Q.ae 11 (by decide) (by decide) j hj).not b)
  have u1 : (Ex.ld (.mem 0) (.add (.x 9) (.k 88)) 8).w (Vl.at (C.A + 4 * 1583) C.z (C.sC ac N) R1) = ac := by
    show readZ _ (R1 9 + 88) 8 = _; rw [a9, p, readZ_8]; exact (Q.wrd Q.kC (i := 12) (by decide) (by decide)).trans Q.band
  have u2 : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.add (.x 9) (.k 88)) 8) (.k 48128)) 8).w (Vl.at (C.A + 4 * 1583) C.z (C.sC ac N) R1) = read64 m0.mem (ac + 0xBC00) := by
    show readZ _ (Ex.w _ _ + 48128) 8 = _; rw [u1, readZ_8]; exact Q.wrd Q.kC (i := 13) (by decide) (by decide)
  have u3 : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.add (.x 9) (.k 88)) 8) (.k 48136)) 8).w (Vl.at (C.A + 4 * 1583) C.z (C.sC ac N) R1) = read64 m0.mem (ac + 0xBC08) := by
    show readZ _ (Ex.w _ _ + 48136) 8 = _; rw [u1, readZ_8]; exact Q.wrd Q.kC (i := 14) (by decide) (by decide)
  -- what is touched
  have o0 : ∀ i : Nat, i < 4 → ¬ Oth.D ((268438976 : UInt64) + i.toUInt64).toNat := fun i hi => os 11 (by decide) (by decide) i (by omega)
  have o1 : OffE Oth.D (Vl.at (C.A + 4 * 1583) C.z (C.sC ac N) R1) [(.k 268438976, 4), (.add (.x 9) (.k 88), 8)] :=
    off_w rfl o0 (off_w (a := C.sa ac 12) (by show R1 9 + 88 = _; rw [a9, p]; rfl) (os 12 (by decide) (by decide)) off_nil)
  have o3 : OffE Oth.D (Vl.at (C.A + 4 * 1583) C.z (C.sC ac N) R1) [(.k 268438976, 4), (.add (.x 9) (.k 88), 8), (.add (.ld (.mem 0) (.add (.x 9) (.k 88)) 8) (.k 48128), 8), (.add (.ld (.mem 0) (.add (.x 9) (.k 88)) 8) (.k 48136), 8)] :=
    off_app (l := [_, _]) o1 (off_w (a := C.sa ac 13) (congrArg (· + (48128 : UInt64)) u1) (os 13 (by decide) (by decide)) (off_w (a := C.sa ac 14) (congrArg (· + (48136 : UInt64)) u1) (os 14 (by decide) (by decide)) off_nil))
  have o5 : OffE Oth.D (Vl.at (C.A + 4 * 1583) C.z (C.sC ac N) R1) [(.add (.x 9) (.k 128), 8), (.add (.x 9) (.k 136), 8)] :=
    off_w (a := C.sa ac 7) (by show R1 9 + 128 = _; rw [a9, p]; rfl) (os 7 (by decide) (by decide)) (off_w (a := C.sa ac 6) (by show R1 9 + 136 = _; rw [a9, p]; rfl) (os 6 (by decide) (by decide)) off_nil)
  have out : ∀ {m2 : A64proof.A} {R2 : Nat → UInt64}, ¬ Rcx.arU ac m0.mem → Pt (C.A + 4 * 1583) C.z 23 (C.sC ac N) R2 m2 → (R2 31 = UInt64.ofNat C.sp ∧ R2 18 = C.x18 ∧ R2 17 = C.rb) →
      ∃ R, (R 31 = UInt64.ofNat C.sp ∧ R 18 = C.x18 ∧ R 17 = C.rb) ∧ Pt (C.A + 4 * 1606) C.z 0 C.M0 R m2 := fun n H2 h => ⟨_, h, by
    rw [show C.M0 = C.sC ac N from Q.mem.trans (ite_eq_right n)]; exact H2.next (A' := C.A + 4 * 1606) (pc' := 0) (by omega)⟩
  by_cases c0 : readZ m0.mem 0x10000DC0 4 = 0
  case neg => exact (segQ sD0 sD0T hs.c rfl rfl rfl init_ok H1 (al_mem (q_e false u0 rfl (dF c0)) nofun) (off_w rfl o0 off_nil)).mono fun m2 H2 => out (fun q => c0 q.1) H2 ⟨a31, a18, a17⟩
  have x0 := q_e true u0 rfl (dT c0) (b := .k 0)
  by_cases c1 : ac = 0
  · exact (segQ sD1 sD1T hs.c rfl rfl rfl init_ok H1 (al_mem x0 (al_mem (q_e true u1 rfl (dT c1)) nofun)) o1).mono fun m2 H2 => out (fun q => q.2.1 c1) H2 ⟨a31, a18, a17⟩
  have x1 := q_e false u1 rfl (dF c1) (b := .k 0)
  by_cases c2 : read64 m0.mem (ac + 0xBC00) = 0
  · exact (segQ sD2 sD2T hs.c rfl rfl rfl init_ok H1 (al_mem x0 (al_mem x1 (al_mem (q_e true u2 rfl (dT c2)) nofun))) o3).mono fun m2 H2 => out (fun q => q.2.2.1 c2) H2 ⟨a31, a18, a17⟩
  have x2 := q_e false u2 rfl (dF c2) (b := .k 0)
  by_cases c3 : read64 m0.mem (ac + 0xBC08) = read64 m0.mem (ac + 0xBC00)
  · exact (segQ sD3 sD3T hs.c rfl rfl rfl init_ok H1 (al_mem x0 (al_mem x1 (al_mem x2 (al_mem (q_e true u3 u2 (dT c3)) nofun)))) o3).mono fun m2 H2 => out (fun q => by have := q.2.2.2; rw [c3] at this; exact Nat.lt_irrefl _ this) H2 ⟨a31, a18, a17⟩
  have x3 := q_e false u3 u2 (dF c3)
  by_cases c4 : (read64 m0.mem (ac + 0xBC08)).toNat < (read64 m0.mem (ac + 0xBC00)).toNat
  · exact (segQ sD4 sD4T hs.c rfl rfl rfl init_ok H1 (al_mem x0 (al_mem x1 (al_mem x2 (al_mem x3 (al_mem (q_lt (congrArg UInt64.toNat u3) (congrArg UInt64.toNat u2) (dT c4)) nofun))))) o3).mono fun m2 H2 => out (fun q => by have := q.2.2.2; omega) H2 ⟨a31, a18, a17⟩
  have us : Rcx.arU ac m0.mem := ⟨c0, c1, c2, by have : (read64 m0.mem (ac + 0xBC08)).toNat ≠ (read64 m0.mem (ac + 0xBC00)).toNat := fun q => c3 (UInt64.toNat_inj.mp q); omega⟩
  refine (segQ sD5 sD5T hs.c rfl rfl rfl init_ok H1 (al_mem x0 (al_mem x1 (al_mem x2 (al_mem x3 (al_mem (q_lt (congrArg UInt64.toNat u3) (congrArg UInt64.toNat u2) (dF c4)) nofun))))) (off_app (l := [_, _, _, _]) o3 o5)
    (off_w (a := C.sa ac 6) (by show R1 9 + 136 = _; rw [a9, p]; rfl) (rs 6 (by decide)) (off_w (a := C.sa ac 7) (by show R1 9 + 128 = _; rw [a9, p]; rfl) (rs 7 (by decide)) off_nil))).mono fun m2 H2 => ?_
  have em : m2.mem = C.M0 := by
    rw [H2.mem, Q.mem]; unfold Rcx.sm; rw [ite_eq_left us]
    show write64 (write64 (C.sC ac N) (R1 9 + 128) (Ex.w _ _)) (R1 9 + 136) (Ex.w _ _) = _
    rw [u2, u3, a9, p, p]; rfl
  have H3 := (Pt.me H2).next (A' := C.A + 4 * 1606) (pc' := 0) (by omega)
  rw [em] at H3
  refine ⟨_, ⟨?_, ?_, ?_⟩, H3⟩
  · exact a31
  · exact a18
  · exact a17

/-- **From where to where the arena is in use.** -/
theorem stop_c [Oth] [Oth.Nr] (hs : C.StpC) (h31 : R 31 = UInt64.ofNat C.sp) (h18 : R 18 = C.x18) (h17 : R 17 = C.rb) (H : Pt (C.A + 4 * 1583) C.z 0 (C.sK ac N 16) R m) (os : Ow (C.sa ac) 31 := by exact .none) :
    Rch C.code C.base (fun m' => ∃ R, (R 31 = UInt64.ofNat C.sp ∧ R 18 = C.x18 ∧ R 17 = C.rb) ∧ Pt (C.A + 4 * 1606) C.z 0 C.M0 R m') m := by
  have d0 := Q.d0 (A := C.A + 4 * 1583) (R := R) h31 rfl
  have n5 := (congrArg (· + (192 : UInt64)) d0).trans (UInt64.add_assoc C.da 0x13000 192)
  refine (segQ sCa sCaT hs.c rfl rfl rfl init_ok H nofun (off_w (a := C.sa ac 0) h31 (os 0 (by decide)) (off_w (a := C.sa ac 5) n5 (os 5 (by decide)) off_nil))).trans fun m1 H1 => ?_
  have em : write64 (C.sK ac N 16) ((Ex.ld (.mem 0) (.x 31) 8).w (Vl.at (C.A + 4 * 1583) C.z (C.sK ac N 16) R) + 192) 0 = write64 (C.sK ac N 16) (C.sa ac 5) 0 := congrArg (write64 (C.sK ac N 16) · 0) n5
  have H2 := Pt.me H1
  rw [H1.mem.trans em] at H2
  refine stop_c2 Q hs ?_ ?_ ?_ H2 fun i hi _ => os i hi
  · exact h31
  · exact h18
  · exact h17

omit Q in
/-- **From the call to the first root**: the clock is read once, and the others are stopped. -/
theorem stop_ok [Oth] [Oth.Nr] {κ : Nat → Ans} {l : List KEv} (Q : Stops C m0 (κ l.length).ret ac N) (hc : C.EntC) (hs : C.StpC) (hp : m0.pc = UInt64.ofNat (C.A + 4 * 1278)) (o : C.Oe := by exact .none)
    (os : Ow (C.sa ac) 31 := by exact .none) :
    RchK κ C.code C.base m0 l (fun m' l' => (∃ M, l' = ⟨clkCall false, M⟩ :: l) ∧ ∃ R, Rg C.G R ∧ (R 21).toNat = C.G.ts ∧ (R 31).toNat = C.sp ∧ (R 23).toNat = C.sb ∧ R 18 = C.x18 ∧ Pt (C.A + 4 * 1708) C.z 0 C.M0 R m') := by
  refine (ent_1 Q.toEntB hc hp o).bind fun m1 l1 ⟨e, R1, ⟨a, b, c, d⟩, H1⟩ => (Rch.kt ?_).mono fun m2 l2 ⟨h, el⟩ => ⟨by rw [el]; exact e, h⟩
  refine (stop_a Q hc hs a b c d H1 o os).trans fun m2 ⟨R2, ⟨a2, b2, c2⟩, H2⟩ => ?_
  have : Rch C.code C.base (fun m' => ∃ R, (R 31 = UInt64.ofNat C.sp ∧ R 18 = C.x18 ∧ R 17 = C.rb) ∧ Pt (C.A + 4 * 1518) C.z 4 (C.sK ac N 0) R m') m2 :=
    (segQ sB sBT hs.b rfl rfl rfl init_ok H2 nofun (off_w (a := C.sa ac 3) (congrArg (· + (16 : UInt64)) a2) (os 3 (by decide)) (off_w (a := C.sa ac 4) (congrArg (· + (24 : UInt64)) a2) (os 4 (by decide)) off_nil))).mono fun m3 H3 => by
      have em : write64 (write64 (C.sA ac N) (R2 31 + 16) 1) (R2 31 + 24) 0 = C.sK ac N 0 := by rw [a2]; rfl
      have H4 := Pt.me H3
      rw [H3.mem.trans em] at H4
      refine ⟨_, ⟨?_, ?_, ?_⟩, H4⟩; exact a2; exact b2; exact c2
  refine this.trans fun m3 ⟨R3, ⟨a3, b3, c3⟩, H3⟩ => (stop_loop Q hs os 16 0 R3 m3 rfl a3 b3 c3 H3).trans fun m4 ⟨R4, ⟨a4, b4, c4⟩, H4⟩ => (stop_c Q hs a4 b4 c4 H4 os).trans fun m5 ⟨R5, ⟨a5, b5, c5⟩, H5⟩ => ?_
  exact ent_d Q.toEntB (fun a b => Q.er a b) Q.lk hc a5 b5 c5 H5 o
end
end A64proof.Gcr
