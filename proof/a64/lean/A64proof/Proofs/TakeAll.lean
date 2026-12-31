import A64proof.Proofs.Take
import A64proof.Proofs.OwnX

/-!
# Taking the flag, waiting for the others, and the handshake's model

`Tk.At p v m`: the thread and memory are where the model's thread is at `p` (`Stw.lean`); `v` is what the last LDAXR found.  The places are `cas`, those of `park` with `b = true` when another collector has the flag, `wait j`, and `scan 0` in the end.
* `Tk.start`: with the thread table in x9 it is at `cas`.
* `Tk.did_own`: whatever it does next, it is still at `p` or has made a step of the model (`Tk.Mv`); and what it has written and asked the kernel for.
* `Tk.At.oth`: it stays at `p` when others write, if they leave alone what is its own there (`own`).
* `Tk.At.goes`: it is never stuck.
* `Tk.next_ok`: the steps are those of `Stw.next old 16`, for a state of the model that has the flag and all 16 threads' states as memory has them (`Tk.Rel`).
-/
namespace A64proof
open Mvmproof
namespace Gcr
attribute [local instance] anyLoc
namespace Tk
section
variable {C : Tk} {c c' j j' i : Nat} {p p' : Stw.Pc} {R R0 : Nat → UInt64} {M M' : Nat → UInt8} {m m1 : A64proof.A} {l l1 : List KEv} {v v1 : UInt64} {κ : Nat → Ans} {y : (A64proof.A × List KEv) × UInt64} {ls : List Nat}

/-! ## `park`'s words are among these -/

def pk (C : Tk) (R0 : Nat → UInt64) : Pk := ⟨C.code, C.base, C.P, C.z, C.da, C.rb, C.cb, C.cpu, R0⟩
/-- How `park` is called: SP, the record, the way back, and the registers that stay. -/
def Call (C : Tk) (R0 : Nat → UInt64) : Prop := R0 31 = C.sp ∧ R0 14 = C.rc C.me ∧ R0 30 = UInt64.ofNat (C.P + 4 * 357) ∧ C.Kr R0
def g (C : Tk) : Nat → Nat | 0 => 4 | 1 => 5 | 2 => 24 + C.me | 3 => 20 | 4 => 10 | 5 => 6 | 6 => 7 | 7 => 8 | 8 => 9 | 9 => 19 | 10 => 14 | 11 => 11 | 12 => 12 | 13 => 13 | 14 => 15 | 15 => 16 | 16 => 21 | 17 => 22 | _ => 23
theorem g_lt (h : C.me < 16) (i : Nat) : C.g i < 40 := by unfold g; split <;> omega
theorem g_inj (h : C.me < 16) {i j : Nat} (hi : i < 19) (hj : j < 19) (hn : i ≠ j) : C.g i ≠ C.g j := by
  have q : ∀ k, k < 16 → ∀ i, i < 19 → ∀ j, j < 19 → i ≠ j → (Tk.g ⟨[], 0, 0, (0, fun _ => ⟨0, 0⟩), 0, 0, 0, 0, k, fun _ => 0⟩ i) ≠ (Tk.g ⟨[], 0, 0, (0, fun _ => ⟨0, 0⟩), 0, 0, 0, 0, k, fun _ => 0⟩ j) := by decide +kernel
  exact q C.me h i hi j hj hn
theorem pw (h : C.Call R0) {i : Nat} (hi : i < 19) : (C.pk R0).w i = C.w (C.g i) := by
  obtain ⟨h1, h2, -⟩ := h
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact congrArg (· + (18446744073709551568 : UInt64)) h1
  · exact congrArg (· + (18446744073709551576 : UInt64)) h1
  · exact (congrArg (· + (104 : UInt64)) h2).trans (w_rec _).symm
  · exact congrArg (· + (112 : UInt64)) h2
  · rfl
  · exact congrArg (· + (18446744073709551584 : UInt64)) h1
  · exact congrArg (· + (18446744073709551592 : UInt64)) h1
  · exact congrArg (· + (18446744073709551600 : UInt64)) h1
  · exact congrArg (· + (18446744073709551608 : UInt64)) h1
  · rfl
  · rfl
  · exact (show (C.pk R0).w 11 = 0x1000FFE8 + C.z.1 from rfl).trans (show 0x1000FFE8 + C.z.1 = C.w 11 from rfl)
  · exact (show (C.pk R0).w 12 = C.cb + 16 from rfl).trans (show C.cb + 16 = C.w 12 from rfl)
  · exact (show (C.pk R0).w 13 = 0x10000F08 + C.cpu <<< (2 : Nat).toUInt64 from rfl).trans (show 0x10000F08 + C.cpu <<< (2 : Nat).toUInt64 = C.w 13 from rfl)
  all_goals rfl
theorem Ok.pk (ok : C.Ok) (h : C.Call R0) : (C.pk R0).Ok ∧ (C.pk R0).Svc :=
  ⟨⟨ok.park, fun i hi => by rw [pw h hi]; exact ok.ln _ (g_lt ok.me i), fun i hi j hj hn => by rw [pw h hi, pw h hj]; exact ok.ap _ (g_lt ok.me i) _ (g_lt ok.me j) (g_inj ok.me hi hj hn), ok.rb0⟩,
    fun j hj => ok.svc j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega)⟩

/-! ## Where the thread is -/

def pl (j : Nat) : Nat → Stw.Pc | 348 | 351 => .cas | 355 | 0 => .pPub true | 426 => .wait 16 | 427 => .scan 0 | _ => .wait j
/-- In these 93 words. -/
def Here (C : Tk) (p : Stw.Pc) (v : UInt64) (m : A64proof.A) : Prop := ∃ c j, pl j c = p ∧ C.To c j m ∧ (c = 351 → v = 0) ∧ C.Fix m.mem ∧ read64 m.mem (C.w (24 + C.me)) = 3
/-- In `park`, called from here. -/
def In (C : Tk) (p : Stw.Pc) (m : A64proof.A) : Prop := ∃ R0, C.Call R0 ∧ (C.pk R0).At true p m ∧ C.Fix m.mem ∧ C.B fun i => read64 m.mem (C.w i)
/-- **The thread is at the model's place `p`.** -/
def At (C : Tk) (p : Stw.Pc) (v : UInt64) (m : A64proof.A) : Prop := C.Here p v m ∨ C.In p m

/-- The words that others leave alone while it is there. -/
def own (C : Tk) : Stw.Pc → List Nat
  | .pWait _ | .p3 _ => [0, 1, 4, 5, 10, 11, 12, 13, 14, 20, 24 + C.me]
  | .pPub _ | .p1 _ | .pOut _ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 24 + C.me]
  | _ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 24 + C.me]
/-- The words that it may write there. -/
def may (C : Tk) : Stw.Pc → List Nat | .cas => [0, 1, 15] | .wait _ => [2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18] | p => (Pk.may p).map C.g
def Kept (C : Tk) (l : List Nat) (M M' : Nat → UInt8) : Prop := ∀ y, (∀ i ∈ l, ¬ Bw (C.w i) y) → M' y = M y

/-- `FUTEX_WAIT` on its own word, that says 1, for 10 ms; `FUTEX_WAKE` of one there; `FUTEX_WAIT` on the flag, that was not 0, for 20 ms. -/
def Sleep (C : Tk) (c : KCall) (M : Nat → UInt8) : Prop := c.nr = 98 ∧ c.a1 = C.w 16 ∧ c.a2 = 128 ∧ c.a3 = 1 ∧ c.a4 = C.w 4 ∧ read64 M (C.w 4) = 0 ∧ read64 M (C.w 5) = 10000000
def Wake (C : Tk) (c : KCall) : Prop := c.nr = 98 ∧ c.a1 = C.w 16 ∧ c.a2 = 129 ∧ c.a3 = 1
def Wait (C : Tk) (c : KCall) (M : Nat → UInt8) : Prop := c.nr = 98 ∧ c.a1 = C.w 15 ∧ c.a2 = 128 ∧ c.a3 ≠ 0 ∧ c.a4 = C.w 4 ∧ read64 M (C.w 4) = 0 ∧ read64 M (C.w 5) = 20000000

/-- The model's steps, and what the thread has read or published when it makes them. -/
inductive Mv (C : Tk) (M : Nat → UInt8) : Stw.Pc → Stw.Pc → Prop
  | take (h : read64 M (C.w 15) = 0) : Mv C M .cas (.wait 0)
  | busy (h : read64 M (C.w 15) ≠ 0) : Mv C M .cas (.pPub true)
  | park {p p' : Stw.Pc} (h : Pk.Mv true p p') (f : p = .pWait true → read64 M (C.w 15) = 0) (q : p = .p1 true → read64 M (C.w 20) = C.w 6 ∧ read64 M (C.w 19) = C.K0 24 <<< (1 : Nat).toUInt64) : Mv C M p p'
  | back : Mv C M (.pOut true) .cas
  | next {j : Nat} (hj : j < 16) (h : j = C.me ∨ read64 M (C.w (24 + j)) ≠ 3) : Mv C M (.wait j) (.wait (j + 1))
  | done : Mv C M (.wait 16) (.scan 0)

/-- What one step does. -/
structure Did (C : Tk) (p : Stw.Pc) (m : A64proof.A) (l : List KEv) (y : (A64proof.A × List KEv) × UInt64) : Prop where
  kept : C.Kept (C.may p) m.mem y.1.1.mem
  log : y.1.2 = l ∨ ∃ c, y.1.2 = ⟨c, m.mem⟩ :: l ∧ ((∃ j, p = .wait j ∧ C.Sleep c m.mem) ∨ (p = .pWait true ∧ (C.Wake c ∨ C.Wait c m.mem)))
  to : (C.At p y.2 y.1.1 ∧ read64 y.1.1.mem (C.w 15) = read64 m.mem (C.w 15)) ∨
    ∃ p', C.Mv m.mem p p' ∧ C.At p' y.2 y.1.1 ∧ read64 y.1.1.mem (C.w 15) = if p' = .wait 0 then C.tok else read64 m.mem (C.w 15)

theorem Kept.rd (ok : C.Ok) (h : C.Kept ls M M') {i : Nat} (hi : i < 40) (hl : ∀ j ∈ ls, j < 40 ∧ i ≠ j) : read64 M' (C.w i) = read64 M (C.w i) := by
  refine read64_agree fun k hk => h _ fun j hj hb => ?_
  have a := ok.ap i hi j (hl j hj).1 (hl j hj).2; have b1 := Bw.of (ok.ln i hi) hk
  unfold Ap at a; unfold Bw at hb b1; omega
theorem Kept.mono {l1 l2 : List Nat} (h : C.Kept l1 M M') (e : ∀ i ∈ l1, i ∈ l2) : C.Kept l2 M M' := fun y hy => h y fun i hi => hy i (e i hi)
theorem Kept.wr (ok : C.Ok) (hj : j < 40) (v : UInt64) : C.Kept [j] M (write64 M (C.w j) v) := fun _ hy => wr_out (by have := ok.ln j hj; omega) (hy j List.mem_cons_self)
theorem Kept.no : C.Kept [] M M := fun _ _ => rfl
/-- None of 10 to 14 is written. -/
theorem Fix.kept (ok : C.Ok) (h : C.Fix M) (k : C.Kept ls M M') (hl : ∀ j ∈ ls, j < 40 ∧ (j < 10 ∨ 14 < j)) : C.Fix M' := by
  have r : ∀ {i}, 10 ≤ i → i < 15 → read64 M' (C.w i) = read64 M (C.w i) := fun h1 h2 => k.rd ok (by omega) fun j hj => ⟨(hl j hj).1, by have := (hl j hj).2; omega⟩
  refine ⟨(r (by decide) (by decide)).trans h.tab, (r (by decide) (by decide)).trans h.tls, (r (by decide) (by decide)).trans h.num, (r (by decide) (by decide)).trans h.blk, ?_⟩
  have e : readZ M' (C.w 14) 4 = readZ M (C.w 14) 4 := readZ_agree fun i hi => k _ fun j hj hb => by
    have a := ok.ap 14 (by decide) j (hl j hj).1 (by have := (hl j hj).2; omega); have b1 := Bw.of (ok.ln 14 (by decide)) (show i < 8 by omega)
    unfold Ap at a; unfold Bw at hb b1; omega
  rw [e]; exact h.gate

/-! ## A step in these words -/

/-- The words that are written here: none is 10 to 14, the flag or a state. -/
def lok (ls : List Nat) : Bool := ls.all fun j => decide (j < 19) && (decide (j < 10) || decide (15 < j))
theorem lok_ok (h : lok ls = true) : ∀ j ∈ ls, j < 19 ∧ (j < 10 ∨ 15 < j) := fun j hj => by
  have := List.all_eq_true.mp h j hj
  simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using this

/-- What is known at a cut point, and after. -/
structure Now (C : Tk) (m : A64proof.A) : Prop where
  fix : C.Fix m.mem
  st : read64 m.mem (C.w (24 + C.me)) = 3
theorem Now.kept (ok : C.Ok) (h : C.Now m) (k : C.Kept ls m.mem m1.mem) (hl : lok ls = true) : C.Now m1 ∧ read64 m1.mem (C.w 15) = read64 m.mem (C.w 15) :=
  have q := lok_ok hl
  ⟨⟨h.fix.kept ok k fun j hj => by have := q j hj; omega, (k.rd ok (by have := ok.me; omega) fun j hj => by have := q j hj; omega).trans h.st⟩, k.rd ok (by decide) fun j hj => by have := q j hj; omega⟩

/-- It stays at the same place. -/
theorem still (ok : C.Ok) (h : C.Now m) (e : pl j' c' = p) (T : C.To c' j' m1) (k : C.Kept ls m.mem m1.mem) (hl : lok ls = true) (hm : ∀ i ∈ ls, i ∈ C.may p) (hv : c' = 351 → v1 = 0) : C.Did p m l ((m1, l), v1) :=
  have q := h.kept ok k hl
  ⟨k.mono hm, .inl rfl, .inl ⟨.inl ⟨c', j', e, T, hv, q.1.fix, q.1.st⟩, q.2⟩⟩
/-- It goes on. -/
theorem goes_on (ok : C.Ok) (h : C.Now m) (mv : C.Mv m.mem p p') (h0 : p' ≠ .wait 0) (e : pl j' c' = p') (T : C.To c' j' m1) (k : C.Kept ls m.mem m1.mem) (hl : lok ls = true) (hm : ∀ i ∈ ls, i ∈ C.may p) (hv : c' ≠ 351) : C.Did p m l ((m1, l), v1) :=
  have q := h.kept ok k hl
  ⟨k.mono hm, .inl rfl, .inr ⟨p', mv, .inl ⟨c', j', e, T, fun e => absurd e hv, q.1.fix, q.1.st⟩, by rw [ite_eq_right h0]; exact q.2⟩⟩

theorem F.lj {c : Nat} (hc : c ∈ [378, 383, 385]) (h : C.F c j m) : j < 16 := by
  obtain ⟨R, -, -, h⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> exact h.1.1.1
theorem F.cut (h : C.F c j m) : c ∈ tcuts := by
  obtain ⟨R, -, -, h⟩ := h
  unfold Fc at h; split at h
  all_goals first | exact h.elim | decide
theorem To.cut (h : C.To c j m) : c ∈ tcuts := by
  obtain ⟨k, m', -, h⟩ := h; exact (h m.mem).cut

theorem kld {i : I} (h : isSto i = false) : C.Kept [] m.mem (exec i m).mem := by rw [exec_mem h]; exact Kept.no
theorem kfl (s : Nat) : C.Kept [] m.mem (m.stfail s).mem := by rw [Pk.memF]; exact Kept.no
theorem kstx (ok : C.Ok) {s t n : Nat} (hj : j < 40) (h : m.rs n = C.w j) : C.Kept [j] m.mem (exec (.stlxr s t n) m).mem := by
  have e : (exec (.stlxr s t n) m).mem = write64 m.mem (C.w j) (m.rz t) := by rw [← h]; simp only [exec, A64proof.A.wz]; split <;> rfl
  rw [e]; exact Kept.wr ok hj _
theorem kstr (ok : C.Ok) {t n o : Nat} (hj : j < 40) (h : m.rs n + UInt64.ofNat o = C.w j) : C.Kept [j] m.mem (exec (.str t n o) m).mem := by
  have e : (exec (.str t n o) m).mem = write64 m.mem (C.w j) (m.rz t) := by rw [← h]; rfl
  rw [e]; exact Kept.wr ok hj _

/-- **One step from a cut point**, but for the way into `park` (0) and the end (427). -/
theorem cut_did (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) (h : C.F c j m) (n : C.Now m) (hv : c = 351 → v = 0) (h0 : c ≠ 0) (he : c ≠ 427) (o : OwnX κ C.code C.base ((m, l), v) y) : C.Did (pl j c) m l y := by
  have hc := h.cut
  simp only [tcuts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  · -- 348: the flag
    obtain ⟨hi, r11, T⟩ := c348 ok h
    rw [o.ldx hi, r11]
    rcases T with ⟨z, T⟩ | ⟨z, T⟩
    · exact still ok n (c' := 351) rfl T (kld rfl) rfl nofun fun _ => z
    · exact goes_on ok n (.busy z) nofun (c' := 355) rfl T (kld rfl) rfl nofun (by decide)
  · -- 351: it is taken
    obtain ⟨hi, ⟨r11, r13⟩, T, T'⟩ := c351 ok h
    rcases o.stx hi with ⟨rfl, z⟩ | rfl
    · rw [r11, hv rfl] at z
      have e : (exec (.stlxr 10 13 11) m).mem = write64 m.mem (C.w 15) C.tok := by rw [← r11, ← r13]; rfl
      have k := kstx (C := C) (s := 10) (t := 13) ok (j := 15) (by decide) r11
      refine ⟨k.mono (al1 (by simp [may, pl]) nofun), .inl rfl, .inr ⟨.wait 0, .take z, .inl ⟨364, 0, rfl, T, nofun, n.fix.kept ok k (al1 (by decide) nofun), (k.rd ok (by have := ok.me; omega) (al1 (by omega) nofun)).trans n.st⟩, ?_⟩⟩
      rw [ite_eq_left rfl]; show read64 (exec _ m).mem _ = _; rw [e]; exact read64_write64 _ _ _
    · exact still ok n (c' := 348) rfl T' (kfl 10) rfl nofun nofun
  · -- 355: clrex
    obtain ⟨hf, T⟩ := c355 ok h
    rw [o.clr hf]
    exact still ok n (c' := 0) (j' := 0) rfl T (Kept.no (M := m.mem)) rfl nofun nofun
  · -- 364: the next record
    obtain ⟨hi, T⟩ := c364 ok h
    rw [o.ins hi rfl]
    rcases T with ⟨rfl, T⟩ | ⟨hj, own, T⟩ | ⟨-, T⟩
    · exact still ok n (c' := 426) rfl T (kld rfl) rfl nofun nofun
    · exact goes_on ok n (.next hj (.inl own)) nofun (c' := 364) rfl T (kld rfl) rfl nofun (by decide)
    · exact still ok n (c' := 378) rfl T (kld rfl) rfl nofun nofun
  · -- 378: its state
    obtain ⟨hi, T⟩ := c378 ok h
    have hj := h.lj (by decide)
    rw [o.ins hi rfl]
    rcases T with ⟨z, T⟩ | T
    · exact goes_on ok n (.next hj (.inr z)) nofun (c' := 364) rfl T (kld rfl) rfl nofun (by decide)
    · exact still ok n (c' := 383) rfl T (kld rfl) rfl nofun nofun
  · obtain ⟨hi, r9, T⟩ := c383 ok h
    rw [o.ins hi rfl]
    exact still ok n (c' := 385) rfl T (kstr ok (j := 16) (by decide) r9) rfl (al1 (by simp [may, pl]) nofun) nofun
  · -- 385: its state again
    obtain ⟨hi, T⟩ := c385 ok h
    have hj := h.lj (by decide)
    rw [o.ins hi rfl]
    rcases T with ⟨z, T⟩ | T
    · exact goes_on ok n (.next hj (.inr z)) nofun (c' := 364) rfl T (kld rfl) rfl nofun (by decide)
    · exact still ok n (c' := 391) rfl T (kld rfl) rfl nofun nofun
  · obtain ⟨hi, T⟩ := c391 ok h
    rw [o.ldx hi]
    exact still ok n (c' := 393) rfl T (kld rfl) rfl nofun nofun
  · obtain ⟨hi, r0, T, T'⟩ := c393 ok h
    rcases o.stx hi with ⟨rfl, -⟩ | rfl
    · exact still ok n (c' := 404) rfl T (kstx ok (j := 17) (by decide) r0) rfl (al1 (by simp [may, pl]) nofun) nofun
    · exact still ok n (c' := 391) rfl T' (kfl 3) rfl nofun nofun
  · -- 404: the sleep
    obtain ⟨R, H, k, b, r4, r5, -, -, b0, b1, b2, b3, b8⟩ := id h
    have hf : fetch C.code C.base m.pc.toNat = some wSvc := by
      rw [ok.lies.pcN (T := takT) (pc := 404) (i := hole) (by kernel_rfl) H.pc]; exact ok.svc 404 (by decide)
    have rg : ∀ {i}, i < 31 → m.reg i = R i := fun hi => by rw [← H.reg _ (by omega)]; unfold A64proof.A.rs; rw [ite_eq_right (by omega)]
    have r8 : m.reg 8 = 98 := (rg (by decide)).trans b8
    rw [o.svc hf (by rw [r8]; rfl)]
    have k0 : C.Kept [] m.mem (m.sysret (κ l.length)).mem := by rw [show (m.sysret (κ l.length)).mem = m.mem from hκ _ _]; exact Kept.no
    have q := n.kept ok k0 rfl
    refine ⟨k0.mono nofun, .inr ⟨_, rfl, .inl ⟨j, rfl, r8, (rg (by decide)).trans b0, (rg (by decide)).trans b1, (rg (by decide)).trans b2, (rg (by decide)).trans b3, r4, r5⟩⟩, .inl ⟨.inl ?_, q.2⟩⟩
    rcases c404 ok h (hκ l.length m.mem) with T | T
    · exact ⟨378, j, rfl, T, nofun, q.1.fix, q.1.st⟩
    · exact ⟨409, j, rfl, T, nofun, q.1.fix, q.1.st⟩
  · obtain ⟨hi, T⟩ := c409 ok n.fix h
    rw [o.ins hi rfl]
    rcases T with T | T
    · exact still ok n (c' := 378) rfl T (kld rfl) rfl nofun nofun
    · exact still ok n (c' := 417) rfl T (kld rfl) rfl nofun nofun
  · obtain ⟨hi, T⟩ := c417 ok h
    rw [o.ldx hi]
    exact still ok n (c' := 419) rfl T (kld rfl) rfl nofun nofun
  · obtain ⟨hi, r0, T, T'⟩ := c419 ok h
    rcases o.stx hi with ⟨rfl, -⟩ | rfl
    · exact still ok n (c' := 378) rfl T (kstx ok (j := 18) (by decide) r0) rfl (al1 (by simp [may, pl]) nofun) nofun
    · exact still ok n (c' := 417) rfl T' (kfl 3) rfl nofun nofun
  · -- 426: all are waited for
    obtain ⟨hi, r9, T⟩ := c426 ok h
    rw [o.ins hi rfl]
    exact goes_on ok n .done nofun (c' := 427) rfl T (kstr ok (j := 16) (by decide) r9) rfl (al1 (by simp [may, pl]) nofun) (by decide)
  · exact absurd rfl he

/-! ## Into `park` and back -/

/-- **At `park`'s first word** the thread is where the model's is when it is to publish. -/
theorem arrive (ok : C.Ok) (h : C.F 0 j m) (n : C.Now m) : C.In (.pPub true) m := by
  obtain ⟨R, H, k, b, b31, b14, b30⟩ := h
  have hc : C.Call R := ⟨b31, b14, b30, k⟩
  have q := ok.pk hc
  have f := n.fix
  refine ⟨R, hc, Pk.start q.1 ⟨H, ?_, ?_, ?_, ?_, ?_⟩ ?_ true, f, b⟩
  · rw [pw hc (by decide)]; exact f.tab
  · rw [pw hc (by decide)]; exact f.gate
  · rw [pw hc (by decide)]; exact f.tls
  · rw [pw hc (by decide)]; exact f.num
  · rw [pw hc (by decide)]; exact f.blk
  · rw [pw hc (by decide)]; exact n.st

theorem In.st (h : C.In p m) : read64 m.mem (C.w (24 + C.me)) = UInt64.ofNat p.st := by
  obtain ⟨R0, hc, ⟨c, -, -, s, -⟩, -⟩ := h
  rw [pw hc (by decide)] at s; exact s
theorem Kept.pk (hc : C.Call R0) {ls : List Nat} (h : (C.pk R0).Kept ls M M') (hl : ∀ i ∈ ls, i < 19) : C.Kept (ls.map C.g) M M' := fun y hy => h y fun i hi => by
  rw [pw hc (hl i hi)]; exact hy _ (List.mem_map_of_mem hi)
/-- What `park` may write: none of 0 to 3, of 10 to 14, or the flag. -/
theorem pmay (h : C.me < 16) (p : Stw.Pc) : (∀ i ∈ Pk.may p, i < 19) ∧ ∀ i ∈ (Pk.may p).map C.g, i < 40 ∧ (3 < i ∧ i < 10 ∨ 15 < i) := by
  unfold Pk.may
  split <;> simp [g] <;> omega
theorem may_pk {b : Bool} (h : p = .pPub b ∨ p = .p1 b ∨ p = .pWait b ∨ p = .p3 b ∨ p = .pOut b) : C.may p = (Pk.may p).map C.g := by rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
theorem In.places (h : C.In p m) : p = .pPub true ∨ p = .p1 true ∨ p = .pWait true ∨ p = .p3 true ∨ p = .pOut true := by
  obtain ⟨R0, -, ⟨c, rfl, -⟩, -⟩ := h
  unfold Pk.pl; split <;> simp

/-- **One step in `park`.** -/
theorem in_did (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) (h : C.In p m) (o : Own κ C.code C.base (m, l) y.1) : C.Did p m l y := by
  have hm := may_pk (C := C) h.places
  obtain ⟨R0, hc, a, f, b⟩ := h
  obtain ⟨q, sv⟩ := ok.pk hc
  have d := Pk.did_own q sv hκ a o
  obtain ⟨m1, m2⟩ := pmay ok.me p
  have k : C.Kept ((Pk.may p).map C.g) m.mem y.1.1.mem := Kept.pk hc d.kept m1
  have f' : C.Fix y.1.1.mem := f.kept ok k fun j hj => by have := m2 j hj; omega
  have r : ∀ {i}, i ≤ 3 ∨ i = 15 → read64 y.1.1.mem (C.w i) = read64 m.mem (C.w i) := fun hi => k.rd ok (by omega) fun j hj => by have := m2 j hj; omega
  have b' : C.B fun i => read64 y.1.1.mem (C.w i) := ⟨(r (by decide)).trans b.1, (r (by decide)).trans b.2⟩
  have fl := r (i := 15) (.inr rfl)
  refine ⟨by rw [hm]; exact k, ?_, ?_⟩
  · refine d.log.imp id fun ⟨e, c, h1, h2⟩ => ⟨c, h1, .inr ⟨e, h2.imp (fun ⟨a, b, c⟩ => ⟨a, b.trans (pw hc (by decide)), c⟩) fun ⟨a, b, c, d, e, f, g⟩ =>
      ⟨a, b.trans (pw hc (by decide)), c, d, e.trans (pw hc (by decide)), ?_, ?_⟩⟩⟩
    · rw [pw hc (by decide)] at f; exact f
    · rw [pw hc (by decide)] at g; exact g
  · rcases d.to with t | ⟨p', mv, t, h1, h2⟩ | ⟨rfl, t⟩
    · exact .inl ⟨.inr ⟨R0, hc, t, f', b'⟩, fl⟩
    · refine .inr ⟨p', .park mv (fun e => ?_) (fun e => ?_), .inr ⟨R0, hc, t, f', b'⟩, by rw [ite_eq_right (by cases mv <;> nofun)]; exact fl⟩
      · have := h1 e; rw [pw hc (by decide)] at this; exact this
      · obtain ⟨⟨u, -⟩, w⟩ := h2 e
        dsimp only at u
        rw [pw hc (i := 3) (by decide), pw hc (i := 5) (by decide)] at u; rw [pw hc (i := 9) (by decide)] at w
        exact ⟨u, w.trans (congrArg (· <<< (1 : Nat).toUInt64) (hc.2.2.2 24 (by decide)))⟩
    · -- back from it
      refine .inr ⟨.cas, .back, .inl ⟨348, 0, rfl, ?_, nofun, f', ?_⟩, fl⟩
      · have rs : ∀ i, i ∈ Pk.krL → y.1.1.rs i = R0 i := fun i hi => by
          have : ∀ i ∈ Pk.krL, i ≠ 31 := by decide
          unfold A64proof.A.rs; rw [ite_eq_right (this i hi)]; exact t.kept i hi
        refine r357 (R := fun i => y.1.1.rs i) ok ⟨t.pc.trans hc.2.2.1, fun _ _ => rfl, rfl, t.fx⟩ (fun i hi => (rs i ?_).trans (hc.2.2.2 i hi)) b' (t.sp.trans hc.1) ((rs 14 (by decide)).trans hc.2.1)
        have : ∀ i ∈ krL, i ∈ Pk.krL := by decide
        exact this i hi
      · obtain ⟨c, e, -, s, -⟩ := a
        rw [pw hc (i := 2) (by decide)] at s
        exact (k.rd ok (by have := ok.me; omega) fun j hj => by simp [Pk.may] at hj).trans s

/-! ## The whole of it -/

/-- The call of these words: x9 has the table. -/
structure Start (C : Tk) (m : A64proof.A) : Prop where
  at_ : ∃ R, Pt C.P C.z 334 m.mem R m ∧ C.Kr R ∧ R 31 = C.sp ∧ R 9 = C.tb
  now : C.Now m
/-- **The start**: it is to take the flag. -/
theorem start (ok : C.Ok) (h : C.Start m) (v : UInt64) : C.At .cas v m := by
  obtain ⟨⟨R, H, k, h31, h9⟩, n⟩ := h
  exact .inl ⟨348, 0, rfl, t0 ok n.fix H k h31 h9, nofun, n.fix, n.st⟩

theorem At.st (h : C.At p v m) : read64 m.mem (C.w (24 + C.me)) = UInt64.ofNat p.st := by
  rcases h with ⟨c, j, rfl, -, -, -, s⟩ | h
  · rw [s]; unfold pl; split <;> rfl
  · exact h.st

/-- **Whatever the thread does next**, until all are waited for.  (`hκ`: the kernel writes nothing for these calls.) -/
theorem did_own (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) (h : C.At p v m) (hp : p ≠ .scan 0) (o : OwnX κ C.code C.base ((m, l), v) y) : C.Did p m l y := by
  rcases h with ⟨c, j, e, T, hv, f, s⟩ | h
  · have n : C.Now m := ⟨f, s⟩
    have hc := T.cut
    have he : c ≠ 427 := fun q => hp (by rw [← e, q]; rfl)
    rcases T.ownX o with F | ⟨e1, e2, T', k⟩
    · by_cases h0 : c = 0
      · subst h0; subst e; exact in_did ok hκ (arrive ok F n) o.own
      · rw [← e]; exact cut_did ok hκ F n hv h0 he o
    · obtain ⟨⟨m1, l1⟩, v1⟩ := y
      dsimp only at e1 e2 T' k
      subst e1; subst e2
      have q : ∀ c ∈ tcuts, lok (ws c) = true := by decide
      have q2 : ∀ c ∈ tcuts, c = 427 ∨ ws c = [] ∨ (c = 348 ∧ ws c = [0, 1]) ∨ (c ∈ [364, 378, 391, 404] ∧ ∀ i ∈ ws c, i ∈ [2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18]) := by decide
      refine still ok n e T' k (q c hc) (fun i hi => ?_) hv
      rcases q2 c hc with r | r | ⟨rfl, r⟩ | ⟨r, r'⟩
      · exact absurd r he
      · rw [r] at hi; cases hi
      · subst e; rw [r] at hi; revert hi; simp [may, pl]; omega
      · have : C.may p = [2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at r
          rcases r with rfl | rfl | rfl | rfl <;> subst e <;> rfl
        rw [this]; exact r' i hi
  · exact in_did ok hκ h o.own

/-- **Others write**, but not to the words that are the thread's own there. -/
theorem At.oth (ok : C.Ok) (h : C.At p v m) (a : ∀ i ∈ C.own p, ∀ y, Bw (C.w i) y → M' y = m.mem y) : C.At p v { m with mem := M' } := by
  have me := ok.me
  have rd : ∀ {i}, i < 40 → i ∈ C.own p → read64 M' (C.w i) = read64 m.mem (C.w i) := fun h1 h => read64_agree fun k hk => a _ h _ (Bw.of (ok.ln _ h1) hk)
  have all : ∀ i, i ∈ [0, 1, 10, 11, 12, 13, 14, 24 + C.me] → i ∈ C.own p := by intro i hi; unfold own; split <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega)
  have fx : C.Fix m.mem → C.Fix M' := fun f => ⟨(rd (by decide) (all _ (by simp))).trans f.tab, (rd (by decide) (all _ (by simp))).trans f.tls, (rd (by decide) (all _ (by simp))).trans f.num, (rd (by decide) (all _ (by simp))).trans f.blk, by
    have e : readZ M' (C.w 14) 4 = readZ m.mem (C.w 14) 4 := readZ_agree fun i hi => a 14 (all _ (by simp)) _ (Bw.of (ok.ln 14 (by decide)) (by omega))
    rw [e]; exact f.gate⟩
  have st := rd (i := 24 + C.me) (by omega) (all _ (by simp))
  rcases h with ⟨c, j, e, T, hv, f, s⟩ | ⟨R0, hc, q, f, b⟩
  · refine .inl ⟨c, j, e, T.oth fun y hy => ?_, hv, fx f, st.trans s⟩
    obtain ⟨i, h1, h3⟩ := Classical.not_not.mp hy
    refine a i ?_ y h3
    have hcc := T.cut
    have : p ∈ [Stw.Pc.cas, .pPub true, .wait j, .wait 16, .scan 0] := by rw [← e]; unfold pl; split <;> simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h <;> subst h <;> simp only [own, List.mem_cons, List.not_mem_nil, or_false] <;> omega
  · refine .inr ⟨R0, hc, q.oth (ok.pk hc).1 fun i hi y hy => a (C.g i) ?_ y (by rw [← pw hc (by have : Pk.own p ≤ 14 := (by unfold Pk.own; split <;> decide); omega)]; exact hy), fx f, (rd (by decide) (all _ (by simp))).trans b.1, (rd (by decide) (all _ (by simp))).trans b.2⟩
    have pp := In.places (C := C) ⟨R0, hc, q, f, b⟩
    rcases pp with h | h | h | h | h <;> subst h <;> simp only [Pk.own] at hi <;>
      (have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega) <;>
      rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> first | (exact absurd hi (by decide)) | simp [own, g]

/-- **It is never stuck.** -/
theorem At.goes (ok : C.Ok) (h : C.At p v m) (hp : p ≠ .scan 0) : ∃ y, OwnX κ C.code C.base ((m, l), v) y := by
  have inn : C.In p m → ∃ y, OwnX κ C.code C.base ((m, l), v) y := fun ⟨R0, hc, q, _⟩ => by
    obtain ⟨y, o⟩ := q.goes (κ := κ) (l := l) (ok.pk hc).1 (ok.pk hc).2
    exact Own.x o v
  rcases h with ⟨c, j, rfl, T, hv, f, s⟩ | h
  · rcases T.goes with F | ⟨m1, e⟩
    · have hc := F.cut
      by_cases h0 : c = 0
      · subst h0; exact inn (arrive ok F ⟨f, s⟩)
      · obtain ⟨R, H, k, q⟩ := id F
        have w : ∀ c ∈ tcuts, (takT[c]?.any fun i => i != hole) = true ∨ c ∈ [0, 355, 404, 427] := by decide +kernel
        rcases w c hc with w | w
        · cases hi : takT[c]? with
          | none => rw [hi] at w; cases w
          | some i => rw [hi] at w; exact Own.x (.step (stepK_m (mstep_ins (ok.lies.ins hi (by simpa using w) H.pc)))) v
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at w
          rcases w with rfl | rfl | rfl | rfl
          · exact absurd rfl h0
          · exact ⟨_, .clrex (c355 ok F).1⟩
          · have hf : fetch C.code C.base m.pc.toNat = some wSvc := by
              rw [ok.lies.pcN (T := takT) (pc := 404) (i := hole) (by kernel_rfl) H.pc]; exact ok.svc 404 (by decide)
            have r8 : m.reg 8 = 98 := by rw [← show m.rs 8 = m.reg 8 from rfl, H.reg 8 (by decide)]; exact q.2.2.2.2.2.2.2.2.2
            exact Own.x (.step (step_svc hf (by rw [r8]; rfl))) v
          · exact absurd rfl hp
    · exact Own.x (.step (stepK_m e)) v
  · exact inn h

/-! ## And the model -/

/-- The flag's word. -/
def fv : Option Nat → UInt64 | none => 0 | some k => UInt64.ofNat (2 * k + 2)
/-- Memory has the model's flag and states, of 16 threads. -/
structure Rel (C : Tk) (s : Stw.S) (M : Nat → UInt8) : Prop where
  flag : read64 M (C.w 15) = fv s.flag
  lt : ∀ k, s.flag = some k → k < 16
  th : ∀ j, j < 16 → read64 M (C.w (24 + j)) = UInt64.ofNat (s.th j).pc.st

theorem fv0 {f : Option Nat} (h : ∀ k, f = some k → k < 16) : f = none ↔ fv f = 0 := by
  cases f with
  | none => simp [fv]
  | some k =>
    have q : ∀ k, k < 16 → UInt64.ofNat (2 * k + 2) ≠ 0 := by decide
    exact ⟨nofun, fun e => absurd e (q k (h k rfl))⟩
theorem st3 (p : Stw.Pc) (h : UInt64.ofNat p.st ≠ 3) : p.st ≠ 3 := fun e => h (by rw [e]; rfl)

/-- The model can take the step. -/
theorem nx {s : Stw.S} {i : Nat} (hi : i < 16) (e : (s.th i).pc = p) (me : i = C.me) (r : C.Rel s M) (v : C.Mv M p p') :
    ∃ s', Stw.next Stw.old 16 s i .go = some s' ∧ (s'.th i).pc = p' ∧ (∀ j, j ≠ i → s'.th j = s.th j) ∧ s'.flag = if p' = .wait 0 then some i else s.flag := by
  have hn : ¬ 16 ≤ i := by omega
  have f0 : read64 M (C.w 15) = 0 ↔ s.flag = none := by rw [r.flag]; exact (fv0 r.lt).symm
  cases v with
  | take h => simp [Stw.next, e, hn, Stw.S.put, Stw.upd, f0.mp h]; intro j h1 h2; exact absurd h2 h1
  | busy h => simp [Stw.next, e, hn, Stw.S.put, Stw.upd, show s.flag ≠ none from fun q => h (f0.mpr q)]; intro j h1 h2; exact absurd h2 h1
  | park h f _ =>
    cases h with
    | pub => simp [Stw.next, e, hn, Stw.S.put, Stw.upd]; intro j h1 h2; exact absurd h2 h1
    | park => simp [Stw.next, e, hn, Stw.S.put, Stw.upd]; intro j h1 h2; exact absurd h2 h1
    | free => simp [Stw.next, e, hn, Stw.S.put, Stw.upd, f0.mp (f rfl)]; intro j h1 h2; exact absurd h2 h1
    | run => simp [Stw.next, e, hn, Stw.S.put, Stw.upd, Stw.old]; intro j h1 h2; exact absurd h2 h1
  | back => simp [Stw.next, e, hn, Stw.S.put, Stw.upd]; intro j h1 h2; exact absurd h2 h1
  | @next j hj h =>
    have h16 : ¬ 16 ≤ j := by omega
    have c : j = i ∨ (s.th j).pc.st ≠ 3 := by
      rcases h with h | h
      · exact .inl (h.trans me.symm)
      · rw [r.th j hj] at h; exact .inr (st3 _ h)
    simp [Stw.next, e, hn, h16, c, Stw.S.put, Stw.upd]; intro j h1 h2; exact absurd h2 h1
  | done => simp [Stw.next, e, hn, Stw.S.put, Stw.upd]; intro j h1 h2; exact absurd h2 h1

/-- What it writes is no other thread's state. -/
theorem may_st (h : C.me < 16) (p : Stw.Pc) {j : Nat} (hj : j < 16) (hn : j ≠ C.me) : ∀ i ∈ C.may p, i < 40 ∧ 24 + j ≠ i := by
  have q := pmay (C := C) h p
  unfold may
  split
  · simp; omega
  · simp; omega
  · unfold Pk.may; split <;> simp [g] <;> omega

/-- **The code's steps are the model's**, of the version a3a12c59 with 16 threads: the model stays as it is, or it can take `next old … .go` and then has the thread, the flag and all states as memory has them. -/
theorem next_ok (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) {s : Stw.S} (h : C.At p v m) (hp : p ≠ .scan 0) (hs : (s.th C.me).pc = p) (r : C.Rel s m.mem) (o : OwnX κ C.code C.base ((m, l), v) y) :
    (C.At p y.2 y.1.1 ∧ C.Rel s y.1.1.mem) ∨
      ∃ s' p', Stw.next Stw.old 16 s C.me .go = some s' ∧ C.Mv m.mem p p' ∧ (s'.th C.me).pc = p' ∧ C.At p' y.2 y.1.1 ∧ C.Rel s' y.1.1.mem := by
  have d := did_own ok hκ h hp o
  have ot : ∀ j, j < 16 → j ≠ C.me → read64 y.1.1.mem (C.w (24 + j)) = read64 m.mem (C.w (24 + j)) := fun j hj hn => d.kept.rd ok (by omega) (may_st ok.me p hj hn)
  rcases d.to with ⟨a, f⟩ | ⟨p', mv, a, f⟩
  · refine .inl ⟨a, f.trans r.flag, r.lt, fun j hj => ?_⟩
    by_cases e : j = C.me
    · subst e; rw [a.st, hs]
    · exact (ot j hj e).trans (r.th j hj)
  · obtain ⟨s', h1, h2, h3, h4⟩ := nx ok.me hs rfl r mv
    refine .inr ⟨s', p', h1, mv, h2, a, ?_, fun k hk => ?_, fun j hj => ?_⟩
    · rw [f, h4]; split
      · rfl
      · exact r.flag
    · rw [h4] at hk; split at hk
      · cases hk; exact ok.me
      · exact r.lt k hk
    · by_cases e : j = C.me
      · subst e; rw [a.st, h2]
      · rw [h3 j e]; exact (ot j hj e).trans (r.th j hj)

/-! ## Where the code lies, and an example -/

/-- The 120 and the 93 words, where they should be, are all that is asked of the code. -/
theorem lies_of (top : C.P + 1708 < 2 ^ 64) (h1 : ∀ j, j < 120 → fetch C.code C.base (C.P + 4 * j) = parkW[j]?) (h2 : ∀ j, j < 93 → fetch C.code C.base (C.P + 4 * (334 + j)) = takW[j]?) :
    Lies C.code C.base C.P takT ∧ Lies C.code C.base C.P parkT ∧ (∀ j ∈ [54, 85, 404], fetch C.code C.base (C.P + 4 * j) = some wSvc) ∧ fetch C.code C.base (C.P + 4 * 355) = some wClrex := by
  obtain ⟨a, b⟩ := Pk.lies_of (C := C.pk fun _ => 0) (by show C.P + 480 < _; omega) h1
  have hr : ∀ n, (List.replicate n (I.brr 0)).length = n := fun n => List.length_replicate
  refine ⟨⟨by rw [show takT.length = 427 by decide +kernel]; exact top, fun j i hi hn => ?_⟩, a, fun j hj => ?_, (h2 21 (by decide)).trans (by decide +kernel)⟩
  · unfold takT at hi
    by_cases hj : j < 334
    · rw [List.getElem?_append_left (by rw [hr]; exact hj)] at hi
      exact absurd (List.eq_of_mem_replicate (List.mem_of_getElem? hi)) hn
    · rw [List.getElem?_append_right (by rw [hr]; omega), hr] at hi
      have hl : j - 334 < 93 := (List.getElem?_eq_some_iff.mp hi).1
      have e := h2 (j - 334) hl
      rw [show 334 + (j - 334) = j by omega] at e
      rw [e]
      rw [← tak_dec, decH, List.getElem?_map] at hi
      cases w : takW[j - 334]? with
      | none => rw [w] at hi; cases hi
      | some w' =>
        rw [w] at hi
        have hi : (decode w'.toNat).getD (.brr 0) = i := Option.some.inj hi
        show decode w'.toNat = some i
        cases d : decode w'.toNat with
        | none => rw [d] at hi; exact absurd hi.symm hn
        | some _ => rw [d] at hi; exact congrArg some hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact b 54 (by decide)
    · exact b 85 (by decide)
    · exact (h2 70 (by decide)).trans (by decide +kernel)
end

/-- Thread 1 of 16 collects: the words alone, at 0x100000. -/
def exC : Tk := ⟨parkW ++ (List.replicate 214 0 ++ takW), 0x100000, 0x100000, (0, fun _ => ⟨0, 0⟩), 0x50000000, 0x40000000, 0x30000000, 0x70000000, 1, fun i => UInt64.ofNat i⟩
/-- Thread 0 runs, thread 2 is parked, the others are not there. -/
def exM : Nat → UInt8 := write64 (write64 (write64 (write64 (write64 (write64 (write64 (write64 (fun _ => 0) (exC.w 10) exC.da) (exC.w 14) 1) (exC.w 11) exC.cb) (exC.w 12) exC.cpu) (exC.w 13) exC.rb) (exC.w 24) 3) (exC.w 25) 3) (exC.w 26) 1
def exA : A64proof.A := { pc := 0x100000 + 4 * 334, reg := fun i => if i = 9 then exC.tb else UInt64.ofNat i, sp := 0x70000000, n := false, z := false, c := false, v := false, mem := exM, tp := 0, q := fun _ => ⟨0, 0⟩ }
theorem ex_ok : exC.Ok := by
  obtain ⟨a, b, c, d⟩ := lies_of (C := exC) (by decide) (by decide +kernel) (by decide +kernel)
  exact ⟨a, b, c, d, by decide, by decide +kernel, by unfold Ap; decide +kernel, by decide⟩
/-- **What is asked can be had.** -/
theorem ex_start : exC.Start exA where
  at_ := ⟨fun i => exA.rs i, ⟨rfl, fun _ _ => rfl, rfl, rfl⟩, by unfold Kr; decide +kernel, rfl, rfl⟩
  now := ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
/-- The model's state to it. -/
def exS : Stw.S := ⟨none, 0, some 0, 0, false, fun i => ⟨if i = 0 then .run else if i = 1 then .cas else if i = 2 then .pWait false else .out, 0, 0, 0, false⟩⟩
theorem ex_rel : exC.At .cas 0 exA ∧ (exS.th exC.me).pc = .cas ∧ exC.Rel exS exA.mem := ⟨start ex_ok ex_start 0, rfl, by decide +kernel, nofun, by decide +kernel⟩
end Tk
end Gcr
end A64proof
