import A64proof.Proofs.Safs

/-!
# Safe regions, the flag given back, and the handshake's model

`Sf.At p g m`: the thread and memory are where the model's thread is at `p` (`Stw.lean`); `g` is what the thread has of region 0: the count it noted, its frontier and its limit.  The pieces of `Safs.lean` begin at `sSnap`, `l3` and `front`; the fourth, from the collector's entry, at `run`: it is one with `park`'s 120 words, and `Proofs/ComeAll.lean` puts them together.
* `Sf.enter`, `Sf.leave`, `Sf.give`, `Sf.come`: at the first word it is at the place where the piece begins.
* `Sf.did_own`: whatever it does next, it is still at `p` or has made a step of the model (`Sf.Mv`); and what it has written and asked the kernel for.
* `Sf.At.oth`: it stays at `p` when others write, if they leave alone what is its own there (`own`).
* `Sf.At.goes`: it is at an end (`Sf.Out`), or it can go on.  `Sf.Out.regs`: what is in the registers then.
* `Sf.next_ok`: the steps are those of `Stw.next old 16`, for a state of the model that has the flag, the count and the thread's note of it as memory has them (`Sf.Rel`).

Two steps of the model lie between the pieces, and are the caller's: with `sleep`, `run` to `sSnap` where the first trap starts, and `asleep` to `l3` where the second one does.
-/
namespace A64proof
open Mvmproof
namespace Gcr
attribute [local instance] anyLoc
namespace Sf
section
variable {C : Sf} {g g' : Gh} {c c' j : Nat} {p p' : Stw.Pc} {R : Nat → UInt64} {M M' : Nat → UInt8} {m m1 : A64proof.A} {l : List KEv} {κ : Nat → Ans} {y : A64proof.A × List KEv} {ls : List Nat}

/-! ## Where the thread is -/

def pl : Nat → Stw.Pc
  | 21 => .sSnap | 53 => .sPub | 56 => .sSt | 62 | 70 | 71 | 81 | 85 => .asleep
  | 122 | 256 => .l3 | 124 => .lFlag | 129 => .l2 | 136 | 144 | 145 | 155 | 161 | 163 | 169 | 173 | 175 | 186 | 191 | 199 | 201 => .lWait
  | 210 | 212 | 243 | 245 => .rCnt true | 254 => .rFr true | 285 | 287 => .rCnt false | 296 => .rFr false
  | 668 => .pSnap | 500 => .pPub false | 700 | 702 => .rCnt false | 711 => .rFr false
  | 313 => .front | 327 => .clear | _ => .run
/-- **The thread is at the model's place `p`.** -/
def At (C : Sf) (p : Stw.Pc) (g : Gh) (m : A64proof.A) : Prop := ∃ c, pl c = p ∧ C.To g c m ∧ (C.u = 2 ∨ C.Fix m.mem) ∧ read64 m.mem (C.w 25) = UInt64.ofNat p.st
/-- The ends of each piece; `park`'s first word is one.  `Out`: the thread, at `p`, is at an end that is there. -/
def ends : Nat → List Nat | 0 => [85] | 1 => [302] | 2 => [347] | _ => [500, 716, 744]
def Out (C : Sf) (p : Stw.Pc) (g : Gh) (m : A64proof.A) : Prop := ∃ c ∈ ends C.u, pl c = p ∧ C.F g c m

/-- How many of the words others leave alone while it is there; and the state. -/
def own : Stw.Pc → Nat | .sSt => 18 | .front | .run => 17 | .clear => 20 | _ => 16
/-- The words that it may write there. -/
def may : Stw.Pc → List Nat
  | .sPub => [14, 15, 17] | .sSt | .l3 | .l2 => [25] | .asleep => [4, 5, 6, 7, 21] | .lWait => [0, 1, 2, 3, 4, 5, 6, 7, 21, 22, 23, 24]
  | .rCnt true => [22] | .rFr _ | .pPub _ => [14] | .run => [2, 3, 4, 5, 6, 7] | .front => [17] | .clear => [14, 19, 20] | _ => []
def Kept (C : Sf) (l : List Nat) (M M' : Nat → UInt8) : Prop := ∀ y, (∀ i ∈ l, ¬ Bw (C.w i) y) → M' y = M y

/-- `FUTEX_WAKE` of the collector; `FUTEX_WAIT` on the flag, that was not 0, for 20 ms; `FUTEX_WAKE` of all who sleep on the flag. -/
def Wake (C : Sf) (c : KCall) : Prop := c.nr = 98 ∧ c.a1 = C.w 21 ∧ c.a2 = 129 ∧ c.a3 = 1
def Wait (C : Sf) (c : KCall) (M : Nat → UInt8) : Prop := c.nr = 98 ∧ c.a1 = C.w 20 ∧ c.a2 = 128 ∧ c.a3 ≠ 0 ∧ c.a4 = C.w 0 ∧ read64 M (C.w 0) = 0 ∧ read64 M (C.w 1) = 20000000
def WakeAll (C : Sf) (c : KCall) : Prop := c.nr = 98 ∧ c.a1 = C.w 20 ∧ c.a2 = 129 ∧ c.a3 = 0x7FFFFFFF

/-- After the look at region 0's block. -/
def lk (e : Bool) : Stw.Pc := if e then .l3 else .run
/-- The model's steps, and what the thread has read, or has published, when it makes them. -/
inductive Mv (C : Sf) (g : Gh) (M : Nat → UInt8) : Stw.Pc → Stw.Pc → Gh → Prop
  | snap : Mv C g M .sSnap .sPub { g with n := read64 M (C.w 18) }
  | pub : Mv C g M .sPub .sSt g
  | slp (h : read64 M (C.w 15) = C.sp ∧ read64 M (C.w 17) = g.a <<< (1 : Nat).toUInt64) : Mv C g M .sSt .asleep g
  | l3 : Mv C g M .l3 .lFlag g
  | free (h : read64 M (C.w 20) = 0) : Mv C g M .lFlag (.rCnt false) g
  | busy (h : read64 M (C.w 20) ≠ 0) : Mv C g M .lFlag .l2 g
  | safe : Mv C g M .l2 .lWait g
  | wake (h : read64 M (C.w 20) = 0) : Mv C g M .lWait (.rCnt true) g
  | oth (e : Bool) (h : C.rb ≠ 0x10000040) : Mv C g M (.rCnt e) (lk e) g
  | same (e : Bool) (h : C.rb = 0x10000040) (z : read64 M (C.w 18) = g.n) : Mv C g M (.rCnt e) (lk e) g
  | new (e : Bool) (h : C.rb = 0x10000040) (z : read64 M (C.w 18) ≠ g.n) : Mv C g M (.rCnt e) (.rFr e) { g with n := read64 M (C.w 18) }
  | fr (e : Bool) (h : C.rb = 0x10000040) : Mv C g M (.rFr e) (lk e) { g with a := sarW (read64 M (C.w 17)) 1 }
  | front (h : C.rb = 0x10000040) : Mv C g M .front .clear { g with n := read64 M (C.w 18) }
  | look (h : read64 M (C.w 20) ≠ 0) : Mv C g M .run .pSnap g
  | note : Mv C g M .pSnap (.pPub false) { g with n := read64 M (C.w 18) }
  | clear (h : read64 M (C.w 17) = g.a <<< (1 : Nat).toUInt64 ∧ read64 M (C.w 19) = g.b <<< (1 : Nat).toUInt64 ∧ read64 M (C.w 18) = g.n) : Mv C g M .clear .run g

/-- What one step does.  The limit is read by itself, one instruction after the frontier: the model does not have it. -/
structure Did (C : Sf) (g : Gh) (p : Stw.Pc) (m : A64proof.A) (l : List KEv) (y : A64proof.A × List KEv) : Prop where
  kept : C.Kept (may p) m.mem y.1.mem
  log : y.2 = l ∨ ∃ c, y.2 = ⟨c, m.mem⟩ :: l ∧ ((p = .asleep ∧ C.Wake c) ∨ (p = .lWait ∧ (C.Wake c ∨ C.Wait c m.mem)) ∨ (p = .run ∧ C.WakeAll c))
  to : (∃ b, (b = g.b ∨ (C.u ≠ 2 ∧ (p = .l3 ∨ p = .run) ∧ b = sarW (read64 m.mem (C.w 19)) 1)) ∧ C.At p { g with b := b } y.1 ∧ read64 y.1.mem (C.w 20) = read64 m.mem (C.w 20)) ∨
    ∃ p' g', C.Mv g m.mem p p' g' ∧ C.At p' g' y.1 ∧ read64 y.1.mem (C.w 20) = if p = .clear then 0 else read64 m.mem (C.w 20)

theorem Kept.rd (ok : C.Ok) (h : C.Kept ls M M') {i : Nat} (hi : i < 26) (hl : ∀ j ∈ ls, j < 26 ∧ i ≠ j) : read64 M' (C.w i) = read64 M (C.w i) := by
  refine read64_agree fun k hk => h _ fun j hj hb => ?_
  have a := ok.ap i hi j (hl j hj).1 (hl j hj).2; have b1 := Bw.of (ok.ln i hi) hk
  unfold Ap at a; unfold Bw at hb b1; omega
theorem Kept.mono {l1 l2 : List Nat} (h : C.Kept l1 M M') (e : ∀ i ∈ l1, i ∈ l2) : C.Kept l2 M M' := fun y hy => h y fun i hi => hy i (e i hi)
theorem Kept.wr (ok : C.Ok) (hj : j < 26) (v : UInt64) : C.Kept [j] M (write64 M (C.w j) v) := fun _ hy => wr_out (by have := ok.ln j hj; omega) (hy j List.mem_cons_self)
theorem Kept.no : C.Kept [] M M := fun _ _ => rfl
/-- None of 8 to 13 is written. -/
theorem Fix.kept (ok : C.Ok) (h : C.Fix M) (k : C.Kept ls M M') (hl : ∀ j ∈ ls, j < 26 ∧ (j < 8 ∨ 13 < j)) : C.Fix M' := by
  have r : ∀ {i}, 8 ≤ i → i < 14 → read64 M' (C.w i) = read64 M (C.w i) := fun h1 h2 => k.rd ok (by omega) fun j hj => ⟨(hl j hj).1, by have := (hl j hj).2; omega⟩
  refine ⟨(r (by decide) (by decide)).trans h.tab, (r (by decide) (by decide)).trans h.tls, (r (by decide) (by decide)).trans h.num, (r (by decide) (by decide)).trans h.blk, ?_, by rw [r (by decide) (by decide)]; exact h.arm⟩
  have e : readZ M' (C.w 12) 4 = readZ M (C.w 12) 4 := readZ_agree fun i hi => k _ fun j hj hb => by
    have a := ok.ap 12 (by decide) j (hl j hj).1 (by have := (hl j hj).2; omega); have b1 := Bw.of (ok.ln 12 (by decide)) (show i < 8 by omega)
    unfold Ap at a; unfold Bw at hb b1; omega
  rw [e]; exact h.gate

/-! ## A step -/

theorem F.cut (h : C.F g c m) : c ∈ sfCuts := by
  obtain ⟨R, -, -, -, -, h⟩ := h
  unfold Fc at h; split at h
  all_goals first | exact h.elim | decide
theorem To.cut (h : C.To g c m) : c ∈ sfCuts := by
  obtain ⟨k, m', -, h⟩ := h; exact (h m.mem).cut
theorem F.pc (h : C.F g c m) : knd c = C.u := by obtain ⟨R, -, h, -⟩ := h; exact h

/-- The words that are written here: none is 8 to 13, the flag or the state. -/
def lok (ls : List Nat) : Bool := ls.all fun j => decide (j < 25) && (decide (j < 8) || decide (13 < j)) && j != 20
theorem lok_ok (h : lok ls = true) : ∀ j ∈ ls, j < 25 ∧ (j < 8 ∨ 13 < j) ∧ j ≠ 20 := fun j hj => by
  have := List.all_eq_true.mp h j hj
  simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, and_assoc] using this
/-- What is known at a cut point, and after. -/
structure Now (C : Sf) (c : Nat) (m : A64proof.A) : Prop where
  fix : C.u = 2 ∨ C.Fix m.mem
  st : read64 m.mem (C.w 25) = UInt64.ofNat (pl c).st
theorem Now.fx (n : C.Now c m) (h : C.F g c m) (hc : knd c ≠ 2) : C.Fix m.mem := n.fix.resolve_left fun e => hc (h.pc.trans e)
theorem Now.on (ok : C.Ok) (n : C.Now c m) (hs : (pl c').st = (pl c).st) (T : C.To g' c' m1) (k : C.Kept ls m.mem m1.mem) (hl : lok ls = true) : C.At (pl c') g' m1 ∧ read64 m1.mem (C.w 20) = read64 m.mem (C.w 20) :=
  have q := lok_ok hl
  ⟨⟨c', rfl, T, n.fix.imp id fun f => f.kept ok k fun j hj => by have := q j hj; omega, by rw [k.rd ok (by decide) fun j hj => by have := q j hj; omega, n.st, hs]⟩, k.rd ok (by decide) fun j hj => by have := q j hj; omega⟩

/-- It stays at the same place. -/
theorem still (ok : C.Ok) (n : C.Now c m) (e : pl c' = pl c) (T : C.To g c' m1) (k : C.Kept ls m.mem m1.mem) (hl : lok ls = true) (hm : ∀ i ∈ ls, i ∈ may (pl c)) : C.Did g (pl c) m l (m1, l) :=
  have q := n.on ok (by rw [e]) T k hl
  ⟨k.mono hm, .inl rfl, .inl ⟨g.b, .inl rfl, e ▸ q.1, q.2⟩⟩
/-- It goes on. -/
theorem goes_on (ok : C.Ok) (n : C.Now c m) (mv : C.Mv g m.mem (pl c) (pl c') g') (h0 : pl c ≠ .clear) (hs : (pl c').st = (pl c).st) (T : C.To g' c' m1) (k : C.Kept ls m.mem m1.mem) (hl : lok ls = true) (hm : ∀ i ∈ ls, i ∈ may (pl c)) : C.Did g (pl c) m l (m1, l) :=
  have q := n.on ok hs T k hl
  ⟨k.mono hm, .inl rfl, .inr ⟨_, g', mv, q.1, by rw [ite_eq_right h0]; exact q.2⟩⟩

theorem kld {i : I} (h : isSto i = false) : C.Kept [] m.mem (exec i m).mem := by rw [exec_mem h]; exact Kept.no
theorem kfl (s : Nat) : C.Kept [] m.mem (m.stfail s).mem := by rw [Pk.memF]; exact Kept.no
theorem kstx (ok : C.Ok) {s t n : Nat} (hj : j < 26) (h : m.rs n = C.w j) : C.Kept [j] m.mem (exec (.stlxr s t n) m).mem := by
  have e : (exec (.stlxr s t n) m).mem = write64 m.mem (C.w j) (m.rz t) := by rw [← h]; simp only [exec, A64proof.A.wz]; split <;> rfl
  rw [e]; exact Kept.wr ok hj _
theorem mstr {t n o : Nat} (h : m.rs n + UInt64.ofNat o = C.w j) : (exec (.str t n o) m).mem = write64 m.mem (C.w j) (m.rz t) := by rw [← h]; rfl
theorem kstr (ok : C.Ok) {t n o : Nat} (hj : j < 26) (h : m.rs n + UInt64.ofNat o = C.w j) : C.Kept [j] m.mem (exec (.str t n o) m).mem := by
  rw [mstr h]; exact Kept.wr ok hj _
/-- It says what it is. -/
theorem says (ok : C.Ok) (n : C.Now c m) (mv : C.Mv g m.mem (pl c) (pl c') g') (h0 : pl c ≠ .clear) (hm : 25 ∈ may (pl c)) {t r o : Nat} (h : m.rs r + UInt64.ofNat o = C.w 25 ∧ m.rz t = UInt64.ofNat (pl c').st) (T : C.To g' c' (exec (.str t r o) m)) : C.Did g (pl c) m l (exec (.str t r o) m, l) :=
  have k := kstr ok (by decide) h.1
  ⟨k.mono (al1 hm nofun), .inl rfl, .inr ⟨_, g', mv, ⟨c', rfl, T, n.fix.imp id fun f => f.kept ok k (al1 (by decide) nofun), by show read64 (exec _ m).mem _ = _; rw [mstr h.1, read64_write64, h.2]⟩,
    by rw [ite_eq_right h0]; exact k.rd ok (by decide) (al1 (by decide) nofun)⟩⟩

/-- An instruction other than STLXR; a STLXR, done or failed. -/
theorem lone {i : I} (o : Own κ C.code C.base (m, l) y) (h : insAt C.code C.base m = some i) (n : ∀ s t r, i ≠ .stlxr s t r) : y = (exec i m, l) := by
  rcases o.ins h with e | ⟨s, t, r, e, -⟩
  · exact e
  · exact absurd e (n s t r)
theorem pair {s t r : Nat} (o : Own κ C.code C.base (m, l) y) (h : insAt C.code C.base m = some (.stlxr s t r)) : y = (exec (.stlxr s t r) m, l) ∨ y = (m.stfail s, l) := by
  rcases o.ins h with e | ⟨_, _, _, e, q⟩
  · exact .inl e
  · cases e; exact .inr q

/-- The system calls. -/
theorem sys (ok : C.Ok) (h : C.F g c m) (hc : c ∈ [81, 155, 186, 343]) : fetch C.code C.base m.pc.toNat = some wSvc ∧ m.reg 8 = 98 ∧ (∀ i, i < 31 → m.reg i = m.rs i) := by
  obtain ⟨R, H, hu, -, -, q⟩ := h
  have a : ∀ c ∈ [81, 155, 186, 343], (tabs (knd c))[c]? = some hole := by decide +kernel
  refine ⟨?_, ?_, fun i hi => by unfold A64proof.A.rs; rw [ite_eq_right (by omega)]⟩
  · rw [ok.lies.pcN (by rw [← hu]; exact a c hc) H.pc]; exact ok.svc c hc hu
  · rw [← show m.rs 8 = m.reg 8 from rfl, H.reg 8 (by decide)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact q.2.2.2.2.2.2.2
    · exact q.2.2.2.2.2.2.2.2
    · exact q.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact q.2.2.2.2.2.2.2.2
/-- What a call comes to: nothing is written. -/
theorem call (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) (h : C.F g c m) (n : C.Now c m) (hc : c ∈ [81, 155, 186, 343]) (o : Own κ C.code C.base (m, l) y) (T : ∃ c', pl c' = pl c ∧ C.To g c' (m.sysret (κ l.length)))
    (hl : (pl c = .asleep ∧ C.Wake m.kcall) ∨ (pl c = .lWait ∧ (C.Wake m.kcall ∨ C.Wait m.kcall m.mem)) ∨ (pl c = .run ∧ C.WakeAll m.kcall)) : C.Did g (pl c) m l y := by
  obtain ⟨hf, r8, -⟩ := sys ok h hc
  obtain ⟨c', e, T⟩ := T
  rw [o.svc hf (by rw [r8]; rfl)]
  have k : C.Kept [] m.mem (m.sysret (κ l.length)).mem := by rw [show (m.sysret (κ l.length)).mem = m.mem from hκ _ _]; exact Kept.no
  have q := n.on ok (by rw [e]) T k rfl
  exact ⟨k.mono nofun, .inr ⟨_, rfl, hl⟩, .inl ⟨g.b, .inl rfl, e ▸ q.1, q.2⟩⟩

/-- **One step from a cut point** that is not an end. -/
theorem cut_did (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) (h : C.F g c m) (n : C.Now c m) (he : c ∉ ends C.u) (o : Own κ C.code C.base (m, l) y) : C.Did g (pl c) m l y := by
  have hc := h.cut
  simp only [sfCuts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 21: the count
    obtain ⟨hi, T⟩ := c21 ok (n.fx h (by decide)) h
    rw [lone o hi nofun]; exact goes_on ok n (c' := 53) .snap nofun rfl T (kld rfl) rfl nofun
  · -- 53: the frontier
    obtain ⟨hi, e, T⟩ := c53 ok h
    rw [lone o hi nofun]; exact goes_on ok n (c' := 56) .pub nofun rfl T (kstr ok (j := 17) (by decide) e) rfl (al1 (by simp [may, pl]) nofun)
  · -- 56: SAFE
    obtain ⟨hi, e, T⟩ := c56 ok h
    obtain ⟨R, -, -, -, -, -, r15, r17, -⟩ := id h
    rw [lone o hi nofun]; exact says ok n (c' := 62) (.slp ⟨r15, r17⟩) nofun (by simp [may, pl]) e T
  · obtain ⟨hi, T⟩ := c62 ok (n.fx h (by decide)) h
    rw [lone o hi nofun]
    rcases T with T | T
    · exact still ok n (c' := 85) rfl T (kld rfl) rfl nofun
    · exact still ok n (c' := 70) rfl T (kld rfl) rfl nofun
  · obtain ⟨hi, T⟩ := c70 ok h
    rw [lone o hi nofun]; exact still ok n (c' := 71) rfl T (kld rfl) rfl nofun
  · obtain ⟨hi, e, T, T'⟩ := c71 ok h
    rcases pair o hi with rfl | rfl
    · have k := kstx (C := C) (s := 0) (t := 31) ok (j := 21) (by decide) e
      rcases T with T | T
      · exact still ok n (c' := 85) rfl T k rfl (al1 (by simp [may, pl]) nofun)
      · exact still ok n (c' := 81) rfl T k rfl (al1 (by simp [may, pl]) nofun)
    · exact still ok n (c' := 70) rfl T' (kfl 0) rfl nofun
  · -- 81: the collector is woken
    obtain ⟨-, r8, rg⟩ := sys ok h (by decide)
    obtain ⟨R, H, -, -, -, -, -, -, b0, b1, b2, -⟩ := id h
    exact call ok hκ h n (by decide) o ⟨85, rfl, c81 ok h (hκ l.length m.mem)⟩ (.inl ⟨rfl, r8, ((rg 0 (by decide)).trans (H.reg 0 (by decide))).trans b0, ((rg 1 (by decide)).trans (H.reg 1 (by decide))).trans b1, ((rg 2 (by decide)).trans (H.reg 2 (by decide))).trans b2⟩)
  · exact absurd (by rw [← h.pc]; decide) he
  · -- 122: RUNNING
    obtain ⟨hi, e, T⟩ := c122 ok h
    rw [lone o hi nofun]; exact says ok n (c' := 124) .l3 nofun (by simp [may, pl]) e T
  · -- 124: the flag
    obtain ⟨hi, T⟩ := c124 ok (n.fx h (by decide)) h
    rw [lone o hi nofun]
    rcases T with ⟨z, T⟩ | ⟨z, T⟩
    · exact goes_on ok n (c' := 285) (.free z) nofun rfl T (kld rfl) rfl nofun
    · exact goes_on ok n (c' := 129) (.busy z) nofun rfl T (kld rfl) rfl nofun
  · -- 129: SAFE again
    obtain ⟨hi, e, T⟩ := c129 ok h
    rw [lone o hi nofun]; exact says ok n (c' := 136) .safe nofun (by simp [may, pl]) e T
  · obtain ⟨hi, T⟩ := c136 ok (n.fx h (by decide)) h
    rw [lone o hi nofun]
    rcases T with T | T
    · exact still ok n (c' := 161) rfl T (kld rfl) rfl nofun
    · exact still ok n (c' := 144) rfl T (kld rfl) rfl nofun
  · obtain ⟨hi, T⟩ := c144 ok h
    rw [lone o hi nofun]; exact still ok n (c' := 145) rfl T (kld rfl) rfl nofun
  · obtain ⟨hi, e, T, T'⟩ := c145 ok (n.fx h (by decide)) h
    rcases pair o hi with rfl | rfl
    · have k := kstx (C := C) (s := 0) (t := 31) ok (j := 21) (by decide) e
      rcases T with T | T
      · exact still ok n (c' := 161) rfl T k rfl (al1 (by simp [may, pl]) nofun)
      · exact still ok n (c' := 155) rfl T k rfl (al1 (by simp [may, pl]) nofun)
    · exact still ok n (c' := 144) rfl T' (kfl 0) rfl nofun
  · -- 155: the collector is woken
    obtain ⟨-, r8, rg⟩ := sys ok h (by decide)
    obtain ⟨R, H, -, -, -, -, -, -, -, b0, b1, b2, -⟩ := id h
    exact call ok hκ h n (by decide) o ⟨161, rfl, c155 ok (n.fx h (by decide)) h (hκ l.length m.mem)⟩ (.inr (.inl ⟨rfl, .inl ⟨r8, ((rg 0 (by decide)).trans (H.reg 0 (by decide))).trans b0, ((rg 1 (by decide)).trans (H.reg 1 (by decide))).trans b1, ((rg 2 (by decide)).trans (H.reg 2 (by decide))).trans b2⟩⟩))
  · obtain ⟨hi, T⟩ := c161 ok h
    rw [lone o hi nofun]; exact still ok n (c' := 163) rfl T (kld rfl) rfl nofun
  · obtain ⟨hi, e, T, T'⟩ := c163 ok h
    rcases pair o hi with rfl | rfl
    · exact still ok n (c' := 169) rfl T (kstx ok (j := 22) (by decide) e) rfl (al1 (by simp [may, pl]) nofun)
    · exact still ok n (c' := 161) rfl T' (kfl 3) rfl nofun
  · -- 169: the flag, in the wait
    obtain ⟨hi, T⟩ := c169 ok (n.fx h (by decide)) h
    rw [lone o hi nofun]
    rcases T with ⟨z, T⟩ | T
    · exact goes_on ok n (c' := 210) (.wake z) nofun rfl T (kld rfl) rfl nofun
    · exact still ok n (c' := 173) rfl T (kld rfl) rfl nofun
  · obtain ⟨hi, T⟩ := c173 ok h
    rw [lone o hi nofun]; exact still ok n (c' := 175) rfl T (kld rfl) rfl nofun
  · obtain ⟨hi, e, T, T'⟩ := c175 ok h
    rcases pair o hi with rfl | rfl
    · exact still ok n (c' := 186) rfl T (kstx ok (j := 23) (by decide) e) rfl (al1 (by simp [may, pl]) nofun)
    · exact still ok n (c' := 173) rfl T' (kfl 3) rfl nofun
  · -- 186: the sleep
    obtain ⟨-, r8, rg⟩ := sys ok h (by decide)
    obtain ⟨R, H, -, -, -, -, -, r0, r1, -, -, -, -, z, b0, b1, -, b3, -⟩ := id h
    have T : ∃ c', pl c' = pl 186 ∧ C.To g c' (m.sysret (κ l.length)) := (c186 ok h (hκ l.length m.mem)).elim (fun T => ⟨169, rfl, T⟩) fun T => ⟨191, rfl, T⟩
    exact call ok hκ h n (by decide) o T (.inr (.inl ⟨rfl, .inr ⟨r8, ((rg 0 (by decide)).trans (H.reg 0 (by decide))).trans b0, ((rg 1 (by decide)).trans (H.reg 1 (by decide))).trans b1, by show m.reg 2 ≠ 0; rw [rg 2 (by decide), H.reg 2 (by decide)]; exact z,
      ((rg 3 (by decide)).trans (H.reg 3 (by decide))).trans b3, r0, r1⟩⟩))
  · obtain ⟨hi, T⟩ := c191 ok (n.fx h (by decide)) h
    rw [lone o hi nofun]
    rcases T with T | T
    · exact still ok n (c' := 199) rfl T (kld rfl) rfl nofun
    · exact still ok n (c' := 169) rfl T (kld rfl) rfl nofun
  · obtain ⟨hi, T⟩ := c199 ok h
    rw [lone o hi nofun]; exact still ok n (c' := 201) rfl T (kld rfl) rfl nofun
  · obtain ⟨hi, e, T, T'⟩ := c201 ok h
    rcases pair o hi with rfl | rfl
    · exact still ok n (c' := 169) rfl T (kstx ok (j := 24) (by decide) e) rfl (al1 (by simp [may, pl]) nofun)
    · exact still ok n (c' := 199) rfl T' (kfl 3) rfl nofun
  · obtain ⟨hi, T⟩ := c210 ok h
    rw [lone o hi nofun]; exact still ok n (c' := 212) rfl T (kld rfl) rfl nofun
  · obtain ⟨hi, e, T, T'⟩ := c212 ok (n.fx h (by decide)) h
    rcases pair o hi with rfl | rfl
    · exact still ok n (c' := 243) rfl T (kstx ok (j := 22) (by decide) e) rfl (al1 (by simp [may, pl]) nofun)
    · exact still ok n (c' := 210) rfl T' (kfl 3) rfl nofun
  · -- 243: the early look
    obtain ⟨hi, T⟩ := c243 ok h
    rw [lone o hi nofun]
    rcases T with ⟨z, T⟩ | ⟨-, T⟩
    · exact goes_on ok n (c' := 122) (.oth true z) nofun rfl T (kld rfl) rfl nofun
    · exact still ok n (c' := 245) rfl T (kld rfl) rfl nofun
  · obtain ⟨hi, r, T⟩ := c245 ok h
    rw [lone o hi nofun]
    rcases T with ⟨z, T⟩ | ⟨z, T⟩
    · exact goes_on ok n (c' := 122) (.same true r z) nofun rfl T (kld rfl) rfl nofun
    · exact goes_on ok n (c' := 254) (.new true r z) nofun rfl T (kld rfl) rfl nofun
  · obtain ⟨hi, r, T⟩ := c254 ok h
    rw [lone o hi nofun]; exact goes_on ok n (c' := 256) (.fr true r) nofun rfl T (kld rfl) rfl nofun
  · -- 256: the limit
    obtain ⟨hi, T⟩ := c256 ok h
    rw [lone o hi nofun]
    have q := n.on ok (c' := 122) rfl T (kld rfl) rfl
    exact ⟨(kld rfl).mono nofun, .inl rfl, .inl ⟨_, .inr ⟨by obtain ⟨_, _, hu, _⟩ := h; rw [← hu]; decide, .inl rfl, rfl⟩, q⟩⟩
  · -- 285: the look
    obtain ⟨hi, T⟩ := c285 ok h
    rw [lone o hi nofun]
    rcases T with ⟨z, T⟩ | ⟨-, T⟩
    · exact goes_on ok n (c' := 302) (.oth false z) nofun rfl T (kld rfl) rfl nofun
    · exact still ok n (c' := 287) rfl T (kld rfl) rfl nofun
  · obtain ⟨hi, r, T⟩ := c287 ok h
    rw [lone o hi nofun]
    rcases T with ⟨z, T⟩ | ⟨z, T⟩
    · exact goes_on ok n (c' := 302) (.same false r z) nofun rfl T (kld rfl) rfl nofun
    · exact goes_on ok n (c' := 296) (.new false r z) nofun rfl T (kld rfl) rfl nofun
  · obtain ⟨hi, r, T⟩ := c296 ok h
    rw [lone o hi nofun]; exact goes_on ok n (c' := 298) (.fr false r) nofun rfl T (kld rfl) rfl nofun
  · obtain ⟨hi, T⟩ := c298 ok h
    rw [lone o hi nofun]
    have q := n.on ok (c' := 302) rfl T (kld rfl) rfl
    exact ⟨(kld rfl).mono nofun, .inl rfl, .inl ⟨_, .inr ⟨by obtain ⟨_, _, hu, _⟩ := h; rw [← hu]; decide, .inr rfl, rfl⟩, q⟩⟩
  · exact absurd (by rw [← h.pc]; decide) he
  · -- 313: region 0's block
    obtain ⟨hi, r, e, T⟩ := c313 ok h
    rw [lone o hi nofun]; exact goes_on ok n (c' := 327) (.front r) nofun rfl T (kstr ok (j := 17) (by decide) e) rfl (al1 (by simp [may, pl]) nofun)
  · -- 327: the flag is cleared
    obtain ⟨hi, e, q, T⟩ := c327 ok h
    rw [lone o hi nofun]
    have k := kstr (C := C) (t := 31) ok (j := 20) (by decide) e
    exact ⟨k.mono (al1 (by simp [may, pl]) nofun), .inl rfl, .inr ⟨_, g, .clear q, ⟨334, rfl, T, n.fix.imp id fun f => f.kept ok k (al1 (by decide) nofun), (k.rd ok (by decide) (al1 (by decide) nofun)).trans n.st⟩,
      by show read64 (exec _ m).mem _ = _; rw [mstr e, read64_write64]; rfl⟩⟩
  · obtain ⟨hi, T⟩ := c334 ok h
    rw [lone o hi nofun]
    rcases T with T | T
    · exact still ok n (c' := 347) rfl T (kld rfl) rfl nofun
    · exact still ok n (c' := 343) rfl T (kld rfl) rfl nofun
  · -- 343: all are woken
    obtain ⟨-, r8, rg⟩ := sys ok h (by decide)
    obtain ⟨R, H, -, -, -, -, -, -, -, b0, b1, b2, -⟩ := id h
    exact call ok hκ h n (by decide) o ⟨347, rfl, c343 ok h (hκ l.length m.mem)⟩ (.inr (.inr ⟨rfl, r8, ((rg 0 (by decide)).trans (H.reg 0 (by decide))).trans b0, ((rg 1 (by decide)).trans (H.reg 1 (by decide))).trans b1, ((rg 2 (by decide)).trans (H.reg 2 (by decide))).trans b2⟩))
  · exact absurd (by rw [← h.pc]; decide) he
  · exact absurd (by rw [← h.pc]; decide) he
  · -- 660: the flag
    obtain ⟨hi, T⟩ := c660 ok h
    rw [lone o hi nofun]
    rcases T with T | ⟨z, T⟩
    · exact still ok n (c' := 716) rfl T (kld rfl) rfl nofun
    · exact goes_on ok n (c' := 668) (.look z) nofun rfl T (kld rfl) rfl nofun
  · -- 668: the count
    obtain ⟨hi, T⟩ := c668 ok h
    rw [lone o hi nofun]; exact goes_on ok n (c' := 500) .note nofun rfl T (kld rfl) rfl nofun
  · -- 700: the look, after `park`
    obtain ⟨hi, T⟩ := c700 ok h
    rw [lone o hi nofun]
    rcases T with ⟨z, T⟩ | ⟨-, T⟩
    · exact goes_on ok n (c' := 716) (.oth false z) nofun rfl T (kld rfl) rfl nofun
    · exact still ok n (c' := 702) rfl T (kld rfl) rfl nofun
  · obtain ⟨hi, r, T⟩ := c702 ok h
    rw [lone o hi nofun]
    rcases T with ⟨z, T⟩ | ⟨z, T⟩
    · exact goes_on ok n (c' := 716) (.same false r z) nofun rfl T (kld rfl) rfl nofun
    · exact goes_on ok n (c' := 711) (.new false r z) nofun rfl T (kld rfl) rfl nofun
  · obtain ⟨hi, r, T⟩ := c711 ok h
    rw [lone o hi nofun]; exact goes_on ok n (c' := 713) (.fr false r) nofun rfl T (kld rfl) rfl nofun
  · obtain ⟨hi, T⟩ := c713 ok h
    rw [lone o hi nofun]
    have q := n.on ok (c' := 744) rfl T (kld rfl) rfl
    exact ⟨(kld rfl).mono nofun, .inl rfl, .inl ⟨_, .inr ⟨by obtain ⟨_, _, hu, _⟩ := h; rw [← hu]; decide, .inr rfl, rfl⟩, q⟩⟩
  · exact absurd (by rw [← h.pc]; decide) he
  · exact absurd (by rw [← h.pc]; decide) he

/-! ## The starts -/

/-- At the first word of a piece: the registers are the caller's; the state is `s`. -/
structure Start (C : Sf) (g : Gh) (c s : Nat) (m : A64proof.A) : Prop where
  pc : m.pc = UInt64.ofNat (C.P + 4 * c)
  fx : (m.tp, m.q) = C.z
  sp : m.sp = C.sp
  reg : ∀ i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30], m.reg i = C.K0 i
  heap : m.reg 24 = g.a ∧ m.reg 25 = g.b
  st : read64 m.mem (C.w 25) = UInt64.ofNat s
/-- **From the collector's entry**, word 1306: the thread runs; the table is in x9.  (x13 is not said; `K0 13` is x24.) -/
theorem come (ok : C.Ok) (hu : C.u = 3) (f : C.Fix m.mem) (pc : m.pc = UInt64.ofNat (C.P + 4 * 648)) (fx : (m.tp, m.q) = C.z) (sp : m.sp = C.sp) (k : ∀ i ∈ krs 3, m.reg i = C.K0 i) (heap : m.reg 24 = g.a ∧ m.reg 25 = g.b) (h9 : m.reg 9 = C.tb) (h13 : g.a = C.K0 13)
    (st : read64 m.mem (C.w 25) = 3) : C.At .run g m :=
  have q : ∀ i ∈ krs 3, i ≠ 31 := by decide
  ⟨660, rfl, t648 ok f (R := fun i => m.rs i) ⟨pc, fun _ _ => rfl, rfl, fx⟩ hu.symm (fun i hi => by rw [hu] at hi; show m.rs i = _; unfold A64proof.A.rs; rw [ite_eq_right (q i hi)]; exact k i hi) heap sp h9 h13, .inr f, st⟩
theorem Start.all (h : C.Start g c j m) : Pt C.P C.z c m.mem (fun i => m.rs i) m ∧ C.Kr (fun i => m.rs i) ∧ Xk (fun i => m.rs i) g ∧ m.rs 31 = C.sp ∧ C.Rk (fun i => m.rs i) ∧ C.Ro fun i => m.rs i :=
  have q : ∀ i ∈ krL, i ≠ 31 ∧ i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30] := by decide
  ⟨⟨h.pc, fun _ _ => rfl, rfl, h.fx⟩, fun i hi => by have hi := krs_sub _ i hi; show m.rs i = _; unfold A64proof.A.rs; rw [ite_eq_right (q i hi).1]; exact h.reg i (q i hi).2, h.heap, h.sp,
    ⟨h.reg 1 (by decide), h.reg 2 (by decide), h.reg 3 (by decide), h.reg 8 (by decide)⟩, h.reg 0 (by decide), h.reg 9 (by decide)⟩
/-- **The start of the way in**: the thread runs. -/
theorem enter (ok : C.Ok) (hu : C.u = 0) (f : C.Fix m.mem) (h : C.Start g 0 3 m) : C.At .sSnap g m :=
  have ⟨H, k, x, h31, rk, _⟩ := h.all
  ⟨21, rfl, t0 ok f H hu.symm k x h31 rk, .inr f, h.st⟩
/-- **Of the way out**: it is in a safe region, and has its note of the count. -/
theorem leave (ok : C.Ok) (hu : C.u = 1) (f : C.Fix m.mem) (h : C.Start g 100 2 m) (hs : read64 m.mem (C.w 14) = g.n) : C.At .l3 g m :=
  have ⟨H, k, x, h31, rk, _⟩ := h.all
  ⟨122, rfl, t100 ok f H hu.symm k x h31 rk hs, .inr f, h.st⟩
/-- **And where the collector gives the flag back**: x24 and x25 are region 0's new frontier and limit; the thread table is at SP. -/
theorem give (ok : C.Ok) (hu : C.u = 2) (h : C.Start g 310 3 m) (ht : read64 m.mem (C.w 16) = C.tb) (h0 : C.rb = 0x10000040) : C.At .front g m :=
  have ⟨H, k, x, h31, rk, ro⟩ := h.all
  ⟨313, rfl, t310 ok H hu.symm k x h31 rk ro ht h0, .inl hu, h.st⟩

theorem Out.at_ (h : C.Out p g m) (h3 : C.u < 3) : p = if C.u = 0 then .asleep else .run := by
  obtain ⟨c, hc, rfl, -⟩ := h
  have u3 : C.u = 0 ∨ C.u = 1 ∨ C.u = 2 := by omega
  rcases u3 with u | u | u <;> rw [u] at hc ⊢ <;> cases List.mem_singleton.mp hc <;> rfl
/-- **At the end** of a trap or of the release the caller has its registers again but for x10 to x16; x0 is NIL after a trap. -/
theorem Out.regs (h : C.Out p g m) (h3 : C.u < 3) : m.pc = UInt64.ofNat (C.P + 4 * (ends C.u).headD 0) ∧ (m.tp, m.q) = C.z ∧ m.sp = C.sp ∧ (m.reg 24 = g.a ∧ m.reg 25 = g.b) ∧ (∀ i ∈ [1, 2, 3, 4, 5, 6, 7, 8, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30], m.reg i = C.K0 i) ∧
    (if C.u = 2 then m.reg 0 = C.K0 0 ∧ m.reg 9 = C.K0 9 else m.reg 0 = C.K0 26) ∧ read64 m.mem (C.w 14) = g.n := by
  obtain ⟨c, hc, -, R, H, hu, k, x, q⟩ := h
  have r : ∀ i, i < 31 → m.reg i = R i := fun i hi => by rw [← H.reg i (by omega)]; unfold A64proof.A.rs; rw [ite_eq_right (by omega)]
  have kp : C.Rk R → ∀ i ∈ [1, 2, 3, 4, 5, 6, 7, 8, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30], m.reg i = C.K0 i := fun rk i hi => by
    have a : ∀ i ∈ [1, 2, 3, 4, 5, 6, 7, 8, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30], i < 31 ∧ (i ∈ krL ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 8) := by decide
    rw [r i (a i hi).1]
    rcases (a i hi).2 with h | rfl | rfl | rfl | rfl
    · exact k i (by unfold krs; rw [ite_eq_right (by omega)]; exact h)
    · exact rk.1
    · exact rk.2.1
    · exact rk.2.2.1
    · exact rk.2.2.2
  have h24 : m.reg 24 = g.a ∧ m.reg 25 = g.b := ⟨(r 24 (by decide)).trans x.1, (r 25 (by decide)).trans x.2⟩
  have u3 : C.u = 0 ∨ C.u = 1 ∨ C.u = 2 := by omega
  rcases u3 with u | u | u <;> rw [u] at hc ⊢ <;> cases List.mem_singleton.mp hc
  · obtain ⟨r14, b31, rk, b0⟩ := q
    exact ⟨H.pc, H.fx, (H.reg 31 (by decide)).trans b31, h24, kp rk, (r 0 (by decide)).trans b0, r14⟩
  · obtain ⟨r14, b31, rk, b0⟩ := q
    exact ⟨H.pc, H.fx, (H.reg 31 (by decide)).trans b31, h24, kp rk, (r 0 (by decide)).trans b0, r14⟩
  · obtain ⟨r14, b31, rk, ro⟩ := q
    exact ⟨H.pc, H.fx, (H.reg 31 (by decide)).trans b31, h24, kp rk, ⟨(r 0 (by decide)).trans ro.1, (r 9 (by decide)).trans ro.2⟩, r14⟩

/-! ## The whole of it -/

/-- **One step on the way to a cut point.** -/
theorem way_did (ok : C.Ok) (n : C.Now c m) (T : C.To g c m1) (k : ∀ a, C.K c a → m1.mem a = m.mem a) : C.Did g (pl c) m l (m1, l) :=
  have q : ∀ c ∈ sfCuts, lok (ws c) = true ∧ ∀ i ∈ ws c, i ∈ may (pl c) := by decide
  still ok n rfl T k (q c T.cut).1 (q c T.cut).2
theorem At.st (h : C.At p g m) : read64 m.mem (C.w 25) = UInt64.ofNat p.st := by obtain ⟨c, -, -, -, s⟩ := h; exact s

/-- **Whatever the thread does next**, until the end.  (`hκ`: the kernel writes nothing for these calls.) -/
theorem did_own (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) (h : C.At p g m) (he : ¬ C.Out p g m) (o : Own κ C.code C.base (m, l) y) : C.Did g p m l y := by
  obtain ⟨c, rfl, T, f, s⟩ := h
  have n : C.Now c m := ⟨f, s⟩
  rcases T.own o with F | ⟨e, T', k⟩
  · exact cut_did ok hκ F n (fun q => he ⟨c, q, rfl, F⟩) o
  · obtain ⟨m1, l1⟩ := y
    dsimp only at e T' k
    subst e
    exact way_did ok n T' k

/-- **Others write**, but not to the words that are the thread's own there. -/
theorem At.oth (ok : C.Ok) (h : C.At p g m) (a : ∀ i, i < own p ∨ i = 25 → ∀ y, Bw (C.w i) y → M' y = m.mem y) : C.At p g { m with mem := M' } := by
  obtain ⟨c, rfl, T, f, s⟩ := h
  have o16 : 16 ≤ own (pl c) := by unfold own; split <;> decide
  have rd : ∀ {i}, i < 16 ∨ i = 25 → read64 M' (C.w i) = read64 m.mem (C.w i) := fun h => read64_agree fun k hk => a _ (by omega) _ (Bw.of (ok.ln _ (by omega)) hk)
  refine ⟨c, rfl, T.oth fun y hy => ?_, f.imp id fun f => ?_, (rd (.inr rfl)).trans s⟩
  · obtain ⟨i, h1, h3⟩ := Classical.not_not.mp hy
    have q : ∀ c ∈ sfCuts, ph c ≤ own (pl c) := by decide
    exact a i (.inl (Nat.lt_of_lt_of_le h1 (q c T.cut))) y h3
  · refine ⟨(rd (by decide)).trans f.tab, (rd (by decide)).trans f.tls, (rd (by decide)).trans f.num, (rd (by decide)).trans f.blk, ?_, by rw [rd (by decide)]; exact f.arm⟩
    have e : readZ M' (C.w 12) 4 = readZ m.mem (C.w 12) 4 := readZ_agree fun i hi => a 12 (by omega) _ (Bw.of (ok.ln 12 (by decide)) (by omega))
    rw [e]; exact f.gate

/-- **It is at the end, or it can go on.** -/
theorem At.goes (ok : C.Ok) (h : C.At p g m) : C.Out p g m ∨ ∃ y, Own κ C.code C.base (m, l) y := by
  obtain ⟨c, rfl, T, f, s⟩ := h
  rcases T.goes with F | ⟨m1, e⟩
  · have hc := F.cut
    have hu := F.pc
    obtain ⟨R, H, -⟩ := id F
    have w : ∀ c ∈ sfCuts, ((tabs (knd c))[c]?.any fun i => i != hole) = true ∨ c ∈ [81, 155, 186, 343] ∨ c ∈ ends (knd c) := by decide +kernel
    rcases w c hc with w | w | w
    · cases hi : (tabs (knd c))[c]? with
      | none => rw [hi] at w; cases w
      | some i => rw [hi] at w; exact .inr ⟨_, .step (stepK_m (mstep_ins (ok.lies.ins (by rw [← hu]; exact hi) (by simpa using w) H.pc)))⟩
    · obtain ⟨hf, r8, -⟩ := sys ok F w
      exact .inr ⟨_, .step (step_svc hf (by rw [r8]; rfl))⟩
    · exact .inl ⟨c, by rw [← hu]; exact w, rfl, F⟩
  · exact .inr ⟨_, .step (stepK_m e)⟩

/-! ## And the model -/

/-- Memory has the model's flag and count, and the thread its note of the count.  The count goes up by 2, a fixnum's 1; it was `c0` when the model's was 0, and it has not gone round. -/
structure Rel (C : Sf) (c0 : Nat) (g : Gh) (s : Stw.S) (M : Nat → UInt8) : Prop where
  flag : read64 M (C.w 20) = Tk.fv s.flag
  lt : ∀ k, s.flag = some k → k < 16
  cnt : read64 M (C.w 18) = UInt64.ofNat (2 * (c0 + s.count))
  cntB : 2 * (c0 + s.count) < 2 ^ 64
  snap : g.n = UInt64.ofNat (2 * (c0 + (s.th C.me).snap))
  snapB : 2 * (c0 + (s.th C.me).snap) < 2 ^ 64

theorem two {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : UInt64.ofNat a = UInt64.ofNat b ↔ a = b := by
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  have := congrArg UInt64.toNat e
  rwa [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- What the model's thread chooses: to park, where it has a choice. -/
def act (p : Stw.Pc) : Stw.Act := if p = .run then .park else .go
/-- The model can take the step from `p` to `p'`; what it has of the others, the flag and the count then. -/
def Goes (C : Sf) (c0 : Nat) (s : Stw.S) (p p' : Stw.Pc) (g' : Gh) : Prop :=
  ∃ s', Stw.next Stw.old 16 s C.me (act p) = some s' ∧ (s'.th C.me).pc = p' ∧ (∀ j, j ≠ C.me → s'.th j = s.th j) ∧ s'.flag = (if p = .clear then none else s.flag) ∧ s'.count = s.count ∧
    g'.n = UInt64.ofNat (2 * (c0 + (s'.th C.me).snap)) ∧ 2 * (c0 + (s'.th C.me).snap) < 2 ^ 64
theorem Goes.mk' {c0 : Nat} {s : Stw.S} (s' : Stw.S) (t : Stw.Th) (h : Stw.next Stw.old 16 s C.me (act p) = some s') (ht : s'.th = Stw.upd s.th C.me t) (hfl : s'.flag = (if p = .clear then none else s.flag)) (hc : s'.count = s.count) (hp : t.pc = p')
    (hs : g'.n = UInt64.ofNat (2 * (c0 + t.snap)) ∧ 2 * (c0 + t.snap) < 2 ^ 64) : C.Goes c0 s p p' g' := by
  have o : s'.th C.me = t := by rw [ht]; unfold Stw.upd; rw [ite_eq_left rfl]
  exact ⟨s', h, by rw [o]; exact hp, fun j hj => by rw [ht]; unfold Stw.upd; rw [ite_eq_right hj], hfl, hc, by rw [o]; exact hs⟩
theorem nx {c0 : Nat} {s : Stw.S} (hi : C.me < 16) (e : (s.th C.me).pc = p) (r : C.Rel c0 g s M) (h0 : (∃ e, p = .rCnt e) → (C.me = 0 ↔ C.rb = 0x10000040)) (hf : ∀ e, p = .rFr e → s.front ≠ none) (v : C.Mv g M p p' g') : C.Goes c0 s p p' g' := by
  have hn : ¬ 16 ≤ C.me := by omega
  have f0 : read64 M (C.w 20) = 0 ↔ s.flag = none := by rw [r.flag]; exact (Tk.fv0 r.lt).symm
  have q : read64 M (C.w 18) = g.n ↔ s.count = (s.th C.me).snap := by rw [r.cnt, r.snap, two r.cntB r.snapB]; omega
  have a := r.snap; have b := r.snapB; have a' := r.cnt; have b' := r.cntB
  cases v with
  | snap => exact .mk' (s.put C.me { s.th C.me with pc := .sPub, snap := s.count }) _ (by simp only [Stw.next, e, ite_eq_right hn]) rfl rfl rfl rfl ⟨a', b'⟩
  | pub => exact .mk' { s.put C.me { s.th C.me with pc := .sSt } with front := if C.me = 0 then some (s.th C.me).x else s.front } _ (by simp only [Stw.next, e, ite_eq_right hn]) rfl rfl rfl rfl ⟨a, b⟩
  | slp => exact .mk' (s.put C.me { s.th C.me with pc := .asleep }) _ (by simp only [Stw.next, e, ite_eq_right hn]) rfl rfl rfl rfl ⟨a, b⟩
  | l3 => exact .mk' (s.put C.me { s.th C.me with pc := .lFlag }) _ (by simp only [Stw.next, e, ite_eq_right hn]) rfl rfl rfl rfl ⟨a, b⟩
  | safe => exact .mk' (s.put C.me { s.th C.me with pc := .lWait }) _ (by simp only [Stw.next, e, ite_eq_right hn]) rfl rfl rfl rfl ⟨a, b⟩
  | free h => exact .mk' (s.put C.me { s.th C.me with pc := .rCnt false }) _ (by simp only [Stw.next, e, ite_eq_right hn, ite_eq_left (f0.mp h)]) rfl rfl rfl rfl ⟨a, b⟩
  | busy h => exact .mk' (s.put C.me { s.th C.me with pc := .l2 }) _ (by simp only [Stw.next, e, ite_eq_right hn, ite_eq_right fun q => h (f0.mpr q)]) rfl rfl rfl rfl ⟨a, b⟩
  | wake h => exact .mk' (s.put C.me { s.th C.me with pc := .rCnt true }) _ (by simp only [Stw.next, e, ite_eq_right hn, ite_eq_left (f0.mp h)]; rfl) rfl rfl rfl rfl ⟨a, b⟩
  | oth d h => exact .mk' (s.put C.me ((s.th C.me).looked d s.gen)) _ (by simp only [Stw.next, e, ite_eq_right hn]; exact ite_eq_left (.inl fun q => h ((h0 ⟨_, rfl⟩).mp q))) rfl rfl rfl (by cases d <;> rfl) (by cases d <;> exact ⟨a, b⟩)
  | same d h z => exact .mk' (s.put C.me ((s.th C.me).looked d s.gen)) _ (by simp only [Stw.next, e, ite_eq_right hn]; exact ite_eq_left (.inr (q.mp z))) rfl rfl rfl (by cases d <;> rfl) (by cases d <;> exact ⟨a, b⟩)
  | new d h z => exact .mk' (s.put C.me { s.th C.me with pc := .rFr d, snap := s.count }) _ (by simp only [Stw.next, e, ite_eq_right hn]; exact ite_eq_right fun w => w.elim (fun w => w ((h0 ⟨_, rfl⟩).mpr h)) fun w => z (q.mpr w)) rfl rfl rfl rfl ⟨a', b'⟩
  | fr d h =>
    cases f : s.front with
    | none => exact absurd f (hf d rfl)
    | some k => exact .mk' (s.put C.me ({ s.th C.me with x := k }.looked d s.gen)) _ (by simp only [Stw.next, e, ite_eq_right hn, f]) rfl rfl rfl (by cases d <;> rfl) (by cases d <;> exact ⟨a, b⟩)
  | front h => exact .mk' { s.put C.me { s.th C.me with pc := .clear, x := if C.me = 0 then s.gen else (s.th C.me).x, snap := s.count } with front := some s.gen } _ (by simp only [Stw.next, e, ite_eq_right hn]) rfl rfl rfl rfl ⟨a', b'⟩
  | look h => exact .mk' (s.put C.me { s.th C.me with pc := .pSnap }) _ (by simp only [Stw.next, act, e, ite_eq_right hn]; exact ite_eq_right fun q => h (f0.mpr q)) rfl rfl rfl rfl ⟨a, b⟩
  | note => exact .mk' (s.put C.me { s.th C.me with pc := .pPub false, snap := s.count }) _ (by simp only [Stw.next, e, ite_eq_right hn]) rfl rfl rfl rfl ⟨a', b'⟩
  | clear h => exact .mk' { s.put C.me { s.th C.me with pc := .run } with flag := none } _ (by simp only [Stw.next, e, ite_eq_right hn]) rfl rfl rfl rfl ⟨a, b⟩

/-- **The code's steps are the model's**, of the version a3a12c59 with 16 threads: the model stays as it is, or it can take `next old` and then has the thread, the flag and the count as memory has them.
`h0`: only the first thread has region 0; it is asked where the thread looks whether the region is its own.  `hf`: region 0's frontier is not read when it is out of date (`Stw.lean` shows that this does not come up). -/
theorem next_ok (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) {c0 : Nat} {s : Stw.S} (h : C.At p g m) (he : ¬ C.Out p g m) (hs : (s.th C.me).pc = p) (r : C.Rel c0 g s m.mem) (h0 : (∃ e, p = .rCnt e) → (C.me = 0 ↔ C.rb = 0x10000040)) (hf : ∀ e, p = .rFr e → s.front ≠ none)
    (o : Own κ C.code C.base (m, l) y) :
    (∃ b, C.At p { g with b := b } y.1 ∧ C.Rel c0 { g with b := b } s y.1.mem) ∨
      ∃ s' p' g', Stw.next Stw.old 16 s C.me (act p) = some s' ∧ C.Mv g m.mem p p' g' ∧ (s'.th C.me).pc = p' ∧ (∀ j, j ≠ C.me → s'.th j = s.th j) ∧ C.At p' g' y.1 ∧ C.Rel c0 g' s' y.1.mem := by
  have d := did_own ok hκ h he o
  have k18 : read64 y.1.mem (C.w 18) = read64 m.mem (C.w 18) := d.kept.rd ok (by decide) (by unfold may; split <;> decide)
  rcases d.to with ⟨b, -, a, f⟩ | ⟨p', g', mv, a, f⟩
  · exact .inl ⟨b, a, f.trans r.flag, r.lt, k18.trans r.cnt, r.cntB, r.snap, r.snapB⟩
  · obtain ⟨s', h1, h2, h3, h4, h5, h6, h7⟩ := nx ok.me hs r h0 hf mv
    refine .inr ⟨s', p', g', h1, mv, h2, h3, a, ?_, fun k hk => ?_, by rw [h5]; exact k18.trans r.cnt, by rw [h5]; exact r.cntB, h6, h7⟩
    · rw [f, h4]; split
      · rfl
      · exact r.flag
    · rw [h4] at hk; split at hk
      · cases hk
      · exact r.lt k hk

/-! ## Where the code lies, and examples -/

/-- The words of each piece, where they should be, are all that is asked of the code. -/
theorem lies_at {ws : List UInt32} {T : List I} {k : Nat} (hd : decH ws = T) (top : C.P + 4 * (k + T.length) < 2 ^ 64) (h : ∀ j, j < ws.length → fetch C.code C.base (C.P + 4 * (k + j)) = ws[j]?) : Lies C.code C.base C.P (List.replicate k (.brr 0) ++ T) := by
  refine ⟨by rw [List.length_append, List.length_replicate]; exact top, fun j i hi hn => ?_⟩
  by_cases hj : j < k
  · rw [List.getElem?_append_left (by rw [List.length_replicate]; exact hj)] at hi
    exact absurd (List.eq_of_mem_replicate (List.mem_of_getElem? hi)) hn
  · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate, ← hd, decH, List.getElem?_map] at hi
    cases w : ws[j - k]? with
    | none => rw [w] at hi; cases hi
    | some w' =>
      have e := h (j - k) (List.getElem?_eq_some_iff.mp w).1
      rw [show k + (j - k) = j by omega, w] at e
      rw [w] at hi; rw [e]
      have hi : (decode w'.toNat).getD (.brr 0) = i := Option.some.inj hi
      show decode w'.toNat = some i
      cases d : decode w'.toNat with
      | none => rw [d] at hi; exact absurd hi.symm hn
      | some _ => rw [d] at hi; exact congrArg some hi
/-- The words of piece `u`, and the number of the first one. -/
def wds : Nat → List UInt32 | 0 => safeInT | 1 => safeOutT | 2 => givW | _ => cmW
def be : Nat → Nat | 0 => 0 | 1 => 100 | 2 => 310 | _ => 648
theorem lies_of (hu : C.u < 4) (top : C.P + 2864 < 2 ^ 64) (h : ∀ j, j < (wds C.u).length → fetch C.code C.base (C.P + 4 * (be C.u + j)) = (wds C.u)[j]?) :
    Lies C.code C.base C.P (tabs C.u) ∧ ∀ j ∈ [81, 155, 186, 343], knd j = C.u → fetch C.code C.base (C.P + 4 * j) = some wSvc := by
  have u3 : C.u = 0 ∨ C.u = 1 ∨ C.u = 2 ∨ C.u = 3 := by omega
  have l0 : sfiH.length = 85 ∧ sfoH.length = 202 ∧ givH.length = 37 ∧ cmH.length = 68 := by decide +kernel
  have s : ∀ j ∈ [81, 155, 186, 343], be (knd j) + (j - be (knd j)) = j ∧ j - be (knd j) < (wds (knd j)).length ∧ (wds (knd j))[j - be (knd j)]? = some wSvc := by decide +kernel
  refine ⟨?_, fun j hj e => ?_⟩
  · rcases u3 with u | u | u | u <;> rw [u] at h ⊢
    · exact lies_at (k := 0) (T := sfiH) sfi_dec (by have := l0.1; omega) h
    · exact lies_at sfo_dec (by have := l0.2.1; omega) h
    · exact lies_at giv_dec (by have := l0.2.2.1; omega) h
    · exact lies_at cm_dec (by have := l0.2.2.2; omega) h
  · rw [← e] at h
    obtain ⟨a, b, c⟩ := s j hj
    have := h _ b
    rwa [a, c] at this
end

/-- The first thread, of 16: each piece alone, at 0x100000. -/
def exC (u : Nat) : Sf := ⟨u, List.replicate (be u) 0 ++ wds u, 0x100000, 0x100000, (0, fun _ => ⟨0, 0⟩), 0x50000000, 0x10000040, 0x30000000, 0x70000000, 0, fun i => UInt64.ofNat i⟩
/-- Region 0 has been collected twice since the thread noted the count. -/
def exM (s : UInt64) : Nat → UInt8 :=
  [(8, 0x50000000), (9, 0x30000000), (10, 0), (11, 0x10000040), (12, 1), (13, 1), (14, 6), (16, 0x50013000), (18, 10), (20, 2), (25, s)].foldl (fun M p => write64 M ((exC 0).w p.1) p.2) fun _ => 0
def exA (u : Nat) (s : UInt64) : A64proof.A := { pc := UInt64.ofNat (0x100000 + 4 * be u), reg := fun i => UInt64.ofNat i, sp := 0x70000000, n := false, z := false, c := false, v := false, mem := exM s, tp := 0, q := fun _ => ⟨0, 0⟩ }
def exG : Gh := ⟨6, 24, 25⟩
theorem ex_ok : ∀ u, u < 3 → (exC u).Ok := fun u hu => by
  have h : ∀ u, u < 3 → ∀ j, j < (wds u).length → fetch (exC u).code (exC u).base ((exC u).P + 4 * (be u + j)) = (wds u)[j]? := by decide +kernel
  obtain ⟨a, b⟩ := lies_of (C := exC u) (by show u < 4; omega) (by show 0x100000 + 2864 < 2 ^ 64; decide) (h u hu)
  have w : ∀ i, (exC u).w i = (exC 0).w i := fun i => rfl
  exact ⟨a, b, by show 0 < 16; decide, fun i hi => by rw [w]; revert i; decide +kernel, fun i hi j hj hn => by rw [w, w]; revert i j; unfold Ap; decide +kernel, by show (0x10000040 : UInt64) ≠ 0; decide, by show (0x50000000 : UInt64) ≠ 0; decide⟩
theorem ex_fix (u : Nat) (s : UInt64) (h : s = 2 ∨ s = 3) : (exC u).Fix (exM s) := by
  have q : (exC 0).Fix (exM s) := by rcases h with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact ⟨q.tab, q.tls, q.num, q.blk, q.gate, q.arm⟩
/-- **What is asked can be had**, for each of the three. -/
theorem ex_enter : (exC 0).At .sSnap exG (exA 0 3) := enter (ex_ok 0 (by decide)) rfl (ex_fix 0 3 (.inr rfl)) ⟨rfl, rfl, rfl, fun _ _ => rfl, ⟨rfl, rfl⟩, by decide +kernel⟩
theorem ex_leave : (exC 1).At .l3 exG (exA 1 2) := leave (ex_ok 1 (by decide)) rfl (ex_fix 1 2 (.inl rfl)) ⟨rfl, rfl, rfl, fun _ _ => rfl, ⟨rfl, rfl⟩, by decide +kernel⟩ (by decide +kernel)
theorem ex_give : (exC 2).At .front exG (exA 2 3) := give (ex_ok 2 (by decide)) rfl ⟨rfl, rfl, rfl, fun _ _ => rfl, ⟨rfl, rfl⟩, by decide +kernel⟩ (by decide +kernel) rfl
/-- The model's state to it: thread 0 has the flag and is at `p`; the count was 3 when the model's was 0. -/
def exS (p : Stw.Pc) : Stw.S := ⟨some 0, 2, some 0, 0, false, fun i => ⟨if i = 0 then p else .out, 0, 0, 0, false⟩⟩
theorem ex_rel (p : Stw.Pc) (u : Nat) (s : UInt64) (h : s = 2 ∨ s = 3) : ((exS p).th (exC u).me).pc = p ∧ (exC u).Rel 3 exG (exS p) (exA u s).mem :=
  ⟨rfl, by show read64 (exM s) ((exC 0).w 20) = 2; rcases h with rfl | rfl <;> decide +kernel, fun k hk => by cases hk; decide, by show read64 (exM s) ((exC 0).w 18) = 10; rcases h with rfl | rfl <;> decide +kernel, by show 2 * (3 + 2) < 2 ^ 64; decide, rfl, by show 2 * (3 + 0) < 2 ^ 64; decide⟩
end Sf
end Gcr
end A64proof
