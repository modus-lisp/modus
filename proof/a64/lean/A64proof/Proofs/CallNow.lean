import A64proof.Proofs.AmidOk
import A64proof.Proofs.WayIn
import A64proof.Proofs.Solo

/-!
# The call as if it were made now

`Amid.ready` begins a collection with memory as a call of the collector would have left it, had nobody else been about.  A thread comes there otherwise: between its call and the collection others have run, or have collected themselves and moved what the thread's frame points to.

* `callNow`: a call as if it were made now: the registers are what the frame has now, memory is what it is now, but that nobody has the flag and nobody collects.
* `now_mem`: from that call, with nobody else about, memory would be as it is; for that the words that the way to the flag has written must still be there (`Since`), and the flag must be the thread's.
* `All.since`, `since_oth`: its own word stays, while it takes the flag and waits.
* `All.steady`: no step of the handshake's changes the count.  `All.lone`: when it has waited for all nobody else runs, so nobody else has counted itself, and the count is 1.  `Rcx.Since.of`: so all that `Since` says is so.
* `Amid.now`: so the collection begins.  Memory as the call finds it may differ from what is there in what others may write (`All.now`).
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- Memory before the flag was taken and the count went up. -/
def callM (W : Nat → UInt8) : Nat → UInt8 := write64 (write64 W 0x10000FC8 0) 0x10000EE0 0
/-- Where register number `i` of `frO` is in the frame. -/
def frA (sp : UInt64) (i : Nat) : UInt64 := sp + UInt64.ofNat (if i < 18 then 64 + 8 * i else 72 + 8 * i)
/-- **The call as if it were made now** at `a`, by the thread that has the frame at `sp`.  `K0`: the registers that are not in the frame. -/
def callNow (a sp : UInt64) (K0 : Nat → UInt64) (m : A64proof.A) : A64proof.A :=
  { m with pc := a, sp := sp + 304, mem := callM m.mem, reg := fun r => match frO.findIdx? (· == r) with | some i => read64 m.mem (frA sp i) | none => K0 r }

/-- What the way to the flag has written, and is still there. -/
structure Rcx.Since (C : Rcx) (t : UInt64) (W : Nat → UInt8) : Prop where
  me : read64 W (C.ea 29) = 1
  cnt : read64 W 0x10000EE0 = 1
  tm : read64 W 0x1000FF00 = t <<< (1 : Nat).toUInt64

section
variable {C : Rcx} {a sp t ac : UInt64} {K0 : Nat → UInt64} {m mv : A64proof.A} {N W : Nat → UInt8}

theorem callNow_fr {i : Nat} (hi : i < 28) : (callNow a sp K0 m).rs (frO.getD i 0) = read64 m.mem (frA sp i) := by
  have : ∀ i, i < 28 → frO.getD i 0 ≠ 31 ∧ frO.findIdx? (· == frO.getD i 0) = some i := by decide
  unfold A64proof.A.rs callNow
  rw [ite_eq_right (this i hi).1]; dsimp only; rw [(this i hi).2]
theorem callNow_k {i : Nat} (hi : frO.contains i = false) : (callNow a sp K0 m).reg i = K0 i := by
  have : frO.findIdx? (· == i) = none := by
    rw [List.findIdx?_eq_none_iff]; intro x hx
    refine Bool.eq_false_iff.mpr fun q => ?_
    rw [beq_iff_eq.mp q] at hx; rw [List.contains_iff_mem.mpr hx] at hi; cases hi
  show (match frO.findIdx? (· == i) with | some i => _ | none => K0 i) = _
  rw [this]

/-- **From that call memory would be as it is now**, but for one word, which others may write. -/
theorem now_mem {D : Nat → Prop} (Q : Stops C mv t ac N) (hmem : mv.mem = callM W) (hreg : ∀ i, i < 28 → mv.rs (frO.getD i 0) = read64 W (C.ea i)) (S : C.Since t W)
    (h0 : read64 W (C.sa ac 0) = C.da + 0x13000) (h1 : read64 W (C.sa ac 1) = C.tok) (h2 : read64 W (C.sa ac 2) = C.tok) (h3 : read64 W (C.sa ac 3) = 1) (h4 : read64 W (C.sa ac 4) = 16)
    (h5 : ∀ y, Bw (C.sa ac 5) y → D y) : ∀ y, ¬ D y → W y = write64 (C.sK ac N 16) (C.sa ac 5) 0 y := by
  intro y hy
  have ln := fun {i} (hi : i < 8) => Q.ln i (by omega)
  have ap := fun {i j} (hi : i < 8) (hj : j < 8) (n : i ≠ j) => Q.ap i (by omega) j hj n
  have out : ∀ {M : Nat → UInt8} {j : Nat} {v : UInt64}, j < 8 → ¬ Bw (C.sa ac j) y → write64 M (C.sa ac j) v y = M y := fun hj n => wr_out (ln hj) n
  have hit : ∀ {M : Nat → UInt8} {j : Nat} {v : UInt64}, j < 8 → Bw (C.sa ac j) y → read64 W (C.sa ac j) = v → W y = write64 M (C.sa ac j) v y := fun hj b e =>
    word_eq (ln hj) (e.trans (read64_write64 _ _ _).symm) b
  have no : ∀ {i j : Nat}, i < 8 → j < 8 → i ≠ j → Bw (C.sa ac i) y → ¬ Bw (C.sa ac j) y := fun hi hj n b => (ap hi hj n).not b
  have n5 : ¬ Bw (C.sa ac 5) y := fun b => hy (h5 y b)
  rw [out (by decide) n5]
  unfold Rcx.sK Rcx.sB Rcx.sA
  by_cases b4 : Bw (C.sa ac 4) y
  · exact hit (by decide) b4 h4
  rw [out (by decide) b4]
  by_cases b3 : Bw (C.sa ac 3) y
  · exact hit (by decide) b3 h3
  rw [out (by decide) b3]
  by_cases b2 : Bw (C.sa ac 2) y
  · exact hit (by decide) b2 h2
  rw [out (by decide) b2]
  by_cases b1 : Bw (C.sa ac 1) y
  · exact hit (by decide) b1 h1
  rw [out (by decide) b1]
  by_cases b0 : Bw (C.sa ac 0) y
  · exact hit (by decide) b0 h0
  rw [out (by decide) b0]
  -- none of the words that taking the flag writes
  have hl := Q.loc
  have l30 : (0x10000EE0 : UInt64).toNat + 8 ≤ 2 ^ 64 := by decide
  have l2 : (0x10000FC8 : UInt64).toNat + 8 ≤ 2 ^ 64 := by decide
  by_cases e : ∃ i, i < 40 ∧ Bw (C.ea i) y
  · obtain ⟨i, hi, b⟩ := e
    refine word_eq (hl.tp i (by omega)) (.trans ?_ (Q.em.v i (by omega)).symm) b
    unfold Rcx.ev
    by_cases c : i < 28
    · rw [ite_eq_left c]; exact (hreg i c).symm
    rw [ite_eq_right c]
    by_cases c28 : i = 28
    · subst c28; exact absurd b b3
    rw [ite_eq_right c28]
    by_cases c29 : i = 29
    · subst c29; exact S.me
    rw [ite_eq_right c29]
    by_cases c30 : i = 30
    · subst c30; exact S.cnt
    rw [ite_eq_right c30]
    by_cases c31 : i = 31
    · subst c31; exact S.tm
    rw [ite_eq_right c31, hmem]
    unfold callM
    rw [rd_apart l30 (hl.tp i (by omega)) (hl.apn (i := i) (j := 30) (by omega) (by decide) c30)]
    exact (rd_apart l2 (hl.tp i (by omega)) (Q.ea i (by omega) (by omega) 2 (by decide))).symm
  · have e' : ∀ i, i < 40 → ¬ Bw (C.ea i) y := fun i hi b => e ⟨i, hi, b⟩
    rw [Q.em.fr y e', hmem]
    unfold callM
    rw [wr_out l30 (e' 30 (by decide)), wr_out l2 b2]

/-- The word at `x` is none of the two that `callM` writes. -/
theorem callM_rd {x : UInt64} (l : x.toNat + 8 ≤ 2 ^ 64) (h1 : Ap x 0x10000FC8) (h2 : Ap x 0x10000EE0) : read64 (callM W) x = read64 W x := by
  unfold callM
  rw [rd_apart (by decide) l h2, rd_apart (by decide) l h1]

/-! ## The words stay -/

/-- They are none of the words that the thread writes on its way, and none of the others' to write: that it collects, and where the frame has x30 and x28. -/
def Rcx.sw_ (C : Rcx) : Nat → UInt64 | 0 => C.ea 29 | 1 => C.ea 26 | _ => C.ea 27
/-- **The rest is how things stand among all threads**: the count is the sum of their marks, and of them only this thread's is 1. -/
theorem Rcx.Since.of {W : Nat → UInt8} {μ : Nat → UInt64} (h : read64 W (C.ea 29) = 1) (T : Tally μ W) (c : read64 W 0x10000EE0 = 1) : ∃ t, C.Since t W := T.t.imp fun _ e => ⟨h, c, e⟩
end

section
variable {L : Wl} {i j c0 : Nat} {T : Tk} {F : Sf} {s : Stw.S} {w w' : Ws} {R : Nat → Rl} {κ : Nat → Ans} {C : Rcx} {t : UInt64}

/-- **Its own steps leave them.** -/
theorem All.since (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (hi : i < 16) (hr : R i = .tk T) (np : (s.th i).pc ≠ .scan 0) (o : w.Own κ L i w')
    (ln : ∀ n, n < 3 → (C.sw_ n).toNat + 8 ≤ 2 ^ 64) (ap : ∀ n, n < 3 → ∀ k, k < 40 → Ap (C.sw_ n) (T.w k)) : ∀ n, n < 3 → read64 w'.mem (C.sw_ n) = read64 w.mem (C.sw_ n) := by
  obtain ⟨y, o, rfl⟩ := o
  have q := A.is i hi; rw [hr] at q
  obtain ⟨k, f, q⟩ := q
  rw [← f.code, ← f.base] at o
  have K := (Tk.did_own k hκ q np o).kept
  exact fun n hn => rd_bytes (ln n hn) fun y hy => K y fun k hk b => (ap n hn k (Tk.may_wr f.me hi hk).1).not hy b
/-- And others' steps do, that write only in `D`. -/
theorem since_oth {D : Nat → Prop} {W W' : Nat → UInt8} (h : ∀ y, ¬ D y → W' y = W y) (ln : ∀ n, n < 3 → (C.sw_ n).toNat + 8 ≤ 2 ^ 64) (nd : ∀ n, n < 3 → ∀ y, Bw (C.sw_ n) y → ¬ D y) :
    ∀ n, n < 3 → read64 W' (C.sw_ n) = read64 W (C.sw_ n) := fun n hn => rd_bytes (ln n hn) fun y hy => h y (nd n hn y hy)

/-- **The handshake's steps leave the count and the time alone**, whoever makes them, if those are none of its words. -/
theorem All.steady (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (hj : j < 16) (nf : ¬ (R j).Fin (s.th j).pc (w.m j)) (o : w.Own κ L j w') (h : ∀ a, a.ok → ∀ y, L.has a y → ¬ Shd y) {μ : UInt64} : Cnt μ w.mem μ w'.mem :=
  .same fun y hy => A.only ok hκ hj nf o fun a ha _ q => h a ha y q hy
/-- **Nobody else has counted itself** when thread `i` has waited for all, if only a thread that runs can have done so. -/
theorem All.lone {μ : Nat → UInt64} (I : Stw.Inv 16 true s) (hi : i < 16) (h : (s.th i).pc = .scan 0) (T : Tally μ w.mem) (h1 : μ i = 1) (h0 : ∀ j, j < 16 → j ≠ i → (s.th j).pc ≠ .run → μ j = 0) : read64 w.mem 0x10000EE0 = 1 :=
  T.one hi h1 fun j hj n => h0 j hj n fun e => by
    have fl : s.flag = some i := (I.hold i).1 (by rw [h]; rfl)
    have := (I.own j).past (by
      have e : s.ph = .scan 0 := by unfold Stw.S.ph; rw [fl]; exact h
      unfold Stw.S.q; rw [e, fl]; simp [Stw.Pc.passed, Ne.symm n])
    rw [e] at this; cases this

/-- **When it has waited for all, memory is as that call would have left it.**  The call finds `M0`, which is what is there, but for what others may write. -/
theorem All.now {D : Nat → Prop} {mv : A64proof.A} {ac : UInt64} {N M0 : Nat → UInt8} (e0 : ∀ y, ¬ D y → M0 y = w.mem y) (A : All L c0 s w R) (I : Stw.Inv 16 true s) (hi : i < 16) (hr : R i = .tk T) (h : (s.th i).pc = .scan 0)
    (J : C.Jn T F) (Q : Stops C mv t ac N) (hmem : mv.mem = callM M0) (hreg : ∀ i, i < 28 → mv.rs (frO.getD i 0) = read64 M0 (C.ea i)) (S : C.Since t w.mem) (h5 : ∀ y, Bw (C.sa ac 5) y → D y)
    (oe : ∀ k, k < 52 → ∀ j : Nat, j < 8 → ¬ D (C.ea k + j.toUInt64).toNat) (os : ∀ k, k < 31 → k ≠ 5 → ∀ j : Nat, j < 8 → ¬ D (C.sa ac k + j.toUInt64).toNat) :
    ∀ y, ¬ D y → w.mem y = write64 (C.sK ac N 16) (C.sa ac 5) 0 y := by
  have ree : ∀ k, k < 52 → read64 M0 (C.ea k) = read64 w.mem (C.ea k) := fun k hk => read64_agree fun j hj => e0 _ (oe k hk j hj)
  have res : ∀ k, k < 31 → k ≠ 5 → read64 M0 (C.sa ac k) = read64 w.mem (C.sa ac k) := fun k hk n => read64_agree fun j hj => e0 _ (os k hk n j hj)
  have S : C.Since t M0 := ⟨(ree 29 (by decide)).trans S.me, (ree 30 (by decide)).trans S.cnt, (ree 31 (by decide)).trans S.tm⟩
  have q := A.is i hi; rw [hr, h] at q
  obtain ⟨k, o, q⟩ := q
  have t : ∃ j, T.To 427 j (w.m i) ∧ T.Fix w.mem := by
    rcases q with ⟨c, j, e, t, -, f, -⟩ | q
    · refine ⟨j, ?_, f⟩
      unfold Tk.pl at e; split at e <;> first | (cases e; done) | exact t
    · have := q.places; simp at this
  obtain ⟨j, ⟨n, m', q, f⟩, fx⟩ := t
  have em : m'.mem = w.mem := q.mem fun _ _ h => by cases h
  have f0 := f m'.mem; rw [_root_.A64proof.A.lay_self] at f0
  obtain ⟨-, -, -, -, ⟨r0, r1⟩, r2, r3, -, -⟩ := f0
  rw [em] at r0 r1 r2 r3
  -- the two speak of the same table and CPU
  have rd : ∀ {x : UInt64}, read64 M0 x = read64 w.mem x → x.toNat + 8 ≤ 2 ^ 64 → Ap x 0x10000FC8 → Ap x 0x10000EE0 → read64 mv.mem x = read64 w.mem x := fun e l a b => by rw [hmem]; exact (callM_rd l a b).trans e
  obtain ⟨tr, da⟩ : C.Thr mv.mem ∧ read64 mv.mem 0x10000DA8 = C.da := by
    rcases Q.who with ⟨-, z⟩ | ⟨a, b, -⟩
    · exact absurd z Q.tab
    · exact ⟨a, b⟩
  have da : T.da = C.da := (fx.tab.symm.trans (rd (x := 0x10000DA8) (ree 40 (by decide)) (by decide) (by unfold Ap; decide) (by unfold Ap; decide)).symm).trans da
  have x : ∀ j, j < 2 → read64 mv.mem (C.sa ac (8 + j)) = read64 w.mem (C.sa ac (8 + j)) := fun j hj => rd (res _ (by omega) (by omega)) (Q.ln _ (by omega)) (Q.ap _ (by omega) 2 (by decide) (by omega)) (Q.ae _ (by omega) (by omega) 30 (by decide))
  have cb : T.cb = C.cb := by
    refine (fx.tls.symm.trans ?_).trans tr.v0
    rw [show T.w 11 = C.sa ac 8 by show 0x1000FFE8 + T.z.1 = 0x1000FFE8 + C.z.1; rw [J.z]]; exact (x 0 (by decide)).symm
  have cpu : T.cpu = C.cpu := by
    refine (fx.num.symm.trans ?_).trans tr.v1
    rw [show T.w 12 = C.sa ac 9 by show T.cb + 16 = C.cb + 16; rw [cb]]; exact (x 1 (by decide)).symm
  have tok : T.tok = C.tok := by
    show UInt64.ofNat (2 * T.me + 2) = C.cpu + 2; rw [← cpu, UInt64.ofNat_add]; rfl
  have fl := (A.begins I hi hr h).2.1
  refine fun y hy => (e0 y hy).symm.trans (now_mem Q hmem hreg S ((res 0 (by decide) (by decide)).trans ?_) ((res 1 (by decide) (by decide)).trans ?_) ((res 2 (by decide) (by decide)).trans ?_) ((res 3 (by decide) (by decide)).trans ?_) ((res 4 (by decide) (by decide)).trans ?_) h5 y hy)
  · rw [← da]; rw [show C.sa ac 0 = T.w 0 from J.sp.symm]; exact r0
  · rw [← tok]; rw [show C.sa ac 1 = T.w 1 from (congrArg (· + (8 : UInt64)) J.sp).symm]; exact r1
  · rw [← tok]; refine A.flag.trans ?_; rw [fl, ← o.me]; rfl
  · rw [show C.sa ac 3 = T.w 2 from (congrArg (· + (16 : UInt64)) J.sp).symm]; exact r2
  · rw [show C.sa ac 4 = T.w 3 from (congrArg (· + (24 : UInt64)) J.sp).symm]; exact r3
end

section
variable {L : Wl} {i c0 : Nat} {T : Tk} {F : Sf} {s : Stw.S} {w : Ws} {R : Nat → Rl} {κ : Nat → Ans}
variable {E : Env} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {a t : UInt64} {code : List UInt32} {base : Nat}

/-- **It is a call of the collector**, `AtGc`, if the frame has the return address and the collector's own where the entry has put them. -/
theorem callNow_at {sp : UInt64} {K0 : Nat → UInt64} {m : A64proof.A} (r28 : read64 m.mem (frA sp 27) = a) (r18 : K0 18 = 0x10000000) (low : E.lo ≤ (sp + 304).toNat) (top : (sp + 304).toNat ≤ E.hi)
    (cfg : ∀ x : UInt64, Cfg x → callM m.mem x.toNat = E.g x.toNat) (al : (sp + 304).toNat % 8 = 0) (r30 : ∃ b, (read64 m.mem (frA sp 26)).toNat = base + 4 * b) (r25 : K0 25 ≠ 0) :
    AtGc E base a (callM m.mem) (K0 24) m.tp (callNow a sp K0 m) where
  pc := rfl
  r28 := r28
  r18 := (callNow_k (by decide)).trans r18
  low := low
  top := top
  r24 := callNow_k (by decide)
  heap _ _ := rfl
  cfg := cfg
  al := al
  tp := rfl
  r30 := r30
  r25 := by rw [callNow_k (by decide)]; exact r25

variable (E G PL AL t) in
/-- The collection of the call as if it were made now. -/
def nowC (T : Tk) (code : List UInt32) (base : Nat) (a : UInt64) (m : A64proof.A) : Rcx := rcxS E G PL AL (callNow a T.sp T.K0 m) (callM m.mem) code base a t

/-- **The collection begins, of what is in memory now.**  The thread has the flag and has waited for all; it is asked of memory what a program must have brought about when it calls the collector (`ReadyS`), with nobody having the flag. -/
theorem Amid.now (D U : Nat → Prop) (hc : CollAtS code base a) (h : AtGc E base a (callM w.mem) (T.K0 24) (w.m i).tp (callNow a T.sp T.K0 (w.m i))) (r : ReadyS E G PL AL (callM w.mem) (T.K0 24) (w.m i).tp)
    (ft : (nowC E G PL AL t T code base a (w.m i)).Fits) (aw : (nowC E G PL AL t T code base a (w.m i)).Aw D U PL AL) (oe : @Rcx.Oe ⟨D, U, True⟩ (nowC E G PL AL t T code base a (w.m i)))
    (os : ∀ k, k < 31 → k ≠ 5 → ∀ j : Nat, j < 8 → ¬ D ((nowC E G PL AL t T code base a (w.m i)).sa (acW (callM w.mem) (w.m i).tp) k + j.toUInt64).toNat)
    (o5 : ∀ y, Bw ((nowC E G PL AL t T code base a (w.m i)).sa (acW (callM w.mem) (w.m i).tp) 5) y → D y)
    (oF : @Ow ⟨D, U, True⟩ ((nowC E G PL AL t T code base a (w.m i)).fa (acW (callM w.mem) (w.m i).tp)) 51) (u : @Rcx.Um ⟨D, U, True⟩ (nowC E G PL AL t T code base a (w.m i)) (acW (callM w.mem) (w.m i).tp))
    (A : All L c0 s w R) (I : Stw.Inv 16 true s) (hi : i < 16) (hr : R i = .tk T) (hp : (s.th i).pc = .scan 0) (hD : ∀ y, D y → T.D y)
    (fl : ∀ y, Bw (L.ad (.sh 0)) y → U y) (st : ∀ y, Bw (L.ad (.st i)) y → U y) (rest : ∀ j, j < 16 → j ≠ i → AtRest L D U j (R j) (s.th j).pc)
    (J : (nowC E G PL AL t T code base a (w.m i)).Jn T F) (S : (nowC E G PL AL t T code base a (w.m i)).Since t w.mem) :
    ∃ b, Amid L c0 κ D U (@Rcx.AtEnd ⟨D, U, True⟩ ((nowC E G PL AL t T code base a (w.m i)).am D) (acW (callM w.mem) (w.m i).tp) (w.lg i)) b i s w (upt R i .co) := by
  have Q := stops_of h r (code := code) (t := t)
  refine Amid.ready D U hc h r ft aw oe os oF u A I hi hr hp hD fl st rest J ?_
  refine All.now (fun _ _ => rfl) A I hi hr hp J Q rfl (fun k hk => ?_) S o5 (@Rcx.Oe.w ⟨D, U, True⟩ _ oe) os
  rw [callNow_fr hk]
  show read64 w.mem _ = read64 w.mem _
  congr 1
  refine Eq.trans ?_ (ea_fr hk).symm
  rw [show UInt64.ofNat (rcxS E G PL AL (callNow a T.sp T.K0 (w.m i)) (callM (w.m i).mem) code base a t).sp = T.sp from J.sp.symm]; rfl
end
end A64proof.Gcr
