import Mvmproof.Proofs.WayAll

/-!
# A thread that goes in and out of safe regions

Another thread (`j`) runs when the first calls the collector.  `Io.om` is what it does, and what `call_ret` is told of it: while it says RUNNING it writes anything on its stack, and the bytes `W`, which are its own in the heap; it goes into a safe region with the trap's code, and says SAFE at the end of that;
there it writes on its stack below the SP that it has published; it comes out with the other trap's, which waits as long as the flag is taken; and so on, as often as it likes.
How deep its stack is when it goes in, where its region's frontier is, and what it has in its frames and in the heap may be different each time.  `Q sp fr M` says what is asked of that: if its frames end at `sp` and its frontier is `fr`, `M` is so; it is about the stack from `sp` up and the bytes `W` only (`Own.q`).

`Io.Inv` is so all the way from the call until the others have stopped (`inv_fro`), and so `rest`: **when the first thread has waited, this one has published an SP and a frontier, and the count, and memory is as `Q` says of these**, whether it was in a safe region at the call or not.
-/
namespace Mvmproof.Thr.Io
open Mvmproof
variable [Gca] [Hosted] {κ : Nat → Ans} {L : Wl} {j c0 n : Nat} {sp fr : UInt64} {x y : Cf} {C : Sf} {p : Stw.Pc} {z t : Nat} {s : Stw.S} {W : Nat → Prop} {Q : UInt64 → UInt64 → (Nat → UInt8) → Prop} {M M' : Nat → UInt8}

/-- The words that it writes. -/
def ws (j : Nat) : List Lc := [.st j, .mi j 0, .mi j 1, .fr j, .sh 1, .sh 2, .sh 5, .sh 6]
/-- These, and its stack up to `t`. -/
def U (L : Wl) (j t : Nat) (z : Nat) : Prop := (∃ a ∈ ws j, L.has a z) ∨ L.lo j ≤ z ∧ z < t
theorem U.sub (hj : j < L.n) (n : j ≠ 0) (ht : t ≤ L.hi j) (h : U L j t z) : L.wrA W z := by
  rcases h with ⟨a, ha, h⟩ | h
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr (.inr ⟨j, hj, n, .inl h⟩)
    · exact .inr (.inr ⟨j, hj, n, .inr (.inl ⟨0, by decide, h⟩)⟩)
    · exact .inr (.inr ⟨j, hj, n, .inr (.inl ⟨1, by decide, h⟩)⟩)
    · exact .inr (.inr ⟨j, hj, n, .inr (.inr (.inl h))⟩)
    · exact .inr (.inl ⟨1, by decide, h⟩)
    · exact .inr (.inl ⟨2, by decide, h⟩)
    · exact .inr (.inl ⟨5, by decide, h⟩)
    · exact .inr (.inl ⟨6, by decide, h⟩)
  · exact .inr (.inr ⟨j, hj, n, .inr (.inr (.inr ⟨h.1, by omega⟩))⟩)

/-- What it does next. -/
inductive St (κ : Nat → Ans) (L : Wl) (j : Nat) (W : Nat → Prop) (Q : UInt64 → UInt64 → (Nat → UInt8) → Prop) (x : Cf) : Cf → Prop
  /-- its program, RUNNING, writes on its stack and in the heap -/
  | run {m : X} {l : List KEv} : x.R j = .prog → read64 x.w.mem (L.ad (.st j)) = 3 → (∀ z, ¬ (W z ∨ L.has (.sk j) z) → m.mem z = x.w.mem z) → St κ L j W Q x ⟨x.w.put j m l, x.R⟩
  /-- in a safe region, below its SP -/
  | safe {m : X} {l : List KEv} : x.R j = .prog → read64 x.w.mem (L.ad (.st j)) = 2 → (∀ z, ¬ (L.has (.sk j) z ∧ z < (read64 x.w.mem (L.ad (.mi j 1))).toNat) → m.mem z = x.w.mem z) → St κ L j W Q x ⟨x.w.put j m l, x.R⟩
  | enter {C : Sf} {sp fr : UInt64} : x.R j = .prog → read64 x.w.mem (L.ad (.st j)) = 3 → C.Ok → C.Of L j → C.lv = false → C.Start (x.w.m j) → C.R0 5 = sp + 8 → C.R0 12 = fr → Q sp fr x.w.mem → St κ L j W Q x ⟨x.w, upt x.R j (.sf C)⟩
  | leave {C : Sf} : x.R j = .prog → read64 x.w.mem (L.ad (.st j)) = 2 → C.Ok → C.Of L j → C.lv = true → C.Start (x.w.m j) → (C.R0 4).toNat ≤ (read64 x.w.mem (L.ad (.mi j 1))).toNat → St κ L j W Q x ⟨x.w, upt x.R j (.sf C)⟩
  /-- a step in one of the traps -/
  | piece {C : Sf} {w' : Ws} : x.R j = .sf C → (x.w.m j).rip ≠ C.fin → x.w.Own κ L j w' → St κ L j W Q x ⟨w', x.R⟩
  /-- it is through -/
  | done {C : Sf} : x.R j = .sf C → (x.w.m j).rip = C.fin → St κ L j W Q x ⟨x.w, upt x.R j .prog⟩

omit [Hosted] [Gca] in
theorem may_ws : ∀ p, ((Sf.may p).all fun k => [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].contains k || [2, 3, 19, 22, 23, 24, 25, 26].contains k) = true := fun p => by cases p <;> rfl
/-- What it writes in a trap: on its stack below RSP, or its words. -/
theorem wrote' (f : C.Of L j) {k : Nat} (hk : k ∈ Sf.may p) (hz : Bw (C.w k) z) : (∃ a ∈ ws j, L.has a z) ∨ L.lo j ≤ z ∧ z < (C.R0 4).toNat := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (may_ws p) k hk) with h | h
  · exact .inr (Sf.under f (List.contains_iff_mem.mp h) hz)
  have h := List.contains_iff_mem.mp h
  have k27 : k < 27 := (by decide : ∀ k ∈ [2, 3, 19, 22, 23, 24, 25, 26], k < 27) k h
  refine .inl ⟨(Sf.kd k).at j, ?_, f.has (Sf.n27 C k27) hz⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Sf.kd, Kd.at, ws]
theorem wrote (f : C.Of L j) {k : Nat} (hk : k ∈ Sf.may p) (hz : Bw (C.w k) z) : U L j (L.hi j) z :=
  (wrote' f hk hz).imp_right fun h => ⟨h.1, by have := f.bp; have := f.hi; omega⟩

theorem isR (A : Sit L c0 s x.w R) (hR : R j = x.R j) (hj : j < L.n) : (x.R j).Is L j (s.th j).pc (x.w.m j) := hR ▸ A.all.is j hj

/-- **What is asked of `W` and `Q`.**  Its bytes in the heap are none of the handshake's words and on no stack; what is said of its frames and its heap is about these only. -/
structure Own (L : Wl) (j : Nat) (W : Nat → Prop) (Q : UInt64 → UInt64 → (Nat → UInt8) → Prop) : Prop where
  w : ∀ z, W z → ∀ a, a.ok L.n → ¬ L.has a z
  q : ∀ {sp fr M M'}, Q sp fr M → (∀ z, W z ∨ sp.toNat ≤ z ∧ L.has (.sk j) z → M' z = M z) → Q sp fr M'

/-- **What it is like**, for `call_ret`. -/
def om (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (hj : j < L.n) (n : j ≠ 0) (O : Own L j W Q) : Om κ L where
  St := St κ L j W Q
  W := W
  U z := U L j (L.hi j) z ∨ W z
  alt {x y} h := by
    have g : ∀ {m : X}, (∀ z, ¬ (W z ∨ L.has (.sk j) z) → m.mem z = x.w.mem z) → L.Prg j x.w.mem m.mem := fun h a ha k z hz =>
      h z fun u => u.elim (fun u => O.w z u a ha hz) fun u => k (ok.sep a (.sk j) ha hj z hz u)
    cases h with
    | run r st h => exact .prog hj n r st (g h) h
    | safe r st h => exact .safe hj n r st (g fun z hz => h z fun u => hz (.inr u.1)) h
    | enter r st k f lv h _ _ _ => exact .enter hj n r st k f lv h
    | leave r st k f lv h u => exact .leave hj n r st k f lv h u
    | piece r nf o => exact .piece hj n (by rw [r]; exact nf) o
    | @done C r h =>
      cases lv : C.lv
      · exact .slept hj n r lv h
      · exact .woke hj n r lv h
  sub h := h.elim (U.sub hj n (Nat.le_refl _)) .inl
  inc := .inr
  eff {c0 s x y r} A h z hz := by
    cases h with
    | run _ _ h => exact h z fun u => hz (u.symm.imp_left .inr)
    | safe _ _ h => exact h z fun u => hz (.inl (.inr u.1))
    | enter | leave | done => rfl
    | piece r' nf o =>
      have a := isR A (Cf.as_ne n) hj
      rw [r'] at a
      obtain ⟨k, f, a, -⟩ := a
      obtain ⟨y, l, o, rfl⟩ := o
      rw [← f.code, ← f.base] at o
      exact (Sf.did k hκ a nf o).kept z fun i hi hb => hz (.inl (wrote f hi hb))

/-! ## What is so all the way -/

/-- It has published. -/
def Pb (L : Wl) (j n : Nat) (sp fr : UInt64) (M : Nat → UInt8) : Prop := read64 M (L.ad (.mi j 1)) = sp ∧ read64 M (L.ad (.fr j)) = fr ∧ read64 M (L.ad (.mi j 0)) = UInt64.ofNat n
/-- It runs its program or is in a trap; as long as it says SAFE, and on the way out, what it has published is there, and its frames and its heap are as they were then. -/
structure Inv (L : Wl) (j n : Nat) (Q : UInt64 → UInt64 → (Nat → UInt8) → Prop) (y : Cf) : Prop where
  st : read64 y.w.mem (L.ad (.st j)) = 2 ∨ read64 y.w.mem (L.ad (.st j)) = 3
  pb : read64 y.w.mem (L.ad (.st j)) = 2 → ∃ sp fr, Pb L j n sp fr y.w.mem ∧ Q sp fr y.w.mem ∧ ∀ C, y.R j = .sf C → (C.R0 4).toNat ≤ sp.toNat
  at_ : y.R j = .prog ∨ ∃ C sp fr, y.R j = .sf C ∧ (C.R0 4).toNat ≤ sp.toNat ∧ Q sp fr y.w.mem ∧ if C.lv then Pb L j n sp fr y.w.mem else C.R0 5 = sp + 8 ∧ C.R0 12 = fr

omit [Hosted] [Gca] in
theorem pl_st : ∀ t, (Sf.pl t).st = 2 ∨ (Sf.pl t).st = 3
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 10 => by simp [Sf.pl, Stw.Pc.st]
theorem at_st (f : C.Of L j) {m : X} (h : C.At p m) : read64 m.mem (L.ad (.st j)) = UInt64.ofNat p.st ∧ (p.st = 2 ∨ p.st = 3) := by
  refine ⟨by rw [← f.w_st]; exact h.st, ?_⟩
  obtain ⟨k, _, rfl, _⟩ := h
  exact pl_st _
set_option maxRecDepth 100000 in
theorem out_tags : ((safeL true false).all fun k => decide (3 ≤ k.tag) && k.tag != 9) = true := by decide +kernel
/-- On the way out, if its region is not region 0, it writes none of what it has published. -/
theorem way_out {m : X} (h : C.At p m) (e : C.lv = true) (r : C.r0 = false) : ∀ i ∈ [3, 19, 26], i ∉ Sf.may p := by
  obtain ⟨k, hk, rfl, -⟩ := h
  rw [e, r] at hk
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp out_tags k hk)
  have a := of_decide_eq_true a
  have b := bne_iff_ne.mp b
  revert a b; generalize k.tag = t
  match t with
  | 0 | 1 | 2 => intro a; omega
  | 3 | 4 | 5 | 6 | 7 | 8 => intro _ _; decide
  | 9 => intro _ b; exact absurd rfl b
  | _ + 10 => intro _ _ i _ h; cases h

theorem Pb.keep (h : Pb L j n sp fr M) (k : ∀ a ∈ [Lc.mi j 0, .mi j 1, .fr j], ∀ z, L.has a z → M' z = M z) (ok : L.Ok) (hj : j < L.n) : Pb L j n sp fr M' :=
  ⟨(rd_bytes (ok.ln (.mi j 1) ⟨hj, by decide⟩) (k (.mi j 1) (by simp))).trans h.1, (rd_bytes (ok.ln (.fr j) hj) (k (.fr j) (by simp))).trans h.2.1, (rd_bytes (ok.ln (.mi j 0) ⟨hj, by decide⟩) (k (.mi j 0) (by simp))).trans h.2.2⟩

/-- **From one step to the next.** -/
theorem Inv.step (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (hj : j < L.n) (n0 : j ≠ 0) (O : Own L j W Q) (I : Inv L j (c0 + n) Q x) (M : Mid κ L W c0 n x) (h : Stp κ L (om ok hκ hj n0 O) x y) : Inv L j (c0 + n) Q y := by
  obtain ⟨⟨s, r, A, hr, cn⟩, K⟩ := M
  have o4 : ∀ a ∈ [Lc.st j, .mi j 0, .mi j 1, .fr j], a.ok L.n ∧ a.his = true ∧ a ≠ .sk j := fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> exact ⟨by first | exact hj | exact ⟨hj, by decide⟩, bne_iff_ne.mpr n0, nofun⟩
  -- what is written is none of its words
  have pk : ∀ {M : Nat → UInt8}, (∀ a ∈ [Lc.st j, .mi j 0, .mi j 1, .fr j], ∀ z, L.has a z → M z = x.w.mem z) → read64 M (L.ad (.st j)) = read64 x.w.mem (L.ad (.st j)) ∧ ∀ {sp fr}, Pb L j (c0 + n) sp fr x.w.mem → Pb L j (c0 + n) sp fr M := fun k =>
    ⟨rd_bytes (ok.ln (.st j) hj) (k (.st j) (by simp)), fun h => h.keep (fun a ha => k a (List.mem_cons_of_mem _ ha)) ok hj⟩
  have o3 : UInt64.ofNat 3 ≠ 2 := by decide
  cases h with
  | @me w' o =>
    have k := K _ o
    obtain ⟨e, g⟩ := pk fun a ha => k.1 a (o4 a ha).1 (o4 a ha).2.1
    have q : ∀ {sp fr}, Q sp fr x.w.mem → Q sp fr w'.mem := fun h => O.q h fun z hz => hz.elim (k.2 z) fun hz => k.1 (.sk j) hj (bne_iff_ne.mpr n0) z hz.2
    refine ⟨by rw [e]; exact I.st, fun h => let ⟨sp, fr, a, b, c⟩ := I.pb (e ▸ h); ⟨sp, fr, g a, q b, c⟩, I.at_.imp id fun ⟨C, sp, fr, a, b, c, d⟩ => ⟨C, sp, fr, a, b, q c, ?_⟩⟩
    cases lv : C.lv <;> rw [lv] at d
    · exact d
    · exact g d
  | alt h =>
    have q : St κ L j W Q x y := h
    clear h
    cases q with
    | @run m _ r st hm =>
      obtain ⟨e, -⟩ := pk fun a ha z hz => hm z fun u => u.elim (fun u => O.w z u a (o4 a ha).1 hz) fun u => (o4 a ha).2.2 (ok.sep a (.sk j) (o4 a ha).1 hj z hz u)
      have e : read64 m.mem (L.ad (.st j)) = 3 := e.trans st
      exact ⟨.inr e, fun h => absurd (e.symm.trans h) o3, .inl r⟩
    | @safe m _ r st hm =>
      obtain ⟨e, g⟩ := pk fun a ha z hz => hm z fun u => (o4 a ha).2.2 (ok.sep a (.sk j) (o4 a ha).1 hj z hz u.1)
      refine ⟨.inl (e.trans st), fun _ => ?_, .inl r⟩
      obtain ⟨sp, fr, a, b, -⟩ := I.pb st
      refine ⟨sp, fr, g a, O.q b fun z hz => hm z fun u => ?_, fun C h => by rw [show x.R j = .sf C from h] at r; cases r⟩
      rw [a.1] at u
      exact hz.elim (fun hz => O.w z hz (.sk j) hj u.1) fun hz => by omega
    | @enter C sp fr _ st k f lv _ h5 h12 hq =>
      refine ⟨I.st, fun h => absurd (st.symm.trans h) o3, .inr ⟨C, sp, fr, upt_at _ _ _, ?_, hq, by rw [lv]; exact ⟨h5, h12⟩⟩⟩
      have := f.bp; have := UInt64.toNat_add sp 8; have e8 : (8 : UInt64).toNat = 8 := rfl
      rw [h5] at *; have := sp.toNat_lt; omega
    | @leave C _ st k f lv _ u =>
      obtain ⟨sp, fr, a, b, -⟩ := I.pb st
      rw [a.1] at u
      exact ⟨I.st, fun _ => ⟨sp, fr, a, b, fun C' h => by have h : upt x.R j (.sf C) j = .sf C' := h; rw [upt_at] at h; cases h; exact u⟩, .inr ⟨C, sp, fr, upt_at _ _ _, u, b, by rw [lv]; exact a⟩⟩
    | done _ _ => exact ⟨I.st, fun h => let ⟨sp, fr, a, b, _⟩ := I.pb h; ⟨sp, fr, a, b, fun C' h => by have h : upt x.R j .prog j = .sf C' := h; rw [upt_at] at h; cases h⟩, .inl (upt_at _ _ _)⟩
    | @piece C w' r' nf o =>
      have a := isR A (Cf.as_ne n0) hj
      rw [r'] at a
      obtain ⟨k, f, a, -⟩ := a
      obtain ⟨m', l, o, rfl⟩ := o
      rw [← f.code, ← f.base] at o
      have d := Sf.did k hκ a nf o
      have g : ∀ {sp fr}, (∀ i ∈ [3, 19, 26], i ∉ Sf.may (s.th j).pc) → Pb L j (c0 + n) sp fr x.w.mem → Pb L j (c0 + n) sp fr m'.mem := fun {sp fr} h => by
        have q : ∀ i ∈ [3, 19, 26], i ∉ Sf.may (s.th j).pc → read64 m'.mem (C.w i) = read64 x.w.mem (C.w i) := fun i hi ni => by
          have i27 : i < 27 := (by decide : ∀ i ∈ [3, 19, 26], i < 27) i hi
          refine rd_bytes (k.ln i (Sf.n27 C i27)) fun z hz => d.kept z fun i' hi' hb => ?_
          have := k.ap i (Sf.n27 C i27) i' (Sf.n27 C (by
            have := List.all_eq_true.mp (may_ws _) i' hi'
            simp only [List.contains_iff_mem, Bool.or_eq_true, List.mem_cons, List.not_mem_nil, or_false] at this; omega)) (by rintro rfl; exact ni hi')
          unfold Ap at this; unfold Bw at hz hb; omega
        have e26 : C.w 26 = L.ad (.fr j) := by rw [Sf.wF, f.rb]; rfl
        intro b
        exact ⟨by rw [← f.w_sp, q 3 (by decide) (h 3 (by decide)), f.w_sp]; exact b.1, by rw [← e26, q 26 (by decide) (h 26 (by decide)), e26]; exact b.2.1, by rw [← f.w_nt, q 19 (by decide) (h 19 (by decide)), f.w_nt]; exact b.2.2⟩
      -- what it has in its frames and in the heap stays
      have q : ∀ {sp fr}, (C.R0 4).toNat ≤ sp.toNat → Q sp fr x.w.mem → Q sp fr m'.mem := fun {sp fr} u h => O.q h fun z hz => d.kept z fun i hi hb => by
        rcases wrote' f hi hb with ⟨a, ha, v⟩ | v
        · have ao : a.ok L.n ∧ a ≠ .sk j := by
            simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by first | exact hj | exact ⟨hj, by decide⟩ | (show _ < 7; decide), nofun⟩
          exact hz.elim (fun hz => O.w z hz a ao.1 v) fun hz => ao.2 (ok.sep a (.sk j) ao.1 hj z v hz.2)
        · exact hz.elim (fun hz => O.w z hz (.sk j) hj ⟨v.1, by have := f.bp; have := f.hi; omega⟩) fun hz => by omega
      -- where it is then
      have to : ∃ p', C.At p' m' := d.to.elim (fun h => ⟨_, h⟩) fun ⟨p', _, h, _⟩ => ⟨p', h⟩
      obtain ⟨C', sp, fr, e', u, hq, c'⟩ := I.at_.resolve_left (by rw [r']; nofun)
      rw [r'] at e'; cases e'
      have uC : ∀ C', x.R j = .sf C' → (C'.R0 4).toNat ≤ sp.toNat := fun C' h => by rw [r'] at h; cases h; exact u
      have st' : read64 m'.mem (L.ad (.st j)) = 2 ∨ read64 m'.mem (L.ad (.st j)) = 3 := by
        obtain ⟨p', h⟩ := to
        obtain ⟨e, h | h⟩ := at_st f h <;> rw [e, h]
        · exact .inl rfl
        · exact .inr rfl
      cases lv : C.lv <;> rw [lv] at c'
      · refine ⟨st', fun e2 => ?_, .inr ⟨C, sp, fr, r', u, q u hq, by rw [lv]; exact c'⟩⟩
        have w := a.way_in lv
        have x3 : ∀ {q}, C.At q m' → q.st = 3 → False := fun h e => by have := (at_st f h).1; rw [e, show read64 m'.mem (L.ad (.st j)) = 2 from e2] at this; exact o3 this.symm
        have old : (s.th j).pc = .asleep → ∃ sp fr, Pb L j (c0 + n) sp fr m'.mem ∧ Q sp fr m'.mem ∧ ∀ C', x.R j = .sf C' → (C'.R0 4).toNat ≤ sp.toNat := fun w =>
          let ⟨sp, fr, a, b, c⟩ := I.pb (by have := (at_st f a).1; rw [w] at this; exact this)
          ⟨sp, fr, g (by rw [w]; decide) a, q (c C r') b, c⟩
        rcases d.to with h | ⟨p', mv, h, pu, -⟩
        · rcases w with w | w | w | w
          · exact (x3 h (by rw [w]; rfl)).elim
          · exact (x3 h (by rw [w]; rfl)).elim
          · exact (x3 h (by rw [w]; rfl)).elim
          · exact old w
        · rcases w with w | w | w | w <;> rw [w] at mv <;> cases mv
          · exact (x3 h rfl).elim
          · exact (x3 h rfl).elim
          · have v := pu w
            refine ⟨sp, fr, g (by rw [w]; decide) ⟨?_, ?_, ?_⟩, q u hq, uC⟩
            · rw [← f.w_sp]; refine v.sp.trans ?_; rw [c'.1]; exact UInt64.add_sub_cancel _ _
            · show read64 _ (L.rb j + 0x30) = _; rw [← f.rb]; exact v.fr.trans c'.2
            · show read64 _ (L.fs j + 0x10005010) = _
              rw [← f.fs, ← cn]
              exact v.ct.trans (A.all.cnt (by rw [show x.as r 0 = r from upt_at _ _ _]; exact hr))
      · have r0 : C.r0 = false := by
          cases e : C.r0
          · rfl
          · exact absurd ((ok.rb j hj).mp (by rw [← f.rb]; exact beq_iff_eq.mp e)) n0
        have := g (way_out a lv r0) c'
        exact ⟨st', fun _ => ⟨sp, fr, this, q u hq, uC⟩, .inr ⟨C, sp, fr, r', u, q u hq, by rw [lv]; exact this⟩⟩

theorem inv_fro (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (hj : j < L.n) (n0 : j ≠ 0) (O : Own L j W Q) (h : Fro (Stq κ L (om ok hκ hj n0 O) c0 n) x y) (I : Inv L j (c0 + n) Q x) : Inv L j (c0 + n) Q y := by
  induction h with
  | here => exact I
  | step _ h ih => exact ih.step ok hκ hj n0 O h.1.2 h.2

/-- **When the first thread has waited**, it is in a safe region, or on its way out, where it waits: and what it has published is there, with its frames and its heap as they were then. -/
theorem Inv.rest {Wa : Wt} (I : Inv L j n Q y) (ok : L.Ok) (hj : j < L.n) (n0 : j ≠ 0) (A : Sit L c0 s y.w (y.as (.wt Wa))) (h : (y.w.m 0).rip = Wa.A + 0x5ff) :
    (∃ sp fr, Pb L j n sp fr y.w.mem ∧ Q sp fr y.w.mem) ∧ (y.pubd L).b j = true ∧ (y.pubd L).pk j = false := by
  have B := (Coll.begins ok A h).2.2
  have q := @Amid.qt _ (L.oth (y.pubd L) ok) _ _ _ _ _ _ B.am hj n0
  have a := (@Amid.toSit _ (L.oth (y.pubd L) ok) _ _ _ _ _ B.am).all.is j hj
  rw [Cf.as_ne n0] at q a
  have pb : read64 y.w.mem (L.ad (.st j)) = 2 → ∃ sp fr, Pb L j n sp fr y.w.mem ∧ Q sp fr y.w.mem := fun h => let ⟨sp, fr, a, b, _⟩ := I.pb h; ⟨sp, fr, a, b⟩
  refine ⟨?_, bne_iff_ne.mpr (by rcases I.st with e | e <;> rw [e] <;> decide), ?_⟩
  · rcases I.at_ with r | ⟨C, sp, fr, r, -, hq, c⟩ <;> rw [r] at q a
    · refine pb (I.st.resolve_right fun e => ?_)
      rw [a.runs e] at q; rcases q with q | q <;> cases q
    · obtain ⟨-, f, a, -⟩ := a
      cases lv : C.lv <;> rw [lv] at c
      · refine pb ?_
        have p := a.way_in lv
        have e := (at_st f a).1
        rcases p with p | p | p | p <;> rw [p] at q e
        · rcases q with q | q | q | q | q <;> cases q
        · rcases q with q | q | q | q | q <;> cases q
        · rcases q with q | q | q | q | q <;> cases q
        · exact e
      · exact ⟨sp, fr, c, hq⟩
  · show (match y.R j with | .en _ => true | _ => false) = false
    rcases I.at_ with r | ⟨C, _, _, r, -⟩ <;> rw [r]
end Mvmproof.Thr.Io
