import Mvmproof.Proofs.WayAll

/-!
# A thread that goes in and out of safe regions

Another thread (`j`) runs when the first calls the collector.  `Io.om` is what it does, and what `call_ret` is told of it: it writes on its stack, below `sp`, where its frames end that a collection will look at; it goes into a safe region with the trap's code, and says SAFE at the end of that;
there it writes on its stack as before; it comes out with the other trap's, which waits as long as the flag is taken; and so on, as often as it likes.  When it goes in, its frame's top is at `sp + 8`, and its region's frontier is `fr`.

`Io.Inv` is so all the way from the call until the others have stopped (`inv_fro`), and so `rest`: **when the first thread has waited, this one has published `sp`, its frontier and the count**, whether it was in a safe region at the call or not.
-/
namespace Mvmproof.Thr.Io
open Mvmproof
variable [Gca] {κ : Nat → Ans} {L : Wl} {j c0 n : Nat} {sp fr : UInt64} {x y : Cf} {C : Sf} {p : Stw.Pc} {z : Nat} {s : Stw.S}

/-- The words that it writes. -/
def ws (j : Nat) : List Lc := [.st j, .mi j 0, .mi j 1, .fr j, .sh 1, .sh 2, .sh 5, .sh 6]
/-- What it writes in all. -/
def U (L : Wl) (j : Nat) (sp : UInt64) (z : Nat) : Prop := (∃ a ∈ ws j, L.has a z) ∨ L.lo j ≤ z ∧ z < sp.toNat

/-- What it does next. -/
inductive St (κ : Nat → Ans) (L : Wl) (j : Nat) (sp fr : UInt64) (x : Cf) : Cf → Prop
  /-- its program, RUNNING, writes on its stack -/
  | run {m : X} {l : List KEv} : x.R j = .prog → read64 x.w.mem (L.ad (.st j)) = 3 → (∀ z, ¬ (L.lo j ≤ z ∧ z < sp.toNat) → m.mem z = x.w.mem z) → St κ L j sp fr x ⟨x.w.put j m l, x.R⟩
  /-- the same in a safe region -/
  | safe {m : X} {l : List KEv} : x.R j = .prog → read64 x.w.mem (L.ad (.st j)) = 2 → read64 x.w.mem (L.ad (.mi j 1)) = sp → (∀ z, ¬ (L.lo j ≤ z ∧ z < sp.toNat) → m.mem z = x.w.mem z) → St κ L j sp fr x ⟨x.w.put j m l, x.R⟩
  | enter {C : Sf} : x.R j = .prog → read64 x.w.mem (L.ad (.st j)) = 3 → C.Ok → C.Of L j → C.lv = false → C.Start (x.w.m j) → C.R0 5 = sp + 8 → C.R0 12 = fr → St κ L j sp fr x ⟨x.w, upt x.R j (.sf C)⟩
  | leave {C : Sf} : x.R j = .prog → read64 x.w.mem (L.ad (.st j)) = 2 → read64 x.w.mem (L.ad (.mi j 1)) = sp → C.Ok → C.Of L j → C.lv = true → C.Start (x.w.m j) → (C.R0 4).toNat ≤ sp.toNat → St κ L j sp fr x ⟨x.w, upt x.R j (.sf C)⟩
  /-- a step in one of the traps -/
  | piece {C : Sf} {w' : Ws} : x.R j = .sf C → (C.R0 4).toNat ≤ sp.toNat → (x.w.m j).rip ≠ C.fin → x.w.Own κ L j w' → St κ L j sp fr x ⟨w', x.R⟩
  /-- it is through -/
  | done {C : Sf} : x.R j = .sf C → (x.w.m j).rip = C.fin → St κ L j sp fr x ⟨x.w, upt x.R j .prog⟩

omit [Gca] in
theorem may_ws : ∀ p, ((Sf.may p).all fun k => [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].contains k || [2, 3, 19, 22, 23, 24, 25, 26].contains k) = true := fun p => by cases p <;> rfl
/-- What it writes in a trap is `U`'s. -/
theorem wrote (f : C.Of L j) (u : (C.R0 4).toNat ≤ sp.toNat) {k : Nat} (hk : k ∈ Sf.may p) (hz : Bw (C.w k) z) : U L j sp z := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (may_ws p) k hk) with h | h
  · have := Sf.under f (List.contains_iff_mem.mp h) hz
    exact .inr ⟨this.1, by omega⟩
  have h := List.contains_iff_mem.mp h
  have k27 : k < 27 := (by decide : ∀ k ∈ [2, 3, 19, 22, 23, 24, 25, 26], k < 27) k h
  refine .inl ⟨(Sf.kd k).at j, ?_, f.has (Sf.n27 C k27) hz⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Sf.kd, Kd.at, ws]

theorem isR (A : Sit L c0 s x.w R) (hR : R j = x.R j) (hj : j < L.n) : (x.R j).Is L j (s.th j).pc (x.w.m j) := hR ▸ A.all.is j hj

/-- **What it is like**, for `call_ret`. -/
def om (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (hj : j < L.n) (n : j ≠ 0) (hs : sp.toNat ≤ L.hi j) : Om κ L where
  St := St κ L j sp fr
  W _ := False
  U := U L j sp
  alt {x y} h := by
    have g : ∀ {m : X}, (∀ z, ¬ (L.lo j ≤ z ∧ z < sp.toNat) → m.mem z = x.w.mem z) → L.Prg j x.w.mem m.mem := fun h a ha k z hz =>
      h z fun u => k (ok.sep a (.sk j) ha hj z hz ⟨u.1, by omega⟩)
    cases h with
    | run r st h => exact .prog hj n r st (g h) fun z hz => h z fun u => hz (.inr ⟨u.1, by omega⟩)
    | safe r st e h => exact .safe hj n r st (g h) fun z hz => h z fun u => hz ⟨⟨u.1, by omega⟩, by rw [e]; exact u.2⟩
    | enter r st k f lv h _ _ => exact .enter hj n r st k f lv h
    | leave r st e k f lv h u => exact .leave hj n r st k f lv h (by rw [e]; exact u)
    | piece r _ nf o => exact .piece hj n (by rw [r]; exact nf) o
    | @done C r h =>
      cases lv : C.lv
      · exact .slept hj n r lv h
      · exact .woke hj n r lv h
  sub {z} h := by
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
  eff {c0 s x y r} A h z hz := by
    cases h with
    | run _ _ h | safe _ _ _ h => exact h z fun u => hz (.inr u)
    | enter | leave | done => rfl
    | piece r' u nf o =>
      have a := isR A (Cf.as_ne n) hj
      rw [r'] at a
      obtain ⟨k, f, a, -⟩ := a
      obtain ⟨y, l, o, rfl⟩ := o
      rw [← f.code, ← f.base] at o
      exact (Sf.did k hκ a nf o).kept z fun i hi hb => hz (wrote f u hi hb)

/-! ## What is so all the way -/

/-- It has published. -/
def Pb (L : Wl) (j n : Nat) (sp fr : UInt64) (M : Nat → UInt8) : Prop := read64 M (L.ad (.mi j 1)) = sp ∧ read64 M (L.ad (.fr j)) = fr ∧ read64 M (L.ad (.mi j 0)) = UInt64.ofNat n
/-- It runs its program or is in a trap; as long as it says SAFE, and on the way out, what it has published is there. -/
structure Inv (L : Wl) (j n : Nat) (sp fr : UInt64) (y : Cf) : Prop where
  st : read64 y.w.mem (L.ad (.st j)) = 2 ∨ read64 y.w.mem (L.ad (.st j)) = 3
  pb : read64 y.w.mem (L.ad (.st j)) = 2 → Pb L j n sp fr y.w.mem
  at_ : y.R j = .prog ∨ ∃ C, y.R j = .sf C ∧ (C.R0 4).toNat ≤ sp.toNat ∧ if C.lv then Pb L j n sp fr y.w.mem else C.R0 5 = sp + 8 ∧ C.R0 12 = fr

omit [Gca] in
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
theorem Inv.step (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (hj : j < L.n) (n0 : j ≠ 0) (hs : sp.toNat ≤ L.hi j) (I : Inv L j (c0 + n) sp fr x) (M : Mid κ L c0 n x) (h : Stp κ L (om (fr := fr) ok hκ hj n0 hs) x y) : Inv L j (c0 + n) sp fr y := by
  obtain ⟨⟨s, r, A, hr, cn⟩, K⟩ := M
  -- what is written is none of its words
  have same : ∀ {w' : Ws}, (∀ a ∈ [Lc.st j, .mi j 0, .mi j 1, .fr j], ∀ z, L.has a z → w'.mem z = x.w.mem z) → Inv L j (c0 + n) sp fr ⟨w', x.R⟩ := fun {w'} k => by
    have e : read64 w'.mem (L.ad (.st j)) = read64 x.w.mem (L.ad (.st j)) := rd_bytes (ok.ln (.st j) hj) (k (.st j) (by simp))
    have g : Pb L j (c0 + n) sp fr x.w.mem → Pb L j (c0 + n) sp fr w'.mem := fun h => h.keep (fun a ha => k a (List.mem_cons_of_mem _ ha)) ok hj
    refine ⟨by rw [e]; exact I.st, fun h => g (I.pb (e ▸ h)), I.at_.imp id fun ⟨C, a, b, c⟩ => ⟨C, a, b, ?_⟩⟩
    cases lv : C.lv <;> rw [lv] at c
    · exact c
    · exact g c
  have stk : ∀ {m : X}, (∀ z, ¬ (L.lo j ≤ z ∧ z < sp.toNat) → m.mem z = x.w.mem z) → ∀ a ∈ [Lc.st j, .mi j 0, .mi j 1, .fr j], ∀ z, L.has a z → m.mem z = x.w.mem z := fun h a ha z hz => h z fun u => by
    have q := ok.sep a (.sk j) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl <;> first | exact hj | exact ⟨hj, by decide⟩) hj z hz ⟨u.1, by omega⟩
    subst q; simp at ha
  cases h with
  | me o =>
    refine same fun a ha => K _ o a ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl <;> first | exact hj | exact ⟨hj, by decide⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl <;> exact bne_iff_ne.mpr n0
  | alt h =>
    have q : St κ L j sp fr x y := h
    clear h
    cases q with
    | run _ _ hm => exact same (stk hm)
    | safe _ _ _ hm => exact same (stk hm)
    | @enter C _ _ k f lv _ h5 h12 =>
      refine ⟨I.st, I.pb, .inr ⟨C, upt_at _ _ _, ?_, by rw [lv]; exact ⟨h5, h12⟩⟩⟩
      have := f.bp; have := UInt64.toNat_add sp 8; have e8 : (8 : UInt64).toNat = 8 := rfl
      rw [h5] at *; have := sp.toNat_lt; omega
    | @leave C _ st _ k f lv _ u => exact ⟨I.st, I.pb, .inr ⟨C, upt_at _ _ _, u, by rw [lv]; exact I.pb st⟩⟩
    | done _ _ => exact ⟨I.st, I.pb, .inl (upt_at _ _ _)⟩
    | @piece C w' r' u nf o =>
      have a := isR A (Cf.as_ne n0) hj
      rw [r'] at a
      obtain ⟨k, f, a, -⟩ := a
      obtain ⟨m', l, o, rfl⟩ := o
      rw [← f.code, ← f.base] at o
      have d := Sf.did k hκ a nf o
      have g : (∀ i ∈ [3, 19, 26], i ∉ Sf.may (s.th j).pc) → Pb L j (c0 + n) sp fr x.w.mem → Pb L j (c0 + n) sp fr m'.mem := fun h => by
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
      have o3 : UInt64.ofNat 3 ≠ 2 := by decide
      -- where it is then
      have to : ∃ p', C.At p' m' := d.to.elim (fun h => ⟨_, h⟩) fun ⟨p', _, h, _⟩ => ⟨p', h⟩
      obtain ⟨C', e', u', c'⟩ := I.at_.resolve_left (by rw [r']; nofun)
      rw [r'] at e'; cases e'
      have st' : read64 m'.mem (L.ad (.st j)) = 2 ∨ read64 m'.mem (L.ad (.st j)) = 3 := by
        obtain ⟨p', h⟩ := to
        obtain ⟨e, h | h⟩ := at_st f h <;> rw [e, h]
        · exact .inl rfl
        · exact .inr rfl
      cases lv : C.lv <;> rw [lv] at c'
      · refine ⟨st', fun e2 => ?_, .inr ⟨C, r', u, by rw [lv]; exact c'⟩⟩
        have w := a.way_in lv
        have x3 : ∀ {q}, C.At q m' → q.st = 3 → False := fun h e => by have := (at_st f h).1; rw [e, show read64 m'.mem (L.ad (.st j)) = 2 from e2] at this; exact o3 this.symm
        rcases d.to with h | ⟨p', mv, h, pu, -⟩
        · rcases w with w | w | w | w
          · exact (x3 h (by rw [w]; rfl)).elim
          · exact (x3 h (by rw [w]; rfl)).elim
          · exact (x3 h (by rw [w]; rfl)).elim
          · exact g (by rw [w]; decide) (I.pb (by have := (at_st f a).1; rw [w] at this; exact this))
        · rcases w with w | w | w | w <;> rw [w] at mv <;> cases mv
          · exact (x3 h rfl).elim
          · exact (x3 h rfl).elim
          · have q := pu w
            refine g (by rw [w]; decide) ⟨?_, ?_, ?_⟩
            · rw [← f.w_sp]; refine q.sp.trans ?_; rw [c'.1]; exact UInt64.add_sub_cancel _ _
            · show read64 _ (L.rb j + 0x30) = _; rw [← f.rb]; exact q.fr.trans c'.2
            · show read64 _ (L.fs j + 0x10005010) = _
              rw [← f.fs, ← cn]
              exact q.ct.trans (A.all.cnt (by rw [show x.as r 0 = r from upt_at _ _ _]; exact hr))
      · have r0 : C.r0 = false := by
          cases e : C.r0
          · rfl
          · exact absurd ((ok.rb j hj).mp (by rw [← f.rb]; exact beq_iff_eq.mp e)) n0
        have := g (way_out a lv r0) c'
        exact ⟨st', fun _ => this, .inr ⟨C, r', u, by rw [lv]; exact this⟩⟩

theorem inv_fro (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (hj : j < L.n) (n0 : j ≠ 0) (hs : sp.toNat ≤ L.hi j) (h : Fro (Stq κ L (om (fr := fr) ok hκ hj n0 hs) c0 n) x y) (I : Inv L j (c0 + n) sp fr x) : Inv L j (c0 + n) sp fr y := by
  induction h with
  | here => exact I
  | step _ h ih => exact ih.step ok hκ hj n0 hs h.1.2 h.2

/-- **When the first thread has waited**, it is in a safe region, or on its way out, where it waits: and what it has published is there. -/
theorem Inv.rest {Wa : Wt} (I : Inv L j n sp fr y) (ok : L.Ok) (hj : j < L.n) (n0 : j ≠ 0) (A : Sit L c0 s y.w (y.as (.wt Wa))) (h : (y.w.m 0).rip = Wa.A + 0x5ff) :
    Pb L j n sp fr y.w.mem ∧ (y.pubd L).b j = true ∧ (y.pubd L).pk j = false := by
  have B := (Coll.begins ok A h).2.2
  have q := @Amid.qt _ (L.oth (y.pubd L) ok) _ _ _ _ _ _ B.am hj n0
  have a := (@Amid.toSit _ (L.oth (y.pubd L) ok) _ _ _ _ _ B.am).all.is j hj
  rw [Cf.as_ne n0] at q a
  refine ⟨?_, bne_iff_ne.mpr (by rcases I.st with e | e <;> rw [e] <;> decide), ?_⟩
  · rcases I.at_ with r | ⟨C, r, -, c⟩ <;> rw [r] at q a
    · refine I.pb (I.st.resolve_right fun e => ?_)
      rw [a.runs e] at q; rcases q with q | q <;> cases q
    · obtain ⟨-, f, a, -⟩ := a
      cases lv : C.lv <;> rw [lv] at c
      · refine I.pb ?_
        have p := a.way_in lv
        have e := (at_st f a).1
        rcases p with p | p | p | p <;> rw [p] at q e
        · rcases q with q | q | q | q | q <;> cases q
        · rcases q with q | q | q | q | q <;> cases q
        · rcases q with q | q | q | q | q <;> cases q
        · exact e
      · exact c
  · show (match y.R j with | .en _ => true | _ => false) = false
    rcases I.at_ with r | ⟨C, r, -⟩ <;> rw [r]
end Mvmproof.Thr.Io
