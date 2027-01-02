import Mvmproof.Proofs.WayIo

/-!
# A thread that parks

Another thread (`j`) runs when the first calls the collector, and comes to the collector's entry itself, as one that allocates does when its limit is reached or taken away.  `Prk.om` is what it does, and what `call_ret` is told of it: it writes on its stack below `tp`; it comes to the entry, called with RSP at `tp` and the registers `rg`;
if the flag is not taken it is through with that code at once, and counts as in its program again (that the real one goes on from there to collect is not in this); if it is, it notes the count, publishes its SP and its frontier, says PARKED, and waits until the flag is given back; and so on, as often as it likes.

`Prk.Inv` is so all the way from the call until the others have stopped (`inv_fro`), and so `rest`: **when the first thread has waited, this one is in `park`**, its registers are on its stack, 17 words from the SP that it has published, and its frontier and the count are published.
-/
namespace Mvmproof.Thr.Prk
open Mvmproof
variable [Gca] [Hosted] {κ : Nat → Ans} {L : Wl} {j c0 n : Nat} {tp : UInt64} {rg : Nat → UInt64} {x y : Cf} {C : En} {p q : Stw.Pc} {z : Nat} {s : Stw.S} {m m' : X}

/-- The registers that are pushed, from the top; the 13th word is the way back from `park`. -/
def pu : List Nat := [0, 6, 7, 8, 9, 3, 1, 2, 10, 11, 13, 5, 0, 7, 6, 2, 12]
/-- What is `8 * (i + 1)` below `tp`. -/
def pv (L : Wl) (rg : Nat → UInt64) (i : Nat) : UInt64 := if i = 12 then UInt64.ofNat (L.A + 137) else rg (pu.getD i 0)
def pa (tp : UInt64) (i : Nat) : UInt64 := tp + (0 - 8 * UInt64.ofNat (i + 1))

/-- What it does next. -/
inductive St (κ : Nat → Ans) (L : Wl) (j : Nat) (tp : UInt64) (rg : Nat → UInt64) (x : Cf) : Cf → Prop
  /-- its program writes on its stack -/
  | run {m : X} {l : List KEv} : x.R j = .prog → read64 x.w.mem (L.ad (.st j)) = 3 → (∀ z, ¬ (L.lo j ≤ z ∧ z < tp.toNat) → m.mem z = x.w.mem z) → St κ L j tp rg x ⟨x.w.put j m l, x.R⟩
  /-- it comes to the entry -/
  | come {C : En} : x.R j = .prog → read64 x.w.mem (L.ad (.st j)) = 3 → C.Ok → C.Of L j → C.Start (x.w.m j) → C.R0 4 = tp → (∀ i, i < 16 → i ≠ 4 → i ∈ pu → C.R0 i = rg i) → St κ L j tp rg x ⟨x.w, upt x.R j (.en C)⟩
  /-- a step in the entry or in `park` -/
  | piece {C : En} {w' : Ws} : x.R j = .en C → C.R0 4 = tp → ¬ (x.R j).Fin (x.w.m j) → x.w.Own κ L j w' → St κ L j tp rg x ⟨w', x.R⟩
  /-- it is through -/
  | done {C : En} : x.R j = .en C → (x.R j).Fin (x.w.m j) → St κ L j tp rg x ⟨x.w, upt x.R j .prog⟩

/-- A word of its stack that it pushes. -/
theorem w_pa (C : En) {i : Nat} (h : i < 19) : C.w i = pa (C.R0 4) i := by
  rw [En.wE C (by omega)]
  have : ∀ i, i < 19 → (entW true).getD i (.k 0) = .add (.x 4) (.k (0 - 8 * UInt64.ofNat (i + 1))) := by decide
  rw [this i h]; rfl
theorem pa_in {i : Nat} (hi : i < 19) (lo : L.lo j + 152 ≤ tp.toNat) (hz : Bw (pa tp i) z) : L.lo j ≤ z ∧ z < tp.toNat := by
  have e : pa tp i = tp + (0 - UInt64.ofNat (8 * (i + 1))) := by
    have : ∀ i, i < 19 → 8 * UInt64.ofNat (i + 1) = UInt64.ofNat (8 * (i + 1)) := by decide
    unfold pa; rw [this i hi]
  rw [e] at hz; unfold Bw at hz; rw [dn (by omega)] at hz; omega

omit [Hosted] [Gca] in
theorem may_ws : ∀ t, ((entMay t).all fun k => decide (k < 19) || [19, 20, 26, 29, 30, 31, 32, 33].contains k) = true
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => by decide
  | _ + 11 => rfl
/-- What it writes there is `Io.U`'s. -/
theorem wrote (f : C.Of L j) (h4 : C.R0 4 = tp) {k t : Nat} (hk : k ∈ entMay t) (hz : Bw (C.w k) z) : Io.U L j tp.toNat z := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (may_ws t) k hk) with h | h
  · have h := of_decide_eq_true h
    rw [w_pa C h, h4] at hz
    exact .inr (pa_in h (h4 ▸ f.lo) hz)
  have h := List.contains_iff_mem.mp h
  have k34 : k < 34 := (by decide : ∀ k ∈ [19, 20, 26, 29, 30, 31, 32, 33], k < 34) k h
  refine .inl ⟨(En.kd k).at j, ?_, f.has (En.n34 C k34) hz⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [En.kd, Kd.at, Io.ws]

/-- **What it is like**, for `call_ret`. -/
def om (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (hj : j < L.n) (n : j ≠ 0) (hs : tp.toNat ≤ L.hi j) : Om κ L where
  St := St κ L j tp rg
  W _ := False
  U := Io.U L j tp.toNat
  alt {x y} h := by
    cases h with
    | run r st h => exact .prog hj n r st (fun a ha k z hz => h z fun u => k (ok.sep a (.sk j) ha hj z hz ⟨u.1, by omega⟩)) fun z hz => h z fun u => hz (.inr ⟨u.1, by omega⟩)
    | come r st k f h _ _ => exact .come hj n r st k f h
    | piece r _ nf o => exact .piece hj n nf o
    | done r h => exact .came hj n r h
  inc h := h.elim
  sub {z} h := Io.U.sub hj n hs h
  eff {c0 s x y r} A h z hz := by
    cases h with
    | run _ _ h => exact h z fun u => hz (.inr u)
    | come | done => rfl
    | piece r' h4 nf o =>
      have a := Io.isR A (Cf.as_ne n) hj
      rw [r'] at a nf
      obtain ⟨k, f, a⟩ := a
      obtain ⟨y, l, o, rfl⟩ := o
      rw [← f.code, ← f.base] at o
      obtain ⟨t, -, kp⟩ := (En.did k hκ a ⟨fun e => nf (.inl e), fun e => nf (.inr e)⟩ o).kept
      exact kp z fun i hi hb => hz (wrote f h4 hi hb)

/-! ## The place, by the instruction and the flag -/

/-- From where it is to say PARKED until it has seen the flag clear. -/
def cls : Stw.Pc → Bool | .p1 _ | .pWait _ | .p3 _ | .pChk _ | .pBack _ => true | _ => false
omit [Hosted] [Gca] in
theorem cls_pl : ∀ t, cls (En.pl t) = (decide (3 ≤ t) && decide (t ≤ 7))
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => by decide
  | _ + 11 => by simp [En.pl, cls]
set_option maxRecDepth 100000 in
theorem same_pc : ((entL false).all fun k => (entL false).all fun k' => k.pc != k'.pc || (decide (3 ≤ k.tag) && decide (k.tag ≤ 7)) == (decide (3 ≤ k'.tag) && decide (k'.tag ≤ 7)) ||
    match k.f, k'.f with | some a, some b => a != b | _, _ => false) = true := by decide +kernel
/-- **Two machines at the same instruction, with the same flag, are both there or neither.** -/
theorem cls_eq (r : C.r0 = false) (h : C.At p m) (h' : C.At q m') (e : m.rip = m'.rip) (e' : m.zf = m'.zf) : cls p = cls q := by
  obtain ⟨t, rfl, k, hk, rfl, H⟩ := h
  obtain ⟨t', rfl, k', hk', rfl, H'⟩ := h'
  rw [r] at hk hk'
  rw [cls_pl, cls_pl]
  have c := List.all_eq_true.mp (List.all_eq_true.mp same_pc k hk) k' hk'
  have pc : k.pc = k'.pc := by have a := H.rip; have b := H'.rip; omega
  rw [pc, bne_self_eq_false, Bool.false_or] at c
  rcases Bool.or_eq_true_iff.mp c with c | c
  · exact beq_iff_eq.mp c
  · split at c
    · rename_i a b ha hb
      have := H.f a ha; have := H'.f b hb
      exact absurd (by rw [← H.f a ha, ← H'.f b hb, e']) (bne_iff_ne.mp c)
    · cases c

/-! ## What is so all the way -/

/-- It has published, and its registers are on the stack. -/
structure Pb (L : Wl) (j n : Nat) (tp : UInt64) (rg : Nat → UInt64) (M : Nat → UInt8) : Prop where
  sp : read64 M (L.ad (.mi j 1)) = tp - 136
  fr : read64 M (L.ad (.fr j)) = rg 12
  ct : read64 M (L.ad (.mi j 0)) = UInt64.ofNat n
  st : ∀ i, i < 17 → read64 M (pa tp i) = pv L rg i
/-- It runs its program or is in the entry. -/
structure Inv (L : Wl) (j n : Nat) (tp : UInt64) (rg : Nat → UInt64) (y : Cf) : Prop where
  st : read64 y.w.mem (L.ad (.st j)) = 1 ∨ read64 y.w.mem (L.ad (.st j)) = 3
  at_ : y.R j = .prog ∧ read64 y.w.mem (L.ad (.st j)) = 3 ∨ ∃ C, y.R j = .en C ∧ C.R0 4 = tp ∧ (∀ i, i < 16 → i ≠ 4 → i ∈ pu → C.R0 i = rg i) ∧ ∀ p, C.At p (y.w.m j) → cls p = true → Pb L j n tp rg y.w.mem

theorem at_st (f : C.Of L j) (h : C.At p m) : read64 m.mem (L.ad (.st j)) = 1 ∨ read64 m.mem (L.ad (.st j)) = 3 := by
  have e := h.st
  rw [f.w_st] at e
  obtain ⟨t, rfl, -⟩ := h
  rw [e]
  have : ∀ t, UInt64.ofNat (En.pl t).st = 1 ∨ UInt64.ofNat (En.pl t).st = 3 := fun t => by
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => decide
    | _ + 11 => exact .inr rfl
  exact this t

set_option maxRecDepth 100000 in
theorem p1_tab : ((entL false).all fun k => k.tag != 3 || (look 20 k.kn == some (.e (.add (.x 4) (.k (0 - 136)))) && look 33 k.kn == some (.e (.x 12)) && look 12 k.kn == some (.e (.add (.x 40) (.k 137))) &&
    (List.range 17).all fun i => i == 12 || look i k.kn == some (.e (.x (pu.getD i 0))))) = true := by decide +kernel
omit [Hosted] [Gca] in
theorem pl3 : ∀ t, (En.pl t = .p1 false → t = 3) ∧ (En.pl t = .pPub false → t = 2)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => by simp [En.pl]
/-- **When it is to say PARKED**, all is there but the count, which is there since before. -/
theorem at_p1 (f : C.Of L j) (r : C.r0 = false) (h4 : C.R0 4 = tp) (hr : ∀ i, i < 16 → i ≠ 4 → i ∈ pu → C.R0 i = rg i) (h : C.At (.p1 false) m) (ct : read64 m.mem (L.ad (.mi j 0)) = UInt64.ofNat n) : Pb L j n tp rg m.mem := by
  obtain ⟨t, e, k, hk, rfl, H⟩ := h
  have t3 := (pl3 k.tag).1 e
  rw [r] at hk
  have c := List.all_eq_true.mp p1_tab k hk
  rw [t3] at c
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at c
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := c
  have g : ∀ {i a}, a < 16 → (look i k.kn == some (.e (.x a))) = true → read64 m.mem (C.w i) = C.R0 a := fun ha h => (Sat.lk H h).trans (ite_eq_left ha)
  refine ⟨?_, ?_, ct, fun i hi => ?_⟩
  · rw [← f.w_sp]; refine (Sat.lk H c1).trans ?_; show C.R0 4 + _ = _; rw [h4, UInt64.zero_sub, UInt64.sub_eq_add_neg]; rfl
  · have := g (by decide) c2
    rw [En.wF, f.rb] at this
    exact this.trans (hr 12 (by decide) (by decide) (by decide))
  · rw [← h4, ← w_pa C (by omega)]
    unfold pv
    by_cases e : i = 12
    · subst e; rw [ite_eq_left rfl]
      refine (Sat.lk H c3).trans ?_
      show UInt64.ofNat C.A + 137 = _
      rw [f.A, UInt64.ofNat_add]; rfl
    · rw [ite_eq_right e]
      have q := (by decide : ∀ i, i < 17 → i ≠ 12 → pu.getD i 0 < 16 ∧ pu.getD i 0 ≠ 4 ∧ pu.getD i 0 ∈ pu) i hi e
      refine (g q.1 ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp c4 i (List.mem_range.mpr hi))).resolve_left (by simpa using e))).trans (hr _ q.1 q.2.1 q.2.2)

theorem Pb.keep {M M' : Nat → UInt8} (h : Pb L j n tp rg M) (lo : L.lo j + 152 ≤ tp.toNat) (ok : L.Ok) (hj : j < L.n)
    (k : ∀ a ∈ [Lc.mi j 0, .mi j 1, .fr j], ∀ z, L.has a z → M' z = M z) (k' : ∀ i, i < 17 → ∀ z, Bw (pa tp i) z → M' z = M z) : Pb L j n tp rg M' := by
  refine ⟨(rd_bytes (ok.ln (.mi j 1) ⟨hj, by decide⟩) (k (.mi j 1) (by simp))).trans h.sp, (rd_bytes (ok.ln (.fr j) hj) (k (.fr j) (by simp))).trans h.fr,
    (rd_bytes (ok.ln (.mi j 0) ⟨hj, by decide⟩) (k (.mi j 0) (by simp))).trans h.ct, fun i h' => (rd_bytes ?_ (k' i h')).trans (h.st i h')⟩
  have a := pa_in (z := (pa tp i).toNat + 7) (by omega : i < 19) lo ⟨by omega, by omega⟩
  have := tp.toNat_lt; omega

/-- There is one way in. -/
theorem to_cls {M : Nat → UInt8} (h : En.Mv C M p q) (a : cls p = false) (b : cls q = true) : p = .pPub false ∧ q = .p1 false := by
  cases h with
  | in_ h => cases h <;> first | exact ⟨rfl, rfl⟩ | cases a | cases b
  | _ => cases b

/-- **From one step to the next.** -/
theorem Inv.step (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (hj : j < L.n) (n0 : j ≠ 0) (lo : L.lo j + 152 ≤ tp.toNat) (hs : tp.toNat ≤ L.hi j) (I : Inv L j (c0 + n) tp rg x) (M : Mid κ L (fun _ => False) c0 n x)
    (h : Stp κ L (om (rg := rg) ok hκ hj n0 hs) x y) : Inv L j (c0 + n) tp rg y := by
  obtain ⟨⟨s, r, A, hr, cn⟩, K⟩ := M
  have a := Io.isR A (Cf.as_ne n0) hj
  have rb : ∀ {C : En}, C.Of L j → C.r0 = false := fun {C} f => by
    cases e : C.r0
    · rfl
    · exact absurd ((ok.rb j hj).mp (by rw [← f.rb]; exact beq_iff_eq.mp e)) n0
  cases h with
  | @me w' o =>
    have hw : ∀ a ∈ [Lc.st j, .mi j 0, .mi j 1, .fr j, .sk j], a.ok L.n ∧ a.his = true := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, bne_iff_ne.mpr n0⟩ <;> first | exact hj | exact ⟨hj, by decide⟩
    have k : ∀ a ∈ [Lc.st j, .mi j 0, .mi j 1, .fr j, .sk j], ∀ z, L.has a z → w'.mem z = x.w.mem z := fun a ha => (K _ o).1 a (hw a ha).1 (hw a ha).2
    have e : read64 w'.mem (L.ad (.st j)) = read64 x.w.mem (L.ad (.st j)) := rd_bytes (ok.ln (.st j) hj) (k (.st j) (by simp))
    refine ⟨by rw [e]; exact I.st, I.at_.imp (fun h => ⟨h.1, by rw [e]; exact h.2⟩) fun ⟨C, h1, h2, h3, h4⟩ => ⟨C, h1, h2, h3, fun p hp c => ?_⟩⟩
    rw [h1] at a
    obtain ⟨-, f, a⟩ := a
    -- the thread's own machine is where it was
    have th : w'.th j = x.w.th j := by
      obtain ⟨y, l, -, rfl⟩ := o; exact upt_ne _ _ n0
    have q := cls_eq (rb f) hp a (by show (w'.th j).rip = (x.w.th j).rip; rw [th]) (by show (w'.th j).zf = (x.w.th j).zf; rw [th])
    refine (h4 _ a (q ▸ c)).keep lo ok hj (fun a ha => k a (List.mem_cons_of_mem _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; rcases ha with h | h | h <;> simp [h]))) fun i hi z hz => k (.sk j) (by simp) z ?_
    have := pa_in (by omega : i < 19) lo hz
    exact ⟨this.1, by omega⟩
  | alt h =>
    have q : St κ L j tp rg x y := h
    clear h
    cases q with
    | @run m l r' st hm =>
      have e : read64 (x.w.put j m l).mem (L.ad (.st j)) = read64 x.w.mem (L.ad (.st j)) := rd_bytes (ok.ln (.st j) hj) fun z hz => hm z fun u => by
        cases ok.sep (.st j) (.sk j) hj hj z hz ⟨u.1, by omega⟩
      exact ⟨.inr (e.trans st), .inl ⟨r', e.trans st⟩⟩
    | @come C r' st k f h h4 h5 =>
      refine ⟨I.st, .inr ⟨C, upt_at _ _ _, h4, h5, fun p hp c => ?_⟩⟩
      have q := cls_eq (rb f) hp (En.start h) rfl rfl
      rw [c] at q; cases q
    | @done C r' fi =>
      rw [r'] at a fi
      obtain ⟨k, f, a⟩ := a
      have p := (a.done fi).1
      have e := a.st
      rw [f.w_st, p] at e
      exact ⟨.inr e, .inl ⟨upt_at _ _ _, e⟩⟩
    | @piece C w' r' h4 nf o =>
      rw [r'] at a nf
      obtain ⟨C', e', -, h5, pb⟩ := I.at_.resolve_left (by rw [r']; exact fun h => nomatch h.1)
      rw [r'] at e'; cases e'
      obtain ⟨k, f, a⟩ := a
      obtain ⟨m', l, o, rfl⟩ := o
      rw [← f.code, ← f.base] at o
      have d := En.did k hκ a ⟨fun e => nf (.inl e), fun e => nf (.inr e)⟩ o
      have r0 := rb f
      have to : ∃ p', C.At p' m' := d.to.elim (fun h => ⟨_, h⟩) fun ⟨p', _, h, _⟩ => ⟨p', h⟩
      have mj : (x.w.put j m' l).m j = m' := put_m _ _ _ _
      refine ⟨let ⟨_, h⟩ := to; at_st f h, .inr ⟨C, r', h4, h5, fun p hp c => ?_⟩⟩
      rw [mj] at hp
      show Pb L j (c0 + n) tp rg m'.mem
      -- a word that is not written
      have wk : ∀ i, i < 34 → (∀ t, En.pl t = (s.th j).pc → i ∉ entMay t) → ∀ z, Bw (C.w i) z → m'.mem z = x.w.mem z := fun i hi ni z hz => by
        obtain ⟨t, e, kp⟩ := d.kept
        refine kp z fun i' hi' hb => ?_
        have hb : Bw (C.w i') z := hb
        have i34 : i' < 34 := by
          have := List.all_eq_true.mp (may_ws t) i' hi'
          simp only [List.contains_iff_mem, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at this; omega
        have := k.ap i (En.n34 C hi) i' (En.n34 C i34) (by rintro rfl; exact ni t e hi')
        unfold Ap at this; unfold Bw at hz hb; omega
      have e33 : C.w 33 = L.ad (.fr j) := by rw [En.wF, f.rb]; rfl
      -- if it was there, all stays
      have old : cls (s.th j).pc = true → Pb L j (c0 + n) tp rg m'.mem := fun c => by
        have ni : ∀ i ∈ (List.range 17) ++ [20, 26, 33], ∀ t, En.pl t = (s.th j).pc → i ∉ entMay t := fun i hi t e => by
          rw [← e, cls_pl] at c
          have := Bool.and_eq_true_iff.mp c
          have a := of_decide_eq_true this.1; have b := of_decide_eq_true this.2
          rcases (by omega : t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) with rfl | rfl | rfl | rfl | rfl <;> revert hi <;> revert i <;> decide
        refine (pb _ a c).keep lo ok hj (fun a ha z hz => ?_) fun i hi z hz => wk i (by omega) (ni i (List.mem_append_left _ (List.mem_range.mpr hi))) z (by rw [w_pa C (by omega), h4]; exact hz)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact wk 26 (by decide) (ni 26 (by decide)) z (by rw [f.w_nt]; exact hz)
        · exact wk 20 (by decide) (ni 20 (by decide)) z (by rw [f.w_sp]; exact hz)
        · exact wk 33 (by decide) (ni 33 (by decide)) z (by rw [e33]; exact hz)
      rcases d.to with h | ⟨p', mv, h, -⟩
      · exact old ((cls_eq r0 hp h rfl rfl).symm.trans c)
      · have c' := (cls_eq r0 hp h rfl rfl).symm.trans c
        by_cases b : cls (s.th j).pc = true
        · exact old b
        -- it comes there when it has published its frontier
        have pp := to_cls mv (by simpa using b) c'
        rw [pp.2] at h
        refine at_p1 f r0 h4 h5 h ?_
        rw [← f.w_nt]
        refine (rd_bytes (k.ln 26 (En.n34 C (by decide))) (wk 26 (by decide) fun t e => ?_)).trans ?_
        · rw [pp.1] at e; rw [(pl3 t).2 e]; decide
        rw [pp.1] at a
        obtain ⟨t, e, k', hk, rfl, H⟩ := a
        have q := Sat.lkW H ((En.en hk).2.2.2.1 (by rw [(pl3 _).2 e]; rfl))
        refine q.trans ?_
        show read64 x.w.mem (C.w 27) = _
        rw [En.w_ct, ← cn]
        exact A.all.cnt (by rw [show x.as r 0 = r from upt_at _ _ _]; exact hr)

theorem inv_fro (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (hj : j < L.n) (n0 : j ≠ 0) (lo : L.lo j + 152 ≤ tp.toNat) (hs : tp.toNat ≤ L.hi j) (h : Fro (Stq κ L (om (rg := rg) ok hκ hj n0 hs) c0 n) x y) (I : Inv L j (c0 + n) tp rg x) : Inv L j (c0 + n) tp rg y := by
  induction h with
  | here => exact I
  | step _ h ih => exact ih.step ok hκ hj n0 lo hs h.1.2 h.2

/-- **When the first thread has waited**, it is in `park`, and all is published. -/
theorem Inv.rest {Wa : Wt} (I : Inv L j n tp rg y) (ok : L.Ok) (hj : j < L.n) (n0 : j ≠ 0) (A : Sit L c0 s y.w (y.as (.wt Wa))) (h : (y.w.m 0).rip = Wa.A + 0x5ff) :
    Pb L j n tp rg y.w.mem ∧ (y.pubd L).b j = true ∧ (y.pubd L).pk j = true := by
  have B := (Coll.begins ok A h).2.2
  have q := @Amid.qt _ (L.oth (y.pubd L) ok) _ _ _ _ _ _ B.am hj n0
  have a := (@Amid.toSit _ (L.oth (y.pubd L) ok) _ _ _ _ _ B.am).all.is j hj
  rw [Cf.as_ne n0] at q a
  rcases I.at_ with ⟨r, e⟩ | ⟨C, r, -, -, pb⟩ <;> rw [r] at q a
  · rw [a.runs e] at q; rcases q with q | q <;> cases q
  · refine ⟨pb _ a.2.2 (by rcases q with q | q | q | q <;> rw [q] <;> rfl), bne_iff_ne.mpr (by rcases I.st with e | e <;> rw [e] <;> decide), ?_⟩
    show (match y.R j with | .en _ => true | _ => false) = true
    rw [r]
end Mvmproof.Thr.Prk
