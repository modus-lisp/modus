import Stage0.Proofs.Pieces

/-!
# The outcome of the source

`outcome`: every run of `stage0.fw`, whatever the host does, stops, or hands over a blob with the ROM's hash; and either way it has
touched only what it may, and asked for each page of the blob's place at most once.
-/

namespace Stage0.Proofs
open Snpfw Snpfw.Gen.Validate Snpfw.Gen.Sha256 Snpfw.Gen.Stage0

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] Snpfw.forRange Snpfw.forFold

variable {V W : UInt64 → Prop}

/-- `fill-handoff` leaves the words the statement asks for, and the C-bit's word as it was. -/
theorem filled {s : St} (hs : Valid V s) (hv : V 0x806000) (size limit : UInt64) :
    Spec (fill_handoff size limit) s (fun _ s' => Fr (In 0x806000 112) s s' ∧
      ∀ i < 14, word s'.mem (handoffAt + 8 * i) = if i = 2 then word s.mem (handoffAt + 16) else
        ([0x130677473, 7, 0, 0x600000, 0x600000, 0x200000, blobAt, size.toNat, limit.toNat, 0x800000, 0x10000, 0x810000, 0x811000, 0x800000] : List Nat).getD i 0)
      (fun _ => False) := by
  have eff : Eff V (In 0x806000 112) (fill_handoff size limit) := by
    have st : ∀ (k : Nat) (a v : UInt64), a.toNat = 0x806000 + 8 * k → k < 14 → Eff V (In 0x806000 112) (Prim.store64 a v) := by
      intro k a v ha hk
      refine .store64 (fun i hi => ?_) fun x hx => ?_
      · have t : (a + .ofNat i).toNat = 0x806000 + 8 * k + i := by rw [UInt64.toNat_add, UInt64.toNat_ofNat', ha]; omega
        refine .inr ⟨?_, .inl (by unfold In; omega)⟩
        have : pageOf (a + .ofNat i) = 0x806000 := by apply UInt64.toNat_inj.mp; rw [page_toNat, t]; show _ = 0x806000; omega
        rw [this]; exact hv
      · have := near hx (by omega); unfold In; omega
    unfold fill_handoff
    refine .bind (st 0 _ _ rfl (by decide)) fun _ => .bind (st 1 _ _ rfl (by decide)) fun _ => .bind (st 3 _ _ rfl (by decide)) fun _ =>
      .bind (st 4 _ _ rfl (by decide)) fun _ => .bind (st 5 _ _ rfl (by decide)) fun _ => .bind (st 6 _ _ rfl (by decide)) fun _ =>
      .bind (st 7 _ _ rfl (by decide)) fun _ => .bind (st 8 _ _ rfl (by decide)) fun _ => .bind (st 9 _ _ rfl (by decide)) fun _ =>
      .bind (st 10 _ _ rfl (by decide)) fun _ => .bind (st 11 _ _ rfl (by decide)) fun _ => .bind (st 12 _ _ rfl (by decide)) fun _ =>
      .bind (st 13 _ _ rfl (by decide)) fun _ => .pure _
  have hm : ∃ s', fill_handoff size limit s = .ok () s' ∧ s'.mem =
      wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr s.mem (.ofNat 0x806000) 0x130677473) (.ofNat 0x806008) 7) (.ofNat 0x806018) ghcb) (.ofNat 0x806020) shared)
        (.ofNat 0x806028) 0x200000) (.ofNat 0x806030) blob) (.ofNat 0x806038) size) (.ofNat 0x806040) limit) (.ofNat 0x806048) work) (.ofNat 0x806050) 0x10000)
        (.ofNat 0x806058) cpuid_page) (.ofNat 0x806060) secrets_page) (.ofNat 0x806068) work := ⟨_, rfl, rfl⟩
  obtain ⟨s', e, hm⟩ := hm
  have f := eff s hs
  unfold Spec
  rw [e] at f ⊢
  refine ⟨f, fun i hi => ?_⟩
  rw [hm]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  clear hm e f eff
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inl =>
    simp only [handoffAt, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false]
    repeat rw [word_wr_ne (by decide) (by decide) (by decide)]
  all_goals
    simp only [handoffAt, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false]
    repeat rw [word_wr_ne (by decide) (by decide) (by decide)]
    rw [word_wr (by decide)]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    try rfl

/-! ## All of it -/

/-- The state the program starts in. -/
structure Begin (s : St) : Prop where
  shared : ∀ x, s.shared x = true ↔ In 0x600000 0x200000 x
  rmp : ∀ p, s.rmp p = true ↔ launched p
  seen : s.seen = []
  trace : s.trace = []

/-- All that has been touched may be, and all that has been validated is the blob's place, page by page. -/
structure Good (s : St) : Prop where
  seen : ∀ a ∈ s.seen, AOK a
  pages : ∃ j, j ≤ 0x6000 ∧ s.trace.filter isPv = (List.range j).map pv

/-- What is in memory at the hand-over, of a run from `s0`. -/
structure Handed (s0 s : St) (size : Nat) : Prop where
  fits : 0 < size ∧ size ≤ 0x6000000
  hash : Spec.Sha256.sha256 (bytesAt s.mem blobAt size) = bytesAt s0.mem 0xFFFFFF00 32
  digest : bytesAt s.mem (handoffAt + 112) 32 = bytesAt s0.mem 0xFFFFFF00 32
  pages : ∀ p, s.rmp p = true ↔ s0.rmp p = true ∨ ∃ j < 16 * ((size + 0xFFFF) / 0x10000), p = pageAt j
  words : ∀ i < 14, word s.mem (handoffAt + 8 * i) = if i = 2 then word s0.mem (handoffAt + 16) else (handoff 0 size).getD i 0
  asked : s.trace.filter isPv = (List.range (16 * ((size + 0xFFFF) / 0x10000))).map pv

/-- A step that asks for no PVALIDATE leaves the PVALIDATEs asked for as they were. -/
theorem Fr.pvs {W : UInt64 → Prop} {s s' : St} (h : Fr W s s') : s'.trace.filter isPv = s.trace.filter isPv := by
  obtain ⟨t, e, ht⟩ := h.trace
  rw [e, List.filter_append, filter_plain ht, List.append_nil]

def theHandover : Ev := .handover 0x806000 0x1000000

theorem Fr.good {s s' : St} (h : Fr W s s') (g : Good s) : Good s' := by
  obtain ⟨l, e, hl⟩ := h.seen
  obtain ⟨t, f, ht⟩ := h.trace
  obtain ⟨j, hj, p⟩ := g.pages
  refine ⟨fun a ha => ?_, j, hj, by rw [f, List.filter_append, filter_plain ht, List.append_nil, p]⟩
  rw [e] at ha
  rcases List.mem_append.mp ha with h | h
  exacts [g.seen a h, hl a h]

theorem Fr.hand {s s' : St} (h : Fr W s s') (g : NoHandover s.trace) : NoHandover s'.trace := by
  obtain ⟨t, f, ht⟩ := h.trace
  intro a b hm; rw [f] at hm
  rcases List.mem_append.mp hm with h | h
  exacts [g a b h, hand_plain ht a b h]

theorem chunks_toNat {size : UInt64} (h : size.toNat ≤ 0x6000000) : ((size + 0xFFFF) >>> (0x10 : UInt64)).toNat = (size.toNat + 0xFFFF) / 0x10000 := by
  rw [UInt64.toNat_shiftRight, UInt64.toNat_add, show (0xFFFF : UInt64).toNat = 0xFFFF from rfl, show (0x10 : UInt64).toNat % 64 = 16 from rfl,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

/-- **The outcome.** -/
theorem outcome {s : St} (b : Begin s) :
    Spec Snpfw.Gen.Stage0.stage0 s (fun _ s' => Good s' ∧ (∃ t, s'.trace = t ++ [theHandover] ∧ NoHandover t) ∧ ∃ size, Handed s s' size)
      (fun s' => Good s' ∧ NoHandover s'.trace) := by
  have g0 : Good s := ⟨by rw [b.seen]; simp, 0, by decide, by rw [b.trace]; rfl⟩
  have n0 : NoHandover s.trace := by rw [b.trace]; intro _ _ h; cases h
  have v0 : Valid (Pages 0) s := fun p hp => (b.rmp p).mpr (by unfold Pages Place In at hp; unfold launched; omega)
  -- the pages shared, the GHCB registered, the directory read and scanned
  let S : UInt64 → Prop := In 0x600000 0x20000
  have light : ∀ {α : Type} {m : M α} {s1 : St} {Q : α → St → Prop}, Fr S s s1 → Eff (Pages 0) S m → (∀ v s2, Fr S s s2 → Q v s2) →
      Spec m s1 Q (fun s' => Good s' ∧ NoHandover s'.trace) := by
    intro α m s1 Q f e hq
    refine (e.spec fun p hp => (congrFun f.rmp p).trans (v0 p hp)).mono (fun v s2 f2 => hq v s2 (f.trans f2)) fun s2 f2 => ?_
    exact ⟨(f.trans f2).good g0, (f.trans f2).hand n0⟩
  unfold Snpfw.Gen.Stage0.stage0
  apply Spec.bind
  refine light (.refl s) (Eff.forRange fun j _ _ => .bind (eff_psc _ _) fun _ => .pure _) fun _ s1 f1 => ?_
  apply Spec.bind
  refine light f1 (eff_ghcb _) fun _ s1 f1 => ?_
  apply Spec.bind
  refine light f1 (eff_dma _ _ fun _ h => h) fun _ s1 f1 => ?_
  apply Spec.bind
  refine light f1 (Eff.forFold fun j x _ hj => eff_scan hj x) fun st s1 f1 => ?_
  obtain ⟨item, size⟩ := st
  dsimp only
  have stop : Good s1 ∧ NoHandover s1.trace := ⟨f1.good g0, f1.hand n0⟩
  refine .check (fun _ => stop) fun hz => .check (fun _ => stop) fun hc => ?_
  have hz : size.toNat ≠ 0 := fun e => by
    rw [beq_eq_false_iff_ne] at hz; exact hz (UInt64.toNat_inj.mp e)
  have hc : size.toNat ≤ 0x6000000 := by
    have := of_decide_eq_false hc
    exact Nat.not_lt.mp fun h => this (UInt64.lt_iff_toNat_lt.mpr h)
  -- the blob's pages
  have hn := chunks_toNat hc
  generalize hchunks : (size + 0xFFFF) >>> (0x10 : UInt64) = chunks at hn ⊢
  have hn6 : chunks.toNat ≤ 0x600 := by omega
  have hs : (chunks <<< (4 : UInt64)).toNat = 16 * chunks.toNat := by
    rw [UInt64.toNat_shiftLeft, show (4 : UInt64).toNat % 64 = 4 from rfl, Nat.shiftLeft_eq]; omega
  have p1 : Vp s1 s1 0 := ⟨fun _ h => .inl h, rfl, rfl, ⟨[], (List.append_nil _).symm, fun _ h => nomatch h⟩, stop.2, by
    obtain ⟨t, e, ht⟩ := f1.trace
    rw [e, b.trace, List.filter_append, filter_plain ht]; rfl, fun _ h => h⟩
  apply Spec.bind
  refine (validated (by omega) p1).mono (fun _ s2 ⟨p2, all⟩ => ?_) fun s2 ⟨j, hj, p2⟩ => ⟨⟨p2.seen_ok stop.1.seen, j, by omega, p2.trace⟩, p2.hand⟩
  rw [hs] at p2 all
  have g2 : Good s2 := ⟨p2.seen_ok stop.1.seen, _, by omega, p2.trace⟩
  have v2 : Valid (Pages chunks.toNat) s2 := by
    intro p hp
    obtain ⟨h0, h | h | h⟩ := hp
    · exact p2.rmp p ((congrFun f1.rmp p).trans ((b.rmp p).mpr ⟨h0, .inl h⟩))
    · exact p2.rmp p ((congrFun f1.rmp p).trans ((b.rmp p).mpr ⟨h0, .inr h⟩))
    · unfold Place In at h
      have := all ((p.toNat - 0x1000000) / 0x1000) (by omega)
      rwa [show pageAt ((p.toNat - 0x1000000) / 0x1000) = p by
        apply UInt64.toNat_inj.mp; rw [pageAt_toNat (by omega)]; omega] at this
  -- the blob
  let T : UInt64 → Prop := fun x => In 0x600000 0x20000 x ∨ Place chunks.toNat x
  have copy : ∀ {α : Type} {m : M α} {s3 : St} {Q : α → St → Prop} {W : UInt64 → Prop}, Good s3 ∧ NoHandover s3.trace → Valid (Pages chunks.toNat) s3 →
      Eff (Pages chunks.toNat) W m → (∀ v s4, Fr W s3 s4 → Q v s4) → Spec m s3 Q (fun s' => Good s' ∧ NoHandover s'.trace) := by
    intro α m s3 Q W g v e hq
    exact (e.spec v).mono hq fun s4 f => ⟨f.good g.1, f.hand g.2⟩
  have keep : ∀ {W : UInt64 → Prop} {s3 s4 : St}, Fr W s3 s4 → Good s3 ∧ NoHandover s3.trace ∧ Valid (Pages chunks.toNat) s3 →
      Good s4 ∧ NoHandover s4.trace ∧ Valid (Pages chunks.toNat) s4 := fun f h =>
    ⟨f.good h.1, f.hand h.2.1, fun p hp => (congrFun f.rmp p).trans (h.2.2 p hp)⟩
  apply Spec.bind
  refine copy ⟨g2, p2.hand⟩ v2 (eff_dma (W := T) _ _ fun _ h => .inl h) fun _ s3 f3 => ?_
  have k3 := keep f3 ⟨g2, p2.hand, v2⟩
  apply Spec.bind
  refine copy ⟨k3.1, k3.2.1⟩ k3.2.2 (Eff.forRange (W := T) fun c _ hc => eff_chunk hn6 hc item size chunks) fun _ s4 f4 => ?_
  have k4 := keep f4 k3
  have f24 := f3.trans f4
  have hsh : s4.shared = s.shared := f24.shared.trans (p2.shared.trans f1.shared)
  have priv : ∀ x, ¬ In 0x600000 0x200000 x → s4.shared x = false := fun x hx => by
    rw [hsh, Bool.eq_false_iff]; exact fun h => hx ((b.shared x).mp h)
  -- its hash
  have hsz : size.toNat ≤ 0x10000 * chunks.toNat := by omega
  have ba : ∀ k : UInt64, k.toNat < size.toNat → (blob + k).toNat = 0x1000000 + k.toNat := fun k hk => by
    rw [UInt64.toNat_add, show (blob : UInt64).toNat = 0x1000000 from rfl]; omega
  have da : ∀ k : UInt64, k.toNat < 32 → (digest + k).toNat = 0x806070 + k.toNat := fun k hk => by
    rw [UInt64.toNat_add, show (digest : UInt64).toNat = 0x806070 from rfl]; omega
  have pg : ∀ x, In 0x806000 0x1000 x → Pages chunks.toNat (pageOf x) := fun x hx => pages_low (.inl (by unfold In at *; omega))
  have es : Eff (Pages chunks.toNat) (In 0x806070 32) (sha256 blob size digest) := eff_sha256
    (fun k hk => by
      have := ba k hk
      exact .inr ⟨pages_place (by unfold Place In; omega), .inr (.inl (by unfold In; omega))⟩)
    (fun k hk => by
      have := da k hk
      exact ⟨.inr ⟨pg _ (by unfold In; omega), .inl (by unfold In; omega)⟩, by unfold In; omega⟩)
  obtain ⟨s5, e5, hdig, -, -, -⟩ := Snpfw.Proofs.Sha256.sha256_correct blob size digest s4 (by omega) (fun j hj => priv _ (by
    unfold In; rw [UInt64.toNat_add, UInt64.toNat_ofNat', show (blob : UInt64).toNat = 0x1000000 from rfl]; omega))
  have f5 := es s4 k4.2.2
  rw [e5] at f5
  replace f5 : Fr (In 0x806070 32) s4 s5 := f5
  have k5 := keep f5 k4
  apply Spec.bind
  unfold Spec
  rw [e5]
  show Spec _ s5 _ _
  -- compared with the ROM's
  have sh5 : ∀ x, ¬ In 0x600000 0x200000 x → s5.shared x = false := fun x hx => (congrFun f5.shared x).trans (priv x hx)
  apply Spec.bind
  refine (compared k5.2.2 ⟨pg 0x806000 (by unfold In; decide), pages_low (x := 0xFFFFF000) (.inr (by unfold In; decide))⟩ (fun x hx => sh5 x (by unfold In at *; omega)) item size chunks).mono
    (fun _ s6 ⟨f6, eq⟩ => ?_) fun s6 f6 => ⟨f6.good k5.1, f6.hand k5.2.1⟩
  have k6 := keep f6 k5
  -- the hand-off, and the jump
  have hl : (blob + (chunks <<< (0x10 : UInt64))).toNat = 0x1000000 + (size.toNat + 0xFFFF) / 0x10000 * 0x10000 := by
    rw [UInt64.toNat_add, shl16 (by omega), hn, show (blob : UInt64).toNat = 0x1000000 from rfl]; omega
  apply Spec.bind
  refine (filled k6.2.2 (pg 0x806000 (by unfold In; decide)) size _).mono (fun _ s7 ⟨f7, words⟩ => ?_) fun _ h => h.elim
  have k7 := keep f7 k6
  -- nothing after the hash was made has changed what it is of, nor the ROM's hash, nor it
  have still : ∀ x, ¬ In 0x806000 112 x → s7.mem x = s5.mem x := fun x hx => (f7.mem x hx).trans (f6.mem x id)
  have rom : ∀ k < 32, s5.mem (.ofNat (0xFFFFFF00 + k)) = s.mem (.ofNat (0xFFFFFF00 + k)) := fun k hk => by
    have t : (UInt64.ofNat (0xFFFFFF00 + k)).toNat = 0xFFFFFF00 + k := by rw [UInt64.toNat_ofNat']; omega
    rw [f5.mem _ (by unfold In; omega), f24.mem _ (by show ¬ (In _ _ _ ∨ Place _ _); unfold Place In; omega), p2.mem, f1.mem _ (by show ¬ In _ _ _; unfold In; omega)]
  have dg : bytesAt s7.mem (handoffAt + 112) 32 = bytesAt s.mem 0xFFFFFF00 32 := by
    unfold bytesAt
    refine List.map_congr_left fun k hk => ?_
    have hk := List.mem_range.mp hk
    rw [still _ (by unfold In handoffAt; rw [UInt64.toNat_ofNat']; omega)]
    exact (eq k hk).trans (rom k hk)
  have msg : ((List.range size.toNat).map fun j => s4.mem (blob + UInt64.ofNat j)) = bytesAt s7.mem blobAt size.toNat := by
    unfold bytesAt
    refine List.map_congr_left fun k hk => ?_
    have hk := List.mem_range.mp hk
    have a : blob + UInt64.ofNat k = .ofNat (blobAt + k) := by rw [UInt64.ofNat_add]; rfl
    have t : (UInt64.ofNat (blobAt + k)).toNat = 0x1000000 + k := by rw [UInt64.toNat_ofNat']; unfold blobAt; omega
    rw [a, still _ (by unfold In; omega), f5.mem _ (by unfold In; omega)]
  have g8 : Good { s7 with trace := s7.trace ++ [theHandover] } := by
    obtain ⟨j, hj, e⟩ := k7.1.pages
    exact ⟨k7.1.seen, j, hj, by show List.filter isPv (s7.trace ++ [theHandover]) = _; rw [List.filter_append, e]; simp [theHandover, isPv]⟩
  refine ⟨g8, ⟨s7.trace, rfl, k7.2.1⟩, size.toNat, ⟨⟨by omega, hc⟩, ?_, dg, fun i => ?_, fun i hi => ?_, ?_⟩⟩
  rotate_left 3
  · show List.filter isPv (s7.trace ++ [theHandover]) = _
    rw [List.filter_append, f7.pvs, f6.pvs, f5.pvs, f24.pvs, p2.trace, ← hn]
    simp [theHandover, isPv]
  · show Spec.Sha256.sha256 (bytesAt s7.mem blobAt size.toNat) = _
    rw [← msg, ← dg]
    have len : ∀ l, (Spec.Sha256.sha256 l).length = 32 := fun l => rfl
    refine List.ext_getElem (by rw [len]; simp [bytesAt]) fun k h1 h2 => ?_
    rw [len] at h1
    have := hdig k h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [len]; exact h1), Option.getD_some] at this
    rw [← this]
    simp only [bytesAt, List.getElem_map, List.getElem_range]
    rw [still _ (by unfold In handoffAt; rw [UInt64.toNat_ofNat']; omega), show digest + UInt64.ofNat k = .ofNat (handoffAt + 112 + k) by rw [UInt64.ofNat_add]; rfl]
  · have r : s7.rmp = s2.rmp := f7.rmp.trans (f6.rmp.trans (f5.rmp.trans f24.rmp))
    rw [r, ← hn]
    constructor
    · intro h
      rcases p2.only i h with h | h
      · exact .inl ((congrFun f1.rmp i).symm.trans h)
      · exact .inr h
    · rintro (h | ⟨j, hj, rfl⟩)
      · exact p2.rmp i ((congrFun f1.rmp i).trans h)
      · exact all j hj
  · show word s7.mem _ = _
    rw [words i hi]
    rw [hl]
    split
    · refine word_congr fun j hj => ?_
      have t : (UInt64.ofNat (handoffAt + 16 + j)).toNat = 0x806010 + j := by rw [UInt64.toNat_ofNat']; unfold handoffAt; omega
      rw [f6.mem _ id, f5.mem _ (by unfold In; omega), f24.mem _ (by show ¬ (In _ _ _ ∨ Place _ _); unfold Place In; omega), p2.mem, f1.mem _ (by show ¬ In _ _ _; unfold In; omega)]
    · rename_i h2
      have : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Stage0.Proofs
