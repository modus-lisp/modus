import Stage0.Proofs.Effects
import Snpfw.Gen.Stage0
import Snpfw.Proofs.Sha256

/-!
# What the source does

`source`: `stage0.fw`, as snpfw's front end gives it to Lean (`Gen/Stage0.lean`), from the state the start leaves, for any host.  It
stops, or it hands over a blob with the ROM's hash; and either way it has touched only what it may, and validated each page of the
blob's place at most once.
-/

namespace Stage0.Proofs
open Snpfw Snpfw.Gen.Validate Snpfw.Gen.Sha256 Snpfw.Gen.Stage0

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
-- so that Lean does not run a loop of 65,536 turns to compare two terms
attribute [local irreducible] Snpfw.forRange Snpfw.forFold

variable {V W : UInt64 → Prop}

/-! ## Asking the host -/

theorem eff_ghcb (r : UInt64) : Eff V W (ghcb_msr r) := .bind (.vmgexit r) fun _ => .pure _

theorem eff_psc (g o : UInt64) : Eff V W (psc g o) := by
  unfold psc
  refine .bind (eff_ghcb _) fun _ => ?_
  dsimp only
  exact .check (.check (.pure _))

theorem eff_dma (c n : UInt64) (hw : ∀ x, In 0x600000 0x20000 x → W x) : Eff V W (dma c n) := by
  unfold dma
  refine .bind (.store_shared (by decide) hw) fun _ => ?_
  refine .bind (.store_shared (by decide) hw) fun _ => ?_
  refine .bind (.store_shared (by decide) hw) fun _ => ?_
  refine .bind (.store_shared (by decide) hw) fun _ => ?_
  refine .bind (.store_shared (by decide) hw) fun _ => ?_
  refine .bind (.store_shared (by decide) hw) fun _ => ?_
  refine .bind (.store_shared (by decide) hw) fun _ => ?_
  refine .bind (.store_shared (by decide) hw) fun _ => ?_
  refine .bind (.store_shared (by decide) hw) fun _ => ?_
  exact .bind (eff_ghcb _) fun _ => .pure _

theorem load_shared {a : UInt64} (h : In 0x600000 0x20000 a) : Eff V W (Prim.load8 a) := .load8 (.inl h)

theorem eff_load_be32 {a : UInt64} (h : In 0x600000 0x1FFC0 a) : Eff V W (load_be32 a) := by
  have k : ∀ i : UInt64, i.toNat < 0x40 → In 0x600000 0x20000 (a + i) := fun i hi => by
    unfold In at *; rw [UInt64.toNat_add]; omega
  unfold load_be32
  exact .bind (load_shared (by unfold In at *; omega)) fun _ => .bind (load_shared (k 1 (by decide))) fun _ =>
    .bind (load_shared (k 2 (by decide))) fun _ => .bind (load_shared (k 3 (by decide))) fun _ => .pure _

theorem eff_names_blob {e : UInt64} (h : In 0x600000 0x1FFC0 e) : Eff V W (names_blob e) := by
  unfold names_blob
  apply Eff.forFold
  intro j x _ hj
  have hj : j.toNat < 15 := hj
  unfold names_blob.fold1
  refine .bind (load_shared ?_) fun _ => .ite _ (fun _ => .pure _) fun _ => .pure _
  unfold In at *; rw [UInt64.toNat_add, UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl]; omega

theorem shl6 {i : UInt64} (h : i.toNat < 1023) : (i <<< (6 : UInt64)).toNat = 64 * i.toNat := by
  rw [UInt64.toNat_shiftLeft, show (6 : UInt64).toNat % 64 = 6 from rfl, Nat.shiftLeft_eq]; omega

/-- The scan of the file directory. -/
theorem eff_scan {i : UInt64} (h : i.toNat < 1023) (st : UInt64 × UInt64) : Eff V W (stage0.fold2 i st) := by
  have e := shl6 h
  have b : (bounce + 4 : UInt64).toNat = 0x610004 := rfl
  have a1 : ((bounce + 4) + (i <<< (6 : UInt64))).toNat = 0x610004 + 64 * i.toNat := by rw [UInt64.toNat_add, e, b]; omega
  have a2 : ((bounce + 4) + (i <<< (6 : UInt64)) + 4).toNat = 0x610008 + 64 * i.toNat := by
    rw [UInt64.toNat_add, a1, show (4 : UInt64).toNat = 4 from rfl]; omega
  obtain ⟨item, size⟩ := st
  unfold stage0.fold2
  refine .bind (eff_names_blob ?_) fun _ => .ite _ (fun _ => ?_) fun _ => .pure _
  · unfold In; omega
  · exact .bind (eff_load_be32 (by unfold In; omega)) fun _ => .bind (eff_load_be32 (by unfold In; omega)) fun _ => .pure _

/-! ## Reading the blob -/

/-- The blob's place, of `n` chunks of 64 KB. -/
def Place (n : Nat) : UInt64 → Prop := In 0x1000000 (0x10000 * n)

theorem page_toNat (x : UInt64) : (pageOf x).toNat = x.toNat / 4096 * 4096 := by
  unfold pageOf
  have : (x % 0x1000).toNat = x.toNat % 4096 := UInt64.toNat_mod ..
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, this]; omega), this]; omega

/-- The pages validated once the blob's have been: the launch's and those. -/
def Pages (n : Nat) (p : UInt64) : Prop := p.toNat % 4096 = 0 ∧
  ((0xFFFF0000 ≤ p.toNat ∧ p.toNat < 2 ^ 32) ∨ (0x800000 ≤ p.toNat ∧ p.toNat < 0x812000) ∨ Place n p)

theorem pages_place {n : Nat} {x : UInt64} (h : Place n x) : Pages n (pageOf x) := by
  unfold Pages Place In at *; rw [page_toNat]; omega

theorem pages_low {n : Nat} {x : UInt64} (h : In 0x800000 0x12000 x ∨ In 0xFFFF0000 0x10000 x) : Pages n (pageOf x) := by
  unfold Pages Place In at *; rw [page_toNat]; omega

theorem shl16 {c : UInt64} (h : c.toNat < 0x10000) : (c <<< (16 : UInt64)).toNat = 0x10000 * c.toNat := by
  rw [UInt64.toNat_shiftLeft, show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftLeft_eq]; omega

/-- One chunk. -/
theorem eff_chunk {n : Nat} (hn : n ≤ 0x600) {c : UInt64} (hc : c.toNat < n) (item size chunks : UInt64) :
    Eff (Pages n) (fun x => In 0x600000 0x20000 x ∨ Place n x) (stage0.loop3 item size chunks c) := by
  unfold stage0.loop3
  refine .bind (eff_dma _ _ fun x hx => .inl hx) fun _ => .bind ?_ fun _ => .pure _
  apply Eff.forRange
  intro j _ hj
  have hj : j.toNat < 0x10000 := hj
  have e := shl16 (c := c) (by omega)
  have a : (((blob + (c <<< (16 : UInt64))) + j) : UInt64).toNat = 0x1000000 + 0x10000 * c.toNat + j.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add, e, show (blob : UInt64).toNat = 0x1000000 from rfl]; omega
  have hp : Place n ((blob + (c <<< (16 : UInt64))) + j) := by unfold Place In; rw [a]; omega
  unfold stage0.loop4
  refine .bind (load_shared ?_) fun _ => .bind (.store8 (.inr ⟨pages_place hp, .inr ?_⟩) (.inr hp)) fun _ => .pure _
  · unfold In; rw [UInt64.toNat_add, show (bounce : UInt64).toNat = 0x610000 from rfl]; omega
  · unfold Place In at *; omega

/-! ## Validating -/

def isPv : Ev → Bool
  | .pvalidate .. => true
  | _ => false

/-- Page `i` of the blob's place, and the PVALIDATE of it. -/
def pageAt (i : Nat) : UInt64 := .ofNat (0x1000000 + 0x1000 * i)
def pv (i : Nat) : Ev := .pvalidate (pageAt i) 0 1

def NoHandover (t : List Ev) : Prop := ∀ a b, Ev.handover a b ∉ t

/-- Nothing but validating has been done since `s`, and in all the first `i` pages have been asked for. -/
structure Vp (s s' : St) (i : Nat) : Prop where
  only : ∀ p, s'.rmp p = true → s.rmp p = true ∨ ∃ j < i, p = pageAt j
  shared : s'.shared = s.shared
  mem : s'.mem = s.mem
  seen : ∃ l, s'.seen = s.seen ++ l ∧ ∀ a ∈ l, AOK a
  hand : NoHandover s'.trace
  trace : s'.trace.filter isPv = (List.range i).map pv
  rmp : ∀ p, s.rmp p = true → s'.rmp p = true

theorem filter_plain {t : List Ev} (h : ∀ e ∈ t, Plain e) : t.filter isPv = [] := by
  rw [List.filter_eq_nil_iff]
  intro e he hp
  have := h e he
  cases e <;> simp_all [Plain, isPv]

theorem hand_plain {t : List Ev} (h : ∀ e ∈ t, Plain e) : NoHandover t := fun a b hm => h _ hm

theorem pageAt_toNat {i : Nat} (h : i < 0x6000) : (pageAt i).toNat = 0x1000000 + 0x1000 * i := by
  unfold pageAt; rw [UInt64.toNat_ofNat']; omega

theorem Vp.fr {s s1 s2 : St} {i : Nat} (h : Vp s s1 i) (f : Fr (fun _ => False) s1 s2) : Vp s s2 i := by
  obtain ⟨t, e, ht⟩ := f.trace
  have seen : ∃ l, s2.seen = s.seen ++ l ∧ ∀ a ∈ l, AOK a := by
    obtain ⟨l, h1, h2⟩ := h.seen; obtain ⟨l', h1', h2'⟩ := f.seen
    refine ⟨l ++ l', by rw [h1', h1, List.append_assoc], fun a ha => ?_⟩
    rcases List.mem_append.mp ha with h | h
    exacts [h2 a h, h2' a h]
  refine ⟨fun p hp => h.only p ((congrFun f.rmp p).symm.trans hp), f.shared.trans h.shared, funext fun x => (f.mem x id).trans (congrFun h.mem x), seen, ?_, ?_, fun p hp => (congrFun f.rmp p).trans (h.rmp p hp)⟩
  · intro a b hm; rw [e] at hm
    rcases List.mem_append.mp hm with hm | hm
    exacts [h.hand a b hm, hand_plain ht a b hm]
  · rw [e, List.filter_append, filter_plain ht, List.append_nil, h.trace]

theorem Vp.seen_ok {s s' : St} {i : Nat} (h : Vp s s' i) (g : ∀ a ∈ s.seen, AOK a) : ∀ a ∈ s'.seen, AOK a := by
  obtain ⟨l, e, hl⟩ := h.seen
  intro a ha; rw [e] at ha
  rcases List.mem_append.mp ha with h | h
  exacts [g a h, hl a h]

theorem validate_step {s s1 : St} {base n : UInt64} (hb : base = blob) {i : UInt64} (hi : i.toNat < 0x6000) (h : Vp s s1 i.toNat) :
    Spec (validate_pages.loop1 base n i) s1 (fun _ s2 => Vp s s2 (i.toNat + 1) ∧ s2.rmp (pageAt i.toNat) = true ∧ ∀ p, s1.rmp p = true → s2.rmp p = true)
      (fun s2 => ∃ j, j ≤ i.toNat + 1 ∧ Vp s s2 j) := by
  have hg : base + i * page_size = pageAt i.toNat := by
    apply UInt64.toNat_inj.mp
    rw [pageAt_toNat hi, hb, UInt64.toNat_add, UInt64.toNat_mul, show (page_size : UInt64).toNat = 0x1000 from rfl, show (blob : UInt64).toNat = 0x1000000 from rfl]; omega
  unfold validate_pages.loop1
  rw [hg]
  dsimp only
  have hp := eff_psc (V := fun _ => False) (W := fun _ => False) (pageAt i.toNat) psc_op_private s1 (fun _ h => h.elim)
  apply Spec.bind
  unfold Spec
  cases hm : psc (pageAt i.toNat) psc_op_private s1 with
  | error e s2 => rw [hm] at hp; exact ⟨_, Nat.le_succ _, h.fr hp⟩
  | ok v s2 =>
    rw [hm] at hp
    have hr : s2.rmp = s1.rmp := hp.rmp
    have h : Vp s s2 i.toNat := h.fr hp
    clear hp hm
    have al : (pageAt i.toNat &&& 0xFFF != 0) = false := by
      have : pageAt i.toNat &&& 0xFFF = 0 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_and, show (0xFFF : UInt64).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, pageAt_toNat hi]
        show _ = 0
        omega
      rw [this]; rfl
    have base : ∀ r : UInt64 → Bool, (∀ p, s2.rmp p = true → r p = true) → (∀ p, r p = true → s2.rmp p = true ∨ p = pageAt i.toNat) →
        Vp s { s2 with nexit := s2.nexit + 1, trace := s2.trace ++ [.pvalidate (pageAt i.toNat) 0 1], rmp := r } (i.toNat + 1) := by
      intro r hr ho
      have only : ∀ p, r p = true → s.rmp p = true ∨ ∃ j < i.toNat + 1, p = pageAt j := fun p hp => by
        rcases ho p hp with h1 | h1
        · rcases h.only p h1 with h2 | ⟨j, hj, h2⟩
          · exact .inl h2
          · exact .inr ⟨j, by omega, h2⟩
        · exact .inr ⟨_, Nat.lt_succ_self _, h1⟩
      refine ⟨only, h.shared, h.mem, h.seen, ?_, ?_, fun p hp => hr p (h.rmp p hp)⟩
      · intro a b hm
        rcases List.mem_append.mp hm with hm | hm
        exacts [h.hand a b hm, by simp at hm]
      · show (s2.trace ++ _).filter isPv = _
        rw [List.filter_append, h.trace, List.range_succ, List.map_append]; rfl
    show Spec _ s2 _ _
    apply Spec.bind
    simp only [Spec, Prim.pvalidate, al, Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ite_false]
    by_cases hc : (s2.host s2.nexit &&& 0xFFFFFFFF != 0) = true
    · simp only [hc, ite_true]
      have : (!(s2.host s2.nexit &&& 0xFFFFFFFF == 0)) = true := hc
      rw [this]
      exact ⟨_, Nat.le_refl _, base _ (fun _ h => h) fun _ h => .inl h⟩
    · simp only [hc, ite_false]
      by_cases hv : (s2.rmp (pageAt i.toNat) == ((1 : UInt64) != 0)) = true
      · simp only [hv, ite_true]
        exact ⟨_, Nat.le_refl _, base _ (fun _ h => h) fun _ h => .inl h⟩
      · simp only [hv, ite_false]
        -- validated; and now the two reads, of the page itself
        have g : ∀ (s3 : St), (∀ p, s2.rmp p = true → s3.rmp p = true) → s3.rmp (pageAt i.toNat) = true → Vp s s3 (i.toNat + 1) →
            Spec (do let _ ← Prim.load8 (pageAt i.toNat); let _ ← Prim.load8 (pageAt i.toNat + (page_size - 1)); pure ()) s3
              (fun _ s2 => Vp s s2 (i.toNat + 1) ∧ s2.rmp (pageAt i.toNat) = true ∧ ∀ p, s1.rmp p = true → s2.rmp p = true) (fun s2 => ∃ j, j ≤ i.toNat + 1 ∧ Vp s s2 j) := by
          intro s3 mono new v
          have pt := pageAt_toNat hi
          have ok : ∀ a : UInt64, 0x1000000 + 0x1000 * i.toNat ≤ a.toNat → a.toNat < 0x1000000 + 0x1000 * i.toNat + 0x1000 → LoadOK (fun p => p = pageAt i.toNat) a := fun a h1 h2 =>
            .inr ⟨by apply UInt64.toNat_inj.mp; rw [page_toNat, pt]; omega, .inr (.inl (by unfold In; omega))⟩
          have e1 : (pageAt i.toNat + (page_size - 1)).toNat = 0x1000000 + 0x1000 * i.toNat + 0xFFF := by
            rw [UInt64.toNat_add, pt, show (page_size - 1 : UInt64).toNat = 0xFFF from rfl]; omega
          have f : Eff (fun p => p = pageAt i.toNat) (fun _ => False) (do let _ ← Prim.load8 (pageAt i.toNat); let _ ← Prim.load8 (pageAt i.toNat + (page_size - 1)); pure ()) :=
            .bind (.load8 (ok _ (by omega) (by omega))) fun _ => .bind (.load8 (ok _ (by omega) (by omega))) fun _ => .pure _
          have f := f s3 (fun p hp => by rw [hp]; exact new)
          exact ⟨v.fr f, (congrFun f.rmp _).trans new, fun p hp => (congrFun f.rmp p).trans (mono p (by rw [hr]; exact hp))⟩
        refine g { s2 with nexit := s2.nexit + 1, trace := s2.trace ++ [.pvalidate (pageAt i.toNat) 0 1], rmp := fun g => if g == pageAt i.toNat then (1 : UInt64) != 0 else s2.rmp g } (fun p hp => ?_) ?_ (base _ (fun p hp => ?_) fun p hp => ?_)
        · show (if _ then _ else _) = true
          split
          exacts [rfl, hp]
        · show (if _ then _ else _) = true
          rw [ite_eq_left (by simp)]; rfl
        · show (if _ then _ else _) = true
          split
          exacts [rfl, hp]
        · rcases Classical.em (p = pageAt i.toNat) with h1 | h1
          · exact .inr h1
          · refine .inl ?_
            have hp : (if (p == pageAt i.toNat) = true then _ else s2.rmp p) = true := hp
            rwa [ite_eq_right (by rw [beq_iff_eq]; exact h1)] at hp

theorem validate_loop {s : St} {base n : UInt64} (hb : base = blob) : ∀ (k : Nat) (i : UInt64) (s1 : St), i.toNat + k ≤ 0x6000 → Vp s s1 i.toNat →
    (∀ j < i.toNat, s1.rmp (pageAt j) = true) →
    Spec (forRange.loop (validate_pages.loop1 base n) k i) s1 (fun _ s2 => Vp s s2 (i.toNat + k) ∧ ∀ j < i.toNat + k, s2.rmp (pageAt j) = true)
      (fun s2 => ∃ j, j ≤ i.toNat + k ∧ Vp s s2 j) := by
  intro k
  induction k with
  | zero => intro i s1 _ h hv; exact ⟨h, hv⟩
  | succ k ih =>
    intro i s1 hk h hv
    have hi := succ_toNat (i := i) (k := k) (by omega)
    apply Spec.bind
    refine (validate_step hb (by omega) h).mono (fun _ s2 ⟨h2, hp, hr⟩ => ?_) fun s2 ⟨j, hj, h2⟩ => ⟨j, by omega, h2⟩
    have := ih (i + 1) s2 (by omega) (by rw [hi]; exact h2) (fun j hj => by
      rcases (by omega : j < i.toNat ∨ j = i.toNat) with h | h
      exacts [hr _ (hv j h), by rw [h]; exact hp])
    rw [hi, Nat.add_assoc, Nat.add_comm 1 k] at this
    exact this

/-- **Each page is asked for once, in order**; and if it does not stop, all of them are validated. -/
theorem validated {s : St} {n : UInt64} (hn : n.toNat ≤ 0x6000) (h : Vp s s 0) :
    Spec (validate_pages blob n) s (fun _ s2 => Vp s s2 n.toNat ∧ ∀ j < n.toNat, s2.rmp (pageAt j) = true) (fun s2 => ∃ j, j ≤ n.toNat ∧ Vp s s2 j) := by
  have := validate_loop (s := s) (n := n) rfl n.toNat 0 s (by show 0 + _ ≤ _; omega) h (fun j hj => by cases hj)
  rw [show (0 : UInt64).toNat + n.toNat = n.toNat by show 0 + _ = _; omega] at this
  unfold validate_pages
  apply Spec.bind
  rw [forRange_eq]
  exact this.mono (fun _ _ h => h) fun _ h => h

end Stage0.Proofs
