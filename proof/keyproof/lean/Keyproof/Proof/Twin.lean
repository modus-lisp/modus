import Keyproof.Proof.Rel

/-! # The step of twins, instruction by instruction -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false

theorem obind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β} (h : x.bind f = some b) :
    ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

theorem zeroBit_of {c : C} {d : Nat} (hl : zeroTests.lookup c.rip = some d) (hb : (List.range 5).map c.fetch = ptestBytes d) :
    zeroBit c = some (decide (c.xmm d = 0)) := by
  simp [zeroBit, hl, hb]

theorem bv_and_not_self (x : V) : (x &&& ~~~x) = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp

theorem bv_and_self (x : V) : (x &&& x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp

theorem u64_add_sub (x y : UInt64) : x + (y - x) = y := by
  rw [UInt64.add_comm, UInt64.sub_add_cancel]

theorem masked_eq_of_eq (c1 c2 : C) (hr : c1.rip = c2.rip) (e : List Acc) : masked c1 e = masked c2 e := by
  simp [masked, hr]

/-- Put, then: what the caller of `put_rel` needs. -/
theorem put_rel' {c1 c2 : C} (h : Rb c1 c2) (next : UInt64) (w : W) (d : Opd) (v : Nat) {c1' : C} {e : List Acc}
    (h1 : c1.put next w d v = some (c1', e)) : ∃ c2', c2.put next w d v = some (c2', e) ∧ Rb c1' c2' := by
  obtain ⟨c2', h2, hr, -, -⟩ := put_rel h next w d v h1
  exact ⟨c2', h2, hr⟩

/-- **One step of twins.** -/
theorem exec_rel (H : Hw) {c1 c2 : C} (h : Rb c1 c2) (hx0 : c1.rip ∈ zr → c1.xmm 0 = c2.xmm 0) (next : UInt64) (ins : I)
    (hp : PubIns c1 next ins) (hzb : zeroBit c1 = zeroBit c2) (hf : ∀ i < 16, c1.fetch i = c2.fetch i)
    {c1' : C} {e1 : List Acc} (h1 : exec H next c1 ins = some (c1', e1)) :
    ∃ c2' e2, exec H next c2 ins = some (c2', e2) ∧ masked c1 e1 = masked c2 e2 ∧ Rb c1' c2' := by
  obtain ⟨rip, reg, x1, fl, m1, ok⟩ := c1
  obtain ⟨rip2, reg2, x2, fl2, m2, ok2⟩ := c2
  obtain ⟨hr, hg, hfl, hok, hmem⟩ := h
  simp only at hr hg hfl hok
  subst hr hg hfl hok
  have h : Rb ⟨rip, reg, x1, fl, m1, ok⟩ ⟨rip, reg, x2, fl, m2, ok⟩ := ⟨rfl, rfl, rfl, rfl, hmem⟩
  have hn := rb_with_rip h next
  have hm := masked_eq_of_eq ⟨rip, reg, x1, fl, m1, ok⟩ ⟨rip, reg, x2, fl, m2, ok⟩ rfl
  cases ins with
  | mov w d s =>
    simp only [exec] at h1 ⊢
    rw [← get_eq hn next w s hp]
    obtain ⟨⟨v, ea⟩, hg, h1⟩ := obind_some h1
    obtain ⟨⟨c3, eb⟩, hq, h1⟩ := obind_some h1
    obtain ⟨c4, hq4, hr4⟩ := put_rel' hn next w d v hq
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨c4, ea ++ eb, by simp [hg, hq4, pure], hm _, hr4⟩
  | lea d a =>
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨_, _, rfl, hm _, rb_set hn _ _⟩
  | alu k w d s =>
    simp only [exec] at h1 ⊢
    rw [← get_eq hn next w d hp.1, ← get_eq hn next w s hp.2]
    obtain ⟨⟨a, ea⟩, hga, h1⟩ := obind_some h1
    obtain ⟨⟨b, eb⟩, hgb, h1⟩ := obind_some h1
    simp only [hga, hgb, Option.bind_eq_bind, Option.bind_some] at h1 ⊢
    generalize aluVal k w a b (H.undef undefAluAf (.ofNat a) (.ofNat b)) = av at h1 ⊢
    obtain ⟨ov, f⟩ := av
    cases ov with
    | none =>
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨_, _, by simp [pure], hm _, rb_flags hn f⟩
    | some v =>
      simp only at h1 ⊢
      obtain ⟨⟨c3, ec⟩, hq, h1⟩ := obind_some h1
      obtain ⟨c4, hq4, hr4⟩ := put_rel' hn next w d v hq
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨c4.flags f, _, by simp [hq4, pure], hm _, rb_flags hr4 f⟩
  | shift k w d n =>
    simp only [exec] at h1 ⊢
    rw [← get_eq hn next w d hp]
    obtain ⟨⟨a, ea⟩, hga, h1⟩ := obind_some h1
    simp only [hga, Option.bind_eq_bind, Option.bind_some] at h1 ⊢
    cases w <;> simp only [reduceCtorEq, if_false, if_true] at h1 ⊢ <;>
    · split at h1
      · rename_i hz
        obtain ⟨⟨c3, ec⟩, hq, h1⟩ := obind_some h1
        obtain ⟨c4, hq4, hr4⟩ := put_rel' hn next _ d a hq
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨c4, _, by simp [hq4, pure, hz], hm _, hr4⟩
      · rename_i hz
        obtain ⟨⟨c3, ec⟩, hq, h1⟩ := obind_some h1
        obtain ⟨c4, hq4, hr4⟩ := put_rel' hn next _ d _ hq
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨_, _, by simp [hq4, pure, hz], hm _, rb_flags hr4 _⟩
  | incdec inc w d =>
    simp only [exec] at h1 ⊢
    rw [← get_eq hn next w d hp]
    obtain ⟨⟨a, ea⟩, hga, h1⟩ := obind_some h1
    simp only [hga, Option.bind_eq_bind, Option.bind_some] at h1 ⊢
    obtain ⟨⟨c3, ec⟩, hq, h1⟩ := obind_some h1
    obtain ⟨c4, hq4, hr4⟩ := put_rel' hn next w d _ hq
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨_, _, by simp [hq4, pure], hm _, rb_flags hr4 _⟩
  | push s =>
    simp only [exec] at h1 ⊢
    obtain ⟨⟨c3, ec⟩, hq, h1⟩ := obind_some h1
    obtain ⟨c4, hq4, hr4, -, -⟩ := st_rel hn _ _ _ hq
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨_, _, by simp [hq4, pure], hm _, rb_set hr4 _ _⟩
  | pop d =>
    simp only [exec] at h1 ⊢
    rw [← ld_eq hn.ok _ _ (fun i hi => hn.mem _ (hp i hi))]
    obtain ⟨⟨v, ea⟩, hg, h1⟩ := obind_some h1
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨_, _, by simp [hg, pure], hm _, rb_set (rb_set hn _ _) _ _⟩
  | call t =>
    simp only [exec] at h1 ⊢
    obtain ⟨⟨c3, ec⟩, hq, h1⟩ := obind_some h1
    obtain ⟨c4, hq4, hr4, -, -⟩ := st_rel hn _ _ _ hq
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨_, _, by simp [hq4, pure], hm _, rb_rip (rb_set hr4 _ _) _⟩
  | ret =>
    simp only [exec] at h1 ⊢
    rw [← ld_eq hn.ok _ _ (fun i hi => hn.mem _ (hp i hi))]
    obtain ⟨⟨v, ea⟩, hg, h1⟩ := obind_some h1
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨_, _, by simp [hg, pure], hm _, rb_rip (rb_set hn _ _) _⟩
  | jmp t =>
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨_, _, rfl, hm _, rb_rip hn _⟩
  | jcc cc t =>
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨_, _, rfl, hm _, rb_rip hn _⟩
  | setcc cc d =>
    simp only [exec] at h1 ⊢
    obtain ⟨c4, hq4, hr4⟩ := put_rel' hn next .b (.reg d) _ h1
    exact ⟨c4, _, hq4, hm _, hr4⟩
  | movdquLd d a =>
    simp only [exec] at h1 ⊢
    obtain ⟨⟨v, ea⟩, hg, h1⟩ := obind_some h1
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨v2, hg2⟩ := ld_shape hn.ok _ _ hg
    refine ⟨_, _, ?_, hm _, rb_setX hn _ _ (BitVec.ofNat 128 v2)⟩
    rw [show C.ea ⟨next, reg, x2, fl, m2, ok⟩ next a = C.ea ⟨next, reg, x1, fl, m1, ok⟩ next a from rfl]
    simp [hg2, pure]
  | movqLd d a =>
    simp only [exec] at h1 ⊢
    obtain ⟨⟨v, ea⟩, hg, h1⟩ := obind_some h1
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨v2, hg2⟩ := ld_shape hn.ok _ _ hg
    refine ⟨_, _, ?_, hm _, rb_setX hn _ _ (BitVec.ofNat 128 v2)⟩
    rw [show C.ea ⟨next, reg, x2, fl, m2, ok⟩ next a = C.ea ⟨next, reg, x1, fl, m1, ok⟩ next a from rfl]
    simp [hg2, pure]
  | movdquSt a s =>
    simp only [exec] at h1 ⊢
    rcases hp with ⟨hsite, hsec⟩ | ⟨hz, rfl⟩
    · obtain ⟨c4, e4, hq4, hme, hr4, -, -⟩ := st_rel_sec hn _ 16 _ ((x2 s).toNat) (fun y hy => by
        have := hsec (y - C.ea ⟨rip, reg, x1, fl, m1, ok⟩ next a).toNat hy
        rwa [UInt64.ofNat_toNat, u64_add_sub] at this) h1
      refine ⟨c4, e4, hq4, ?_, hr4⟩
      simp only [masked, hsite, ite_true]
      exact hme
    · have hx := hx0 hz
      simp only at hx
      rw [hx] at h1
      obtain ⟨c4, hq4, hr4, -, -⟩ := st_rel hn _ _ _ h1
      exact ⟨c4, _, hq4, hm _, hr4⟩
  | xop k d s imm =>
    cases k with
    | ptest =>
      obtain ⟨rfl, hl, hb⟩ := hp
      have z1 := zeroBit_of hl hb
      have hb2 : (List.range 5).map (C.fetch ⟨rip, reg, x2, fl, m2, ok⟩) = ptestBytes d := by
        rw [← hb]; apply List.map_congr_left; intro i hi; exact (hf i (by simp at hi; omega)).symm
      have z2 := zeroBit_of (c := ⟨rip, reg, x2, fl, m2, ok⟩) hl hb2
      rw [z1, z2, Option.some.injEq] at hzb
      have hiff : (x1 d = 0) ↔ (x2 d = 0) := by simpa using hzb
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      refine ⟨_, _, rfl, hm _, ?_⟩
      simp only [bv_and_not_self, bv_and_self, hiff]
      exact rb_flags hn _
    | _ =>
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨_, _, rfl, hm _, rb_setX hn _ _ _⟩
  | pslldq d n =>
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨_, _, rfl, hm _, rb_setX hn _ _ _⟩
  | pmovmskb d s => exact absurd hp (by simp [PubIns])

theorem exec_pxor0 (H : Hw) (next : UInt64) (c : C) {c' : C} {e : List Acc}
    (h : exec H next c (.xop .pxor 0 0 0) = some (c', e)) : c'.xmm 0 = 0 := by
  simp only [exec, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [C.setX]

theorem exec_st_xmm (H : Hw) (next : UInt64) (c : C) (a : Addr) (s : Nat) {c' : C} {e : List Acc}
    (h : exec H next c (.movdquSt a s) = some (c', e)) : c'.xmm = c.xmm := by
  simp only [exec, C.st] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · exact absurd h (by simp)

/-- **A step of twins**, from a state that is `G`. -/
theorem rel_step (H : Hw) {c1 c2 c1' : C} {e1 : List Acc} (hR : R c1 c2) (hg : G H c1) (hzb : zeroBit c1 = zeroBit c2)
    (hk : Known H c1 e1 c1') : ∃ e2 c2', Known H c2 e2 c2' ∧ masked c1 e1 = masked c2 e2 ∧ R c1' c2' := by
  obtain ⟨ins, len, hdec, hpub, hpi, hiz⟩ := hg
  obtain ⟨hd, hok, hx⟩ := hk
  rw [hdec c1.fetch (fun _ _ => rfl)] at hd
  cases hd
  have hf : ∀ i < 16, c1.fetch i = c2.fetch i := by
    intro i hi
    simp only [C.fetch]
    rw [← hR.1.rip]
    exact hR.1.mem _ (hpub i hi)
  obtain ⟨c2', e2, hx2, hm, hrb⟩ := exec_rel H hR.1 hR.2 _ _ hpi hzb hf hx
  refine ⟨e2, c2', ?_, hm, hrb, ?_⟩
  · refine Known.step (ins := ins) (len := len) ?_ ?_ ?_
    · rw [← hR.1.rip]; exact hdec c2.fetch (fun i hi => (hf i hi).symm)
    · intro i hi; rw [← hR.1.rip, ← hR.1.ok]; exact hok i hi
    · rw [← hR.1.rip]; exact hx2
  · intro hz
    rcases hiz c1' e1 hx hz with rfl | ⟨hz0, a, rfl⟩
    · rw [exec_pxor0 H _ _ hx, exec_pxor0 H _ _ hx2]
    · rw [exec_st_xmm H _ _ _ _ hx, exec_st_xmm H _ _ _ _ hx2]
      exact hR.2 hz0

/-- **Two twins in lockstep**, the first on a run the proof follows to its end. -/
theorem lockstep (H : Hw) {T : List (List Acc × C)} :
    ∀ {c1 c2 : C} {t1 t2 : List (List Acc × C)}, Run H (G H) c1 T → ¬ Inside (last c1 T) → Steps H c1 t1 → Steps H c2 t2 →
      t1.length = t2.length → (states c1 t1).map zeroBit = (states c2 t2).map zeroBit → R c1 c2 →
      views c1 t1 = views c2 t2 := by
  induction T with
  | nil =>
    intro c1 c2 t1 t2 _ hout h1 _ hl _ _
    cases h1 with
    | nil => cases t2 with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons hin _ _ => exact absurd hin (by simpa [last_nil] using hout)
  | cons p T ih =>
    intro c1 c2 t1 t2 hT hout h1 h2 hl hz hR
    obtain ⟨e0, c0⟩ := p
    cases hT with
    | cons hin hg hk hT' =>
      cases h1 with
      | nil => cases t2 with
        | nil => rfl
        | cons _ _ => simp at hl
      | @cons _ e1 c1' t1' _ hs1 h1' =>
        cases h2 with
        | nil => simp at hl
        | @cons _ e2 c2' t2' _ hs2 h2' =>
          have hk1 : Known H c1 e1 c1' := by
            cases hs1 with
            | known k => exact k
            | wild hno => exact absurd hk (hno e0 c0)
          obtain ⟨rfl, rfl⟩ := known_det hk1 hk
          simp only [states, List.map_cons, List.cons.injEq] at hz
          obtain ⟨e3, c3, hk3, hm, hR'⟩ := rel_step H hR hg hz.1 hk1
          have hk2 : Known H c2 e2 c2' := by
            cases hs2 with
            | known k => exact k
            | wild hno => exact absurd hk3 (hno e3 c3)
          obtain ⟨rfl, rfl⟩ := known_det hk2 hk3
          have hv : view c1' = view c2' := by simp [view, hR'.1.rip, hR'.1.reg, hR'.1.fl]
          show (masked c1 e1, view c1') :: views c1' t1' = (masked c2 e2, view c2') :: views c2' t2'
          rw [hm, hv, ih hT' (by rwa [last_cons] at hout) h1' h2' (by simpa using hl) (by simpa [states] using hz.2) hR']

end Keyproof.Proof
