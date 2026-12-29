import A64proof.Proofs.Instance20Base

/-!
# A program that collects while another thread is stopped: all is ready at the check
-/
namespace A64proof
namespace DemoSt
open Mvmproof Gcr
open Demo (nil back)
open DemoB (G geo inG hG)
attribute [local instance] anyLoc

/-- A list looked through: `decide` by itself would look at every word there is. -/
theorem alls {l : List UInt64} {p : UInt64 → Prop} [DecidablePred p] (h : (l.all fun a => decide (p a)) = true) : ∀ a ∈ l, p a := fun a ha => of_decide_eq_true (List.all_eq_true.mp h a ha)
theorem rm1 : Rm G (B0.s.reg 17).toNat (sizeA B0.s o1) := ⟨by dc⟩
theorem kept1 : Kept G s1.mem (s1.reg 17).toNat :=
  kept0.opM (o := o1) (s := B0.s) geo cfgs rfl k1 st1 rm1 (by show ¬ Fwd G (84 : UInt64).toNat; unfold Fwd; decide)

/-! ## The words -/

/-- Which block it is; where the band is. -/
def u : Use := ⟨0x10000040, 0x21000000, 0, 0x23000000⟩
theorem u_eq : useW s1.mem 0 = u := by
  have : useW s1.mem 0 = ⟨(useW s1.mem 0).rb, (useW s1.mem 0).cb, (useW s1.mem 0).cpu, (useW s1.mem 0).da⟩ := rfl
  rw [this, show (useW s1.mem 0).rb = 0x10000040 by dc, show (useW s1.mem 0).cb = 0x21000000 by dc, show (useW s1.mem 0).cpu = 0 by dc, show (useW s1.mem 0).da = 0x23000000 by dc]; rfl
theorem hb_eq : hbW s1.mem 0 = 0 := by dc
theorem ac_eq : acW s1.mem 0 = 0x24000000 := by dc
def kL : List UInt64 := kwL u 0 0
def xL : List UInt64 := xwW 0x23000000 0x24000000 0 ++ xwR 0x23000000 0x24000000
theorem hk : kws s1.mem 0 = kL := by show kwL (useW s1.mem 0) 0 (hbW s1.mem 0) = _; rw [u_eq, hb_eq]; rfl
theorem hx : xws s1.mem 0 = xL := by show xwW (useW s1.mem 0).da (acW s1.mem 0) 0 ++ xwR (useW s1.mem 0).da (acW s1.mem 0) = _; rw [u_eq, ac_eq]; rfl

/-- The others, by memory. -/
abbrev O : Rcx := othAt G s1.mem 0
/-- Thread 1's window. -/
def wn : UInt64 := 0x200000
/-- The words that say where the others' roots are, but for the arena's bounds. -/
def kpL : List UInt64 := [0x23013178, 0x23013060, 0x23013058, 0x230130C8, 0x230131F0, 0x230131F8, 0x230131B8, 0x10200090, 0x10200C58] ++ (List.range 16).map fun k => 0x23013168 + UInt64.ofNat (128 * k)
def koL : List UInt64 := 0x23013088 :: 0x2400BC00 :: kpL
/-- Those roots. -/
def otL : List Nat := [0x25000000, 0x25000008, 0x10200098]
theorem act1 : ∀ k, k < 16 → O.act k → k = 1 := by dc
theorem win1 : O.win 1 = wn := by dc
theorem np0 : O.np = 0 := by dc
theorem an0 : ¬ O.anA := by unfold Rcx.anA; dc
theorem kp {w : UInt64} (h : O.KP (fun _ => []) [] w) : w ∈ kpL := by
  have a1 : ∀ {k}, k < 16 → O.act k → ∀ {P : Nat → Prop}, P 1 → P k := fun hk a _ p => act1 _ hk a ▸ p
  cases h with
  | own => dc
  | np => dc
  | bd => dc
  | wt => dc
  | r0 hk => exact (by dc : ∀ k, k < 16 → O.rw_ k 360 ∈ kpL) _ hk
  | r1 hk a => exact a1 hk a (P := fun k => O.rw_ k 368 ∈ kpL) (by dc)
  | r2 hk a => exact a1 hk a (P := fun k => O.rw_ k 376 ∈ kpL) (by dc)
  | r3 hk a => exact a1 hk a (P := fun k => O.rw_ k 312 ∈ kpL) (by dc)
  | w1 hk a => exact a1 hk a (P := fun k => 268435600 + O.win k ∈ kpL) (by dc)
  | w2 hk a z => exact absurd z (a1 hk a (P := fun k => O.win k ≠ 0) (by dc))
  | w3 hk a _ => exact a1 hk a (P := fun k => 268435456 + (O.at_ (O.win k)).hb + 3160 ∈ kpL) (by dc)
  | w4 hk a z => exact absurd z (a1 hk a (P := fun k => ¬ 0 < (O.at_ (O.win k)).hn) (by dc))
  | p0 hj => rw [np0] at hj; omega
  | p1 hj _ => rw [np0] at hj; omega
  | po hj _ _ _ => rw [np0] at hj; omega
  | ao h _ _ => exact absurd h an0
theorem ko {w : UInt64} (h : O.KO (fun _ => []) [] w) : w ∈ koL := by
  cases h with
  | kp h => exact .tail _ (.tail _ (kp h))
  | ar => dc
  | a0 _ => dc
  | a1 h => exact absurd h an0
theorem oth {c : Nat} (h : O.Oth (fun _ => []) [] c) : c ∈ otL := by
  rcases h with ⟨k, hk, a, h⟩ | ⟨j, hj, _⟩ | ⟨h, _⟩
  · obtain rfl := act1 k hk a
    rcases h with ⟨i, e, l⟩ | ⟨i, hi, e⟩ | ⟨i, hi, _⟩
    · rw [show (O.r (O.rw_ 1 368)).toNat = 0x25000000 by dc] at e
      rw [show (O.r (O.rw_ 1 376)).toNat = 0x25000010 by dc] at l
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> subst e <;> decide
    · rw [show (O.at_ (O.win 1)).xn = 1 by dc] at hi
      obtain rfl : i = 0 := by omega
      rw [e]; dc
    · rw [show (O.at_ (O.win 1)).hn = 0 by dc] at hi; exact absurd hi (Nat.not_lt_zero _)
  · rw [np0] at hj; omega
  · exact absurd h an0
/-- Thread 1's words are among them. -/
theorem oth_st : O.Oth (fun _ => []) [] 0x25000008 := .inl ⟨1, by dc, by dc, .inl ⟨1, by dc, by dc⟩⟩
theorem oth_wn : O.Oth (fun _ => []) [] 0x10200098 := .inl ⟨1, by dc, by dc, .inr (.inl ⟨0, by dc, by dc⟩)⟩
theorem rw1 {c : Nat} (h : Rw s1.mem 0 c) : c ∈ fixR := by
  rcases h with h | ⟨i, hi, _⟩ | ⟨i, hi, _⟩
  · exact h
  · rw [show (rootsAt s1.mem 0).xn = 0 by dc] at hi; exact absurd hi (Nat.not_lt_zero _)
  · rw [show (rootsAt s1.mem 0).hn = 0 by dc] at hi; exact absurd hi (Nat.not_lt_zero _)

/-! ## They are apart, and the program's -/

/-- Below the stack. -/
theorem far {a y : Nat} (h : a + 8 ≤ 0x30000000) (h2 : y < a + 8) : ¬ G.H y ∧ ¬ G.In y ∧ ¬ Env.Sb env y :=
  ⟨fun q => by have := hG q; omega, fun q => by have := inG q; omega, fun q => by have q : 0x40000000 ≤ y + 352 ∧ y < 0x40100000 := q; omega⟩
theorem free {a y : Nat} (h : a + 8 ≤ 0x30000000) (d : ∀ r ∈ TR, a + 8 ≤ r.1 ∨ r.2 ≤ a) (h1 : a ≤ y) (h2 : y < a + 8) : env.O (UInt64.ofNat y) := by
  have e : (UInt64.ofNat y).toNat = y := by rw [UInt64.toNat_ofNat']; omega
  refine ⟨.inl (by rw [e]; show y < 0x40000000; omega), fun t => ?_⟩
  obtain ⟨r, hr, t⟩ := tr t
  rw [e] at t; have := d r hr; omega
/-- All the words, but for the config's. -/
def aL : List UInt64 := kL ++ xL ++ koL
theorem aF : ∀ a ∈ aL, a.toNat + 8 ≤ 0x30000000 := alls (by dc)
theorem aT : ∀ a ∈ aL, a ∉ [(0x10000E00 : UInt64), 0x10000E18, 0x10000E40] → ∀ r ∈ TR, a.toNat + 8 ≤ r.1 ∨ r.2 ≤ a.toNat := alls (by dc)
theorem aN : ∀ a ∈ xL ++ koL, a ∉ [(0x10000E00 : UInt64), 0x10000E18, 0x10000E40] := alls (by dc)
theorem kA {a : UInt64} (h : a ∈ kL) : a ∈ aL := List.mem_append_left _ (List.mem_append_left _ h)
theorem xA {a : UInt64} (h : a ∈ xL ++ koL) : a ∈ aL := by unfold aL; rw [List.append_assoc]; exact List.mem_append_right _ h
theorem wd {w : UInt64} (h : w ∈ xL ++ koL) : WdOk env G w := by
  have f := aF w (xA h)
  exact ⟨by omega, fun y hy => ⟨free f (aT w (xA h) (aN w h)) hy.1 hy.2, far f hy.2⟩⟩
/-- The roots that are not on the caller's stack. -/
def rL : List Nat := fixR ++ otL
theorem rF : ∀ c ∈ rL, c % 8 = 0 ∧ c + 8 ≤ 0x30000000 ∧ ∀ r ∈ TR, c + 8 ≤ r.1 ∨ r.2 ≤ c := by dc
theorem rA : ∀ a ∈ aL, ∀ c ∈ rL, c + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ c := alls (by dc)
theorem rt {c : Nat} (h : c ∈ rL) : RtOk env G kL c := by
  obtain ⟨h1, h2, h3⟩ := rF c h
  refine ⟨h1, by omega, fun y y1 y2 => ?_⟩
  obtain ⟨f1, f2, f3⟩ := far h2 y2
  refine ⟨f1, f2, f3, fun a ha b => ?_, fun x e q => ?_⟩
  · have := rA a (kA ha) c h; unfold Bw at b; omega
  · obtain ⟨r, hr, t⟩ := tr (x := x) (q.elim .inl fun q => .inr (.inl q))
    have := h3 r hr; omega

/-! ## The condition holds -/

theorem rdy : Rdy env G s1.mem (s1.reg 17) 0 where
  ok := geo
  kept := kept1
  mine := mine
  pb := by dc
  b := by dc
  c := by dc
  lo := by dc
  ts := by dc
  hi := by dc
  te := by dc
  whB := .inr (by dc)
  cnt := by dc
  sn := by dc
  ft := by dc
  od := by dc
  old := by dc
  fc := by dc
  c88 := by dc
  sz := by decide
  pos := by decide
  te64 := by decide
  cv := by decide
  b7 := by decide
  al := by decide
  tsp := by decide
  sb := by dc
  s0 := by dc
  s1 := by dc
  s2 := by dc
  s3 := by dc
  stk y h1 h2 := by
    have h1 : 0x40000000 ≤ y + 352 := h1
    have h2 : y ≤ 0x40100000 := h2
    exact ⟨fun q => by have := hG q; omega, fun q => by have := inG q; omega, by unfold Gcr.Low; omega⟩
  own a ha hc y hy := by rw [hk] at ha; exact free (aF a (kA ha)) (aT a (kA ha) hc) hy.1 hy.2
  kap a ha := by rw [hk] at ha; have f := aF a (kA ha); exact ⟨by omega, fun y hy => far f hy.2⟩
  ap := by rw [hk]; unfold Ap; dc
  rt c hc := by rw [hk]; exact rt (List.mem_append_left _ (rw1 hc))
  d88 y hy := by
    have h := rF 0x10000D88 (by decide)
    exact free h.2.1 h.2.2 hy.1 hy.2
  fix x hx := by
    obtain ⟨r, hr, t⟩ := tr (x := x) (hx.elim .inl fun q => .inr (.inl q))
    have f := trF r hr
    refine ⟨fun q => by have := hG q; omega, fun q => by have := inG q; omega, fun q => ?_, fun a ha b => ?_⟩
    · have q : 0x40000000 ≤ x.toNat + 352 ∧ x.toNat < 0x40100000 := q; omega
    · rw [hk] at ha
      have n : ∀ a ∈ kL.take 11, a ∉ [(0x10000E00 : UInt64), 0x10000E18, 0x10000E40] := alls (by dc)
      have := aT a (kA (List.mem_of_mem_take ha)) (n a ha) r hr
      unfold Bw at b; omega

/-- **At the check the program has brought about all that a collection for all asks.** -/
theorem readyS1 : ReadyS env G (fun _ => []) [] s1.mem (s1.reg 17) 0 where
  toRdy := rdy
  on := by dc
  first := by dc
  cpu := by dc
  still := by dc
  sbr := by dc
  wt := by dc
  ar := by rw [ite_eq_right (by dc)]; rfl
  pk j hj := by rw [np0] at hj; omega
  ak h := absurd h an0
  tb4 := by dc
  z1 := by unfold Geo.H; decide
  xap := by rw [hk, hx]; unfold Ap; dc
  xO w hw := by rw [hx] at hw; exact wd (List.mem_append_left _ hw)
  kO w hw := by
    have hw := ko hw
    refine ⟨wd (List.mem_append_right _ hw), fun y hy => ⟨fun a ha b => ?_, fun b => ?_⟩⟩
    · rw [hk] at ha
      have := alls ((alls (by dc) : ∀ a ∈ kL.take 11, (koL.all fun w => decide (w.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ w.toNat)) = true) a ha) w hw
      unfold Bw at b hy; omega
    · have := (alls (by dc) : ∀ w ∈ koL, w.toNat + 8 ≤ (0x10000FC8 : UInt64).toNat ∨ (0x10000FC8 : UInt64).toNat + 8 ≤ w.toNat) w hw
      unfold Bw at b hy; omega
  kX w hw y hy a ha b := by
    rw [u_eq, ac_eq] at ha
    have := alls ((alls (by dc) : ∀ a ∈ [u.da + 0x13080, u.da + 0x13088] ++ xwW u.da 0x24000000 0, (kpL.all fun w => decide (w.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ w.toNat)) = true) a ha) w (kp hw)
    unfold Bw at b hy; omega
  rO c hc := by rw [hk]; exact rt (List.mem_append_right _ (oth hc))
  rX c hc y y1 y2 := by
    have hc : c ∈ rL := hc.elim (fun h => List.mem_append_left _ (rw1 h)) fun h => List.mem_append_right _ (oth h)
    refine ⟨fun w hw b => ?_, fun w hw b => ?_⟩
    · rw [hx] at hw; have := rA w (xA (List.mem_append_left _ hw)) c hc; unfold Bw at b; omega
    · have := rA w (xA (List.mem_append_right _ (ko hw))) c hc; unfold Bw at b; omega
  fixS x hx' a ha b := by
    obtain ⟨r, hr, t⟩ := tr (x := x) (hx'.elim .inl fun q => .inr (.inl q))
    rw [u_eq, ac_eq] at ha
    have := (alls (by dc) : ∀ a ∈ [0x10000FC8, u.da + 0x13080, u.da + 0x13088] ++ xwW u.da 0x24000000 0, ∀ r ∈ TR, a.toNat + 8 ≤ r.1 ∨ r.2 ≤ a.toNat) a ha r hr
    unfold Bw at b; omega

end DemoSt
end A64proof
