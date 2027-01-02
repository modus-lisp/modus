import A64proof.Proofs.ParkExW
import A64proof.Proofs.TourExColl

/-!
# A whole run in which another thread's cons moves, 5: all is ready for the collection

As `Instance20Ready.lean`, of memory as the two threads have left it: the second one waits in `park`, and its stack from the SP on that it has published there, 64 words, are roots.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoWt
open DemoB (G geo inG hG)
open DemoSt (env s1 readyS1 alls TR tr trF u kL xL kpL koL kA aL aF aT aN xA far free)
attribute [local instance] Gcr.anyLoc

/-- Memory without the flag and the count, and as if nobody waited for the flag. -/
def Mc : Nat → UInt8 := callM (write64 W 0x230130C8 0)
theorem wlLo : ∀ p ∈ WL, p.1 + 8 ≤ 0x50000000 := by decide
/-- The heap and its marks are what they were. -/
theorem hi_same {y : Nat} (h : 0x50000000 ≤ y) : Mc y = s1.mem y := by
  have b : ∀ {a : UInt64}, a.toNat + 8 ≤ 0x50000000 → ¬ Bw a y := fun h' b => by unfold Bw at b; omega
  show write64 (write64 (write64 W 0x230130C8 0) 0x10000FC8 0) 0x10000EE0 0 y = _
  rw [wr_out (by decide) (b (by decide)), wr_out (by decide) (b (by decide)), wr_out (by decide) (b (by decide))]
  exact wrs_out wlL fun ⟨p, hp, q⟩ => by have := wlLo p hp; omega

/-! ## The words -/

set_option maxRecDepth 100000 in
theorem u_eq : useW Mc 0 = u := by
  have : useW Mc 0 = ⟨(useW Mc 0).rb, (useW Mc 0).cb, (useW Mc 0).cpu, (useW Mc 0).da⟩ := rfl
  rw [this, show (useW Mc 0).rb = 0x10000040 by dc, show (useW Mc 0).cb = 0x21000000 by dc, show (useW Mc 0).cpu = 0 by dc, show (useW Mc 0).da = 0x23000000 by dc]; rfl
theorem hb_eq : hbW Mc 0 = 0 := by dc
theorem ac_eq : acW Mc 0 = 0x24000000 := by dc
theorem hk : kws Mc 0 = kL := by show kwL (useW Mc 0) 0 (hbW Mc 0) = _; rw [u_eq, hb_eq]; rfl
theorem hx : xws Mc 0 = xL := by show xwW (useW Mc 0).da (acW Mc 0) 0 ++ xwR (useW Mc 0).da (acW Mc 0) = _; rw [u_eq, ac_eq]; rfl
/-- The others, by memory. -/
abbrev O : Rcx := othAt G Mc 0
/-- The second thread's stack, and the one value in its window. -/
def otL : List Nat := (List.range 64).map (fun i => 0x24FFFE10 + 8 * i) ++ [0x10200098]
theorem act1 : ∀ k, k < 16 → O.act k → k = 1 := by dc
theorem np0 : O.np = 0 := by dc
theorem nA : ¬ O.anA := by unfold Rcx.anA; dc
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
  | ao h _ _ => exact absurd h nA
theorem ko {w : UInt64} (h : O.KO (fun _ => []) [] w) : w ∈ koL := by
  cases h with
  | kp h => exact .tail _ (.tail _ (kp h))
  | ar => dc
  | a0 _ => dc
  | a1 h => exact absurd h nA
theorem oth {c : Nat} (h : O.Oth (fun _ => []) [] c) : c ∈ otL := by
  rcases h with ⟨k, hk, a, h⟩ | ⟨j, hj, _⟩ | ⟨h, _⟩
  · obtain rfl := act1 k hk a
    rcases h with ⟨i, e, l⟩ | ⟨i, hi, e⟩ | ⟨i, hi, _⟩
    · rw [show (O.r (O.rw_ 1 368)).toNat = 0x24FFFE10 by dc] at e
      rw [show (O.r (O.rw_ 1 376)).toNat = 0x25000010 by dc] at l
      exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), e.symm⟩)
    · rw [show (O.at_ (O.win 1)).xn = 1 by dc] at hi
      obtain rfl : i = 0 := by omega
      rw [e]; dc
    · rw [show (O.at_ (O.win 1)).hn = 0 by dc] at hi; exact absurd hi (Nat.not_lt_zero _)
  · rw [np0] at hj; omega
  · exact absurd h nA
/-- All its words from there on are among them. -/
theorem oth_st {i : Nat} (h : i < 64) : O.Oth (fun _ => []) [] (0x24FFFE10 + 8 * i) := .inl ⟨1, by decide, by dc, .inl ⟨i, by rw [show (O.r (O.rw_ 1 368)).toNat = 0x24FFFE10 by dc], by rw [show (O.r (O.rw_ 1 376)).toNat = 0x25000010 by dc]; omega⟩⟩
theorem rw1 {c : Nat} (h : Rw Mc 0 c) : c ∈ fixR := by
  rcases h with h | ⟨i, hi, _⟩ | ⟨i, hi, _⟩
  · exact h
  · rw [show (rootsAt Mc 0).xn = 0 by dc] at hi; exact absurd hi (Nat.not_lt_zero _)
  · rw [show (rootsAt Mc 0).hn = 0 by dc] at hi; exact absurd hi (Nat.not_lt_zero _)

/-! ## They are apart, and the program's -/

theorem wd {w : UInt64} (h : w ∈ xL ++ koL) : WdOk env G w := DemoSt.wd h
/-- The roots that are not on the first thread's stack. -/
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

theorem rdy : Rdy env G Mc 0x50000010 0 :=
  have r := readyS1.toRdy
  { ok := geo
    kept := by
      have k := r.kept
      rw [DemoSt.va1] at k
      exact k.congr geo (fun y h => hi_same (by have := inG h; omega)) fun y h => hi_same (hG h).1
    mine := DemoSt.mine
    pb := r.pb
    b := r.b
    c := r.c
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
    sz := r.sz
    pos := r.pos
    te64 := r.te64
    cv := r.cv
    b7 := r.b7
    al := r.al
    tsp := r.tsp
    sb := by dc
    s0 := by dc
    s1 := r.s1
    s2 := r.s2
    s3 := r.s3
    stk := r.stk
    own := fun a ha hc y hy => by rw [hk] at ha; exact DemoSt.free (aF a (kA ha)) (DemoSt.aT a (kA ha) hc) hy.1 hy.2
    kap := fun a ha => by rw [hk] at ha; have f := aF a (kA ha); exact ⟨by omega, fun y hy => far f hy.2⟩
    ap := by rw [hk]; unfold Ap; dc
    rt := fun c hc => by rw [hk]; exact rt (List.mem_append_left _ (rw1 hc))
    d88 := r.d88
    fix := by have f := r.fix; rw [DemoSt.hk] at f; rw [hk]; exact f }
/-- **When the first thread has waited for all the collection can begin.** -/
theorem ready : ReadyS env G (fun _ => []) [] Mc 0x50000010 0 where
  toRdy := rdy
  on := by dc
  first := by dc
  cpu := by dc
  still := by dc
  sbr := by dc
  wt := by dc
  ar := by rw [ite_eq_right (by dc)]; rfl
  pk j hj := by rw [np0] at hj; omega
  ak h := absurd h nA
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
end DemoWt
end A64proof
