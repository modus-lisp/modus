import Mvmproof.Proofs.SiteEndEx

/-!
# The coroutine calls the collector, in the example

Main has switched to the coroutine, as the real `coroutine-transfer` does it (`mt_left`: memory is what it leaves of that of `CoEx.lean`), and waits.  Now the coroutine runs, on its own stack and in its own window; it has a symbol in RBX, a closure and a cons on its stack,
and calls the collector.  `entered`: all is so that `%co-entry` counts on when it is entered.  `now_co`: all is known that the collector needs, main's entry in the coroutines' table with it.
`swept_co`: the collector's code comes back, and with an answer as the coroutines ask.
-/
namespace Mvmproof.Co.SiteEx
open Mvmproof
open Mvmproof.Gcp hiding Rng
open Mvmproof.Co.Ex (M0 PG CA T0 T1 fs1 look force force_eq obs0 va0 vl0 all_ok tr Rng rng rng_iff O_iff vs apart ipW left_s gp)
open Mvmproof.Co.JoinEx (F1 look_app)
attribute [local instance] Gcp.Ex.gca

/-! ## Memory -/

/-- What the transfer writes: the value; who entered the coroutine; main's save area; main's entry in the collector's table; the coroutine's top of stack and window; that it runs; that its entry is free; the lock. -/
def wt : List (Nat × Nat) :=
  [(0x30000018, 84), (CA + 0x2A08, 0), (CA + 0x100, 0x6000FEE8), (CA + 0x118, CA + 0x100), (CA + 0x138, 0x6000FF88), (CA + 0x128, 0x9000),
   (CA + 0x1408, 0x6000FEE8), (CA + 0x1410, T0), (CA + 0x1418, 0), (CA + 0x1420, 0), (CA + 0x1400, 1),
   (PG + 78200, T1), (0x10000058, T1), (PG + 78136, F1), (CA + 8, 1), (CA + 0x1430, 0), (0x10000FC0, 0)]
/-- What is on the stacks: the coroutine's has a closure and a cons, main's the same closure. -/
def wk : List (Nat × Nat) := [(0x6300FF08, 0x41000009), (0x6300FF18, 0x51000061), (0x6000FF00, 0x41000009)]
def Mt (x : Nat) : UInt8 := force x (look (wk ++ (wt ++ Co.Ex.ws)))
/-- Main's transfer. -/
abbrev Ml : Nat → UInt8 := left Co.Ex.G (gp false) 0 2 84 0x6000FEE8 0x6000FF88 ipW M0

/-- Where it differs from memory before. -/
def wr : List (Nat × Nat) := (wk ++ wt).map fun p => (p.1, 8)
theorem mt_out {y : Nat} (h : ¬ Rng wr y) : Mt y = M0 y := by
  unfold Mt M0; rw [force_eq, force_eq, ← List.append_assoc]
  exact look_app fun p hp q => h ⟨(p.1, 8), List.mem_map_of_mem (f := fun p : Nat × Nat => (p.1, 8)) hp, q⟩
theorem mt_rd {a : Nat} (l : a + 8 ≤ 2 ^ 64) (h : apart [(a, 8)] wr = true) : Mvmproof.read64 Mt (UInt64.ofNat a) = Mvmproof.read64 M0 (UInt64.ofNat a) :=
  rd_agree l fun _ h1 h2 => mt_out (Rng.apart ⟨_, List.mem_singleton_self _, h1, h2⟩ h)
theorem wt_ok : (wt.all fun p => (List.range 8).all fun k => force (p.1 + k) fun y => Mt y == Ml y) = true := by decide +kernel
/-- **It is what the transfer leaves**, but for what is on the stacks. -/
theorem mt_left {y : UInt64} (h : ¬ Rng (wk.map fun p => (p.1, 8)) y.toNat) : Mt y.toNat = Ml y.toNat := by
  by_cases q : Rng (wt.map fun p => (p.1, 8)) y.toNat
  · obtain ⟨r, hr, h1, h2⟩ := q
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have := List.all_eq_true.mp (List.all_eq_true.mp wt_ok p hp) (y.toNat - p.1) (List.mem_range.mpr (by dsimp only at h1 h2; omega))
    rw [force_eq, show p.1 + (y.toNat - p.1) = y.toNat by dsimp only at h1; omega] at this
    exact eq_of_beq this
  · refine (mt_out fun w => ?_).trans (wrs_in (W := fun y => Rng (wt.map fun p => (p.1, 8)) y.toNat) q fun p hp i hi => rng_iff.mp ?_).symm
    · unfold wr at w; rw [List.map_append] at w
      exact w.or.elim h q
    · have t : ((trA Co.Ex.G (gp false) 0 2 84 0x6000FEE8 0x6000FF88 ipW ++ trB Co.Ex.G 2).all fun p => (List.range 8).all fun i => rng (wt.map fun p => (p.1, 8)) (p.1 + i.toUInt64).toNat) = true := by decide +kernel
      exact List.all_eq_true.mp (List.all_eq_true.mp t p hp) i (List.mem_range.mpr hi)

/-- But for the value in flight, what is written is no object's, nor in the bitmaps, nor their words. -/
theorem wr_or {y : Nat} (h : Rng hbr y) (n : ¬ Fly y) : Mt y = M0 y := mt_out fun w => by
  have t : apart (wr.filter fun r => !Nat.beq r.1 0x30000018) hbr = true := by decide +kernel
  obtain ⟨r, hr, h1, h2⟩ := w
  by_cases e : r.1 = 0x30000018
  · have : r.2 = 8 := by obtain ⟨p, -, rfl⟩ := List.mem_map.mp hr; rfl
    exact n (by unfold Fly; omega)
  · exact Rng.apart ⟨r, List.mem_filter.mpr ⟨hr, by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact fun q => e (Nat.beq_eq.mp q)⟩, h1, h2⟩ t h
/-- It is written by a switch, or on a stack. -/
theorem wr_vs {y : Nat} (h : Rng wr y) : Rng (tr ++ vs) y := by
  have t : (wr.all fun r => (tr ++ vs).any fun s => Nat.ble s.1 r.1 && Nat.ble (r.1 + r.2) (s.1 + s.2)) = true := by decide +kernel
  obtain ⟨r, hr, h1, h2⟩ := h
  obtain ⟨s, hs, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp t r hr)
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  exact ⟨s, hs, by omega, by omega⟩

/-! ## The coroutine runs -/

theorem all_t : S.All Mt va0 vl0 := by
  refine (all_ok (gc := true)).keep sok true (fun y hy => ?_) fun y ho _ hw => mt_out fun w => ?_
  · rcases hy with hy | ⟨-, x, k, m, h1, h2⟩
    · exact wr_or (Hpx.bmy hy).1 (Hpx.bmy hy).2
    · have o := (obs0.mo x k).mpr m
      obtain ⟨-, h3, h4, -⟩ := Co.Ex.sz_ o
      have := szs16 M0 x k; have := (Co.Ex.o0_ o).2.1
      exact wr_or (Hpx.ob ⟨(0x20000000, 0x40000000), by simp [Co.Ex.ob], by dsimp only; omega, by dsimp only; omega⟩) (by unfold Fly; omega)
  · rcases (wr_vs w).or with w | w
    · exact O_iff.mp ho w
    refine hw true (sok.VW ?_)
    unfold vs at w
    rcases w.or with w | ⟨r, hr, h1, h2⟩
    · exact .inl (Rng.app (.inl w))
    · obtain rfl := List.mem_singleton.mp hr
      have c : (S.c2 + 7).toNat = 0x30000018 := Co.Ex.c2n
      obtain ⟨i, hi, e⟩ := byte_of (x := y) (b := S.c2 + 7) (by rw [UInt64.toNat_sub, c]; have := toNat_lt64 y; dsimp only at h1 h2; omega)
      exact .inr (.inl ⟨i, hi, .inl e⟩)
/-- In the collector's table main waits; no other. -/
theorem tab_t : S.Tab true Mt := fun x hx => by
  have t : ∀ k, k < 64 → k = 0 ∨ readZ Mt (shrW (Co.Ex.G.scan (UInt64.ofNat (2 * k))) 1) 8 = 0 := by decide +kernel
  have w : parOf (shrW (Co.Ex.G.scan (Co.Ex.idn false)) 1) (shrW (Co.Ex.G.scan (Co.Ex.idn false) + 16) 1) (shrW (Co.Ex.G.scan (Co.Ex.idn false) + 32) 1) 0x60000118 (Co.Ex.G.top (Co.Ex.idn false)) Mt = some 0x6000FEE8 ∧
      readZ Mt (shrW (Co.Ex.G.scan 0 + 48) 1) 8 = 0 ∧ readZ Mt (shrW (Co.Ex.G.scan 0 + 64) 1) 8 = 0 := by decide +kernel
  have e : x = UInt64.ofNat (2 * (x.toNat / 2)) := by
    have := hx.1; have := hx.2
    exact u64_eq (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
  rcases t (x.toNat / 2) (by have := hx.2; omega) with q | q
  · rw [q] at e; subst e
    exact .inr ⟨false, nofun, rfl, ⟨0x6000FEE8, w.1⟩, w.2.1, w.2.2⟩
  · exact .inl (by rw [← e] at q; exact q)
/-- **All is so that the coroutine counts on when it is entered**: main is there to go back to, and what the switch does not write is as it was. -/
theorem entered : S.In true Mt va0 vl0 where
  ok := sok
  all := all_t
  cur := ⟨by show readZ Mt Co.Ex.G.cur 8 = shrW 2 1; decide +kernel, by show readZ Mt Co.Ex.G.rtop 8 = shrW (shlW (Co.Ex.G.top 2) 1) 1; decide +kernel, tab_t⟩
  val := ⟨by show readZ Mt (0x30000011 + 7) 8 ≠ 195932341; decide +kernel, .of (by show readZ Mt (0x30000011 + 7) 8 &&& 15 ≠ 15; decide +kernel)⟩
  q _ := ⟨⟨rfl, fun _ _ h => h⟩, by decide +kernel, by decide +kernel, fun y h => mt_out fun w => h ((wr_vs w).or.elim (fun w => Rng.app (.inl w)) fun w => Rng.app (.inr (Rng.app (.inr (Rng.app (.inr w)))))), by decide⟩
  bd k := fun _ => ⟨by decide +kernel, by decide +kernel⟩

/-! ## Its call of the collector -/

/-- The machine: RSP on the coroutine's stack, FS its window, the closure in RBX. -/
def mt : X where
  rip := 0x1EFFFFB
  reg p := if p = 4 then 0x6300FF00 else if p = 12 then va0 else if p = 14 then vl0 else if p = 15 then nilWord else if p = 3 then 0x41000009 else 0
  zf := false
  sf := false
  cf := false
  of := false
  mem := Mt
  fs := fs1
  gs := 0x66000000
/-- What it knows. -/
def rt : Roots := ⟨fun i => if i = 12 then some va0 else if i = 14 then some vl0 else if i = 15 then some nilWord else if i = 3 then some 0x41000009 else none, fun w => w = 0x41000009 ∨ w = 0x51000061⟩
theorem chk_t : S.Chk true rt Mt := ⟨S.e, va0, vl0, sok, all_t, entered.cur, entered.bd, rfl, rfl, rfl⟩
theorem vt_t (j : Bool) : S.Y.V j Mt := Co.Ex.vt_ (by decide +kernel) j
theorem evok_t : EvOk S.Y.O (S.Y.stk true) (S.Y.fs true) (S.Y.V true) (.gc rt Mt (S.sb true)) (.gc mt) := by
  refine ⟨fun p w h => ?_, fun _ _ => rfl, rfl, by show 0x63000000 ≤ (0x6300FF00 : UInt64).toNat ∧ (0x6300FF00 : UInt64).toNat < 0x63010008; decide, fun w h => ?_, by decide, vt_t _⟩
  · have h : (if p = 12 then some va0 else if p = 14 then some vl0 else if p = 15 then some nilWord else if p = 3 then some 0x41000009 else none) = some w := h
    iterate 4
      split at h
      · rename_i e; subst e; exact ⟨by decide, Option.some.inj h⟩
    exact absurd h nofun
  · rcases h with rfl | rfl
    · exact ⟨0x6300FF08, by decide, by decide, by show 0x63000000 ≤ (0x6300FF08 + 7 : UInt64).toNat ∧ (0x6300FF08 + 7 : UInt64).toNat < 0x63010008; decide, by decide +kernel⟩
    · exact ⟨0x6300FF18, by decide, by decide, by show 0x63000000 ≤ (0x6300FF18 + 7 : UInt64).toNat ∧ (0x6300FF18 + 7 : UInt64).toNat < 0x63010008; decide, by decide +kernel⟩
theorem hpx_t : Hpx 0xC8010000 mt := ⟨by decide, by decide, fun _ => wr_or, by decide +kernel⟩
/-- **All is known that the collector needs.** -/
theorem now_co : ∃ d, Now S K d true mt :=
  Now.of site tie sok Co.Ex.Y_ok rfl chk_t evok_t (fun j hj => by cases j <;> first | exact absurd rfl hj | exact ⟨by decide +kernel, vt_t _⟩) rfl fun d h => by
    obtain rfl := h.uniq (show Cwd K.toCs0 (dl 0xC8010000) Mt from all_t.2.cg rfl) (by decide) (by decide)
    exact need_ hpx_t
/-- **Its code comes back, and with an answer as the coroutines ask.** -/
theorem swept_co : Reaches Ex3.code Ex3.E0 (fun m' => ∃ a, S.Y.Coll true mt a ∧ m' = mt.swept a m') (Gcp.called mt) := by
  obtain ⟨d, w⟩ := now_co
  obtain rfl := w.c.uniq (show Cwd K.toCs0 (dl 0xC8010000) Mt from all_t.2.cg rfl) (by decide) (by decide)
  have c := JoinEx.inCode.same (C' := K.coll S Ex3.code Ex3.E0 Ex3.A (dl 0xC8010000) mt) rfl rfl rfl
  exact ((w.held (by decide) ⟨fun q => absurd q (by decide), fun q => absurd q (by decide)⟩).swept c.parts c.swap c.ent c.at_ c.tab sok Co.Ex.Y_ok rfl (cols w tie) chk_t evok_t).sure (fits_ hpx_t)
end Mvmproof.Co.SiteEx
