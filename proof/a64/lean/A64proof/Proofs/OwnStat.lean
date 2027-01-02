import A64proof.Proofs.WayIn
import A64proof.Proofs.CollFin

/-!
# The collector's statistics, which any thread may be writing

After the clock has been read for the second time, words 3286 to 3322, the collector counts: how long it took (`0x1000FF18`), how long all of them took (`FF08`), the longest (`FF10`), how many bytes it has moved (`FF28`), how many all of them did (`FF20`).
A thread that collects its own heap does that while others may do the same.  So each load of such a word may find anything, and each store is a step of a `Flow` (`Retry.lean`).

* `Wz`: the four places; at the third one the store is that of the longest time, or, if it was not longer, the one after it.
* `stat_in`: from the clock to the first place.  `stat`: from there to word 3427, where the count goes down (`WayOut.lean`).  Its own word, that it collects, is 0 again.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

def stE : List Nat := [3, 7, 10, 12, 15, 18, 23, 26, 28, 141]
goes_def s3A := Cs.goes finET stE 0 Cs.init []
goes_def s3B := Cs.goes finET stE 4 Cs.init []
goes_def s3C := Cs.goes finET stE 8 Cs.init []
goes_def s3D := Cs.goes finET stE 11 Cs.init []
goes_def s3E := Cs.goes finET stE 13 Cs.init []
goes_def s3F := Cs.goes finET stE 16 Cs.init [true]
goes_def s3G := Cs.goes finET stE 16 Cs.init [false]
goes_def s3H := Cs.goes finET stE 19 Cs.init []
goes_def s3I := Cs.goes finET stE 24 Cs.init []
goes_def s3J := Cs.goes finET stE 27 Cs.init []
goes_def s3K := Cs.goes finET stE 29 Cs.init [true]
touch_def s3AT := Cs.goesT finET stE 0 Cs.init []
touch_def s3BT := Cs.goesT finET stE 4 Cs.init []
touch_def s3CT := Cs.goesT finET stE 8 Cs.init []
touch_def s3DT := Cs.goesT finET stE 11 Cs.init []
touch_def s3ET := Cs.goesT finET stE 13 Cs.init []
touch_def s3FT := Cs.goesT finET stE 16 Cs.init [true]
touch_def s3GT := Cs.goesT finET stE 16 Cs.init [false]
touch_def s3HT := Cs.goesT finET stE 19 Cs.init []
touch_def s3IT := Cs.goesT finET stE 24 Cs.init []
touch_def s3JT := Cs.goesT finET stE 27 Cs.init []
touch_def s3KT := Cs.goesT finET stE 29 Cs.init [true]

section
variable {C : Rcx} {κ : Nat → Ans} {M : Nat → UInt8} {m : A64proof.A} {l l0 : List KEv} {R : Nat → UInt64} {p pc : Nat} {a v : UInt64}

/-- At the first store, at the second; at the third, or at the fourth if it is left out; at the last. -/
inductive Wz | a | b | c | d
/-- At such a store: x16 has the address. -/
def Rcx.A3 (C : Rcx) (p : Nat) (M : Nat → UInt8) (pc : Nat) (a : UInt64) (m : A64proof.A) : Prop := ∃ R, Pt (C.A + 4 * 3286) C.z pc M R m ∧ Kt C p R ∧ R 16 = a
def Rcx.P4 (C : Rcx) (p : Nat) (M : Nat → UInt8) (l0 : List KEv) : Wz → UInt64 → A64proof.A → List KEv → Prop
  | .a, _, m, l => C.A3 p M 7 0x1000FF18 m ∧ l = l0
  | .b, _, m, l => C.A3 p M 12 0x1000FF08 m ∧ l = l0
  | .c, _, m, l => (C.A3 p M 18 0x1000FF10 m ∨ C.A3 p M 23 0x1000FF28 m) ∧ l = l0
  | .d, _, m, l => C.A3 p M 28 0x1000FF20 m ∧ l = l0
/-- At word 3427, its own word being 0. -/
def Rcx.Q4 (C : Rcx) (p : Nat) (M : Nat → UInt8) (l0 : List KEv) (m : A64proof.A) (l : List KEv) : Prop :=
  (∃ R, Pt (C.A + 4 * 3427) C.z 0 (write64 M (C.ea 29) 0) R m ∧ Kt C p R) ∧ l = l0
/-- It has counted itself all the way. -/
def mk4 : Option Wz → UInt64 := fun _ => 1

theorem stat_word {a : UInt64} (h : a = 0x1000FF08 ∨ a = 0x1000FF10 ∨ a = 0x1000FF18 ∨ a = 0x1000FF20 ∨ a = 0x1000FF28) : (∀ y, Bw a y → Shd y) ∧ a.toNat + 8 ≤ 2 ^ 64 ∧ Ap a 0x10000EE0 ∧ Ap a 0x1000FF00 := by
  have q : ∀ y, a.toNat = 0x1000FF08 ∨ a.toNat = 0x1000FF10 ∨ a.toNat = 0x1000FF18 ∨ a.toNat = 0x1000FF20 ∨ a.toNat = 0x1000FF28 → Bw a y → Shd y := fun y h hy => by unfold Bw at hy; unfold Shd; omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨fun y => q y (by decide), by decide, by unfold Ap; decide, by unfold Ap; decide⟩
/-- Such a store leaves the count and the time. -/
theorem Cnt.stat {N : Nat → UInt8} {μ u a : UInt64} (h : a = 0x1000FF08 ∨ a = 0x1000FF10 ∨ a = 0x1000FF18 ∨ a = 0x1000FF20 ∨ a = 0x1000FF28) : Cnt μ N μ (write64 N a u) := by
  obtain ⟨-, l, a1, a2⟩ := stat_word h
  exact ⟨by rw [rd_apart l (by decide) a1.symm], fun ⟨t, q⟩ => ⟨t, (rd_apart l (by decide) a2.symm).trans q⟩⟩

variable [_root_.A64proof.Gcr.Oth]
/-- **The store**, and on. -/
theorem A3.str {t : Nat} {o : Option Wz} (hc : C.FinC) (sh : ∀ y, Shd y → _root_.A64proof.Gcr.Oth.D y) (H : C.A3 p M pc a m) (i : finET[pc]? = some (.str t 16 0)) (ha : a = 0x1000FF08 ∨ a = 0x1000FF10 ∨ a = 0x1000FF18 ∨ a = 0x1000FF20 ∨ a = 0x1000FF28)
    (w : ∀ R m', Pt (C.A + 4 * 3286) C.z (pc + 1) M R m' → Kt C p R → RchK κ C.code C.base m' l (pl (C.P4 p M l0) (C.Q4 p M l0) o v)) :
    Stp _root_.A64proof.Gcr.Oth.D _root_.A64proof.Gcr.Oth.R κ C.code C.base (C.P4 p M l0) (C.Q4 p M l0) mk4 1 v m l := by
  obtain ⟨R, H, k, e⟩ := H
  obtain ⟨s1, s2, -⟩ := stat_word ha
  exact .str (F := _root_.A64proof.Gcr.Oth.F) (t := t) (n := 16) (off := 0) (o := o) (a := a) (hc.e.toRtAx.lies.ins i nofun H.pc) (by rw [H.reg 16 (by decide), e]; exact UInt64.add_zero _) s2 s1 sh
    (w R m.on ⟨by show m.pc + 4 = _; rw [H.pc]; exact pc_next (A := C.A + 4 * 3286) pc, H.reg, H.mem, H.fx⟩ k) fun _ => Cnt.stat ha
/-- **A load**, whatever it finds. -/
theorem any3 {Q : A64proof.A → List KEv → Prop} (hF : _root_.A64proof.Gcr.Oth.F) (hc : C.FinC) (H : Pt (C.A + 4 * 3286) C.z pc M R m) (k : Kt C p R) (i : finET[pc]? = some (.ldr 10 16 0))
    (w : ∀ u m', Pt (C.A + 4 * 3286) C.z (pc + 1) M (upd R 10 u) m' → Kt C p (upd R 10 u) → RchK κ C.code C.base m' l Q) : RchK κ C.code C.base m l Q :=
  .any hF (hc.e.toRtAx.lies.ins i nofun H.pc) fun u => w u _ (H.wn (by decide) u) ⟨k.sp, k.r18, k.r24, k.r25⟩

/-- **From the clock to the first store.** -/
theorem stat_in (hF : _root_.A64proof.Gcr.Oth.F) (hc : C.FinC) (H : Pt (C.A + 4 * 3285) C.z 0 M R m) (k : Kt C p R) (v : UInt64) : RchK κ C.code C.base m l (fun m' l' => ∃ N, C.P4 p M (⟨clkCall false, N⟩ :: l) .a v m' l') := by
  have lt : C.A + 4 * 3286 < 2 ^ 64 := by have := hc.e.top; omega
  refine (RchK.clk9 (κ := κ) (l := l) (m := m) (by rw [H.pc, on (by omega)]; exact hc.t)).bind fun m2 l2 ⟨e2, e3⟩ => ?_
  subst e2; subst e3
  have H2 : Pt (C.A + 4 * 3286) C.z 0 M _ (m.clkret9 (κ l.length)) := (H.clk (κ l.length)).next (by omega)
  refine (segQ s3A s3AT hc.e rfl rfl rfl init_ok H2 nofun off_nil).kt.bind fun m3 l3 ⟨H3, e⟩ => ?_
  subst e
  refine any3 (p := p) hF hc H3 ⟨k.sp, k.r18, k.r24, k.r25⟩ rfl fun u m4 H4 k4 => ?_
  exact (segQ s3B s3BT hc.e rfl rfl rfl init_ok H4 nofun off_nil).kt.mono fun m5 l5 ⟨H5, e⟩ => ⟨m.mem, ⟨_, H5, ⟨k4.sp, k4.r18, k4.r24, k4.r25⟩, rfl⟩, e⟩

/-- **The statistics**, whoever else writes them. -/
theorem stat (hF : _root_.A64proof.Gcr.Oth.F) (hc : C.FinC) (hl : C.Loc) (sh : ∀ y, Shd y → _root_.A64proof.Gcr.Oth.D y) (o : C.Oq) (u9 : Unr (· = 29) C.ea) (h28 : read64 M (C.ea 28) = 0) :
    Flow _root_.A64proof.Gcr.Oth.D _root_.A64proof.Gcr.Oth.R κ C.code C.base (C.P4 p M l0) (C.Q4 p M l0) mk4 := by
  have c23 : ∀ {m : A64proof.A} {l : List KEv} {R : Nat → UInt64}, Pt (C.A + 4 * 3286) C.z 23 M R m → Kt C p R → R 16 = 0x1000FF28 → l = l0 → ∀ v, C.P4 p M l0 .c v m l := fun H k e el v => ⟨.inr ⟨_, H, k, e⟩, el⟩
  intro j v m l hp
  cases j with
  | a =>
    obtain ⟨H, e⟩ := hp
    refine A3.str (o := some .b) hc sh H rfl (.inr (.inr (.inl rfl))) fun R m1 H k => ?_
    refine (segQ s3C s3CT hc.e rfl rfl rfl init_ok H nofun off_nil).kt.bind fun m2 l2 ⟨H2, e2⟩ => ?_
    refine any3 (p := p) hF hc H2 ⟨k.sp, k.r18, k.r24, k.r25⟩ rfl fun u m3 H3 k3 => ?_
    exact (segQ s3D s3DT hc.e rfl rfl rfl init_ok H3 nofun off_nil).kt.mono fun m4 l4 ⟨H4, e4⟩ => ⟨⟨_, H4, ⟨k3.sp, k3.r18, k3.r24, k3.r25⟩, rfl⟩, e4.trans (e2.trans e)⟩
  | b =>
    obtain ⟨H, e⟩ := hp
    refine A3.str (o := some .c) hc sh H rfl (.inl rfl) fun R m1 H k => ?_
    refine (segQ s3E s3ET hc.e rfl rfl rfl init_ok H nofun off_nil).kt.bind fun m2 l2 ⟨H2, e2⟩ => ?_
    refine any3 (p := p) hF hc H2 ⟨k.sp, k.r18, k.r24, k.r25⟩ rfl fun u m3 H3 k3 => ?_
    cases c : (Qn.lt (.x 10) (.x 11)).val (Vl.at (C.A + 4 * 3286) C.z M (upd _ 10 u)) with
    | false => exact (segQ s3F s3FT hc.e rfl rfl rfl init_ok H3 (al_mem c nofun) off_nil).kt.mono fun m4 l4 ⟨H4, e4⟩ => c23 H4 ⟨k3.sp, k3.r18, k3.r24, k3.r25⟩ rfl (e4.trans (e2.trans e)) v
    | true => exact (segQ s3G s3GT hc.e rfl rfl rfl init_ok H3 (al_mem c nofun) off_nil).kt.mono fun m4 l4 ⟨H4, e4⟩ => ⟨.inl ⟨_, H4, ⟨k3.sp, k3.r18, k3.r24, k3.r25⟩, rfl⟩, e4.trans (e2.trans e)⟩
  | c =>
    obtain ⟨H | H, e⟩ := hp
    · refine A3.str (o := some .c) hc sh H rfl (.inr (.inl rfl)) fun R m1 H k => ?_
      exact (segQ s3H s3HT hc.e rfl rfl rfl init_ok H nofun off_nil).kt.mono fun m2 l2 ⟨H2, e2⟩ => c23 H2 ⟨k.sp, k.r18, k.r24, k.r25⟩ rfl (e2.trans e) v
    · refine A3.str (o := some .d) hc sh H rfl (.inr (.inr (.inr (.inr rfl)))) fun R m1 H k => ?_
      refine (segQ s3I s3IT hc.e rfl rfl rfl init_ok H nofun off_nil).kt.bind fun m2 l2 ⟨H2, e2⟩ => ?_
      refine any3 (p := p) hF hc H2 ⟨k.sp, k.r18, k.r24, k.r25⟩ rfl fun u m3 H3 k3 => ?_
      exact (segQ s3J s3JT hc.e rfl rfl rfl init_ok H3 nofun off_nil).kt.mono fun m4 l4 ⟨H4, e4⟩ => ⟨⟨_, H4, ⟨k3.sp, k3.r18, k3.r24, k3.r25⟩, rfl⟩, e4.trans (e2.trans e)⟩
  | d =>
    obtain ⟨H, e⟩ := hp
    refine A3.str (o := none) hc sh H rfl (.inr (.inr (.inr (.inl rfl)))) fun R m1 H k => ?_
    have n28 : (Ex.add (.x 31) (.k 16)).w (Vl.at (C.A + 4 * 3286) C.z M R) = C.ea 28 := by show R 31 + 16 = _; rw [k.sp]; rfl
    have n29 : (Ex.add (.k 268457512) (.x 41)).w (Vl.at (C.A + 4 * 3286) C.z M R) = C.ea 29 := rfl
    have q28 : (Ex.ld (.mem 0) (.add (.x 31) (.k 16)) 8).w (Vl.at (C.A + 4 * 3286) C.z M R) = 0 := (readZ_8 _ _).trans ((congrArg (read64 M) n28).trans h28)
    exact (segQ s3K s3KT hc.e rfl rfl rfl init_ok H (cs_ok hl [(.add (.x 31) (.k 16), 28), (.add (.k 268457512) (.x 41), 29)] [.q (.eq (.ld (.mem 0) (.add (.x 31) (.k 16)) 8) (.k 1)) false] (by decide) (al1 ⟨by decide, n28⟩ (al1 ⟨by decide, n29⟩ nofun))
      (al_mem (q_e (u := 0) (v := 1) false q28 rfl rfl) nofun)) (off_w n29 (o.w 29 (by decide) (by decide)) (off_w n28 (o.w 28 (by decide) (by decide)) off_nil)) (off_w n29 (u9 29 rfl) off_nil)).kt.mono fun m2 l2 ⟨H2, e2⟩ =>
      ⟨⟨_, H2.next (by omega), ⟨k.sp, k.r18, k.r24, k.r25⟩⟩, e2.trans e⟩
end
end A64proof.Gcr
