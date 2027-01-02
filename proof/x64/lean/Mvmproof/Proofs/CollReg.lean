import Mvmproof.Proofs.CollStop

/-!
# A region that is gone through

What the other threads have allocated in regions of their own, and the lock arena if it is not emptied, stays where it is, and its words are roots: all but those of objects of plain bytes.
`Wlk`: which words the walk comes to; it is the marks and the headers before the collection that say so.  `Rcx.GOk`: what is asked of such a region.  `On.walk`: the walk looks at those words.
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Oth]

/-- The walk from `c` to `e` looks at `w`. -/
inductive Wlk (G : Geo) (M : Nat → UInt8) (e : Nat) : Nat → Nat → Prop
  | here {c} : c < e → ¬ Skp G M e c → Wlk G M e c c
  | word {c w} : c < e → ¬ Skp G M e c → Wlk G M e (c + 8) w → Wlk G M e c w
  | over {c w} : c < e → Skp G M e c → Wlk G M e (c + szs M c false) w → Wlk G M e c w

theorem Wlk.lt {G : Geo} {M : Nat → UInt8} {e c w : Nat} (h : Wlk G M e c w) : w < e := by
  induction h with
  | here h _ => exact h
  | word _ _ _ ih => exact ih
  | over _ _ _ ih => exact ih

theorem Wlk.inv {G : Geo} {M : Nat → UInt8} {e c w : Nat} (h : Wlk G M e c w) : c < e ∧ ((¬ Skp G M e c ∧ (w = c ∨ Wlk G M e (c + 8) w)) ∨ (Skp G M e c ∧ Wlk G M e (c + szs M c false) w)) := by
  cases h with
  | here h1 h2 => exact ⟨h1, .inl ⟨h2, .inl rfl⟩⟩
  | word h1 h2 h3 => exact ⟨h1, .inl ⟨h2, .inr h3⟩⟩
  | over h1 h2 h3 => exact ⟨h1, .inr ⟨h2, h3⟩⟩

/-- What is asked of the region from `a` to `e`. -/
structure Rcx.GOk (C : Rcx) (a e : Nat) : Prop where
  a8 : a % 8 = 0
  e8 : e % 8 = 0
  hi : e ≤ 2 ^ 63
  /-- it has marks, and is none of the spaces, the marks or the collector's own words -/
  cov : ∀ x, a ≤ x → x < e → (C.G.pb ≤ x ∧ x < C.G.pe) ∧ ¬ C.G.H x ∧ ¬ C.G.In x ∧ ¬ C.W x ∧ Off C.sp 15 x
  /-- the first word of an object that is no cons does not look like a pointer -/
  hd : ∀ c, a ≤ c → c < e → c % 16 = 0 → bitAt C.M0 C.G.b C.G.pb c = true → bitAt C.M0 C.G.c C.G.pb c = false → ∀ x k, ¬ Isp C.G C.M0 (read64 C.M0 (UInt64.ofNat c)) x k
  /-- no other thread writes there -/
  cO : ∀ x, a ≤ x → x < e → ¬ Oth.D x := by exact fun _ _ _ => id

theorem osz_pos (w : UInt64) : 0 < (osz false w).toNat := by
  have s8 : (w >>> 8).toNat < 2 ^ 56 := by
    have := w.toNat_lt; rw [UInt64.toNat_shiftRight]; show w.toNat >>> 8 < _; rw [Nat.shiftRight_eq_div_pow]; omega
  have ad : ∀ x y : UInt64, x.toNat + y.toNat < 2 ^ 64 → (x + y).toNat = x.toNat + y.toNat := fun x y h => by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h
  have l2 : ((w >>> 8) <<< 2).toNat = (w >>> 8).toNat * 4 := by rw [UInt64.toNat_shiftLeft]; show (w >>> 8).toNat <<< 2 % 2 ^ 64 = _; rw [Nat.shiftLeft_eq]; omega
  have n31 : (31 : UInt64).toNat = 31 := rfl
  have n15 : (15 : UInt64).toNat = 15 := rfl
  have n2 : (2 : UInt64).toNat = 2 := rfl
  have a2 : (w >>> 8 + 2).toNat = (w >>> 8).toNat + 2 := ad _ _ (by omega)
  have l3 : ((w >>> 8 + 2) <<< 3).toNat = (w >>> 8 + 2).toNat * 8 := by rw [UInt64.toNat_shiftLeft]; show (w >>> 8 + 2).toNat <<< 3 % 2 ^ 64 = _; rw [Nat.shiftLeft_eq]; omega
  unfold osz; rw [ite_eq_right (by decide)]
  split
  · rw [hi60, ad _ _ (by omega)]; omega
  split
  · rw [hi60, ad _ _ (by omega)]; omega
  · rw [hi60, ad _ _ (by omega)]; omega

section
variable {C : Rcx} {T : Nat → Prop} {B pc a e c : Nat} {M : Nat → UInt8} {R R' : Nat → UInt64} {st st' : List UInt64} {m m' : X} {L : List Ob} {p : Nat} {t : Rt} {O cl : Nat}

/-- The marks out of the spaces stay. -/
theorem Inv.out {G : Geo} {M0 : Nat → UInt8} {top z : Nat} {S : Nat → Prop} (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) (h1 : G.pb ≤ z) (h2 : z < G.pe) (h : ¬ G.H z) (k : Bool) :
    bitAt M (G.base k) G.pb z = bitAt M0 (G.base k) G.pb z := by
  rw [hI.bit k z h1 h2]
  have : (L.any fun o => (!k || o.k) && decide (gr G.pb o.q = gr G.pb z)) = false := by
    rw [List.any_eq_false]; intro o hol q
    rw [Bool.and_eq_true] at q
    have q := of_decide_eq_true q.2
    have f := (hI.facts ho).2.1 o hol
    have pt := hI.pte hw ho
    have cv := ho.cov o.q (.inr (.inl ⟨by omega, by omega⟩))
    have al := ho.al.2.2.2.2.2.2
    refine h (.inr (.inl ?_))
    unfold gr at q; omega
  rw [this, Bool.or_false]

theorem Rcx.GOk.bits (g : C.GOk a e) (ho : C.Ok) (h : Rs C L p T M) (h1 : a ≤ c) (h2 : c < e) : bitAt M C.G.b C.G.pb c = bitAt C.M0 C.G.b C.G.pb c ∧ bitAt M C.G.c C.G.pb c = bitAt C.M0 C.G.c C.G.pb c :=
  have v := g.cov c h1 h2
  ⟨h.inv.out ho.wf ho.ok v.1.1 v.1.2 v.2.1 false, h.inv.out ho.wf ho.ok v.1.1 v.1.2 v.2.1 true⟩

/-- A header stays. -/
theorem Rcx.GOk.head (g : C.GOk a e) (ho : C.Ok) (h : Rs C L p T M) (h1 : a ≤ c) (h2 : c < e) (h16 : c % 16 = 0) (b1 : bitAt C.M0 C.G.b C.G.pb c = true) (b2 : bitAt C.M0 C.G.c C.G.pb c = false) :
    read64 M (UInt64.ofNat c) = read64 C.M0 (UInt64.ofNat c) := by
  have := g.e8; have := g.hi
  by_cases d : C.D c
  · exact (h.rt c d).2.elim id fun q => q.non (g.hd c h1 h2 h16 b1 b2)
  · refine rd_agree (by omega) fun b h3 h4 => ?_
    have v := g.cov b (by omega) (by omega)
    refine h.rest b (by omega) v.2.1 v.2.2.1 v.2.2.2.1 fun c' hc q => d ?_
    have := (ho.rt c' hc).1
    rw [show c = c' by omega]; exact hc

/-- What the walk asks has the answer it had at first. -/
theorem Rcx.GOk.skp (g : C.GOk a e) (ho : C.Ok) (h : Rs C L p T M) (h1 : a ≤ c) (h2 : c < e) : (Skp C.G M e c ↔ Skp C.G C.M0 e c) ∧ (Skp C.G C.M0 e c → szs M c false = szs C.M0 c false) := by
  obtain ⟨b1, b2⟩ := g.bits ho h h1 h2
  have fin : ∀ n, (c + n = e ∨ (c + n < e ∧ bitAt M C.G.b C.G.pb (c + n) = true)) ↔ (c + n = e ∨ (c + n < e ∧ bitAt C.M0 C.G.b C.G.pb (c + n) = true)) := fun n =>
    or_congr Iff.rfl ⟨fun q => ⟨q.1, (g.bits ho h (by omega) q.1).1.symm.trans q.2⟩, fun q => ⟨q.1, (g.bits ho h (by omega) q.1).1.trans q.2⟩⟩
  have sz : read64 M (UInt64.ofNat c) = read64 C.M0 (UInt64.ofNat c) → szs M c false = szs C.M0 c false := fun q => by unfold szs; rw [q]
  refine ⟨⟨fun q => ?_, fun q => ?_⟩, fun q => sz (g.head ho h h1 h2 q.1.al q.1.start q.1.kind)⟩
  · have w := g.head ho h h1 h2 q.1.al (b1.symm.trans q.1.start) (b2.symm.trans q.1.kind)
    exact ⟨⟨q.1.al, b1.symm.trans q.1.start, b2.symm.trans q.1.kind, by rw [← w]; exact q.1.leaf⟩, by have := (fin _).mp q.2; rwa [sz w] at this⟩
  · have w := g.head ho h h1 h2 q.1.al q.1.start q.1.kind
    exact ⟨⟨q.1.al, b1.trans q.1.start, b2.trans q.1.kind, by rw [w]; exact q.1.leaf⟩, by rw [sz w]; exact (fin _).mpr q.2⟩

theorem On.kx {pc' : Nat} (h : On C T B pc M R st m) (k : Kx R R') (H : Pt B C.sp 15 C.z pc' M R' st' m') : On C T B pc' M R' st' m' :=
  ⟨let ⟨L, p, h1, h2⟩ := h.rs; ⟨L, p, h1, (k 13 (by decide)).trans h2⟩, h.cx.kl k.kl, (k 5 (by decide)).trans h.bp, H⟩

/-- Of nothing. -/
theorem On.walk0 (hw : Walk o t 15 O 11 cl) (hT : CAt C.code C.base B o t) (h : On C T B O M R [] m) {u v : UInt64} (h10 : R 10 = u) (h11 : R 11 = v) (le : v ≤ u) :
    Rch C.code C.base (fun m' => ∃ R', On C T B (O + 401) M R' [] m') m := by
  have q := q_lt (ρ := Vl.at B C.sp M R [] m) (sp := C.sp) (cap := 15) (a := .x 10) (b := .x 11) (u := u) (v := v) h10 h11 false (f1 (UInt64.not_lt.mpr le))
  refine (chk_run hw.e hT h.cx h.pt (al_mem ?_ nofun)).mono fun m1 ⟨R1, k1, _, _, H1⟩ => ⟨R1, h.kx k1 H1⟩
  exact q

/-- **The walk.** -/
theorem On.walk (hw : Walk o t 15 O 11 cl) (hT : CAt C.code C.base B o t) (ho : C.Ok) (hA : B + cl = C.A) (hr : _root_.Mvmproof.Gcp.loc (B + (O + 392)) < 2 ^ 64) (g : C.GOk a e) :
    ∀ (n : Nat) {c : Nat} {T : Nat → Prop} {M : Nat → UInt8} {R : Nat → UInt64} {m : X}, On C T B O M R [] m → R 10 = UInt64.ofNat c → R 11 = UInt64.ofNat e → c % 8 = 0 → a ≤ c → c ≤ 2 ^ 63 → e - c ≤ n →
      (∀ w, Wlk C.G C.M0 e c w → C.D w) → Rch C.code C.base (fun m' => ∃ M' R', On C (fun w => T w ∨ Wlk C.G C.M0 e c w) B (O + 401) M' R' [] m') m
  | n, c, T, M, R, m, h, h10, h11, h8, hac, hc, hn, hd => by
    have e8 := g.e8; have hi := g.hi
    have x : Wx C.code C.base C.A B o t 15 O 11 cl C.G C.sp M R c e := ⟨h.cx, hT, hw, hA, h8, h10, h11, fun x h1 h2 => (g.cov x (by omega) h2).1, fun hl i hi => ⟨(g.cov (c + i) (by omega) (by omega)).2.2.2.2, g.cO (c + i) (by omega) (by omega)⟩, by omega⟩
    by_cases hl : c < e
    · obtain ⟨L, p, h1, h2⟩ := h.rs
      obtain ⟨sk, sz⟩ := g.skp ho h1 hac hl
      refine (wk_round x hl (fun _ => by have := osz_lt (read64 M (UInt64.ofNat c)); unfold szs; omega) h.pt).trans fun m1 ⟨R1, k1, o⟩ => ?_
      rcases o with ⟨s, c10, H1⟩ | ⟨s, c10, c0, H1⟩
      · have s := sk.mp s
        rw [sz s] at c10
        have h16 := szs16 C.M0 c false
        have pos : 0 < szs C.M0 c false := osz_pos _
        have le : c + szs C.M0 c false ≤ e := by have := s.2; omega
        cases n with
        | zero => omega
        | succ n =>
          exact (On.walk hw hT ho hA hr g n (h.kx k1 H1) c10 ((k1 11 (by decide)).trans h11) (by omega) (by omega) (by omega) (by omega) fun w q => hd w (.over hl s q)).mono fun m2 ⟨M2, R2, H2⟩ =>
            ⟨M2, R2, H2.mono fun w q => q.imp id fun q => (q.inv.2.resolve_left fun q => q.1 s).2⟩
      · have s : ¬ Skp C.G C.M0 e c := fun q => s (sk.mpr q)
        have d := hd c (.here hl s)
        have H1' : On C T B cl M R1 [UInt64.ofNat (_root_.Mvmproof.Gcp.loc (B + (O + 392)))] m1 := h.kx k1 (H1.re hA.symm rfl)
        refine (H1'.scan ho hA c0 d (by simp) hr rfl).trans fun m2 ⟨M2, R2, H2, k2, _⟩ => ?_
        refine (wk_next hw hT H2.cx H2.pt).trans fun m3 ⟨R3, k3, c10', H3⟩ => ?_
        have e10 : R3 10 = UInt64.ofNat (c + 8) := by rw [c10', k2 10 (by decide), c10, h10, UInt64.ofNat_add]; rfl
        have e11 : R3 11 = UInt64.ofNat e := ((k3 11 (by decide)).trans (k2 11 (by decide))).trans ((k1 11 (by decide)).trans h11)
        cases n with
        | zero => omega
        | succ n =>
          exact (On.walk hw hT ho hA hr g n (H2.kx k3 H3) e10 e11 (by omega) (by omega) (by omega) (by omega) fun w q => hd w (.word hl s q)).mono fun m2 ⟨M2, R2, H2⟩ =>
            ⟨M2, R2, H2.mono fun w q => q.elim (fun q => .inl (.inl q)) fun q => (q.inv.2.resolve_right fun q => s q.1).2.elim (fun q => .inl (.inr q)) .inr⟩
    · exact (wk_end x (by omega) (by omega) h.pt).mono fun m1 ⟨R1, k1, _, H1⟩ => ⟨_, _, (h.kx k1 H1).mono fun w q => q.elim id fun q => absurd q.inv.1 hl⟩
end
end Mvmproof.Gcp
