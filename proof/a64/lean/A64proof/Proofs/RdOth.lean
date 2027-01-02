import A64proof.Proofs.TourColl

/-!
# What a collection asks of memory outlasts what others write

While the first thread waits for the others and looks at the last record, they go on writing where they may: below their SPs, and in the words that are theirs (`Gb.D`).  The collection that then begins is asked `Gb.Rd` of memory as it is at that
moment.  `Gb.Rd.oth`: if it was so, it still is after any such writes.

* `ReadyS.oth`: `ReadyS` goes by the collector's words, by those that say where the others' roots are, and by the heap with its marks.
* `rcxS_oth`: then the run of the collector that begins there is the same one, but for memory; and that is the same but for what was written.
* `Rcx.oth_aw`, `Rcx.oth_fits`: with other memory there, `Aw` and `Fits` stay, if the words of `Lk`, the roots, the heap and the marks are as they were.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-! ## The run is that of SP, memory and the registers -/
section
variable {E : Env} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {M : Nat → UInt8} {code : List UInt32} {base : Nat} {a t : UInt64} {m m' : A64proof.A}
theorem entM_eq (hm : m'.mem = m.mem) (hr : ∀ i, i < 31 → m'.reg i = m.reg i) {C : Rcx} (n : Nat) : entM m' C t n = entM m C t n := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    have e : C.ev m' t n = C.ev m t n := by
      unfold Rcx.ev
      by_cases c : n < 28
      · rw [ite_eq_left c, ite_eq_left c]
        have q : frO.getD n 0 < 31 := (by decide : ∀ n, n < 28 → frO.getD n 0 < 31) n c
        unfold _root_.A64proof.A.rs
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hr _ q
      · rw [ite_eq_right c, ite_eq_right c, hm]
    show write64 (entM m' C t n) _ _ = write64 (entM m C t n) _ _
    rw [ih, e]
/-- **The collector's run is that of SP, memory, TPIDR_EL0 and the registers**, not of where the machine is. -/
theorem rcxS_eq (hs : m'.sp = m.sp) (hm : m'.mem = m.mem) (ht : m'.tp = m.tp) (hq : m'.q = m.q) (hr : ∀ i, i < 31 → m'.reg i = m.reg i) : rcxS E G PL AL m' M code base a t = rcxS E G PL AL m M code base a t := by
  have e0 : ∀ u M0, rcx0 E G m' u code base a M0 = rcx0 E G m u code base a M0 := fun u M0 => by
    unfold rcx0; rw [hs, ht, hq, hr 24 (by decide), hr 18 (by decide)]
  have e1 : ∀ u, rcxM E G m' u code base a t = rcxM E G m u code base a t := fun u => by
    unfold rcxM; rw [e0]; exact entM_eq hm hr 40
  have e2 : rcx E G m' M code base a t = rcx E G m M code base a t := by
    unfold rcx; rw [e1, e0, hs, ht]
  unfold rcxS; rw [e2, hs, hm, ht]
end

/-! ## The same words, in both directions -/
section
variable {C O : Rcx} {PL : Nat → List Ob} {AL : List Ob}
theorem Same.ko (s : Same C O PL AL) {w : UInt64} (h : C.KO PL AL w) : O.KO PL AL w := by
  cases h with
  | kp h => exact .kp (s.toSameP.kp (fun a o ho => ⟨ho, s.anA.mp a⟩) h)
  | ar => rw [s.tb]; exact .ar
  | a0 e => rw [s.tb, s.r _ .ar] at e; rw [s.tb, s.rp _ .bd]; exact .a0 e
  | a1 a => rw [s.tb, s.rp _ .bd]; exact .a1 (s.anA.mp a)
theorem Same.symm (s : Same C O PL AL) : Same O C PL AL where
  cpu := s.cpu.symm
  da := s.da.symm
  rp w h := (s.rp w (s.toSameP.kp (fun a _ ho => ⟨ho, s.anA.mp a⟩) h)).symm
  G := s.G.symm
  r w h := (s.r w (s.ko h)).symm
  bit y h1 h2 := by rw [s.G] at h1 h2 ⊢; exact (s.bit y h1 h2).symm
end

/-! ## The same run, with other memory there -/
section
variable {C : Rcx} {N : Nat → UInt8} {PL : Nat → List Ob} {AL : List Ob} {D U : Nat → Prop}
local notation "𝐍" => C.wi N C.K C.D C.W

/-- These are words that it goes by, or the one that says who waits. -/
theorem Rcx.KP.lk {w : UInt64} (h : C.KP PL AL w) : C.Lk PL AL w ∨ w = C.tb + 200 := by
  cases h with
  | wt => exact .inr rfl
  | own => exact .inl .own
  | np => exact .inl .np
  | bd => exact .inl .bd
  | r0 a => exact .inl (.r0 a)
  | r1 a b => exact .inl (.r1 a b)
  | r2 a b => exact .inl (.r2 a b)
  | r3 a b => exact .inl (.r3 a b)
  | w1 a b => exact .inl (.w1 a b)
  | w2 => exact .inl .kd
  | w3 a b c => exact .inl (.w3 a b c)
  | w4 a b c => exact .inl (.w4 a b c)
  | p0 a => exact .inl (.p0 a)
  | p1 a b => exact .inl (.p1 a b)
  | po a b c d => exact .inl (.po a b c d)
  | ao a b c => exact .inl (.ao a b c)

variable (a : C.Aw D U PL AL) (e : ∀ y, ¬ D y → N y = C.M0 y) (wt : read64 N (C.tb + 200) = C.r (C.tb + 200)) (gk : C.G.Ok)
include a e
theorem Rcx.oth_r {w : UInt64} (h : C.Lk PL AL w) : read64 N w = C.r w := read64_agree fun i hi => e _ (a.k w h i hi)
theorem Rcx.oth_bit (k : Bool) {y : Nat} (h1 : C.G.pb ≤ y) (h2 : y < C.G.pe) : bitAt N (C.G.base k) C.G.pb y = bitAt C.M0 (C.G.base k) C.G.pb y :=
  bitAt_agree (B := C.G.toBm) k h1 h2 fun _ hx => e _ (a.h _ (.inr (.inl hx))).1
include wt in
theorem Rcx.oth_same : Same 𝐍 C PL AL where
  cpu := rfl
  da := rfl
  rp w h := h.lk.elim (Rcx.oth_r a e) fun q => by subst q; exact wt
  G := rfl
  r w h := by
    cases h with
    | kp h => exact h.lk.elim (Rcx.oth_r a e) fun q => by subst q; exact wt
    | ar => exact Rcx.oth_r a e .ar
    | a0 q => exact Rcx.oth_r a e (.a0 q)
    | a1 q => exact Rcx.oth_r a e (.a1 q)
  bit y h1 h2 := Rcx.oth_bit a e true h1 h2
theorem Rcx.oth_hb : (𝐍).hb = C.hb := by
  show (if C.z.1 = 0 then read64 N 268438880 >>> 8 <<< 8 else C.z.1) = if C.z.1 = 0 then C.r 268438880 >>> 8 <<< 8 else C.z.1
  rw [Rcx.oth_r a e .kd]
theorem Rcx.oth_hn : (𝐍).hn = C.hn := by
  unfold Rcx.hn Rcx.hw; rw [Rcx.oth_hb a e]
  by_cases z : C.hb = 0
  · rw [ite_eq_left z, ite_eq_left z]
  · rw [ite_eq_right z, ite_eq_right z]
    exact congrArg (fun w => nn (sarW w 1)) (Rcx.oth_r a e (.kc z))
include wt in
/-- It goes by the same words. -/
theorem Rcx.oth_lk {w : UInt64} (h : (𝐍).Lk PL AL w) : C.Lk PL AL w := by
  have s := Rcx.oth_same a e wt
  have K : ∀ {w}, (𝐍).KP PL AL w → C.KP PL AL w := fun h => s.toSameP.kp (fun a o ho => ⟨ho, s.anA.mp a⟩) h
  cases h with
  | f0 => exact .f0
  | f1 => exact .f1
  | f2 => exact .f2
  | c0 => exact .c0
  | c1 => exact .c1
  | c2 => exact .c2
  | c3 => exact .c3
  | c4 => exact .c4
  | xa h => exact .xa h
  | ks => exact .ks
  | kx => exact .kx
  | kd => exact .kd
  | kc z => rw [Rcx.oth_hb a e] at z ⊢; exact .kc z
  | kb z => rw [Rcx.oth_hn a e] at z; rw [Rcx.oth_hb a e]; exact .kb z
  | own => exact .own
  | np => exact .np
  | bd => exact .bd
  | r0 h => exact .r0 h
  | r1 h b => exact .r1 h ((s.act h).mp b)
  | r2 h b => exact .r2 h ((s.act h).mp b)
  | r3 h b => exact .r3 h ((s.act h).mp b)
  | w1 h b => have b := (s.act h).mp b; rw [s.win h b]; exact .w1 h b
  | w3 h b z => have b := (s.act h).mp b; rw [s.hb h b] at z ⊢; exact .w3 h b z
  | w4 h b z => have b := (s.act h).mp b; rw [s.hn h b] at z; rw [s.hb h b]; exact .w4 h b z
  | p0 h => rw [s.np] at h; rw [s.pw]; exact .p0 h
  | p1 h n => rw [s.np] at h; rw [s.ps h] at n; rw [s.pw]; exact .p1 h n
  | po h n ho k => rw [s.np] at h; rw [s.ps h] at n; exact .po h n ho k
  | ao b ho k => exact .ao (s.anA.mp b) ho k
  | ar => exact .ar
  | a0 z => rw [s.tb, s.r _ .ar] at z; rw [s.tb, s.rp _ .bd]; exact .a0 z
  | a1 b => rw [s.tb, s.rp _ .bd]; exact .a1 (s.anA.mp b)
include gk in
theorem Rcx.oth_isp {w : UInt64} {x : Nat} {k : Bool} (h : Isp C.G N w x k) : Isp C.G C.M0 w x k := by
  have c := gk.cov x (h.src.elim .inl fun q => .inr (.inr q))
  exact ⟨h.eq, h.al, h.src, (Rcx.oth_bit a e false c.1 c.2).symm.trans h.start, (Rcx.oth_bit a e true c.1 c.2).symm.trans h.kind⟩
include gk in
theorem Rcx.oth_sta {x : Nat} {k : Bool} (h : Sta C.G N x k) : Sta C.G C.M0 x k := by
  have c := gk.cov x (h.src.elim .inl fun q => .inr (.inr q))
  exact ⟨h.al, h.src, (Rcx.oth_bit a e false c.1 c.2).symm.trans h.start, (Rcx.oth_bit a e true c.1 c.2).symm.trans h.kind⟩
omit e in
theorem Rcx.oth_d (rt : ∀ c, C.D c → c + 8 < 2 ^ 64) {c : Nat} (e : ∀ y, ¬ D y → N y = C.M0 y) (h : C.D c) : read64 N (UInt64.ofNat c) = read64 C.M0 (UInt64.ofNat c) :=
  rd_agree (by have := rt c h; omega) fun y h1 h2 => by have := a.d c h (y - c) (by omega); rw [show c + (y - c) = y by omega] at this; exact e y this
include wt gk in
/-- **What others write is none of its still.** -/
theorem Rcx.oth_aw (rt : ∀ c, C.D c → c + 8 < 2 ^ 64) : (𝐍).Aw D U PL AL where
  h := a.h
  k w h := a.k w (Rcx.oth_lk a e wt h)
  ar := by
    have q : arW N = arW C.M0 := congrArg (· + 77952) (Rcx.oth_r a e .c0)
    show ∀ i : Nat, i < 16 → ¬ D (arW N + i.toUInt64).toNat
    rw [q]; exact a.ar
  om o h := by
    have s := Rcx.oth_same a e wt
    refine a.om o (h.imp ?_ fun ⟨b, ho⟩ => ⟨s.anA.mp b, ho⟩)
    rintro ⟨j, hj, n, ho⟩
    rw [s.np] at hj; rw [s.ps hj] at n; exact ⟨j, hj, n, ho⟩
  d := a.d
  r c hc x k h := a.r c hc x k (by
    have h : Isp C.G N (read64 N (UInt64.ofNat c)) x k := h
    rw [Rcx.oth_d a rt e hc] at h; exact Rcx.oth_isp a e gk h)
  w := a.w
include gk in
/-- **There still is room.** -/
theorem Rcx.oth_fits (rt : ∀ c, C.D c → c + 8 < 2 ^ 64) (wf : Wf C.G C.M0 C.top) (f : C.Fits) : (𝐍).Fits := by
  have hp : ∀ x k, Sta C.G C.M0 x k → ∀ i, 8 * i + 8 ≤ szs C.M0 x k → read64 N (UInt64.ofNat (x + 8 * i)) = read64 C.M0 (UInt64.ofNat (x + 8 * i)) := fun x k s i hi => by
    have o := (wf.obj x k s).2
    have := wf.hi; have := gk.lim
    exact rd_agree (by omega) fun y h1 h2 => e y (a.h y (.inl (o.elim (fun o => .inl (by omega)) fun o => .inr (.inr (by omega))))).1
  have h0 : ∀ x k, Sta C.G C.M0 x k → read64 N (UInt64.ofNat x) = read64 C.M0 (UInt64.ofNat x) := fun x k s => hp x k s 0 (by have := osz_16 k (read64 C.M0 (UInt64.ofNat x)).toNat; unfold szs; omega)
  have hz : ∀ x k, Sta C.G C.M0 x k → szs N x k = szs C.M0 x k := fun x k s => by unfold szs; rw [h0 x k s]
  refine ⟨f.room.imp id fun h l nd hl => ?_, fun x k i y j s lv h1 h2 h3 => ?_, fun c hc x k h => ?_⟩
  · have hl' : ∀ b ∈ l, Sta C.G C.M0 b.1 b.2 ∧ C.G.live b.1 := fun b hb => ⟨Rcx.oth_sta a e gk (hl b hb).1, (hl b hb).2⟩
    have q := h l nd hl'
    rw [show (l.map fun b => szs (𝐍).M0 b.1 b.2) = l.map fun b => szs C.M0 b.1 b.2 from List.map_congr_left fun b hb => hz _ _ (hl' b hb).1]; exact q
  · have s := Rcx.oth_sta a e gk s
    have h1 : 8 * i < szs N x k := h1
    have h2 : Sw N x k i := h2
    have h3 : Isp C.G N (read64 N (UInt64.ofNat (x + 8 * i))) y j := h3
    rw [hz x k s] at h1
    unfold Sw at h2; rw [h0 x k s] at h2
    have al : szs C.M0 x k % 16 = 0 := by unfold szs osz; repeat' split
                                          all_goals omega
    rw [hp x k s i (by omega)] at h3
    exact f.cls x k i y j s lv h1 h2 (Rcx.oth_isp a e gk h3)
  · have h : Isp C.G N (read64 N (UInt64.ofNat c)) x k := h
    rw [Rcx.oth_d a rt e hc] at h
    exact f.lv c hc x k (Rcx.oth_isp a e gk h)
end

/-! ## What is ready stays ready -/
section
variable {E : Env} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {M M' : Nat → UInt8} {va tp a t : UInt64} {code : List UInt32} {base : Nat} {m : A64proof.A}
local notation "𝐎" => othAt G M tp
local notation "𝐎'" => othAt G M' tp

/-- **Of `M'` the same words are as in `M`**: the collector's, those that say where the others' roots are, and the heap with its marks. -/
structure Ow8 (G : Geo) (PL : Nat → List Ob) (AL : List Ob) (M M' : Nat → UInt8) (tp : UInt64) : Prop where
  k : ∀ x ∈ kws M tp, ∀ y, Bw x y → M' y = M y
  x : ∀ x ∈ xws M tp, ∀ y, Bw x y → M' y = M y
  o : ∀ w, (othAt G M tp).KP PL AL w → ∀ y, Bw w y → M' y = M y
  h : ∀ y, G.H y ∨ G.In y → M' y = M y
  d : ∀ y, Bw 0x10000D88 y → M' y = M y

variable (r : ReadyS E G PL AL M va tp) (e : Ow8 G PL AL M M' tp)
include r e
theorem ReadyS.oth : ReadyS E G PL AL M' va tp :=
  r.keep (r.kept.congr r.ok (fun y h => e.h y (.inr h)) fun y h => e.h y (.inl h)) e.d (fun a h _ => e.k a h) e.x e.o fun _ h1 h2 _ => bitAt_agree (B := G.toBm) true h1 h2 fun x hx => e.h x (.inr hx)
theorem Ow8.kr {x : UInt64} (h : x ∈ kws M tp) : read64 M' x = read64 M x := rd_bytes (r.kap x h).1 (e.k x h)
theorem Ow8.xr {x : UInt64} (h : x ∈ xws M tp) : read64 M' x = read64 M x := rd_bytes (r.xO x h).1 (e.x x h)
theorem Ow8.use : useW M' tp = useW M tp := (r.toRdy.use fun _ _ h _ => e.kr r (List.mem_of_getElem? h)).1
theorem Ow8.hb : hbW M' tp = hbW M tp := by unfold hbW; rw [e.kr r (kwM 27 rfl)]
theorem Ow8.ix {i : Nat} {x : UInt64} (h : (xws M tp ++ [0x10000D88])[i]? = some x) (hi : i < 57) : read64 M' x = read64 M x := by
  rw [List.getElem?_append_left (by rw [lx57 r]; exact hi)] at h; exact e.xr r (List.mem_of_getElem? h)
theorem Ow8.ac : acW M' tp = acW M tp := by unfold acW; rw [e.use r]; exact e.ix r (i := 38) (by rfl) (by decide)
theorem Ow8.ab : read64 M' (acW M tp + 0xBC00) = read64 M (acW M tp + 0xBC00) ∧ read64 M' (acW M tp + 0xBC08) = read64 M (acW M tp + 0xBC08) :=
  ⟨e.ix r (i := 39) (by rfl) (by decide), e.ix r (i := 4) (by rfl) (by decide)⟩
theorem Ow8.ar : Rcx.arU (acW M tp) M' ↔ Rcx.arU (acW M tp) M := by
  have aL : read64 M' 0x10000DC0 = read64 M 0x10000DC0 := e.ix r (i := 37) (by rfl) (by decide)
  have eL : readZ M' 0x10000DC0 4 = readZ M 0x10000DC0 4 := readZ_agree fun i hi => by
    have q : i.toUInt64.toNat = i := Gcr.on (by omega)
    rw [← read64_byte M' 0x10000DC0 i.toUInt64 (by omega), ← read64_byte M 0x10000DC0 i.toUInt64 (by omega), aL]
  unfold Rcx.arU; rw [eL, (e.ab r).1, (e.ab r).2]
/-- So the collector, before it looks at a root, writes the same. -/
theorem Ow8.as {y : Nat} (h : M' y = M y) : (𝐎').M0 y = (𝐎).M0 y := by
  have w : ∀ {N N' : Nat → UInt8} {x v : UInt64}, N' y = N y → write64 N' x v y = write64 N x v y := fun h => by unfold write64; rw [h]
  show asM (useW M' tp).da (acW M' tp) M' y = asM (useW M tp).da (acW M tp) M y
  rw [e.use r, e.ac r]; unfold asM
  by_cases c : Rcx.arU (acW M tp) M
  · rw [ite_eq_left c, ite_eq_left ((e.ar r).mpr c), (e.ab r).1, (e.ab r).2]; exact w (w (w (w h)))
  · rw [ite_eq_right c, ite_eq_right fun q => c ((e.ar r).mp q)]; exact w (w h)
theorem Ow8.same : Same 𝐎' 𝐎 PL AL := by
  have R : ∀ w, (𝐎).KO PL AL w → (𝐎').r w = (𝐎).r w := fun w h => rd_bytes (r.kO w h).1.1 fun y hy => e.as r (by
    cases h with
    | kp h => exact e.o w h y hy
    | ar => exact e.k _ (kwM 24 rfl) y (by rw [show (𝐎).tb + 136 = (useW M tp).da + 0x13088 from tb_136] at hy; exact hy)
    | a0 _ => rw [r.band] at hy; exact e.x _ (List.mem_of_getElem? (i := 39) (by rfl)) y hy
    | a1 _ => rw [r.band] at hy; exact e.x _ (List.mem_of_getElem? (i := 4) rfl) y hy)
  exact { cpu := congrArg Use.cpu (e.use r), da := congrArg Use.da (e.use r), rp := fun w h => R w (.kp h), G := rfl, r := R
          bit := fun y h1 h2 => bitAt_agree (B := G.toBm) true h1 h2 fun x hx => e.as r (e.h x (.inr hx)) }

omit r e in
theorem rcxS_0 : rcxS E G PL AL m M code base a t = (rcx0 E G m (useW M m.tp) code base a (fun _ => 0)).wi
    ((rcx0 E G m (useW M m.tp) code base a (fun _ => 0)).sm (acW M m.tp) m.mem (entM m (rcx0 E G m (useW M m.tp) code base a (fun _ => 0)) t 40))
    (fun y => (∃ w ∈ kws M m.tp, Bw w y) ∨ ∃ w, (othAt G M m.tp).KO PL AL w ∧ Bw w y)
    (fun c => (∃ i, c = m.sp.toNat - 304 + 8 * i ∧ c < E.hi) ∨ Rw M m.tp c ∨ (othAt G M m.tp).Oth PL AL c)
    (fun c => ∃ j, j < 4 ∧ c = ((rcx0 E G m (useW M m.tp) code base a (fun _ => 0)).sw j).toNat) := rfl
omit r e in
/-- What the collector writes before it looks at a root does not go by the rest. -/
theorem sm_oth {C : Rcx} {ac : UInt64} {N N' : Nat → UInt8} {y : Nat} (i : Rcx.arU ac M' ↔ Rcx.arU ac M) (e0 : read64 M' (ac + 0xBC00) = read64 M (ac + 0xBC00)) (e1 : read64 M' (ac + 0xBC08) = read64 M (ac + 0xBC08))
    (q : N' y = N y) : C.sm ac M' N' y = C.sm ac M N y := by
  have w : ∀ {N N' : Nat → UInt8} {x v : UInt64}, N' y = N y → write64 N' x v y = write64 N x v y := fun h => by unfold write64; rw [h]
  have c : C.sC ac N' y = C.sC ac N y := w (w (w (w (w (w (w q))))))
  unfold Rcx.sm
  by_cases c' : Rcx.arU ac M
  · rw [ite_eq_left c', ite_eq_left (i.mpr c'), e0, e1]; exact w (w c)
  · rw [ite_eq_right c', ite_eq_right fun q => c' (i.mp q)]; exact c

/-- **The collector's run that begins with that memory is the same one, but for memory**; and that is the same wherever `M'` is as `M`. -/
theorem rcxS_oth (hm : m.mem = M) (ht : m.tp = tp) :
    ∃ N, rcxS E G PL AL { m with mem := M' } M' code base a t = (rcxS E G PL AL m M code base a t).wi N (rcxS E G PL AL m M code base a t).K (rcxS E G PL AL m M code base a t).D (rcxS E G PL AL m M code base a t).W ∧
      ∀ y, M' y = M y → N y = (rcxS E G PL AL m M code base a t).M0 y := by
  subst hm; subst ht
  have w : ∀ {N N' : Nat → UInt8} {x v v' : UInt64} {y : Nat}, N' y = N y → v' = v → write64 N' x v' y = write64 N x v y := fun h g => by subst g; unfold write64; rw [h]
  have u := e.use r
  have s := e.same r
  have hk : kws M' m.tp = kws m.mem m.tp := by show kwL _ _ _ = _; rw [u, e.hb r]
  have n0 : ∀ n, n ≤ 40 → ∀ y, M' y = m.mem y →
      entM { m with mem := M' } (rcx0 E G m (useW m.mem m.tp) code base a (fun _ => 0)) t n y = entM m (rcx0 E G m (useW m.mem m.tp) code base a (fun _ => 0)) t n y := fun n => by
    induction n with
    | zero => exact fun _ y h => h
    | succ n ih =>
      refine fun hn y h => w (ih (by omega) y h) ?_
      unfold Rcx.ev
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · exact e.kr r (kw_mem (C := rcx0 E G m (useW m.mem m.tp) code base a (fun _ => 0)) (by omega) (by omega) (by omega) (hbW m.mem m.tp))
  have k1 : (fun y => (∃ w ∈ kws M' m.tp, Bw w y) ∨ ∃ w, (othAt G M' m.tp).KO PL AL w ∧ Bw w y) = fun y => (∃ w ∈ kws m.mem m.tp, Bw w y) ∨ ∃ w, (othAt G m.mem m.tp).KO PL AL w ∧ Bw w y := by
    funext y; rw [hk]
    exact propext (or_congr Iff.rfl (exists_congr fun w => and_congr_left fun _ => ⟨s.ko, s.symm.ko⟩))
  have k2 : (fun c => (∃ i, c = m.sp.toNat - 304 + 8 * i ∧ c < E.hi) ∨ Rw M' m.tp c ∨ (othAt G M' m.tp).Oth PL AL c) = fun c => (∃ i, c = m.sp.toNat - 304 + 8 * i ∧ c < E.hi) ∨ Rw m.mem m.tp c ∨ (othAt G m.mem m.tp).Oth PL AL c := by
    funext c
    refine propext (or_congr Iff.rfl (or_congr (Rw_congr (e.hb r) (fun x h => ?_) c) (s.oth (fun j hj n o ho => ((r.pk j hj n).ob o ho).1) (fun q o ho => ((r.ak q).ob o ho).1) c)))
    simp only [cntL, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact e.kr r (kwM 26 rfl)
    · exact e.kr r (kwM 28 rfl)
    · exact e.kr r (kwM 29 rfl)
  refine ⟨(rcx0 E G m (useW m.mem m.tp) code base a (fun _ => 0)).sm (acW m.mem m.tp) M' (entM { m with mem := M' } (rcx0 E G m (useW m.mem m.tp) code base a (fun _ => 0)) t 40), ?_,
    fun y h => sm_oth (e.ar r) (e.ab r).1 (e.ab r).2 (n0 40 (Nat.le_refl _) y h)⟩
  rw [rcxS_0, rcxS_0 (M := m.mem)]
  dsimp only
  rw [k1, k2, u, e.ac r]; rfl
end

/-! ## What is asked of a collection -/
section
variable {L : Wl} {X : Cll} {ρ : Nat → UInt64} {m m' : A64proof.A} {g : Gb}

/-- Bytes that `Gb.D` does not speak of, and that are to stay: the word that asks all to stop, the count of the bindings and where they are, and the config words. -/
def Gb.AlM (X : Cll) (M : Nat → UInt8) (y : Nat) : Prop :=
  (∃ x ∈ [(useW (callM M) X.C.z.1).da + 0x130C0, 268435456 + hbW (callM M) X.C.z.1 + 3160, 268435456 + hbW (callM M) X.C.z.1 + 3168], Bw x y) ∨ ∃ x : UInt64, Cfg x ∧ x.toNat = y
def Gb.Al (X : Cll) (m : A64proof.A) : Nat → Prop := Gb.AlM X (Gb.wm X m.mem)

/-- Where its own words are does not go by memory. -/
theorem wi_oe [Oth] {C : Rcx} {N : Nat → UInt8} {K D W : Nat → Prop} (o : C.Oe) : (C.wi N K D W).Oe := ⟨fun i hi j hj => by rw [wi_ea]; exact o.w i hi j hj, o.x⟩
theorem wi_um [_root_.A64proof.Gcr.Oth] {C : Rcx} {ac : UInt64} {N : Nat → UInt8} {K D W : Nat → Prop} (u : C.Um ac) : (C.wi N K D W).Um ac := ⟨u.s, u.e, u.f⟩
theorem wi_faf {C : Rcx} {ac : UInt64} {N : Nat → UInt8} {K D W : Nat → Prop} : (C.wi N K D W).fa ac = C.fa ac := rfl
/-- A thread's slice of the band. -/
theorem fa_bd (C : Rcx) (ac : UInt64) {j : Nat} (hj : j < 32) : C.fa ac (12 + j) = ac + 47104 + UInt64.ofNat (64 * (j / 2)) + UInt64.ofNat (48 + 8 * (j % 2)) := by
  have g : C.fa ac (12 + j) = ac + 47104 + UInt64.ofNat (64 * ((12 + j - 12) / 2)) + UInt64.ofNat (48 + 8 * ((12 + j - 12) % 2)) := by
    unfold Rcx.fa; split <;> first | omega | rfl
  rw [g, Nat.add_sub_cancel_left]
theorem sa_rc (C : Rcx) (ac : UInt64) (j : Nat) : C.sa ac (15 + j) = C.da + 0x13168 + UInt64.ofNat (128 * j) := by
  have g : C.sa ac (15 + j) = C.da + 0x13168 + UInt64.ofNat (128 * (15 + j - 15)) := by
    unfold Rcx.sa; split <;> first | omega | rfl
  rw [g, Nat.add_sub_cancel_left]

/-- How many wait for the flag is not looked at. -/
theorem Gb.Rd.wtB (h : g.Rd L X ρ m) (d : (useW (callM (Gb.wm X m.mem)) X.C.z.1).da = X.C.da) (y : Nat) (hy : Bw ((useW (callM (Gb.wm X m.mem)) X.C.z.1).da + 0x13000 + 200) y) : callM (Gb.wm X m'.mem) y = callM (Gb.wm X m.mem) y := by
  rw [d, show X.C.da + 0x13000 + 200 = X.C.da + 0x130C8 from UInt64.add_assoc ..] at hy
  have q : wm X m'.mem y = wm X m.mem y := word_eq h.ww.1 ((read64_write64 _ _ _).trans (read64_write64 _ _ _).symm) hy
  unfold callM write64; rw [q]

/-- **The words that the collection goes by are none of the others'.** -/
theorem ow_core {n n' : A64proof.A} {t : UInt64} (r : ReadyS g.E g.G g.PL g.AL (callM n.mem) (ρ 24) X.C.z.1) (c : AtGc g.E X.C.base X.a (callM n.mem) (ρ 24) X.C.z.1 (callNow X.a (X.t ρ).sp (X.t ρ).K0 { n with tp := X.C.z.1, q := X.C.z.2 }))
    (oe : @Rcx.Oe ⟨g.D, g.U, True⟩ (nowC g.E g.G g.PL g.AL t (X.t ρ) X.C.code X.C.base X.a { n with tp := X.C.z.1, q := X.C.z.2 }))
    (os : ∀ k, k < 31 → k ≠ 5 → ∀ j : Nat, j < 8 → ¬ g.D ((nowC g.E g.G g.PL g.AL t (X.t ρ) X.C.code X.C.base X.a { n with tp := X.C.z.1, q := X.C.z.2 }).sa (acW (callM n.mem) X.C.z.1) k + j.toUInt64).toNat)
    (oF : @Ow ⟨g.D, g.U, True⟩ ((nowC g.E g.G g.PL g.AL t (X.t ρ) X.C.code X.C.base X.a { n with tp := X.C.z.1, q := X.C.z.2 }).fa (acW (callM n.mem) X.C.z.1)) 51)
    (aw : (nowC g.E g.G g.PL g.AL t (X.t ρ) X.C.code X.C.base X.a { n with tp := X.C.z.1, q := X.C.z.2 }).Aw g.D g.U g.PL g.AL)
    (B : ∀ y, Bw ((useW (callM n.mem) X.C.z.1).da + 0x13000 + 200) y → callM n'.mem y = callM n.mem y)
    (e : ∀ y, ¬ g.D y → n'.mem y = n.mem y) (w : ∀ y, Gb.AlM X n.mem y → n'.mem y = n.mem y) : Ow8 g.G g.PL g.AL (callM n.mem) (callM n'.mem) X.C.z.1 := by
  have cm : ∀ {y}, n'.mem y = n.mem y → callM n'.mem y = callM n.mem y := fun {y} q => by unfold callM write64; rw [q]
  have O : ∀ {x : UInt64}, x.toNat + 8 ≤ 2 ^ 64 → (∀ i : Nat, i < 8 → ¬ g.D (x + i.toUInt64).toNat) → ∀ y, Bw x y → callM n'.mem y = callM n.mem y := fun l n y hy => cm (e y (Cll.nD l n y hy))
  have ow := @Rcx.Oe.w ⟨g.D, g.U, True⟩ _ oe
  have ox := @Rcx.Oe.x ⟨g.D, g.U, True⟩ _ oe
  have A := fun x hx y hy => cm (w y (.inl ⟨x, hx, hy⟩))
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun v hv y hy => ?_, fun y hy => cm (e y (aw.h y (hy.elim .inl fun q => .inr (.inl q))).1), fun y hy => O (x := 0x10000D88) (by decide) (ow 50 (by decide)) y hy⟩
  · have l := (r.kap x hx).1
    have hx : x ∈ kwL (useW (callM n.mem) X.C.z.1) X.C.z.1 (hbW (callM n.mem) X.C.z.1) := hx
    unfold kwL thL at hx
    rw [ite_eq_right r.da, ite_eq_left r.cpu] at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl
    · exact O l (ow 29 (by decide))
    · exact O l (ow 30 (by decide))
    · exact O l (ow 31 (by decide))
    · exact O l (ow 32 (by decide))
    · exact O l (ow 33 (by decide))
    · exact O l (ow 34 (by decide))
    · exact O l (ow 35 (by decide))
    · exact O l (ow 36 (by decide))
    · exact O l (ow 37 (by decide))
    · exact O l (ow 38 (by decide))
    · exact O l (ow 39 (by decide))
    · exact O l (ow 40 (by decide))
    · exact O l (ow 41 (by decide))
    · exact O l (ow 42 (by decide))
    · exact O l (ow 43 (by decide))
    · exact O l (ow 44 (by decide))
    · exact O l (ow 45 (by decide))
    · exact O l (ow 46 (by decide))
    · exact O l (ow 47 (by decide))
    · exact O l (ow 48 (by decide))
    · exact O l (ow 49 (by decide))
    · exact O l (ow 51 (by decide))
    · exact O l (os 2 (by decide) (by decide))
    · exact O l (os 7 (by decide) (by decide))
    · exact O l (os 6 (by decide) (by decide))
    · exact O l (aw.k _ .ks)
    · exact O l (aw.k _ .kx)
    · exact O l (aw.k _ .kd)
    · exact A _ (by simp)
    · exact A _ (by simp)
    · exact O l (aw.k _ .c4)
    · exact O l (ox 0 (by decide))
    · exact O l (ox 1 (by decide))
    · exact O l (ox 3 (by decide))
  · have l := (r.xO x hx).1
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact A _ (by simp)
        · exact O l (oF 0 (by decide))
        · exact O l (oF 1 (by decide))
        · exact O l (oF 2 (by decide))
        · exact O l (oF 11 (by decide))
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hj := List.mem_range.mp hj
        have q := oF (12 + j) (by omega)
        rw [fa_bd _ _ hj] at q; exact O l q
    · rcases List.mem_append.mp hx with hx | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact O l (os 11 (by decide) (by decide))
        · exact O l (os 12 (by decide) (by decide))
        · exact O l (os 13 (by decide) (by decide))
        · exact B
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hj := List.mem_range.mp hj
        have q := os (15 + j) (by omega) (by omega)
        rw [sa_rc] at q; exact O l q
  · have s := same_of c r (code := X.C.code) (t := t)
    have l := (r.kO v (.kp hv)).1.1
    have hv := s.symm.toSameP.kp (fun a _ ho => ⟨ho, s.symm.anA.mp a⟩) hv
    rcases hv.lk with q | rfl
    · exact O l (aw.k _ q) y hy
    · exact B y hy
theorem Gb.Rd.ow (h : g.Rd L X ρ m) (c : AtGc g.E X.C.base X.a (callM (Gb.wm X m.mem)) (ρ 24) X.C.z.1 (Gb.m0 X ρ m)) (d : (useW (callM (Gb.wm X m.mem)) X.C.z.1).da = X.C.da)
    (e : ∀ y, ¬ g.D y → m'.mem y = m.mem y) (w : ∀ y, Gb.Al X m y → m'.mem y = m.mem y) : Ow8 g.G g.PL g.AL (callM (Gb.wm X m.mem)) (callM (Gb.wm X m'.mem)) X.C.z.1 := by
  have cm : ∀ {y}, m'.mem y = m.mem y → Gb.wm X m'.mem y = Gb.wm X m.mem y := fun {y} q => by unfold Gb.wm write64; rw [q]
  exact ow_core (n := { m with mem := Gb.wm X m.mem }) (n' := { m with mem := Gb.wm X m'.mem }) (t := Gb.tm m) h.rs c h.oe h.os h.oF h.aw (h.wtB d) (fun y n => cm (e y n)) fun y n => cm (w y n)

theorem wt_core {n : A64proof.A} {t : UInt64} {N : Nat → UInt8} (r : ReadyS g.E g.G g.PL g.AL (callM n.mem) (ρ 24) X.C.z.1) (e : ∀ y, Bw ((useW (callM n.mem) X.C.z.1).da + 0x13000 + 200) y → N y = (nowC g.E g.G g.PL g.AL t (X.t ρ) X.C.code X.C.base X.a { n with tp := X.C.z.1, q := X.C.z.2 }).M0 y) :
    read64 N ((nowC g.E g.G g.PL g.AL t (X.t ρ) X.C.code X.C.base X.a { n with tp := X.C.z.1, q := X.C.z.2 }).tb + 200) = (nowC g.E g.G g.PL g.AL t (X.t ρ) X.C.code X.C.base X.a { n with tp := X.C.z.1, q := X.C.z.2 }).r ((nowC g.E g.G g.PL g.AL t (X.t ρ) X.C.code X.C.base X.a { n with tp := X.C.z.1, q := X.C.z.2 }).tb + 200) :=
  rd_bytes (r.xO ((useW (callM n.mem) X.C.z.1).da + 0x13000 + 200) (List.mem_of_getElem? (i := 40) (by rfl))).1 fun y hy => e y hy

/-- **What a collection asks of memory outlasts what the others write**: if it was so at `m`, it is at `m'`, where the others have since written what is theirs to write, wherever that is and whatever it says. -/
theorem Gb.Rd.oth (h : g.Rd L X ρ m) (c : AtGc g.E X.C.base X.a (callM (Gb.wm X m.mem)) (ρ 24) X.C.z.1 (Gb.m0 X ρ m)) (d : (useW (callM (Gb.wm X m.mem)) X.C.z.1).da = X.C.da)
    (e : ∀ y, ¬ g.D y → m'.mem y = m.mem y) (w : ∀ y, Gb.Al X m y → m'.mem y = m.mem y) : g.Rd L X ρ m' := by
  have r := h.rs
  have o := h.ow c d e w
  have cm : ∀ {y}, m'.mem y = m.mem y → callM (Gb.wm X m'.mem) y = callM (Gb.wm X m.mem) y := fun {y} q => by unfold callM wm write64; rw [q]
  have ow := @Rcx.Oe.w ⟨g.D, g.U, True⟩ _ h.oe
  have ok := ok_of c r h.ft
  have rt : ∀ x, (g.C X ρ m).D x → x + 8 < 2 ^ 64 := fun x hx => (ok.rt x hx).2.1
  have ac : Gb.ac X m' = Gb.ac X m := o.ac r
  have tm : Gb.tm m' = Gb.tm m := congrArg (· >>> (1 : Nat).toUInt64) (read64_agree fun i hi => e _ (ow 31 (by decide) i hi))
  have sp : UInt64.ofNat (g.C X ρ m).sp = UInt64.ofNat X.C.sp := by
    have a1 := (sp352 c r).1
    have a2 : (Gb.m0 X ρ m).sp.toNat = ((UInt64.ofNat X.C.sp).toNat + 304) % 2 ^ 64 := UInt64.toNat_add _ _
    have a3 := u64 (UInt64.ofNat X.C.sp)
    refine UInt64.toNat_inj.mp ?_
    show (UInt64.ofNat ((Gb.m0 X ρ m).sp.toNat - 304)).toNat = _
    rw [Gcr.on (by omega)]; omega
  have rg : ∀ i, i < 31 → (Gb.m0 X ρ m').reg i = (Gb.m0 X ρ m).reg i := fun i hi => by
    show (match frO.findIdx? (· == i) with | some j => read64 (Gb.wm X m'.mem) (frA _ j) | none => (X.t ρ).K0 i) = match frO.findIdx? (· == i) with | some j => read64 (Gb.wm X m.mem) (frA _ j) | none => (X.t ρ).K0 i
    cases q : frO.findIdx? (· == i) with
    | none => rfl
    | some j =>
      have hj : j < 28 := (List.findIdx?_eq_some_iff_getElem.mp q).1
      refine read64_agree fun k hk => ?_
      have a := ow j (by omega) k hk
      rw [ea_fr hj, sp] at a
      exact (h.out a).trans ((e _ a).trans (h.out a).symm)
  obtain ⟨N, q, hN⟩ := rcxS_oth (m := Gb.m0 X ρ m) (t := Gb.tm m) (code := X.C.code) (base := X.C.base) (a := X.a) r o rfl rfl
  have eC : g.C X ρ m' = (g.C X ρ m).wi N (g.C X ρ m).K (g.C X ρ m).D (g.C X ρ m).W := by
    refine Eq.trans ?_ q
    show rcxS g.E g.G g.PL g.AL (Gb.m0 X ρ m') (callM (Gb.wm X m'.mem)) X.C.code X.C.base X.a (Gb.tm m') = _
    rw [tm]; exact rcxS_eq rfl rfl rfl rfl rg
  have wt : read64 N ((g.C X ρ m).tb + 200) = (g.C X ρ m).r ((g.C X ρ m).tb + 200) :=
    wt_core (n := { m with mem := Gb.wm X m.mem }) h.rs fun y hy => hN y (h.wtB d y hy)
  have hN : ∀ y, ¬ g.D y → N y = (g.C X ρ m).M0 y := fun y n => hN y (cm (e y n))
  exact {
    coll := h.coll
    low := h.low
    top := h.top
    al := h.al
    cfg := fun x hx => (cm (w _ (.inr ⟨x, hx, rfl⟩))).trans (h.cfg x hx)
    r25 := h.r25
    rs := r.oth o
    ww := h.ww
    ft := by rw [eC]; exact Rcx.oth_fits h.aw hN r.ok rt ok.wf h.ft
    aw := by rw [eC]; exact Rcx.oth_aw h.aw hN wt r.ok rt
    oe := by rw [eC]; exact @wi_oe ⟨g.D, g.U, True⟩ _ _ _ _ _ h.oe
    os := fun k a b j c => by rw [eC, ac, wi_sa]; exact h.os k a b j c
    o5 := by rw [eC, ac, wi_sa]; exact h.o5
    oF := by rw [eC, ac, wi_faf]; exact h.oF
    um := by rw [eC, ac]; exact @wi_um ⟨g.D, g.U, True⟩ _ _ _ _ _ _ h.um
    hD := h.hD
    fl := h.fl
    st := h.st
    rp := h.rp }
end
end A64proof.Gcr
