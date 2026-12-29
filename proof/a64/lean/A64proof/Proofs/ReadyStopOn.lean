import A64proof.Proofs.ReadyStopFit

/-!
# What is ready for a collection for all stays ready

As `ReadyOn.lean`, for the first thread's space with other threads stopped: `ReadyS` need be shown only once.

* `ReadyS.swept`: a collection for all leaves all ready for the next, in the other space.  The arena, if it was in use, has been emptied and begins anew; the pieces' objects are where they were.
* `ReadyS.fits`: then there is room, whatever is in the space: so room (`FitS`) is asked for at the first collection only.
* `ReadyS.win`, `ReadyS.keep`: what leaves the collector's words alone, and those that say where the others' roots are, keeps it; so do an allocation (`ReadyS.opM`, `ReadyS.bM`) and a store (`ReadyS.store`).

The spaces and the arena are the same before and after each of the program's own steps here.  So a step by which there comes to be more in the arena is none of these.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

theorem Geo.em_H {G : Geo} {y : Nat} (h : G.em.H y) : G.H y := by
  have h : (G.ts ≤ y ∧ y < G.te) ∨ (G.lo ≤ y ∧ y < G.hi) ∨ (G.la ≤ y ∧ y < G.la) := h
  unfold Geo.H; omega
theorem Geo.Ok.em {G : Geo} (h : G.Ok) (ht : G.te < 2 ^ 64) : G.em.Ok := by
  have tl := h.tl; have fl := h.fl; have ne := h.ne
  exact ⟨h.bm, fun y q => h.cov y (Geo.em_H q), fun y q => h.heap y (Geo.em_H q), h.low, h.ft.symm, by show G.te ≤ G.la ∨ G.la ≤ G.ts; omega, by show G.hi ≤ G.la ∨ G.la ≤ G.lo; omega,
    ⟨h.al.2.2.1, h.al.2.2.2.1, h.al.1, h.al.2.1, h.al.2.2.2.2.1, h.al.2.2.2.2.1, h.al.2.2.2.2.2.2⟩, ⟨h.ne.2.1, h.ne.1, Nat.le_refl _⟩, ⟨Nat.lt_of_le_of_lt h.ne.2.1 ht, ht, h.lim.2.2.1, h.lim.2.2.1⟩⟩

/-! ## What is read of the others -/

section
variable {da ac x : UInt64} {M : Nat → UInt8}
/-- The three words that are put over memory. -/
abbrev asL (da : UInt64) : List UInt64 := [da + 0x130C0, da + 0x13088, da + 0x13080]
theorem asM_off {y : Nat} (l : ∀ a ∈ asL da, a.toNat + 8 ≤ 2 ^ 64) (h : ∀ a ∈ asL da, ¬ Bw a y) : asM da ac M y = M y := by
  have l1 := l _ (.head _); have l2 := l _ (.tail _ (.head _)); have l3 := l _ (.tail _ (.tail _ (.head _)))
  have h1 := h _ (.head _); have h2 := h _ (.tail _ (.head _)); have h3 := h _ (.tail _ (.tail _ (.head _)))
  unfold asM; split
  · rw [wr_out l2 h2, wr_out l3 h3, wr_out l2 h2, wr_out l1 h1]
  · rw [wr_out l2 h2, wr_out l1 h1]
theorem asM_rd (l : ∀ a ∈ asL da, a.toNat + 8 ≤ 2 ^ 64) (lx : x.toNat + 8 ≤ 2 ^ 64) (h : ∀ a ∈ asL da, Ap x a) : read64 (asM da ac M) x = read64 M x :=
  rd_bytes lx fun _ hy => asM_off l fun a ha => (h a ha).not hy
theorem asM_ar : read64 (asM da ac M) (da + 0x13088) = if Rcx.arU ac M then read64 M (ac + 0xBC08) else 0 := by
  unfold asM; split <;> exact read64_write64 _ _ _
end

section
variable {E : Env} {G G' : Geo} {PL : Nat → List Ob} {AL AL' : List Ob} {M M' : Nat → UInt8} {va va' tp : UInt64}
local notation "𝐎" => othAt G M tp
local notation "𝐎'" => othAt G' M' tp
local notation "𝐋" => kws M tp ++ (xws M tp ++ [0x10000D88])

/-- Words at two places of the list are apart. -/
theorem ReadyS.apI (r : ReadyS E G PL AL M va tp) {i j : Nat} {x y : UInt64} (h1 : 𝐋[i]? = some x) (h2 : 𝐋[j]? = some y) (n : i ≠ j) : Ap x y := by
  obtain ⟨a1, b1⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨a2, b2⟩ := List.getElem?_eq_some_iff.mp h2
  have P := List.pairwise_iff_getElem.mp r.xap
  rcases Nat.lt_or_gt_of_ne n with c | c
  · have := P i j a1 a2 c; rwa [b1, b2] at this
  · have := P j i a2 a1 c; rw [b1, b2] at this; exact this.symm
theorem ReadyS.i23 (r : ReadyS E G PL AL M va tp) : 𝐋[23]? = some ((useW M tp).da + 0x13080) := r.ixK (by decide)
theorem ReadyS.i24 (r : ReadyS E G PL AL M va tp) : 𝐋[24]? = some ((useW M tp).da + 0x13088) := r.ixK (by decide)
theorem ReadyS.i34 (r : ReadyS E G PL AL M va tp) : 𝐋[34]? = some ((useW M tp).da + 0x130C0) := r.ixX 0
theorem ReadyS.i38 (r : ReadyS E G PL AL M va tp) : 𝐋[38]? = some (acW M tp + 48136) := r.ixX 4
theorem ReadyS.i71 (r : ReadyS E G PL AL M va tp) : 𝐋[71]? = some 0x10000DC0 := (r.ixX 37).trans (by rfl)
theorem ReadyS.i72 (r : ReadyS E G PL AL M va tp) : 𝐋[72]? = some ((useW M tp).da + 0x13058) := (r.ixX 38).trans (by rfl)
theorem ReadyS.i73 (r : ReadyS E G PL AL M va tp) : 𝐋[73]? = some (acW M tp + 48128) := (r.ixX 39).trans (by rfl)
theorem ReadyS.i74 (r : ReadyS E G PL AL M va tp) : 𝐋[74]? = some ((useW M tp).da + 0x13000 + 200) := (r.ixX 40).trans (by rfl)
theorem ReadyS.i75 (r : ReadyS E G PL AL M va tp) {k : Nat} (hk : k < 16) : 𝐋[75 + k]? = some ((𝐎).rw_ k 360) := by
  rw [rec_eq k, show 75 + k = 34 + (41 + k) by omega]; exact (r.ixX (41 + k)).trans (rec_ix M tp hk)
theorem ReadyS.asl (r : ReadyS E G PL AL M va tp) : ∀ a ∈ asL (useW M tp).da, a.toNat + 8 ≤ 2 ^ 64 := by
  intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact (lOk r r.i34).1
  · exact (lOk r r.i24).1
  · exact (lOk r r.i23).1
theorem ReadyS.asi (r : ReadyS E G PL AL M va tp) {i : Nat} {x : UInt64} (h : 𝐋[i]? = some x) (n : i ≠ 23 ∧ i ≠ 24 ∧ i ≠ 34) : ∀ a ∈ asL (useW M tp).da, Ap x a := by
  intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact r.apI h r.i34 n.2.2
  · exact r.apI h r.i24 n.2.1
  · exact r.apI h r.i23 n.1
/-- Nor is what says where the others' roots are any of the three. -/
theorem ReadyS.ask (r : ReadyS E G PL AL M va tp) {w : UInt64} (h : (𝐎).KP PL AL w) {y : Nat} (hy : Bw w y) : ∀ a ∈ asL (useW M tp).da, ¬ Bw a y := by
  intro a ha; refine r.kX w h y hy a ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact List.mem_append_right _ (.head _)
  · exact List.mem_append_left _ (.tail _ (.head _))
  · exact List.mem_append_left _ (.head _)
/-- In the same way the others are read of another memory that has them at the same place. -/
theorem ReadyS.kr (r : ReadyS E G PL AL M va tp) (hu : useW M' tp = useW M tp) (ha : acW M' tp = acW M tp) {w : UInt64} (h : (𝐎).KP PL AL w) (e : read64 M' w = read64 M w) : (𝐎').r w = (𝐎).r w := by
  have l := (r.kO w (.kp h)).1.1
  show read64 (asM (useW M' tp).da (acW M' tp) M') w = read64 (asM (useW M tp).da (acW M tp) M) w
  rw [hu, ha, rd_bytes l fun y hy => asM_off r.asl (r.ask h hy), rd_bytes (M := asM _ _ M) l fun y hy => asM_off r.asl (r.ask h hy)]; exact e
theorem ReadyS.or_ (r : ReadyS E G PL AL M va tp) (hu : useW M' tp = useW M tp) (ha : acW M' tp = acW M tp) {i : Nat} {x : UInt64} (h : 𝐋[i]? = some x) (n : i ≠ 23 ∧ i ≠ 24 ∧ i ≠ 34) : (𝐎').r x = read64 M' x := by
  show read64 (asM (useW M' tp).da (acW M' tp) M') x = _
  rw [hu, ha]; exact asM_rd r.asl (lOk r h).1 (r.asi h n)
theorem tb_88 {d : UInt64} : d + 0x13000 + 88 = d + 0x13058 := by rw [UInt64.add_assoc]; rfl
theorem tb_136 {d : UInt64} : d + 0x13000 + 136 = d + 0x13088 := by rw [UInt64.add_assoc]; rfl
/-- Where the band is. -/
theorem ReadyS.band (r : ReadyS E G PL AL M va tp) : (𝐎).r ((𝐎).tb + 88) = acW M tp := by
  show (𝐎).r ((useW M tp).da + 0x13000 + 88) = _
  rw [tb_88]; exact r.or_ rfl rfl r.i72 (by decide)
/-- The arena is looked at if it is not being emptied. -/
theorem ReadyS.nA (r : ReadyS E G PL AL M va tp) (u : Rcx.arU (acW M tp) M) : ¬ (𝐎).anA := fun a => by
  have a : read64 (asM (useW M tp).da (acW M tp) M) ((useW M tp).da + 0x13000 + 136) = 0 := a.1
  rw [tb_136, asM_ar, ite_eq_left u] at a
  have := u.2.2.2; rw [a] at this; exact absurd this (Nat.not_lt_zero _)

/-- The three words are no marks. -/
theorem ReadyS.asb (r : ReadyS E G PL AL M va tp) {N : Nat → UInt8} {y : Nat} (h1 : G.pb ≤ y) (h2 : y < G.pe) : bitAt (asM (useW M tp).da (acW M tp) N) G.c G.pb y = bitAt N G.c G.pb y :=
  bitAt_agree (B := G.toBm) true h1 h2 fun x hx => asM_off r.asl fun a ha b => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ((lOk r r.i34).2 x b).2.1 hx
    · exact ((lOk r r.i24).2 x b).2.1 hx
    · exact ((lOk r r.i23).2 x b).2.1 hx

/-- An object of a piece, or of the arena where it is looked at, is not in the heap: its first word is one that says where roots are, or, in a cons, a root. -/
theorem ReadyS.nh (r : ReadyS E G PL AL M va tp) {L : List Ob} {a e : Nat} (w : (𝐎).Wl0 a L e) (h1 : ∀ o ∈ L, o.k = false → (𝐎).KP PL AL (UInt64.ofNat o.q)) (h2 : ∀ c, (𝐎).RO L c → (𝐎).Oth PL AL c) : ∀ o ∈ L, ¬ G.H o.q := by
  intro o ho
  have c := w.cv o ho; have pe := r.ok.bm.pe
  have q8 : o.q < 2 ^ 64 := Nat.lt_trans c.2.1 pe
  cases k : o.k
  · have := ((r.kO _ (.kp (h1 o ho k))).1.2 o.q (by unfold Bw; rw [Gcr.on q8]; omega)).2.1; exact this
  · have p := (w.lay.le.2 o ho).2.2
    exact ((r.rO _ (h2 (o.q + 8 * 0) ⟨o, ho, 0, p, .inl k, rfl⟩)).2.2 o.q (Nat.le_refl _) (by omega)).1
/-- **They stay where they are**, if their first words and their marks do. -/
theorem Rcx.Wl0.next {C O : Rcx} {L : List Ob} {a e : Nat} (w : O.Wl0 a L e) (hG : C.G.toBm = O.G.toBm) (hH : ∀ y, C.G.H y → O.G.H y) (nh : ∀ o ∈ L, ¬ O.G.H o.q) (hr : ∀ o ∈ L, o.k = false → C.r (UInt64.ofNat o.q) = O.r (UInt64.ofNat o.q))
    (hb : ∀ y, O.G.pb ≤ y → y < O.G.pe → ¬ O.G.H y → bitAt C.M0 O.G.c O.G.pb y = bitAt O.M0 O.G.c O.G.pb y) : C.Wl0 a L e where
  lay := w.lay
  al := w.al
  lt := w.lt
  cv o ho := by have c := w.cv o ho; rw [hG]; exact ⟨c.1, c.2.1, fun q => nh o ho (hH _ (.inr (.inl q)))⟩
  ob o ho := by
    obtain ⟨h1, h2, h3⟩ := w.ob o ho
    have c := w.cv o ho
    refine ⟨h1, h2.trans ?_, by rw [hG]; exact (hb _ c.1 c.2.1 (nh o ho)).trans h3⟩
    unfold szs
    cases k : o.k
    · rw [show read64 C.M0 (UInt64.ofNat o.q) = read64 O.M0 (UInt64.ofNat o.q) from hr o ho k]
    · rfl

/-- **From one memory to another**, `M'`, whose space is `G'`: the words that say where the others' roots are are the same (`hs`), and so are the marks outside the heap (`hbit`); the arena is as the condition wants it. -/
theorem ReadyS.next (r : ReadyS E G PL AL M va tp) (r' : Rdy E G' M' va' tp) (hG : G'.toBm = G.toBm) (hH : ∀ y, G'.H y → G.H y) (hu : useW M' tp = useW M tp) (ha : acW M' tp = acW M tp)
    (hg : readZ M' 0x10000FF8 4 ≠ 0) (hrec : ∀ k, k < 16 → read64 M' ((𝐎).rw_ k 360) = read64 M ((𝐎).rw_ k 360)) (hwt : read64 M' ((𝐎).tb + 200) = read64 M ((𝐎).tb + 200))
    (hs : SameP 𝐎' 𝐎 PL AL) (hbit : ∀ y, G.pb ≤ y → y < G.pe → ¬ G.H y → bitAt (𝐎').M0 G.c G.pb y = bitAt (𝐎).M0 G.c G.pb y)
    (har : if Rcx.arU (acW M tp) M' then (read64 M' (acW M tp + 0xBC00) = UInt64.ofNat G'.la ∧ read64 M' (acW M tp + 0xBC08) = UInt64.ofNat G'.lb) ∧ (G'.pb ≤ G'.la ∧ G'.lb ≤ G'.pe) ∧ 128 ∣ G'.la - G'.pb ∧ 1024 ∣ G'.lb - G'.la else G'.la = G'.lb)
    (hA : (𝐎').anA → ∀ o ∈ AL', o ∈ AL ∧ (𝐎).anA) (hak : (𝐎').anA → (𝐎').Wl0 ((𝐎').r (acW M tp + 48128)).toNat AL' ((𝐎').r (acW M tp + 48136)).toNat)
    (hxp : (kws M' tp ++ (xws M tp ++ [0x10000D88])).Pairwise Ap) (hro : ∀ c, (𝐎).Oth PL AL c → RtOk E G' (kws M' tp) c)
    (hrx : ∀ c, Rw M' tp c → ∀ y, c ≤ y → y < c + 8 → (∀ w ∈ xws M tp, ¬ Bw w y) ∧ ∀ w, (𝐎).KO PL AL w → ¬ Bw w y) : ReadyS E G' PL AL' M' va' tp := by
  have hx : xws M' tp = xws M tp := by show xwW _ _ _ ++ xwR _ _ = _; rw [hu, ha]
  have tb := hs.tb
  have h11 : (kws M' tp).take 11 = (kws M tp).take 11 := by show (kwL (useW M' tp) tp _).take 11 = _; rw [hu]; exact kwL_11 _ _
  have wo : ∀ {w}, WdOk E G w → WdOk E G' w := fun q => ⟨q.1, fun y hy => ⟨(q.2 y hy).1, fun h => (q.2 y hy).2.1 (hH y h), by have := (q.2 y hy).2.2.1; unfold Bm.In Bm.len at *; rw [hG]; exact this, (q.2 y hy).2.2.2⟩⟩
  have hX : ∀ o ∈ AL, (𝐎).anA → o.x = o.q := fun o ho a => ((r.ak a).ob o ho).1
  have hP : ∀ j, j < (𝐎).np → (𝐎).ps j ≠ 0 → ∀ o ∈ PL j, o.x = o.q := fun j hj n o ho => ((r.pk j hj n).ob o ho).1
  have oth : ∀ {c}, (𝐎').Oth PL AL' c → (𝐎).Oth PL AL c := fun {c} q => by
    rcases or_assoc.mpr q with q | ⟨a, o, ho, i, hi, e, ec⟩
    · exact or_assoc.mp (.inl ((hs.oth hP c).mp q))
    · obtain ⟨o1, a1⟩ := hA a o ho
      have := (RO_congr (C := 𝐎') (O := 𝐎) (L := [o]) (fun p hp => by rw [List.mem_singleton.mp hp]; exact hX o o1 a1) (fun p hp k => by rw [List.mem_singleton.mp hp] at k ⊢; exact hs.rp _ (.ao a1 o1 k)) c).mp ⟨o, .head _, i, hi, e, ec⟩
      obtain ⟨p, hp, q⟩ := this
      rw [List.mem_singleton.mp hp] at q
      exact .inr (.inr ⟨a1, o, o1, q⟩)
  have bd : (𝐎').r ((𝐎').tb + 88) = acW M tp := by rw [tb, hs.rp _ .bd]; exact r.band
  have ko : ∀ {w}, (𝐎').KO PL AL' w → (𝐎).KO PL AL w ∨ w ∈ xws M tp := fun {w} q => by
    cases q with
    | kp q => exact .inl (.kp (hs.kp hA q))
    | ar => rw [tb]; exact .inl .ar
    | a0 _ => rw [bd]; exact .inr (List.mem_of_getElem? (i := 39) (by rfl))
    | a1 _ => rw [bd]; exact .inr (List.mem_of_getElem? (i := 4) rfl)
  have kx := (List.pairwise_append.mp r.xap).2.2
  exact
  { toRdy := r', on := hg, first := by rw [hu]; exact r.first, cpu := by rw [hu]; exact r.cpu
    still := fun k hk n => by rw [hs.rw_, hrec k hk]; exact r.still k hk (by unfold Rcx.tok at n ⊢; rwa [hs.cpu] at n)
    sbr := by rw [hu, tb]; exact (congrArg UInt64.toNat (hs.rp _ .own)).trans r.sbr
    wt := by rw [tb, hwt]; exact r.wt
    ar := by rw [ha]; exact har
    pk := fun j hj n => by
      rw [hs.np] at hj; rw [hs.ps hj] at n ⊢; rw [hs.pe hj n]
      exact (r.pk j hj n).next hG hH (r.nh (r.pk j hj n) (fun o ho k => .po hj n ho k) fun c q => .inr (.inl ⟨j, hj, n, q⟩)) (fun o ho k => hs.rp _ (.po hj n ho k)) hbit
    ak := by rw [ha]; exact hak
    tb4 := by rw [tb]; exact r.tb4
    z1 := fun q => r.z1 (hH 0 q)
    xap := by rw [hx]; exact hxp
    xO := by rw [hx]; exact fun w hw => wo (r.xO w hw)
    kO := fun w hw => by
      rw [h11]
      rcases ko hw with q | q
      · exact ⟨wo (r.kO w q).1, (r.kO w q).2⟩
      · refine ⟨wo (r.xO w q), fun y hy => ⟨fun a ha b => ?_, fun b => ?_⟩⟩
        · exact (kx a (List.mem_of_mem_take ha) w (List.mem_append_left _ q)).not b hy
        · exact (kx _ (kwM 22 rfl) w (List.mem_append_left _ q)).not b hy
    kX := fun w hw => by rw [hu, ha]; exact r.kX w (hs.kp hA hw)
    rO := fun c hc => hro c (oth hc)
    rX := fun c hc y y1 y2 => by
      rw [hx]
      have q := hc.elim (fun q => hrx c q y y1 y2) fun q => r.rX c (.inr (oth q)) y y1 y2
      exact ⟨q.1, fun w hw => (ko hw).elim (q.2 w) (q.1 w)⟩
    fixS := by rw [hu, ha]; exact r.fixS }
end

/-! ## A collection for all -/

section
variable {E : Env} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {M : Nat → UInt8} {va tp a t : UInt64} {code : List UInt32} {base : Nat} {m m' : A64proof.A} {ρ : UInt64 → UInt64} {q : Nat → Nat} {p : Nat}
variable (h : AtGc E base a M va tp m) (r : ReadyS E G PL AL M va tp)
local notation "𝐒" => rcxS E G PL AL m M code base a t
local notation "𝐎" => othAt G M tp
local notation "𝐋" => kws M tp ++ (xws M tp ++ [0x10000D88])

include h r in
/-- **What is no root and none of the words that it writes is as it was.** -/
theorem s_out (S : SweptS 𝐒 (acW M tp) m m' ρ q p) {y : Nat} (f1 : ¬ G.H y) (f2 : ¬ G.In y) (f3 : ¬ Env.Sb E y) (f4 : ∀ c, Rw M tp c ∨ (𝐎).Oth PL AL c → ¬ (c ≤ y ∧ y < c + 8))
    (f5 : ∀ {x : UInt64} {i : Nat}, 𝐋[i]? = some x → i < 11 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ (34 ≤ i ∧ i < 71) → ¬ Bw x y) : m'.mem y = m.mem y := by
  have a8 := h.al; have l2 := r.s2
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  have fr : ∀ {x : UInt64} {n : Nat}, IsAt M tp m.sp x (.f n) → ¬ Bw x y := fun hy b => by
    obtain ⟨p, q⟩ := hy; unfold Bw at b; exact f3 (by unfold Env.Sb; omega)
  refine S.rest _ f1 f2 (fun q => f3 ?_) (fun c hc q => ?_) (fun i hi => ?_) (fun i hi => ?_) fun j hj => ?_
  · have q : m.sp.toNat - 304 - 16 ≤ y ∧ y < m.sp.toNat - 304 := q
    unfold Env.Sb; omega
  · rcases s_Dd.mp hc with ⟨i, rfl, hc⟩ | hc
    · exact f3 (by unfold Env.Sb; omega)
    · rw [h.tp] at hc; exact f4 c hc q
  · have e := eaS h r (code := code) (t := t) (show i < 52 by omega)
    have k : (∃ n, n < 400 ∧ eaL i = .f n) ∨ ∃ n, n < 11 ∧ eaL i = .l n := (by decide +kernel : ∀ i, i < 40 → (∃ n, n < 400 ∧ eaL i = .f n) ∨ ∃ n, n < 11 ∧ eaL i = .l n) i hi
    rcases k with ⟨n, -, k⟩ | ⟨n, n1, k⟩ <;> rw [k] at e
    · exact fr e
    · exact f5 e (.inl n1)
  · have e := faS h r (code := code) (t := t) (show i < 52 by omega)
    have k : (∃ n, n < 100 ∧ faL i = .f n) ∨ ∃ n, n < 71 ∧ faL i = .l n ∧ (n = 22 ∨ n = 23 ∨ n = 24 ∨ 34 ≤ n) :=
      (by decide +kernel : ∀ i, i < 44 → (∃ n, n < 100 ∧ faL i = .f n) ∨ ∃ n, n < 71 ∧ faL i = .l n ∧ (n = 22 ∨ n = 23 ∨ n = 24 ∨ 34 ≤ n)) i hi
    rcases k with ⟨n, -, k⟩ | ⟨n, n1, k, n2⟩ <;> rw [k] at e
    · exact fr e
    · exact f5 e (by omega)
  · have e := saS h r (code := code) (t := t) (show j < 31 by omega)
    have k : (∃ n, n < 100 ∧ saL j = .f n) ∨ ∃ n, n < 71 ∧ saL j = .l n ∧ (n = 22 ∨ n = 23 ∨ n = 24 ∨ 34 ≤ n) :=
      (by decide +kernel : ∀ i, i < 8 → (∃ n, n < 100 ∧ saL i = .f n) ∨ ∃ n, n < 71 ∧ saL i = .l n ∧ (n = 22 ∨ n = 23 ∨ n = 24 ∨ 34 ≤ n)) j hj
    rcases k with ⟨n, -, k⟩ | ⟨n, n1, k, n2⟩ <;> rw [k] at e
    · exact fr e
    · exact f5 e (by omega)

include r in
theorem lx57 : (xws M tp).length = 57 := by show (xwW _ _ _ ++ xwR _ _).length = 57; rw [List.length_append]; unfold xwW xwR; rw [List.length_append, List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]; rfl

include h r in
/-- The words that it only reads. -/
theorem s_wd (S : SweptS 𝐒 (acW M tp) m m' ρ q p) {i : Nat} {x : UInt64} (hx : 𝐋[i]? = some x) (hi : 11 ≤ i ∧ i < 91 ∧ (i < 34 ∨ 71 ≤ i)) (n : i ≠ 22 ∧ i ≠ 23 ∧ i ≠ 24) {y : Nat} (hy : Bw x y) : m'.mem y = m.mem y := by
  obtain ⟨f1, f2, f3⟩ := (lOk r hx).2 y hy
  refine s_out h r S f1 f2 f3 (fun c hc q => ?_) fun {z j} hz hj => (r.apI hx hz (by omega)).not hy
  have := s_rL h r (code := code) (t := t) (base := base) hi.2.1 hx (s_Dd.mpr (.inr (by rw [h.tp]; exact hc))); unfold Bw at hy; omega
include h r in
theorem s_val (S : SweptS 𝐒 (acW M tp) m m' ρ q p) {i : Nat} {x : UInt64} (hx : 𝐋[i]? = some x) (hi : 11 ≤ i ∧ i < 91 ∧ (i < 34 ∨ 71 ≤ i)) (n : i ≠ 22 ∧ i ≠ 23 ∧ i ≠ 24) (n' : i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 20) : read64 m'.mem x = read64 M x :=
  (rd_bytes (lOk r hx).1 fun _ hy => s_wd h r S hx hi n hy).trans (at_rd h (lOk r hx).1 (by
    by_cases c : i < 34
    · exact ownK r c n' hx
    · exact ownX r (by omega) hi.2.1 hx))
include h r in
/-- And those that say where the others' roots are. -/
theorem s_kpv (S : SweptS 𝐒 (acW M tp) m m' ρ q p) {w : UInt64} (hw : (𝐎).KP PL AL w) : read64 m'.mem w = read64 M w := by
  obtain ⟨⟨l, k⟩, n⟩ := r.kO w (.kp hw)
  have key : ∀ y, Bw w y → ∀ {x : UInt64} {i : Nat}, 𝐋[i]? = some x → i < 11 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ (34 ≤ i ∧ i < 71) → ¬ Bw x y := fun y hy {x i} hx hi => by
    have hX := r.kX w hw y hy
    by_cases c : i < 34
    · rcases hi with c' | rfl | rfl | rfl | hi
      · refine (n y hy).1 x (List.mem_of_getElem? (i := i) ?_)
        rw [List.getElem?_take, ite_eq_left c']; exact (r.ixK c).symm.trans hx
      · have e : some (0x10000FC8 : UInt64) = some x := (r.ixK (by decide)).symm.trans hx
        rw [← Option.some.inj e]; exact (n y hy).2
      · rw [← Option.some.inj (r.i23.symm.trans hx)]; exact hX _ (List.mem_append_left _ (.head _))
      · rw [← Option.some.inj (r.i24.symm.trans hx)]; exact hX _ (List.mem_append_left _ (.tail _ (.head _)))
      · omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = 34 + j := ⟨i - 34, by omega⟩
      have e := (r.ixX j).symm.trans hx
      have lW : (xwW (useW M tp).da (acW M tp) tp).length = 37 := by unfold xwW; rw [List.length_append, List.length_map, List.length_range]; rfl
      rw [List.getElem?_append_left (by rw [List.length_append]; omega), List.getElem?_append_left (by omega)] at e
      exact hX x (List.mem_append_right _ (List.mem_of_getElem? e))
  refine (rd_bytes l fun y hy => ?_).trans (at_rd h l fun y hy => (k y hy).1)
  exact s_out h r S (k y hy).2.1 (k y hy).2.2.1 (k y hy).2.2.2 (fun c hc q => (r.rX c hc y q.1 q.2).2 w (.kp hw) hy) (key y hy)

include h r in
/-- The marks outside the heap, those of the objects in the pieces with them. -/
theorem s_bit (S : SweptS 𝐒 (acW M tp) m m' ρ q p) {y : Nat} (h1 : G.pb ≤ y) (h2 : y < G.pe) (h3 : ¬ G.H y) : bitAt m'.mem G.c G.pb y = bitAt M G.c G.pb y := by
  refine (S.bits true y h1 h2 h3).trans (bitAt_agree (B := G.toBm) true h1 h2 fun x hx => ?_)
  have := h.heap _ (r.mine x (.inr hx))
  rwa [on (hx.elim (fun q => Nat.lt_trans q.2 r.ok.bm.b) fun q => Nat.lt_trans q.2 r.ok.bm.c)] at this

include h r in
/-- The block is the same, and so is the band. -/
theorem s_use (S : SweptS 𝐒 (acW M tp) m m' ρ q p) : useW m'.mem tp = useW M tp ∧ acW m'.mem tp = acW M tp := by
  have hu := (r.toRdy.use (M' := m'.mem) fun i x e hi => by
    have l := (List.getElem?_eq_some_iff.mp e).1
    rw [r.len] at l
    exact s_val h r S ((r.ixK (by omega)).trans e) ⟨by omega, by omega, .inl (by omega)⟩ (by omega) (by omega)).1
  exact ⟨hu, by unfold acW; rw [hu]; exact s_val h r S r.i72 (by decide) (by decide) (by decide)⟩
include h r in
/-- **The others' roots are where they were.** -/
theorem s_same (S : SweptS 𝐒 (acW M tp) m m' ρ q p) : SameP (othAt G.em m'.mem tp) 𝐎 PL AL :=
  have ⟨hu, ha⟩ := s_use h r S
  ⟨congrArg Use.cpu hu, congrArg Use.da hu, fun w hw => r.kr hu ha hw (s_kpv h r S hw)⟩

include h r in
/-- **It leaves all ready**: the space is the other one, and the arena begins anew. -/
theorem ReadyS.swept (S : SweptS 𝐒 (acW M tp) m m' ρ q p) : ReadyS E G.em PL (if Rcx.arU (acW M tp) M then [] else AL) m'.mem (m'.reg 24) tp := by
  have V := fun {i x} (hx : 𝐋[i]? = some x) => s_val h r S hx
  have Vk := fun {i x} (hx : (kws M tp)[i]? = some x) (hi : 11 ≤ i ∧ i < 34) (n : (i ≠ 22 ∧ i ≠ 23 ∧ i ≠ 24) ∧ i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 20) => V ((r.ixK hi.2).trans hx) ⟨hi.1, by omega, .inl hi.2⟩ n.1 n.2
  have hb : hbW m'.mem tp = hbW M tp := by unfold hbW; rw [Vk (i := 27) rfl (by decide) (by decide)]
  obtain ⟨hu, who⟩ := r.toRdy.use (M' := m'.mem) fun i x e hi => by
    have l := (List.getElem?_eq_some_iff.mp e).1
    rw [r.len] at l
    exact Vk e (by omega) (by omega)
  have ks : kws m'.mem tp = kws M tp := by show kwL _ _ _ = _; rw [hu, hb]
  have ha := (s_use h r S).2
  have rw' : ∀ c, Rw m'.mem tp c → Rw M tp c := fun c => (Rw_congr hb (fun a h => by
    simp only [cntL, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact Vk (i := 26) rfl (by decide) (by decide)
    · exact Vk (i := 28) rfl (by decide) (by decide)
    · exact Vk (i := 29) rfl (by decide) (by decide)) c).mp
  have rf := r.first
  have urb := (s_u h r (code := code) (base := base) (t := t)).1
  have s40 : sarW (read64 m'.mem (useW M tp).rb) 1 = sarW (read64 M ((useW M tp).rb + 8)) 1 := by
    rw [rf, ← urb, show read64 m'.mem (𝐒).rb = _ from S.w40, show UInt64.ofNat (𝐒).G.ts = sarW (read64 M ((useW M tp).rb + 8)) 1 by rw [show (𝐒).G.ts = G.ts from rfl, ← r.ts, UInt64.ofNat_toNat], sar_shl, urb, rf]
  have s48 : sarW (read64 m'.mem ((useW M tp).rb + 8)) 1 = sarW (read64 M (useW M tp).rb) 1 := by
    rw [rf, ← urb, show read64 m'.mem ((𝐒).rb + 8) = _ from S.w48, show UInt64.ofNat (𝐒).G.lo = sarW (read64 M (useW M tp).rb) 1 by rw [show (𝐒).G.lo = G.lo from rfl, ← r.lo, UInt64.ofNat_toNat], sar_shl, urb, rf]
  have e50 := Vk (i := 16) rfl (by decide) (by decide)
  have H := fun {y : Nat} => Geo.em_H (G := G) (y := y)
  have sz := r.sz; have ne := r.ok.ne; have pos := r.pos
  have rok : ∀ {c}, RtOk E G (kws M tp) c → RtOk E G.em (kws M tp) c := fun q => ⟨q.1, q.2.1, fun y a b => ⟨fun q' => (q.2.2 y a b).1 (H q'), (q.2.2 y a b).2⟩⟩
  have R : Rdy E G.em m'.mem (m'.reg 24) tp :=
  { ok := r.ok.em r.te64, kept := by rw [S.x24]; exact S.kept, mine := fun y hy => r.mine y (hy.imp H id), pb := r.pb, b := r.b, c := r.c
    lo := by rw [hu, s40]; exact r.ts
    ts := by rw [hu, s48]; exact r.lo
    hi := by rw [hu, s40, e50]; exact r.te
    te := by rw [hu, s48, e50]; exact r.hi
    whB := who
    cnt := S.wEE
    sn := (Vk (i := 12) rfl (by decide) (by decide)).trans r.sn
    ft := (Vk (i := 15) rfl (by decide) (by decide)).trans r.ft
    od := fun _ => by
      have x91 : 𝐋[91]? = some 0x10000D88 := by
        rw [show 91 = 34 + 57 from rfl, r.ixX, List.getElem?_append_right (Nat.le_of_eq (lx57 r)), lx57 r]; rfl
      have ne : ∀ {x : UInt64} {n : Nat}, 𝐋[n]? = some x → n ≠ 91 → (0x10000D88 : Nat) ≠ x.toNat := fun {x n} hx hn e => by
        have := r.apI hx x91 hn; unfold Ap at this; rw [show (0x10000D88 : UInt64).toNat = 0x10000D88 from rfl] at this; omega
      have fn : ∀ {x : UInt64} {n : Nat}, IsAt M tp m.sp x (.f n) → (0x10000D88 : Nat) ≠ x.toNat := fun {x n} hx e => by
        obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
        have := (r.rt _ (.inl (show 0x10000D88 ∈ fixR by decide))).2.2 0x10000D88 (Nat.le_refl _) (by omega)
        obtain ⟨q1, q2⟩ := hx
        exact this.2.2.1 (by unfold Env.Sb; omega)
      have d : (𝐒).PdS (acW M tp) 0x10000D88 := by
        have rr : Rw M tp 0x10000D88 := .inl (by decide)
        refine ⟨⟨s_Dd.mpr (.inr (.inl (by rw [h.tp]; exact rr))), fun i hi => ?_, s_nW h r (.inl rr)⟩, fun j hj => ?_⟩
        · have e := eaS h r (code := code) (t := t) (show i < 52 by omega)
          rcases (by decide +kernel : ∀ i, i < 40 → (∃ n, n < 400 ∧ eaL i = .f n) ∨ ∃ n, n < 11 ∧ eaL i = .l n) i hi with ⟨n, -, k⟩ | ⟨n, n1, k⟩ <;> rw [k] at e
          · exact fn e
          · exact ne e (by omega)
        · have e := saS h r (code := code) (t := t) (show j < 31 by omega)
          rcases (by decide +kernel : ∀ i, i < 8 → (∃ n, n < 100 ∧ saL i = .f n) ∨ ∃ n, n < 71 ∧ saL i = .l n) j hj with ⟨n, -, k⟩ | ⟨n, n1, k⟩ <;> rw [k] at e
          · exact fn e
          · exact ne e (by omega)
      have e : read64 m.mem (UInt64.ofNat 0x10000D88) = 0 := (at_rd h (by decide) r.d88).trans (r.od rf)
      refine (S.rt _ d).trans ?_
      rw [e]; exact S.mv.non 0 fun x k q => by have a := q.eq; cases k <;> simp [tg] at a
    old := fun _ => (Vk (i := 30) rfl (by decide) (by decide)).trans (r.old rf)
    fc := S.flag
    c88 := fun _ => by rw [Vk (i := 21) rfl (by decide) (by decide)]; exact (r.c88 rf).symm
    sz := by show G.hi = G.lo + (G.te - G.ts); omega
    pos := by show G.ts < G.te; omega
    te64 := by have := r.ok.lim; show G.hi < _; omega
    cv := ⟨r.tsp.1, r.tsp.2.1⟩
    b7 := r.b7
    al := ⟨r.tsp.2.2, by have := r.al.2; show 128 ∣ G.te - G.ts; rwa [show G.te - G.ts = G.hi - G.lo by omega]⟩
    tsp := ⟨r.cv.1, r.cv.2, r.al.1⟩
    sb := by rw [hu, Vk (i := 17) rfl (by decide) (by decide)]; exact r.sb
    s0 := by rw [hu, Vk (i := 25) rfl (by decide) (by decide)]; exact r.s0
    s1 := r.s1, s2 := r.s2, s3 := r.s3
    stk := fun y h1 h2 => ⟨fun q => (r.stk y h1 h2).1 (H q), (r.stk y h1 h2).2⟩
    own := by rw [ks]; exact r.own
    kap := by rw [ks]; exact fun a ha => ⟨(r.kap a ha).1, fun y hy => ⟨fun q => ((r.kap a ha).2 y hy).1 (H q), ((r.kap a ha).2 y hy).2⟩⟩
    ap := by rw [ks]; exact r.ap
    rt := fun c hc => by rw [ks]; exact rok (r.rt c (rw' c hc))
    d88 := r.d88
    fix := by rw [ks]; exact fun x hx => ⟨fun q => (r.fix x hx).1 (H q), (r.fix x hx).2⟩ }
  -- the arena
  have a0 := V r.i73 (by decide) (by decide) (by decide)
  have a1 : read64 m'.mem (acW M tp + 48136) = if Rcx.arU (acW M tp) M then UInt64.ofNat G.la else read64 M (acW M tp + 48136) := by
    refine S.ae.trans ?_
    by_cases c : Rcx.arU (acW M tp) M
    · rw [ite_eq_left c, ite_eq_left ((arU_iff h r).mpr c)]; rfl
    · rw [ite_eq_right c, ite_eq_right fun q => c ((arU_iff h r).mp q)]; exact (ac_rd h r).2
  have nu : ¬ Rcx.arU (acW M tp) m'.mem := fun u => by
    obtain ⟨u1, u2, u3, u4⟩ := u
    rw [show read64 m'.mem (acW M tp + 0xBC00) = _ from a0] at u3 u4
    rw [show read64 m'.mem (acW M tp + 0xBC08) = _ from a1] at u4
    by_cases c : Rcx.arU (acW M tp) M
    · have k := r.ar; rw [ite_eq_left c] at k
      rw [ite_eq_left c, show read64 M (acW M tp + 48128) = _ from k.1.1] at u4; omega
    · rw [ite_eq_right c] at u4
      refine c ⟨?_, u2, u3, u4⟩
      have e0 := V r.i71 (by decide) (by decide) (by decide)
      exact (readZ_agree fun i hi => by
        have e : i.toUInt64.toNat = i := Gcr.on (by omega)
        rw [← read64_byte M 0x10000DC0 i.toUInt64 (by omega), ← read64_byte m'.mem 0x10000DC0 i.toUInt64 (by omega), e0]).trans u1
  have o0 := (r.or_ (G' := G.em) (M' := m'.mem) hu ha r.i73 (by decide)).trans a0
  have o1 := (r.or_ (G' := G.em) (M' := m'.mem) hu ha r.i38 (by decide)).trans a1
  have hs := s_same h r S
  -- where it has not been emptied, it is looked at if it was
  have an : ¬ Rcx.arU (acW M tp) M → (othAt G.em m'.mem tp).anA → (𝐎).anA := fun c ⟨_, a⟩ => by
    rw [hs.tb, hs.rp _ .bd, r.band, o0] at a
    refine ⟨?_, by rw [r.band, r.or_ rfl rfl r.i73 (by decide)]; exact a⟩
    show read64 (asM (useW M tp).da (acW M tp) M) ((useW M tp).da + 0x13000 + 136) = 0
    rw [tb_136, asM_ar, ite_eq_right c]
  refine r.next R rfl (fun _ => H) hu ha (by rw [gate_of (Vk (i := 13) rfl (by decide) (by decide))]; exact r.on) (fun k hk => V (r.i75 hk) (by omega) (by omega) (by omega)) (V r.i74 (by decide) (by decide) (by decide))
    hs (fun y h1 h2 h3 => ?_) (by rw [ite_eq_right nu]; rfl) (fun a o ho => ?_) (fun a => ?_) (by rw [ks]; exact r.xap) (fun c hc => by rw [ks]; exact rok (r.rO c hc)) fun c hc => r.rX c (.inl (rw' c hc))
  · show bitAt (asM (useW m'.mem tp).da (acW m'.mem tp) m'.mem) G.c G.pb y = bitAt (asM (useW M tp).da (acW M tp) M) G.c G.pb y
    rw [hu, ha, r.asb h1 h2, r.asb h1 h2]; exact s_bit h r S h1 h2 h3
  · split at ho
    · cases ho
    · rename_i c; exact ⟨ho, an c a⟩
  · rw [o0, o1]
    by_cases c : Rcx.arU (acW M tp) M
    · have k := r.ar; rw [ite_eq_left c] at k
      rw [ite_eq_left c, ite_eq_left c, show read64 M (acW M tp + 48128) = _ from k.1.1, Gcr.on r.ok.lim.2.2.1]
      exact ⟨rfl, Nat.mod_eq_zero_of_dvd r.ok.al.2.2.2.2.1, r.ok.lim.2.2.1, nofun, nofun⟩
    · rw [ite_eq_right c, ite_eq_right c]
      have A := an c a
      have w := r.ak A
      rw [r.or_ rfl rfl r.i73 (by decide), r.or_ rfl rfl r.i38 (by decide)] at w
      refine w.next rfl (fun _ => H) (r.nh w (fun o ho k => .ao A ho k) fun c q => .inr (.inr ⟨A, q⟩)) (fun o ho k => hs.rp _ (.ao A ho k)) fun y h1 h2 h3 => ?_
      show bitAt (asM (useW m'.mem tp).da (acW m'.mem tp) m'.mem) G.c G.pb y = bitAt (asM (useW M tp).da (acW M tp) M) G.c G.pb y
      rw [hu, ha, r.asb h1 h2, r.asb h1 h2]; exact s_bit h r S h1 h2 h3
end

/-! ## The program's own steps -/

section
variable {E : Env} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {M M' : Nat → UInt8} {va va' tp : UInt64}
local notation "𝐎" => othAt G M tp
local notation "𝐎'" => othAt G M' tp
local notation "𝐋" => kws M tp ++ (xws M tp ++ [0x10000D88])

/-- **What leaves alone the words that the collector goes by, and those that say where the others' roots are**, keeps all ready for a collection for all, if it keeps the marks right.  As with `Ready.win`,
the counts of the caller's values and bindings may change, and its bindings' window may move. -/
theorem ReadyS.win (r : ReadyS E G PL AL M va tp) (hk : Kept G M' va'.toNat) (hd : read64 M' 0x10000D88 = 0)
    (hw : ∀ a ∈ kws M tp, a ∉ cfL → a ∉ cntL tp (hbW M tp) → a ≠ 268438880 → read64 M' a = read64 M a) (hx : ∀ a ∈ xws M tp, read64 M' a = read64 M a)
    (ho : ∀ w, (𝐎).KP PL AL w → read64 M' w = read64 M w) (hbit : ∀ y, G.pb ≤ y → y < G.pe → ¬ G.H y → bitAt M' G.c G.pb y = bitAt M G.c G.pb y)
    (hb : WinOk E G (useW M tp) tp (hbW M' tp)) (hbx : ∀ a ∈ bwL (hbW M' tp), ∀ b ∈ xws M tp ++ [0x10000D88], Ap a b)
    (hbo : ∀ c, (𝐎).Oth PL AL c → ∀ y, c ≤ y → y < c + 8 → ∀ a ∈ bwL (hbW M' tp), ¬ Bw a y)
    (hr : ∀ c, Rw M' tp c → RtOk E G (kwL (useW M tp) tp (hbW M' tp)) c ∧ ∀ y, c ≤ y → y < c + 8 → (∀ w ∈ xws M tp, ¬ Bw w y) ∧ ∀ w, (𝐎).KO PL AL w → ¬ Bw w y) :
    ReadyS E G PL AL M' va' tp := by
  have w := fun i x (e : (kws M tp)[i]? = some x) (h : i < 18 ∨ (20 < i ∧ i < 26) ∨ 29 < i) =>
    hw x (List.mem_of_getElem? e) (r.nc i e (by omega)) (r.ncnt i (by omega) e) fun q => absurd (r.ix (e.trans (congrArg some q)) (j := 27) rfl) (by omega)
  have V : ∀ {i : Nat} {x : UInt64}, (xws M tp ++ [0x10000D88])[i]? = some x → i < 57 → read64 M' x = read64 M x := fun {i x} e hi => by
    rw [List.getElem?_append_left (by rw [lx57 r]; exact hi)] at e; exact hx x (List.mem_of_getElem? e)
  have X : ∀ {i : Nat} {x : UInt64}, 𝐋[34 + i]? = some x → i < 57 → read64 M' x = read64 M x := fun {i x} e hi => V ((r.ixX i).symm.trans e) hi
  have hu : useW M' tp = useW M tp := (r.toRdy.use fun i x e h => w i x e (by omega)).1
  have ks : kws M' tp = kwL (useW M tp) tp (hbW M' tp) := by show kwL _ _ _ = _; rw [hu]
  have a72 := X (i := 38) r.i72 (by decide)
  have ha : acW M' tp = acW M tp := by unfold acW; rw [hu]; exact a72
  have a0 := X (i := 39) r.i73 (by decide)
  have a1 := X (i := 4) r.i38 (by decide)
  have aL := X (i := 37) r.i71 (by decide)
  have eL : readZ M' 0x10000DC0 4 = readZ M 0x10000DC0 4 := readZ_agree fun i hi => by
    have e : i.toUInt64.toNat = i := Gcr.on (by omega)
    rw [← read64_byte M' 0x10000DC0 i.toUInt64 (by omega), ← read64_byte M 0x10000DC0 i.toUInt64 (by omega), aL]
  have aU : Rcx.arU (acW M tp) M' ↔ Rcx.arU (acW M tp) M := by
    unfold Rcx.arU
    rw [eL, show read64 M' (acW M tp + 0xBC00) = read64 M (acW M tp + 0xBC00) from a0, show read64 M' (acW M tp + 0xBC08) = read64 M (acW M tp + 0xBC08) from a1]
  have hs : SameP 𝐎' 𝐎 PL AL := ⟨congrArg Use.cpu hu, congrArg Use.da hu, fun w hw => r.kr hu ha hw (ho w hw)⟩
  have o0 : (𝐎').r (acW M tp + 48128) = (𝐎).r (acW M tp + 48128) := (r.or_ hu ha r.i73 (by decide)).trans (a0.trans (r.or_ rfl rfl r.i73 (by decide)).symm)
  have o1 : (𝐎').r (acW M tp + 48136) = (𝐎).r (acW M tp + 48136) := (r.or_ hu ha r.i38 (by decide)).trans (a1.trans (r.or_ rfl rfl r.i38 (by decide)).symm)
  have oA : (𝐎').r ((𝐎).tb + 136) = (𝐎).r ((𝐎).tb + 136) := by
    show read64 (asM (useW M' tp).da (acW M' tp) M') ((useW M tp).da + 0x13000 + 136) = read64 (asM (useW M tp).da (acW M tp) M) ((useW M tp).da + 0x13000 + 136)
    rw [hu, ha, tb_136, asM_ar, asM_ar, show read64 M' (acW M tp + 0xBC08) = read64 M (acW M tp + 0xBC08) from a1]
    by_cases c : Rcx.arU (acW M tp) M
    · rw [ite_eq_left c, ite_eq_left (aU.mpr c)]
    · rw [ite_eq_right c, ite_eq_right fun q => c (aU.mp q)]
  have an : (𝐎').anA → (𝐎).anA := fun ⟨b, a⟩ => by
    rw [hs.tb, oA] at b; rw [hs.tb, hs.rp _ .bd, r.band, o0] at a
    exact ⟨b, by rw [r.band]; exact a⟩
  have bt : ∀ y, G.pb ≤ y → y < G.pe → ¬ G.H y → bitAt (𝐎').M0 G.c G.pb y = bitAt (𝐎).M0 G.c G.pb y := fun y h1 h2 h3 => by
    show bitAt (asM (useW M' tp).da (acW M' tp) M') G.c G.pb y = bitAt (asM (useW M tp).da (acW M tp) M) G.c G.pb y
    rw [hu, ha, r.asb h1 h2, r.asb h1 h2]; exact hbit y h1 h2 h3
  have old := fun a (h : a ∈ kwL (useW M tp) tp (hbW M' tp)) => kwL_mem (hbW M tp) h
  refine r.next (r.toRdy.win hk (fun _ => hd) hw hb fun c hc => (hr c hc).1) rfl (fun _ => id) hu ha (by rw [gate_of (w 13 _ rfl (by decide))]; exact r.on)
    (fun k hk => X (i := 41 + k) (by rw [show 34 + (41 + k) = 75 + k by omega]; exact r.i75 hk) (by omega)) (X (i := 40) r.i74 (by decide)) hs bt (by
      by_cases c : Rcx.arU (acW M tp) M
      · have k := r.ar; rw [ite_eq_left c] at k
        rw [ite_eq_left (aU.mpr c), show read64 M' (acW M tp + 0xBC00) = read64 M (acW M tp + 0xBC00) from a0, show read64 M' (acW M tp + 0xBC08) = read64 M (acW M tp + 0xBC08) from a1]; exact k
      · have k := r.ar; rw [ite_eq_right c] at k
        rw [ite_eq_right fun q => c (aU.mp q)]; exact k)
    (fun a o ho => ⟨ho, an a⟩) (fun a => ?_) ?_ (fun c hc => ?_) fun c hc => (hr c hc).2
  · have A := an a
    have w := r.ak A
    rw [o0, o1]
    exact w.next rfl (fun _ => id) (r.nh w (fun o ho k => .ao A ho k) fun c q => .inr (.inr ⟨A, q⟩)) (fun o ho k => hs.rp _ (.ao A ho k)) bt
  · obtain ⟨p1, p2, p3⟩ := List.pairwise_append.mp r.xap
    refine List.pairwise_append.mpr ⟨?_, p2, fun a ha b hb' => ?_⟩
    · exact (r.toRdy.win hk (fun _ => hd) hw hb fun c hc => (hr c hc).1).ap
    · rw [ks] at ha
      exact (old a ha).elim (fun h => p3 a h b hb') fun h => hbx a h b hb'
  · rw [ks]
    have q := r.rO c hc
    exact ⟨q.1, q.2.1, fun y h1 h2 => ⟨(q.2.2 y h1 h2).1, (q.2.2 y h1 h2).2.1, (q.2.2 y h1 h2).2.2.1, fun a ha => (old a ha).elim ((q.2.2 y h1 h2).2.2.2.1 a) (hbo c hc y h1 h2 a), (q.2.2 y h1 h2).2.2.2.2⟩⟩

/-- With the window where it was. -/
theorem ReadyS.roots (r : ReadyS E G PL AL M va tp) (hk : Kept G M' va'.toNat) (hd : read64 M' 0x10000D88 = 0)
    (hw : ∀ a ∈ kws M tp, a ∉ cfL → a ∉ cntL tp (hbW M tp) → read64 M' a = read64 M a) (hx : ∀ a ∈ xws M tp, read64 M' a = read64 M a)
    (ho : ∀ w, (𝐎).KP PL AL w → read64 M' w = read64 M w) (hbit : ∀ y, G.pb ≤ y → y < G.pe → ¬ G.H y → bitAt M' G.c G.pb y = bitAt M G.c G.pb y)
    (hr : ∀ c, Rw M' tp c → RtOk E G (kws M tp) c ∧ ∀ y, c ≤ y → y < c + 8 → (∀ w ∈ xws M tp, ¬ Bw w y) ∧ ∀ w, (𝐎).KO PL AL w → ¬ Bw w y) : ReadyS E G PL AL M' va' tp := by
  have hb : hbW M' tp = hbW M tp := by unfold hbW; rw [hw _ (kwM 27 rfl) (by decide) (r.ncnt 27 (by decide) rfl)]
  have m : ∀ a ∈ bwL (hbW M tp), a ∈ kws M tp := fun a h => List.mem_of_mem_drop (i := 28) (List.mem_append.mpr (.inl h) : a ∈ bwL (hbW M tp) ++ 0x10000CC8 :: thL (useW M tp) tp)
  exact r.win hk hd (fun a h1 h2 h3 _ => hw a h1 h2 h3) hx ho hbit (by rw [hb]; exact r.winOk) (by rw [hb]; exact fun a h => (List.pairwise_append.mp r.xap).2.2 a (m a h))
    (by rw [hb]; exact fun c hc y h1 h2 a h => ((r.rO c hc).2.2 y h1 h2).2.2.2.1 a (m a h)) (by rw [hb]; exact hr)

/-- **What leaves all of them alone.** -/
theorem ReadyS.keep (r : ReadyS E G PL AL M va tp) (hk : Kept G M' va'.toNat) (hd : ∀ y, Bw 0x10000D88 y → M' y = M y) (hw : ∀ a ∈ kws M tp, a ∉ cfL → ∀ y, Bw a y → M' y = M y)
    (hx : ∀ a ∈ xws M tp, ∀ y, Bw a y → M' y = M y) (ho : ∀ w, (𝐎).KP PL AL w → ∀ y, Bw w y → M' y = M y)
    (hbit : ∀ y, G.pb ≤ y → y < G.pe → ¬ G.H y → bitAt M' G.c G.pb y = bitAt M G.c G.pb y) : ReadyS E G PL AL M' va' tp := by
  have w : ∀ a ∈ kws M tp, a ∉ cfL → read64 M' a = read64 M a := fun a h1 h2 => rd_bytes (r.kap a h1).1 (hw a h1 h2)
  have hb : hbW M' tp = hbW M tp := by unfold hbW; rw [w _ (kwM 27 rfl) (by decide)]
  refine r.roots hk ((rd_bytes (by decide) hd).trans (r.od r.first)) (fun a h1 h2 _ => w a h1 h2) (fun a h => rd_bytes (r.xO a h).1 (hx a h)) (fun a h => rd_bytes (r.kO a (.kp h)).1.1 (ho a h)) hbit fun c h => ?_
  have h := (Rw_congr hb (fun a h => ?_) c).mp h
  · exact ⟨r.rt c h, r.rX c (.inl h)⟩
  · simp only [cntL, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact w _ (kwM 26 rfl) (r.nc 26 rfl (by decide))
    · exact w _ (kwM 28 rfl) (r.nc 28 rfl (by decide))
    · exact w _ (kwM 29 rfl) (r.nc 29 rfl (by decide))

/-- What writes nothing but the heap and its marks. -/
theorem ReadyS.heap (r : ReadyS E G PL AL M va tp) (hk : Kept G M' va'.toNat) (h : ∀ y, y < 2 ^ 64 → ¬ G.H y → ¬ G.In y → M' y = M y)
    (hbit : ∀ y, G.pb ≤ y → y < G.pe → ¬ G.H y → bitAt M' G.c G.pb y = bitAt M G.c G.pb y) : ReadyS E G PL AL M' va' tp :=
  r.keep hk (fun y hy => by
      have := (r.rt _ (.inl (show 0x10000D88 ∈ fixR by decide))).2.2 y hy.1 hy.2
      exact h y (by have : y < (0x10000D88 : UInt64).toNat + 8 := hy.2; have e : (0x10000D88 : UInt64).toNat = 0x10000D88 := rfl; omega) this.1 this.2.1)
    (fun a ha _ y hy => by
      obtain ⟨k1, k2⟩ := r.kap a ha
      exact h y (by have := hy.2; omega) (k2 y hy).1 (k2 y hy).2.1)
    (fun a ha y hy => by
      obtain ⟨k1, k2⟩ := r.xO a ha
      exact h y (by have := hy.2; omega) (k2 y hy).2.1 (k2 y hy).2.2.1)
    (fun a ha y hy => by
      obtain ⟨k1, k2⟩ := (r.kO a (.kp ha)).1
      exact h y (by have := hy.2; omega) (k2 y hy).2.1 (k2 y hy).2.2.1) hbit

/-- Whoever sees the program's bytes the same finds it ready. -/
theorem ReadyS.mach (r : ReadyS E G PL AL M va tp) (h : ∀ x : UInt64, E.O x → M' x.toNat = M x.toNat) : ReadyS E G PL AL M' va tp := by
  have k : ∀ y, y < 2 ^ 64 → E.O (UInt64.ofNat y) → M' y = M y := fun y l o => by have := h _ o; rwa [Gcr.on l] at this
  exact r.keep (r.kept.mach r.ok r.mine h) (fun y hy => k y (by have : y < (0x10000D88 : UInt64).toNat + 8 := hy.2; have e : (0x10000D88 : UInt64).toNat = 0x10000D88 := rfl; omega) (r.d88 y hy))
    (fun a h1 h2 y hy => k y (by have := (r.kap a h1).1; have := hy.2; omega) (r.own a h1 h2 y hy))
    (fun a ha y hy => k y (by have := (r.xO a ha).1; have := hy.2; omega) ((r.xO a ha).2 y hy).1)
    (fun a ha y hy => k y (by have := (r.kO a (.kp ha)).1.1; have := hy.2; omega) ((r.kO a (.kp ha)).1.2 y hy).1)
    fun y h1 h2 _ => bitAt_agree (B := G.toBm) true h1 h2 fun x hx => k x (hx.elim (fun q => Nat.lt_trans q.2 r.ok.bm.b) fun q => Nat.lt_trans q.2 r.ok.bm.c) (r.mine x (.inr hx))

/-- The place of a new object and one outside the heap have different marks. -/
theorem ReadyS.gr_ne (r : ReadyS E G PL AL M va tp) {a y : Nat} (a16 : a % 16 = 0) (lo : G.lo ≤ a) (hi : a + 16 ≤ G.hi) (h1 : G.pb ≤ y) (h3 : ¬ G.H y) : gr G.pb a ≠ gr G.pb y := fun e => by
  have p := Nat.mod_eq_zero_of_dvd r.ok.al.2.2.2.2.2.2
  have c := (r.ok.cov a (.inl ⟨lo, by omega⟩)).1
  unfold gr at e; exact h3 (.inl ⟨by omega, by omega⟩)

/-- **An allocation.** -/
theorem ReadyS.opM {o : Op} {s s' : S} (r : ReadyS E G PL AL s.mem (s.reg 17) tp) (hin : InAlloc o = true) (hok : o.ok) (hst : step s o = .next s') (hr : Rm G (s.reg 17).toNat (sizeA s o)) (hf : NoF G s o) :
    ReadyS E G PL AL (outM E.g o s s').mem ((outM E.g o s s').reg 17) tp := by
  have ho := r.ok; have lo := r.kept.lo; have hi := hr.hi; have ⟨s1, s2⟩ := sizeA_16 s hin
  have ct := ho.cov (s.reg 17).toNat (.inl ⟨lo, by omega⟩)
  have out : ∀ y, y < 2 ^ 64 → ¬ G.H y → (outM E.g o s s').mem y = marksG E.g o s.mem (s.reg 17) y := fun y ly h1 => by
    have := objA_out (s := s) (g := marksG E.g o s.mem (s.reg 17)) (x := UInt64.ofNat y) hin hok (fun _ _ _ _ => by have := ho.lim; omega) (by
      rw [toNat_sub, Gcr.on ly]
      have : ¬ ((s.reg 17).toNat ≤ y ∧ y < (s.reg 17).toNat + sizeA s o) := fun q => h1 (.inl ⟨by omega, by omega⟩)
      have := (s.reg 17).toNat_lt; have := ho.lim; omega)
    rwa [Gcr.on ly] at this
  refine r.heap (r.kept.opM r.ok r.cfgs hin hok hst hr hf) (fun y ly h1 h2 => (out y ly h1).trans (marksG_off r.cfgs ho o ct.1 ct.2 h2)) fun y h1 h2 h3 => ?_
  refine (bitAt_agree (B := G.toBm) true h1 h2 fun x hx => out x (hx.elim (fun q => Nat.lt_trans q.2 ho.bm.b) fun q => Nat.lt_trans q.2 ho.bm.c) fun q => (ho.heap x q).2 hx).trans ?_
  refine (marksG_bit r.cfgs ho o ct.1 ct.2 true h1 h2).trans ?_
  rw [decide_eq_false (r.gr_ne r.kept.al lo (by omega) h1 h3), Bool.and_false, Bool.or_false]; rfl

/-- **A new double or single.** -/
theorem ReadyS.bM {o : BOp} {B B' : Act} (r : ReadyS E G PL AL B.s.mem (B.s.reg 17) tp) (hs : ∀ d v, o ≠ .sap d v) (hst : stepBM E.g B o = some B') (hr : Rm G (B.s.reg 17).toNat o.size) :
    ReadyS E G PL AL B'.s.mem (B'.s.reg 17) tp := by
  have ho := r.ok; have lo := r.kept.lo; have hi := hr.hi
  have sz : o.size = 48 := by cases o <;> first | rfl | exact absurd rfl (hs _ _)
  have ct := ho.cov (B.s.reg 17).toNat (.inl ⟨lo, by omega⟩)
  have kp := r.kept.bM r.ok r.cfgs hs hst hr
  obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hst
  have mk : markG E.g 0xE18 B.s.mem (B.s.reg 17) = _ := markG_setB r.cfgs ho false ct.1 ct.2
  have out : ∀ y, y < 2 ^ 64 → ¬ G.H y → o.put (markG E.g 0xE18 B.s.mem (B.s.reg 17)) (B.s.reg 17) w y = markG E.g 0xE18 B.s.mem (B.s.reg 17) y := fun y ly h1 => by
    have := bput_out (o := o) (g := markG E.g 0xE18 B.s.mem (B.s.reg 17)) (a := B.s.reg 17) (w := w) (x := UInt64.ofNat y) (by
      rw [toNat_sub, Gcr.on ly]
      have : ¬ ((B.s.reg 17).toNat ≤ y ∧ y < (B.s.reg 17).toNat + o.size) := fun q => h1 (.inl ⟨by omega, by omega⟩)
      have := (B.s.reg 17).toNat_lt; have := ho.lim; omega)
    rwa [Gcr.on ly] at this
  refine r.heap kp (fun y ly h1 h2 => (out y ly h1).trans (by rw [mk]; exact setB_off false ct.1 ct.2 h2)) fun y h1 h2 h3 => ?_
  refine (bitAt_agree (B := G.toBm) true h1 h2 fun x hx => out x (hx.elim (fun q => Nat.lt_trans q.2 ho.bm.b) fun q => Nat.lt_trans q.2 ho.bm.c) fun q => (ho.heap x q).2 hx).trans ?_
  rw [mk]; refine (setB_bit ho.bm false true ct.1 ct.2 h1 h2).trans ?_
  rw [decide_eq_false (r.gr_ne r.kept.al lo (by omega) h1 h3), Bool.and_false, Bool.or_false]; rfl

/-- **A store** of a word, in no bitmap and in none of those words; in an object's first word only as in `Kept.store`.  It may well be where another thread has a root. -/
theorem ReadyS.store (r : ReadyS E G PL AL M va tp) {a : Nat} {v : UInt64} (ha : a + 8 ≤ 2 ^ 64) (hb : ∀ y, G.In y → y < a ∨ a + 8 ≤ y)
    (hw : ∀ x k, Sta G M x k → (x + 8 ≤ a ∨ a + 8 ≤ x) ∨ (x = a ∧ k = true ∧ ¬ Fwd G v.toNat))
    (h : ∀ w ∈ 0x10000D88 :: (kws M tp ++ xws M tp), w ∉ cfL → w.toNat + 8 ≤ a ∨ a + 8 ≤ w.toNat) (ho : ∀ w, (𝐎).KP PL AL w → w.toNat + 8 ≤ a ∨ a + 8 ≤ w.toNat) : ReadyS E G PL AL (write64 M (UInt64.ofNat a) v) va tp := by
  have nc : ∀ w ∈ xws M tp, w ∉ cfL := fun w hw q => by
    have m : w ∈ kws M tp := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at q
      rcases q with rfl | rfl | rfl
      · exact kwM 18 rfl
      · exact kwM 19 rfl
      · exact kwM 20 rfl
    have := (List.pairwise_append.mp r.xap).2.2 w m w (List.mem_append_left _ hw); unfold Ap at this; omega
  exact r.keep (r.kept.store r.ok ha hb hw) (fun y hy => wr_other ha (by have := h _ (List.mem_cons_self ..) (by decide); unfold Bw at hy; omega))
    (fun w h1 h2 y hy => wr_other ha (by have := h _ (List.mem_cons_of_mem _ (List.mem_append_left _ h1)) h2; unfold Bw at hy; omega))
    (fun w h1 y hy => wr_other ha (by have := h _ (List.mem_cons_of_mem _ (List.mem_append_right _ h1)) (nc w h1); unfold Bw at hy; omega))
    (fun w h1 y hy => wr_other ha (by have := ho w h1; unfold Bw at hy; omega))
    fun y h1 h2 _ => bitAt_agree (B := G.toBm) true h1 h2 fun x hx => wr_other ha (hb x hx)

/-- In the heap it is in none of them. -/
theorem ReadyS.storeH (r : ReadyS E G PL AL M va tp) {a : Nat} {v : UInt64} (ha : ∀ y, a ≤ y → y < a + 8 → G.H y)
    (hw : ∀ x k, Sta G M x k → (x + 8 ≤ a ∨ a + 8 ≤ x) ∨ (x = a ∧ k = true ∧ ¬ Fwd G v.toNat)) : ReadyS E G PL AL (write64 M (UInt64.ofNat a) v) va tp := by
  have l : a + 8 ≤ 2 ^ 64 := by have := r.ok.cov _ (ha (a + 7) (by omega) (by omega)); have := r.ok.bm.pe; omega
  have key : ∀ w : Nat, (∀ y, w ≤ y → y < w + 8 → ¬ G.H y) → w + 8 ≤ a ∨ a + 8 ≤ w := fun w n => by
    have q1 := n w; have q2 := n a; have q3 := ha w; have q4 := ha a
    by_cases c : w ≤ a
    · by_cases d : a < w + 8
      · exact absurd (q4 (by omega) (by omega)) (q2 c d)
      · omega
    · by_cases d : w < a + 8
      · exact absurd (q3 (by omega) d) (q1 (by omega) (by omega))
      · omega
  refine r.store l (fun y hy => ?_) hw (fun w hm _ => key _ ?_) fun w hm => key _ fun y h1 h2 => ((r.kO w (.kp hm)).1.2 y ⟨h1, h2⟩).2.1
  · by_cases c : a ≤ y ∧ y < a + 8
    · exact absurd hy (r.ok.heap y (ha y c.1 c.2)).2
    · omega
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact fun y h1 h2 => ((r.rt _ (.inl (show 0x10000D88 ∈ fixR by decide))).2.2 y h1 h2).1
    · rcases List.mem_append.mp hm with hm | hm
      · exact fun y h1 h2 => ((r.kap w hm).2 y ⟨h1, h2⟩).1
      · exact fun y h1 h2 => ((r.xO w hm).2 y ⟨h1, h2⟩).2.1

/-- **There is room**, whatever is in the space, if nothing is in the arena: the other space is as large. -/
theorem ReadyS.fits (r : ReadyS E G PL AL M va tp) (hl : G.la = G.lb) : (va.toNat - G.lo) + (G.lb - G.la) ≤ G.te - G.ts := by
  have := r.sz; have := r.kept.wf.hi; omega
end
end A64proof.Gcr
