import A64proof.Proofs.ReadyStop

/-!
# At such a call the collector runs

`stops_of`, `als_of`, `fs_of` and the others: what `call_stopped` asks, from `ReadyS`.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

theorem wr_congr {M N : Nat → UInt8} {a v : UInt64} {y : Nat} (h : M y = N y) : write64 M a v y = write64 N a v y := by unfold write64; rw [h]

theorem wi_sm {C : Rcx} {M0 P N : Nat → UInt8} {ac : UInt64} {K D W : Nat → Prop} : (C.wi M0 K D W).sm ac P N = C.sm ac P N := by
  unfold Rcx.sm Rcx.sC Rcx.sK Rcx.sB Rcx.sA
  simp only [wi_sa]; rfl
/-- `Stops`, for the same call with other words that stay and other roots. -/
theorem wi_stops {C : Rcx} {m : A64proof.A} {t ac : UInt64} {N : Nat → UInt8} {K D W : Nat → Prop} (B : EntB C m t N) (first : C.rb = 0x10000040) (tab : read64 m.mem 0x10000DA8 ≠ 0) (band : read64 m.mem (C.sa ac 12) = ac)
    (ln : ∀ i, i < 31 → (C.sa ac i).toNat + 8 ≤ 2 ^ 64) (ap : ∀ i, i < 31 → ∀ j, j < 8 → i ≠ j → Ap (C.sa ac i) (C.sa ac j)) (ae : ∀ i, i < 31 → 8 ≤ i → ∀ j, j < 40 → Ap (C.sa ac i) (C.ea j))
    (ea : ∀ i, i < 52 → 32 ≤ i → ∀ j, j < 8 → Ap (C.ea i) (C.sa ac j))
    (still : ∀ i, i < 16 → (UInt64.ofNat i + 1) <<< (1 : Nat).toUInt64 ≠ C.tok → read64 m.mem (C.sa ac (15 + i)) ≠ 3) : Stops (C.wi (C.sm ac m.mem N) K D W) m t ac N where
  toEntB := wi_entB B
  first := first
  tab := tab
  band := by rw [wi_sa]; exact band
  ln i hi := by rw [wi_sa]; exact ln i hi
  ap i hi j hj n := by rw [wi_sa, wi_sa]; exact ap i hi j hj n
  ae i hi h j hj := by rw [wi_sa, wi_ea]; exact ae i hi h j hj
  ea i hi h j hj := by rw [wi_sa, wi_ea]; exact ea i hi h j hj
  still i hi n := by rw [wi_sa]; exact still i hi n
  mem := wi_sm.symm

section
variable {E : Env} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {M : Nat → UInt8} {va tp a t : UInt64} {code : List UInt32} {base : Nat} {m : A64proof.A}
variable (h : AtGc E base a M va tp m) (r : ReadyS E G PL AL M va tp)
local notation "𝐂" => rcx E G m M code base a t
local notation "𝐒" => rcxS E G PL AL m M code base a t
local notation "𝐎" => othAt G M tp

include r in
theorem ownK {i : Nat} (hi : i < 34) (n : i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 20) {x : UInt64} (hx : (kws M tp ++ (xws M tp ++ [0x10000D88]))[i]? = some x) : ∀ y, Bw x y → E.O (UInt64.ofNat y) := by
  have e := (r.ixK hi).symm.trans hx
  exact r.own x (List.mem_of_getElem? e) (r.nc i e n)
include r in
theorem ownX {i : Nat} (h1 : 34 ≤ i) (h2 : i < 91) {x : UInt64} (hx : (kws M tp ++ (xws M tp ++ [0x10000D88]))[i]? = some x) : ∀ y, Bw x y → E.O (UInt64.ofNat y) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = 34 + j := ⟨i - 34, by omega⟩
  have e := (r.ixX j).symm.trans hx
  have l : (xws M tp).length = 57 := by show (xwW _ _ _ ++ xwR _ _).length = 57; rw [List.length_append]; unfold xwW xwR; rw [List.length_append, List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]; rfl
  rw [List.getElem?_append_left (by omega)] at e
  have hm := List.mem_of_getElem? e
  exact fun y hy => ((r.xO x hm).2 y hy).1
theorem rec_eq (k : Nat) : (𝐎).rw_ k 360 = (useW M tp).da + 0x13168 + UInt64.ofNat (128 * k) := by
  have g : ∀ x d a b c : UInt64, a + b = c → x + (d + a) + b = d + c + x := fun x d a b c e => by rw [← e]; ac_rfl
  unfold Rcx.rw_ Rcx.tb
  rw [show (𝐎).da = (useW M tp).da from rfl, g _ _ 0x13000 360 0x13168 (by decide)]

include h r in
theorem stops_of : Stops 𝐒 m t (acW M tp) (𝐂).M0 := by
  have B := ready_entB h r.toRdy (code := code) (t := t)
  have S := fun {i} (hi : i < 31) => saAt h r (code := code) (t := t) hi
  have Ea := fun {i} (hi : i < 52) => eaAt h r (code := code) (t := t) hi
  have u := use_eq h r.toRdy (code := code) (base := base) (t := t)
  have rd := fun {i x} (hx : (kws M tp ++ (xws M tp ++ [0x10000D88]))[i]? = some x) (ho : ∀ y, Bw x y → E.O (UInt64.ofNat y)) => at_rd h (lOk r hx).1 ho
  have q : 𝐒 = (𝐂).wi ((𝐂).sm (acW M tp) m.mem (𝐂).M0) (𝐒).K (𝐒).D (𝐒).W := by obtain rfl := h.tp; rfl
  rw [q]
  refine wi_stops B ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact u.1.trans r.first
  · have e := r.ixK (i := 11) (by decide)
    rw [rd e (ownK r (by decide) (by decide) e), ← use_da r.toRdy]; exact r.da
  · have e : IsAt M tp m.sp ((𝐂).sa (acW M tp) 12) (.l 72) := S (i := 12) (by decide)
    refine (rd e (ownX r (by decide) (by decide) e)).trans ?_
    show read64 M ((𝐂).da + 0x13058) = _; rw [u.2.2.2]; rfl
  · exact fun i hi => (S hi).lt h r
  · exact fun i hi j hj n => (S hi).ap h r (S (by omega)) ((by decide : ∀ i, i < 31 → ∀ j, j < 8 → i ≠ j → (saL i).ap (saL j) = true) i hi j hj n)
  · exact fun i hi h8 j hj => (S hi).ap h r (Ea (by omega)) ((by decide : ∀ i, i < 31 → 8 ≤ i → ∀ j, j < 40 → (saL i).ap (eaL j) = true) i hi h8 j hj)
  · exact fun i hi h32 j hj => (Ea hi).ap h r (S (by omega)) ((by decide : ∀ i, i < 52 → 32 ≤ i → ∀ j, j < 8 → (eaL i).ap (saL j) = true) i hi h32 j hj)
  · intro k hk n
    have e : IsAt M tp m.sp ((𝐂).sa (acW M tp) (15 + k)) (saL (15 + k)) := S (by omega)
    have q : (𝐂).sa (acW M tp) (15 + k) = (𝐎).rw_ k 360 := by
      rw [rec_eq k, ← u.2.2.2]
      have g : ∀ ac, (𝐂).sa ac (15 + k) = (𝐂).da + 0x13168 + UInt64.ofNat (128 * (15 + k - 15)) := fun ac => by unfold Rcx.sa; split <;> first | omega | rfl
      rw [g, Nat.add_sub_cancel_left]
    have e : IsAt M tp m.sp ((𝐂).sa (acW M tp) (15 + k)) (.l (75 + k)) := by
      rwa [(by decide : ∀ k, k < 16 → saL (15 + k) = .l (75 + k)) k hk] at e
    show read64 m.mem ((𝐂).sa (acW M tp) (15 + k)) ≠ 3
    rw [rd e (ownX r (by omega) (by omega) e), q]
    refine r.still k hk fun q => n ?_
    obtain rfl := h.tp; exact q

include h r in
/-- What it has done to memory before it looks at a root: these words, and those of the entry. -/
theorem m0_off {y : Nat} (h1 : ∀ j, j < 8 → ¬ Bw ((𝐂).sa (acW M tp) j) y) (h2 : ∀ i, i < 40 → ¬ Bw ((𝐂).ea i) y) : (𝐒).M0 y = m.mem y :=
  ((stops_of h r (code := code) (t := t)).kM y h1).trans ((ready_em h r.toRdy (code := code) (t := t)).fr y h2)
include h r in
/-- What is read of the program's words. -/
theorem vS {i : Nat} {x : UInt64} (hx : (kws M tp ++ (xws M tp ++ [0x10000D88]))[i]? = some x) (hi : 11 ≤ i ∧ i < 91 ∧ i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 20) (d : i ≠ 22 ∧ i ≠ 23 ∧ i ≠ 24 ∧ i ≠ 34) :
    (𝐒).r x = read64 M x := by
  have ho : ∀ y, Bw x y → E.O (UInt64.ofNat y) := by
    by_cases c : i < 34
    · exact ownK r c (by omega) hx
    · exact ownX r (by omega) (by omega) hx
  have hX : IsAt M tp m.sp x (.l i) := hx
  refine (rd_bytes (lOk r hx).1 fun y hy => m0_off h r (fun j hj => ?_) fun j hj => ?_).trans (at_rd h (lOk r hx).1 ho)
  · refine (hX.ap h r (saAt h r (code := code) (t := t) (show j < 31 by omega)) ?_).not hy
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact decide_eq_true (by omega)
  · refine (hX.ap h r (eaAt h r (code := code) (t := t) (show j < 52 by omega)) ?_).not hy
    unfold eaL; repeat' split
    all_goals first | rfl | exact decide_eq_true (by omega)

include h r in
theorem arU_iff : Rcx.arU (acW M tp) m.mem ↔ Rcx.arU (acW M tp) M := by
  have X := fun {i x} (h1 : 34 ≤ i) (h2 : i < 91) (hx : (kws M tp ++ (xws M tp ++ [0x10000D88]))[i]? = some x) => at_rd h (lOk r hx).1 (ownX r h1 h2 hx)
  have e0 : read64 m.mem 0x10000DC0 = read64 M 0x10000DC0 := X (i := 34 + 37) (by decide) (by decide) ((r.ixX 37).trans (by rfl))
  have e1 : read64 m.mem (acW M tp + 0xBC00) = read64 M (acW M tp + 0xBC00) := X (i := 34 + 39) (by decide) (by decide) ((r.ixX 39).trans (by rfl))
  have e2 : read64 m.mem (acW M tp + 0xBC08) = read64 M (acW M tp + 0xBC08) := X (i := 34 + 4) (by decide) (by decide) ((r.ixX 4).trans rfl)
  have z : readZ m.mem 0x10000DC0 4 = readZ M 0x10000DC0 4 := readZ_agree fun i hi => by
    have e : i.toUInt64.toNat = i := on (by omega)
    rw [← read64_byte m.mem 0x10000DC0 i.toUInt64 (by omega), ← read64_byte M 0x10000DC0 i.toUInt64 (by omega), e0]
  unfold Rcx.arU; rw [z, e1, e2]
include h r in
theorem ac_rd : read64 m.mem (acW M tp + 0xBC00) = read64 M (acW M tp + 0xBC00) ∧ read64 m.mem (acW M tp + 0xBC08) = read64 M (acW M tp + 0xBC08) := by
  have X := fun {i x} (h1 : 34 ≤ i) (h2 : i < 91) (hx : (kws M tp ++ (xws M tp ++ [0x10000D88]))[i]? = some x) => at_rd h (lOk r hx).1 (ownX r h1 h2 hx)
  exact ⟨X (i := 34 + 39) (by decide) (by decide) ((r.ixX 39).trans (by rfl)), X (i := 34 + 4) (by decide) (by decide) ((r.ixX 4).trans rfl)⟩

include h r in
/-- **A byte that says where the others' roots are** is as the program's memory has it, the arena's bounds put aside. -/
theorem m0_as {y : Nat} (ly : y < 2 ^ 64) (ho : E.O (UInt64.ofNat y)) (hs : ¬ Env.Sb E y) (h1 : ∀ x ∈ (kws M tp).take 11, ¬ Bw x y) (h2 : ¬ Bw 0x10000FC8 y) : (𝐒).M0 y = (𝐎).M0 y := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  have S := fun {i} (hi : i < 31) => saAt h r (code := code) (t := t) hi
  have F : ∀ {i n}, i < 31 → saL i = .f n → ¬ Bw ((𝐂).sa (acW M tp) i) y := fun {i n} hi e q => by
    have := S hi; rw [e] at this; obtain ⟨a, b⟩ := this
    unfold Bw at q; refine hs ?_; unfold Env.Sb; omega
  have L := fun {i} (hi : i < 31) => (S hi).lt h r
  have eN : (𝐂).M0 y = M y := by
    refine ((ready_em h r.toRdy (code := code) (t := t)).fr y fun i hi q => ?_).trans ?_
    · by_cases c : i < 29
      · exact hs (fr_sb h r.toRdy c q).1
      · have e := kw_mem11 (C := 𝐂) (show 29 ≤ i by omega) hi (hbW M tp)
        rw [show kwL ⟨(𝐂).rb, (𝐂).cb, (𝐂).cpu, (𝐂).da⟩ (𝐂).z.1 (hbW M tp) = kws M tp by rw [← h.tp]; rfl] at e
        exact h1 _ e q
    · have := h.heap _ ho; rwa [on ly] at this
  have bs : (𝐂).sK (acW M tp) (𝐂).M0 16 y = M y := by
    unfold Rcx.sK Rcx.sB Rcx.sA
    rw [wr_out (L (i := 4) (by decide)) (F (by decide) rfl), wr_out (L (i := 3) (by decide)) (F (by decide) rfl), wr_out (L (i := 2) (by decide)) h2, wr_out (L (i := 1) (by decide)) (F (by decide) rfl), wr_out (L (i := 0) (by decide)) (F (by decide) rfl)]
    exact eN
  have sC : (𝐂).sC (acW M tp) (𝐂).M0 y = write64 (write64 M ((useW M tp).da + 0x130C0) 0) ((useW M tp).da + 0x13088) 0 y := by
    obtain rfl := h.tp; exact wr_congr (wr_congr bs)
  have d := (use_eq h r.toRdy (code := code) (base := base) (t := t)).2.2.2
  obtain ⟨a1, a2⟩ := ac_rd h r
  rw [show (𝐒).M0 = (𝐂).sm (acW M tp) m.mem (𝐂).M0 by obtain rfl := h.tp; rfl]
  show _ = asM (useW M tp).da (acW M tp) M y
  unfold Rcx.sm asM
  by_cases c : Rcx.arU (acW M tp) M
  · rw [ite_eq_left ((arU_iff h r).mpr c), ite_eq_left c, a1, a2, show (𝐂).sa (acW M tp) 7 = (𝐂).da + 0x13080 from rfl, show (𝐂).sa (acW M tp) 6 = (𝐂).da + 0x13088 from rfl, d]
    exact wr_congr (wr_congr sC)
  · rw [ite_eq_right (fun q => c ((arU_iff h r).mp q)), ite_eq_right c]; exact sC

include h r in
/-- **The others are as the program's memory has them.** -/
theorem same_of : Same 𝐒 𝐎 PL AL := by
  have R : ∀ w, (𝐎).KO PL AL w → (𝐒).r w = (𝐎).r w := fun w hw => by
    obtain ⟨⟨l, k⟩, n⟩ := r.kO w hw
    exact rd_bytes l fun y hy => m0_as h r (by unfold Bw at hy; omega) (k y hy).1 (k y hy).2.2.2 (n y hy).1 (n y hy).2
  exact {
  G := rfl
  cpu := (use_eq h r.toRdy (code := code) (base := base) (t := t)).2.2.1
  da := (use_eq h r.toRdy (code := code) (base := base) (t := t)).2.2.2
  rp := fun w hw => R w (.kp hw)
  r := R
  bit := fun y h1 h2 => bitAt_agree (B := G.toBm) true h1 h2 fun x hx => by
    refine m0_as h r ?_ (r.mine x (.inr hx)) (fun q => (sb_no h r.toRdy q).2.1 hx) (fun w hw q => ((r.kap w (List.mem_of_mem_take hw)).2 x q).2.1 hx) fun q => ((r.kap _ (kwM 22 rfl)).2 x q).2.1 hx
    rcases hx with q | q
    · exact Nat.lt_trans q.2 r.ok.bm.b
    · exact Nat.lt_trans q.2 r.ok.bm.c }

include r in
/-- **The others are the same to whoever sees the program's bytes the same.** -/
theorem same_mem {M' : Nat → UInt8} (hm : ∀ x : UInt64, E.O x → M' x.toNat = M x.toNat) : Same (othAt G M' tp) 𝐎 PL AL := by
  have by_ : ∀ {y}, y < 2 ^ 64 → E.O (UInt64.ofNat y) → M' y = M y := fun l o => by have := hm _ o; rwa [on l] at this
  have X : ∀ {i x}, i < 91 → (i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 20) → (kws M tp ++ (xws M tp ++ [0x10000D88]))[i]? = some x → read64 M' x = read64 M x := fun {i x} hi n hx =>
    rd_bytes (lOk r hx).1 fun y hy => by_ (by have := (lOk r hx).1; unfold Bw at hy; omega) (by
      by_cases c : i < 34
      · exact ownK r c n hx y hy
      · exact ownX r (by omega) hi hx y hy)
  have hu : useW M' tp = useW M tp := (r.toRdy.use fun i x e hi => by
    have l := (List.getElem?_eq_some_iff.mp e).1
    rw [r.len] at l
    exact X (by omega) (by omega) ((r.ixK l).trans e)).1
  have ha : acW M' tp = acW M tp := by unfold acW; rw [hu]; exact X (i := 34 + 38) (by decide) (by decide) ((r.ixX 38).trans (by rfl))
  have e0 : read64 M' 0x10000DC0 = read64 M 0x10000DC0 := X (i := 34 + 37) (by decide) (by decide) ((r.ixX 37).trans (by rfl))
  have e1 : read64 M' (acW M tp + 0xBC00) = read64 M (acW M tp + 0xBC00) := X (i := 34 + 39) (by decide) (by decide) ((r.ixX 39).trans (by rfl))
  have e2 : read64 M' (acW M tp + 0xBC08) = read64 M (acW M tp + 0xBC08) := X (i := 34 + 4) (by decide) (by decide) ((r.ixX 4).trans rfl)
  have z : readZ M' 0x10000DC0 4 = readZ M 0x10000DC0 4 := readZ_agree fun i hi => by
    have e : i.toUInt64.toNat = i := on (by omega)
    rw [← read64_byte M' 0x10000DC0 i.toUInt64 (by omega), ← read64_byte M 0x10000DC0 i.toUInt64 (by omega), e0]
  have iu : Rcx.arU (acW M tp) M' ↔ Rcx.arU (acW M tp) M := by unfold Rcx.arU; rw [z, e1, e2]
  have B : ∀ {y}, y < 2 ^ 64 → E.O (UInt64.ofNat y) → (othAt G M' tp).M0 y = (𝐎).M0 y := fun {y} l o => by
    show asM (useW M' tp).da (acW M' tp) M' y = asM (useW M tp).da (acW M tp) M y
    rw [hu, ha]; unfold asM
    by_cases c : Rcx.arU (acW M tp) M
    · rw [ite_eq_left (iu.mpr c), ite_eq_left c, e1, e2]; exact wr_congr (wr_congr (wr_congr (wr_congr (by_ l o))))
    · rw [ite_eq_right (fun q => c (iu.mp q)), ite_eq_right c]; exact wr_congr (wr_congr (by_ l o))
  have R : ∀ w, (𝐎).KO PL AL w → (othAt G M' tp).r w = (𝐎).r w := fun w hw => by
    obtain ⟨⟨l, k⟩, -⟩ := r.kO w hw
    exact rd_bytes l fun y hy => B (by unfold Bw at hy; omega) (k y hy).1
  exact {
    G := rfl
    cpu := congrArg Use.cpu hu
    da := congrArg Use.da hu
    rp := fun w hw => R w (.kp hw)
    r := R
    bit := fun y h1 h2 => bitAt_agree (B := G.toBm) true h1 h2 fun x hx => B (hx.elim (fun q => Nat.lt_trans q.2 r.ok.bm.b) fun q => Nat.lt_trans q.2 r.ok.bm.c) (r.mine x (.inr hx)) }
end
end A64proof.Gcr
