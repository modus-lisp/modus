import Mvmproof.CollWalk
import Mvmproof.Proofs.CollScan

/-!
# One round of the walk over objects

For any table that has it (`Walk`): over an object of plain bytes (`wk_leaf`), up to the call of `scan_word` (`wk_word`), or out (`wk_end`).
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Oth]

/-- At `c` an object of plain bytes starts. -/
structure Lfa (G : Geo) (M : Nat → UInt8) (c : Nat) : Prop where
  al : c % 16 = 0
  start : bitAt M G.b G.pb c = true
  kind : bitAt M G.c G.pb c = false
  leaf : read64 M (UInt64.ofNat c) &&& 255 ∈ leafs
/-- And it ends where the walk does, or where another object starts: the walk steps over it. -/
def Skp (G : Geo) (M : Nat → UInt8) (e c : Nat) : Prop := Lfa G M c ∧ (c + szs M c false = e ∨ (c + szs M c false < e ∧ bitAt M G.b G.pb (c + szs M c false) = true))

/-- The registers a round leaves alone. -/
def Kl (R R' : Nat → UInt64) : Prop := ∀ p ∈ [1, 3, 5, 7, 11, 12, 14, 15], R' p = R p
theorem Kl.trans {R R' R'' : Nat → UInt64} (h : Kl R R') (h' : Kl R' R'') : Kl R R'' := fun p hp => (h' p hp).trans (h p hp)
theorem Kp.kl {R R' : Nat → UInt64} (h : Kp R R') : Kl R R' := fun p hp => h p (by revert p; decide)

/-- The size is no large number. -/
theorem osz_lt (w : UInt64) : (osz false w).toNat < 2 ^ 60 := by
  have a : ∀ x y : UInt64, (x &&& y).toNat ≤ x.toNat := fun x y => by rw [UInt64.toNat_and]; exact Nat.and_le_left
  have b : ∀ x y : UInt64, (x + y).toNat ≤ x.toNat + y.toNat := fun x y => by rw [UInt64.toNat_add]; exact Nat.mod_le _ _
  have s8 : (w >>> 8).toNat < 2 ^ 56 := by
    have := w.toNat_lt; rw [UInt64.toNat_shiftRight]; show w.toNat >>> 8 < _; rw [Nat.shiftRight_eq_div_pow]; omega
  have l2 : ∀ x : UInt64, (x <<< 2).toNat ≤ x.toNat * 4 := fun x => by rw [UInt64.toNat_shiftLeft]; show x.toNat <<< (2 % 64) % 2 ^ 64 ≤ _; rw [Nat.shiftLeft_eq]; exact Nat.mod_le _ _
  have l3 : ∀ x : UInt64, (x <<< 3).toNat ≤ x.toNat * 8 := fun x => by rw [UInt64.toNat_shiftLeft]; show x.toNat <<< (3 % 64) % 2 ^ 64 ≤ _; rw [Nat.shiftLeft_eq]; exact Nat.mod_le _ _
  have n31 : (31 : UInt64).toNat = 31 := rfl
  have n15 : (15 : UInt64).toNat = 15 := rfl
  have n2 : (2 : UInt64).toNat = 2 := rfl
  unfold osz; rw [ite_eq_right (by decide)]
  split
  · have := a (w >>> 8 + 31) 0xFFFFFFFFFFFFFFF0; have := b (w >>> 8) 31; omega
  split
  · have := a ((w >>> 8) <<< 2 + 31) 0xFFFFFFFFFFFFFFF0; have := b ((w >>> 8) <<< 2) 31; have := l2 (w >>> 8); omega
  · have := a ((w >>> 8 + 2) <<< 3 + 15) 0xFFFFFFFFFFFFFFF0; have := b ((w >>> 8 + 2) <<< 3) 15; have := l3 (w >>> 8 + 2); have := b (w >>> 8) 2; omega

section
variable {code : List UInt8} {base A : Nat} {sp : UInt64} {M : Nat → UInt8} {R : Nat → UInt64} {m : X} {z : Sgt} {G : Geo}

theorem Cpx.kl {cap : Nat} {R' : Nat → UInt64} (h : Cpx code base A G sp cap M R) (k : Kl R R') : Cpx code base A G sp cap M R' :=
  ⟨h.tab, h.ok, h.mem, h.stk, (k 12 (by decide)).trans h.r12, (k 14 (by decide)).trans h.r14, (k 3 (by decide)).trans h.lo, (k 1 (by decide)).trans h.hi⟩

/-- What the collector asks of the marks. -/
theorem bit_q {ρ : Vl} {cap x : Nat} {a : Ex} (hA : G.toBm.At M) (ho : G.Ok) (hs : ∀ y, G.In y → Ofr sp cap y) (hm : ρ.m 0 = M) (ha : a.w ρ = UInt64.ofNat x) (c1 : G.pb ≤ x) (c2 : x < G.pe) :
    (Cn.off (xa a) 8).holds ρ sp cap ∧ (∀ b, bitAt M G.b G.pb x = b → (Cn.q (.bit (.ld (.mem 0) (xa a) 8) (xg a)) b).holds ρ sp cap) ∧
    (Cn.off (xb a) 8).holds ρ sp cap ∧ (∀ b, bitAt M G.c G.pb x = b → (Cn.q (.bit (.ld (.mem 0) (xb a) 8) (xg a)) b).holds ρ sp cap) := by
  obtain ⟨wa, ea, wa1, wa2, -, -⟩ := bw_ok hA ho false c1 c2
  obtain ⟨wb, eb, wb1, wb2, -, -⟩ := bw_ok hA ho true c1 c2
  have hg : (granule M (UInt64.ofNat x)).toNat < 2 ^ 63 := by rw [granule_eq hA ho.bm c1 c2]; have := ho.bm.pe; unfold gr; omega
  have rd : ∀ (e : Ex) (n : Nat), (Ex.ld (.mem 0) e n).w ρ = readZ M (e.w ρ) n := fun e n => by show readZ (ρ.m 0) _ _ = _; rw [hm]; rfl
  have eg : (xg a).w ρ = granule M (UInt64.ofNat x) := by
    show (a.w ρ - (Ex.ld (.mem 0) (.k 268439040) 8).w ρ) >>> 4 = _; rw [rd, readZ_8, ha]; rfl
  have Ea : (xa a).w ρ = UInt64.ofNat wa := by
    rw [← ea, Ex.w_add, Ex.w_shl, Ex.w_sar, eg, rd]
    show readZ M _ 8 + (Sh.val .sar _ 6) <<< 3 = _
    rw [readZ_8, sar6 hg]; unfold bitWord; rw [ite_eq_right (by decide), UInt64.add_zero]; rfl
  have Eb : (xb a).w ρ = UInt64.ofNat wb := by
    rw [← eb, Ex.w_add, Ex.w_shl, Ex.w_sar, eg, Ex.w_add, rd, rd]
    show readZ M _ 8 + readZ M _ 8 + (Sh.val .sar _ 6) <<< 3 = _
    rw [readZ_8, readZ_8, sar6 hg]; unfold bitWord; rw [ite_eq_left rfl]; rfl
  refine ⟨c_off Ea (by omega) fun i hi => hs _ (wa2 i hi), fun b h => ?_, c_off Eb (by omega) fun i hi => hs _ (wb2 i hi), fun b h => ?_⟩
  · show (((Ex.ld (.mem 0) (xa a) 8).w ρ >>> ((xg a).w ρ &&& 63)) &&& 1 == 1) = b
    rw [rd, Ea, eg, readZ_8, ← ea, bit_read hA ho.bm false c1 c2]; exact h
  · show (((Ex.ld (.mem 0) (xb a) 8).w ρ >>> ((xg a).w ρ &&& 63)) &&& 1 == 1) = b
    rw [rd, Eb, eg, readZ_8, ← eb, bit_read hA ho.bm true c1 c2]; exact h

theorem and15 {c : Nat} (hc : c < 2 ^ 64) : (UInt64.ofNat c &&& 15 = 0) = (c % 16 = 0) := by
  apply propext; rw [← UInt64.toNat_inj, low4, on hc]; rfl

theorem Pt.re {A' cap pc pc' : Nat} {st st' : List UInt64} (h : Pt A sp cap z pc M R st m) (e : A + pc = A' + pc') (es : st = st') : Pt A' sp cap z pc' M R st' m :=
  ⟨h.rip.trans (congrArg loc e), es ▸ h.stk, h.reg, h.sg, h.kb⟩

/-- The registers that stay on the way to the call. -/
def Kx (R R' : Nat → UInt64) : Prop := ∀ p ∈ [1, 3, 5, 7, 11, 12, 13, 14, 15], R' p = R p
theorem Kx.trans {R R' R'' : Nat → UInt64} (h : Kx R R') (h' : Kx R' R'') : Kx R R'' := fun p hp => (h' p hp).trans (h p hp)
theorem Kx.kl {R R' : Nat → UInt64} (h : Kx R R') : Kl R R' := fun p hp => h p (by revert p; decide)
theorem Kx.kp {R R' : Nat → UInt64} (h : Kx R R') (h' : R' 10 = R 10) : Kp R R' := fun p hp => by
  by_cases e : p = 10
  · subst e; exact h'
  · exact h p (by revert p; decide)

variable {o : Option Nat} {t : Rt} {B cap O q cl c e : Nat}

/-- A run of the table. -/
theorem chk_run {s : List Nat} {pc pc' : Nat} {or : List Bool} {cs : List Cn} {x : List (Nat × Ex)} {f : Ex} {st : List Ex} (hg : Wrun o t cap s pc or pc' cs x f st) (hT : CAt code base B o t)
    (hx : Cpx code base A G sp cap M R) (H : Pt B sp cap z pc M R [] m) (hcs : ∀ c ∈ cs, c.holds (Vl.at B sp M R [] m) sp cap) :
    Rch code base (fun m' => ∃ R', Kx R R' ∧ R' 10 = f.w (Vl.at B sp M R [] m) ∧ (∀ y ∈ x, R' y.1 = y.2.w (Vl.at B sp M R [] m)) ∧ Pt B sp cap z pc' M R' (st.map (·.w (Vl.at B sp M R [] m))) m') m := by
  obtain ⟨s', hg', h6, h7⟩ := hg
  simp only [Cs.kr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h6 h7
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h6
  refine (seg0 hg' hT hx.stk.F rfl hx.r12 hx.r14 H hcs).mono fun m' h => ⟨fun p => (s'.g p).w (Vl.at B sp M R [] m), fun p hp => ?_, by show (s'.g 10).w _ = _; rw [h5], fun y hy => by show (s'.g y.1).w _ = _; rw [h7 y hy], ?_⟩
  · show (s'.g p).w _ = _
    by_cases e : p = 12
    · subst e; rw [h3]; exact hx.r12.symm
    by_cases e' : p = 14
    · subst e'; rw [h4]; exact hx.r14.symm
    have hp : p ∈ [1, 3, 5, 7, 11, 13, 15] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; omega
    rw [h2 p hp]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [h0, h1] at h; exact h

/-- What holds at the walk's top. -/
structure Wx (code : List UInt8) (base A B : Nat) (o : Option Nat) (t : Rt) (cap O q cl : Nat) (G : Geo) (sp : UInt64) (M : Nat → UInt8) (R : Nat → UInt64) (c e : Nat) : Prop where
  cx : Cpx code base A G sp cap M R
  tab : CAt code base B o t
  wk : Walk o t cap O q cl
  at_ : B + cl = A
  c8 : c % 8 = 0
  cur : R 10 = UInt64.ofNat c
  fr : R q = UInt64.ofNat e
  cov : ∀ x, c ≤ x → x < e → G.pb ≤ x ∧ x < G.pe
  off : c < e → ∀ i, i < 8 → Ofr sp cap (c + i)
  ne : e < 2 ^ 64

theorem Wx.end_ (h : Wx code base A B o t cap O q cl G sp M R c e) {R1 : Nat → UInt64} (k : Kx R R1) : (Ex.x q).w (Vl.at B sp M R1 [] m) = UInt64.ofNat e := by
  have := h.fr
  rcases h.wk.hq with rfl | rfl
  · exact (k 11 (by decide)).trans this
  · exact (k 13 (by decide)).trans this
theorem Wx.end0 (h : Wx code base A B o t cap O q cl G sp M R c e) : (Ex.x q).w (Vl.at B sp M R [] m) = UInt64.ofNat e := h.end_ fun _ _ => rfl

/-- **Out.** -/
theorem wk_end (h : Wx code base A B o t cap O q cl G sp M R c e) (hl : e ≤ c) (hc : c < 2 ^ 64) (H : Pt B sp cap z O M R [] m) :
    Rch code base (fun m' => ∃ R', Kx R R' ∧ R' 10 = R 10 ∧ Pt B sp cap z (O + 401) M R' [] m') m := by
  have := h.ne
  exact (chk_run h.wk.e h.tab h.cx H (al_mem (q_lt (ρ := Vl.at B sp M R [] m) (a := .x 10) (u := UInt64.ofNat c) h.cur h.end0 false (f1 (by rw [UInt64.lt_iff_toNat_lt, on hc, on (by omega)]; omega))) nofun)).mono
    fun _ ⟨R', a, b, _, d⟩ => ⟨R', a, b, d⟩

/-- What is asked for a mark. -/
theorem csA_ok {x : Nat} {a : Ex} (hx : Cpx code base A G sp cap M R) (ha : a.w (Vl.at B sp M R [] m) = UInt64.ofNat x) (c1 : G.pb ≤ x) (c2 : x < G.pe) {b : Bool} (hb : bitAt M G.b G.pb x = b) :
    ∀ c ∈ csA a b, c.holds (Vl.at B sp M R [] m) sp cap := by
  obtain ⟨oa, qa, -, -⟩ := bit_q (ρ := Vl.at B sp M R [] m) (cap := cap) (a := a) hx.mem.bm hx.ok (fun y q => (hx.stk.bmW q).r) rfl ha c1 c2
  exact al_mem (hx.offLow (a := 268439040) (by decide) (by decide)) (al_mem (hx.offLow (a := 268439064) (by decide) (by decide)) (al_mem oa (al_mem (qa _ hb) nofun)))
theorem csB_ok (hx : Cpx code base A G sp cap M R) (ha : R 10 = UInt64.ofNat c) (c1 : G.pb ≤ c) (c2 : c < G.pe) {b : Bool} (hb : bitAt M G.c G.pb c = b) :
    ∀ c ∈ csB b, c.holds (Vl.at B sp M R [] m) sp cap := by
  obtain ⟨-, -, ob, qb⟩ := bit_q (ρ := Vl.at B sp M R [] m) (cap := cap) (a := .x 10) hx.mem.bm hx.ok (fun y q => (hx.stk.bmW q).r) rfl ha c1 c2
  exact al_mem (hx.offLow (a := 268439448) (by decide) (by decide)) (al_mem ob (al_mem (qb _ hb) nofun))

/-- The first four questions: a word of an object, or the start of one that is no cons. -/
theorem wk_top (h : Wx code base A B o t cap O q cl G sp M R c e) (hl : c < e) (H : Pt B sp cap z O M R [] m) :
    Rch code base (fun m' => ∃ R', Kx R R' ∧ R' 10 = R 10 ∧ Pt B sp cap z (O + if c % 16 = 0 ∧ bitAt M G.b G.pb c = true ∧ bitAt M G.c G.pb c = false then 73 else 384) M R' [] m') m := by
  have hx := h.cx
  have h2 := h.ne
  have cov := h.cov c (Nat.le_refl _) hl
  have q0 := q_lt (ρ := Vl.at B sp M R [] m) (sp := sp) (cap := cap) (a := .x 10) (u := UInt64.ofNat c) h.cur h.end0 true (t1 (by rw [UInt64.lt_iff_toNat_lt, on (by omega), on (by omega)]; exact hl))
  have l15 : (Ex.and (.x 10) (.k 15)).w (Vl.at B sp M R [] m) = UInt64.ofNat c &&& 15 := congrArg (· &&& (15 : UInt64)) h.cur
  have fin : ∀ {pc}, Rch code base (fun m' => ∃ R', Kx R R' ∧ R' 10 = (Ex.x 10).w (Vl.at B sp M R [] m) ∧ (∀ y ∈ ([] : List (Nat × Ex)), R' y.1 = y.2.w (Vl.at B sp M R [] m)) ∧ Pt B sp cap z pc M R' (([] : List Ex).map (·.w (Vl.at B sp M R [] m))) m') m →
      Rch code base (fun m' => ∃ R', Kx R R' ∧ R' 10 = R 10 ∧ Pt B sp cap z pc M R' [] m') m := fun r => r.mono fun _ ⟨R', a, b, _, d⟩ => ⟨R', a, b, d⟩
  by_cases a16 : c % 16 = 0
  · have q1 := q_eq (sp := sp) (cap := cap) l15 (b := .k 0) rfl true (t1 ((and15 (by omega)).mpr a16))
    cases s1 : bitAt M G.b G.pb c with
    | false =>
      rw [ite_eq_right (fun q => Bool.noConfusion q.2.1)]
      exact fin (chk_run h.wk.b h.tab hx H (al_mem q0 (al_mem q1 (csA_ok (B := B) (m := m) (a := .x 10) hx h.cur cov.1 cov.2 s1))))
    | true =>
      have k : ∀ b, bitAt M G.c G.pb c = b → ∀ x ∈ csA (.x 10) true ++ csB b, x.holds (Vl.at B sp M R [] m) sp cap := fun b e x hx' =>
        (List.mem_append.mp hx').elim (csA_ok (B := B) (m := m) (a := .x 10) hx h.cur cov.1 cov.2 s1 x) (csB_ok (B := B) (m := m) hx h.cur cov.1 cov.2 e x)
      cases s2 : bitAt M G.c G.pb c with
      | true =>
        rw [ite_eq_right (fun q => Bool.noConfusion q.2.2)]
        exact fin (chk_run (h.wk.c true) h.tab hx H (al_mem q0 (al_mem q1 (k _ s2))))
      | false =>
        rw [ite_eq_left ⟨a16, rfl, rfl⟩]
        exact fin (chk_run (h.wk.c false) h.tab hx H (al_mem q0 (al_mem q1 (k _ s2))))
  · rw [ite_eq_right (fun q => a16 q.1)]
    exact fin (chk_run h.wk.a h.tab hx H (al_mem q0 (al_mem (q_eq l15 (b := .k 0) rfl _ (f1 fun q => a16 ((and15 (by omega)).mp q))) nofun)))

/-- The first place in a list. -/
theorem fst_at (v : UInt64) : ∀ l : List UInt64, v ∈ l → ∃ i, i < l.length ∧ l.getD i 0 = v ∧ ∀ u ∈ l.take i, v ≠ u
  | [], h => absurd h nofun
  | a :: l, h => by
    by_cases e : v = a
    · exact ⟨0, by simp, by simp [e], by simp⟩
    · obtain ⟨i, h1, h2, h3⟩ := fst_at v l ((List.mem_cons.mp h).resolve_left e)
      exact ⟨i + 1, by simp; omega, by simpa using h2, by simpa using ⟨e, h3⟩⟩
theorem no_ok {ρ : Vl} {a : Ex} {v : UInt64} {l : List UInt64} (ha : a.w ρ = v) (h : ∀ u ∈ l, v ≠ u) : ∀ c ∈ no a l, c.holds ρ sp cap := fun c hc => by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
  exact q_eq ha rfl false (f1 (h u hu))
theorem snoc_ok {P : Cn → Prop} {l : List Cn} {c : Cn} (h : ∀ x ∈ l, P x) (h' : P c) : ∀ x ∈ l ++ [c], P x := fun x hx => (List.mem_append.mp hx).elim (h x) fun q => by rw [List.mem_singleton.mp q]; exact h'

/-- Are they plain bytes? -/
theorem wk_kind (h : Wx code base A B o t cap O q cl G sp M R c e) (hl : c < e) {R1 : Nat → UInt64} (k : Kx R R1) (k10 : R1 10 = R 10) (H : Pt B sp cap z (O + 73) M R1 [] m) :
    Rch code base (fun m' => ∃ R', Kx R R' ∧ R' 10 = R 10 ∧ (read64 M (UInt64.ofNat c) &&& 255 ∈ leafs → R' 6 = read64 M (UInt64.ofNat c) ∧ R' 8 = read64 M (UInt64.ofNat c) &&& 255) ∧
      Pt B sp cap z (O + if read64 M (UInt64.ofNat c) &&& 255 ∈ leafs then 231 else 384) M R' [] m') m := by
  have hx := h.cx.kp (k.kp k10)
  have h1 := h.ne; have h8 := h.c8
  have c10 : R1 10 = UInt64.ofNat c := k10.trans h.cur
  have o1 : (Cn.off (.x 10) 8).holds (Vl.at B sp M R1 [] m) sp cap := c_off (a := c) c10 (by omega) (h.off hl)
  have hw : xh.w (Vl.at B sp M R1 [] m) = read64 M (UInt64.ofNat c) := by
    show readZ M (R1 10) 8 = _; rw [c10, readZ_8]
  have hb : (Ex.and xh (.k 255)).w (Vl.at B sp M R1 [] m) = read64 M (UInt64.ofNat c) &&& 255 := congrArg (· &&& (255 : UInt64)) hw
  by_cases y : read64 M (UInt64.ofNat c) &&& 255 ∈ leafs
  · rw [ite_eq_left y]
    obtain ⟨i, i1, i2, i3⟩ := fst_at _ lvs y
    refine (chk_run (h.wk.l i i1) h.tab hx H (al_mem o1 (snoc_ok (no_ok hb i3) (q_eq hb rfl true (t1 i2.symm))))).mono fun _ ⟨R', a, b, d, f⟩ => ⟨R', k.trans a, b.trans k10, fun _ => ⟨?_, ?_⟩, f⟩
    · exact (d (6, xh) (by simp)).trans hw
    · exact (d (8, .and xh (.k 255)) (by simp)).trans hb
  · rw [ite_eq_right y]
    exact (chk_run h.wk.n h.tab hx H (al_mem o1 (no_ok hb fun u hu e => y (e ▸ hu)))).mono fun _ ⟨R', a, b, _, f⟩ => ⟨R', k.trans a, b.trans k10, fun q => absurd q y, f⟩

/-- The size, as `copy_object` has it. -/
theorem wk_size (h : Wx code base A B o t cap O q cl G sp M R c e) {R1 : Nat → UInt64} {w : UInt64} (k : Kx R R1) (k10 : R1 10 = R 10) (h6 : R1 6 = w) (h8 : R1 8 = w &&& 255) (H : Pt B sp cap z (O + 231) M R1 [] m) :
    Rch code base (fun m' => ∃ R', Kx R R' ∧ R' 10 = R 10 ∧ R' 9 = osz false w ∧ Pt B sp cap z (O + 325) M R' [] m') m := by
  have hx := h.cx.kp (k.kp k10)
  subst h6
  by_cases y : R1 6 &&& 255 ∈ zvs
  · obtain ⟨i, i1, i2, i3⟩ := fst_at _ zvs y
    refine (chk_run (h.wk.z i i1) h.tab hx H (snoc_ok (no_ok (ρ := Vl.at B sp M R1 [] m) (a := .x 8) h8 i3) (q_eq (ρ := Vl.at B sp M R1 [] m) (a := .x 8) h8 rfl true (t1 i2.symm)))).mono fun _ ⟨R', a, b, d, f⟩ => ⟨R', k.trans a, b.trans k10, (d (9, zE i) (by simp)).trans ?_, f⟩
    unfold osz; rw [ite_eq_right (by decide), ← i2]
    rcases (by change i < 5 at i1; omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl
  · refine (chk_run h.wk.z' h.tab hx H (no_ok (ρ := Vl.at B sp M R1 [] m) (a := .x 8) h8 fun u hu e => y (e ▸ hu))).mono fun _ ⟨R', a, b, d, f⟩ => ⟨R', k.trans a, b.trans k10, (d (9, zE 5) (by simp)).trans ?_, f⟩
    simp only [zvs, List.mem_cons, List.not_mem_nil, or_false, not_or] at y
    unfold osz; rw [ite_eq_right (by decide), ite_eq_right (fun q => q.elim y.1 y.2.1), ite_eq_right (fun q => q.elim y.2.2.1 fun q => q.elim y.2.2.2.1 y.2.2.2.2)]; rfl

/-- Over it, or to the call if it does not end as it should. -/
theorem wk_over (h : Wx code base A B o t cap O q cl G sp M R c e) (hl : c < e) {R1 : Nat → UInt64} {n : Nat} (k : Kx R R1) (k10 : R1 10 = R 10) (h9 : R1 9 = UInt64.ofNat n) (hn : c + n < 2 ^ 64) (H : Pt B sp cap z (O + 325) M R1 [] m) :
    Rch code base (fun m' => ∃ R', Kx R R' ∧ ((c + n = e ∨ (c + n < e ∧ bitAt M G.b G.pb (c + n) = true)) ∧ R' 10 = UInt64.ofNat (c + n) ∧ Pt B sp cap z O M R' [] m' ∨
      ¬ (c + n = e ∨ (c + n < e ∧ bitAt M G.b G.pb (c + n) = true)) ∧ R' 10 = R 10 ∧ Pt B sp cap z (O + 384) M R' [] m')) m := by
  have hx := h.cx.kp (k.kp k10)
  have h2 := h.ne
  have ea : xe.w (Vl.at B sp M R1 [] m) = UInt64.ofNat (c + n) := by
    show R1 10 + R1 9 = _; rw [k10, h.cur, h9, UInt64.ofNat_add]
  have ee := h.end_ (m := m) k
  by_cases e1 : c + n = e
  · exact (chk_run h.wk.o h.tab hx H (al_mem (q_eq ea ee true (t1 (by rw [e1]))) nofun)).mono fun _ ⟨R', a, b, _, d⟩ => ⟨R', k.trans a, .inl ⟨.inl e1, b.trans ea, d⟩⟩
  have q1 := q_eq (sp := sp) (cap := cap) ea ee false (f1 fun q => by have := congrArg UInt64.toNat q; rw [on (by omega), on (by omega)] at this; omega)
  have q2 : ∀ b, decide (c + n ≤ e) = b → (Cn.q (.le xe (.x q)) b).holds (Vl.at B sp M R1 [] m) sp cap := fun b hb => by
    show decide (xe.w (Vl.at B sp M R1 [] m) ≤ (Ex.x q).w (Vl.at B sp M R1 [] m)) = b
    rw [ea, ee, ← hb, decide_eq_decide, UInt64.le_iff_toNat_le, on (by omega), on (by omega)]
  by_cases l : c + n < e
  · have cov := h.cov (c + n) (by omega) l
    cases s : bitAt M G.b G.pb (c + n) with
    | true => exact (chk_run (h.wk.m false) h.tab hx H (al_mem q1 (al_mem (q2 _ (decide_eq_true (by omega))) (csA_ok hx ea cov.1 cov.2 s)))).mono fun _ ⟨R', a, b, _, d⟩ => ⟨R', k.trans a, .inl ⟨.inr ⟨l, rfl⟩, b.trans ea, d⟩⟩
    | false => exact (chk_run (h.wk.m true) h.tab hx H (al_mem q1 (al_mem (q2 _ (decide_eq_true (by omega))) (csA_ok hx ea cov.1 cov.2 s)))).mono fun _ ⟨R', a, b, _, d⟩ =>
        ⟨R', k.trans a, .inr ⟨fun q => q.elim e1 fun q => Bool.noConfusion q.2, b.trans k10, d⟩⟩
  · exact (chk_run h.wk.m' h.tab hx H (al_mem q1 (al_mem (q2 _ (decide_eq_false (by omega))) nofun))).mono fun _ ⟨R', a, b, _, d⟩ => ⟨R', k.trans a, .inr ⟨fun q => q.elim e1 fun q => l q.1, b.trans k10, d⟩⟩

/-- To the call. -/
theorem wk_call (h : Wx code base A B o t cap O q cl G sp M R c e) {R1 : Nat → UInt64} (k : Kx R R1) (k10 : R1 10 = R 10) (H : Pt B sp cap z (O + 384) M R1 [] m) :
    Rch code base (fun m' => ∃ R', Kx R R' ∧ R' 10 = R 10 ∧ R' 0 = UInt64.ofNat c ∧ Pt A sp cap z 0 M R' [UInt64.ofNat (loc (B + (O + 392)))] m') m := by
  have hx := h.cx.kp (k.kp k10)
  refine (chk_run h.wk.s h.tab hx H nofun).mono fun _ ⟨R', a, b, d, f⟩ => ⟨R', k.trans a, b.trans k10, ((d (0, .x 10) (by simp)).trans k10).trans h.cur, f.re h.at_ ?_⟩
  exact congrArg (fun w => [w]) (vl_at (A := B) (sp := sp) (M := M) (R := R1) (st := []) (m := m) (O + 392))

/-- **A round**: over an object of plain bytes, or, at any other word, to the call. -/
theorem wk_round (h : Wx code base A B o t cap O q cl G sp M R c e) (hl : c < e) (nw : Lfa G M c → c + szs M c false < 2 ^ 64) (H : Pt B sp cap z O M R [] m) :
    Rch code base (fun m' => ∃ R', Kx R R' ∧ (Skp G M e c ∧ R' 10 = UInt64.ofNat (c + szs M c false) ∧ Pt B sp cap z O M R' [] m' ∨
      ¬ Skp G M e c ∧ R' 10 = R 10 ∧ R' 0 = UInt64.ofNat c ∧ Pt A sp cap z 0 M R' [UInt64.ofNat (loc (B + (O + 392)))] m')) m :=
  (wk_top h hl H).trans fun _ ⟨_, k1, a1, H1⟩ => by
    split at H1
    · rename_i t
      refine (wk_kind h hl k1 a1 H1).trans fun _ ⟨_, k2, a2, q, H2⟩ => ?_
      by_cases y : read64 M (UInt64.ofNat c) &&& 255 ∈ leafs
      · rw [ite_eq_left y] at H2
        refine (wk_size h k2 a2 (q y).1 (q y).2 H2).trans fun _ ⟨_, k3, a3, a9, H3⟩ => ?_
        refine (wk_over h hl k3 a3 (n := szs M c false) (a9.trans UInt64.ofNat_toNat.symm) (nw ⟨t.1, t.2.1, t.2.2, y⟩) H3).trans fun _ ⟨_, k4, o⟩ => ?_
        rcases o with ⟨o1, o2, o3⟩ | ⟨o1, o2, o3⟩
        · exact .done ⟨_, k4, .inl ⟨⟨⟨t.1, t.2.1, t.2.2, y⟩, o1⟩, o2, o3⟩⟩
        · exact (wk_call h k4 o2 o3).mono fun _ ⟨R', b1, b2, b3, b4⟩ => ⟨R', b1, .inr ⟨fun q => o1 q.2, b2, b3, b4⟩⟩
      · rw [ite_eq_right y] at H2
        exact (wk_call h k2 a2 H2).mono fun _ ⟨R', b1, b2, b3, b4⟩ => ⟨R', b1, .inr ⟨fun q => y q.1.leaf, b2, b3, b4⟩⟩
    · rename_i t
      exact (wk_call h k1 a1 H1).mono fun _ ⟨R', b1, b2, b3, b4⟩ => ⟨R', b1, .inr ⟨fun q => t ⟨q.1.al, q.1.start, q.1.kind⟩, b2, b3, b4⟩⟩

/-- Back from it: the next word. -/
theorem wk_next (hw : Walk o t cap O q cl) (hT : CAt code base B o t) (hx : Cpx code base A G sp cap M R) (H : Pt B sp cap z (O + 392) M R [] m) :
    Rch code base (fun m' => ∃ R', Kx R R' ∧ R' 10 = R 10 + 8 ∧ Pt B sp cap z O M R' [] m') m :=
  (chk_run hw.r hT hx H nofun).mono fun _ ⟨R', a, b, _, d⟩ => ⟨R', a, b, d⟩
end
end Mvmproof.Gcp
