import A64proof.Proofs.ParkExRd

/-!
# A whole run in which another thread's cons moves, 8: what the first thread's collection leaves

`back1`: from where it has waited for all there are steps of the first thread to where it is back in its program; the cons is at the beginning of the other space; the second thread's stack, with the pointer in its frame that is now one to there, is else as it was, and so is what else the second thread looks at.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoWt
open DemoB (G geo inG hG)
open DemoSt (env s1)
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] c a

/-! ## The one object -/

theorem sta0 {x : Nat} {k : Bool} (h : Sta G Mc x k) : x = 0x50000000 ∧ k = true := by
  obtain ⟨p, q⟩ := rdy.kept.wf.obj x k h
  have al := h.al
  have q : (0x50000000 ≤ x ∧ x + szs Mc x k ≤ 0x50000010) ∨ (0x50002000 ≤ x ∧ x + szs Mc x k ≤ 0x50002000) := q
  obtain rfl : x = 0x50000000 := by omega
  exact ⟨rfl, h.kind.symm.trans (by dc)⟩
theorem isp0 {w : UInt64} {x : Nat} {k : Bool} (h : Isp G Mc w x k) : w = 0x50000001 := by
  obtain ⟨rfl, rfl⟩ := sta0 h.sta
  exact UInt64.toNat.inj h.eq
theorem isp1 : Isp G Mc 0x50000001 0x50000000 true := ⟨by decide, by decide, by unfold Geo.F; decide, by dc, by dc⟩
theorem sz1 : szs Mc 0x50000000 true = 16 := rfl

/-! ## The machine where it begins -/

theorem aR : ((a 273).1.1.sp = 0x4007FED0 ∧ (a 273).1.1.tp = 0) ∧ (a 273).1.1.reg 18 = 0x10000000 ∧ (a 273).1.1.reg 17 = 0x10000040 := aAll.2.1
theorem aP : (a 273).1.1.pc = UInt64.ofNat (0x400000 + 4 * 1842) := by rw [← wEnd.2.1]; exact (aT 273 (by decide)).1
abbrev ρ0 : Nat → UInt64 := DemoAm.mc.reg
section
variable {m : A} (hm : m.mem = W)
include hm
theorem eCf : gb.C X0 ρ0 m = Cf := DemoCo.gbC_eq (m' := mP) hm rfl rfl rfl
theorem eac : Gb.ac X0 m = ac := by unfold Gb.ac; rw [hm]; exact acf
theorem em0 : (Gb.m0 X0 ρ0 m).mem = Mc := by show callM (Gb.wm X0 m.mem) = _; rw [hm, mcW]
theorem rdA : gb.Rd L X0 ρ0 m := rdW hm r0.1 r0.2.1 r0.2.2
theorem atA : AtGc gb.E X0.C.base X0.a (callM (Gb.wm X0 m.mem)) (ρ0 24) X0.C.z.1 (Gb.m0 X0 ρ0 m) := atW hm r0.1 r0.2.2
theorem fixA : (X0.t ρ0).Fix m.mem := by
  have h : (X0.t fun _ => 0).Fix W := by rw [et]; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [hm]; exact ⟨h.tab, h.tls, h.num, h.blk, h.gate⟩
theorem sinA : (gb.C X0 ρ0 m).Since (Gb.tm m) m.mem := by
  rw [eCf hm, show Gb.tm m = Gb.tm mP from by unfold Gb.tm; rw [hm]; rfl, hm]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
end
theorem saA : read64 W (Cf.sa ac 0) = Cf.da + 0x13000 ∧ read64 W (Cf.sa ac 1) = Cf.tok ∧ read64 W (Cf.sa ac 2) = Cf.tok ∧ read64 W (Cf.sa ac 3) = 1 ∧ read64 W (Cf.sa ac 4) = 16 := by decide +kernel

/-! ## What stays as it was -/

/-- The words below the first stack that this may write; a root of them is among these. -/
def RX : List (Nat × Nat) := [(0x10000040, 0x10000050), (0x10000060, 0x10000080), (0x10000080, 0x10000090), (0x10000148, 0x10000150), (0x10000170, 0x10000178), (0x10000D88, 0x10000D90), (0x10000EE0, 0x10000EE8), (0x10000FA0, 0x10000FA8), (0x10000FB0, 0x10000FB8),
  (0x10000FC8, 0x10000FD8), (0x10005010, 0x10005018), (0x10005628, 0x10005630), (0x1000FF00, 0x1000FF30), (0x10200098, 0x102000A0), (0x21000010, 0x21000018), (0x23013080, 0x23013090), (0x230130C0, 0x23013100), (0x23013168, 0x23013170), (0x24000000, 0x24010000), (0x24FFFE10, 0x25000010)]
def Qb (y : Nat) : Prop := y < 0x30000000 ∧ ∀ r ∈ RX, ¬ (r.1 ≤ y ∧ y < r.2)
instance (y : Nat) : Decidable (Qb y) := inferInstanceAs (Decidable (_ ∧ _))
/-- The word is in one of them, or above. -/
def inx (a : UInt64) : Bool := decide (0x30000000 ≤ a.toNat) || RX.any fun r => decide (r.1 ≤ a.toNat ∧ a.toNat + 8 ≤ r.2)
theorem inxQ {a : UInt64} (h : inx a = true) {y : Nat} (q : Qb y) : ¬ Bw a y := fun b => by
  unfold Bw at b
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have := of_decide_eq_true h; have := q.1; omega
  · obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
    have := of_decide_eq_true h; exact q.2 r hr (by omega)
theorem rLx : ∀ c ∈ rL, ∃ r ∈ RX, r.1 ≤ c ∧ c + 8 ≤ r.2 := by decide +kernel
theorem eax : ∀ i, i < 40 → inx (Cf.ea i) = true := by decide +kernel
theorem fax : ∀ i, i < 44 → inx (Cf.fa ac i) = true := by decide +kernel
theorem sax : ∀ i, i < 8 → inx (Cf.sa ac i) = true := by decide +kernel
theorem gvx : ∀ i ∈ gvW, inx (Fl.w i) = true := by decide +kernel
theorem spf : Cf.sp = 0x4007FED0 := by decide +kernel
/-! ## Where the cons lands -/

theorem sm_out {C : Rcx} {ac : UInt64} {P N : Nat → UInt8} {y : Nat} (l : ∀ i, i < 8 → (C.sa ac i).toNat + 8 ≤ 2 ^ 64) (n : ∀ i, i < 8 → ¬ Bw (C.sa ac i) y) : C.sm ac P N y = N y := by
  have h : C.sC ac N y = N y := by
    unfold Rcx.sC Rcx.sK Rcx.sB Rcx.sA
    rw [wr_out (l 6 (by decide)) (n 6 (by decide)), wr_out (l 5 (by decide)) (n 5 (by decide)), wr_out (l 4 (by decide)) (n 4 (by decide)), wr_out (l 3 (by decide)) (n 3 (by decide)), wr_out (l 2 (by decide)) (n 2 (by decide)), wr_out (l 1 (by decide)) (n 1 (by decide)), wr_out (l 0 (by decide)) (n 0 (by decide))]
  unfold Rcx.sm
  split
  · rw [wr_out (l 6 (by decide)) (n 6 (by decide)), wr_out (l 7 (by decide)) (n 7 (by decide))]; exact h
  · exact h
/-- Below the heap. -/
def lw (a : UInt64) : Bool := decide (a.toNat + 8 ≤ 0x50000000)
theorem lwQ {a : UInt64} (h : lw a = true) {y : Nat} (h1 : 0x50000000 ≤ y) : ¬ Bw a y := fun b => by
  have := of_decide_eq_true h; unfold Bw at b; omega
theorem sal : ∀ i, i < 8 → lw (Cf.sa ac i) = true := by decide +kernel
theorem eal' : ∀ i, i < 40 → lw (Cf.ea i) = true := by decide +kernel
/-- Where the first root is looked at the heap and the marks are as at the call. -/
theorem M0f {y : Nat} (h : 0x50000000 ≤ y) : Cf.M0 y = Mc y := by
  have Q := stops_of (atW (m := mP) rfl r0.1 r0.2.2) rd.rs (code := X0.C.code) (t := Gb.tm mP)
  have e : Gb.ac X0 mP = ac := acf
  have Q' : Stops Cf (Gb.m0 X0 ρ0 mP) (Gb.tm mP) (Gb.ac X0 mP) _ := Q
  rw [e] at Q'
  rw [Q'.mem, sm_out (fun i hi => Q'.ln i (by omega)) fun i hi => lwQ (sal i hi) h, Q'.em.fr y fun i hi => lwQ (eal' i hi) h, em0 rfl]
theorem staf {x : Nat} {k : Bool} (h : Sta G Cf.M0 x k) : (x = 0x50000000 ∧ k = true) ∧ szs Cf.M0 x k = 16 := by
  have hh := geo.cov x h.src.h
  have hb : ∀ k, Gcr.bitAt Cf.M0 (G.base k) G.pb x = Gcr.bitAt Mc (G.base k) G.pb x := fun k => bitAt_agree k hh.1 hh.2 fun y hy => M0f (by have := inG hy; omega)
  obtain ⟨rfl, rfl⟩ := sta0 (show Sta G Mc x k from ⟨h.al, h.src, (hb false).symm.trans h.start, (hb true).symm.trans h.kind⟩)
  exact ⟨⟨rfl, rfl⟩, rfl⟩
/-- There is one object to be copied, at most. -/
theorem room {L' : List Ob} {S : Nat → Prop} {p : Nat} {M1 : Nat → UInt8} (he : Ended Cf L' S p M1) : p ≤ 0x50001010 := by
  have I := he.inv
  have one : ∀ o ∈ L', o.x = 0x50000000 ∧ o.n = 16 := fun o ho => by
    obtain ⟨s, n⟩ := I.src o ho
    obtain ⟨⟨e1, -⟩, e2⟩ := staf (show Sta G Cf.M0 o.x o.k from s)
    exact ⟨e1, n.trans e2⟩
  have lay := I.lay.sum
  have nd := I.nd
  replace lay : p = 0x50001000 + (L'.map (·.n)).sum := lay
  match L', one, lay, nd with
  | [], _, lay, _ => replace lay : p = 0x50001000 + 0 := lay; omega
  | [o], one, lay, _ => have n := (one o List.mem_cons_self).2; replace lay : p = 0x50001000 + (o.n + 0) := lay; omega
  | o :: o' :: l, one, _, nd =>
    exact absurd ((one o List.mem_cons_self).1.trans (one o' (List.mem_cons_of_mem _ List.mem_cons_self)).1.symm) ((List.pairwise_cons.mp nd).1 o' List.mem_cons_self)

/-! ## Memory when it is back -/

/-- Apart from the second thread's stack. -/
def ou (a : UInt64) : Bool := decide (0x25000010 ≤ a.toNat ∨ a.toNat + 8 ≤ 0x24FFFE10)
theorem ouQ {a : UInt64} (h : ou a = true) {y : Nat} (h1 : 0x24FFFE10 ≤ y) (h2 : y < 0x25000010) : ¬ Bw a y := fun b => by
  have := of_decide_eq_true h; unfold Bw at b; omega
theorem eao : ou (Cf.ea 30) = true := by decide +kernel
theorem fao : ∀ i, i < 10 → ou (Cf.fa ac i) = true := by decide +kernel
theorem gvo : ∀ i ∈ gvW, ou (Fl.w i) = true := by decide +kernel
theorem eal : lw (Cf.ea 30) = true := by decide +kernel
theorem fal : ∀ i, i < 10 → lw (Cf.fa ac i) = true := by decide +kernel
theorem gvl : ∀ i ∈ gvW, lw (Fl.w i) = true := by decide +kernel
theorem stW : ∀ i, i < 64 → read64 Mc (UInt64.ofNat (0x24FFFE10 + 8 * i)) = read64 W (UInt64.ofNat (0x24FFFE10 + 8 * i)) ∧ (i ≠ 4 ∧ i ≠ 63 → read64 W (UInt64.ofNat (0x24FFFE10 + 8 * i)) ≠ 0x50000001) := by decide +kernel
theorem st4 : read64 W (UInt64.ofNat (0x24FFFE10 + 8 * 4)) = 0x50000001 ∧ read64 W (UInt64.ofNat (0x24FFFE10 + 8 * 63)) = 0x50000001 := by decide +kernel
theorem cons0 : read64 Mc (UInt64.ofNat (0x50000000 + 8 * 0)) = 0x54 ∧ read64 Mc (UInt64.ofNat (0x50000000 + 8 * 1)) = 0x60000001 := by dc
theorem stL : ∀ i, i < 64 → 0x24FFFE10 + 8 * i ∈ rL := by decide +kernel
theorem mcQ {y : Nat} (h : Qb y) : Mc y = W y := by
  show write64 (write64 (write64 W 0x230130C8 0) 0x10000FC8 0) 0x10000EE0 0 y = _
  rw [wr_out (by decide) (inxQ (by decide) h), wr_out (by decide) (inxQ (by decide) h), wr_out (by decide) (inxQ (by decide) h)]

/-- **Memory as the second thread finds it**: the flag is down, and the two pointers in its stack, of which one is in its frame, are to where the cons is now. -/
def Wy : Nat → UInt8 := write64 (write64 (write64 W 0x25000008 0x50001001) 0x24FFFE30 0x50001001) 0x10000FC8 0
/-- The bytes that are as `Wy` says. -/
def TB (y : Nat) : Prop := Qb y ∨ (0x24FFFE10 ≤ y ∧ y < 0x25000010) ∨ Bw 0x10000FC8 y ∨ Bw 0x230130C8 y

/-- What the first thread is, and has made, when it is back. -/
structure Bk (y : Sx) : Prop where
  pc : y.1.1.pc = 0x400000
  sp : y.1.1.sp = 0x40080000
  mem : ∀ b, TB b → y.1.1.mem b = Wy b
  cnt : read64 y.1.1.mem 0x10000EE0 = 0
  car : read64 y.1.1.mem 0x50001000 = 0x54
  cdr : read64 y.1.1.mem 0x50001008 = 0x60000001

set_option maxHeartbeats 1000000 in
theorem back0 {m : A} {l : List KEv} {v : UInt64} (hm : m.mem = W) (pc : m.pc = 0x401CC8) (sp : m.sp = 0x4007FED0) (fx : (m.tp, m.q) = Cw.z) (r18 : m.reg 18 = 0x10000000) (r17 : m.reg 17 = 0x10000040) :
    ∃ y, Ste (fun _ => False) κ0 code 0x400000 ((m, l), v) y ∧ Bk y := by
  obtain ⟨s0, s1, s2, s3, s4⟩ := saA
  obtain ⟨y, m', m5, st, B, ⟨L', Sx, p, M1, he, x24⟩, M, rg, ysp, ypc, yfx, fl, cn⟩ := Gb.Rd.runs (κ := κ0) (l := l) (v := v) okX0 ca0 DemoCo.κ0_put (rdA hm) (atA hm) (fixA hm) (sinA hm)
    (by rw [eCf hm, eac hm, hm]; exact s0) (by rw [eCf hm, eac hm, hm]; exact s1) (by rw [eCf hm, eac hm, hm]; exact s2) (by rw [eCf hm, eac hm, hm]; exact s3) (by rw [eCf hm, eac hm, hm]; exact s4)
    (by rw [pc, show X0.C.A = 0x400404 from Aw]; rfl) (by rw [sp, show X0.C.sp = 0x4007FED0 from spw]; rfl) fx (r18.trans r0.1.symm) (r17.trans DemoAm.rb_.symm)
  have m0 := em0 hm
  have m30 : (Gb.m0 X0 ρ0 m).reg 30 = 0x400000 := by show read64 (Gb.wm X0 m.mem) (frA (UInt64.ofNat X0.C.sp) 26) = _; rw [hm, wmW]; decide +kernel
  have po : ∀ {c}, (O.Oth (fun _ => []) [] c) → (gb.C X0 ρ0 m).PdS (Gb.ac X0 m) c := fun {c} o => by
    refine s_oth (atA hm) (rdA hm).rs ?_
    rw [hm, mcW]; exact o
  have hk := M
  rw [eCf hm, eac hm] at B po
  rw [eCf hm] at he
  obtain ⟨⟨ρ, q, p', S⟩, gv, -, sp5, -, -, -, -⟩ := B
  have e : p' = p := S.x24.symm.trans x24
  subst e
  have mv := S.mv
  rw [m0] at mv
  -- the pointer
  have non : ∀ {w : UInt64}, w ≠ 0x50000001 → ρ w = w := fun n => mv.non _ fun x k h => n (isp0 h)
  have o4 := po (oth_st (i := 4) (by decide))
  have R : Gcr.Reach G Mc (Cf.KnS ac (Gb.m0 X0 ρ0 m)) 0x50000001 := .kn (.inr ⟨_, o4, by rw [m0]; exact (((stW 4 (by decide)).1).trans st4.1).symm⟩)
  obtain ⟨q1, q2, -, q4⟩ := mv.obj _ _ _ R isp1
  have rm := room he
  rw [sz1] at q2 q4
  replace q1 : 0x50001000 ≤ q 0x50000000 := q1
  have qe : q 0x50000000 = 0x50001000 := by omega
  have ptr : ρ 0x50000001 = 0x50001001 := by
    have h := (mv.ptr _ _ _ R isp1).eq
    rw [qe] at h
    exact UInt64.toNat.inj h
  -- memory
  have gk : ∀ {b}, (∀ i ∈ gvW, ¬ Bw (Fl.w i) b) → (X0.f ρ0).Gk b := fun {b} h i hi => by
    have := h i hi; rw [← ef] at this; exact this
  have m5' : ∀ {b}, (∀ i, i < 10 → ¬ Bw (Cf.fa ac i) b) → ¬ Bw (Cf.ea 30) b → m5.mem b = m'.mem b := fun {b} h1 h2 => gv.mem b h1 h2
  have nD : ∀ {b}, ¬ gb.D b → ¬ Bw 0x10000EE0 b → (∀ i ∈ gvW, ¬ Bw (Fl.w i) b) → (∀ i, i < 10 → ¬ Bw (Cf.fa ac i) b) → y.1.1.mem b = m5.mem b := fun {b} d c g f =>
    ((M b c (gk g)).2 d).trans (m5' f c).symm
  have hQ : ∀ b, Qb b → y.1.1.mem b = W b := fun b h => by
    have g : ∀ i ∈ gvW, ¬ Bw (Fl.w i) b := fun i hi => inxQ (gvx i hi) h
    have ck : ¬ Bw 0x10000EE0 b := inxQ (by decide) h
    by_cases d : gb.D b
    · rw [(M b ck (gk g)).1 d, hm]
    · rw [nD d ck g fun i hi => inxQ (fax i (by omega)) h, S.rest b ?_ ?_ ?_ ?_ (fun i hi => inxQ (eax i hi) h) (fun i hi => inxQ (fax i hi) h) (fun i hi => inxQ (sax i hi) h), m0]
      · exact mcQ h
      · exact fun q => by have := hG q; have := h.1; omega
      · exact fun q => by have := inG q; have := h.1; omega
      · exact fun q => by have q : Cf.sp - 16 ≤ b := q.1; rw [spf] at q; have := h.1; omega
      · intro c hc hb
        rcases rootsf hc with hc | hc
        · have := h.1; omega
        · obtain ⟨r, hr, r1, r2⟩ := rLx c hc; exact h.2 r hr (by omega)
  have hS : ∀ i, i < 64 → read64 y.1.1.mem (UInt64.ofNat (0x24FFFE10 + 8 * i)) = ρ (read64 W (UInt64.ofNat (0x24FFFE10 + 8 * i))) := fun i hi => by
    have a8 : (UInt64.ofNat (0x24FFFE10 + 8 * i)).toNat = 0x24FFFE10 + 8 * i := on (by omega)
    refine (rd_bytes (by omega) fun b hb => ?_).trans ((S.rt _ (po (oth_st hi))).trans (by rw [m0, (stW i hi).1]))
    unfold Bw at hb
    have h1 : 0x24FFFE10 ≤ b := by omega
    have h2 : b < 0x25000010 := by omega
    refine nD ?_ (ouQ eao h1 h2) (fun i hi => ouQ (gvo i hi) h1 h2) fun i hi => ouQ (fao i hi) h1 h2
    have := farDg (rfar _ (stL i hi)).1 (i := b - (0x24FFFE10 + 8 * i)) (by omega)
    rwa [show 0x24FFFE10 + 8 * i + (b - (0x24FFFE10 + 8 * i)) = b by omega] at this
  have hH : ∀ i, i < 2 → read64 y.1.1.mem (UInt64.ofNat (0x50001000 + 8 * i)) = ρ (read64 Mc (UInt64.ofNat (0x50000000 + 8 * i))) := fun i hi => by
    have a8 : (UInt64.ofNat (0x50001000 + 8 * i)).toNat = 0x50001000 + 8 * i := on (by omega)
    have h := (q4 i (by omega)).1 (.inl rfl)
    rw [qe] at h
    refine (rd_bytes (by omega) fun b hb => ?_).trans h
    unfold Bw at hb
    have h1 : 0x50000000 ≤ b := by omega
    exact nD (hiDg (by omega)) (lwQ eal h1) (fun i hi => lwQ (gvl i hi) h1) fun i hi => lwQ (fal i hi) h1
  refine ⟨y, st, ypc.trans ((S.pc.trans (by rw [m30])).trans (non (by decide))), ?_, fun b hb => ?_, cn, ?_, ?_⟩
  · rw [ysp, sp5, spf]; rfl
  · rcases hb with h | ⟨h1, h2⟩ | h | h
    · rw [hQ b h]; unfold Wy
      rw [wr_out (by decide) (inxQ (by decide) h), wr_out (by decide) (inxQ (by decide) h), wr_out (by decide) (inxQ (by decide) h)]
    · have hi : (b - 0x24FFFE10) / 8 < 64 := by omega
      have a8 : (UInt64.ofNat (0x24FFFE10 + 8 * ((b - 0x24FFFE10) / 8))).toNat = 0x24FFFE10 + 8 * ((b - 0x24FFFE10) / 8) := on (by omega)
      refine word_eq (a := UInt64.ofNat (0x24FFFE10 + 8 * ((b - 0x24FFFE10) / 8))) (by omega) ?_ (by unfold Bw; omega)
      rw [hS _ hi]
      generalize (b - 0x24FFFE10) / 8 = i at hi
      by_cases i4 : i = 4
      · subst i4; rw [st4.1, ptr]; decide +kernel
      by_cases i63 : i = 63
      · subst i63; rw [st4.2, ptr]; decide +kernel
      · rw [non ((stW i hi).2 ⟨i4, i63⟩)]
        exact ((by decide +kernel : ∀ i, i < 64 → i ≠ 4 ∧ i ≠ 63 → read64 Wy (UInt64.ofNat (0x24FFFE10 + 8 * i)) = read64 W (UInt64.ofNat (0x24FFFE10 + 8 * i))) i hi ⟨i4, i63⟩).symm
    · exact word_eq (by decide) (fl.trans (by decide +kernel)) h
    · have d : gb.D b := (rdA hm).ww.2 b (by rw [show X0.C.da = 0x23000000 from DemoAm.da_]; exact h)
      have o : ∀ {a : UInt64}, a.toNat + 8 ≤ 0x230130C8 ∨ 0x230130D0 ≤ a.toNat → ¬ Bw a b := fun q r => by
        have h : 0x230130C8 ≤ b ∧ b < 0x230130C8 + 8 := h
        unfold Bw at r; omega
      rw [(M b (o (.inl (by decide))) (gk fun i hi => o ((by decide +kernel : ∀ i ∈ gvW, (Fl.w i).toNat + 8 ≤ 0x230130C8 ∨ 0x230130D0 ≤ (Fl.w i).toNat) i hi))).1 d, hm]
      unfold Wy
      rw [wr_out (by decide) (o (.inl (by decide))), wr_out (by decide) (o (.inr (by decide))), wr_out (by decide) (o (.inr (by decide)))]
  · exact (hH 0 (by decide)).trans (by rw [cons0.1]; exact non (by decide))
  · exact (hH 1 (by decide)).trans (by rw [cons0.2]; exact non (by decide))

theorem back0' {x : Sx} (hm : x.1.1.mem = W) (pc : x.1.1.pc = 0x401CC8) (sp : x.1.1.sp = 0x4007FED0) (tp : x.1.1.tp = 0) (fq : x.1.1.q = DemoAm.mc.q) (r18 : x.1.1.reg 18 = 0x10000000) (r17 : x.1.1.reg 17 = 0x10000040) :
    ∃ y, Ste (fun _ => False) κ0 code 0x400000 x y ∧ Bk y := by
  obtain ⟨⟨m, l⟩, v⟩ := x; exact back0 hm pc sp (by rw [tp, fq]; rfl) r18 r17
/-- **The first thread collects and comes back.** -/
theorem back1 : ∃ y, Ste (fun _ => False) κ0 code 0x400000 (a 273) y ∧ Bk y := back0' mem_W (aP.trans (by decide)) aR.1.1 aR.1.2 (a_q 273) aR.2.1 aR.2.2
end DemoWt
end A64proof
