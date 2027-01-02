import Mvmproof.Proofs.CollStep
import Mvmproof.Proofs.CollLoopRun

/-!
# The scan loop, to its end
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Oth]

/-- An object of plain bytes: the loop steps over it. -/
def Lf (M0 : Nat → UInt8) (o : Ob) : Prop := o.k = false ∧ read64 M0 (UInt64.ofNat o.x) &&& 255 ∈ leafs

/-- The loop is at `c`: the words before it have been looked at, but those of plain bytes, and it is not in one of those. -/
structure Cur (M0 : Nat → UInt8) (L : List Ob) (S : Nat → Prop) (c : Nat) : Prop where
  ih : ∀ o ∈ L, ∀ i, 8 * i < o.n → (S (o.q + 8 * i) ↔ o.q + 8 * i < c ∧ ¬ Lf M0 o)
  mid : ∀ o ∈ L, Lf M0 o → ¬ (o.q < c ∧ c < o.q + o.n)

section
variable {code : List UInt8} {base A : Nat} {sp : UInt64} {G : Geo} {M0 M M' : Nat → UInt8} {top c p p' : Nat} {L L1 : List Ob} {S : Nat → Prop}
  {R : Nat → UInt64} {m : X} {z : Sgt} {B : Nat}

theorem Ag.trans {M'' : Nat → UInt8} (h : Ag G M M') (h' : Ag G M' M'') : Ag G M M'' := fun a h1 h2 h3 => (h' a h1 h2 h3).trans (h a h1 h2 h3)

theorem loop_len : loopT.bytes.length = 401 := by decide +kernel

def isRet : Option Rt → Bool
  | some (([0xc3], .ret) :: _) => true
  | _ => false
theorem isRet_ok {o : Option Rt} (h : isRet o = true) : ∃ t, o = some (([0xc3], .ret) :: t) := by
  unfold isRet at h; split at h
  · exact ⟨_, rfl⟩
  · cases h

/-- Out of `scan_word`, to wherever it was called from. -/
theorem sw_ret (hT : CAt code base A (some oScan) scanT) (hF : Fit sp 8) {r : UInt64} {pc : Nat} (hB : loc (B + pc) < 2 ^ 64) (hr : r = UInt64.ofNat (loc (B + pc))) (H : Pt A sp 8 z 409 M R [r] m) :
    Rch code base (fun m' => Pt B sp 8 z pc M R [] m') m := by
  obtain ⟨hb, hf⟩ := hT.ret (pc := 409) (isRet_ok (by decide +kernel)) fun o' e => by cases e; exact isRet_ok (by decide +kernel)
  refine (kb_keep H.kb hF H.stk (Rch.atF H.rip hb hf (tameR (q := (m.reg 4, 8)) rfl fun k hk => (stk_free hF (k := 0) (by decide) H.stk.rsp k hk).1) ⟨_, .ret⟩ fun m' h' => .done
    (show m' = { m with rip := (read64 m.mem (m.reg 4)).toNat, reg := upd m.reg 4 (m.reg 4 + 8) } by cases h'; rfl))).mono fun m' ⟨e, kb⟩ => ?_
  subst e
  have K := H.stk
  have rsp := K.rsp
  have w1 : read64 m.mem (m.reg 4) = r := by rw [rsp]; exact K.words.1
  have K' : Stk sp M 8 [] { m with rip := (read64 m.mem (m.reg 4)).toNat, reg := upd m.reg 4 (m.reg 4 + 8) } := by
    refine ⟨fun _ _ => rfl, ?_, trivial, Nat.zero_le _, K.oth⟩
    show upd m.reg 4 (m.reg 4 + 8) 4 = _
    rw [upd_eq, rsp]
    show sp - UInt64.ofNat 8 + 8 = sp - UInt64.ofNat 0
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.sub_zero]; exact UInt64.sub_add_cancel _ _
  refine ⟨?_, K', fun p h1 h2 => ?_, H.sg, kb M [] K'⟩
  · show (read64 m.mem (m.reg 4)).toNat = _
    rw [w1, hr, on hB]
  · show upd _ _ _ _ = _
    rw [upd_ne h2]; exact H.reg p h1 h2

/-- What is at `c` is the start of a copy, if an object starts there. -/
theorem Inv.start (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) {c : Nat} (h1 : G.ts ≤ c) (h2 : c < p) (h16 : c % 16 = 0) (k : Bool) :
    bitAt M (G.base k) G.pb c = true ↔ ∃ o ∈ L, o.q = c ∧ (k = true → o.k = true) := by
  have pt := hI.pte hw ho
  have cc := ho.cov c (.inr (.inl ⟨h1, by omega⟩))
  have f := (hI.facts ho).2.1
  rw [hI.bit k c cc.1 cc.2, hw.clr k c h1 (by omega), Bool.false_or, List.any_eq_true]
  constructor
  · rintro ⟨o, ho', q⟩
    rw [Bool.and_eq_true] at q
    have := f o ho'
    refine ⟨o, ho', gr_inj ho this.1 h16 (ho.cov o.q (.inr (.inl ⟨by omega, by omega⟩))).1 cc.1 (of_decide_eq_true q.2), fun e => ?_⟩
    have := q.1; subst e; simpa using this
  · rintro ⟨o, ho', rfl, q⟩
    refine ⟨o, ho', ?_⟩
    cases k
    · simp
    · simp [q rfl]

/-- The loop is at an object of plain bytes exactly if the copy says so. -/
theorem Inv.leaf (hI : Inv G M0 L S p M) (hC : Cur M0 L S c) (hw : Wf G M0 top) (ho : G.Ok) {o : Ob} (h : o ∈ L) (h1 : o.q ≤ c) (h2 : c < o.q + o.n) : Lfa G M c ↔ Lf M0 o := by
  have f := (hI.facts ho).2.1 o h
  have rd : o.k = false → o.q = c → read64 M (UInt64.ofNat c) = read64 M0 (UInt64.ofNat o.x) := fun ek e => by
    have := ((hI.wd o h 0 (by omega)).2 fun s => by have := ((hC.ih o h 0 (by omega)).mp s).1; omega).resolve_right fun r => (by rw [ek] at r; cases r.1)
    rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero, e] at this; exact this
  constructor
  · intro q
    obtain ⟨o', a1, a2, -⟩ := (hI.start hw ho (by omega) (by omega) q.al false).mp q.start
    have f' := (hI.facts ho).2.1 o' a1
    have := hI.lay.one a1 h (by omega) (by omega) h1 h2
    subst this
    have ek : o'.k = false := ?_
    exact ⟨ek, by rw [← rd ek a2]; exact q.leaf⟩
    cases e : o'.k with
    | false => rfl
    | true => have := (hI.start hw ho (by omega) (by omega) q.al true).mpr ⟨o', a1, a2, fun _ => e⟩; exact absurd (this.symm.trans q.kind) (by decide)
  · intro q
    have e : o.q = c := by
      apply Classical.byContradiction; intro e
      exact hC.mid o h q ⟨by omega, h2⟩
    refine ⟨by omega, (hI.start hw ho (by omega) (by omega) (by omega) false).mpr ⟨o, h, e, nofun⟩, ?_, by rw [rd q.1 e]; exact q.2⟩
    cases b : bitAt M G.c G.pb c with
    | false => rfl
    | true =>
      obtain ⟨o', a1, a2, a3⟩ := (hI.start hw ho (by omega) (by omega) (by omega) true).mp b
      have f' := (hI.facts ho).2.1 o' a1
      have := hI.lay.one a1 h (by omega) (by omega) h1 h2
      subst this
      have := a3 rfl; rw [q.1] at this; exact absurd this (by decide)

/-- Over an object of plain bytes. -/
theorem Cur.over (hC : Cur M0 L S c) (hl : Lay G.ts L p) {o : Ob} (h : o ∈ L) (hf : Lf M0 o) (e : o.q = c) : Cur M0 L S (c + o.n) := by
  have f := hl.le.2 o h
  refine ⟨fun o' h' i hi => (hC.ih o' h' i hi).trans ⟨fun q => ⟨by omega, q.2⟩, fun q => ⟨?_, q.2⟩⟩, fun o' h' hf' q => ?_⟩
  · apply Classical.byContradiction; intro k
    have := hl.one (c := o'.q + 8 * i) h h' (by omega) (by omega) (by omega) (by omega)
    subst this; exact q.2 hf
  · have f' := hl.le.2 o' h'
    have := hl.one (c := o.q + o.n - 1) h h' (by omega) (by omega) (by omega) (by omega)
    subst this; omega

/-- On to the next word. -/
theorem Cur.word (hC : Cur M0 L S c) (hl : Lay G.ts (L ++ L1) p') (al : ∀ o ∈ L ++ L1, o.q % 16 = 0) (n1 : ∀ o ∈ L1, p ≤ o.q) (hS : ∀ a, S a → a < p) (hc8 : c % 8 = 0) (hp : p % 16 = 0) (hcp : c < p)
    {o : Ob} (h : o ∈ L) (hf : ¬ Lf M0 o) (h1 : o.q ≤ c) (h2 : c < o.q + o.n) : Cur M0 (L ++ L1) (fun a => S a ∨ a = c) (c + 8) := by
  have hs := List.mem_append_left L1 h
  refine ⟨fun o' h' i hi => ?_, fun o' h' hf' q => ?_⟩
  · have a' := al o' h'
    rcases List.mem_append.mp h' with g | g
    · rw [hC.ih o' g i hi]
      constructor
      · rintro (q | q)
        · exact ⟨by omega, q.2⟩
        · have := hl.one (c := c) hs h' h1 h2 (by omega) (by omega)
          subst this; exact ⟨by omega, hf⟩
      · intro q
        by_cases e : o'.q + 8 * i = c
        · exact .inr e
        · exact .inl ⟨by omega, q.2⟩
    · have := n1 o' g
      constructor
      · rintro (q | q)
        · have := hS _ q; omega
        · omega
      · intro q; omega
  · have a' := al o' h'
    have := hl.one (c := c) hs h' h1 h2 (by omega) (by omega)
    subst this; exact hf hf'

theorem Lpx.hH (h : Lpx code base A B G sp M R c p) (hl : c < p) : ∀ i, i < 8 → G.H (c + i) := fun i hi => by
  have h1 := h.hi; have h3 := h.lo; have h4 := h.c8; have h5 := h.cx.ok.al.2.2.2.1
  exact .inr (.inl ⟨by omega, by omega⟩)

/-- **One round.** -/
theorem lp_round (h : Lpx code base A B G sp M R c p) (hw : Wf G M0 top) (hI : Inv G M0 L S p M) (hC : Cur M0 L S c) (hl : c < p) (hgs : z.2.1 = G.gs) (H : Pt B sp 8 z 0 M R [] m) :
    Rch code base (fun m' => ∃ L1 S' p' c' M' R', Inv G M0 (L ++ L1) S' p' M' ∧ Cur M0 (L ++ L1) S' c' ∧ Lpx code base A B G sp M' R' c' p' ∧ Ag G M M' ∧ Kl R R' ∧ c < c' ∧ c' ≤ p' ∧ p ≤ p' ∧
      Pt B sp 8 z 0 M' R' [] m') m := by
  have ho := h.cx.ok
  obtain ⟨o, h1, h2, h3⟩ := hI.lay.cover h.lo hl
  have ⟨p16, fs, _⟩ := hI.facts ho
  have f := fs o h1
  have c8 := h.c8
  have pt := h.hi
  have tl := h.ne
  by_cases hf : Lf M0 o
  · -- plain bytes
    have lf := (hI.leaf hC hw ho h1 h2 h3).mpr hf
    have e : o.q = c := by
      apply Classical.byContradiction; intro e
      exact hC.mid o h1 hf ⟨by omega, h3⟩
    have rd : read64 M (UInt64.ofNat c) = read64 M0 (UInt64.ofNat o.x) := by
      have := ((hI.wd o h1 0 (by omega)).2 fun s => by have := ((hC.ih o h1 0 (by omega)).mp s).1; omega).resolve_right fun r => (by rw [hf.1] at r; cases r.1)
      rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero, e] at this; exact this
    have hz : szs M c false = o.n := by unfold szs; rw [rd, (hI.src o h1).2, hf.1]; rfl
    have hn : c + szs M c false = p ∨ (c + szs M c false < p ∧ bitAt M G.b G.pb (c + szs M c false) = true) := by
      rw [hz]
      rcases hI.lay.next h1 with q | ⟨q, o', q1, q2⟩
      · exact .inl (by omega)
      · exact .inr ⟨by omega, (hI.start hw ho (by omega) (by omega) (by omega) false).mpr ⟨o', q1, by omega, nofun⟩⟩
    refine (lp_leaf h hl lf hn H).mono fun _ ⟨R', k, a13, a10, H'⟩ => by rw [hz] at a10; exact ⟨[], S, p, c + o.n, M, R', by rw [List.append_nil]; exact hI, by rw [List.append_nil]; exact hC.over hI.lay h1 hf e,
      ⟨h.cx.kl k, h.tab, h.at_, by omega, a10, a13.trans h.fr, by omega, pt, tl⟩, fun _ _ _ _ => rfl, k, by omega, by omega, Nat.le_refl _, H'⟩
  · have hH := h.hH hl
    have hS := h.cx.stk
    refine (lp_word h hl (fun q => hf ((hI.leaf hC hw ho h1 h2 h3).mp q)) H).trans fun m1 ⟨R1, k1, b13, b0, H1⟩ => ?_
    obtain ⟨i, hi⟩ : ∃ i, c = o.q + 8 * i := ⟨(c - o.q) / 8, by omega⟩
    have wd := hI.again hw ho h1 (i := i) (by omega)
    rw [← hi] at wd
    have hP : ∀ x k, Isp G M0 (read64 M (UInt64.ofNat c)) x k → G.P x k := fun x k q =>
      hw.cl o.x o.k (hI.src o h1).1 (hI.ins o h1) (fun e l => hf ⟨e, l⟩) i (by rw [← (hI.src o h1).2]; omega) x k (wd.1 x k q)
    refine (sw_ok (Lst.chk (S := S) hw ho) (h.cx.kp k1) hgs H1 (p := p) (c := c) (b13.trans h.fr) pt b0 (by omega) (fun i hi => (hS.heapW (hH i hi)).r) (fun _ _ _ i hi => (hS.heapW (hH i hi)).2.2) (fun x k => hI.seen hw ho) (fun x k q q' => have r := hI.fresh hw ho q (hP x k ((hI.isp hw ho).mp q)) q'; ⟨_, r.1, r.2.1⟩) (fun x q q' => hI.lst hw ho h.cx.mem.bm q (hP x true ((hI.isp hw ho).mp q)) q')).trans
      fun m2 ⟨M2, p2, R2, hSc, k2, c13, c0, _, H2⟩ => ?_
    obtain ⟨L1, M1, v, hI1, n1, sc, rfl, ag, pp⟩ := hI.scan hw ho h.cx.mem.bm (by omega) hP hSc
    have sc := wd.2 _ _ (fun o h => List.mem_append_left _ h) sc
    have hI2 := hI1.look hw ho (List.mem_append_left L1 h1) (by omega) sc
    rw [← hi] at hI2
    have fs1 := (hI1.facts ho).2.1
    have hC2 := hC.word (p := p) hI1.lay (fun o h => (fs1 o h).1) n1 hI.sc c8 p16 hl h1 hf h2 h3
    have ag2 : Ag G M (write64 M1 (UInt64.ofNat c) v) := fun a l h1 h2 => (wr_other (by omega) l (by
      apply Classical.byContradiction; intro q
      have := hH (a - c) (by omega); rw [show c + (a - c) = a by omega] at this; exact h1 this)).trans (ag a l h1 h2)
    refine (sw_ret (B := B) (pc := 392) h.cx.tab h.cx.stk.F (h.tab.lt) rfl H2).trans fun m3 H3 => ?_
    have k := k1.trans k2
    have hx := (h.cx.mv ag2).kp k
    refine (seg0 lpR h.tab hx.stk.F rfl hx.r12 hx.r14 H3 nofun).mono fun m4 H4 => ⟨L1, _, p2, c + 8, _, _, hI2, hC2, ⟨hx.kl ?_, h.tab, h.at_, by omega, ?_, ?_, by have := h.lo; omega, hI1.pte hw ho, tl⟩, ag2, k.kl.trans ?_, by omega, by omega, pp, H4⟩
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact hx.r12.symm | exact hx.r14.symm
    · show R2 10 + 8 = _
      rw [k 10 (by decide), h.cur, UInt64.ofNat_add]; rfl
    · exact c13
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact hx.r12.symm | exact hx.r14.symm

/-- **The scan loop**: all that has been copied is looked at, and what is copied on the way. -/
theorem lp_ok (hw : Wf G M0 top) (hgs : z.2.1 = G.gs) : ∀ (n : Nat) {L : List Ob} {S : Nat → Prop} {c p : Nat} {M : Nat → UInt8} {R : Nat → UInt64} {m : X}, G.te - c ≤ n → Lpx code base A B G sp M R c p → Inv G M0 L S p M → Cur M0 L S c → c ≤ p →
    Pt B sp 8 z 0 M R [] m → Rch code base (fun m' => ∃ L1 S' p' M' R', Inv G M0 (L ++ L1) S' p' M' ∧ Cur M0 (L ++ L1) S' p' ∧ Ag G M M' ∧ Kl R R' ∧ R' 13 = UInt64.ofNat p' ∧ R' 10 = UInt64.ofNat p' ∧ p ≤ p' ∧ Pt B sp 8 z 401 M' R' [] m') m
  | n, L, S, c, p, M, R, m, hn, h, hI, hC, hcp, H => by
    have tl := h.ne; have pt := h.hi
    by_cases hl : c < p
    · refine (lp_round h hw hI hC hl hgs H).trans fun m1 ⟨L1, S1, p1, c1, M1, R1, hI1, hC1, h1, a1, k1, q1, q2, q3, H1⟩ => ?_
      have := h1.hi
      cases n with
      | zero => omega
      | succ n =>
        refine (lp_ok hw hgs n (by omega) h1 hI1 hC1 q2 H1).mono fun m2 ⟨L2, S2, p2, M2, R2, hI2, hC2, a2, k2, e, e', q4, H2⟩ => ⟨L1 ++ L2, S2, p2, M2, R2, ?_, ?_, a1.trans a2, k1.trans k2, e, e', by omega, H2⟩
        · rw [← List.append_assoc]; exact hI2
        · rw [← List.append_assoc]; exact hC2
    · have e : c = p := by omega
      subst e
      exact (lp_end h (Nat.le_refl _) (by omega) H).mono fun m1 ⟨R1, k1, e, H1⟩ => ⟨[], S, c, M, R1, by rw [List.append_nil]; exact hI, by rw [List.append_nil]; exact hC, fun _ _ _ _ => rfl, k1.kl, e.trans h.fr, (k1 10 (by decide)).trans h.cur, Nat.le_refl _, H1⟩
end
end Mvmproof.Gcp
