import Mvmproof.CollLoop
import Mvmproof.Proofs.CollScan

/-!
# One round of the scan loop
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca]

/-- The last byte of the first word of an object of plain bytes. -/
def leafs : List UInt64 := [16, 17, 18, 19, 20, 21, 22, 23, 24, 49, 96, 100, 101, 102]
/-- At `c` an object of plain bytes starts. -/
structure Lfa (G : Geo) (M : Nat → UInt8) (c : Nat) : Prop where
  al : c % 16 = 0
  start : bitAt M G.b G.pb c = true
  kind : bitAt M G.c G.pb c = false
  leaf : read64 M (UInt64.ofNat c) &&& 255 ∈ leafs

/-- The registers a round leaves alone. -/
def Kl (R R' : Nat → UInt64) : Prop := ∀ p ∈ [1, 3, 5, 7, 11, 12, 14, 15], R' p = R p
theorem Kl.trans {R R' R'' : Nat → UInt64} (h : Kl R R') (h' : Kl R' R'') : Kl R R'' := fun p hp => (h' p hp).trans (h p hp)
theorem Kp.kl {R R' : Nat → UInt64} (h : Kp R R') : Kl R R' := fun p hp => h p (by revert p; decide)

section
variable {code : List UInt8} {base A : Nat} {sp : UInt64} {M : Nat → UInt8} {R : Nat → UInt64} {m : X} {z : UInt64 × UInt64 × (Nat → XV)} {G : Geo}

theorem Cpx.kl {cap : Nat} {R' : Nat → UInt64} (h : Cpx code base A G sp cap M R) (k : Kl R R') : Cpx code base A G sp cap M R' :=
  ⟨h.tab, h.ok, h.mem, h.stk, (k 12 (by decide)).trans h.r12, (k 14 (by decide)).trans h.r14, (k 3 (by decide)).trans h.lo, (k 1 (by decide)).trans h.hi⟩

/-- The number of `a`'s 16 bytes, as the collector works it out; the words of the bitmaps with its bits. -/
abbrev xg (a : Ex) : Ex := .shr (.sub a (.ld (.mem 0) (.k 268439040) 8)) 4
abbrev xa (a : Ex) : Ex := .add (.ld (.mem 0) (.k 268439064) 8) (.shl (.sar (xg a) 6) 3)
abbrev xb (a : Ex) : Ex := .add (.add (.ld (.mem 0) (.k 268439064) 8) (.ld (.mem 0) (.k 268439448) 8)) (.shl (.sar (xg a) 6) 3)

/-- What the collector asks of the marks. -/
theorem bit_q {ρ : Vl} {cap x : Nat} {a : Ex} (hA : G.toBm.At M) (ho : G.Ok) (hs : ∀ y, G.In y → Off sp cap y) (hm : ρ.m 0 = M) (ha : a.w ρ = UInt64.ofNat x) (c1 : G.pb ≤ x) (c2 : x < G.pe) :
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

/-- What holds at the loop's top: `scan_word` is at `A`, the loop at `L`. -/
structure Lpx (code : List UInt8) (base A L : Nat) (G : Geo) (sp : UInt64) (M : Nat → UInt8) (R : Nat → UInt64) (c p : Nat) : Prop where
  cx : Cpx code base A G sp 7 M R
  tab : RtAt code base L loopT
  at_ : L + 3891 = A
  c8 : c % 8 = 0
  cur : R 10 = UInt64.ofNat c
  fr : R 13 = UInt64.ofNat p
  lo : G.ts ≤ c
  hi : p ≤ G.te
  ne : G.te < 2 ^ 64

variable {L c p : Nat}

/-- **The end of the loop.** -/
theorem lp_end (h : Lpx code base A L G sp M R c p) (hl : p ≤ c) (hc : c < 2 ^ 64) (H : Pt L sp 7 z 0 M R [] m) : Reaches code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ Pt L sp 7 z 401 M R' [] m') m := by
  have hx := h.cx
  have := h.hi; have := h.ne
  have q0 := q_lt (ρ := Vl.at L sp M R [] m) (sp := sp) (cap := 7) (a := .x 10) (b := .x 13) (u := UInt64.ofNat c) (v := UInt64.ofNat p) h.cur h.fr false (f1 (by rw [UInt64.lt_iff_toNat_lt, on hc, on (by omega)]; omega))
  refine (seg0 lpE h.tab hx.stk.fit rfl hx.r12 hx.r14 H (al_mem q0 nofun)).mono fun _ h => ⟨_, ?_, ?_, h⟩
  · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

theorem and15 {c : Nat} (hc : c < 2 ^ 64) : (UInt64.ofNat c &&& 15 = 0) = (c % 16 = 0) := by
  apply propext; rw [← UInt64.toNat_inj, low4, on hc]; rfl

theorem Pt.re {A' cap pc pc' : Nat} {st st' : List UInt64} (h : Pt A sp cap z pc M R st m) (e : A + pc = A' + pc') (es : st = st') : Pt A' sp cap z pc' M R st' m :=
  ⟨h.rip.trans e, es ▸ h.stk, h.reg, h.sg⟩

/-- To the call. -/
theorem lp_call (h : Lpx code base A L G sp M R c p) {R1 : Nat → UInt64} (k : Kp R R1) (k13 : R1 13 = R 13) (H : Pt L sp 7 z 384 M R1 [] m) :
    Reaches code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ R' 0 = UInt64.ofNat c ∧ Pt A sp 7 z 0 M R' [UInt64.ofNat (L + 392)] m') m := by
  have hx := h.cx.kp k
  refine (seg0 lpS h.tab hx.stk.fit rfl hx.r12 hx.r14 H nofun).mono fun _ h' => ⟨_, k.trans ?_, ?_, ?_, h'.re (by rw [← h.at_]) ?_⟩
  · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact k13
  · exact (k 10 (by decide)).trans h.cur
  · rw [UInt64.ofNat_add]; rfl

/-- The first four questions: a word of an object, or the start of one that is no cons. -/
theorem lp_top (h : Lpx code base A L G sp M R c p) (hl : c < p) (H : Pt L sp 7 z 0 M R [] m) :
    Reaches code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ Pt L sp 7 z (if c % 16 = 0 ∧ bitAt M G.b G.pb c = true ∧ bitAt M G.c G.pb c = false then 73 else 384) M R' [] m') m := by
  have hx := h.cx
  have ho := hx.ok
  have h1 := h.hi; have h2 := h.ne; have h3 := h.lo
  have cov := ho.cov c (.inr (.inl ⟨h3, by omega⟩))
  have q0 := q_lt (ρ := Vl.at L sp M R [] m) (sp := sp) (cap := 7) (a := .x 10) (b := .x 13) (u := UInt64.ofNat c) (v := UInt64.ofNat p) h.cur h.fr true (t1 (by rw [UInt64.lt_iff_toNat_lt, on (by omega), on (by omega)]; exact hl))
  have l15 : (Ex.and (.x 10) (.k 15)).w (Vl.at L sp M R [] m) = UInt64.ofNat c &&& 15 := congrArg (· &&& (15 : UInt64)) h.cur
  have o1 : (Cn.off (.k 268439040) 8).holds (Vl.at L sp M R [] m) sp 7 := hx.offLow (a := 268439040) (by decide) (by decide)
  have o2 : (Cn.off (.k 268439064) 8).holds (Vl.at L sp M R [] m) sp 7 := hx.offLow (a := 268439064) (by decide) (by decide)
  have o3 : (Cn.off (.k 268439448) 8).holds (Vl.at L sp M R [] m) sp 7 := hx.offLow (a := 268439448) (by decide) (by decide)
  obtain ⟨oa, qa, ob, qb⟩ := bit_q (ρ := Vl.at L sp M R [] m) (cap := 7) (a := .x 10) hx.mem.bm ho hx.stk.bm rfl h.cur cov.1 cov.2
  by_cases a16 : c % 16 = 0
  · have q1 := q_eq (sp := sp) (cap := 7) l15 (b := .k 0) rfl true (t1 ((and15 (by omega)).mpr a16))
    cases s1 : bitAt M G.b G.pb c with
    | false =>
      rw [ite_eq_right (fun q => Bool.noConfusion q.2.1)]
      refine (seg0 lpB h.tab hx.stk.fit rfl hx.r12 hx.r14 H (al_mem q0 (al_mem q1 (al_mem o1 (al_mem o2 (al_mem oa (al_mem (qa _ s1) nofun))))))).mono fun _ h => ⟨_, ?_, ?_, h⟩
      · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · rfl
    | true =>
      cases s2 : bitAt M G.c G.pb c with
      | true =>
        rw [ite_eq_right (fun q => Bool.noConfusion q.2.2)]
        refine (seg0 lpC h.tab hx.stk.fit rfl hx.r12 hx.r14 H (al_mem q0 (al_mem q1 (al_mem o1 (al_mem o2 (al_mem oa (al_mem (qa _ s1) (al_mem o3 (al_mem ob (al_mem (qb _ s2) nofun)))))))))).mono fun _ h => ⟨_, ?_, ?_, h⟩
        · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · rfl
      | false =>
        rw [ite_eq_left ⟨a16, rfl, rfl⟩]
        refine (seg0 lpD h.tab hx.stk.fit rfl hx.r12 hx.r14 H (al_mem q0 (al_mem q1 (al_mem o1 (al_mem o2 (al_mem oa (al_mem (qa _ s1) (al_mem o3 (al_mem ob (al_mem (qb _ s2) nofun)))))))))).mono fun _ h => ⟨_, ?_, ?_, h⟩
        · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · rfl
  · rw [ite_eq_right (fun q => a16 q.1)]
    refine (seg0 lpA h.tab hx.stk.fit rfl hx.r12 hx.r14 H (al_mem q0 (al_mem (q_eq l15 (b := .k 0) rfl _ (f1 fun q => a16 ((and15 (by omega)).mp q))) nofun))).mono fun _ h => ⟨_, ?_, ?_, h⟩
    · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
end
end Mvmproof.Gcp
