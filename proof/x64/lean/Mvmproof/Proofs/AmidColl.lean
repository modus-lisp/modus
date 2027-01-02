import Mvmproof.Proofs.Amid
import Mvmproof.Proofs.CollAmong

/-!
# The collection, among the others

`Amid.coll`: when the first thread has waited for the others (`Wt`, at 0x5ff of the entry), it does the collection that `body_ok` is about, whatever the others do before each of its steps; at the end it is where it gives the flag back (`Rl.Start`), with region 0's count one higher, and the
model's thread has gone through its `scan`s; or the live data does not fit, and it is at the start of the message.
-/
namespace Mvmproof.Thr
open Mvmproof Mvmproof.Gcp
variable [Gca] [Hosted] [Oth]

/-- The collection that the proofs of the collector speak of is of the same code and thread as the handshake's. -/
structure Jn (C : Rcx) (L : Wl) (W : Wt) : Prop where
  code : C.code = L.code
  base : C.base = L.base
  A : W.A = gcA
  sp : W.R0 5 - 0x40 = C.sp
  bp : W.R0 5 = C.bp
  /-- the token that it put in the flag, twice its number and 2 -/
  fc : C.r 0x10000FC8 = W.tok
/-- The piece that gives the flag back, with these registers. -/
def rlOf (C : Rcx) (R0 : Nat → UInt64) : Rl := ⟨C.code, C.base, C.A - 699, C.z.1, C.z.2.1, C.z.2.2.1, C.r 0x10000DA8, C.r 0x10000FC8, C.r 0x10000060 + 1, R0⟩

section
variable {L : Wl} {c0 : Nat} {s s' : Stw.S} {w : Ws} {R : Nat → Ro} {κ : Nat → Ans} {W : Wt} {C : Rcx} {m0 m1 : X} {s0 : UInt64} {N : Nat → UInt8} {M1 : Nat → UInt8} {p : Nat}

/-- **The model's thread goes through the others' stacks**, and counts. -/
theorem Amid.front : ∀ (n k : Nat) {s : Stw.S}, Amid L c0 s w R → c0 + (s.count + 1) < 2 ^ 64 → (s.th 0).pc = .scan k → k + n = L.n →
    ∃ s', Amid L c0 s' w R ∧ (s'.th 0).pc = .front ∧ s'.count = s.count + 1 ∧ ∀ j, j ≠ 0 → (s'.th j).pc = (s.th j).pc
  | n, k, s, A, hb, hp, hn => by
    obtain ⟨s', e⟩ : ∃ s', Stw.next Stw.now L.n s 0 .go = some s' := by
      unfold Stw.next; simp only [hp]; rw [if_neg (by have := A.pos; omega)]; (repeat' split) <;> exact ⟨_, rfl⟩
    obtain ⟨B, h1, h2, h3⟩ := A.all.scan A.co hp hb e
    have A' : Amid L c0 s' w R := ⟨⟨A.reach.step 0 _ e, B⟩, A.co, A.rest, fun a ha => let ⟨j, a1, a2, a3, a4⟩ := A.z a ha; ⟨j, a1, a2, a3, by rw [h3 j a2]; exact a4⟩⟩
    cases n with
    | zero => rw [if_pos (by omega)] at h1 h2; exact ⟨s', A', h1, h2, h3⟩
    | succ n =>
      rw [if_neg (by omega)] at h1 h2
      obtain ⟨s2, a, b, c, d⟩ := Amid.front n (k + 1) A' (by rw [h2]; exact hb) h1 (by omega)
      exact ⟨s2, a, b, c.trans (by rw [h2]), fun j hj => (d j hj).trans (h3 j hj)⟩

/-- A word that stays, or is the collector's: the others do not write it. -/
theorem rd_lay {g M : Nat → UInt8} {a : UInt64} (hC : C.Ok) (k : C.Kw a) : read64 (lay g M) a = read64 M a := read64_agree fun i hi => lay_out (hC.kO _ (k i hi))

/-- **At the end of the collection** the thread is where the release starts, whatever the others have written. -/
theorem rl_start (hC : C.Ok) (hf : C.Fin0) {L1 : List Ob} {S : Nat → Prop} (he : Ended C L1 S p M1) {g : Nat → UInt8} (h : Tl C M1 C.G.Qz (Vy C p) (Rd C p) (C.A - 699) 213 m1) : (rlOf C m1.reg).Start (m1.lay g) := by
  obtain ⟨M, R, hM, -, H⟩ := h
  have em : ∀ {a : UInt64}, C.Kw a → read64 m1.mem a = read64 M a := fun k => read64_agree fun i hi => let ⟨_, _, _, _, e⟩ := H.stk; e _ (hC.kp _ (k i hi)).2.2.2.2
  have sg := H.sg
  unfold Sgs at sg
  have rk : ∀ {i}, i < nW → read64 (lay g m1.mem) (C.wd i) = Vy C p i := fun hi => by rw [rd_lay hC (hf.kw _ hi).1, em (hf.kw _ hi).1]; exact hM.v _ hi
  refine ⟨H.riph Hosted.no, ?_, fun _ _ => rfl, rk (i := 3) (nW_4 (by decide)), rk (i := 6) (nW_i Hosted.no (by decide)), ?_⟩
  · show (m1.fs, m1.gs, m1.xmm) = (C.z.1, C.z.2.1, C.z.2.2.1); rw [← sg]
  · obtain ⟨k, l⟩ := hf.k0 0x10000DA8 (by simp [Rcx.rd0, Hosted.no])
    show read64 (lay g m1.mem) 0x10000DA8 = _
    rw [rd_lay hC k, em k]
    have := (hM.rd hf hC (fun y hk => he.k hC hk) (a := 0x10000DA8) (by simp [Rcx.rd0, Hosted.no]) (ρ := Vl.at 0 C.sp M R [] m1) rfl (e := .k 0x10000DA8) rfl).2
    exact (readZ_8 _ _).symm.trans this

/-- What the collection comes to.  `s0'`: the model when it began. -/
inductive CollEnd (C : Rcx) (L : Wl) (c0 : Nat) (s0 : Stw.S) (l : List KEv) (s : Stw.S) (w : Ws) (R : Nat → Ro) : Prop
  /-- the flag is to be given back: the others are as they were in the model, and memory is what the collector left, but for what is others' to write -/
  | give {s' : Stw.S} {L1 : List Ob} {S : Nat → Prop} {p : Nat} {M1 : Nat → UInt8} {m1 : X} : Sit L c0 s' w (upt R 0 (.rl (rlOf C (w.m 0).reg))) → (s'.th 0).pc = .front → (∀ j, j ≠ 0 → (s'.th j).pc = (s.th j).pc) → s'.count = s0.count + 1 →
      Ended C L1 S p M1 → p < C.lim → Tl C M1 C.G.Qz (Vy C p) (Rd C p) (C.A - 699) 213 m1 → w.m 0 = m1.lay w.mem → w.lg 0 = l → CollEnd C L c0 s0 l s w R
  /-- the live data does not fit: the message comes, and the process ends -/
  | full {L1 : List Ob} {S : Nat → Prop} {p : Nat} {M1 M : Nat → UInt8} {R1 : Nat → UInt64} {m1 : X} : Amid L c0 s w R → Ended C L1 S p M1 → C.lim ≤ p → Pt (C.A - 820) C.sp 15 C.z 0 M R1 [] m1 → w.m 0 = m1.lay w.mem → w.lg 0 = l → CollEnd C L c0 s0 l s w R

/-- **From where the others have stopped**: the first thread's machine as it would be with nobody else about gets to the release, or to the message, by steps in whose way the others are not.  `m0`, `N`: as if the collector had been called from `m0` with nobody else about, and memory had come to `N` when all were stopped; now it is `N` but for what is others' to write. -/
theorem coll_rch (h : (w.m 0).rip = W.A + 0x5ff) (J : Jn C L W) (hz : Sgs (w.m 0) = C.z) (d : W.Done (w.m 0))
    (E : EntR C m0) (hC : C.All s0) (hf : C.Fin0) (hc : C.Code) (hc' : C.CodeS) (hT : RtAt C.code C.base gcA enT) (hG : gcA + 2017 = C.A - 8250) (htab : RtAt C.code C.base C.A scanT) (hstk : C.G.Stk C.M0 C.sp 15)
    (hN : Em C m0.mem (C.vat m0 S20) N) (hm : ∀ y, ¬ Oth.D y → w.mem y = N y) (h12 : W.R0 12 = m0.reg 12) :
    w.m 0 = ({ w.m 0 with mem := N } : X).lay w.mem ∧ Rch L.code L.base (fun m' => ∃ L S p M1, Ended C L S p M1 ∧ C.Rlz M1 p m') { w.m 0 with mem := N } := by
  have em : lay w.mem N = w.mem := funext fun y => by
    by_cases c : Oth.D y
    · exact lay_in c
    · rw [lay_out c]; exact (hm y c).symm
  have H : Pt gcA C.sp 15 C.z 1535 N (w.m 0).reg [] { w.m 0 with mem := N } := by
    exact .mkh Hosted.no (h.trans (by rw [J.A])) ⟨fun _ _ => rfl, (d.rsp.trans J.sp).trans (UInt64.sub_zero _).symm, trivial, (by decide : 0 ≤ 15), fun _ _ => rfl⟩ (fun _ _ _ => rfl) hz
  have r := body_ok (m := { w.m 0 with mem := N }) E hC hf hc hc' (hT.c Hosted.no) hG (htab.c Hosted.no) hstk hN ((d.kept 5 (by decide)).trans J.bp) ((d.kept 12 (by decide)).trans h12) H
  rw [J.code, J.base] at r
  exact ⟨by show w.m 0 = { w.m 0 with mem := lay w.mem N }; rw [em]; rfl, r⟩

/-- **And there** the model's thread goes through the others' stacks. -/
theorem Amid.last {s1 : Stw.S} {l : List KEv} (A : Amid L c0 s1 w R) (e0 : (s1.th 0).pc = .scan 0) (e2 : s1.count = s.count) (e3 : w.lg 0 = l) (hC : C.All s0) (hf : C.Fin0) (hcn : C.r 0x10000060 = UInt64.ofNat (c0 + s.count)) (hb : c0 + (s.count + 1) < 2 ^ 64)
    (k : ∀ R0, (rlOf C R0).Ok) (f : ∀ R0, (rlOf C R0).Of L) (h : ∃ L S p M1, Ended C L S p M1 ∧ C.Rlz M1 p m1) (e4 : w.m 0 = m1.lay w.mem) : CollEnd C L c0 s l s1 w R := by
  obtain ⟨L1, S, p, M1, he, q⟩ := h
  rcases q with ⟨lt, q⟩ | ⟨le, M, R2, q⟩
  rotate_left
  · exact .full A he le q e4 e3
  obtain ⟨s2, A2, p2, c2, o2⟩ := Amid.front L.n 0 A (by rw [e2]; exact hb) e0 (Nat.zero_add _)
  have st := rl_start hC.ok hf he (g := w.mem) q
  have rg : m1.reg = (w.m 0).reg := by rw [e4]; rfl
  rw [← e4, rg] at st
  refine .give ⟨A2.reach, A2.all.give A2.pos A2.co p2 (k _) (f _) st ?_⟩ p2 o2 (c2.trans (by rw [e2])) he lt q e4 e3
  refine (st.cnt).trans ?_
  show C.r 0x10000060 + 1 = _
  rw [hcn, c2, e2, show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add]; congr 1

/-- **The collection goes on among the others.** -/
theorem Amid.coll (ok : L.Ok) (F : Fits L) (A : Sit L c0 s w R) (hr : R 0 = .wt W) (h : (w.m 0).rip = W.A + 0x5ff) (J : Jn C L W) (hz : Sgs (w.m 0) = C.z)
    (rest : ∀ j, j < L.n → j ≠ 0 → AtRest L j (R j)) (z : ∀ a, Oth.Z a → ∃ j, j < L.n ∧ j ≠ 0 ∧ a = L.ad (.st j) ∧ (s.th j).pc.st ≠ 0)
    (E : EntR C m0) (hC : C.All s0) (hf : C.Fin0) (hc : C.Code) (hc' : C.CodeS) (hT : RtAt C.code C.base gcA enT) (hG : gcA + 2017 = C.A - 8250) (htab : RtAt C.code C.base C.A scanT) (hstk : C.G.Stk C.M0 C.sp 15)
    (hN : Em C m0.mem (C.vat m0 S20) N) (hm : ∀ y, ¬ Oth.D y → w.mem y = N y) (h12 : W.R0 12 = m0.reg 12)
    (hcn : C.r 0x10000060 = UInt64.ofNat (c0 + s.count)) (hb : c0 + (s.count + 1) < 2 ^ 64) (k : ∀ R0, (rlOf C R0).Ok) (f : ∀ R0, (rlOf C R0).Of L) :
    Ends κ L c0 (CollEnd C L c0 s (w.lg 0)) s w (upt R 0 .co) := by
  obtain ⟨e0, d, -, -, B⟩ := A.all.begins A.reach.inv A.reach.pos hr h
  have A0 : Amid L c0 s w (upt R 0 .co) := ⟨⟨A.reach, B⟩, upt_at _ _ _, fun j hj n => by rw [upt_ne _ _ n]; exact rest j hj n, z⟩
  obtain ⟨em, r⟩ := coll_rch h J hz d E hC hf hc hc' hT hG htab hstk hN hm h12
  refine (A0.ends (κ := κ) ok F r em).mono fun s1 w1 R1 ⟨A1, e1, e2, e3, m1, q, e4⟩ => ?_
  exact A1.last (e1.trans e0) e2 e3 hC hf hcn hb k f q e4
end
end Mvmproof.Thr
