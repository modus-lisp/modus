import A64proof.Proofs.AmidStep
import A64proof.Proofs.CollMid
import A64proof.Proofs.Retry

/-!
# The collection of the first thread's space, among the others

`Amid.begin`: when a thread has the flag and has waited for the others (`Tk`, at `scan 0`), it is at the start of a block, if there is one from there on.  `Amid.coll`: the collection is one (`coll_mid`).  `Amid.front`: the model's thread goes through its `scan`s meanwhile.
`Amid.give`: when the block is at its end, the thread is where it gives the flag back (`Sf`, at `front`), and memory is as the collection has left it, but for what the others have written.
-/
namespace A64proof
open Mvmproof
/-- Such steps are part of a block. -/
theorem Quiet.k {D K D' R : Nat → Prop} {κ : Nat → Ans} {code : List UInt32} {base k : Nat} {m m' : A} {l : List KEv} (h : Quiet D K code base k m m') (hD : ∀ y, D' y → D y) (hK : ∀ y, R y → K y) : QtK D' R κ code base k (m, l) (m', l) := by
  induction h with
  | refl => exact .refl _
  | step o n e w _ ih => exact .step (fun p hp i hi x => o p hp i hi (hD _ x)) e (fun y r => w y (hK y r)) (.inr n) ih
theorem Quiet.mem {D K : Nat → Prop} {code : List UInt32} {base k : Nat} {m m' : A} (h : Quiet D K code base k m m') (hK : ∀ y, K y) : m'.mem = m.mem := by
  induction h with
  | refl => rfl
  | step _ _ _ w _ ih => exact ih.trans (funext fun y => w y (hK y))

namespace Gcr
attribute [local instance] anyLoc
section
variable {L : Wl} {i j c0 b : Nat} {F : Sf} {T : Tk} {s s' : Stw.S} {w : Ws} {R : Nat → Rl} {κ : Nat → Ans} {D E : Nat → Prop} {Q : A64proof.A → List KEv → Prop}

/-- **The block begins.** -/
theorem Amid.begin (A : All L c0 s w R) (I : Stw.Inv 16 true s) (hi : i < 16) (hr : R i = .tk T) (h : (s.th i).pc = .scan 0) (hD : ∀ y, D y → T.D y)
    (fl : ∀ y, Bw (L.ad (.sh 0)) y → E y) (st : ∀ y, Bw (L.ad (.st i)) y → E y) (rest : ∀ j, j < 16 → j ≠ i → AtRest L D E j (R j) (s.th j).pc)
    {W : Nat → UInt8} (hW : ∀ y, ¬ D y → w.mem y = W y) (H : ∀ m', T.F 427 16 m' → m'.mem = W → @RchK ⟨D, E, True⟩ κ L.code L.base m' (w.lg i) Q) : ∃ b, Amid L c0 κ D E Q b i s w (upt R i .co) := by
  have q := A.is i hi; rw [hr, h] at q
  obtain ⟨k, o, q⟩ := q
  have t : ∃ j, T.To 427 j (w.m i) := by
    rcases q with ⟨c, j, e, t, -⟩ | q
    · refine ⟨j, ?_⟩
      unfold Tk.pl at e; split at e <;> first | (cases e; done) | exact t
    · have := q.places; simp at this
  obtain ⟨j, n, m', q, f⟩ := t
  obtain rfl : j = 16 := by obtain ⟨_, _, _, x⟩ := f m'.mem; exact x.1
  have em : m'.mem = w.mem := q.mem fun _ _ h => by cases h
  -- as if its memory were `W`
  have l1 : (m'.lay T.D W).mem = W := funext fun y => by
    show lay T.D W m'.mem y = W y
    by_cases d : T.D y
    · exact lay_in d
    · rw [lay_out d, em]; exact hW y fun x => d (hD y x)
  have l2 : w.m i = ((w.m i).lay T.D W).lay D w.mem := by
    have e : w.mem = lay D w.mem (lay T.D W w.mem) := funext fun y => by
      by_cases d : D y
      · rw [lay_in d]
      · rw [lay_out d]
        by_cases d' : T.D y
        · rw [lay_in d']; exact hW y d
        · rw [lay_out d']
    show w.m i = { w.m i with mem := lay D w.mem (lay T.D W w.mem) }
    rw [← e]; rfl
  have b1 := H _ (f W) l1
  rw [← o.code, ← o.base] at b1
  have B : @RchK ⟨D, E, True⟩ κ T.code T.base ((w.m i).lay T.D W) (w.lg i) Q := (letI : _root_.A64proof.Gcr.Oth := ⟨D, E, True⟩; RchK.pre) ((q.lay W).k hD fun _ _ _ h => by cases h) b1
  obtain ⟨b, B⟩ := rchk_under B (L := w.lg i) (.refl _) w.mem
  rw [← l2, o.code, o.base] at B
  exact ⟨b, (A.begins I hi hr h).1, hi, ite_eq_left rfl, B, fl, st, fun j hj n => by rw [show upt R i .co j = R j from ite_eq_right n]; exact rest j hj n⟩

/-- **The model's thread goes through the others' stacks**, and counts. -/
theorem Amid.front : ∀ (n k : Nat) {s : Stw.S}, Stw.Reach Stw.old 16 true s → Amid L c0 κ D E Q b i s w R → 2 * (c0 + (s.count + 1)) < 2 ^ 64 → (s.th i).pc = .scan k → k + n = 16 →
    ∃ s', Stw.Reach Stw.old 16 true s' ∧ Amid L c0 κ D E Q b i s' w R ∧ (s'.th i).pc = .front ∧ s'.count = s.count + 1 ∧ ∀ j, j ≠ i → (s'.th j).pc = (s.th j).pc
  | n, k, s, r, A, hb, hp, hn => by
    have I := r.inv (.inl rfl)
    have f : s.flag = some i := (I.hold i).1 (by rw [hp]; rfl)
    obtain ⟨s', e, B, h1, h2, h3⟩ := A.all.scan A.hi A.co hp hb
    have r' := r.step i .go (fun _ t => absurd f t.2) e
    have A' : Amid L c0 κ D E Q b i s' w R := ⟨B, A.hi, A.co, A.mid, A.fl, A.st, fun j hj n => by rw [h3 j n]; exact A.rest j hj n⟩
    cases n with
    | zero => rw [ite_eq_left (by omega)] at h1 h2; exact ⟨s', r', A', h1, h2, h3⟩
    | succ n =>
      rw [ite_eq_right (by omega)] at h1 h2
      obtain ⟨s2, a, b, c, d, e⟩ := Amid.front n (k + 1) r' A' (by rw [h2]; exact hb) h1 (by omega)
      exact ⟨s2, a, b, c, d.trans (by rw [h2]), fun j hj => (e j hj).trans (h3 j hj)⟩

variable {C : Rcx} {m0 : A64proof.A} {t ac : UInt64} {N : Nat → UInt8} {PL : Nat → List Ob} {AL : List Ob}

/-- What `coll_mid` says of the end. -/
def Rcx.AtEnd [_root_.A64proof.Gcr.Oth] (C : Rcx) (ac : UInt64) (l : List KEv) (m' : A64proof.A) (l' : List KEv) : Prop := (∃ N2, l' = ⟨clkCall false, N2⟩ :: l) ∧ ∃ L S p M1, Ended C L S p M1 ∧ C.AtRel ac p M1 m'

/-- The two pieces of the handshake and the collection speak of the same code, thread and frame. -/
structure Rcx.Jn (C : Rcx) (T : Tk) (F : Sf) : Prop where
  code : C.code = T.code
  base : C.base = T.base
  P : T.P = Rcx.A C + 4 * 1158
  z : C.z = T.z
  sp : T.sp = UInt64.ofNat C.sp
  rb : T.K0 17 = C.rb
  x18 : T.K0 18 = C.x18
  fP : F.P = Rcx.A C + 4 * 3080
  fz : F.z = C.z
  fsp : F.sp = UInt64.ofNat C.sp
  fu : F.u = 2
  ftb : F.tb = C.tb

/-- **The collection is such a block.**  `m0` and `N`: as if the collector had been called from there with nobody else about; memory is now what that call would have come to, but for what is others' to write. -/
theorem Amid.coll [_root_.A64proof.Gcr.Oth] (A : All L c0 s w R) (I : Stw.Inv 16 true s) (hi : i < 16) (hr : R i = .tk T) (h : (s.th i).pc = .scan 0) (hD : ∀ y, Oth.D y → T.D y)
    (fl : ∀ y, Bw (L.ad (.sh 0)) y → Oth.R y) (st : ∀ y, Bw (L.ad (.st i)) y → Oth.R y) (rest : ∀ j, j < 16 → j ≠ i → AtRest L Oth.D Oth.R j (R j) (s.th j).pc)
    (J : C.Jn T F) (hm : ∀ y, ¬ Oth.D y → w.mem y = write64 (C.sK ac N 16) (C.sa ac 5) 0 y)
    (Q : Stops C m0 t ac N) (HC : C.Als PL AL) (hA : C.G.At C.M0) (hf : C.Fin) (hF : C.Fs0 ac) (h1 : C.EntC) (h2 : C.Code) (h3 : C.FinC) (h4 : C.StpC) (h5 : C.StrC) (h6 : C.RelC)
    (o : C.Oe) (os : ∀ i, i < 31 → i ≠ 5 → ∀ j : Nat, j < 8 → ¬ Oth.D (C.sa ac i + j.toUInt64).toNat) (oF : Ow (C.fa ac) 51) (u : C.Um ac) :
    ∃ b, Amid L c0 κ Oth.D Oth.R (C.AtEnd ac (w.lg i)) b i s w (upt R i .co) := by
  have q := A.is i hi; rw [hr] at q
  refine Amid.begin A I hi hr h hD fl st rest hm fun m' ⟨R1, H, k, x⟩ em => ?_
  rw [← q.2.1.code, ← q.2.1.base, ← J.code, ← J.base]
  refine (coll_mid Q HC hA hf hF h1 h2 h3 h4 h5 h6 o os oF u (R := R1) (x.2.2.2.2.1.trans J.sp) ((k 18 (by decide)).trans J.x18) ((k 17 (by decide)).trans J.rb) ?_).tt
  rw [← em, J.z]
  exact H.next (by rw [J.P])

/-- **And at its end the flag can be given back.** -/
theorem Amid.give [_root_.A64proof.Gcr.Oth] {l : List KEv} {n : Nat} (ok : L.Ok) (A : Amid L c0 κ Oth.D Oth.R (C.AtEnd ac l) b i s w R) (hp : (s.th i).pc = .front) (d : Done Oth.D (C.AtEnd ac l) (w.m i, w.lg i)) (J : C.Jn T F) (k : F.Ok) (f : F.Of L i)
    (hf : C.Fin) (hr : C.rb = 0x10000040) (oF : Ow (C.fa ac) 51) (hc : C.r 0x10000060 = UInt64.ofNat (2 * (c0 + n))) (hn : s.count = n + 1) :
    ∃ L' S p M1 m', Ended C L' S p M1 ∧ C.AtRel ac p M1 m' ∧ (∀ y, ¬ Oth.D y → w.mem y = m'.mem y) ∧ (w.m i).reg = m'.reg ∧
      ∃ n, All L c0 s w (upt R i (.sf { F with K0 := m'.reg } ⟨n, m'.reg 24, m'.reg 25⟩)) := by
  obtain ⟨m', l', g, ⟨-, L1, S, p, M1, he, H⟩, -, e⟩ := d
  have e : w.m i = m'.lay Oth.D g := e
  have em : w.mem = lay Oth.D g m'.mem := congrArg _root_.A64proof.A.mem e
  have rg : (w.m i).reg = m'.reg := by rw [e]; rfl
  refine ⟨L1, S, p, M1, m', he, H, fun y hy => by rw [em]; exact lay_out hy, rg, ?_⟩
  rw [← rg]
  obtain ⟨a1, a2, a3, -, -, -, a7, a8⟩ := H.at_ hf hr
  have q := A.all.is i A.hi; rw [A.co] at q
  let F' : Sf := { F with K0 := (w.m i).reg }
  have k' : F'.Ok := ⟨k.lies, k.svc, k.me, k.ln, k.ap, k.rb0, k.da0⟩
  have f' : F'.Of L i := ⟨f.code, f.base, f.me, f.da, f.tp, f.rb, f.cb, f.lo, f.hi⟩
  have r44 : read64 w.mem (UInt64.ofNat C.sp) = C.tb := by rw [em]; exact (read64_lay (oF 44 (by decide))).trans a7
  have r50 : read64 w.mem 0x10000060 = C.r 0x10000060 + 2 := by rw [em]; exact (read64_lay (oF 50 (by decide))).trans a8
  exact A.all.give (C := F') (a := (w.m i).reg 24) (b := (w.m i).reg 25) A.hi A.co hp k' f' J.fu (fun n => by
    refine ⟨?_, ?_, ?_, fun _ _ => rfl, ⟨rfl, rfl⟩, ?_⟩
    · rw [e]; show m'.pc = UInt64.ofNat (F.P + 4 * 310); rw [a1, J.fP]
    · rw [e]; show (m'.tp, m'.q) = F.z; rw [a2, J.fz]
    · rw [e]; show m'.sp = F.sp; rw [a3, J.fsp]
    · rw [f'.w_st]; exact q.2) (by show read64 w.mem F.sp = F.tb; rw [J.fsp, J.ftb]; exact r44) (by
    show read64 w.mem 0x10000060 = _
    rw [r50, hc, hn, show (2 : UInt64) = UInt64.ofNat 2 from rfl, ← UInt64.ofNat_add]; congr 1)
end
end Gcr
end A64proof
