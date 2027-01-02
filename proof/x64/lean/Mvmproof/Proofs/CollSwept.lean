import Mvmproof.Proofs.CollMoved
import Mvmproof.Proofs.Path

/-!
# A call of the collector is the step the coroutine theorems take

`coll_swept`: from the first root to the return, the machine that comes back is `m0.swept a` for an answer `a` that is as asked (`Lay.Coll`), `m0` the machine at the call.  `Call`: what is so then, and what the code from the
collector's entry to the first root has done.
-/
namespace Mvmproof.Gcp
open Mvmproof
open Mvmproof.Co (Rts PtrC PtrO boxed Live Slot Moved)
variable [Gca]

/-- The word at `c` is a root, and has not changed since the call. -/
def Rcx.Kpt (C : Rcx) (m0 : X) (c : Nat) : Prop := C.D c ∧ ∀ b, c ≤ b → b < c + 8 → C.M0 b = m0.mem b

/-- The word at `c` is no root, but it points to no object, and the collector leaves it alone. -/
def Rcx.Stl (C : Rcx) (H : UInt64 → Prop) (m0 : X) (c : Nat) : Prop := c + 8 < 2 ^ 64 ∧ (¬ PtrC (C.ob H m0.mem) (read64 m0.mem (UInt64.ofNat c)) ∧ ¬ PtrO (C.ob H m0.mem) (read64 m0.mem (UInt64.ofNat c))) ∧
  ∀ b, c ≤ b → b < c + 8 → C.Quiet b ∧ ¬ C.G.H b ∧ C.M0 b = m0.mem b

/-- A frame on the stack of `i` is not the program's, and on no other. -/
theorem frame_on {ι : Type} {Y : _root_.Mvmproof.Lay ι} {i : ι} {a : Nat} (hY : Y.Ok) (h : Y.lo i ≤ a ∧ a + 104 ≤ Y.hi i) (l : Y.hi i < 2 ^ 64) :
    a + 104 ≤ Y.hi i ∧ ∀ c, a ≤ c → c < a + 104 → ¬ Y.O (UInt64.ofNat c) ∧ ∀ j, j ≠ i → ¬ Y.stk j (UInt64.ofNat c) :=
  ⟨h.2, fun c h1 h2 =>
    have s : Y.stk i (UInt64.ofNat c) := by unfold _root_.Mvmproof.Lay.stk; rw [on (by omega)]; omega
    ⟨fun o => o (.inr ⟨i, .inl s⟩), fun _ n t => hY.stk n t s⟩⟩

/-- The kernel's word that says that something is under way that no interrupt may break into: a handler's frame is taken or given back (`setjmpB`, `longjmpB`), or there is a collection, which sets it, and clears it at the end. -/
def Trn (y : Nat) : Prop := 0x10000D28 ≤ y ∧ y < 0x10000D30

/-- It is 0 when the collector returns. -/
theorem Ret.trn [Oth] {C : Rcx} {p y : Nat} {M1 N : Nat → UInt8} {m : X} (T : Ret C p M1 N m) (hf : C.Fin) (ho : C.Ok) (hb : bareM = true) (f : Trn y) : m.mem y = 0 := by
  have w := hf.kw 2 (nW_4 (by decide))
  have v := (T.mm.v 2 (nW_4 (by decide))).trans (Vz_b hb)
  rw [Rcx.wd2b hb] at w v
  have k := Kw.at w.1 w.2 (show Bw 0x10000D28 y from f)
  rw [T.off hf ho (ho.kp _ k).2.2.2.2 (kw_fr hf ho k)]
  exact zero_byte (a := 0x10000D28) v (by decide) f.1 f.2

/-- Stack `i` has called the collector at `m0`, and that is about to look at the first root. -/
structure Call {ι : Type} (C : Rcx) (Y : _root_.Mvmproof.Lay ι) (i : ι) (H Ch : UInt64 → Prop) (m0 : X) : Prop where
  ok : Y.Ok
  h : ∀ y : UInt64, C.G.H y.toNat → H y
  /-- objects live in the program's bytes; so are the fixed roots and the space's bounds -/
  ho : ∀ y, H y → Y.O y
  lo : ∀ b ∈ Rts ++ [268435520, 268435536], ∀ k : Nat, k < 8 → Y.O (b + k.toUInt64)
  /-- the return address and 12 registers have been pushed -/
  sp : m0.reg 4 = C.bp + 104
  fr : C.bp.toNat + 104 ≤ Y.hi i ∧ ∀ c, C.bp.toNat ≤ c → c < C.bp.toNat + 104 → ¬ Y.O (UInt64.ofNat c) ∧ ∀ j, j ≠ i → ¬ Y.stk j (UInt64.ofNat c)
  reg : ∀ q ∈ frR, read64 C.M0 (C.fp q.2) = m0.reg q.1
  ret : read64 C.M0 (C.fp 12) = UInt64.ofNat (m0.rip + 5) ∧ m0.rip + 5 < 2 ^ 64
  sg : Sgs m0 = C.z
  /-- the other registers point to no object -/
  np : ∀ p, p = 4 ∨ p = 12 ∨ p = 14 ∨ p = 15 → ¬ PtrC (C.ob H m0.mem) (m0.reg p) ∧ ¬ PtrO (C.ob H m0.mem) (m0.reg p)
  /-- nor do code addresses; no object is on a stack -/
  ra : ∀ w, Y.ra w ∨ w = UInt64.ofNat (m0.rip + 5) → ¬ PtrC (C.ob H m0.mem) w ∧ ¬ PtrO (C.ob H m0.mem) w
  st : ∀ j w, Y.stk j w → ¬ H w
  /-- what the pushes and the entry code have not changed -/
  hm : ∀ a, a < 2 ^ 64 → C.G.H a → C.M0 a = m0.mem a
  own : ∀ c, c % 8 = 0 → C.bp.toNat + 104 ≤ c → c < Y.hi i → C.Kpt m0 c ∨ C.Stl H m0 c
  par : ∀ j, j ≠ i → ∀ s, Y.par j m0.mem = some s → ∀ c, c % 8 = 0 → s ≤ c → c < Y.hi j → C.Kpt m0 c ∨ C.Stl H m0 c
  /-- the words above the others' outermost frames, if they are as they should be, it leaves alone -/
  tw : ∀ j, j ≠ i → ∀ q, Y.tw j q → Y.ra (read64 m0.mem q) → C.Stl H m0 q.toNat
  rts : ∀ b ∈ Rts, C.Kpt m0 b.toNat ∧ (b.toNat + 8 ≤ C.bp.toNat ∨ C.bp.toNat + 104 ≤ b.toNat)
  win : ∀ y : UInt64, (Y.win i y ∨ ∃ j, Y.hk j y) → ¬ H y ∧ ((C.Quiet y.toNat ∧ C.M0 y.toNat = m0.mem y.toNat) ∨ (bareM = true ∧ Trn y.toNat ∧ m0.mem y.toNat = 0))
  rest : ∀ y : UInt64, Y.O y → (∀ k, ¬ CcW (Y.fs k) y) → ¬ H y → ¬ Ch y → (C.Quiet y.toNat ∧ C.M0 y.toNat = m0.mem y.toNat) ∨ (bareM = false ∧ Flag y.toNat ∧ m0.mem y.toNat = 0)
  /-- the bitmaps and the words that say where they are are the program's -/
  bo : ∀ y : UInt64, C.G.In y.toNat → Y.O y
  co : ∀ b ∈ cfgWords, ∀ k : Nat, k < 8 → Y.O (b + k.toUInt64)
  bm : ∀ y, C.G.In y → C.M0 y = m0.mem y
  /-- the marks are right, and are those of objects in the space being left or in the lock arena -/
  mks : Obs C.G.toBm (Mo C.G.toBm m0.mem) m0.mem
  src : ∀ x k, Mo C.G.toBm m0.mem x k → C.G.F x
  hd : ∀ x k, Mo C.G.toBm m0.mem x k → Hd C.G.toBm k (read64 m0.mem (UInt64.ofNat x))
  big : 65536 ≤ C.G.hi - C.G.lo ∧ C.G.te < 2 ^ 61

section
variable [o : Oth] {ι : Type} {C : Rcx} {Y : _root_.Mvmproof.Lay ι} {i : ι} {H Ch : UInt64 → Prop} {m0 m : X} {M1 N : Nat → UInt8} {p : Nat} {L : List Ob} {S : Nat → Prop}

/-- The word at `a` has the bytes its value says. -/
theorem word_byte {M M' : Nat → UInt8} {a x : Nat} (ha : a + 8 ≤ 2 ^ 64) (h1 : a ≤ x) (h2 : x < a + 8) : M x = write64 M' (UInt64.ofNat a) (read64 M (UInt64.ofNat a)) x := by
  have e : (UInt64.ofNat a).toNat = a := on (by omega)
  rw [write64_in M' M (by rw [e]; exact ha) (by rw [e]; exact h1) (by rw [e]; exact h2), write64_same]

/-- A root's word is what the collection made of it. -/
theorem Ended.kpt (he : Ended C L S p M1) (T : Ret C p M1 N m) (hf : C.Fin) (ho : C.Ok) {c : Nat} (h : C.Kpt m0 c) (h2 : c + 8 ≤ C.bp.toNat ∨ C.bp.toNat + 104 ≤ c) :
    read64 m.mem (UInt64.ofNat c) = mvL C.G C.M0 L (read64 m0.mem (UInt64.ofNat c)) := by
  rw [T.root hf ho h.1 h2, (he.rt c h.1).mv he.inv, rd_agree (Nat.le_of_lt (ho.rt c h.1).2.1) h.2]

/-- What the collector does not touch. -/
theorem Ended.quiet (he : Ended C L S p M1) (T : Ret C p M1 N m) (hf : C.Fin) (ho : C.Ok) {y : Nat} (q : C.Quiet y) (nh : ¬ C.G.H y) (hy : y < 2 ^ 64) : m.mem y = C.M0 y := by
  have fr : y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y := by
    by_cases c : C.bp.toNat ≤ y ∧ y < C.bp.toNat + 104
    · exact absurd (by omega) (q.d _ (hf.fr ((y - C.bp.toNat) / 8) (by omega)))
    · omega
  rw [T.off hf ho q.st fr, T.mm.fr _ hy ?_, he.rest _ hy nh q.bm q.w q.d]
  rintro (z | ⟨j, hj, z⟩)
  · exact (hf.qz ho z).elim q.bm nh
  · exact q.wd j hj z

/-- A stack that has been scanned. -/
theorem Ended.range (he : Ended C L S p M1) (T : Ret C p M1 N m) (hf : C.Fin) (ho : C.Ok) (hH : ∀ y : UInt64, C.G.H y.toNat → H y) (hb : ∀ y, C.G.In y → C.M0 y = m0.mem y) {s hi : Nat} (hs : s % 8 = 0) (hh : hi % 8 = 0)
    (K : ∀ c, c % 8 = 0 → s ≤ c → c < hi → (C.Kpt m0 c ∨ C.Stl H m0 c) ∧ (c + 8 ≤ C.bp.toNat ∨ C.bp.toNat + 104 ≤ c)) (N' : Nat → UInt8) {x : Nat} (h1 : s ≤ x) (h2 : x < hi) :
    m.mem x = mvMem (mvL C.G C.M0 L) s hi m0.mem N' x := by
  obtain ⟨k | ⟨l, np, k⟩, k2⟩ := K (x / 8 * 8) (by omega) (by omega) (by omega)
  · have l := (ho.rt _ k.1).2.1
    unfold mvMem
    rw [ite_eq_left ⟨h1, h2⟩, ← he.kpt T hf ho k k2]
    exact word_byte (by omega) (by omega) (by omega)
  · obtain ⟨q1, q2, q3⟩ := k x (by omega) (by omega)
    unfold mvMem
    rw [ite_eq_left ⟨h1, h2⟩, mvL_non fun o _ => not_isp ho hH hb np.1 np.2 _ _]
    exact ((he.quiet T hf ho q1 q2 (by omega)).trans q3).trans (word_byte (by omega) (by omega) (by omega))

/-- Every register but RSP, R12, R14 and R15 has its word in the frame. -/
theorem frx (v : Nat) (h : v < 15) (h' : ¬ (v = 4 ∨ v = 12 ∨ v = 14 ∨ 15 ≤ v)) : ∃ k, k < 13 ∧ (v, k) ∈ frR := by
  obtain ⟨⟨v', k⟩, h1, h2, rfl⟩ := (by decide : ∀ v, v < 15 → ¬ (v = 4 ∨ v = 12 ∨ v = 14 ∨ 15 ≤ v) → ∃ q ∈ frR, q.2 < 13 ∧ q.1 = v) v h h'
  exact ⟨k, h2, h1⟩

/-- RSP at the call. -/
theorem Call.rsp (K : Call C Y i H Ch m0) (hf : C.Fin) (ho : C.Ok) : (m0.reg 4).toNat = C.bp.toNat + 104 ∧ C.bp.toNat % 8 = 0 := by
  have b := ho.rt _ (hf.fr 12 (by decide))
  exact ⟨by rw [K.sp, UInt64.toNat_add]; show (_ + 104) % 2 ^ 64 = _; omega, by omega⟩

/-- What the program knows at the call, for `Moved`. -/
theorem Call.bef (K : Call C Y i H Ch m0) (hf : C.Fin) (ho : C.Ok) {r : Roots} {M : Nat → UInt8} {b : Bases} (hE : EvOk Y.O (Y.stk i) (Y.fs i) (Y.V i) (.gc r M b) (.gc m0)) : Bef C Y H Ch r M := by
  have ⟨e1, e2, _, _, e5, _⟩ := hE
  have sp' := (K.rsp hf ho).1
  have bme : ∀ y, C.G.In y → m0.mem y = M y := fun y hy => by
    have e := on (ho.ok.bm.in64 hy)
    have := e2 (UInt64.ofNat y) (K.bo _ (by rw [e]; exact hy)); rwa [e] at this
  have mke : ∀ k y, C.ob H M k y → C.ob H m0.mem k y := mkO.more fun _ _ _ h => h.same ho.ok.bm bme
  exact {
    h := K.h
    hm := fun a h1 h2 => by
      have e := K.ho (UInt64.ofNat a) (K.h _ (by rw [on h1]; exact h2))
      have := e2 _ e; rw [on h1] at this
      rw [K.hm a h1 h2, this]
    reg := fun v w h => by
      obtain ⟨lt, h⟩ := e1 v w h
      by_cases q : v = 4 ∨ v = 12 ∨ v = 14 ∨ v = 15
      · exact .inr (h ▸ ⟨fun p => (K.np v q).1 (p.mono mke), fun p => (K.np v q).2 (p.mono mke)⟩)
      · obtain ⟨k, k1, k2⟩ := frx v (by omega) (by omega)
        exact .inl ⟨_, hf.fr k k1, (K.reg _ k2).trans h⟩
    stk := fun w h => by
      obtain ⟨a, a1, a2, ⟨-, a3⟩, a4⟩ := e5 w h
      have := toNat_lt64 a
      have e : (a + 7).toNat = a.toNat + 7 := by rw [UInt64.toNat_add]; show (_ + 7) % 2 ^ 64 = _; omega
      rcases K.own a.toNat a1 (by omega) (by omega) with k | ⟨-, k, -⟩
      · refine .inl ⟨_, k.1, ?_⟩
        rw [rd_agree (by omega) k.2, UInt64.ofNat_toNat, a4]
      · rw [UInt64.ofNat_toNat, a4] at k
        exact .inr ⟨fun p => k.1 (p.mono mke), fun p => k.2 (p.mono mke)⟩
    ho := K.ho
    lo := K.lo
    rts := fun b hb => by
      obtain ⟨k, k'⟩ := K.rts b hb
      have := (ho.rt _ k.1).2.1
      refine ⟨k.1, k', ?_⟩
      have e := rd_agree (Nat.le_of_lt this) k.2
      rw [UInt64.ofNat_toNat] at e
      rw [e, readZ_8]
      exact read64_agree fun j hj => e2 _ (K.lo b (List.mem_append_left _ hb) j hj)
    bo := K.bo
    co := K.co
    bm := fun y hy => (K.bm y hy).trans (bme y hy)
    mks := (K.mks.keep ho.ok.bm (fun b hb => (read64_agree fun k hk => (e2 _ (K.co b hb k hk)))|>.symm) fun y hy => (bme y hy).symm).self
    src := fun x k h => K.src x k (h.same ho.ok.bm bme)
    hd := fun x k h => by
      have h' := h.same ho.ok.bm bme
      have s := K.src x k h'
      have o := ho.ok.cov x s.h; have := ho.ok.al; have := ho.ok.lim; have := h.1.1
      have e : read64 m0.mem (UInt64.ofNat x) = read64 M (UInt64.ofNat x) := by
        unfold Geo.F at s
        refine rd_agree (by omega) fun b h1 h2 => ?_
        have hb : C.G.H b := by unfold Geo.H; omega
        have t := on (a := b) (by omega)
        have := e2 (UInt64.ofNat b) (K.ho _ (K.h _ (by rw [t]; exact hb))); rwa [t] at this
      rw [← e]; exact K.hd x k h'
    rest := fun y h1 h2 h3 h4 => by
      exact (K.rest y h1 h2 h3 h4).imp (fun ⟨q, e⟩ => ⟨q, e.trans (e2 y h1)⟩) fun ⟨hb, f, z⟩ => ⟨hb, f, (e2 y h1).symm.trans z⟩
    big := K.big }

open Classical in
/-- What the machine `m` is at the return, as an answer: every byte that is not what it was at the call. -/
noncomputable def ansG (C : Rcx) (Y : _root_.Mvmproof.Lay ι) (i : ι) (L : List Ob) (m0 m : X) : Ans where
  ret := 0
  oth x := if m.mem x = m0.mem x then none else some (m.mem x)
  reg := m.reg
  mv := mvL C.G C.M0 L
  top := Y.hi i

omit [Gca] in
theorem ansG_oput : (ansG C Y i L m0 m).oput m0.mem = m.mem := by
  funext x; unfold Ans.oput ansG; dsimp only; split <;> simp_all

omit [Gca] in
theorem F_same (ho : C.G.Ok) {x t : Nat} (h : C.G.F x) (hx : x % 16 = 0) (ht : t < 16) : C.G.F (x + t) := by
  have := ho.al; unfold Geo.F at h ⊢; omega

/-- **The collection is as asked, and the machine is what it says.** -/
theorem swept_ok (lt : p < C.lim) (ho : C.Ok) (hf : C.Fin) (hA : C.G.At C.M0) (hstk : C.G.Stk C.M0 C.sp 15) (K : Call C Y i H Ch m0) (he : Ended C L S p M1) (T : Ret C p M1 N m)
    (hcol : ∀ r M b a, EvOk Y.O (Y.stk i) (Y.fs i) (Y.V i) (.gc r M b) (.gc m0) → Moved Y H (C.ob H) Ch r M a C.tn → Aft C Y.O M a → Y.col i (.gc r M b) a) :
    Y.Coll i m0 (ansG C Y i L m0 m) ∧ m = m0.swept (ansG C Y i L m0 m) m := by
  obtain ⟨sp', b8⟩ := K.rsp hf ho
  have non : ∀ w, ¬ PtrC (C.ob H m0.mem) w ∧ ¬ PtrO (C.ob H m0.mem) w → mvL C.G C.M0 L w = w := fun w h => mvL_non fun o _ => not_isp ho K.h K.bm h.1 h.2 _ _
  have rg : ∀ q, q < 13 → read64 M1 (C.fp q) = mvL C.G C.M0 L (read64 C.M0 (C.fp q)) := fun q hq => (he.rt _ (hf.fr q hq)).mv he.inv
  have sg := T.sg.trans K.sg.symm
  unfold Sgs at sg; injection sg with g1 sg; injection sg with g2 sg; injection sg with g3 g4
  refine ⟨⟨fun _ => rfl, rfl, fun j w h => ?_, fun w h => non w (K.ra w (.inl h)), fun x hx y hy => ?_, fun j hj s h x h1 h2 => ?_, fun j hj q hq h => ?_, fun r M b hE => ?_⟩, ?_⟩
  · refine mvL_non fun o _ q => K.st j w h (K.h w ?_)
    have e := q.nat
    have t : tg o.k < 16 := by cases o.k <;> decide
    rw [e.1]; exact (F_same ho.ok q.src e.2 t).h
  · have ne : m.mem x ≠ m0.mem x := fun e => hx (ite_eq_left e)
    have no : ¬ (Y.win i y ∨ ∃ j, Y.hk j y) := fun h => by
      obtain ⟨h1, ⟨h2, h3⟩ | ⟨hb, f, z⟩⟩ := K.win y h <;> subst hy
      · exact ne ((he.quiet T hf ho h2 (fun q => h1 (K.h y q)) (toNat_lt64 _)).trans h3)
      · exact ne ((T.trn hf ho hb f).trans z.symm)
    exact ⟨fun h => no (.inl h), fun j h => no (.inr ⟨j, h⟩)⟩
  · have al := K.ok.pal h
    rw [ansG_oput]
    refine he.range T hf ho K.h K.bm al.1 (K.ok.al j) (fun c c1 c2 c3 => ⟨K.par j hj s h c c1 c2 c3, ?_⟩) _ h1 h2
    have l : c + 8 < 2 ^ 64 := (K.par j hj s h c c1 c2 c3).elim (fun q => (ho.rt _ q.1).2.1) (·.1)
    by_cases q : C.bp.toNat ≤ c ∧ c < C.bp.toNat + 104
    · have := K.fr.1
      exact absurd (show Y.stk j (UInt64.ofNat c) from by unfold _root_.Mvmproof.Lay.stk; rw [on (by omega)]; omega) ((K.fr.2 c q.1 q.2).2 j hj)
    · omega
  · obtain ⟨l, -, k⟩ := K.tw j hj q hq h
    rw [ansG_oput, rd_congr (M' := m0.mem) (Nat.le_of_lt l) fun x h1 h2 => ?_]
    · exact h
    · obtain ⟨q1, q2, q3⟩ := k x h1 h2
      exact (he.quiet T hf ho q1 q2 (by omega)).trans q3
  · suffices t : Tells C Y.O L M m (ansG C Y i L m0 m) from
      hcol r M b _ hE (moved_ok lt ho hf hA hstk (K.bef hf ho hE) he T t) (aft_ok lt ho hf hA hstk (K.bef hf ho hE) he T t)
    refine ⟨rfl, rfl, rfl, fun y hy _ _ => ?_⟩
    have e : m0.mem y.toNat = M y.toNat := hE.2.1 y hy
    unfold Ans.oput ansG; dsimp only; split
    · rename_i q; exact e.symm.trans q.symm
    · rfl
  · have rip : m.rip = m0.rip + 5 := by
      rw [T.rip, rg 12 (by decide), K.ret.1, non _ (K.ra _ (.inr rfl)), on K.ret.2]
    have reg : m.reg = (m0.swept (ansG C Y i L m0 m) m).reg := by
      funext q
      show _ = if q = 4 ∨ 15 ≤ q then m0.reg q else if q = 12 ∨ q = 14 then m.reg q else mvL C.G C.M0 L (m0.reg q)
      by_cases h : q = 4 ∨ 15 ≤ q
      · rw [ite_eq_left h]
        rcases h with rfl | h
        · exact T.rsp.trans K.sp.symm
        · have : m.reg (q - 15 + 15) = m0.reg (q - 15 + 15) := congrFun g4 (q - 15); rwa [Nat.sub_add_cancel h] at this
      · rw [ite_eq_right h]
        by_cases h' : q = 12 ∨ q = 14
        · rw [ite_eq_left h']
        · rw [ite_eq_right h']
          obtain ⟨k, k1, k2⟩ := frx q (by omega) (by omega)
          rw [T.reg _ k2, rg k k1, K.reg _ k2]
    have mem : m.mem = (m0.swept (ansG C Y i L m0 m) m).mem := by
      funext x
      show _ = mvMem (mvL C.G C.M0 L) (m0.reg 4).toNat (Y.hi i) m0.mem ((ansG C Y i L m0 m).oput m0.mem) x
      by_cases h : (m0.reg 4).toNat ≤ x ∧ x < Y.hi i
      · exact he.range T hf ho K.h K.bm (by omega) (K.ok.al i) (fun c c1 c2 c3 => ⟨K.own c c1 (by omega) c3, .inr (by omega)⟩) _ h.1 h.2
      · rw [ansG_oput]; unfold mvMem; rw [ite_eq_right h]
    show m = { m with rip := m0.rip + 5, reg := (m0.swept (ansG C Y i L m0 m) m).reg, mem := (m0.swept (ansG C Y i L m0 m) m).mem, fs := m0.fs, gs := m0.gs }
    rw [← rip, ← reg, ← mem, ← g1, ← g2]

/-- **From the first root to the return, the collector takes the step that the coroutine theorems count on**, or what is copied does not fit; then the hosted collector ends the process, and of the kernel's, which does not ask, nothing is said. -/
theorem coll_swept (hn : bareM = false → o = .none) (fr : ∀ y, C.bp.toNat ≤ y → y < C.bp.toNat + 104 → Oth.Free y) {R : Nat → UInt64} {s0 : UInt64} (hC : C.All s0) (hf : C.Fin) (hc : C.Code) (hc' : C.CodeS) (hx : Cpx C.code C.base C.A C.G C.sp 15 C.M0 R) (h13 : R 13 = UInt64.ofNat C.G.ts)
    (h5 : R 5 = C.bp) (H0 : Pt (C.A - 8250) C.sp 15 C.z 0 C.M0 R [] m) (hstk : C.G.Stk C.M0 C.sp 15) (K : Call C Y i H Ch m0)
    (hcol : ∀ r M b a, EvOk Y.O (Y.stk i) (Y.fs i) (Y.V i) (.gc r M b) (.gc m0) → Moved Y H (C.ob H) Ch r M a C.tn → Aft C Y.O M a → Y.col i (.gc r M b) a) :
    Reaches C.code C.base (fun m' => (∃ a, Y.Coll i m0 a ∧ m' = m0.swept a m') ∨ C.Over ∧ (bareM = false → Spent C.code C.base m')) m :=
  (coll_ok hn fr hC hf hc hc' hx h13 h5 H0).mono fun _ h => h.elim (fun ⟨_, _, p, _, _, E, T⟩ => if lt : p < C.lim then .inl ⟨_, swept_ok lt hC.ok hf hC.at_ hstk K E T hcol⟩ else
    .inr ⟨⟨_, p, E.inv.cps, by omega⟩, fun hb => absurd (T.lt hb) lt⟩) fun h => .inr ⟨h.2.1, fun _ => h.2.2⟩
end
end Mvmproof.Gcp
