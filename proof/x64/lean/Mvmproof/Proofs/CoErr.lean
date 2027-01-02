import Mvmproof.Proofs.CoRunP
import Mvmproof.Proofs.CoFault
import Mvmproof.Proofs.CoHeap

/-!
# A `handler-case` that catches

What `%co-run` and `%contained` do when what they ran ends in a longjmp to their handler: the list of handlers put back, `%take-pending-fault`, the condition read, `*catch-active*` cleared.
The two bodies have the same three stretches (`CatchF`), and `catch_run` is the proof for both.
-/
namespace Mvmproof.Co.Entry
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Progv Mvmproof.Co.Catch
variable {ι : Type} [DecidableEq ι] {S : Sys ι}

/-- The allocation pointer moved up. -/
theorem _root_.Mvmproof.Co.Sys.Runs1.up {j : ι} {M0 M : Nat → UInt8} {va vl n : UInt64} (R : S.Runs1 j M0 M va vl) (lt : va.toNat < vl.toNat) (hn : n.toNat ≤ 4096 ∧ n.toNat % 16 = 0) : S.Runs1 j M0 M (va + n) vl := by
  obtain ⟨-, f, s, hf, hs, r1, r2, r3⟩ := (R.all.1 j j fun _ => ⟨0, fun _ => none, fun _ => none, fun _ => 0, 0, 0, _root_.id, 0⟩).reg
  have rr := R.all.2.reg
  rw [hf.eq, hs.eq] at rr
  have e : (va + n).toNat = va.toNat + n.toNat := nt_add (by omega)
  refine ⟨⟨fun k i κ => { R.all.1 k i κ with reg := ?_ }, { R.all.2 with lo := by have := R.all.2.lo; omega, al := by have := R.all.2.al; omega, mks := fun g => (R.all.2.mks g).up (by omega) }⟩, R.cur, R.oth, R.bd⟩
  obtain ⟨a, f', s', hf', hs', -, -, -⟩ := (R.all.1 k i κ).reg
  have ef : f' = f := hf'.eq.symm.trans hf.eq
  have es : s' = s := hs'.eq.symm.trans hs.eq
  exact ⟨a, f', s', hf', hs', by rw [ef]; omega, by rw [ef, es]; omega, by rw [ef, es]; omega⟩

/-- `*handler-bind-stack*` and `*co-fns*` among the bound specials. -/
theorem solo_kb : Solo bound kb 43 := (by decide +kernel : 43 < bound.length ∧ ∀ j, j < bound.length → (bound.reverse[j]? = some kb ↔ j = 43))
theorem bound_kf : cnt kf bound = 0 := by decide +kernel
theorem bound_n : bound.length < 100 := by decide +kernel
theorem bound_in : ∀ a ∈ bound, a ∈ keys := fun a ha => by
  unfold bound at ha
  rw [k_unbinds, List.mem_reverse] at ha
  obtain ⟨r, h1, rfl⟩ := List.mem_map.mp ha
  exact k_binds r h1

/-- What the protocol says of a running coroutine is what the code that allocates and binds asks. -/
theorem hb_of (hS : S.Ok) {j : ι} {c : Bc} {κ : Nat → Ans} {M0 M : Nat → UInt8} {va vl : UInt64} (md : (S.gp j).md = 2) (R : S.Runs1 j M0 M va vl) (b : Bs S j c κ M) (st : Bind.Stk keys c M bound)
    (dis : ∀ y, S.Hp y → ¬ Zb keys c y) (nb : ∀ y, Zb keys c y → ¬ S.Bb y) (vb : ∀ y, Zb keys c y → ¬ S.Hb y) : Hb (S.Y.env j κ) S.gc (S.W j) S.G (S.gp j) c S.h0 S.h1 S.e.d bound (S.Y.fs j) M va vl := by
  obtain ⟨-, f, s, hf, hs, r1, r2, r3⟩ := (R.all.1 j j κ).reg
  have rr := R.all.2.reg
  rw [hf.eq, hs.eq] at rr
  exact
    { cx := b.cx md R
      st := st
      rm := ⟨R.all.2.lo, R.all.2.hi, R.all.2.al, by omega, by omega, fun y h1 h2 => hS.VW (hS.hp ⟨h1, h2⟩), ⟨hS.bm.1, fun y hy => hS.VW (.inl (hS.bb hy).1), fun y h1 h2 => by
        obtain ⟨p1, p2, p3⟩ := hS.hbm y (hS.new ⟨h1, h2⟩)
        exact ⟨p1, p2, p3, fun q => (hS.bb q).2.2.1 (hS.new ⟨h1, h2⟩)⟩⟩, R.all.2.mks, fun a ha i hi => by
        obtain ⟨-, h1, h2⟩ := hS.cfg a ha i hi
        exact ⟨h1 j, fun h => h.1.elim h2 fun ⟨k, h⟩ => h1 k h⟩⟩
      dis := fun y h1 h2 => dis y ⟨h1, h2⟩
      nb := nb
      vb := fun g y h q => vb y h (hS.cgh (R.all.2.cg g) y q)
      fc := fun g y q => (hS.hb (hS.cgh (R.all.2.cg g) y q)).2.1 j
      len := bound_n
      al := bound_in }

/-- The binding stack's bytes and new objects', of which the first are no objects'. -/
structure Zhk (S : Sys ι) (j : ι) (c : Bc) : Prop extends Zok1 S j (Zh c S.h0 S.h1) where
  vb : ∀ y, Zb keys c y → ¬ S.Hb y
theorem Zhk.zz {j : ι} {c : Bc} (h : Zhk S j c) : Zok S j (Zb keys c) := ⟨⟨⟨fun y q => h.V y (.inl q), fun a ha i hi q => h.off a ha i hi (.inl q), fun k hk y q z => h.bz k hk y q (.inl z)⟩, fun y q => h.nb y (.inl q)⟩, fun y q q' => absurd q' (h.vb y q)⟩

/-- New objects are none of the words the computations know each other by, nor among the bytes a binding writes, nor at the two pages the code takes for something else. -/
structure HpOk (S : Sys ι) (j : ι) (c : Bc) : Prop where
  zh : Zhk S j c
  dis : ∀ y, S.Hp y → ¬ Zb keys c y
  nb : ∀ y, S.Hp y → y ≠ 0xDEAD0000 ∧ y ≠ 0xDEAD1000
theorem HpOk.zz {j : ι} {c : Bc} (h : HpOk S j c) : Zok S j (Zb keys c) := h.zh.zz

/-- The words of a binding stack that hold no value: its pointer and depth, the entries' keys, the counters, the cache, the keys looked for in vain. -/
def Zs (c : Bc) (y : UInt64) : Prop := Rg (c.f0.toNat + 268438608) 16 y ∨ (∃ i, i < 100 ∧ Rg (c.ex.toNat / 2 + 16 * i) 8 y) ∨ (∃ k ∈ keys, y = c.fa k) ∨ Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y ∨
  Rg (c.f0.toNat + 268438656) 512 y

/-- What makes `HpOk` so in every epoch: the bytes a binding writes are among `V0`, and none of a switch's nor of the collector's bitmaps.  And what the collector leaves alone of the binding stack: all but the values, and the word of its size. -/
structure BcOk (S : Sys ι) (j : ι) (c : Bc) : Prop where
  V : ∀ y, Zb keys c y → S.V0 y
  off : ∀ a, SwW0 S a → In8 (fun y => ¬ Zb keys c y) a
  nc : ∀ y, Zs c y → S.V0 y ∧ ¬ S.Ch y
  cap : Fix S.Hb S.Ch (UInt64.ofNat (c.ex.toNat / 2 - 8)) 8
  nb : ∀ y, Zb keys c y → ¬ S.Bb y
  /-- the words that say how deep the others' are, are none of its; and what the collector goes by of its own is right -/
  bz : ∀ k, k ≠ j → ∀ y, S.Bz k y → ¬ Zb keys c y
  bd : BdOk S j c
theorem BcOk.hp {j : ι} {c : Bc} (h : BcOk S j c) (hS : S.Ok) : HpOk S j c := by
  have nz : ∀ y, S.Hb y → ¬ Zb keys c y := fun y q z => (hS.hb q).2.2.1 (h.V y z)
  refine ⟨⟨⟨⟨fun y q => q.elim (fun q => .inl (h.V y q)) fun q => hS.hp q, fun a ha i hi q => ?_, fun k hk y q z => z.elim (h.bz k hk y q) fun z => hS.bzh q (hS.new z)⟩, fun y q => q.elim (h.nb y) fun q q' => (hS.bb q').2.2.1 (hS.new q)⟩, fun y q q' => nz y q' q⟩, fun y q => nz y (hS.new q), fun y q => (hS.hb (hS.new q)).2.2.2.2⟩
  rcases ha.w0 with rfl | k
  · have := hS.old (Sys.Vo.c2 (S := S) hi)
    exact q.elim (nz _ this.1) this.2
  · exact q.elim (h.off a k i hi) fun q => (hS.hb (hS.new q)).2.2.1 (k.v hS i hi)

end Mvmproof.Co.Entry
namespace Mvmproof.Co.Catch
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Entry Mvmproof.Co.Progv

/-- `Fr` for any set of slots, `kn`. -/
structure FrK (A : Act) (K : Nat → Bool) (kn : Nat → Bool) (m : Nat) (sg : Nat → UInt64) (va vl : UInt64) : Prop where
  st : A.stack = (List.range m).map fun i => some (sg (300 + i))
  sl : ∀ i, kn i = true → A.slot i = some (sg i)
  r17 : K 17 = false ∧ A.s.reg 17 = va
  r18 : K 18 = false ∧ A.s.reg 18 = vl
  r19 : K 19 = false ∧ A.s.reg 19 = nilWord
def syK (n : Nat) (l : List (Nat × T)) (kn : Nat → Bool) (m : Nat) : Sy where
  r := (syAt ⟨0, []⟩ l 0).r
  sl := (List.range n).map fun i => if kn i then some (.x (100 + i)) else none
  st := (List.range m).map fun i => some (.x (400 + i))
  cc := none
  na := none
  m := .mem 0

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {c : Bc} {P : Prog} {A : Act} {K : Nat → Bool} {F : Fn} {f z m : Nat} {kn : Nat → Bool} {sg : Nat → UInt64} {va vl : UInt64} {Λ : Amb}

theorem FrK.rep (h : FrK A K kn m sg va vl) (hX : ∀ i, Λ.X (100 + i) = sg i) {l : List (Nat × T)} (hl : ∀ p ∈ l, K p.1 = false ∧ A.s.reg p.1 = p.2.w (rv Λ A)) :
    Rep1 (rv Λ A) A F.n (syK F.n l kn m) A K :=
  have r0 : Rep1 (rv Λ A) { A with stack := [] } 0 (syAt ⟨0, []⟩ l 0) { A with stack := [] } K :=
    Rep1.mid (F := ⟨0, []⟩) rfl hl ⟨⟨h.r17.1, rfl⟩, ⟨h.r18.1, rfl⟩, h.r19⟩ (fun i hi => absurd hi (Nat.not_lt_zero _)) fun _ _ => rfl
  { r := r0.r
    len := by simp [syK]
    sl := fun i e hv => by
      have h1 := (range_get (n := F.n) (f := fun i => if kn i then some (T.x (100 + i)) else none) hv).2
      split at h1
      · cases h1
        rw [h.sl i ‹_›]; show _ = some ((rv Λ A).x (100 + i)).1; rw [rv_slot hX]
      · cases h1
    st := by
      rw [h.st]
      refine symSt_range (f := fun i => T.x (400 + i)) (g := fun i => sg (300 + i)) (fun i => ?_) _
      show ((rv Λ A).x (400 + i)).1 = _
      rw [show 400 + i = 100 + (300 + i) by omega, rv_slot hX]
    cc := fun _ _ _ h => by cases h
    na := fun e h => by cases h
    m := fun _ _ => rfl
    up := rfl
    hd := rfl
    hd0 := rfl
    w := rfl
    sb := rfl }

/-- A stretch of `f`. -/
theorem seg_K (hF : P.fn f = some F) {sum : Nat → Option Summ} (SU : ∀ g S, sum g = some S → SumOk E P gc Λ g S)
    (CO : ∀ y, CcW A.sb.fs y → E.O y) {s0 : Sy} (h : Rep1 (rv Λ A) A F.n s0 A K) (h17 : A.s.reg 17 = va) (h18 : A.s.reg 18 = vl) {fuel pc : Nat} {or : List Bool} {t : Run}
    (hs : Sy.run [] sum F fuel pc s0 or = t) (h6 : t.2.2.2 ≤ z) (h7 : gr t.2.1.r 17 = some (.x 17)) (h8 : gr t.2.1.r 18 = some (.x 18)) (h9 : gr t.2.1.r 19 = some (.k nilWord))
    (hc : ∀ c ∈ t.2.2.1, c.holds (rv Λ A) E gc A.sb.fs)
    {k' : Nat → Bool} {m' : Nat} {sg' : Nat → UInt64} (hsl : ∀ i, k' i = true → ∃ e, gr t.2.1.sl i = some e ∧ e.w (rv Λ A) = sg' i) (hst : ∃ es : List T, t.2.1.st = es.map some ∧ es.map (·.w (rv Λ A)) = (List.range m').map fun i => sg' (300 + i)) :
    ∃ A' K', FrK A' K' k' m' sg' va vl ∧ Entry.Same A A' ∧ Fits F.n m' z ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = t.2.1.m.mm (rv Λ A) y.toNat) ∧
      (∀ R, Runs E P gc f t.1 z A' K' R → Runs E P gc f pc z A K R) ∧ (∀ v e, gr t.2.1.r v = some e → K' v = false ∧ A'.s.reg v = e.w (rv Λ A)) ∧
      ∀ e, t.2.1.na = some e → readZ A'.s.mem (A.sb.fs + nargsA) 4 = e.w (rv Λ A) := by
  obtain ⟨A', K', R', fi, r⟩ := seg_goes (z := z) (gc := gc) (E := E) hF SU (Λv.ok (Λ := Λ) (b := A.sb) (x := A.s.reg) (m := A.s.mem)) CO h hs h6 hc
  have st' : A'.stack = (List.range m').map fun i => some (sg' (300 + i)) := by
    obtain ⟨es, e1, e2⟩ := hst
    have key : ∀ {es : List T} {m : List (Option UInt64)}, SymSt (rv Λ A) (es.map some) m → m = (es.map (·.w (rv Λ A))).map some := by
      intro es
      induction es with
      | nil => intro m h; cases m with | nil => rfl | cons => exact h.elim
      | cons a es ih =>
        intro m h
        cases m with
        | nil => exact h.elim
        | cons w m => rw [List.map_cons, List.map_cons, h.1 _ rfl, ih h.2]
    have := key (by have := R'.st; rw [e1] at this; exact this)
    rw [this, e2, List.map_map]; rfl
  refine ⟨A', K', ⟨st', fun i hi => ?_, ?_, ?_, R'.r 19 _ h9⟩, ⟨R'.sb, R'.w, R'.up, R'.hd, R'.hd0⟩, by rw [st', List.length_map, List.length_range] at fi; exact fi, R'.m, r, R'.r, R'.na⟩
  · obtain ⟨e, e1, e2⟩ := hsl i hi
    rw [R'.sl i e e1]; exact congrArg some e2
  · obtain ⟨a, b⟩ := R'.r 17 _ h7
    exact ⟨a, b.trans h17⟩
  · obtain ⟨a, b⟩ := R'.r 18 _ h8
    exact ⟨a, b.trans h18⟩

theorem FrK.mv (h : FrK A K kn m sg va vl) (ρ : UInt64 → UInt64) : FrK (A.mv ρ) K kn m (fun i => ρ (sg i)) va vl :=
  ⟨by show A.stack.map _ = _; rw [h.st, List.map_map]; rfl, fun i hi => congrArg (Option.map ρ) (h.sl i hi), h.r17, h.r18, h.r19⟩
theorem FrK.back (h : FrK A K kn m sg va vl) {s1 : S} {K1 : Nat → Bool} {b : Bases} {w : List Ev} {va' vl' : UInt64} (k17 : K1 17 = false ∧ s1.reg 17 = va') (k18 : K1 18 = false ∧ s1.reg 18 = vl')
    (k19 : K1 19 = false ∧ s1.reg 19 = nilWord) : FrK (A.back s1 b w) (kBack K K1) kn m sg va' vl' := ⟨h.st, h.sl, k17, k18, k19⟩

theorem nargsK {a n : Nat} (hF : P.fn f = some F) (fits : Fits F.n m z) (cc : ∀ y, CcW A.sb.fs y → E.O y) (hn : n < 256) (b1 : F.body[a]? = some (.tls (.setNargs n))) (f1 : FrK A K kn m sg va vl) :
    ∃ A', FrK A' K kn m sg va vl ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧ Entry.Same A A' ∧ A'.s.reg = A.s.reg ∧ A'.cenv = A.cenv ∧ readZ A'.s.mem (A.sb.fs + nargsA) 4 = UInt64.ofNat n ∧
      ∀ R, Runs E P gc f (a + 1) z A' K R → Runs E P gc f a z A K R := by
  have f0 : Fr A K 0 m sg va vl := ⟨f1.st, fun i h => absurd h (Nat.not_lt_zero _), f1.r17, f1.r18, f1.r19⟩
  have nc : ∀ i : Nat, i < 4 → CcW A.sb.fs (A.sb.fs + nargsA + i.toUInt64) := fun i hi => .inl (by
    have e : A.sb.fs + nargsA + i.toUInt64 - (A.sb.fs + nargsA) = i.toUInt64 := by rw [UInt64.add_comm]; exact UInt64.add_sub_cancel _ _
    rw [e, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega)
  exact ⟨{ A with s := stepT A.sb.fs A.sb.gs A.s (.setNargs n) }, ⟨f1.st, f1.sl, f1.r17, f1.r18, f1.r19⟩, fun y hy => writeN_other _ _ _ _ _ (Nat.le_of_not_lt fun hl => hy (.inl hl)), ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, readZ_writeN4 _ _ hn,
    fun R hR => .tlsH hF (by rw [f0.st, List.length_map, List.length_range]; exact fits) b1 hn (fun v hv => nomatch hv) (fun i hi => cc _ (nc i hi)) hR⟩
end

/-! ## What is asked of what runs on this way -/
section
variable {ι : Type} [DecidableEq ι] (S : Sys ι) (P : Prog) (main j : ι) (z z' d n : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt)

/-- How a function is entered on the way of an error, with `n` arguments and `d` handlers armed, `z` bytes of stack at the coroutine's start and `z'` now: the bindings are `%co-run`'s,
and memory is as a return of NIL could leave it. -/
structure AtC (A : Act) (K : Nat → Bool) : Prop where
  good : ∀ n, S.Y.Good j (κ n)
  ent : Entered S.P j κ s []
  sp : (s.reg 4).toNat = S.Y.lo j + z
  sp0 : s.reg 4 = Mvmproof.read64 s.mem (S.G.save (S.id j) + 0)
  al : (S.Y.lo j + z') % 8 = 0
  st : A.stack = []
  r17 : K 17 = false
  r18 : K 18 = false
  r19 : K 19 = false ∧ A.s.reg 19 = nilWord
  na : readZ A.s.mem (S.Y.fs j + nargsA) 4 = UInt64.ofNat n
  sb : A.sb = S.sb j
  hd : A.hd = d
  hd0 : A.hd0 = d
  zz : z' ≤ z
  past : Past S main j c bound κ s A.s.mem A.w (A.s.reg 17) (A.s.reg 18) nilWord

/-- The run ends, or switches away for good. -/
def Quit (f pc : Nat) (A : Act) (K : Nat → Bool) : Prop :=
  ∃ R, Runs (S.Y.env j κ) P S.gc f pc z' A K R ∧ R.quits ∧ SwOk S.Y S.P j κ s R.log ∧ (∀ l, Entered S.P j κ s l → Lives S.P j l → R ≠ .off l) ∧ ∀ s' K' w, R = .stop .collect s' K' w → S.Full κ
/-- It returns a value, its bindings undone, `e` how things are then. -/
def Rets (f pc : Nat) (A : Act) (K : Nat → Bool) : Prop :=
  ∃ e ρ s1 K1 w, (S.at e).Ok ∧ Runs (S.Y.env j κ) P S.gc f pc z' A K (.moved ρ (.ret s1 K1 (S.sb j) w)) ∧ (∀ v, v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 → K1 v = false) ∧ s1.reg 19 = nilWord ∧
    Past (S.at e) main j c bound κ s s1.mem w (s1.reg 17) (s1.reg 18) nilWord
/-- The condition that was signalled, the value `*current-condition*` is bound to, does not look like the mark of a copied object. -/
def CcN (M : Nat → UInt8) : Prop := Gcp.Nf S.G.bm (c.vl M 40)
/-- The same, and `CcN` holds then. -/
def RetsC (f pc : Nat) (A : Act) (K : Nat → Bool) : Prop :=
  ∃ e ρ s1 K1 w, (S.at e).Ok ∧ Runs (S.Y.env j κ) P S.gc f pc z' A K (.moved ρ (.ret s1 K1 (S.sb j) w)) ∧ (∀ v, v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 → K1 v = false) ∧ s1.reg 19 = nilWord ∧
    Past (S.at e) main j c bound κ s s1.mem w (s1.reg 17) (s1.reg 18) nilWord ∧ CcN S c s1.mem
/-- No machine fault is pending, and `CcN`. -/
def Flc (M : Nat → UInt8) : Prop := Flt (S.Y.env j κ) (S.W j) (S.Y.fs j) M ∧ CcN S c M
/-- **What is asked of `%take-pending-fault`** when a machine fault is pending. -/
def TakeOk : Prop := ∀ e, (S.at e).Ok → ∀ A K, AtC (S.at e) main j z z' d 0 c κ s A K → Quit S P j z' κ s takeFault 0 A K ∨ RetsC S P main j z' c κ s takeFault 0 A K
/-- It ends in a longjmp to the handler `d`, its bindings undone; no machine fault is pending and there is a condition, or `%take-pending-fault` does with it what is asked. -/
def Throws (f pc : Nat) (A : Act) (K : Nat → Bool) (tk : Prop) : Prop :=
  ∃ e ρ s1 K1 B KB w, (S.at e).Ok ∧ Runs (S.Y.env j κ) P S.gc f pc z' A K (.moved ρ (.thr d s1 S.gs K1 B KB w)) ∧ (∀ v, v = 17 ∨ v = 18 ∨ v = 19 → K1 v = false) ∧ s1.reg 19 = nilWord ∧
    Past (S.at e) main j c bound κ s s1.mem w (s1.reg 17) (s1.reg 18) nilWord ∧ (Flc (S.at e) j c κ s1.mem ∨ tk)
end

/-- A run of a function from its beginning with no collection is one with a collection that moves nothing. -/
theorem _root_.Mvmproof.Co.Sys.Ok.still {ι : Type} [DecidableEq ι] {S : Sys ι} (hS : S.Ok) {j : ι} {κ : Nat → Ans} {P : Prog} {gc : Bool} {f pc z : Nat} {A : Act} {K : Nat → Bool} {F : Fn} {R : Ends} (hF : P.fn f = some F) (st : A.stack = [])
    (ft : Fits F.n 0 z) (al : (S.Y.lo j + z) % 8 = 0) (h : Runs (S.Y.env j κ) P gc f pc z A K R) : Runs (S.Y.env j κ) P gc f pc z A K (R.mv _root_.id) :=
  .still hF (by rw [st]; exact ft) ⟨hS.al j, al⟩ h

/-! ## `Past` through what the code here writes -/
section
variable {ι : Type} [DecidableEq ι] {S : Sys ι} {main j : ι} {c : Bc} {ks : List UInt64} {κ : Nat → Ans} {s : Stt} {M M' : Nat → UInt8} {w : List Ev} {va vl v : UInt64}

/-- New objects from `va` on, and the binding stack changed; the bitmaps too, the marks right. -/
theorem _root_.Mvmproof.Co.Entry.Past.memM (hS : S.Ok) (zh : Zhk S j c) (h : Past S main j c ks κ s M w va vl v) {va' : UInt64} (R' : ∀ l, S.Runs1 j (memAt κ s l) M va vl → S.Runs1 j (memAt κ s l) M' va' vl) (le' : va.toNat ≤ va'.toNat)
    (top : ∀ y : UInt64, va.toNat ≤ y.toNat → y.toNat < va'.toNat → y.toNat < S.h1)
    (hm : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zb keys c y → ¬ (va.toNat ≤ y.toNat ∧ y.toNat < va'.toNat) → ¬ S.Bb y → M' y.toNat = M y.toNat) (st : Bind.Stk keys c M' ks) : Past S main j c ks κ s M' w va' vl v := by
  obtain ⟨k, l, R, ok, le, en, rs, lv, hQ⟩ := h.ex
  have lo := R.all.2.lo
  have R2 := R' l R
  have mz : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ (Zh c S.h0 S.h1 y ∨ S.Bb y) → M' y.toNat = M y.toNat := fun y h1 h2 => hm y h1 (fun q => h2 (.inl (.inl q))) (fun q => h2 (.inl (.inr ⟨by omega, top y q.1 q.2⟩))) fun q => h2 (.inr q)
  have zb := zh.b hS
  have nz : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ S.W j y → M' y.toNat = M y.toNat := fun y h1 h2 => mz y h1 fun q => h2 (hS.VW (zb.V y q))
  exact
    { bs := h.bs.keep nz
      st := st
      ex := ⟨k, l, R2, ok, le, en, rs.area0 hS zb mz, zb.live hS mz lv,
        fun t M'' ht hM => hS.Qup le' (hQ t M'' ht fun q h1 h2 h3 h4 h5 => (hM q h1 h2 h3 (fun q' => h4 ⟨by omega, q'.2⟩) h5).trans (wrs_pt (writeN_pt (hm q h1 h3 (fun q' => h4 ⟨q'.1, top q q'.1 q'.2⟩) h5))))⟩ }

/-- The binding stack changed. -/
theorem _root_.Mvmproof.Co.Entry.Past.mem (hS : S.Ok) (zh : Zhk S j c) (h : Past S main j c ks κ s M w va vl v)
    (hm : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zb keys c y → M' y.toNat = M y.toNat) (st : Bind.Stk keys c M' ks) : Past S main j c ks κ s M' w va vl v :=
  h.memM hS zh (fun _ R => R.area hS zh.zz hm) (Nat.le_refl _) (fun y h1 h2 => by omega) (fun y h1 h2 _ _ => hm y h1 h2) st

theorem _root_.Mvmproof.Co.Entry.Past.hb (hS : S.Ok) (md : (S.gp j).md = 2) (zh : Zhk S j c) (dis : ∀ y, S.Hp y → ¬ Zb keys c y) (h : Past S main j c bound κ s M w va vl v) :
    Hb (S.Y.env j κ) S.gc (S.W j) S.G (S.gp j) c S.h0 S.h1 S.e.d bound (S.Y.fs j) M va vl := by
  obtain ⟨k, l, R, -⟩ := h.ex
  exact hb_of hS md R h.bs h.st dis (fun y q => zh.nb y (.inl q)) zh.vb

/-- A read or a write of a special that is bound. -/
theorem _root_.Mvmproof.Co.Entry.Past.cell (hS : S.Ok) (md : (S.gp j).md = 2) (zh : Zhk S j c) (dis : ∀ y, S.Hp y → ¬ Zb keys c y) (h : Past S main j c bound κ s M w va vl v) {k : UInt64} {ix : Nat} (o : Solo bound k ix)
    (hm : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y → ¬ Rg (c.ex.toNat / 2 + 16 * ix + 8) 8 y → M' y.toNat = M y.toNat) (hc : Ck c M M') : Past S main j c bound κ s M' w va vl v := by
  have hh := h.hb hS md zh dis
  exact h.mem hS zh (fun y h1 h2 => hm y h1 (hh.zb o h2).1 (hh.zb o h2).2)
    (hh.st.put hh.cx.bs hh.len o.1 (fun y hy y1 y2 => hm y ((hS.O (zh.V y (.inl hy))).2 j) y1 y2) hc)
/-- The other bound specials keep their values. -/
theorem _root_.Mvmproof.Co.Entry.Past.vlK (hS : S.Ok) (md : (S.gp j).md = 2) (zh : Zhk S j c) (dis : ∀ y, S.Hp y → ¬ Zb keys c y) (h : Past S main j c bound κ s M w va vl v) {i ix : Nat} (hi : i < 100) (ne : i ≠ ix)
    (hm : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y → ¬ Rg (c.ex.toNat / 2 + 16 * ix + 8) 8 y → M' y.toNat = M y.toNat) : c.vl M' i = c.vl M i := by
  have hh := h.hb hS md zh dis
  have b1 := hh.cx.bs.ex2; have b2 := hh.cx.bs.cw1; have b3 := hh.cx.bs.cw2
  refine readZ_congr fun k hk => ?_
  have e : (UInt64.ofNat (c.ex.toNat / 2 + 16 * i + 8) + k.toUInt64).toNat = c.ex.toNat / 2 + 16 * i + 8 + k := by rw [nt_add (by rw [ofN (by omega), toU32 (by omega)]; omega), ofN (by omega), toU32 (by omega)]
  refine hm _ ((hS.O (zh.V _ (.inl (.inr (.inl ⟨?_, ?_⟩))))).2 j) (fun q => ?_) fun q => ?_
  · omega
  · omega
  · unfold Rg at q; omega
  · unfold Rg at q; omega
/-- The calling convention's words changed. -/
theorem _root_.Mvmproof.Co.Entry.Past.cc (hS : S.Ok) (md : (S.gp j).md = 2) (zh : Zhk S j c) (dis : ∀ y, S.Hp y → ¬ Zb keys c y) (h : Past S main j c bound κ s M w va vl v)
    (hm : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → M' y.toNat = M y.toNat) : Past S main j c bound κ s M' w va vl v :=
  h.cell hS md zh dis solo_kb (fun y h _ _ => hm y h) ((h.hb hS md zh dis).ck0 fun y h _ => hm y h)

theorem _root_.Mvmproof.Co.Entry.Past.ok (h : Past S main j c ks κ s M w va vl v) : SwOk S.Y S.P j κ s w := by
  obtain ⟨_, _, _, ok, _⟩ := h.ex; exact ok

/-- With no machine fault pending `%take-pending-fault` does what is asked. -/
theorem take_out {P : Prog} {z z' d : Nat} (hS : S.Ok) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2) (md : (S.gp j).md = 2) (zh : Zhk S j c) (dis : ∀ y, S.Hp y → ¬ Zb keys c y) (hz : 700 ≤ z')
    {A : Act} {K : Nat → Bool} (a : AtC S main j z z' d 0 c κ s A K) (f : Flc S j c κ A.s.mem) : RetsC S P main j z' c κ s takeFault 0 A K := by
  obtain ⟨f, cn⟩ := f
  have fs : A.sb.fs = S.Y.fs j := by rw [a.sb]; rfl
  have T := take_ok (E := S.Y.env j κ) (gc := S.gc) (W := S.W j) (fs := S.Y.fs j) (sg := fun _ => 0) hc
  obtain ⟨s1, K1, r, k16, -, kr, m⟩ := T (Λv (Lf (S.Y.env j κ) (S.W j) (S.Y.fs j) fun _ => 0) A.sb A.s.reg A.s.mem) A K z' a.st (a.hd.trans a.hd0.symm) hz (fun i hi => by
      rcases hi with hi | rfl | rfl
      · exact absurd hi (Nat.not_lt_zero _)
      · exact ⟨a.r17, rfl⟩
      · exact ⟨a.r18, rfl⟩) a.r19.1 a.r19.2 Λv.ok (by rw [fs]; exact a.na) (fun _ _ => rfl) (by rw [fs]; exact (a.past.hb hS md zh dis).cx.cc) (by
      simp only [takeS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds]
      exact ⟨⟨fs, f⟩, ⟨fs, f⟩⟩)
  have k17 := kr 17 (by simp); have k18 := kr 18 (by simp); have k19 := kr 19 (by simp)
  rw [a.sb] at r
  refine ⟨S.e, _root_.id, s1, K1, A.w, hS, hS.still (hc (takeFault, takeFaultF) (by simp [Catch.all])) a.st (by unfold Fits; rw [show frameBytes takeFaultF.n = 160 from by decide]; omega) a.al r, fun v hv => ?_, k19.2.trans a.r19.2, ?_, ?_⟩
  · rcases hv with rfl | rfl | rfl | rfl
    · exact k16
    · exact k17.1
    · exact k18.1
    · exact k19.1
  · rw [k17.2, k18.2]
    exact a.past.cc hS md zh dis fun y hy => m y (by rw [fs]; exact hy)
  · unfold CcN; rw [a.past.vlK hS md zh dis (i := 40) (ix := 43) (by decide) (by decide) fun y hy _ _ => m y (by rw [fs]; exact hy)]; exact cn
end

/-! ## The stretches -/
/-- `*current-condition*` and `*catch-active*` -/
def kcc : UInt64 := 507148864
def kca : UInt64 := 287223782
theorem solo_cc : Solo bound kcc 40 := (by decide +kernel : 40 < bound.length ∧ ∀ j, j < bound.length → (bound.reverse[j]? = some kcc ↔ j = 40))
theorem solo_ca : Solo bound kca 41 := (by decide +kernel : 41 < bound.length ∧ ∀ j, j < bound.length → (bound.reverse[j]? = some kca ↔ j = 41))
theorem kcc_in : kcc ∈ keys := by decide +kernel
theorem kca_in : kca ∈ keys := by decide +kernel

/-- The slots `kn` as they were. -/
def SlK (t : Run) (kn : Nat → Bool) : Prop := ∀ i, i < 8 → kn i = true → gr t.2.1.sl i = some (.x (100 + i))
instance {t : Run} {kn : Nat → Bool} : Decidable (SlK t kn) := by unfold SlK; infer_instance
/-- `kn` and `r`. -/
def knR (kn : Nat → Bool) (r : Nat) (i : Nat) : Bool := kn i || i == r

/-- The three stretches of the body `F`: from `p0`, where a longjmp lands, to `p1`, after the call that puts the list in slot `q` back; from `p1 + 2`, after `%take-pending-fault`,
to `p3`, the condition in slot `r`; and to `pe`, `*catch-active*` NIL.  `t1`, `t3`, `t4` are their runs. -/
structure CatchF (F : Fn) (p0 p1 p3 pe : Nat) (kn : Nat → Bool) (q r u3 u4 : Nat) (t1 t3 t4 : Run) : Prop where
  n : F.n = 8
  i1 : F.body[p1]? = some (.tls (.setNargs 0))
  i2 : F.body[p1 + 1]? = some (.call takeFault)
  kq : kn q = true
  k8 : ∀ i, kn i = true → i < 8 ∧ i ≠ r
  r8 : r < 8
  h1 : Sy.run [] (sumOf [(barrierPop, popS)]) F 5 p0 (syK F.n [(16, .k tWord)] kn 0) [] = t1
  e1 : t1.1 = p1 ∧ t1.2.2.1 = accC ∧ t1.2.1.st = [] ∧ t1.2.1.m = .wr (.wr (.mem 0) (.shr (.x 33) 1) (.x 38) 2) (.shr (.x 37) 1) (.x (100 + q)) 8 ∧ t1.2.2.2 ≤ 4000 ∧ Kp t1 ∧ SlK t1 kn
  h3 : Sy.run [] (sumOf [(gvRefFill, refVS)]) F u3 (p1 + 2) (syK F.n [] kn 0) [false, true] = t3
  e3 : t3.1 = p3 ∧ t3.2.2.1 = accK kcc ∧ t3.2.1.st = [] ∧ t3.2.1.m = .wr (.mem 0) (.shr (.x 33) 1) (.x 38) 2 ∧ t3.2.2.2 ≤ 4000 ∧ Kp t3 ∧ SlK t3 kn ∧ gr t3.2.1.sl r = some (.x 40)
  h4 : Sy.run [] (sumOf [(gvSetC, setCVS)]) F u4 p3 (syK F.n [] (knR kn r) 0) [false, true] = t4
  e4 : t4.1 = pe ∧ t4.2.2.1 = accK kca ∧ t4.2.1.st = [] ∧ t4.2.1.m = .wr (.wr (.mem 0) (.shr (.x 33) 1) (.x 38) 2) (.shr (.x 37) 1) (.k nilWord) 8 ∧ t4.2.2.2 ≤ 4000 ∧ Kp t4 ∧ SlK t4 (knR kn r) ∧
    gr t4.2.1.r 16 = some (.k nilWord)

section
variable {ι : Type} [DecidableEq ι] {S : Sys ι} {P : Prog} {main j : ι} {c : Bc} {κ : Nat → Ans} {s : Stt} {F : Fn} {f p0 p1 p3 pe q r u3 u4 z z' d : Nat} {kn : Nat → Bool} {t1 t3 t4 : Run}
  {A : Act} {K : Nat → Bool} {sg : Nat → UInt64} {va vl : UInt64}

theorem upd_eq {sg : Nat → UInt64} {r : Nat} {v : UInt64} : upd sg r v r = v := if_pos rfl
theorem upd_ne {sg : Nat → UInt64} {r i : Nat} {v : UInt64} (h : i ≠ r) : upd sg r v i = sg i := if_neg h
/-- What the variables of `Lb` say about the slots and the special's value. -/
theorem Lb.sx {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {b : Bp} {A : Act} (i : Nat) : (T.x (100 + i)).w (rv (Lb E gc W G p b) A) = b.sg i := congrArg Prod.fst (rv_slot (Λ := Lb E gc W G p b) (sg := b.sg) Lb.slot)
theorem Lb.ux {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {b : Bp} {A : Act} : (T.x 40).w (rv (Lb E gc W G p b) A) = b.un := rfl
/-- What a stretch that reads a bound special, or sets it, does to memory. -/
def AccM (m : T) : Prop := m = .wr (.mem 0) (.shr (.x 33) 1) (.x 38) 2 ∨ ∃ e, m = .wr (.wr (.mem 0) (.shr (.x 33) 1) (.x 38) 2) (.shr (.x 37) 1) e 8

/-- A stretch that reads the bound special `k`, or sets it, leaves the coroutine as it has to be. -/
theorem acc_seg {k : UInt64} {ix : Nat} (o : Solo bound k ix) (kk : k ∈ keys) (hF : P.fn f = some F) (hS : S.Ok) (md : (S.gp j).md = 2) (zh : Zhk S j c) (dis : ∀ y, S.Hp y → ¬ Zb keys c y)
    {sum : Nat → Option Summ} (SU : ∀ g T, sum g = some T → SumOk (S.Y.env j κ) P S.gc (Lb (S.Y.env j κ) S.gc (S.W j) S.G (S.gp j) (c.lk bound k sg ix (c.vl A.s.mem ix))) g T)
    (h : FrK A K kn 0 sg va vl) (fs : A.sb.fs = S.Y.fs j) (pa : Past S main j c bound κ s A.s.mem A.w va vl nilWord)
    {l : List (Nat × T)} (hl : ∀ q ∈ l, K q.1 = false ∧ A.s.reg q.1 = q.2.w (rv (Lb (S.Y.env j κ) S.gc (S.W j) S.G (S.gp j) (c.lk bound k sg ix (c.vl A.s.mem ix))) A))
    {fuel pc pe : Nat} {or : List Bool} {t : Run} (hs : Sy.run [] sum F fuel pc (syK F.n l kn 0) or = t) (e1 : t.1 = pe) (e2 : ∀ q ∈ t.2.2.1, q ∈ accK k) (e3 : t.2.1.st = []) (e4 : AccM t.2.1.m) (e5 : t.2.2.2 ≤ z') (e6 : Kp t)
    {k' : Nat → Bool} {sg' : Nat → UInt64} (hsl : ∀ i, k' i = true → ∃ e, gr t.2.1.sl i = some e ∧ e.w (rv (Lb (S.Y.env j κ) S.gc (S.W j) S.G (S.gp j) (c.lk bound k sg ix (c.vl A.s.mem ix))) A) = sg' i) :
    ∃ A' K', FrK A' K' k' 0 sg' va vl ∧ Entry.Same A A' ∧ Fits F.n 0 z' ∧ Past S main j c bound κ s A'.s.mem A'.w va vl nilWord ∧
      (∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ S.W j y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧ ((∀ i, i < 100 → i ≠ ix → c.vl A'.s.mem i = c.vl A.s.mem i) ∧
        ∀ e, t.2.1.m = .wr (.wr (.mem 0) (.shr (.x 33) 1) (.x 38) 2) (.shr (.x 37) 1) e 8 → c.vl A'.s.mem ix = e.w (rv (Lb (S.Y.env j κ) S.gc (S.W j) S.G (S.gp j) (c.lk bound k sg ix (c.vl A.s.mem ix))) A)) ∧
      (∀ R, Runs (S.Y.env j κ) P S.gc f pe z' A' K' R → Runs (S.Y.env j κ) P S.gc f pc z' A K R) ∧
      ∀ v e, gr t.2.1.r v = some e → K' v = false ∧ A'.s.reg v = e.w (rv (Lb (S.Y.env j κ) S.gc (S.W j) S.G (S.gp j) (c.lk bound k sg ix (c.vl A.s.mem ix))) A) := by
  have hh := pa.hb hS md zh dis
  have hh' : Hb (S.Y.env j κ) S.gc (S.W j) S.G (S.gp j) c S.h0 S.h1 S.e.d bound A.sb.fs A.s.mem va vl := by rw [fs]; exact hh
  obtain ⟨A1, K1, f1, sm1, ft1, m1, r1, g1, -⟩ := seg_K (E := S.Y.env j κ) (gc := S.gc) (z := z') (k' := k') (m' := 0) (sg' := sg') (P := P) (A := A) hF SU hh'.cx.cc
    (h.rep (F := F) Lb.slot hl) h.r17.2 h.r18.2 hs e5 e6.1 e6.2.1 e6.2.2 (fun q hq => acc_holds hh' o kk q (e2 q hq)) hsl ⟨[], e3, rfl⟩
  rw [e1] at r1
  rw [fs] at m1
  have mm : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y → ¬ Rg (c.ex.toNat / 2 + 16 * ix + 8) 8 y → A1.s.mem y.toNat = A.s.mem y.toNat := fun y y1 y2 y3 => (m1 y y1).trans (by
    rcases e4 with e | ⟨e, e'⟩
    · rw [e]; exact hh.touchC kk y2
    · rw [e']; exact (hh.touchV o y3).trans (hh.touchC kk y2))
  have ck : Ck c A.s.mem A1.s.mem := by
    rcases e4 with e | ⟨e, e'⟩
    · exact hh.ck1 kk o fun y y1 _ => (m1 y y1).trans (by rw [e]; rfl)
    · exact hh.ck1 kk o fun y y1 y2 => (m1 y y1).trans (by rw [e']; exact hh.touchV o (hh.nv o y2))
  refine ⟨A1, K1, f1, sm1, ft1, by rw [show A1.w = A.w from sm1.w]; exact pa.cell hS md zh dis o mm ck, fun y y1 y2 => ?_, ⟨fun i i1 i2 => pa.vlK hS md zh dis i1 i2 mm, fun e he => ?_⟩, r1, g1⟩
  · have nz := hh.zb o (y := y) fun q => y2 (hS.VW (zh.V y (.inl q)))
    exact mm y y1 nz.1 nz.2
  · have b1 := hh.cx.bs.ex2; have b2 := hh.cx.bs.cw1; have b3 := hh.cx.bs.cw2; have l := hh.lt o
    have va := Bc.lk_va (ks := bound) (k := k) (sg := sg) (v := c.vl A.s.mem ix) hh.cx.bs l
    unfold Bc.vl
    refine (readZ_congr fun i hi => ?_).trans (rd_same (M := writeN A.s.mem (shrW (c.lk bound k sg ix (c.vl A.s.mem ix)).ca 1) (UInt64.ofNat (ix + 1)) 2) _ (e.w (rv (Lb (S.Y.env j κ) S.gc (S.W j) S.G (S.gp j) (c.lk bound k sg ix (c.vl A.s.mem ix))) A)))
    have a1 : (UInt64.ofNat (c.ex.toNat / 2 + 16 * ix + 8) + i.toUInt64).toNat = c.ex.toNat / 2 + 16 * ix + 8 + i := by rw [nt_add (by rw [ofN (by omega), toU32 (by omega)]; omega), ofN (by omega), toU32 (by omega)]
    refine (m1 _ ((hS.O (zh.V _ (.inl (.inr (.inl ⟨by omega, by omega⟩))))).2 j)).trans ?_
    rw [he, ← va]; rfl

theorem catch_run (C : CatchF F p0 p1 p3 pe kn q r u3 u4 t1 t3 t4) (hF : P.fn f = some F) (hS : S.Ok) (H : Fns P) (hb : BFns P) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2) (md : (S.gp j).md = 2)
    (fa : ∀ e, (S.at e).Ok → HpOk (S.at e) j c) (hz : 4000 ≤ z' ∧ z' ≤ z) (al : (S.Y.lo j + z') % 8 = 0) (good : ∀ n, S.Y.Good j (κ n)) (ent : Entered S.P j κ s [])
    (sp : (s.reg 4).toNat = S.Y.lo j + z) (sp0 : s.reg 4 = Mvmproof.read64 s.mem (S.G.save (S.id j) + 0)) (h : FrK A K kn 0 sg va vl) (r16 : K 16 = false ∧ A.s.reg 16 = tWord) (sb : A.sb = S.sb j) (hd : A.hd = d)
    (pa : Past S main j c bound κ s A.s.mem A.w va vl nilWord) (tk : Flc S j c κ A.s.mem ∨ TakeOk S P main j z (down 8 0 z') d c κ s) :
    Quit S P j z' κ s f p0 A K ∨ ∃ e ρ A' K' sg' va' vl', (S.at e).Ok ∧ (∀ w : UInt64, w &&& 7 ≠ 1 ∨ w = nilWord → ρ w = w) ∧ FrK A' K' (knR kn r) 0 sg' va' vl' ∧ (∀ i, kn i = true → sg' i = ρ (sg i)) ∧ Gcp.Nf S.G.bm (sg' r) ∧ (K' 16 = false ∧ A'.s.reg 16 = nilWord) ∧ A'.sb = S.sb j ∧ A'.hd = A.hd ∧ A'.hd0 = A.hd0 ∧
      Past (S.at e) main j c bound κ s A'.s.mem A'.w va' vl' nilWord ∧ ∀ R, Runs (S.Y.env j κ) P S.gc f pe z' A' K' R → Runs (S.Y.env j κ) P S.gc f p0 z' A K (R.mv ρ) := by
  have zh := (fa S.e hS).zh; have dis := (fa S.e hS).dis
  have n8 := C.n
  have fs : A.sb.fs = S.Y.fs j := by rw [sb]; rfl
  have cc : ∀ y, CcW (S.Y.fs j) y → (S.Y.env j κ).O y := (pa.hb hS md zh dis).cx.cc
  -- the list put back
  obtain ⟨a1, a2, a3, a4, a5, a6, a9⟩ := C.e1
  obtain ⟨A1, K1, f1, sm1, ft1, p1', m1, ⟨n1, -⟩, r1, -⟩ := acc_seg (F := F) (f := f) (z' := z') solo_kb kb_in hF hS md zh dis (one (popS_ok H hb hc _)) h fs pa (l := [(16, .k tWord)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact r16)
    C.h1 a1 (fun q h => (congrArg (q ∈ ·) a2).mp h) a3 (.inr ⟨_, a4⟩) (Nat.le_trans a5 hz.1) a6 (k' := kn) (sg' := sg) fun i hi => ⟨_, a9 i (C.k8 i hi).1 hi, Lb.sx i⟩
  have fs1 : A1.sb.fs = S.Y.fs j := by rw [sm1.sb, fs]
  have tk1 : Flc S j c κ A1.s.mem ∨ TakeOk S P main j z (down 8 0 z') d c κ s := tk.imp_left fun t => ⟨t.1.keep m1, by unfold CcN; rw [n1 40 (by decide) (by decide)]; exact t.2⟩
  -- the call
  obtain ⟨A2, f2, m2, sm2, e2, -, na2, r2⟩ := nargsK (E := S.Y.env j κ) (P := P) (gc := S.gc) (n := 0) hF ft1 (by rw [fs1]; exact cc) (by decide) C.i1 f1
  rw [fs1] at m2 na2
  have p2 : Past S main j c bound κ s A2.s.mem A1.w va vl nilWord := p1'.cc hS md zh dis m2
  have s2 : A2.stack = [] := f2.st
  have sq := sm1.trans sm2
  have fit2 : Fits F.n A2.stack.length z' := by rw [s2]; exact ft1
  have dn : down F.n A2.stack.length z' = down 8 0 z' := by rw [s2, n8]; rfl
  have ks : ∀ v, spilled v = false → K1 v = false → (K1 v || spilled v) = false := fun v h h' => by rw [h, h']; rfl
  have w2 : A2.w = A1.w := sm2.w
  have E2 : AtC S main j z (down 8 0 z') d 0 c κ s (A2.sub 8) (fun v => K1 v || spilled v) :=
    { good := good, ent := ent, sp := sp, sp0 := sp0, al := by unfold down; rw [show frameBytes 8 = 160 from by decide]; omega, st := rfl, r17 := ks 17 rfl f2.r17.1, r18 := ks 18 rfl f2.r18.1, r19 := ⟨ks 19 rfl f2.r19.1, f2.r19.2⟩, na := na2, sb := sq.sb.trans sb
      hd := sq.hd.trans hd, hd0 := sq.hd.trans hd, zz := by unfold down; omega
      past := by
        show Past S main j c bound κ s A2.s.mem A2.w (A2.s.reg 17) (A2.s.reg 18) nilWord
        rw [w2, f2.r17.2, f2.r18.2]; exact p2 }
  have out : Quit S P j (down 8 0 z') κ s takeFault 0 (A2.sub 8) (fun v => K1 v || spilled v) ∨ RetsC S P main j (down 8 0 z') c κ s takeFault 0 (A2.sub 8) (fun v => K1 v || spilled v) := by
    rcases tk1 with t | t
    · exact .inr (take_out hS hc md zh dis (by unfold down; rw [show frameBytes 8 = 160 from by decide]; omega) E2 ⟨t.1.keep fun y h1 _ => m2 y h1, by
        unfold CcN; show Gcp.Nf _ (c.vl A2.s.mem 40); rw [p1'.vlK hS md zh dis (i := 40) (ix := 43) (by decide) (by decide) fun y hy _ _ => m2 y hy]; exact t.2⟩)
    · exact t S.e hS _ _ E2
  rcases out with ⟨R, q1, q2, q3, q4⟩ | ⟨e, ρ, s3, K3, w3, hT, q1, q2, q3, p3', cn⟩
  · exact .inl ⟨R, r1 _ (r2 _ (.callX hF fit2 C.i2 (by rw [dn, n8]; exact q1) q2)), q2, q3, q4⟩
  obtain ⟨A3, K3', e3A, e3K⟩ : ∃ A3 K3', A3 = (A2.mv ρ).back s3 (S.sb j) w3 ∧ K3' = kBack K1 K3 := ⟨_, _, rfl, rfl⟩
  have fx := fun {w} => hS.fix good q1 (w := w)
  have f3 : FrK A3 K3' kn 0 (fun i => ρ (sg i)) (s3.reg 17) (s3.reg 18) := by rw [e3A, e3K]; exact (f2.mv ρ).back ⟨q2 17 (by simp), rfl⟩ ⟨q2 18 (by simp), rfl⟩ ⟨q2 19 (by simp), q3⟩
  have r3 : ∀ R, Runs (S.Y.env j κ) P S.gc f (p1 + 2) z' A3 K3' R → Runs (S.Y.env j κ) P S.gc f p0 z' A K (R.mv ρ) := fun R hR => r1 _ (r2 _ (.callG hF fit2 C.i2 (by rw [dn, n8]; exact q1) (by rw [e3A, e3K] at hR; exact hR)))
  have p3 : Past (S.at e) main j c bound κ s A3.s.mem A3.w (s3.reg 17) (s3.reg 18) nilWord := by rw [e3A]; exact p3'
  replace cn : Gcp.Nf S.G.bm (c.vl A3.s.mem 40) := by rw [e3A]; exact cn
  have sb3 : A3.sb = S.sb j := by rw [e3A]; rfl
  have u3 : A3.hd = A.hd ∧ A3.hd0 = A.hd0 := by rw [e3A]; exact ⟨sq.hd, sq.hd0⟩
  have zT := (fa e hT).zh; have dT := (fa e hT).dis
  clear e3A e3K q1 q2 p3'
  -- the condition
  obtain ⟨b1, b2, b3, b4, b5, b6, b9, b0⟩ := C.e3
  obtain ⟨A4, K4, f4, sm4, -, p4, -, -, r4, -⟩ := acc_seg (S := S.at e) (F := F) (f := f) (z' := z') solo_cc kcc_in hF hT md zT dT (fns1 H hb hc _).1 f3 (by rw [sb3]; rfl) p3 (l := []) (fun q hq => nomatch hq)
    C.h3 b1 (fun _ h => b2 ▸ h) b3 (.inl b4) (Nat.le_trans b5 hz.1) b6 (k' := knR kn r) (sg' := upd (fun i => ρ (sg i)) r (c.lk bound kcc (fun i => ρ (sg i)) 40 (c.vl A3.s.mem 40)).un) fun i hi => by
      by_cases e : i = r
      · rw [e]; exact ⟨_, b0, Lb.ux.trans upd_eq.symm⟩
      · have hi : kn i = true := by unfold knR at hi; simpa [e] using hi
        exact ⟨_, b9 i (C.k8 i hi).1 hi, (Lb.sx i).trans (upd_ne e).symm⟩
  -- the exit is over
  obtain ⟨sg4, hsg⟩ : ∃ sg4, sg4 = upd (fun i => ρ (sg i)) r (c.lk bound kcc (fun i => ρ (sg i)) 40 (c.vl A3.s.mem 40)).un := ⟨_, rfl⟩
  rw [← hsg] at f4
  obtain ⟨c1, c2, c3, c4, c5, c6, c9, c0⟩ := C.e4
  obtain ⟨A5, K5, f5, sm5, -, p5, -, -, r5, g5⟩ := acc_seg (S := S.at e) (F := F) (f := f) (z' := z') solo_ca kca_in hF hT md zT dT (fns1 H hb hc _).2 f4 (by rw [sm4.sb, sb3]; rfl) p4 (l := []) (fun q hq => nomatch hq)
    C.h4 c1 (fun _ h => c2 ▸ h) c3 (.inr ⟨_, c4⟩) (Nat.le_trans c5 hz.1) c6 (k' := knR kn r) (sg' := sg4) fun i hi => ⟨_, c9 i (by
        unfold knR at hi
        rcases Bool.or_eq_true _ _ ▸ hi with h | h
        · exact (C.k8 i h).1
        · rw [eq_of_beq h]; exact C.r8) hi, Lb.sx i⟩
  have s5 := sm4.trans sm5
  exact .inr ⟨e, ρ, A5, K5, _, _, _, hT, fun _ => fx, f5, fun i hi => by rw [hsg]; exact upd_ne (C.k8 i hi).2, by
    rw [hsg, upd_eq]; unfold Bp.un; split
    · exact .of (by decide)
    · exact cn, g5 16 _ c0, s5.sb.trans sb3, s5.hd.trans u3.1, s5.hd0.trans u3.2, p5, fun R hR => r3 R (r4 R (r5 R hR))⟩
end
end Mvmproof.Co.Catch
