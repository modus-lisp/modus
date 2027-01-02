import Mvmproof.Proofs.CoMidA
import Mvmproof.Proofs.CoStart

/-!
# The middle of `%co-entry`

`mid_ok`: between its beginning and its end `%co-entry` saves 68 specials' words, arms a handler, binds the 68, calls the user's function, disarms, undoes the bindings and
clears its element of `*co-fns*`.  All but the call (with `progv` and `handler-case` around it) is proved here; what that is to do is `BodyOk`.
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co.Entry Mvmproof.Co.Bind
variable {ι : Type} [DecidableEq ι] {S : Sys ι}

/-- The words by which the computations know of each other. -/
def SwW (S : Sys ι) (a : UInt64) : Prop :=
  (a = S.G.cur ∨ a = S.G.rtop ∨ ∃ x, IdOk x ∧ S.G.Tw x a) ∨ a = S.c2 + 7 ∨ ∃ k, a = S.G.state (S.id k) ∨ a = S.G.last (S.id k) ∨ S.Sw k a ∨ ∃ o ∈ ctxOffs, a = S.G.save (S.id k) + o

/-- The bytes `Z` are ones nobody but `j` counts on, none of those words, and none of those that say how deep another's binding stack is. -/
structure Zok0 (S : Sys ι) (j : ι) (Z : UInt64 → Prop) : Prop where
  V : ∀ y, Z y → S.V y
  off : ∀ a, SwW S a → In8 (fun y => ¬ Z y) a
  bz : ∀ k, k ≠ j → ∀ y, S.Bz k y → ¬ Z y
/-- Nor are they of the collector's bitmaps. -/
structure Zok1 (S : Sys ι) (j : ι) (Z : UInt64 → Prop) : Prop extends Zok0 S j Z where
  nb : ∀ y, Z y → ¬ S.Bb y
/-- And of objects' bytes they have only those that switches write. -/
structure Zok (S : Sys ι) (j : ι) (Z : UInt64 → Prop) : Prop extends Zok1 S j Z where
  hb : ∀ y, Z y → S.Hb y → S.Vo y

theorem SwW.v (hS : S.Ok) {a : UInt64} (h : SwW S a) : In8 S.V a := by
  rcases h with (rfl | rfl | ⟨x, hx, h⟩) | rfl | ⟨k, rfl | rfl | h | ⟨o, ho, rfl⟩⟩
  · exact hS.sw.cur
  · exact hS.sw.rtop
  · exact hS.twV hx h
  · exact hS.v2
  · exact hS.sw.state _ (hS.id k)
  · exact hS.sw.last _ (hS.id k)
  · exact hS.scan k h
  · exact hS.sw.save _ (hS.id k) o ho

/-- The words the computations know each other by that are the same in every epoch: all but the value in flight. -/
def SwW0 (S : Sys ι) (a : UInt64) : Prop :=
  (a = S.G.cur ∨ a = S.G.rtop ∨ ∃ x, IdOk x ∧ S.G.Tw x a) ∨ ∃ k, a = S.G.state (S.id k) ∨ a = S.G.last (S.id k) ∨ S.Sw k a ∨ ∃ o ∈ ctxOffs, a = S.G.save (S.id k) + o
theorem SwW0.v2 (hS : S.Ok) {a : UInt64} (h : SwW0 S a) : In8 (fun y => S.V0 y ∧ ¬ S.Ch y) a := by
  rcases h with (rfl | rfl | ⟨x, hx, rfl | ⟨o, ho, rfl⟩⟩) | ⟨k, rfl | rfl | (rfl | rfl | rfl) | ⟨o, ho, rfl⟩⟩
  · exact hS.sw0.cur
  · exact hS.sw0.rtop
  · exact (hS.sw0.scan _ hx).1
  · exact (hS.sw0.scan _ hx).2 o ho
  · exact hS.sw0.state _ (hS.id k)
  · exact hS.sw0.last _ (hS.id k)
  · exact (hS.sw0.scan _ (hS.id k)).1
  · exact (hS.sw0.scan _ (hS.id k)).2 16 (by simp)
  · exact (hS.sw0.scan _ (hS.id k)).2 32 (by simp)
  · exact hS.sw0.save _ (hS.id k) o ho
theorem SwW0.v (hS : S.Ok) {a : UInt64} (h : SwW0 S a) : In8 S.V0 a := fun i hi => (h.v2 hS i hi).1

theorem SwW.w0 {a : UInt64} (h : SwW S a) : a = S.c2 + 7 ∨ SwW0 S a := by
  rcases h with h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h)
/-- The bitmaps as well. -/
theorem Zok1.b (hS : S.Ok) {j : ι} {Z : UInt64 → Prop} (h : Zok1 S j Z) : Zok0 S j fun y => Z y ∨ S.Bb y where
  V y q := q.elim (h.V y) fun q => .inl (hS.bb q).1
  off a ha i hi q := q.elim (h.off a ha i hi) fun q => by
    rcases ha.w0 with rfl | k
    · exact (hS.bb q).2.2.1 (hS.old (Sys.Vo.c2 hi)).1
    · exact (k.v2 hS i hi).2 (hS.bb q).2.1
  bz k hk y q z := z.elim (h.bz k hk y q) fun b => (hS.bz q).2.2.2 (hS.bb b).2.1

/-- They read the same after a change in `Z`. -/
theorem Zok0.rd (hS : S.Ok) {j : ι} {Z : UInt64 → Prop} (h : Zok0 S j Z) {M M' : Nat → UInt8} (hm : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Z y → M' y.toNat = M y.toNat) {a : UInt64} (ha : SwW S a) :
    readZ M' a 8 = readZ M a 8 :=
  readZ_congr fun i hi => hm _ ((hS.O (ha.v hS i hi)).2 j) (h.off a ha i hi)

/-- A change in `Z` leaves what `j` keeps. -/
theorem Sys.Runs1.areaM (hS : S.Ok) {j : ι} {Z : UInt64 → Prop} (h : Zok0 S j Z) {M0 M M' : Nat → UInt8} {va vl : UInt64} (R0 : S.Runs1 j M0 M va vl)
    (mk : S.gc = true → (∀ b ∈ cfgWords, Mvmproof.read64 M' b = Mvmproof.read64 M b) → Gcp.Mkd S.G.bm S.e.d S.e.ob M' va.toNat S.h1) (hm : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Z y → M' y.toNat = M y.toNat) : S.Runs1 j M0 M' va vl := by
  have rd := fun {a : UInt64} => h.rd hS hm (a := a)
  refine ⟨R0.all.keepM hS j mk fun y _ h1 h2 => hm y (h1 j) fun hz => h2 j (hS.VW (h.V y hz)), ⟨(rd (.inl (.inl rfl))).trans R0.cur.1, (rd (.inl (.inr (.inl rfl)))).trans R0.cur.2.1, R0.cur.2.2.keep hS fun hx ht => rd (.inl (.inr (.inr ⟨_, hx, ht⟩)))⟩, fun k hk => ⟨fun hl => ?_, fun o ho => ?_,
    (hS.par_eq fun ht => rd (.inr (.inr ⟨k, .inr (.inr (.inl ht))⟩))).trans (R0.oth k hk).2.2⟩, fun k hk => hS.bdk (R0.bd k hk) fun y q c => hm y (c j) (h.bz k hk y q)⟩
  · have e := rd (.inr (.inr ⟨k, .inl rfl⟩))
    refine (R0.oth k hk).1 ?_
    unfold Sys.live at hl ⊢; rw [← e]; exact hl
  · refine Eq.trans ?_ ((R0.oth k hk).2.1 o ho)
    rw [← readZ_8, ← readZ_8]; exact rd (.inr (.inr ⟨k, .inr (.inr (.inr ⟨o, ho, rfl⟩))⟩))

/-- The bitmaps' bytes the same, and the objects' first words: so are the marks. -/
theorem Sys.Runs1.area (hS : S.Ok) {j : ι} {Z : UInt64 → Prop} (h : Zok S j Z) {M0 M M' : Nat → UInt8} {va vl : UInt64} (R0 : S.Runs1 j M0 M va vl)
    (hm : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Z y → M' y.toNat = M y.toNat) : S.Runs1 j M0 M' va vl :=
  have k : ∀ {y : UInt64}, S.Nb M y → M' y.toNat = M y.toNat := fun {y} hy => hm y (R0.all.nbc hS hy j) fun q => hy.elim (h.nb y q) fun f => R0.all.vof hS j (h.hb y q ((R0.all.nbo hS hy).resolve_left (h.nb y q))) f.1 f.2
  R0.areaM hS h.toZok0 (fun g cg => (R0.all.2.mks g).sameU hS.bm.1.ok cg (fun y hy => k (.inl hy)) fun y hy => k (.inr ⟨g, hy⟩)) hm

theorem Zok0.live (hS : S.Ok) {j k : ι} {Z : UInt64 → Prop} (h : Zok0 S j Z) {M M' : Nat → UInt8} (hm : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Z y → M' y.toNat = M y.toNat) (hl : S.live M k) : S.live M' k := by
  unfold Sys.live at hl ⊢; rw [h.rd hS hm (.inr (.inr ⟨k, .inl rfl⟩))]; exact hl
theorem Resumed.area0 (hS : S.Ok) {j k : ι} {Z : UInt64 → Prop} (h : Zok0 S j Z) {M M' : Nat → UInt8} (hm : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Z y → M' y.toNat = M y.toNat) (hr : Resumed S j k M) : Resumed S j k M' := by
  obtain ⟨a, b, c⟩ := hr
  refine ⟨a, (h.rd hS hm (.inr (.inr ⟨j, .inr (.inl rfl)⟩))).trans b, c.imp (h.live hS hm) fun c => ?_⟩
  exact (h.rd hS hm (.inr (.inr ⟨k, .inl rfl⟩))).trans c

theorem Resumed.area (hS : S.Ok) {j k : ι} {Z : UInt64 → Prop} (h : Zok S j Z) {M M' : Nat → UInt8} (hm : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Z y → M' y.toNat = M y.toNat) (hr : Resumed S j k M) : Resumed S j k M' :=
  hr.area0 hS h.toZok0 hm

/-- The stack is in the bytes a binding writes. -/
theorem stk_off {al : List UInt64} {E : Env} {W : UInt64 → Prop} {p : Gp} {c : Bc} {fs : UInt64} {M M' : Nat → UInt8} {ks : List UInt64} (s : Bind.Stk al c M ks) (h : BsF al E W p c fs M) (hl : ks.length ≤ 100)
    (hM : ∀ y : UInt64, Zb al c y → M' y.toNat = M y.toNat) : Bind.Stk al c M' ks := by
  have k : ∀ {a : UInt64} {n : Nat}, (∀ i : Nat, i < n → Zb al c (a + i.toUInt64)) → readZ M' a n = readZ M a n := fun hw => readZ_congr fun i hi => hM _ (hw i hi)
  have x2 := h.ex2; have f2 := h.f2; have cw1 := h.cw1
  have e1 : (c.f0 + 268438608).toNat = c.f0.toNat + 268438608 := nt_add (by show _ + 268438608 < _; omega)
  have e2 : (c.f0 + 268438616).toNat = c.f0.toNat + 268438616 := nt_add (by show _ + 268438616 < _; omega)
  refine ⟨(k fun i hi => .inl (rg (n := 8) ?_ ?_ ?_ (by decide) i hi)).trans s.nx, (k fun i hi => .inl (rg (n := 8) ?_ ?_ ?_ (by decide) i hi)).trans s.dp, s.ents.keep fun i hi => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have e : (UInt64.ofNat (c.ex.toNat / 2 + 16 * i)).toNat = c.ex.toNat / 2 + 16 * i := ofN (by omega)
    exact k fun j hj => .inr (.inl (rg (n := 8) (by omega) (by omega) (by omega) (by decide) j hj))
  · refine (k fun i hi => ?_).trans (s.cnt a ha)
    obtain rfl : i = 0 := by omega
    exact .inr (.inr (.inl ⟨a, ha, UInt64.add_zero _⟩))
  · obtain ⟨q1, q2, -⟩ := h.sl_ a
    obtain ⟨t1, t2⟩ := h.nk_ a
    have cw2 := h.cw2
    rw [k fun i hi => .inr (.inl (rg (n := 2) (by omega) (by omega) (by omega) (by decide) i hi)), k fun i hi => .inr (.inr (.inr (rg (n := 8) (by omega) (by omega) (by omega) (by decide) i hi)))]
    exact s.nm a ha

section
variable {M M' : Nat → UInt8} {va vl : UInt64}
/-- **The store guard and the cards let the code write anywhere in the heap.** -/
theorem Sys.Room.grd (hS : S.Ok) (h : (∀ a : UInt64, S.Hb a → ∀ j κ, CardIn (S.Y.env j κ).G M a) ∧ ∀ k, Mvmproof.read64 M (S.Y.fs k + selfA) = 0 ∨ Mvmproof.read64 M (S.Y.fs k + ssSize) = 0)
    {i j : ι} {κ : Nat → Ans} (hM : ∀ y : UInt64, S.Y.O y → ¬ CcW (S.Y.fs j) y → ¬ S.W j y → M' y.toNat = M y.toNat) {y : UInt64} (hy : S.Hb y) (t v : UInt64) :
    CardIn (S.Y.env i κ).G M' y ∧ Guarded (S.Y.env i κ) M' (S.Y.fs j) (guardLets M' (S.Y.fs j) t v = true) := by
  refine ⟨(h.1 y hy i κ).congr fun b hb => ?_, .inr ⟨fun b hb i hi => Lay.env_O.mpr (hS.gw j b hb i hi).1, ?_⟩⟩
  · rw [← readZ_8, ← readZ_8]
    refine readZ_congr fun i hi => ?_
    obtain ⟨h0, h1, h2⟩ := hS.cfg b hb i hi
    exact hM _ h0 (h1 j) fun q => q.1.elim h2 fun ⟨k', h'⟩ => h1 k' h'
  · have rd : ∀ b ∈ guardWords, Mvmproof.read64 M' (S.Y.fs j + b) = Mvmproof.read64 M (S.Y.fs j + b) := fun b hb => by
      rw [← readZ_8, ← readZ_8]
      refine readZ_congr fun i hi => ?_
      obtain ⟨h0, h1, h2, h3, -⟩ := hS.gw j b hb i hi
      refine hM _ h0 (h1 j) fun q => q.1.elim (fun v => ?_) fun ⟨k', h'⟩ => h1 k' h'
      rcases v with v | v | v
      · exact h2 v
      · exact h3 (hS.old v).1
      · exact h3 (hS.new v)
    rcases h.2 j with q | q
    · exact guardLets_main ((rd _ (by simp [guardWords])).trans q)
    · exact guardLets_free ((rd _ (by simp [guardWords])).trans q)

end

namespace Entry

/-- The instructions of `%co-entry`'s middle that are followed, at their places. -/
structure MidFn (F : Fn) : Prop where
  rows : Holds F rowsP
  head : Holds F Mid.headP
  arm : Holds F Mid.armP
  out : Holds F Mid.outP
  mvs : Holds F Mid.mvsP
  fns : Holds F Mid.fnsP

/-- The keys on the binding stack in the body, the last bound first. -/
def bound : List UInt64 := unbinds.map (·.key)

/-- A coroutine's binding stack is where it was made, and nobody logs bindings. -/
structure Bs (S : Sys ι) (j : ι) (c : Bc) (κ : Nat → Ans) (M : Nat → UInt8) : Prop where
  bs : BsF keys (S.Y.env j κ) (S.W j) (S.gp j) c (S.Y.fs j) M
  lg : Wd (S.Y.env j κ) (S.W j) (S.Y.fs j) M 268438880 1 0

/-- What the collector goes by of `j`'s bindings is right with up to 100 of them, on the stack that `c` says. -/
def BdOk (S : Sys ι) (j : ι) (c : Bc) : Prop :=
  ∀ (M : Nat → UInt8) (n : Nat), n ≤ 100 → readZ M (c.f0 + 268438616) 8 = UInt64.ofNat (2 * n) → readZ M (c.f0 + 268438624) 8 = c.ex → S.Bd j M
theorem BdOk.of {j : ι} {c : Bc} {κ : Nat → Ans} {M : Nat → UInt8} {ks : List UInt64} (h : BdOk S j c) (b : Bs S j c κ M) (st : Bind.Stk keys c M ks) (hl : ks.length ≤ 100) : S.Bd j M :=
  h M _ hl st.dp b.bs.exw.eq

/-- What a coroutine finds when it starts: its binding stack empty, the specials it binds in the globals table, the cells of `*handler-clusters*` and `*per-computation-specials*`
in the cache. -/
structure Fresh (S : Sys ι) (j : ι) (c : Bc) (κ : Nat → Ans) (M : Nat → UInt8) : Prop extends Bs S j c κ M where
  st : Bind.Stk keys c M []
  sk : Sks keys (S.Y.env j κ) (S.W j) S.e.ob (S.Y.fs j) M
  hc : ∃ cl v, Gvc (S.Y.env j κ) (S.W j) (S.gp j) (S.Y.fs j) M 3047 kh cl v
  /-- `*per-computation-specials*` is NIL -/
  pv : ∃ cl, Gvc (S.Y.env j κ) (S.W j) (S.gp j) (S.Y.fs j) M 2903 kp cl nilWord

/-- The bytes of the word at `e`. -/
def El (e y : UInt64) : Prop := ∃ i : Nat, i < 8 ∧ y = e + i.toUInt64

/-- And the coroutine's element of `*co-fns*`: in none of its words. -/
theorem _root_.Mvmproof.Co.Sys.Ok.elz (hS : S.Ok) (j : ι) : Zok S j (El (S.el j)) := by
  refine ⟨⟨⟨fun y ⟨i, hi, e⟩ => .inr (.inl (e ▸ Sys.Vo.el hi)), fun a ha i hi q => ?_, fun _ _ y q ⟨i, hi, e⟩ => hS.bzh q (hS.old (e ▸ Sys.Vo.el hi)).1⟩, fun y ⟨i, hi, e⟩ q => (hS.bb q).2.2.1 (hS.old (e ▸ Sys.Vo.el hi)).1⟩, fun y ⟨i, hi, e⟩ _ => e ▸ Sys.Vo.el hi⟩
  obtain ⟨i', hi', e⟩ := q
  rcases ha.w0 with rfl | k
  · exact hS.ne j i hi i' hi' e
  · exact (hS.hb (hS.old (e ▸ Sys.Vo.el hi')).1).2.2.1 (k.v hS i hi)
/-- **`*co-fns*`** and the coroutine's place in it. -/
theorem _root_.Mvmproof.Co.Sys.All.fv (hS : S.Ok) {M : Nat → UInt8} {va vl : UInt64} (R : S.All M va vl) (j : ι) (κ : Nat → Ans) :
    ∃ cl L, Fv (S.Y.env j κ) S.gc (S.W j) (S.gp j) (S.Y.fs j) M (S.id j) cl S.e.vf L := by
  obtain ⟨cl, L, h, h5, hl⟩ := R.2.fns
  obtain ⟨c, d, e⟩ := h j κ
  have hb := hS.hb (hS.ob e.hp)
  have old : ∀ i : Nat, i < 8 → S.Hb (S.e.vf + shlW (S.id j) 2 + 7 + i.toUInt64) := fun i hi => (hS.old (Sys.Vo.el (S := S) (k := j) hi)).1
  refine ⟨cl, L,
    { gv := ⟨c, d, fun q => absurd (q ▸ e.tag) (by decide)⟩
      ob := ?_
      tag := e.tag
      hdr := e.hdr
      sub := h5
      hp := e.hp
      len := hl j
      wr := fun i hi => ⟨Lay.env_O.mpr (hS.hb (old i hi)).1, (hS.hb (old i hi)).2.1 j, fun _ => (hS.hb (old i hi)).2.2.2.1⟩
      st := fun g M' hM => by
        have := Sys.Room.grd hS (R.2.tabs g) (i := j) (j := j) (κ := κ) (M' := M') (fun y _ => hM y) (old 0 (by decide)) S.e.vf nilWord
        rwa [show ((0 : Nat).toUInt64) = 0 from rfl, UInt64.add_zero] at this }⟩
  unfold isObj
  rw [show (S.e.vf &&& 0xF) = 9 from e.tag]
  have : S.e.vf ≠ nilWord + 0x1008 := fun q => hb.2.2.2.2.2 (by rw [q]; decide)
  simpa using this

/-- The coroutine `j` in `%co-entry`, `n` slots of its frame known, `d` handlers of the frame's own armed, `h` its thread's before; the result `v` is in slot 2 and the bindings are those of `ks`.
What is left to do is the undoing, and that of the element `x` of `*co-fns*`; `l` is the log at the last entry. -/
structure Aft (S : Sys ι) (main j : ι) (h d n : Nat) (c : Bc) (ks : List UInt64) (κ : Nat → Ans) (s : Stt) (A : Act) (K : Nat → Bool) : Prop where
  hd : A.hd = h + d
  hd0 : A.hd0 = h
  sb : A.sb = S.sb j
  bs : Bs S j c κ A.s.mem
  st : Bind.Stk keys c A.s.mem ks
  ex : ∃ sg va vl k l, Fr A K n 0 sg va vl ∧ sg 0 = S.id j ∧ (72 < n → Nils sg) ∧ S.Vg (sg 2) ∧ S.Runs1 j (memAt κ s l) A.s.mem va vl ∧ SwOk S.Y S.P j κ s A.w ∧ LastE A.w l ∧ Entered S.P j κ s l ∧
    Resumed S j k A.s.mem ∧ S.live A.s.mem main ∧
    ∀ t M', t ≠ j → (∀ q : UInt64, ¬ CcW (S.Y.fs j) q → ¬ CcW (S.Y.fs t) q → ¬ Zb keys c q →
      M' q.toNat = Co.wrs (endW S.G S.c2 (S.id j) (sg 2) ++ trB S.G (S.id t)) (writeN A.s.mem (S.el j) nilWord 8) q.toNat) → S.Q S.e t M' va

/-- A run that ends in the middle and keeps the protocol. -/
def Stays (S : Sys ι) (P : Prog) (j : ι) (z : Nat) (κ : Nat → Ans) (s : Stt) (pc : Nat) (A : Act) (K : Nat → Bool) (R : Ends) : Prop :=
  Runs (S.Y.env j κ) P S.gc coEntry pc z A K R ∧ SwOk S.Y S.P j κ s R.log ∧ (∀ l, Entered S.P j κ s l → Lives S.P j l → R ≠ .off l) ∧ ∀ s' K' w, R = .stop .collect s' K' w → S.Full κ

/-- **What is asked of the user's function**, with `progv` and `handler-case` around it: instructions 13321 to 14073, the 68 specials bound and `*co-entry*`'s handler armed.
It ends the run (or switches away for good), or it comes to its end, the bindings on the stack again those it found, `e` how things are then.  It may not longjmp to `%co-entry`'s own handler (depth `h + 1`): what is there
(instruction 4911, then 22971 to 32027, an `unwind-protect`'s way of an error) undoes the bindings and longjmps again, and a coroutine has no handler further out. -/
def BodyOk (S : Sys ι) (P : Prog) (main j : ι) (z h : Nat) (c : Bc) : Prop :=
  ∀ κ s A K sg va vl, (∀ n, S.Y.Good j (κ n)) → Entered S.P j κ s [] → S.In j s.mem (s.reg 12) (s.reg 14) → (s.reg 4).toNat = S.Y.lo j + z → s.reg 4 = Mvmproof.read64 s.mem (S.G.save (S.id j) + 0) →
    Fr A K 208 0 sg va vl → sg 0 = S.id j → sg 1 = readZ s.mem (S.c2 + 7) 8 → sg 2 = nilWord → Nils sg → A.sb = S.sb j → A.w = [] → A.hd = h + 1 → A.hd0 = h →
    S.Runs1 j s.mem A.s.mem va vl → Bs S j c κ A.s.mem → Bind.Stk keys c A.s.mem bound →
    (∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zb keys c y → A.s.mem y.toNat = Co.wrs (begW S.G S.c2 (S.id j)) s.mem y.toNat) → va = s.reg 12 →
    (∃ R, Stays S P j z κ s 13321 A K R ∧ R.to ≠ some (h + 1)) ∨
    ∃ e A' K', (S.at e).Ok ∧ (∀ R, R.quits → Runs (S.Y.env j κ) P S.gc coEntry 14074 z A' K' R → Runs (S.Y.env j κ) P S.gc coEntry 13321 z A K R) ∧ Aft (S.at e) main j h 1 208 c bound κ s A' K'

theorem Fr.mem {A A' : Act} {K : Nat → Bool} (h : Fr A K k m sg va vl) (e1 : A'.stack = A.stack) (e2 : A'.slot = A.slot) (e3 : A'.s.reg = A.s.reg) : Fr A' K k m sg va vl :=
  ⟨e1.trans h.st, fun i hi => by rw [e2]; exact h.sl i hi, ⟨h.r17.1, by rw [e3]; exact h.r17.2⟩, ⟨h.r18.1, by rw [e3]; exact h.r18.2⟩, ⟨h.r19.1, by rw [e3]; exact h.r19.2⟩⟩

theorem Bs.keep {j : ι} {c : Bc} {κ : Nat → Ans} {M M' : Nat → UInt8} (h : Bs S j c κ M) (hM : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ S.W j y → M' y.toNat = M y.toNat) : Bs S j c κ M' :=
  ⟨h.bs.keep hM, h.lg.keep hM⟩

theorem Bs.cx {j : ι} {c : Bc} {κ : Nat → Ans} {M M0 : Nat → UInt8} {va vl : UInt64} (h : Bs S j c κ M) (md : (S.gp j).md = 2) (R : S.Runs1 j M0 M va vl) :
    Cx keys (S.Y.env j κ) S.gc (S.W j) S.G (S.gp j) c (S.Y.fs j) M := by
  have g := R.all.1 j j κ
  refine ⟨g.gi, ?_, h.bs, h.lg, g.cc⟩
  rcases g.gi.me with h' | h'
  · rcases h'.2 with h' | h' <;> (have := h'.1; omega)
  · exact h'

theorem k_kh : kh ∈ keys := List.mem_cons_self ..
theorem k_kf : kf ∈ keys := List.mem_cons_of_mem _ (List.mem_cons_self ..)

section
variable {P : Prog} {F : Fn} {main j : ι} {z h : Nat} {c : Bc} {κ : Nat → Ans} {s : Stt} {A : Act} {K : Nat → Bool}

/-- **From the last of the bindings undone to the end**: the element of `*co-fns*` cleared. -/
theorem fin_ok (hS : S.Ok) (H : Fns P) (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (HF : MidFn F) (hz : 8000 ≤ z) (hf : Fits coEntryN 0 z) (md : (S.gp j).md = 2) (zz : Zok S j (Zb keys c)) (bd : BdOk S j c)
    (a : Aft S main j h 0 3 c [] κ s A K) :
    ∃ A' K' va' vl' u v l k, (∀ R, Runs (S.Y.env j κ) P S.gc coEntry 32573 z A' K' R → Runs (S.Y.env j κ) P S.gc coEntry 32480 z A K R) ∧
      SwOk S.Y S.P j κ s A'.w ∧ LastE A'.w l ∧ Entered S.P j κ s l ∧ Between S j z (memAt κ s l) u v A' K' va' vl' ∧ S.Vg v ∧ Resumed S j k A'.s.mem ∧ S.live A'.s.mem main ∧
      ∀ t M', t ≠ j → (∀ q : UInt64, ¬ CcW (S.Y.fs j) q → ¬ CcW (S.Y.fs t) q → M' q.toNat = Co.wrs (endW S.G S.c2 (S.id j) v ++ trB S.G (S.id t)) A'.s.mem q.toNat) → S.Q S.e t M' va' := by
  obtain ⟨sg, va, vl, k, l, fr, s0, -, s2, R0, ok, le, en, rs, lv, hQ⟩ := a.ex
  obtain ⟨cl, L, fv⟩ := R0.all.fv hS j κ
  have ze := hS.elz j
  have fsb : A.sb.fs = S.Y.fs j := by rw [a.sb]; rfl
  have cx := a.bs.cx md R0
  rw [← fsb] at cx fv
  rw [← s0] at fv
  obtain ⟨A1, K1, f1, s1, m1, r1⟩ := fns_run hF hn H HF.fns hz cx a.st k_kf fv fr (by rw [s0]; exact hS.id j)
  rw [s0] at m1; rw [fsb] at m1
  have m1' : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ El (S.el j) y → A1.s.mem y.toNat = A.s.mem y.toNat := fun y h1 h2 =>
    (m1 y h1).trans (writeN_in (W := El (S.el j)) (fun i hi => ⟨i, hi, rfl⟩) h2)
  refine ⟨A1, K1, va, vl, sg 1, sg 2, l, k, r1, by rw [s1.w]; exact ok, by rw [s1.w]; exact le, en,
    ⟨⟨f1.st, hf, f1.r17, f1.r18, f1.r19⟩, s1.sb.trans a.sb, by rw [f1.sl 0 (by decide), s0], f1.sl 1 (by decide), f1.sl 2 (by decide), R0.area hS ze m1', hS.bdk (bd.of a.bs a.st (by decide)) fun y q h => m1' y (h j) fun ⟨i, hi, e⟩ => hS.bzh q (hS.old (e ▸ Sys.Vo.el hi)).1⟩, s2, rs.area hS ze m1', ze.live hS m1' lv,
    fun t M' ht hM => hQ t M' ht fun q q1 q2 _ => (hM q q1 q2).trans (wrs_pt (m1 q q1))⟩

/-- **Out of the body**: the handler disarmed, the 68 bindings undone. -/
theorem undo_ok (hS : S.Ok) (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (HF : MidFn F) (hb : BFns P) (hz : 8000 ≤ z) (md : (S.gp j).md = 2) (zz : Zok S j (Zb keys c))
    (a : Aft S main j h 1 208 c bound κ s A K) :
    ∃ A' K', (∀ R, R.quits → Runs (S.Y.env j κ) P S.gc coEntry 32480 z A' K' R → Runs (S.Y.env j κ) P S.gc coEntry 14074 z A K R) ∧ Aft S main j h 0 3 c [] κ s A' K' := by
  obtain ⟨sg, va, vl, k, l, fr, s0, ns, s2, R0, ok, le, en, rs, lv, hQ⟩ := a.ex
  have fsb : A.sb.fs = S.Y.fs j := by rw [a.sb]; rfl
  have cc : ∀ y, CcW A.sb.fs y → (S.Y.env j κ).O y := by rw [fsb]; exact (a.bs.cx md R0).cc
  obtain ⟨sg1, A1, K1, f1, g1, ⟨e1, e2, -, e4, e5⟩, m1, r1⟩ := out_run hF hn HF.out hz cc (by rw [fsb]; rfl) (by rw [a.hd, a.hd0]; omega) fr
  rw [fsb] at m1
  have R1 : S.Runs1 j (memAt κ s l) A1.s.mem va vl := R0.area hS zz fun y h _ => m1 y h
  have b1 := a.bs.keep fun y h _ => m1 y h
  have st1 : Bind.Stk keys c A1.s.mem bound := stk_off a.st a.bs.bs (by decide +kernel) fun y h => m1 y (((hS.O (zz.V y h)).2 j))
  have fs1 : A1.sb.fs = S.Y.fs j := by rw [e1, fsb]
  have cx1 := b1.cx md R1
  rw [← fs1] at cx1
  obtain ⟨A2, K2, f2, s2', st2, m2, r2⟩ := unbind_all hF hn HF.rows hb hz cx1 st1 f1 (fun i h1 h2 => by rw [g1 i (by omega)]; exact ns (by decide) i h1 h2)
  rw [fs1] at m2
  have fs2 : A2.sb.fs = S.Y.fs j := by rw [s2'.sb, fs1]
  obtain ⟨A3, K3, f3, s3, m3, r3⟩ := mvs_run (gc := S.gc) hF hn HF.mvs hz (E := S.Y.env j κ) (by rw [fs2, ← fsb]; exact cc) f2
  rw [fs2] at m3
  have mm : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zb keys c y → A3.s.mem y.toNat = A.s.mem y.toNat := fun y h1 h2 => (m3 y h1).trans ((m2 y h1 h2).trans (m1 y h1))
  have mw : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ S.W j y → A3.s.mem y.toNat = A.s.mem y.toNat := fun y h1 h2 => mm y h1 fun h => h2 (hS.VW (zz.V y h))
  have sl : ∀ i, i < 208 → sg1 i = sg i := g1
  have w3 : A3.w = A.w := s3.w.trans (s2'.w.trans e2)
  refine ⟨A3, K3, fun R q hR => r1 R q (r2 R (r3 R hR)),
    { hd := by rw [s3.hd, s2'.hd, e4, a.hd]; rfl
      hd0 := by rw [s3.hd0, s2'.hd0, e5, a.hd0]
      sb := s3.sb.trans (s2'.sb.trans (e1.trans a.sb))
      bs := a.bs.keep mw
      st := stk_off st2 (b1.keep (M' := A2.s.mem) fun y h1 h2 => m2 y h1 fun h => h2 (hS.VW (zz.V y h))).bs (by decide) fun y h => m3 y (((hS.O (zz.V y h)).2 j))
      ex := ⟨sg1, va, vl, k, l, f3.mono (by decide), (sl 0 (by decide)).trans s0, fun h => absurd h (by decide), by rw [sl 2 (by decide)]; exact s2, R0.area hS zz mm, by rw [w3]; exact ok, by rw [w3]; exact le, en,
        rs.area hS zz mm, zz.live hS mm lv, fun t M' ht hM => hQ t M' ht fun q q1 q2 q3 => ?_⟩ }⟩
  rw [hM q q1 q2 q3, sl 2 (by decide)]
  exact wrs_pt (writeN_pt (mm q q1 q3))

/-- **The middle of `%co-entry` does what is asked of it, if the user's function does.** -/
theorem mid_ok (hS : S.Ok) (H : Fns P) (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (HF : MidFn F) (hb : BFns P) (hz : 8000 ≤ z) (hh : h < 512) (md : (S.gp j).md = 2) (zz : ∀ e, (S.at e).Ok → Zok (S.at e) j (Zb keys c)) (bd : BdOk S j c)
    (fresh : ∀ (κ : Nat → Ans) (s : Stt), (∀ n, S.Y.Good j (κ n)) → S.In j s.mem (s.reg 12) (s.reg 14) → s.reg 4 = Mvmproof.read64 s.mem (S.G.save (S.id j) + 0) → Fresh S j c κ s.mem)
    (body : BodyOk S P main j z h c) : MidOk S P main j z h := by
  intro κ s A K va vl u hκ E I h4 h5 B w0 hd hd0 hm hu hva
  have zT := zz
  have zz : Zok S j (Zb keys c) := zz S.e hS
  have FR := fresh κ s hκ I h5
  have fsb : A.sb.fs = S.Y.fs j := by rw [B.sb]; rfl
  -- the beginning wrote two of the words
  have bW : ∀ q ∈ begW S.G S.c2 (S.id j), SwW S q.1 := by
    simp only [begW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.inr (.inr ⟨j, .inl rfl⟩), .inr (.inl rfl)⟩
  have mw : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ S.W j y → A.s.mem y.toNat = s.mem y.toNat := fun y h1 h2 =>
    (hm y h1).trans (wrs_in (W := S.V) (fun h => h2 (hS.VW h)) fun q hq => (bW q hq).v hS)
  have b0 : Bs S j c κ A.s.mem := FR.toBs.keep mw
  have st0 : Bind.Stk keys c A.s.mem [] := stk_off FR.st FR.bs (by decide) fun y h =>
    (hm y ((hS.O (zz.V y h)).2 j)).trans (wrs_in (W := fun y => ¬ Zb keys c y) (fun h' => h' h) fun q hq => zz.off _ (bW q hq))
  obtain ⟨cl, v, hc⟩ := FR.hc
  have cx0 := b0.cx md B.runs
  have cc := cx0.cc
  -- the first values
  let sg : Nat → UInt64 := fun i => if i = 0 then S.id j else if i = 1 then u else nilWord
  have f0 : Fr A K 3 0 sg va vl := ⟨B.st, fun i hi => by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact B.s0
    · exact B.s1
    · exact B.s2, B.r17, B.r18, B.r19⟩
  have hc := hc.keep mw
  rw [← fsb] at cx0 hc
  obtain ⟨sg1, A1, K1, f1, g1, n1, s1, m1, r1⟩ := head_run hF hn H HF.head hz cx0 st0 k_kh hc f0 (hS.id j)
  rw [fsb] at m1
  -- the saves
  have fs1 : A1.sb.fs = S.Y.fs j := by rw [s1.sb, fsb]
  have cx1 := (b0.keep fun y h _ => m1 y h).cx md (B.runs.area hS zz fun y h _ => m1 y h)
  have sk1 := (FR.sk.keep mw).keep fun y h _ => m1 y h
  rw [← fs1] at cx1 sk1
  obtain ⟨sg2, A2, K2, f2, g2, s2, m2, r2⟩ := save_all hF hn HF.rows H hb hz cx1 sk1 (stk_off st0 b0.bs (by decide) fun y h => m1 y ((hS.O (zz.V y h)).2 j)) f1 n1
  rw [fs1] at m2
  have fs2 : A2.sb.fs = S.Y.fs j := by rw [s2.sb, fs1]
  have n2 : Nils sg2 := fun i h1 h2 => by rw [g2 i h2]; exact n1 i h1 h2
  have m2' : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A2.s.mem y.toNat = A.s.mem y.toNat := fun y h => (m2 y h).trans (m1 y h)
  -- the handler
  obtain ⟨A3, K3, f3, s3, m3, r3⟩ := arm_run (P := P) (E := S.Y.env j κ) (gc := S.gc) hF hn HF.arm hz (by rw [fs2]; exact cc) f2
  rw [fs2] at m3
  have fs3 : A3.sb.fs = S.Y.fs j := by rw [s3.sb]; exact fs2
  have m3' : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A3.s.mem y.toNat = A.s.mem y.toNat := fun y h => (m3 y h).trans (m2' y h)
  have b3 := b0.keep fun y h _ => m3' y h
  have cx3 := b3.cx md (B.runs.area hS zz fun y h _ => m3' y h)
  rw [← fs3] at cx3
  -- the bindings
  obtain ⟨A4, K4, f4, s4, st4, m4, r4⟩ := bind_all hF hn HF.rows hb hz cx3 (stk_off st0 b0.bs (by decide) fun y h => m3' y ((hS.O (zz.V y h)).2 j)) f3 n2
  rw [fs3] at m4
  have mz : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zb keys c y → A4.s.mem y.toNat = A.s.mem y.toNat := fun y h1 h2 => (m4 y h1 h2).trans (m3' y h1)
  have h2d : A2.hd = h := by rw [s2.hd, s1.hd, hd]
  have h2d0 : A2.hd0 = h := by rw [s2.hd0, s1.hd0, hd0]
  have w2 : A2.w = [] := by rw [s2.w, s1.w, w0]
  have sb2 : A2.sb = S.sb j := by rw [s2.sb, s1.sb, B.sb]
  have gs : ∀ i, i < 3 → sg2 i = sg i := fun i hi => (g2 i (by omega)).trans (g1 i hi)
  have ha : F.body[4910]? = some .setjmp := HF.arm (4910, _) (List.mem_singleton.mpr rfl) 0 _ rfl
  have ft2 : Fits F.n A2.stack.length z := by rw [f2.st, hn]; exact B.fit
  have h512 : A2.hd < 512 := by omega
  have go : ∀ {R}, (R.to ≠ some (h + 1)) → Runs (S.Y.env j κ) P S.gc coEntry 13321 z A4 K4 R → Runs (S.Y.env j κ) P S.gc coEntry 107 z A K R := fun n hR =>
    r1 _ (r2 _ (.setjmp hF ft2 ha (by rw [fs2]; rfl) h512 (r3 _ (r4 _ hR)) (by rw [h2d]; exact n)))
  have qn : ∀ {R : Ends}, R.quits → R.to ≠ some (h + 1) := fun q => by rw [q.to]; nofun
  rcases body κ s A4 K4 sg2 va _ hκ E I h4 h5 f4 (gs 0 (by decide)) ((gs 1 (by decide)).trans hu) (gs 2 (by decide)) n2 (by rw [s4.sb, s3.sb]; exact sb2) (by rw [s4.w, s3.w]; exact w2)
      (by rw [s4.hd, s3.hd]; show A2.hd + 1 = _; rw [h2d]) (by rw [s4.hd0, s3.hd0]; exact h2d0) (B.runs.area hS zz mz) (b0.keep fun y h1 h2 => mz y h1 fun h => h2 (hS.VW (zz.V y h))) st4
      (fun y h1 h2 => (mz y h1 h2).trans (hm y h1)) hva with ⟨R, ⟨q1, q2, q3⟩, q4⟩ | ⟨e, A5, K5, hT, r5, a5⟩
  · exact .inl ⟨R, go q4 q1, q2, q3⟩
  · obtain ⟨A6, K6, r6, a6⟩ := undo_ok (S := S.at e) hT hF hn HF hb hz md (zT e hT) a5
    obtain ⟨A7, K7, va', vl', u', v', l, k, r7, rest⟩ := fin_ok (S := S.at e) hT H hF hn HF hz B.fit md (zT e hT) bd a6
    exact .inr ⟨e, A7, K7, va', vl', u', v', l, k, hT, fun R q hR => go (qn q) (r5 R q (r6 R q (r7 R hR))), rest⟩
end
end Entry
end Mvmproof.Co
