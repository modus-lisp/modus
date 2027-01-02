import Mvmproof.Proofs.CollSwapSt
import Mvmproof.Proofs.CollRootsAll
import Mvmproof.Proofs.CollFull
import Mvmproof.Proofs.CollEntryRun

/-!
# What a program has in its frames and in its region does not matter

The collection asks a lot of memory (`Rcx.All`, `Rcx.Fin0`, `EntR`), and all of it is about words of a few kinds: those that it finds its way by, which stay (`K`), the objects and the marks.
In the other places, the slots of a stack, the fields of a cons in another thread's region, there may be any bytes at all: a word that is scanned is one that points to an object or it is left alone.

`Rcx.Vary C V M'`: memory `M'` differs from `C`'s only where `V` is, and that is no such place.  Then all that is asked of `C` is so of `C` with this memory, and the roots are the same places.
So one heap with one proof stands for all heaps that differ in what the other threads have stored.
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Hosted] [Oth]

omit [Gca] [Oth] in
/-- The same with other memory. -/
@[reducible] def Rcx.va' (C : Rcx) (M' : Nat → UInt8) : Rcx := { C with M0 := M' }

structure Rcx.Vary (C : Rcx) (V : Nat → Prop) (M' : Nat → UInt8) : Prop where
  a : ∀ y, ¬ V y → M' y = C.M0 y
  /-- none of the words that stay, of the objects or of the marks -/
  k : ∀ y, V y → ¬ C.K y
  h : ∀ y, V y → ¬ C.G.H y ∧ ¬ C.G.In y
  /-- nor a word whose being 0 is asked for though others write it -/
  z : ∀ a, Oth.Z a → ∀ i : Nat, i < 8 → ¬ V (a + i.toUInt64).toNat
  /-- nor the first word of an object in a region that is no cons -/
  hd : ∀ c, C.G.pb ≤ c → c < C.G.pe → c % 16 = 0 → bitAt C.M0 C.G.b C.G.pb c = true → bitAt C.M0 C.G.c C.G.pb c = false → c + 8 ≤ 2 ^ 64 ∧ ∀ y, c ≤ y → y < c + 8 → ¬ V y
  /-- what it points to now can be reached, and is no word that others read -/
  rp : ∀ c, C.D c → ∀ x k, Isp C.G C.M0 (read64 M' (UInt64.ofNat c)) x k → C.G.P x k ∧ ∀ i, i < 8 → ¬ Oth.R (c + i)
  d88 : read64 M' 0x10000D88 = C.r 0x10000D88

namespace Rcx.Vary
variable {C : Rcx} {V : Nat → Prop} {M' : Nat → UInt8} {s0 a : UInt64} {w e : UInt64} {c x : Nat} {k : Bool}

theorem ka (h : C.Vary V M') {y : Nat} (q : C.K y) : M' y = C.M0 y := h.a y fun v => h.k y v q
theorem r (h : C.Vary V M') (q : C.Kw a) : read64 M' a = read64 C.M0 a := read64_agree fun i hi => h.ka (q i hi)
theorem ha (h : C.Vary V M') {y : Nat} (q : C.G.H y) : M' y = C.M0 y := h.a y fun v => (h.h y v).1 q
theorem ia (h : C.Vary V M') {y : Nat} (q : C.G.In y) : M' y = C.M0 y := h.a y fun v => (h.h y v).2 q

/-! ## Marks and objects -/

theorem bit (h : C.Vary V M') (k : Bool) (h1 : C.G.pb ≤ x) (h2 : x < C.G.pe) : bitAt M' (C.G.base k) C.G.pb x = bitAt C.M0 (C.G.base k) C.G.pb x := by
  exact bitAt_agree k h1 h2 fun _ q => h.ia q
theorem sta (h : C.Vary V M') (o : C.G.Ok) : Sta C.G M' x k ↔ Sta C.G C.M0 x k := by
  have q : C.G.F x → bitAt M' C.G.b C.G.pb x = bitAt C.M0 C.G.b C.G.pb x ∧ bitAt M' C.G.c C.G.pb x = bitAt C.M0 C.G.c C.G.pb x := fun f =>
    have c := o.cov x f.h; ⟨h.bit false c.1 c.2, h.bit true c.1 c.2⟩
  exact ⟨fun s => ⟨s.al, s.src, (q s.src).1 ▸ s.start, (q s.src).2 ▸ s.kind⟩, fun s => ⟨s.al, s.src, (q s.src).1.trans s.start, (q s.src).2.trans s.kind⟩⟩
theorem isp (h : C.Vary V M') (o : C.G.Ok) : Isp C.G M' w x k ↔ Isp C.G C.M0 w x k := by
  have q : C.G.F x → bitAt M' C.G.b C.G.pb x = bitAt C.M0 C.G.b C.G.pb x ∧ bitAt M' C.G.c C.G.pb x = bitAt C.M0 C.G.c C.G.pb x := fun f =>
    have c := o.cov x f.h; ⟨h.bit false c.1 c.2, h.bit true c.1 c.2⟩
  exact ⟨fun s => ⟨s.tag, s.adr, s.lt, s.src, (q s.src).1 ▸ s.start, (q s.src).2 ▸ s.kind⟩, fun s => ⟨s.tag, s.adr, s.lt, s.src, (q s.src).1.trans s.start, (q s.src).2.trans s.kind⟩⟩
/-- A word of an object. -/
theorem wrd (h : C.Vary V M') (o : C.Ok) (s : Sta C.G C.M0 x k) {i : Nat} (hi : 8 * i < szs C.M0 x k) : read64 M' (UInt64.ofNat (x + 8 * i)) = read64 C.M0 (UInt64.ofNat (x + 8 * i)) := by
  have n := szs16 C.M0 x k
  have t : ∀ j, j < 8 → C.G.H (x + 8 * i + j) := fun j hj => by
    have := (o.wf.all s (8 * i + j) (by omega)).h; rwa [← Nat.add_assoc] at this
  have := (o.ok.cov _ (t 7 (by decide))).2
  have := o.ok.bm.pe
  exact rd_agree (by omega) fun b h1 h2 => h.ha (by have := t (b - (x + 8 * i)) (by omega); rwa [show x + 8 * i + (b - (x + 8 * i)) = b by omega] at this)
theorem fst_ (h : C.Vary V M') (o : C.Ok) (s : Sta C.G C.M0 x k) : read64 M' (UInt64.ofNat x) = read64 C.M0 (UInt64.ofNat x) :=
  h.wrd o s (i := 0) (by have := o.wf.big s; omega)
theorem siz (h : C.Vary V M') (o : C.Ok) (s : Sta C.G C.M0 x k) : szs M' x k = szs C.M0 x k := by unfold szs; rw [h.fst_ o s]
theorem cps (h : C.Vary V M') (o : C.Ok) {L : List Ob} {p : Nat} (q : Cps C.G M' L p) : Cps C.G C.M0 L p :=
  ⟨q.lay, fun o' m => have s := (h.sta o.ok).mp (q.src o' m).1; ⟨s, (q.src o' m).2.trans (h.siz o s)⟩, q.nd, q.ins⟩
/-- If all that is there fits, it does so too. -/
theorem over (h : C.Vary V M') (o : C.Ok) (n : ¬ C.Over) : ¬ (C.va' M').Over := fun ⟨L, p, a, b⟩ => n ⟨L, p, h.cps o a, b⟩

theorem wf (h : C.Vary V M') (o : C.Ok) : Wf C.G M' C.top where
  obj x k s := by have s := (h.sta o.ok).mp s; rw [h.siz o s]; exact o.wf.obj x k s
  dj x k y j s t n := by have s := (h.sta o.ok).mp s; have t := (h.sta o.ok).mp t; rw [h.siz o s, h.siz o t]; exact o.wf.dj x k y j s t n
  fw x k s := by have s := (h.sta o.ok).mp s; rw [h.fst_ o s]; exact o.wf.fw x k s
  clr k z h1 h2 := by
    have c := o.ok.cov z (.inr (.inl ⟨h1, h2⟩))
    rw [h.bit k c.1 c.2]; exact o.wf.clr k z h1 h2
  hi := o.wf.hi
  cl x k s p l i hi y j q := by
    have s := (h.sta o.ok).mp s
    rw [h.siz o s] at hi; rw [h.fst_ o s] at l; rw [h.wrd o s hi] at q
    exact o.wf.cl x k s p l i hi y j ((h.isp o.ok).mp q)
  room L p q := o.wf.room L p (h.cps o q)
  lt := o.wf.lt

theorem own (h : C.Vary V M') (o : C.Ok) (A : C.G.At C.M0) : rgn M' = rgn C.M0 ∧ arW M' = arW C.M0 ∧ C.G.At M' := At.keep A fun a _ q => h.ka (o.own a q)
theorem ok (h : C.Vary V M') (o : C.Ok) (A : C.G.At C.M0) : (C.va' M').Ok where
  ok := o.ok
  wf := h.wf o
  fit := o.fit
  kp := o.kp
  own a q := o.own a (by
    have e := h.own o A
    have q : Own C.G M' a := q
    unfold Own at q ⊢; rwa [e.1, e.2.1] at q)
  gs := o.gs
  rt := o.rt
  rp c d x k q := (h.rp c d x k ((h.isp o.ok).mp q)).1
  xs := o.xs
  xw := o.xw
  kO := o.kO
  rO := o.rO
  rR c d x k q := (h.rp c d x k ((h.isp o.ok).mp q)).2
  xO := o.xO
theorem stk (h : C.Vary V M') (o : C.Ok) (A : C.G.At C.M0) {sp : UInt64} {n : Nat} (s : C.G.Stk C.M0 sp n) : C.G.Stk M' sp n := by
  have e := h.own o A
  exact ⟨s.fit, s.heap, s.bm, s.low, by rw [e.1]; exact s.rgn, by rw [e.2.1]; exact s.arw, s.gsw, s.own, s.hbO, s.lowO, by rw [e.1]; exact s.rgnO, by rw [e.2.1]; exact s.arwO, s.gswO⟩

/-! ## The ways to the roots -/

theorem hb (h : C.Vary V M') (q : C.HfOk w) : (C.va' M').hb w = C.hb w := by
  unfold Rcx.hb; split
  · rename_i e; rw [show (C.va' M').r 0x10000D60 = C.r 0x10000D60 from h.r (q.d e)]
  · rfl
theorem hn (h : C.Vary V M') (q : C.HfOk w) : (C.va' M').hn (C.hb w) = C.hn (C.hb w) := by
  unfold Rcx.hn; split
  · rfl
  · rename_i e; rw [show (C.va' M').r _ = C.r _ from h.r (q.c e)]
theorem hfo (h : C.Vary V M') (q : C.HfOk w) : (C.va' M').HfOk w := by
  refine ⟨q.d, ?_, ?_⟩
  · rw [h.hb q]; exact q.c
  · rw [h.hb q, h.hn q]; exact q.s
theorem hf (h : C.Vary V M') (q : C.HfOk w) : (C.va' M').HF w c ↔ C.HF w c := by
  unfold Rcx.HF; rw [h.hb q, h.hn q]
  by_cases p : 0 < C.hn (C.hb w)
  · rw [show (C.va' M').hs (C.hb w) = C.hs (C.hb w) by unfold Rcx.hs; rw [show (C.va' M').r _ = C.r _ from h.r (q.s p)]]
  · exact ⟨fun ⟨i, a, _⟩ => absurd a (by omega), fun ⟨i, a, _⟩ => absurd a (by omega)⟩
theorem mn (h : C.Vary V M') (q : C.Kw (w + 0x10000090)) : (C.va' M').mn w = C.mn w := by unfold Rcx.mn; rw [show (C.va' M').r _ = C.r _ from h.r q]
theorem mv (h : C.Vary V M') (q : C.Kw (w + 0x10000090)) : (C.va' M').MV w c ↔ C.MV w c := by unfold Rcx.MV; rw [h.mn q]

/-- This thread's. -/
theorem aok (h : C.Vary V M') (o : C.Ok) (A : C.G.At C.M0) (q : C.AOk s0) : (C.va' M').AOk s0 ∧ ∀ c, (C.va' M').RA s0 c ↔ C.RA s0 c := by
  have e1 : (C.va' M').r (C.bp + 18446744073709551592) = C.r _ := h.r (q.f1 Hosted.no)
  have e2 : (C.va' M').r (C.bp + 18446744073709551568) = C.r _ := h.r (q.f2 Hosted.no)
  have e3 : (C.va' M').r (C.r (C.bp + 18446744073709551568) + 120) = C.r _ := h.r (q.se Hosted.no)
  have e4 : (C.va' M').r (C.z.1 + 0x10000C30) = C.r _ := h.r q.w
  have g : rgn M' = rgn C.M0 := (h.own o A).1
  have e5 : (C.va' M').r (rgn C.M0 + 40) = C.r _ := h.r q.rs.1
  have e6 : (C.va' M').sE = C.sE := by
    have n : ∀ a b : UInt64, (if bareM = true then a else b) = b := fun _ _ => ite_eq_right (by rw [Hosted.no]; exact Bool.noConfusion)
    unfold Rcx.sE; rw [n, n]; show (C.va' M').r ((C.va' M').r (C.bp + 18446744073709551568) + 120) = _; rw [e2, e3]
  refine ⟨⟨q.f1, q.f2, by rw [e1]; exact q.on, by rw [e2]; exact q.se, by rw [g]; exact q.rs, by rw [g, e5, e6]; exact q.s0, q.w, by rw [e4]; exact q.mv, by rw [e4]; exact fun hb => h.hfo (q.hf hb)⟩, fun c => ?_⟩
  unfold Rcx.RA
  rw [e4, e6, h.mv q.mv, h.hf (q.hf Hosted.no)]

/-- A stopped thread's. -/
theorem tok (h : C.Vary V M') {r : UInt64} (q : C.TOk r) : (C.va' M').TOk r ∧ ((C.va' M').TR r c ↔ C.TR r c) := by
  have e1 : (C.va' M').tw r = C.tw r := h.r q.w
  have e2 : (C.va' M').r (r + 112) = C.r _ := h.r q.sp
  have e3 : (C.va' M').r (r + 120) = C.r _ := h.r q.tp
  have e4 : (C.va' M').r (C.tw r + 0x100050C0) = C.r _ := h.r q.c
  refine ⟨⟨q.w, q.sp, q.tp, by rw [e1]; exact q.c, by rw [e1, e4]; exact q.c', by rw [e1]; exact q.mv, by rw [e1]; exact h.hfo q.hf⟩, ?_⟩
  have e5 : (C.va' M').te r = C.te r := by
    unfold Rcx.te; rw [e1, e2, e3, e4]
    by_cases z : C.r (C.tw r + 0x100050C0) = 0
    · rw [ite_eq_right fun a => a.1 z, ite_eq_right fun a => a.1 z]
    · rw [show (C.va' M').r (C.tw r + 0x100050C8) = C.r _ from h.r (q.c' z)]
  unfold Rcx.TR; rw [e1, e2, e5, h.mv q.mv, h.hf q.hf]

/-- A region is gone through in the same steps. -/
theorem skp (h : C.Vary V M') {a e : Nat} (q : C.GOk a e) (h1 : a ≤ c) (h2 : c < e) : Skp C.G M' e c ↔ Skp C.G C.M0 e c := by
  have b : ∀ k x, a ≤ x → x < e → bitAt M' (C.G.base k) C.G.pb x = bitAt C.M0 (C.G.base k) C.G.pb x := fun k x a b => h.bit k (q.cov x a b).1.1 (q.cov x a b).1.2
  have b0 := b false c h1 h2; have b1 := b true c h1 h2
  have e0 : c % 16 = 0 → bitAt C.M0 C.G.b C.G.pb c = true → bitAt C.M0 C.G.c C.G.pb c = false → read64 M' (UInt64.ofNat c) = read64 C.M0 (UInt64.ofNat c) := fun x y z => by
    have := h.hd c (q.cov c h1 h2).1.1 (q.cov c h1 h2).1.2 x y z
    exact rd_agree this.1 fun b i j => h.a b (this.2 b i j)
  have nx : ∀ M, c + szs M c false < e → bitAt M' C.G.b C.G.pb (c + szs M c false) = bitAt C.M0 C.G.b C.G.pb (c + szs M c false) := fun M l => b false _ (by omega) l
  constructor
  · rintro ⟨l, t⟩
    have s := b0.symm.trans l.start; have k := b1.symm.trans l.kind
    have E := e0 l.al s k
    have z : szs M' c false = szs C.M0 c false := by unfold szs; rw [E]
    exact ⟨⟨l.al, s, k, E ▸ l.leaf⟩, by rw [z] at t; exact t.imp_right fun t => ⟨t.1, (nx _ t.1).symm.trans t.2⟩⟩
  · rintro ⟨l, t⟩
    have E := e0 l.al l.start l.kind
    have z : szs M' c false = szs C.M0 c false := by unfold szs; rw [E]
    exact ⟨⟨l.al, b0.trans l.start, b1.trans l.kind, E ▸ l.leaf⟩, by rw [z]; exact t.imp_right fun t => ⟨t.1, (nx _ t.1).trans t.2⟩⟩
theorem szl (h : C.Vary V M') {a e : Nat} (q : C.GOk a e) (h1 : a ≤ c) (h2 : c < e) (s : Skp C.G C.M0 e c) : szs M' c false = szs C.M0 c false := by
  have := h.hd c (q.cov c h1 h2).1.1 (q.cov c h1 h2).1.2 s.1.al s.1.start s.1.kind
  unfold szs; rw [rd_agree this.1 fun b i j => h.a b (this.2 b i j)]
theorem wlk (h : C.Vary V M') {a e : Nat} (q : C.GOk a e) {w : Nat} : Wlk C.G M' e a w ↔ Wlk C.G C.M0 e a w := by
  have f : ∀ {c}, Wlk C.G M' e c w → a ≤ c → Wlk C.G C.M0 e c w := fun {c} u => by
    induction u with
    | here l s => exact fun g => .here l fun t => s ((h.skp q g l).mpr t)
    | word l s _ ih => exact fun g => .word l (fun t => s ((h.skp q g l).mpr t)) (ih (by omega))
    | over l s _ ih =>
      intro g
      have s := (h.skp q g l).mp s
      have z := h.szl q g l s
      rw [z] at ih; exact .over l s (ih (by omega))
  have g : ∀ {c}, Wlk C.G C.M0 e c w → a ≤ c → Wlk C.G M' e c w := fun {c} u => by
    clear f
    induction u with
    | here l s => exact fun g => .here l fun t => s ((h.skp q g l).mp t)
    | word l s _ ih => exact fun g => .word l (fun t => s ((h.skp q g l).mp t)) (ih (by omega))
    | over l s _ ih =>
      intro g
      have z := h.szl q g l s
      exact .over l ((h.skp q g l).mpr s) (by rw [z]; exact ih (by omega))
  exact ⟨fun u => f u (Nat.le_refl _), fun u => g u (Nat.le_refl _)⟩
theorem gok (h : C.Vary V M') (o : C.Ok) {a e : Nat} (q : C.GOk a e) : (C.va' M').GOk a e where
  a8 := q.a8
  e8 := q.e8
  hi := q.hi
  cov := q.cov
  hd c h1 h2 al s k x j i := by
    have v := (q.cov c h1 h2).1
    have s := (h.bit false v.1 v.2).symm.trans s; have k := (h.bit true v.1 v.2).symm.trans k
    have E := h.hd c v.1 v.2 al s k
    have i : Isp C.G M' (read64 M' (UInt64.ofNat c)) x j := i
    rw [rd_agree E.1 fun b i j => h.a b (E.2 b i j)] at i
    exact q.hd c h1 h2 al s k x j ((h.isp o.ok).mp i)
  cO := q.cO

/-- The other threads' stacks and regions. -/
theorem rz (h : C.Vary V M') (q : C.Kz a) : read64 M' a = read64 C.M0 a := q.elim h.r fun q => read64_agree fun i hi => h.a _ (h.z a q.1 i hi)
theorem bok (h : C.Vary V M') (o : C.Ok) (q : C.BOk) : (C.va' M').BOk ∧ (C.va' M').tb = C.tb ∧ (C.va' M').cb = C.cb ∧ ∀ c, (C.va' M').RO c ↔ C.RO c := by
  have tb : (C.va' M').tb = C.tb := h.r q.tb
  have me : (C.va' M').r (C.bp + 18446744073709551600) = C.r _ := h.r q.me
  have cb : (C.va' M').r (C.tb + 88) = C.r _ := h.r q.cb
  have sN : (C.va' M').sN = C.sN := by unfold Rcx.sN; rw [tb, show (C.va' M').r (C.tb + 248) = C.r _ from h.r q.n]
  have sl : ∀ i, (C.va' M').sl i = C.sl i := fun i => by unfold Rcx.sl; rw [tb]
  have sc : ∀ i, (C.va' M').sc i = C.sc i := fun i => by unfold Rcx.sc; rw [tb, cb]
  have n : (C.va' M').r (C.tb + 96) = C.r _ := h.r q.c
  have ar : (C.va' M').r (C.tb + 136) = C.r _ := h.r q.ar
  refine ⟨⟨q.tb, q.me, q.w, q.w64, by rw [tb]; exact q.n, by rw [sN]; exact q.n56, fun i hi => ?_, by rw [tb]; exact q.c, by rw [tb, n]; exact q.c56, by rw [tb]; exact q.cb, fun i hi => ?_, by rw [tb]; exact q.ar, ?_⟩, tb, ?_, fun c => ?_⟩
  · rw [sN] at hi; rw [me, sl]
    refine (q.sl i hi).imp_right fun ⟨a, b⟩ => ⟨a.imp_right fun ⟨x, y, z⟩ => ⟨x, by rw [h.rz a]; exact y, z⟩, ?_⟩
    rw [show (C.va' M').r (C.sl i + 104) = C.r _ from h.rz a]
    refine b.imp_right fun ⟨a, b⟩ => ⟨a, ?_⟩
    rw [show (C.va' M').r (C.sl i + 112) = C.r _ from h.r a]
    exact b.imp_right fun ⟨a, b⟩ => ⟨(h.tok (c := 0) a).1, b⟩
  · rw [tb, n] at hi; rw [sc]
    obtain ⟨a, b, c, d⟩ := q.sc i hi
    refine ⟨a, b, c, ?_⟩
    rw [show (C.va' M').r (C.sc i) = C.r _ from h.r a, show (C.va' M').r (C.sc i + 48) = C.r _ from h.r b, show (C.va' M').r (C.sc i + 16) = C.r _ from h.r c]
    exact d.imp_right (·.imp_right (·.imp_right (h.gok o)))
  · rw [tb, ar, cb]
    refine q.on.imp_right fun ⟨a, b, c⟩ => ⟨a, b, ?_⟩
    rw [show (C.va' M').r (C.r (C.tb + 88) + 48128) = C.r _ from h.r a, show (C.va' M').r (C.r (C.tb + 88) + 48136) = C.r _ from h.r b]
    exact c.imp_right (h.gok o)
  · unfold Rcx.cb; rw [tb, cb]
  have r1 : (C.va' M').RB 0 c ↔ C.RB 0 c := by
    unfold Rcx.RB; rw [sN]
    refine exists_congr fun k => and_congr_right fun _ => and_congr_right fun hk => ?_
    unfold Rcx.RB1; rw [me, sl]
    refine and_congr_right fun n => ?_
    obtain ⟨a, b⟩ := (q.sl k hk).resolve_left n
    rw [show (C.va' M').r (C.sl k + 104) = C.r _ from h.rz a]
    refine and_congr_right fun n => ?_
    obtain ⟨a, b⟩ := b.resolve_left n
    rw [show (C.va' M').r (C.sl k + 112) = C.r _ from h.r a]
    exact and_congr_right fun n => (h.tok (b.resolve_left n).1).2
  have r2 : (C.va' M').RC 0 c ↔ C.RC 0 c := by
    unfold Rcx.RC; rw [tb, n]
    refine exists_congr fun k => and_congr_right fun _ => and_congr_right fun hk => ?_
    obtain ⟨a, b, c', d⟩ := q.sc k hk
    unfold Rcx.RC1; rw [sc]
    rw [show (C.va' M').r (C.sc k) = C.r _ from h.r a, show (C.va' M').r (C.sc k + 48) = C.r _ from h.r b, show (C.va' M').r (C.sc k + 16) = C.r _ from h.r c']
    refine and_congr_right fun n1 => and_congr_right fun n2 => ?_
    rcases d with d | d | d | d
    · exact absurd d n1
    · have l := Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp d)
      exact ⟨fun w => absurd w.inv.1 l, fun w => absurd w.inv.1 l⟩
    · exact absurd d n2
    · exact h.wlk d
  have r3 : (C.va' M').RL c ↔ C.RL c := by
    unfold Rcx.RL; rw [tb, ar, cb]
    refine and_congr_right fun n => ?_
    obtain ⟨a, b, d⟩ := q.on.resolve_left fun q => q n
    rw [show (C.va' M').r (C.r (C.tb + 88) + 48128) = C.r _ from h.r a, show (C.va' M').r (C.r (C.tb + 88) + 48136) = C.r _ from h.r b]
    refine and_congr_right fun _ => ?_
    rcases d with d | d
    · have l := Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp d)
      exact ⟨fun w => absurd w.inv.1 l, fun w => absurd w.inv.1 l⟩
    · exact h.wlk d
  unfold Rcx.RO; rw [r1, r2, r3]

/-- A waiting coroutine's. -/
theorem eok (h : C.Vary V M') (q : C.EOk e) : (C.va' M').EOk e ∧ ((C.va' M').CR e c ↔ C.CR e c) := by
  have e0 : (C.va' M').r e = C.r e := h.r q.k
  by_cases z : C.r e = 0
  · have n : ¬ (C.va' M').r e ≠ 0 := fun n => n (e0.trans z)
    exact ⟨⟨q.k, fun a => absurd a n, fun a => absurd a n, fun a => absurd a n, fun a => absurd a n, fun a => absurd a n⟩, fun a => absurd a.1 n, fun a => absurd z a.1⟩
  obtain ⟨k1, k2, k3, k4⟩ := q.s z
  have e1 : (C.va' M').r (e + 8) = C.r _ := h.r k1
  have e2 : (C.va' M').r (e + 16) = C.r _ := h.r k2
  have e3 : (C.va' M').r (e + 32) = C.r _ := h.r k3
  have e4 : (C.va' M').r (e + 24) = C.r _ := h.r k4
  have e5 : (C.va' M').r (C.r (e + 24) + 0x10000400) = C.r _ := h.r (q.b z)
  have b2 : (C.va' M').b2 (C.r (e + 24)) = C.b2 (C.r (e + 24)) := by unfold Rcx.b2; rw [e5]
  have b1 : (C.va' M').b1 (C.r (e + 24)) = C.b1 (C.r (e + 24)) := by unfold Rcx.b1; rw [e5]
  refine ⟨⟨q.k, fun _ => q.s z, fun _ => ?_, fun _ => by rw [e4]; exact q.b z, fun _ => by rw [e4, b2]; exact q.b' z, fun _ => by rw [e4]; exact h.hfo (q.h z)⟩, ?_⟩
  · rw [e3]; exact q.r z
  unfold Rcx.CR; rw [e0, e1, e2, e3, e4, h.hf (q.h z)]
  refine and_congr_right fun _ => or_congr_right (or_congr ?_ (or_congr_left ?_))
  · refine and_congr_right fun n => ?_
    obtain ⟨a, b, d⟩ := q.r z n
    rw [show (C.va' M').r (C.r (e + 32)) = C.r _ from h.r a, show (C.va' M').re (C.r (e + 32)) = C.re (C.r (e + 32)) by
      unfold Rcx.re; rw [show (C.va' M').r (C.r (e + 32)) = C.r _ from h.r a, show (C.va' M').r (C.r (e + 32) + 48) = C.r _ from h.r d, show (C.va' M').r (C.r (e + 32) + 16) = C.r _ from h.r b]]
  · unfold Rcx.BN; rw [b1, b2]
    refine or_congr_right ?_
    by_cases p : 0 < nn (C.b2 (C.r (e + 24)))
    · rw [show (C.va' M').r (C.r (e + 24) + 0x10005600) = C.r _ from h.r (q.b' z p)]
    · exact ⟨fun ⟨_, i, a, _⟩ => absurd a (by omega), fun ⟨_, i, a, _⟩ => absurd a (by omega)⟩
theorem dok (h : C.Vary V M') (q : C.DOk) : (C.va' M').DOk ∧ ∀ c, (C.va' M').RD c ↔ C.RD c := by
  have ct : (C.va' M').ct = C.ct := h.r q.t
  refine ⟨⟨q.t, by rw [ct]; exact q.t64, by rw [ct]; exact fun n i hi => (h.eok (c := 0) (q.e n i hi)).1⟩, fun c => ?_⟩
  unfold Rcx.RD; rw [ct]
  exact and_congr_right fun n => exists_congr fun i => and_congr_right fun hi => (h.eok (q.e n i hi)).2

/-- **All that is asked of the heap.** -/
theorem all (h : C.Vary V M') (q : C.All s0) : (C.va' M').All s0 where
  ok := h.ok q.ok q.at_
  at_ := (h.own q.ok q.at_).2.2
  a := (h.aok q.ok q.at_ q.a).1
  b hb := (h.bok q.ok (q.b hb)).1
  d hb := (h.dok (q.d hb)).1
  k := q.k
  old := (h.r q.k).trans q.old
  rt c := by rw [(h.aok q.ok q.at_ q.a).2, (h.bok q.ok (q.b Hosted.no)).2.2.2, (h.dok (q.d Hosted.no)).2]; exact q.rt c
  nx := q.nx

theorem wd (h : C.Vary V M') (q : C.All s0) : ∀ i, (C.va' M').wd i = C.wd i := by
  obtain ⟨-, tb, cb, -⟩ := h.bok q.ok (q.b Hosted.no)
  intro i; unfold Rcx.wd
  split <;> first | (rw [tb]) | (rw [cb]) | rfl
theorem rd0 (h : C.Vary V M') (q : C.All s0) : (C.va' M').rd0 = C.rd0 := by unfold Rcx.rd0; rw [(h.bok q.ok (q.b Hosted.no)).2.1]
theorem fin (h : C.Vary V M') (q : C.All s0) (f : C.Fin0) : (C.va' M').Fin0 := by
  have wd := h.wd q
  have rd := h.rd0 q
  have k : ∀ a ∈ C.rd0, (C.va' M').r a = C.r a := fun a m => h.r (f.k0 a m).1
  have w : ∀ i, i < nW → (C.va' M').r (C.wd i) = C.r (C.wd i) := fun i hi => h.r (f.kw i hi).1
  exact {
    k0 := by rw [rd]; exact f.k0
    kw := fun i hi => by rw [wd]; exact f.kw i hi
    ap0 := fun i hi a m => by rw [wd]; rw [rd] at m; exact f.ap0 i hi a m
    dj := fun i hi j hj => by rw [wd, wd]; exact f.dj i hi j hj
    reg := (k _ (by simp [Rcx.rd0])).trans f.reg
    d88 := ⟨f.d88.1, h.d88.trans f.d88.2⟩
    n := (k _ (by simp [Rcx.rd0])).trans f.n
    te := f.te, tm := f.tm, big := f.big, al := f.al, cv := f.cv
    c88 := by rw [k 0x10000C88 (by simp [Rcx.rd0])]; exact f.c88
    arm := by rw [k _ (by simp [Rcx.rd0, Hosted.no])]; exact f.arm
    tb := by rw [(h.bok q.ok (q.b Hosted.no)).2.1, k 0x10000DA8 (by simp [Rcx.rd0, Hosted.no])]; exact f.tb
    fc := by have := w 6 (nW_i Hosted.no (by decide)); rw [show C.wd 6 = 0x10000FC8 from rfl] at this; rw [this]; exact f.fc
    lb := by
      rw [wd, wd, w 10 (nW_i Hosted.no (by decide)), w 11 (nW_i Hosted.no (by decide))]
      exact fun hb => (f.lb hb).imp_right fun ⟨a, b, c⟩ => ⟨a, b, fun i h1 h2 => by rw [wd, w i h2]; exact c i h1 h2⟩
    fr := f.fr
    wO := fun i hi c y hy => by rw [wd] at hy; exact f.wO i hi c y hy }
end Rcx.Vary

/-! ## Others that read less -/

section
variable {o o' : Oth} {C : Rcx} {s0 : UInt64} {m0 : X} {sp : UInt64} {n : Nat} {a e : Nat}
/-- `o'` has to do with no more of memory than `o`, and says as much. -/
structure Oth.Le (o' o : Oth) : Prop where
  d : ∀ y, o'.D y → o.D y
  r : ∀ y, o'.R y → o.R y
  z : ∀ a, o.Z a → o'.Z a
theorem Oth.Le.free (l : Oth.Le o' o) {y : Nat} (h : @Oth.Free o y) : @Oth.Free o' y := ⟨fun q => h.1 (l.d y q), fun q => h.2 (l.r y q)⟩
theorem Rcx.Ok.less (l : Oth.Le o' o) (h : @Rcx.Ok o C) : @Rcx.Ok o' C :=
  @Rcx.Ok.mk o' C (@Rcx.Ok.ok o C h) (@Rcx.Ok.wf o C h) (@Rcx.Ok.fit o C h) (@Rcx.Ok.kp o C h) (@Rcx.Ok.own o C h) (@Rcx.Ok.gs o C h) (@Rcx.Ok.rt o C h) (@Rcx.Ok.rp o C h) (@Rcx.Ok.xs o C h) (@Rcx.Ok.xw o C h)
    (fun a q d => @Rcx.Ok.kO o C h a q (l.d _ d)) (fun c q i hi d => @Rcx.Ok.rO o C h c q i hi (l.d _ d)) (fun c q x k p i hi d => @Rcx.Ok.rR o C h c q x k p i hi (l.r _ d)) fun a q => l.free (@Rcx.Ok.xO o C h a q)
theorem Rcx.GOk.less (l : Oth.Le o' o) (h : @Rcx.GOk o C a e) : @Rcx.GOk o' C a e :=
  @Rcx.GOk.mk o' C a e (@Rcx.GOk.a8 o _ _ _ h) (@Rcx.GOk.e8 o _ _ _ h) (@Rcx.GOk.hi o _ _ _ h) (@Rcx.GOk.cov o _ _ _ h) (@Rcx.GOk.hd o _ _ _ h) fun x h1 h2 d => @Rcx.GOk.cO o _ _ _ h x h1 h2 (l.d _ d)
theorem Rcx.BOk.less (l : Oth.Le o' o) (h : @Rcx.BOk o C) : @Rcx.BOk o' C :=
  @Rcx.BOk.mk o' C (@Rcx.BOk.tb o _ h) (@Rcx.BOk.me o _ h) (@Rcx.BOk.w o _ h) (@Rcx.BOk.w64 o _ h) (@Rcx.BOk.n o _ h) (@Rcx.BOk.n56 o _ h)
    (fun i hi => (@Rcx.BOk.sl o _ h i hi).imp_right fun q => ⟨q.1.imp_right fun q => ⟨l.z _ q.1, q.2⟩, q.2⟩) (@Rcx.BOk.c o _ h) (@Rcx.BOk.c56 o _ h) (@Rcx.BOk.cb o _ h)
    (fun i hi => (@Rcx.BOk.sc o _ h i hi).imp_right (·.imp_right (·.imp_right (·.imp_right (·.imp_right (·.imp_right (Rcx.GOk.less l))))))) (@Rcx.BOk.ar o _ h)
    ((@Rcx.BOk.on o _ h).imp_right (·.imp_right (·.imp_right (·.imp_right (Rcx.GOk.less l)))))
theorem Rcx.All.less (l : Oth.Le o' o) (h : @Rcx.All _ o C s0) : @Rcx.All _ o' C s0 :=
  @Rcx.All.mk _ o' C s0 (Rcx.Ok.less l (@Rcx.All.ok _ o _ _ h)) (@Rcx.All.at_ _ o _ _ h) (@Rcx.All.a _ o _ _ h) (fun hb => Rcx.BOk.less l (@Rcx.All.b _ o _ _ h hb)) (@Rcx.All.d _ o _ _ h) (@Rcx.All.k _ o _ _ h) (@Rcx.All.old _ o _ _ h) (@Rcx.All.rt _ o _ _ h) (@Rcx.All.nx _ o _ _ h)
theorem Rcx.Fin0.less (l : Oth.Le o' o) (h : @Rcx.Fin0 _ o C) : @Rcx.Fin0 _ o' C :=
  @Rcx.Fin0.mk _ o' C (@Rcx.Fin0.k0 _ o _ h) (@Rcx.Fin0.kw _ o _ h) (@Rcx.Fin0.ap0 _ o _ h) (@Rcx.Fin0.dj _ o _ h) (@Rcx.Fin0.reg _ o _ h) (@Rcx.Fin0.d88 _ o _ h) (@Rcx.Fin0.n _ o _ h) (@Rcx.Fin0.te _ o _ h) (@Rcx.Fin0.tm _ o _ h) (@Rcx.Fin0.big _ o _ h)
    (@Rcx.Fin0.al _ o _ h) (@Rcx.Fin0.cv _ o _ h) (@Rcx.Fin0.c88 _ o _ h) (@Rcx.Fin0.arm _ o _ h) (@Rcx.Fin0.tb _ o _ h) (@Rcx.Fin0.fc _ o _ h) (@Rcx.Fin0.lb _ o _ h) (@Rcx.Fin0.fr _ o _ h) fun i hi c y hy => l.free (@Rcx.Fin0.wO _ o _ h i hi c y hy)
theorem EntR.less (l : Oth.Le o' o) (h : @EntR o C m0) : @EntR o' C m0 :=
  @EntR.mk o' C m0 (@EntR.loc o _ _ h) (@EntR.em o _ _ h) (@EntR.dc o _ _ h) (@EntR.cb o _ _ h) (@EntR.ar o _ _ h) (@EntR.ft o _ _ h) (@EntR.lo o _ _ h)
    (fun i hi c y hy d => @EntR.rO o _ _ h i hi c y hy (l.d _ d)) fun i h1 h2 y hy => l.free (@EntR.wO o _ _ h i h1 h2 y hy)
theorem Geo.Stk.less {G : Geo} {M : Nat → UInt8} (l : Oth.Le o' o) (h : @Geo.Stk o G M sp n) : @Geo.Stk o' G M sp n :=
  @Geo.Stk.mk o' G M sp n (@Geo.Stk.fit o _ _ _ _ h) (@Geo.Stk.heap o _ _ _ _ h) (@Geo.Stk.bm o _ _ _ _ h) (@Geo.Stk.low o _ _ _ _ h) (@Geo.Stk.rgn o _ _ _ _ h) (@Geo.Stk.arw o _ _ _ _ h) (@Geo.Stk.gsw o _ _ _ _ h)
    (fun y q => l.free (@Geo.Stk.own o _ _ _ _ h y q)) (fun y q => l.free (@Geo.Stk.hbO o _ _ _ _ h y q)) (fun y q d => @Geo.Stk.lowO o _ _ _ _ h y q (l.d _ d)) (fun i q d => @Geo.Stk.rgnO o _ _ _ _ h i q (l.d _ d))
    (fun i q d => @Geo.Stk.arwO o _ _ _ _ h i q (l.d _ d)) fun i q d => @Geo.Stk.gswO o _ _ _ _ h i q (l.d _ d)
end

/-! ## The entry -/

/-- `M`, but `M'` where `V` is. -/
noncomputable def ptc (V : Nat → Prop) (M' M : Nat → UInt8) (y : Nat) : UInt8 := open Classical in if V y then M' y else M y
omit [Gca] [Oth] in
theorem ptc_in {V : Nat → Prop} {M' M : Nat → UInt8} {y : Nat} (h : V y) : ptc V M' M y = M' y := by unfold ptc; exact ite_eq_left h
omit [Gca] [Oth] in
theorem ptc_out {V : Nat → Prop} {M' M : Nat → UInt8} {y : Nat} (h : ¬ V y) : ptc V M' M y = M y := by unfold ptc; exact ite_eq_right h

section
variable {C : Rcx} {V : Nat → Prop} {M' Mb N : Nat → UInt8} {s0 : UInt64} {m0 : X}
/-- None of `V` is in a word that the entry reads or writes. -/
def Rcx.Nea (C : Rcx) (V : Nat → Prop) : Prop := ∀ i, i < 41 → ∀ y, Bw (C.ea i) y → ¬ V y
theorem ptc_rd {a : UInt64} (l : a.toNat + 8 ≤ 2 ^ 64) (h : ∀ y, Bw a y → ¬ V y) (M : Nat → UInt8) : read64 (ptc V M' M) a = read64 M a := rd_bytes l fun y hy => ptc_out (h y hy)

theorem Rcx.Nea.ea (n : C.Nea V) (l : C.Loc) : (∀ i, (C.va' (ptc V M' C.M0)).ea i = C.ea i) ∧ (C.va' (ptc V M' C.M0)).tb = C.tb ∧ (C.va' (ptc V M' C.M0)).cb = C.cb := by
  have tb : (C.va' (ptc V M' C.M0)).tb = C.tb := ptc_rd (l.tp 13 (by decide)).1 (n 13 (by decide)) _
  have cb : (C.va' (ptc V M' C.M0)).cb = C.cb := by unfold Rcx.cb; rw [tb]; exact ptc_rd (l.tp 32 (by decide)).1 (n 32 (by decide)) _
  refine ⟨fun i => ?_, tb, cb⟩
  unfold Rcx.ea
  split <;> first | (rw [tb]) | (rw [cb]) | rfl
/-- The words that the entry leaves are the same. -/
theorem Rcx.Nea.ev (n : C.Nea V) (l : C.Loc) (i : Nat) : (C.va' (ptc V M' C.M0)).ev { m0 with mem := ptc V M' Mb } i = C.ev { m0 with mem := Mb } i := by
  obtain ⟨-, tb, cb⟩ := n.ea (M' := M') l
  have r : ∀ i, i < 41 → ∀ M, read64 (ptc V M' M) (C.ea i) = read64 M (C.ea i) := fun i hi => ptc_rd (l.tp i hi).1 (n i hi)
  have me : (C.va' (ptc V M' C.M0)).me = C.me := r 26 (by decide) C.M0
  have a : (C.va' (ptc V M' C.M0)).r (C.cb + 48128) = C.r (C.cb + 48128) := r 33 (by decide) C.M0
  have b : (C.va' (ptc V M' C.M0)).r (C.cb + 48136) = C.r (C.cb + 48136) := r 34 (by decide) C.M0
  have c : read64 (ptc V M' Mb) (C.tb + 128) = read64 Mb (C.tb + 128) := r 21 (by decide) Mb
  have d : read64 (ptc V M' Mb) 0x10000D38 = read64 Mb 0x10000D38 := r 23 (by decide) Mb
  unfold Rcx.ev
  split <;> first | (simp only [tb, me, cb, a, b, c, d]; done) | rfl
theorem Rcx.Nea.em (n : C.Nea V) (l : C.Loc) {P M : Nat → UInt8} {W W' : Nat → UInt64} (h : Em C P W M) (e : ∀ i, i < 24 → W' i = W i) : Em (C.va' (ptc V M' C.M0)) (ptc V M' P) W' (ptc V M' M) where
  fr a o w := by
    by_cases v : V a
    · rw [ptc_in v, ptc_in v]
    · rw [ptc_out v, ptc_out v]; exact h.fr a o fun i hi => by rw [← (n.ea (M' := M') l).1 i]; exact w i hi
  v i hi := by rw [(n.ea l).1, e i hi]; exact (ptc_rd (l.tp i (by omega)).1 (n i (by omega)) _).trans (h.v i hi)
theorem Rcx.Nea.ent (n : C.Nea V) (h : EntR C { m0 with mem := Mb }) : EntR (C.va' (ptc V M' C.M0)) { m0 with mem := ptc V M' Mb } := by
  have l := h.loc
  obtain ⟨ea, tb, cb⟩ := n.ea (M' := M') l
  have r : ∀ i, i < 41 → ∀ M, read64 (ptc V M' M) (C.ea i) = read64 M (C.ea i) := fun i hi => ptc_rd (l.tp i hi).1 (n i hi)
  have a : (C.va' (ptc V M' C.M0)).r (C.cb + 48128) = C.r (C.cb + 48128) := r 33 (by decide) C.M0
  have b : (C.va' (ptc V M' C.M0)).r (C.cb + 48136) = C.r (C.cb + 48136) := r 34 (by decide) C.M0
  refine ⟨⟨fun i hi => by rw [ea]; exact l.tp i hi, fun i hi j hj => by rw [ea, ea]; exact l.ap i hi j hj⟩, n.em l h.em fun i _ => n.ev l i, ?_, by rw [cb]; exact h.cb, by rw [cb, a, b]; exact h.ar, (r 35 (by decide) C.M0).trans h.ft, (r 36 (by decide) C.M0).trans h.lo,
    fun i hi c y hy => by rw [ea] at hy; exact h.rO i hi c y hy, fun i h1 h2 y hy => by rw [ea] at hy; exact h.wO i h1 h2 y hy⟩
  refine (readZ_agree fun i hi => ?_).trans h.dc
  exact ptc_out (n 31 (by decide) _ (Bw.of (l.tp 31 (by decide)).1 (by omega)))
theorem Rcx.Nea.vat (n : C.Nea V) (l : C.Loc) (S : List Nat) (i : Nat) (hi : i < 24) : (C.va' (ptc V M' C.M0)).vat { m0 with mem := ptc V M' Mb } S i = C.vat { m0 with mem := Mb } S i := by
  unfold Rcx.vat; split
  · exact n.ev l i
  · rw [(n.ea l).1]; exact ptc_rd (l.tp i (by omega)).1 (n i (by omega)) _
end
end Mvmproof.Gcp
