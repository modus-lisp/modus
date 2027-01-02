import A64proof.Proofs.Seat
import A64proof.Proofs.OwnBegin

/-!
# Another thread that waits

A thread `c`, not the first one, finds the flag up, calls the collector, and waits there while the first one collects, once or several times; then it goes back without a collection of its own, or collects its own heap (`OwnBegin.lean`) and goes back then.  Here: where it is meanwhile, and what has become of its words.

* `Cll.OkO`, `Cll.HereO`: what is asked of the call, as `Cll.Ok` and `Cll.Here` are for the first thread.
* `parked`: where the first thread's collection begins, this one has published the SP below its frame.
* `coll_word`: so a word of its frame or its stack is one of that collection's roots, and is afterwards what became of it.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

namespace Cll
/-- The look at the flag, and `park`, of thread `c`. -/
def kc (X : Cll) (c : Nat) (r : Nat → UInt64) : Sf := { X.k r with me := c }

/-- **What is asked of a call of thread `c`**: what `Cll.Ok` asks of the first one's, but for the pieces that only that one goes through. -/
structure OkO (L : Wl) (X : Cll) (c : Nat) : Prop where
  c0 : c ≠ 0
  c16 : c < 16
  code : X.C.code = L.code
  base : X.C.base = L.base
  da : X.C.da = L.da
  tp : X.C.z.1 = L.tp c
  cb : X.C.cb = L.cb c
  cpu : X.C.cpu = UInt64.ofNat (2 * c)
  rb : X.C.rb = L.rb c
  a : X.a.toNat + 4 = X.C.A
  b4 : ∃ b, X.a.toNat = L.base + 4 * b
  lt : X.C.sp < 2 ^ 64
  lo : L.lo c + 64 ≤ X.C.sp
  hi : X.C.sp + 304 ≤ L.hi c
  top : L.hi c < 2 ^ 64
  kk : (X.kc c fun _ => 0).Cok
  ent : X.C.EntC
  bak : X.C.BakC
  i1 : X.C.I1 X.D X.E
  i2 : @Rcx.I2 ⟨X.D, X.E, True⟩ X.C
  i4 : @Rcx.I4 ⟨X.D, X.E, True⟩ X.C
  aps : Aps L X.D X.E c
  ex : ∃ y, X.E y
  /-- the frame is none of what the look writes, but that it reads the frame's first word as its word 16 -/
  apk : ∀ n, n < 28 → ∀ i, i < 26 → i ≠ 16 → Ap (X.C.ea n) ((X.kc c fun _ => 0).w i)

/-- **It is at the call**, word 1278. -/
structure HereO (X : Cll) (c : Nat) (m : A64proof.A) : Prop where
  pc : m.pc = UInt64.ofNat (X.C.A + 4 * 1278)
  sp : m.sp = UInt64.ofNat X.C.sp + 304
  fx : (m.tp, m.q) = X.C.z
  fix : (X.kc c fun _ => 0).Fix m.mem
  r28 : m.reg 28 = X.a
  r18 : m.reg 18 = 0x10000000
  r30 : ∃ b, (m.reg 30).toNat = X.C.base + 4 * b

/-- A piece of that kind, with the registers of the call `m0`. -/
structure KOf (X : Cll) (c : Nat) (m0 : A64proof.A) (K : Sf) : Prop where
  e : K = { X.kc c (fun _ => 0) with K0 := K.K0 }
  jc : X.C.Jc K m0

section
variable {L : Wl} {X : Cll} {c : Nat} {K : Sf} {m0 : A64proof.A} {M M' : Nat → UInt8} {r : Nat → UInt64}
theorem KOf.w (h : X.KOf c m0 K) (i : Nat) : K.w i = (X.kc c fun _ => 0).w i := by rw [h.e]; rfl
theorem KOf.fix (h : X.KOf c m0 K) : K.Fix M ↔ (X.kc c fun _ => 0).Fix M := by
  rw [h.e]; exact ⟨fun h => ⟨h.tab, h.tls, h.num, h.blk, h.gate, h.arm⟩, fun h => ⟨h.tab, h.tls, h.num, h.blk, h.gate, h.arm⟩⟩
theorem OkO.spn (o : X.OkO L c) : (UInt64.ofNat X.C.sp).toNat = X.C.sp := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt o.lt
theorem OkO.sp64 (o : X.OkO L c) : (UInt64.ofNat X.C.sp + 64).toNat = X.C.sp + 64 := by
  have := o.hi; have := o.top
  rw [show (UInt64.ofNat X.C.sp + 64) = UInt64.ofNat X.C.sp + UInt64.ofNat 64 from rfl, upp (by rw [o.spn]; omega), o.spn]
/-- The SP that it publishes. -/
theorem OkO.pub (o : X.OkO L c) : ((X.kc c fun _ => 0).w 4).toNat = X.C.sp + 32 := by
  have := o.hi; have := o.top
  show (UInt64.ofNat X.C.sp + 64 + 18446744073709551584).toNat = _
  rw [UInt64.toNat_add, o.sp64, show (18446744073709551584 : UInt64).toNat = 18446744073709551584 from rfl]; omega
theorem OkO.eaN (o : X.OkO L c) {n : Nat} (hn : n < 28) : (X.C.ea n).toNat = X.C.sp + if n < 18 then 64 + 8 * n else 72 + 8 * n := by
  have := o.hi; have := o.top
  rw [ea_fr' (by omega) (by omega), ite_eq_right (by omega)]
/-- What is only read on the way in. -/
theorem OkO.thr (o : X.OkO L c) (h : (X.kc c fun _ => 0).Fix M) : X.C.Thr M :=
  have e : (X.kc c fun _ => 0).cpu = X.C.cpu := o.cpu.symm
  ⟨h.gate, h.tls, h.num.trans e, by show read64 M (0x10000F08 + X.C.cpu <<< (2 : Nat).toUInt64) = X.C.rb; rw [← e]; exact h.blk, o.kk.ok.rb0⟩
theorem OkO.kw_i2 (o : X.OkO L c) {i : Nat} (h1 : 8 ≤ i) (h2 : i < 14) : ∃ n, n < 9 ∧ (X.kc c fun _ => 0).w i = X.C.i2 n := by
  have e : (X.kc c fun _ => 0).cpu = X.C.cpu := o.cpu.symm
  obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨5, by decide, rfl⟩
  · exact ⟨6, by decide, rfl⟩
  · refine ⟨7, by decide, ?_⟩
    show 0x10000F08 + (X.kc c fun _ => 0).cpu <<< (2 : Nat).toUInt64 = 0x10000F08 + X.C.cpu <<< (2 : Nat).toUInt64; rw [e]
  · exact ⟨3, by decide, rfl⟩
  · exact ⟨8, by decide, rfl⟩
theorem OkO.fixM (o : X.OkO L c) (h : (X.kc c fun _ => 0).Fix M) (e : ∀ i, 8 ≤ i → i < 14 → ∀ y, Bw ((X.kc c fun _ => 0).w i) y → M' y = M y) : (X.kc c fun _ => 0).Fix M' := by
  have k := o.kk.ok
  have rd : ∀ i, 8 ≤ i → i < 14 → read64 M' ((X.kc c fun _ => 0).w i) = read64 M ((X.kc c fun _ => 0).w i) := fun i h1 h2 => rd_bytes (k.ln i (by omega)) (e i h1 h2)
  exact ⟨(rd 8 (by decide) (by decide)).trans h.tab, (rd 9 (by decide) (by decide)).trans h.tls, (rd 10 (by decide) (by decide)).trans h.num, (rd 11 (by decide) (by decide)).trans h.blk,
    by rw [show readZ M' ((X.kc c fun _ => 0).w 12) 4 = readZ M ((X.kc c fun _ => 0).w 12) 4 from readZ_agree fun j hj => e 12 (by decide) (by decide) _ (Bw.of (k.ln 12 (by decide)) (by omega))]; exact h.gate,
    by rw [rd 13 (by decide) (by decide)]; exact h.arm⟩
theorem OkO.fixD (o : X.OkO L c) (h : (X.kc c fun _ => 0).Fix M) (e : ∀ y, ¬ X.D y → M' y = M y) : (X.kc c fun _ => 0).Fix M' := o.fixM h fun i h1 h2 y hy => by
  obtain ⟨n, hn, q⟩ := o.kw_i2 h1 h2
  rw [q] at hy
  exact e y (nD (@Rcx.I2.ln ⟨X.D, X.E, True⟩ X.C o.i2 n hn) (@Rcx.I2.od ⟨X.D, X.E, True⟩ X.C o.i2 n hn) y hy)
theorem OkO.eD (o : X.OkO L c) {n : Nat} (h : n < 28) : ∀ y, Bw (X.C.ea n) y → ¬ X.D y := nD (o.i1.loc.tp n (by omega)) (@Rcx.I1.od X.D X.E X.C o.i1 n h)
/-- And it stays when the thread makes a step in a piece of its own. -/
theorem OkO.fixS (ok : L.Ok) (o : X.OkO L c) (kf : (X.kc c fun _ => 0).Of L c) (f : (X.kc c fun _ => 0).Fix M) (hz : ∀ z, X.D z ∨ X.E z → ¬ Shd z → M' z = M z) : (X.kc c fun _ => 0).Fix M' :=
  o.fixM f fun i h1 h2 y hy => by
    have b := kf.has (r0' ok) (k := i) (by omega) hy
    have q := o.aps.s _ (Sf.lc_ok (by split <;> first | decide | exact o.c16) o.c16 i) (by
      have : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact nofun) y b
    exact hz y q.1 q.2
end
end Cll

section
variable {L : Wl} {X : Cll} {c : Nat} {K : Sf} {m m0 : A64proof.A} {g : Gh} {p : Stw.Pc} {v : UInt64}

/-- **One that looks at the flag or waits, and that may be passed over**, says PARKED, and has published the SP below what it has pushed. -/
theorem parked (h : (Rl.cm K g).Is L c p m v) (q : p.quiet true = true) : read64 m.mem (K.w 25) = 1 ∧ read64 m.mem (K.w 15) = K.w 4 := by
  obtain ⟨k, f, h⟩ := h
  rcases h with ⟨j, e, ⟨n, m', h1, h2⟩, -, s⟩ | ⟨R0, hc, ⟨j, e, h, s, w⟩, -⟩
  · obtain ⟨-, -, kn, -, -, fc⟩ := h2 m'.mem
    exfalso
    rw [k.u] at kn
    have j5 : 500 ≤ j := by unfold knd at kn; split at kn <;> first | omega | (split at kn <;> first | omega | (split at kn <;> omega))
    unfold Sf.pl at e
    split at e <;> first | omega | (subst e; cases q)
  · rw [Sf.pw hc (i := 2) (by decide)] at s
    rw [Sf.pw hc (i := 3) (by decide), Sf.pw hc (i := 5) (by decide)] at w
    have n28 : j ≠ 28 := by rintro rfl; subst e; cases q
    have w := w.resolve_left n28
    have p1 : p.st = 1 := by
      subst e; revert q; unfold Pk.pl; split <;> first | (intro q; cases q; done) | (intro _; rfl)
    rw [p1] at s; exact ⟨s, w⟩
end

/-- **What is asked of a collection by the first thread, for thread `c` that waits**; `E` is this one's program's side. -/
structure Gb.Sees (X : Cll) (c : Nat) (E : Env) (L : Wl) (X0 : Cll) (r : Nat → UInt64) (m1 : A64proof.A) (g : Gb) : Prop where
  /-- its stack is in no space, among no marks, and not among the first words -/
  hs : ∀ y, E.lo ≤ y + 352 → y ≤ E.hi → ¬ g.G.H y ∧ ¬ g.G.In y ∧ ¬ Low y
  /-- its record says that its stack goes on to there, or beyond -/
  top : E.hi ≤ (read64 m1.mem (L.da + 0x13100 + UInt64.ofNat (128 * c) + 120)).toNat
  /-- what others may write meanwhile is none of its frame or its stack, nor of the words that templates read, and the handlers' -/
  nd : ∀ y, X.C.sp + 32 ≤ y → y < E.hi → ¬ g.D y
  nv : ∀ x : UInt64, Cfg x ∨ Hw E.fs x → ¬ g.D x.toNat
  /-- the collector does not write those either -/
  un : ∀ x : UInt64, Cfg x ∨ Hw E.fs x → ∀ m5 ρ q p, SweptS (g.C X0 r m1) (Gb.ac X0 m1) (Gb.m0 X0 r m1) m5 ρ q p → m5.mem x.toNat = m1.mem x.toNat
  /-- nor are they any of the words that are written with the flag -/
  nf : ∀ y, ((X.C.sp + 32 ≤ y ∧ y < E.hi) ∨ ∃ x : UInt64, (Cfg x ∨ Hw E.fs x) ∧ x.toNat = y) → (∀ i, i < 10 → ¬ Bw ((g.C X0 r m1).fa (Gb.ac X0 m1) i) y) ∧ ¬ Bw 0x10000EE0 y

section
variable {L : Wl} {X X0 : Cll} {c : Nat} {K : Sf} {m m0 m1 m5 : A64proof.A} {gh : Gh} {p : Stw.Pc} {v : UInt64} {E : Env} {r : Nat → UInt64} {g : Gb} {ρ : UInt64 → UInt64} {q : Nat → Nat} {pp : Nat}

theorem rw_eq {C : Rcx} {da : UInt64} (h : C.da = da) (k : Nat) (a b : UInt64) (e : 0x13000 + a = 0x13100 + b) : C.rw_ k a = da + 0x13100 + UInt64.ofNat (128 * k) + b := by
  unfold Rcx.rw_ Rcx.tb; rw [h]
  have : ∀ x d a b u w : UInt64, u + a = w + b → x + (d + u) + a = d + w + x + b := fun x d a b u w e => by
    rw [show x + (d + u) + a = x + d + (u + a) by ac_rfl, e]; ac_rfl
  exact this _ _ _ _ _ _ e

/-- What says where another thread's roots are is read of memory as it is when the collection begins. -/
theorem kp_rd {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {E' : Env} {va tp : UInt64} {M1 : Nat → UInt8} (R : ReadyS E' G PL AL (callM M1) va tp) {w : UInt64} (h : (othAt G (callM M1) tp).KP PL AL w) : (othAt G (callM M1) tp).r w = read64 M1 w := by
  have l := (R.kO w (.kp h)).1.1
  refine rd_bytes l fun y hy => (asM_off R.asl (R.ask h hy)).trans ?_
  obtain ⟨a, b⟩ := (R.kO w (.kp h)).2 y hy
  have e : ¬ Bw 0x10000EE0 y := a _ (by unfold kws kwL; exact .tail _ (.head _))
  unfold callM
  rw [wr_out (by decide) e, wr_out (by decide) b]

/-- **Its words are among the roots of the first thread's collection**, from the SP that it has published on. -/
theorem par_oth {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {E' : Env} {va tp : UInt64} {M1 : Nat → UInt8} (R : ReadyS E' G PL AL (callM M1) va tp) (o : X.OkO L c) (kk : X.KOf c m0 K) (da : (useW (callM M1) tp).da = L.da)
    (kof : K.Of L c) (st : read64 M1 (K.w 25) = 1) (sp : read64 M1 (K.w 15) = K.w 4) {top x : Nat} (ht : top ≤ (read64 M1 (L.da + 0x13100 + UInt64.ofNat (128 * c) + 120)).toNat)
    (h1 : X.C.sp + 32 ≤ x) (h2 : (x - (X.C.sp + 32)) % 8 = 0) (h3 : x + 8 ≤ top) : (othAt G (callM M1) tp).Oth PL AL x := by
  have cm := fun {w} h => kp_rd R (w := w) h
  have cp : (othAt G (callM M1) tp).cpu = 0 := R.cpu
  have Oda : (othAt G (callM M1) tp).da = L.da := da
  clear R
  generalize othAt G (callM M1) tp = O at *
  have w0 : O.rw_ c 360 = K.w 25 := (rw_eq Oda c 360 104 (by decide)).trans (by rw [← kof.da, ← kof.me]; rfl)
  have w1 : O.rw_ c 368 = K.w 15 := (rw_eq Oda c 368 112 (by decide)).trans (by rw [← kof.da, ← kof.me]; rfl)
  have w2 : O.rw_ c 376 = L.da + 0x13100 + UInt64.ofNat (128 * c) + 120 := rw_eq Oda c 376 120 (by decide)
  have r0 : O.r (O.rw_ c 360) = 1 := by rw [cm (.r0 o.c16), w0]; exact st
  have act : O.act c := by
    refine ⟨?_, by rw [r0]; decide, by rw [r0]; decide⟩
    unfold Rcx.tok; rw [cp]
    have : ∀ c, c < 16 → c ≠ 0 → (UInt64.ofNat c + 1) <<< (1 : Nat).toUInt64 ≠ 0 + 2 := by decide
    exact this c o.c16 o.c0
  refine .inl ⟨c, o.c16, act, .inl ⟨(x - (X.C.sp + 32)) / 8, ?_, ?_⟩⟩
  · rw [cm (.r1 o.c16 act), w1, sp, kk.w 4, o.pub]; omega
  · rw [cm (.r2 o.c16 act), w2]; omega

theorem rcxS_da {E : Env} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {m : A64proof.A} {M : Nat → UInt8} {code : List UInt32} {base : Nat} {a t : UInt64} : (rcxS E G PL AL m M code base a t).da = (useW M m.tp).da := by unfold rcxS rcx; rfl
theorem Gb.da_ : (g.C X0 r m1).da = (useW (callM (Gb.wm X0 m1.mem)) X0.C.z.1).da := by unfold Gb.C nowC; exact rcxS_da
/-- The collection speaks of the table that the call speaks of. -/
theorem Gb.jn_da (j : (g.C X0 r m1).Jn (X0.t r) (X0.f r)) : (useW (callM (Gb.wm X0 m1.mem)) X0.C.z.1).da = X0.C.da := by
  have e : X0.C.da + 0x13000 = (g.C X0 r m1).da + 0x13000 := j.ftb
  rw [← Gb.da_ (g := g) (r := r)]
  have e := congrArg (· - (0x13000 : UInt64)) e
  simp only [UInt64.add_sub_cancel] at e
  exact e.symm
/-- A word that is not near. -/
theorem rd_far {M : Nat → UInt8} {x a v : UInt64} (h : 8 ≤ (x - a).toNat ∧ (x - a).toNat ≤ 2 ^ 64 - 8) : read64 (write64 M a v) x = read64 M x := by
  refine read64_agree fun j hj => ?_
  unfold write64
  refine ite_eq_right fun q => ?_
  have q := q.1
  have jn : (j.toUInt64).toNat = j := Gcr.on (by omega)
  rw [UInt64.ofNat_toNat, show x + j.toUInt64 - a = x - a + j.toUInt64 by rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg]; ac_rfl, UInt64.toNat_add, jn] at q
  omega
/-- How many wait is not among the words that say where another thread's roots are. -/
theorem wm_far {M : Nat → UInt8} (od : X0.C.da = L.da) {x p : UInt64} (e : x = L.da + p) (h : 8 ≤ (p - 0x130C8).toNat ∧ (p - 0x130C8).toNat ≤ 2 ^ 64 - 8) : read64 (Gb.wm X0 M) x = read64 M x := by
  refine rd_far ?_
  rw [od, e, show ∀ a p d : UInt64, a + p - (a + d) = p - d from fun a p d => by rw [UInt64.sub_eq_iff_eq_add, show p - d + (a + d) = p - d + d + a by ac_rfl, UInt64.sub_add_cancel, UInt64.add_comm]]
  exact h
theorem wm_st {M : Nat → UInt8} (od : X0.C.da = L.da) (hc : c < 16) : read64 (Gb.wm X0 M) (L.ad (.st c)) = read64 M (L.ad (.st c)) :=
  wm_far od (p := 0x13100 + UInt64.ofNat (128 * c) + 104) (by show L.da + 0x13100 + _ + _ = _; ac_rfl) ((by decide : ∀ c, c < 16 → 8 ≤ (0x13100 + UInt64.ofNat (128 * c) + 104 - 0x130C8).toNat ∧ (0x13100 + UInt64.ofNat (128 * c) + 104 - 0x130C8).toNat ≤ 2 ^ 64 - 8) c hc)
theorem wm_sp {M : Nat → UInt8} (od : X0.C.da = L.da) (hc : c < 16) : read64 (Gb.wm X0 M) (L.ad (.mi c 1)) = read64 M (L.ad (.mi c 1)) :=
  wm_far od (p := 0x13100 + UInt64.ofNat (128 * c) + 112) (by show L.da + 0x13100 + _ + _ = _; ac_rfl) ((by decide : ∀ c, c < 16 → 8 ≤ (0x13100 + UInt64.ofNat (128 * c) + 112 - 0x130C8).toNat ∧ (0x13100 + UInt64.ofNat (128 * c) + 112 - 0x130C8).toNat ≤ 2 ^ 64 - 8) c hc)
theorem wm_top {M : Nat → UInt8} (od : X0.C.da = L.da) (hc : c < 16) : read64 (Gb.wm X0 M) (L.da + 0x13100 + UInt64.ofNat (128 * c) + 120) = read64 M (L.da + 0x13100 + UInt64.ofNat (128 * c) + 120) :=
  wm_far od (p := 0x13100 + UInt64.ofNat (128 * c) + 120) (by ac_rfl) ((by decide : ∀ c, c < 16 → 8 ≤ (0x13100 + UInt64.ofNat (128 * c) + 120 - 0x130C8).toNat ∧ (0x13100 + UInt64.ofNat (128 * c) + 120 - 0x130C8).toNat ≤ 2 ^ 64 - 8) c hc)

attribute [local irreducible] Gb.wm
/-- **So each is afterwards what became of it.** -/
theorem coll_word (o : X.OkO L c) (kk : X.KOf c m0 K) (k : g.Kn L X0 r m1) (da : (useW (callM (Gb.wm X0 m1.mem)) X0.C.z.1).da = L.da) (od : X0.C.da = L.da) (kof : K.Of L c) (st : read64 m1.mem (K.w 25) = 1) (sp : read64 m1.mem (K.w 15) = K.w 4)
    (s : g.Sees X c E L X0 r m1) (S : SweptS (g.C X0 r m1) (Gb.ac X0 m1) (Gb.m0 X0 r m1) m5 ρ q pp) {x : UInt64} (h1 : X.C.sp + 32 ≤ x.toNat) (h2 : (x.toNat - (X.C.sp + 32)) % 8 = 0) (h3 : x.toNat + 8 ≤ E.hi) (lo : E.lo ≤ X.C.sp) (hh : E.hi < 2 ^ 64) :
    read64 m5.mem x = ρ (read64 m1.mem x) := by
  have O := par_oth k.rd.rs o kk da kof ((show read64 (Gb.wm X0 m1.mem) (K.w 25) = read64 m1.mem (K.w 25) by rw [kof.w_st]; exact wm_st od o.c16).trans st)
    ((show read64 (Gb.wm X0 m1.mem) (K.w 15) = read64 m1.mem (K.w 15) by rw [kof.w_sp]; exact wm_sp od o.c16).trans sp) (by rw [wm_top od o.c16]; exact s.top) h1 h2 h3
  have T := s_oth (code := X0.C.code) (base := X0.C.base) (a := X0.a) (t := Gb.tm m1) k.at_ k.rd.rs O
  have e := S.rt x.toNat T
  rw [UInt64.ofNat_toNat] at e
  refine e.trans (congrArg ρ (rd_bytes (by omega) fun y hy => ?_))
  show callM (Gb.wm X0 m1.mem) y = _
  unfold Bw at hy
  have nl := (s.hs y (by omega) (by omega)).2.2
  have no : ∀ {a : UInt64}, 0x10000000 ≤ a.toNat → a.toNat + 8 ≤ 0x10001000 → ¬ Bw a y := fun h1 h2 b => nl (by unfold Low; unfold Bw at b; omega)
  unfold callM
  rw [wr_out (by decide) (no (by decide) (by decide)), wr_out (by decide) (no (by decide) (by decide)), k.rd.out (s.nd y (by omega) (by omega))]
end

/-! ## What has become of the thread's words -/

/-- **Each word of the stack from `sp` on is what `ρ` makes of it**, and the words that templates read, and the handlers', are as they were. -/
structure Mvd (E : Env) (sp : Nat) (ρ : UInt64 → UInt64) (M0 M : Nat → UInt8) : Prop where
  st : ∀ x : UInt64, sp ≤ x.toNat → (x.toNat - sp) % 8 = 0 → x.toNat + 8 ≤ E.hi → read64 M x = ρ (read64 M0 x)
  vis : ∀ x : UInt64, Cfg x ∨ Hw E.fs x → M x.toNat = M0 x.toNat
/-- The bytes that this is about. -/
def Vs (E : Env) (sp y : Nat) : Prop := (sp ≤ y ∧ y < E.hi) ∨ ∃ x : UInt64, (Cfg x ∨ Hw E.fs x) ∧ x.toNat = y
/-- And the frame has what `ρ` makes of the registers of the call. -/
def Cll.FrO (X : Cll) (ρ : UInt64 → UInt64) (m0 : A64proof.A) (M : Nat → UInt8) : Prop := ∀ n, n < 28 → n ≠ 16 → read64 M (X.C.ea n) = ρ (m0.rs (frO.getD n 0))
/-- `ρ` leaves the addresses of the stack and of the code alone. -/
def Fxs (E : Env) (base : Nat) (ρ : UInt64 → UInt64) : Prop := ∀ w : UInt64, ((E.lo ≤ w.toNat ∧ w.toNat ≤ E.hi) ∨ ∃ b, w.toNat = base + 4 * b) → ρ w = w

section
variable {E : Env} {sp base : Nat} {ρ ρ' : UInt64 → UInt64} {M0 M M' : Nat → UInt8} {X : Cll} {m0 : A64proof.A} {L : Wl} {c : Nat}
theorem Mvd.id (e : ∀ y, Vs E sp y → M y = M0 y) (hh : E.hi < 2 ^ 64) : Mvd E sp id M0 M :=
  ⟨fun x h1 _ h3 => rd_bytes (by omega) fun y hy => e y (.inl (by unfold Bw at hy; omega)), fun x h => e _ (.inr ⟨x, h, rfl⟩)⟩
theorem Mvd.congr (h : Mvd E sp ρ M0 M) (e : ∀ y, Vs E sp y → M' y = M y) (hh : E.hi < 2 ^ 64) : Mvd E sp ρ M0 M' :=
  ⟨fun x h1 h2 h3 => (rd_bytes (by omega) fun y hy => e y (.inl (by unfold Bw at hy; omega))).trans (h.st x h1 h2 h3), fun x q => (e _ (.inr ⟨x, q, rfl⟩)).trans (h.vis x q)⟩
/-- **One collection after another.** -/
theorem Mvd.comp (h : Mvd E sp ρ M0 M) (h' : Mvd E sp ρ' M M') : Mvd E sp (ρ' ∘ ρ) M0 M' :=
  ⟨fun x h1 h2 h3 => (h'.st x h1 h2 h3).trans (congrArg ρ' (h.st x h1 h2 h3)), fun x q => (h'.vis x q).trans (h.vis x q)⟩
theorem Fxs.comp (h : Fxs E base ρ) (h' : Fxs E base ρ') : Fxs E base (ρ' ∘ ρ) := fun w q => by show ρ' (ρ w) = w; rw [h w q]; exact h' w q
theorem Fxs.id : Fxs E base id := fun _ _ => rfl
theorem Cll.OkO.frD (o : X.OkO L c) (h : X.FrO ρ m0 M) (e : ∀ n, n < 28 → ∀ y, Bw (X.C.ea n) y → M' y = M y) : X.FrO ρ m0 M' := fun n hn n' => (rd_bytes (o.i1.loc.tp n (by omega)) (e n hn)).trans (h n hn n')

/-- What is asked of the program's side: the frame is in the room below its stack, which goes up to `E.hi`; and what it sees of memory is neither the others' to write nor the way's. -/
structure Cll.OkV (X : Cll) (c : Nat) (E : Env) : Prop where
  lo : E.lo ≤ X.C.sp
  hi : X.C.sp + 304 ≤ E.hi
  hh : E.hi < 2 ^ 64
  al : (E.hi - (X.C.sp + 304)) % 8 = 0
  nD : ∀ y, Vs E (X.C.sp + 304) y → ¬ X.D y ∧ X.E y ∧ ¬ Shd y
  nk : ∀ y, Vs E (X.C.sp + 304) y → ∀ i, i < 26 → Cll.Wk i → i ≠ 16 → ¬ Bw ((X.kc c fun _ => 0).w i) y
end

/-! ## Where it is -/

/-- The places of a thread in a call, `m0` being the machine at word 1278: `p1`, words 1278 to 1305; `look`, the look at the flag, or `park`; `p4`, the way back without a collection of its own; `own`, a collection of its own heap, from where it has seen that there is no room to the return: `m` was the machine there, `R0` its registers and `l` what had been asked. -/
inductive Wt
  | p1 (l : List KEv)
  | look
  | p4 (M : Nat → UInt8) (r : Nat → UInt64) (l : List KEv)
  | own (g : Og) (R0 : Nat → UInt64) (m : A64proof.A) (l : List KEv)

/-- **What is asked when the thread collects its own heap**, `m` being the machine and `R0` its registers where that begins: that the heap is `Ready`, and that `g.U` holds what others need of the handshake's. -/
structure Og.Ask (L : Wl) (X : Cll) (c : Nat) (E : Env) (R0 : Nat → UInt64) (m : A64proof.A) (g : Og) : Prop where
  rd : g.Rd E X.D X.C X.a R0 m
  aps : Aps L X.D g.U c
  ex : ∃ y, g.U y
/-- Memory before the collection that is on, if one is. -/
def bm (p : Pl) (M : Nat → UInt8) : Nat → UInt8 := match p with | .coll _ _ _ _ m1 _ _ => m1.mem | _ => M

/-- **It is there, and its words have become what `ρ` says**; while a collection is on that is said of memory as it was before. -/
def Wt.Is (L : Wl) (c0 : Nat) (κ : Nat → Ans) (X : Cll) (c : Nat) (E : Env) (m0 : A64proof.A) (ρ : UInt64 → UInt64) (x : Tst) (w : Ws) : Wt → Prop
  | .p1 l => ρ = id ∧ Solo L c0 X.D X.E (Und1 X.D X.E κ L.code L.base (X.C.Q1 m0 l) 0) 0 c x.s w x.R ∧ (X.kc c fun _ => 0).Fix w.mem ∧ Mvd E (X.C.sp + 304) ρ m0.mem w.mem
  | .look => ∃ K g, (x.R c = .cm K g ∧ X.KOf c m0 K) ∧ (X.FrO ρ m0 (bm x.p w.mem) ∧ Mvd E (X.C.sp + 304) ρ m0.mem (bm x.p w.mem)) ∧
      ∀ X0 m0' r g m1 n l, x.p = .coll X0 m0' r g m1 n l → read64 m1.mem (K.w 25) = 1 ∧ read64 m1.mem (K.w 15) = K.w 4
  | .p4 M r l => Solo L c0 X.D X.E (Und1 X.D X.E κ L.code L.base (X.C.Q3 M r l) 0) 0 c x.s w x.R ∧ X.FrO ρ m0 M ∧ r 18 = m0.reg 18 ∧ Mvd E (X.C.sp + 304) ρ m0.mem w.mem
  | .own g R0 m l => (∃ μ, Solo L c0 X.D g.U (UndF X.D g.U κ L.code L.base ((g.C E X.D X.C X.a R0 m).PO (g.M E X.D X.C X.a R0 m) R0 l) ((g.C E X.D X.C X.a R0 m).QO l) mkO) μ c x.s w x.R) ∧
      (g.Ask L X c E R0 m ∧ X.C.Hr E X.D X.a R0 m) ∧ (X.FrO ρ m0 m.mem ∧ Mvd E (X.C.sp + 304) ρ m0.mem m.mem) ∧ R0 18 = m0.reg 18
/-- **It is at the end**: back in the program. -/
def Wt.Dn (X : Cll) (c : Nat) (E : Env) (w : Ws) : Wt → Prop
  | .p4 M r l => Done X.D (X.C.Q3 M r l) (w.m c, w.lg c)
  | .own g R0 m l => Done X.D ((g.C E X.D X.C X.a R0 m).QO l) (w.m c, w.lg c)
  | _ => False

section
variable {L : Wl} {c0 : Nat} {κ : Nat → Ans} {X : Cll} {c : Nat} {E : Env} {m0 : A64proof.A} {ρ : UInt64 → UInt64} {x y : Tst} {w w' : Ws} {Z : Su} {k : Nat} {wt : Wt} {K : Sf}

theorem o1 (o : X.OkO L c) {Q : A64proof.A → List KEv → Prop} {μ : UInt64} : Own1 X.D X.E κ L.code L.base (Und1 X.D X.E κ L.code L.base Q μ) (Done X.D Q) μ := o.aps.own1 o.ex
/-- While it runs the first one does not collect. -/
theorem run_fr (T : Tour L c0 κ x w) (cn : c ≠ 0) (h : (x.s.th c).pc = .run) : x.p.Fr := by
  obtain ⟨p, s, R, μ, H⟩ := x
  cases p with
  | coll X0 m0' r g m1 n l =>
    obtain ⟨-, -, -, ⟨hp, -⟩, -⟩ := T.at_
    have hp : (s.th 0).pc = .front := hp
    have fl : s.flag = some 0 := (T.inv.hold 0).1 (by show (s.th 0).pc.holds = true; rw [hp]; rfl)
    have q := (T.inv.own c).past (by
      have e : s.ph = .front := by unfold Stw.S.ph; rw [fl]; exact hp
      show s.q c = true
      unfold Stw.S.q; rw [e, fl]; simp [Stw.Pc.passed, Ne.symm cn])
    rw [show (s.th c).pc = .run from h] at q; cases q
  | _ => trivial
theorem bm_fr {p : Pl} (h : p.Fr) {M : Nat → UInt8} : bm p M = M := by cases p <;> first | rfl | exact h.elim
theorem frame_vs (o : X.OkO L c) {n : Nat} (hn : n < 28) {y : Nat} (hy : Bw (X.C.ea n) y) : X.C.sp + 64 ≤ y ∧ y < X.C.sp + 304 := by
  have := o.eaN hn; unfold Bw at hy; split at this <;> omega

/-- The first thread begins to collect: this one has published its SP. -/
theorem began (T : Tour L c0 κ y w) (cn : c ≠ 0) (hc : c < 16) {X0 : Cll} {m0' : A64proof.A} {r : Nat → UInt64} {g : Gb} {m1 : A64proof.A} {n : Nat} {l : List KEv} (e : y.p = .coll X0 m0' r g m1 n l) {gh : Gh} (hr : y.R c = .cm K gh) (hm : w.mem = m1.mem) :
    read64 m1.mem (K.w 25) = 1 ∧ read64 m1.mem (K.w 15) = K.w 4 := by
  obtain ⟨p, s, R, μ, H⟩ := y
  have e : p = _ := e
  subst e
  obtain ⟨-, -, -, ⟨hp, -⟩, -⟩ := T.at_
  have hp : (s.th 0).pc = .front := hp
  have fl : s.flag = some 0 := (T.inv.hold 0).1 (by show (s.th 0).pc.holds = true; rw [hp]; rfl)
  have q := (T.inv.own c).past (by
    have e : s.ph = .front := by unfold Stw.S.ph; rw [fl]; exact hp
    show s.q c = true
    unfold Stw.S.q; rw [e, fl]; simp [Stw.Pc.passed, Ne.symm cn])
  have i := T.all.is c hc
  rw [hr] at i
  have := parked i q
  rw [← hm]; exact this

/-- What a collection by the first thread has made of a wait's words when it gives the flag back. -/
theorem gave (o : X.OkO L c) (v : X.OkV c E) (kk : X.KOf c m0 K) (kof : K.Of L c) {X0 : Cll} (ob : X0.C.base = L.base) {r : Nat → UInt64} {g : Gb} {m1 m m5 : A64proof.A} (kn : g.Kn L X0 r m1) (da : (useW (callM (Gb.wm X0 m1.mem)) X0.C.z.1).da = L.da) (od : X0.C.da = L.da)
    (s : g.Sees X c E L X0 r m1) (d : (g.C X0 r m1).Back (Gb.ac X0 m1) (Gb.m0 X0 r m1) m m5) {M : Nat → UInt8} (hM : ∀ y, ¬ g.D y → M y = m.mem y) (st : read64 m1.mem (K.w 25) = 1) (sp : read64 m1.mem (K.w 15) = K.w 4)
    (fr : X.FrO ρ m0 m1.mem) (mv : Mvd E (X.C.sp + 304) ρ m0.mem m1.mem) (fx : Fxs E L.base ρ) :
    ∃ ρ', (X.FrO ρ' m0 M ∧ Mvd E (X.C.sp + 304) ρ' m0.mem M) ∧ Fxs E L.base ρ' := by
  obtain ⟨ρ2, q, p, S⟩ := d.sw
  have hi := v.hi; have hh := v.hh; have lo := v.lo
  have bk : ∀ y, ((X.C.sp + 32 ≤ y ∧ y < E.hi) ∨ ∃ x : UInt64, (Cfg x ∨ Hw E.fs x) ∧ x.toNat = y) → ¬ g.D y → M y = m5.mem y := fun y h n => by
    obtain ⟨a, b⟩ := s.nf y h
    exact (hM y n).trans (d.gv.mem y a b).symm
  have wd : ∀ x : UInt64, X.C.sp + 32 ≤ x.toNat → (x.toNat - (X.C.sp + 32)) % 8 = 0 → x.toNat + 8 ≤ E.hi → read64 M x = ρ2 (read64 m1.mem x) := fun x h1 h2 h3 =>
    (rd_bytes (by omega) fun y hy => bk y (.inl (by unfold Bw at hy; omega)) (s.nd y (by unfold Bw at hy; omega) (by unfold Bw at hy; omega))).trans (coll_word o kk kn da od kof st sp s S h1 h2 h3 lo hh)
  refine ⟨ρ2 ∘ ρ, ⟨fun n hn n' => ?_, mv.comp ⟨fun x h1 h2 h3 => wd x (by omega) (by omega) h3, fun x h => (bk _ (.inr ⟨x, h, rfl⟩) (s.nv x h)).trans (s.un x h _ _ _ _ S)⟩⟩, fx.comp fun u hu => ?_⟩
  · have e := o.eaN hn
    have q : X.C.sp + 64 ≤ (X.C.ea n).toNat ∧ ((X.C.ea n).toNat - (X.C.sp + 32)) % 8 = 0 ∧ (X.C.ea n).toNat + 8 ≤ X.C.sp + 304 := by split at e <;> omega
    exact (wd _ (by omega) q.2.1 (by omega)).trans (congrArg ρ2 (fr n hn n'))
  · refine S.mv.non _ (no_ptr kn.rd.rs.ok s.hs (hu.imp id fun ⟨b, e⟩ => ?_))
    have b4 := kn.rd.coll.base4
    have e1 := ob
    omega

/-- What is asked of the steps while the thread is in the call.  `dn`: whether it is at the end of the first piece, where it is to look at the flag. -/
structure Wt.Aks (L : Wl) (X : Cll) (c : Nat) (E : Env) (Z : Su) (m0 : A64proof.A) (x : Tst) (w : Ws) (wt : Wt) : Prop where
  p1 : ∀ l, wt = .p1 l → (Done X.D (X.C.Q1 m0 l) (w.m c, w.lg c) ∧ ∃ C, Z.act w c = .look C ∧ C.P = X.C.A + 4 * 658) ∨ (¬ Done X.D (X.C.Q1 m0 l) (w.m c, w.lg c) ∧ Z.act w c = .on)
  p4 : ∀ M r l, wt = .p4 M r l → Z.act w c = .on
  own : ∀ g R0 m l, wt = .own g R0 m l → Z.act w c = .on
  /-- where it finds no room its heap is ready for a collection -/
  beg : wt = .look → ∀ K g' R0 M, x.R c = .cm K g' → X.KOf c m0 K → X.C.Beg K g' m0 (w.m c) R0 M → ∃ g : Og, g.Ask L X c E R0 { w.m c with mem := M }

theorem kof_of (o : X.OkO L c) {C : Sf} (co : C.Cok) (f : C.Of L c) (hP : C.P = X.C.A + 4 * 658) (hz : C.z = X.C.z) (hs : C.sp = UInt64.ofNat X.C.sp + 64) (J : ∀ i ∈ Sf.krs 3, m0.reg i = C.K0 i) (J' : m0.reg 24 = C.K0 13) : X.KOf c m0 C := by
  refine ⟨?_, ⟨hP, hz, hs, f.da.trans o.da.symm, J, J'⟩⟩
  have u := co.u; have h1 := f.code; have h2 := f.base; have h3 := f.me; have h4 := f.da; have h6 := f.rb; have h7 := f.cb
  obtain ⟨u', code, base, P, z, da, rb, cb, sp, me, K0⟩ := C
  simp only at u h1 h2 h3 h4 h6 h7 hP hz hs
  subst u
  replace h6 : rb = L.rb c := h6
  clear co f J J'
  subst h1 h2 h3 h4 h6 h7 hP hz hs
  show _ = (⟨3, X.C.code, X.C.base, X.C.A + 4 * 658, X.C.z, X.C.da, X.C.rb, X.C.cb, UInt64.ofNat X.C.sp + 64, me, K0⟩ : Sf)
  rw [o.code, o.base, o.da, o.rb, o.cb]

theorem o7 (o : X.OkO L c) : (X.kc c fun _ => 0).Of L c := by
  refine ⟨o.code, o.base, rfl, o.da, o.tp, o.rb.trans (ite_eq_right (by decide : ¬ (3 = 2))).symm, o.cb, ?_, ?_⟩
  · show _ ≤ (UInt64.ofNat X.C.sp + 64).toNat; rw [o.sp64]; have := o.lo; omega
  · show (UInt64.ofNat X.C.sp + 64).toNat + 8 ≤ _; rw [o.sp64]; have := o.hi; omega

/-- The collection of its own is a `Flow`. -/
theorem oO (o : X.OkO L c) {g : Og} {R0 : Nat → UInt64} {m : A64proof.A} {l : List KEv} (a : g.Ask L X c E R0 m) (h : X.C.Hr E X.D X.a R0 m) :
    Own1 X.D g.U κ L.code L.base (UndF X.D g.U κ L.code L.base ((g.C E X.D X.C X.a R0 m).PO (g.M E X.D X.C X.a R0 m) R0 l) ((g.C E X.D X.C X.a R0 m).QO l) mkO) (Done X.D ((g.C E X.D X.C X.a R0 m).QO l)) (mkO none) := by
  have W := a.rd.flow (κ := κ) (l := l) h (@Rcx.I2.ap ⟨X.D, X.E, True⟩ X.C o.i2)
  rw [o.code, o.base] at W
  exact a.aps.ownF a.ex W

/-- **It finds no room**: from there it collects its own heap. -/
theorem Wt.begin (o : X.OkO L c) (v : X.OkV c E) (h0 : X.HereO c m0) (A : All L c0 y.s w y.R) {g0 g' : Gh} (hr : y.R c = .prog g0) (hp : (y.s.th c).pc = .run) (kk : X.KOf c m0 K) (ku : K.u = 3) (fi : (X.kc c fun _ => 0).Fix w.mem) {R0 : Nat → UInt64} {M : Nat → UInt8}
    (b : X.C.Beg K g' m0 (w.m c) R0 M) (fr : X.FrO ρ m0 w.mem) (mv : Mvd E (X.C.sp + 304) ρ m0.mem w.mem) (fx : Fxs E L.base ρ) {g : Og} (a : g.Ask L X c E R0 { w.m c with mem := M }) :
    (Wt.own g R0 { w.m c with mem := M } (w.lg c)).Is L c0 κ X c E m0 ρ y w := by
  have hl := o.i1.loc
  have l2 := @Rcx.I2.ln ⟨X.D, X.E, True⟩ X.C o.i2
  have mm : ∀ {y}, ¬ Bw (X.C.ea 16) y → M y = w.mem y := fun n => b.mem hl n
  have T := o.thr fi
  have r2 : ∀ i, i < 9 → ∀ y, Bw (X.C.i2 i) y → M y = w.mem y := fun i hi y hy => mm ((@Rcx.I4.ap ⟨X.D, X.E, True⟩ X.C o.i4 i hi).not hy)
  have q2 : ∀ i, i < 9 → read64 M (X.C.i2 i) = read64 w.mem (X.C.i2 i) := fun i hi => rd_bytes (l2 i hi) (r2 i hi)
  have r18 : R0 18 = m0.reg 18 := by
    cases b with
    | now F _ => exact kk.jc.r18 ku F
    | poll F _ _ => exact (ite_eq_right (by decide)).trans (kk.jc.r18 ku F)
    | wait F _ => exact kk.jc.r18 ku F
  have hz : ((w.m c).tp, (w.m c).q) = X.C.z := by
    cases b with
    | now F _ | poll F _ _ => obtain ⟨_, H, -⟩ := kk.jc.pt' F; exact H.fx
    | wait F _ => obtain ⟨_, H, -⟩ := kk.jc.pt (p := 26) F rfl; exact H.fx
  have FR : X.FrO ρ m0 M := fun n hn n' => (rd_bytes (hl.tp n (by omega)) fun y hy => mm ((hl.apn (by omega) (by decide) n').not hy)).trans (fr n hn n')
  have hi := v.hi; have hh := v.hh; have lo := v.lo; have al := v.al
  have MV : Mvd E (X.C.sp + 304) ρ m0.mem M := mv.congr (fun y hy => mm fun q => by
    have q := frame_vs o (by decide : 16 < 28) q
    rcases hy with hy | ⟨x, hx, rfl⟩
    · omega
    · exact (a.rd.rd.fix x hx).2.2.1 ⟨by omega, by omega⟩) hh
  have H : X.C.Hr E X.D X.a R0 { w.m c with mem := M } := by
    refine ⟨⟨?_, (q2 5 (by decide)).trans T.v0, (q2 6 (by decide)).trans T.v1, (q2 7 (by decide)).trans T.v2, T.n0⟩, (q2 4 (by decide)).trans fi.tab, hz, o.a.symm, lo, hi, hh, ?_, ?_, ?_, r18.trans h0.r18,
      fun i hi => Cll.nD (l2 i hi) (@Rcx.I2.od ⟨X.D, X.E, True⟩ X.C o.i2 i hi), l2, fun i hi => o.eD hi, @Rcx.I2.sh ⟨X.D, X.E, True⟩ X.C o.i2, fun y hy => ?_⟩
    · rw [show readZ M 0x10000FF8 4 = readZ w.mem 0x10000FF8 4 from readZ_agree fun i hi => r2 3 (by decide) _ (Bw.of (l2 3 (by decide)) (by omega))]; exact T.gate
    · have := a.rd.rd.s2; omega
    · refine (FR 27 (by decide) (by decide)).trans ?_
      show ρ (m0.reg 28) = _
      rw [h0.r28]; exact fx _ (.inr o.b4)
    · obtain ⟨b, e⟩ := h0.r30
      refine ⟨b, ?_⟩
      rw [show read64 M (X.C.ea 26) = ρ (m0.reg 30) from FR 26 (by decide) (by decide), fx _ (.inr ⟨b, by rw [← o.base]; exact e⟩)]; exact e
    · exact a.aps.d 0 (by decide) (Ne.symm o.c0) .run (.sh 0) nofun (by decide : 0 < 7) trivial y hy
  refine ⟨⟨0, ?_⟩, ⟨a, H⟩, ⟨FR, MV⟩, r18⟩
  obtain ⟨m', e, W⟩ := a.rd.begin (κ := κ) b H o.ent o.bak o.i2 o.i4 kk.jc T
  have W := W (w.v c) (w.lg c)
  rw [o.code, o.base] at W
  obtain ⟨k, u⟩ := rchk_under W (.refl _) (w.m c).mem
  rw [← e] at u
  exact ⟨A, o.c16, ⟨_, hr⟩, hp, ⟨some (.inl (.inl .lc)), k, rfl, u⟩, a.aps.s, a.aps.d⟩

/-- **The same memory, another view of it**: `y` is how things stand after `x`, thread `k` having gone from one thing to the next, without a step.  Where this thread is stays, or goes on to the next place; and if a collection has ended, its words are the moved ones. -/
theorem Wt.turn (o : X.OkO L c) (v : X.OkV c E) (A : wt.Is L c0 κ X c E m0 ρ x w) (fx : Fxs E L.base ρ) (Tx : Tour L c0 κ x w) (Ty : Tour L c0 κ y w) (n : Nx Z k x w y w) (q : k = c → wt.Aks L X c E Z m0 x w) (aq : Asks L c0 Z x w k w')
    (s : ∀ X0 m0' r g m1 n l, x.p = .coll X0 m0' r g m1 n l → g.Sees X c E L X0 r m1) (h0 : X.HereO c m0) : ∃ ρ' wt', Wt.Is L c0 κ X c E m0 ρ' y w wt' ∧ Fxs E L.base ρ' := by
  have cR : k ≠ c → y.R c = x.R c := fun h => by obtain ⟨r, e⟩ := n.R; rw [e]; exact upt_ne (Ne.symm h)
  by_cases hk : k = c
  · subst hk
    have k0 := o.c0
    have ep : y.p = x.p := n.p.elim And.left fun h => absurd h.1 k0
    have nt := n.nt (.inl k0)
    have ot := n.ot k0
    cases wt with
    | p1 l =>
      obtain ⟨e, S, f, mv⟩ := A
      obtain ⟨g, hr⟩ := S.pr
      rw [hr] at nt ot
      have same : Z.act w k = .on → ∃ ρ' wt', Wt.Is L c0 κ X k E m0 ρ' y w wt' ∧ Fxs E L.base ρ' := fun a => by
        have hy : y.R k = .prog g := by
          generalize y.R k = ry at nt
          cases nt with
          | to t => exact t
          | «fin» np => exact absurd trivial np
          | enter e | leave e | look e => rw [a] at e; cases e
        have pc := ((ot.1 trivial).1 (by rw [hy]; trivial)).2
        exact ⟨ρ, .p1 l, ⟨e, S.hand (o1 o) Ty.all (hy.trans hr.symm) pc ⟨rfl, rfl, rfl⟩ fun _ _ => rfl, f, mv⟩, fx⟩
      rcases (q rfl).p1 l rfl with ⟨d, C, a, hP⟩ | ⟨-, a⟩
      · -- it looks at the flag
        by_cases hy : (y.R k).Pr
        · exact same ((ot.1 trivial).1 hy).1
        obtain ⟨g', hy⟩ : ∃ g', y.R k = .cm C g' := by
          generalize y.R k = ry at nt hy
          cases nt with
          | to t => obtain rfl : ry = _ := t; exact absurd trivial hy
          | «fin» np => exact absurd trivial np
          | enter e | leave e => rw [a] at e; cases e
          | look e => rw [a] at e; cases e; exact ⟨_, rfl⟩
        obtain ⟨-, hp, -, co, kf, -, -, hz, hs, J, -, J'⟩ := aq.look (fun h => absurd h k0) g C hr a
        have d0 := d
        obtain ⟨m', l', g1, ⟨⟨⟨-, fx', sp', -, hk⟩, -⟩, -⟩, -, e1⟩ := d
        have e1 : w.m k = m'.lay X.D g1 := e1
        have rg : ∀ {i : Nat}, i < 31 → i ≠ 9 → i ≠ 16 → (w.m k).reg i = m0.reg i := fun a b c => by rw [e1]; exact hk _ a b c
        have q3 : ∀ i ∈ Sf.krs 3, i < 31 ∧ i ≠ 9 ∧ i ≠ 16 := by decide
        have kk : X.KOf k m0 C := kof_of o co kf hP (hz.symm.trans (by rw [e1]; exact fx')) (hs.symm.trans (by rw [e1]; exact sp')) (fun i hi => (rg (q3 i hi).1 (q3 i hi).2.1 (q3 i hi).2.2).symm.trans (J i hi)) ((rg (by decide) (by decide) (by decide)).symm.trans J')
        have fr := (S.come d0 o.i1 kk.jc co kf (kk.fix.mpr f)).2
        have hf : y.p.Fr := by rw [ep]; exact run_fr Tx k0 S.run
        refine ⟨ρ, .look, ⟨C, g', ⟨hy, kk⟩, ⟨by rw [bm_fr hf]; subst e; exact fun n hn _ => fr n hn, by rw [bm_fr hf]; exact mv⟩, fun _ _ _ _ _ _ _ e => by rw [e] at hf; exact hf.elim⟩, fx⟩
      · exact same a
    | look =>
      obtain ⟨K, g, ⟨hr, kk⟩, ⟨fr, mv⟩, pb⟩ := A
      rw [hr] at nt ot
      by_cases hy : (y.R k).Pr
      · -- it has looked, and nobody has the flag
        obtain ⟨-, ⟨hp, F⟩, pc⟩ := (ot.2 id).1 hy
        have hp : (y.s.th k).pc = .run := pc.trans hp
        have hf : y.p.Fr := run_fr Ty k0 hp
        obtain ⟨g', hr'⟩ : ∃ g', y.R k = .prog g' := by
          generalize y.R k = ry at hy
          cases ry <;> first | exact ⟨_, rfl⟩ | exact hy.elim
        rw [← ep, bm_fr hf] at fr mv
        have i := Tx.all.is k o.c16
        rw [hr] at i
        have ku : K.u = 3 := i.1.u
        have fi : (X.kc k fun _ => 0).Fix w.mem := by
          obtain ⟨-, -, ⟨_, -, -, f, -⟩ | ⟨_, -, -, f, -⟩⟩ := i
          · exact kk.fix.mp (f.resolve_left (by rw [ku]; decide))
          · exact kk.fix.mp f
        have T := o.thr fi
        have bg : ∀ {R0 M}, X.C.Beg K g m0 (w.m k) R0 M → ∃ ρ' wt', Wt.Is L c0 κ X k E m0 ρ' y w wt' ∧ Fxs E L.base ρ' := fun b => by
          obtain ⟨g1, a⟩ := (q rfl).beg rfl _ _ _ _ hr kk b
          exact ⟨ρ, _, Wt.begin o v h0 Ty.all hr' hp kk ku fi b fr mv fx a, fx⟩
        rcases F with F | F
        · have r18 := kk.jc.r18 ku F
          by_cases h25 : (w.m k).reg 25 = 0
          · by_cases lt : read64 w.mem (X.C.ea 16) < X.C.lm w.mem
            · exact ⟨ρ, .p4 _ _ _, ⟨Ty.all.room o.c16 hr' hp F o.aps o.code o.base o.ent o.bak o.i2 o.i4 kk.jc T h25 lt, fr, (ite_eq_right (by decide)).trans r18, mv⟩, fx⟩
            · exact bg (.poll F h25 lt)
          · exact bg (.now F h25)
        · have r18 := kk.jc.r18 ku F
          by_cases lt : X.C.wish w.mem (m0.reg 24) ((w.m k).reg 24) < (w.m k).reg 25
          · exact ⟨ρ, .p4 _ _ _, ⟨Ty.all.room' o.c16 hr' hp F o.aps o.code o.base o.bak o.i4 kk.jc lt, fun n hn n' => (Rcx.wM_fr o.i1.loc hn n').trans (fr n hn n'), r18, mv⟩, fx⟩
          · exact bg (.wait F lt)
      · obtain ⟨g', hr'⟩ : ∃ g', y.R k = .cm K g' := by
          generalize y.R k = ry at nt hy
          cases nt with
          | to t => exact t
          | «fin» _ => exact absurd trivial hy
        exact ⟨ρ, .look, ⟨K, g', ⟨hr', kk⟩, by rw [ep]; exact ⟨fr, mv⟩, by rw [ep]; exact pb⟩, fx⟩
    | p4 M r l =>
      obtain ⟨S, fr, r18, mv⟩ := A
      obtain ⟨g, hr⟩ := S.pr
      rw [hr] at nt ot
      have a := (q rfl).p4 M r l rfl
      have hy : y.R k = .prog g := by
        generalize y.R k = ry at nt
        cases nt with
        | to t => exact t
        | «fin» np => exact absurd trivial np
        | enter e | leave e | look e => rw [a] at e; cases e
      have pc := ((ot.1 trivial).1 (by rw [hy]; trivial)).2
      exact ⟨ρ, .p4 M r l, ⟨S.hand (o1 o) Ty.all (hy.trans hr.symm) pc ⟨rfl, rfl, rfl⟩ fun _ _ => rfl, fr, r18, mv⟩, fx⟩
    | own g1 R1 m1 l1 =>
      obtain ⟨⟨μ, S⟩, ⟨a1, H1⟩, fm, r18⟩ := A
      obtain ⟨g, hr⟩ := S.pr
      rw [hr] at nt ot
      have a := (q rfl).own _ _ _ _ rfl
      have hy : y.R k = .prog g := by
        generalize y.R k = ry at nt
        cases nt with
        | to t => exact t
        | «fin» np => exact absurd trivial np
        | enter e | leave e | look e => rw [a] at e; cases e
      have pc := ((ot.1 trivial).1 (by rw [hy]; trivial)).2
      exact ⟨ρ, .own g1 R1 m1 l1, ⟨⟨μ, S.hand (oO o a1 H1) Ty.all (hy.trans hr.symm) pc ⟨rfl, rfl, rfl⟩ fun _ _ => rfl⟩, ⟨a1, H1⟩, fm, r18⟩, fx⟩
  · have pc := n.pc c (Ne.symm hk)
    have hR := cR hk
    cases wt with
    | p1 l => obtain ⟨e, S, f, mv⟩ := A; exact ⟨ρ, .p1 l, ⟨e, S.hand (o1 o) Ty.all hR pc ⟨rfl, rfl, rfl⟩ fun _ _ => rfl, f, mv⟩, fx⟩
    | p4 M r l => obtain ⟨S, fr, r18, mv⟩ := A; exact ⟨ρ, .p4 M r l, ⟨S.hand (o1 o) Ty.all hR pc ⟨rfl, rfl, rfl⟩ fun _ _ => rfl, fr, r18, mv⟩, fx⟩
    | own g1 R1 m1 l1 => obtain ⟨⟨μ, S⟩, ⟨a1, H1⟩, fm, r18⟩ := A; exact ⟨ρ, .own g1 R1 m1 l1, ⟨⟨μ, S.hand (oO o a1 H1) Ty.all hR pc ⟨rfl, rfl, rfl⟩ fun _ _ => rfl⟩, ⟨a1, H1⟩, fm, r18⟩, fx⟩
    | look =>
      obtain ⟨K, g, ⟨hr, kk⟩, ⟨fr, mv⟩, pb⟩ := A
      have hr' := hR.trans hr
      rcases n.p with ⟨ep, -⟩ | ⟨k0, tu⟩
      · exact ⟨ρ, .look, ⟨K, g, ⟨hr', kk⟩, by rw [ep]; exact ⟨fr, mv⟩, by rw [ep]; exact pb⟩, fx⟩
      have is := Tx.all.is c o.c16
      rw [hr] at is
      have pl : x.p.Fr → y.p.Fr → ∃ ρ' wt', Wt.Is L c0 κ X c E m0 ρ' y w wt' ∧ Fxs E L.base ρ' := fun h1 h2 => by
        rw [bm_fr h1] at fr mv
        exact ⟨ρ, .look, ⟨K, g, ⟨hr', kk⟩, by rw [bm_fr h2]; exact ⟨fr, mv⟩, fun _ _ _ _ _ _ _ e => by rw [e] at h2; exact h2.elim⟩, fx⟩
      obtain ⟨px, sx, Rx, μx, Hx⟩ := x
      obtain ⟨py, sy, Ry, μy, Hy⟩ := y
      have tu : px.Tu Z w Hx py Hy := tu
      cases tu with
      | @coll X0 m0' r n H =>
        refine ⟨ρ, .look, ⟨K, g, ⟨hr', kk⟩, ⟨fr, mv⟩, fun _ _ _ _ _ _ _ e => ?_⟩, fx⟩
        exact began Ty o.c0 o.c16 e hr' (by cases e; rfl)
      | @give X0 m0' r g1 m1 n l m m5 H h =>
        obtain ⟨st, sp⟩ := pb _ _ _ _ _ _ _ rfl
        obtain ⟨⟨-, oX, -⟩, ⟨rd, at_, jn⟩, -⟩ := Tx.at_
        obtain ⟨-, d, -⟩ := Ty.at_
        have da : (useW (callM (Gb.wm X0 m1.mem)) X0.C.z.1).da = L.da := (Gb.jn_da jn).trans oX.da
        obtain ⟨ρ', a, b⟩ := gave o v kk is.2.1 oX.base ⟨rd, at_⟩ da oX.da (s _ _ _ _ _ _ _ rfl) d.back h st sp fr mv fx
        exact ⟨ρ', .look, ⟨K, g, ⟨hr', kk⟩, a, nofun⟩, b⟩
      | _ => exact pl trivial trivial

/-- What the others leave alone holds a word of the frame, and what the program sees of memory. -/
theorem Mvd.oth (v : X.OkV c E) {M M' : Nat → UInt8} (h : Mvd E (X.C.sp + 304) ρ m0.mem M) (e : ∀ y, ¬ X.D y → M' y = M y) : Mvd E (X.C.sp + 304) ρ m0.mem M' :=
  h.congr (fun y hy => e y (v.nD y hy).1) v.hh

/-- **A step**, of thread `k`, whichever: this thread is still in the call, where it was; or, without a step, at the next place. -/
theorem Wt.go (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (o : X.OkO L c) (v : X.OkV c E) (A : wt.Is L c0 κ X c E m0 ρ x w) (fx : Fxs E L.base ρ) (Tx : Tour L c0 κ x w) (Ty : Tour L c0 κ y w') (n : Nx Z k x w y w') (ep : y.p = x.p) (ow : w.Own κ L k w')
    (q : k = c → wt.Aks L X c E Z m0 x w) (aq : Asks L c0 Z x w k w') (s : ∀ X0 m0' r g m1 n l, x.p = .coll X0 m0' r g m1 n l → g.Sees X c E L X0 r m1)
    (hD : k ≠ c → x.p.Fr → ∀ z, ¬ X.D z → w'.mem z = w.mem z) (nd : ¬ wt.Dn X c E w) (h0 : X.HereO c m0) : ∃ ρ' wt', Wt.Is L c0 κ X c E m0 ρ' y w' wt' ∧ Fxs E L.base ρ' := by
  by_cases hk : k = c
  · subst hk
    have k0 := o.c0
    have nt := n.nt (.inl k0)
    have ot := n.ot k0
    have stay : w' = w → ∃ ρ' wt', Wt.Is L c0 κ X k E m0 ρ' y w' wt' ∧ Fxs E L.base ρ' := fun e => by
      subst e; exact Wt.turn o v A fx Tx Ty n q aq s h0
    -- what a step in a piece of its own leaves alone
    have kV : ∀ {w' : Ws} {M : Nat → UInt8}, (∀ z, X.D z ∨ X.E z → ¬ Shd z → w'.mem z = w.mem z) → Mvd E (X.C.sp + 304) ρ M w.mem → Mvd E (X.C.sp + 304) ρ M w'.mem := fun h m => m.congr (fun y hy => h y (.inr (v.nD y hy).2.1) (v.nD y hy).2.2) v.hh
    cases wt with
    | p1 l =>
      obtain ⟨e, S, f, mv⟩ := A
      obtain ⟨g, hr⟩ := S.pr
      rw [hr] at nt ot
      by_cases hy : (y.R k).Pr
      · obtain ⟨a, pc⟩ := (ot.1 trivial).1 hy
        rcases (q rfl).p1 l rfl with ⟨-, C, a', -⟩ | ⟨nd', -⟩
        · rw [a] at a'; cases a'
        rcases S.own ok (o1 o) Tx.inv ow with ⟨d, -⟩ | ⟨u, S', c, hz⟩
        · exact absurd d nd'
        have hy' : y.R k = .prog g := by
          generalize y.R k = ry at nt
          cases nt with
          | to t => exact t
          | «fin» np => exact absurd trivial np
          | enter e | leave e | look e => rw [a] at e; cases e
        have u0 : u = 0 := S'.mid.1
        subst u0
        refine ⟨ρ, .p1 l, ⟨e, S'.hand (o1 o) Ty.all (hy'.trans hr.symm) pc ⟨rfl, rfl, rfl⟩ fun _ _ => rfl, o.fixS ok (o7 o) f hz, kV hz mv⟩, fx⟩
      · exact stay ((ot.1 trivial).2 hy)
    | p4 M r l =>
      obtain ⟨S, fr, r18, mv⟩ := A
      obtain ⟨g, hr⟩ := S.pr
      rw [hr] at nt ot
      have a := (q rfl).p4 M r l rfl
      have hy' : y.R k = .prog g := by
        generalize y.R k = ry at nt
        cases nt with
        | to t => exact t
        | «fin» np => exact absurd trivial np
        | enter e | leave e | look e => rw [a] at e; cases e
      have pc := ((ot.1 trivial).1 (by rw [hy']; trivial)).2
      rcases S.own ok (o1 o) Tx.inv ow with ⟨d, -⟩ | ⟨u, S', c, hz⟩
      · exact absurd d nd
      have u0 : u = 0 := S'.mid.1
      subst u0
      exact ⟨ρ, .p4 M r l, ⟨S'.hand (o1 o) Ty.all (hy'.trans hr.symm) pc ⟨rfl, rfl, rfl⟩ fun _ _ => rfl, fr, r18, kV hz mv⟩, fx⟩
    | own g1 R1 m1 l1 =>
      obtain ⟨⟨μ, S⟩, ⟨a1, H1⟩, fm, r18⟩ := A
      obtain ⟨g, hr⟩ := S.pr
      rw [hr] at nt ot
      have a := (q rfl).own _ _ _ _ rfl
      have hy' : y.R k = .prog g := by
        generalize y.R k = ry at nt
        cases nt with
        | to t => exact t
        | «fin» np => exact absurd trivial np
        | enter e | leave e | look e => rw [a] at e; cases e
      have pc := ((ot.1 trivial).1 (by rw [hy']; trivial)).2
      rcases S.own ok (oO o a1 H1) Tx.inv ow with ⟨d, -⟩ | ⟨μ', S', c, hz⟩
      · exact absurd d nd
      exact ⟨ρ, .own g1 R1 m1 l1, ⟨⟨μ', S'.hand (oO o a1 H1) Ty.all (hy'.trans hr.symm) pc ⟨rfl, rfl, rfl⟩ fun _ _ => rfl⟩, ⟨a1, H1⟩, fm, r18⟩, fx⟩
    | look =>
      by_cases hy : (y.R k).Pr
      · obtain ⟨K, g, ⟨hr, kk⟩, -, -⟩ := A
        rw [hr] at ot
        exact stay ((ot.2 id).1 hy).1
      obtain ⟨K, g, ⟨hr, kk⟩, ⟨fr, mv⟩, pb⟩ := A
      rw [hr] at nt ot
      have nf := (ot.2 id).2 hy
      obtain ⟨g', hr'⟩ : ∃ g', y.R k = .cm K g' := by
        generalize y.R k = ry at nt hy
        cases nt with
        | to t => exact t
        | «fin» _ => exact absurd trivial hy
      have kp : ∀ {z}, (∀ i, i < 26 → Cll.Wk i → i ≠ 16 → ¬ Bw ((X.kc k fun _ => 0).w i) z) → w'.mem z = w.mem z := fun h => Tx.all.keepC hκ o.c16 hr nf ow fun i h1 h2 h3 => by rw [kk.w]; exact h i h1 h2 h3
      refine ⟨ρ, .look, ⟨K, g', ⟨hr', kk⟩, ?_, by rw [ep]; exact pb⟩, fx⟩
      rw [ep]
      by_cases hf : x.p.Fr
      · rw [bm_fr hf] at fr mv ⊢
        exact ⟨o.frD fr fun n hn z hz => kp fun i h1 _ h3 => (o.apk n hn i h1 h3).not hz, mv.congr (fun z hz => kp (v.nk z hz)) v.hh⟩
      · have : ∀ M, bm x.p M = bm x.p w.mem := fun M => by
          generalize x.p = px at hf
          cases px <;> first | rfl | exact absurd trivial hf
        rw [this]; exact ⟨fr, mv⟩
  · have pc := n.pc c (Ne.symm hk)
    have hR : y.R c = x.R c := by obtain ⟨r, e⟩ := n.R; rw [e]; exact upt_ne (Ne.symm hk)
    have hm := ow.ne (Ne.symm hk)
    cases wt with
    | p1 l =>
      obtain ⟨e, S, f, mv⟩ := A
      have h := hD hk (run_fr Tx o.c0 S.run)
      exact ⟨ρ, .p1 l, ⟨e, S.hand (o1 o) Ty.all hR pc hm h, o.fixD f h, mv.oth v h⟩, fx⟩
    | p4 M r l =>
      obtain ⟨S, fr, r18, mv⟩ := A
      have h := hD hk (run_fr Tx o.c0 S.run)
      exact ⟨ρ, .p4 M r l, ⟨S.hand (o1 o) Ty.all hR pc hm h, fr, r18, mv.oth v h⟩, fx⟩
    | own g1 R1 m1 l1 =>
      obtain ⟨⟨μ, S⟩, ⟨a1, H1⟩, fm, r18⟩ := A
      exact ⟨ρ, .own g1 R1 m1 l1, ⟨⟨μ, S.hand (oO o a1 H1) Ty.all hR pc hm (hD hk (run_fr Tx o.c0 S.run))⟩, ⟨a1, H1⟩, fm, r18⟩, fx⟩
    | look =>
      obtain ⟨K, g, ⟨hr, kk⟩, ⟨fr, mv⟩, pb⟩ := A
      refine ⟨ρ, .look, ⟨K, g, ⟨hR.trans hr, kk⟩, ?_, by rw [ep]; exact pb⟩, fx⟩
      rw [ep]
      by_cases hf : x.p.Fr
      · rw [bm_fr hf] at fr mv ⊢
        have h := hD hk hf
        exact ⟨o.frD fr fun n hn z hz => h z (o.eD hn z hz), mv.oth v h⟩
      · have : ∀ M, bm x.p M = bm x.p w.mem := fun M => by
          generalize x.p = px at hf
          cases px <;> first | rfl | exact absurd trivial hf
        rw [this]; exact ⟨fr, mv⟩

/-! ## Into the call, and back -/

/-- **The thread is at the call.** -/
theorem Wt.start (o : X.OkO L c) (v : X.OkV c E) (T : Tour L c0 κ x w) {g : Gh} (hr : x.R c = .prog g) (hp : (x.s.th c).pc = .run) (h : X.HereO c (w.m c)) : (Wt.p1 (w.lg c)).Is L c0 κ X c E (w.m c) id x w :=
  ⟨rfl, Solo.start T.all o.c16 hr hp o.aps o.code o.base o.ent o.i1 o.i2 h.pc h.sp h.fx h.fix.tab o.kk.ok.da0 h.fix.arm, h.fix, .id (fun _ _ => rfl) v.hh⟩

/-- What it is when it is back from the call `m0`, its words having become what `ρ` says. -/
structure Wt.Hm (X : Cll) (E : Env) (m0 : A64proof.A) (ρ : UInt64 → UInt64) (m : A64proof.A) : Prop where
  reg : ∀ r, r < 31 → r ≠ 16 → r ≠ 18 → r ≠ 24 → r ≠ 25 → m.reg r = ρ (m0.reg r)
  x18 : m.reg 18 = m0.reg 18
  sp : m.sp = m0.sp
  pc : m.pc = ρ (m0.reg 30)
  fx : (m.tp, m.q) = X.C.z
  mem : Mvd E (X.C.sp + 304) ρ m0.mem m.mem

/-- It is back, without a collection of its own. -/
theorem Wt.home4 (h0 : X.HereO c m0) {M : Nat → UInt8} {r : Nat → UInt64} {l : List KEv} (A : (Wt.p4 M r l).Is L c0 κ X c E m0 ρ x w) (d : Done X.D (X.C.Q3 M r l) (w.m c, w.lg c)) : Wt.Hm X E m0 ρ (w.m c) := by
  obtain ⟨S, fr, r18, mv⟩ := A
  have F : ∀ n, n < 28 → frO.getD n 0 < 31 ∧ frO.getD n 0 ≠ 18 := by decide
  obtain ⟨-, a, -, b, c', e, -⟩ := S.none (m0 := { m0 with reg := fun i => if i = 18 then m0.reg 18 else ρ (m0.reg i) }) d h0.sp (r18.trans (show m0.reg 18 = if 18 = 18 then m0.reg 18 else ρ (m0.reg 18) from (ite_eq_left rfl).symm)) fun n hn n' => by
    obtain ⟨f1, f2⟩ := F n hn
    rw [fr n hn n']
    unfold _root_.A64proof.A.rs; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right f2]
  exact ⟨fun i h1 h2 h3 h4 h5 => (a i h1 h2 h4 h5).trans (ite_eq_right h3), (a 18 (by decide) (by decide) (by decide) (by decide)).trans (show (if (18 : Nat) = 18 then m0.reg 18 else ρ (m0.reg 18)) = m0.reg 18 from ite_eq_left rfl), b, c'.trans (show (if (30 : Nat) = 18 then m0.reg 18 else ρ (m0.reg 30)) = ρ (m0.reg 30) from ite_eq_right (by decide)), e, mv⟩

/-- **It is back**, and its words have become what some `ρ` says, whether it has collected its own heap or not. -/
theorem Wt.home (o : X.OkO L c) (v : X.OkV c E) (h0 : X.HereO c m0) (A : wt.Is L c0 κ X c E m0 ρ x w) (d : wt.Dn X c E w) (fx : Fxs E L.base ρ) : ∃ ρ', Wt.Hm X E m0 ρ' (w.m c) ∧ Fxs E L.base ρ' := by
  cases wt with
  | p1 _ | look => exact d.elim
  | p4 M r l => exact ⟨ρ, Wt.home4 h0 A d, fx⟩
  | own g R0 m l =>
    obtain ⟨-, ⟨a, H⟩, ⟨fr, mv⟩, r18⟩ := A
    obtain ⟨ρ1, ⟨rg, x18, sp, pc, z⟩, ⟨st, vis⟩, f1⟩ := a.rd.home H (fun y hy => (v.nD y hy).1) d
    rw [o.base] at f1
    have F : ∀ n, n < 28 → frO.getD n 0 ≠ 31 := by decide
    have rf : ∀ n, n < 28 → n ≠ 16 → read64 m.mem (X.C.ea n) = ρ (m0.reg (frO.getD n 0)) := fun n hn n' => by
      have := fr n hn n'
      unfold _root_.A64proof.A.rs at this; rwa [ite_eq_right (F n hn)] at this
    refine ⟨ρ1 ∘ ρ, ⟨fun r hr n16 n18 n24 n25 => ?_, x18.trans r18, sp.trans h0.sp.symm, pc.trans (congrArg ρ1 (rf 26 (by decide) (by decide))), z, ⟨fun x h1 h2 h3 => (st x h1 h2 h3).trans (congrArg ρ1 (mv.st x h1 h2 h3)), fun x hx => (vis x hx).trans (mv.vis x hx)⟩⟩, fx.comp f1⟩
    obtain ⟨n, hn, n', rfl⟩ := (by decide : ∀ r, r < 31 → ¬ (r = 16 ∨ r = 24 ∨ r = 25 ∨ r = 18) → ∃ n, n < 28 ∧ n ≠ 16 ∧ frO.getD n 0 = r) r hr (by omega)
    exact (rg n hn).trans (congrArg ρ1 (rf n hn n'))

/-- There it is in the program, and runs. -/
theorem Wt.Is.prg (A : wt.Is L c0 κ X c E m0 ρ x w) (d : wt.Dn X c E w) : (∃ g, x.R c = .prog g) ∧ (x.s.th c).pc = .run := by
  cases wt with
  | p1 _ | look => exact d.elim
  | p4 M r l => exact ⟨A.1.pr, A.1.run⟩
  | own g R0 m l => obtain ⟨⟨_, S⟩, -⟩ := A; exact ⟨S.pr, S.run⟩

/-- **What the call did**, `m` being the machine as the program has it there: what a collection does, `ρ` being all of those together that the thread has waited for. -/
theorem did_wait (he : E.Ok) (o : X.OkO L c) (v : X.OkV c E) {m m2 : A64proof.A} {D : Nat → Prop} {gs : Nat → UInt8} {p : UInt64} {l : List KEv} (hm : m0 = ({ m with pc := p } : A64proof.A).lay D gs) (h0 : X.HereO c m0)
    (H : Wt.Hm X E m0 ρ m2) (fx : Fxs E L.base ρ) (vs : ∀ y, Vs E (X.C.sp + 304) y → ¬ D y) : (gcT m2 ρ).Did E m l m2 (l2 m2 l) := by
  have hr : m0.reg = m.reg := by rw [hm]; rfl
  have hs : m0.sp = m.sp := by rw [hm]; rfl
  have ht : (m0.tp, m0.q) = (m.tp, m.q) := by rw [hm]; rfl
  have hv : ∀ y, Vs E (X.C.sp + 304) y → m0.mem y = m.mem y := fun y h => by rw [hm]; exact lay_out (vs y h)
  have hhi := v.hh; have hi := v.hi; have lo := v.lo; have al := v.al
  have sn : m.sp.toNat = X.C.sp + 304 := by
    rw [← hs, h0.sp, show UInt64.ofNat X.C.sp + 304 = UInt64.ofNat X.C.sp + UInt64.ofNat 304 from rfl, upp (by rw [o.spn]; omega), o.spn]
  have tq := (H.fx.trans h0.fx.symm).trans ht
  refine ⟨?_, ⟨congrArg Prod.fst tq, congrArg Prod.snd tq⟩, ⟨fun i h1 h2 h3 h4 => ?_, H.sp.trans hs, fun x hx => ?_⟩, _, _, rfl, fun x _ => ⟨rfl, rfl⟩⟩
  · rw [H.pc, fx _ (.inr (by rw [← o.base]; exact h0.r30)), hr]
  · show _ = if i = 18 ∨ i = 28 then m.reg i else if i = 24 then m2.reg 24 else if i = 25 then m2.reg 25 else ρ (m.reg i)
    by_cases c0 : i = 18
    · subst c0; exact (H.x18.trans (congrFun hr 18)).trans (ite_eq_left (.inl rfl)).symm
    by_cases c2 : i = 24
    · subst c2; rfl
    by_cases c3 : i = 25
    · subst c3; rfl
    have e := H.reg i h4 h1 c0 c2 c3
    by_cases c1 : i = 28
    · subst c1; rw [e, h0.r28, fx _ (.inr o.b4), ← h0.r28, hr]; rfl
    rw [ite_eq_right (by omega), ite_eq_right c2, ite_eq_right c3, e, hr]
  · rcases hx with hx | hx | hx
    · have hx : m.sp.toNat ≤ x.toNat ∧ x.toNat < E.hi := hx
      rw [Gc.mach_in (by omega) hx.2]
      unfold stkM
      generalize hc : m.sp.toNat + 8 * ((x.toNat - m.sp.toNat) / 8) = a
      have oc : (UInt64.ofNat a).toNat = a := on (by omega)
      rw [ite_eq_left ⟨hx.1, by omega⟩]
      have b1 : X.C.sp + 304 ≤ (UInt64.ofNat a).toNat := by omega
      have b2 : ((UInt64.ofNat a).toNat - (X.C.sp + 304)) % 8 = 0 := by rw [oc, ← hc, sn, Nat.add_sub_cancel_left]; exact Nat.mul_mod_right 8 _
      have b3 : (UInt64.ofNat a).toNat + 8 ≤ E.hi := by omega
      have b8 : (UInt64.ofNat a).toNat + 8 ≤ 2 ^ 64 := by omega
      have b4 : Bw (UInt64.ofNat a) x.toNat := by unfold Bw; omega
      have e := H.mem.st (UInt64.ofNat a) b1 b2 b3
      have e' : read64 m0.mem (UInt64.ofNat a) = read64 m.mem (UInt64.ofNat a) := rd_bytes b8 fun y hy => hv y (.inl (by obtain ⟨y1, y2⟩ := hy; exact ⟨by omega, by omega⟩))
      rw [e'] at e
      show m2.mem x.toNat = write64 m.mem (UInt64.ofNat a) (ρ (read64 m.mem (UInt64.ofNat a))) x.toNat
      rw [← e]
      exact word_byte (a := UInt64.ofNat a) b8 b4
    · exact (Gc.mach_O (g := gcT m2 ρ) hx).symm
    · rw [Gc.mach_T he (he.fixT hx)]
      exact (H.mem.vis x hx).trans (hv _ (.inr ⟨x, hx, rfl⟩))
end
end A64proof.Gcr
