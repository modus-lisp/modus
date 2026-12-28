import Mvmproof.Proofs.SiteFin

/-!
# What the join asks, from where things are

`Now.held`: all of `Held`.  `Now.fits`: the collection is one of `K`'s words.  `Now.of`: what the coroutines keep (`Sys.Chk`), `Site` and `Need` are enough.  `cols`: what is so of the heap and the collector's words at a call is so after it.
`co_real'`: `co_real`, with `Site` asked once, and at each collection only `Need`.
-/
namespace Mvmproof.Co
variable [Gca]
open Mvmproof Mvmproof.Gcp

section
variable {ι : Type} [DecidableEq ι] {S : Sys ι} {K : Fxd ι} {i : ι} {d : Dm} {m0 : X} {code : List UInt8} {base A : Nat}

namespace Now
/-- A byte the collector does not write: none of its words, nor of those it looks at, on no stack below its top, not in the bitmaps. -/
theorem quiet (h : Now S K d i m0) {y : Nat} (c : Cln S K i y) (b : ¬ S.G.bm.In y) (t : ∀ j, S.lz j ≤ y → S.tpn j ≤ y) : (Cl S K d m0 code base A).Quiet y ∧ (Cl S K d m0 code base A).Unw y := by
  have r := h.rsp
  have s : y < S.lz i ∨ (m0.reg 4).toNat ≤ y := by have := t i; omega
  have ww : ∀ {n a}, n < 46 → (K.wl S.gs (S.Y.fs i))[n]? = some a → ¬ Bw a y := fun {n a} hn e =>
    c.2 a (List.mem_of_getElem? (i := n) (by unfold Fxd.ww; rw [List.getElem?_take_of_lt hn]; exact e))
  refine ⟨⟨h.off (by omega), b, fun q => by have := h.w0 q; omega, fun a q => ?_, fun j hj => ww (by omega) (h.wd hj)⟩, fun j h1 h2 => ?_⟩
  · rcases h.dw q with q | ⟨j, q, l, -⟩
    · exact c.1 a q
    · have := t j; have := t i; have := h.lo1 j; rcases q with ⟨rfl, q⟩ | ⟨-, q⟩ <;> omega
  · rw [h.ea (by omega)]
    by_cases k : j < 17
    · have := h.eaL k; have : 8 ≤ no j ∧ no j ≤ 152 := by unfold no; split <;> (try split) <;> omega
      unfold Bw; omega
    · refine ww ?_ (h.eaH (by omega) (by omega))
      exact (by decide : ∀ k, k < 7 → ix (k + 17) < 46) (j - 17) (by omega) |> fun q => by rwa [show j - 17 + 17 = j by omega] at q

/-- **All that the join asks for at a call.** -/
theorem held (h : Now S K d i m0) (rip : m0.rip + 5 < 2 ^ 64) (ra : Npt S.Hb (UInt64.ofNat (m0.rip + 5))) : Held S (Cl S K d m0 code base A) i m0 where
  all := ⟨_, h.all⟩
  fin := h.fin
  stk := h.stk
  ent := h.ent rip
  h y q := h.s.hb y (h.cH q)
  bm := rfl
  ct := h.ct
  big := by have := h.num; exact ⟨by show 65536 ≤ d.hi - d.lo; omega, by show K.ts d + K.n < _; omega⟩
  gs := h.gs
  own := by rw [show rgn (Cl S K d m0 code base A).M0 = 0x10000040 from h.rgn_]; exact h.v (a := 0x10000068) (by simp)
  fr := by
    have r := h.rsp; have := h.hi; rw [bp_, h.bp]
    refine ⟨by omega, fun c h1 h2 => ?_⟩
    have e : (UInt64.ofNat c).toNat = c := on (by omega)
    refine ⟨fun o => h.nlz (.inl o) i (by rw [e]; omega), fun j ne s => ?_⟩
    unfold Lay.stk at s; rw [e] at s
    exact h.ast ne (by omega) s ⟨by omega, by omega⟩
  last j c c8 h1 h2 h3 := by
    have t := h.s.top j; have t3 := h.y.al j; have l1 := h.lo1 j
    have t2 : S.tpn j ≤ c := h2
    refine ⟨by omega, ?_, fun b b1 b2 => ?_⟩
    · have e : (UInt64.ofNat c).toNat = c := on (by omega)
      exact (h.s.ra _ (h.vt j _ ⟨by rw [e]; exact c8, by rw [e, t.2.2.2.2.1]; exact t2, by rw [e]; omega⟩)).ptr fun _ _ q => q.1
    have sb := h.s.stk j b (by omega) (by omega)
    have q := h.quiet (code := code) (base := base) (A := A) (y := b) ⟨fun a ha q => ((h.s.rw_ i a ha).2.2 b q.1 q.2).2.2 j ⟨by omega, by omega⟩, fun a ha q => ?_⟩ sb.2.1 fun k hk => ?_
    · exact ⟨q.1, fun q => sb.1 (h.cH q), q.2⟩
    · obtain ⟨n, hn, e⟩ := List.getElem_of_mem ha
      have l : n < 46 := by unfold Fxd.ww at hn; rw [List.length_take] at hn; omega
      have e : (K.wl S.gs (S.Y.fs i))[n]? = some a := by
        have := List.getElem?_eq_some_iff.mpr ⟨hn, e⟩
        unfold Fxd.ww at this; rwa [List.getElem?_take_of_lt l] at this
      exact ((h.wlF e (by omega)).h b q).2.2 j ⟨by omega, by omega⟩
    · by_cases e : j = k
      · subst e; omega
      · refine Classical.byContradiction fun n => ?_
        have := h.s.top k
        exact h.ast e (y := b) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  tp j := by have t := (h.s.top j).2.2.2.2; rw [t.1]; exact ⟨t.2, Nat.le_refl _⟩
  ra w q := q.elim (h.s.ra w) fun e => e ▸ ra
  win y q := by
    obtain ⟨c, b⟩ := h.s.qw i y q
    refine h.quiet c b fun j hj => ?_
    have n := h.nlz (.inr (q.elim (fun w => ⟨i, w⟩) fun ⟨k, r⟩ => ⟨k, r.1⟩)) j
    have := h.s.top j; omega
  rest y o cc nh nc := by
    refine (h.s.qr i y o cc nh nc).imp (fun c => h.quiet c (fun q => nc (h.ok.bm.2 y q).2) fun j hj => ?_) id
    have n := h.nlz (.inl o) j; have := h.s.top j; omega
  src x k q := by
    obtain ⟨a, b, m⟩ := h.marks
    have o := m.obj x k q
    show (d.lo ≤ x ∧ x < d.hi) ∨ (d.la ≤ x ∧ x < d.lb)
    omega

/-- It is `K`'s collector. -/
theorem fits (h : Now S K d i m0) : Fits K.toCs0 d (Cl S K d m0 code base A) where
  lo := rfl
  hi := rfl
  ts := h.ts
  te := rfl
  la := h.num.2.1
  cb := h.cb
  cnt := by
    have := h.rd (j := 18) (by omega)
    simp only [Fxd.eaX, Fxd.evX] at this; exact this
  d88 := ⟨h.d88D, h.d88r, by
    rw [bp_, h.bp]
    have q := h.eaS (j := 40) (by omega) (by omega)
    simp only [Fxd.eaX, show (0x10000D88 : UInt64).toNat = 0x10000D88 from rfl] at q
    have := h.rsp; have := h.hi; omega⟩
end Now

/-- What the coroutines are told of a collection, `S.Cg` and `S.Y.col`, is that it is one, and of `K`'s words that they are right; and what they keep of the words that say how deep the binding stacks are (`S.Bd`) puts what is bound where `K` says. -/
structure Tie (S : Sys ι) (K : Fxd ι) : Prop where
  cg : ∀ {d M}, S.Cg d M ↔ Cwd K.toCs0 d M
  col : ∀ {i r M b a h1}, Moved S.Y S.Hb S.Mk S.Ch r M a h1 → ((∃ n m d, S.Cg d M ∧ Gcp.Mks S.G.bm d M n m) → ∃ d, S.Cg d (a.oput M) ∧ Gcp.Mks S.G.bm d (a.oput M) (a.reg 12).toNat h1) → S.Y.col i (.gc r M b) a
  bd : ∀ {j M}, S.Bd j M → ∀ c, Bnw M (bwin K.d60 (S.Y.fs j)) c → K.Zb j c

variable {r : Roots} {M : Nat → UInt8} {b : Bases}

/-- The collector's words, in memory that is the same to the program. -/
theorem Site.cwd (s : Site S K) {M M' : Nat → UInt8} (h : Cwd K.toCs0 d M) (e : ∀ x, S.Y.O x → M' x.toNat = M x.toNat) : Cwd K.toCs0 d M' :=
  h.keep (fun y q => e y (s.so y q).1) fun a ha i hi => e _ (s.wo a ha i hi)

/-- **At a call in a coroutine's run, all is known that is needed**: what the coroutines keep says where the heap is and that the collector's words are right. -/
theorem Now.of (s : Site S K) (t : Tie S K) (hS : S.Ok) (hY : S.Y.Ok) (g : S.gc = true) (ck : S.Chk i r M) (hE : EvOk S.Y.O (S.Y.stk i) (S.Y.fs i) (S.Y.V i) (.gc r M b) (.gc m0)) (lo : S.Y.Low i m0.mem) (hb : b = S.sb i) (n : ∀ d, Cwd K.toCs0 d m0.mem → Need S K d m0) : ∃ d, Now S K d i m0 := by
  obtain ⟨e, va, vl, hT, al, cu, bk, -, r14, -⟩ := ck
  obtain ⟨e1, e2, e3, e4, -, e5, e6⟩ := hE
  have cM := t.cg.mp (al.2.cg g)
  have c := s.cwd cM e2
  have mk := (al.2.mks g).mks
  have ga := al.1 i i fun _ => S.Y.nilA i
  refine ⟨e.d, s, c, n _ c, e3.trans hb, by rw [(e1 14 vl r14).2]; exact al.2.nz, e4.1, e4.2, e5, hS, hY, ?_, ?_, cu.2.2.keep hS fun hx ht => (In8.rd (hS.twV hx ht) fun y hy => (e2 y (hS.O hy).1).symm).symm, lo, fun j => ?_, fun j c => t.bd (hS.bdk (bk j) fun y q _ => e2 y (hS.bz q).1) c⟩
  · rw [← readZ_8, readZ_congr fun k hk => e2 _ (hS.O0 (hS.sw0.rtop k hk).1).1]
    exact cu.2.1.trans (hlf (by have := (ga.gi.top _ (hS.id i).1 (hS.id i).2).2; have : (S.G.top (S.id i)).toNat < 2 ^ 48 := this; omega))
  · refine ⟨_, _, mk.same hS.bm.1.ok (fun a ha => read64_agree fun k hk => e2 _ (hS.cfg0 a ha k hk).1) (fun y hy => ?_) fun y hy => ?_⟩
    · have q := on (hS.bm.1.ok.in64 hy)
      have := e2 (UInt64.ofNat y) (hS.bb (show S.G.bm.In _ by rw [q]; exact hy)).2.2.2.1
      rwa [q] at this
    · have d1 := mk.fst hy
      have q : (UInt64.ofNat y).toNat = y := on (by have := mk.rng; unfold Dm.In at d1; omega)
      have := e2 (UInt64.ofNat y) (hS.hb (s.hb _ (by rw [q]; exact cM.in_ d1))).1
      rwa [q] at this
  · by_cases q : j = i
    · exact q ▸ e6
    · exact (lo j q).2

/-- **After the collection it is so again.** -/
theorem cols (h : Now S K d i m0) (t : Tie S K) : Cols S (Cl S K d m0 code base A) i m0 := fun r M b a hE m k => by
  refine t.col m fun ⟨n1, n2, d', hc, _⟩ => ?_
  have hc := t.cg.mp hc
  have b1 := h.s.big; have b2 := h.s.dj
  obtain rfl := hc.uniq (h.s.cwd h.c fun x hx => (hE.2.1 x hx).symm) (by omega) (by omega)
  exact ⟨_, t.cg.mpr (hc.aft h.fits m k h.s.so h.s.wo), k.mks⟩

omit [DecidableEq ι] in
/-- A call is in the code. -/
theorem CallAt.lt {m : X} (h : CallAt code base m) : base ≤ m.rip ∧ m.rip < base + code.length := by
  obtain ⟨h1, t, h2, -⟩ := h
  refine ⟨h1, Classical.byContradiction fun q => ?_⟩
  rw [List.drop_eq_nil_of_le (by omega)] at h2
  exact absurd h2 nofun

omit [DecidableEq ι] in
/-- Whether the collector's code is in the program's does not depend on the call. -/
theorem InCode.same {C C' : Rcx} (h : InCode C code base) (h1 : C'.code = C.code) (h2 : C'.base = C.base) (h3 : C'.A = C.A) : InCode C' code base where
  code_ := h1.trans h.code_
  base_ := h2.trans h.base_
  parts := ⟨h3 ▸ h.parts.lo, by rw [h1, h2, h3]; exact h.parts.a, by rw [h1, h2, h3]; exact h.parts.b, by rw [h1, h2, h3]; exact h.parts.d, by rw [h1, h2, h3]; exact h.parts.e, by rw [h1, h2, h3]; exact h.parts.f, by rw [h1, h2, h3]; exact h.parts.l⟩
  swap := ⟨by rw [h1, h2, h3]; exact h.swap.a, by rw [h1, h2, h3]; exact h.swap.b, by rw [h1, h2, h3]; exact h.swap.c, by rw [h1, h2, h3]; exact h.swap.x, by rw [h1, h2, h3]; exact h.swap.d, by rw [h1, h2, h3]; exact h.swap.e⟩
  ent := by rw [h1, h2]; exact h.ent
  at_ := by rw [h3]; exact h.at_
  tab := by rw [h1, h2, h3]; exact h.tab

/-- **The coroutines on the real machine, from one collection to the next.**  Where the collector's things are and what is in its words is asked of the memory the program starts in (`Site`, `Tie`; that the words are right then is in the coroutines' invariant there).
Of each call of the collector only `Need` is asked, which says something only while there is something in the lock arena.  The coroutines come to the end their spec has, or the heap is too full at one of the calls (`Sys.Out`). -/
theorem co_real' {P : Prog} {ent obj : Nat → Nat} {adr : Nat → Nat → Nat} {D : ι → Strand} {R : ι → (Nat → Ans) → Stt → Ends} {i0 : ι} {real : Nat → X}
    (hS : S.Ok) (hY : S.Y.Ok) (g : S.gc = true) (s : Site S K) (t : Tie S K)
    (size : ∀ j, S.Y.lo j + (D j).z + 8 ≤ S.Y.hi j ∧ S.Y.hi j < 2 ^ 64) (al : ∀ j, (S.Y.lo j + (D j).z) % 8 = 0) (win : ∀ j, (D j).L.length = (D j).h + 1 ∧ (D j).h ≤ 512 ∧ Win (S.Y.fs j) (D j).L m0.mem)
    (tw : ∀ j, S.Y.lo j + (D j).z ≤ S.Y.tp j ∧ S.Y.V j m0.mem)
    (ob : ∀ j, Obeys S.Y S.P P S.gc D R i0 m0.stt j)
    (e0 : Entered S.P i0 (fun _ => ⟨0, fun _ => none, fun _ => none, fun _ => 0, 0, 0, _root_.id, 0⟩) m0.stt []) (z0 : (m0.reg 4).toNat = S.Y.lo i0 + (D i0).z)
    (ip0 : m0.rip = ent (D i0).f ∨ m0.rip = obj (D i0).f) (fr : ∀ k, k ≠ i0 → S.live m0.mem k → Fresh S.Y S.P ent obj D k m0.mem)
    (hP : Placed P S.gc code base ent obj adr) (hra : ∀ f pc, S.Y.ra (.ofNat (adr f pc))) (hx : ExeR S.Y.O code base real)
    (hk : Grants code base real ∨ ∀ j κ s c M w, R j κ s ≠ .off (.call c M :: w)) (h0 : real 0 = m0) {js : List ι} (hjs : ∀ j, j ∈ js)
    {C0 : Rcx} (col : InCode C0 code base) (ret : base + code.length + 5 ≤ 2 ^ 64 ∧ ∀ a, base ≤ a → a < base + code.length + 5 → Npt S.Hb (UInt64.ofNat a))
    (need : ∀ {n i r M b d}, CallAt code base (real n) → EvOk S.Y.O (S.Y.stk i) (S.Y.fs i) (S.Y.V i) (.gc r M b) (.gc (real n)) → S.Chk i r M → Cwd K.toCs0 d (real n).mem → Need S K d (real n)) :
    Woven code base S.Y ent obj D R i0 m0 (fun n => real (kept S.Y code base real n)) ∨ S.Out code base real :=
  co_real hS hY g size al win tw ob e0 z0 ip0 fr hP hra hx hk h0 hjs fun {n i r M b} ca hE lo ck sb => by
    obtain ⟨d, w⟩ := Now.of s t hS hY g ck hE lo sb fun d c => need ca hE ck c
    have l := CallAt.lt ca
    exact ⟨Cl S K d (real n) code base C0.A, col.same col.code_.symm col.base_.symm rfl, w.held (by omega) (ret.2 _ (by omega) (by omega)), cols w t⟩
end
end Mvmproof.Co
