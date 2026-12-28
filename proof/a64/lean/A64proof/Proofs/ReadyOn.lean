import A64proof.Proofs.Settled

/-!
# A heap that is ready stays ready

`Ready` is what a program must have brought about when it calls the collector.  Here: it need be shown only of the start.

* `Ready.swept`: a collection leaves a heap that is ready, in the other space.
* `Ready.keep`: what changes only the heap, the marks and words that the collector does not go by keeps it, if it keeps the marks right (`Kept`); so do an allocation (`Ready.opM`, `Ready.bM`)
  and a store (`Ready.store`).
* `Ready.win`: so does what changes how many values or bindings there are, or where the bindings are, if the new roots are where roots can be.
* `Alive`: `Ready` for some space, and the allocation limit is where a collection puts it.  With that a GC check that lets the program on says there is room (`Alive.room`).
* `st_alive`: in `Env.st`, if the heap is so at the start, it is so after every collection.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

section
variable {E : Env} {G : Geo} {M M' : Nat → UInt8} {va va' tp : UInt64}

/-- The config words. -/
abbrev cfL : List UInt64 := [0x10000E00, 0x10000E18, 0x10000E40]
/-- The words that say how many values and bindings there are, and where the bindings begin: a program changes them. -/
def cntL (tp hb : UInt64) : List UInt64 := [268435600 + tp, 268435456 + hb + 3160, 268435456 + hb + 3168]

/-- A root is where one can be. -/
def RtOk (E : Env) (G : Geo) (kw : List UInt64) (c : Nat) : Prop :=
  c % 8 = 0 ∧ c + 8 < 2 ^ 64 ∧ ∀ y, c ≤ y → y < c + 8 → ¬ G.H y ∧ ¬ G.In y ∧ ¬ Env.Sb E y ∧ (∀ a ∈ kw, ¬ Bw a y) ∧ ∀ x : UInt64, x.toNat = y → ¬ (Cfg x ∨ Hw E.fs x)

theorem Rdy.ncnt (r : Rdy E G M va tp) (i : Nat) (hi : i ≠ 26 ∧ i ≠ 28 ∧ i ≠ 29) {x : UInt64} (e : (kws M tp)[i]? = some x) : x ∉ cntL tp (hbW M tp) := fun q => by
  simp only [cntL, List.mem_cons, List.not_mem_nil, or_false] at q
  rcases q with rfl | rfl | rfl
  · exact hi.1 (r.ix e (j := 26) rfl)
  · exact hi.2.1 (r.ix e (j := 28) rfl)
  · exact hi.2.2 (r.ix e (j := 29) rfl)

/-- With threads: where the words are that say where the block is. -/
theorem thAt (hr : (useW M tp).da ≠ 0) : (kws M tp)[31]? = some (0x1000FFE8 + tp) ∧ (kws M tp)[32]? = some ((useW M tp).cb + 16) ∧
    (∃ i, (i = 14 ∨ 30 < i) ∧ (kws M tp)[i]? = some (0x10000F08 + (useW M tp).cpu <<< (2 : Nat).toUInt64)) ∧ (kws M tp)[33]? = some ((useW M tp).da + 0x13050) := by
  have k : ∀ j, (kws M tp)[31 + j]? = (thL (useW M tp) tp)[j]? := kw_th
  have e : thL (useW M tp) tp = _ := ite_eq_right hr
  refine ⟨by rw [k 0, e]; rfl, by rw [k 1, e]; rfl, ?_, by rw [k 2, e]; rfl⟩
  by_cases c : (useW M tp).cpu = 0
  · refine ⟨14, .inl rfl, ?_⟩
    show some (0x10000F08 : UInt64) = _; rw [c]; rfl
  · exact ⟨34, by omega, by rw [k 3, e, ite_eq_right c]; rfl⟩

/-- Where those words are the same, so is the block, and what is asked of them. -/
theorem Rdy.use (r : Rdy E G M va tp) (w : ∀ i x, (kws M tp)[i]? = some x → i = 11 ∨ i = 13 ∨ i = 14 ∨ 30 < i → read64 M' x = read64 M x) :
    useW M' tp = useW M tp ∧ ((readZ M' 0x10000FF8 4 = 0 ∧ read64 M' 0x10000F08 = 0 ∧ read64 M' 0x10000DA8 = 0) ∨
    (readZ M' 0x10000FF8 4 ≠ 0 ∧ (useW M' tp).rb ≠ 0 ∧ (useW M' tp).da ≠ 0 ∧ read64 M' ((useW M' tp).da + 0x13050) ≠ 0)) := by
  have hg := gate_of (w 13 _ rfl (by decide)); have d := w 11 _ rfl (by decide); have f := w 14 _ rfl (by decide)
  rcases r.whB with ⟨g, f0, d0⟩ | ⟨g, n0, nd, ar⟩
  · exact ⟨(use_1 (hg.trans g)).trans (use_1 g).symm, .inl ⟨hg.trans g, f.trans f0, d.trans d0⟩⟩
  · obtain ⟨t0, t1, ⟨i2, h2, t2⟩, t3⟩ := thAt nd
    have w0 := w _ _ t0 (by decide); have w1 := w _ _ t1 (by decide); have w2 := w _ _ t2 (by omega); have w3 := w _ _ t3 (by decide)
    have us : useW M tp = _ := ite_eq_right g
    have u : useW M' tp = useW M tp := by
      rw [us] at w1 w2
      rw [show useW M' tp = _ from ite_eq_right (by rw [hg]; exact g), us]
      dsimp only at w1 w2
      rw [w0, w1, w2, d]
    exact ⟨u, .inr ⟨by rw [hg]; exact g, by rw [u]; exact n0, by rw [u]; exact nd, by rw [u, w3]; exact ar⟩⟩

/-- The two words that go with the window of the bindings: how many, and where they begin. -/
def bwL (hb : UInt64) : List UInt64 := [268435456 + hb + 3160, 268435456 + hb + 3168]
/-- The window of the bindings can be at `hb`: its two words are the program's own, and apart from everything the collector goes by. -/
structure WinOk (E : Env) (G : Geo) (u : Use) (tp hb : UInt64) : Prop where
  own : ∀ a ∈ bwL hb, ∀ y, Bw a y → E.O (UInt64.ofNat y)
  kap : ∀ a ∈ bwL hb, a.toNat + 8 ≤ 2 ^ 64 ∧ ∀ y, Bw a y → ¬ G.H y ∧ ¬ G.In y ∧ ¬ Env.Sb E y
  ap : ∀ a ∈ bwL hb, ∀ b ∈ (kwL u tp hb).take 28 ++ 0x10000CC8 :: thL u tp, Ap b a

theorem kwL_11 {u : Use} {tp : UInt64} (a b : UInt64) : (kwL u tp a).take 11 = (kwL u tp b).take 11 := by simp only [kwL, List.cons_append, List.take_succ_cons, List.take_zero]
theorem kwL_28 {u : Use} {tp : UInt64} (a b : UInt64) : (kwL u tp a).take 28 = (kwL u tp b).take 28 := by simp only [kwL, List.cons_append, List.take_succ_cons, List.take_zero]
theorem kwL_mem {u : Use} {tp hb a : UInt64} (hb' : UInt64) (h : a ∈ kwL u tp hb) : a ∈ kwL u tp hb' ∨ a ∈ bwL hb := by
  rcases List.mem_append.mp (show a ∈ (kwL u tp hb').take 28 ++ (bwL hb ++ 0x10000CC8 :: thL u tp) from h) with h | h
  · exact .inl (List.mem_of_mem_take h)
  · rcases List.mem_append.mp h with h | h
    · exact .inr h
    · exact .inl (List.mem_of_mem_drop (i := 30) h)

/-- **What leaves the collector's words alone** keeps the heap ready, if it keeps the marks right.  The counts of the values and bindings may change, and the bindings' window may move (the word at
0x10000D60, for the first thread): then it must be where it can be (`WinOk`), and the new roots where roots can be. -/
theorem Rdy.win (r : Rdy E G M va tp) (hk : Kept G M' va'.toNat) (hd : (useW M tp).rb = 0x10000040 → read64 M' 0x10000D88 = 0)
    (hw : ∀ a ∈ kws M tp, a ∉ cfL → a ∉ cntL tp (hbW M tp) → a ≠ 268438880 → read64 M' a = read64 M a)
    (hb : WinOk E G (useW M tp) tp (hbW M' tp)) (hr : ∀ c, Rw M' tp c → RtOk E G (kwL (useW M tp) tp (hbW M' tp)) c) :
    Rdy E G M' va' tp := by
  have w := fun i x (e : (kws M tp)[i]? = some x) (h : i < 18 ∨ (20 < i ∧ i < 26) ∨ 29 < i) =>
    hw x (List.mem_of_getElem? e) (r.nc i e (by omega)) (r.ncnt i (by omega) e) fun q => absurd (r.ix (e.trans (congrArg some q)) (j := 27) rfl) (by omega)
  obtain ⟨hu, who⟩ := r.use fun i x e h => w i x e (by omega)
  have e40 := w 3 _ rfl (by decide); have e48 := w 4 _ rfl (by decide); have e50 := w 16 _ rfl (by decide)
  have ks : kws M' tp = kwL (useW M tp) tp (hbW M' tp) := by show kwL _ _ _ = _; rw [hu]
  have old := fun a (h : a ∈ kwL (useW M tp) tp (hbW M' tp)) => kwL_mem (hbW M tp) h
  exact
  { ok := r.ok, kept := hk, mine := r.mine, pb := r.pb, b := r.b, c := r.c
    lo := by rw [hu, e40]; exact r.lo
    ts := by rw [hu, e48]; exact r.ts
    hi := by rw [hu, e40, e50]; exact r.hi
    te := by rw [hu, e48, e50]; exact r.te
    whB := who
    cnt := (w 1 _ rfl (by decide)).trans r.cnt
    sn := (w 12 _ rfl (by decide)).trans r.sn
    ft := (w 15 _ rfl (by decide)).trans r.ft
    od := by rw [hu]; exact hd
    old := by rw [hu, w 30 _ rfl (by decide)]; exact r.old
    fc := (w 22 _ rfl (by decide)).trans r.fc
    c88 := by rw [hu, w 21 _ rfl (by decide)]; exact r.c88
    sz := r.sz, pos := r.pos, te64 := r.te64, cv := r.cv, b7 := r.b7, al := r.al, tsp := r.tsp
    sb := by rw [hu, w 17 _ rfl (by decide)]; exact r.sb
    s0 := by rw [hu, w 25 _ rfl (by decide)]; exact r.s0
    s1 := r.s1, s2 := r.s2, s3 := r.s3, stk := r.stk
    own := by rw [ks]; exact fun a h c => (old a h).elim (fun h => r.own a h c) (hb.own a)
    kap := by rw [ks]; exact fun a h => (old a h).elim (r.kap a) (hb.kap a)
    ap := by
      rw [ks]
      obtain ⟨a1, a2, a3⟩ := List.pairwise_append.mp (show ((kws M tp).take 28 ++ (bwL (hbW M tp) ++ 0x10000CC8 :: thL (useW M tp) tp)).Pairwise Ap from r.ap)
      rw [kwL_28 _ (hbW M' tp)] at a1 a3
      refine (List.pairwise_append (l₁ := (kwL (useW M tp) tp (hbW M' tp)).take 28) (l₂ := bwL (hbW M' tp) ++ 0x10000CC8 :: thL (useW M tp) tp)).mpr
        ⟨a1, List.pairwise_append.mpr ⟨?_, (List.pairwise_append.mp a2).2.1, fun a ha b h => ?_⟩, fun a ha b h => ?_⟩
      · refine .cons (fun b h => ?_) (List.pairwise_singleton ..)
        rw [List.mem_singleton.mp h]
        have := (hb.kap _ (List.mem_cons_self ..)).1
        have e : (268435456 + hbW M' tp + 3168 : UInt64) = 268435456 + hbW M' tp + 3160 + 8 := by rw [UInt64.add_assoc _ 3160 8]; rfl
        have k : ∀ x : UInt64, x.toNat + 8 ≤ 2 ^ 64 → Ap x (x + 8) := fun x h => by
          have e8 : (8 : UInt64).toNat = 8 := rfl
          unfold Ap; rw [toNat_add, e8]; omega
        rw [e]; exact k _ this
      · exact (hb.ap a ha b (List.mem_append.mpr (.inr h))).symm
      · rcases List.mem_append.mp h with h | h
        · exact hb.ap b h a (List.mem_append.mpr (.inl ha))
        · exact a3 a ha b (List.mem_append.mpr (.inr h))
    rt := by rw [ks]; exact hr
    d88 := r.d88
    fix := by rw [ks, kwL_11 _ (hbW M tp)]; exact r.fix }

/-- The same of a space that is the caller's alone. -/
theorem Ready.win (r : Ready E G M va tp) (hk : Kept G M' va'.toNat) (hd : (useW M tp).rb = 0x10000040 → read64 M' 0x10000D88 = 0)
    (hw : ∀ a ∈ kws M tp, a ∉ cfL → a ∉ cntL tp (hbW M tp) → a ≠ 268438880 → read64 M' a = read64 M a)
    (hb : WinOk E G (useW M tp) tp (hbW M' tp)) (hr : ∀ c, Rw M' tp c → RtOk E G (kwL (useW M tp) tp (hbW M' tp)) c) : Ready E G M' va' tp := by
  have w := fun i x (e : (kws M tp)[i]? = some x) (h : i < 18 ∨ (20 < i ∧ i < 26) ∨ 29 < i) =>
    hw x (List.mem_of_getElem? e) (r.nc i e (by omega)) (r.ncnt i (by omega) e) fun q => absurd (r.ix (e.trans (congrArg some q)) (j := 27) rfl) (by omega)
  refine ⟨r.toRdy.win hk hd hw hb hr, ?_, r.la⟩
  rw [(r.use fun i x e h => w i x e (by omega)).1, gate_of (w 13 _ rfl (by decide))]; exact r.nf

/-- Where it is, it can be. -/
theorem Rdy.winOk (r : Rdy E G M va tp) : WinOk E G (useW M tp) tp (hbW M tp) where
  own a h := r.own a (List.mem_of_mem_drop (i := 28) (List.mem_append.mpr (.inl h) : a ∈ bwL (hbW M tp) ++ 0x10000CC8 :: thL (useW M tp) tp)) (by
    simp only [bwL, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact r.nc 28 rfl (by decide)
    · exact r.nc 29 rfl (by decide))
  kap a h := r.kap a (List.mem_of_mem_drop (i := 28) (List.mem_append.mpr (.inl h) : a ∈ bwL (hbW M tp) ++ 0x10000CC8 :: thL (useW M tp) tp))
  ap a h b hb := by
    obtain ⟨-, a2, a3⟩ := List.pairwise_append.mp (show ((kws M tp).take 28 ++ (bwL (hbW M tp) ++ 0x10000CC8 :: thL (useW M tp) tp)).Pairwise Ap from r.ap)
    rcases List.mem_append.mp hb with q | q
    · exact a3 b q a (List.mem_append.mpr (.inl h))
    · exact ((List.pairwise_append.mp a2).2.2 a h b q).symm

/-- With the window where it was. -/
theorem Ready.roots (r : Ready E G M va tp) (hk : Kept G M' va'.toNat) (hd : (useW M tp).rb = 0x10000040 → read64 M' 0x10000D88 = 0)
    (hw : ∀ a ∈ kws M tp, a ∉ cfL → a ∉ cntL tp (hbW M tp) → read64 M' a = read64 M a)
    (hr : ∀ c, Rw M' tp c → RtOk E G (kws M tp) c) :
    Ready E G M' va' tp := by
  have hb : hbW M' tp = hbW M tp := by unfold hbW; rw [hw _ (kwM 27 rfl) (by decide) (r.ncnt 27 (by decide) rfl)]
  exact r.win hk hd (fun a h1 h2 h3 _ => hw a h1 h2 h3) (by rw [hb]; exact r.winOk) (by rw [hb]; exact hr)

/-- The roots go by the counts' words. -/
theorem Rw_congr (hb : hbW M' tp = hbW M tp) (h : ∀ a ∈ cntL tp (hbW M tp), read64 M' a = read64 M a) (c : Nat) : Rw M' tp c ↔ Rw M tp c := by
  have h1 := h (268435600 + tp) (by simp [cntL]); have h2 := h (268435456 + hbW M tp + 3160) (by simp [cntL]); have h3 := h (268435456 + hbW M tp + 3168) (by simp [cntL])
  have hb' : (rootsAt M' tp).hb = (rootsAt M tp).hb := hb
  have hbM : (rootsAt M tp).hb = hbW M tp := rfl
  have xw : (rootsAt M' tp).xw = (rootsAt M tp).xw := congrArg (fun w => sarW w 1 + 18446744073709551615) h1
  have hw : (rootsAt M' tp).hw = (rootsAt M tp).hw := by unfold Rcx.hw; rw [hb', hbM]; exact congrArg (sarW · 1) h2
  have hs : (rootsAt M' tp).hs = (rootsAt M tp).hs := by
    unfold Rcx.hs; rw [hb', hbM, show (rootsAt M' tp).r (268435456 + hbW M tp + 3168) = (rootsAt M tp).r (268435456 + hbW M tp + 3168) from h3]
  have hn : (rootsAt M' tp).hn = (rootsAt M tp).hn := by unfold Rcx.hn; rw [hw, hb']
  have e2 : (rootsAt M' tp).RX c ↔ (rootsAt M tp).RX c := by unfold Rcx.RX Rcx.xn; rw [xw]; exact Iff.rfl
  have e3 : (rootsAt M' tp).RB c ↔ (rootsAt M tp).RB c := by unfold Rcx.RB; rw [hn, hs]
  unfold Rw; rw [e2, e3]

/-- **What leaves all of them alone.** -/
theorem Ready.keep (r : Ready E G M va tp) (hk : Kept G M' va'.toNat) (hd : ∀ y, Bw 0x10000D88 y → M' y = M y) (hw : ∀ a ∈ kws M tp, a ∉ cfL → ∀ y, Bw a y → M' y = M y) :
    Ready E G M' va' tp := by
  have w : ∀ a ∈ kws M tp, a ∉ cfL → read64 M' a = read64 M a := fun a h1 h2 => rd_bytes (r.kap a h1).1 (hw a h1 h2)
  have hb : hbW M' tp = hbW M tp := by unfold hbW; rw [w _ (kwM 27 rfl) (by decide)]
  refine r.roots hk (fun q => (rd_bytes (by decide) hd).trans (r.od q)) (fun a h1 h2 _ => w a h1 h2) (fun c h => r.rt c ((Rw_congr hb (fun a h => ?_) c).mp h))
  · simp only [cntL, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact w _ (kwM 26 rfl) (r.nc 26 rfl (by decide))
    · exact w _ (kwM 28 rfl) (r.nc 28 rfl (by decide))
    · exact w _ (kwM 29 rfl) (r.nc 29 rfl (by decide))

/-- What writes nothing but the heap and its marks. -/
theorem Ready.heap (r : Ready E G M va tp) (hk : Kept G M' va'.toNat) (h : ∀ y, y < 2 ^ 64 → ¬ G.H y → ¬ G.In y → M' y = M y) : Ready E G M' va' tp :=
  r.keep hk (fun y hy => by
      have := (r.rt _ (.inl (show 0x10000D88 ∈ fixR by decide))).2.2 y hy.1 hy.2
      exact h y (by have : y < (0x10000D88 : UInt64).toNat + 8 := hy.2; have e : (0x10000D88 : UInt64).toNat = 0x10000D88 := rfl; omega) this.1 this.2.1)
    fun a ha _ y hy => by
      obtain ⟨k1, k2⟩ := r.kap a ha
      exact h y (by have := hy.2; omega) (k2 y hy).1 (k2 y hy).2.1

/-- Whoever sees the program's bytes the same finds it ready. -/
theorem Ready.mach (r : Ready E G M va tp) (h : ∀ x : UInt64, E.O x → M' x.toNat = M x.toNat) : Ready E G M' va tp := by
  have k : ∀ y, y < 2 ^ 64 → E.O (UInt64.ofNat y) → M' y = M y := fun y l o => by have := h _ o; rwa [on l] at this
  exact r.keep (r.kept.mach r.ok r.mine h) (fun y hy => k y (by have : y < (0x10000D88 : UInt64).toNat + 8 := hy.2; have e : (0x10000D88 : UInt64).toNat = 0x10000D88 := rfl; omega) (r.d88 y hy))
    fun a h1 h2 y hy => k y (by have := (r.kap a h1).1; have := hy.2; omega) (r.own a h1 h2 y hy)

/-! ## The program's steps -/

theorem Rdy.cfgs (r : Rdy E G M va tp) : Cfgs E.g G :=
  have b7 := r.b7
  have n : ∀ {x : UInt64} {a : Nat}, x.toNat = a → 7 ≤ a → x ≠ 0 := fun h h0 e => by rw [e] at h; have : (0 : UInt64).toNat = 0 := rfl; omega
  ⟨r.pb, r.b, r.c, n r.b b7.1, n r.c b7.2⟩

/-- **An allocation.** -/
theorem Ready.opM {o : Op} {s s' : S} (r : Ready E G s.mem (s.reg 17) tp) (hin : InAlloc o = true) (hok : o.ok) (hst : step s o = .next s') (hr : Rm G (s.reg 17).toNat (sizeA s o)) (hf : NoF G s o) :
    Ready E G (outM E.g o s s').mem ((outM E.g o s s').reg 17) tp := by
  refine r.heap (r.kept.opM r.ok r.cfgs hin hok hst hr hf) fun y ly h1 h2 => ?_
  have ho := r.ok; have lo := r.kept.lo; have hi := hr.hi; have ⟨s1, s2⟩ := sizeA_16 s hin
  have ct := ho.cov (s.reg 17).toNat (.inl ⟨lo, by omega⟩)
  have := objA_out (s := s) (g := marksG E.g o s.mem (s.reg 17)) (x := UInt64.ofNat y) hin hok (fun _ _ _ _ => by have := ho.lim; omega) (by
    rw [toNat_sub, on ly]
    have : ¬ ((s.reg 17).toNat ≤ y ∧ y < (s.reg 17).toNat + sizeA s o) := fun q => h1 (.inl ⟨by omega, by omega⟩)
    have := (s.reg 17).toNat_lt; have := ho.lim; omega)
  rw [on ly] at this
  exact this.trans (marksG_off r.cfgs ho o ct.1 ct.2 h2)

/-- **A new double or single.** -/
theorem Ready.bM {o : BOp} {B B' : Act} (r : Ready E G B.s.mem (B.s.reg 17) tp) (hs : ∀ d v, o ≠ .sap d v) (hst : stepBM E.g B o = some B') (hr : Rm G (B.s.reg 17).toNat o.size) :
    Ready E G B'.s.mem (B'.s.reg 17) tp := by
  refine r.heap (r.kept.bM r.ok r.cfgs hs hst hr) fun y ly h1 h2 => ?_
  obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hst
  have sz : o.size = 48 := by cases o <;> first | rfl | exact absurd rfl (hs _ _)
  have ho := r.ok; have lo := r.kept.lo; have hi := hr.hi
  have ct := ho.cov (B.s.reg 17).toNat (.inl ⟨lo, by omega⟩)
  have := bput_out (o := o) (g := markG E.g 0xE18 B.s.mem (B.s.reg 17)) (a := B.s.reg 17) (w := w) (x := UInt64.ofNat y) (by
    rw [toNat_sub, on ly]
    have : ¬ ((B.s.reg 17).toNat ≤ y ∧ y < (B.s.reg 17).toNat + o.size) := fun q => h1 (.inl ⟨by omega, by omega⟩)
    have := (B.s.reg 17).toNat_lt; have := ho.lim; omega)
  rw [on ly] at this
  refine this.trans ?_
  rw [show markG E.g 0xE18 B.s.mem (B.s.reg 17) = _ from markG_setB r.cfgs ho false ct.1 ct.2]; exact setB_off false ct.1 ct.2 h2

/-- **A store** of a word, in no bitmap and in none of the collector's words; in an object's first word only as in `Kept.store`. -/
theorem Ready.store (r : Ready E G M va tp) {a : Nat} {v : UInt64} (ha : a + 8 ≤ 2 ^ 64) (hb : ∀ y, G.In y → y < a ∨ a + 8 ≤ y)
    (hw : ∀ x k, Sta G M x k → (x + 8 ≤ a ∨ a + 8 ≤ x) ∨ (x = a ∧ k = true ∧ ¬ Fwd G v.toNat))
    (h : ∀ w ∈ 0x10000D88 :: kws M tp, w ∉ cfL → w.toNat + 8 ≤ a ∨ a + 8 ≤ w.toNat) : Ready E G (write64 M (UInt64.ofNat a) v) va tp :=
  r.keep (r.kept.store r.ok ha hb hw) (fun y hy => wr_other ha (by have := h _ (List.mem_cons_self ..) (by decide); unfold Bw at hy; omega))
    fun w h1 h2 y hy => wr_other ha (by have := h _ (List.mem_cons_of_mem _ h1) h2; unfold Bw at hy; omega)

/-- In the heap it is in none of the collector's words. -/
theorem Ready.storeH (r : Ready E G M va tp) {a : Nat} {v : UInt64} (ha : ∀ y, a ≤ y → y < a + 8 → G.H y)
    (hw : ∀ x k, Sta G M x k → (x + 8 ≤ a ∨ a + 8 ≤ x) ∨ (x = a ∧ k = true ∧ ¬ Fwd G v.toNat)) : Ready E G (write64 M (UInt64.ofNat a) v) va tp := by
  have l : a + 8 ≤ 2 ^ 64 := by have := r.ok.cov _ (ha (a + 7) (by omega) (by omega)); have := r.ok.bm.pe; omega
  have key : ∀ w : Nat, (∀ y, w ≤ y → y < w + 8 → ¬ G.H y) → w + 8 ≤ a ∨ a + 8 ≤ w := fun w n => by
    have q1 := n w; have q2 := n a; have q3 := ha w; have q4 := ha a
    by_cases c : w ≤ a
    · by_cases d : a < w + 8
      · exact absurd (q4 (by omega) (by omega)) (q2 c d)
      · omega
    · by_cases d : w < a + 8
      · exact absurd (q3 (by omega) d) (q1 (by omega) (by omega))
      · omega
  refine r.store l (fun y hy => ?_) hw fun w hm _ => key _ ?_
  · by_cases c : a ≤ y ∧ y < a + 8
    · exact absurd hy (r.ok.heap y (ha y c.1 c.2)).2
    · omega
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact fun y h1 h2 => ((r.rt _ (.inl (show 0x10000D88 ∈ fixR by decide))).2.2 y h1 h2).1
    · exact fun y h1 h2 => ((r.kap w hm).2 y ⟨h1, h2⟩).1

/-! ## A collection -/

theorem sar_shl (w : UInt64) : sarW (sarW w 1 <<< (1 : Nat).toUInt64) 1 = sarW w 1 := by
  apply UInt64.toBitVec_inj.mp
  show BitVec.sshiftRight' (BitVec.sshiftRight' w.toBitVec _ <<< _) _ = BitVec.sshiftRight' w.toBitVec _
  generalize w.toBitVec = b
  show ((b.sshiftRight 1) <<< (1 : Nat)).sshiftRight 1 = b.sshiftRight 1
  ext i hi
  simp only [BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_sshiftRight]
  by_cases c : 1 + i < 64
  · simp [c]
  · have : i = 63 := by omega
    subst this; simp

theorem Geo.sw_H (h : G.la = G.lb) {y : Nat} : G.sw.H y ↔ G.H y := by unfold Geo.H Geo.sw; dsimp only; omega
theorem Geo.sw_In {y : Nat} : G.sw.In y ↔ G.In y := Iff.rfl
end

section
variable {E : Env} {G : Geo} {M : Nat → UInt8} {va tp a t : UInt64} {code : List UInt32} {base : Nat} {m m' : A64proof.A} {ρ : UInt64 → UInt64} {q : Nat → Nat} {p : Nat}

/-- **A collection leaves the heap ready**, in the other space: the next one can start. -/
theorem Ready.swept (h : AtGc E base a M va tp m) (r : Ready E G M va tp) (S : Swept (rcx E G m M code base a t) m m' ρ q p) : Ready E G.sw m'.mem (m'.reg 24) tp := by
  have nH := fun y => Geo.sw_H (y := y) r.la
  have ht := h.tp
  -- a word that is no root and not one the collector writes
  have w : ∀ x ∈ (kws M tp).drop 11, ∀ y, Bw x y → m'.mem y = m.mem y := fun x hx y hy => by
    have hx' := List.mem_of_mem_drop hx
    obtain ⟨k1, k2, k3⟩ := (r.kap x hx').2 y hy
    refine S.rest y k1 k2 (fun q => k3 (sb_out h r.toRdy q)) (fun c hc q => ?_) fun i hi => kw_off h r.toRdy hx hy hi
    rcases hc with ⟨i, rfl, hc⟩ | hc
    · refine k3 ?_
      have e := at_sp h (G := G) (M := M) (code := code) (t := t) r.s1
      have e' : m.sp.toNat - 304 + 304 = m.sp.toNat := e
      have := h.low; have := h.top; have := r.s2; have := h.al; unfold Env.Sb; omega
    · rw [ht] at hc; exact ((r.rt c hc).2.2 y q.1 q.2).2.2.2.1 x hx' hy
  have wM : ∀ i x, (kws M tp)[11 + i]? = some x → (i < 7 ∨ 9 < i) → read64 m'.mem x = read64 M x := fun i x e hi => have hc := r.nc _ e (by omega);
    (rd_bytes (kw_lt h r.toRdy (kwM _ e)) (w x (kwD i e))).trans (kw_m h r.toRdy (kwM _ e) hc)
  have hb : hbW m'.mem tp = hbW M tp := by unfold hbW; rw [wM 16 _ rfl (by decide)]
  obtain ⟨hu, who⟩ := r.use fun i x e hi => by
    obtain ⟨j, rfl⟩ : ∃ j, i = 11 + j := ⟨i - 11, by omega⟩
    exact wM j x e (by omega)
  have ks : kws m'.mem tp = kws M tp := by show kwL _ _ _ = _; rw [hu, hb]
  have u := (use_eq h r.toRdy (code := code) (base := base) (t := t)).1
  have s40 : sarW (read64 m'.mem (useW M tp).rb) 1 = sarW (read64 M ((useW M tp).rb + 8)) 1 := by
    rw [← u, show read64 m'.mem (rcx E G m M code base a t).rb = _ from S.w40, show UInt64.ofNat (rcx E G m M code base a t).G.ts = sarW (read64 M ((useW M tp).rb + 8)) 1 by rw [show (rcx E G m M code base a t).G.ts = G.ts from rfl, ← r.ts, UInt64.ofNat_toNat], sar_shl, u]
  have s48 : sarW (read64 m'.mem ((useW M tp).rb + 8)) 1 = sarW (read64 M (useW M tp).rb) 1 := by
    rw [← u, show read64 m'.mem ((rcx E G m M code base a t).rb + 8) = _ from S.w48, show UInt64.ofNat (rcx E G m M code base a t).G.lo = sarW (read64 M (useW M tp).rb) 1 by rw [show (rcx E G m M code base a t).G.lo = G.lo from rfl, ← r.lo, UInt64.ofNat_toNat], sar_shl, u]
  have e50 := wM 5 _ rfl (by decide)
  have rw' : ∀ c, Rw m'.mem tp c → Rw M tp c := fun c => (Rw_congr hb (fun a h => by
    simp only [cntL, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact wM 15 _ rfl (by decide)
    · exact wM 17 _ rfl (by decide)
    · exact wM 18 _ rfl (by decide)) c).mp
  exact
  { ok := r.ok.sw r.te64 r.la, kept := S.kept r.la, mine := fun y hy => r.mine y (hy.imp (nH y).mp id), pb := r.pb, b := r.b, c := r.c
    lo := by rw [hu, s40]; exact r.ts
    ts := by rw [hu, s48]; exact r.lo
    hi := by rw [hu, s40, e50]; exact r.te
    te := by rw [hu, s48, e50]; exact r.hi
    whB := who
    cnt := S.wEE
    sn := (wM 1 _ rfl (by decide)).trans r.sn
    ft := (wM 4 _ rfl (by decide)).trans r.ft
    od := by
      rw [hu]; intro q0
      have d : (rcx E G m M code base a t).Pd 0x10000D88 := by
        refine ⟨.inr (by rw [ht]; exact rw88 h r.toRdy), fun i hi q => ?_, id⟩
        have b : Bw ((rcx E G m M code base a t).ea i) 0x10000D88 := by unfold Bw; omega
        obtain ⟨-, -, f3, f4, -⟩ := (r.rt _ (rw88 h r.toRdy)).2.2 0x10000D88 (Nat.le_refl _) (by omega)
        by_cases c : i < 29
        · exact f3 (fr_sb h r.toRdy c b).1
        · exact f4 _ (hbL ht (by omega) (by omega) (by omega)) b
      have e : read64 m.mem (UInt64.ofNat 0x10000D88) = 0 := (at_rd h (by decide) r.d88).trans (r.od q0)
      refine (S.rt _ d).trans ?_
      rw [e]; exact S.mv.non 0 fun x k q => by have a := q.eq; cases k <;> simp [tg] at a
    old := by rw [hu, wM 19 _ rfl (by decide)]; exact r.old
    fc := (wM 11 _ rfl (by decide)).trans r.fc
    c88 := by rw [hu, wM 10 _ rfl (by decide)]; exact fun q => (r.c88 q).symm
    nf := by rw [hu, gate_of (wM 2 _ rfl (by decide))]; exact r.nf
    la := r.la
    sz := by have := r.sz; have := r.ok.ne; show G.hi = G.lo + (G.te - G.ts); omega
    pos := by have := r.sz; have := r.pos; show G.ts < G.te; omega
    te64 := by have := r.sz; have := r.ok.ne; have := r.ok.lim; show G.hi < _; omega
    cv := ⟨r.tsp.1, r.tsp.2.1⟩
    b7 := r.b7
    al := ⟨r.tsp.2.2, by have := r.sz; have := r.ok.ne; have := r.al.2; show 128 ∣ G.te - G.ts; rwa [show G.te - G.ts = G.hi - G.lo by omega]⟩
    tsp := ⟨r.cv.1, r.cv.2, r.al.1⟩
    sb := by rw [hu, wM 6 _ rfl (by decide)]; exact r.sb
    s0 := by rw [hu, wM 14 _ rfl (by decide)]; exact r.s0
    s1 := r.s1, s2 := r.s2, s3 := r.s3
    stk := fun y h1 h2 => by rw [nH]; exact r.stk y h1 h2
    own := by rw [ks]; exact r.own
    kap := by rw [ks]; exact fun a ha => ⟨(r.kap a ha).1, fun y hy => by rw [nH]; exact (r.kap a ha).2 y hy⟩
    ap := by rw [ks]; exact r.ap
    rt := fun c hc => by
      obtain ⟨h1, h2, h3⟩ := r.rt c (rw' c hc)
      rw [ks]; exact ⟨h1, h2, fun y a b => by rw [nH]; exact h3 y a b⟩
    d88 := r.d88
    fix := by rw [ks]; exact fun x hx => by rw [nH]; exact r.fix x hx }
end

/-! ## In a run -/

/-- **The heap is ready, and the allocation limit is where a collection puts it**, for some space that `H` allows; and it is not 0. -/
def Alive (E : Env) (H : Geo → UInt64 → Prop) (M : Nat → UInt8) (va vl tp : UInt64) : Prop := ∃ G, H G tp ∧ Ready E G M va tp ∧ vl.toNat + rsv (G.hi - G.lo) ≤ G.hi ∧ vl ≠ 0

section
variable {E : Env} {H : Geo → UInt64 → Prop} {G : Geo} {M M' : Nat → UInt8} {va vl tp a : UInt64} {code : List UInt32} {base k : Nat} {m m0 : A64proof.A} {l0 : List KEv}

/-- It is what a collection asks. -/
theorem Alive.pre (h : Alive E H M va vl tp) : Pre E H M va tp := h.imp fun _ h => ⟨h.1, h.2.1⟩
/-- What keeps `Ready`, whatever the space, keeps it. -/
theorem Alive.map {va' : UInt64} (h : Alive E H M va vl tp) (f : ∀ G, H G tp → vl.toNat + rsv (G.hi - G.lo) ≤ G.hi → Ready E G M va tp → Ready E G M' va' tp) : Alive E H M' va' vl tp :=
  h.imp fun G h => ⟨h.1, f G h.1 h.2.2.1 h.2.1, h.2.2⟩

/-- **Room**: `n` bytes that end before the limit, or no further behind it than the reserve. -/
theorem Ready.room (r : Ready E G M va tp) (hl : vl.toNat + rsv (G.hi - G.lo) ≤ G.hi) {n : Nat} (hn : va.toNat + n ≤ vl.toNat + rsv (G.hi - G.lo)) : Rm G va.toNat n := by
  have := r.sz; have := r.la; have := r.kept.lo; exact ⟨by omega, by omega⟩

/-- What a GC check says that lets the program on: the end it asks for is before the limit. -/
theorem check_next {o : Op} {s s' : S} (hin : InCheck o = true) (h : step s o = .next s') (h1 : (endC s o).toNat < 2 ^ 63) (h2 : (s.reg 18).toNat < 2 ^ 63) : (endC s o).toNat < (s.reg 18).toNat := by
  have e : step s o = check s (endC s o) := by cases o <;> first | rfl | cases hin
  rw [e] at h; unfold check at h; split at h
  · rename_i c; rw [slt_lt h1 h2] at c; exact of_decide_eq_true c
  · cases h

/-- **An allocation in a run**: its rule is `Runs.opM`. -/
theorem Alive.opM {o : Op} {s s' : S} (h : Alive E H s.mem (s.reg 17) vl tp) (hin : InAlloc o = true) (hok : o.ok) (hst : step s o = .next s')
    (hr : ∀ G, H G tp → (s.reg 17).toNat + sizeA s o ≤ vl.toNat + rsv (G.hi - G.lo)) (hf : ∀ G, H G tp → NoF G s o) : Alive E H (outM E.g o s s').mem ((outM E.g o s s').reg 17) vl tp :=
  h.map fun G g l r => r.opM hin hok hst (r.room l (hr G g)) (hf G g)
theorem Alive.bM {o : BOp} {B B' : Act} (h : Alive E H B.s.mem (B.s.reg 17) vl tp) (hs : ∀ d v, o ≠ .sap d v) (hst : stepBM E.g B o = some B')
    (hr : ∀ G, H G tp → (B.s.reg 17).toNat + o.size ≤ vl.toNat + rsv (G.hi - G.lo)) : Alive E H B'.s.mem (B'.s.reg 17) vl tp :=
  h.map fun G g l r => r.bM hs hst (r.room l (hr G g))
theorem Alive.mach (h : Alive E H M va vl tp) (hm : ∀ x : UInt64, E.O x → M' x.toNat = M x.toNat) : Alive E H M' va vl tp := h.map fun _ _ _ r => r.mach hm

/-- After a collection. -/
theorem Alive.swept {t : UInt64} {ρ : UInt64 → UInt64} {q : Nat → Nat} {p : Nat} {m' : A64proof.A} (hH : H G.sw tp) (h : AtGc E base a M va tp m) (r : Ready E G M va tp)
    (S : Swept (rcx E G m M code base a t) m m' ρ q p) : Alive E H m'.mem (m'.reg 24) (m'.reg 25) tp := by
  refine ⟨G.sw, hH, r.swept h S, ?_⟩
  have e : (m'.reg 25).toNat = G.te - rsv (G.hi - G.lo) := S.x25
  have := r.sz; have := r.ok.ne
  refine ⟨?_, fun q => ?_⟩
  rotate_left
  · rw [q] at e; have z : (0 : UInt64).toNat = 0 := rfl; have := r.pos; unfold rsv at e; omega
  show _ + rsv (G.te - G.ts) ≤ G.te
  rw [e, show G.te - G.ts = G.hi - G.lo by omega]; unfold rsv; omega

/-- **It need be shown once.**  If the heap is ready where the run starts, then it is after every collection, whatever the program does between them; and so at the next GC check, if the program's
own steps since have kept it so (`Alive.opM` and the others).  `H`: a space and the other are both allowed, and the thread's window stays. -/
theorem st_alive (h0 : Alive E H m0.mem (m0.reg 24) (m0.reg 25) m0.tp) (hH : ∀ G tp, H G tp → tp = m0.tp ∧ H G.sw tp) (n : Nat) :
    Alive E H ((E.st H code base k a m0 l0).gc n).mem ((E.st H code base k a m0 l0).gc n).va ((E.st H code base k a m0 l0).gc n).vl m0.tp := by
  show Alive E H (gcOf _ _ _ _ _ _ _ _ n).mem (gcOf _ _ _ _ _ _ _ _ n).va (gcOf _ _ _ _ _ _ _ _ n).vl _
  unfold gcOf; split
  · rename_i h
    obtain ⟨_, M, va, tp, ρ, N1, N2, -, h2, -, ⟨G, t, q, p, h3, h4, h5⟩, -, h7⟩ := Classical.choose_spec (Classical.choose_spec h).choose_spec.2.2.2.2
    obtain ⟨rfl, hs⟩ := hH _ _ h3
    rw [h7]; exact Alive.swept hs h2 h4 h5
  · exact h0
/-- The limit is one with which a GC check asks for a collection. -/
theorem Alive.vl0 (h : Alive E H M va vl tp) : vl ≠ 0 := h.elim fun _ h => h.2.2.2
/-- What `Runs.gcOn` asks, in a run of `E.st`. -/
theorem st_pre {n : Nat} (h : Alive E H M va vl tp) : ((E.st H code base k a m0 l0).gc n).pre M va tp := by
  show (gcOf _ _ _ _ _ _ _ _ n).pre _ _ _
  rw [gcOf_pre]; exact h.pre
end
end A64proof.Gcr
