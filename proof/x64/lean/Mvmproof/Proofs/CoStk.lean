import Mvmproof.Proofs.CoSave

/-!
# A coroutine's binding stack as a list of keys

`Stk c M ks`: the memory `M` has the entries of the keys `ks`, the last bound first, the filter's counters among them.  A binding makes `k :: ks` of it, its undoing
makes `ks` of that again.
-/
namespace Mvmproof.Co.Bind
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co

/-- Where a coroutine's binding stack is (as in `Bp`). -/
structure Bc where
  f0 : UInt64
  ex : UInt64
  cw : UInt64
  wf : UInt64

/-- The counter of the key `k`. -/
def Bc.fa (c : Bc) (k : UInt64) : UInt64 := UInt64.ofNat (((k &&& 8190).toNat + c.wf.toNat) / 2)
/-- Its place in the cache of indices, and the word that remembers it looked for in vain. -/
def Bc.sl (c : Bc) (k : UInt64) : UInt64 := UInt64.ofNat (c.ex.toNat / 2 + 8 * c.cw.toNat + (k &&& 1022).toNat)
def Bc.nk (c : Bc) (k : UInt64) : UInt64 := UInt64.ofNat (c.f0.toNat + 268438656 + 4 * (k &&& 126).toNat)
/-- How many of `ks` count there. -/
def cnt (k : UInt64) : List UInt64 → Nat
  | [] => 0
  | k' :: ks => if k' &&& 8190 = k &&& 8190 then cnt k ks + 1 else cnt k ks
theorem cnt_le (k : UInt64) : ∀ ks, cnt k ks ≤ ks.length
  | [] => Nat.le_refl _
  | k' :: ks => by have := cnt_le k ks; rw [cnt, List.length_cons]; split <;> omega

/-- The entries' keys. -/
def Ents (c : Bc) (M : Nat → UInt8) : List UInt64 → Prop
  | [] => True
  | k :: ks => readZ M (UInt64.ofNat (c.ex.toNat / 2 + 16 * ks.length)) 8 = k ∧ Ents c M ks

/-- The stack has the bindings of `ks`; the counters are those of the keys `al`. -/
structure Stk (al : List UInt64) (c : Bc) (M : Nat → UInt8) (ks : List UInt64) : Prop where
  nx : readZ M (c.f0 + 268438608) 8 = UInt64.ofNat (c.ex.toNat + 32 * ks.length)
  dp : readZ M (c.f0 + 268438616) 8 = UInt64.ofNat (2 * ks.length)
  ents : Ents c M ks
  cnt : ∀ k ∈ al, readZ M (c.fa k) 1 = UInt64.ofNat (cnt k ks)
  /-- no key that is bound is remembered as one that is not (another key of the same place in the cache may be) -/
  nm : ∀ k ∈ ks, readZ M (c.sl k) 2 = 65535 → readZ M (c.nk k) 8 ≠ k

/-- What no binding changes: where the stack is, and that the code may write it. -/
structure BsF (al : List UInt64) (E : Env) (W : UInt64 → Prop) (p : Gp) (c : Bc) (fs : UInt64) (M : Nat → UInt8) : Prop where
  fs_ : fs = c.f0
  wfe : p.wf = c.wf
  exw : Wd E W fs M (c.f0 + 268438624) 8 c.ex
  cap : Wd E W fs M (UInt64.ofNat (c.ex.toNat / 2 - 8)) 8 c.cw
  f1 : 2 ^ 32 ≤ c.f0.toNat
  f2 : c.f0.toNat < 2 ^ 47
  ex0 : c.ex.toNat % 2 = 0
  ex1 : 2 ^ 17 ≤ c.ex.toNat
  ex2 : c.ex.toNat < 2 ^ 48
  cw0 : c.cw.toNat % 2 = 0
  cw1 : 400 < c.cw.toNat
  cw2 : c.cw.toNat ≤ 131070
  wf0 : c.wf.toNat % 2 = 0
  wf1 : 0 < c.wf.toNat
  wf2 : c.wf.toNat < 2 ^ 48
  s1 : c.f0.toNat + 268439168 ≤ c.ex.toNat / 2 ∨ c.ex.toNat / 2 + 8 * c.cw.toNat + 1024 ≤ c.f0.toNat + 268438608
  s2 : c.f0.toNat + 268439168 ≤ c.wf.toNat / 2 ∨ c.wf.toNat / 2 + 4096 ≤ c.f0.toNat + 268438608
  s3 : c.ex.toNat / 2 + 8 * c.cw.toNat + 1024 ≤ c.wf.toNat / 2 ∨ c.wf.toNat / 2 + 4096 ≤ c.ex.toNat / 2
  w1 : ∀ y, Rg (c.f0.toNat + 268438608) 16 y → W y
  w2 : ∀ y, Rg (c.ex.toNat / 2) (8 * c.cw.toNat + 1024) y → W y
  w3 : ∀ k ∈ al, W (c.fa k)
  w4 : ∀ y, Rg (c.f0.toNat + 268438656) 512 y → W y
  ky : ∀ k ∈ al, k.toNat % 2 = 0 ∧ k.toNat < 2 ^ 32

/-- The binding of `k` on top of `ks`. -/
def Bc.bp (c : Bc) (ks : List UInt64) (k : UInt64) (sg : Nat → UInt64) : Bp := ⟨c.f0, c.ex, c.cw, c.wf, UInt64.ofNat (2 * ks.length), k, UInt64.ofNat (cnt k ks), sg, 0, 0⟩

section
variable {al : List UInt64} {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {c : Bc} {fs : UInt64} {M : Nat → UInt8} {ks : List UInt64} {k v : UInt64} {sg : Nat → UInt64}

theorem BsF.keep {M' : Nat → UInt8} (h : BsF al E W p c fs M) (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) : BsF al E W p c fs M' :=
  { h with exw := h.exw.keep hM, cap := h.cap.keep hM }

theorem BsF.bk (h : BsF al E W p c fs M) (g : GI E gc W G p fs M) (co : GCo E W p fs M) (hk : k ∈ al) (hl : ks.length < 100) : Bk E gc W G p (c.bp ks k sg) fs M where
  fs_ := h.fs_
  g := g
  co := co
  wfe := h.wfe
  exw := h.exw
  cap := h.cap
  num := by
    have e : (UInt64.ofNat (2 * ks.length)).toNat = 2 * ks.length := ofN (by omega)
    have l := cnt_le k ks
    have e' : (UInt64.ofNat (cnt k ks)).toNat = cnt k ks := ofN (by omega)
    have cw1 := h.cw1
    exact ⟨h.f1, h.f2, h.ex0, h.ex1, h.ex2, h.cw0, h.cw2, h.wf0, h.wf1, h.wf2, by show (UInt64.ofNat _).toNat % 2 = 0; omega, by show (UInt64.ofNat _).toNat + 128 < c.cw.toNat; omega,
      (h.ky k hk).1, (h.ky k hk).2, by show (UInt64.ofNat _).toNat < 254; omega,
      h.s1.imp (fun q => by show c.f0.toNat + _ ≤ c.ex.toNat / 2; omega) (fun q => q), h.s2.imp (fun q => by show c.f0.toNat + _ ≤ c.wf.toNat / 2; omega) (fun q => q), h.s3⟩
  w1 := h.w1
  w2 := h.w2
  w3 := h.w3 k hk
  w4 := h.w4

theorem Bc.bpN (h : BsF al E W p c fs M) (hl : ks.length < 100) : (c.bp ks k sg).N = UInt64.ofNat (c.ex.toNat + 32 * ks.length) := by
  show UInt64.ofNat (c.ex.toNat + 16 * (UInt64.ofNat (2 * ks.length)).toNat) = _
  rw [ofN (by omega)]; congr 1; omega

/-- An entry's key is where `%dynbind` put it. -/
theorem Bc.bpE (h : BsF al E W p c fs M) (hl : ks.length < 100) : shrW (c.bp ks k sg).N 1 = UInt64.ofNat (c.ex.toNat / 2 + 16 * ks.length) := by
  have := h.ex2; have := h.ex0
  rw [Bc.bpN h hl]; exact u64_eq (by rw [nt_shr1, ofN (by omega), ofN (by omega)]; omega)

theorem Stk.pre (s : Stk al c M ks) (h : BsF al E W p c fs M) (hk : k ∈ al) (hl : ks.length < 100) : Pre (c.bp ks k sg) M ∧ Cnt (c.bp ks k sg) M :=
  ⟨⟨s.nx.trans (Bc.bpN h hl).symm, s.dp⟩, s.cnt k hk⟩
theorem Stk.post (s : Stk al c M (k :: ks)) (h : BsF al E W p c fs M) (hk : k ∈ al) (hl : ks.length < 100) : Post (c.bp ks k sg) M ∧ Cnt1 (c.bp ks k sg) M := by
  have l := cnt_le k ks
  have x2 := h.ex2
  refine ⟨⟨s.nx.trans ?_, s.dp.trans ?_, ?_⟩, (s.cnt k hk).trans ?_⟩
  · rw [Bc.bpN h hl]; exact u64_eq (by rw [List.length_cons, ofN (by omega), nt_add (by rw [ofN (by omega)]; show _ + 32 < _; omega), ofN (by omega)]; show _ = _ + 32; omega)
  · show _ = UInt64.ofNat (2 * ks.length) + 2
    exact u64_eq (by rw [List.length_cons, ofN (by omega), nt_add (by rw [ofN (by omega)]; show _ + 2 < _; omega), ofN (by omega)]; show _ = _ + 2; omega)
  · rw [Bc.bpE h hl]; exact s.ents.1
  · show UInt64.ofNat (Bind.cnt k (k :: ks)) = UInt64.ofNat (Bind.cnt k ks) + 1
    rw [Bind.cnt, if_pos rfl]
    exact u64_eq (by rw [ofN (by omega), nt_add (by rw [ofN (by omega)]; show _ + 1 < _; omega), ofN (by omega)]; rfl)

theorem Ents.keep {M' : Nat → UInt8} : ∀ {ks : List UInt64}, Ents c M ks → (∀ i, i < ks.length → readZ M' (UInt64.ofNat (c.ex.toNat / 2 + 16 * i)) 8 = readZ M (UInt64.ofNat (c.ex.toNat / 2 + 16 * i)) 8) → Ents c M' ks
  | [], _, _ => trivial
  | _ :: ks, h, hM => ⟨(hM ks.length (by simp)).trans h.1, h.2.keep fun i hi => hM i (by rw [List.length_cons]; omega)⟩

/-- The addresses of the counters. -/
theorem BsF.fa_ (h : BsF al E W p c fs M) {k : UInt64} (hk : k.toNat % 2 = 0) : (c.fa k).toNat = (k &&& 8190).toNat / 2 + c.wf.toNat / 2 ∧ (k &&& 8190).toNat / 2 < 4096 := by
  have a := and_le k 8190
  have b : (k &&& 8190).toNat % 2 = 0 := and_ev hk
  have n : (8190 : UInt64).toNat = 8190 := rfl
  have := h.wf0; have := h.wf2
  exact ⟨by unfold Bc.fa; rw [ofN (by omega)]; omega, by omega⟩

theorem BsF.sl_ (h : BsF al E W p c fs M) (k : UInt64) : (c.sl k).toNat = c.ex.toNat / 2 + 8 * c.cw.toNat + (k &&& 1022).toNat ∧ (k &&& 1022).toNat ≤ 1022 ∧ (k &&& 1022).toNat % 2 = 0 := by
  have a : (k &&& 1022).toNat ≤ 1022 := and_le _ _
  have := h.ex2; have := h.cw2
  exact ⟨ofN (by omega), a, and_ev' (by decide)⟩
theorem BsF.nk_ (h : BsF al E W p c fs M) (k : UInt64) : (c.nk k).toNat = c.f0.toNat + 268438656 + 4 * (k &&& 126).toNat ∧ (k &&& 126).toNat ≤ 126 := by
  have a : (k &&& 126).toNat ≤ 126 := and_le _ _
  have := h.f2
  exact ⟨ofN (by omega), a⟩
theorem BsF.ca_ (h : BsF al E W p c fs M) : shrW (c.bp ks k sg).ca 1 = c.sl k := by
  obtain ⟨a, b, -⟩ := h.sl_ k
  have := h.ex0; have := h.ex2; have := h.cw2
  refine u64_eq ?_
  show (shrW (UInt64.ofNat (16 * c.cw.toNat + 2 * (k &&& 1022).toNat + c.ex.toNat)) 1).toNat = _
  rw [nt_shr1, ofN (by omega), a]; omega

set_option maxHeartbeats 800000 in
/-- **A binding pushes its key.** -/
theorem Stk.push (s : Stk al c M ks) (h : BsF al E W p c fs M) (g : GI E gc W G p fs M) (co : GCo E W p fs M) (hk : k ∈ al) (hl : ks.length < 100) : Stk al c (m4 (c.bp ks k sg) M k v) (k :: ks) := by
  have B := h.bk (sg := sg) g co hk hl
  obtain ⟨p1, p2⟩ := B.done v
  have n := B.num.nums
  have aw := n.away
  have e0 : (c.bp ks k sg).D.toNat = 2 * ks.length := ofN (by omega)
  have l := cnt_le k ks
  obtain ⟨⟨f1, f2, ex0, ex1, ex2, cw0, cw2, wf0, wf1, wf2, D0, D1, k0, k1, v1, s1, s2, s3⟩, nN, nbk, a0, a1, c0, c1, nfa, nca, nnx, ndp⟩ := n
  obtain ⟨e1, e2, e3⟩ := aw
  rw [e0] at D1 e1 e2
  rw [show (c.bp ks k sg).ex = c.ex from rfl] at *
  rw [show (c.bp ks k sg).cw = c.cw from rfl] at *
  rw [show (c.bp ks k sg).wf = c.wf from rfl] at *
  rw [show (c.bp ks k sg).f0 = c.f0 from rfl] at *
  rw [show (c.bp ks k sg).key = k from rfl] at *
  have x2 := h.ex2
  refine ⟨p1.1.trans ?_, p1.2.1.trans ?_, ⟨?_, s.ents.keep fun i hi => ?_⟩, fun k' hk' => ?_, fun k' hk' => ?_⟩
  · rw [Bc.bpN h hl]; exact u64_eq (by rw [List.length_cons, ofN (by omega), nt_add (by rw [ofN (by omega)]; show _ + 32 < _; omega), ofN (by omega)]; show _ + 32 = _; omega)
  · show UInt64.ofNat (2 * ks.length) + 2 = _
    exact u64_eq (by rw [List.length_cons, ofN (by omega), nt_add (by rw [ofN (by omega)]; show _ + 2 < _; omega), ofN (by omega)]; show _ + 2 = _; omega)
  · rw [← Bc.bpE (k := k) (sg := sg) h hl]; exact p1.2.2
  · have ei : (UInt64.ofNat (c.ex.toNat / 2 + 16 * i)).toNat = c.ex.toNat / 2 + 16 * i := ofN (by omega)
    unfold m4 m3 m2 m1
    rw [rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide),
      rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide)]
  · obtain ⟨q1, q2⟩ := h.fa_ (h.ky k' hk').1
    obtain ⟨r1, r2⟩ := h.fa_ (h.ky k hk).1
    have r1 : (c.bp ks k sg).fa.toNat = _ := r1
    have l' := cnt_le k' ks
    by_cases same : k &&& 8190 = k' &&& 8190
    · have ef : c.fa k' = (c.bp ks k sg).fa := by show c.fa k' = c.fa k; unfold Bc.fa; rw [same]
      have ec : ∀ ks, Bind.cnt k' ks = Bind.cnt k ks := fun ks => by induction ks with
        | nil => rfl
        | cons a ks ih => rw [Bind.cnt, Bind.cnt, ih, same]
      rw [ef, p2]
      show UInt64.ofNat (Bind.cnt k ks) + 1 = _
      rw [Bind.cnt, if_pos same, ec]
      exact u64_eq (by rw [ofN (by omega), nt_add (by rw [ofN (by omega)]; show _ + 1 < _; omega), ofN (by omega)]; rfl)
    · have ne : (k &&& 8190).toNat ≠ (k' &&& 8190).toNat := fun e => same (u64_eq e)
      have o1 : (k &&& 8190).toNat % 2 = 0 := and_ev (h.ky k hk).1
      have o2 : (k' &&& 8190).toNat % 2 = 0 := and_ev (h.ky k' hk').1
      rw [Bind.cnt, if_neg same, ← s.cnt k' hk']
      unfold m4 m3 m2 m1
      rw [rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide),
        rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide)]
  · obtain ⟨r1, r2⟩ := h.fa_ (h.ky k hk).1
    have r1 : (c.bp ks k sg).fa.toNat = _ := r1
    obtain ⟨q1, q2, q3⟩ := h.sl_ k'
    obtain ⟨q4, q5, q6⟩ := h.sl_ k
    obtain ⟨t1, t2⟩ := h.nk_ k'
    have ca := h.ca_ (ks := ks) (k := k) (sg := sg)
    have u1 := h.s1; have u2 := h.s2; have u3 := h.cw1; have u4 := h.f2; have u5 := h.cw2; have u6 := h.wf2
    clear s1 s2
    have eD : (sarW ((c.bp ks k sg).D + 2) 1).toNat = ks.length + 1 := by
      rw [nt_sar1 (by rw [nt_add (by rw [e0]; show _ + 2 < _; omega), e0]; show _ + 2 < _; omega), nt_add (by rw [e0]; show _ + 2 < _; omega), e0]; show (_ + 2) / 2 = _; omega
    by_cases same : k &&& 1022 = k' &&& 1022
    · intro e
      have es : c.sl k' = c.sl k := by unfold Bc.sl; rw [same]
      rw [es, ← ca] at e
      unfold m4 at e
      rw [rd_half _ (by omega)] at e
      rw [e] at eD
      have : (65535 : UInt64).toNat = 65535 := rfl
      omega
    · have ne : (k &&& 1022).toNat ≠ (k' &&& 1022).toNat := fun e => same (u64_eq e)
      have hk'' : k' ∈ ks := (List.mem_cons.mp hk').resolve_left fun e => same (by rw [e])
      have g1 : readZ (m4 (c.bp ks k sg) M k v) (c.sl k') 2 = readZ M (c.sl k') 2 := by
        unfold m4 m3 m2 m1
        rw [ca, rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide),
          rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide)]
      have g2 : readZ (m4 (c.bp ks k sg) M k v) (c.nk k') 8 = readZ M (c.nk k') 8 := by
        unfold m4 m3 m2 m1
        rw [ca, rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide),
          rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide)]
      rw [g1, g2]; exact s.nm k' hk''

/-- **Its undoing pops it.** -/
theorem Stk.pop (s : Stk al c M (k :: ks)) (h : BsF al E W p c fs M) (g : GI E gc W G p fs M) (co : GCo E W p fs M) (hk : k ∈ al) (hl : ks.length < 100) : Stk al c (u2 (c.bp ks k sg) M) ks := by
  have B := h.bk (sg := sg) g co hk hl
  obtain ⟨p1, p2⟩ := B.undone
  have n := B.num.nums
  have e0 : (c.bp ks k sg).D.toNat = 2 * ks.length := ofN (by omega)
  have l := cnt_le k ks
  obtain ⟨⟨f1, f2, ex0, ex1, ex2, cw0, cw2, wf0, wf1, wf2, D0, D1, k0, k1, v1, s1, s2, s3⟩, nN, nbk, a0, a1, c0, c1, nfa, nca, nnx, ndp⟩ := n
  rw [e0] at D1
  rw [show (c.bp ks k sg).ex = c.ex from rfl] at *
  rw [show (c.bp ks k sg).cw = c.cw from rfl] at *
  rw [show (c.bp ks k sg).wf = c.wf from rfl] at *
  rw [show (c.bp ks k sg).f0 = c.f0 from rfl] at *
  rw [show (c.bp ks k sg).key = k from rfl] at *
  have x2 := h.ex2
  obtain ⟨r1, r2⟩ := h.fa_ (h.ky k hk).1
  have r1 : (c.bp ks k sg).fa.toNat = _ := r1
  refine ⟨p1.1.trans (Bc.bpN h hl), p1.2, s.ents.2.keep fun i hi => ?_, fun k' hk' => ?_, fun k' hk' => ?_⟩
  · have ei : (UInt64.ofNat (c.ex.toNat / 2 + 16 * i)).toNat = c.ex.toNat / 2 + 16 * i := ofN (by omega)
    unfold u2 u1
    rw [rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide)]
  · obtain ⟨q1, q2⟩ := h.fa_ (h.ky k' hk').1
    have l' := cnt_le k' ks
    by_cases same : k &&& 8190 = k' &&& 8190
    · have ef : c.fa k' = (c.bp ks k sg).fa := by show c.fa k' = c.fa k; unfold Bc.fa; rw [same]
      have ec : ∀ ks, Bind.cnt k' ks = Bind.cnt k ks := fun ks => by induction ks with
        | nil => rfl
        | cons a ks ih => rw [Bind.cnt, Bind.cnt, ih, same]
      rw [ef, ec]; exact p2
    · have ne : (k &&& 8190).toNat ≠ (k' &&& 8190).toNat := fun e => same (u64_eq e)
      have o1 : (k &&& 8190).toNat % 2 = 0 := and_ev (h.ky k hk).1
      have o2 : (k' &&& 8190).toNat % 2 = 0 := and_ev (h.ky k' hk').1
      have := s.cnt k' hk'
      rw [Bind.cnt, if_neg same] at this
      rw [← this]
      unfold u2 u1
      rw [rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide)]
  · obtain ⟨q1, q2, q3⟩ := h.sl_ k'
    obtain ⟨t1, t2⟩ := h.nk_ k'
    have u1 := h.s1; have u2 := h.s2; have u3 := h.cw1; have u4 := h.f2; have u5 := h.cw2; have u6 := h.wf2
    clear s1 s2
    have g1 : readZ (Bind.u2 (c.bp ks k sg) M) (c.sl k') 2 = readZ M (c.sl k') 2 := by
      unfold Bind.u2 Bind.u1
      rw [rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide)]
    have g2 : readZ (Bind.u2 (c.bp ks k sg) M) (c.nk k') 8 = readZ M (c.nk k') 8 := by
      unfold Bind.u2 Bind.u1
      rw [rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide)]
    rw [g1, g2]; exact s.nm k' (List.mem_cons_of_mem _ hk')
end
end Mvmproof.Co.Bind
