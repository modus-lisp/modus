import Mvmproof.Proofs.CoBindU

/-!
# Reading a special before it is bound

`%gv-save-fill` on a coroutine that has not bound the special: `%dynb-value-addr` answers 0 (the filter's counter is 0), `%gv-cell` walks the
special's bucket of the globals table to its cell or to the bucket's end, and the answer is the cell's value, or the unbound marker.
-/
namespace Mvmproof.Co.Bind
variable [Gca]
open Mvmproof Mvmproof.Co

/-- A special to save: its key, its cell (NIL if it has none), the word the save answers. -/
structure Sk where
  key : UInt64
  c : UInt64
  v : UInt64
  /-- the frame's slots, slot `i` the variable `100 + i` -/
  sg : Nat → UInt64 := fun _ => 0

/-- What `%ht-hash` makes of a fixnum key, before the mask. -/
def mixW (k : UInt64) : UInt64 := (k ^^^ (sarW k 8 &&& 0xFFFFFFFFFFFFFFFE)) ^^^ (sarW k 16 &&& 0xFFFFFFFFFFFFFFFE)

def hashKR : Summ := sym_lit% Sy.summ [] nos htHashF 3 3000 [true, false, false, true, true, false, true, false, false]
def hashKS : Summ := { n := 3, res := .and (.x 39) (.x 2), cs := [.eq (.x 0) (.x 29), .eq (.x 1) (.k nilWord), .eq (.and (.x 2) (.k 1)) (.k 0)], need := 400 }
def lk : List (Nat × Summ) := [(htHash, hashKS)]
def cPK := seg_lit% Sy.run [] (sumOf lk) gvCellF 108 0 (Sy.enter gvCellF 1) pOr
def pOrN : List Bool := List.replicate 23 false ++ [true] ++ List.replicate 4 false ++ [true]
def cPN : Summ := sym_lit% Sy.summ [] (sumOf lk) gvCellF 1 3000 pOrN
def cTK := seg_lit% Sy.run [] (sumOf lk) gvCellF 3000 342 (syAt gvCellF [] 7) [false, false, false, false, true, false, false]
def cYN := seg_lit% Sy.run [] (sumOf lk) gvCellF 3000 433 (syAt gvCellF [] 7) [true]
def cYK := seg_lit% Sy.run [] (sumOf lk) gvCellF 2 433 (syAt gvCellF [] 7) [false]
def cXK := seg_lit% Sy.run [] (sumOf lk) gvCellF 3000 342 (syAt gvCellF [] 7) [false, false, false, false, false]

def cellKS : Summ := { n := 1, res := .x 37, cs := [.eq (.x 0) (.x 29), .inv 0 (.mem 0) (.k 0), .inv 6 (.mem 0) (.k 0)], need := 3000 }
def ls : List (Nat × Summ) := [(dynbAddr, dynbS), (gvCell, cellKS)]
def saveR : Summ := sym_lit% Sy.summ [] (sumOf ls) gvSaveF 1 3000 [true, false, false, false, false]
def saveN : Summ := sym_lit% Sy.summ [] (sumOf ls) gvSaveF 1 3000 [true, true]
def saveS : Summ := { n := 1, res := .x 38, cs := [.eq (.x 0) (.x 29), .inv 0 (.mem 0) (.k 0), .inv 4 (.mem 0) (.k 0), .inv 5 (.mem 0) (.x 0), .inv 6 (.mem 0) (.k 0)], need := 5000 }
def saveFillS : Summ := { saveS with n := 2, na := 2, need := 6000 }
def lf : List (Nat × Summ) := [(gvSave, saveS)]
def fillR : Summ := sym_lit% Sy.summ [] (sumOf lf) gvSaveFillF 2 3000 [false, true]
def fillR2 : Summ := sym_lit% Sy.summ [] (sumOf lf) gvSaveFillF 2 3000 [false, false, true]
section
variable (E : Env) (gc : Bool) (W : UInt64 → Prop) (G : Gc) (p : Gp) (o : Obj) (q : Sk) (fs : UInt64) (M : Nat → UInt8)

/-- The key's counter in the coroutine's filter is 0: it has not bound the special. -/
def Free (k : UInt64) : Prop := k.toNat % 2 = 0 ∧ k.toNat < 2 ^ 32 ∧
  (∀ i : Nat, i < 1 → E.O (shrW ((k &&& 8190) + p.wf) 1 + i.toUInt64) ∧ ¬ CcW fs (shrW ((k &&& 8190) + p.wf) 1 + i.toUInt64)) ∧ readZ M (shrW ((k &&& 8190) + p.wf) 1) 1 = 0

/-- A bucket of the globals table from `cur` on: the search for `k` ends at the cell `r`, or at the bucket's end with NIL. -/
inductive ChainK (k r : UInt64) : UInt64 → Prop
  | nil : r = nilWord → ChainK k r nilWord
  | hit {cur} : Car E W o fs M cur r → Car E W o fs M r k → ChainK k r cur
  | next {cur e k' d} : Car E W o fs M cur e → Car E W o fs M e k' → k' ≠ k → Cdr E W o fs M cur d → ChainK k r d → ChainK k r cur

/-- What a look into the globals table for `k` meets. -/
def Look (k r : UInt64) : Prop :=
  ∃ ht d0 d1 d2 d3 d4 d5 h v L b, Wd E W fs M 268435584 8 ht ∧ Cdr E W o fs M ht d0 ∧ Cdr E W o fs M d0 d1 ∧ Cdr E W o fs M d1 d2 ∧ Cdr E W o fs M d2 d3 ∧ Cdr E W o fs M d3 d4 ∧
    Cdr E W o fs M d4 d5 ∧ Car E W o fs M d5 h ∧ Car E W o fs M h v ∧ isObj v nilWord = true ∧ v ≠ nilWord ∧ v.toNat % 2 = 1 ∧ Wd E W fs M (v - 9) 8 L ∧
    0 < L.toNat / 256 ∧ L.toNat / 256 < 2 ^ 48 ∧ Wd E W fs M (v + shlW (mixW k &&& (shlW (shrW L 8) 1 - 2)) 2 + 7) 8 b ∧ ChainK E W o fs M k r b ∧ L &&& 255 = 50 ∧ o false (v - 9)

/-- The special's cell and the word a save answers. -/
def Skok : Prop := Look E W o fs M q.key q.c ∧ (q.c = nilWord ∧ q.v = 195932341 ∨ Cdr E W o fs M q.c q.v)

/-- Facts: 0 `GI`, 4 a coroutine, 5 the counter of the key `a` is 0, 6 the special's cell, 7 it is in the globals cache at `a`.  Variables: 29 the key, 37 the cell, 38 the saved word, 39 the key mixed. -/
def Ls : Amb where
  I := fun i fs M a => match i with
    | 0 => GI E gc W G p fs M
    | 4 => GCo E W p fs M
    | 5 => Free E p fs M a
    | 6 => Skok E W p.ob q fs M
    | 7 => Cell E W p fs M a q.key q.c
    | _ => True
  X := fun i => match i with
    | 29 => q.key | 37 => q.c | 38 => q.v | 39 => mixW q.key
    | i => q.sg (i - 100)
end

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {q : Sk} {fs : UInt64} {M : Nat → UInt8} {P : Prog} {Λ : Amb}

theorem ChainK.keepO {o : Obj} {M' : Nat → UInt8} (hM : ∀ y : UInt64, E.O y → ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) {k r b : UInt64} (h : ChainK E W o fs M k r b) : ChainK E W o fs M' k r b := by
  have ka : ∀ {a v}, Car E W o fs M a v → Car E W o fs M' a v := fun h => ⟨h.nn, h.tag, h.at_.keepO hM, h.hp⟩
  induction h with
  | nil h => exact .nil h
  | hit a b => exact .hit (ka a) (ka b)
  | next a b n d _ ih => exact .next (ka a) (ka b) n ⟨d.nn, d.tag, d.at_.keepO hM, d.hp⟩ ih
theorem Skok.keepO {o : Obj} {M' : Nat → UInt8} (hM : ∀ y : UInt64, E.O y → ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) (h : Skok E W o q fs M) : Skok E W o q fs M' := by
  have k : ∀ {a n v}, Wd E W fs M a n v → Wd E W fs M' a n v := fun h => h.keepO hM
  have ka : ∀ {a v}, Car E W o fs M a v → Car E W o fs M' a v := fun h => ⟨h.nn, h.tag, k h.at_, h.hp⟩
  have kd : ∀ {a v}, Cdr E W o fs M a v → Cdr E W o fs M' a v := fun h => ⟨h.nn, h.tag, k h.at_, h.hp⟩
  obtain ⟨⟨ht, d0, d1, d2, d3, d4, d5, h, v, L, b, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩, st⟩ := h
  exact ⟨⟨ht, d0, d1, d2, d3, d4, d5, h, v, L, b, k a0, kd a1, kd a2, kd a3, kd a4, kd a5, kd a6, ka a7, ka a8, a9, a10, a11, k a12, a13, a14, k a15, a16.1.keepO hM, a16.2⟩, st.imp id kd⟩

/-- `%dynb-value-addr` of a special the coroutine has not bound. -/
theorem dynbK_ok (h : P.fn dynbAddr = some dynbAddrF) : SumOk E P gc (Ls E gc W G p q) dynbAddr dynbS := by
  have ha : SumOk E P gc (Ls E gc W G p q) dynbAddr dynbA :=
    SumOk.of_run h (sum := fun _ => none) nofun (h := []) (m := 1) (fuel := 3000) (or := [true, true, true, true, false, true, false, false, false, false, false, true, false, false, false, false, false]) (by kernel_rfl)
  refine ha.of_eq rfl (show dynbA.need ≤ 216 by decide) fun ρ b ok hc => ?_
  have hI := ok.I; have hF := ok.fs
  obtain ⟨fs, gs⟩ := b
  dsimp only at hc hF ⊢
  simp only [dynbS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, hI, Ls] at hc
  obtain ⟨hk, h1, h2⟩ := hc
  simp only [dynbA, dynbS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
    Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, show fsV = 51 from rfl, show (ρ.x 51).1 = fs from hF]
  generalize (ρ.m 0).2 = M at *
  generalize (ρ.x 0).1 = k at *
  obtain ⟨v, v0, a1⟩ := h1.arm
  have v1 := a1.eq ▸ readZ4_lt M 268438968
  have v2 : v.toNat ≠ 0 := fun e => v0 (u64_eq e)
  obtain ⟨s1, s2, s3, s4⟩ := h2.self.half
  obtain ⟨e, e0, x1⟩ := h2.ext
  have lo := h2.lo; have hi := h2.hi
  have e2 : fs + 268438576 + 4 = fs + 268438580 := by rw [UInt64.add_assoc]; rfl
  rw [e2] at s2 s4
  obtain ⟨f4, _, f1rd, f1eq⟩ := hk
  have f2 : (k &&& 8190).toNat % 2 = 0 := and_ev f4
  have f3 : (k &&& 8190).toNat < 8192 := Nat.lt_of_le_of_lt (and_le _ _) (by decide)
  obtain ⟨w1, w2, w3⟩ := h2.wf
  revert s3 s4
  generalize readZ M (fs + 268438576) 4 = L
  generalize readZ M (fs + 268438580) 4 = H
  intro s3 s4
  have n17 : (131072 : UInt64).toNat = 131072 := rfl
  have nb : (536870912 : UInt64).toNat = 536870912 := rfl
  have nx : (6336 : UInt64).toNat = 6336 := rfl
  have nw : (6368 : UInt64).toNat = 6368 := rfl
  have nx' : (268438624 : UInt64).toNat = 268438624 := rfl
  have nw' : (268438640 : UInt64).toNat = 268438640 := rfl
  have h31 := nt_shl1 (a := H) (by omega)
  have l31 := nt_shl1 (a := L) (by omega)
  have m1 : (mulW (shlW H 1) 131072).toNat = H.toNat * 131072 := by rw [nt_mulW (by omega) (by rw [n17]; omega), h31, n17]; omega
  have m2 : (mulW (mulW (shlW H 1) 131072) 131072).toNat = H.toNat * 8589934592 := by rw [nt_mulW (by omega) (by rw [n17]; omega), m1, n17]; omega
  have b1 : (mulW (mulW (shlW H 1) 131072) 131072 + shlW L 1).toNat = 2 * fs.toNat := by rw [nt_add (by omega), m2, l31]; omega
  have b2 : (mulW (mulW (shlW H 1) 131072) 131072 + shlW L 1 + 536870912).toNat = 2 * fs.toNat + 536870912 := by rw [nt_add (by omega), b1, nb]
  have b3 : shrW (mulW (mulW (shlW H 1) 131072) 131072 + shlW L 1 + 536870912 + 6336) 1 = fs + 268438624 := by
    apply u64_eq; rw [nt_shr1, nt_add (by omega), nt_add (a := fs) (by omega), b2, nx, nx']; omega
  have b4 : shrW (mulW (mulW (shlW H 1) 131072) 131072 + shlW L 1 + 536870912 + 6368) 1 = fs + 268438640 := by
    apply u64_eq; rw [nt_shr1, nt_add (by omega), nt_add (a := fs) (by omega), b2, nw, nw']; omega
  rw [b3, b4, x1.eq, h2.wide.eq, f1eq, a1.eq]
  have nz : (!(CC.cmp (shlW H 1) 0).eq) = true := cmp_ne (by simp only [UInt64.reduceToNat]; omega)
  have ne : ∀ a : UInt64, a ≠ 0 → (!(CC.cmp a 0).eq) = true := fun a h => by rw [CC.cmp_eq]; simp [h]
  exact ⟨⟨a1.rd, cmp_ne (by have := nt_shl1 (a := v) (by omega); simp only [UInt64.reduceToNat]; omega), s1, s2, nz, nz, nz, even_bne (or_even (by omega) rfl), cmp_lt (by omega) (by decide) (by simp only [UInt64.reduceToNat]; omega),
    even_bne (or_even (by omega) rfl), no_mulOv (by omega) (by decide) (by rw [n17]; omega), even_bne (or_even (by omega) rfl),
    no_mulOv (by omega) (by decide) (by rw [n17]; omega), even_bne (or_even (by omega) (by omega)), no_addOv (by omega), even_bne (or_even (by omega) rfl),
    no_addOv (by omega), even_bne (or_even (by omega) rfl), no_addOv (by omega), x1.rd, ne _ e0, even_bne (or_even (by omega) rfl), no_addOv (by omega),
    h2.wide.rd, cmp_f (by simp only [UInt64.reduceToNat]; omega), even_bne (or_even f4 rfl), even_bne (or_even f2 w1), no_addOv (by omega), f1rd, by decide⟩, trivial, fun _ _ => trivial⟩

theorem ev_and1 (a : UInt64) : (a &&& 0xFFFFFFFFFFFFFFFE).toNat % 2 = 0 := by rw [nt_even']; omega
theorem ev_xor {a b : UInt64} (h1 : a.toNat % 2 = 0) (h2 : b.toNat % 2 = 0) : (a ^^^ b).toNat % 2 = 0 := by rw [UInt64.toNat_xor, ← Nat.and_one_is_mod, Nat.and_xor_distrib_right, Nat.and_one_is_mod, Nat.and_one_is_mod, h1, h2]; rfl

theorem hashK_ok (hX : Λ.X 29 = q.key ∧ Λ.X 39 = mixW q.key) (hk : q.key.toNat % 2 = 0 ∧ q.key.toNat < 2 ^ 32) (h : P.fn htHash = some htHashF) : SumOk E P gc Λ htHash hashKS := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Λ) h (sum := nos) nofun (h := []) (m := 3) (fuel := 3000)
    (or := [true, false, false, true, true, false, true, false, false]) (S := hashKR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) fun ρ b ok hc => ?_
  have x29 := (ok.X 29 (by decide) (by decide) (by decide)).trans hX.1
  have x39 := (ok.X 39 (by decide) (by decide) (by decide)).trans hX.2
  simp only [hashKS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, x29] at hc
  obtain ⟨h0, h1, h2⟩ := hc
  have h2' : (ρ.x 2).1.toNat % 2 = 0 := by rw [← nt_even, h2]; rfl
  refine ⟨?_, ?_, fun _ _ => rfl⟩
  · simp only [hashKR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true]
    rw [h0, h1]
    have e1 := ev_and1 (sarW q.key 8)
    have e2 := ev_and1 (sarW q.key 16)
    have e3 := ev_xor hk.1 e1
    exact ⟨by decide, even_bne hk.1, even_bne hk.1, by rw [cmp_ge (by omega) (by decide) (Nat.zero_le _)]; rfl, even_beq hk.1, even_bne (or_even hk.1 e1), even_beq hk.1, even_bne (or_even e3 e2),
      even_bne (or_even (ev_xor e3 e2) h2')⟩
  · simp only [hashKR, hashKS, T.w, T.ev]; rw [h0, x39]; rfl

theorem lk_ok (hX : Λ.X 29 = q.key ∧ Λ.X 39 = mixW q.key) (hk : q.key.toNat % 2 = 0 ∧ q.key.toNat < 2 ^ 32) (h : P.fn htHash = some htHashF) : ∀ g S, sumOf lk g = some S → SumOk E P gc Λ g S := sumOf_ok (by
  simp only [lk, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact hashK_ok hX hk h)

theorem cases7 {p : Nat → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) (h5 : p 5) (h6 : p 6) : ∀ i, i < 7 → p i := fun i hi => by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- What a run of `%gv-cell` from the middle ends with. -/
def Ends (E : Env) (P : Prog) (gc : Bool) (pc z : Nat) (A : Act) (K : Nat → Bool) (M : Nat → UInt8) (r va vl : UInt64) : Prop :=
  ∃ s1 K1, Runs E P gc gvCell pc z A K (.ret s1 K1 A.sb A.w) ∧ (K1 16 = false ∧ s1.reg 16 = r) ∧ (K1 17 = false ∧ s1.reg 17 = va) ∧ (K1 18 = false ∧ s1.reg 18 = vl) ∧
    (K1 19 = false ∧ s1.reg 19 = nilWord) ∧ ∀ y : UInt64, ¬ CcW A.sb.fs y → s1.mem y.toNat = M y.toNat

/-- The loop: along the chain, to the cell or the end. -/
theorem loopK (hF : P.fn gvCell = some gvCellF) (hH : P.fn htHash = some htHashF) (hX : Λ.X 29 = q.key ∧ Λ.X 39 = mixW q.key) (hk : q.key.toNat % 2 = 0 ∧ q.key.toNat < 2 ^ 32) {r cur : UInt64} {b : Bases}
    (hc : ChainK E W p.ob b.fs M q.key r cur) (stop : Wd E W b.fs M stopFlag 8 0) (CO : ∀ y, CcW b.fs y → E.O y) {va vl : UInt64} {z : Nat} (hz : 1000 ≤ z) :
    ∀ {A : Act} {K : Nat → Bool} {x : Nat → UInt64}, A.sb = b → InLoop A K M x va vl → x 0 = q.key → x 6 = cur → cur ≠ nilWord → Ends E P gc 342 z A K M r va vl := by
  have cmp_nil : ∀ {a : UInt64}, a ≠ nilWord → (a == nilWord) = false := fun h => by simpa using h
  have tg : ∀ {a : UInt64}, a &&& 15 = 1 → (!(CC.cmp (shlW (a &&& 15) 1) 2).eq) = false := fun h => by rw [h]; decide
  induction hc with
  | nil _ => intro A K x _ _ _ _ h; exact absurd rfl h
  | @hit cur h kc =>
    intro A K x eb I x0 x6 _
    subst eb
    obtain ⟨A1, K1, R1, f1, r1⟩ := seg_goes (z := z) (gc := gc) (E := E) hF (lk_ok hX hk hH) Λv.ok CO I.rep (r := cXK) (pc := 342) (fuel := 3000) (or := [false, false, false, false, false]) (by kernel_rfl)
      (by show 272 ≤ z; omega) (by
        simp only [cXK, Λv, xs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true,
          Nat.reduceLT, Nat.reduceEqDiff, x0, x6, h.at_.eq, kc.at_.eq]
        exact ⟨cmp_nil h.nn, tg h.tag, h.at_.rd, cmp_nil kc.nn, tg kc.tag, kc.at_.rd, by rw [cmp_t rfl]; rfl⟩)
    have J := I.of (x' := x) R1 rfl rfl rfl rfl rfl (cases7 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩)
    have e16 := R1.r 16 _ rfl
    refine ⟨_, _, r1 _ (by
      have := Runs.ret (E := E) (P := P) (gc := gc) (pc := 481) (K := K1) hF f1 (by kernel_rfl) J.hd
      rwa [R1.sb, R1.w] at this), ⟨e16.1, e16.2.trans (car6.trans (by rw [x6]; exact h.at_.eq))⟩, J.k17, J.k18, J.k19, fun y hy => J.m y (by rw [R1.sb]; exact hy)⟩
  | @next cur e k d h he hn hd h1 ih =>
    intro A K x eb I x0 x6 _
    subst eb
    obtain ⟨A1, K1, R1, f1, r1⟩ := seg_goes (z := z) (gc := gc) (E := E) hF (lk_ok hX hk hH) Λv.ok CO I.rep (r := cTK) (pc := 342) (fuel := 3000) (or := [false, false, false, false, true, false, false]) (by kernel_rfl)
      (by show 272 ≤ z; omega) (by
        simp only [cTK, Λv, xs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true,
          Nat.reduceLT, Nat.reduceEqDiff, x0, x6, h.at_.eq, he.at_.eq]
        exact ⟨cmp_nil h.nn, tg h.tag, h.at_.rd, cmp_nil he.nn, tg he.tag, he.at_.rd, cmp_ne fun q => hn (u64_eq q), cmp_nil hd.nn, tg hd.tag, hd.at_.rd⟩)
    let x' : Nat → UInt64 := fun i => if i = 6 then d else x i
    have J := I.of (x' := x') R1 rfl rfl rfl rfl rfl (cases7 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩
      ⟨.ld (.mem 0) (.add (.x 6) (.k 7)) 8, rfl, cdr6.trans (by rw [x6]; exact hd.at_.eq)⟩)
    have sb1 : A1.sb = A.sb := R1.sb
    let A2 : Act := { A1 with s := A1.s.clobber }
    have J2 : InLoop A2 K1 M x' va vl := ⟨J.st, J.hd, J.sl, J.k17, J.k18, J.k19, J.m⟩
    have CO2 : ∀ y, CcW A2.sb.fs y → E.O y := by show ∀ y, CcW A1.sb.fs y → _; rw [sb1]; exact CO
    have stop' : Mvmproof.read64 A1.s.mem stopFlag = 0 := by
      rw [← readZ_8, ← stop.eq]
      exact readZ_congr fun i hi => J.m _ (by rw [sb1]; exact (stop.rd i hi).2)
    by_cases dn : d = nilWord
    · -- the bucket's end
      have rn : r = nilWord := by
        cases h1 with
        | nil h => exact h
        | hit h _ => exact absurd dn h.nn
        | next h _ _ _ _ => exact absurd dn h.nn
      obtain ⟨A3, K3, R3, f3, r3⟩ := seg_goes (z := z) (gc := gc) (E := E) hF (lk_ok hX hk hH) Λv.ok CO2 J2.rep (r := cYN) (pc := 433) (fuel := 3000) (or := [true]) (by kernel_rfl)
        (by show 272 ≤ z; omega) (by
          simp only [cYN, Λv, xs, x', List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ite_true, ite_false, Nat.reduceLT, Nat.reduceEqDiff]
          rw [dn]; rfl)
      have J3 := J2.of (x' := x') R3 rfl rfl rfl rfl rfl (cases7 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩)
      have sb3 : A3.sb = A.sb := R3.sb.trans sb1
      have e16 := R3.r 16 _ rfl
      exact ⟨_, _, r1 _ (.yield hF f1 (by kernel_rfl) stop' (fun i hi => (stop.rd i hi).1) (r3 _ (by
        have := Runs.ret (E := E) (P := P) (gc := gc) (pc := 481) (K := K3) hF f3 (by kernel_rfl) J3.hd
        rwa [sb3, show A3.w = A.w from R3.w.trans R1.w] at this))), ⟨e16.1, e16.2.trans (by rw [rn]; rfl)⟩, J3.k17, J3.k18, J3.k19, fun y hy => J3.m y (by rw [sb3]; exact hy)⟩
    · obtain ⟨A3, K3, R3, f3, r3⟩ := seg_goes (z := z) (gc := gc) (E := E) hF (lk_ok hX hk hH) Λv.ok CO2 J2.rep (r := cYK) (pc := 433) (fuel := 2) (or := [false]) (by kernel_rfl)
        (by show 272 ≤ z; omega) (by
          simp only [cYK, Λv, xs, x', List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ite_true, ite_false, Nat.reduceLT, Nat.reduceEqDiff]
          exact cmp_nil dn)
      have J3 := J2.of (x' := x') R3 rfl rfl rfl rfl rfl (cases7 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩)
      have sb3 : A3.sb = A.sb := R3.sb.trans sb1
      obtain ⟨s1, K4, run, e1, e2, e3, e4, e5⟩ := ih sb3 J3 x0 rfl dn
      refine ⟨s1, K4, r1 _ (.yield hF f1 (by kernel_rfl) stop' (fun i hi => (stop.rd i hi).1) (r3 _ ?_)), e1, e2, e3, e4, fun y hy => e5 y (by rw [sb3]; exact hy)⟩
      rwa [sb3, show A3.w = A.w from R3.w.trans R1.w] at run

/-- The bucket's index: `n` the vector's length as a fixnum word. -/
theorem idxK (m : UInt64) {L : UInt64} (h1 : 0 < L.toNat / 256) (h2 : L.toNat / 256 < 2 ^ 48) : let n := shlW (shrW L 8) 1
    (!(CC.test (n ||| 2) 1).eq) = false ∧ subOv n 2 = false ∧ n - 2 &&& 1 = 0 ∧ (!(CC.test (m &&& (n - 2)) 1).eq) = false ∧
    (CC.cmp (m &&& (n - 2)) 0).lt = false ∧ (!(CC.cmp (m &&& (n - 2)) n).lt) = false := by
  intro n
  have a := nt_shr (a := L) (n := 8) (by decide)
  have b : n.toNat = 2 * (L.toNat / 256) := by rw [show n = shlW (shrW L 8) 1 from rfl, nt_shl1 (by rw [a]; omega), a]
  generalize n = n at b
  have c : (n - 2).toNat = n.toNat - 2 := nt_sub (by rw [b]; show 2 ≤ _; omega)
  have d : (m &&& (n - 2)).toNat ≤ n.toNat - 2 := by rw [UInt64.toNat_and, c]; exact Nat.and_le_right
  have e : (m &&& (n - 2)).toNat % 2 = 0 := by
    rw [UInt64.toNat_and, ← Nat.and_one_is_mod, Nat.and_assoc, Nat.and_one_is_mod, c, show (n.toNat - 2) % 2 = 0 by omega]; exact Nat.and_zero _
  refine ⟨even_bne (or_even (by omega) (by decide)), ?_, u64_eq (by rw [nt_even, c]; show _ = 0; omega), even_bne e, cmp_ge (by omega) (by decide) (Nat.zero_le _), by rw [cmp_lt (by omega) (by omega) (by omega)]; rfl⟩
  exact no_subOv (by omega) (by decide)

theorem Ls.vars : (Ls E gc W G p q).X 29 = q.key ∧ (Ls E gc W G p q).X 39 = mixW q.key := ⟨rfl, rfl⟩

/-- `(%gv-cell key)`: the special's cell, or NIL. -/
theorem cellK_ok (hF : P.fn gvCell = some gvCellF) (hH : P.fn htHash = some htHashF) (hk : q.key.toNat % 2 = 0 ∧ q.key.toNat < 2 ^ 32) : SumOk E P gc (Ls E gc W G p q) gvCell cellKS := by
  intro ρ A K z h0 hhd hz hr k19 r19 Gs hna hM CO hcs
  have x29 : (ρ.x 29).1 = q.key := Gs.X 29 (by decide) (by decide) (by decide)
  have x39 : (ρ.x 39).1 = mixW q.key := Gs.X 39 (by decide) (by decide) (by decide)
  have x37 : (ρ.x 37).1 = q.c := Gs.X 37 (by decide) (by decide) (by decide)
  simp only [cellKS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, T.mm, Gs.I, x29] at hcs
  obtain ⟨x0, g, sk⟩ := hcs
  have g : GI E gc W G p A.sb.fs (ρ.m 0).2 := g
  have sk : Skok E W p.ob q A.sb.fs (ρ.m 0).2 := sk
  have st := g.tab.stop
  obtain ⟨⟨ht, d0, d1, d2, d3, d4, d5, h, v, L, b, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, -⟩, _⟩ := sk
  have cmp_nil : ∀ {a : UInt64}, a ≠ nilWord → (a == nilWord) = false := fun h => by simpa using h
  have tg : ∀ {a : UInt64}, a &&& 15 = 1 → (!(CC.cmp (shlW (a &&& 15) 1) 2).eq) = false := fun h => by rw [h]; decide
  have H0 := Rep1.enter (F := gvCellF) (m := 1) (by decide) h0 hr k19 r19 hna hM
  have hz' : 1000 ≤ z := Nat.le_trans (by decide) hz
  by_cases bn : b = nilWord
  · -- an empty bucket
    have rn : q.c = nilWord := by
      cases a16 with
      | nil h => exact h
      | hit h _ => exact absurd bn h.nn
      | next h _ _ _ _ => exact absurd bn h.nn
    have r := SumOk.of_run (E := E) (gc := gc) (Λ := Ls E gc W G p q) hF (lk_ok Ls.vars hk hH) (h := []) (m := 1) (fuel := 3000) (or := pOrN) (S := cPN) (by kernel_rfl)
    obtain ⟨s1, K1, a, b, c, d, e⟩ := r ρ A K z h0 hhd (Nat.le_trans (by decide) hz) hr k19 r19 Gs hna hM CO (by
        simp only [cPN, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, T.mm, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true]
        generalize (ρ.m 0).2 = M at *
        simp only [x0, x29, x39, a0.eq, a1.at_.eq, a2.at_.eq, a3.at_.eq, a4.at_.eq, a5.at_.eq, a6.at_.eq, a7.at_.eq, a8.at_.eq, a12.eq, a15.eq,
          tg a1.tag, tg a2.tag, tg a3.tag, tg a4.tag, tg a5.tag, tg a6.tag, tg a7.tag, tg a8.tag]
        have ht0 : (CC.cmp ht 0).eq = false := cmp_f fun q => by have := a1.tag; rw [u64_eq q] at this; exact absurd this (by decide)
        have o1 : (!(CC.test v 1).eq) = true := by rw [test1]; simp [a11]
        obtain ⟨i1, i2, i3, i4, i5, i6⟩ := idxK (mixW q.key) a13 a14
        have nl : ∀ {a : UInt64}, a ≠ nilWord → (a == 3735879681) = false := cmp_nil
        exact ⟨a0.rd, ht0, nl a1.nn, trivial, nl a1.nn, trivial, a1.at_.rd, nl a2.nn, trivial, nl a2.nn, trivial, a2.at_.rd, nl a3.nn, trivial, a3.at_.rd, nl a4.nn, trivial, a4.at_.rd,
          nl a5.nn, trivial, a5.at_.rd, nl a6.nn, trivial, a6.at_.rd, nl a7.nn, trivial, a7.at_.rd, nl a8.nn, nl a8.nn, trivial, a8.at_.rd, nl a10, o1, a12.rd, a9, i1, i2, trivial, trivial, i3, i4, i5, a12.rd, a9, i6,
          a15.rd, by rw [bn]; rfl⟩)
    exact ⟨s1, K1, a, b, c.trans (by show nilWord = (ρ.x 37).1; rw [x37, rn]), d, e⟩
  · obtain ⟨A1, K1, R1, f1, r1⟩ := seg_goes (z := z) (gc := gc) (E := E) hF (lk_ok (Λ := Ls E gc W G p q) Ls.vars hk hH) Gs CO H0 (r := cPK) (pc := 0) (fuel := 108) (or := pOr) (by kernel_rfl)
      (by show cPK.2.2.2 ≤ z; have : cPK.2.2.2 ≤ 3000 := by decide
          exact Nat.le_trans this hz) (by
        simp only [cPK, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, T.mm, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true]
        generalize (ρ.m 0).2 = M at *
        simp only [x0, x29, x39, a0.eq, a1.at_.eq, a2.at_.eq, a3.at_.eq, a4.at_.eq, a5.at_.eq, a6.at_.eq, a7.at_.eq, a8.at_.eq, a12.eq, a15.eq,
          tg a1.tag, tg a2.tag, tg a3.tag, tg a4.tag, tg a5.tag, tg a6.tag, tg a7.tag, tg a8.tag]
        have ht0 : (CC.cmp ht 0).eq = false := cmp_f fun q => by have := a1.tag; rw [u64_eq q] at this; exact absurd this (by decide)
        have o1 : (!(CC.test v 1).eq) = true := by rw [test1]; simp [a11]
        obtain ⟨i1, i2, i3, i4, i5, i6⟩ := idxK (mixW q.key) a13 a14
        have nl : ∀ {a : UInt64}, a ≠ nilWord → (a == 3735879681) = false := cmp_nil
        exact ⟨a0.rd, ht0, nl a1.nn, trivial, nl a1.nn, trivial, a1.at_.rd, nl a2.nn, trivial, nl a2.nn, trivial, a2.at_.rd, nl a3.nn, trivial, a3.at_.rd, nl a4.nn, trivial, a4.at_.rd,
          nl a5.nn, trivial, a5.at_.rd, nl a6.nn, trivial, a6.at_.rd, nl a7.nn, trivial, a7.at_.rd, nl a8.nn, nl a8.nn, trivial, a8.at_.rd, nl a10, o1, a12.rd, a9, i1, i2, trivial, trivial, i3, i4, i5, a12.rd, a9, i6,
          a15.rd, nl bn⟩)
    let x : Nat → UInt64 := fun i => match gr cPK.2.1.sl i with | some e => e.w ρ | none => 0
    have xe : x 0 = q.key := x0
    have xb : x 6 = b := by
      show T.w ρ _ = b
      simp only [cPK, T.w, T.ev, T.mm]
      generalize (ρ.m 0).2 = M at *
      simp only [x0, x39, a0.eq, a1.at_.eq, a2.at_.eq, a3.at_.eq, a4.at_.eq, a5.at_.eq, a6.at_.eq, a7.at_.eq, a8.at_.eq, a12.eq]
      exact a15.eq
    have I : InLoop A1 K1 (ρ.m 0).2 x (ρ.x 17).1 (ρ.x 18).1 := {
      st := List.length_eq_zero_iff.mp (R1.st.len.trans rfl)
      hd := by rw [R1.hd, R1.hd0]; exact hhd
      sl := cases7 (R1.sl _ _ rfl) (R1.sl _ _ rfl) (R1.sl _ _ rfl) (R1.sl _ _ rfl) (R1.sl _ _ rfl) (R1.sl _ _ rfl) (R1.sl _ _ rfl)
      k17 := R1.r 17 _ rfl
      k18 := R1.r 18 _ rfl
      k19 := R1.r 19 _ rfl
      m := fun y hy => by rw [R1.sb] at hy; rw [R1.m y hy]; rfl }
    obtain ⟨s1, K2, run, q1, q2, q3, q4, q5⟩ := loopK (Λ := Ls E gc W G p q) hF hH (b := A.sb) Ls.vars hk a16 st CO hz' R1.sb I xe xb bn
    rw [R1.sb, R1.w] at run
    refine ⟨s1, K2, r1 _ run, q1.1, q1.2.trans x37.symm, ?_, fun y hy => q5 y (by rw [R1.sb]; exact hy)⟩
    rintro v (rfl | rfl | rfl)
    · exact ⟨q2.1, q2.2.trans (hr 17 (by simp)).2.symm⟩
    · exact ⟨q3.1, q3.2.trans (hr 18 (by simp)).2.symm⟩
    · exact ⟨q4.1, q4.2.trans r19.symm⟩

set_option hygiene false in
/-- The conditions as statements about words. -/
macro "s_prep" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  have hI := ok.I; have hF := ok.fs
  have h29 : (ρ.x 29).1 = q.key := ok.X 29 (by decide) (by decide) (by decide)
  have h37 : (ρ.x 37).1 = q.c := ok.X 37 (by decide) (by decide) (by decide)
  have h38 : (ρ.x 38).1 = q.v := ok.X 38 (by decide) (by decide) (by decide)
  obtain ⟨fs, gs⟩ := b
  dsimp only at hc hF hp
  simp only [$ls,*, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
    Option.some.injEq, ite_true, ite_false, Bool.false_eq_true, hI, h29, h37, h38, show (ρ.x 51).1 = fs from hF, Ls] at hc ⊢
  obtain ⟨x0, g, co, fr, sk⟩ := hc
  obtain ⟨a1, a2, a3⟩ := g.armed))

/-- `(%gv-save key)`. -/
theorem save_ok (hF : P.fn gvCell = some gvCellF) (hH : P.fn htHash = some htHashF) (hD : P.fn dynbAddr = some dynbAddrF) (hk : q.key.toNat % 2 = 0 ∧ q.key.toNat < 2 ^ 32)
    (h : P.fn gvSave = some gvSaveF) : SumOk E P gc (Ls E gc W G p q) gvSave saveS := by
  have hs : ∀ g S, sumOf ls g = some S → SumOk E P gc (Ls E gc W G p q) g S := sumOf_ok (by
    simp only [ls, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨dynbK_ok hD, cellK_ok hF hH hk⟩)
  have r1 := SumOk.of_run h hs (h := []) (m := 1) (fuel := 3000) (or := [true, true]) (S := saveN) (by kernel_rfl)
  have r2 := SumOk.of_run h hs (h := []) (m := 1) (fuel := 3000) (or := [true, false, false, false, false]) (S := saveR) (by kernel_rfl)
  refine SumOk.cases (fun ρ b => q.c = nilWord) r1 r2 ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ ?_ ?_
  · intro ρ b ok hp hc
    s_prep [saveN, saveS]
    have ev : q.v = 195932341 := by
      rcases sk.2 with h | h
      · exact h.2
      · exact absurd hp h.nn
    exact ⟨⟨a1, by rw [a3]; rfl, fr, g, co, x0, g, sk, by rw [hp]; rfl⟩, ev.symm, fun _ _ => trivial⟩
  · intro ρ b ok hp hc
    s_prep [saveR, saveS]
    have cd : Cdr E W p.ob fs (ρ.m 0).2 q.c q.v := by
      rcases sk.2 with h | h
      · exact absurd h.1 hp
      · exact h
    have nl : (q.c == 3735879681) = false := beq_false_of_ne hp
    exact ⟨⟨a1, by rw [a3]; rfl, fr, g, co, x0, g, sk, nl, nl, by rw [cd.tag]; decide, cd.at_.rd⟩, cd.at_.eq, fun _ _ => trivial⟩

/-- `(%gv-save-fill key slot)`. -/
theorem saveFill_ok (h1 : SumOk E P gc (Ls E gc W G p q) gvSave saveS) (h : P.fn gvSaveFill = some gvSaveFillF) : SumOk E P gc (Ls E gc W G p q) gvSaveFill saveFillS := by
  have hs : ∀ g S, sumOf lf g = some S → SumOk E P gc (Ls E gc W G p q) g S := sumOf_ok (by simp only [lf, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact h1)
  have r1 := SumOk.of_run h hs (h := []) (m := 2) (fuel := 3000) (or := [false, true]) (S := fillR) (by kernel_rfl)
  have r2 := SumOk.of_run h hs (h := []) (m := 2) (fuel := 3000) (or := [false, false, true]) (S := fillR2) (by kernel_rfl)
  refine SumOk.cases (fun ρ b => (CC.cmp (shlW (readZ (ρ.m 0).2 (b.fs + 268438576) 4) 1) 0).eq = false) r1 r2 ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ ?_ ?_
  · intro ρ b ok hp hc
    s_prep [fillR, saveFillS, saveS]
    obtain ⟨s1, s2, s3, s4⟩ := co.self.half
    exact ⟨⟨a1, a3, s1, by rw [hp]; rfl, x0, g, co, fr, sk⟩, trivial, fun _ _ => trivial⟩
  · intro ρ b ok hp hc
    s_prep [fillR2, saveFillS, saveS]
    obtain ⟨s1, s2, s3, s4⟩ := self_hi co ((Bool.not_eq_false _).mp hp)
    exact ⟨⟨a1, a3, s1, s2, s3, s4, x0, g, co, fr, sk⟩, trivial, fun _ _ => trivial⟩
end
end Mvmproof.Co.Bind
