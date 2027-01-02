import Mvmproof.Proofs.CoPush
import Mvmproof.Proofs.CoDisp
import Mvmproof.Proofs.CoSym

/-!
# What a coroutine still knows of memory, collections later

`Bas`: a time in a coroutine's run, `Got`: a later one, before anything has switched.  What was said of objects at the first is so at the second, of the words the collections made of theirs: a function (`FnC`), a symbol (`IsSym`), its entry in the cache (`Hit`),
the coroutine's element of `*co-fns*` (`el_go`).
-/
namespace Mvmproof.Co.Entry
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Progv Mvmproof.Co.Catch

/-- A word with neither tag of a pointer. -/
theorem low_of {w : UInt64} (a : w &&& 15 ≠ 1) (b : w &&& 15 ≠ 9) : w &&& 7 ≠ 1 := fun q => by
  have k : (w &&& 7).toNat = w.toNat % 2 ^ 3 := by rw [UInt64.toNat_and, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [q] at k
  have k : 1 = w.toNat % 8 := k
  have e : ∀ {n : UInt64}, w &&& 15 ≠ n → w.toNat % 16 ≠ n.toNat := fun h q => h (UInt64.toNat_inj.mp (by rw [and15]; exact q))
  have a := e a; have b := e b
  have : (1 : UInt64).toNat = 1 := rfl; have : (9 : UInt64).toNat = 9 := rfl
  omega

section
variable {X : List UInt64} {Ch W0 W1 : UInt64 → Prop} {M M' : Nat → UInt8} {ρ : UInt64 → UInt64} {E : Env} {W W' : UInt64 → Prop} {G : Gc} {o o' : Obj} {fs : UInt64} (T : Tr X Ch W0 W1 M M' ρ E W W' G o o' fs)
include T

theorem _root_.Mvmproof.Co.Tr.nn {w : UInt64} (l : Lk o X W0 M w) (h : w ≠ nilWord) : ρ w ≠ nilWord := T.C.nn l h

/-- The thing `%co-run` calls. -/
theorem _root_.Mvmproof.Co.Tr.fnC {P : Prog} {w : UInt64} {g : Nat} {ar : List UInt64} {ce : Option UInt64} (h : FnC E P W o fs M w g ar ce) (l : Lk o X W0 M w) :
    FnC E P W' o' fs M' (ρ w) g (ar.map ρ) (ce.map ρ) ∧ ∀ x ∈ ar ++ ce.toList, Lk o X W0 M x := by
  cases h with
  | @clo _ hd code e a b c d e' f g h i k =>
    have vc : Vc E W o fs M w hd := ⟨b, c, .inr (.inr d), h⟩
    have vc' := T.vc vc l
    obtain ⟨c1, -⟩ := T.el (i := 0) vc l (by omega) rfl e'
    obtain ⟨e1, l1⟩ := T.el (i := 1) vc l (by omega) rfl f
    rw [T.C.low k] at c1
    exact ⟨.clo (T.nno ⟨vc'.tag, vc'.hp⟩).1 vc'.tag vc'.hdr d c1 e1 g vc'.hp i k, by simpa using l1⟩
  | adr a b c =>
    have e : ρ w = w := T.C.low (low_of b a)
    exact ⟨by rw [e]; exact .adr a b c, fun _ h => nomatch h⟩
  | icl a b =>
    have p := T.C.pc l ⟨a, b⟩
    exact ⟨.icl p.1 p.2, by simpa using l⟩
  | @gen hd a b c d e =>
    have vc' := T.vc (L := hd) ⟨b, c, .inl d, e⟩ l
    exact ⟨.gen (T.nno ⟨vc'.tag, vc'.hp⟩).1 vc'.tag vc'.hdr d vc'.hp, by simpa using l⟩
theorem _root_.Mvmproof.Co.Tr.sym {w : UInt64} (h : IsSym E W o fs M w) (l : Lk o X W0 M w) : IsSym E W' o' fs M' (ρ w) := by
  obtain ⟨-, b, c, hd, d, e⟩ := h
  have vc' := T.vc (L := hd) ⟨b, d, .inr (.inl e), c⟩ l
  exact ⟨(T.nno ⟨vc'.tag, vc'.hp⟩).1, vc'.tag, vc'.hp, hd, vc'.hdr, e⟩
end

theorem _root_.Mvmproof.Co.Wd.wk {E : Env} {W W' : UInt64 → Prop} {fs a v : UInt64} {n : Nat} {M : Nat → UInt8} (h : Wd E W fs M a n v) (hW : ∀ y, ¬ CcW fs y → W' y → W y) : Wd E W' fs M a n v :=
  ⟨fun i hi => ⟨(h.1 i hi).1, (h.1 i hi).2.1, fun q => (h.1 i hi).2.2 (hW _ (h.1 i hi).2.1 q)⟩, h.2⟩
theorem hash_ix (hs : UInt64) (h : hs.toNat % 2 = 0) {n : Nat} (hl : (hs &&& 510).toNat < n * 2) : (hs &&& 510).toNat / 2 < n ∧ 7 + UInt64.ofNat (8 * ((hs &&& 510).toNat / 2)) = shlW (hs &&& 510) 2 + 7 := by
  have le : (hs &&& 510).toNat ≤ 510 := by rw [UInt64.toNat_and]; exact Nat.and_le_right
  have ev : (hs &&& 510).toNat % 2 = 0 := by
    have : hs &&& 510 &&& 1 = 0 := by rw [UInt64.and_assoc]; exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_and]; simp)
    have t := congrArg UInt64.toNat this
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at t
    simpa using t
  exact fix_el ev (by omega) (by omega)

variable {ι : Type} [DecidableEq ι] {S : Sys ι}

/-! ## A later time -/
/-- What is not known at the free pointer `n` is nobody's to count on. -/
theorem wm_w (hS : S.Ok) {j0 : ι} {c : Bc} (bk : BcOk S j0 c) {n : Nat} (hn : S.h0 ≤ n) {j : ι} {y : UInt64} (h : S.Wm c n y) (cc : ¬ CcW (S.Y.fs j) y) : S.W j y := by
  rcases h with (⟨k, h⟩ | h | h) | h | ⟨a, h, i, hi, rfl⟩
  · exact ⟨.inr ⟨k, h⟩, cc⟩
  · exact hS.VW (.inr (.inr ⟨by omega, h.2⟩))
  · exact hS.VW (.inl (hS.bb h).1)
  · exact ⟨.inl (.inl (bk.V _ h)), cc⟩
  · exact hS.VW (h.v hS i hi)
/-- What anyone counts on, from one time to another. -/
theorem trW (hS : S.Ok) {j0 : ι} {c : Bc} (bk : BcOk S j0 c) {e : Ep} (hT : (S.at e).Ok) {X : List UInt64} {M M' : Nat → UInt8} {ρ : UInt64 → UInt64} {n n' : Nat} (hn : S.h0 ≤ n) (C : Cor S.G.hb S.e.ob e.ob X S.Ch (S.Um c n) ((S.at e).Um c n') M M' ρ) (i k : ι) (κ : Nat → Ans) :
    Tr X S.Ch (S.Um c n) ((S.at e).Um c n') M M' ρ (S.Y.env i κ) (S.W k) ((S.at e).Wm c n') S.G S.e.ob e.ob (S.Y.fs k) :=
  { trU hT C i k κ with i0 := fun y h1 h2 h3 => (trU hT C i k κ).i0 y h1 h2 fun q => h3 (wm_w hS bk hn q h2) }

section
variable {j0 : ι} {c : Bc} {e : Ep} {X : List UInt64} {M M' : Nat → UInt8} {ρ : UInt64 → UInt64} {n : Nat} {va vl va' vl' : UInt64} (hS : S.Ok) (hT : (S.at e).Ok) (bk : BcOk S j0 c) (hn : S.h0 ≤ n) (R : S.All M va vl) (R' : (S.at e).All M' va' vl')
  (C : Cor S.G.hb S.e.ob e.ob X S.Ch (S.Um c n) ((S.at e).Um c va'.toNat) M M' ρ) (j : ι) (κ : Nat → Ans)
include hS hT bk hn R R' C j κ

/-- The globals cache is where the collections put it. -/
theorem cv_go : e.cv = ρ S.e.cv ∧ Lk S.e.ob X (S.Um c n) M S.e.cv := by
  have T := trW hS bk hT hn C j j κ
  obtain ⟨a, l⟩ := T.root (by simp [Rts]) (R.1 j j κ).gi.cv
  exact ⟨((R'.1 j j κ).gi.cv.eq).symm.trans a.eq, l⟩
/-- A global with a cell in the cache. -/
theorem gvc_go {off k cl v : UInt64} {i : Nat} (h : Gvc (S.Y.env j κ) (S.W j) (S.gp j) (S.Y.fs j) M off k cl v) (hi : i ≤ 436) (eo : 7 + UInt64.ofNat (8 * i) = off) (hk : k.toNat % 2 = 0) :
    Gvc (S.Y.env j κ) ((S.at e).Wm c va'.toNat) ((S.at e).gp j) (S.Y.fs j) M' off k (ρ cl) (ρ v) ∧ Lk S.e.ob X (S.Um c n) M v := by
  have T := trW hS bk hT hn C j j κ
  obtain ⟨ec, l0⟩ := cv_go hS hT bk hn R R' C j κ
  obtain ⟨-, L, vc, hL⟩ := (R.1 j j κ).gi.cvL (r := ⟨fun _ => none, fun _ => False⟩) fun _ _ h => h
  obtain ⟨c', lc⟩ := T.cell (p' := (S.at e).gp j) vc l0 ec (by omega) eo hk h.cell
  obtain ⟨d, ld⟩ := T.cdr ⟨h.cell.nn, h.cell.tag, h.val, h.cell.hp⟩ lc
  exact ⟨⟨c', d.at_, T.ne (by decide) ld h.nu⟩, ld⟩
/-- The coroutine's element of `*co-fns*`. -/
theorem el_go {w : UInt64} (hw : Wd (S.Y.env j κ) (S.Wm c n) (S.Y.fs j) M (S.el j) 8 w) : readZ M' ((S.at e).el j) 8 = ρ w ∧ Lk S.e.ob X (S.Um c n) M w := by
  obtain ⟨cl, L, h, h5, hl⟩ := R.2.fns
  obtain ⟨cl', L', h', -, -⟩ := R'.2.fns
  obtain ⟨c1, d1, v1⟩ := h j κ
  obtain ⟨c1', d1', v1'⟩ := h' j κ
  have g : Gvc (S.Y.env j κ) (S.W j) (S.gp j) (S.Y.fs j) M 3487 kf cl S.e.vf := ⟨c1, d1, fun q => absurd (q ▸ v1.tag) (by decide)⟩
  obtain ⟨g', l⟩ := gvc_go hS hT bk hn R R' C j κ g (i := 435) (by decide) rfl (by decide)
  have ecl : ρ cl = cl' := g'.cell.at_.eq.symm.trans c1'.at_.eq
  have evf : ρ S.e.vf = e.vf := by have := g'.val.eq; rw [ecl] at this; exact this.symm.trans d1'.eq
  obtain ⟨e1, e2⟩ := hS.id j
  obtain ⟨f1, f2⟩ := fix_el e1 (n := L.toNat / 256) (by have := hl j; omega) (by omega)
  have v2 : Vc (S.Y.env j κ) (S.Wm c n) S.e.ob (S.Y.fs j) M S.e.vf L := { v1 with hdr := v1.hdr.wk fun y a b => wm_w hS bk hn b a }
  have hw' : Wd (S.Y.env j κ) (S.Wm c n) (S.Y.fs j) M (S.e.vf + (shlW (S.id j) 2 + 7)) 8 w := by rw [← UInt64.add_assoc]; exact hw
  obtain ⟨a, b⟩ := (trU hT C j j κ).el v2 l f1 f2 hw'
  refine ⟨?_, b⟩
  have := a.eq
  rw [evf, ← UInt64.add_assoc] at this
  exact this
end

/-- A symbol in the cache. -/
theorem _root_.Mvmproof.Co.Tr.hit {X : List UInt64} {Ch W0 W1 : UInt64 → Prop} {M M' : Nat → UInt8} {ρ : UInt64 → UInt64} {E : Env} {W W' : UInt64 → Prop} {G : Gc} {o o' : Obj} {fs : UInt64} (T : Tr X Ch W0 W1 M M' ρ E W W' G o o' fs) {v w r : UInt64}
    (h : Symb.Hit E W o fs M v w r) (lv : Lk o X W0 M v) (lw : Lk o X W0 M w) : Symb.Hit E W' o' fs M' (ρ v) (ρ w) (ρ r) ∧ Lk o X W0 M r := by
  obtain ⟨sy, hd, hs, L, b, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8⟩ := h
  have vw : Vc E W o fs M w hd := ⟨sy.2, a1, .inr (.inl a2), b6⟩
  have vv : Vc E W o fs M v L := ⟨a6.2.1, a7, .inl a8, b7⟩
  have vw' := T.vc vw lw
  have vv' := T.vc vv lv
  obtain ⟨h1, -⟩ := T.el (i := 0) vw lw a3 rfl a4
  rw [T.C.low (even_low a5)] at h1
  obtain ⟨f1, f2⟩ := hash_ix hs a5 a9
  obtain ⟨c1, lb⟩ := T.el vv lv f1 f2 (by rw [← UInt64.add_assoc]; exact b1)
  rw [← UInt64.add_assoc] at c1
  obtain ⟨d1, -⟩ := T.car ⟨b2, b3, b4, b8⟩ lb
  obtain ⟨d2, lr⟩ := T.cdr ⟨b2, b3, b5, b8⟩ lb
  have ow := T.nno ⟨vw'.tag, vw'.hp⟩
  have ov := T.nno ⟨vv'.tag, vv'.hp⟩
  exact ⟨⟨⟨ow.1, vw'.tag⟩, hd, hs, L, ρ b, vw'.hdr, a2, a3, h1, a5, ⟨ov.1, vv'.tag, ov.2.1⟩, vv'.hdr, a8, a9, c1, d1.nn, d1.tag, d1.at_, d2.at_, vw'.hp, vv'.hp, d1.hp⟩, lr⟩

/-! ## Since then nothing has switched -/
/-- A time in a coroutine's run: the epoch, memory, where the free part of the heap starts, and the coroutine's first value. -/
structure Bas where
  e : Ep
  m : Nat → UInt8
  n : Nat
  v : UInt64

/-- **A time after `b`**: the coroutine runs, it is the first time since it was entered in the state `s`, and what it knew of objects at `b`, its first value and the words `X` at hand, it knows. -/
structure Got (S : Sys ι) (j : ι) (c : Bc) (κ : Nat → Ans) (s : Stt) (b : Bas) (X : List UInt64) (e : Ep) (ρ : UInt64 → UInt64) (M : Nat → UInt8) (w : List Ev) (va vl : UInt64) : Prop where
  cur : Cur (S.at e) j c κ s [] M w va vl
  cor : Cor S.G.hb b.e.ob e.ob (b.v :: X) S.Ch ((S.at b.e).Um c b.n) ((S.at e).Um c va.toNat) b.m M ρ
  /-- who runs and who waits is what the switch to it left -/
  sw : ∀ a, SwW0 S a → readZ M a 8 = readZ (Co.wrs (begW S.G S.c2 (S.id j)) s.mem) a 8
  val : readZ M (e.c2 + 7) 8 = nilWord

variable {j : ι} {c : Bc} {κ : Nat → Ans} {s : Stt} {b : Bas} {X X' : List UInt64} {e e' : Ep} {ρ ρ' : UInt64 → UInt64} {M M' : Nat → UInt8} {w w' : List Ev} {va vl va' vl' : UInt64}

theorem Got.nil (h : Got S j c κ s b X e ρ M w va vl) : ρ nilWord = nilWord :=
  h.cor.nil
/-- A stretch later. -/
theorem Got.stp (h : Got S j c κ s b X e ρ M w va vl) (p : Stp (S.at e) j c κ s [] e' ρ' ((b.v :: X).map ρ) M w va vl M' w' va' vl') : Got S j c κ s b X e' (fun x => ρ' (ρ x)) M' w' va' vl' where
  cur := p.cur
  cor := h.cor.trans p.cor
  sw a ha := (p.sw a ha).trans (h.sw a ha)
  val := by rw [p.val]; show ρ' (readZ M (e.c2 + 7) 8) = _; rw [h.val]; exact p.nil
/-- More words, which could be reached. -/
theorem Got.sub (h : Got S j c κ s b X e ρ M w va vl) (hX : ∀ x ∈ X', Lk b.e.ob (b.v :: X) ((S.at b.e).Um c b.n) b.m x) : Got S j c κ s b X' e ρ M w va vl :=
  ⟨h.cur, h.cor.sub fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .kn (by simp)
    · exact hX x hx, h.sw, h.val⟩
/-- The calling convention's words written. -/
theorem Got.cc (h : Got S j c κ s b X e ρ M w va vl) (bk : BcOk S j c) (hM : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → M' y.toNat = M y.toNat) : Got S j c κ s b X e ρ M' w va vl := by
  have hT := h.cur.ok
  have bT := bk.at e
  exact h.stp (h.cur.wr (X := (b.v :: X).map ρ) (M' := M') bT (fun y h1 _ => hM y h1) (stk_off h.cur.st h.cur.bs.bs (Nat.le_of_lt bound_n) fun y hy => hM y ((hT.O ((bT.hp hT).zh.V y (.inl hy))).2 j)))
/-- From one time to a later, from that to a third. -/
theorem Got.trans {b' : Bas} (h : Got S j c κ s b X e ρ M w va vl) (hb : b'.e = e ∧ b'.m = M ∧ b'.n = va.toNat ∧ b'.v = ρ b.v) (h' : Got S j c κ s b' (X.map ρ) e' ρ' M' w' va' vl') : Got S j c κ s b X e' (fun x => ρ' (ρ x)) M' w' va' vl' := by
  obtain ⟨e0, m0, n0, v0⟩ := b'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
  exact { h' with cor := h.cor.trans h'.cor }
/-- The words of objects, at a time and later. -/
theorem Got.tr (h : Got S j c κ s b X e ρ M w va vl) : Tr (b.v :: X) S.Ch ((S.at b.e).Um c b.n) ((S.at e).Um c va.toNat) b.m M ρ (S.Y.env j κ) ((S.at b.e).Wm c b.n) ((S.at e).Wm c va.toNat) S.G b.e.ob e.ob (S.Y.fs j) :=
  trU (S := S.at b.e) h.cur.ok h.cor j j κ
/-- No time has passed. -/
theorem Got.refl (h : Cur (S.at e) j c κ s [] M w va vl) (bk : BcOk S j c) (sw : ∀ a, SwW0 S a → readZ M a 8 = readZ (Co.wrs (begW S.G S.c2 (S.id j)) s.mem) a 8) (val : readZ M (e.c2 + 7) 8 = nilWord) (v : UInt64) :
    Got S j c κ s ⟨e, M, va.toNat, v⟩ X e _root_.id M w va vl :=
  ⟨h, .of_eq (fun _ _ h => h) (fun _ h => h) (fun _ _ => rfl) (rts_um h.ok (bk.at e) h.runs.all.2.lo), sw, val⟩
end Mvmproof.Co.Entry

