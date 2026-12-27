import Mvmproof.Proofs.CoPast

/-!
# A stretch of a running coroutine's code

`Cur`: what a running coroutine keeps, in one.  `Stp`: from one place to a later one the code has written the calling convention's words, the binding stack and new objects, and the collector may have run:
what is kept is kept, and what was known of objects (`Cor`) is known at their new places.  Stretches go together (`Stp.trans`).
-/
namespace Mvmproof.Co.Entry
variable [Gca]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Catch

variable {ι : Type} [DecidableEq ι]

/-- `j` runs, `l` its log at the last entry: what it keeps, its binding stack with the 56 bindings, its log. -/
structure Cur (S : Sys ι) (j : ι) (c : Bc) (κ : Nat → Ans) (s : Stt) (l : List Ev) (M : Nat → UInt8) (w : List Ev) (va vl : UInt64) : Prop where
  ok : S.Ok
  runs : S.Runs1 j (memAt κ s l) M va vl
  bs : Bs S j c κ M
  st : Bind.Stk keys c M bound
  sw : SwOk S.Y S.P j κ s w
  le : LastE w l
  en : Entered S.P j κ s l

/-- What is not known of memory, when the free part of the heap starts at `n`. -/
def _root_.Mvmproof.Co.Sys.Um (S : Sys ι) (c : Bc) (n : Nat) (y : UInt64) : Prop := ¬ S.Y.O y ∨ S.Wm c n y

/-- **A stretch**, `X` words known at its beginning. -/
structure Stp (S : Sys ι) (j : ι) (c : Bc) (κ : Nat → Ans) (s : Stt) (l : List Ev) (e : Ep) (ρ : UInt64 → UInt64) (X : List UInt64) (M : Nat → UInt8) (w : List Ev) (va vl : UInt64) (M' : Nat → UInt8) (w' : List Ev) (va' vl' : UInt64) :
    Prop where
  cur : Cur (S.at e) j c κ s l M' w' va' vl'
  cor : Cor S.G.hb X S.Ch (S.Um c va.toNat) ((S.at e).Um c va'.toNat) M M' ρ
  sw : ∀ a, SwW0 S a → readZ M' a 8 = readZ M a 8
  val : readZ M' (e.c2 + 7) 8 = ρ (readZ M (S.c2 + 7) 8)
  nil : ρ nilWord = nilWord
  past : ∀ main, QgcOk S j c → Past S main j c bound κ s M w va vl nilWord → Past (S.at e) main j c bound κ s M' w' va' vl' nilWord

variable {S : Sys ι} {j : ι} {c : Bc} {κ : Nat → Ans} {s : Stt} {l : List Ev} {e e' : Ep} {ρ ρ' : UInt64 → UInt64} {X : List UInt64} {M M' M'' : Nat → UInt8} {w w' w'' : List Ev} {va vl va' vl' va'' vl'' : UInt64}

theorem Stp.low (h : Stp S j c κ s l e ρ X M w va vl M' w' va' vl') {x : UInt64} (hx : x &&& 7 ≠ 1) : ρ x = x := h.cor.low hx

theorem QgcOk.at (h : QgcOk S j c) (e : Ep) : QgcOk (S.at e) j c := h

theorem Stp.trans (h : Stp S j c κ s l e ρ X M w va vl M' w' va' vl') (h' : Stp (S.at e) j c κ s l e' ρ' (X.map ρ) M' w' va' vl' M'' w'' va'' vl'') :
    Stp S j c κ s l e' (fun x => ρ' (ρ x)) X M w va vl M'' w'' va'' vl'' where
  cur := h'.cur
  cor := h.cor.trans h'.cor
  sw a ha := (h'.sw a ha).trans (h.sw a ha)
  val := h'.val.trans (congrArg ρ' h.val)
  nil := by show ρ' (ρ nilWord) = _; rw [h.nil, h'.nil]
  past main q p := h'.past main q (h.past main q p)

/-- Fewer words. -/
theorem _root_.Mvmproof.Co.Cor.sub {H Ch W0 W1 : UInt64 → Prop} {X X' : List UInt64} {M0 M1 : Nat → UInt8} {ρ : UInt64 → UInt64} (h : Cor H X Ch W0 W1 M0 M1 ρ) (hX : ∀ w ∈ X', Lk H X W0 M0 w) : Cor H X' Ch W0 W1 M0 M1 ρ := by
  have k : ∀ {w}, Lk H X' W0 M0 w → Lk H X W0 M0 w := fun l => by
    induction l with
    | root h => exact .root h
    | kn h => exact hX _ h
    | car _ p o ih => exact .car ih p o
    | cdr _ p o ih => exact .cdr ih p o
    | el _ p b o hi o' ih => exact .el ih p b o hi o'
  exact ⟨h.fix, fun l => h.tg (k l), fun l => h.pc (k l), fun l => h.po (k l), h.root, fun l => h.car (k l), fun l => h.cdr (k l), fun l => h.hd (k l), fun l => h.el (k l), h.rest⟩

/-- In terms of what the code reads. -/
theorem trU (hS : S.Ok) {n n' : Nat} (C : Cor S.G.hb X S.Ch (S.Um c n) ((S.at e).Um c n') M M' ρ) (i k : ι) (κ : Nat → Ans) :
    Tr X S.Ch (S.Um c n) ((S.at e).Um c n') M M' ρ (S.Y.env i κ) (S.Wm c n) ((S.at e).Wm c n') S.G (S.Y.fs k) :=
  trO i C (fun y q => .inl (.inl ⟨k, q⟩)) hS.nb
theorem Stp.tr (h : Stp S j c κ s l e ρ X M w va vl M' w' va' vl') (hS : S.Ok) (i k : ι) (κ : Nat → Ans) :
    Tr X S.Ch (S.Um c va.toNat) ((S.at e).Um c va'.toNat) M M' ρ (S.Y.env i κ) (S.Wm c va.toNat) ((S.at e).Wm c va'.toNat) S.G (S.Y.fs k) := trU hS h.cor i k κ

/-- The roots are none of the bytes that change. -/
theorem rts_um (hS : S.Ok) (bk : BcOk S c) {n : Nat} (hn : S.h0 ≤ n) : ∀ b ∈ Rts, Off (S.Um c n) b := fun b hb i hi q => by
  obtain ⟨b1, b2, b3, b4⟩ := hS.rt b (List.mem_append_left _ hb) i hi
  rcases q with q | (⟨k, q⟩ | q | q) | q | ⟨a, q, i', hi', e⟩
  · exact q b1
  · exact b2 k q
  · exact b4 (hS.new ⟨Nat.le_trans hn q.1, q.2⟩)
  · exact b3 (hS.bb q).1
  · exact b3 (bk.V _ q)
  · rcases q with rfl | rfl | q
    · exact b3 (e ▸ SwW0.v hS (.inl rfl) i' hi')
    · exact b4 (e ▸ (hS.old (Sys.Vo.c2 hi')).1)
    · exact b3 (e ▸ SwW0.v hS (.inr q) i' hi')

/-- A new object's bytes, once the free part starts above them. -/
theorem um_new (hS : S.Ok) (bk : BcOk S c) {n m : Nat} (hn : S.h0 ≤ n) (hm : m ≤ S.h1) {y : UInt64} (h1 : n ≤ y.toNat) (h2 : y.toNat < m) : S.Hb y ∧ ¬ S.Um c m y := by
  have hp : S.Hp y := ⟨by omega, by omega⟩
  have b := hS.hb (hS.new hp)
  refine ⟨hS.new hp, fun q => ?_⟩
  rcases q with q | (⟨k, q⟩ | q | q) | q | ⟨a, q, i', hi', e⟩
  · exact q b.1
  · exact b.2.1 k q
  · omega
  · exact (hS.bb q).2.2.1 (hS.new hp)
  · exact b.2.2.1 (bk.V _ q)
  · exact (bk.hp hS).zh.off a q i' hi' (.inr (e ▸ hp))
theorem Wm.up {n m : Nat} (h : n ≤ m) {y : UInt64} (q : S.Wm c m y) : S.Wm c n y := q.imp_left fun q => q.imp_right fun q => q.imp_left fun q => ⟨by omega, q.2⟩
theorem Um.up {n m : Nat} (h : n ≤ m) {y : UInt64} (q : S.Um c m y) : S.Um c n y := q.imp_right (Wm.up h)

theorem swU {a : UInt64} (h : SwW0 S a) : SwW S a := h.elim .inl fun h => .inr (.inr h)

/-- **New objects** in `n` bytes from `va` on and their marks, the calling convention's words, the binding stack. -/
theorem Cur.wrM (h : Cur S j c κ s l M w va vl) (bk : BcOk S c) {n : UInt64} (hn : n = 0 ∨ va.toNat < vl.toNat ∧ n.toNat ≤ 4096 ∧ n.toNat % 16 = 0)
    (mk : S.gc = true → (∀ b ∈ cfgWords, Mvmproof.read64 M' b = Mvmproof.read64 M b) → Gcp.Mks S.G.bm M' (va + n).toNat S.h1)
    (hM : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zb keys c y → ¬ (va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + n.toNat) → ¬ S.Bb y → M' y.toNat = M y.toNat) (st : Bind.Stk keys c M' bound) :
    Stp S j c κ s l S.e _root_.id X M w va vl M' w (va + n) vl := by
  have hS := h.ok
  have hp := bk.hp hS
  have lo := h.runs.all.2.lo; have hi := h.runs.all.2.hi
  have en : (va + n).toNat = va.toNat + n.toNat ∧ ∀ y, va.toNat ≤ y → y < va.toNat + n.toNat → y < S.h1 := by
    rcases hn with rfl | hn
    · rw [UInt64.add_zero]
      exact ⟨rfl, fun y h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
    · obtain ⟨-, f, s', hf, hs, r1, r2, r3⟩ := (h.runs.all.1 j j κ).reg
      have rr := h.runs.all.2.reg
      rw [hf.eq, hs.eq] at rr
      exact ⟨nt_add (by omega), fun y h1 h2 => by omega⟩
  have zb := hp.zh.b hS
  have hM' : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ (Zh c S.h0 S.h1 y ∨ S.Bb y) → M' y.toNat = M y.toNat := fun y h1 h2 => hM y h1 (fun q => h2 (.inl (.inl q))) (fun q => h2 (.inl (.inr ⟨by omega, en.2 _ q.1 q.2⟩))) fun q => h2 (.inr q)
  have R' : ∀ l, S.Runs1 j (memAt κ s l) M va vl → S.Runs1 j (memAt κ s l) M' (va + n) vl := fun l R => by
    have R1 : S.Runs1 j (memAt κ s l) M (va + n) vl := by
      rcases hn with rfl | hn
      · rw [UInt64.add_zero]; exact R
      · exact R.up hn.1 ⟨hn.2.1, hn.2.2⟩
    exact R1.areaM hS zb mk hM'
  have rd : ∀ a, SwW S a → readZ M' a 8 = readZ M a 8 := fun a ha => zb.rd hS hM' ha
  exact
    { cur := ⟨hS, R' _ h.runs, h.bs.keep fun y h h' => hM' y h fun q => h' (hS.VW (zb.V y q)), st, h.sw, h.le, h.en⟩
      cor := by
        refine .of_eq (fun y q => Um.up (by omega) q) (fun y q => hM y (fun h => q (.inr (.inl (.inl ⟨j, h⟩)))) (fun h => q (.inr (.inr (.inl h)))) (fun h => q (.inr (.inl (.inr (.inl ⟨h.1, en.2 _ h.1 h.2⟩))))) fun h => q (.inr (.inl (.inr (.inr h))))) (rts_um hS bk lo)
      sw := fun a ha => rd a (swU ha)
      val := rd _ (.inr (.inl rfl))
      nil := rfl
      past := fun main _ p => p.memM hS hp.zh R' (by omega) (fun y h1 h2 => en.2 _ h1 (by rw [← en.1]; exact h2)) (fun y h1 h2 h3 h4 => hM y h1 h2 (by rw [← en.1]; exact h3) h4) st }
/-- The calling convention's words and the binding stack. -/
theorem Cur.wr (h : Cur S j c κ s l M w va vl) (bk : BcOk S c) (hM : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zb keys c y → M' y.toNat = M y.toNat) (st : Bind.Stk keys c M' bound) :
    Stp S j c κ s l S.e _root_.id X M w va vl M' w va vl := by
  have := h.wrM (X := X) (M' := M') bk (n := 0) (.inl rfl) (fun g cg => by
    rw [UInt64.add_zero]
    exact (h.runs.all.2.mks g).sameU h.ok.bm.1.ok cg fun y hy => hM y ((h.ok.bb hy).2.2.2.2 j) fun q => bk.nb y q hy) (fun y h1 h2 _ _ => hM y h1 h2) st
  rwa [UInt64.add_zero] at this

section
variable {n : Nat} {K : Nat → Bool} {A A1 : Act}

/-- **A passed check.** -/
theorem Cur.ckd (h : Cur S j c κ s l A.s.mem A.w (A.s.reg 17) (A.s.reg 18)) (bk : BcOk S c) (md : (S.gp j).md = 2) (sb : A.sb = S.sb j) (ck : Ckd S κ n K A e ρ A1) (hT : (S.at e).Ok) (hX : ∀ w ∈ X, Kn n K A w) :
    Stp S j c κ s l e ρ X A.s.mem A.w (A.s.reg 17) (A.s.reg 18) A1.s.mem A1.w (A1.s.reg 17) (A1.s.reg 18) := by
  have hS := h.ok
  obtain ⟨g1, g2⟩ := ck.log sb h.runs h.sw h.le h.en
  refine ⟨⟨hT, ck.runs hS h.runs, ck.bs hS h.runs.all bk md h.bs, ck.stk hS bk h.bs h.st, g1, g2, h.en⟩, ck.corm hS h.runs.all j bk hX, ?_, ?_, ck.nil hS, fun main hq p => ck.past hS bk md hq sb p⟩
  · rcases ck with ⟨rfl, rfl, rfl⟩ | ⟨h1, rfl, rfl, m, -, rfl⟩
    · exact fun _ _ => rfl
    · exact fun a ha => m.sw hS (ha.v2 hS)
  · rcases ck with ⟨rfl, rfl, rfl⟩ | ⟨h1, rfl, rfl, m, -, rfl⟩
    · rfl
    · exact (m.slot _ _ (h.runs.all.c2S (r := gcR n K A) j _)).2

/-- **A heap check in a running coroutine.** -/
theorem Cur.check {P : Prog} {F : Fn} {f pc z sz : Nat} {o : Op} (h : Cur S j c κ s l A.s.mem A.w (A.s.reg 17) (A.s.reg 18)) (bk : BcOk S c) (md : (S.gp j).md = 2) (al : (S.Y.lo j + z) % 8 = 0) (sb : A.sb = S.sb j)
    (hF : P.fn f = some F) (hz : Fits F.n A.stack.length z) (i0 : F.body[pc]? = some (.op o)) (ho : szO o = some sz) (ok : o.ok) (hu : ∀ v ∈ uses o, K v = false) :
    Quit S P j z κ s f pc A K ∨ ∃ e ρ A1, Ckd S κ F.n K A e ρ A1 ∧ (A1.s.reg 17).toNat + sz < (A1.s.reg 18).toNat ∧
      (∀ X, (∀ w ∈ X, Kn F.n K A w) → Stp S j c κ s l e ρ X A.s.mem A.w (A.s.reg 17) (A.s.reg 18) A1.s.mem A1.w (A1.s.reg 17) (A1.s.reg 18)) ∧
      ∀ R, Runs (S.Y.env j κ) P S.gc f (pc + 1) z A1 (kAfter o K) R → Runs (S.Y.env j κ) P S.gc f pc z A K (R.mv ρ) := by
  rcases gc_alt (P := P) h.ok al sb hF hz i0 ho ok hu h.runs h.sw h.le h.en with q | ⟨e, ρ, A1, hT, ck, lt, r⟩
  · exact .inl q
  · exact .inr ⟨e, ρ, A1, ck, lt, fun X hX => h.ckd bk md sb ck hT hX, r⟩
end
end Mvmproof.Co.Entry
