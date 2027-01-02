import Mvmproof.Proofs.CoEpoch

/-!
# A coroutine over a collection

`Sys.Runs1.gc`, `Past.gc`: what a running coroutine keeps, its binding stack, its log and what the others want of memory, holds again after a collection it asked for.
`gc_alt`: a heap check finds room, or the collector runs and there is room, or the run ends for want of it.
-/
namespace Mvmproof.Co.Entry
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Catch

variable {ι : Type} [DecidableEq ι] {S : Sys ι} {M M0 : Nat → UInt8} {va vl : UInt64} {r : Roots} {a : Ans} {h1 : Nat} {dm : Gcp.Dm} {j main : ι}

/-- The words of the computations themselves are not the collector's to write. -/
theorem _root_.Mvmproof.Co.Moved.sw {n : Nat} (m : Moved S.Y S.Hb S.Mk S.Ch r M a h1) (hS : S.Ok) {b : UInt64} (h : ∀ i : Nat, i < n → S.V0 (b + i.toUInt64) ∧ ¬ S.Ch (b + i.toUInt64)) : readZ (a.oput M) b n = readZ M b n :=
  readZ_congr fun i hi => by
    obtain ⟨v, c⟩ := h i hi
    exact m.rest _ (hS.O0 v).1 (hS.O0 v).2 (fun q => (hS.hb q).2.2.1 v) c

/-- **What a running coroutine keeps.** -/
theorem _root_.Mvmproof.Co.Sys.Runs1.gc (hS : S.Ok) (m : Moved S.Y S.Hb S.Mk S.Ch r M a h1) (mk : S.gc = true → S.Cg dm (a.oput M) ∧ Gcp.Mks S.G.bm dm (a.oput M) (a.reg 12).toNat h1) (R : S.Runs1 j M0 M va vl) : (S.at (S.egc M a h1 dm)).Runs1 j M0 (a.oput M) (a.reg 12) (a.reg 14) := by
  have rd : ∀ {b : UInt64}, SwW0 S b → readZ (a.oput M) b 8 = readZ M b 8 := fun h => m.sw hS (h.v2 hS)
  refine ⟨R.all.gc hS j m mk, ⟨(rd (.inl (.inl rfl))).trans R.cur.1, (rd (.inl (.inr (.inl rfl)))).trans R.cur.2.1, R.cur.2.2.keep hS fun hx ht => rd (.inl (.inr (.inr ⟨_, hx, ht⟩)))⟩, fun k hk => ⟨fun hl => ?_, fun o ho => ?_, (hS.par_eq fun ht => rd (.inr ⟨k, .inr (.inr (.inl ht))⟩)).trans (R.oth k hk).2.2⟩, fun k hk => hS.bdk (R.bd k hk) fun y q c => m.rest y (hS.bz q).1 c (hS.bz q).2.2.1 (hS.bz q).2.2.2⟩
  · refine (R.oth k hk).1 ?_
    have e := rd (.inr ⟨k, .inl rfl⟩)
    unfold Sys.live at hl ⊢; rw [← e]; exact hl
  · refine Eq.trans ?_ ((R.oth k hk).2.1 o ho)
    rw [← readZ_8, ← readZ_8]; exact rd (.inr ⟨k, .inr (.inr (.inr ⟨o, ho, rfl⟩))⟩)

theorem _root_.Mvmproof.Co.Moved.live (m : Moved S.Y S.Hb S.Mk S.Ch r M a h1) (hS : S.Ok) {k : ι} (h : S.live M k) : S.live (a.oput M) k := by
  unfold Sys.live at h ⊢; rw [m.sw hS (SwW0.v2 hS (.inr ⟨k, .inl rfl⟩))]; exact h
theorem Resumed.gc (m : Moved S.Y S.Hb S.Mk S.Ch r M a h1) (hS : S.Ok) {k : ι} (h : Resumed S j k M) : Resumed S j k (a.oput M) := by
  obtain ⟨p, q, t⟩ := h
  exact ⟨p, (m.sw hS (SwW0.v2 hS (.inr ⟨j, .inr (.inl rfl)⟩))).trans q, t.imp (m.live hS) fun t => (m.sw hS (SwW0.v2 hS (.inr ⟨k, .inl rfl⟩))).trans t⟩

section
variable {c : Bc} {ks : List UInt64} {κ : Nat → Ans} {s : Stt} {w : List Ev}

/-- The binding stack. -/
theorem stk_gc (hS : S.Ok) (m : Moved S.Y S.Hb S.Mk S.Ch r M a h1) (bk : BcOk S j c) (b : Bs S j c κ M) (h : Bind.Stk keys c M ks) (hl : ks.length ≤ 100) : Bind.Stk keys c (a.oput M) ks := by
  have h' := b.bs
  have k : ∀ {b : UInt64} {n : Nat}, (∀ i : Nat, i < n → Zs c (b + i.toUInt64)) → readZ (a.oput M) b n = readZ M b n := fun hw => m.sw hS fun i hi => bk.nc _ (hw i hi)
  have x2 := h'.ex2; have f2 := h'.f2; have cw1 := h'.cw1
  have e1 : (c.f0 + 268438608).toNat = c.f0.toNat + 268438608 := nt_add (by show _ + 268438608 < _; omega)
  have e2 : (c.f0 + 268438616).toNat = c.f0.toNat + 268438616 := nt_add (by show _ + 268438616 < _; omega)
  refine ⟨(k fun i hi => .inl (rg (n := 8) (by omega) (by omega) (by omega) (by decide) i hi)).trans h.nx, (k fun i hi => .inl (rg (n := 8) (by omega) (by omega) (by omega) (by decide) i hi)).trans h.dp, h.ents.keep fun i hi => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have e : (UInt64.ofNat (c.ex.toNat / 2 + 16 * i)).toNat = c.ex.toNat / 2 + 16 * i := ofN (by omega)
    exact k fun j hj => .inr (.inl ⟨i, by omega, rg (n := 8) (by omega) (by omega) (by omega) (by decide) j hj⟩)
  · refine (k fun i hi => ?_).trans (h.cnt x hx)
    obtain rfl : i = 0 := by omega
    exact .inr (.inr (.inl ⟨x, hx, UInt64.add_zero _⟩))
  · obtain ⟨q1, q2, -⟩ := h'.sl_ x
    obtain ⟨t1, t2⟩ := h'.nk_ x
    have cw2 := h'.cw2
    rw [k fun i hi => .inr (.inr (.inr (.inl (rg (n := 2) (by omega) (by omega) (by omega) (by decide) i hi)))), k fun i hi => .inr (.inr (.inr (.inr (rg (n := 8) (by omega) (by omega) (by omega) (by decide) i hi))))]
    exact h.nm x hx

theorem BcOk.at (bk : BcOk S j c) (e : Ep) : BcOk (S.at e) j c := ⟨bk.V, bk.off, bk.nc, bk.cap, bk.nb, bk.bz, bk.bd⟩
/-- Where it is. -/
theorem Bs.gc (hS : S.Ok) (m : Moved S.Y S.Hb S.Mk S.Ch r M a h1) (bk : BcOk S j c) (md : (S.gp j).md = 2) (R : S.All M va vl) (b : Bs S j c κ M) : Bs (S.at (S.egc M a h1 dm)) j c κ (a.oput M) := by
  have T := hS.gcTr (dm := dm) R j m S.h0 (X := []) (fun _ h => nomatch h) j j κ
  have st := hS.st j
  have f1 := st.win md 268438624 (by simp)
  have f2 : Fix S.Hb S.Ch 268438880 1 := fun i hi => st.low (268438880, 8) (by simp [lowW]) i (by omega)
  have fs := b.bs.fs_
  have w : ∀ y, Zb keys c y → (S.at (S.egc M a h1 dm)).W j y := fun y hy => (hS.gcOk (dm := dm) R j m).VW (.inl (bk.V y hy))
  exact ⟨{ b.bs with exw := T.st (n := 8) b.bs.exw (by rw [← fs]; exact f1), cap := T.st (n := 8) b.bs.cap bk.cap,
                        w1 := fun y hy => w _ (.inl hy), w2 := fun y hy => w _ (.inr (.inl hy)), w3 := fun k hk => w _ (.inr (.inr (.inl ⟨k, hk, rfl⟩))), w4 := fun y hy => w _ (.inr (.inr (.inr hy))) }, T.st (n := 1) b.lg f2⟩

/-- **What the program wants of memory when another is entered**, `NIL` the value in flight, is not touched by a collection. -/
def QgcOk (S : Sys ι) (j : ι) (c : Bc) : Prop := ∀ e, (S.at e).Ok → ∀ r M a h1 dm va vl, (S.at e).All M va vl → Moved S.Y S.Hb S.Mk S.Ch r M a h1 → (S.at e).EndQ j c nilWord M va →
  (S.at ((S.at e).egc M a h1 dm)).EndQ j c nilWord (a.oput M) (a.reg 12)

/-- **On the way of an error, after a collection.** -/
theorem Past.gc {M' : Nat → UInt8} {b : Bases} (hS : S.Ok) (bk : BcOk S j c) (md : (S.gp j).md = 2) (hl : ks.length ≤ 100) (hq : QgcOk S j c) (lv : ∀ l, LastE w l → Entered S.P j κ s l → Leaves S.Y S.P j (memAt κ s l) (.gc r M' b))
    (m : Moved S.Y S.Hb S.Mk S.Ch r M a h1) (mk : S.gc = true → S.Cg dm (a.oput M) ∧ Gcp.Mks S.G.bm dm (a.oput M) (a.reg 12).toNat h1) (h : Past S main j c ks κ s M w va vl nilWord) :
    Past (S.at (S.egc M a h1 dm)) main j c ks κ s (a.oput M) (.gc r M' b :: w) (a.reg 12) (a.reg 14) nilWord := by
  obtain ⟨k, l, R, ok, le, en, rs, li, Q⟩ := h.ex
  exact ⟨h.bs.gc hS m bk md R.all, stk_gc hS m bk h.bs h.st hl, k, l, R.gc hS m mk, ok.away le en (lv l le en), le.other (fun h => h), en, Resumed.gc m hS rs, m.live hS li, hq S.e hS _ _ _ _ _ _ _ R.all m Q⟩
end

/-! ## A heap check -/

/-- **What a passed check leaves**, `K` the registers not known at it: the epoch `e` it is, what became of a word `ρ` and the activation `A1`: nothing happened, or a collection. -/
def Ckd (S : Sys ι) (κ : Nat → Ans) (n : Nat) (K : Nat → Bool) (A : Act) (e : Ep) (ρ : UInt64 → UInt64) (A1 : Act) : Prop :=
  (e = S.e ∧ ρ = _root_.id ∧ A1 = { A with s := A.s.clobber }) ∨
  ∃ h1 dm, e = S.egc A.s.mem (κ A.w.length) h1 dm ∧ ρ = (κ A.w.length).mv ∧ Moved S.Y S.Hb S.Mk S.Ch (gcR n K A) A.s.mem (κ A.w.length) h1 ∧ (S.gc = true → S.Cg dm ((κ A.w.length).oput A.s.mem) ∧ Gcp.Mks S.G.bm dm ((κ A.w.length).oput A.s.mem) ((κ A.w.length).reg 12).toNat h1) ∧ A1 = { A.swept n K (κ A.w.length) with s := (A.swept n K (κ A.w.length)).s.clobber }

/-- The allocation pointer, its limit and NIL are known at the check. -/
def Vk (K : Nat → Bool) (A : Act) : Prop := K 17 = false ∧ K 18 = false ∧ K 19 = false ∧ A.s.reg 19 = nilWord

theorem Vk.chk (h : Vk K A) (hS : S.Ok) (R : S.Runs1 j M0 A.s.mem (A.s.reg 17) (A.s.reg 18)) (bd : S.Bd j A.s.mem) : S.Chk j (gcR n K A) A.s.mem := by
  have k : ∀ v, K v = false → known K A.s v = some (A.s.reg v) := fun v h => by unfold known; rw [h]; rfl
  exact ⟨S.e, _, _, hS, R.all, R.cur, fun k => if e : k = j then e ▸ bd else R.bd k e, k 17 h.1, k 18 h.2.1, (k 19 h.2.2.1).trans (congrArg some h.2.2.2)⟩

theorem slt_of {x y : UInt64} (h : x.toNat < y.toNat) (hy : y.toNat < 2 ^ 63) : slt x y = true := by
  rw [slt_toNat]; simp; omega

section
variable {n : Nat} {K : Nat → Bool} {A A1 : Act} {e : Ep} {ρ : UInt64 → UInt64} {κ : Nat → Ans}

/-- The registers and the frame after it. -/
theorem Ckd.act (h : Ckd S κ n K A e ρ A1) : (∀ v, v < 17 → A1.s.reg v = ρ (A.s.reg v)) ∧ (∀ v, 19 ≤ v → A1.s.reg v = A.s.reg v) ∧ A1.stack = A.stack.map (Option.map ρ) ∧ (∀ i, A1.slot i = (A.slot i).map ρ) ∧
    A1.up = A.up.map (Option.map ρ) ∧ A1.cenv = A.cenv.map ρ ∧ A1.sb = A.sb ∧ A1.hd = A.hd ∧ A1.hd0 = A.hd0 := by
  rcases h with ⟨-, rfl, rfl⟩ | ⟨h1, dm, -, rfl, -, -, rfl⟩
  · refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_, fun i => ?_, ?_, ?_, rfl, rfl, rfl⟩
    · rw [Option.map_id, List.map_id]
    · rw [Option.map_id]; rfl
    · rw [Option.map_id, List.map_id]
    · rw [Option.map_id]; rfl
  · refine ⟨fun v hv => ?_, fun v hv => ?_, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
    · show (if v = 17 then _ else if v = 18 then _ else if 17 ≤ v then _ else _) = _
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · show (if v = 17 then _ else if v = 18 then _ else if 17 ≤ v then _ else _) = _
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
/-- With no collection the pointer and its limit are what they were. -/
theorem Ckd.regs (h : Ckd S κ n K A e ρ A1) : (e = S.e ∧ A1.s.reg 17 = A.s.reg 17 ∧ A1.s.reg 18 = A.s.reg 18 ∧ A1.s.mem = A.s.mem ∧ A1.w = A.w) ∨
    ∃ h1 dm, e = S.egc A.s.mem (κ A.w.length) h1 dm ∧ A1.s.reg 17 = (κ A.w.length).reg 12 ∧ A1.s.reg 18 = (κ A.w.length).reg 14 ∧ A1.s.mem = (κ A.w.length).oput A.s.mem ∧ A1.w = .gc (gcR n K A) A.s.mem A.sb :: A.w := by
  rcases h with ⟨rfl, -, rfl⟩ | ⟨h1, dm, rfl, -, -, -, rfl⟩
  · exact .inl ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact .inr ⟨h1, dm, rfl, rfl, rfl, rfl, rfl⟩
theorem Ckd.nil (hS : S.Ok) (h : Ckd S κ n K A e ρ A1) : ρ nilWord = nilWord := by
  rcases h with ⟨-, rfl, -⟩ | ⟨h1, dm, -, rfl, m, -, -⟩
  · rfl
  · exact m.fix _ (fun h => (hS.hb h.2.1).2.2.2.2.1 rfl) fun h => absurd h.1 (by decide)
theorem Ckd.low (h : Ckd S κ n K A e ρ A1) {w : UInt64} (hw : w &&& 7 ≠ 1) : ρ w = w := by
  rcases h with ⟨-, rfl, -⟩ | ⟨h1, dm, -, rfl, m, -, -⟩
  · rfl
  · exact m.low hw

variable {j main : ι} {s : Stt} {l : List Ev} {M0 : Nat → UInt8}

/-- What the computation keeps. -/
theorem Ckd.runs (hS : S.Ok) (h : Ckd S κ n K A e ρ A1) (R : S.Runs1 j M0 A.s.mem (A.s.reg 17) (A.s.reg 18)) : (S.at e).Runs1 j M0 A1.s.mem (A1.s.reg 17) (A1.s.reg 18) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨h1, dm, rfl, rfl, m, mk, rfl⟩
  · exact R
  · exact R.gc hS m mk
/-- Its log. -/
theorem Ckd.log (hS : S.Ok) (h : Ckd S κ n K A e ρ A1) (vk : Vk K A) (sb : A.sb = S.sb j) (R : S.Runs1 j (memAt κ s l) A.s.mem (A.s.reg 17) (A.s.reg 18)) (bd : S.Bd j A.s.mem) (ok : SwOk S.Y S.P j κ s A.w) (le : LastE A.w l) (en : Entered S.P j κ s l) :
    SwOk S.Y S.P j κ s A1.w ∧ LastE A1.w l := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨h1, dm, rfl, rfl, m, mk, rfl⟩
  · exact ⟨ok, le⟩
  · exact ⟨ok.away le en ⟨⟨congrArg Bases.fs sb, fun k hk => (R.oth k hk).2.2⟩, vk.chk hS R bd, sb⟩, le.other fun h => h⟩
theorem Ckd.past {c : Bc} (hS : S.Ok) (h : Ckd S κ n K A e ρ A1) (vk : Vk K A) (bk : BcOk S j c) (md : (S.gp j).md = 2) (hq : QgcOk S j c) (sb : A.sb = S.sb j) (p : Past S main j c bound κ s A.s.mem A.w (A.s.reg 17) (A.s.reg 18) nilWord) :
    Past (S.at e) main j c bound κ s A1.s.mem A1.w (A1.s.reg 17) (A1.s.reg 18) nilWord := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨h1, dm, rfl, rfl, m, mk, rfl⟩
  · exact p
  · refine Past.gc hS bk md (Nat.le_of_lt bound_n) hq (fun l le en => ?_) m mk p
    obtain ⟨k, l', R, ok, le', en', -⟩ := p.ex
    have := le.uniq le' en en'
    subst this
    exact ⟨⟨congrArg Bases.fs sb, fun k hk => (R.oth k hk).2.2⟩, vk.chk hS R (bk.bd.of p.bs p.st (Nat.le_of_lt bound_n)), sb⟩

theorem _root_.Mvmproof.Co.Catch.FrK.ckd {kn : Nat → Bool} {m : Nat} {sg : Nat → UInt64} {va vl : UInt64} (hS : S.Ok) (f : Catch.FrK A K kn m sg va vl) (h : Ckd S κ n K A e ρ A1) :
    Catch.FrK A1 K kn m (fun i => ρ (sg i)) (A1.s.reg 17) (A1.s.reg 18) := by
  obtain ⟨-, h2, h3, h4, -⟩ := h.act
  exact ⟨by rw [h3, f.st, List.map_map]; rfl, fun i hi => by rw [h4, f.sl i hi]; rfl, ⟨f.r17.1, rfl⟩, ⟨f.r18.1, rfl⟩, ⟨f.r19.1, (h2 19 (by decide)).trans f.r19.2⟩⟩

/-- The sizes of the checks here. -/
def szO : Op → Option Nat
  | .gcCheck => some 0
  | .gcCheckN n _ => if n ≤ 32 then some n else none
  | _ => none

theorem szO_step {o : Op} {n : Nat} (h : szO o = some n) (s : Mvmproof.S) : step s o = check s (s.reg 17 + UInt64.ofNat n) ∧ n ≤ 32 := by
  cases o <;> simp only [szO, reduceCtorEq] at h
  · cases h; exact ⟨by show check s (s.reg 17) = _; rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero], by decide⟩
  · split at h
    · cases h; exact ⟨rfl, ‹_›⟩
    · cases h

/-- **A heap check**: the run ends, or there is room, after a collection perhaps. -/
theorem gc_alt {P : Prog} {F : Fn} {f pc z sz : Nat} {o : Op} (hS : S.Ok) (al : (S.Y.lo j + z) % 8 = 0) (sb : A.sb = S.sb j) (hF : P.fn f = some F) (hz : Fits F.n A.stack.length z) (i0 : F.body[pc]? = some (.op o)) (ho : szO o = some sz)
    (ok : o.ok) (hu : ∀ v ∈ uses o, K v = false) (vk : Vk K A) (R : S.Runs1 j (memAt κ s l) A.s.mem (A.s.reg 17) (A.s.reg 18)) (bd : S.Bd j A.s.mem) (sw : SwOk S.Y S.P j κ s A.w) (le : LastE A.w l) (en : Entered S.P j κ s l) :
    Quit S P j z κ s f pc A K ∨ ∃ e ρ A1, (S.at e).Ok ∧ Ckd S κ F.n K A e ρ A1 ∧ (A1.s.reg 17).toNat + sz < (A1.s.reg 18).toNat ∧
      ∀ R, Runs (S.Y.env j κ) P S.gc f (pc + 1) z A1 (kAfter o K) R → Runs (S.Y.env j κ) P S.gc f pc z A K (R.mv ρ) := by
  obtain ⟨st, s32⟩ := szO_step ho A.s
  have al' : (S.Y.env j κ).hi % 8 = 0 ∧ ((S.Y.env j κ).lo + z) % 8 = 0 := ⟨hS.al j, al⟩
  have can : ∀ x : Mvmproof.S, Can S.gc (S.Y.env j κ) K x o := fun x => by
    cases o <;> simp only [szO, reduceCtorEq] at ho
    · exact ⟨ok, hu, nofun, nofun, fun _ => nofun, fun _ => trivial⟩
    · exact ⟨ok, hu, nofun, nofun, fun _ => nofun, fun _ => trivial⟩
  have nd : ∀ t v, o.asks = some (t, v) → False := by cases o <;> first | (intro t v h; cases h; done) | (simp [szO] at ho; done)
  have os : ∀ x : Mvmproof.S, outS o x.clobber = x.clobber := fun x => by cases o <;> first | rfl | simp [szO] at ho
  have hi := R.all.2.hi
  by_cases h : slt (A.s.reg 17 + UInt64.ofNat sz) (A.s.reg 18) = true
  · -- there is room
    have rr := R.all.2.reg
    obtain ⟨-, f', s', hf, hs, r1, r2, r3⟩ := (R.all.1 j j κ).reg
    rw [hf.eq, hs.eq] at rr
    have e1 : (A.s.reg 17 + UInt64.ofNat sz).toNat = (A.s.reg 17).toNat + sz := by
      have : (UInt64.ofNat sz).toNat = sz := ofN (by omega)
      rw [nt_add (by omega), this]
    refine .inr ⟨S.e, _root_.id, _, hS, .inl ⟨rfl, rfl, rfl⟩, by have := slt_room h (by omega); rw [e1] at this; exact this, fun R hR => .still hF hz al' (.opH hF hz i0 (by cases o <;> first | rfl | simp [szO] at ho) (can _) (fun _ t v h => (nd t v h).elim) ?_ (by rw [os]; exact hR))⟩
    rw [st]; unfold check; rw [if_pos h]
  have g : step A.s o = .gc A.s.clobber := by rw [st]; unfold check; rw [if_neg h]
  by_cases q : (S.Y.env j κ).Swept z (κ A.w.length) ∧ S.Y.col j (.gc (gcR F.n K A) A.s.mem A.sb) (κ A.w.length)
  · obtain ⟨h1, m, mk⟩ := hS.col q.2
    obtain ⟨dm, mk⟩ : ∃ dm, S.gc = true → S.Cg dm ((κ A.w.length).oput A.s.mem) ∧ Gcp.Mks S.G.bm dm ((κ A.w.length).oput A.s.mem) ((κ A.w.length).reg 12).toNat h1 := by
      by_cases g : S.gc = true
      · obtain ⟨dm, c⟩ := mk ⟨_, _, _, R.all.2.cg g, (R.all.2.mks g).mks⟩; exact ⟨dm, fun _ => c⟩
      · exact ⟨S.e.d, fun g' => absurd g' g⟩
    have hi := m.hi; have rm := m.room
    have e1 : ((κ A.w.length).reg 12 + UInt64.ofNat sz).toNat = ((κ A.w.length).reg 12).toNat + sz := by
      have : (UInt64.ofNat sz).toNat = sz := ofN (by omega)
      rw [nt_add (by omega), this]
    have e2 : ((κ A.w.length).reg 12 + 32).toNat = ((κ A.w.length).reg 12).toNat + 32 := nt_add (by show _ + 32 < _; omega)
    obtain ⟨st', -⟩ := szO_step ho (A.swept F.n K (κ A.w.length)).s
    by_cases h' : ((κ A.w.length).reg 12).toNat + sz < ((κ A.w.length).reg 14).toNat
    · refine .inr ⟨_, _, _, hS.gcOk R.all j m, .inr ⟨h1, dm, rfl, rfl, m, mk, rfl⟩, h', fun R hR => .gcGo hF hz i0 ok hu g q.1 (s2 := (A.swept F.n K (κ A.w.length)).s.clobber) ?_ hR⟩
      show step (A.swept F.n K (κ A.w.length)).s o = _
      rw [st']; unfold check; exact if_pos (slt_of (by show ((κ A.w.length).reg 12 + UInt64.ofNat sz).toNat < ((κ A.w.length).reg 14).toNat; omega) (by show ((κ A.w.length).reg 14).toNat < _; omega))
    · refine .inl ⟨_, .gcEnd hF hz i0 ok hu g, trivial, sw, (fun _ _ _ e => nomatch e), fun _ _ _ _ => hS.full m ?_⟩
      refine Bool.eq_false_iff.mpr fun x => h' ?_
      have := slt_room x (by omega)
      omega
  · refine .inl ⟨_, .gcOff hF hz i0 ok hu g al' q, trivial, sw.away le en ⟨⟨congrArg Bases.fs sb, fun k hk => (R.oth k hk).2.2⟩, vk.chk hS R bd, sb⟩, fun l' E _ e => ?_, fun _ _ _ e => nomatch e⟩
    cases e; exact E.head
end

/-! ## What is known across it -/

/-- `w` is a word the program knows at a check: in a register, on the stack, in the frame or in its callers', or the environment. -/
def Kn (n : Nat) (K : Nat → Bool) (A : Act) (w : UInt64) : Prop := (∃ i, (gcR n K A).reg i = some w) ∨ (gcR n K A).stk w
section
variable {n : Nat} {K : Nat → Bool} {A A1 : Act} {w : UInt64}
theorem Kn.live {H : Obj} (h : Kn n K A w) : Live H (gcR n K A) M w := h.elim (fun ⟨_, h⟩ => .reg h) .stk
theorem Kn.reg {v : Nat} (hv : v < 9) (h : K v = false) : Kn n K A (A.s.reg v) := by
  have k : known K A.s v = some (A.s.reg v) := by unfold known; rw [h]; rfl
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 := by omega
  · exact .inl ⟨6, k⟩
  · exact .inl ⟨7, k⟩
  · exact .inl ⟨8, k⟩
  · exact .inl ⟨9, k⟩
  · exact .inl ⟨3, k⟩
  · exact .inl ⟨1, k⟩
  · exact .inl ⟨2, k⟩
  · exact .inl ⟨10, k⟩
  · exact .inl ⟨11, k⟩
theorem Kn.cenv (h : A.cenv = some w) : Kn n K A w := .inl ⟨13, h⟩
theorem ups_up (h : some w ∈ A.up) : some w ∈ A.ups n := List.mem_append_right _ h
theorem ups_slot {i : Nat} (hi : i < n) (h : A.slot i = some w) : some w ∈ A.ups n := by
  refine List.mem_append_left _ (List.mem_map.mpr ⟨A.stack.length + n - i, List.mem_range.mpr (by omega), ?_⟩)
  rw [if_neg (by omega), if_neg (by omega), show A.stack.length + n - (A.stack.length + n - i) = i by omega]; exact h
theorem ups_st {i : Nat} (h : A.stack[i]? = some (some w)) : some w ∈ A.ups n := by
  have hi : i < A.stack.length := by
    by_cases q : i < A.stack.length
    · exact q
    · rw [List.getElem?_eq_none (by omega)] at h; cases h
  refine List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩)
  rw [if_pos hi, h]; rfl
theorem Kn.up (h : some w ∈ A.up) : Kn n K A w := .inr (ups_up h)
theorem Kn.slot {i : Nat} (hi : i < n) (h : A.slot i = some w) : Kn n K A w := .inr (ups_slot hi h)
theorem Kn.st {i : Nat} (h : A.stack[i]? = some (some w)) : Kn n K A w := .inr (ups_st h)
end

/-- The bytes that change under a running coroutine's hands: the calling convention's, and the free part of the heap, from `n` on, and the collector's bitmaps. -/
def _root_.Mvmproof.Co.Sys.Wf (S : Sys ι) (n : Nat) (y : UInt64) : Prop := (∃ k, CcW (S.Y.fs k) y) ∨ (n ≤ y.toNat ∧ y.toNat < S.h1) ∨ S.Bb y
/-- With the binding stack's, and the words the computations know each other by. -/
def _root_.Mvmproof.Co.Sys.Wm (S : Sys ι) (c : Bc) (n : Nat) (y : UInt64) : Prop := S.Wf n y ∨ Zb keys c y ∨ ∃ a, SwW S a ∧ El a y

theorem trO {Y : Lay ι} {X : List UInt64} {Ch W W' : UInt64 → Prop} {M' : Nat → UInt8} {ρ : UInt64 → UInt64} {G : Gc} {o o' : Obj} {κ : Nat → Ans} (i : ι) {k : ι} (C : Cor G.hb o o' X Ch (fun y => ¬ Y.O y ∨ W y) (fun y => ¬ Y.O y ∨ W' y) M M' ρ)
    (hw : ∀ y, CcW (Y.fs k) y → W' y) (nb : ∀ k, ¬ o' k 0xDEAD1000) : Tr X Ch (fun y => ¬ Y.O y ∨ W y) (fun y => ¬ Y.O y ∨ W' y) M M' ρ (Y.env i κ) W W' G o o' (Y.fs k) where
  C := C
  i0 _ h1 _ h3 h := h.elim (fun q => q (Lay.env_O.mp h1)) h3
  i1 y h := ⟨Lay.env_O.mpr (Classical.not_not.mp fun q => h (.inl q)), fun q => h (.inr (hw y q)), fun q => h (.inr q)⟩
  nb := nb
/-- The page the code takes for something else has no object. -/
theorem _root_.Mvmproof.Co.Sys.Ok.nb (hS : S.Ok) (k : Bool) : ¬ S.e.ob k 0xDEAD1000 := fun h => (hS.hb (hS.ob h)).2.2.2.2.2 rfl

section
variable {n : Nat} {K : Nat → Bool} {A A1 : Act} {e : Ep} {ρ : UInt64 → UInt64} {κ : Nat → Ans} {X : List UInt64} {c : Bc}

/-- **The words of objects across a check**, those the coroutine has allocated too. -/
theorem Ckd.corf (hS : S.Ok) (h : Ckd S κ n K A e ρ A1) (R : S.All A.s.mem (A.s.reg 17) (A.s.reg 18)) (j : ι) (hX : ∀ w ∈ X, Kn n K A w) :
    Cor S.G.hb S.e.ob e.ob X S.Ch (fun y => ¬ S.Y.O y ∨ S.Wf (A.s.reg 17).toNat y) (fun y => ¬ S.Y.O y ∨ (S.at e).Wf (A1.s.reg 17).toNat y) A.s.mem A1.s.mem ρ := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨h1, dm, rfl, rfl, m, mk, rfl⟩
  · refine .of_eq (fun _ _ h => h) (fun _ h => h) (fun _ _ => rfl) fun b hb i hi q => ?_
    obtain ⟨b1, b2, b3, b4⟩ := hS.rt b (List.mem_append_left _ hb) i hi
    rcases q with q | ⟨k, q⟩ | q | q
    · exact q b1
    · exact b2 k q
    · exact b4 (hS.new ⟨Nat.le_trans R.2.lo q.1, q.2⟩)
    · exact b3 (hS.bb q).1
  · refine hS.gcCorG R j m (fun y h => h.imp id .inl) (fun y h => ?_) fun w hw => (hX w hw).live
    rcases h with h | ⟨k, h⟩ | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨k, h⟩)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨(hS.bb h).1, .inr (.inr (.inr h))⟩))
/-- **And of what was there when the coroutine was entered.** -/
theorem Ckd.corm (hS : S.Ok) (h : Ckd S κ n K A e ρ A1) (R : S.All A.s.mem (A.s.reg 17) (A.s.reg 18)) (j : ι) (bk : BcOk S j c) (hX : ∀ w ∈ X, Kn n K A w) :
    Cor S.G.hb S.e.ob e.ob X S.Ch (fun y => ¬ S.Y.O y ∨ S.Wm c (A.s.reg 17).toNat y) (fun y => ¬ S.Y.O y ∨ (S.at e).Wm c (A1.s.reg 17).toNat y) A.s.mem A1.s.mem ρ := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨h1, dm, rfl, rfl, m, mk, rfl⟩
  · refine .of_eq (fun _ _ h => h) (fun _ h => h) (fun _ _ => rfl) fun b hb i hi q => ?_
    obtain ⟨b1, b2, b3, b4⟩ := hS.rt b (List.mem_append_left _ hb) i hi
    rcases q with q | (⟨k, q⟩ | q | q) | q | ⟨a, q, i', hi', e⟩
    · exact q b1
    · exact b2 k q
    · exact b4 (hS.new ⟨Nat.le_trans R.2.lo q.1, q.2⟩)
    · exact b3 (hS.bb q).1
    · exact b3 (bk.V _ q)
    · rcases q with q | rfl | q
      · exact b3 (e ▸ SwW0.v hS (.inl q) i' hi')
      · exact b4 (e ▸ (hS.old (Sys.Vo.c2 hi')).1)
      · exact b3 (e ▸ SwW0.v hS (.inr q) i' hi')
  · refine hS.gcCorG R j m (fun y h => h.imp id fun h => .inl (.inl h)) (fun y h => ?_) fun w hw => (hX w hw).live
    have st : ∀ {b i}, i < 8 → y = b + Nat.toUInt64 i → SwW0 S b → S.V0 y ∧ (¬ S.Y.O y ∨ S.Wm c (A.s.reg 17).toNat y) := fun hi e h =>
      ⟨e ▸ h.v hS _ hi, .inr (.inr (.inr ⟨_, h.elim .inl fun h => .inr (.inr h), _, hi, e⟩))⟩
    rcases h with h | (⟨k, h⟩ | h | h) | h | ⟨b, h, i, hi, e⟩
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨k, h⟩)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨(hS.bb h).1, .inr (.inl (.inr (.inr h)))⟩))
    · exact .inr (.inr (.inl ⟨bk.V _ h, .inr (.inr (.inl h))⟩))
    · rcases h with h | rfl | h
      · exact .inr (.inr (.inl (st hi e (.inl h))))
      · exact .inr (.inr (.inr ⟨_, _, i, hi, e, R.c2S hS (r := gcR n K A) j _, 0, by decide, .inr (.inr (.inr ⟨_, .inr (.inl rfl), 0, by decide, rfl⟩))⟩))
      · exact .inr (.inr (.inl (st hi e (.inr h))))

/-- A word that is none of the pointers' tags stays another. -/
theorem Ckd.ne (h : Ckd S κ n K A e ρ A1) {k w : UInt64} (hk : k &&& 7 ≠ 1) (hw : Kn n K A w) (ne : w ≠ k) : ρ w ≠ k := by
  rcases h with ⟨-, rfl, -⟩ | ⟨h1, dm, -, rfl, m, -, -⟩
  · exact ne
  · intro e
    have tr : ∀ x : UInt64, x &&& 7 = x &&& 15 &&& 7 := fun x => by rw [UInt64.and_assoc]; rfl
    exact ne ((m.low (by rw [tr, ← m.tag hw.live, e, ← tr]; exact hk)).symm.trans e)
/-- One that does not look like the mark of a copied object becomes none that does. -/
theorem Ckd.nf (h : Ckd S κ n K A e ρ A1) {B : Gcp.Bm} {w : UInt64} (hw : Kn n K A w) (nf : Gcp.Nf B w) : Gcp.Nf B (ρ w) := by
  rcases h with ⟨-, rfl, -⟩ | ⟨h1, dm, -, rfl, m, -, -⟩
  · exact nf
  · exact m.nf hw.live nf
/-- The binding stack across a check. -/
theorem Ckd.bs (hS : S.Ok) (h : Ckd S κ n K A e ρ A1) (R : S.All A.s.mem (A.s.reg 17) (A.s.reg 18)) (bk : BcOk S j c) (md : (S.gp j).md = 2) (b : Bs S j c κ A.s.mem) : Bs (S.at e) j c κ A1.s.mem := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨h1, dm, rfl, rfl, m, mk, rfl⟩
  · exact b
  · exact b.gc hS m bk md R
theorem Ckd.stk (hS : S.Ok) (h : Ckd S κ n K A e ρ A1) (bk : BcOk S j c) (b : Bs S j c κ A.s.mem) (st : Bind.Stk keys c A.s.mem bound) : Bind.Stk keys c A1.s.mem bound := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨h1, dm, rfl, rfl, m, mk, rfl⟩
  · exact st
  · exact stk_gc hS m bk b st (Nat.le_of_lt bound_n)
end
end Mvmproof.Co.Entry
