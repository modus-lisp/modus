import Mvmproof.Proofs.CoEntry

/-!
# A coroutine that starts in `%co-entry` keeps the protocol, if the middle does

`MidOk` is what is asked of the 29,825 instructions between the beginning and the end of `%co-entry` (the bindings, `handler-case`, the user's
function): however often it switches away, each switch is one the protocol allows, and if it comes to the end, the coroutine's id and its
result are in the frame.  `start_keeps`: then the whole run keeps the protocol.
-/
namespace Mvmproof
variable [Gca] [Hosted]

section
variable {ι : Type} [DecidableEq ι]

/-- Every switch away and every collection in the log is one the protocol allows. -/
def SwOk (Y : Lay ι) (T : Proto ι) (j : ι) (κ : Nat → Ans) (s : Stt) (w : List Ev) : Prop :=
  ∀ l e l1, Entered T j κ s l → Lives T j l → Next w l e l1 → Leaves Y T j (memAt κ s l) e

/-- A run that keeps the protocol. -/
structure KeepsP (Y : Lay ι) (T : Proto ι) (P : Prog) (gc : Bool) (d : Strand) (j : ι) (κ : Nat → Ans) (s : Stt) (e : Ends) : Prop where
  runs : Runs (Y.env j κ) P gc d.f 0 d.z (s.act d.h) spilled e
  ok : SwOk Y T j κ s e.log
  stays : ∀ l, Entered T j κ s l → Lives T j l → e ≠ .off l

variable {Y : Lay ι} {T : Proto ι} {P : Prog} {gc : Bool} {D : ι → Strand} {R : ι → (Nat → Ans) → Stt → Ends} {i0 : ι} {s0 : Stt} {j : ι} {κ : Nat → Ans} {s : Stt}

theorem obeys_keeps (h : ∀ κ s, (∀ k, Y.Good j (κ k)) → Entered T j κ s [] → (s.reg 4).toNat = Y.lo j + (D j).z → Starts T i0 s0 j s → KeepsP Y T P gc (D j) j κ s (R j κ s)) :
    Obeys Y T P gc D R i0 s0 j where
  runs κ s h1 h2 h3 h4 := (h κ s h1 h2 h3 h4).runs
  next κ s l e l1 h1 h2 h3 h4 hE hL hN := (h κ s h1 h2 h3 h4).ok l e l1 hE hL hN
  stays κ s l h1 h2 h3 h4 hE hL := (h κ s h1 h2 h3 h4).stays l hE hL

/-- `l` is `w` at the last entry. -/
def LastE (w l : List Ev) : Prop := ∃ es, w = es ++ l ∧ ∀ e ∈ es, ¬ e.isAway

theorem Entered.head {e : Ev} {l : List Ev} (h : Entered T j κ s (e :: l)) : e.isAway := by
  cases e <;> first | trivial | exact absurd h id

theorem LastE.uniq {w l l' : List Ev} (h : LastE w l) (h' : LastE w l') (E : Entered T j κ s l) (E' : Entered T j κ s l') : l = l' := by
  have key : ∀ {l1 l2 : List Ev}, LastE w l1 → LastE w l2 → Entered T j κ s l1 → ¬ l2.length < l1.length := by
    intro l1 l2 h1 h2 e1 hl
    obtain ⟨es1, p1, n1⟩ := h1
    obtain ⟨es2, p2, n2⟩ := h2
    obtain ⟨t, ht⟩ := List.suffix_of_suffix_length_le ⟨es2, p2.symm⟩ ⟨es1, p1.symm⟩ (Nat.le_of_lt hl)
    match t, ht with
    | [], ht => rw [← ht] at hl; exact absurd hl (Nat.lt_irrefl _)
    | e :: t, ht =>
      rw [← ht] at e1 p1
      rw [p2, ← List.append_assoc] at p1
      have := List.append_cancel_right p1
      exact n2 e (by rw [this]; simp) e1.head
  have hl : l.length = l'.length := Nat.le_antisymm (Nat.le_of_not_lt (key h h' E)) (Nat.le_of_not_lt (key h' h E'))
  obtain ⟨_, p, _⟩ := h
  obtain ⟨_, p', _⟩ := h'
  exact suffix_unique ⟨_, p.symm⟩ ⟨_, p'.symm⟩ hl

theorem SwOk.nil : SwOk Y T j κ s [] := fun _ _ _ _ _ ⟨_, _, p, _⟩ => by simp at p

/-- One more event that is neither a switch nor a collection. -/
theorem SwOk.other {w : List Ev} {e : Ev} (h : SwOk Y T j κ s w) (he : ∀ M0, Leaves Y T j M0 e) : SwOk Y T j κ s (e :: w) := by
  intro l e' l1 h1 h2 ⟨es, p1, p2, p3⟩
  rcases List.suffix_cons_iff.mp p2 with q | q
  · cases q; exact he _
  · exact h l e' l1 h1 h2 ⟨es, p1, q, p3⟩

/-- One more, `l` the log at the last entry. -/
theorem SwOk.away {w l : List Ev} {e : Ev} (h : SwOk Y T j κ s w) (hl : LastE w l) (E : Entered T j κ s l) (lv : Leaves Y T j (memAt κ s l) e) : SwOk Y T j κ s (e :: w) := by
  intro l' e' l1 h1 h2 ⟨es, p1, p2, p3⟩
  rcases List.suffix_cons_iff.mp p2 with q | q
  · cases q
    have := hl.uniq ⟨es, p1, p3⟩ E h1
    subst this; exact lv
  · exact h l' e' l1 h1 h2 ⟨es, p1, q, p3⟩
theorem LastE.other {w l : List Ev} {e : Ev} (h : LastE w l) (he : ¬ e.isAway) : LastE (e :: w) l := by
  obtain ⟨es, p, n⟩ := h
  exact ⟨e :: es, by rw [p]; rfl, fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ he) (n x)⟩

/-- A run with one switch away keeps the protocol. -/
theorem Once.keeps {d : Strand} {e : Ends} (h : Once Y T P gc d j κ s e) (hE : Entered T j κ s []) : KeepsP Y T P gc d j κ s e := by
  have nil : SwOk Y T j κ s [] := .nil
  refine ⟨h.runs, ?_, fun l h1 h2 h3 => ?_⟩
  · rcases h.ev with ⟨c, M1, q⟩ | ⟨a, r, M, b, c, M1, q, lv, -⟩
    · rw [q]; exact nil.other fun _ => trivial
    · rw [q]; exact (nil.other (e := .call c M1) fun _ => trivial).away (l := []) ⟨[.call c M1], rfl, fun x hx => by rw [List.mem_singleton.mp hx]; exact id⟩ hE lv
  · rcases h.ev with ⟨c, M1, q⟩ | ⟨a, r, M, b, c, M1, q, -, hn⟩
    · rw [q] at h3; cases h3; exact h1
    · rw [h3] at q; have q : l = _ := q; subst q
      exact hn h3 h1 (h2 _ _ _ _ (List.mem_cons_self ..))
end

theorem Ends.quits.mv {R : Ends} (h : R.quits) (ρ : UInt64 → UInt64) : R.mv ρ = R := by cases R <;> first | rfl | exact h.elim
end Mvmproof

namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co.Entry
variable {ι : Type} [DecidableEq ι] {S : Sys ι}

/-- A word that is 0 is 0 still, if nothing else is written there. -/
theorem wrs_0 {a : UInt64} {l : List (UInt64 × UInt64)} : ∀ {M : Nat → UInt8}, readZ M a 8 = 0 → (∀ q ∈ l, Dj q.1 a ∨ q = (a, 0)) → readZ (Co.wrs l M) a 8 = 0 := by
  induction l with
  | nil => exact fun h _ => h
  | cons q l ih =>
    intro M h hq
    obtain ⟨b, v⟩ := q
    have h1 : readZ (Mvmproof.write64 M b v) a 8 = 0 := by
      rw [readZ_8] at h ⊢
      rcases hq (b, v) (List.mem_cons_self ..) with d | e
      · exact (read64_write64_dj M v d).trans h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact read64_write64 M _ _
    exact ih h1 fun q h => hq q (List.mem_cons_of_mem _ h)

/-- The words of `l` written: still what `j` keeps, if they are none of the others' and not who runs. -/
theorem Sys.Runs1.wrs (hS : S.Ok) {j : ι} {M0 M M' : Nat → UInt8} {va vl : UInt64} (R0 : S.Runs1 j M0 M va vl) {l : List (UInt64 × UInt64)}
    (hm : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → M' y.toNat = Co.wrs l M y.toNat) (inB : ∀ q ∈ l, In8 (fun y => S.V y ∧ ¬ S.Nb M y) q.1) (nz : ∀ q ∈ l, In8 (fun y => ∀ k, ¬ S.Bz k y) q.1) (hf : ∀ q ∈ l, Dj q.1 (S.fl j) ∨ q = (S.fl j, 0))
    (dj : ∀ q ∈ l, (Dj q.1 S.G.cur ∧ Dj q.1 S.G.rtop ∧ ∀ x a, IdOk x → x ≠ S.id j → S.G.Tw x a → Dj q.1 a) ∧ ∀ k, k ≠ j → Dj q.1 (S.G.state (S.id k)) ∧ (∀ a, S.Sw k a → Dj q.1 a) ∧ ∀ o ∈ ctxOffs, Dj q.1 (S.G.save (S.id k) + o)) : S.Runs1 j M0 M' va vl := by
  have inV : ∀ q ∈ l, In8 S.V q.1 := fun q hq i hi => (inB q hq i hi).1
  have rd : ∀ {a : UInt64}, In8 S.V a → (∀ q ∈ l, Dj q.1 a) → readZ M' a 8 = readZ M a 8 := fun h h' =>
    (In8.rd h fun y hy => hm y ((hS.O hy).2 j)).trans (wrs_rd h')
  have r0 : readZ M' (S.fl j) 8 = 0 := (In8.rd (hS.scan j (.inl rfl)) fun y hy => hm y ((hS.O hy).2 j)).trans (wrs_0 (R0.cur.2.2.own hS) hf)
  refine ⟨R0.all.keep hS j (fun y hy => (hm y (R0.all.nbc hS hy j)).trans (wrs_in (fun h => h.2 hy) inB)) fun y _ h1 h2 => (hm y (h1 j)).trans (wrs_in (fun h => h2 j (hS.VW h)) inV), ⟨(rd hS.sw.cur fun q hq => (dj q hq).1.1).trans R0.cur.1, (rd hS.sw.rtop fun q hq => (dj q hq).1.2.1).trans R0.cur.2.1,
    R0.cur.2.2.keep' hS r0 fun hx n ht => rd (hS.twV hx ht) fun q hq => (dj q hq).1.2.2 _ _ hx n ht⟩, fun k hk => ⟨fun h => ?_, fun o ho => ?_,
    (hS.par_eq fun ht => rd (hS.scan k ht) fun q hq => ((dj q hq).2 k hk).2.1 _ ht).trans (R0.oth k hk).2.2⟩, fun k hk => hS.bdk (R0.bd k hk) fun y q h => (hm y (h j)).trans (wrs_in (W := fun y => ∀ k, ¬ S.Bz k y) (fun h => h k q) nz)⟩
  · have e := rd (hS.sw.state _ (hS.id k)) fun q hq => ((dj q hq).2 k hk).1
    refine (R0.oth k hk).1 ?_
    unfold Sys.live at h ⊢; rw [← e]; exact h
  · refine Eq.trans ?_ ((R0.oth k hk).2.1 o ho)
    rw [← readZ_8, ← readZ_8]; exact rd (hS.sw.save _ (hS.id k) o ho) fun q hq => ((dj q hq).2 k hk).2.2 o ho

theorem Sys.Ok.apart (hS : S.Ok) {j k : ι} (h : k ≠ j) : (S.id k).toNat / 2 ≠ (S.id j).toNat / 2 := fun e =>
  h (hS.inj (u64_eq (by have := (hS.id k).1; have := (hS.id j).1; omega)))

/-- `j`'s own words that its beginning and end write are none that say how deep a binding stack is. -/
theorem own_z (hS : S.Ok) (j : ι) {a : UInt64} (h : a = S.G.state (S.id j) ∨ a = S.c2 + 7 ∨ a = shrW (S.G.scan (S.id j)) 1) : In8 (fun y => ∀ k, ¬ S.Bz k y) a := by
  rcases h with rfl | rfl | rfl
  · exact hS.sz.state _ (hS.id j)
  · exact hS.v2z
  · exact (hS.sz.scan _ (hS.id j)).1
/-- And none is one the marks go by. -/
theorem own_b (hS : S.Ok) {M : Nat → UInt8} {va vl : UInt64} (R : S.All M va vl) (j : ι) {a : UInt64} (h : a = S.G.state (S.id j) ∨ a = S.c2 + 7 ∨ a = shrW (S.G.scan (S.id j)) 1) : In8 (fun y => S.V y ∧ ¬ S.Nb M y) a := by
  rcases h with rfl | rfl | rfl
  · exact (R.swb hS j).state _ (hS.id j)
  · exact R.v2b hS j
  · exact ((R.swb hS j).scan _ (hS.id j)).1

/-- The words of a coroutine's own that it writes itself are none of the others'. -/
theorem own_dj (hS : S.Ok) (j : ι) {a : UInt64} (ha : a = S.G.state (S.id j) ∨ a = S.c2 + 7 ∨ a = shrW (S.G.scan (S.id j)) 1) :
    (Dj a S.G.cur ∧ Dj a S.G.rtop ∧ ∀ x b, IdOk x → x ≠ S.id j → S.G.Tw x b → Dj a b) ∧ ∀ k, k ≠ j → Dj a (S.G.state (S.id k)) ∧ (∀ b, S.Sw k b → Dj a b) ∧ ∀ o ∈ ctxOffs, Dj a (S.G.save (S.id k) + o) := by
  obtain ⟨-, -, -, -, a5, a6, a7, a8, -⟩ := cpAt hS.ctl (hS.id j)
  have c3 := hS.ctl.2.2
  have j2 := (hS.id j).2
  refine ⟨?_, fun k hk => ?_⟩
  · rcases ha with rfl | rfl | rfl
    · exact ⟨a6.dj a7 (by omega), (hS.clr.at c3 (List.mem_cons_self ..) a6 (by omega)).symm, fun x b hx _ hb => by
        obtain ⟨t, c, t2⟩ := hb.at hS.ctl hx; have := hx.2; exact a6.dj c (by omega)⟩
    · exact ⟨hS.clr.at c3 (by simp) a7 (by omega), (hS.clr.djv S.G.rtop (List.mem_cons_self ..)).symm, fun x b hx _ hb => by
        obtain ⟨t, c, t2⟩ := hb.at hS.ctl hx; have := hx.2; exact hS.clr.at c3 (by simp) c (by omega)⟩
    · exact ⟨a8.dj a7 (by omega), (hS.clr.at c3 (List.mem_cons_self ..) a8 (by omega)).symm, fun x b hx n hb => by
        obtain ⟨t, c, t2⟩ := hb.at hS.ctl hx; have := hx.2; have := id_ne (hS.id j) hx n; exact a8.dj c (by omega)⟩
  · obtain ⟨b1, b2, b3, b4, -, b6, -, b8, b9, b10, -⟩ := cpAt hS.ctl (hS.id k)
    have k2 := (hS.id k).2
    have ne := hS.apart hk
    have sw : ∀ b, S.Sw k b → ∃ t, IsAt b (S.G.c.toNat / 2 + 48 * ((S.id k).toNat / 2) + 5120 + t) ∧ t ≤ 16 := fun b hb => by
      rcases hb with rfl | rfl | rfl
      · exact ⟨0, b8, by decide⟩
      · exact ⟨8, b9, by decide⟩
      · exact ⟨16, b10, by decide⟩
    refine ⟨?_, fun b hb => ?_, fun o ho => ?_⟩
    · rcases ha with rfl | rfl | rfl
      · exact a6.dj b6 (by omega)
      · exact hS.clr.at c3 (by simp) b6 (by omega)
      · exact a8.dj b6 (by omega)
    · obtain ⟨t, c, t2⟩ := sw b hb
      rcases ha with rfl | rfl | rfl
      · exact a6.dj c (by omega)
      · exact hS.clr.at c3 (by simp) c (by omega)
      · exact a8.dj c (by omega)
    · have key : ∀ {b : UInt64} {m : Nat}, IsAt b (S.G.c.toNat / 2 + 64 * ((S.id k).toNat / 2) + m) → 256 ≤ m → m ≤ 312 → Dj a b := fun h h1 h2 => by
        rcases ha with rfl | rfl | rfl
        · exact a6.dj h (by omega)
        · exact hS.clr.at c3 (by simp) h (by omega)
        · exact a8.dj h (by omega)
      simp only [ctxOffs, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl
      · rw [UInt64.add_zero]; exact key b1 (by decide) (by decide)
      · exact key b2 (by decide) (by decide)
      · exact key b3 (by decide) (by decide)
      · exact key b4 (by decide) (by decide)

/-- The first two of them are not the word that says whether it waits. -/
theorem own_fl (hS : S.Ok) (j : ι) : Dj (S.G.state (S.id j)) (S.fl j) ∧ Dj (S.c2 + 7) (S.fl j) := by
  obtain ⟨-, -, -, -, -, a6, -, a8, -⟩ := cpAt hS.ctl (hS.id j)
  have c3 := hS.ctl.2.2
  have j2 := (hS.id j).2
  exact ⟨a6.dj a8 (by omega), hS.clr.at c3 (by simp) a8 (by omega)⟩

/-- Written over the same byte, the same. -/
theorem wrs_pt {x : Nat} : ∀ {l : List (UInt64 × UInt64)} {M M' : Nat → UInt8}, M x = M' x → wrs l M x = wrs l M' x
  | [], _, _, h => h
  | (_, _) :: _, _, _, h => by rw [wrs, wrs]; exact wrs_pt (writeN_pt h)

/-- A switch leaves who switched to `y`. -/
theorem left_last {G : Gc} {p : Gp} {x y v sp bp ip : UInt64} {M : Nat → UInt8} (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G p.c2)
    (hx : IdOk x) (hy : IdOk y) : readZ (left G p x y v sp bp ip M) (G.last y) 8 = shrW x 1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := cpAt hc hx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have x2 := hx.2; have y2 := hy.2; have c3 := hc.2.2
  refine wrs_set (l := [(p.c2 + 7, v)]) (l' := (trA G p x y v sp bp ip ++ trB G y).drop 2) ?_
  simp only [trA, trB, List.drop, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨a1.dj b5 (by omega), a2.dj b5 (by omega), a3.dj b5 (by omega), a4.dj b5 (by omega), a9.dj b5 (by omega), a10.dj b5 (by omega), a11.dj b5 (by omega), a12.dj b5 (by omega), a8.dj b5 (by omega),
    hf.at c3 (by simp) b5 (by omega), hf.at c3 (by simp) b5 (by omega), hf.at c3 (by simp) b5 (by omega), a7.dj b5 (by omega), b8.dj b5 (by omega), hf.at c3 (by simp) b5 (by omega)⟩

/-- `j` was resumed last by `k`, which can go on or has finished. -/
def Resumed (S : Sys ι) (j k : ι) (M : Nat → UInt8) : Prop :=
  k ≠ j ∧ readZ M (S.G.last (S.id j)) 8 = shrW (S.id k) 1 ∧ (S.live M k ∨ readZ M (S.G.state (S.id k)) 8 = 3)

/-- `%co-entry`'s frame between its stretches: the id and what it was first given. -/
structure Between (S : Sys ι) (j : ι) (z : Nat) (M0 : Nat → UInt8) (u v : UInt64) (A : Act) (K : Nat → Bool) (va vl : UInt64) : Prop extends Rest A K z va vl where
  sb : A.sb = S.sb j
  s0 : A.slot 0 = some (S.id j)
  s1 : A.slot 1 = some u
  s2 : A.slot 2 = some v
  runs : S.Runs1 j M0 A.s.mem va vl
  bd : S.Bd j A.s.mem

/-- What the middle of `%co-entry` is to do, `main` the main computation.  It begins with the coroutine marked running, its first value `u` in the frame and nothing in flight; `h` handlers are armed.
Either the run ends in it (or switches away for good; for want of room only if there was none after a collection), or it comes to the end with a result `v`; `l` is the log at the last entry, `e` how things are then. -/
def MidOk (S : Sys ι) (P : Prog) (main j : ι) (z h : Nat) : Prop :=
  ∀ κ s A K va vl u, (∀ n, S.Y.Good j (κ n)) → Entered S.P j κ s [] → S.In j s.mem (s.reg 12) (s.reg 14) → (s.reg 4).toNat = S.Y.lo j + z → s.reg 4 = Mvmproof.read64 s.mem (S.G.save (S.id j) + 0) → Between S j z s.mem u nilWord A K va vl → A.w = [] → A.hd = h → A.hd0 = h →
    (∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A.s.mem y.toNat = Co.wrs (begW S.G S.c2 (S.id j)) s.mem y.toNat) → u = readZ s.mem (S.c2 + 7) 8 → va = s.reg 12 →
    (∃ R, Runs (S.Y.env j κ) P S.gc coEntry 107 z A K R ∧ SwOk S.Y S.P j κ s R.log ∧ (∀ l, Entered S.P j κ s l → Lives S.P j l → R ≠ .off l) ∧ ∀ s' K' w, R = .stop .collect s' K' w → S.Full κ) ∨
    ∃ e A' K' va' vl' u' v l k, (S.at e).Ok ∧ (∀ R, R.quits → Runs (S.Y.env j κ) P S.gc coEntry 32573 z A' K' R → Runs (S.Y.env j κ) P S.gc coEntry 107 z A K R) ∧
      SwOk S.Y S.P j κ s A'.w ∧ LastE A'.w l ∧ Entered S.P j κ s l ∧ Between (S.at e) j z (memAt κ s l) u' v A' K' va' vl' ∧ S.Vg v ∧
      Resumed S j k A'.s.mem ∧ S.live A'.s.mem main ∧
      ∀ t M', t ≠ j → (∀ q : UInt64, ¬ CcW (S.Y.fs j) q → ¬ CcW (S.Y.fs t) q → M' q.toNat = Co.wrs (endW S.G e.c2 (S.id j) v ++ trB S.G (S.id t)) A'.s.mem q.toNat) → S.Q e t M' va'

/-- **From the end of the middle on**: the state word, the value, and a finished one's switch. -/
theorem end_keeps (hS : S.Ok) {P : Prog} (H : Fns P) (hs : P.fn coSetState = some coSetStateF) {F : Fn} (hF : P.fn coEntry = some F) (hE : EntryFn F)
    {main j k : ι} {z : Nat} (hz : 8000 ≤ z) (md : (S.gp j).md = 2) (h0 : S.id main = 0) (hmj : main ≠ j) {κ : Nat → Ans} {s : Stt} (hκ : ∀ n, S.Y.Good j (κ n))
    {A2 : Act} {K2 : Nat → Bool} {va vl u v : UInt64} {l : List Ev} (ok2 : SwOk S.Y S.P j κ s A2.w) (le2 : LastE A2.w l) (E2 : Entered S.P j κ s l)
    (B : Between S j z (memAt κ s l) u v A2 K2 va vl) (vn2 : S.Vg v) (hR : Resumed S j k A2.s.mem) (lvm : S.live A2.s.mem main)
    (hQ : ∀ t M', t ≠ j → (∀ q : UInt64, ¬ CcW (S.Y.fs j) q → ¬ CcW (S.Y.fs t) q → M' q.toNat = Co.wrs (endW S.G S.c2 (S.id j) v ++ trB S.G (S.id t)) A2.s.mem q.toNat) → S.Q S.e t M' va) :
    ∃ R, R.quits ∧ Runs (S.Y.env j κ) P S.gc coEntry 32573 z A2 K2 R ∧ SwOk S.Y S.P j κ s R.log ∧ ∀ l, Entered S.P j κ s l → Lives S.P j l → R ≠ .off l := by
  obtain ⟨hkj, hl, hst⟩ := hR
  have c2e := hS.c2 j
  have hcl : Clr S.G (S.gp j).c2 := by rw [c2e]; exact hS.clr
  have wV : ∀ {a : UInt64}, (a = S.G.state (S.id j) ∨ a = S.c2 + 7 ∨ a = shrW (S.G.scan (S.id j)) 1) → In8 S.V a := fun h => by
    rcases h with rfl | rfl | rfl
    · exact hS.sw.state _ (hS.id j)
    · exact hS.v2
    · exact (hS.sw.scan _ (hS.id j)).1
  obtain ⟨-, -, -, -, -, c6, -⟩ := cpAt hS.ctl (hS.id j)
  have j2 := (hS.id j).2; have c3 := hS.ctl.2.2
  have fs2 : A2.sb.fs = S.Y.fs j := by rw [B.sb]; rfl
  obtain ⟨A3, K3, rst3, d1, d2, d3, d4, dm, r3⟩ := entry_end (E := S.Y.env j κ) (gc := S.gc) (W := S.W j) (G := S.G) (p := S.gp j) (va := va) (vl := vl)
    H hs hF hE (y := S.id k) B.toRest (by omega) B.s0 B.s1 B.s2 (by rw [B.sb]; exact B.runs.all.1 j j κ) md hcl (hS.id j) (hS.id k) (fun h => hkj (hS.inj h)) hl (by
      rcases hst with (h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h))
  rw [c2e, fs2] at dm
  have eo : ∀ q ∈ endW S.G S.c2 (S.id j) v, q.1 = S.G.state (S.id j) ∨ q.1 = S.c2 + 7 ∨ q.1 = shrW (S.G.scan (S.id j)) 1 := by
    simp [endW]
  have run3 : S.Runs1 j (memAt κ s l) A3.s.mem va vl := B.runs.wrs hS dm (fun q hq => own_b hS B.runs.all j (eo q hq)) (fun q hq => own_z hS j (eo q hq)) (by
    simp only [endW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨.inl (own_fl hS j).1, .inl (own_fl hS j).2, .inr rfl⟩) fun q hq => own_dj hS j (eo q hq)
  have bd3 : S.Bd j A3.s.mem := hS.bdk B.bd fun y q h => (dm y (h j)).trans (wrs_in (W := fun y => ∀ k, ¬ S.Bz k y) (fun h => h j q) fun q hq => own_z hS j (eo q hq))
  obtain ⟨-, -, -, -, -, -, -, c8, -⟩ := cpAt hS.ctl (hS.id j)
  have st3 : readZ A3.s.mem (S.G.state (S.id j)) 8 = 3 := (In8.rd (hS.sw.state _ (hS.id j)) fun y hy => dm y ((hS.O hy).2 j)).trans
    (wrs_set (l := []) (l' := [(S.c2 + 7, v), (shrW (S.G.scan (S.id j)) 1, 0)]) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hS.clr.at c3 (by simp) c6 (by omega), c8.dj c6 (by omega)⟩))
  have v3 : readZ A3.s.mem (S.c2 + 7) 8 = v := (In8.rd hS.v2 fun y hy => dm y ((hS.O hy).2 j)).trans
    (wrs_set (l := [(S.G.state (S.id j), 3)]) (l' := [(shrW (S.G.scan (S.id j)) 1, 0)]) (by
      simp only [List.mem_singleton, forall_eq]; exact (hS.clr.at c3 (by simp) c8 (by omega)).symm))
  -- who is entered
  obtain ⟨t, tj, tid, tlv⟩ : ∃ t, t ≠ j ∧ goesTo S.G A2.s.mem (S.id k) = S.id t ∧ S.live A2.s.mem t := by
    by_cases h3 : readZ A2.s.mem (S.G.state (S.id k)) 8 = 3
    · exact ⟨main, hmj, (ite_eq_left h3).trans h0.symm, lvm⟩
    · exact ⟨k, hkj, ite_eq_right h3, hst.resolve_right h3⟩
  have tlv3 : S.live A3.s.mem t := by
    have e : readZ A3.s.mem (S.G.state (S.id t)) 8 = readZ A2.s.mem (S.G.state (S.id t)) 8 := (In8.rd (hS.sw.state _ (hS.id t)) fun y hy => dm y ((hS.O hy).2 j)).trans
      (wrs_rd fun q hq => ((own_dj hS j (eo q hq)).2 t tj).1)
    unfold Sys.live at tlv ⊢; rw [e]; exact tlv
  rw [tid] at d3
  have hn : F.n = coEntryN := hE.n
  have hz' : 6000 ≤ down F.n A3.stack.length z := by rw [hn, rst3.st]; show 6000 ≤ z - 16 - 1824 - 0; omega
  obtain ⟨c, M1, alt⟩ := finish_keeps hS H (κ := κ) hκ (j := j) (k := t) (A := A3.sub F.n) (K := fun v => K3 v || spilled v) (z := down F.n A3.stack.length z) (va := va) (M0 := memAt κ s l)
    rfl hz' (d1.trans B.sb) ⟨by rw [d3.1]; rfl, d3.2⟩ ⟨by rw [rst3.r17.1]; rfl, rst3.r17.2⟩ (by rw [rst3.r18.1]; rfl) ⟨by rw [rst3.r19.1]; rfl, rst3.r19.2⟩ d4 (by rw [show (A3.sub F.n).s.reg 18 = vl from rst3.r18.2]; exact run3) bd3 tj tlv3
    (by unfold Sys.live; rw [show readZ (A3.sub F.n).s.mem (S.G.state (S.id j)) 8 = 3 from st3]; decide) (by rw [show readZ (A3.sub F.n).s.mem (S.c2 + 7) 8 = v from v3]; exact vn2)
    (fun M' h => hQ t M' tj fun q h1 h2 => (h q h1 h2).trans (by rw [wrs_app]; exact wrs_pt (dm q h1)))
  have cX : ∀ R, R.quits → Runs (S.Y.env j κ) P S.gc coEnter 0 (down F.n A3.stack.length z) (A3.sub F.n) (fun v => K3 v || spilled v) R →
      Runs (S.Y.env j κ) P S.gc coEntry 32573 z A2 K2 R := fun R q hR =>
    r3 R (.callX hF (by rw [hn, rst3.st]; exact rst3.fit) (hE.at_ 32665 _ (by kernel_rfl)) hR q)
  rw [show (A3.sub F.n).w = A2.w from d2] at alt
  rcases alt with h | ⟨a, r, M, b, lvs, nl, h1⟩
  · exact ⟨.off _, trivial, cX (.off _) trivial h, ok2.other fun _ => trivial, fun l' h1 _ h3 => by cases h3; exact h1⟩
  · exact ⟨.off _, trivial, cX (.off _) trivial h1, (ok2.other (e := .call c M1) fun _ => trivial).away (le2.other id) E2 lvs, fun l' _ h2 h3 => by
      cases h3; exact nl (h2 _ _ _ _ (List.mem_cons_self ..))⟩

/-- **A coroutine that starts in `%co-entry` keeps the protocol, if the middle of `%co-entry` does.** -/
theorem start_at {P : Prog} (H : Fns P) (hs : P.fn coSetState = some coSetStateF) {F : Fn} (hF : P.fn coEntry = some F) (hE : EntryFn F)
    {main j : ι} {z : Nat} (hz : 8000 ≤ z) (md : (S.gp j).md = 2) (h0 : S.id main = 0) (hmj : main ≠ j) {d : Strand} (mid : MidOk S P main j z d.h) (df : d.f = coEntry) (dz : d.z = z) {κ : Nat → Ans} {s : Stt} (hκ : ∀ n, S.Y.Good j (κ n)) (E : Entered S.P j κ s [])
    (I : S.In j s.mem (s.reg 12) (s.reg 14)) (h4 : (s.reg 4).toNat = S.Y.lo j + z) (h5 : s.reg 4 = Mvmproof.read64 s.mem (S.G.save (S.id j) + 0)) :
    ∃ e, KeepsP S.Y S.P P S.gc d j κ s e := by
  obtain ⟨-, hsb, hnil⟩ := id E
  obtain ⟨hS, all, cur, vn, q0, bd0⟩ := id I
  have c2e := hS.c2 j
  have hcl : Clr S.G (S.gp j).c2 := by rw [c2e]; exact hS.clr
  have run0 : S.Runs1 j s.mem s.mem (s.reg 12) (s.reg 14) := ⟨all, cur, fun k _ => ⟨id, fun _ _ => rfl, rfl⟩, fun k _ => bd0 k⟩
  have mem0 : (s.act d.h).s.mem = s.mem := rfl
  have wV : ∀ {a : UInt64}, (a = S.G.state (S.id j) ∨ a = S.c2 + 7 ∨ a = shrW (S.G.scan (S.id j)) 1) → In8 S.V a := fun h => by
    rcases h with rfl | rfl | rfl
    · exact hS.sw.state _ (hS.id j)
    · exact hS.v2
    · exact (hS.sw.scan _ (hS.id j)).1
  -- the beginning
  obtain ⟨A1, K1, rst, a1, a2, a3, a4, a5, b0, b1, b2, am, r1⟩ := entry_begin (E := S.Y.env j κ) (gc := S.gc) (W := S.W j) (G := S.G) (p := S.gp j) (va := s.reg 12) (vl := s.reg 14)
    H hs hF hE (A := s.act d.h) (K := spilled) (z := z) (x := S.id j) rfl (by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, hnil⟩ (by
      rw [show (s.act d.h).sb = S.sb j from hsb]; exact all.1 j j κ) md hcl (hS.id j) cur.1 (by rw [c2e]; exact vn.1)
  rw [c2e] at b1 am
  have fsb : (s.act d.h).sb.fs = S.Y.fs j := by rw [show (s.act d.h).sb = S.sb j from hsb]; rfl
  rw [fsb] at am
  have bo : ∀ q ∈ begW S.G S.c2 (S.id j), q.1 = S.G.state (S.id j) ∨ q.1 = S.c2 + 7 ∨ q.1 = shrW (S.G.scan (S.id j)) 1 := by
    simp [begW]
  have run1 : S.Runs1 j s.mem A1.s.mem (s.reg 12) (s.reg 14) := run0.wrs hS am (fun q hq => own_b hS run0.all j (bo q hq)) (fun q hq => own_z hS j (bo q hq)) (by
    simp only [begW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨.inl (own_fl hS j).1, .inl (own_fl hS j).2⟩) fun q hq => own_dj hS j (bo q hq)
  have toD : ∀ {R}, Runs (S.Y.env j κ) P S.gc coEntry 0 z (s.act d.h) spilled R → Runs (S.Y.env j κ) P S.gc d.f 0 d.z (s.act d.h) spilled R := fun h => by rw [df, dz]; exact h
  -- the middle
  rcases mid κ s A1 K1 (s.reg 12) (s.reg 14) _ hκ E I h4 h5 ⟨rst, a1.trans hsb, b0, b1, b2, run1, hS.bdk (bd0 j) fun y q h => (am y (h j)).trans (wrs_in (W := fun y => ∀ k, ¬ S.Bz k y) (fun h => h j q) fun q hq => own_z hS j (bo q hq))⟩ (a2.trans rfl) a4 a5 am rfl rfl with ⟨R, h1, h2, h3, -⟩ | ⟨e, A2, K2, va, vl, u, v, l, k, hT, r2, ok2, le2, E2, B, vn2, rs, lvm, hQ⟩
  · exact ⟨R, toD (r1 R h1), h2, h3⟩
  obtain ⟨R, q, r3, ok3, st3⟩ := end_keeps (S := S.at e) hT H hs hF hE hz md h0 hmj hκ ok2 le2 E2 B vn2 rs lvm hQ
  exact ⟨R, toD (r1 R (r2 R q r3)), ok3, st3⟩

theorem start_keeps {P : Prog} (H : Fns P) (hs : P.fn coSetState = some coSetStateF) {F : Fn} (hF : P.fn coEntry = some F) (hE : EntryFn F)
    {main j : ι} {z : Nat} (hz : 8000 ≤ z) (md : S.md j = 2) (h0 : S.id main = 0) (hmj : main ≠ j) {d : Strand} (mid : ∀ e, (S.at e).Ok → MidOk (S.at e) P main j z d.h) (df : d.f = coEntry) (dz : d.z = z) {κ : Nat → Ans} {s : Stt} (hκ : ∀ n, S.Y.Good j (κ n)) (E : Entered S.P j κ s []) (h4 : (s.reg 4).toNat = S.Y.lo j + z)
    (h5 : s.reg 4 = Mvmproof.read64 s.mem (S.G.save (S.id j) + 0)) :
    ∃ e, KeepsP S.Y S.P P S.gc d j κ s e := by
  obtain ⟨e, I⟩ := id E.1
  exact start_at (S := S.at e) H hs hF hE hz md h0 hmj (mid e I.ok) df dz hκ E I h4 h5
end Mvmproof.Co
