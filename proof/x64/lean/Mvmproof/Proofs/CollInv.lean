import Mvmproof.Proofs.CollScan

/-!
# The copies made so far

`Wf`: what must be so of memory when a collection starts.  `Inv`: of memory once the objects of the list `L` have been copied, `S` saying which words of the copies
have been looked at.  `Inv.scan`: a call of `scan_word` keeps it.
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca]

/-! ## Room -/

omit [Gca] in
theorem sum_split {α : Type} (f : α → Nat) (p : α → Bool) : ∀ l : List α, (l.map f).sum = ((l.filter p).map f).sum + ((l.filter fun x => !p x).map f).sum
  | [] => rfl
  | a :: l => by
    have := sum_split f p l
    cases h : p a <;> simp [h, List.filter_cons] <;> omega

omit [Gca] in
/-- Intervals apart from each other between `a` and `b` are no longer than that. -/
theorem fits {α : Type} (x n : α → Nat) : ∀ (k : Nat) (l : List α) (a b : Nat), l.length ≤ k → (∀ i ∈ l, a ≤ x i ∧ x i + n i ≤ b) →
    l.Pairwise (fun i j => x i + n i ≤ x j ∨ x j + n j ≤ x i) → (l.map n).sum ≤ b - a
  | _, [], _, _, _, _, _ => Nat.zero_le _
  | k + 1, i :: l, a, b, hk, hb, hd => by
    have hd := List.pairwise_cons.mp hd
    have hi := hb i (.head _)
    have hl := Nat.le_of_succ_le_succ hk
    have h1 := fits x n k (l.filter fun j => decide (x j + n j ≤ x i)) a (x i) (Nat.le_trans (List.length_filter_le _ _) hl)
      (fun j hj => by have hj := List.mem_filter.mp hj; exact ⟨(hb j (.tail _ hj.1)).1, of_decide_eq_true hj.2⟩) (hd.2.filter _)
    have h2 := fits x n k (l.filter fun j => !decide (x j + n j ≤ x i)) (x i + n i) b (Nat.le_trans (List.length_filter_le _ _) hl)
      (fun j hj => by
        have hj := List.mem_filter.mp hj
        have := hd.1 j hj.1
        exact ⟨this.resolve_right fun q => by simp [q] at hj, (hb j (.tail _ hj.1)).2⟩) (hd.2.filter _)
    have := sum_split n (fun j => decide (x j + n j ≤ x i)) l
    rw [List.map_cons, List.sum_cons]; omega

/-! ## Objects -/

/-- An object that was at `x` and now is at `q`, `n` bytes; a cons if `k`. -/
structure Ob where
  (x q n : Nat) (k : Bool)

/-- One after the other from `a` to `p`. -/
def Lay : Nat → List Ob → Nat → Prop
  | a, [], p => a = p
  | a, o :: L, p => o.q = a ∧ 0 < o.n ∧ Lay (a + o.n) L p

omit [Gca] in
theorem Lay.le : ∀ {L : List Ob} {a p : Nat}, Lay a L p → a ≤ p ∧ ∀ o ∈ L, a ≤ o.q ∧ o.q + o.n ≤ p ∧ 0 < o.n
  | [], _, _, h => ⟨Nat.le_of_eq h, nofun⟩
  | o :: L, a, p, ⟨h1, h2, h3⟩ => by
    have ih := h3.le
    refine ⟨by omega, fun o' h' => ?_⟩
    rcases List.mem_cons.mp h' with rfl | h'
    · omega
    · have := ih.2 o' h'; omega

omit [Gca] in
theorem Lay.snoc : ∀ {L : List Ob} {a p : Nat} {o : Ob}, Lay a L p → o.q = p → 0 < o.n → Lay a (L ++ [o]) (p + o.n)
  | [], _, _, _, h, e, hn => by cases h; exact ⟨e, hn, rfl⟩
  | _ :: _, _, _, _, ⟨h1, h2, h3⟩, e, hn => ⟨h1, h2, h3.snoc e hn⟩

omit [Gca] in
theorem Lay.sum : ∀ {L : List Ob} {a p : Nat}, Lay a L p → p = a + (L.map (·.n)).sum
  | [], _, _, h => by cases h; rfl
  | o :: L, a, p, ⟨_, _, h3⟩ => by have := h3.sum; rw [List.map_cons, List.sum_cons]; omega

omit [Gca] in
/-- One copy at one place. -/
theorem Lay.one : ∀ {L : List Ob} {a p : Nat} {o o' : Ob} {c : Nat}, Lay a L p → o ∈ L → o' ∈ L → o.q ≤ c → c < o.q + o.n → o'.q ≤ c → c < o'.q + o'.n → o = o'
  | _ :: L, a, p, o, o', c, ⟨h1, h2, h3⟩, h, h', c1, c2, c3, c4 => by
    rcases List.mem_cons.mp h with e | g <;> rcases List.mem_cons.mp h' with e' | g'
    · rw [e, e']
    · subst e; have := h3.le.2 _ g'; omega
    · subst e'; have := h3.le.2 _ g; omega
    · exact h3.one g g' c1 c2 c3 c4

omit [Gca] in
theorem Lay.cover : ∀ {L : List Ob} {a p c : Nat}, Lay a L p → a ≤ c → c < p → ∃ o ∈ L, o.q ≤ c ∧ c < o.q + o.n
  | [], _, _, _, h, h1, h2 => by cases h; omega
  | o :: L, a, p, c, ⟨e, _, h3⟩, h1, h2 => by
    by_cases q : c < o.q + o.n
    · exact ⟨o, .head _, by omega, q⟩
    · have ⟨o', a1, a2⟩ := h3.cover (c := c) (by omega) h2
      exact ⟨o', .tail _ a1, a2⟩

omit [Gca] in
theorem Lay.next : ∀ {L : List Ob} {a p : Nat} {o : Ob}, Lay a L p → o ∈ L → o.q + o.n = p ∨ (o.q + o.n < p ∧ ∃ o' ∈ L, o'.q = o.q + o.n) := fun {L a p o} h ho => by
  have := (h.le).2 o ho
  by_cases e : o.q + o.n = p
  · exact .inl e
  · obtain ⟨o', h1, h2, h3⟩ := h.cover (c := o.q + o.n) (by omega) (by omega)
    refine .inr ⟨by omega, o', h1, ?_⟩
    apply Classical.byContradiction; intro q
    have := h.one (c := o.q + o.n - 1) h1 ho (by omega) (by omega) (by omega) (by omega)
    subst this; omega

omit [Gca] in
theorem Lay.mod {d : Nat} : ∀ {L : List Ob} {a p : Nat}, Lay a L p → a % d = 0 → (∀ o ∈ L, o.n % d = 0) → p % d = 0 ∧ ∀ o ∈ L, o.q % d = 0
  | [], _, _, h, h1, _ => by cases h; exact ⟨h1, nofun⟩
  | o :: L, a, p, ⟨e, _, h3⟩, h1, h2 => by
    have ih := h3.mod (d := d) (by rw [Nat.add_mod, h1, h2 o (.head _)]; simp) fun o' h' => h2 o' (.tail _ h')
    refine ⟨ih.1, fun o' h' => ?_⟩
    rcases List.mem_cons.mp h' with rfl | h'
    · rw [e]; exact h1
    · exact ih.2 o' h'

/-! ## The start -/

/-- An object starts at `x`, a cons if `k`. -/
structure Sta (G : Geo) (M : Nat → UInt8) (x : Nat) (k : Bool) : Prop where
  al : x % 16 = 0
  src : G.F x
  start : bitAt M G.b G.pb x = true
  kind : bitAt M G.c G.pb x = k

/-- `L`: copies of different objects that can be reached, one after the other up to `p`. -/
structure Cps (G : Geo) (M : Nat → UInt8) (L : List Ob) (p : Nat) : Prop where
  lay : Lay G.ts L p
  src : ∀ o ∈ L, Sta G M o.x o.k ∧ o.n = szs M o.x o.k
  nd : L.Pairwise fun a b => a.x ≠ b.x
  ins : ∀ o ∈ L, G.P o.x o.k

/-- **What must be so when a collection starts.**  `top`: where the objects in the space being left end. -/
structure Wf (G : Geo) (M : Nat → UInt8) (top : Nat) : Prop where
  /-- where an object is marked there is one, of its size -/
  obj : ∀ x k, Sta G M x k → 0 < szs M x k ∧ ((G.lo ≤ x ∧ x + szs M x k ≤ top) ∨ (G.la ≤ x ∧ x + szs M x k ≤ G.lb))
  /-- none in another -/
  dj : ∀ x k y j, Sta G M x k → Sta G M y j → x ≠ y → x + szs M x k ≤ y ∨ y + szs M y j ≤ x
  /-- no first word looks as if the object had been copied -/
  fw : ∀ x k, Sta G M x k → read64 M (UInt64.ofNat x) &&& 15 = 15 →
    ¬ (G.ts ≤ (read64 M (UInt64.ofNat x)).toNat ∧ (read64 M (UInt64.ofNat x)).toNat < G.te) ∧ ¬ (G.lo ≤ (read64 M (UInt64.ofNat x)).toNat ∧ (read64 M (UInt64.ofNat x)).toNat < G.hi)
  /-- the space to be filled has no marks -/
  clr : ∀ k z, G.ts ≤ z → z < G.te → bitAt M (G.base k) G.pb z = false
  hi : top ≤ G.hi
  /-- what an object points to that can be reached can be, too; plain bytes point to nothing -/
  cl : ∀ x k, Sta G M x k → G.P x k → (k = false → read64 M (UInt64.ofNat x) &&& 255 ∉ leafs) → ∀ i, 8 * i < szs M x k → ∀ y j, Isp G M (read64 M (UInt64.ofNat (x + 8 * i))) y j → G.P y j
  /-- what can be reached fits -/
  room : ∀ L p, Cps G M L p → p ≤ G.te
  lt : G.te < 2 ^ 64

/-- `w'` is what the word `w` becomes. -/
def Sc (G : Geo) (M0 : Nat → UInt8) (L : List Ob) (w w' : UInt64) : Prop :=
  ((∀ x k, ¬ Isp G M0 w x k) ∧ w' = w) ∨ ∃ o ∈ L, Isp G M0 w o.x o.k ∧ w' = UInt64.ofNat (o.q + tg o.k)

theorem Sc.mono {G : Geo} {M0 : Nat → UInt8} {L L' : List Ob} {w w' : UInt64} (h : Sc G M0 L w w') (hs : ∀ o ∈ L, o ∈ L') : Sc G M0 L' w w' :=
  h.imp id fun ⟨o, h1, h2⟩ => ⟨o, hs o h1, h2⟩

/-- **The objects `L` have been copied**, up to `p`; `M0` was memory before.  `wd`: a word of a copy that has been looked at (`S`) is what it becomes; one that has not is as
it was, but a cons's may already be what it becomes, for `copy_object` goes along a list and sets the CDR of each cell when it copies the next. -/
structure Inv (G : Geo) (M0 : Nat → UInt8) (L : List Ob) (S : Nat → Prop) (p : Nat) (M : Nat → UInt8) : Prop where
  lay : Lay G.ts L p
  src : ∀ o ∈ L, Sta G M0 o.x o.k ∧ o.n = szs M0 o.x o.k
  nd : L.Pairwise fun a b => a.x ≠ b.x
  ins : ∀ o ∈ L, G.P o.x o.k
  bit : ∀ k z, G.pb ≤ z → z < G.pe → bitAt M (G.base k) G.pb z = (bitAt M0 (G.base k) G.pb z || L.any fun o => (!k || o.k) && decide (gr G.pb o.q = gr G.pb z))
  fwd : ∀ o ∈ L, read64 M (UInt64.ofNat o.x) = UInt64.ofNat (o.q + 15)
  old : ∀ a, G.F a → (∀ o ∈ L, ¬ (o.x ≤ a ∧ a < o.x + 8)) → M a = M0 a
  wd : ∀ o ∈ L, ∀ i, 8 * i < o.n → (S (o.q + 8 * i) → Sc G M0 L (read64 M0 (UInt64.ofNat (o.x + 8 * i))) (read64 M (UInt64.ofNat (o.q + 8 * i)))) ∧
    (¬ S (o.q + 8 * i) → read64 M (UInt64.ofNat (o.q + 8 * i)) = read64 M0 (UInt64.ofNat (o.x + 8 * i)) ∨
      (o.k = true ∧ Sc G M0 L (read64 M0 (UInt64.ofNat (o.x + 8 * i))) (read64 M (UInt64.ofNat (o.q + 8 * i)))))
  sc : ∀ a, S a → a < p

section
variable {G : Geo} {M0 M M' : Nat → UInt8} {top p : Nat} {L : List Ob} {S : Nat → Prop}

theorem Isp.sta {w : UInt64} {x : Nat} {k : Bool} (h : Isp G M w x k) : Sta G M x k := by
  refine ⟨?_, h.src, h.start, h.kind⟩
  have := congrArg UInt64.toNat h.adr
  rw [on h.lt, hi60] at this; omega

theorem Geo.F.h {x : Nat} (h : G.F x) : G.H x := h.elim .inl fun q => .inr (.inr q)
theorem F_ts (ho : G.Ok) {x y : Nat} (h : G.F x) (h1 : G.ts ≤ y) (h2 : y < G.te) : x ≠ y := by
  have := ho.ft; have := ho.tl; unfold Geo.F at h; omega

/-- Granules of multiples of 16. -/
theorem gr_inj (ho : G.Ok) {x y : Nat} (hx : x % 16 = 0) (hy : y % 16 = 0) (h1 : G.pb ≤ x) (h2 : G.pb ≤ y) (h : gr G.pb x = gr G.pb y) : x = y := by
  have := ho.al.2.2.2.2.2.2; unfold gr at h; omega

/-- All of an object is where objects are taken from. -/
theorem Wf.all (hw : Wf G M0 top) {x : Nat} {k : Bool} (h : Sta G M0 x k) : ∀ i, i < szs M0 x k → G.F (x + i) := fun i hi => by
  have := (hw.obj x k h).2; have := hw.hi; unfold Geo.F; omega
theorem Wf.big (hw : Wf G M0 top) {x : Nat} {k : Bool} (h : Sta G M0 x k) : 16 ≤ szs M0 x k := by
  have := (hw.obj x k h).1; have := szs16 M0 x k; omega

theorem Inv.facts (hI : Inv G M0 L S p M) (ho : G.Ok) : p % 16 = 0 ∧ (∀ o ∈ L, o.q % 16 = 0 ∧ o.n % 16 = 0 ∧ G.ts ≤ o.q ∧ o.q + o.n ≤ p ∧ 0 < o.n) ∧ G.ts ≤ p := by
  have a := ho.al.2.2.1
  have n16 : ∀ o ∈ L, o.n % 16 = 0 := fun o h => by rw [(hI.src o h).2]; exact szs16 _ _ _
  have h1 := hI.lay.mod (d := 16) (by omega) n16
  exact ⟨h1.1, fun o h => ⟨h1.2 o h, n16 o h, hI.lay.le.2 o h⟩, hI.lay.le.1⟩

theorem Inv.cps (hI : Inv G M0 L S p M) : Cps G M0 L p := ⟨hI.lay, hI.src, hI.nd, hI.ins⟩

/-- The plain case: all that is marked fits, reached or not. -/
structure Wf0 (G : Geo) (M : Nat → UInt8) (top : Nat) : Prop where
  obj : ∀ x k, Sta G M x k → 0 < szs M x k ∧ ((G.lo ≤ x ∧ x + szs M x k ≤ top) ∨ (G.la ≤ x ∧ x + szs M x k ≤ G.lb))
  dj : ∀ x k y j, Sta G M x k → Sta G M y j → x ≠ y → x + szs M x k ≤ y ∨ y + szs M y j ≤ x
  fw : ∀ x k, Sta G M x k → read64 M (UInt64.ofNat x) &&& 15 = 15 →
    ¬ (G.ts ≤ (read64 M (UInt64.ofNat x)).toNat ∧ (read64 M (UInt64.ofNat x)).toNat < G.te) ∧ ¬ (G.lo ≤ (read64 M (UInt64.ofNat x)).toNat ∧ (read64 M (UInt64.ofNat x)).toNat < G.hi)
  clr : ∀ k z, G.ts ≤ z → z < G.te → bitAt M (G.base k) G.pb z = false
  hi : top ≤ G.hi
  room : (top - G.lo) + (G.lb - G.la) ≤ G.te - G.ts
  lt : G.te < 2 ^ 64

/-- The copies are no longer than what there was. -/
theorem Cps.le (ho : ∀ x k, Sta G M0 x k → (G.lo ≤ x ∧ x + szs M0 x k ≤ top) ∨ (G.la ≤ x ∧ x + szs M0 x k ≤ G.lb))
    (dj : ∀ x k y j, Sta G M0 x k → Sta G M0 y j → x ≠ y → x + szs M0 x k ≤ y ∨ y + szs M0 y j ≤ x) (h : Cps G M0 L p) : p ≤ G.ts + ((top - G.lo) + (G.lb - G.la)) := by
  obtain ⟨hl, hs, nd, -⟩ := h
  have hd : L.Pairwise fun a b => a.x + a.n ≤ b.x ∨ b.x + b.n ≤ a.x := by
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb h => ?_) nd
    have := dj _ _ _ _ (hs a ha).1 (hs b hb).1 h
    rw [(hs a ha).2, (hs b hb).2]; exact this
  have ob : ∀ o ∈ L, (G.lo ≤ o.x ∧ o.x + o.n ≤ top) ∨ (G.la ≤ o.x ∧ o.x + o.n ≤ G.lb) := fun o h => by rw [(hs o h).2]; exact ho _ _ (hs o h).1
  let P : Ob → Bool := fun o => decide (G.lo ≤ o.x ∧ o.x + o.n ≤ top)
  have h1 := fits (·.x) (·.n) _ (L.filter P) G.lo top (Nat.le_refl _) (fun o h => of_decide_eq_true (List.mem_filter.mp h).2) (hd.filter _)
  have h2 := fits (·.x) (·.n) _ (L.filter fun o => !P o) G.la G.lb (Nat.le_refl _) (fun o h => by
    have h := List.mem_filter.mp h
    exact (ob o h.1).resolve_left fun q => by have := h.2; simp [P, q] at this) (hd.filter _)
  have := sum_split (fun o : Ob => o.n) P L
  have := hl.sum; omega
theorem Wf0.live (hw : Wf0 G M0 top) (h : Cps G M0 L p) : p ≤ G.ts + ((top - G.lo) + (G.lb - G.la)) := h.le (fun x k s => (hw.obj x k s).2) hw.dj

theorem Wf0.wf (hw : Wf0 G M0 top) (ne : G.ts ≤ G.te) (all : ∀ x k, G.P x k) : Wf G M0 top :=
  ⟨hw.obj, hw.dj, hw.fw, hw.clr, hw.hi, fun _ _ _ _ _ _ _ _ _ _ => all _ _, fun _ _ h => by have := hw.live h; have := hw.room; omega, hw.lt⟩

theorem Inv.pte (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) : p ≤ G.te := hw.room _ _ hI.cps

/-- The marks where objects are taken from are as they were. -/
theorem Inv.bitF (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) (k : Bool) {x : Nat} (hx : G.F x) (h16 : x % 16 = 0) : bitAt M (G.base k) G.pb x = bitAt M0 (G.base k) G.pb x := by
  have cx := ho.cov x hx.h
  have ⟨_, f, _⟩ := hI.facts ho
  have pt := hI.pte hw ho
  rw [hI.bit k x cx.1 cx.2]
  have : (L.any fun o => (!k || o.k) && decide (gr G.pb o.q = gr G.pb x)) = false := by
    rw [List.any_eq_false]; intro o h q
    have := f o h
    have cq := ho.cov o.q (.inr (.inl ⟨this.2.2.1, by omega⟩))
    rw [Bool.and_eq_true] at q
    exact F_ts ho hx (y := o.q) (by omega) (by omega) (gr_inj ho h16 this.1 cx.1 cq.1 (of_decide_eq_true q.2).symm)
  rw [this, Bool.or_false]

theorem Inv.isp (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) {w : UInt64} {x : Nat} {k : Bool} : Isp G M w x k ↔ Isp G M0 w x k := by
  constructor <;> intro h
  · have a := h.sta.al
    exact ⟨h.tag, h.adr, h.lt, h.src, (hI.bitF hw ho false h.src a).symm.trans h.start, (hI.bitF hw ho true h.src a).symm.trans h.kind⟩
  · have a := h.sta.al
    exact ⟨h.tag, h.adr, h.lt, h.src, (hI.bitF hw ho false h.src a).trans h.start, (hI.bitF hw ho true h.src a).trans h.kind⟩

/-- An object that has not been copied is as it was. -/
theorem Inv.raw (hI : Inv G M0 L S p M) (hw : Wf G M0 top) {x : Nat} {k : Bool} (h : Sta G M0 x k) (hn : ∀ o ∈ L, o.x ≠ x) : ∀ i, i < szs M0 x k → M (x + i) = M0 (x + i) := fun i hi =>
  hI.old _ (hw.all h i hi) fun o ho => by
    have := hw.dj _ _ _ _ (hI.src o ho).1 h (hn o ho)
    have := hw.big (hI.src o ho).1; omega

theorem F_lt (ho : G.Ok) {x : Nat} (h : G.F x) : x < 2 ^ 64 := by have := (ho.cov x h.h).2; have := ho.bm.pe; omega

theorem Inv.rawW (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) {x : Nat} {k : Bool} (h : Sta G M0 x k) (hn : ∀ o ∈ L, o.x ≠ x) {i : Nat} (hi : 8 * i < szs M0 x k) :
    read64 M (UInt64.ofNat (x + 8 * i)) = read64 M0 (UInt64.ofNat (x + 8 * i)) := by
  have := szs16 M0 x k
  have := F_lt ho (hw.all h (8 * i + 7) (by omega))
  exact rd_agree (by omega) fun b h1 h2 => by have := hI.raw hw h hn (b - x) (by omega); rwa [show x + (b - x) = b by omega] at this

/-- **One more copy.** -/
theorem Inv.copy (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) {x n : Nat} {k : Bool} (h : Sta G M0 x k) (hP : G.P x k) (hn : ∀ o ∈ L, o.x ≠ x) (en : n = szs M0 x k) (C : Cpd G M M' x p n k) :
    Inv G M0 (L ++ [⟨x, p, n, k⟩]) S (p + n) M' := by
  have big := hw.big h
  have ⟨p16, f, tp⟩ := hI.facts ho
  have lay := hI.lay.snoc (o := ⟨x, p, n, k⟩) rfl (by show 0 < n; omega)
  have src : ∀ o ∈ L ++ [⟨x, p, n, k⟩], Sta G M0 o.x o.k ∧ o.n = szs M0 o.x o.k := fun o h' => by
    rcases List.mem_append.mp h' with h' | h'
    · exact hI.src o h'
    · cases List.mem_singleton.mp h'; exact ⟨h, en⟩
  have nd : (L ++ [Ob.mk x p n k]).Pairwise fun a b => a.x ≠ b.x := List.pairwise_append.mpr ⟨hI.nd, List.pairwise_singleton _ _, fun a ha b hb => by cases List.mem_singleton.mp hb; exact hn a ha⟩
  have ins : ∀ o ∈ L ++ [⟨x, p, n, k⟩], G.P o.x o.k := fun o h' => by
    rcases List.mem_append.mp h' with h' | h'
    · exact hI.ins o h'
    · cases List.mem_singleton.mp h'; exact hP
  have pt : p + n ≤ G.te := hw.room _ _ ⟨lay, src, nd, ins⟩
  have tl := hw.lt
  have hin : ∀ a, G.H a → ¬ G.In a := fun a ha => (ho.heap a ha).2
  have oF : ∀ a, G.F a → ¬ (x ≤ a ∧ a < x + 8) → M' a = M a := fun a ha hx => C.oth a (F_lt ho ha) hx (fun q => F_ts ho ha (y := a) (by omega) (by omega) rfl) (hin a ha.h)
  have oT : ∀ a, G.ts ≤ a → a < p → M' a = M a := fun a h1 h2 => C.oth a (by omega) (fun q => by
    have := hw.all h (a - x) (by omega); rw [show x + (a - x) = a by omega] at this; exact F_ts ho this (y := a) h1 (by omega) rfl) (by omega) (hin a (.inr (.inl ⟨h1, by omega⟩)))
  refine ⟨lay, src, nd, ins, fun k' z h1 h2 => ?_, fun o h' => ?_, fun a ha hx => ?_, fun o h' i hi => ?_, fun a ha => by have := hI.sc a ha; omega⟩
  · rw [C.bit k' z h1 h2, hI.bit k' z h1 h2, List.any_append, Bool.or_assoc]; simp
  · rcases List.mem_append.mp h' with h' | h'
    · have s := (hI.src o h').1
      have b := hw.big s
      have := F_lt ho (hw.all s 7 (by omega))
      have d := hn o h'; have a1 := s.al; have a2 := h.al
      rw [← hI.fwd o h']
      exact rd_agree (by omega) fun a h1 h2 => oF a (by have := hw.all s (a - o.x) (by omega); rwa [show o.x + (a - o.x) = a by omega] at this) (by omega)
    · cases List.mem_singleton.mp h'; exact C.fwd
  · rw [oF a ha (hx _ (List.mem_append_right _ (.head _)))]
    exact hI.old a ha fun o h' => hx o (List.mem_append_left _ h')
  · rcases List.mem_append.mp h' with h' | h'
    · have := f o h'
      have e : read64 M' (UInt64.ofNat (o.q + 8 * i)) = read64 M (UInt64.ofNat (o.q + 8 * i)) := rd_agree (by omega) fun a h1 h2 => oT a (by omega) (by omega)
      rw [e]
      exact ⟨fun s => ((hI.wd o h' i hi).1 s).mono fun o h => List.mem_append_left _ h, fun s => ((hI.wd o h' i hi).2 s).imp id fun q => ⟨q.1, q.2.mono fun o h => List.mem_append_left _ h⟩⟩
    · cases List.mem_singleton.mp h'
      have hi : 8 * i < n := hi
      refine ⟨fun s => absurd (hI.sc _ s) (by show ¬ p + 8 * i < p; omega), fun _ => .inl ?_⟩
      show read64 M' (UInt64.ofNat (p + 8 * i)) = read64 M0 (UInt64.ofNat (x + 8 * i))
      rw [C.wd i hi, hI.rawW hw ho h hn (by omega)]

/-- Only the objects and the marks count. -/
theorem Inv.keep (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) (oth : ∀ a, a < 2 ^ 64 → (G.H a ∨ G.In a) → M' a = M a) : Inv G M0 L S p M' := by
  have ⟨p16, f, tp⟩ := hI.facts ho
  have pt := hI.pte hw ho
  have tl := hw.lt
  have oI : ∀ a, G.In a → M' a = M a := fun a h => oth a (by have := ho.bm.b; have := ho.bm.c; rcases h with h | h <;> omega) (.inr h)
  refine ⟨hI.lay, hI.src, hI.nd, hI.ins, fun k z h1 h2 => ?_, fun o h => ?_, fun a ha hx => ?_, fun o h i hi => ?_, hI.sc⟩
  · rw [bitAt_agree (M := M) k h1 h2 oI, hI.bit k z h1 h2]
  · have s := (hI.src o h).1
    have b := hw.big s
    have := F_lt ho (hw.all s 7 (by omega))
    rw [← hI.fwd o h]
    exact rd_agree (by omega) fun a h1 h2 => oth a (by omega) (.inl (by have := (hw.all s (a - o.x) (by omega)).h; rwa [show o.x + (a - o.x) = a by omega] at this))
  · rw [oth a (F_lt ho ha) (.inl ha.h)]; exact hI.old a ha hx
  · have := f o h
    rw [rd_agree (M' := M) (a := o.q + 8 * i) (by omega) fun a h1 h2 => oth a (by omega) (.inl (.inr (.inl ⟨by omega, by omega⟩)))]
    exact hI.wd o h i hi

/-- A word outside is written. -/
theorem Inv.root (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) {c : Nat} (hc : c + 8 ≤ 2 ^ 64) (hr : ∀ i, i < 8 → ¬ G.H (c + i) ∧ ¬ G.In (c + i)) (v : UInt64) : Inv G M0 L S p (write64 M (UInt64.ofNat c) v) :=
  hI.keep hw ho fun a h1 h2 => wr_other hc h1 (by
    apply Classical.byContradiction; intro q
    have := hr (a - c) (by omega); rw [show c + (a - c) = a by omega] at this
    exact h2.elim this.1 this.2)

/-- A word of a copy becomes what it is to be. -/
theorem Inv.put {S' : Nat → Prop} (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) {o : Ob} {i : Nat} (h : o ∈ L) (hi : 8 * i < o.n) {v : UInt64} (hv : Sc G M0 L (read64 M0 (UInt64.ofNat (o.x + 8 * i))) v)
    (h1 : ∀ a, a ≠ o.q + 8 * i → (S' a ↔ S a)) (h2 : S' (o.q + 8 * i) ∨ o.k = true) : Inv G M0 L S' p (write64 M (UInt64.ofNat (o.q + 8 * i)) v) := by
  have ⟨p16, f, tp⟩ := hI.facts ho
  have pt := hI.pte hw ho
  have tl := hw.lt
  have fo := f o h
  have oth : ∀ a, a < 2 ^ 64 → (G.F a ∨ G.In a) → write64 M (UInt64.ofNat (o.q + 8 * i)) v a = M a := fun a h1 h2 => wr_other (by omega) h1 (by
    apply Classical.byContradiction; intro q
    rcases h2 with h2 | h2
    · exact F_ts ho h2 (y := a) (by omega) (by omega) rfl
    · exact (ho.heap a (.inr (.inl ⟨by omega, by omega⟩))).2 h2)
  have oI : ∀ a, G.In a → write64 M (UInt64.ofNat (o.q + 8 * i)) v a = M a := fun a h => oth a (by have := ho.bm.b; have := ho.bm.c; rcases h with h | h <;> omega) (.inr h)
  refine ⟨hI.lay, hI.src, hI.nd, hI.ins, fun k z h1 h2 => ?_, fun o h => ?_, fun a ha hx => ?_, fun o' h' i' hi' => ?_, fun a ha => ?_⟩
  · rw [bitAt_agree (M := M) k h1 h2 oI, hI.bit k z h1 h2]
  · have s := (hI.src o h).1
    have b := hw.big s
    have := F_lt ho (hw.all s 7 (by omega))
    rw [← hI.fwd o h]
    exact rd_agree (by omega) fun a h1 h2 => oth a (by omega) (.inl (by have := hw.all s (a - o.x) (by omega); rwa [show o.x + (a - o.x) = a by omega] at this))
  · rw [oth a (F_lt ho ha) (.inl ha)]; exact hI.old a ha hx
  · have fo' := f o' h'
    by_cases e : o'.q + 8 * i' = o.q + 8 * i
    · have eo := hI.lay.one (c := o.q + 8 * i) h h' (by omega) (by omega) (by omega) (by omega)
      subst eo
      have ei : i' = i := by omega
      subst ei
      rw [read64_write64]
      exact ⟨fun _ => hv, fun q => .inr ⟨h2.resolve_left q, hv⟩⟩
    · rw [rd_wr (by omega) (by omega) (by omega)]
      exact ⟨fun q => (hI.wd o' h' i' hi').1 ((h1 _ e).mp q), fun q => (hI.wd o' h' i' hi').2 fun s => q ((h1 _ e).mpr s)⟩
  · by_cases e : a = o.q + 8 * i
    · omega
    · exact hI.sc a ((h1 a e).mp ha)

/-- A word of a copy is looked at. -/
theorem Inv.look (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) {o : Ob} {i : Nat} (h : o ∈ L) (hi : 8 * i < o.n) {v : UInt64} (hv : Sc G M0 L (read64 M0 (UInt64.ofNat (o.x + 8 * i))) v) :
    Inv G M0 L (fun a => S a ∨ a = o.q + 8 * i) p (write64 M (UInt64.ofNat (o.q + 8 * i)) v) :=
  hI.put hw ho h hi hv (fun _ e => ⟨fun q => q.resolve_right e, .inl⟩) (.inl (.inr rfl))

/-- What a word becomes is no pointer to an object to be copied, unless it stays as it is. -/
theorem Inv.new_ (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) {w v : UInt64} (h : Sc G M0 L w v) : v = w ∨ ∀ x k, ¬ Isp G M0 v x k := by
  rcases h with ⟨-, e⟩ | ⟨o, h1, -, e⟩
  · exact .inl e
  · refine .inr fun x k q => ?_
    have f := (hI.facts ho).2.1 o h1
    have pt := hI.pte hw ho
    have tl := hw.lt
    have t : tg o.k < 16 := by cases o.k <;> decide
    have a := congrArg UInt64.toNat q.adr
    rw [hi60, e, on (by omega), on q.lt] at a
    exact F_ts ho q.src (y := o.q) (by omega) (by omega) (by omega)

/-- **A word of a copy, already what it becomes or not**, is looked at the same way. -/
theorem Inv.again (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) {o : Ob} {i : Nat} (h : o ∈ L) (hi : 8 * i < o.n) :
    (∀ x k, Isp G M0 (read64 M (UInt64.ofNat (o.q + 8 * i))) x k → Isp G M0 (read64 M0 (UInt64.ofNat (o.x + 8 * i))) x k) ∧
    ∀ L' v, (∀ o ∈ L, o ∈ L') → Sc G M0 L' (read64 M (UInt64.ofNat (o.q + 8 * i))) v → Sc G M0 L' (read64 M0 (UInt64.ofNat (o.x + 8 * i))) v := by
  have key : ∀ {w u : UInt64}, (u = w ∨ Sc G M0 L w u) → (∀ x k, Isp G M0 u x k → Isp G M0 w x k) ∧ ∀ L' v, (∀ o ∈ L, o ∈ L') → Sc G M0 L' u v → Sc G M0 L' w v := by
    intro w u q
    rcases q with rfl | q
    · exact ⟨fun _ _ => id, fun _ _ _ => id⟩
    · rcases hI.new_ hw ho q with rfl | n
      · exact ⟨fun _ _ => id, fun _ _ _ => id⟩
      · refine ⟨fun x k q => absurd q (n x k), fun L' v hs q' => ?_⟩
        have e : v = u := q'.elim And.right fun ⟨_, _, r, _⟩ => absurd r (n _ _)
        rw [e]; exact q.mono hs
  by_cases s : S (o.q + 8 * i)
  · exact key (.inr ((hI.wd o h i hi).1 s))
  · exact key (((hI.wd o h i hi).2 s).imp id And.right)
end
end Mvmproof.Gcp
