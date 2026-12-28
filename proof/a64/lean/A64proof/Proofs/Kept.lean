import A64proof.Proofs.CollMoved
import A64proof.Proofs.Box

/-!
# The marks a program makes

A collection asks (`Wf`) that where an object is marked there is one, of the size its first word says, and none in another.  Here: the program's own allocations keep that.

* `Kept G M top`: `Wf`, the space being filled up to `top`, and no mark from there on.
* `Kept.add`: a new object at `top`, with its marks, keeps it.  `Kept.keep`: so does what writes no bitmap and leaves the objects' sizes; `Kept.store`: a word stored where no object begins.
* `markG`: a mark, in a memory that need not have the config words.  `Cfgs`: these say what `Geo` says.
* `Kept.op`, `Kept.box`: the allocating instructions, as the templates do them (`objA`, `BOp.put`).  Not `sap-new`: at a3a12c59 its object takes 16 bytes and says 32.
* `Swept.kept`: after a collection it holds of the space that has been filled.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

section
variable {G : Geo} {M M' : Nat → UInt8} {top : Nat}

theorem osz_16 (k : Bool) (h : Nat) : 16 ≤ osz k h := by unfold osz; repeat' split
                                                         all_goals omega

theorem gr_ne (ho : G.Ok) {x y : Nat} (hx : x % 16 = 0) (hy : y % 16 = 0) (h1 : G.pb ≤ x) (h2 : G.pb ≤ y) (h : gr G.pb x = gr G.pb y) : x = y := by
  have := ho.al.2.2.2.2.2.2; unfold gr at h; omega

/-- An object's first word is in the heap, below `top` or in the arena. -/
theorem Kept.at_ (h : Kept G M top) {x : Nat} {k : Bool} (s : Sta G M x k) :
    0 < szs M x k ∧ 16 ≤ szs M x k ∧ ((G.lo ≤ x ∧ x + szs M x k ≤ top) ∨ (G.la ≤ x ∧ x + szs M x k ≤ G.lb)) := ⟨(h.wf.obj x k s).1, osz_16 _ _, (h.wf.obj x k s).2⟩

/-- **A new object.**  `n` bytes at `top`, whose marks are set: a cons if `k`. -/
theorem Kept.add (h : Kept G M top) (ho : G.Ok) {k : Bool} {n : Nat} (hn : n % 16 = 0) (h0 : 16 ≤ n) (hh : top + n ≤ G.hi) (hr : (top + n - G.lo) + (G.lb - G.la) ≤ G.te - G.ts)
    (hb : ∀ j z, G.pb ≤ z → z < G.pe → bitAt M' (G.base j) G.pb z = (bitAt M (G.base j) G.pb z || ((!j || k) && decide (gr G.pb top = gr G.pb z))))
    (hm : ∀ y, G.H y → ¬ (top ≤ y ∧ y < top + n) → M' y = M y) (hs : szs M' top k ≤ n) (hf : ¬ Fwd G (read64 M' (UInt64.ofNat top)).toNat) : Kept G M' (top + n) := by
  have lt := h.lo; have al := h.al
  have fl := ho.fl; have ft := ho.ft; have lim := ho.lim
  have ct := ho.cov top (.inl ⟨h.lo, by omega⟩)
  have t0 : ∀ j, bitAt M' (G.base j) G.pb top = (!j || k) := fun j => by
    rw [hb j top ct.1 ct.2, h.cl j top (Nat.le_refl _) (by omega)]; simp
  -- a mark is the new object's, or an old one's
  have old : ∀ x j, Sta G M' x j → (x = top ∧ j = k) ∨ (x ≠ top ∧ Sta G M x j) := fun x j s => by
    by_cases e : x = top
    · subst e; exact .inl ⟨rfl, by rw [← s.kind]; exact (t0 true).trans (by simp)⟩
    · have c := ho.cov x (s.src.elim .inl fun q => .inr (.inr q))
      have g : decide (gr G.pb top = gr G.pb x) = false := decide_eq_false fun q => e (gr_ne ho s.al al c.1 ct.1 q.symm)
      have b : ∀ j, bitAt M' (G.base j) G.pb x = bitAt M (G.base j) G.pb x := fun j => by rw [hb j x c.1 c.2, g, Bool.and_false, Bool.or_false]
      exact .inr ⟨e, s.al, s.src, (b false).symm.trans s.start, (b true).symm.trans s.kind⟩
  have w : ∀ x j, Sta G M x j → read64 M' (UInt64.ofNat x) = read64 M (UInt64.ofNat x) ∧ szs M' x j = szs M x j := fun x j s => by
    obtain ⟨-, a, b⟩ := h.at_ s
    have r : read64 M' (UInt64.ofNat x) = read64 M (UInt64.ofNat x) := rd_agree (by omega) fun y h1 h2 => hm y (b.elim (fun b => .inl (by omega)) fun b => .inr (.inr (by omega))) (by omega)
    exact ⟨r, by unfold szs; rw [r]⟩
  refine ⟨⟨fun x j s => ?_, fun x j y i s s' ne => ?_, fun x j s e => ?_, fun j z h1 h2 => ?_, hh, .inl hr, h.wf.lt, fun _ _ _ y _ _ _ _ _ _ => h.lv y⟩, fun j z h1 h2 => ?_, by omega, by omega, h.lv⟩
  · rcases old x j s with ⟨rfl, rfl⟩ | ⟨-, s⟩
    · exact ⟨Nat.lt_of_lt_of_le (by decide) (osz_16 _ _), .inl ⟨h.lo, by omega⟩⟩
    · rw [(w x j s).2]; obtain ⟨a, -, b⟩ := h.at_ s; exact ⟨a, by omega⟩
  · rcases old x j s with ⟨rfl, rfl⟩ | ⟨-, s⟩ <;> rcases old y i s' with ⟨rfl, rfl⟩ | ⟨-, s'⟩
    · exact absurd rfl ne
    · rw [(w y i s').2]; have := h.at_ s'; omega
    · rw [(w x j s).2]; have := h.at_ s; omega
    · rw [(w x j s).2, (w y i s').2]; exact h.wf.dj x j y i s s' ne
  · rcases old x j s with ⟨rfl, rfl⟩ | ⟨-, s⟩
    · exact ⟨fun q => hf ⟨e, .inl q⟩, fun q => hf ⟨e, .inr q⟩⟩
    · rw [(w x j s).1] at e ⊢; exact h.wf.fw x j s e
  · have c := ho.cov z (.inr (.inl ⟨h1, h2⟩))
    have p := ho.al.2.2.2.2.2.2; have q := ho.al.2.2.1; have q' := ho.al.2.2.2.1
    rw [hb j z c.1 c.2, h.wf.clr j z h1 h2, decide_eq_false (show ¬ gr G.pb top = gr G.pb z by unfold gr; omega), Bool.and_false]; rfl
  · have c := ho.cov z (.inl ⟨by omega, h2⟩)
    have p := ho.al.2.2.2.2.2.2
    rw [hb j z c.1 c.2, h.cl j z (by omega) h2, decide_eq_false (show ¬ gr G.pb top = gr G.pb z by unfold gr; omega), Bool.and_false]; rfl

/-- **What writes no bitmap**, leaves each object as long as it was and makes no first word a forward. -/
theorem Kept.keep (h : Kept G M top) (ho : G.Ok) (hb : ∀ y, G.In y → M' y = M y)
    (hw : ∀ x k, Sta G M x k → szs M' x k = szs M x k ∧ ¬ Fwd G (read64 M' (UInt64.ofNat x)).toNat) : Kept G M' top := by
  have b : ∀ j z, G.H z → bitAt M' (G.base j) G.pb z = bitAt M (G.base j) G.pb z := fun j z hz => bitAt_agree j (ho.cov z hz).1 (ho.cov z hz).2 hb
  have st : ∀ x j, Sta G M' x j → Sta G M x j := fun x j s => by
    have hz : G.H x := s.src.elim .inl fun q => .inr (.inr q)
    exact ⟨s.al, s.src, (b false x hz).symm.trans s.start, (b true x hz).symm.trans s.kind⟩
  have lo := h.lo
  refine ⟨⟨fun x j s => ?_, fun x j y i s s' ne => ?_, fun x j s e => ?_, fun j z h1 h2 => ?_, h.wf.hi, ?_, h.wf.lt, fun _ _ _ y _ _ _ _ _ _ => h.lv y⟩, fun j z h1 h2 => ?_, h.lo, h.al, h.lv⟩
  · rw [(hw x j (st x j s)).1]; exact h.wf.obj x j (st x j s)
  · rw [(hw x j (st x j s)).1, (hw y i (st y i s')).1]; exact h.wf.dj x j y i (st x j s) (st y i s') ne
  · have f := (hw x j (st x j s)).2; exact ⟨fun q => f ⟨e, .inl q⟩, fun q => f ⟨e, .inr q⟩⟩
  · rw [b j z (.inr (.inl ⟨h1, h2⟩))]; exact h.wf.clr j z h1 h2
  · refine h.wf.room.imp id fun r l nd hl => ?_
    rw [show (l.map fun a => szs M' a.1 a.2) = l.map fun a => szs M a.1 a.2 from List.map_congr_left fun a ha => (hw _ _ (st _ _ (hl a ha).1)).1]
    exact r l nd fun a ha => ⟨st _ _ (hl a ha).1, (hl a ha).2⟩
  · rw [b j z (.inl ⟨by omega, h2⟩)]; exact h.cl j z h1 h2

theorem Kept.nfw (h : Kept G M top) {x : Nat} {k : Bool} (s : Sta G M x k) : ¬ Fwd G (read64 M (UInt64.ofNat x)).toNat := fun ⟨e, q⟩ => by
  have f := h.wf.fw x k s e
  rcases q with q | q
  · exact f.1 q
  · exact f.2 q

/-- Memory that is the same in the bitmaps and in the heap. -/
theorem Kept.congr (h : Kept G M top) (ho : G.Ok) (hb : ∀ y, G.In y → M' y = M y) (hh : ∀ y, G.H y → M' y = M y) : Kept G M' top :=
  h.keep ho hb fun x k s => by
    obtain ⟨-, a, b⟩ := h.at_ s
    have hi := h.wf.hi; have lim := ho.lim
    have r : read64 M' (UInt64.ofNat x) = read64 M (UInt64.ofNat x) := rd_agree (by omega) fun y h1 h2 => hh y (b.elim (fun b => .inl (by omega)) fun b => .inr (.inr (by omega)))
    unfold szs; rw [r]; exact ⟨rfl, h.nfw s⟩

/-- **A store** of a word at `a`, not in a bitmap and in no object's first word, unless that is a cons and the word no forward. -/
theorem Kept.store (h : Kept G M top) (ho : G.Ok) {a : Nat} {v : UInt64} (ha : a + 8 ≤ 2 ^ 64) (hb : ∀ y, G.In y → y < a ∨ a + 8 ≤ y)
    (hw : ∀ x k, Sta G M x k → (x + 8 ≤ a ∨ a + 8 ≤ x) ∨ (x = a ∧ k = true ∧ ¬ Fwd G v.toNat)) : Kept G (write64 M (UInt64.ofNat a) v) top :=
  h.keep ho (fun y hy => wr_other ha (hb y hy)) fun x k s => by
    have hi := h.wf.hi; have lim := ho.lim
    obtain ⟨-, b, c⟩ := h.at_ s
    rcases hw x k s with q | ⟨rfl, rfl, f⟩
    · have r := rd_wr (M := M) (v := v) ha (show x + 8 ≤ 2 ^ 64 by omega) q
      unfold szs; rw [r]; exact ⟨rfl, h.nfw s⟩
    · refine ⟨by simp [szs, osz], ?_⟩
      rw [read64_write64]; exact f
end

/-! ## The bits, from the config words -/

/-- The config words say where the bitmaps are, as `G` does. -/
structure Cfgs (g : Nat → UInt8) (G : Geo) : Prop where
  pb : (cw g 0xE00).toNat = G.pb
  b : (cw g 0xE18).toNat = G.b
  c : (cw g 0xE40).toNat = G.c
  b0 : cw g 0xE18 ≠ 0
  c0 : cw g 0xE40 ≠ 0

/-- Which bitmap. -/
def kc (k : Bool) : Nat := if k then 0xE40 else 0xE18
section
variable {G : Geo} {M M' g : Nat → UInt8} {top : Nat}

theorem markG_setB (hc : Cfgs g G) (ho : G.Ok) (k : Bool) {a : UInt64} (h1 : G.pb ≤ a.toNat) (h2 : a.toNat < G.pe) :
    markG g (kc k) M a = setB M (G.base k) G.pb a.toNat := by
  have hk : (cw g (kc k)).toNat = G.base k ∧ cw g (kc k) ≠ 0 := by cases k; exact ⟨hc.b, hc.b0⟩; exact ⟨hc.c, hc.c0⟩
  have l := gr_lt (B := G.toBm) h1 h2
  have t := ho.bm.bk k
  have e := gb_set (M := M) (y := a.toNat) (ry := a) rfl hc.pb hk.1 h1 (Nat.lt_trans (Nat.add_lt_add_left l _) t)
  rw [← e]; unfold markG; rw [ite_eq_right hk.2]
  have m : ∀ x : UInt64, x &&& 7 &&& 63 = x &&& 7 := fun x => by rw [UInt64.and_assoc]; rfl
  rw [m]; rfl

/-- **The marks of an allocation**: those of a cons, or a start mark. -/
theorem marksG_bit (hc : Cfgs g G) (ho : G.Ok) (o : Op) {a : UInt64} (h1 : G.pb ≤ a.toNat) (h2 : a.toNat < G.pe) (j : Bool) {z : Nat} (h3 : G.pb ≤ z) (h4 : z < G.pe) :
    bitAt (marksG g o M a) (G.base j) G.pb z = (bitAt M (G.base j) G.pb z || ((!j || isConsA o) && decide (gr G.pb a.toNat = gr G.pb z))) := by
  have b := fun N k => markG_setB (M := N) hc ho k h1 h2
  unfold marksG
  split <;> rename_i e
  · rw [show markG g 0xE40 (markG g 0xE18 M a) a = _ from (b _ true).trans (congrArg (setB · _ _ _) (b M false)), setB_bit ho.bm true j h1 h2 h3 h4, setB_bit ho.bm false j h1 h2 h3 h4, e]
    cases j <;> simp
  · rw [show markG g 0xE18 M a = _ from b M false, setB_bit ho.bm false j h1 h2 h3 h4]
    cases j <;> simp [e]

theorem marksG_off (hc : Cfgs g G) (ho : G.Ok) (o : Op) {a : UInt64} (h1 : G.pb ≤ a.toNat) (h2 : a.toNat < G.pe) {y : Nat} (h : ¬ G.In y) : marksG g o M a y = M y := by
  have b := fun N k => markG_setB (M := N) hc ho k h1 h2
  unfold marksG
  split
  · rw [show markG g 0xE40 (markG g 0xE18 M a) a = _ from (b _ true).trans (congrArg (setB · _ _ _) (b M false)), setB_off true h1 h2 h, setB_off false h1 h2 h]
  · rw [show markG g 0xE18 M a = _ from b M false, setB_off false h1 h2 h]

/-! ## The allocating instructions -/

/-- The object's first word. -/
def fstW (s : S) : Op → UInt64
  | .cons _ a _ => s.reg a
  | .allocObj _ n st => objHeader n st
  | .allocVec k _ r => objHeader (k.count (s.reg r)) k.subtag
  | _ => 0

/-- No forward: the car of a cons is none, and an object's subtag does not end in 15. -/
def NoF (G : Geo) (s : S) : Op → Prop
  | .cons _ a _ => ¬ Fwd G (s.reg a).toNat
  | .allocObj _ _ st => st % 16 ≠ 15
  | _ => True

theorem zeroW_fst (f : Nat → UInt8) (a : UInt64) {k : Nat} (hk : 8 * k < 2 ^ 64 - 8) : read64 (zeroW f (a + 8) k) a = read64 f a := by
  refine read64_agree fun i hi => ?_
  rw [zeroW_val _ _ _ _ (by omega), ite_eq_right]
  have e : (i.toUInt64).toNat = i := by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega
  simp only [toNat_sub, toNat_add, e]
  rw [show (8 : UInt64).toNat = 8 from rfl]
  have := a.toNat_lt; omega

/-- What the allocator needs of a count: the object is no longer than an address space (`step` asks it). -/
def CntOk (s : S) (o : Op) : Prop := ∀ k d r, o = .allocVec k d r → k.count (s.reg r) < 2 ^ 56

theorem objA_fst {o : Op} {s : S} (hin : InAlloc o = true) (hok : o.ok) (hv : CntOk s o) (N : Nat → UInt8) : read64 (objA s N o) (s.reg 17) = fstW s o := by
  have w8 : ∀ (f : Nat → UInt8) (a v w : UInt64), read64 (write64 (write64 f a v) (a + 8) w) a = v := fun f a v w => by
    have := zeroW_fst (write64 f a v) a (k := 1) (by decide)
    refine Eq.trans (read64_agree fun i hi => ?_) (read64_write64 f a v)
    refine write64_other _ _ _ _ ?_
    have e : (i.toUInt64).toNat = i := by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega
    simp only [toNat_sub, toNat_add, e]
    rw [show (8 : UInt64).toNat = 8 from rfl]
    have := a.toNat_lt; omega
  cases o with
  | cons d a b => exact w8 _ _ _ _
  | allocCons d => exact w8 _ _ _ _
  | allocObj d n st =>
    have hn : n < 65536 := hok.2.2.1
    show read64 (zeroW _ _ _) _ = _
    rw [zeroW_fst _ _ (by omega), read64_write64]; rfl
  | allocVec k d r =>
    have := hv k d r rfl
    have h4 : k.esize ≤ 8 := by cases k <;> decide
    have h5 := Nat.mul_le_mul_right (k.count (s.reg r)) h4
    show read64 (zeroW _ _ _) _ = _
    rw [zeroW_fst _ _ (by omega), read64_write64]; rfl
  | _ => cases hin

theorem sizeA_16 {o : Op} (s : S) (hin : InAlloc o = true) : sizeA s o % 16 = 0 ∧ 16 ≤ sizeA s o := by
  cases o with
  | cons | allocCons => simp [sizeA]
  | allocObj d n st => simp only [sizeA, objSize]; omega
  | allocVec k d r => simp only [sizeA, Vec.bytes]; omega
  | _ => cases hin

theorem hdr_nat {n st : Nat} (hn : n < 2 ^ 56) (hs : st < 256) : (objHeader n st).toNat = 256 * n + st := on (by omega)

theorem osz_hdr {n c : Nat} (hc : c < 256) : osz false (256 * n + c) =
    if c = 17 ∨ c = 19 then (n + 31) / 16 * 16 else if c = 18 ∨ c = 21 ∨ c = 23 then (4 * n + 31) / 16 * 16 else (8 * n + 31) / 16 * 16 := by
  have e1 : (256 * n + c) / 256 = n := by omega
  have e2 : (256 * n + c) % 256 = c := by omega
  unfold osz; simp only [e1, e2, Bool.false_eq_true, ite_false]

/-- The header says no more than what was allocated. -/
theorem osz_fst {o : Op} {s : S} (hin : InAlloc o = true) (hok : o.ok) (hv : CntOk s o) : osz (isConsA o) (fstW s o).toNat ≤ sizeA s o := by
  cases o with
  | cons | allocCons => exact Nat.le_refl _
  | allocObj d n st =>
    have hn : n < 65536 := hok.2.2.1; have hs : st < 256 := hok.2.2.2
    simp only [fstW, isConsA, sizeA, objSize, hdr_nat (show n < 2 ^ 56 by omega) hs, osz, Bool.false_eq_true, ite_false]
    rw [show (256 * n + st) / 256 = n by omega]
    repeat' split
    all_goals omega
  | allocVec k d r =>
    have := hv k d r rfl
    have hc : k.subtag < 256 := by cases k <;> decide
    have e : osz (isConsA (.allocVec k d r)) (fstW s (.allocVec k d r)).toNat = osz false (256 * k.count (s.reg r) + k.subtag) := by simp only [fstW, isConsA, hdr_nat this hc]
    rw [e, osz_hdr hc]; simp only [sizeA, Vec.bytes]
    generalize k.count (s.reg r) = n at *
    cases k
    · rw [ite_eq_right (by decide), ite_eq_right (by decide)]; simp only [Vec.esize]; omega
    · rw [ite_eq_right (by decide), ite_eq_right (by decide)]; simp only [Vec.esize]; omega
    · rw [ite_eq_left (by decide)]; simp only [Vec.esize]; omega
    · rw [ite_eq_right (by decide), ite_eq_left (by decide)]; simp only [Vec.esize]; omega
  | _ => cases hin

theorem NoF.fst {o : Op} {s : S} (hin : InAlloc o = true) (hok : o.ok) (hv : CntOk s o) (h : NoF G s o) : ¬ Fwd G (fstW s o).toNat := by
  cases o with
  | cons d a b => exact h
  | allocCons d => exact fun q => by have := q.1; simp [fstW] at this
  | allocObj d n st =>
    have hn : n < 65536 := hok.2.2.1; have hs : st < 256 := hok.2.2.2
    have h : st % 16 ≠ 15 := h
    intro q; have := q.1; simp only [fstW] at this; rw [hdr_nat (show n < 2 ^ 56 by omega) hs] at this; omega
  | allocVec k d r =>
    have := hv k d r rfl
    intro q; have := q.1; simp only [fstW] at this; rw [hdr_nat ‹_› (show k.subtag < 256 by cases k <;> decide)] at this
    cases k <;> simp only [Vec.subtag] at this <;> omega
  | _ => cases hin

/-- Room for `n` bytes more. -/
structure Rm (G : Geo) (top n : Nat) : Prop where
  hi : top + n ≤ G.hi
  room : (top + n - G.lo) + (G.lb - G.la) ≤ G.te - G.ts

/-- **An allocation keeps the heap as a collection asks.** -/
theorem Kept.op {o : Op} {s : S} (h : Kept G M (s.reg 17).toNat) (ho : G.Ok) (hc : Cfgs g G) (hin : InAlloc o = true) (hok : o.ok) (hv : CntOk s o)
    (hr : Rm G (s.reg 17).toNat (sizeA s o)) (hf : NoF G s o) : Kept G (objA s (marksG g o M (s.reg 17)) o) ((s.reg 17).toNat + sizeA s o) := by
  have ⟨s1, s2⟩ := sizeA_16 s hin
  have lo := h.lo; have hi := hr.hi; have lim := ho.lim
  have ct := ho.cov (s.reg 17).toNat (.inl ⟨h.lo, by omega⟩)
  have lt := (s.reg 17).toNat_lt
  have r := objA_fst hin hok hv (marksG g o M (s.reg 17))
  -- a byte that is not the object's
  have out : ∀ y, y < 2 ^ 64 → ¬ ((s.reg 17).toNat ≤ y ∧ y < (s.reg 17).toNat + sizeA s o) → objA s (marksG g o M (s.reg 17)) o y = marksG g o M (s.reg 17) y := fun y hy hn => by
    have := objA_out (s := s) (g := marksG g o M (s.reg 17)) (x := UInt64.ofNat y) hin hok (fun _ _ _ _ => by omega) (by rw [toNat_sub, on hy]; omega)
    rwa [on hy] at this
  have ib : ∀ y, G.In y → y < 2 ^ 64 := fun y hy => hy.elim (fun q => Nat.lt_trans q.2 ho.bm.b) fun q => Nat.lt_trans q.2 ho.bm.c
  have hb64 : ∀ y, G.H y → y < 2 ^ 64 := fun y hy => by have := (ho.cov y hy).2; have := ho.bm.pe; omega
  refine h.add ho (k := isConsA o) s1 s2 hi hr.room (fun j z h1 h2 => ?_) (fun y hy hn => ?_) ?_ ?_
  · rw [← marksG_bit hc ho o ct.1 ct.2 j h1 h2]
    refine bitAt_agree j h1 h2 fun y hy => out y (ib y hy) fun q => (ho.heap y (.inl ⟨by omega, by omega⟩)).2 hy
  · rw [out y (hb64 y hy) hn, marksG_off hc ho o ct.1 ct.2 (ho.heap y hy).2]
  · unfold szs; rw [UInt64.ofNat_toNat, r]; exact osz_fst hin hok hv
  · rw [UInt64.ofNat_toNat, r]; exact hf.fst hin hok hv

/-! ## New boxes -/

theorem box_fst (o : BOp) (hs : ∀ d v, o ≠ .sap d v) (N : Nat → UInt8) (a w : UInt64) : read64 (o.put N a w) a = UInt64.ofNat o.hdr := by
  have e : o.put N a w = boxH (UInt64.ofNat o.hdr) N a w := by cases o <;> first | rfl | exact absurd rfl (hs _ _)
  rw [e]; unfold boxH
  have st : ∀ (f : Nat → UInt8) (k : Nat) (v : UInt64), 8 ≤ k → k < 100 → read64 (write64 f (a + UInt64.ofNat k) v) a = read64 f a := fun f k v h1 h2 => by
    refine read64_agree fun i hi => write64_other _ _ _ _ ?_
    have e : (i.toUInt64).toNat = i := by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega
    have e' : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat']; omega
    simp only [toNat_sub, toNat_add, e, e']
    have := a.toNat_lt; omega
  exact (st _ 40 _ (by decide) (by decide)).trans ((st _ 32 _ (by decide) (by decide)).trans ((st _ 24 _ (by decide) (by decide)).trans ((st _ 16 _ (by decide) (by decide)).trans (read64_write64 _ _ _))))

/-- **A new double or single keeps it too.**  A `sap-new` does not: `sap_long`. -/
theorem Kept.box {o : BOp} {a w : UInt64} (h : Kept G M a.toNat) (ho : G.Ok) (hc : Cfgs g G) (hs : ∀ d v, o ≠ .sap d v) (hr : Rm G a.toNat o.size) :
    Kept G (o.put (markG g 0xE18 M a) a w) (a.toNat + o.size) := by
  have sz : o.size = 48 := by cases o <;> first | rfl | exact absurd rfl (hs _ _)
  have lo := h.lo; have hi := hr.hi; have lim := ho.lim
  have ct := ho.cov a.toNat (.inl ⟨h.lo, by omega⟩)
  have lt := a.toNat_lt
  have r := box_fst o hs (markG g 0xE18 M a) a w
  have hh : (UInt64.ofNat o.hdr).toNat = o.hdr ∧ osz false o.hdr = 48 ∧ o.hdr % 16 ≠ 15 := by
    have e : o.hdr = 0x460 ∨ o.hdr = 0x464 := by cases o <;> simp [BOp.hdr]
    rcases e with e | e <;> rw [e] <;> decide
  have mk : ∀ N, markG g 0xE18 N a = setB N (G.base false) G.pb a.toNat := fun N => markG_setB hc ho false ct.1 ct.2
  have out : ∀ y, y < 2 ^ 64 → ¬ (a.toNat ≤ y ∧ y < a.toNat + o.size) → o.put (markG g 0xE18 M a) a w y = markG g 0xE18 M a y := fun y hy hn => by
    have := bput_out (o := o) (g := markG g 0xE18 M a) (a := a) (w := w) (x := UInt64.ofNat y) (by rw [toNat_sub, on hy]; omega)
    rwa [on hy] at this
  have ib : ∀ y, G.In y → y < 2 ^ 64 := fun y hy => hy.elim (fun q => Nat.lt_trans q.2 ho.bm.b) fun q => Nat.lt_trans q.2 ho.bm.c
  have hb64 : ∀ y, G.H y → y < 2 ^ 64 := fun y hy => by have := (ho.cov y hy).2; have := ho.bm.pe; omega
  refine h.add ho (k := false) (by omega) (by omega) hi hr.room (fun j z h1 h2 => ?_) (fun y hy hn => ?_) ?_ ?_
  · have e : bitAt (markG g 0xE18 M a) (G.base j) G.pb z = (bitAt M (G.base j) G.pb z || (decide (false = j) && decide (gr G.pb a.toNat = gr G.pb z))) := by
      rw [mk]; exact setB_bit ho.bm false j ct.1 ct.2 h1 h2
    rw [show (!j || false) = decide (false = j) by cases j <;> rfl, ← e]
    refine bitAt_agree j h1 h2 fun y hy => out y (ib y hy) fun q => (ho.heap y (.inl ⟨by omega, by omega⟩)).2 hy
  · rw [out y (hb64 y hy) hn, mk, setB_off false ct.1 ct.2 (ho.heap y hy).2]
  · unfold szs; rw [UInt64.ofNat_toNat, r, hh.1, hh.2.1, sz]; exact Nat.le_refl _
  · rw [UInt64.ofNat_toNat, r, hh.1]; exact fun q => hh.2.2 q.1

/-- What the collector takes a `sap-new`'s object of 16 bytes to be: 32 bytes. -/
theorem sap_long : BOp.size (.sap 0 0) = 16 ∧ osz false 0x116 = 32 := by decide

/-! ## In a run -/

theorem Rm.add {a : UInt64} {n : Nat} (hr : Rm G a.toNat n) (ho : G.Ok) : (a + UInt64.ofNat n).toNat = a.toNat + n := by
  have := hr.hi; have := ho.lim; have := a.toNat_lt
  rw [toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := n) (by omega)]; omega

/-- **Rule `opM` keeps the heap as a collection asks**, up to the program's allocation pointer. -/
theorem Kept.opM {o : Op} {s s' : S} (h : Kept G s.mem (s.reg 17).toNat) (ho : G.Ok) (hc : Cfgs g G) (hin : InAlloc o = true) (hok : o.ok) (hst : step s o = .next s')
    (hr : Rm G (s.reg 17).toNat (sizeA s o)) (hf : NoF G s o) : Kept G (outM g o s s').mem ((outM g o s s').reg 17).toNat := by
  have hv : CntOk s o := by
    rintro k d r rfl
    simp only [Mvmproof.step] at hst
    split at hst
    · rename_i q; exact q.1
    · cases hst
  have e : (outM g o s s').reg 17 = s.reg 17 + UInt64.ofNat (sizeA s o) := by
    show s'.reg 17 = _
    rcases step_alloc hin hok hst with q | ⟨d, rfl, q⟩ <;> rw [q] <;> simp only [upd, if_true] <;> rfl
  rw [e, hr.add ho]; exact h.op ho hc hin hok hv hr hf

/-- **So does rule `bM`**, for a double or a single. -/
theorem Kept.bM {o : BOp} {B B' : Act} (h : Kept G B.s.mem (B.s.reg 17).toNat) (ho : G.Ok) (hc : Cfgs g G) (hs : ∀ d v, o ≠ .sap d v) (hst : stepBM g B o = some B')
    (hr : Rm G (B.s.reg 17).toNat o.size) : Kept G B'.s.mem (B'.s.reg 17).toNat := by
  obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hst
  have e : (B.s.alloc o.dst (B.s.reg 17 + 9) o.size).reg 17 = B.s.reg 17 + UInt64.ofNat o.size := by simp [S.alloc, S.set, S.clobber, upd]
  show Kept G (o.put _ _ w) ((B.s.alloc o.dst (B.s.reg 17 + 9) o.size).reg 17).toNat
  rw [e, hr.add ho]; exact h.box ho hc hs hr

/-- The bitmaps and the heap are the program's bytes. -/
def Geo.Mine (G : Geo) (E : Env) : Prop := ∀ y, G.H y ∨ G.In y → E.O (UInt64.ofNat y)

/-- **From the program's memory to the machine's**: what `function_returns` and the others say of memory is enough. -/
theorem Kept.mach {E : Env} {N : Nat → UInt8} (h : Kept G M top) (ho : G.Ok) (hE : G.Mine E) (hm : ∀ x : UInt64, E.O x → N x.toNat = M x.toNat) : Kept G N top := by
  have k : ∀ y, G.H y ∨ G.In y → N y = M y := fun y hy => by
    have lt : y < 2 ^ 64 := by
      rcases hy with q | q | q
      · have := (ho.cov y q).2; have := ho.bm.pe; omega
      · exact Nat.lt_trans q.2 ho.bm.b
      · exact Nat.lt_trans q.2 ho.bm.c
    have := hm _ (hE y hy); rwa [on lt] at this
  exact h.congr ho (fun y hy => k y (.inr hy)) fun y hy => k y (.inl hy)

/-- **What a collection asks of the marks** (`Rcx.Ok.wf`), from the memory the program calls it with; `hx`: the words the entry writes are in no bitmap and not in the heap. -/
theorem EntB.wf {C : Rcx} {m0 : A64proof.A} {t : UInt64} (E : EntB C m0 t C.M0) (ho : C.G.Ok) (hx : ∀ i, i < 40 → ∀ y, Bw (C.ea i) y → ¬ C.G.H y ∧ ¬ C.G.In y)
    (h : Kept C.G m0.mem C.top) : Wf C.G C.M0 C.top :=
  (h.congr ho (fun y hy => E.em.fr y fun i hi q => (hx i hi y q).2 hy) fun y hy => E.em.fr y fun i hi q => (hx i hi y q).1 hy).wf

/-- The config words, at a call of the collector. -/
theorem Ent.cfgs {C : Rcx} {m0 : A64proof.A} {t : UInt64} (E : Ent C m0 t) (hb : C.G.b ≠ 0) (hc : C.G.c ≠ 0) : Cfgs m0.mem C.G :=
  have n : ∀ {x : UInt64} {a : Nat}, x.toNat = a → a ≠ 0 → x ≠ 0 := fun h h0 e => h0 (by rw [← h, e]; rfl)
  ⟨E.pb, E.b, E.c, n E.b hb, n E.c hc⟩

/-- **After a collection** the program can go on: the space that has been filled is as asked, up to its allocation pointer. -/
theorem Swept.kept {C : Rcx} {m0 m : A64proof.A} {ρ : UInt64 → UInt64} {q : Nat → Nat} {p : Nat} (h : Swept C m0 m ρ q p) (hl : C.G.la = C.G.lb) : Kept C.G.sw m.mem (m.reg 24).toNat := by
  rw [h.x24]; exact h.mv.wf hl
end
end A64proof.Gcr
