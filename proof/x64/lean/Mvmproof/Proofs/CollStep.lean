import Mvmproof.Proofs.CollInv

/-!
# What a call of `scan_word` does to the copies
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca]

section
variable {G : Geo} {M0 M M' : Nat → UInt8} {top p p' : Nat} {L : List Ob} {S : Nat → Prop}

/-- A word written where it is. -/
theorem wr_self {M : Nat → UInt8} {a : Nat} (ha : a + 8 ≤ 2 ^ 64) : write64 M (UInt64.ofNat a) (read64 M (UInt64.ofNat a)) = M := by
  funext b
  by_cases h : a ≤ b ∧ b < a + 8
  · have h1 := read64_b M (UInt64.ofNat a) (i := b - a) (by omega)
    have h2 := read64_b (write64 M (UInt64.ofNat a) (read64 M (UInt64.ofNat a))) (UInt64.ofNat a) (i := b - a) (by omega)
    rw [read64_write64] at h2
    have e : (UInt64.ofNat a + UInt64.ofNat (b - a)).toNat = b := by rw [← UInt64.ofNat_add, on (by omega)]; omega
    rw [e] at h1 h2
    exact h2.symm.trans h1
  · by_cases hb : b < 2 ^ 64
    · exact wr_other ha hb (by omega)
    · rw [write64_eq_writeN]; exact ite_eq_right fun q => hb q.2

/-- A first word that says where the copy is, says the place of one of `L`. -/
theorem Inv.fw_in (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) {x : Nat} {k : Bool} (h : Sta G M0 x k) (hf : Fw G (UInt64.ofNat p) (read64 M (UInt64.ofNat x))) : ∃ o ∈ L, o.x = x := by
  apply Classical.byContradiction; intro q
  have hn : ∀ o ∈ L, o.x ≠ x := fun o ho e => q ⟨o, ho, e⟩
  have big := hw.big h
  have e := hI.rawW hw ho h hn (i := 0) (by omega)
  rw [Nat.mul_zero, Nat.add_zero] at e
  rw [e] at hf
  have pt := hI.pte hw ho
  have tl := hw.lt
  obtain ⟨blo, bhi, -, -⟩ := ho.lim
  have al := ho.al
  have ne := ho.ne
  have n := hw.fw x k h hf.1
  rcases hf.2 with ⟨a, b⟩ | ⟨a, b⟩
  · rw [UInt64.le_iff_toNat_le, on (by omega), hi60] at a
    rw [UInt64.lt_iff_toNat_lt, on (by omega), hi60] at b
    exact n.1 ⟨by omega, by omega⟩
  · rw [UInt64.le_iff_toNat_le, on (by omega), hi60] at a
    rw [UInt64.lt_iff_toNat_lt, on (by omega), hi60] at b
    exact n.2 ⟨by omega, by omega⟩

/-- And those of `L` do. -/
theorem Inv.fw_of (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) {o : Ob} (h : o ∈ L) : Fw G (UInt64.ofNat p) (read64 M (UInt64.ofNat o.x)) := by
  have f := (hI.facts ho).2.1 o h
  have pt := hI.pte hw ho
  have tl := hw.lt
  rw [hI.fwd o h]
  have e : (UInt64.ofNat (o.q + 15)).toNat = o.q + 15 := on (by omega)
  refine ⟨UInt64.toNat_inj.mp (by rw [low4, e]; show _ = 15; omega), .inl ⟨?_, ?_⟩⟩
  · rw [UInt64.le_iff_toNat_le, on (by omega), hi60, e]; omega
  · rw [UInt64.lt_iff_toNat_lt, on (by omega), hi60, e]; omega

/-- What `sw_ok` asks of an object that has been copied. -/
theorem Inv.seen (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) {w : UInt64} {x : Nat} {k : Bool} (h : Isp G M w x k) (hf : Fw G (UInt64.ofNat p) (read64 M (UInt64.ofNat x))) :
    ∃ y, read64 M (UInt64.ofNat x) = UInt64.ofNat (y + 15) ∧ y % 16 = 0 ∧ G.ts ≤ y ∧ y < p := by
  obtain ⟨o, h1, rfl⟩ := hI.fw_in hw ho ((hI.isp hw ho).mp h).sta hf
  have f := (hI.facts ho).2.1 o h1
  exact ⟨o.q, hI.fwd o h1, f.1, f.2.2.1, by omega⟩

/-- What it asks of one that has not. -/
theorem Inv.fresh (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) {w : UInt64} {x : Nat} {k : Bool} (h : Isp G M w x k) (hP : G.P x k) (hf : ¬ Fw G (UInt64.ofNat p) (read64 M (UInt64.ofNat x))) :
    Plc G x p (szs M0 x k) ∧ osz k (read64 M (UInt64.ofNat x)) = UInt64.ofNat (szs M0 x k) ∧ ∀ o ∈ L, o.x ≠ x := by
  have s := ((hI.isp hw ho).mp h).sta
  have hn : ∀ o ∈ L, o.x ≠ x := fun o h1 e => hf (by rw [← e]; exact hI.fw_of hw ho h1)
  have big := hw.big s
  have e := hI.rawW hw ho s hn (i := 0) (by omega)
  rw [Nat.mul_zero, Nat.add_zero] at e
  have f := hI.facts ho
  have b := hw.obj x k s
  have ht := hw.hi
  -- the list with it
  have pt : p + szs M0 x k ≤ G.te := hw.room _ _ ⟨hI.lay.snoc (o := ⟨x, p, szs M0 x k, k⟩) rfl b.1,
    fun o h' => by
      rcases List.mem_append.mp h' with h' | h'
      · exact hI.src o h'
      · cases List.mem_singleton.mp h'; exact ⟨s, rfl⟩,
    List.pairwise_append.mpr ⟨hI.nd, List.pairwise_singleton _ _, fun a ha b hb => by cases List.mem_singleton.mp hb; exact hn a ha⟩,
    fun o h' => by
      rcases List.mem_append.mp h' with h' | h'
      · exact hI.ins o h'
      · cases List.mem_singleton.mp h'; exact hP⟩
  refine ⟨⟨s.al, f.1, szs16 _ _ _, b.1, ?_, f.2.2, pt⟩, ?_, hn⟩
  · have := b.2; omega
  · rw [e]; exact UInt64.ofNat_toNat.symm

theorem Ag.bm (ho : G.Ok) (h : Ag G M M') (hA : G.toBm.At M) : G.toBm.At M' :=
  ⟨(h.low8 ho (by decide) (by decide)).trans hA.pb, (h.low8 ho (by decide) (by decide)).trans hA.b, by rw [h.low8 ho (by decide) (by decide), h.low8 ho (by decide) (by decide)]; exact hA.c⟩

/-- What is so while `copy_object` goes along a list: the copies made so far, the last of them that of a cons. -/
def Lst (G : Geo) (M0 : Nat → UInt8) (S : Nat → Prop) (M : Nat → UInt8) (p : Nat) : Prop := ∃ L, Inv G M0 L S p M ∧ ∃ o ∈ L, o.k = true ∧ o.q + 16 = p

/-- One object copied. -/
theorem Inv.more (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) (hA : G.toBm.At M) {w : UInt64} {x : Nat} {k : Bool} (h : Isp G M w x k) (hP : G.P x k) (hf : ¬ Fw G (UInt64.ofNat p) (read64 M (UInt64.ofNat x))) :
    Plc G x p (szs M0 x k) ∧ Inv G M0 (L ++ [⟨x, p, szs M0 x k, k⟩]) S (p + szs M0 x k) (cpM k M x p (szs M0 x k)) := by
  obtain ⟨h1, -, hn⟩ := hI.fresh hw ho h hP hf
  exact ⟨h1, hI.copy hw ho ((hI.isp hw ho).mp h).sta hP hn rfl (cpM_ok hA ho h1 k)⟩

/-- **The next cons of a list**: its CDR's object is copied behind it, and the CDR says so. -/
theorem Inv.link (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) (hA : G.toBm.At M) {o : Ob} (h : o ∈ L) (ok : o.k = true) (oq : o.q + 16 = p) {x : Nat} (hx : Isp G M (read64 M (UInt64.ofNat (p - 8))) x true)
    (hf : ¬ Fw G (UInt64.ofNat p) (read64 M (UInt64.ofNat x))) :
    Plc G x p 16 ∧ Inv G M0 (L ++ [⟨x, p, 16, true⟩]) S (p + 16) (write64 (cpM true M x p 16) (UInt64.ofNat (p - 8)) (UInt64.ofNat (p + 1))) := by
  have so := hI.src o h
  have on_ : o.n = 16 := by rw [so.2, ok]; rfl
  have e8 : p - 8 = o.q + 8 * 1 := by omega
  rw [e8] at hx ⊢
  have h0 := (hI.again hw ho h (i := 1) (by omega)).1 x true ((hI.isp hw ho).mp hx)
  have hP : G.P x true := hw.cl o.x o.k so.1 (hI.ins o h) (fun q => by rw [ok] at q; cases q) 1 (by rw [← so.2]; omega) x true h0
  have ⟨h1, h2⟩ := hI.more hw ho hA hx hP hf
  exact ⟨h1, h2.put (S' := S) hw ho (List.mem_append_left _ h) (by omega) (.inr ⟨⟨x, p, 16, true⟩, List.mem_append_right _ (.head _), h0, rfl⟩) (fun _ _ => .rfl) (.inr ok)⟩

theorem Lst.chk (hw : Wf G M0 top) (ho : G.Ok) : Chk G (Lst G M0 S) := by
  refine ⟨fun {M p} ⟨L, hI, o, h, _, oq⟩ => ?_, fun {M p x} ⟨L, hI, o, h, ok, oq⟩ hA hx hf => ?_⟩
  · have := (hI.facts ho).2.1 o h
    exact ⟨by omega, hI.pte hw ho⟩
  · have ⟨h1, h2⟩ := hI.link hw ho hA h ok oq hx hf
    exact ⟨h1, _, h2, _, List.mem_append_right _ (.head _), rfl, rfl⟩

/-- What `sw_ok` asks of a cons's copy. -/
theorem Inv.lst (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) (hA : G.toBm.At M) {w : UInt64} {x : Nat} (h : Isp G M w x true) (hP : G.P x true) (hf : ¬ Fw G (UInt64.ofNat p) (read64 M (UInt64.ofNat x))) :
    Lst G M0 S (cpM true M x p 16) (p + 16) :=
  ⟨_, (hI.more hw ho hA h hP hf).2, _, List.mem_append_right _ (.head _), rfl, rfl⟩

/-- **Along a list**: some more copies. -/
theorem Inv.chain (hw : Wf G M0 top) (ho : G.Ok) (hC : Chn G M p M' p') : ∀ {L}, Inv G M0 L S p M → G.toBm.At M → (∃ o ∈ L, o.k = true ∧ o.q + 16 = p) →
    ∃ L1, Inv G M0 (L ++ L1) S p' M' ∧ (∀ o ∈ L1, p ≤ o.q) ∧ Ag G M M' ∧ p ≤ p' := by
  induction hC with
  | stop => exact fun hI _ _ => ⟨[], by rw [List.append_nil]; exact hI, nofun, fun _ _ _ _ => rfl, Nat.le_refl _⟩
  | @next M p M' p' x hx hf hP _ ih =>
    intro L hI hA ⟨o, h, ok, oq⟩
    have h2 := (hI.link hw ho hA h ok oq hx hf).2
    have a := Ag.next hA ho hP (by have := (hI.facts ho).2.1 o h; omega) (UInt64.ofNat (p + 1))
    obtain ⟨L1, a1, a2, a3, a4⟩ := ih h2 (a.bm ho hA) ⟨_, List.mem_append_right _ (.head _), rfl, rfl⟩
    refine ⟨⟨x, p, 16, true⟩ :: L1, by rw [List.append_assoc] at a1; exact a1, fun o h => ?_, a.tr a3, by omega⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_refl _
    · have := a2 o h; omega

/-- **A call of `scan_word`**: perhaps some more copies (`M1`), then the word at `c` is what it becomes. -/
theorem Inv.scan (hI : Inv G M0 L S p M) (hw : Wf G M0 top) (ho : G.Ok) (hA : G.toBm.At M) {c : Nat} (hc : c + 8 ≤ 2 ^ 64) (hR : ∀ x k, Isp G M0 (read64 M (UInt64.ofNat c)) x k → G.P x k) (hS : Scan G M p c M' p') :
    ∃ L1 M1 v, Inv G M0 (L ++ L1) S p' M1 ∧ (∀ o ∈ L1, p ≤ o.q) ∧ Sc G M0 (L ++ L1) (read64 M (UInt64.ofNat c)) v ∧ M' = write64 M1 (UInt64.ofNat c) v ∧ Ag G M M1 ∧ p ≤ p' := by
  cases hS with
  | stay h =>
    refine ⟨[], M, _, by rw [List.append_nil]; exact hI, nofun, .inl ⟨fun x k q => h x k ((hI.isp hw ho).mpr q), rfl⟩, (wr_self hc).symm, fun _ _ _ _ => rfl, Nat.le_refl _⟩
  | @seen x y k h e y16 y1 y2 =>
    have h0 := (hI.isp hw ho).mp h
    have pt := hI.pte hw ho
    have tl := hw.lt
    have al := ho.al
    have hf : Fw G (UInt64.ofNat p) (read64 M (UInt64.ofNat x)) := by
      have e' : (UInt64.ofNat (y + 15)).toNat = y + 15 := on (by omega)
      rw [e]
      refine ⟨UInt64.toNat_inj.mp (by rw [low4, e']; show _ = 15; omega), .inl ⟨?_, ?_⟩⟩
      · rw [UInt64.le_iff_toNat_le, on (by omega), hi60, e']; omega
      · rw [UInt64.lt_iff_toNat_lt, on (by omega), hi60, e']; omega
    obtain ⟨o, h1, rfl⟩ := hI.fw_in hw ho h0.sta hf
    have f := (hI.facts ho).2.1 o h1
    have ey : o.q = y := by
      have := congrArg UInt64.toNat ((hI.fwd o h1).symm.trans e)
      rw [on (by omega), on (by omega)] at this; omega
    have ek : o.k = k := (hI.src o h1).1.kind.symm.trans h0.kind
    subst ey ek
    exact ⟨[], M, _, by rw [List.append_nil]; exact hI, nofun, .inr ⟨o, by rw [List.append_nil]; exact h1, h0, rfl⟩, rfl, fun _ _ _ _ => rfl, Nat.le_refl _⟩
  | @copy x n h hf hP hz =>
    have h0 := (hI.isp hw ho).mp h
    obtain ⟨-, e, hn⟩ := hI.fresh hw ho h (hR x _ h0) hf
    have en : n = szs M0 x false := by
      have := congrArg UInt64.toNat (hz.symm.trans e)
      rw [on (by have := (hP.top ho).2; omega), on (by unfold szs; exact toNat_lt64 _)] at this; exact this
    have C := cpM_ok hA ho hP false
    exact ⟨[⟨x, p, n, false⟩], cpM false M x p n, _, hI.copy hw ho h0.sta (hR x _ h0) hn en C, fun o h' => by cases List.mem_singleton.mp h'; exact Nat.le_refl _,
      .inr ⟨⟨x, p, n, false⟩, List.mem_append_right _ (.head _), h0, rfl⟩, rfl, C.ag hP, Nat.le_add_right _ _⟩
  | @list x M2 _ h hf hP hC =>
    have h0 := (hI.isp hw ho).mp h
    have h1 := (hI.more hw ho hA h (hR x _ h0) hf).2
    have a := (cpM_ok hA ho hP true).ag hP
    obtain ⟨L1, a1, a2, a3, a4⟩ := Inv.chain hw ho hC h1 (a.bm ho hA) ⟨_, List.mem_append_right _ (.head _), rfl, rfl⟩
    refine ⟨⟨x, p, 16, true⟩ :: L1, M2, _, by rw [List.append_assoc] at a1; exact a1, fun o h => ?_, .inr ⟨⟨x, p, 16, true⟩, List.mem_append_right _ (.head _), h0, rfl⟩, rfl, a.tr a3, by omega⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_refl _
    · have := a2 o h; omega
end
end Mvmproof.Gcp
