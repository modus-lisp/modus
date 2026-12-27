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

/-- **A call of `scan_word`**: perhaps one more copy (`M1`), then the word at `c` is what it becomes. -/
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
  | @copy x n k h hf hP hz =>
    have h0 := (hI.isp hw ho).mp h
    obtain ⟨-, e, hn⟩ := hI.fresh hw ho h (hR x k h0) hf
    have en : n = szs M0 x k := by
      have := congrArg UInt64.toNat (hz.symm.trans e)
      rw [on (by have := (hP.top ho).2; omega), on (by unfold szs; exact toNat_lt64 _)] at this; exact this
    have C := cpM_ok hA ho hP k
    exact ⟨[⟨x, p, n, k⟩], cpM k M x p n, _, hI.copy hw ho h0.sta (hR x k h0) hn en C, fun o h' => by cases List.mem_singleton.mp h'; exact Nat.le_refl _,
      .inr ⟨⟨x, p, n, k⟩, List.mem_append_right _ (.head _), h0, rfl⟩, rfl, C.ag hP, Nat.le_add_right _ _⟩
end
end Mvmproof.Gcp
