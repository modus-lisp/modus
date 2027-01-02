import Mvmproof.Proofs.CollBareTab

/-!
# A run of the hosted collector is one of the kernel's

`SmD.Ok.run`: what `SmD.Ok` checks is so.
-/
namespace Mvmproof

section
open Gcp
variable {ρ : Vl} {o : Nat}

/-- The kernel's run has the same words, but that an offset of the hosted piece is one of the collector's. -/
def Vl.bare [Gca] (ρ : Vl) : Vl := { ρ with x := fun i => if 4096 ≤ i then UInt64.ofNat (gcA + (i - 4096)) else ρ.x i }

theorem Vl.bare_ge [Gca] {i : Nat} (h : 4096 ≤ i) : ρ.bare.x i = UInt64.ofNat (gcA + (i - 4096)) := ite_eq_left h
theorem Vl.bare_x [Gca] (k : Nat) : ρ.bare.x (4096 + k) = UInt64.ofNat (gcA + k) := by
  rw [Vl.bare_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- What is known of the kernel: its FS base is 0, and so are the words that only the hosted build writes. -/
structure Vl.Kb [Gca] (ρ : Vl) (o : Nat) : Prop where
  fs : ρ.x 41 = 0
  zw : ∀ p ∈ zw, readZ (ρ.m 0) p.1 p.2 = 0
  at_ : ∀ k, ρ.x (4096 + k) = UInt64.ofNat (gcA + phi (o + k))

variable [Gca]
theorem Ex.trP_ok (h : ρ.Kb o) (e : Ex) : (e.trP o).1.w ρ.bare = e.w ρ ∧ (e.trP o).2.mm ρ.bare = e.mm ρ := by
  induction e with
  | x i =>
    refine ⟨?_, rfl⟩
    show (if i = 41 then Ex.k 0 else if 4096 ≤ i then _ else _).w _ = _
    split
    · rename_i e; subst e; exact h.fs.symm
    · split
      · rename_i e
        have a := h.at_ (i - 4096); rw [show 4096 + (i - 4096) = i by omega] at a
        rw [Ex.w_x, Ex.w_x, a]
        exact Vl.bare_x _
      · rename_i e; show (if 4096 ≤ i then _ else _) = _; rw [ite_eq_right e]; rfl
  | k w => exact ⟨rfl, rfl⟩
  | gs => exact ⟨rfl, rfl⟩
  | add a b ia ib => exact ⟨by show (Ex.add' _ _).w _ = _; rw [Ex.w_add', ia.1, ib.1]; rfl, rfl⟩
  | sub a b ia ib => exact ⟨by show (Ex.sub _ _).w _ = _; rw [Ex.w_sub, ia.1, ib.1]; rfl, rfl⟩
  | and a b ia ib => exact ⟨by show (Ex.and' _ _).w _ = _; rw [Ex.w_and', ia.1, ib.1]; rfl, rfl⟩
  | or a b ia ib => exact ⟨by show (Ex.or' _ _).w _ = _; rw [Ex.w_or', ia.1, ib.1]; rfl, rfl⟩
  | xor a b ia ib => exact ⟨by show (Ex.xor _ _).w _ = _; rw [Ex.w_xor, ia.1, ib.1]; rfl, rfl⟩
  | shl a n ia => exact ⟨by
      have e := ia.1
      show (match (a.trP o).1 with | .k 0 => Ex.k 0 | a => Ex.shl a n).w _ = _
      rw [Ex.w_shl, ← e]; split
      · rename_i e'; rw [e']; exact (UInt64.zero_shiftLeft (a := UInt64.ofNat n &&& 63)).symm
      · rfl, rfl⟩
  | shr a n ia => exact ⟨by
      have e := ia.1
      show (match (a.trP o).1 with | .k 0 => Ex.k 0 | a => Ex.shr a n).w _ = _
      rw [Ex.w_shr, ← e]; split
      · rename_i e'; rw [e']; exact (UInt64.zero_shiftRight (a := UInt64.ofNat n &&& 63)).symm
      · rfl, rfl⟩
  | sar a n ia => exact ⟨by show (Ex.sar _ _).w _ = _; rw [Ex.w_sar, ia.1]; rfl, rfl⟩
  | bts a i ia ii => exact ⟨by show (Ex.bts _ _).w _ = _; rw [Ex.w_bts, ia.1, ii.1]; rfl, rfl⟩
  | ld m a n im ia => exact ⟨by
      have e1 := im.2; have e2 := ia.1
      show (match (m.trP o).2, (a.trP o).1 with | .mem 0, .k w => if Gcp.zw.contains (w, n) then Ex.k 0 else .ld (.mem 0) (.k w) n | m, a => .ld m a n).w _ = _
      rw [Ex.w_ld, ← e1, ← e2]; split
      · rename_i e3 e4; rw [e3, e4]; split
        · rename_i c; exact (h.zw _ (List.contains_iff_mem.mp c)).symm
        · rfl
      · rfl, rfl⟩
  | mem i => exact ⟨rfl, rfl⟩
  | wr m a v n im ia iv => exact ⟨rfl, by show (Ex.wr _ _ _ _).mm _ = _; rw [Ex.mm_wr, im.2, ia.1, iv.1]; rfl⟩
  | cp m d s n im id is in_ => exact ⟨rfl, by show (Ex.cp _ _ _ _).mm _ = _; rw [Ex.mm_cp, im.2, id.1, is.1, in_.1]; rfl⟩
  | fl m a v n im ia iv in_ => exact ⟨rfl, by show (Ex.fl _ _ _ _).mm _ = _; rw [Ex.mm_fl, im.2, ia.1, iv.1, in_.1]; rfl⟩
  | fb m a v n im ia iv in_ => exact ⟨rfl, by show (Ex.fb _ _ _ _).mm _ = _; rw [Ex.mm_fb, im.2, ia.1, iv.1, in_.1]; rfl⟩
theorem Ex.tr_ok (h : ρ.Kb o) (e : Ex) : (e.tr o).w ρ.bare = e.w ρ := (e.trP_ok h).1
theorem Ex.trM_ok (h : ρ.Kb o) (e : Ex) : (e.trM o).mm ρ.bare = e.mm ρ := (e.trP_ok h).2

theorem Qn.tr_ok (h : ρ.Kb o) (q : Qn) : (q.tr o).val ρ.bare = q.val ρ := by
  cases q <;> (unfold Qn.tr Qn.val; dsimp only; rw [Ex.tr_ok h, Ex.tr_ok h])

variable [Oth] {sp : UInt64} {cap : Nat}
theorem Cn.tr_ok (h : ρ.Kb o) (c : Cn) : (c.tr o).holds ρ.bare sp cap = c.holds ρ sp cap := by
  cases c <;> (unfold Cn.tr Cn.holds; dsimp only; repeat first | rw [Qn.tr_ok h] | rw [Ex.tr_ok h])

theorem Cn.cant_ok {c : Cn} (h : c.cant = true) : ¬ c.holds ρ sp cap := by
  unfold Cn.cant at h
  split at h
  · split at h
    · rename_i q b _ c hc
      intro k
      have k : q.val ρ = b := k
      rw [Qn.now_ok hc] at k; subst k; simp at h
    · cases h
  · cases h

omit [Oth] in
theorem map_tr (h : ρ.Kb o) (l : List Ex) : (l.map (·.tr o)).map (·.w ρ.bare) = l.map (·.w ρ) := by
  rw [List.map_map]; exact List.map_congr_left fun e _ => e.tr_ok h

omit [Gca] [Oth] in
theorem Cs.tr_g (s : Cs) {p : Nat} (hp : p < s.r.length) : (s.tr o).g p = (s.g p).tr o := by
  show (s.r.map (·.tr o)).getD p _ = (s.r.getD p _).tr o
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp]; rfl

variable {m : X} {s s' : Cs}
/-- The state of the hosted piece is the kernel's, as the kernel's symbols say it. -/
theorem CxAt.tr (h : ρ.Kb o) (H : CxAt ρ sp cap s m) : CxAt ρ.bare sp cap (s.tr o) m := by
  refine ⟨?_, fun p h1 h2 => ?_, by rw [← H.len]; exact List.length_map _, FgOk.none, H.fs⟩
  · show Stk sp ((s.m.trM o).mm _) cap ((s.st.map _).map _) m
    rw [Ex.trM_ok h, map_tr h]; exact H.stk
  · rw [Cs.tr_g _ (by rw [H.len]; exact h1), Ex.tr_ok h]; exact H.reg p h1 h2
/-- And back: `t` is the kernel's state. -/
theorem CxAt.rt (h : ρ.Kb o) {t : Cs} (ht : t.sm (s.tr o)) (hl : s.r.length = 16) (H : CxAt ρ.bare sp cap t m) : CxAt ρ sp cap { s with fl := none } m := by
  obtain ⟨h1, h2, h3⟩ := ht
  refine ⟨?_, fun p k1 k2 => ?_, hl, FgOk.none, H.fs⟩
  · have := H.stk; rw [h2, h3] at this
    have this : Stk sp ((s.m.trM o).mm _) cap ((s.st.map _).map _) m := this
    rwa [Ex.trM_ok h, map_tr h] at this
  · have e : t.g p = (s.tr o).g p := by
      have q := congrArg (fun l : List Ex => l.getD p (.k 0)) h1
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm k2), List.getElem?_set_ne (Ne.symm k2)] at q
      unfold Cs.g; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]; exact q
    rw [H.reg p k1 k2, e, Cs.tr_g _ (by rw [hl]; exact k1), Ex.tr_ok h]; rfl

omit [Gca] [Oth] in
theorem mem_ix {α : Type} {l : List α} : ∀ {ix : List Nat} {c : α}, c ∈ ix.filterMap (l[·]?) → c ∈ l := fun h => by
  obtain ⟨i, _, e⟩ := List.mem_filterMap.mp h; exact List.mem_of_getElem? e

variable {code : List UInt8} {base : Nat}
/-- **A run of a hosted piece at offset `o`, where the kernel has it.** -/
theorem Gcp.SmD.Ok.run {d : SmD} {pc : Nat} {r : Nat × Cs × List Cn} (hb : d.Ok o cap pc s r) (hT : RtAt code base gcA colB) (hF : Fit sp cap) (h4 : ρ.x 4 = sp) (h : ρ.Kb o)
    (hm : m.rip = gcA + phi (o + pc)) (H : CxAt ρ sp cap s m) (hcs : ∀ c ∈ r.2.2, c.holds ρ sp cap) :
    Rch code base (fun m' => m'.rip = gcA + phi (o + r.1) ∧ CxAt ρ sp cap { r.2.1 with fl := none } m') m := by
  have hct : ∀ c ∈ d.ct, c.holds ρ.bare sp cap := fun c hc => by
    rw [← hb.ct] at hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc; rw [Cn.tr_ok h]; exact hcs d hd
  have H' := H.tr h
  have k := hb.ok
  split at k
  · obtain ⟨c, hc, k⟩ := List.any_eq_true.mp k
    exact absurd (hct c hc) (Cn.cant_ok k)
  · obtain ⟨e1, e2, e3, e4, k⟩ := k
    rw [e3] at H'
    split at k
    · obtain ⟨k1, k2⟩ := k
      exact .done ⟨by rw [e2, ← k1, ← e1]; exact hm, H'.rt h (by rw [e4]; exact k2) hb.ln⟩
    · obtain ⟨hg, k2, k3⟩ := k
      unfold Cs.goes at hg
      obtain ⟨t0, ht, e⟩ := Option.map_eq_some_iff.mp hg
      have tl := from_tail (Tail.start hT.ok) ht
      rw [Nat.zero_add] at tl
      have := run_ok (ρ := ρ.bare) hT hF h4 Vl.bare_x 4000 _ t0 d.s _ m tl (by rw [hm, e1]) H' (by rw [e]; exact fun c hc => hct c (mem_ix (by rw [k3]; exact hc)))
      rw [e] at this
      exact this.mono fun m' ⟨h1, h2⟩ => ⟨by rw [e2]; exact h1, h2.rt h (by rw [e4]; exact k2) hb.ln⟩
end

/-! ## Either build -/

namespace Gcp
/-- Where the code is that the hosted collector has at `a`. -/
def loc [Gca] (a : Nat) : Nat := if bareM then gcA + phi (a - gcA) else a

/-- The bytes of the words that only the hosted build writes. -/
def Zb (y : Nat) : Prop := ∃ p ∈ zw, p.1.toNat ≤ y ∧ y < p.1.toNat + p.2

/-- **The piece `T` of the collector is at `A`**, `o` bytes into it: its bytes are there; or this is the kernel, and its collector is. -/
def CAt [Gca] (code : List UInt8) (base A : Nat) (o : Option Nat) (T : Rt) : Prop :=
  if bareM then ∃ o', o = some o' ∧ A = gcA + o' ∧ RtAt code base gcA colB else RtAt code base A T

section
variable [Gca] {code : List UInt8} {base A : Nat} {o : Option Nat} {T : Rt}
theorem loc_h (h : bareM = false) (a : Nat) : loc a = a := by unfold loc; rw [h]; rfl
theorem loc_b (h : bareM = true) (o pc : Nat) : loc (gcA + o + pc) = gcA + phi (o + pc) := by
  unfold loc; rw [ite_eq_left h, Nat.add_assoc, Nat.add_sub_cancel_left]
theorem CAt.h (hT : CAt code base A o T) (h : bareM = false) : RtAt code base A T := by unfold CAt at hT; rwa [h] at hT
theorem CAt.b (hT : CAt code base A o T) (h : bareM = true) : ∃ o', o = some o' ∧ A = gcA + o' ∧ RtAt code base gcA colB := by unfold CAt at hT; rwa [ite_eq_left h] at hT
theorem _root_.Mvmproof.RtAt.c (hT : RtAt code base A T) (h : bareM = false) : CAt code base A o T := by unfold CAt; rw [h]; exact hT

/-- In the hosted build, without the place. -/
theorem CAt.no (hT : CAt code base A o T) (h : bareM = false) : CAt code base A none T := (hT.h h).c h

/-- A piece that the kernel does not have. -/
theorem CAt.hb (hT : CAt code base A none T) : bareM = false := by
  cases hb : bareM with
  | false => rfl
  | true => obtain ⟨_, e, _⟩ := hT.b hb; exact nomatch e
theorem CAt.rt (hT : CAt code base A none T) : RtAt code base A T := hT.h hT.hb

/-- No place in the collector's code is past its end. -/
def phiOk (N a : Nat) : List (Nat × Nat × Bool) → Bool
  | [] => true
  | (h, b, mv) :: l => decide (b ≤ N) && (match l with | [] => !mv || decide (b + (a - h) ≤ N) | (h', _, _) :: _ => !mv || decide (b + (h' - h) ≤ N + 1)) && phiOk N a l
omit [Gca] in
theorem phi_go {N top a : Nat} (ha : a ≤ top) : ∀ (l : List (Nat × Nat × Bool)) (r : Nat), phiOk N top l = true → (r ≤ N ∨ ∃ e l', l = e :: l' ∧ e.1 ≤ a) → phi.go a l r ≤ N
  | [], r, _, h => h.elim id fun ⟨_, _, e, _⟩ => nomatch e
  | (h, b, mv) :: l, r, hk, hr => by
    unfold phiOk at hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨k1, k2⟩, k3⟩ := hk
    unfold phi.go
    split
    · rename_i hl
      refine phi_go ha l _ k3 ?_
      cases mv with
      | false => exact .inl k1
      | true =>
        cases l with
        | nil => simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at k2; exact .inl (by show b + _ ≤ _; omega)
        | cons e l =>
          simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at k2
          by_cases q : e.1 ≤ a
          · exact .inr ⟨_, _, rfl, q⟩
          · exact .inl (by show b + _ ≤ _; omega)
    · rename_i hl
      exact hr.elim id fun ⟨_, _, e, q⟩ => by cases e; exact absurd q hl
theorem phi_le {a : Nat} (h : a ≤ 11942) : phi a ≤ 6730 := phi_go (top := 11942) h phiL 0 (by decide +kernel) (.inl (Nat.zero_le _))

/-- A place in a piece is an address. -/
theorem CAt.lt (hT : CAt code base A o T) {pc : Nat} (h1 : pc ≤ T.bytes.length := by decide +kernel) (h2 : o.all (· + pc ≤ 11942) = true := by decide) : loc (A + pc) < 2 ^ 64 := by
  cases hb : bareM with
  | false => have := (hT.h hb).top; rw [loc_h hb]; omega
  | true =>
    obtain ⟨o', rfl, rfl, k⟩ := hT.b hb
    have := k.top
    have e : colB.bytes.length = 6730 := by decide +kernel
    rw [e] at this
    rw [loc_b hb]; have := phi_le (a := o' + pc) (by simpa using h2); omega

/-- A `ret` of the piece. -/
theorem CAt.ret (hT : CAt code base A o T) {pc : Nat} (h : ∃ t, Rt.from T pc = some (([0xc3], .ret) :: t)) (h' : ∀ o', o = some o' → ∃ t, Rt.from colB (phi (o' + pc)) = some (([0xc3], .ret) :: t)) :
    base ≤ loc (A + pc) ∧ fetch (loc (A + pc)) (code.drop (loc (A + pc) - base)) = some (.ret, 1) := by
  have F : ∀ {A pc : Nat} {T : Rt}, RtAt code base A T → (∃ t, Rt.from T pc = some (([0xc3], .ret) :: t)) → base ≤ A + pc ∧ fetch (A + pc) (code.drop (A + pc - base)) = some (.ret, 1) := by
    intro A pc T hT ⟨t, ht⟩
    have tl := from_tail (Tail.start hT.ok) ht
    rw [Nat.zero_add] at tl
    exact ⟨Nat.le_trans hT.ge (Nat.le_add_right _ _), tl.fetch hT⟩
  cases hb : bareM with
  | false => rw [loc_h hb]; exact F (hT.h hb) h
  | true =>
    obtain ⟨o', e, rfl, k⟩ := hT.b hb
    rw [loc_b hb]; exact F k (h' o' e)

variable [Oth] {sp : UInt64} {cap : Nat} {m : X} {ρ : Vl}
theorem zb_read {M : Nat → UInt8} (h : ∀ y, Zb y → M y = 0) : ∀ p ∈ zw, readZ M p.1 p.2 = 0 := fun p hp => by
  have a : ∀ i : Nat, i < p.2 → M (p.1 + i.toUInt64).toNat = 0 := fun i hi => h _ ⟨p, hp, by
    have : ∀ p ∈ zw, p.1.toNat + 8 < 2 ^ 64 ∧ p.2 ≤ 8 := by decide
    have := this p hp
    have e : i.toUInt64.toNat = i := toU (by omega)
    rw [UInt64.toNat_add, e]; omega⟩
  have e : readZ M p.1 p.2 = readZ (fun _ => 0) p.1 p.2 := readZ_agree a
  rw [e]; clear a e; revert p; decide

/-- **A run of a piece, in either build.** -/
theorem goes_run {stop : List Nat} {pc pc' : Nat} {s0 s' : Cs} {or : List Bool} {cs : List Cn} (hg : Goes o T cap stop pc s0 or (pc', s', cs))
    (hT : CAt code base A o T) (hF : Fit sp cap) (h4 : ρ.x 4 = sp) (hA : ∀ k, ρ.x (4096 + k) = UInt64.ofNat (loc (A + k))) (hz : bareM = true → ρ.x 41 = 0 ∧ ∀ y, Zb y → ρ.m 0 y = 0)
    (hm : m.rip = loc (A + pc)) (H : CxAt ρ sp cap s0 m) (hcs : ∀ c ∈ cs, c.holds ρ sp cap) :
    Rch code base (fun m' => m'.rip = loc (A + pc') ∧ CxAt ρ sp cap { s' with fl := none } m') m := by
  cases hb : bareM with
  | false =>
    have hT := hT.h hb
    have hg := hg.1
    unfold Cs.goes at hg
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.mp hg
    have tl := from_tail (Tail.start hT.ok) ht
    rw [Nat.zero_add] at tl
    have := run_ok hT hF h4 (fun k => by rw [hA, loc_h hb]) (stop := stop) 4000 pc t s0 or m tl (by rw [hm, loc_h hb]) H (by rw [e]; exact hcs)
    rw [e] at this
    exact this.mono fun m' ⟨h1, h2⟩ => ⟨by rw [loc_h hb]; exact h1, h2.stk, h2.reg, h2.len, FgOk.none, h2.fs⟩
  | true =>
    obtain ⟨o', rfl, rfl, k⟩ := hT.b hb
    obtain ⟨d, hd⟩ := hg.2
    have K : ρ.Kb o' := ⟨(hz hb).1, zb_read (hz hb).2, fun k => by rw [hA, loc_b hb]⟩
    rw [loc_b hb]; rw [loc_b hb] at hm
    exact hd.run k hF h4 K hm H hcs
end
end Gcp
end Mvmproof
