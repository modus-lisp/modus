import Mvmproof.Proofs.Thr

/-! # One instruction of the table is one of the machine's -/
namespace Mvmproof.Thr
open Mvmproof
variable [Gca]
section
variable {E : Env} {ρ : Vl} {code : List UInt8} {base A : Nat} {n n' : Nd} {m m' : X} {M M' : Nat → UInt8} {i j d : Nat} {u : UInt64} {v : Av}

theorem sp8 (x : UInt64) : x + (0 - 8) = x - 8 := by rw [UInt64.zero_sub, UInt64.sub_eq_add_neg]

/-- `m'` is at one of the places of `l`, the next instruction's offset being `pc`; the kernel was not asked. -/
def Goes (E : Env) (ρ : Vl) (A pc : Nat) (m m' : X) (l : List (Nd × List Ev)) : Prop := ∃ p ∈ l, Did E ρ A (p.1.to pc) p.2 m m' ∧ .sys ∉ p.2
variable {pc : Nat} {l : List (Nd × List Ev)}

theorem psh (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {y : Ex} {w : UInt64} (g : n.g 4 = .e y) (q : idx (y.add' (.k (0 - 8))) E.W = some i) (hv : v.is E ρ m.mem w) (h1 : m'.rip = A + pc) (h2 : Sg3 m' = Sg3 m) (h3 : m'.reg = upd m.reg 4 (m.reg 4 - 8))
    (h4 : m'.mem = write64 m.mem (m.reg 4 - 8) w) (h5 : m'.zf = m.zf) : Goes E ρ A pc m m' [((n.sto E i v).set 4 (.e (y.add' (.k (0 - 8)))), [Ev.wr i])] := by
  have a := H.reg 4 (by decide); rw [g] at a
  have a : m.reg 4 = y.w ρ := a
  obtain ⟨q1, q2⟩ := idx_w (ρ := ρ) q
  have q2 : m.reg 4 - 8 = E.w ρ i := by rw [q2, Ex.w_add', ← a]; exact (sp8 _).symm
  rw [q2] at h4
  have K := H.sto ok q1 (m' := { m with rip := A + pc, mem := m'.mem }) (f := n.f) (pc := pc) hv rfl rfl rfl h4 H.f
  have K := K.set (d := 4) (v := .e (y.add' (.k (0 - 8)))) (m' := m') (f := n.f) (pc := pc) (x := m.reg 4 - 8) (by decide) (by show _ = _; rw [Ex.w_add', ← a]; exact (sp8 _).symm) h1 h2 h3 rfl fun b hb => h5.trans (H.f b hb)
  exact didW ok q1 K h4
theorem i_push (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {r : Nat} (e : n.ins E (.push r) = some l) (h : Exec (A + pc) (.push r) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    split at e
    · rename_i y g
      obtain ⟨i, q, rfl⟩ := Option.map_eq_some_iff.mp e
      cases h
      exact psh ok H g q (H.reg r c.1) rfl rfl rfl rfl rfl
    · cases e
theorem i_pushI (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {w : UInt64} (e : n.ins E (.gc (.pushI w)) = some l) (h : Exec (A + pc) (.gc (.pushI w)) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · rename_i y g
    obtain ⟨i, q, rfl⟩ := Option.map_eq_some_iff.mp e
    cases h
    exact psh ok H g q (v := .e (.k _)) rfl rfl rfl rfl rfl rfl
  · cases e
theorem i_pop (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {r : Nat} (e : n.ins E (.pop r) = some l) (h : Exec (A + pc) (.pop r) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    split at e
    · rename_i y g
      obtain ⟨i, q, rfl⟩ := Option.map_eq_some_iff.mp e
      have a := H.reg 4 (by decide); rw [g] at a
      have a : m.reg 4 = y.w ρ := a
      obtain ⟨q1, q2⟩ := idx_w (ρ := ρ) q
      have q2 : m.reg 4 = E.w ρ i := by rw [q2, Ex.w_add', ← a]; exact (UInt64.add_zero _).symm
      cases h
      refine didL H q1 (F := fun v => (n.set 4 (.e (y.add' (.k 8)))).set r v) (fun v hv => ?_) rfl
      have K := H.set (d := 4) (v := .e (y.add' (.k 8))) (x := m.reg 4 + 8) (m' := { m with rip := A + pc, reg := upd m.reg 4 (m.reg 4 + 8) }) (f := n.f) (pc := pc) (by decide) (by show _ = _; rw [Ex.w_add', ← a]; rfl) rfl rfl rfl rfl H.f
      exact K.set (f := n.f) c.1 (x := read64 m.mem (m.reg 4)) (by rw [q2]; exact hv) rfl rfl rfl rfl H.f
    · cases e
theorem i_load (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {d b : Nat} {o : UInt64} (e : n.ins E (.load d b o) = some l) (h : Exec (A + pc) (.load d b o) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    obtain ⟨i, q, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨q1, q2⟩ := ad_ok H c.2 q
    cases h
    exact didL H q1 (F := fun v => n.set d v) (fun v hv => H.set (f := n.f) c.1 (by rw [q2]; exact hv) rfl rfl rfl rfl H.f) rfl
theorem i_loadAbs (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {d : Nat} {a : UInt64} (e : n.ins E (.loadAbs d a) = some l) (h : Exec (A + pc) (.loadAbs d a) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    obtain ⟨i, q, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨q1, q2⟩ := idx_w (ρ := ρ) q
    cases h
    exact didL H q1 (F := fun v => n.set d v) (fun v hv => H.set (f := n.f) c (by rw [q2] at hv; exact hv) rfl rfl rfl rfl H.f) rfl
theorem i_loadGs (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {d : Nat} {a : UInt64} (e : n.ins E (.loadGsAbs d a) = some l) (h : Exec (A + pc) (.loadGsAbs d a) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    obtain ⟨i, q, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨q1, q2⟩ := idx_w (ρ := ρ) q
    have q2 : E.w ρ i = m.gs + a := by rw [q2, show m.gs = ρ.z.1 from congrArg (·.2.1) H.sg]; rfl
    cases h
    exact didL H q1 (F := fun v => n.set d v) (fun v hv => H.set (f := n.f) c (by rw [q2] at hv; exact hv) rfl rfl rfl rfl H.f) rfl
theorem i_store (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {b s : Nat} {o : UInt64} (e : n.ins E (.store b o s) = some l) (h : Exec (A + pc) (.store b o s) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    obtain ⟨i, q, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨q1, q2⟩ := ad_ok H c.1 q
    cases h
    exact didW ok q1 (H.sto ok q1 (f := n.f) (H.reg s c.2) rfl rfl rfl (by rw [← q2]) H.f) (by rw [← q2])
theorem i_storeI (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {b : Nat} {o w : UInt64} (e : n.ins E (.storeI b o w) = some l) (h : Exec (A + pc) (.storeI b o w) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    obtain ⟨i, q, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨q1, q2⟩ := ad_ok H c q
    cases h
    exact didW ok q1 (H.sto ok q1 (f := n.f) (v := .e (.k w)) (x := w) rfl rfl rfl rfl (by rw [← q2]) H.f) (by rw [← q2])
theorem i_movRR (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {d s : Nat} (e : n.ins E (.movRR d s) = some l) (h : Exec (A + pc) (.movRR d s) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    cases e; cases h
    exact did0 (H.set (f := n.f) c.1 (H.reg s c.2) rfl rfl rfl rfl H.f) rfl
theorem i_movImm (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {d : Nat} {w : UInt64} (e : n.ins E (.movImm d w) = some l) (h : Exec (A + pc) (.movImm d w) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; cases e; cases h
    exact did0 (H.set (f := n.f) (v := .e (.k w)) (Classical.not_not.mp c) rfl rfl rfl rfl rfl H.f) rfl
theorem i_movImm32 (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {d : Nat} {w : UInt64} (e : n.ins E (.movImm32 d w) = some l) (h : Exec (A + pc) (.movImm32 d w) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; cases e; cases h
    exact did0 (H.set (f := n.f) (v := .e (.k w)) (Classical.not_not.mp c) rfl rfl rfl rfl rfl H.f) rfl
theorem i_movImmZ (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {d : Nat} {w : UInt32} (e : n.ins E (.movImmZ d w) = some l) (h : Exec (A + pc) (.movImmZ d w) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; cases e; cases h
    exact did0 (H.set (f := n.f) (v := .e (.k w.toUInt64)) (Classical.not_not.mp c) rfl rfl rfl rfl rfl H.f) rfl
theorem i_lea (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {d b : Nat} {o : UInt64} (e : n.ins E (.lea d b o) = some l) (h : Exec (A + pc) (.lea d b o) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    split at e
    · rename_i y g
      have a := H.reg b c.2; rw [g] at a
      have a : m.reg b = y.w ρ := a
      cases e; cases h
      exact did0 (H.set (f := n.f) (v := .e (y.add' (.k o))) c.1 (by show _ = _; rw [Ex.w_add', ← a]; rfl) rfl rfl rfl rfl H.f) rfl
    · cases e; cases h
      exact did0 (H.set (f := n.f) (v := .any) c.1 trivial rfl rfl rfl rfl H.f) rfl
theorem i_xor32 (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {d s : Nat} (e : n.ins E (.xor32 d s) = some l) (h : Exec (A + pc) (.xor32 d s) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    obtain ⟨c, rfl⟩ := c
    cases e; cases h
    exact did0 (H.set (f := none) (v := .e (.k 0)) c (by show (m.reg s ^^^ m.reg s) &&& _ = _; rw [UInt64.xor_self]; rfl) rfl rfl rfl rfl nofun) rfl
theorem i_add (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {d : Nat} {w : UInt64} (e : n.ins E (.aluImm .add d w) = some l) (h : Exec (A + pc) (.aluImm .add d w) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    split at e
    · rename_i y g
      have a := H.reg d c; rw [g] at a
      have a : m.reg d = y.w ρ := a
      cases e; cases h
      exact did0 (H.set (f := none) (v := .e (y.add' (.k w))) c (by show m.reg d + w = _; rw [Ex.w_add', ← a]; rfl) rfl rfl rfl rfl nofun) rfl
    · cases e; cases h
      exact did0 (H.set (f := none) (v := .any) c trivial rfl rfl rfl rfl nofun) rfl
theorem i_cmp (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {d : Nat} {w : UInt64} (e : n.ins E (.aluImm .cmp d w) = some l) (h : Exec (A + pc) (.aluImm .cmp d w) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    cases e
    cases h with
    | aluImm c => exact absurd rfl c
    | cmpImm => exact did0 (H.stay (f := E.is w (n.g d)) rfl rfl rfl rfl fun b hb => (cmpz _ _).trans (is_ok ok hb (H.reg d c))) rfl
theorem i_shl (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {d : Nat} {c' : UInt8} (e : n.ins E (.shImm .shl d c') = some l) (h : Exec (A + pc) (.shImm .shl d c') m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    split at e
    · rename_i y g
      have a := H.reg d c.1; rw [g] at a
      have a : m.reg d = y.w ρ := a
      cases e; cases h
      refine did0 (H.set (f := none) (v := .e (.shl y c'.toNat)) c.1 ?_ rfl rfl rfl rfl nofun) rfl
      show Sh.val .shl _ _ = _
      rw [Ex.w_shl, ← a]
      show m.reg d <<< (c'.toUInt64 &&& 63) = _
      rw [show c'.toUInt64 = UInt64.ofNat c'.toNat from by apply UInt64.toNat_inj.mp; rw [UInt8.toNat_toUInt64, UInt64.toNat_ofNat']; have := c'.toNat_lt; omega]
    · cases e; cases h
      exact did0 (H.set (f := none) (v := .any) c.1 trivial rfl rfl rfl rfl nofun) rfl
theorem i_cmpAbs64 (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {a : UInt64} {w : UInt8} (e : n.ins E (.cmpAbs64 a w) = some l) (h : Exec (A + pc) (.cmpAbs64 a w) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  obtain ⟨i, q, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨q1, q2⟩ := idx_w (ρ := ρ) q
  cases h
  exact didL H q1 (F := fun v => n.zf (E.is (sx8 w) v)) (fun v hv => H.stay (f := E.is (sx8 w) v) rfl rfl rfl rfl fun b hb => (cmpz _ _).trans (is_ok ok hb (by rw [q2] at hv; exact hv))) rfl
theorem i_cmpMI (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {b : Nat} {o : UInt64} {w : UInt8} (e : n.ins E (.cmpMI b o w) = some l) (h : Exec (A + pc) (.cmpMI b o w) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    obtain ⟨i, q, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨q1, q2⟩ := ad_ok H c q
    cases h
    exact didL H q1 (F := fun v => n.zf (E.is (sx8 w) v)) (fun v hv => H.stay (f := E.is (sx8 w) v) rfl rfl rfl rfl fun b hb => (cmpz _ _).trans (is_ok ok hb (by rw [q2]; exact hv))) rfl
theorem i_cmpAbs32 (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {a : UInt64} {w : UInt8} (e : n.ins E (.cmpAbs32 a w) = some l) (h : Exec (A + pc) (.cmpAbs32 a w) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c; subst c
    obtain ⟨i, q, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨q1, q2⟩ := idx_w (ρ := ρ) q
    split at e
    · rename_i y g
      have a := (H.kn _ (look_mem g)).2
      dsimp only at a; rw [q2] at a
      have a : read64 m.mem _ = y.w ρ := a
      cases e; cases h
      refine did0 (H.stay (f := fact (.and y (.k 0xFFFFFFFF)) 0 E.fa) rfl rfl rfl rfl fun b hb => ?_) rfl
      have := fact_ok ok.fa hb
      rw [Ex.w_and, ← a] at this
      exact (low32 _).trans this
    · cases e
theorem i_mfence (ok : E.Ok ρ code base A) (H : Sat E ρ A n m)  (e : n.ins E (.mfence) = some l) (h : Exec (A + pc) (.mfence) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  cases e; cases h
  have K : Sat E ρ A ((n.zf n.f).to pc) { m with rip := A + pc } := H.stay rfl rfl rfl rfl H.f
  exact did0 (K.buf (b := false)) rfl
theorem i_xchgM (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {b s : Nat} {o : UInt64} (e : n.ins E (.xchgM b o s) = some l) (h : Exec (A + pc) (.xchgM b o s) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    obtain ⟨i, q, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨q1, q2⟩ := ad_ok H c.1 q
    obtain ⟨p, hp, a1, a2, a3⟩ := ld_ok H q1
    cases h
    refine ⟨_, List.mem_map_of_mem hp, ⟨?_, fun k hk => ?_, fun y hy => ?_⟩, ?_⟩
    · have K := H.wr ok q1 (m' := { m with rip := A + pc, mem := write64 m.mem (E.w ρ i) (m.reg s) }) (f := n.f) (pc := pc) rfl rfl rfl rfl H.f
      have := (K.set (f := n.f) (pc := pc) (v := p.1.fgt i) (x := read64 m.mem (m.reg b + o)) (m' := { m with rip := A + pc, reg := upd m.reg s (read64 m.mem (m.reg b + o)), mem := write64 m.mem (m.reg b + o) (m.reg s) }) c.2.1
        (by rw [q2]; exact fgt_is ok q1 _ a1) rfl rfl rfl (by rw [q2]) H.f).buf (b := false)
      exact this
    · rcases List.mem_append.mp hk with hk | hk
      · exact a2 k hk
      · cases List.mem_singleton.mp hk; exact trivial
    · show write64 m.mem (m.reg b + o) _ y = _
      rw [q2]; exact wr_out (ok.ln i q1) (hy i (List.mem_append_right _ List.mem_cons_self))
    · intro hk
      rcases List.mem_append.mp hk with hk | hk
      · exact a3 hk
      · simp at hk
theorem i_incM (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {b : Nat} {o : UInt64} (e : n.ins E (.gc (.incM ⟨some b, none, o, false⟩)) = some l) (h : Exec (A + pc) (.gc (.incM ⟨some b, none, o, false⟩)) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    obtain ⟨i, q, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨q1, q2⟩ := ad_ok H c q
    have ea : Mo.ea ⟨some b, none, o, false⟩ m = E.w ρ i := by rw [← q2]; show 0 + (m.reg b + 0 + o) = _; rw [UInt64.zero_add, UInt64.add_zero]
    cases h with
    | @gc _ _ z t o' =>
    have K : Sat E ρ A (((n.fgt i).zf none).to pc) (GI.exec (A + pc) z t o' m (.incM ⟨some b, none, o, false⟩)) := H.wr ok q1 (x := read64 m.mem (E.w ρ i) + 1) rfl rfl rfl (by rw [← ea]; rfl) nofun
    exact didW ok q1 (x := read64 m.mem (E.w ρ i) + 1) (K.buf (b := false)) (by rw [← ea]; rfl)
theorem i_decM (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {b : Nat} {o : UInt64} (e : n.ins E (.gc (.decM ⟨some b, none, o, false⟩)) = some l) (h : Exec (A + pc) (.gc (.decM ⟨some b, none, o, false⟩)) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    obtain ⟨i, q, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨q1, q2⟩ := ad_ok H c q
    have ea : Mo.ea ⟨some b, none, o, false⟩ m = E.w ρ i := by rw [← q2]; show 0 + (m.reg b + 0 + o) = _; rw [UInt64.zero_add, UInt64.add_zero]
    cases h with
    | @gc _ _ z t o' =>
    have K : Sat E ρ A (((n.fgt i).zf none).to pc) (GI.exec (A + pc) z t o' m (.decM ⟨some b, none, o, false⟩)) := H.wr ok q1 (x := read64 m.mem (E.w ρ i) - 1) rfl rfl rfl (by rw [← ea]; rfl) nofun
    exact didW ok q1 (x := read64 m.mem (E.w ρ i) - 1) (K.buf (b := false)) (by rw [← ea]; rfl)
theorem i_sub (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {d : Nat} {w : UInt64} (e : n.ins E (.aluImm .sub d w) = some l) (h : Exec (A + pc) (.aluImm .sub d w) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    split at e
    · rename_i y g
      have a := H.reg d c; rw [g] at a
      have a : m.reg d = y.w ρ := a
      cases e; cases h
      exact did0 (H.set (f := none) (v := .e (y.add' (.k (0 - w)))) c (by show m.reg d - w = _; rw [Ex.w_add', ← a]; show _ = m.reg d + (0 - w); rw [UInt64.zero_sub, UInt64.sub_eq_add_neg]) rfl rfl rfl rfl nofun) rfl
    · cases e; cases h
      exact did0 (H.set (f := none) (v := .any) c trivial rfl rfl rfl rfl nofun) rfl
theorem i_addR (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {d s : Nat} (e : n.ins E (.alu .add d s) = some l) (h : Exec (A + pc) (.alu .add d s) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    split at e
    · rename_i x y g1 g2
      have a := H.reg d c.1; rw [g1] at a
      have a : m.reg d = x.w ρ := a
      have b := H.reg s c.2; rw [g2] at b
      have b : m.reg s = y.w ρ := b
      cases e; cases h
      exact did0 (H.set (f := none) (v := .e (x.plus y)) c.1 (by show m.reg d + m.reg s = _; rw [w_plus, a, b]) rfl rfl rfl rfl nofun) rfl
    · cases e; cases h
      exact did0 (H.set (f := none) (v := .any) c.1 trivial rfl rfl rfl rfl nofun) rfl
theorem i_storeFs (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {s : Nat} {a : UInt64} (e : n.ins E (.storeFsAbs a s) = some l) (h : Exec (A + pc) (.storeFsAbs a s) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    obtain ⟨i, q, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨q1, q2⟩ := idx_w (ρ := ρ) q
    have q2 : E.w ρ i = m.fs + a := by rw [q2, show m.fs = ρ.x 41 from congrArg (·.1) H.sg]; rfl
    cases h
    exact didW ok q1 (H.sto ok q1 (f := n.f) (H.reg s c) rfl rfl rfl (by rw [q2]) H.f) (by rw [q2])
theorem i_cmpFs (_ : E.Ok ρ code base A) (H : Sat E ρ A n m) {d : Nat} {a : UInt64} (e : n.ins E (.cmpFsAbs d a) = some l) (h : Exec (A + pc) (.cmpFsAbs d a) m m') : Goes E ρ A pc m m' l := by
  unfold Nd.ins at e; dsimp only at e
  split at e
  · cases e
  · rename_i c; have c := Classical.not_not.mp c
    split at e
    · rename_i j g
      obtain ⟨i, q, rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨-, q2⟩ := idx_w (ρ := ρ) q
      have q2 : E.w ρ i = m.fs + a := by rw [q2, show m.fs = ρ.x 41 from congrArg (·.1) H.sg]; rfl
      have b := H.reg d c; rw [g] at b
      have b : m.reg d = read64 m.mem (E.w ρ j) := b.2
      cases h
      have z : (Alu.flags .cmp (m.reg d) (read64 m.mem (m.fs + a))).1 = (read64 m.mem (E.w ρ i) == read64 m.mem (E.w ρ j)) := by rw [cmpz, q2, b]; exact Bool.beq_comm
      have K : ∀ t, (read64 m.mem (E.w ρ i) == read64 m.mem (E.w ρ j)) = t → Did E ρ A ((n.zf (some t)).to pc) [.cp i j t] m ({ m with rip := A + pc }.setFlags (Alu.flags .cmp (m.reg d) (read64 m.mem (m.fs + a)))) := fun t ht =>
        ⟨H.stay (f := some t) (m' := ({ m with rip := A + pc }.setFlags (Alu.flags .cmp (m.reg d) (read64 m.mem (m.fs + a))))) rfl rfl rfl rfl fun b hb => by cases hb; exact z.trans ht,
          fun e h => by cases List.mem_singleton.mp h; exact ht, fun _ _ => rfl⟩
      cases t : read64 m.mem (E.w ρ i) == read64 m.mem (E.w ρ j) with
      | true => exact ⟨_, List.mem_cons_self, K _ t, by simp⟩
      | false => exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, K _ t, by simp⟩
    · cases e

/-- **One instruction.** -/
theorem ins_ok (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {x : Instr} (hs : x ≠ .syscall) (e : n.ins E x = some l) (h : Exec (A + pc) x m m') : Goes E ρ A pc m m' l := by
  cases x with
  | push r => exact i_push ok H e h
  | pop r => exact i_pop ok H e h
  | load d b o => exact i_load ok H e h
  | loadAbs d a => exact i_loadAbs ok H e h
  | loadGsAbs d a => exact i_loadGs ok H e h
  | store b o s => exact i_store ok H e h
  | storeI b o w => exact i_storeI ok H e h
  | movRR d s => exact i_movRR ok H e h
  | movImm d w => exact i_movImm ok H e h
  | movImm32 d w => exact i_movImm32 ok H e h
  | movImmZ d w => exact i_movImmZ ok H e h
  | lea d b o => exact i_lea ok H e h
  | xor32 d s => exact i_xor32 ok H e h
  | aluImm op d w => cases op with
    | add => exact i_add ok H e h
    | cmp => exact i_cmp ok H e h
    | sub => exact i_sub ok H e h
    | _ => cases e
  | alu op d s => cases op with
    | add => exact i_addR ok H e h
    | _ => cases e
  | storeFsAbs a s => exact i_storeFs ok H e h
  | cmpFsAbs d a => exact i_cmpFs ok H e h
  | shImm k d c => cases k with
    | shl => exact i_shl ok H e h
    | _ => cases e
  | cmpAbs64 a w => exact i_cmpAbs64 ok H e h
  | cmpMI b o w => exact i_cmpMI ok H e h
  | cmpAbs32 a w => exact i_cmpAbs32 ok H e h
  | mfence => exact i_mfence ok H e h
  | xchgM b o s => exact i_xchgM ok H e h
  | gc i => cases i with
    | pushI w => exact i_pushI ok H e h
    | incM a => obtain ⟨_ | b, _ | i, o, _ | _⟩ := a <;> first | exact i_incM ok H e h | cases e
    | decM a => obtain ⟨_ | b, _ | i, o, _ | _⟩ := a <;> first | exact i_decM ok H e h | cases e
    | _ => cases e
  | syscall => exact absurd rfl hs
  | _ => cases e
end
end Mvmproof.Thr
