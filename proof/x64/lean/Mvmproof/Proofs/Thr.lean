import Mvmproof.Thr
import Mvmproof.Proofs.CxRun
import Mvmproof.Proofs.Mem
import Mvmproof.Kernel

/-!
# The machine does what the table says, whatever others write

`Sat n m`: the machine `m` is at the place `n` and what `n` says is so.
* `Sat.oth`: it stays so when others write, if they leave the words alone that `n` rests on.
* `ins_ok`, `step_ok`: one step of the machine comes out at one of the places `Nd.step` gives, with those effects on memory and no other.
* `goes`: there is a step.
* `chk_ok`: so if `Env.chk` says yes, the thread never leaves the table.
-/
namespace Mvmproof.Thr
open Mvmproof
variable [Gca]

/-- The two words are apart. -/
def Ap (a b : UInt64) : Prop := a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat
instance (a b : UInt64) : Decidable (Ap a b) := by unfold Ap; infer_instance
/-- A byte of the word at `a`. -/
def Bw (a : UInt64) (y : Nat) : Prop := a.toNat ≤ y ∧ y < a.toNat + 8
theorem Bw.of {a : UInt64} (h : a.toNat + 8 ≤ 2 ^ 64) {i : Nat} (hi : i < 8) : Bw a (a + i.toUInt64).toNat := by
  have e : (i.toUInt64).toNat = i := by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega
  unfold Bw; rw [UInt64.toNat_add, e]; omega

/-- The address of the word `i`. -/
def Env.w (E : Env) (ρ : Vl) (i : Nat) : UInt64 := (E.W.getD i (.k 0)).w ρ

/-- The routine is there, what is asked of the call is so, and the words are apart. -/
structure Env.Ok (E : Env) (ρ : Vl) (code : List UInt8) (base A : Nat) : Prop where
  at_ : ∀ s ∈ E.segs, RtAt code base (A + s.1) s.2
  a40 : E.U ≠ [] → ρ.x 40 = UInt64.ofNat A
  fa : ∀ p ∈ E.fa, (p.1.w ρ == p.2.1) = p.2.2
  ln : ∀ i, i < E.W.length → (E.w ρ i).toNat + 8 ≤ 2 ^ 64
  ap : ∀ i, i < E.W.length → ∀ j, j < E.W.length → i ≠ j → Ap (E.w ρ i) (E.w ρ j)

/-- What is known of `u` is so, memory being `M`. -/
def Av.is (E : Env) (ρ : Vl) (M : Nat → UInt8) : Av → UInt64 → Prop
  | .e x, u => u = x.w ρ
  | .nz, u => u ≠ 0
  | .any, _ => True
  | .wd i, u => i < E.W.length ∧ u = read64 M (E.w ρ i)

structure Sat (E : Env) (ρ : Vl) (A : Nat) (n : Nd) (m : X) : Prop where
  rip : m.rip = A + n.pc
  sg : Sg3 m = (ρ.x 41, ρ.z.1, ρ.z.2.1)
  len : n.r.length = 16
  reg : ∀ i, i < 16 → (n.g i).is E ρ m.mem (m.reg i)
  f : ∀ b, n.f = some b → m.zf = b
  c : ∀ b, n.c = some b → m.cf = b
  kn : ∀ p ∈ n.kn, p.1 < E.W.length ∧ p.2.is E ρ m.mem (read64 m.mem (E.w ρ p.1))

/-- What was read there is so. -/
def Ev.So (E : Env) (ρ : Vl) (M : Nat → UInt8) : Ev → Prop
  | .rd i z => (read64 M (E.w ρ i) == 0) = z
  | .is i w z => (read64 M (E.w ρ i) == w) = z
  | .ord a b lt eq => decide (a.w ρ < b.w ρ) = lt ∧ (a.w ρ == b.w ρ) = eq
  | .cp i j z => (read64 M (E.w ρ i) == read64 M (E.w ρ j)) = z
  | _ => True

/-- What one instruction did: where it is now, and what `ev` says it did, and no more. -/
structure Did (E : Env) (ρ : Vl) (A : Nat) (n' : Nd) (ev : List Ev) (m m' : X) : Prop where
  sat : Sat E ρ A n' m'
  so : ∀ e ∈ ev, e.So E ρ m.mem
  kept : ∀ y, (∀ i, .wr i ∈ ev → ¬ Bw (E.w ρ i) y) → m'.mem y = m.mem y

section
variable {E : Env} {ρ : Vl} {code : List UInt8} {base A : Nat} {n n' : Nd} {m m' : X} {M M' : Nat → UInt8} {i j d : Nat} {u : UInt64} {v : Av}

/-- A store leaves the other bytes alone. -/
theorem wr_out {a w : UInt64} {y : Nat} (l : a.toNat + 8 ≤ 2 ^ 64) (h : ¬ Bw a y) : write64 M a w y = M y := by
  unfold write64
  refine ite_eq_right fun ⟨q, c⟩ => h ?_
  rw [UInt64.toNat_sub, UInt64.toNat_ofNat'] at q
  have := a.toNat_lt
  unfold Bw; omega
theorem rd_apart {a b w : UInt64} (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) (h : Ap b a) : read64 (write64 M a w) b = read64 M b := by
  have := a.toNat_lt; have := b.toNat_lt
  refine read64_write64_dj M w ⟨?_, ?_⟩ <;> (rw [UInt64.toNat_sub]; unfold Ap at h; omega)
theorem look_mem : ∀ {l : List (Nat × Av)}, look i l = some v → (i, v) ∈ l
  | [], h => by cases h
  | (j, w) :: l, h => by
    unfold look at h; split at h
    · rename_i e; cases h; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (look_mem h)
theorem idx_ok {a : Ex} : ∀ {l : List Ex} {i : Nat}, idx a l = some i → i < l.length ∧ l.getD i (.k 0) = a
  | [], _, h => by cases h
  | b :: l, i, h => by
    unfold idx at h; split at h
    · rename_i e; cases h; exact ⟨Nat.succ_pos _, e.symm⟩
    · cases q : idx a l with
      | none => rw [q] at h; cases h
      | some k => rw [q] at h; cases h; obtain ⟨h1, h2⟩ := idx_ok q; exact ⟨Nat.succ_lt_succ h1, h2⟩
theorem idx_w {a : Ex} (h : idx a E.W = some i) : i < E.W.length ∧ E.w ρ i = a.w ρ := ⟨(idx_ok h).1, congrArg (Ex.w ρ) (idx_ok h).2⟩
theorem fact_ok {x : Ex} {w : UInt64} {b : Bool} : ∀ {l : List (Ex × UInt64 × Bool)}, (∀ p ∈ l, (p.1.w ρ == p.2.1) = p.2.2) → fact x w l = some b → (x.w ρ == w) = b
  | [], _, h => by cases h
  | (y, u, c) :: l, hl, h => by
    unfold fact at h; split at h
    · rename_i e; cases h; have := hl _ List.mem_cons_self; dsimp only at this; rw [e.1, e.2] at this; exact this
    · exact fact_ok (fun p hp => hl p (List.mem_cons_of_mem _ hp)) h
theorem num_ok {x : Ex} {c : UInt64} (h : x.num = some c) : x.w ρ = c := by
  cases x <;> cases h; rfl
theorem is_ok (ok : E.Ok ρ code base A) {w : UInt64} {b : Bool} (h : E.is w v = some b) (hv : v.is E ρ M u) : (u == w) = b := by
  cases v with
  | e x =>
    have hv : u = x.w ρ := hv
    unfold Env.is at h; dsimp only at h
    cases q : x.num with
    | some c => rw [q] at h; cases h; rw [hv, num_ok q]
    | none => rw [q] at h; rw [hv]; exact fact_ok ok.fa h
  | nz =>
    unfold Env.is at h; dsimp only at h
    split at h
    · rename_i e; cases h; subst e; exact beq_eq_false_iff_ne.mpr hv
    · cases h
  | any => cases h
  | wd i => cases h
theorem w_parts (x : Ex) : x.parts.1.w ρ + x.parts.2 = x.w ρ := by
  unfold Ex.parts; split
  · rfl
  · exact UInt64.add_zero _
theorem w_plus (x y : Ex) : (x.plus y).w ρ = x.w ρ + y.w ρ := by
  unfold Ex.plus
  rw [Ex.w_add', ← w_parts x, ← w_parts y]
  show x.parts.1.w ρ + y.parts.1.w ρ + (x.parts.2 + y.parts.2) = _
  ac_rfl
theorem ad_ok {b : Nat} {o : UInt64} (H : Sat E ρ A n m) (hb : b < 16) (h : n.ad E b o = some i) : i < E.W.length ∧ m.reg b + o = E.w ρ i := by
  unfold Nd.ad at h; split at h
  · rename_i x e
    have := H.reg b hb; rw [e] at this
    obtain ⟨h1, h2⟩ := idx_w (ρ := ρ) h
    exact ⟨h1, by rw [h2, Ex.w_add', show m.reg b = _ from this]; rfl⟩
  · cases h

theorem g_set (hl : n.r.length = 16) (hd : d < 16) (i : Nat) : (n.set d v).g i = if i = d then v else n.g i := by
  unfold Nd.set Nd.g
  show (n.r.set d v).getD i .any = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : d = i
  · subst e; rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left rfl]; rfl
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e), List.getD_eq_getElem?_getD]

/-! ## Others write -/

theorem mem_uses_kn {p : Nat × Av} (h : p ∈ n.kn) : p.1 ∈ n.uses := List.mem_append_left _ (List.mem_map_of_mem h)
theorem mem_uses_r (hl : n.r.length = 16) (hi : i < 16) (h : n.g i = .wd j) : j ∈ n.uses := by
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨.wd j, List.mem_append_left _ ?_, rfl⟩)
  have q : i < n.r.length := by omega
  have : n.g i = n.r[i] := by unfold Nd.g; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem q]; rfl
  rw [← h, this]; exact List.getElem_mem q
theorem mem_uses_kv {p : Nat × Av} (h : p ∈ n.kn) (e : p.2 = .wd j) : j ∈ n.uses :=
  List.mem_append_right _ (List.mem_filterMap.mpr ⟨.wd j, List.mem_append_right _ (List.mem_map.mpr ⟨p, h, e⟩), rfl⟩)

theorem Av.is.oth (h : v.is E ρ M u) (e : ∀ j, v = .wd j → read64 M' (E.w ρ j) = read64 M (E.w ρ j)) : v.is E ρ M' u := by
  cases v with
  | wd j => exact ⟨h.1, h.2.trans (e j rfl).symm⟩
  | _ => exact h
/-- **Others write**: what is known stays so, if the words that it rests on have not changed. -/
theorem Sat.oth (H : Sat E ρ A n m) (a : ∀ i ∈ n.uses, read64 M' (E.w ρ i) = read64 m.mem (E.w ρ i)) : Sat E ρ A n { m with mem := M' } where
  rip := H.rip
  sg := H.sg
  len := H.len
  reg i hi := (H.reg i hi).oth fun j e => a j (mem_uses_r H.len hi e)
  f := H.f
  c := H.c
  kn p hp := ⟨(H.kn p hp).1, by
    show p.2.is E ρ M' (read64 M' _)
    rw [a _ (mem_uses_kn hp)]; exact (H.kn p hp).2.oth fun j e => a j (mem_uses_kv hp e)⟩

/-! ## A step's pieces -/

/-- A register is set, or none; the flags; memory as it was. -/
theorem Sat.set (H : Sat E ρ A n m) (hd : d < 16) {x : UInt64} {f c : Option Bool} {pc : Nat} (hv : v.is E ρ m.mem x) (h1 : m'.rip = A + pc) (h2 : Sg3 m' = Sg3 m) (h3 : m'.reg = upd m.reg d x) (h4 : m'.mem = m.mem)
    (h5 : ∀ b, f = some b → m'.zf = b) (h6 : ∀ b, c = some b → m'.cf = b) : Sat E ρ A (((n.set d v).fl f c).to pc) m' where
  rip := h1
  sg := h2.trans H.sg
  len := (List.length_set ..).trans H.len
  reg i hi := by
    show ((n.set d v).g i).is E ρ _ _
    rw [g_set H.len hd, h3, h4]; unfold upd
    by_cases e : i = d
    · rw [ite_eq_left e, ite_eq_left e]; exact hv
    · rw [ite_eq_right e, ite_eq_right e]; exact H.reg i hi
  f := h5
  c := h6
  kn p hp := by rw [h4]; exact H.kn p hp
theorem Sat.stay (H : Sat E ρ A n m) {f c : Option Bool} {pc : Nat} (h1 : m'.rip = A + pc) (h2 : Sg3 m' = Sg3 m) (h3 : m'.reg = m.reg) (h4 : m'.mem = m.mem) (h5 : ∀ b, f = some b → m'.zf = b) (h6 : ∀ b, c = some b → m'.cf = b) : Sat E ρ A ((n.fl f c).to pc) m' where
  rip := h1
  sg := h2.trans H.sg
  len := H.len
  reg i hi := by rw [h3, h4]; exact H.reg i hi
  f := h5
  c := h6
  kn p hp := by rw [h4]; exact H.kn p hp
theorem Sat.buf {b : Bool} (H : Sat E ρ A n m) : Sat E ρ A { n with buf := b } m := ⟨H.rip, H.sg, H.len, H.reg, H.f, H.c, H.kn⟩

theorem fgt_is (ok : E.Ok ρ code base A) (hi : i < E.W.length) (x : UInt64) (h : v.is E ρ M u) : (v.fgt i).is E ρ (write64 M (E.w ρ i) x) u := by
  cases v with
  | wd j =>
    unfold Av.fgt; dsimp only
    by_cases e : j = i
    · rw [ite_eq_left e]; exact trivial
    · rw [ite_eq_right e]; exact ⟨h.1, h.2.trans (rd_apart (ok.ln i hi) (ok.ln j h.1) (ok.ap j h.1 i hi e)).symm⟩
  | _ => exact h
theorem fgt_g : (n.fgt i).g j = (n.g j).fgt i := by
  unfold Nd.g Nd.fgt; dsimp only
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases n.r[j]? <;> rfl
/-- A word is written. -/
theorem Sat.wr (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) (hi : i < E.W.length) {x : UInt64} {f c : Option Bool} {pc : Nat} (h1 : m'.rip = A + pc) (h2 : Sg3 m' = Sg3 m) (h3 : m'.reg = m.reg) (h4 : m'.mem = write64 m.mem (E.w ρ i) x)
    (h5 : ∀ b, f = some b → m'.zf = b) (h6 : ∀ b, c = some b → m'.cf = b) : Sat E ρ A (((n.fgt i).fl f c).to pc) m' where
  rip := h1
  sg := h2.trans H.sg
  len := (List.length_map ..).trans H.len
  reg j hj := by
    show ((n.fgt i).g j).is E ρ _ _
    rw [fgt_g, h3, h4]; exact fgt_is ok hi x (H.reg j hj)
  f := h5
  c := h6
  kn p hp := by
    obtain ⟨q, hq, e⟩ := List.mem_map.mp (show p ∈ (n.kn.filter fun p => p.1 != i).map fun p => (p.1, p.2.fgt i) from hp)
    obtain ⟨hq, ne⟩ := List.mem_filter.mp hq
    subst e
    obtain ⟨a, b⟩ := H.kn q hq
    refine ⟨a, ?_⟩
    dsimp only
    rw [h4, rd_apart (ok.ln i hi) (ok.ln _ a) (ok.ap _ a i hi (by simpa using ne))]; exact fgt_is ok hi x b
theorem Sat.sto (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) (hi : i < E.W.length) {x : UInt64} {f c : Option Bool} {pc : Nat} (hv : v.is E ρ m.mem x) (h1 : m'.rip = A + pc) (h2 : Sg3 m' = Sg3 m) (h3 : m'.reg = m.reg)
    (h4 : m'.mem = write64 m.mem (E.w ρ i) x) (h5 : ∀ b, f = some b → m'.zf = b) (h6 : ∀ b, c = some b → m'.cf = b) : Sat E ρ A (((n.sto E i v).fl f c).to pc) m' := by
  have K := H.wr ok hi h1 h2 h3 h4 h5 h6
  exact ⟨K.rip, K.sg, K.len, K.reg, K.f, K.c, fun p hp => by
    rcases List.mem_cons.mp (show p ∈ (i, v.fgt i) :: (n.fgt i).kn from hp) with e | e
    · subst e; refine ⟨hi, ?_⟩; dsimp only; rw [h4, read64_write64]; exact fgt_is ok hi x hv
    · exact K.kn p e⟩

/-- What is loaded. -/
theorem ld_ok (H : Sat E ρ A n m) (_ : i < E.W.length) : ∃ p ∈ n.ld i, p.1.is E ρ m.mem (read64 m.mem (E.w ρ i)) ∧ (∀ e ∈ p.2, e.So E ρ m.mem) ∧ .sys ∉ p.2 := by
  unfold Nd.ld
  cases h : look i n.kn with
  | some v => exact ⟨_, List.mem_cons_self, (H.kn _ (look_mem h)).2, nofun, nofun⟩
  | none =>
    by_cases z : read64 m.mem (E.w ρ i) = 0
    · refine ⟨_, List.mem_cons_self, z, fun k h => ?_, by simp⟩
      cases List.mem_singleton.mp h; show (_ == _) = _; rw [z]; rfl
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, z, fun k h => ?_, by simp⟩
      cases List.mem_singleton.mp h; exact beq_eq_false_iff_ne.mpr z

theorem cmpz (a b : UInt64) : (Alu.flags .cmp a b).1 = (a == b) := by
  show (a - b == 0) = (a == b)
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => by have := congrArg (· + b) h; simpa using this, fun h => by subst h; exact UInt64.sub_self _⟩
theorem low32 (a : UInt64) : (a.toUInt32 == (sx8 0).toUInt32) = (a &&& 0xFFFFFFFF == 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt32.toNat_inj, ← UInt64.toNat_inj, UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Iff.rfl

theorem did0 {pc : Nat} (S : Sat E ρ A (n'.to pc) m') (h : m'.mem = m.mem) : ∃ p ∈ [(n', ([] : List Ev))], Did E ρ A (p.1.to pc) p.2 m m' ∧ .sys ∉ p.2 :=
  ⟨_, List.mem_cons_self, ⟨S, nofun, fun y _ => congrFun h y⟩, nofun⟩
theorem didW (ok : E.Ok ρ code base A) (hi : i < E.W.length) {pc : Nat} {x : UInt64} (S : Sat E ρ A (n'.to pc) m') (h : m'.mem = write64 m.mem (E.w ρ i) x) : ∃ p ∈ [(n', [Ev.wr i])], Did E ρ A (p.1.to pc) p.2 m m' ∧ .sys ∉ p.2 :=
  ⟨_, List.mem_cons_self, ⟨S, fun e h => by cases List.mem_singleton.mp h; exact trivial, fun y hy => by rw [h]; exact wr_out (ok.ln i hi) (hy i List.mem_cons_self)⟩, by simp⟩
/-- An instruction that reads the word `i` and goes on with what it finds. -/
theorem didL (H : Sat E ρ A n m) (hi : i < E.W.length) {F : Av → Nd} {pc : Nat} (S : ∀ v, v.is E ρ m.mem (read64 m.mem (E.w ρ i)) → Sat E ρ A ((F v).to pc) m') (h : m'.mem = m.mem) :
    ∃ p ∈ (n.ld i).map fun p => (F p.1, p.2), Did E ρ A (p.1.to pc) p.2 m m' ∧ .sys ∉ p.2 := by
  obtain ⟨p, hp, a, b, c⟩ := ld_ok H hi
  exact ⟨_, List.mem_map_of_mem hp, ⟨S _ a, b, fun y _ => congrFun h y⟩, c⟩

end
end Mvmproof.Thr
