import Stage0.Proofs.Source

/-!
# The pieces with results

What SHA-256 touches; that the comparison compares; and memory's words after `store64`, for the hand-off.
-/

namespace Stage0.Proofs
open Snpfw Snpfw.Gen.Validate Snpfw.Gen.Sha256 Snpfw.Gen.Stage0

set_option autoImplicit false
set_option linter.unusedVariables false
-- so that Lean does not run a loop of 65,536 turns to compare two terms
attribute [local irreducible] Snpfw.forRange Snpfw.forFold

variable {V W : UInt64 → Prop}

/-! ## SHA-256 loads the message and stores the digest -/

theorem eff_padded_byte {src len plen k : UInt64} (h : ∀ k : UInt64, k.toNat < len.toNat → LoadOK V (src + k)) : Eff V W (padded_byte src len plen k) := by
  unfold padded_byte
  refine .ite _ (fun hk => .bind (.load8 (h k ?_)) fun _ => .pure _) fun _ => .ite _ (fun _ => .pure _) fun _ => .ite _ (fun _ => .pure _) fun _ => .pure _
  exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hk)

theorem eff_padded_word {src len plen k : UInt64} (h : ∀ k : UInt64, k.toNat < len.toNat → LoadOK V (src + k)) : Eff V W (padded_word src len plen k) :=
  .bind (eff_padded_byte h) fun _ => .bind (eff_padded_byte h) fun _ => .bind (eff_padded_byte h) fun _ => .bind (eff_padded_byte h) fun _ => .pure _

theorem eff_sha256 {src len dst : UInt64} (h : ∀ k : UInt64, k.toNat < len.toNat → LoadOK V (src + k))
    (hd : ∀ k : UInt64, k.toNat < 32 → StoreOK V (dst + k) ∧ W (dst + k)) : Eff V W (sha256 src len dst) := by
  unfold sha256
  apply Eff.bind
  · apply Eff.forFold
    intro blk st _ _
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := st
    unfold sha256.fold1
    apply Eff.bind
    · apply Eff.forFold
      intro i st _ _
      obtain ⟨a, b, c, d, e, f, g, h', x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩ := st
      unfold sha256.fold2
      refine .bind (.ite _ (fun _ => eff_padded_word h) fun _ => .pure _) fun _ => .pure _
    · intro st; exact .pure _
  · intro st
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := st
    refine .bind ?_ fun _ => .pure _
    apply Eff.forRange
    intro k _ hk
    exact .bind (.store8 (hd k hk).1 (hd k hk).2) fun _ => .pure _

/-! ## The comparison -/

/-- If the comparison goes through, the 32 bytes are equal. -/
theorem compared {s : St} (hs : Valid V s) (hv : V 0x806000 ∧ V 0xFFFFF000) (hsh : ∀ x, In 0x806000 0x1000 x ∨ In 0xFFFFFF00 0x20 x → s.shared x = false)
    (item size chunks : UInt64) :
    Spec (Snpfw.forRange 0 0x20 (stage0.loop5 item size chunks)) s
      (fun _ s' => Fr (fun _ => False) s s' ∧ ∀ k < 32, s.mem (.ofNat (0x806070 + k)) = s.mem (.ofNat (0xFFFFFF00 + k))) (fun s' => Fr (fun _ => False) s s') := by
  have key : ∀ (n : Nat) (i : UInt64) (s1 : St), i.toNat + n = 32 → Fr (fun _ => False) s s1 →
      (∀ k < i.toNat, s.mem (.ofNat (0x806070 + k)) = s.mem (.ofNat (0xFFFFFF00 + k))) →
      Spec (forRange.loop (stage0.loop5 item size chunks) n i) s1
        (fun _ s' => Fr (fun _ => False) s s' ∧ ∀ k < 32, s.mem (.ofNat (0x806070 + k)) = s.mem (.ofNat (0xFFFFFF00 + k))) (fun s' => Fr (fun _ => False) s s') := by
    intro n
    induction n with
    | zero => intro i s1 hi h hk; exact ⟨h, fun k hk' => hk k (by omega)⟩
    | succ n ih =>
      intro i s1 hi h hk
      have hi1 := succ_toNat (i := i) (k := n) (by omega)
      have hv1 : Valid V s1 := fun p hp => (congrFun h.rmp p).trans (hs p hp)
      have a1 : digest + i = .ofNat (0x806070 + i.toNat) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', show (digest : UInt64).toNat = 0x806070 from rfl]
      have a2 : rom_hash + i = .ofNat (0xFFFFFF00 + i.toNat) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', show (rom_hash : UInt64).toNat = 0xFFFFFF00 from rfl]
      have t1 : (digest + i : UInt64).toNat = 0x806070 + i.toNat := by rw [a1, UInt64.toNat_ofNat']; omega
      have t2 : (rom_hash + i : UInt64).toNat = 0xFFFFFF00 + i.toNat := by rw [a2, UInt64.toNat_ofNat']; omega
      have p1 : pageOf (digest + i) = 0x806000 := by
        apply UInt64.toNat_inj.mp; rw [page_toNat, t1]; show _ = 0x806000; omega
      have p2 : pageOf (rom_hash + i) = 0xFFFFF000 := by
        apply UInt64.toNat_inj.mp; rw [page_toNat, t2]; show _ = 0xFFFFF000; omega
      have l1 : Eff V (fun _ => False) (Prim.load8 (digest + i)) := .load8 (.inr ⟨by rw [p1]; exact hv.1, .inl (by unfold In; omega)⟩)
      have l2 : Eff V (fun _ => False) (Prim.load8 (rom_hash + i)) := .load8 (.inr ⟨by rw [p2]; exact hv.2, .inr (.inr (by unfold In; omega))⟩)
      apply Spec.bind
      unfold stage0.loop5
      apply Spec.bind
      have f1 := l1 s1 hv1
      show Spec _ _ _ _
      apply Spec.bind
      have hv2 : Valid V (stateOf (Prim.load8 (digest + i) s1)) := fun p hp => (congrFun f1.rmp p).trans (hv1 p hp)
      have f2 := l2 _ hv2
      have f := (h.trans f1).trans f2
      have e1 : Prim.byteSeen s1 (digest + i) = s.mem (.ofNat (0x806070 + i.toNat)) := by
        unfold Prim.byteSeen
        rw [h.shared, hsh _ (.inl (by unfold In; omega)), a1]; exact h.mem _ id
      have e2 : Prim.byteSeen (stateOf (Prim.load8 (digest + i) s1)) (rom_hash + i) = s.mem (.ofNat (0xFFFFFF00 + i.toNat)) := by
        unfold Prim.byteSeen
        rw [f1.shared, h.shared, hsh _ (.inr (by unfold In; omega)), a2]; exact h.mem _ id
      show Spec (if (!((Prim.byteSeen s1 (digest + i)).toUInt64 == (Prim.byteSeen (stateOf (Prim.load8 (digest + i) s1)) (rom_hash + i)).toUInt64)) = true
        then Prim.fail 4 >>= fun _ : Unit => Pure.pure () else Pure.pure ()) _ _ _
      rw [e1, e2]
      refine .check (fun _ => f) fun hc => ?_
      refine ih _ _ (by omega) f fun k hk' => ?_
      rcases (by omega : k < i.toNat ∨ k = i.toNat) with h' | h'
      · exact hk k h'
      · subst h'
        rw [Bool.not_eq_false', beq_iff_eq] at hc
        have := congrArg UInt64.toNat hc
        apply UInt8.toNat_inj.mp
        simpa using this
  rw [forRange_eq]
  exact key 32 0 s rfl (.refl s) fun k hk => by cases hk

/-! ## The hand-off -/

theorem word_def (m : UInt64 → UInt8) (a : Nat) : word m a = (m (.ofNat (a + 0))).toNat + 256 * ((m (.ofNat (a + 1))).toNat + 256 * ((m (.ofNat (a + 2))).toNat +
    256 * ((m (.ofNat (a + 3))).toNat + 256 * ((m (.ofNat (a + 4))).toNat + 256 * ((m (.ofNat (a + 5))).toNat + 256 * ((m (.ofNat (a + 6))).toNat +
    256 * ((m (.ofNat (a + 7))).toNat + 256 * 0))))))) := rfl

theorem word_congr {m m' : UInt64 → UInt8} {a : Nat} (h : ∀ i < 8, m (.ofNat (a + i)) = m' (.ofNat (a + i))) : word m a = word m' a := by
  rw [word_def, word_def, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

/-- Memory after `store64 a v`. -/
def wr (m : UInt64 → UInt8) (a v : UInt64) : UInt64 → UInt8 := fun x => if (x - a).toNat < 8 then (v >>> (8 * (x - a))).toUInt8 else m x

theorem wr_at {m : UInt64 → UInt8} {a : Nat} {v : UInt64} (ha : a + 8 ≤ 2 ^ 64) {i : Nat} (hi : i < 8) :
    (wr m (.ofNat a) v (.ofNat (a + i))).toNat = v.toNat / 2 ^ (8 * i) % 256 := by
  have e : (UInt64.ofNat (a + i) - .ofNat a) = .ofNat i := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega
  have e8 : (8 * UInt64.ofNat i).toNat = 8 * i := by
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat', show (8 : UInt64).toNat = 8 from rfl]; omega
  unfold wr
  rw [e, ite_eq_left (by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, e8, Nat.mod_eq_of_lt (by omega : 8 * i < 64), Nat.shiftRight_eq_div_pow]

theorem word_wr {m : UInt64 → UInt8} {a : Nat} {v : UInt64} (ha : a + 8 ≤ 2 ^ 64) : word (wr m (.ofNat a) v) a = v.toNat := by
  rw [word_def, wr_at ha (by decide), wr_at ha (by decide), wr_at ha (by decide), wr_at ha (by decide), wr_at ha (by decide), wr_at ha (by decide), wr_at ha (by decide),
    wr_at ha (by decide)]
  have := v.toNat_lt
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul, Nat.reducePow]
  omega

theorem wr_ne {m : UInt64 → UInt8} {a b : Nat} {v : UInt64} (ha : a + 8 ≤ 2 ^ 64) (hb : b < 2 ^ 64) (h : b < a ∨ a + 8 ≤ b) :
    wr m (.ofNat a) v (.ofNat b) = m (.ofNat b) := by
  unfold wr
  rw [ite_eq_right]
  rw [UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega

theorem word_wr_ne {m : UInt64 → UInt8} {a b : Nat} {v : UInt64} (ha : a + 8 ≤ 2 ^ 64) (hb : b + 8 ≤ 2 ^ 64) (h : b + 8 ≤ a ∨ a + 8 ≤ b) :
    word (wr m (.ofNat a) v) b = word m b := word_congr fun i hi => wr_ne ha (by omega) (by omega)

end Stage0.Proofs
