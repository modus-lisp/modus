import Keyproof.Proof.Twin
import Keyproof.Proof.Decoded

/-! # Stepping a single run through the block's code -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false

/-- The block is in its page. -/
def CodeOK (c : C) : Prop := ∀ i < 1472, c.mem (0x21000 + .ofNat i) = Block.bytes.getD i 0

/-- All private RAM can be got at. -/
def RamOK (c : C) : Prop := ∀ a : UInt64, InRam a.toNat → c.ok a = true

/-- What `G` asks of the decoding. -/
def GDec (c : C) (ins : I) (len : Nat) : Prop :=
  (∀ f : Nat → UInt8, (∀ i < 16, f i = c.fetch i) → decode c.rip f = some (ins, len)) ∧ PubBytes c.rip 16

theorem in_code_page (x : UInt64) (h : codePage ≤ x.toNat ∧ x.toNat < codePage + 0x1000) : InRam x.toNat := by
  unfold InRam codePage at *; omega

/-- A store never changes the code page. -/
theorem st_code {c c' : C} {a : UInt64} {n v : Nat} {e : List Acc} (h : c.st a n v = some (c', e)) :
    c'.ok = c.ok ∧ c'.reg = c.reg ∧ c'.xmm = c.xmm ∧ c'.rip = c.rip ∧ c'.fl = c.fl ∧
    ∀ x : UInt64, codePage ≤ x.toNat ∧ x.toNat < codePage + 0x1000 → c'.mem x = c.mem x := by
  unfold C.st at h
  split at h
  · rename_i hall
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun x hx => ?_⟩
    simp only
    split
    · rename_i hlt
      have := List.all_eq_true.mp hall (x - a).toNat (List.mem_range.mpr hlt)
      rw [UInt64.ofNat_toNat, u64_add_sub] at this
      simp [hx] at this
    · rfl
  · exact absurd h (by simp)

theorem put_code {c c' : C} {next : UInt64} {w : W} {d : Opd} {v : Nat} {e : List Acc} (h : c.put next w d v = some (c', e)) :
    c'.ok = c.ok ∧ c'.xmm = c.xmm ∧ c'.rip = c.rip ∧ c'.fl = c.fl ∧
    ∀ x : UInt64, codePage ≤ x.toNat ∧ x.toNat < codePage + 0x1000 → c'.mem x = c.mem x := by
  cases d with
  | reg r =>
    simp only [C.put, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | imm _ => simp [C.put] at h
  | mem a =>
    simp only [C.put] at h
    obtain ⟨h1, -, h3, h4, h5, h6⟩ := st_code h
    exact ⟨h1, h3, h4, h5, h6⟩

/-- **No step changes the code page or what can be got at.** -/
theorem exec_code {H : Hw} {next : UInt64} {c c' : C} {ins : I} {e : List Acc} (h : exec H next c ins = some (c', e)) :
    c'.ok = c.ok ∧ ∀ x : UInt64, codePage ≤ x.toNat ∧ x.toNat < codePage + 0x1000 → c'.mem x = c.mem x := by
  cases ins with
  | mov w d s =>
    simp only [exec] at h
    obtain ⟨⟨v, ea⟩, -, h⟩ := obind_some h
    obtain ⟨⟨c3, eb⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, -, -, -, h5⟩ := put_code hq
    exact ⟨h1, h5⟩
  | alu k w d s =>
    simp only [exec] at h
    obtain ⟨⟨a, ea⟩, -, h⟩ := obind_some h
    obtain ⟨⟨b, eb⟩, -, h⟩ := obind_some h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    generalize aluVal k w a b (H.undef undefAluAf (.ofNat a) (.ofNat b)) = av at h
    obtain ⟨ov, f⟩ := av
    cases ov with
    | none =>
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, fun _ _ => rfl⟩
    | some v =>
      simp only at h
      obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, -, -, -, h5⟩ := put_code hq
      exact ⟨h1, h5⟩
  | shift k w d n =>
    simp only [exec] at h
    obtain ⟨⟨a, ea⟩, -, h⟩ := obind_some h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    cases w <;> simp only [reduceCtorEq, if_false, if_true] at h <;>
    · split at h <;>
      · obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, -, -, -, h5⟩ := put_code hq
        exact ⟨h1, h5⟩
  | incdec inc w d =>
    simp only [exec] at h
    obtain ⟨⟨a, ea⟩, -, h⟩ := obind_some h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, -, -, -, h5⟩ := put_code hq
    exact ⟨h1, h5⟩
  | push s | call s =>
    simp only [exec] at h
    obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, -, -, -, -, h5⟩ := st_code hq
    exact ⟨h1, h5⟩
  | pop d | ret | movdquLd d _ | movqLd d _ =>
    simp only [exec] at h
    obtain ⟨⟨v, ea⟩, -, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ _ => rfl⟩
  | setcc cc d =>
    simp only [exec] at h
    obtain ⟨h1, -, -, -, h5⟩ := put_code h
    exact ⟨h1, h5⟩
  | movdquSt a s =>
    simp only [exec] at h
    obtain ⟨h1, -, -, -, -, h5⟩ := st_code h
    exact ⟨h1, h5⟩
  | lea | jmp | jcc | pslldq | pmovmskb =>
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ _ => rfl⟩
  | xop k d s imm =>
    cases k <;>
    · simp only [exec, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, fun _ _ => rfl⟩

theorem code_of_exec {H : Hw} {next : UInt64} {c c' : C} {ins : I} {e : List Acc} (h : exec H next c ins = some (c', e))
    (hc : CodeOK c) : CodeOK c' := by
  intro i hi
  rw [(exec_code h).2 _ (by unfold codePage; simp; omega)]
  exact hc i hi

theorem ram_of_exec {H : Hw} {next : UInt64} {c c' : C} {ins : I} {e : List Acc} (h : exec H next c ins = some (c', e))
    (hc : RamOK c) : RamOK c' := by
  intro a ha; rw [(exec_code h).1]; exact hc a ha

/-- At an instruction of the block: what `step1` does there, and `GDec`. -/
theorem at_gen {H : Hw} {c : C} (off : Nat) (rip : UInt64) (hrip : rip = UInt64.ofNat (0x21000 + off)) (hoff : off + 16 ≤ 1472)
    (L : List UInt8) (hL : bytesAt off = L) (ins : I) (len : Nat) (hd : ∀ f, decode rip (ov f L) = some (ins, len))
    (hlen : len ≤ 16) (hc : CodeOK c) (hr : c.rip = rip) (hok : RamOK c) :
    step1 H c = exec H (rip + .ofNat len) c ins ∧ GDec c ins len := by
  subst hrip
  have hf : ∀ f : Nat → UInt8, (∀ i < 16, f i = c.fetch i) → ∀ i < 16, f i = L.getD i 0 := by
    intro f hf i hi
    rw [hf i hi, ← hL]
    simp only [C.fetch, hr, bytesAt]
    rw [show UInt64.ofNat (0x21000 + off) + UInt64.ofNat i = 0x21000 + UInt64.ofNat (off + i) by
      apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add]; omega]
    rw [hc (off + i) (by omega)]
    simp [List.getD_eq_getElem?_getD, hi]
  have hdec : ∀ f : Nat → UInt8, (∀ i < 16, f i = c.fetch i) → decode c.rip f = some (ins, len) := by
    intro f hff
    rw [hr, ← ov_eq f L (hf f hff)]
    exact hd f
  have hin : ∀ i < 16, InRam (c.rip + UInt64.ofNat i).toNat ∧ ¬ Sec (c.rip + UInt64.ofNat i).toNat := by
    intro i hi
    have : (c.rip + UInt64.ofNat i).toNat = 0x21000 + off + i := by rw [hr]; simp [UInt64.toNat_add]; omega
    rw [this]; unfold InRam Sec KeyByte keysLo msgPage; omega
  refine ⟨?_, hdec, fun i hi => (hin i hi).2⟩
  simp only [step1, hdec c.fetch (fun _ _ => rfl)]
  rw [if_pos (List.all_eq_true.mpr fun i hi => hok _ (hin i (by have := List.mem_range.mp hi; omega)).1), hr]

/-- A path of steps the proof follows, from `c` to `c'`. -/
def Reach (H : Hw) (c c' : C) : Prop := ∃ t, Run H (G H) c t ∧ last c t = c'

theorem Reach.refl (H : Hw) (c : C) : Reach H c c := ⟨[], .nil, last_nil c⟩

theorem Reach.trans {H : Hw} {c1 c2 c3 : C} (h1 : Reach H c1 c2) (h2 : Reach H c2 c3) : Reach H c1 c3 := by
  obtain ⟨t1, r1, rfl⟩ := h1
  obtain ⟨t2, r2, rfl⟩ := h2
  exact ⟨t1 ++ t2, r1.append r2, last_append _ _ _⟩

/-- One step: from what `at_gen` gives and the instruction's conditions. -/
theorem reach_step {H : Hw} {P : C → Prop} {c : C} {ins : I} {len : Nat} {next : UInt64}
    (hs : step1 H c = exec H next c ins ∧ GDec c ins len) (hnext : next = c.rip + .ofNat len) (hin : Inside c)
    (hpi : PubIns c next ins)
    (k : ∀ c' e, exec H next c ins = some (c', e) →
      (c'.rip ∈ zr → ins = .xop .pxor 0 0 0 ∨ (c.rip ∈ zr ∧ ∃ a, ins = .movdquSt a 0)) ∧ ∃ c'', Reach H c' c'' ∧ P c'')
    (hsome : (exec H next c ins).isSome) : ∃ c'', Reach H c c'' ∧ P c'' := by
  obtain ⟨⟨c', e⟩, hx⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨-, c'', ⟨t, ht, rfl⟩, hp⟩ := k c' e hx
  have hg : G H c := ⟨ins, len, hs.2.1, hs.2.2, by rw [← hnext]; exact hpi,
    fun c1 e1 hx1 hz => by rw [← hnext] at hx1; exact (k c1 e1 hx1).1 hz⟩
  have hk : Known H c e c' := (known_iff H c c' e).mpr (by rw [hs.1]; exact hx)
  exact ⟨_, ⟨(e, c') :: t, .cons hin hg hk ht, by rw [last_cons]⟩, hp⟩

end Keyproof.Proof
