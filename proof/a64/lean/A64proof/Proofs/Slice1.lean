import A64proof.Proofs.CmpImm

/-!
# Slice 1: every template proved so far, in one statement

The register ops, moves, compares and branches: for each well-formed op of the slice the
template implements `Mvmproof.step` in one of four forms: `Impl` (writes a register),
`ImplC` (sets the condition), `BImpl` (a conditional branch) or the unconditional `b`.
-/

namespace A64proof
open Mvmproof

variable [Loc]

def InSlice : Op → Bool
  | .mov .. | .li .. | .add .. | .sub .. | .adds .. | .subs .. | .band .. | .bor .. | .bxor ..
  | .neg .. | .shl .. | .shr .. | .sar .. | .inc .. | .dec ..
  | .cmp .. | .test .. | .cmpImm .. | .testImm ..
  | .br | .beq | .bne | .blt | .bge | .ble | .bgt | .bvs | .bnull .. | .bnnull .. => true
  | _ => false

def Proved (o : Op) : Prop :=
  (∃ rs d, Impl o rs d) ∨ (∃ rs, ImplC o rs) ∨ (∃ pre c rs, BImpl o pre c rs) ∨
    (emit o = [eB] ∧ ∀ s, Mvmproof.step s o = .jump s)

theorem slice1 : ∀ o, InSlice o = true → o.ok → Proved o
  | .mov _ _, _, h => .inl ⟨_, _, mov_impl h.1 h.2⟩
  | .li _ _, _, h => .inl ⟨_, _, li_impl h _⟩
  | .add .., _, h => .inl ⟨_, _, add_impl h.1 h.2.1 h.2.2⟩
  | .sub .., _, h => .inl ⟨_, _, sub_impl h.1 h.2.1 h.2.2⟩
  | .adds .., _, h => .inl ⟨_, _, adds_impl h.1 h.2.1 h.2.2⟩
  | .subs .., _, h => .inl ⟨_, _, subs_impl h.1 h.2.1 h.2.2⟩
  | .band .., _, h => .inl ⟨_, _, band_impl h.1 h.2.1 h.2.2⟩
  | .bor .., _, h => .inl ⟨_, _, bor_impl h.1 h.2.1 h.2.2⟩
  | .bxor .., _, h => .inl ⟨_, _, bxor_impl h.1 h.2.1 h.2.2⟩
  | .neg .., _, h => .inl ⟨_, _, neg_impl h.1 h.2⟩
  | .shl .., _, h => .inl ⟨_, _, shl_impl h.1 h.2 _⟩
  | .shr .., _, h => .inl ⟨_, _, shr_impl h.1 h.2 _⟩
  | .sar .., _, h => .inl ⟨_, _, sar_impl h.1 h.2 _⟩
  | .inc _, _, h => .inl ⟨_, _, inc_impl h⟩
  | .dec _, _, h => .inl ⟨_, _, dec_impl h⟩
  | .cmp .., _, h => .inr (.inl ⟨_, cmp_impl h.1 h.2⟩)
  | .test .., _, h => .inr (.inl ⟨_, test_impl h.1 h.2⟩)
  | .cmpImm .., _, h => .inr (.inl ⟨_, cmpImm_impl h _⟩)
  | .testImm .., _, h => .inr (.inl ⟨_, testImm_impl h _⟩)
  | .br, _, _ => .inr (.inr (.inr ⟨br_emit, br_step⟩))
  | .beq, _, _ => .inr (.inr (.inl ⟨_, _, _, beq_impl⟩))
  | .bne, _, _ => .inr (.inr (.inl ⟨_, _, _, bne_impl⟩))
  | .blt, _, _ => .inr (.inr (.inl ⟨_, _, _, blt_impl⟩))
  | .bge, _, _ => .inr (.inr (.inl ⟨_, _, _, bge_impl⟩))
  | .ble, _, _ => .inr (.inr (.inl ⟨_, _, _, ble_impl⟩))
  | .bgt, _, _ => .inr (.inr (.inl ⟨_, _, _, bgt_impl⟩))
  | .bvs, _, _ => .inr (.inr (.inl ⟨_, _, _, bvs_impl⟩))
  | .bnull _, _, h => .inr (.inr (.inl ⟨_, _, _, bnull_impl h⟩))
  | .bnnull _, _, h => .inr (.inr (.inl ⟨_, _, _, bnnull_impl h⟩))
  | .mul .., hs, _ => nomatch hs
  | .div .., hs, _ => nomatch hs
  | .mod .., hs, _ => nomatch hs
  | .car .., hs, _ => nomatch hs
  | .cdr .., hs, _ => nomatch hs
  | .objRef .., hs, _ => nomatch hs
  | .aref .., hs, _ => nomatch hs
  | .load .., hs, _ => nomatch hs
  | .objTag .., hs, _ => nomatch hs
  | .consp .., hs, _ => nomatch hs
  | .atom .., hs, _ => nomatch hs
  | .objSubtag .., hs, _ => nomatch hs
  | .arrayLen .., hs, _ => nomatch hs
  | .setcar .., hs, _ => nomatch hs
  | .setcdr .., hs, _ => nomatch hs
  | .objSet .., hs, _ => nomatch hs
  | .aset .., hs, _ => nomatch hs
  | .store .., hs, _ => nomatch hs
  | .cons .., hs, _ => nomatch hs
  | .allocCons .., hs, _ => nomatch hs
  | .allocObj .., hs, _ => nomatch hs
  | .allocVec .., hs, _ => nomatch hs
  | .gcCheck .., hs, _ => nomatch hs
  | .gcCheckN .., hs, _ => nomatch hs
  | .gcCheckR .., hs, _ => nomatch hs

end A64proof
