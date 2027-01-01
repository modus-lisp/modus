import Snpfw.Fwl.EncodeOk

/-!
# Instructions' byte addresses, and what decodes there

The part of snpfw's `Fwl/Machine.lean` that is not about its own machine: `bpos` is an instruction's byte address, `byteMap` the
return addresses of compiled code as such, and `image_decodeL` says what the bytes there decode to.
-/

namespace Snpfw.Fwl

set_option linter.deprecated false

def updN (f : Nat → UInt64) (r : Nat) (v : UInt64) : Nat → UInt64 := fun q => if q = r then v else f q
def ripOf (t : Int) : Nat := (t % 2 ^ 64).toNat

/-! ## Code addresses as byte addresses -/

theorem Instr.size_pos (i : Instr) : 0 < i.size := by
  cases i <;> unfold Instr.size <;> (repeat' split) <;> omega

theorem codeAt_succ (code : List Instr) (k : Nat) (hk : k < code.length) :
    codeAt code (k + 1) = codeAt code k + code[k].size := by
  rw [codeAt_eq code _ hk, codeAt_eq code _ (by omega), List.take_succ_eq_append_getElem hk]
  simp only [sizes, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]; omega

theorem codeAt_lt (code : List Instr) (t t' : Nat) (h : t < t') (h' : t' ≤ code.length) :
    codeAt code t < codeAt code t' := by
  induction t' with
  | zero => omega
  | succ t' ih =>
    rw [codeAt_succ code t' (by omega)]
    have := Instr.size_pos code[t']
    rcases (by omega : t = t' ∨ t < t') with e | e
    · subst e; omega
    · have := ih e (by omega); omega

/-- Instruction `t`'s byte address; past the code, the addresses outside it (`bdec`). -/
def bpos (code : List Instr) (b t : Nat) : Nat :=
  if t ≤ code.length then b + codeAt code t else t - code.length - 1

/-- The instruction at a byte address, or one past the code for addresses outside it. -/
def bdec (code : List Instr) (b : Nat) (v : UInt64) : Nat :=
  match (List.range (code.length + 1)).find? (fun t => b + codeAt code t == v.toNat) with
  | some t => t
  | none => code.length + 1 + v.toNat

/-- Return addresses as the instructions' byte addresses in the image at `b`. -/
def byteMap (code : List Instr) (b : Nat) : AddrMap := ⟨fun t => UInt64.ofNat (bpos code b t), bdec code b⟩

theorem bpos_bdec (code : List Instr) (b : Nat) (v : UInt64) : bpos code b (bdec code b v) = v.toNat := by
  unfold bdec
  split
  · rename_i t ht
    have hm := List.mem_of_find?_eq_some ht
    have hp := List.find?_some ht
    simp only [List.mem_range, beq_iff_eq] at hm hp
    simp only [bpos, if_pos (by omega : t ≤ code.length)]; exact hp
  · simp only [bpos]; rw [if_neg (by omega)]; omega

theorem byteMap_ok (code : List Instr) (b : Nat) (hb : b + sizes code < 2 ^ 64) :
    @AddrMap.Ok (byteMap code b) code.length := by
  intro t ht
  show bdec code b (UInt64.ofNat (bpos code b t)) = t
  have hc := codeAt_le code t
  have e : (UInt64.ofNat (bpos code b t)).toNat = b + codeAt code t := by
    rw [bpos, if_pos ht, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  unfold bdec
  rw [e]
  split
  · rename_i t' ht'
    have hm := List.mem_of_find?_eq_some ht'
    have hp := List.find?_some ht'
    simp only [List.mem_range, beq_iff_eq] at hm hp
    rcases Nat.lt_trichotomy t' t with h | h | h
    · have := codeAt_lt code t' t h ht; omega
    · exact h
    · have := codeAt_lt code t t' h (by omega); omega
  · rename_i hn
    have := List.find?_eq_none.mp hn t (by simp only [List.mem_range]; omega)
    simp at this

theorem Reg.num_inj {r q : Reg} (h : r.num = q.num) : r = q := by
  cases r <;> cases q <;> first | rfl | (simp [Reg.num] at h)

theorem updN_agree {f : Nat → UInt64} {g : Reg → UInt64} (hfg : ∀ q : Reg, f q.num = g q) (r : Reg)
    {v w : UInt64} (hv : v = w) : ∀ q : Reg, updN f r.num v q.num = upd g r w q := by
  intro q
  unfold updN upd
  by_cases h : q = r
  · subst h; simp [hv]
  · rw [if_neg (fun e => h (Reg.num_inj e)), if_neg h]; exact hfg q

theorem setcc_movzx (a : UInt64) (bit : Bool) :
    ((a &&& 0xFFFFFFFFFFFFFF00) ||| (if bit then 1 else 0)) &&& 0xFF = if bit then 1 else 0 := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or]
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc]
  cases bit <;> simp

/-- Instruction `i`, at index `k`, branches or calls only to instructions up to `n`. -/
def tgtOk (n k : Nat) : Instr → Bool
  | .jz off | .jnz off | .jae off | .jmp off => decide (jumpTo k off ≤ n)
  | .callProc t => decide (t ≤ n)
  | _ => true

def targetsGo (n : Nat) : List Instr → Nat → Bool
  | [], _ => true
  | i :: r, k => tgtOk n k i && targetsGo n r (k + 1)

/-- Every branch and call targets an instruction of the code (or its end). -/
def targetsOk (code : List Instr) : Bool := targetsGo code.length code 0

theorem targetsGo_at (n : Nat) : ∀ (l : List Instr) (k : Nat), targetsGo n l k = true →
    ∀ j (hj : j < l.length), tgtOk n (k + j) l[j] = true
  | [], _, _, j, hj => by simp at hj
  | i :: r, k, h, j, hj => by
    simp only [targetsGo, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := targetsGo_at n r (k + 1) h.2 j (by simp at hj; omega)
      rw [show k + (j + 1) = k + 1 + j by omega]; simpa using this

theorem decodeL_cons {here : Nat} {l : List Piece} {n : Nat} {p : MInstr × Nat} {ps : List (MInstr × Nat)}
    (h : decodeL here l (n + 1) = some (p :: ps)) :
    decode here l = some p ∧ decodeL (here + p.2) (l.drop p.2) n = some ps := by
  simp only [decodeL] at h
  cases hd : decode here l with
  | none => rw [hd] at h; cases h
  | some q =>
    rw [hd] at h
    cases hl : decodeL (here + q.2) (l.drop q.2) n with
    | none => simp [hl] at h
    | some qs =>
      simp only [hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        List.cons.injEq] at h
      obtain ⟨e1, e2⟩ := h
      subst e1 e2; exact ⟨rfl, hl⟩

theorem image_decodeL (code : List Instr) (h : encOk code = true) (b k : Nat) (hk : k < code.length) :
    decodeL (b + codeAt code k) ((image code).drop (codeAt code k))
      (code[k].mach k (fun t => b + codeAt code t) (fun nm => b + tabAt code nm)).length =
      some ((code[k].mach k (fun t => b + codeAt code t) (fun nm => b + tabAt code nm)).zip code[k].lens) := by
  obtain ⟨rest, e⟩ := image_at code k hk
  rw [e, ← enc_shift k (codeAt code k) b]
  exact enc_decodeL _ _ _ _ _ rest ((fits_shift _ _ _ _ _ _).2 (fits_of_encOk code h k hk))

theorem decodeL_one {here : Nat} {l : List Piece} {mi : MInstr} {len : Nat}
    (h : decodeL here l 1 = some [(mi, len)]) : decode here l = some (mi, len) := (decodeL_cons h).1

theorem addr_toNat (N : Nat) (a : UInt64) (h : N + 8 * a.toNat < 2 ^ 64) :
    (UInt64.ofInt (N : Int) + a * 8).toNat = N + 8 * a.toNat := by
  simp only [UInt64.ofInt, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
  have : (8 : UInt64).toNat = 8 := rfl
  rw [this]; omega

theorem ripOf_nat (N : Nat) (h : N < 2 ^ 64) : ripOf (N : Int) = N := by unfold ripOf; omega

theorem rd64_length {l : List Piece} {w : Nat} (h : rd64 l = some w) : 8 ≤ l.length := by
  simp only [rd64] at h
  cases h1 : rd32 l with
  | none => simp [h1] at h
  | some lo =>
    cases h2 : rd32 (l.drop 4) with
    | none => simp [h1, h2] at h
    | some hi =>
      have r32 : ∀ l' : List Piece, ∀ v, rd32 l' = some v → 4 ≤ l'.length := by
        intro l' v hv
        match l', hv with
        | .byte _ :: .byte _ :: .byte _ :: .byte _ :: _, _ => simp
      have := r32 _ _ h2; simp at this; omega

theorem sizes_le_image (code : List Instr) : sizes code ≤ (image code).length := by
  simp [image, encFrom_length]

theorem PrimOp.sym_inj {p q : PrimOp} (h : p.sym = q.sym) : p = q := by
  cases p <;> cases q <;> first | rfl | (simp [PrimOp.sym, PrimOp.asm] at h)

theorem updN_agree2 {f : Nat → UInt64} {g : Reg → UInt64} (hfg : ∀ q : Reg, f q.num = g q) (r : Reg)
    {u v w : UInt64} (hv : v = w) : ∀ q : Reg, updN (updN f r.num u) r.num v q.num = upd g r w q := by
  intro q
  unfold updN upd
  by_cases h : q = r
  · subst h; simp [hv]
  · rw [if_neg (fun e => h (Reg.num_inj e)), if_neg (fun e => h (Reg.num_inj e)), if_neg h]; exact hfg q

end Snpfw.Fwl
