import Snpfw.Fwl.Decode

/-!
# The encoder is right: each instruction's bytes decode to what it stands for

`enc_decode`: for every instruction whose displacements, immediates and branch offsets fit
the 32-bit fields (`Instr.fits`), its bytes decode (by `Fwl/Decode.lean`, the manual's tables)
to `Instr.mach` of it.  `image_decode` (below) carries that to the whole image.
-/

namespace Snpfw.Fwl

theorem le_cons (k n : Nat) : le (k + 1) n = UInt8.ofNat (n % 256) :: le k (n / 256) := rfl

theorem rd32_le (n : Nat) (rest : List Piece) : rd32 (bytes (le 4 n) ++ rest) = some (n % 2 ^ 32) := by
  simp only [le, bytes, List.map_cons, List.map_nil, List.cons_append, List.nil_append, rd32,
    UInt8.toNat_ofNat', Option.some.injEq]
  omega

theorem rd64_le (n : Nat) (rest : List Piece) : rd64 (bytes (le 8 n) ++ rest) = some (n % 2 ^ 64) := by
  have e : le 8 n = le 4 n ++ le 4 (n / 2 ^ 32) := by
    simp only [le]; congr 4 <;> simp only [Nat.div_div_eq_div_mul] <;> rfl
  have hl : (bytes (le 4 n)).length = 4 := by simp [bytes, le]
  simp only [rd64, e]
  rw [show bytes (le 4 n ++ le 4 (n / 2 ^ 32)) = bytes (le 4 n) ++ bytes (le 4 (n / 2 ^ 32)) from
    List.map_append, List.append_assoc, rd32_le, List.drop_left' hl, rd32_le]
  simp only [bind, Option.bind, pure, Option.some.injEq]
  omega

theorem rd32_le' (n : Nat) (rest : List Piece) :
    rd32 ((le 4 n).map Piece.byte ++ rest) = some (n % 2 ^ 32) := rd32_le n rest
theorem rd64_le' (n : Nat) (rest : List Piece) :
    rd64 ((le 8 n).map Piece.byte ++ rest) = some (n % 2 ^ 64) := rd64_le n rest
theorem ofNat_toNat_mod (n : UInt64) : UInt64.ofNat (n.toNat % 2 ^ 64) = n := by
  rw [Nat.mod_eq_of_lt n.toNat_lt]; exact UInt64.ofNat_toNat

/-- A 64-bit value a 32-bit field holds, sign-extended. -/
def Fits32 (d : UInt64) : Prop := d.toNat < 2 ^ 31 ∨ 2 ^ 64 - 2 ^ 31 ≤ d.toNat

theorem sext_fits (d : UInt64) (h : Fits32 d) : sext (d.toNat % 2 ^ 32) = d := by
  have hd := d.toNat_lt
  apply UInt64.toNat_inj.mp
  unfold sext Fits32 at *
  split <;> simp only [UInt64.toNat_ofNat'] <;> omega

theorem sextI_fits (x : Int) (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) : sextI (x % 2 ^ 32).toNat = x := by
  unfold sextI
  split <;> omega

def RelFits (x : Int) : Prop := -2 ^ 31 ≤ x ∧ x < 2 ^ 31

/-- Its fields hold what it needs: displacements and immediates fit 32 bits, branch offsets
(from `here`) fit a signed 32-bit field. -/
def Instr.fits (k here : Nat) (at_ : Nat → Nat) (tab : String → Nat) : Instr → Prop
  | .load _ d | .store d _ | .cmpMem d | .incMem d => Fits32 d
  | .subRsp n | .addRsp n | .cmpImm n => n.toNat < 2 ^ 31
  | .jz off | .jnz off | .jae off => RelFits ((at_ (jumpTo k off) : Int) - (here + 6))
  | .jmp off => RelFits ((at_ (jumpTo k off) : Int) - (here + 5))
  | .callProc t => RelFits ((at_ t : Int) - (here + 5))
  | .callPrim p => RelFits ((tab p.sym : Int) - (here + 5))
  | .callFail => RelFits ((tab "fw_prim_fail" : Int) - (here + 5))
  | .loadTab nm _ => RelFits ((tab nm : Int) - (here + 7))
  | _ => True

theorem rd32_le32 (x : Int) (rest : List Piece) :
    rd32 ((le32 x).map Piece.byte ++ rest) = some (x % 2 ^ 32).toNat := by
  rw [le32, rd32_le']; congr 1; omega

theorem rel_target (here : Nat) (size t : Int) (h : RelFits (t - (here + size))) :
    (here : Int) + size + sextI ((t - (here + size)) % 2 ^ 32).toNat = t := by
  rw [sextI_fits _ h.1 h.2]; omega

theorem drop_le4 (n : Nat) (r : List Piece) : List.drop 4 ((le 4 n).map Piece.byte ++ r) = r := by
  simp [le]
theorem drop_le32 (x : Int) (r : List Piece) : List.drop 4 ((le32 x).map Piece.byte ++ r) = r := by
  simp [le32, le]

theorem decode_call (here : Nat) (x : Int) (rest : List Piece) :
    decode here (.byte 0xE8 :: ((le32 x).map Piece.byte ++ rest)) =
      some (.call (here + 5 + sextI (x % 2 ^ 32).toNat), 5) := by
  have h := rd32_le32 x rest
  simp only [le32, le, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h ⊢
  simp only [decode]
  simp only [h]
  rfl

set_option maxHeartbeats 4000000 in
/-- **Each instruction's bytes decode to what it stands for.** -/
theorem enc_decode (k here : Nat) (at_ : Nat → Nat) (tab : String → Nat) (i : Instr)
    (rest : List Piece) (h : i.fits k here at_ tab) :
    decodeN here (i.enc k here at_ tab ++ rest) (i.mach k at_ tab).length = some (i.mach k at_ tab) := by
  cases i with
  | movImm d n => cases d <;> simp [Instr.enc, Instr.mach, decodeN, decode, decodeRexW, rexW, Reg.num, bytes, rd64_le']
  | mov d s => cases d <;> cases s <;> simp [Instr.enc, Instr.mach, decodeN, decode, decodeRexW, rexW, Reg.num, bytes, modrm]
  | load d n => cases d <;> simp [Instr.enc, Instr.mach, decodeN, decode, decodeRexW, rexW, Reg.num, bytes, rd32_le', modrm, sext_fits n h]
  | store n d => cases d <;> simp [Instr.enc, Instr.mach, decodeN, decode, decodeRexW, rexW, Reg.num, bytes, rd32_le', modrm, sext_fits n h]
  | push d => cases d <;> simp [Instr.enc, Instr.mach, decodeN, decode, Reg.num, bytes]
  | pop d => cases d <;> simp [Instr.enc, Instr.mach, decodeN, decode, Reg.num, bytes]
  | alu op => cases op <;> simp [Instr.enc, Instr.mach, decodeN, decode, decodeRexW, bytes, isByte]
  | subRsp n => simp [Instr.enc, Instr.mach, decodeN, decode, decodeRexW, bytes, rd32_le', sext_fits n (.inl h)]
  | addRsp n => simp [Instr.enc, Instr.mach, decodeN, decode, decodeRexW, bytes, rd32_le', sext_fits n (.inl h)]
  | cmpImm n => simp [Instr.enc, Instr.mach, decodeN, decode, decodeRexW, bytes, rd32_le', sext_fits n (.inl h)]
  | cmpMem n => simp [Instr.enc, Instr.mach, decodeN, decode, decodeRexW, bytes, rd32_le', sext_fits n h]
  | incMem n => simp [Instr.enc, Instr.mach, decodeN, decode, decodeRexW, bytes, rd32_le', sext_fits n h, isByte, drop_le4]
  | callPrim p =>
    cases p <;> simp only [Instr.enc, Instr.mach, PrimOp.routine, Option.isSome, if_true, if_false,
      Bool.false_eq_true] <;>
    first
    | (simp [decodeN, decode, relTo, PrimOp.sym, PrimOp.asm]; done)
    | (simp [decodeN, bytes, decode_call]; exact rel_target here 5 _ h)
  | callFail => simp [Instr.enc, Instr.mach, decodeN, bytes, decode_call]; exact rel_target here 5 _ h
  | cmp => simp [Instr.enc, Instr.mach, decodeN, decode, decodeRexW, bytes]
  | setcc cc => cases cc <;> simp [Instr.enc, Instr.mach, decodeN, decode, decode0F, bytes, isByte, CmpOp.op]
  | xor1 => simp [Instr.enc, Instr.mach, decodeN, decode, bytes, isByte]
  | test => simp [Instr.enc, Instr.mach, decodeN, decode, bytes, isByte]
  | ret => simp [Instr.enc, Instr.mach, decodeN, decode, bytes]
  | jz off => simp [Instr.enc, Instr.mach, decodeN, decode, decode0F, bytes, rd32_le32]; exact rel_target here 6 _ h
  | jnz off => simp [Instr.enc, Instr.mach, decodeN, decode, decode0F, bytes, rd32_le32]; exact rel_target here 6 _ h
  | jae off => simp [Instr.enc, Instr.mach, decodeN, decode, decode0F, bytes, rd32_le32]; exact rel_target here 6 _ h
  | jmp off => simp [Instr.enc, Instr.mach, decodeN, decode, bytes, rd32_le32]; exact rel_target here 5 _ h
  | callProc t => simp [Instr.enc, Instr.mach, decodeN, bytes, decode_call]; exact rel_target here 5 _ h
  | loadTab nm t => simp [Instr.enc, Instr.mach, decodeN, decode, decodeRexW, bytes, rd32_le32, isByte, drop_le32]; exact rel_target here 7 _ h

/-- `n` instructions from byte `here`, each with its length. -/
def decodeL (here : Nat) (l : List Piece) : Nat → Option (List (MInstr × Nat))
  | 0 => some []
  | n + 1 => do
    let (m, len) ← decode here l
    let ms ← decodeL (here + len) (l.drop len) n
    pure ((m, len) :: ms)

/-- The lengths of the machine instructions an instruction stands for. -/
def Instr.lens (i : Instr) : List Nat :=
  match i with
  | .setcc _ => [3, 3]
  | .loadTab _ _ => [7, 4]
  | _ => [i.size]

set_option maxHeartbeats 4000000 in
/-- `enc_decode`, with each machine instruction's length. -/
theorem enc_decodeL (k here : Nat) (at_ : Nat → Nat) (tab : String → Nat) (i : Instr)
    (rest : List Piece) (h : i.fits k here at_ tab) :
    decodeL here (i.enc k here at_ tab ++ rest) (i.mach k at_ tab).length =
      some ((i.mach k at_ tab).zip i.lens) := by
  cases i with
  | movImm d n => cases d <;> simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, decodeRexW, rexW, Reg.num, bytes, rd64_le']
  | mov d s => cases d <;> cases s <;> simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, decodeRexW, rexW, Reg.num, bytes, modrm]
  | load d n => cases d <;> simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, decodeRexW, rexW, Reg.num, bytes, rd32_le', modrm, sext_fits n h]
  | store n d => cases d <;> simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, decodeRexW, rexW, Reg.num, bytes, rd32_le', modrm, sext_fits n h]
  | push d => cases d <;> simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, Reg.num, bytes]
  | pop d => cases d <;> simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, Reg.num, bytes]
  | alu op => cases op <;> simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, decodeRexW, bytes, isByte]
  | subRsp n => simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, decodeRexW, bytes, rd32_le', sext_fits n (.inl h)]
  | addRsp n => simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, decodeRexW, bytes, rd32_le', sext_fits n (.inl h)]
  | cmpImm n => simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, decodeRexW, bytes, rd32_le', sext_fits n (.inl h)]
  | cmpMem n => simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, decodeRexW, bytes, rd32_le', sext_fits n h]
  | incMem n => simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, decodeRexW, bytes, rd32_le', sext_fits n h, isByte, drop_le4]
  | callPrim p =>
    cases p <;> simp only [Instr.enc, Instr.mach, PrimOp.routine, Option.isSome, if_true, if_false,
      Bool.false_eq_true] <;>
    first
    | (simp [Instr.lens, Instr.size, decodeL, decode, relTo, PrimOp.sym, PrimOp.asm]; done)
    | (simp [Instr.lens, Instr.size, decodeL, bytes, decode_call]; exact rel_target here 5 _ h)
  | callFail => simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, bytes, decode_call]; exact rel_target here 5 _ h
  | cmp => simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, decodeRexW, bytes]
  | setcc cc => cases cc <;> simp [Instr.enc, Instr.mach, Instr.lens, decodeL, decode, decode0F, bytes, isByte, CmpOp.op]
  | xor1 => simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, bytes, isByte]
  | test => simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, bytes, isByte]
  | ret => simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, bytes]
  | jz off => simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, decode0F, bytes, rd32_le32]; exact rel_target here 6 _ h
  | jnz off => simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, decode0F, bytes, rd32_le32]; exact rel_target here 6 _ h
  | jae off => simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, decode0F, bytes, rd32_le32]; exact rel_target here 6 _ h
  | jmp off => simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, decode, bytes, rd32_le32]; exact rel_target here 5 _ h
  | callProc t => simp [Instr.enc, Instr.mach, Instr.lens, Instr.size, decodeL, bytes, decode_call]; exact rel_target here 5 _ h
  | loadTab nm t => simp [Instr.enc, Instr.mach, Instr.lens, decodeL, decode, decodeRexW, bytes, rd32_le32, isByte, drop_le32]; exact rel_target here 7 _ h

/-- The encoding depends only on differences of addresses: moving the code and the tables by
`b` bytes changes no byte. -/
theorem enc_shift (k here b : Nat) (at_ : Nat → Nat) (tab : String → Nat) (i : Instr) :
    i.enc k (b + here) (fun t => b + at_ t) (fun nm => b + tab nm) = i.enc k here at_ tab := by
  have e : ∀ x y z : Int, (b : Int) + x - (b + y + z) = x - (y + z) := fun x y z => by omega
  cases i <;> first | rfl | simp only [Instr.enc, Int.natCast_add, e]

theorem fits_shift (k here b : Nat) (at_ : Nat → Nat) (tab : String → Nat) (i : Instr) :
    i.fits k (b + here) (fun t => b + at_ t) (fun nm => b + tab nm) ↔ i.fits k here at_ tab := by
  have e : ∀ x y z : Int, (b : Int) + x - (b + y + z) = x - (y + z) := fun x y z => by omega
  cases i <;> first | exact Iff.rfl | simp only [Instr.fits, Int.natCast_add, e]

end Snpfw.Fwl

namespace Snpfw.Fwl

theorem enc_length (k a : Nat) (at_ : Nat → Nat) (tab : String → Nat) (i : Instr) :
    (i.enc k a at_ tab).length = i.size := by
  cases i with
  | push s => cases s <;> rfl
  | pop s => cases s <;> rfl
  | alu op => cases op <;> rfl
  | callPrim p => cases p <;> simp [Instr.enc, Instr.size, PrimOp.routine, bytes, le, le32, relTo]
  | _ => simp [Instr.enc, Instr.size, bytes, le, le32, relTo]

def sizes (l : List Instr) : Nat := (l.map Instr.size).sum

theorem encFrom_length (code : List Instr) : ∀ (l : List Instr) (k a : Nat),
    (encFrom code l k a).length = sizes l
  | [], _, _ => rfl
  | i :: l, k, a => by
    simp [encFrom, enc_length, encFrom_length code l, sizes]

theorem encFrom_drop (code : List Instr) : ∀ (l : List Instr) (k a j : Nat) (hj : j < l.length),
    (encFrom code l k a).drop (sizes (l.take j)) =
      l[j].enc (k + j) (a + sizes (l.take j)) (codeAt code) (tabAt code) ++
        encFrom code (l.drop (j + 1)) (k + j + 1) (a + sizes (l.take j) + l[j].size)
  | [], _, _, _, hj => by simp at hj
  | i :: l, k, a, 0, _ => by simp [encFrom, sizes]
  | i :: l, k, a, j + 1, hj => by
    have ih := encFrom_drop code l (k + 1) (a + i.size) j (by simp at hj; omega)
    simp only [encFrom, List.take_succ_cons, sizes, List.map_cons, List.sum_cons] at ih ⊢
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [enc_length]; omega),
      List.nil_append, enc_length, show i.size + (l.take j |>.map Instr.size).sum - i.size =
      (l.take j |>.map Instr.size).sum by omega, ih]
    simp only [List.getElem_cons_succ, List.drop_succ_cons]
    rw [show k + 1 + j = k + (j + 1) by omega,
      show a + i.size + (l.take j |>.map Instr.size).sum = a + (i.size + (l.take j |>.map Instr.size).sum) by omega]

theorem foldl_size : ∀ (l : List Instr) (a : Nat),
    l.foldl (fun a i => a + i.size) a = a + sizes l
  | [], a => by simp [sizes]
  | i :: l, a => by rw [List.foldl_cons, foldl_size l]; simp [sizes]; omega

theorem codeAt_eq (code : List Instr) (k : Nat) (hk : k ≤ code.length) :
    codeAt code k = sizes (code.take k) := by
  have hl : k < (offsets code).length := by simp [offsets, List.length_scanl]; omega
  have e : (List.scanl (fun a (i : Instr) => a + i.size) 0 code)[k]'(by simpa [offsets] using hl) =
      sizes (code.take k) := by rw [List.getElem_scanl, foldl_size, Nat.zero_add]
  unfold codeAt offsets at *
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, e]

theorem sizes_take_le (l : List Instr) (k : Nat) : sizes (l.take k) ≤ sizes l := by
  induction l generalizing k with
  | nil => simp [sizes]
  | cons i l ih => cases k <;> simp [sizes] at * <;> have := ih ‹_› <;> omega

theorem codeAt_le (code : List Instr) (t : Nat) : codeAt code t ≤ sizes code := by
  by_cases h : t ≤ code.length
  · rw [codeAt_eq code t h]; exact sizes_take_le _ _
  · have : (offsets code).length ≤ t := by simp [offsets, List.length_scanl]; omega
    simp [codeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none this]

/-- Instruction `k`'s bytes are at its address in the image. -/
theorem image_at (code : List Instr) (k : Nat) (hk : k < code.length) :
    ∃ rest, (image code).drop (codeAt code k) =
      code[k].enc k (codeAt code k) (codeAt code) (tabAt code) ++ rest := by
  have e := encFrom_drop code code 0 0 k hk
  simp only [Nat.zero_add] at e
  rw [codeAt_eq code k (by omega), image, List.append_assoc, List.drop_append_of_le_length
    (by rw [encFrom_length]; exact sizes_take_le _ _), e, List.append_assoc]
  exact ⟨_, rfl⟩

/-! ## The fields fit -/

def Instr.localOk : Instr → Bool
  | .load _ d | .store d _ | .cmpMem d | .incMem d => d.toNat < 2 ^ 31 || 2 ^ 64 - 2 ^ 31 ≤ d.toNat
  | .subRsp n | .addRsp n | .cmpImm n => n.toNat < 2 ^ 31
  | _ => true

/-- What makes every field fit: each displacement and immediate does, and the image's code and
tables are below 2^30 bytes (so every branch offset fits). -/
def encOk (code : List Instr) : Bool :=
  code.all Instr.localOk && decide (sizes code + routines.length < 2 ^ 30) &&
    (tableLayout code).all fun e => decide (e.2.2 < 2 ^ 30)

set_option maxRecDepth 20000 in
theorem routines_length : routines.length = 114 := rfl

theorem primOff_le (p : PrimOp) : primOff p ≤ routines.length := by
  rw [routines_length]; cases p <;> decide

theorem tabAt_lt (code : List Instr) (h : encOk code = true) (nm : String) : tabAt code nm < 2 ^ 30 := by
  simp only [encOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  unfold tabAt
  split
  · next p _ => rw [foldl_size]; have := primOff_le p; omega
  · split
    · rw [foldl_size]; rw [routines_length] at h; omega
    · cases hf : (tableLayout code).find? (·.1 == nm) with
      | none => simp
      | some e => simpa using h.2 e (List.mem_of_find?_eq_some hf)

theorem fits_of_encOk (code : List Instr) (h : encOk code = true) (k : Nat) (hk : k < code.length) :
    code[k].fits k (codeAt code k) (codeAt code) (tabAt code) := by
  have hl : code[k].localOk = true := by
    simp only [encOk, Bool.and_eq_true, List.all_eq_true] at h; exact h.1.1 _ (List.getElem_mem hk)
  have hs : sizes code < 2 ^ 30 := by
    simp only [encOk, Bool.and_eq_true, decide_eq_true_eq] at h; omega
  have ha := codeAt_le code k
  have hT := fun t => codeAt_le code t
  have hb := tabAt_lt code h
  generalize code[k] = i at hl ⊢
  cases i with
  | load _ d | store d _ | cmpMem d | incMem d =>
    simp only [Instr.localOk, Bool.or_eq_true, decide_eq_true_eq] at hl; exact hl
  | subRsp n | addRsp n | cmpImm n =>
    simp only [Instr.localOk, decide_eq_true_eq] at hl; exact hl
  | jz off | jnz off | jae off | jmp off =>
    have := hT (jumpTo k off); simp only [Instr.fits, RelFits]; omega
  | callProc t => have := hT t; simp only [Instr.fits, RelFits]; omega
  | loadTab nm _ => have := hb nm; simp only [Instr.fits, RelFits]; omega
  | callPrim p => have := hb p.sym; simp only [Instr.fits, RelFits]; omega
  | callFail => have := hb "fw_prim_fail"; simp only [Instr.fits, RelFits]; omega
  | _ => trivial

/-- **The image decodes to the program**: at instruction `k`'s byte address are the machine
instructions it stands for, every branch to the byte address of the instruction the compiler
meant, every table address the table's. -/
theorem image_decode (code : List Instr) (h : encOk code = true) (k : Nat) (hk : k < code.length) :
    decodeN (codeAt code k) ((image code).drop (codeAt code k))
      (code[k].mach k (codeAt code) (tabAt code)).length =
      some (code[k].mach k (codeAt code) (tabAt code)) := by
  obtain ⟨rest, e⟩ := image_at code k hk
  rw [e]
  exact enc_decode k _ _ _ _ rest (fits_of_encOk code h k hk)

/-! ## The tables' bytes -/

/-- The layout runs upward from `pos`: each table at or above the end of the one before. -/
def chainOk : List (String × List UInt64 × Nat) → Nat → Bool
  | [], _ => true
  | (_, t, a) :: r, pos => decide (pos ≤ a) && chainOk r (a + 8 * t.length)

/-- What makes the tables' bytes right: the layout chains upward from the code's end, and
every `loadTab nm t` finds its own table `t` under `nm`. -/
def tabOk (code : List Instr) : Bool :=
  chainOk (tableLayout code) (sizes code + routines.length) &&
    code.all fun i => match i with
      | .loadTab nm t => (primOrder.find? (·.sym == nm)).isNone && nm != "fw_prim_fail" &&
          ((tableLayout code).find? (·.1 == nm)).map (·.2.1) == some t
      | _ => true

theorem le_length : ∀ (k n : Nat), (le k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [le, le_length k]

theorem words_length (t : List UInt64) :
    (t.flatMap fun w => bytes (le 8 w.toNat)).length = 8 * t.length := by
  induction t with
  | nil => rfl
  | cons w t ih =>
    rw [List.flatMap_cons, List.length_append, ih]; simp only [bytes, List.length_map, le_length,
      List.length_cons]; omega

theorem words_drop (t : List UInt64) (j : Nat) (hj : j < t.length) (rest : List Piece) :
    ∃ r, ((t.flatMap fun w => bytes (le 8 w.toNat)) ++ rest).drop (8 * j) =
      bytes (le 8 t[j].toNat) ++ r := by
  induction t generalizing j with
  | nil => simp at hj
  | cons w t ih =>
    cases j with
    | zero => exact ⟨(t.flatMap fun w => bytes (le 8 w.toNat)) ++ rest, by simp only [Nat.mul_zero,
        List.drop_zero, List.flatMap_cons, List.append_assoc, List.getElem_cons_zero]⟩
    | succ j =>
      obtain ⟨r, e⟩ := ih j (by simp at hj; omega)
      refine ⟨r, ?_⟩
      have hl : (bytes (le 8 w.toNat)).length = 8 := by simp [bytes, le_length]
      rw [List.flatMap_cons, List.append_assoc, show 8 * (j + 1) = 8 + 8 * j by omega,
        ← List.drop_drop, List.drop_left' hl, e, List.getElem_cons_succ]

theorem chain_le : ∀ (tl : List (String × List UInt64 × Nat)) (pos : Nat) (p : _ → Bool) (e),
    chainOk tl pos = true → tl.find? p = some e → pos ≤ e.2.2
  | [], _, _, _, _, hf => by simp at hf
  | (n, t, a) :: r, pos, p, e, hc, hf => by
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [List.find?_cons] at hf
    split at hf
    · cases hf; exact hc.1
    · have := chain_le r _ p e hc.2 hf; omega

theorem tableBytes_drop : ∀ (tl : List (String × List UInt64 × Nat)) (pos : Nat) (p : _ → Bool)
    (n : String) (t : List UInt64) (a j : Nat), chainOk tl pos = true →
    tl.find? p = some (n, t, a) → ∀ (hj : j < t.length),
    ∃ r, (tableBytes tl pos).drop (a - pos + 8 * j) = bytes (le 8 t[j].toNat) ++ r
  | [], _, _, _, _, _, _, _, hf, _ => by simp at hf
  | (n0, t0, a0) :: r, pos, p, n, t, a, j, hc, hf, hj => by
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hz : (bytes (List.replicate (a0 - pos) 0)).length = a0 - pos := by simp [bytes]
    rw [List.find?_cons] at hf
    simp only [tableBytes, List.append_assoc]
    split at hf
    · cases hf
      rw [← List.drop_drop, List.drop_left' hz]
      exact words_drop _ j hj _
    · have ha : a0 + 8 * t0.length ≤ a := chain_le r _ p _ hc.2 hf
      obtain ⟨r', e⟩ := tableBytes_drop r _ p n t a j hc.2 hf hj
      refine ⟨r', ?_⟩
      rw [show a - pos + 8 * j = (a0 - pos) + (8 * t0.length + (a - (a0 + 8 * t0.length) + 8 * j))
        by omega, ← List.drop_drop, List.drop_left' hz,
        ← List.drop_drop, List.drop_left' (words_length t0), e]

/-- **The tables are in the image**: for every `loadTab nm t` in the code, the image holds
`t`'s words, little-endian, at table `nm`'s address. -/
theorem table_bytes (code : List Instr) (h : tabOk code = true) (k : Nat) (hk : k < code.length)
    (nm : String) (t : List UInt64) (hi : code[k] = .loadTab nm t) (j : Nat) (hj : j < t.length) :
    rd64 ((image code).drop (tabAt code nm + 8 * j)) = some t[j].toNat := by
  simp only [tabOk, Bool.and_eq_true, List.all_eq_true] at h
  have hl := h.2 _ (List.getElem_mem hk)
  rw [hi] at hl
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, bne_iff_ne, ne_eq] at hl
  obtain ⟨⟨hp, hne⟩, hl⟩ := hl
  cases hf : (tableLayout code).find? (·.1 == nm) with
  | none => rw [hf] at hl; cases hl
  | some e =>
    obtain ⟨n', t', a⟩ := e
    rw [hf] at hl; simp only [Option.map_some, Option.some.injEq] at hl; subst hl
    have ha : sizes code + routines.length ≤ a := chain_le _ _ _ _ h.1 hf
    obtain ⟨r, e⟩ := tableBytes_drop _ _ _ _ _ _ j h.1 hf hj
    have htab : tabAt code nm = a := by simp [tabAt, hp, hne, hf]
    have hel : (encFrom code code 0 0 ++ bytes routines).length = sizes code + routines.length := by
      simp [encFrom_length, bytes]
    rw [htab, image, foldl_size, Nat.zero_add,
      show a + 8 * j = (encFrom code code 0 0 ++ bytes routines).length +
        (a - (sizes code + routines.length) + 8 * j) by omega,
      List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
      e, rd64_le, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]

end Snpfw.Fwl
