import Stage0.Proofs.Memory
import Snpfw.Fwl.Addr

/-!
# Runs of the CPU, and what decodes where

`Safe H Z n w`: `n` steps from `w`, whatever they are, keep to what the statement claims.  The proof is that every state stage 0 gets to
is `Safe` for every `n`; a loop needs no bound for that.  Then: what the bytes of the compiled code and of its routines decode to.
-/

namespace Stage0.Proofs
open Snpfw Snpfw.Fwl

set_option autoImplicit false

/-- What the two theorems say of a state. -/
def Fine (H : Hw) (Z : Mode) (w : W) : Prop := (InRom w ∨ ∃ size c, w = .high c ∧ AtBlob H Z size c) ∧ NoSecrets H w

def Safe (H : Hw) (Z : Mode) : Nat → W → Prop
  | 0, _ => True
  | n + 1, w => Fine H Z w ∧ (InRom w → ∀ w', Step H w w' → Safe H Z n w')

variable {H : Hw} {Z : Mode}

theorem Safe.pred : ∀ {n : Nat} {w : W}, Safe H Z (n + 1) w → Safe H Z n w
  | 0, _, _ => trivial
  | _ + 1, _, h => ⟨h.1, fun hr w' hs => (h.2 hr w' hs).pred⟩

theorem Safe.run {w0 w : W} (h : ∀ n, Safe H Z n w0) (r : Run H w0 w) : ∀ n, Safe H Z n w := by
  induction r with
  | refl => exact h
  | step _ hr hs ih => exact fun n => (ih (n + 1)).2 hr _ hs

theorem Safe.off : ∀ n, Safe H Z n .off
  | 0 => trivial
  | n + 1 => by
    refine ⟨⟨.inl trivial, trivial⟩, fun _ w' hs => ?_⟩
    cases hs with
    | known h => cases h
    | wild h => exact absurd rfl h
    | event h => cases h
    | off => exact Safe.off n

/-- One step: a rule there is, no gate, and all that the rules allow is safe. -/
theorem Safe.step {n : Nat} {w : W} (hf : Fine H Z w) (hg : ¬ w.Gate H) (hk : ∃ w1, Known H w w1) (h : ∀ w1, Known H w w1 → Safe H Z n w1) : Safe H Z (n + 1) w := by
  refine ⟨hf, fun _ w' hs => ?_⟩
  cases hs with
  | known h' => exact h _ h'
  | wild _ h' => obtain ⟨w1, hk⟩ := hk; exact absurd hk (h' _)
  | event h' => exact absurd h' hg
  | off => exact Safe.off n

/-! ## An instruction in 64-bit mode -/

/-- The instruction `k` bytes into the ROM. -/
def At (H : Hw) (k : Nat) (i : I) (len : Nat) : Prop := decode64 (Rom.base + k) (H.rom.drop k) = some (i, len)

theorem high_step (hp : 32 ≤ H.cpos) {n k len : Nat} {c : C} {i : I} {F : Bool × Bool → C} (inv : Inv H Z c) (hr : c.rip = Rom.base + k) (hk : k < 0x10000)
    (hd : At H k i len) (hx : ∀ u, exec H (Rom.base + k + len) u c i = some (F u)) (h : ∀ u, Safe H Z n (.high (F u))) : Safe H Z (n + 1) (.high c) := by
  have hd' : decode64 c.rip (H.rom.drop (c.rip - Rom.base)) = some (i, len) := by
    rw [hr, Nat.add_sub_cancel_left]; exact hd
  have hb : Rom.base ≤ c.rip := by omega
  refine Safe.step ⟨.inl ⟨hb, by rw [hr]; unfold Rom.base; omega⟩, inv.secret⟩ inv.noGate
    ⟨_, .code64 (false, false) (inv.mapped hp) hb hd' (by rw [hr]; exact hx _)⟩ fun w1 hk => ?_
  cases hk with
  | code64 u _ _ hd2 hx2 =>
    rw [hd'] at hd2; cases hd2
    rw [hr, hx u] at hx2; cases hx2
    exact h u

/-- The same, not counted. -/
theorem high_go (hp : 32 ≤ H.cpos) {n k len : Nat} {c : C} {i : I} {F : Bool × Bool → C} (inv : Inv H Z c) (hr : c.rip = Rom.base + k) (hk : k < 0x10000)
    (hd : At H k i len) (hx : ∀ u, exec H (Rom.base + k + len) u c i = some (F u)) (h : ∀ u, Safe H Z n (.high (F u))) : Safe H Z n (.high c) :=
  (high_step hp inv hr hk hd hx h).pred

/-! ## The ROM's 64-bit code -/

theorem program_image : Rom.program.map .byte = image code := by unfold code; exact program_compiled

theorem rom_split (H : Hw) : ∃ t, H.rom = image code ++ t := by
  refine ⟨?_, ?_⟩
  rotate_left
  · unfold Hw.rom Rom.file Rom.fill
    rw [Nat.sub_self, List.replicate_zero, List.nil_append, List.map_append, program_image]

theorem file_split (hash : List UInt8) : ∃ t, Rom.file hash = Rom.program ++ t := by
  refine ⟨?_, ?_⟩
  rotate_left
  · unfold Rom.file Rom.fill
    rw [Nat.sub_self, List.replicate_zero, List.nil_append]

set_option maxRecDepth 16384 in
/-- A quadword of the program's bytes is so in memory. -/
theorem rom_rd {H : Hw} {Z : Mode} {c : C} (inv : Inv H Z c) {k w : Nat} (hk : k + 8 ≤ 11312) (h : rd64 ((image code).drop k) = some w) : rd c.st.mem (.ofNat (Rom.base + k)) = .ofNat w := by
  rw [← program_image, ← List.map_drop] at h
  obtain ⟨t, ht⟩ := file_split H.hash
  have g : ∀ i < 8, ∀ v, (Rom.program.drop k)[i]? = some v → c.st.mem (.ofNat (Rom.base + k + i)) = v := fun i hi v hv => by
    rw [Nat.add_assoc, inv.rom (k + i) (by omega), ht, List.getD_eq_getElem?_getD]
    rw [List.getElem?_drop] at hv
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).1, hv]; rfl
  unfold rd
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold Rom.base; omega), word_def]
  revert h g
  generalize Rom.program.drop k = l
  intro h g
  match l, h, g with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r, h, g =>
    rw [g 0 (by decide) b0 rfl, g 1 (by decide) b1 rfl, g 2 (by decide) b2 rfl, g 3 (by decide) b3 rfl, g 4 (by decide) b4 rfl, g 5 (by decide) b5 rfl,
      g 6 (by decide) b6 rfl, g 7 (by decide) b7 rfl]
    simp only [List.map_cons, rd64, rd32, List.drop_succ_cons, List.drop_zero, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    rw [← h]; congr 1; omega
  | [], h, _ => cases h
  | [_], h, _ => cases h
  | [_, _], h, _ => cases h
  | [_, _, _], h, _ => cases h
  | [_, _, _, _], h, _ => cases h
  | [_, _, _, _, _], h, _ => cases h
  | [_, _, _, _, _, _], h, _ => cases h
  | [_, _, _, _, _, _, _], h, _ => cases h

set_option maxRecDepth 16384 in
theorem image_code_length : (image code).length = 11312 := by
  have : (image code).length = Rom.program.length := by rw [← program_image, List.length_map]
  rw [this]; decide +kernel

theorem code_enc : encOk code = true := by decide +kernel
theorem code_tab : tabOk code = true := by decide +kernel
theorem code_tgt : targetsOk code = true := by decide +kernel
/-- Where the routines are. -/
theorem code_size : sizes code = 10566 := by decide +kernel

/-- What snpfw's decoder makes of some bytes is what the CPU does. -/
theorem decode64_of {here : Nat} {l : List Piece} {mi : MInstr} {len : Nat} (h : decode here l = some (mi, len)) : decode64 here l = some (.known mi, len) := by
  unfold decode64
  split
  · rename_i m n r
    split
    · rename_i hm
      simp [decode, decodeRexW, hm] at h
    · rw [h]; rfl
  · simp [decode] at h
  · simp [decode, decode0F] at h
  · simp [decode, decode0F] at h
  · simp [decode] at h
  · simp [decode] at h
  · rw [h]; rfl

/-- What the bytes of compiled instruction `k` decode to. -/
theorem code_dec (H : Hw) {k : Nat} (hk : k < code.length) :
    decodeL (Rom.base + codeAt code k) (H.rom.drop (codeAt code k)) (code[k].mach k (fun t => Rom.base + codeAt code t) (fun nm => Rom.base + tabAt code nm)).length =
      some ((code[k].mach k (fun t => Rom.base + codeAt code t) (fun nm => Rom.base + tabAt code nm)).zip code[k].lens) := by
  obtain ⟨t, ht⟩ := rom_split H
  obtain ⟨rest, e⟩ := image_at code k hk
  have hl := codeAt_le code k
  have := sizes_le_image code
  rw [ht, List.drop_append_of_le_length (by omega), e, List.append_assoc, ← enc_shift k (codeAt code k) Rom.base]
  exact enc_decodeL _ _ _ _ _ _ ((fits_shift _ _ _ _ _ _).2 (fits_of_encOk code code_enc k hk))

theorem code_dec1 (H : Hw) {k : Nat} (hk : k < code.length) {mi : MInstr} {len : Nat}
    (h1 : code[k].mach k (fun t => Rom.base + codeAt code t) (fun nm => Rom.base + tabAt code nm) = [mi]) (h2 : code[k].lens = [len]) : At H (codeAt code k) (.known mi) len := by
  have := code_dec H hk
  rw [h1, h2] at this
  exact decode64_of (decodeL_one this)

theorem code_dec2 (H : Hw) {k : Nat} (hk : k < code.length) {mi mi' : MInstr} {len len' : Nat}
    (h1 : code[k].mach k (fun t => Rom.base + codeAt code t) (fun nm => Rom.base + tabAt code nm) = [mi, mi']) (h2 : code[k].lens = [len, len']) :
    At H (codeAt code k) (.known mi) len ∧ At H (codeAt code k + len) (.known mi') len' := by
  have := code_dec H hk
  rw [h1, h2] at this
  obtain ⟨a, b⟩ := decodeL_cons this
  refine ⟨decode64_of a, ?_⟩
  have b := decode64_of (decodeL_one b)
  rw [List.drop_drop] at b
  unfold At
  rw [← Nat.add_assoc]
  exact b

set_option maxRecDepth 16384 in
/-- The routines are after the code. -/
theorem rout_dec (H : Hw) {k : Nat} {i : I} {len : Nat} (hk : k ≤ 114)
    (h : ∀ rest, decode64 (Rom.base + (10566 + k)) ((bytes routines).drop k ++ rest) = some (i, len)) : At H (10566 + k) i len := by
  obtain ⟨t, ht⟩ := rom_split H
  have hel : (encFrom code code 0 0).length = 10566 := by rw [encFrom_length, code_size]
  have hbl : (bytes routines).length = 114 := by unfold bytes; rw [List.length_map]; rfl
  have e : ∃ e tb, image code = e ++ (bytes routines ++ tb) ∧ e.length = 10566 := ⟨_, _, List.append_assoc _ _ _, hel⟩
  obtain ⟨e, tb, he, hl⟩ := e
  have e2 : H.rom.drop (10566 + k) = (bytes routines).drop k ++ (tb ++ t) := by
    rw [ht, he, List.append_assoc, List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hl, Nat.add_sub_cancel_left,
      List.drop_append_of_le_length (by omega)]
  unfold At
  rw [e2]
  exact h _

end Stage0.Proofs
