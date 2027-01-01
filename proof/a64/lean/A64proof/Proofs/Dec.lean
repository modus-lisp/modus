import A64proof.Emit

/-!
# The encoders decode back

`decode (eX ...).toNat = some (.x ...)` for every encoder the templates use, for any register
fields below 32 and immediates in range.  Each is `omega` on the field arithmetic.
-/

namespace A64proof
open Mvmproof

theorem fld_def (w lo len : Nat) : fld w lo len = w / 2 ^ lo % 2 ^ len := rfl

theorem enc_toNat {w : Nat} (h : w < 2 ^ 32) : (enc w).toNat = w := by
  simp [enc]; omega

/-- One field of a decoded instruction. -/
macro "field_tac" : tactic => `(tactic| first
  | (apply decide_eq_false; omega) | (apply decide_eq_true; omega) | omega | rfl
  | (congr 1; omega) | (unfold sext; split <;> omega)
  | (rw [show LOp.and = lopOf 0 from rfl]; congr 1; omega)
  | (rw [show LOp.orr = lopOf 1 from rfl]; congr 1; omega)
  | (rw [show LOp.eor = lopOf 2 from rfl]; congr 1; omega)
  | (rw [show LOp.ands = lopOf 3 from rfl]; congr 1; omega))

/-- Decode an encoder's word: take each branch of `decode` by `omega` on the fields. -/
macro "dec_tac" : tactic => `(tactic| (
  rw [enc_toNat (by omega)]
  unfold decode
  repeat (first | rw [if_pos (by simp only [fld_def]; omega)] | rw [if_neg (by simp only [fld_def]; omega)])
  simp only [fld_def, Option.some.injEq, Option.map_some, I.addsub.injEq, I.logic.injEq, I.lsl.injEq,
    I.lsr.injEq, I.asr.injEq, I.movz.injEq, I.movn.injEq, I.movk.injEq, I.ldr.injEq, I.str.injEq,
    I.b.injEq, I.bcond.injEq, Op2.reg.injEq, Op2.imm.injEq, true_and, and_true]
  repeat' apply And.intro
  all_goals field_tac))

variable {d n m : Nat}

theorem dec_addReg (hd : d < 32) (hn : n < 32) (hm : m < 32) :
    decode (eAddReg d n m).toNat = some (.addsub false false d n (.reg m)) := by unfold eAddReg; dec_tac
theorem dec_addsReg (hd : d < 32) (hn : n < 32) (hm : m < 32) :
    decode (eAddsReg d n m).toNat = some (.addsub false true d n (.reg m)) := by unfold eAddsReg; dec_tac
theorem dec_subReg (hd : d < 32) (hn : n < 32) (hm : m < 32) :
    decode (eSubReg d n m).toNat = some (.addsub true false d n (.reg m)) := by unfold eSubReg; dec_tac
theorem dec_subsReg (hd : d < 32) (hn : n < 32) (hm : m < 32) :
    decode (eSubsReg d n m).toNat = some (.addsub true true d n (.reg m)) := by unfold eSubsReg; dec_tac
theorem dec_andReg (hd : d < 32) (hn : n < 32) (hm : m < 32) :
    decode (eAndReg d n m).toNat = some (.logic .and d n (.reg m)) := by unfold eAndReg; dec_tac
theorem dec_orrReg (hd : d < 32) (hn : n < 32) (hm : m < 32) :
    decode (eOrrReg d n m).toNat = some (.logic .orr d n (.reg m)) := by unfold eOrrReg; dec_tac
theorem dec_eorReg (hd : d < 32) (hn : n < 32) (hm : m < 32) :
    decode (eEorReg d n m).toNat = some (.logic .eor d n (.reg m)) := by unfold eEorReg; dec_tac
theorem dec_andsReg (hd : d < 32) (hn : n < 32) (hm : m < 32) :
    decode (eAndsReg d n m).toNat = some (.logic .ands d n (.reg m)) := by unfold eAndsReg; dec_tac

theorem dec_addImm {i : Nat} (hd : d < 32) (hn : n < 32) (hi : i < 4096) :
    decode (eAddImm d n i).toNat = some (.addsub false false d n (.imm (UInt64.ofNat i))) := by
  unfold eAddImm; dec_tac
theorem dec_addsImm {i : Nat} (hd : d < 32) (hn : n < 32) (hi : i < 4096) :
    decode (eAddsImm d n i).toNat = some (.addsub false true d n (.imm (UInt64.ofNat i))) := by
  unfold eAddsImm; dec_tac
theorem dec_subImm {i : Nat} (hd : d < 32) (hn : n < 32) (hi : i < 4096) :
    decode (eSubImm d n i).toNat = some (.addsub true false d n (.imm (UInt64.ofNat i))) := by
  unfold eSubImm; dec_tac
theorem dec_subsImm {i : Nat} (hd : d < 32) (hn : n < 32) (hi : i < 4096) :
    decode (eSubsImm d n i).toNat = some (.addsub true true d n (.imm (UInt64.ofNat i))) := by
  unfold eSubsImm; dec_tac

theorem dec_movz {i hw : Nat} (hd : d < 32) (hi : i < 65536) (hh : hw < 4) :
    decode (eMovz d i hw).toNat = some (.movz d i hw) := by unfold eMovz; dec_tac
theorem dec_movn {i hw : Nat} (hd : d < 32) (hi : i < 65536) (hh : hw < 4) :
    decode (eMovn d i hw).toNat = some (.movn d i hw) := by unfold eMovn; dec_tac
theorem dec_movk {i hw : Nat} (hd : d < 32) (hi : i < 65536) (hh : hw < 4) :
    decode (eMovk d i hw).toNat = some (.movk d i hw) := by unfold eMovk; dec_tac

theorem dec_ldr {t off : Nat} (ht : t < 32) (hn : n < 32) (ho : off < 32768) (h8 : off % 8 = 0) :
    decode (eLdr t n off).toNat = some (.ldr t n off) := by unfold eLdr; dec_tac
theorem dec_str {t off : Nat} (ht : t < 32) (hn : n < 32) (ho : off < 32768) (h8 : off % 8 = 0) :
    decode (eStr t n off).toNat = some (.str t n off) := by unfold eStr; dec_tac

theorem dec_lsr {k : Nat} (hd : d < 32) (hn : n < 32) (hk : k < 64) :
    decode (eLsr d n k).toNat = some (.lsr d n k) := by
  unfold eLsr eUbfm; rw [Nat.mod_eq_of_lt hk]; dec_tac
theorem dec_asr {k : Nat} (hd : d < 32) (hn : n < 32) (hk : k < 64) :
    decode (eAsr d n k).toNat = some (.asr d n k) := by
  unfold eAsr eSbfm; rw [Nat.mod_eq_of_lt hk]; dec_tac

/-- UBFM with N = 1, for independent fields. -/
theorem dec_ubfm {immr imms : Nat} (hd : d < 32) (hn : n < 32) (hr : immr < 64) (hs : imms < 64) :
    decode (eUbfm d n immr imms).toNat =
      if imms = 63 then some (.lsr d n immr) else if imms + 1 = immr then some (.lsl d n (63 - imms))
      else if imms < immr then some (.ubfiz d n (64 - immr) (imms + 1)) else none := by
  unfold eUbfm
  rw [enc_toNat (by omega)]
  unfold decode
  repeat (first | rw [if_pos (by simp only [fld_def]; omega)] | rw [if_neg (by simp only [fld_def]; omega)])
  simp only [fld_def]
  have h1 : (3544186880 + immr * 65536 + imms * 1024 + n * 32 + d) / 2 ^ 22 % 2 ^ 1 = 1 := by omega
  have h2 : (3544186880 + immr * 65536 + imms * 1024 + n * 32 + d) / 2 ^ 10 % 2 ^ 6 = imms := by omega
  have h3 : (3544186880 + immr * 65536 + imms * 1024 + n * 32 + d) / 2 ^ 16 % 2 ^ 6 = immr := by omega
  have h4 : (3544186880 + immr * 65536 + imms * 1024 + n * 32 + d) / 2 ^ 0 % 2 ^ 5 = d := by omega
  have h5 : (3544186880 + immr * 65536 + imms * 1024 + n * 32 + d) / 2 ^ 5 % 2 ^ 5 = n := by omega
  simp only [h1, h2, h3, h4, h5, true_and]

theorem dec_lsl {k : Nat} (hd : d < 32) (hn : n < 32) (hk : 0 < k) (hk' : k < 64) :
    decode (eLsl d n k).toNat = some (.lsl d n k) := by
  unfold eLsl
  rw [show ((64 - (k : Int)) % 64).toNat = 64 - k by omega, show ((63 - (k : Int)) % 64).toNat = 63 - k by omega,
    dec_ubfm hd hn (by omega) (by omega), if_neg (by omega), if_pos (by omega)]
  congr 2; omega

theorem dec_lsl0 (hd : d < 32) (hn : n < 32) : decode (eLsl d n 0).toNat = some (.lsr d n 0) := by
  unfold eLsl
  rw [show ((64 - ((0 : Nat) : Int)) % 64).toNat = 0 by decide, show ((63 - ((0 : Nat) : Int)) % 64).toNat = 63 by decide,
    dec_ubfm hd hn (by omega) (by omega)]
  rfl

theorem dec_b : decode eB.toNat = some (.b 0) := by decide
theorem dec_bcond {c : Nat} (hc : c < 16) : decode (eBcond c).toNat = some (.bcond c 0) := by
  unfold eBcond; dec_tac

end A64proof
