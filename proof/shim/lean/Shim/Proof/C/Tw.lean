import Shim.Statement
import Shim.Proof.C.KTw

/-!
# C: twins, and one instruction of the shim on them

`Tw X s1 s2`: `s2` is `s1` but for memory, which agrees with `s1`'s outside `X`, and for the record, which agrees with `s1`'s once
what it says was stored to a hidden byte is made 0 (`bR`).  An instruction whose loads avoid `X` keeps twins twins (`exec_tw`).
-/

namespace Shim.Proof.C
open Shim Snpfw

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- A record with what it says was stored to a hidden byte made 0 (`blank`'s). -/
def bR (r : Rec) : Rec := if Hidden r.addr.toNat then { r with val := 0 } else r

def LogEq (l1 l2 : List Rec) : Prop := l1.map bR = l2.map bR

/-- `s` with memory `m` and record `l`. -/
def S.wm (s : S) (m : UInt64 → UInt8) (l : List Rec) : S := { s with st := { s.st with mem := m }, log := l }

/-- **Twins**, but on `X`. -/
def Tw (X : Nat → Prop) (s1 s2 : S) : Prop := ∃ m l, s2 = S.wm s1 m l ∧ Agr X s1.st.mem m ∧ LogEq s1.log l

/-- The record of the new accesses `e` of an instruction at `s`. -/
def recs (s : S) (e : List Keyproof.Acc) : List Rec := e.map fun a => ⟨s.rip, a.addr, a.write, a.val, s.st.shared a.addr⟩

/-- Memory after the stores of `e` (`S.after`'s). -/
def afterM (m : UInt64 → UInt8) (e : List Keyproof.Acc) : UInt64 → UInt8 :=
  fun x => match (e.filter (·.write)).reverse.find? (·.addr == x) with
    | some a => a.val
    | none => m x

variable {X : Nat → Prop}

@[simp] theorem wm_rip (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).rip = s.rip := rfl
@[simp] theorem wm_reg (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).reg = s.reg := rfl
@[simp] theorem wm_xmm (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).xmm = s.xmm := rfl
@[simp] theorem wm_fl (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).fl = s.fl := rfl
@[simp] theorem wm_intr (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).intr = s.intr := rfl
@[simp] theorem wm_df (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).df = s.df := rfl
@[simp] theorem wm_tf (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).tf = s.tf := rfl
@[simp] theorem wm_cr0 (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).cr0 = s.cr0 := rfl
@[simp] theorem wm_cr2 (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).cr2 = s.cr2 := rfl
@[simp] theorem wm_cr3 (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).cr3 = s.cr3 := rfl
@[simp] theorem wm_cr4 (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).cr4 = s.cr4 := rfl
@[simp] theorem wm_efer (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).efer = s.efer := rfl
@[simp] theorem wm_cs (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).cs = s.cs := rfl
@[simp] theorem wm_gdtr (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).gdtr = s.gdtr := rfl
@[simp] theorem wm_idtr (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).idtr = s.idtr := rfl
@[simp] theorem wm_tr (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).tr = s.tr := rfl
@[simp] theorem wm_msr (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).msr = s.msr := rfl
@[simp] theorem wm_npv (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).npv = s.npv := rfl
@[simp] theorem wm_st_host (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).st.host = s.st.host := rfl
@[simp] theorem wm_st_nexit (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).st.nexit = s.st.nexit := rfl
@[simp] theorem wm_st_rmp (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).st.rmp = s.st.rmp := rfl
@[simp] theorem wm_st_trace (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).st.trace = s.st.trace := rfl
@[simp] theorem wm_st_shared (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).st.shared = s.st.shared := rfl
@[simp] theorem wm_st_hostMem (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).st.hostMem = s.st.hostMem := rfl
@[simp] theorem wm_st_nload (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).st.nload = s.st.nload := rfl
@[simp] theorem wm_st_seen (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).st.seen = s.st.seen := rfl
@[simp] theorem wm_st_mem (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).st.mem = m := rfl
@[simp] theorem wm_log (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).log = l := rfl
theorem wm_ok (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).ok = s.ok := rfl
theorem wm_priv (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).priv = s.priv := rfl

theorem LogEq.app {l1 l2 : List Rec} (h : LogEq l1 l2) (t : List Rec) : LogEq (l1 ++ t) (l2 ++ t) := by
  unfold LogEq at *; simp [h]

theorem Agr.afterM {m1 m2 : UInt64 → UInt8} (h : Agr X m1 m2) (e : List Keyproof.Acc) : Agr X (afterM m1 e) (afterM m2 e) := by
  intro x hx; unfold C.afterM; split
  · rfl
  · exact h x hx

theorem after_wm (s : S) (m : UInt64 → UInt8) (l : List Rec) (e : List Keyproof.Acc) :
    (S.wm s m l).after e = S.wm (s.after e) (afterM m e) (l ++ recs s e) := rfl

theorem after_mem' (s : S) (e : List Keyproof.Acc) : (s.after e).st.mem = afterM s.st.mem e := rfl
theorem after_log (s : S) (e : List Keyproof.Acc) : (s.after e).log = s.log ++ recs s e := rfl

/-- Twins after the same accesses. -/
theorem tw_after {s : S} {m : UInt64 → UInt8} {l : List Rec} (hm : Agr X s.st.mem m) (hl : LogEq s.log l)
    (e : List Keyproof.Acc) : Agr X (s.after e).st.mem (afterM m e) ∧ LogEq (s.after e).log (l ++ recs s e) :=
  ⟨hm.afterM e, hl.app _⟩

theorem see_wm {s : S} {m : UInt64 → UInt8} {l : List Rec} (hm : Agr X s.st.mem m) : Agr X s.see (S.wm s m l).see := by
  intro a ha; unfold S.see Prim.byteSeen; simp only [S.wm]
  by_cases hs : s.st.shared a = true <;> simp [hs, hm a ha]

theorem kc_wm (s : S) (m : UInt64 → UInt8) (l : List Rec) : (S.wm s m l).kc = { s.kc with mem := (S.wm s m l).see } := rfl

/-- The loads `s'`'s record has since `s` avoid `X`. -/
def LdNew (X : Nat → Prop) (s s' : S) : Prop := ∀ r ∈ s'.log.drop s.log.length, r.write = false → ¬ X r.addr.toNat

theorem ldNew_recs {s s' : S} {e : List Keyproof.Acc} (h : LdNew X s s') (hl : s'.log = s.log ++ recs s e) : LdOK X e := by
  intro a ha hw
  have : (⟨s.rip, a.addr, a.write, a.val, s.st.shared a.addr⟩ : Rec) ∈ s'.log.drop s.log.length := by
    rw [hl, List.drop_left]; exact List.mem_map.mpr ⟨a, ha, rfl⟩
  exact h _ this hw

theorem ld_wm {s : S} {m : UInt64 → UInt8} {l : List Rec} (hm : Agr X s.st.mem m) {a : UInt64} {n v : Nat}
    {e : List Keyproof.Acc} (h : s.ld a n = some (v, e)) (hl : LdOK X e) : (S.wm s m l).ld a n = some (v, e) := by
  unfold S.ld at *; rw [kc_wm]; exact ld_kw (see_wm hm) h hl

theorem wr_wm (s : S) (m : UInt64 → UInt8) (l : List Rec) (a : UInt64) (n v : Nat) : (S.wm s m l).wr a n v = s.wr a n v := rfl

theorem ld_recs {s : S} {a : UInt64} {n v : Nat} {e : List Keyproof.Acc} (h : s.ld a n = some (v, e)) :
    ∀ x ∈ e, x.write = false := by
  unfold S.ld Keyproof.C.ld at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; intro x hx; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; rfl
  · simp at h

end Shim.Proof.C
