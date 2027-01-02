import Mvmproof.Proofs.Together
import Mvmproof.Proofs.EntryEx
import Mvmproof.Proofs.SafeEx
import Mvmproof.Proofs.WaitEx
import Mvmproof.Proofs.ReleaseEx

/-!
# What is asked of threads side by side can be had

Sixteen records and two threads that run, by the bytes of all five routines in one piece of code: thread 0, whose region is region 0, is to take the flag, and thread 1 is to go into a safe region.
-/
namespace Mvmproof.Thr
open Mvmproof

namespace Wl
def locs (n : Nat) : List Lc := (List.range 4).map .fix ++ (List.range 7).map .sh ++ (List.range 2).map .r0 ++ (List.range n).flatMap fun i => [.fi i 0, .fi i 1, .fr i, .st i, .mi i 0, .mi i 1, .sk i]
theorem mem_locs {n : Nat} {a : Lc} (h : a.ok n) : a ∈ locs n := by
  unfold locs
  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
  have two : ∀ {k : Nat}, k < 2 → k = 0 ∨ k = 1 := by omega
  cases a with
  | fix k => exact .inl (.inl (.inl (List.mem_map_of_mem (List.mem_range.mpr h))))
  | sh k => exact .inl (.inl (.inr (List.mem_map_of_mem (List.mem_range.mpr h))))
  | r0 k => exact .inl (.inr (List.mem_map_of_mem (List.mem_range.mpr h)))
  | fi i k => rcases two h.2 with rfl | rfl <;> exact .inr ⟨i, h.1, by simp⟩
  | mi i k => rcases two h.2 with rfl | rfl <;> exact .inr ⟨i, h.1, by simp⟩
  | fr i | st i | sk i => exact .inr ⟨i, h, by simp⟩
/-- From where to where. -/
def iv (L : Wl) : Lc → Nat × Nat | .sk i => (L.lo i, L.hi i) | a => ((L.ad a).toNat, (L.ad a).toNat + 8)
theorem has_iv {L : Wl} {a : Lc} {y : Nat} (h : L.has a y) : (L.iv a).1 ≤ y ∧ y < (L.iv a).2 := by cases a <;> exact h
/-- Whether all is apart. -/
def chk (L : Wl) : Bool := ((locs L.n).all fun a => (locs L.n).all fun b => decide (a = b) || decide ((L.iv a).2 ≤ (L.iv b).1) || decide ((L.iv b).2 ≤ (L.iv a).1)) && (locs L.n).all fun a => decide ((L.ad a).toNat + 8 ≤ 2 ^ 64)
theorem ok_of {L : Wl} (h : L.chk = true) (rb : ∀ i, i < L.n → (L.rb i = 0x10000040 ↔ i = 0)) : L.Ok where
  sep a b ha hb y h1 h2 := by
    have q := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 a (mem_locs ha)) b (mem_locs hb)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at q
    have := has_iv h1; have := has_iv h2
    rcases q with (q | q) | q
    · exact q
    · omega
    · omega
  ln a ha := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 a (mem_locs ha))
  rb := rb
end Wl

namespace Ex16
local instance : Gca := ⟨0, false⟩
local instance : Hosted := ⟨rfl⟩
/-- The entry and `park`, both traps, and what gives the flag back. -/
def cd : List UInt8 := Tk.exB ++ (safeT false ++ (safeT true ++ swDB))
def p0 : Nat := 0x100000 + Tk.exB.length
def p1 : Nat := p0 + (safeT false).length
def p2 : Nat := p1 + (safeT true).length
/-- Sixteen threads: windows and CPUs' words 4 KB apart, stacks of 32 KB. -/
def L : Wl := ⟨cd, 0x100000, 0x100000, 16, 0x50000000, fun i => UInt64.ofNat (0x24000000 + 0x1000 * i), fun i => UInt64.ofNat (0x30000000 + 0x1000 * i), fun i => if i = 0 then 0x10000040 else UInt64.ofNat (0x40000000 + 0x1000 * i),
  fun i => 0x70000000 + 0x10000 * i, fun i => 0x70008000 + 0x10000 * i⟩
theorem ok : L.Ok := Wl.ok_of (by decide +kernel) (by decide)

/-! ## The five routines in it -/

theorem at_en : RtAt cd 0x100000 0x100000 enT :=
  ⟨Nat.le_refl _, ⟨_, by rw [Tk.enB_ok.1, Nat.sub_self, List.drop_zero, cd, Tk.exB, List.append_assoc]⟩, enT_ok, by rw [Tk.enB_ok.1]; have := Tk.enB_ok.2; omega, fun u _ h => by have h : 0x100000 + u = 0 := h; omega⟩
theorem at_park : RtAt cd 0x100000 (0x100000 + 9889) parkT :=
  park_at (rest := safeT false ++ (safeT true ++ swDB)) (Nat.le_add_right ..) (by
    have l := Tk.enB_ok.2
    rw [Nat.add_sub_cancel_left, cd, Tk.exB, List.append_assoc, List.append_assoc, ← List.append_assoc enB, List.drop_left' (by rw [List.length_append, List.length_replicate]; omega)]) (by decide) fun u _ h => by have h : 0x100000 + 9889 + u = 0 := h; omega
theorem ge0 : 0x100000 ≤ p0 := Nat.le_add_right ..
theorem ge1 : p0 ≤ p1 := Nat.le_add_right ..
theorem ge2 : p1 ≤ p2 := Nat.le_add_right ..
theorem lens : p0 + 500 < 2 ^ 64 ∧ p1 + 500 < 2 ^ 64 ∧ p2 + 1000 < 2 ^ 64 := by decide +kernel
theorem at_in : RtAt cd 0x100000 p0 (safeRt false) :=
  safe_at (rest := safeT true ++ swDB) (Nat.le_add_right ..) (by rw [p0, Nat.add_sub_cancel_left, cd, List.drop_left' rfl]) lens.1 fun u _ h => by have h : p0 + u = 0 := h; have := ge0; generalize p0 = p at *; omega
theorem at_out : RtAt cd 0x100000 p1 (safeRt true) :=
  safe_at (rest := swDB) (Nat.le_trans ge0 ge1) (by rw [p1, p0, Nat.add_assoc, Nat.add_sub_cancel_left, cd, ← List.append_assoc, List.drop_left' List.length_append]) lens.2.1 fun u _ h => by have h : p1 + u = 0 := h; have a := ge0; have b := ge1; generalize p1 = q at *; generalize p0 = p at *; omega
theorem at_sw : RtAt cd 0x100000 p2 swD :=
  ⟨Nat.le_trans ge0 (Nat.le_trans ge1 ge2), ⟨[], by rw [Rl.swDB_ok.1, List.append_nil, p2, p1, p0, Nat.add_assoc, Nat.add_assoc, Nat.add_sub_cancel_left, cd, ← List.append_assoc, ← List.append_assoc, List.drop_left' (by simp only [List.length_append]; omega)]⟩, swD_ok,
    by rw [Rl.swDB_ok.1]; have := Rl.swDB_ok.2; exact Nat.lt_trans (Nat.add_lt_add_left this _) lens.2.2, fun u _ h => by have h : p2 + u = 0 := h; have a := ge0; have b := ge1; have c := ge2; generalize p2 = r at *; generalize p1 = q at *; generalize p0 = p at *; omega⟩

/-! ## Two threads -/

def tk : Tk := ⟨cd, 0x100000, 0x100000, 0x24000000, 0x30000000, fun _ => ⟨0, 0⟩, 0x50000000, 0, 1, fun i => if i = 0 then 0x50013000 else if i = 4 then 0x700040C0 else if i = 5 then 0x70004100 else UInt64.ofNat i⟩
def sf (lv : Bool) : Sf := ⟨lv, cd, 0x100000, if lv then p1 else p0, 0x24001000, 0x30001000, fun _ => ⟨0, 0⟩, 0x50000000, 2, 0x40001000, 1, fun i => if i = 4 then 0x70014000 else if i = 5 then 0x70014100 else UInt64.ofNat i⟩
def en : En := ⟨cd, 0x100000, 0x100000, 0x24001000, 0x30001000, fun _ => ⟨0, 0⟩, 0x50000000, 2, 0x40001000, 1, fun i => if i = 4 then 0x70014000 else UInt64.ofNat i⟩
def wt : Wt := .of tk 0 0
def rl : Rl := ⟨cd, 0x100000, p2, 0x24000000, 0x30000000, fun _ => ⟨0, 0⟩, 0x50000000, 2, 1, UInt64.ofNat⟩
theorem tk_of : tk.Of L := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
theorem sf_of (lv : Bool) : (sf lv).Of L 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by cases lv <;> decide +kernel, by cases lv <;> decide +kernel, by cases lv <;> decide +kernel⟩
theorem en_of : en.Of L 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
theorem wt_of : wt.Of L := ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl, rfl, by decide +kernel, by decide +kernel⟩
theorem rl_of : rl.Of L := ⟨rfl, rfl, rfl, rfl⟩

/-- From a list of the addresses. -/
theorem apart {n : Nat} {f : Nat → UInt64} (h : Pk.apB ((List.range n).map f) = true) : (∀ i, i < n → (f i).toNat + 8 ≤ 2 ^ 64) ∧ ∀ i, i < n → ∀ j, j < n → i ≠ j → Ap (f i) (f j) := by
  obtain ⟨q1, q2⟩ := Pk.apB_ok h
  have g : ∀ i, i < n → ((List.range n).map f).getD i 0 = f i := fun i hi => by simp [List.getD_eq_getElem?_getD, hi]
  have l : ((List.range n).map f).length = n := by simp
  rw [l] at q1 q2
  refine ⟨fun i hi => by rw [← g i hi]; exact q1 i hi, fun i hi j hj hn => ?_⟩
  rw [← g i hi, ← g j hj]
  rcases Nat.lt_or_gt_of_ne hn with c | c
  · exact q2 i j c hj
  · exact (q2 j i c hi).elim .inr .inl
theorem tk_ok : tk.Ok :=
  have ⟨a, b⟩ := apart (n := takeW.length) (f := tk.w) (by decide +kernel)
  ⟨at_en, at_park, a, b, by decide +kernel, by decide +kernel⟩
theorem sf_ok : ∀ lv, (sf lv).Ok
  | false => have ⟨a, b⟩ := apart (n := (sf false).n) (f := (sf false).w) (by decide +kernel); ⟨at_in, a, b, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | true => have ⟨a, b⟩ := apart (n := (sf true).n) (f := (sf true).w) (by decide +kernel); ⟨at_out, a, b, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem en_ok : en.Ok :=
  have ⟨a, b⟩ := apart (n := en.n) (f := en.w) (by decide +kernel)
  ⟨at_en, at_park, a, b, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem wt_ok : wt.Ok :=
  have q : ∀ j, j ≤ 16 → Pk.apB ((List.range waitW.length).map (wt.w j)) = true := by decide +kernel
  ⟨at_en, fun j hj => (apart (q j hj)).1, fun j hj => (apart (q j hj)).2, by decide, by decide⟩
theorem rl_ok : rl.Ok :=
  have ⟨a, b⟩ := apart (n := relW.length) (f := rl.w) (by decide +kernel)
  ⟨at_sw, a, b⟩

/-- The words that are not 0: where things are; the CPUs' numbers and regions; both threads say RUNNING; there are threads, and the count of collections is 6. -/
def M : Nat → UInt8 := [(0x10000DA8, 0x50000000), (0x10000FF8, 1), (0x50013050, 1), (0x30001010, 2), (0x10000F08, 0), (0x10000F10, 0x40001000), (0x50013168, 3), (0x500131E8, 3), (0x10000060, 6)].foldl (fun M (a : UInt64 × UInt64) => write64 M a.1 a.2) fun _ => 0
def w : Ws where
  mem := M
  th i := ⟨if i = 0 then 0x100000 + 0x4b6 else p0, if i = 0 then tk.R0 else (sf false).R0, false, false, false, false, fun _ => 0, L.fs i, L.gs i, fun _ => ⟨0, 0⟩⟩
  lg _ := []
/-- **They are where the model begins.** -/
theorem all : All L 6 (Stw.init 2) w fun _ => .prog where
  flag := by decide +kernel
  cnt _ := by decide +kernel
  cntB := by decide
  is i hi := ⟨by unfold Stw.init; dsimp only; split <;> first | exact .inl rfl | exact .inr (.inr rfl), (by decide +kernel : ∀ i, i < 16 → read64 M (L.ad (.st i)) = UInt64.ofNat ((Stw.init 2).th i).pc.st) i hi⟩
  note h := by cases h
theorem tk_start : tk.Start (w.m 0) := ⟨rfl, rfl, by decide +kernel, by decide +kernel, fun _ _ => rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, .inr ⟨rfl, by decide +kernel⟩⟩
theorem sf_start : (sf false).Start (w.m 1) := ⟨rfl, rfl, fun _ _ => rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, .inl (by decide +kernel), by decide +kernel⟩
/-- **One is to take the flag and the other to go into a safe region**; from here on `Sit.piece` says of whichever is next that they are where the model has them. -/
theorem sit : ∃ s, Sit L 6 s w (upt (upt (fun _ => .prog) 0 (.tk tk)) 1 (.sf (sf false))) ∧ (s.th 0).pc = .cas ∧ (s.th 1).pc = .sPub := by
  obtain ⟨s1, h1, a1⟩ := all.take (by decide) rfl rfl tk_ok tk_of tk_start
  have p1 : (s1.th 1).pc = .run ∧ (s1.th 0).pc = .cas := by cases h1; exact ⟨rfl, rfl⟩
  obtain ⟨s2, h2, a2⟩ := a1.enter (i := 1) (by decide) rfl p1.1 (sf_ok false) (sf_of false) rfl sf_start
  refine ⟨s2, ⟨((Stw.Reach.init 2 (by decide) (by decide)).step 0 _ h1).step 1 _ h2, a2⟩, ?_, ?_⟩
  · rw [(next_own h2 fun j e => by rw [p1.1] at e; cases e).1 0 (by decide)]; exact p1.2
  · have q := h2; simp only [Stw.next, p1.1] at q; cases q; rfl
end Ex16
end Mvmproof.Thr
