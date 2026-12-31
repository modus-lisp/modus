import Mvmproof.Wait
import Mvmproof.Proofs.Take

/-!
# Waiting for the others, and the handshake's model

`Wt.At p m`: the collector's thread is where the model's is at `wait j` (`j` the record that it looks at), or at `scan 0`.  `Wt.start` (from where `Tk` ends), `Wt.did`, `Wt.At.oth`, `Wt.At.goes`, `Wt.next_ok` as for the other routines; `Wt.At.done`: how things are at the end.

The model's threads are the table's records: thread `k` is record `k`, and there are as many as the table says (16 if it says 0).  That number stays as it is while the collector waits.
-/
namespace Mvmproof.Thr
open Mvmproof

set_option maxRecDepth 100000 in
theorem wait_chk : ∀ z, waitChk z = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem wait_nr : ∀ z, ((waitL z).all fun k => !k.atRet (waitE z)) = true := by decide +kernel

/-- A collector that has taken the flag: where the code is, the segment bases and the vector registers; the thread table's page, the thread's number, what the table says of how many records there are; the registers. -/
structure Wt where
  code : List UInt8
  base : Nat
  A : Nat
  fs : UInt64
  gs : UInt64
  xm : Nat → XV
  da : UInt64
  i : Nat
  cnt : UInt64
  R0 : Nat → UInt64

namespace Wt
/-- The CPU's number is twice the thread's; the token is 2 more. -/
def cpu (C : Wt) : UInt64 := UInt64.ofNat (2 * C.i)
def tok (C : Wt) : UInt64 := C.cpu + 2
def z (C : Wt) : Bool := C.cnt == 0
/-- How many records there are. -/
def n (C : Wt) : Nat := if C.cnt = 0 then 16 else C.cnt.toNat
def v (C : Wt) (j : Nat) : Vl := ⟨fun i => if i = 30 then UInt64.ofNat j else if i < 16 then C.R0 i else if i = 20 then C.da else if i = 21 then C.cpu else if i = 31 then C.cnt else if i = 41 then C.fs else 0, fun _ _ => 0, (C.gs, C.xm, fun p => C.R0 (p + 15))⟩
def E (C : Wt) : Env := waitE C.z
/-- The words' addresses (`waitW`) when it looks at record `j`. -/
def w (C : Wt) (j i : Nat) : UInt64 := C.E.w (C.v j) i
/-- Where the state in record `k` is. -/
def rec_ (C : Wt) (k : Nat) : UInt64 := C.w k 8

/-- Which place of the model it is. -/
def pl (t j : Nat) : Stw.Pc := match t with | 0 | 1 | 2 => .wait j | _ => .scan 0
/-- Which records `j` may be there. -/
def Nr (C : Wt) (t j : Nat) : Prop := match t with | 0 => j = 0 | 2 => j < C.n | _ => j ≤ C.n

variable [Gca]
/-- `ap`: record `j`'s state is none of the other words; there may be one more record's place than there are. -/
structure Ok (C : Wt) : Prop where
  at_ : RtAt C.code C.base C.A enT
  ln : ∀ j, j ≤ C.n → ∀ i, i < waitW.length → (C.w j i).toNat + 8 ≤ 2 ^ 64
  ap : ∀ j, j ≤ C.n → ∀ i, i < waitW.length → ∀ k, k < waitW.length → i ≠ k → Ap (C.w j i) (C.w j k)
  n : C.n < 2 ^ 32
  i : C.i < C.n

/-- At 0x50c. -/
structure Start (C : Wt) (m : X) : Prop where
  rip : m.rip = C.A + 0x50c
  sg : (m.fs, m.gs, m.xmm) = (C.fs, C.gs, C.xm)
  rsp : m.reg 4 = C.R0 5 - 0x40
  reg : ∀ i ∈ [3, 5, 12, 13, 14, 15], m.reg i = C.R0 i
  tab : read64 m.mem (C.w 0 0) = C.da + 0x13000
  tk : read64 m.mem (C.w 0 1) = C.tok
  num : read64 m.mem (C.w 0 7) = C.cnt
  flag : read64 m.mem (C.w 0 9) = C.tok

/-- **The thread is at the model's place `p`.** -/
def At (C : Wt) (p : Stw.Pc) (m : X) : Prop := ∃ t j, pl t j = p ∧ C.Nr t j ∧ On C.E (C.v j) C.A (waitL C.z) t m

/-- `FUTEX_WAIT` on the word that says that the collector sleeps, if it says 1, for 10 ms. -/
def Wait (C : Wt) (c : KCall) (M : Nat → UInt8) : Prop := c.nr = 202 ∧ c.a1 = C.da + 0x130C0 ∧ c.a2 = 128 ∧ c.a3 = 1 ∧ c.a4 = C.w 0 6 ∧ read64 M (C.w 0 6) = 0 ∧ read64 M (C.w 0 5) = 10000000

/-- The end, 0x5ff: the flag still has the token; the frame has where the table and the token are, and that the flag was taken. -/
structure Done (C : Wt) (m : X) : Prop where
  flag : read64 m.mem 0x10000FC8 = C.tok
  tab : read64 m.mem (C.R0 5 - 8) = C.da + 0x13000
  tk : read64 m.mem (C.R0 5 - 16) = C.tok
  took : read64 m.mem (C.R0 5 - 24) = 1
  rsp : m.reg 4 = C.R0 5 - 0x40
  sg : (m.fs, m.gs, m.xmm) = (C.fs, C.gs, C.xm)
  kept : ∀ i ∈ [3, 5, 12, 13, 14, 15], m.reg i = C.R0 i

/-- The model's steps: past its own record, past another's that did not say RUNNING when it was read; on from the last. -/
inductive Mv (C : Wt) (M : Nat → UInt8) : Stw.Pc → Stw.Pc → Prop
  | own {j : Nat} : j < C.n → j = C.i → Mv C M (.wait j) (.wait (j + 1))
  | past {j : Nat} : j < C.n → read64 M (C.rec_ j) ≠ 3 → Mv C M (.wait j) (.wait (j + 1))
  | scan {j : Nat} : C.n ≤ j → Mv C M (.wait j) (.scan 0)

section
variable {C : Wt} {p : Stw.Pc} {m m' : X} {M' : Nat → UInt8} {l l' : List KEv} {κ : Nat → Ans} {k : Nd} {t j : Nat}

theorem Ok.env (ok : C.Ok) (hj : j ≤ C.n) : C.E.Ok (C.v j) C.code C.base C.A where
  at_ := at1 ok.at_
  a40 h := absurd rfl h
  fa q hq := by
    unfold E waitE at hq; dsimp only at hq
    split at hq
    · cases hq
    · rename_i z0; cases List.mem_singleton.mp hq; exact Bool.eq_false_iff.mpr z0
  ln := ok.ln j hj
  ap := ok.ap j hj
theorem Nr.le {C : Wt} (ok : C.Ok) : ∀ {t}, C.Nr t j → j ≤ C.n
  | 0, h => by cases h; exact Nat.zero_le _
  | 1, h => h
  | 2, h => Nat.le_of_lt h
  | _ + 3, h => h
theorem chk (C : Wt) : C.E.chkL waitOwn (waitMv C.z) (waitEn C.z) [.k 0, nxX] (waitL C.z) = true := (Bool.and_eq_true_iff.mp (wait_chk C.z)).1

/-- The collector goes on from where it has taken the flag. -/
def of (T : Tk) (i : Nat) (cnt : UInt64) : Wt := ⟨T.code, T.base, T.A, T.fs, T.gs, T.xm, T.da, i, cnt, T.R0⟩
theorem Start.of {T : Tk} {i : Nat} {cnt : UInt64} (h : T.Taken m) (r : m.rip = T.A + 0x50c) (hi : T.cpu = UInt64.ofNat (2 * i)) (hc : read64 m.mem (T.da + 0x130F8) = cnt) : (Wt.of T i cnt).Start m := by
  have neg : ∀ x : UInt64, T.R0 5 + (0 - x) = T.R0 5 - x := fun x => by rw [UInt64.zero_sub, UInt64.sub_eq_add_neg]
  have w0 : (Wt.of T i cnt).w 0 0 = T.R0 5 - 8 := neg 8
  have w1 : (Wt.of T i cnt).w 0 1 = T.R0 5 - 16 := neg 16
  have t : (Wt.of T i cnt).tok = T.tok := by show UInt64.ofNat (2 * i) + 2 = T.cpu + 2; rw [hi]
  exact ⟨r, h.sg, h.rsp, h.kept, by rw [w0]; exact h.tab, by rw [w1, t]; exact h.tk, hc, by rw [t]; exact h.flag⟩

theorem waitS_reg : ∀ z i, i < 16 → (waitS z).g i = if i = 4 then .e (.add (.x 5) (.k (0 - 0x40))) else if [3, 5, 12, 13, 14, 15].contains i then .e (.x i) else .any := by decide
/-- **At 0x50c** the thread is where the model's is when it is to look at the first record. -/
theorem start (h : C.Start m) : C.At (.wait 0) m := by
  obtain ⟨k, hk, q⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp (wait_chk C.z)).2
  obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.mp q
  refine ⟨0, 0, rfl, rfl, k, hk, beq_iff_eq.mp q2, Nd.le_ok q1 (fun i hi => ((chkL_nd C.chk hk).1 i hi).1) ⟨h.rip, h.sg, rfl, fun i hi => ?_, nofun, nofun, fun p hp => ?_⟩⟩
  · rw [waitS_reg _ i hi]
    by_cases h4 : i = 4
    · subst h4; rw [h.rsp]; show _ = C.R0 5 + (0 - 0x40); rw [UInt64.zero_sub, UInt64.sub_eq_add_neg]
    · rw [ite_eq_right h4]; split
      · rename_i c; rw [h.reg i (List.contains_iff_mem.mp c)]
        show _ = if i = 30 then _ else if i < 16 then C.R0 i else _
        rw [ite_eq_right (by omega), ite_eq_left hi]
      · trivial
  · simp only [waitS, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨(by decide : _ < waitW.length), h.tab⟩
    · exact ⟨(by decide : _ < waitW.length), h.tk⟩
    · refine ⟨(by decide : 7 < waitW.length), h.num.trans ?_⟩
      show C.cnt = (waitC C.z).w _
      unfold waitC z; split
      · rename_i c; exact beq_iff_eq.mp c
      · rfl
    · exact ⟨(by decide : _ < waitW.length), h.flag⟩

/-- `waitEn`'s parts. -/
theorem enParts {a b c d e f g h i o p q r s : Bool} (H : (a && b && c && d && (!e || (f && g)) && !h && i && (!o || (p && q && r && s))) = true) :
    (a = true ∧ b = true ∧ c = true ∧ d = true) ∧ (e = true → f = true ∧ g = true) ∧ i = true ∧ (o = true → p = true ∧ q = true ∧ r = true ∧ s = true) := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, h6⟩, h7⟩ := H
  refine ⟨⟨h1, h2, h3, h4⟩, fun x => ?_, h6, fun x => ?_⟩
  · subst x; simpa using h5
  · subst x; simpa [and_assoc] using h7
def en (hk : k ∈ waitL C.z) := enParts (chkL_nd C.chk hk).2.1

/-- **Others write**, but not to the words that are the thread's own there. -/
theorem At.oth (ok : C.Ok) (h : C.At p m) (a : ∀ t j, pl t j = p → j ≤ C.n → ∀ i ∈ waitOwn t, i < waitW.length → ∀ y, Bw (C.w j i) y → M' y = m.mem y) : C.At p { m with mem := M' } := by
  obtain ⟨t, j, e, b, h⟩ := h
  exact ⟨t, j, e, b, h.oth (ok.env (b.le ok)) (fun k hk => (chkL_nd C.chk hk).1) (a t j e (b.le ok))⟩

/-- **It is never stuck** until the end. -/
theorem At.goes (ok : C.Ok) (h : C.At p m) (ne : m.rip ≠ C.A + 0x5ff) : ∃ m' l', StepK κ C.code C.base m l m' l' := by
  obtain ⟨t, j, -, b, h⟩ := h
  exact h.goesL (ok.env (b.le ok)) C.chk fun s hs => by cases List.mem_singleton.mp hs; exact ne

/-- **At the end.** -/
theorem At.done (h : C.At p m) (r : m.rip = C.A + 0x5ff) : p = .scan 0 ∧ C.Done m := by
  obtain ⟨t, j, e, b, k, hk, rfl, H⟩ := h
  have pc : k.pc = 0x5ff := by have := H.rip; omega
  obtain ⟨⟨e0, e1, -, e9⟩, -, -, E⟩ := en hk
  obtain ⟨t3, e2, e4, er⟩ := E (by rw [pc]; rfl)
  have t3 := beq_iff_eq.mp t3
  have neg : ∀ x : UInt64, C.R0 5 + (0 - x) = C.R0 5 - x := fun x => by rw [UInt64.zero_sub, UInt64.sub_eq_add_neg]
  have a0 := Sat.lk H e0
  have a1 := Sat.lk H e1
  have a2 := Sat.lk H e2
  have a9 := Sat.lk H e9
  have a4 := (Sat.rgE H e4 (by decide)).trans (neg 0x40)
  have w0 : C.E.w (C.v j) 0 = C.R0 5 - 8 := neg 8
  have w1 : C.E.w (C.v j) 1 = C.R0 5 - 16 := neg 16
  have w2 : C.E.w (C.v j) 2 = C.R0 5 - 24 := neg 24
  rw [w0] at a0; rw [w1] at a1; rw [w2] at a2
  refine ⟨by rw [← e, t3]; rfl, { flag := a9, tab := a0, tk := a1, took := a2, rsp := a4, sg := H.sg, kept := fun i hi => ?_ }⟩
  have q : ∀ i ∈ [3, 5, 12, 13, 14, 15], i < 16 ∧ i ≠ 30 := by decide
  exact (Sat.rgE H (List.all_eq_true.mp er i hi) (q i hi).1).trans ((ite_eq_right (q i hi).2).trans (ite_eq_left (q i hi).1))

/-- The kernel is asked for one thing, and only in the loop. -/
theorem asked (hk : k ∈ waitL C.z) (hs : k.atSys C.E = true) (H : Sat C.E (C.v j) C.A k m) (h0 : m.reg 0 = 202) : k.tag = 2 ∧ C.Wait m.kcall m.mem := by
  obtain ⟨t, e⟩ := (en hk).2.1 hs
  refine ⟨beq_iff_eq.mp t, ?_⟩
  simp only [waitSl, Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨⟨e7, e6⟩, e2⟩, e10⟩, k6⟩, k5⟩ := e
  have a1 := Sat.rgE H e7 (by decide)
  have a2 := Sat.rgE H e6 (by decide)
  have a3 := Sat.rgE H e2 (by decide)
  have a4 := Sat.rgE H e10 (by decide)
  have w0 := Sat.lk H k6
  have w1 := Sat.lk H k5
  exact ⟨h0, a1, a2, a3, a4, w0, w1⟩

/-- How many there are, as the code has it. -/
theorem num (C : Wt) (j : Nat) : (waitN C.z).w (C.v j) = UInt64.ofNat C.n := by
  unfold waitN n z; by_cases c : C.cnt = 0
  · rw [ite_eq_left (beq_iff_eq.mpr c), ite_eq_left c]; rfl
  · rw [ite_eq_right (fun q => c (beq_iff_eq.mp q)), ite_eq_right c, UInt64.ofNat_toNat]; rfl
theorem v_j (C : Wt) (a b : Nat) : (C.v a).j (UInt64.ofNat b) = C.v b := by
  unfold v Vl.j; dsimp only; congr 1; funext i; split <;> rfl
theorem v_nx (C : Wt) (j : Nat) : nxX.w (C.v j) = UInt64.ofNat (j + 1) := (UInt64.ofNat_add j 1).symm

/-- The table's steps are the model's, and it is known where they lead. -/
theorem mv_ok {M : Nat → UInt8} {u : Nat} {s : Option Ex} {ev : List Ev} (ok : C.Ok) (b : C.Nr t j) (t3 : t ≤ 3) (h : waitMv C.z t u s ev = true) (hf : ∀ e ∈ ev, e.So C.E (C.v j) M) :
    ∃ j', (C.v j).up s = C.v j' ∧ C.Nr u j' ∧ (pl u j' = pl t j ∨ C.Mv M (pl t j) (pl u j')) := by
  have h := (Bool.and_eq_true_iff.mp h).2
  have hn := ok.n
  have hj := b.le ok
  have hi := ok.i
  have so : ∀ {e l}, (ev == e :: l) = true → e.So C.E (C.v j) M := fun q => hf _ (by rw [beq_iff_eq.mp q]; exact List.mem_cons_self)
  have x30 : (Ex.x 30).w (C.v j) = UInt64.ofNat j := rfl
  have lt : (UInt64.ofNat j < UInt64.ofNat C.n) ↔ j < C.n := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  split at h
  · obtain ⟨h, -⟩ := Bool.and_eq_true_iff.mp h; cases beq_iff_eq.mp h; cases b
    exact ⟨0, v_j C 0 0, Nat.zero_le _, .inl rfl⟩
  · obtain ⟨h, q⟩ := Bool.and_eq_true_iff.mp h; cases beq_iff_eq.mp h
    have q := (so q).1; rw [num, x30] at q
    exact ⟨j, rfl, lt.mp (of_decide_eq_true q), .inl rfl⟩
  · obtain ⟨h, q⟩ := Bool.and_eq_true_iff.mp h; cases beq_iff_eq.mp h
    have q : ¬ j < C.n := by
      rcases Bool.or_eq_true_iff.mp q with q | q <;> (have q := (so q).1; rw [num, x30] at q; exact fun c => of_decide_eq_false q (lt.mpr c))
    exact ⟨j, rfl, hj, .inr (.scan (Nat.le_of_not_lt q))⟩
  · obtain ⟨h, q⟩ := Bool.and_eq_true_iff.mp h; cases beq_iff_eq.mp h
    refine ⟨j + 1, by show (C.v j).j _ = _; rw [v_nx, v_j], b, .inr ?_⟩
    rcases Bool.or_eq_true_iff.mp q with q | q
    · refine .own b ?_
      have q := beq_iff_eq.mp (so q).2
      have b : j < C.n := b
      have q : UInt64.ofNat (j + 1) <<< 1 = UInt64.ofNat (2 * C.i) + 2 := by
        rw [Ex.w_shl, v_nx] at q; exact q
      have q := congrArg UInt64.toNat q
      rw [UInt64.toNat_shiftLeft, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at q
      simp only [Nat.shiftLeft_eq] at q
      have e1 : (1 : UInt64).toNat % 64 = 1 := rfl
      have e2 : (2 : UInt64).toNat = 2 := rfl
      rw [e1, e2] at q; omega
    · exact .past b fun c => by have q := so q; unfold Ev.So at q; exact absurd (beq_iff_eq.mpr c) (Bool.eq_false_iff.mp q)
  · obtain ⟨h, q⟩ := Bool.and_eq_true_iff.mp h; cases beq_iff_eq.mp h; cases beq_iff_eq.mp q
    exact ⟨j, rfl, b, .inl rfl⟩

/-- What one step does. -/
structure Did (C : Wt) (p : Stw.Pc) (m : X) (l : List KEv) (m' : X) (l' : List KEv) : Prop where
  kept : ∃ t, (∃ j, pl t j = p) ∧ Keeps C.E (C.v 0) (waitMay t) m.mem m'.mem
  log : l' = l ∨ (l' = .sys m.kcall m.mem :: l ∧ (∃ j, p = .wait j) ∧ C.Wait m.kcall m.mem)
  to : C.At p m' ∨ ∃ p', C.Mv m.mem p p' ∧ C.At p' m'

/-- Only the word 8 goes with the record. -/
theorem fr8 : ∀ z, ∀ i, i ≠ 8 → (waitE z).fr i = true := fun _ i h => by
  show Ex.fr (waitW.getD i (.k 0)) = true
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 => rfl
  | 8 => exact absurd rfl h
  | _ + 13 => rfl
theorem w_j (C : Wt) (j j' : Nat) {i : Nat} (h : i ≠ 8) : C.w j i = C.w j' i := by
  unfold w; rw [← v_j C j' j]; exact frw_ok _ (fr8 _ i h)
theorem may8 : ∀ t, ((waitMay t).all fun i => decide (i < waitW.length) && i != 8) = true
  | 0 | 1 | 2 | 3 => by decide
  | _ + 4 => rfl
theorem Keeps.at {M : Nat → UInt8} (a b : Nat) (h : Keeps C.E (C.v a) (waitMay t) M M') : Keeps C.E (C.v b) (waitMay t) M M' := fun y hy => h y fun i hi => by
  have q := List.all_eq_true.mp (may8 t) i hi
  simp only [Bool.and_eq_true, bne_iff_ne] at q
  have := hy i hi
  rwa [show C.E.w (C.v a) i = C.E.w (C.v b) i from w_j C a b q.2]

/-- **Whatever the thread does next**, in any state of the kernel's: nothing that the model sees, or a step of the model.  (`hκ`: the kernel writes nothing for this call.) -/
theorem did (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) (h : C.At p m) (ne : m.rip ≠ C.A + 0x5ff) (o : StepK κ C.code C.base m l m' l') : C.Did p m l m' l' := by
  obtain ⟨t, j, rfl, b, h⟩ := h
  have t3 : t ≤ 3 := by obtain ⟨k, hk, e, -⟩ := h; exact e ▸ of_decide_eq_true (en hk).2.2.1
  obtain ⟨u, s, ev, mv, a, so, kp, as⟩ := h.didL (ok.env (b.le ok)) hκ C.chk (wait_nr C.z) (fun s hs => by cases List.mem_singleton.mp hs; exact ne) o
  obtain ⟨j', ej, b', q⟩ := mv_ok ok b t3 mv so
  rw [ej] at a
  refine ⟨⟨t, ⟨j, rfl⟩, Keeps.at j 0 fun y hy => kp y fun i hi => hy i ?_⟩, ?_, ?_⟩
  · have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp mv).1 _ hi
    exact List.contains_iff_mem.mp this
  · rcases as with as | ⟨g, h0, k, hk, e, hs, H⟩
    · exact .inl as
    have := asked hk hs H h0; rw [e] at this
    exact .inr ⟨g, ⟨j, by rw [this.1]; rfl⟩, this.2⟩
  · rcases q with q | q
    · exact .inl ⟨u, j', q, b', a⟩
    · exact .inr ⟨_, q, u, j', rfl, b', a⟩

/-! ## And the model -/

/-- Thread `C.i` of the model is at `p`, and the others' records say what the model's threads do. -/
def Lk (C : Wt) (p : Stw.Pc) (s : Stw.S) (m : X) : Prop := (s.th C.i).pc = p ∧ ∀ k, k < C.n → k ≠ C.i → read64 m.mem (C.rec_ k) = UInt64.ofNat (s.th k).pc.st

/-- It does not write to the records. -/
theorem Did.recs (ok : C.Ok) (h : C.Did p m l m' l') (k : Nat) (hk : k < C.n) : read64 m'.mem (C.rec_ k) = read64 m.mem (C.rec_ k) := by
  obtain ⟨t, -, h⟩ := h.kept
  exact Keeps.rd (ok.env (Nat.le_of_lt hk)) (Keeps.at 0 k h) (by decide : 8 < waitW.length) (may8 t)

/-- **The code's step is the model's**: `next now … .go`, which is there to be taken; or the model stays as it is. -/
theorem next_ok (ok : C.Ok) (hκ : ∀ j M, (κ j).put M = M) {s : Stw.S} (h : C.At p m) (k : C.Lk p s m) (ne : m.rip ≠ C.A + 0x5ff) (o : StepK κ C.code C.base m l m' l') :
    (C.At p m' ∧ C.Lk p s m') ∨ ∃ p' s', C.Mv m.mem p p' ∧ Stw.next Stw.now C.n s C.i .go = some s' ∧ C.At p' m' ∧ C.Lk p' s' m' := by
  have d := did ok hκ h ne o
  have R := d.recs ok
  have hn : ¬ C.n ≤ C.i := Nat.not_le_of_lt ok.i
  have e := k.1
  rcases d.to with a | ⟨p', mv, a⟩
  · exact .inl ⟨a, e, fun x hx n => (R x hx).trans (k.2 x hx n)⟩
  · refine .inr ⟨p', ?_⟩
    have L : ∀ (T : Stw.Th) (s' : Stw.S), T.pc = p' → s'.th = Stw.upd s.th C.i T → C.Lk p' s' m' := fun T s' q hs => by
      refine ⟨by rw [hs]; simp [Stw.upd, q], fun x hx n => ?_⟩
      rw [R x hx, k.2 x hx n, hs]; simp [Stw.upd, n]
    cases mv with
    | @own j b c =>
      subst c
      exact ⟨_, .own b rfl, by simp only [Stw.next, e, hn, true_or, ↓reduceIte]; rfl, a, L _ _ rfl rfl⟩
    | @past j b c =>
      have q : j = C.i ∨ (s.th j).pc.st ≠ 3 := by
        by_cases x : j = C.i
        · exact .inl x
        · exact .inr fun y => c (by rw [k.2 j b x, y]; rfl)
      exact ⟨_, .past b c, by simp only [Stw.next, e, hn, Nat.not_le_of_lt b, q, ↓reduceIte]; rfl, a, L _ _ rfl rfl⟩
    | @scan j b => exact ⟨_, .scan b, by simp only [Stw.next, e, hn, b, ↓reduceIte]; rfl, a, L _ _ rfl rfl⟩
end
end Wt
end Mvmproof.Thr
