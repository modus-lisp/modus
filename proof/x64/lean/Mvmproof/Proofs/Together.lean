import Mvmproof.Proofs.Side

/-!
# The threads side by side: one memory

`Ws`: the threads' machines and the memory they share.  One step (`Ws.Own`) is a step of one of them, whichever.  `Ro` says what each is at: a piece of the handshake (`Sf`, `En`, and for the first thread `Tk`, `Wt`, `Rl`), the program, or, for the first thread, a collection.

* `All`: every thread is where the handshake's model has it, and memory has the model's flag and count.
* `All.piece`: **whichever thread in a piece makes a step, all are still where the model has them**: it stays as it is, or takes `Stw.next now`.
* `All.prog`: so it is when the program makes a step, if that writes none of the handshake's words and to no other thread's stack.
* `All.enter` and the others: from the program into a piece and back.
* `Sit.good`: so nothing is wrong in any state that the threads come to in this way.
-/
namespace Mvmproof.Thr
open Mvmproof
variable [Gca]

/-- Memory; the threads' registers (the memory in `th i` is not looked at); the calls each has made. -/
structure Ws where
  mem : Nat → UInt8
  th : Nat → X
  lg : Nat → List KEv
/-- Thread `i`'s machine. -/
def Ws.m (w : Ws) (i : Nat) : X := { w.th i with mem := w.mem }
def upt {α : Type} (f : Nat → α) (i : Nat) (a : α) : Nat → α := fun k => if k = i then a else f k
def Ws.put (w : Ws) (i : Nat) (y : X) (l : List KEv) : Ws := ⟨y.mem, upt w.th i y, upt w.lg i l⟩
/-- Thread `i` makes a step. -/
def Ws.Own (κ : Nat → Ans) (L : Wl) (i : Nat) (w w' : Ws) : Prop := ∃ y l, StepK κ L.code L.base (w.m i) (w.lg i) y l ∧ w' = w.put i y l

/-- What a thread is at: the program; into or out of a safe region; the collector's entry, where it may park; and the first thread alone: it takes the flag, waits for the others, collects, gives the flag back. -/
inductive Ro
  | prog | sf (C : Sf) | en (C : En) | tk (C : Tk) | wt (C : Wt) | rl (C : Rl) | co
namespace Ro
/-- Thread `i` is at this, at the model's place `p`.  In a safe region, and on the way out, SP is not above the one that the record has. -/
def Is (L : Wl) (i : Nat) (p : Stw.Pc) (m : X) : Ro → Prop
  | .prog => (p = .run ∨ p = .asleep ∨ p.st = 0) ∧ read64 m.mem (L.ad (.st i)) = UInt64.ofNat p.st
  | .sf C => C.Ok ∧ C.Of L i ∧ C.At p m ∧ (C.lv = true → (C.R0 4).toNat ≤ (read64 m.mem (L.ad (.mi i 1))).toNat)
  | .en C => C.Ok ∧ C.Of L i ∧ C.At p m
  | .tk C => i = 0 ∧ C.Ok ∧ C.Of L ∧ C.At p m
  | .wt C => i = 0 ∧ C.Ok ∧ C.Of L ∧ C.At p m ∧ read64 m.mem (L.ad (.st 0)) = 3
  | .rl C => i = 0 ∧ C.Ok ∧ C.Of L ∧ C.At p m ∧ read64 m.mem (L.ad (.st 0)) = 3
  | .co => i = 0 ∧ ((∃ j, p = .scan j) ∨ p = .front) ∧ read64 m.mem (L.ad (.st 0)) = 3
/-- The count that it has noted is of use. -/
def Nt (p : Stw.Pc) : Ro → Prop
  | .prog => p = .asleep
  | .sf _ => p ≠ .sPub ∧ p ≠ .sSnap ∧ ∀ e, p ≠ .rFr e
  | .en _ => p ≠ .run ∧ p ≠ .pSnap ∧ ∀ e, p ≠ .rFr e
  | _ => False
/-- It is at the end of its piece, or in none. -/
def Fin (m : X) : Ro → Prop
  | .sf C => m.rip = C.fin | .en C => m.rip = C.A + 0x101 ∨ m.rip = C.A + 0x161 | .tk C => m.rip = C.A + 0x50c | .wt C => m.rip = C.A + 0x5ff | .rl C => m.rip = C.A + 0x13c | _ => True
end Ro

/-- **Every thread is where the model has it.**  While one collects, nothing is said of region 0's count. -/
structure All (L : Wl) (c0 : Nat) (s : Stw.S) (w : Ws) (R : Nat → Ro) : Prop where
  flag : s.flag = none ↔ read64 w.mem (L.ad (.sh 0)) = 0
  cnt : R 0 ≠ .co → read64 w.mem (L.ad (.r0 0)) = UInt64.ofNat (c0 + s.count)
  cntB : c0 + s.count < 2 ^ 64
  is : ∀ i, i < L.n → (R i).Is L i (s.th i).pc (w.m i)
  note : (R 0).Nt (s.th 0).pc → read64 w.mem (L.ad (.mi 0 0)) = UInt64.ofNat (c0 + (s.th 0).snap)

section
variable {L : Wl} {i j c0 : Nat} {p q : Stw.Pc} {a : Lc} {s s' : Stw.S} {m y : X} {M M' : Nat → UInt8} {w : Ws} {R : Nat → Ro} {r : Ro} {κ : Nat → Ans} {l : List KEv}
variable {C : Sf} {N : En} {T : Tk} {W : Wt} {F : Rl}

/-! ## Which words the pieces' are -/

theorem Sf.Of.w_st (o : C.Of L i) : C.w 2 = L.ad (.st i) := by
  rw [Sf.wE C (by decide)]; show (C.cpu <<< (6 : UInt64)) + C.da + 0x13168 = (cpuN i <<< (6 : UInt64)) + L.da + 0x13168; rw [o.cpu, o.da]
theorem Sf.Of.w_sp (o : C.Of L i) : C.w 3 = L.ad (.mi i 1) := by
  rw [Sf.wE C (by decide)]; show (C.cpu <<< (6 : UInt64)) + C.da + 0x13170 = (cpuN i <<< (6 : UInt64)) + L.da + 0x13170; rw [o.cpu, o.da]
theorem Sf.Of.w_nt (o : C.Of L i) : C.w 19 = L.ad (.mi i 0) := by
  rw [Sf.wE C (by decide)]; show C.fs + 0x10005010 = L.fs i + 0x10005010; rw [o.fs]
theorem Sf.w_ct (C : Sf) : C.w 20 = L.ad (.r0 0) := Sf.wE C (by decide)
theorem Sf.w_fl (C : Sf) : C.w 21 = L.ad (.sh 0) := Sf.wE C (by decide)
theorem En.Of.w_st (o : N.Of L i) : N.w 19 = L.ad (.st i) := by
  rw [En.wE N (by decide)]; show (N.cpu <<< (6 : UInt64)) + N.da + 0x13168 = (cpuN i <<< (6 : UInt64)) + L.da + 0x13168; rw [o.cpu, o.da]
theorem En.Of.w_sp (o : N.Of L i) : N.w 20 = L.ad (.mi i 1) := by
  rw [En.wE N (by decide)]; show (N.cpu <<< (6 : UInt64)) + N.da + 0x13170 = (cpuN i <<< (6 : UInt64)) + L.da + 0x13170; rw [o.cpu, o.da]
theorem En.Of.w_nt (o : N.Of L i) : N.w 26 = L.ad (.mi i 0) := by
  rw [En.wE N (by decide)]; show N.fs + 0x10005010 = L.fs i + 0x10005010; rw [o.fs]
theorem En.w_ct (N : En) : N.w 27 = L.ad (.r0 0) := En.wE N (by decide)
theorem En.w_fl (N : En) : N.w 28 = L.ad (.sh 0) := En.wE N (by decide)
theorem Tk.Of.w_st (o : T.Of L) : T.w 4 = L.ad (.st 0) := by
  show (T.cpu <<< (6 : UInt64)) + T.da + 0x13168 = (cpuN 0 <<< (6 : UInt64)) + L.da + 0x13168; rw [o.cpu, o.da]
theorem Tk.w_fl (T : Tk) : T.w 17 = 0x10000FC8 := rfl
/-- Record `j`'s state, in the loop over the records, is at 128 bytes a record; thread `j` finds its own by its CPU's number. -/
theorem shl6 (j : Nat) (h : j < 2 ^ 32) : UInt64.ofNat j <<< (7 : UInt64) = cpuN j <<< (6 : UInt64) := by
  apply UInt64.toNat_inj.mp
  unfold cpuN
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 2 * j < 2 ^ 64 by omega), Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  show j * 2 ^ 7 % 2 ^ 64 = 2 * j * 2 ^ 6 % 2 ^ 64
  congr 1; omega
theorem Wt.Of.w_rec (o : W.Of L) (h : j < 2 ^ 32) : W.rec_ j = L.ad (.st j) := by
  show (UInt64.ofNat j <<< (7 : UInt64)) + W.da + 0x13168 = (cpuN j <<< (6 : UInt64)) + L.da + 0x13168; rw [shl6 j h, o.da]

/-! ## What the model's step leaves alone -/

/-- But for a scan no step changes the count, or another thread's record; and a thread that notes the count notes it as it is. -/
theorem next_own {n : Nat} {a : Stw.Act} (h : Stw.next Stw.now n s i a = some s') (hp : ∀ j, (s.th i).pc ≠ .scan j) : (∀ j, j ≠ i → s'.th j = s.th j) ∧ s'.count = s.count ∧ ((s'.th i).snap = (s.th i).snap ∨ (s'.th i).snap = s.count) := by
  have lk : ∀ (t : Stw.Th) (e : Bool) (g : Nat), (t.looked e g).snap = t.snap := fun t e g => by cases e <;> rfl
  unfold Stw.next at h; simp only [] at h
  split at h
  · cases h
  cases hq : (s.th i).pc <;> rw [hq] at h <;> (try exact absurd hq (hp _)) <;> simp only [] at h <;> (repeat' split at h) <;> first
    | (cases h; done)
    | (cases h; exact ⟨fun _ _ => rfl, rfl, .inl rfl⟩)
    | (cases h; exact ⟨fun j n => by simp [Stw.S.put, Stw.upd, n], rfl, by simp [Stw.S.put, Stw.upd, lk]⟩)
/-- The count that a thread has noted was never more than it is. -/
theorem snap_le {n : Nat} (h : Stw.Reach Stw.now n s) : ∀ i, (s.th i).snap ≤ s.count := by
  induction h with
  | init => exact fun _ => Nat.le_refl _
  | @step s s' i a _ e ih =>
    by_cases hp : ∃ j, (s.th i).pc = .scan j
    · obtain ⟨j, hp⟩ := hp
      intro k
      have ik := ih k; have ii := ih i; have ij := ih j
      unfold Stw.next at e; simp only [hp] at e
      (repeat' split at e) <;> first
        | (cases e; done)
        | (cases e; simp only [Stw.S.put, Stw.upd, Stw.Th.seen]; repeat' split
           all_goals (first | omega | (subst_vars; omega) | (subst_vars; dsimp only; omega)))
    · obtain ⟨h1, h2, h3⟩ := next_own e fun j q => hp ⟨j, q⟩
      intro k
      by_cases e : k = i
      · subst e; have := ih k; omega
      · rw [h1 k e, h2]; exact ih k

/-! ## A step of another thread leaves it where it is -/

/-- What it is at says the state in its record. -/
theorem Ro.Is.st (h : r.Is L i p m) : read64 m.mem (L.ad (.st i)) = UInt64.ofNat p.st := by
  cases r with
  | prog => exact h.2
  | sf C => obtain ⟨-, o, h, -⟩ := h; rw [← o.w_st]; exact h.st
  | en C => obtain ⟨-, o, h⟩ := h; rw [← o.w_st]; exact h.st
  | tk C => obtain ⟨rfl, -, o, h⟩ := h; rw [← o.w_st]; exact h.st
  | wt C =>
    obtain ⟨rfl, -, -, ⟨t, j, rfl, -⟩, h⟩ := h
    exact h.trans (by unfold Wt.pl; split <;> rfl)
  | rl C =>
    obtain ⟨rfl, -, -, ⟨t, rfl, -⟩, h⟩ := h
    exact h.trans (by unfold Rl.pl; split <;> rfl)
  | co => obtain ⟨rfl, ⟨j, rfl⟩ | rfl, h⟩ := h <;> exact h

theorem Ro.Is.side (ok : L.Ok) (hi : i < L.n) (h : r.Is L i p m) (K : L.Lets s j m.mem M') (I : Stw.Inv L.n s) (hp : (s.th i).pc = p) (n : j ≠ i) : r.Is L i p { m with mem := M' } := by
  have st : ∀ {k}, k < L.n → j ≠ k → read64 M' (L.ad (.st k)) = read64 m.mem (L.ad (.st k)) := fun {k} hk n => K.rd ok (show k < L.n from hk) (fun e => n (show k = j from e).symm) nofun
  have sp : read64 M' (L.ad (.mi i 1)) = read64 m.mem (L.ad (.mi i 1)) := K.rd ok (show i < L.n ∧ 1 < 2 from ⟨hi, by decide⟩) (fun e => n (show i = j from e).symm) nofun
  cases r with
  | prog => exact ⟨h.1, (st hi n).trans h.2⟩
  | sf C => obtain ⟨k, o, h, b⟩ := h; exact ⟨k, o, h.side k o hi K I hp n, fun e => by show _ ≤ (read64 M' _).toNat; rw [sp]; exact b e⟩
  | en C => obtain ⟨k, o, h⟩ := h; exact ⟨k, o, h.side k o hi K I hp n⟩
  | tk C => obtain ⟨rfl, k, o, h⟩ := h; exact ⟨rfl, k, o, h.side k o hi K I hp n⟩
  | wt C => obtain ⟨rfl, k, o, h, b⟩ := h; exact ⟨rfl, k, o, h.side k o hi K I hp n, (st hi n).trans b⟩
  | rl C => obtain ⟨rfl, k, o, h, b⟩ := h; exact ⟨rfl, k, o, h.side ok k o hi K I hp n, (st hi n).trans b⟩
  | co => obtain ⟨rfl, h, b⟩ := h; exact ⟨rfl, h, (st hi n).trans b⟩

theorem upt_at {α : Type} (f : Nat → α) (i : Nat) (a : α) : upt f i a i = a := ite_eq_left rfl
theorem upt_ne {α : Type} (f : Nat → α) {i j : Nat} (a : α) (h : j ≠ i) : upt f i a j = f j := ite_eq_right h
theorem put_m (w : Ws) (i : Nat) (y : X) (l : List KEv) : (w.put i y l).m i = y := by
  show ({ upt w.th i y i with mem := y.mem } : X) = _; rw [upt_at]
theorem put_mo (w : Ws) (y : X) (l : List KEv) (h : j ≠ i) : (w.put i y l).m j = { w.m j with mem := y.mem } := by
  show ({ upt w.th i y j with mem := y.mem } : X) = _; rw [upt_ne _ _ h]; rfl

/-- Thread `i` has gone on; the model too, or not. -/
theorem All.put (ok : L.Ok) (A : All L c0 s w R) (I : Stw.Inv L.n s) (h0 : 0 < L.n) (le : L.Lets s i w.mem y.mem) (ot : ∀ j, j ≠ i → s'.th j = s.th j) (hc : s'.count = s.count)
    (fl : s'.flag = none ↔ read64 y.mem (L.ad (.sh 0)) = 0) (me : (R i).Is L i (s'.th i).pc y) (nt : i = 0 → (R 0).Nt (s'.th 0).pc → read64 y.mem (L.ad (.mi 0 0)) = UInt64.ofNat (c0 + (s'.th 0).snap)) : All L c0 s' (w.put i y l) R where
  flag := fl
  cnt h := by rw [hc]; exact (le.rd (a := .r0 0) ok (show 0 < 2 by decide) (fun e => e.1 rfl) nofun).trans (A.cnt h)
  cntB := by rw [hc]; exact A.cntB
  is j hj := by
    by_cases e : j = i
    · subst e; rw [put_m]; exact me
    · rw [put_mo w y l e, ot j e]; exact (A.is j hj).side ok hj le I rfl (Ne.symm e)
  note h := by
    by_cases e : i = 0
    · exact nt e h
    · have q := ot 0 (Ne.symm e)
      rw [q] at h ⊢
      exact (le.rd (a := .mi 0 0) ok (show 0 < L.n ∧ 0 < 2 from ⟨h0, by decide⟩) (fun c => e (show 0 = i from c).symm) nofun).trans (A.note h)

/-! ## A step in a piece is the model's -/

theorem next_fl {n : Nat} {a : Stw.Act} (h : Stw.next Stw.now n s i a = some s') (h1 : (s.th i).pc ≠ .cas) (h2 : (s.th i).pc ≠ .clear) : s'.flag = s.flag := by
  unfold Stw.next at h; simp only [] at h
  split at h
  · cases h
  cases hq : (s.th i).pc <;> rw [hq] at h <;> (try exact absurd hq h1) <;> (try exact absurd hq h2) <;> simp only [] at h <;> (repeat' split at h) <;> cases h <;> rfl
/-- Where it notes the count. -/
theorem next_snap {n : Nat} {a : Stw.Act} (h : Stw.next Stw.now n s i a = some s') (h1 : (s.th i).pc = .sSnap ∨ (s.th i).pc = .pSnap) : (s'.th i).snap = s.count := by
  unfold Stw.next at h; simp only [] at h
  split at h
  · cases h
  rcases h1 with h1 | h1 <;> rw [h1] at h <;> cases h <;> simp [Stw.S.put, Stw.upd]
/-- Where the first thread is to read region 0's frontier it has the count as it is. -/
theorem look_cnt {n : Nat} (h : Stw.Reach Stw.now n s) : ∀ i e, (s.th i).pc = .rFr e → s.count = (s.th i).snap := by
  induction h with
  | init m => intro i e h; unfold Stw.init at h; dsimp only at h; split at h <;> cases h
  | @step s s' i a h0 e ih =>
    have I := h0.inv
    intro k b hk
    by_cases ki : k = i
    · subst ki
      unfold Stw.next at e; simp only [] at e
      split at e
      · cases e
      cases hq : (s.th k).pc <;> rw [hq] at e <;> simp only [] at e <;> (repeat' split at e) <;> first
        | (cases e; done)
        | (cases e; exact ih k b hk)
        | (cases e; simp_all [Stw.S.put, Stw.upd, Stw.Th.looked, Stw.Th.runs, Stw.Th.seen]; done)
        | (cases e; exfalso; revert hk; simp only [Stw.S.put, Stw.upd, Stw.Th.looked, Stw.Th.runs, Stw.Th.seen]; (repeat' split) <;> simp_all; done)
    · by_cases hp : ∃ j, (s.th i).pc = .scan j
      · obtain ⟨j, hp⟩ := hp
        have fi := (I.hold i).1 (by rw [hp]; rfl)
        have q := (I.own k).past (by unfold Stw.S.q Stw.S.ph; rw [fi]; simp [hp, Stw.Pc.passed, Ne.symm ki])
        have kk : (s'.th k).pc = (s.th k).pc := by
          unfold Stw.next at e; simp only [hp] at e
          (repeat' split at e) <;> first
            | (cases e; done)
            | (cases e; simp [Stw.S.put, Stw.upd, ki]; done)
            | (cases e; simp only [Stw.S.put, Stw.upd, Stw.Th.seen, ki, if_false]; split <;> simp_all)
        have l := (I.own k).look
        rw [← kk, hk] at q l
        cases b with
        | true => exact absurd rfl l.2
        | false => cases q
      · obtain ⟨h1, h2, h3⟩ := next_own e fun j q => hp ⟨j, q⟩
        rw [h1 k ki] at hk ⊢; rw [h2]; exact ih k b hk

/-- The count noted is the word noted. -/
theorem nt_iff {c d : Nat} (hc : c0 + c < 2 ^ 64) (hd : d ≤ c) : UInt64.ofNat (c0 + d) = UInt64.ofNat (c0 + c) ↔ c = d := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg UInt64.toNat h
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega

theorem Sf.ct_of (A : All L c0 s w R) (rs : Stw.Reach Stw.now L.n s) (o : C.Of L 0) (hr : R 0 = .sf C) : C.Ct 0 s w.mem (s.th 0).pc := by
  have nt := A.note; rw [hr] at nt
  have ct := A.cnt (by rw [hr]; exact nofun)
  have lk := look_cnt rs 0
  have key : (Ro.sf C).Nt (s.th 0).pc → (s.count = (s.th 0).snap ↔ read64 w.mem (C.w 19) = read64 w.mem (C.w 20)) := fun h => by
    rw [o.w_nt, C.w_ct (L := L), nt h, ct]; exact (nt_iff A.cntB (snap_le rs 0)).symm
  revert key lk
  cases (s.th 0).pc <;> intro lk key <;> first | trivial | exact lk _ rfl | exact key ⟨nofun, nofun, nofun⟩
theorem En.ct_of (A : All L c0 s w R) (rs : Stw.Reach Stw.now L.n s) (o : N.Of L 0) (hr : R 0 = .en N) : N.Ct 0 s w.mem (s.th 0).pc := by
  have nt := A.note; rw [hr] at nt
  have ct := A.cnt (by rw [hr]; exact nofun)
  have lk := look_cnt rs 0
  have key : (Ro.en N).Nt (s.th 0).pc → (s.count = (s.th 0).snap ↔ read64 w.mem (N.w 26) = read64 w.mem (N.w 27)) := fun h => by
    rw [o.w_nt, N.w_ct (L := L), nt h, ct]; exact (nt_iff A.cntB (snap_le rs 0)).symm
  revert key lk
  cases (s.th 0).pc <;> intro lk key <;> first | trivial | exact lk _ rfl | exact key ⟨nofun, nofun, nofun⟩

theorem Sf.ct_iff (h : C.Ct i s M p) (nt : (Ro.sf C).Nt p) : s.count = (s.th i).snap ↔ read64 M (C.w 19) = read64 M (C.w 20) := by
  cases p <;> first | exact h | exact absurd rfl nt.1 | exact absurd rfl nt.2.1 | exact absurd rfl (nt.2.2 _)
theorem En.ct_iff (h : N.Ct i s M p) (nt : (Ro.en N).Nt p) : s.count = (s.th i).snap ↔ read64 M (N.w 26) = read64 M (N.w 27) := by
  cases p <;> first | exact h | exact absurd rfl nt.1 | exact absurd rfl nt.2.1 | exact absurd rfl (nt.2.2 _)
theorem Sf.no_pub (h : C.At p m) (e : C.lv = true) : p ≠ .sPub := by
  obtain ⟨k, hk, rfl, -⟩ := h
  have c : ∀ r, ((safeL true r).all fun k => k.tag != 0) = true := by decide +kernel
  rw [e] at hk
  have := List.all_eq_true.mp (c _) k hk
  intro q
  have : k.tag ≠ 0 := bne_iff_ne.mp this
  revert q this; generalize k.tag = t
  match t with
  | 0 => exact fun _ h => absurd rfl h
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 10 => exact fun h => by cases h

/-- What it has noted after a step: from whether the two words are equal, if it is the count now; else both are as they were. -/
theorem note_of {n1 c1 n0 : UInt64} (ct : s'.count = (s'.th 0).snap ↔ n1 = c1) (hc : c1 = UInt64.ofNat (c0 + s'.count)) (h : s'.count = (s'.th 0).snap ∨ n1 = c1 ∨ (n1 = n0 ∧ (s'.th 0).snap = (s.th 0).snap ∧ n0 = UInt64.ofNat (c0 + (s.th 0).snap))) :
    n1 = UInt64.ofNat (c0 + (s'.th 0).snap) := by
  have k : s'.count = (s'.th 0).snap → n1 = UInt64.ofNat (c0 + (s'.th 0).snap) := fun e => by rw [ct.mp e, hc, e]
  rcases h with h | h | ⟨h1, h2, h3⟩
  · exact k h
  · exact k (ct.mpr h)
  · rw [h1, h2, h3]

/-- Thread `i` has come to `w'` and the model with it: it stays as it is or makes a step of that thread, one that is there to be taken. -/
def Onw (L : Wl) (c0 : Nat) (s : Stw.S) (w' : Ws) (R : Nat → Ro) (i : Nat) : Prop := ∃ s', (s' = s ∨ ∃ a, Stw.next Stw.now L.n s i a = some s') ∧ All L c0 s' w' R

theorem All.piece_sf {C : Sf} (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (rs : Stw.Reach Stw.now L.n s) (hi : i < L.n) (hr : R i = .sf C) (nf : ¬ (R i).Fin (w.m i)) (o : StepK κ L.code L.base (w.m i) (w.lg i) y l) : Onw L c0 s (w.put i y l) R i := by
  have I := rs.inv
  have h0 : 0 < L.n := by omega
  have h := A.is i hi
  rw [hr] at h nf
  obtain ⟨k, f, h, b⟩ := h
  rw [← f.code, ← f.base] at o
  have r0 : C.r0 = true ↔ i = 0 := by rw [← ok.rb i hi, ← f.rb]; exact beq_iff_eq
  have d := Sf.did k hκ h nf o
  have le := Sf.lets ok k f hi rfl d
  have lk : C.Lk i (s.th i).pc s (w.m i) := ⟨rfl, by rw [C.w_fl (L := L)]; exact A.flag, r0, fun e => by obtain rfl := r0.mp e; exact Sf.ct_of A rs f hr⟩
  have sp : C.lv = true → (C.R0 4).toNat ≤ (read64 y.mem (L.ad (.mi i 1))).toNat := fun e => by
    rw [← f.w_sp, Sf.word_kept k d.kept (j := 3) (by decide) (by have := Sf.no_pub h e; revert this; cases (s.th i).pc <;> simp [Sf.may]), f.w_sp]; exact b e
  have cw : R 0 ≠ .co → read64 y.mem (C.w 20) = UInt64.ofNat (c0 + s.count) := fun e => by rw [C.w_ct (L := L)]; exact (le.rd (a := .r0 0) ok (show 0 < 2 by decide) (fun e => e.1 rfl) nofun).trans (A.cnt e)
  rcases Sf.next_ok k hκ hi rs h lk nf o with ⟨a, q⟩ | ⟨p', s', mv, nx, a, q⟩
  · refine ⟨s, .inl rfl, A.put ok I h0 le (fun _ _ => rfl) rfl (by have := q.fl; rwa [C.w_fl (L := L)] at this) (by rw [hr]; exact ⟨k, f, a, sp⟩) fun e nt => ?_⟩
    subst e
    have nc : R 0 ≠ .co := by rw [hr]; exact nofun
    have ct := q.ct (r0.mpr rfl)
    have n0 := A.note nt
    rw [hr] at nt
    have k19 := Sf.word_kept k d.kept (j := 19) (by decide) (by revert nt; cases (s.th 0).pc <;> simp [Sf.may, Ro.Nt])
    rw [← f.w_nt] at n0 ⊢
    refine note_of (s := s) (n0 := read64 w.mem (C.w 19)) ?_ (cw nc) (.inr (.inr ⟨k19, rfl, n0⟩))
    exact Sf.ct_iff ct nt
  · obtain ⟨e1, e2, e3⟩ := next_own nx fun j e => by rw [e] at mv; cases mv
    refine ⟨s', .inr ⟨_, nx⟩, A.put ok I h0 le e1 e2 (by have := q.fl; rwa [C.w_fl (L := L)] at this) (by rw [hr, q.pc]; exact ⟨k, f, a, sp⟩) fun e nt => ?_⟩
    subst e
    have nc : R 0 ≠ .co := by rw [hr]; exact nofun
    have ct := q.ct (r0.mpr rfl)
    have n0 := A.note
    rw [hr, q.pc] at nt
    have ct : s'.count = (s'.th 0).snap ↔ read64 y.mem (C.w 19) = read64 y.mem (C.w 20) := Sf.ct_iff ct nt
    rw [← f.w_nt] at n0 ⊢
    refine note_of (s := s) (n0 := read64 w.mem (C.w 19)) ct (by rw [e2]; exact cw nc) ?_
    by_cases c : s'.count = (s'.th 0).snap
    · exact .inl c
    have e3 : (s'.th 0).snap = (s.th 0).snap := e3.resolve_right fun e => c (by rw [e, e2])
    by_cases p1 : (s.th 0).pc = .sSnap
    · exact absurd (by rw [next_snap nx (.inl p1), e2]) c
    by_cases p2 : (s.th 0).pc = .rFr false
    · exact absurd (by rw [e2, e3]; exact look_cnt rs 0 _ p2) c
    have nt0 : (Ro.sf C).Nt (s.th 0).pc := ⟨fun e => by rw [e] at mv; cases mv; exact nt.2.1 rfl, p1, fun e h => by rw [h] at mv; cases mv; exact p2 h⟩
    exact .inr (.inr ⟨Sf.word_kept k d.kept (j := 19) (by decide) (by revert nt0; cases (s.th 0).pc <;> simp [Sf.may, Ro.Nt]), e3, n0 (by rw [hr]; exact nt0)⟩)
theorem All.piece_en {C : En} (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (rs : Stw.Reach Stw.now L.n s) (hi : i < L.n) (hr : R i = .en C) (nf : ¬ (R i).Fin (w.m i)) (o : StepK κ L.code L.base (w.m i) (w.lg i) y l) : Onw L c0 s (w.put i y l) R i := by
  have I := rs.inv
  have h0 : 0 < L.n := by omega
  have h := A.is i hi
  rw [hr] at h nf
  obtain ⟨k, f, h⟩ := h
  rw [← f.code, ← f.base] at o
  have nf : (w.m i).rip ≠ C.A + 0x101 ∧ (w.m i).rip ≠ C.A + 0x161 := ⟨fun e => nf (.inl e), fun e => nf (.inr e)⟩
  have r0 : C.r0 = true ↔ i = 0 := by rw [← ok.rb i hi, ← f.rb]; exact beq_iff_eq
  have d := En.did k hκ h nf o
  have le := En.lets ok k f hi rfl d
  have lk : C.Lk i (s.th i).pc s (w.m i) := ⟨rfl, by rw [C.w_fl (L := L)]; exact A.flag, r0, fun e => by obtain rfl := r0.mp e; exact En.ct_of A rs f hr⟩
  have cw : R 0 ≠ .co → read64 y.mem (C.w 27) = UInt64.ofNat (c0 + s.count) := fun e => by rw [C.w_ct (L := L)]; exact (le.rd (a := .r0 0) ok (show 0 < 2 by decide) (fun e => e.1 rfl) nofun).trans (A.cnt e)
  rcases En.next_ok k hκ hi rs h lk nf o with ⟨a, q⟩ | ⟨p', s', mv, nx, a, q⟩
  · refine ⟨s, .inl rfl, A.put ok I h0 le (fun _ _ => rfl) rfl (by have := q.fl; rwa [C.w_fl (L := L)] at this) (by rw [hr]; exact ⟨k, f, a⟩) fun e nt => ?_⟩
    subst e
    have nc : R 0 ≠ .co := by rw [hr]; exact nofun
    have ct := q.ct (r0.mpr rfl)
    have n0 := A.note nt
    rw [hr] at nt
    have k19 := En.word_kept k d.kept (j := 26) (.inr (.inr ⟨rfl, nt.2.1, nt.2.2 _⟩))
    rw [← f.w_nt] at n0 ⊢
    refine note_of (s := s) (n0 := read64 w.mem (C.w 26)) ?_ (cw nc) (.inr (.inr ⟨k19, rfl, n0⟩))
    exact En.ct_iff ct nt
  · obtain ⟨e1, e2, e3⟩ := next_own nx fun j e => by rw [e] at mv; cases mv with | in_ v => cases v
    refine ⟨s', .inr ⟨_, nx⟩, A.put ok I h0 le e1 e2 (by have := q.fl; rwa [C.w_fl (L := L)] at this) (by rw [hr, q.pc]; exact ⟨k, f, a⟩) fun e nt => ?_⟩
    subst e
    have nc : R 0 ≠ .co := by rw [hr]; exact nofun
    have ct := q.ct (r0.mpr rfl)
    have n0 := A.note
    rw [hr, q.pc] at nt
    have ct : s'.count = (s'.th 0).snap ↔ read64 y.mem (C.w 26) = read64 y.mem (C.w 27) := En.ct_iff ct nt
    rw [← f.w_nt] at n0 ⊢
    refine note_of (s := s) (n0 := read64 w.mem (C.w 26)) ct (by rw [e2]; exact cw nc) ?_
    by_cases c : s'.count = (s'.th 0).snap
    · exact .inl c
    have e3 : (s'.th 0).snap = (s.th 0).snap := e3.resolve_right fun e => c (by rw [e, e2])
    by_cases p1 : (s.th 0).pc = .pSnap
    · exact absurd (by rw [next_snap nx (.inr p1), e2]) c
    by_cases p2 : (s.th 0).pc = .rFr false
    · exact absurd (by rw [e2, e3]; exact look_cnt rs 0 _ p2) c
    have nt0 : (Ro.en C).Nt (s.th 0).pc := ⟨fun e => (by rw [e] at mv; cases mv with | park => exact nt.2.1 rfl | in_ v => cases v), p1, fun e h => (by rw [h] at mv; cases mv with | took => exact p2 h | in_ v => cases v)⟩
    exact .inr (.inr ⟨En.word_kept k d.kept (j := 26) (.inr (.inr ⟨rfl, p1, p2⟩)), e3, n0 (by rw [hr]; exact nt0)⟩)
theorem All.piece_tk {C : Tk} (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (rs : Stw.Reach Stw.now L.n s) (hi : i < L.n) (hr : R i = .tk C) (nf : ¬ (R i).Fin (w.m i)) (o : StepK κ L.code L.base (w.m i) (w.lg i) y l) : Onw L c0 s (w.put i y l) R i := by
  have I := rs.inv
  have h0 : 0 < L.n := by omega
  have h := A.is i hi
  rw [hr] at h nf
  obtain ⟨rfl, k, f, h⟩ := h
  rw [← f.code, ← f.base] at o
  have fl : s.flag = none ↔ read64 (w.m 0).mem 0x10000FC8 = 0 := A.flag
  have fl' : s.flag = none ↔ read64 (w.m 0).mem (C.w 17) = 0 := by rw [C.w_fl]; exact fl
  have le := Tk.lets ok f hi rfl fl (Tk.did k hκ h nf o)
  have nt : ∀ s' : Stw.S, 0 = 0 → (R 0).Nt (s'.th 0).pc → read64 y.mem (L.ad (.mi 0 0)) = UInt64.ofNat (c0 + (s'.th 0).snap) := fun s' _ e => by rw [hr] at e; exact e.elim
  rcases Tk.next_ok k hκ hi h ⟨rfl, fl'⟩ nf o with ⟨a, q⟩ | ⟨p', s', mv, nx, a, q, -⟩
  · exact ⟨s, .inl rfl, A.put ok I h0 le (fun _ _ => rfl) rfl (by have := q.2; rwa [C.w_fl] at this) (by rw [hr]; exact ⟨rfl, k, f, a⟩) (nt s)⟩
  · obtain ⟨e1, e2, -⟩ := next_own nx fun j e => by rw [e] at mv; cases mv with | park v => cases v
    exact ⟨s', .inr ⟨_, nx⟩, A.put ok I h0 le e1 e2 (by have := q.2; rwa [C.w_fl] at this) (by rw [hr, q.1]; exact ⟨rfl, k, f, a⟩) (nt s')⟩
theorem All.piece_wt {C : Wt} (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (rs : Stw.Reach Stw.now L.n s) (hi : i < L.n) (hr : R i = .wt C) (nf : ¬ (R i).Fin (w.m i)) (o : StepK κ L.code L.base (w.m i) (w.lg i) y l) : Onw L c0 s (w.put i y l) R i := by
  have I := rs.inv
  have h0 : 0 < L.n := by omega
  have h := A.is i hi
  rw [hr] at h nf
  obtain ⟨rfl, k, f, h, st⟩ := h
  rw [← f.code, ← f.base] at o
  have d := Wt.did k hκ h nf o
  have le := Wt.lets ok k f hi rfl d
  have nt : ∀ s' : Stw.S, 0 = 0 → (R 0).Nt (s'.th 0).pc → read64 y.mem (L.ad (.mi 0 0)) = UInt64.ofNat (c0 + (s'.th 0).snap) := fun s' _ e => by rw [hr] at e; exact e.elim
  have wj : ∀ j, j < L.n → C.rec_ j = L.ad (.st j) := fun j hj => f.w_rec (by have := k.n; rw [f.n] at this; omega)
  have st' : read64 y.mem (L.ad (.st 0)) = 3 := by rw [← wj 0 hi, d.recs k 0 (by rw [f.n]; exact hi), wj 0 hi]; exact st
  have pw : (∃ j, (s.th 0).pc = .wait j) ∨ (s.th 0).pc = .scan 0 := by
    obtain ⟨t, j, e, -⟩ := h
    rw [← e]; unfold Wt.pl; split <;> first | exact .inl ⟨_, rfl⟩ | exact .inr rfl
  have fl : read64 y.mem (L.ad (.sh 0)) = read64 w.mem (L.ad (.sh 0)) := le.rd (a := .sh 0) ok (show 0 < 7 by decide) (fun e => by
    have e := e rfl
    rcases pw with ⟨j, q⟩ | q <;> rw [q] at e <;> rcases e with e | ⟨e, -⟩ <;> cases e) nofun
  have lk : C.Lk (s.th 0).pc s (w.m 0) := ⟨by rw [f.i], fun j hj n => by rw [f.n] at hj; rw [wj j hj]; exact (A.is j hj).st⟩
  rcases Wt.next_ok k hκ h lk nf o with ⟨a, -⟩ | ⟨p', s', mv, nx, a, q, -⟩
  · exact ⟨s, .inl rfl, A.put ok I h0 le (fun _ _ => rfl) rfl (by rw [fl]; exact A.flag) (by rw [hr]; exact ⟨rfl, k, f, a, st'⟩) (nt s)⟩
  · rw [f.i, f.n] at nx; rw [f.i] at q
    obtain ⟨e1, e2, -⟩ := next_own nx fun j e => by rw [e] at mv; cases mv
    exact ⟨s', .inr ⟨_, nx⟩, A.put ok I h0 le e1 e2 (by rw [fl, next_fl nx (fun e => by rw [e] at mv; cases mv) (fun e => by rw [e] at mv; cases mv)]; exact A.flag) (by rw [hr, q]; exact ⟨rfl, k, f, a, st'⟩) (nt s')⟩
theorem All.piece_rl {C : Rl} (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (rs : Stw.Reach Stw.now L.n s) (hi : i < L.n) (hr : R i = .rl C) (nf : ¬ (R i).Fin (w.m i)) (o : StepK κ L.code L.base (w.m i) (w.lg i) y l) : Onw L c0 s (w.put i y l) R i := by
  have I := rs.inv
  have h0 : 0 < L.n := by omega
  have h := A.is i hi
  rw [hr] at h nf
  obtain ⟨rfl, k, f, h, st⟩ := h
  rw [← f.code, ← f.base] at o
  have d := Rl.did k hκ h nf o
  have le := Rl.lets ok f hi rfl d
  have nt : ∀ s' : Stw.S, 0 = 0 → (R 0).Nt (s'.th 0).pc → read64 y.mem (L.ad (.mi 0 0)) = UInt64.ofNat (c0 + (s'.th 0).snap) := fun s' _ e => by rw [hr] at e; exact e.elim
  have st' : read64 y.mem (L.ad (.st 0)) = 3 := by
    obtain ⟨t, -, kp⟩ := d.kept
    refine Eq.trans (read64_agree fun b hb => kp _ fun x hx hw => ?_) st
    have e := ok.sep (.st 0) _ hi (Kd.ok hi (Rl.may_wr t x hx).2.1) _ (Bw.of (ok.ln (.st 0) hi) hb) (f.has ((ok.rb 0 hi).mpr rfl) (Rl.may_wr t x hx).1 hw)
    have c : ∀ t, ∀ x ∈ relMay t, Lc.st 0 ≠ (Rl.kd x).at 0 := fun
      | 0 | 1 => by decide
      | _ + 2 => nofun
    exact c t x hx e
  rcases Rl.next_ok k hκ hi h ⟨rfl, A.flag⟩ nf o with ⟨a, q⟩ | ⟨p', s', mv, nx, a, q, -⟩
  · exact ⟨s, .inl rfl, A.put ok I h0 le (fun _ _ => rfl) rfl q.2 (by rw [hr]; exact ⟨rfl, k, f, a, st'⟩) (nt s)⟩
  · obtain ⟨e1, e2, -⟩ := next_own nx fun j e => by rw [e] at mv; cases mv
    exact ⟨s', .inr ⟨_, nx⟩, A.put ok I h0 le e1 e2 q.2 (by rw [hr, q.1]; exact ⟨rfl, k, f, a, st'⟩) (nt s')⟩

/-- **A step of any thread in a piece.**  All are where the model has them, which stays as it is or makes a step of that thread, one that is there to be taken. -/
theorem All.piece (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (rs : Stw.Reach Stw.now L.n s) (hi : i < L.n) (nf : ¬ (R i).Fin (w.m i)) {w' : Ws} (o : w.Own κ L i w') : Onw L c0 s w' R i := by
  obtain ⟨y, l, o, rfl⟩ := o
  cases hr : R i with
  | prog => rw [hr] at nf; exact absurd trivial nf
  | co => rw [hr] at nf; exact absurd trivial nf
  | sf C => exact A.piece_sf ok hκ rs hi hr nf o
  | en C => exact A.piece_en ok hκ rs hi hr nf o
  | tk C => exact A.piece_tk ok hκ rs hi hr nf o
  | wt C => exact A.piece_wt ok hκ rs hi hr nf o
  | rl C => exact A.piece_rl ok hκ rs hi hr nf o

/-! ## The program, and into a piece and back -/

/-- What a step of the program leaves alone: all words here, and the others' stacks. -/
def Wl.Prg (L : Wl) (i : Nat) (M M' : Nat → UInt8) : Prop := ∀ a, a.ok L.n → a ≠ .sk i → ∀ y, L.has a y → M' y = M y
theorem Wl.Prg.lets (h : L.Prg i M M') : L.Lets s i M M' := fun a ha hw => h a ha fun e => hw (by rw [e]; rfl)
theorem Wl.Prg.rd (ok : L.Ok) (h : L.Prg i M M') (ha : a.ok L.n) (hs : ∀ k, a ≠ .sk k) : read64 M' (L.ad a) = read64 M (L.ad a) :=
  read64_agree fun k hk => h a ha (hs i) _ (by
    have b := Bw.of (ok.ln a ha) hk
    unfold Wl.has; split
    · exact absurd rfl (hs _)
    · exact b)
/-- **The program makes a step**: any, if it leaves alone what `Prg` says.  (It may be in a safe region, or not have begun.) -/
theorem All.prog (ok : L.Ok) (A : All L c0 s w R) (I : Stw.Inv L.n s) (hi : i < L.n) (hr : R i = .prog) (h : L.Prg i w.mem y.mem) : All L c0 s (w.put i y l) R := by
  have h0 : 0 < L.n := by omega
  have q := A.is i hi
  rw [hr] at q
  exact A.put ok I h0 h.lets (fun _ _ => rfl) rfl (by rw [h.rd ok (a := .sh 0) (show 0 < 7 by decide) nofun]; exact A.flag) (by rw [hr]; exact ⟨q.1, (h.rd (a := .st i) ok (show i < L.n from hi) nofun).trans q.2⟩)
    fun _ nt => (h.rd (a := .mi 0 0) ok (show 0 < L.n ∧ 0 < 2 from ⟨h0, by decide⟩) nofun).trans (A.note nt)

/-- Thread `i` goes from one thing to the next; its machine and the memory stay. -/
theorem All.hand (A : All L c0 s w R) (p' : Stw.Pc) (hc : i = 0 → R i = .co → r ≠ .co → read64 w.mem (L.ad (.r0 0)) = UInt64.ofNat (c0 + s.count)) (me : r.Is L i p' (w.m i))
    (nt : i = 0 → r.Nt p' → (R 0).Nt (s.th 0).pc) : All L c0 (s.put i { s.th i with pc := p' }) w (upt R i r) := by
  have o : ∀ {j}, j ≠ i → (s.put i { s.th i with pc := p' }).th j = s.th j := fun e => ite_eq_right e
  have o' : (s.put i { s.th i with pc := p' }).th i = { s.th i with pc := p' } := ite_eq_left rfl
  refine ⟨A.flag, fun h => ?_, A.cntB, fun j hj => ?_, fun h => ?_⟩
  · by_cases e : i = 0
    · subst e; rw [upt_at] at h
      by_cases q : R 0 = .co
      · exact hc rfl q h
      · exact A.cnt q
    · rw [upt_ne _ _ (Ne.symm e)] at h; exact A.cnt h
  · by_cases e : j = i
    · subst e; rw [o', upt_at]; exact me
    · rw [o e, upt_ne _ _ e]; exact A.is j hj
  · by_cases e : i = 0
    · subst e; rw [o'] at h ⊢; rw [upt_at] at h; exact A.note (nt rfl h)
    · rw [o (Ne.symm e)] at h ⊢; rw [upt_ne _ _ (Ne.symm e)] at h; exact A.note h
theorem put_eq (h : (s.th i).pc = p) : s.put i { s.th i with pc := p } = s := by rw [← h]; exact Stw.S.put_self s i
/-- The same where the model's thread stays where it is. -/
theorem All.hand0 (A : All L c0 s w R) (hc : i = 0 → R i = .co → r ≠ .co → read64 w.mem (L.ad (.r0 0)) = UInt64.ofNat (c0 + s.count)) (me : r.Is L i (s.th i).pc (w.m i))
    (nt : i = 0 → r.Nt (s.th i).pc → (R 0).Nt (s.th 0).pc) : All L c0 s w (upt R i r) := by
  have := A.hand (s.th i).pc hc me nt; rwa [put_eq rfl] at this

/-- **Into a safe region**: the program is at the first byte of the trap. -/
theorem All.enter (A : All L c0 s w R) (hi : i < L.n) (hr : R i = .prog) (hp : (s.th i).pc = .run) (k : C.Ok) (f : C.Of L i) (hl : C.lv = false) (h : C.Start (w.m i)) :
    ∃ s', Stw.next Stw.now L.n s i .sleep = some s' ∧ All L c0 s' w (upt R i (.sf C)) := by
  have q := Sf.start k h; rw [hl] at q
  exact ⟨_, by simp only [Stw.next, hp]; exact ite_eq_right (by omega), A.hand .sPub (fun _ e => by rw [hr] at e; cases e) ⟨k, f, q, fun e => by rw [hl] at e; cases e⟩ fun _ h => absurd rfl h.1⟩
/-- **It is in**: its frame's top is where the collector finds it, and the program goes on, SAFE. -/
theorem All.slept (A : All L c0 s w R) (hi : i < L.n) (hr : R i = .sf C) (hl : C.lv = false) (h : (w.m i).rip = C.fin) :
    (s.th i).pc = .asleep ∧ read64 w.mem (L.ad (.mi i 1)) = C.R0 5 - 8 ∧ All L c0 s w (upt R i .prog) := by
  have q := A.is i hi; rw [hr] at q
  have e : (s.th i).pc = .asleep := by have := (q.2.2.1.done h).pc; rwa [hl] at this
  refine ⟨e, by rw [← q.2.1.w_sp]; exact q.2.2.1.sp (.inr (.inr e)), A.hand0 (fun _ e => by rw [hr] at e; cases e) ⟨.inr (.inl e), q.st⟩ fun i0 _ => ?_⟩
  subst i0; rw [hr, e]; exact ⟨nofun, nofun, nofun⟩
/-- **And out of it**: the other trap, with RSP where the published SP is or below. -/
theorem All.leave (A : All L c0 s w R) (hi : i < L.n) (hr : R i = .prog) (hp : (s.th i).pc = .asleep) (k : C.Ok) (f : C.Of L i) (hl : C.lv = true) (h : C.Start (w.m i)) (hs : (C.R0 4).toNat ≤ (read64 w.mem (L.ad (.mi i 1))).toNat) :
    ∃ s', Stw.next Stw.now L.n s i .go = some s' ∧ All L c0 s' w (upt R i (.sf C)) := by
  have q := Sf.start k h; rw [hl] at q
  exact ⟨_, by simp only [Stw.next, hp]; exact ite_eq_right (by omega), A.hand .l3 (fun _ e => by rw [hr] at e; cases e) ⟨k, f, q, fun _ => hs⟩ fun i0 _ => by subst i0; rw [hr]; exact hp⟩
/-- **The program runs again.** -/
theorem All.woke (A : All L c0 s w R) (hi : i < L.n) (hr : R i = .sf C) (hl : C.lv = true) (h : (w.m i).rip = C.fin) : (s.th i).pc = .run ∧ C.Done .run (w.m i) ∧ All L c0 s w (upt R i .prog) := by
  have q := A.is i hi; rw [hr] at q
  have d := q.2.2.1.done h
  have e : (s.th i).pc = .run := by have := d.pc; rwa [hl] at this
  exact ⟨e, e ▸ d, A.hand0 (fun _ e => by rw [hr] at e; cases e) ⟨.inl e, q.st⟩ fun _ (h : _ = _) => by rw [e] at h; cases h⟩
/-- **At the collector's entry.** -/
theorem All.come (A : All L c0 s w R) (hr : R i = .prog) (hp : (s.th i).pc = .run) (k : N.Ok) (f : N.Of L i) (h : N.Start (w.m i)) : All L c0 s w (upt R i (.en N)) :=
  A.hand0 (fun _ e => by rw [hr] at e; cases e) ⟨k, f, by rw [hp]; exact En.start h⟩ fun _ h => absurd hp h.1
/-- **It has not had to wait, or no longer has to.** -/
theorem All.came (A : All L c0 s w R) (hi : i < L.n) (hr : R i = .en N) (h : (R i).Fin (w.m i)) : (s.th i).pc = .run ∧ N.Done (w.m i) ∧ All L c0 s w (upt R i .prog) := by
  have q := A.is i hi; rw [hr] at q h
  obtain ⟨e, d⟩ := q.2.2.done h
  exact ⟨e, d, A.hand0 (fun _ e => by rw [hr] at e; cases e) ⟨.inl e, q.st⟩ fun _ (h : _ = _) => by rw [e] at h; cases h⟩
/-- **The first thread is to take the flag.** -/
theorem All.take (A : All L c0 s w R) (hi : 0 < L.n) (hr : R 0 = .prog) (hp : (s.th 0).pc = .run) (k : T.Ok) (f : T.Of L) (h : T.Start (w.m 0)) :
    ∃ s', Stw.next Stw.now L.n s 0 .collect = some s' ∧ All L c0 s' w (upt R 0 (.tk T)) :=
  ⟨_, by simp only [Stw.next, hp]; exact ite_eq_right (by omega), A.hand .cas (fun _ e => by rw [hr] at e; cases e) ⟨rfl, k, f, Tk.start h⟩ fun _ h => h.elim⟩
/-- **It has the flag** and is to wait for the others.  `hn`: how many records there are. -/
theorem All.waits (A : All L c0 s w R) (hi : 0 < L.n) (hr : R 0 = .tk T) (h : (w.m 0).rip = T.A + 0x50c) {cnt : UInt64} (k : (Wt.of T 0 cnt).Ok) (hn : (Wt.of T 0 cnt).n = L.n) (hc : read64 w.mem (L.ad (.fix 3)) = cnt) :
    (s.th 0).pc = .wait 0 ∧ All L c0 s w (upt R 0 (.wt (Wt.of T 0 cnt))) := by
  have q := A.is 0 hi; rw [hr] at q
  have st := q.st
  obtain ⟨-, -, f, q⟩ := q
  obtain ⟨e, d⟩ := q.done h
  refine ⟨e, A.hand0 (fun _ e => by rw [hr] at e; cases e) ⟨rfl, k, ⟨f.code, f.base, f.A, f.da, rfl, hn, f.fs, f.gs, f.lo, f.hi⟩, by rw [e]; exact Wt.start (Wt.Start.of d h f.cpu (by rw [f.da]; exact hc)), by rw [e] at st; exact st⟩ fun _ h => h.elim⟩
/-- **No one else runs**: the collection begins. -/
theorem All.begins (A : All L c0 s w R) (I : Stw.Inv L.n s) (hi : 0 < L.n) (hr : R 0 = .wt W) (h : (w.m 0).rip = W.A + 0x5ff) :
    (s.th 0).pc = .scan 0 ∧ W.Done (w.m 0) ∧ s.flag = some 0 ∧ (∀ j, j < L.n → j ≠ 0 → (s.th j).pc.quiet = true) ∧ All L c0 s w (upt R 0 .co) := by
  have q := A.is 0 hi; rw [hr] at q
  obtain ⟨-, -, f, q, st⟩ := q
  obtain ⟨e, d⟩ := q.done h
  have fl : s.flag = some 0 := (I.hold 0).1 (by rw [e]; rfl)
  refine ⟨e, d, fl, fun j hj n => (I.own j).past ?_, A.hand0 (fun _ _ e => absurd rfl e) ⟨rfl, .inl ⟨0, e⟩, st⟩ fun _ h => h.elim⟩
  unfold Stw.S.q Stw.S.ph; rw [fl]; simp [e, Stw.Pc.passed, Ne.symm n]
/-- **The collection is done**, region 0's count is one more: its block is to be written and the flag given back. -/
theorem All.give (A : All L c0 s w R) (hi : 0 < L.n) (hr : R 0 = .co) (hp : (s.th 0).pc = .front) (k : F.Ok) (f : F.Of L) (h : F.Start (w.m 0)) (hc : read64 w.mem (L.ad (.r0 0)) = UInt64.ofNat (c0 + s.count)) :
    All L c0 s w (upt R 0 (.rl F)) := by
  have q := A.is 0 hi; rw [hr] at q
  exact A.hand0 (fun _ _ _ => hc) ⟨rfl, k, f, by rw [hp]; exact Rl.start h, q.2.2⟩ fun _ h => h.elim
/-- **The flag is clear**, and the first thread's program runs again. -/
theorem All.gave (A : All L c0 s w R) (hi : 0 < L.n) (hr : R 0 = .rl F) (h : (w.m 0).rip = F.A + 0x13c) : (s.th 0).pc = .run ∧ F.Done (w.m 0) ∧ All L c0 s w (upt R 0 .prog) := by
  have q := A.is 0 hi; rw [hr] at q
  obtain ⟨e, d⟩ := q.2.2.2.1.done h
  exact ⟨e, d, A.hand0 (fun _ e => by rw [hr] at e; cases e) ⟨.inl e, q.st⟩ fun _ (h : _ = _) => by rw [e] at h; cases h⟩

/-- The model's thread goes through the others' stacks and counts, while its machine is somewhere in the collection. -/
theorem All.scan (A : All L c0 s w R) (hr : R 0 = .co) (hp : (s.th 0).pc = .scan j) (hb : c0 + (s.count + 1) < 2 ^ 64) (e : Stw.next Stw.now L.n s 0 .go = some s') :
    All L c0 s' w R ∧ (s'.th 0).pc = (if L.n ≤ j then .front else .scan (j + 1)) ∧ s'.count = (if L.n ≤ j then s.count + 1 else s.count) ∧ ∀ k, k ≠ 0 → (s'.th k).pc = (s.th k).pc := by
  have key : s'.flag = s.flag ∧ (s'.th 0).pc = (if L.n ≤ j then .front else .scan (j + 1)) ∧ s'.count = (if L.n ≤ j then s.count + 1 else s.count) ∧ ∀ k, k ≠ 0 → (s'.th k).pc = (s.th k).pc := by
    unfold Stw.next at e; simp only [hp] at e
    (repeat' split at e) <;> first
      | (cases e; done)
      | (cases e; refine ⟨rfl, ?_, ?_, fun k hk => ?_⟩ <;> simp_all [Stw.S.put, Stw.upd, Stw.Th.seen]; done)
      | (cases e; refine ⟨rfl, ?_, ?_, fun k hk => ?_⟩ <;> simp only [Stw.S.put, Stw.upd, Stw.Th.seen] <;> (repeat' split) <;> simp_all)
  obtain ⟨h1, h2, h3, h4⟩ := key
  refine ⟨⟨by rw [h1]; exact A.flag, fun h => absurd hr h, by rw [h3]; split <;> first | exact hb | exact A.cntB, fun k hk => ?_, fun h => by rw [hr] at h; exact h.elim⟩, h2, h3, h4⟩
  by_cases e : k = 0
  · subst e; have q := A.is 0 hk; rw [hr] at q ⊢
    exact ⟨rfl, by rw [h2]; split <;> first | exact .inr rfl | exact .inl ⟨_, rfl⟩, q.2.2⟩
  · rw [h4 k e]; exact A.is k hk
/-- And the program allocates: region 0's frontier in memory is then out of date. -/
theorem All.alloc (A : All L c0 s w R) (hi : i < L.n) (hp : (s.th i).pc = .run) : ∃ s', Stw.next Stw.now L.n s i .alloc = some s' ∧ All L c0 s' w R :=
  ⟨{ s with front := if i = 0 then none else s.front }, by simp only [Stw.next, hp]; exact ite_eq_right (by omega), A.flag, A.cnt, A.cntB, A.is, A.note⟩

/-! ## So for a whole run -/

/-- The model came here, and all threads are where it has them. -/
structure Sit (L : Wl) (c0 : Nat) (s : Stw.S) (w : Ws) (R : Nat → Ro) : Prop where
  reach : Stw.Reach Stw.now L.n s
  all : All L c0 s w R
/-- **Nothing is wrong then**: no thread runs with an address that is out of date or while the objects move, and none faults. -/
theorem Sit.good (h : Sit L c0 s w R) : s.Good := Stw.now_good h.reach
/-- **From such a state any step of any thread that is in a piece leads to such a state.** -/
theorem Sit.piece (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (h : Sit L c0 s w R) (hi : i < L.n) (nf : ¬ (R i).Fin (w.m i)) {w' : Ws} (o : w.Own κ L i w') : ∃ s', Sit L c0 s' w' R := by
  obtain ⟨s', e, B⟩ := h.all.piece ok hκ h.reach hi nf o
  refine ⟨s', ?_, B⟩
  rcases e with rfl | ⟨a, e⟩
  · exact h.reach
  · exact h.reach.step i a e
/-- **And such a step is there to be taken**, whatever the others do. -/
theorem Sit.goes (h : Sit L c0 s w R) (hi : i < L.n) (nf : ¬ (R i).Fin (w.m i)) : ∃ w', w.Own κ L i w' := by
  have q := h.all.is i hi
  have k : ∃ y l, StepK κ L.code L.base (w.m i) (w.lg i) y l := by
    cases hr : R i <;> rw [hr] at q nf
    case prog => exact absurd trivial nf
    case co => exact absurd trivial nf
    case sf C => obtain ⟨k, f, h, -⟩ := q; rw [← f.code, ← f.base]; exact h.goes k nf
    case en C => obtain ⟨k, f, h⟩ := q; rw [← f.code, ← f.base]; exact h.goes k ⟨fun e => nf (.inl e), fun e => nf (.inr e)⟩
    case tk C => obtain ⟨rfl, k, f, h⟩ := q; rw [← f.code, ← f.base]; exact h.goes k nf
    case wt C => obtain ⟨rfl, k, f, h, -⟩ := q; rw [← f.code, ← f.base]; exact h.goes k nf
    case rl C => obtain ⟨rfl, k, f, h, -⟩ := q; rw [← f.code, ← f.base]; exact h.goes k nf
  obtain ⟨y, l, k⟩ := k
  exact ⟨_, y, l, k, rfl⟩
/-- The program's step, too. -/
theorem Sit.prog (ok : L.Ok) (h : Sit L c0 s w R) (hi : i < L.n) (hr : R i = .prog) (k : L.Prg i w.mem y.mem) : Sit L c0 s (w.put i y l) R := ⟨h.reach, h.all.prog ok h.reach.inv hi hr k⟩
end
end Mvmproof.Thr
