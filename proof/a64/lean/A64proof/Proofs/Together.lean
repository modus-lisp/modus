import A64proof.Proofs.Side

/-!
# Sixteen threads and one memory

`Ws`: the threads' machines and the memory they share.  One step (`Ws.Own`) is a step of one of them, whichever.  `Rl` says what each is at: a piece of the handshake (`Sf`, `Tk`), the program, or, for one, a collection.
* `All`: every thread is where the handshake's model has it, and memory has the model's flag and count.
* `All.piece`: **whichever thread in a piece makes a step, all are still where the model has them**: it stays as it is, or takes `Stw.next old`.
* `All.prog`: so it is when the program makes a step, if that writes none of the handshake's words and to no other thread's stack.
* `All.enter` and the others: from the program into a piece and back.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- Memory; the threads' registers (the memory in `th i` is not looked at); what each one's last LDAXR found; the calls each has made. -/
structure Ws where
  mem : Nat → UInt8
  th : Nat → A64proof.A
  v : Nat → UInt64
  lg : Nat → List KEv
/-- Thread `i`'s machine. -/
def Ws.m (w : Ws) (i : Nat) : A64proof.A := { w.th i with mem := w.mem }
def upt {α : Type} (f : Nat → α) (i : Nat) (a : α) : Nat → α := fun k => if k = i then a else f k
def Ws.put (w : Ws) (i : Nat) (y : (A64proof.A × List KEv) × UInt64) : Ws := ⟨y.1.1.mem, upt w.th i y.1.1, upt w.v i y.2, upt w.lg i y.1.2⟩
/-- Thread `i` makes a step. -/
def Ws.Own (κ : Nat → Ans) (L : Wl) (i : Nat) (w w' : Ws) : Prop := ∃ y, OwnX κ L.code L.base ((w.m i, w.lg i), w.v i) y ∧ w' = w.put i y

/-- What a thread is at: the program, with what it has noted when it went to sleep; a piece of `Safs.lean`; the way from the collector's entry into `park`; the flag and the waits; the collection. -/
inductive Rl
  | prog (g : Gh) | sf (C : Sf) (g : Gh) | cm (C : Sf) (g : Gh) | tk (C : Tk) | co
namespace Rl
/-- Thread `i` is at this, at the model's place `p`.  In a safe region, and on the way out, SP is not above the one that the record has. -/
def Is (L : Wl) (i : Nat) (p : Stw.Pc) (m : A64proof.A) (v : UInt64) : Rl → Prop
  | .prog g => (p = .run ∨ p = .asleep ∨ p.st = 0) ∧ read64 m.mem (L.ad (.st i)) = UInt64.ofNat p.st ∧ (p = .asleep → read64 m.mem (L.ad (.mi i 0)) = g.n)
  | .sf C g => C.u < 3 ∧ C.Ok ∧ C.Of L i ∧ C.At p g m ∧ (p = .asleep ∨ C.u = 1 → C.sp.toNat ≤ (read64 m.mem (C.w 15)).toNat)
  | .cm C g => C.Cok ∧ C.Of L i ∧ C.On p g m
  | .tk C => C.Ok ∧ C.Of L i ∧ C.At p v m
  | .co => ((∃ j, p = .scan j) ∨ p = .front) ∧ read64 m.mem (L.ad (.st i)) = 3
/-- Where it has a note of the count, which. -/
def gh (p : Stw.Pc) : Rl → Option Gh | .prog g => if p = .asleep then some g else none | .sf _ g | .cm _ g => some g | _ => none
/-- What a step of a piece's may make of it: it is in the same one.  Where it gives the flag back, x24 and x25 stay. -/
def To : Rl → Rl → Prop
  | .prog g, r => r = .prog g
  | .sf C g, r => ∃ g', r = .sf C g' ∧ (C.u = 2 → g'.a = g.a ∧ g'.b = g.b)
  | .cm C _, r => ∃ g', r = .cm C g'
  | .tk C, r => r = .tk C
  | .co, r => r = .co
/-- It is at the end of its piece, or in none. -/
def Fin (p : Stw.Pc) (m : A64proof.A) : Rl → Prop | .sf C g => C.Out p g m | .cm C g => C.End p g m | .tk _ => p = .scan 0 | _ => True
end Rl

/-- **Every thread is where the model has it.**  While one collects, nothing is said of region 0's count. -/
structure All (L : Wl) (c0 : Nat) (s : Stw.S) (w : Ws) (R : Nat → Rl) : Prop where
  flag : read64 w.mem (L.ad (.sh 0)) = Tk.fv s.flag
  cnt : (∀ i, i < 16 → R i ≠ .co) → read64 w.mem (L.ad (.r0 0)) = UInt64.ofNat (2 * (c0 + s.count))
  cntB : 2 * (c0 + s.count) < 2 ^ 64
  snapB : ∀ i, i < 16 → 2 * (c0 + (s.th i).snap) < 2 ^ 64
  is : ∀ i, i < 16 → (R i).Is L i (s.th i).pc (w.m i) (w.v i)
  note : ∀ i, i < 16 → ∀ g, (R i).gh (s.th i).pc = some g → g.n = UInt64.ofNat (2 * (c0 + (s.th i).snap))

section
variable {L : Wl} {i j c0 : Nat} {C : Sf} {T : Tk} {p q : Stw.Pc} {a : Lc} {s s' : Stw.S} {g : Gh} {m : A64proof.A} {M M' : Nat → UInt8} {v : UInt64} {w : Ws} {R : Nat → Rl} {r : Rl} {κ : Nat → Ans} {y : (A64proof.A × List KEv) × UInt64}

theorem Tk.Of.w_st (o : T.Of L i) (hj : j < 16) : T.w (24 + j) = L.ad (.st j) := by
  show T.w (24 + j) = L.da + 0x13100 + UInt64.ofNat (128 * j) + 104
  have e : T.w (24 + j) = T.da + 0x13168 + UInt64.ofNat (128 * j) := by
    rw [Nat.add_comm]; show T.da + 0x13168 + UInt64.ofNat (128 * (j + 24 - 24)) = _; rw [Nat.add_sub_cancel]
  rw [e, o.da, UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc, UInt64.add_comm _ 104, ← UInt64.add_assoc 0x13100]; rfl
theorem Sf.Of.w_st (o : C.Of L i) : C.w 25 = L.ad (.st i) := by
  show C.da + 0x13100 + UInt64.ofNat (128 * C.me) + 104 = L.da + 0x13100 + UInt64.ofNat (128 * i) + 104; rw [o.da, o.me]
theorem Sf.Of.w_nt (o : C.Of L i) : C.w 14 = L.ad (.mi i 0) := by
  show 0x10005010 + C.z.1 = 0x10005010 + L.tp i; rw [o.tp]

theorem Sf.Of.w_sp (o : C.Of L i) : C.w 15 = L.ad (.mi i 1) := by
  show C.da + 0x13100 + UInt64.ofNat (128 * C.me) + 112 = L.da + 0x13100 + UInt64.ofNat (128 * i) + 112; rw [o.da, o.me]

/-- What it is at says the state in its record. -/
theorem Rl.Is.st (h : r.Is L i p m v) (hi : i < 16) : read64 m.mem (L.ad (.st i)) = UInt64.ofNat p.st := by
  cases r with
  | prog g => exact h.2.1
  | sf C g => obtain ⟨-, -, o, h, -⟩ := h; rw [← o.w_st]; exact h.st
  | cm C g => obtain ⟨-, o, h⟩ := h; rw [← o.w_st]; exact h.st
  | tk C => obtain ⟨-, o, h⟩ := h; rw [← o.w_st hi, ← o.me]; exact h.st
  | co => rcases h with ⟨⟨j, rfl⟩ | rfl, h⟩ <;> exact h
/-- **A step of another thread leaves it where it is.** -/
theorem Rl.Is.side (ok : L.Ok) (hi : i < 16) (h : r.Is L i p m v) (K : L.Lets j q m.mem M') (I : Stw.Inv 16 true s) (hj : (s.th j).pc = q) (hp : (s.th i).pc = p) (n : j ≠ i) : r.Is L i p { m with mem := M' } v := by
  have st : read64 M' (L.ad (.st i)) = read64 m.mem (L.ad (.st i)) := K.rd ok (show i < 16 from hi) (fun e => n (show i = j from e).symm) nofun
  have nt : read64 M' (L.ad (.mi i 0)) = read64 m.mem (L.ad (.mi i 0)) := K.rd ok (show i < 16 ∧ 0 < 2 from ⟨hi, by decide⟩) (fun e => n (show i = j from e).symm) nofun
  cases r with
  | prog g => exact ⟨h.1, st.trans h.2.1, fun e => nt.trans (h.2.2 e)⟩
  | sf C g =>
    obtain ⟨hu, k, o, h, b⟩ := h
    have sp : read64 M' (C.w 15) = read64 m.mem (C.w 15) := by
      rw [o.w_sp]; exact K.rd ok (show i < 16 ∧ 1 < 2 from ⟨hi, by decide⟩) (fun e => n (show i = j from e).symm) nofun
    exact ⟨hu, k, o, h.side ok k o hi K I hj hp n, fun e => by show _ ≤ (read64 M' (C.w 15)).toNat; rw [sp]; exact b e⟩
  | cm C g => exact ⟨h.1, h.2.1, h.2.2.side ok h.1 h.2.1 hi K I hj hp n⟩
  | tk C => exact ⟨h.1, h.2.1, h.2.2.side h.1 h.2.1 hi K I hj hp n⟩
  | co => exact ⟨h.1, st.trans h.2⟩

theorem _root_.A64proof.Stw.Inv.lt {n : Nat} {c : Bool} (I : Stw.Inv n c s) (h : s.flag = some i) : i < n := by
  have := (I.hold i).2 h
  refine Classical.not_not.mp fun q => ?_
  rw [I.far i (by omega)] at this; cases this

/-- Thread `i` has gone on; the model too, or not. -/
theorem All.put (ok : L.Ok) (A : All L c0 s w R) (I : Stw.Inv 16 true s) (le : L.Lets i (s.th i).pc w.mem y.1.1.mem) (ot : ∀ j, j ≠ i → s'.th j = s.th j) (hc : s'.count = s.count) (hs : 2 * (c0 + (s'.th i).snap) < 2 ^ 64) (hco : r ≠ .co → R i ≠ .co)
    (fl : read64 y.1.1.mem (L.ad (.sh 0)) = Tk.fv s'.flag) (me : r.Is L i (s'.th i).pc y.1.1 y.2) (nt : ∀ g, r.gh (s'.th i).pc = some g → g.n = UInt64.ofNat (2 * (c0 + (s'.th i).snap))) : All L c0 s' (w.put i y) (upt R i r) where
  flag := fl
  cnt h := by
    rw [hc]
    refine (le.rd (a := .r0 0) ok (show 0 < 2 by decide) (fun e => by cases e.2) nofun).trans (A.cnt fun k hk => ?_)
    by_cases e : k = i
    · subst e; exact hco (by have := h k hk; rwa [show upt R k r k = r from ite_eq_left rfl] at this)
    · have := h k hk; rwa [show upt R i r k = R k from ite_eq_right e] at this
  cntB := by rw [hc]; exact A.cntB
  snapB j hj := by
    by_cases e : j = i
    · subst e; exact hs
    · rw [ot j e]; exact A.snapB j hj
  is j hj := by
    by_cases e : j = i
    · subst e
      have e1 : upt R j r j = r := ite_eq_left rfl
      have e2 : (w.put j y).m j = y.1.1 := by show ({ upt w.th j y.1.1 j with mem := y.1.1.mem } : A64proof.A) = _; rw [show upt w.th j y.1.1 j = y.1.1 from ite_eq_left rfl]
      have e3 : (w.put j y).v j = y.2 := ite_eq_left rfl
      rw [e1, e2, e3]; exact me
    · have e1 : upt R i r j = R j := ite_eq_right e
      have e2 : (w.put i y).m j = { w.m j with mem := y.1.1.mem } := by show ({ upt w.th i y.1.1 j with mem := y.1.1.mem } : A64proof.A) = _; rw [show upt w.th i y.1.1 j = w.th j from ite_eq_right e]; rfl
      have e3 : (w.put i y).v j = w.v j := ite_eq_right e
      rw [e1, e2, e3, ot j e]; exact (A.is j hj).side ok hj le I rfl rfl (Ne.symm e)
  note j hj g := by
    by_cases e : j = i
    · subst e; rw [show upt R j r j = r from ite_eq_left rfl]; exact nt g
    · rw [show upt R i r j = R j from ite_eq_right e, ot j e]; exact A.note j hj g

/-- But for a scan no step changes the count; and a thread that notes it notes it as it is. -/
theorem next_cnt {f : Stw.V} {n : Nat} {a : Stw.Act} (h : Stw.next f n s i a = some s') (hp : ∀ j, (s.th i).pc ≠ .scan j) : s'.count = s.count ∧ ((s'.th i).snap = (s.th i).snap ∨ (s'.th i).snap = s.count) := by
  have lk : ∀ (t : Stw.Th) (e : Bool) (g : Nat), (t.looked e g).snap = t.snap := fun t e g => by cases e <;> rfl
  unfold Stw.next at h; simp only [] at h
  split at h
  · cases h
  cases hq : (s.th i).pc <;> rw [hq] at h <;> (try exact absurd hq (hp _)) <;> simp only [] at h <;> (repeat' split at h) <;> first
    | (cases h; done)
    | (cases h; refine ⟨rfl, ?_⟩; simp [Stw.S.put, Stw.upd, lk])

/-- Where region 0's frontier is read it is up to date, if the thread does not look while another collects. -/
theorem front_some {e : Bool} {a : Stw.Act} (I : Stw.Inv 16 true s) (h : (s.th i).pc = .rFr e) (c : Stw.Calm s i a) : s.front ≠ none := by
  have o := I.own i
  obtain rfl : i = 0 := o.first e h
  have k := o.main rfl
  unfold Stw.Known at k; rw [h] at k
  rcases k.2 with k | k
  · rw [k]; exact nofun
  · exfalso
    unfold Stw.S.ph at k
    cases f : s.flag with
    | none => rw [f] at k; cases k
    | some j =>
      simp only [f] at k
      have kf : (s.th j).pc = .front := k
      have n : j ≠ 0 := by rintro rfl; rw [h] at kf; cases kf
      have t : s.taken 0 := ⟨by rw [f]; exact nofun, by rw [f]; exact fun q => n (Option.some.inj q)⟩
      cases e with
      | true => have := c t; rw [h] at this; exact this
      | false =>
        have := o.past (by
          have e : s.ph = .front := by unfold Stw.S.ph; rw [f]; exact kf
          unfold Stw.S.q; rw [e, f]; simp [Stw.Pc.passed, n])
        rw [h] at this; cases this

/-- While one collects, a thread in a piece goes nowhere: it would have to find the flag clear, or be waking. -/
theorem stays {a : Stw.Act} (I : Stw.Inv 16 true s) (n : i ≠ j) (hj : (s.th j).pc.moves = true) (c : Stw.Calm s i a) (hp : (s.th i).pc = p) :
    s.flag = some j ∧ (p = .asleep ∨ p.st = 0 ∨ p = .lWait ∨ ∃ b, p = .pWait b) := by
  have hf : s.flag = some j := (I.hold j).1 (by revert hj; cases (s.th j).pc <;> simp [Stw.Pc.moves, Stw.Pc.holds])
  have t : s.taken i := ⟨by rw [hf]; exact nofun, by rw [hf]; exact fun e => n (Option.some.inj e).symm⟩
  have q : (s.th i).pc.quiet true = true := (I.own i).past (by
    unfold Stw.S.q
    have e : s.ph = (s.th j).pc := by unfold Stw.S.ph; rw [hf]
    rw [e, hf]; revert hj; cases (s.th j).pc <;> simp [Stw.Pc.moves, Stw.Pc.passed, Ne.symm n])
  have c := c t
  refine ⟨hf, ?_⟩
  subst hp
  revert q c; cases (s.th i).pc with
  | rCnt b => cases b <;> simp [Stw.Pc.quiet]
  | rFr b => cases b <;> simp [Stw.Pc.quiet]
  | _ => simp [Stw.Pc.quiet, Stw.Pc.st]
theorem Sf.may15 (h : 15 ∈ Sf.may p) : p = .sPub := by revert h; unfold Sf.may; split <;> simp
theorem Sf.Mv.stays {g' : Gh} (h : C.Mv g M p q g') (f : read64 M (C.w 20) ≠ 0) (s : p = .asleep ∨ p.st = 0 ∨ p = .lWait ∨ ∃ b, p = .pWait b) : False := by
  cases h <;> (try cases ‹Bool›) <;> simp [Stw.Pc.st] at s <;> exact f (by assumption)
theorem Pk.Mv.stays {b : Bool} (h : Pk.Mv b p q) (s : p = .asleep ∨ p.st = 0 ∨ p = .lWait ∨ ∃ b, p = .pWait b) : p = .pWait b := by
  cases h <;> simp [Stw.Pc.st] at s ⊢

theorem Sf.MvP.stays {g' : Gh} (h : C.MvP g M p q g') (f : read64 M (C.w 20) ≠ 0) (s : p = .asleep ∨ p.st = 0 ∨ p = .lWait ∨ ∃ b, p = .pWait b) : False := by
  cases h with
  | here h => exact h.stays f s
  | park h e _ => exact f (e (h.stays s))
  | back => simp [Stw.Pc.st] at s

theorem Sf.Mv.ab {g' : Gh} (h : C.Mv g M p q g') (u : p = .front ∨ p = .clear ∨ p = .run) : g'.a = g.a ∧ g'.b = g.b := by
  cases h <;> first | exact ⟨rfl, rfl⟩ | (rcases u with u | u | u <;> cases u)

/-- **A step of any thread in a piece.**  All are where the model has them, which stays as it is or makes a step of that thread.  That this is one that is `Calm` is asked where region 0's frontier is read. -/
theorem All.piece (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (I : Stw.Inv 16 true s) (hi : i < 16) (nf : ¬ (R i).Fin (s.th i).pc (w.m i)) {w' : Ws} (o : w.Own κ L i w') :
    ∃ r, r ≠ .co ∧ (R i).To r ∧ (All L c0 s w' (upt R i r) ∨ ∃ a, Stw.Calm s i a → ∃ s', Stw.next Stw.old 16 s i a = some s' ∧ All L c0 s' w' (upt R i r)) := by
  obtain ⟨y, o, rfl⟩ := o
  have h := A.is i hi
  have nt := A.note i hi
  have sB := A.snapB i hi
  have fl0 : ∀ {j}, s.flag = some j → read64 w.mem (L.ad (.sh 0)) ≠ 0 := fun {j} e => by
    rw [A.flag, e]; exact fun q => absurd ((Tk.fv0 fun _ => I.lt).mpr (by rw [e]; exact q)) (by rw [e]; exact nofun)
  have co : ∀ {a : Stw.Act}, Stw.Calm s i a → (∀ j, j < 16 → R j ≠ .co) ∨ ∃ j, s.flag = some j ∧ ((s.th i).pc = .asleep ∨ (s.th i).pc.st = 0 ∨ (s.th i).pc = .lWait ∨ ∃ b, (s.th i).pc = .pWait b) := fun {a} c => by
    by_cases q : ∀ j, j < 16 → R j ≠ .co
    · exact .inl q
    · obtain ⟨j, q⟩ := Classical.not_forall.mp q
      obtain ⟨hj, q⟩ := Classical.not_imp.mp q
      have q := Classical.not_not.mp q
      have n : i ≠ j := by rintro rfl; rw [q] at nf; exact nf trivial
      have m := A.is j hj; rw [q] at m
      exact .inr ⟨j, stays I n (by rcases m.1 with ⟨k, e⟩ | e <;> rw [e] <;> rfl) c rfl⟩
  cases hr : R i with
  | prog g => rw [hr] at nf; exact absurd trivial nf
  | co => rw [hr] at nf; exact absurd trivial nf
  | sf C g =>
    rw [hr] at h nf nt
    obtain ⟨hu, k, f, h, b15⟩ := h
    obtain rfl := f.me
    rw [← f.code, ← f.base] at o
    have d := Sf.did_own k hκ h nf o.own
    have le : L.Lets C.me (s.th C.me).pc w.mem y.1.1.mem := Sf.lets ok f hi h.fp (fun _ h => .inl h) d.kept
    have h15 : (s.th C.me).pc ≠ .sPub → read64 y.1.1.mem (C.w 15) = read64 w.mem (C.w 15) := fun e => d.kept.rd k (by decide) fun l hl => by
      have := (Sf.may_wr h.fp hl (i := C.me)).1
      exact ⟨this, by rintro rfl; exact e (Sf.may15 hl)⟩
    rcases d.to with ⟨b, eb, a, fl⟩ | ⟨p', g', mv, a, fl⟩
    · refine ⟨.sf C { g with b := b }, nofun, ⟨_, rfl, fun u => ⟨rfl, eb.resolve_right fun q => q.1 u⟩⟩, .inl (A.put ok I le (fun _ _ => rfl) rfl sB (fun _ => by rw [hr]; exact nofun) (fl.trans A.flag) ⟨hu, k, f, a, fun e => ?_⟩ fun g' e => by cases e; exact nt g rfl)⟩
      rw [h15 (e.elim (fun e => by rw [e]; exact nofun) h.one)]; exact b15 e
    · refine ⟨.sf C g', nofun, ⟨_, rfl, fun u => mv.ab (h.two u)⟩, .inr ⟨Sf.act (s.th C.me).pc, fun c => ?_⟩⟩
      have nc := (co c).resolve_right fun ⟨j, e, q⟩ => mv.stays (fl0 e) q
      obtain ⟨s', h1, h2, h3, h4, h5, h6, h7⟩ := Sf.nx (M := w.mem) hi rfl ⟨A.flag, fun _ => I.lt, A.cnt nc, A.cntB, nt g rfl, sB⟩ (fun ⟨e, he⟩ => by
        have u2 : C.u ≠ 2 := fun u => by
          have := h.two u; rw [he] at this; simp at this
        rw [f.rb, ite_eq_right u2]; exact ok.rb _ hi) (fun e he => front_some I he c) mv
      have fl : read64 y.1.1.mem (L.ad (.sh 0)) = Tk.fv s'.flag := by
        rw [h4]; refine fl.trans ?_; split
        · rfl
        · exact A.flag
      have b' : p' = .asleep ∨ C.u = 1 → C.sp.toNat ≤ (read64 y.1.1.mem (C.w 15)).toNat := fun e => by
        by_cases u : C.u = 1
        · rw [h15 (h.one u)]; exact b15 (.inr u)
        · obtain rfl := e.resolve_right u
          generalize (s.th C.me).pc = p0 at mv h15
          generalize e' : Stw.Pc.asleep = p1 at mv
          cases mv <;> first
            | (cases e'; done)
            | (cases ‹Bool› <;> cases e'; done)
            | (rename_i h; rw [h15 nofun, show read64 w.mem (C.w 15) = C.sp from h.1]; exact Nat.le_refl _)
      exact ⟨s', h1, A.put ok I le h3 h5 h7 (fun _ => by rw [hr]; exact nofun) fl (by rw [h2]; exact ⟨hu, k, f, a, b'⟩) fun g e => by cases e; exact h6⟩
  | cm C g =>
    rw [hr] at h nf nt
    obtain ⟨k, f, h⟩ := h
    obtain rfl := f.me
    rw [← f.code, ← f.base] at o
    have d := Sf.did_on k hκ h nf o.own
    have le : L.Lets C.me (s.th C.me).pc w.mem y.1.1.mem := Sf.lets ok f hi (h.fp k) (fun _ h => .inr h) d.kept
    rcases d.to with ⟨b, -, a, fl⟩ | ⟨p', g', mv, a, fl⟩
    · exact ⟨.cm C { g with b := b }, nofun, ⟨_, rfl⟩, .inl (A.put ok I le (fun _ _ => rfl) rfl sB (fun _ => by rw [hr]; exact nofun) (fl.trans A.flag) ⟨k, f, a⟩ fun g' e => by cases e; exact nt g rfl)⟩
    · refine ⟨.cm C g', nofun, ⟨_, rfl⟩, .inr ⟨Sf.act (s.th C.me).pc, fun c => ?_⟩⟩
      have nc := (co c).resolve_right fun ⟨j, e, q⟩ => mv.stays (fl0 e) q
      obtain ⟨s', h1, h2, h3, h4, h5, h6, h7⟩ := Sf.nxP (M := w.mem) hi rfl ⟨A.flag, fun _ => I.lt, A.cnt nc, A.cntB, nt g rfl, sB⟩ (fun _ => by rw [f.rb, ite_eq_right (by rw [k.u]; decide)]; exact ok.rb _ hi) (fun e he => front_some I he c) mv
      exact ⟨s', h1, A.put ok I le h3 h5 h7 (fun _ => by rw [hr]; exact nofun) (by rw [h4, ite_eq_right (h.nc k)]; exact fl.trans A.flag) (by rw [h2]; exact ⟨k, f, a⟩) fun g e => by cases e; exact h6⟩
  | tk C =>
    rw [hr] at h nf
    obtain ⟨k, f, h⟩ := h
    obtain rfl := f.me
    rw [← f.code, ← f.base] at o
    have d := Tk.did_own k hκ h nf o
    have le : L.Lets C.me (s.th C.me).pc w.mem y.1.1.mem := Tk.lets ok f hi d.kept
    refine ⟨.tk C, nofun, rfl, ?_⟩
    rcases d.to with ⟨a, fl⟩ | ⟨p', mv, a, fl⟩
    · exact .inl (A.put ok I le (fun _ _ => rfl) rfl sB (fun _ => by rw [hr]; exact nofun) (fl.trans A.flag) ⟨k, f, a⟩ nofun)
    · refine .inr ⟨.go, fun c => ?_⟩
      obtain ⟨s', h1, h2, h3, h4⟩ := Tk.nx (M := w.mem) hi rfl rfl ⟨A.flag, fun _ => I.lt, fun j hj => by rw [f.w_st hj]; exact (A.is j hj).st hj⟩ mv
      have ⟨hc, hs⟩ : s'.count = s.count ∧ (2 * (c0 + (s'.th C.me).snap) < 2 ^ 64) := by
        obtain ⟨e1, e2 | e2⟩ := next_cnt h1 fun j e => h.nscan ⟨j, e⟩ nf
        · exact ⟨e1, by rw [e2]; exact sB⟩
        · exact ⟨e1, by rw [e2]; exact A.cntB⟩
      have fl : read64 y.1.1.mem (L.ad (.sh 0)) = Tk.fv s'.flag := by
        rw [h4]; refine fl.trans ?_; split
        · rfl
        · exact A.flag
      exact ⟨s', h1, A.put ok I le h3 hc hs (fun _ => by rw [hr]; exact nofun) fl (by rw [h2]; exact ⟨k, f, a⟩) nofun⟩

/-! ## The program, and into a piece and back -/

/-- What a step of the program leaves alone: all words here, and the others' stacks. -/
def Wl.Prg (L : Wl) (i : Nat) (M M' : Nat → UInt8) : Prop := ∀ a, a.ok → a ≠ .sk i → ∀ y, L.has a y → M' y = M y
theorem Wl.Prg.lets (h : L.Prg i M M') : L.Lets i p M M' := fun a ha hw => h a ha fun e => hw (by rw [e]; rfl)
theorem Wl.Prg.rd (ok : L.Ok) (h : L.Prg i M M') (ha : a.ok) (hs : ∀ k, a ≠ .sk k) : read64 M' (L.ad a) = read64 M (L.ad a) :=
  read64_agree fun k hk => h a ha (hs i) _ (by
    have b := Bw.of (ok.ln a ha) hk
    unfold Wl.has; split
    · exact absurd rfl (hs _)
    · exact b)
/-- **The program makes a step**: any, if it leaves alone what `Prg` says.  (It may be in a safe region, or not have begun.) -/
theorem All.prog (ok : L.Ok) (A : All L c0 s w R) (I : Stw.Inv 16 true s) (hi : i < 16) (hr : R i = .prog g) (h : L.Prg i w.mem y.1.1.mem) : All L c0 s (w.put i y) R := by
  have q := A.is i hi
  have nt := A.note i hi
  rw [hr] at q nt
  have e : upt R i (.prog g) = R := by funext k; unfold upt; split <;> simp_all
  have B := A.put (y := y) (r := .prog g) ok I h.lets (fun _ _ => rfl) rfl (A.snapB i hi) (fun _ => by rw [hr]; exact nofun) ((h.rd (a := .sh 0) ok (show 0 < 7 by decide) nofun).trans A.flag)
    ⟨q.1, (h.rd (a := .st i) ok (show i < 16 from hi) nofun).trans q.2.1, fun e => (h.rd (a := .mi i 0) ok (show i < 16 ∧ 0 < 2 from ⟨hi, by decide⟩) nofun).trans (q.2.2 e)⟩ nt
  rw [e] at B; exact B

/-- Thread `i` goes from one thing to the next; its machine and the memory stay. -/
theorem All.hand (A : All L c0 s w R) (hi : i < 16) (p' : Stw.Pc) (hc : R i = .co → r ≠ .co → read64 w.mem (L.ad (.r0 0)) = UInt64.ofNat (2 * (c0 + s.count))) (me : r.Is L i p' (w.m i) (w.v i))
    (nt : ∀ g, r.gh p' = some g → g.n = UInt64.ofNat (2 * (c0 + (s.th i).snap))) : All L c0 (s.put i { s.th i with pc := p' }) w (upt R i r) := by
  have o : ∀ {j}, j ≠ i → (s.put i { s.th i with pc := p' }).th j = s.th j := fun e => ite_eq_right e
  have o' : (s.put i { s.th i with pc := p' }).th i = { s.th i with pc := p' } := ite_eq_left rfl
  have u : ∀ {j}, j ≠ i → upt R i r j = R j := fun e => ite_eq_right e
  have u' : upt R i r i = r := ite_eq_left rfl
  refine ⟨A.flag, fun h => ?_, A.cntB, fun j hj => ?_, fun j hj => ?_, fun j hj g => ?_⟩
  · have hr : r ≠ .co := by have := h i hi; rwa [u'] at this
    by_cases q : R i = .co
    · exact hc q hr
    · exact A.cnt fun j hj => by
        by_cases e : j = i
        · subst e; exact q
        · have := h j hj; rwa [u e] at this
  · by_cases e : j = i
    · subst e; rw [o']; exact A.snapB j hj
    · rw [o e]; exact A.snapB j hj
  · by_cases e : j = i
    · subst e; rw [o', u']; exact me
    · rw [o e, u e]; exact A.is j hj
  · by_cases e : j = i
    · subst e; rw [o', u']; exact nt g
    · rw [o e, u e]; exact A.note j hj g
theorem put_eq (h : (s.th i).pc = p) : s.put i { s.th i with pc := p } = s := by rw [← h]; exact Stw.S.put_self s i

/-- **Into a safe region**: the program calls trap 0x542. -/
theorem All.enter (A : All L c0 s w R) (hi : i < 16) (hr : R i = .prog g) (hp : (s.th i).pc = .run) (k : C.Ok) (f : C.Of L i) (hu : C.u = 0) (x : C.Fix (w.m i).mem) {a b : UInt64} (h : ∀ n, C.Start ⟨n, a, b⟩ 0 3 (w.m i)) :
    ∃ s' g', Stw.next Stw.old 16 s i .sleep = some s' ∧ All L c0 s' w (upt R i (.sf C g')) :=
  ⟨_, ⟨UInt64.ofNat (2 * (c0 + (s.th i).snap)), a, b⟩, by simp only [Stw.next, hp]; exact ite_eq_right (by omega),
    A.hand hi .sSnap (by rw [hr]; exact nofun) ⟨by omega, k, f, Sf.enter k hu x (h _), fun e => e.elim nofun fun e => by omega⟩ fun g e => by cases e; rfl⟩
/-- **It is in**: its SP and its frontier are where the collector finds them, and the program goes on, SAFE. -/
theorem All.slept (A : All L c0 s w R) (hi : i < 16) (hr : R i = .sf C g) (hu : C.u = 0) (h : C.Out (s.th i).pc g (w.m i)) : (s.th i).pc = .asleep ∧ C.sp.toNat ≤ (read64 w.mem (L.ad (.mi i 1))).toNat ∧ All L c0 s w (upt R i (.prog g)) := by
  have q := A.is i hi; rw [hr] at q
  have e : (s.th i).pc = .asleep := by rw [h.at_ (by omega), ite_eq_left hu]
  refine ⟨e, by rw [← q.2.2.1.w_sp]; exact q.2.2.2.2 (.inl e), ?_⟩
  have B := A.hand (r := .prog g) hi .asleep (by rw [hr]; exact nofun) ⟨.inr (.inl rfl), by have := q.st hi; rwa [e] at this, fun _ => by rw [← q.2.2.1.w_nt]; exact (h.regs (by omega)).2.2.2.2.2.2⟩ (fun g' e' => by
    cases e'; exact A.note i hi g (by rw [hr]; rfl))
  rw [put_eq e] at B; exact B
/-- **And out of it**: trap 0x543, with SP where it was or below. -/
theorem All.leave (A : All L c0 s w R) (hi : i < 16) (hr : R i = .prog g) (hp : (s.th i).pc = .asleep) (k : C.Ok) (f : C.Of L i) (hu : C.u = 1) (x : C.Fix (w.m i).mem) {a b : UInt64} (h : C.Start ⟨g.n, a, b⟩ 100 2 (w.m i))
    (hs : C.sp.toNat ≤ (read64 w.mem (L.ad (.mi i 1))).toNat) : ∃ s', Stw.next Stw.old 16 s i .go = some s' ∧ All L c0 s' w (upt R i (.sf C ⟨g.n, a, b⟩)) := by
  have q := A.is i hi; rw [hr] at q
  exact ⟨_, by simp only [Stw.next, hp]; exact ite_eq_right (by omega),
    A.hand hi .l3 (by rw [hr]; exact nofun) ⟨by omega, k, f, Sf.leave k hu x h (by rw [f.w_nt]; exact q.2.2 hp), fun _ => by rw [f.w_sp]; exact hs⟩ fun g' e => by cases e; exact A.note i hi g (by rw [hr, hp]; rfl)⟩
/-- **The program runs again**, after trap 0x543 or when the flag has been given back. -/
theorem All.back (A : All L c0 s w R) (hi : i < 16) (hr : R i = .sf C g) (hu : C.u = 1 ∨ C.u = 2) (h : C.Out (s.th i).pc g (w.m i)) : (s.th i).pc = .run ∧ All L c0 s w (upt R i (.prog g)) := by
  have q := A.is i hi; rw [hr] at q
  have e : (s.th i).pc = .run := by rw [h.at_ (by omega), ite_eq_right (by omega)]
  refine ⟨e, ?_⟩
  have B := A.hand (r := .prog g) hi .run (by rw [hr]; exact nofun) ⟨.inl rfl, by have := q.st hi; rwa [e] at this, nofun⟩ nofun
  rw [put_eq e] at B; exact B
/-- **At the collector's entry**, and when it need not collect: the way to `park` and back. -/
theorem All.come (A : All L c0 s w R) (hi : i < 16) (hr : R i = .prog g) (hp : (s.th i).pc = .run) (k : C.Cok) (f : C.Of L i) {a b : UInt64} (h : ∀ n, C.At .run ⟨n, a, b⟩ (w.m i)) : ∃ g', All L c0 s w (upt R i (.cm C g')) := by
  have B := A.hand (r := .cm C ⟨UInt64.ofNat (2 * (c0 + (s.th i).snap)), a, b⟩) hi .run (by rw [hr]; exact nofun) ⟨k, f, .inl (h _)⟩ fun g' e => by cases e; rfl
  rw [put_eq hp] at B; exact ⟨_, B⟩
theorem All.came (A : All L c0 s w R) (hi : i < 16) (hr : R i = .cm C g) (h : C.End (s.th i).pc g (w.m i)) : (s.th i).pc = .run ∧ All L c0 s w (upt R i (.prog g)) := by
  have q := A.is i hi; rw [hr] at q
  refine ⟨h.1, ?_⟩
  have B := A.hand (r := .prog g) hi .run (by rw [hr]; exact nofun) ⟨.inl rfl, by have := q.st hi; rwa [h.1] at this, nofun⟩ nofun
  rw [put_eq h.1] at B; exact B
/-- **It is to take the flag.** -/
theorem All.take (A : All L c0 s w R) (hi : i < 16) (hr : R i = .prog g) (hp : (s.th i).pc = .run) (k : T.Ok) (f : T.Of L i) (h : T.Start (w.m i)) : ∃ s', Stw.next Stw.old 16 s i .collect = some s' ∧ All L c0 s' w (upt R i (.tk T)) :=
  ⟨_, by simp only [Stw.next, hp]; exact ite_eq_right (by omega), A.hand hi .cas (by rw [hr]; exact nofun) ⟨k, f, Tk.start k h _⟩ nofun⟩
/-- **It has the flag, and no one else runs**: the collection begins. -/
theorem All.begins (A : All L c0 s w R) (I : Stw.Inv 16 true s) (hi : i < 16) (hr : R i = .tk T) (h : (s.th i).pc = .scan 0) : All L c0 s w (upt R i .co) ∧ s.flag = some i ∧ ∀ j, j < 16 → j ≠ i → read64 w.mem (L.ad (.st j)) ≠ 3 := by
  have q := A.is i hi; rw [hr] at q
  have fl : s.flag = some i := (I.hold i).1 (by rw [h]; rfl)
  refine ⟨?_, fl, fun j hj n => ?_⟩
  · have B := A.hand (r := .co) hi (.scan 0) (fun _ e => absurd rfl e) ⟨.inl ⟨0, rfl⟩, by have := q.st hi; rwa [h] at this⟩ nofun
    rw [put_eq h] at B; exact B
  · rw [show read64 w.mem (L.ad (.st j)) = _ from (A.is j hj).st hj]
    have := (I.own j).past (by
      have e : s.ph = .scan 0 := by unfold Stw.S.ph; rw [fl]; exact h
      unfold Stw.S.q; rw [e, fl]; simp [Stw.Pc.passed, Ne.symm n])
    revert this; cases (s.th j).pc with
    | rCnt b => cases b <;> simp [Stw.Pc.quiet, Stw.Pc.st]
    | rFr b => cases b <;> simp [Stw.Pc.quiet, Stw.Pc.st]
    | _ => simp [Stw.Pc.quiet, Stw.Pc.st]
/-- **The collection is done**, region 0's count is one more: its block is to be written and the flag given back. -/
theorem All.give (A : All L c0 s w R) (hi : i < 16) (hr : R i = .co) (hp : (s.th i).pc = .front) (k : C.Ok) (f : C.Of L i) (hu : C.u = 2) {a b : UInt64} (h : ∀ n, C.Start ⟨n, a, b⟩ 310 3 (w.m i)) (ht : read64 w.mem (C.w 16) = C.tb)
    (hc : read64 w.mem (L.ad (.r0 0)) = UInt64.ofNat (2 * (c0 + s.count))) : ∃ n, All L c0 s w (upt R i (.sf C ⟨n, a, b⟩)) := by
  have B := A.hand (r := .sf C ⟨UInt64.ofNat (2 * (c0 + (s.th i).snap)), a, b⟩) hi .front (fun _ _ => hc) ⟨by omega, k, f, Sf.give k hu (h _) ht (by rw [f.rb, ite_eq_left hu]), fun e => e.elim nofun fun e => by omega⟩ fun g e => by cases e; rfl
  rw [put_eq hp] at B; exact ⟨_, B⟩
/-- The model's thread goes through the others' stacks and counts, while its machine is somewhere in the collection. -/
theorem All.scan (A : All L c0 s w R) (hi : i < 16) (hr : R i = .co) (hp : (s.th i).pc = .scan j) (hb : 2 * (c0 + (s.count + 1)) < 2 ^ 64) : ∃ s', Stw.next Stw.old 16 s i .go = some s' ∧ All L c0 s' w R ∧ (s'.th i).pc = (if 16 ≤ j then .front else .scan (j + 1)) ∧
    s'.count = (if 16 ≤ j then s.count + 1 else s.count) ∧ ∀ k, k ≠ i → (s'.th k).pc = (s.th k).pc := by
  have hn : ¬ 16 ≤ i := by omega
  have key : ∀ s' : Stw.S, s'.flag = s.flag → (∀ k, k ≠ i → (s'.th k).pc = (s.th k).pc) → (∀ k, (s'.th k).snap = (s.th k).snap) → ((∃ j, (s'.th i).pc = .scan j) ∨ (s'.th i).pc = .front) → (s'.count = s.count ∨ s'.count = s.count + 1) → All L c0 s' w R :=
    fun s' h1 h2 h3 h4 h5 => ⟨by rw [h1]; exact A.flag, fun h => absurd hr (h i hi), by rcases h5 with h | h <;> rw [h] <;> first | exact hb | exact A.cntB, fun k hk => by rw [h3]; exact A.snapB k hk, fun k hk => by
      by_cases e : k = i
      · subst e; have := A.is k hk; rw [hr] at this ⊢; exact ⟨h4, this.2⟩
      · rw [h2 k e]; exact A.is k hk, fun k hk g => by
      by_cases e : k = i
      · subst e; rw [hr]; exact nofun
      · rw [h2 k e, h3]; exact A.note k hk g⟩
  by_cases h16 : 16 ≤ j
  · refine ⟨{ s.put i { s.th i with pc := .front } with count := s.count + 1 }, by simp only [Stw.next, hp, ite_eq_right hn, ite_eq_left h16], key _ rfl (fun k e => by simp [Stw.S.put, Stw.upd, e]) (fun k => ?_) (.inr ?_) (.inr rfl), ?_, ?_, fun k e => by simp [Stw.S.put, Stw.upd, e]⟩
    · by_cases e : k = i <;> simp [Stw.S.put, Stw.upd, e]
    · simp [Stw.S.put, Stw.upd]
    · rw [ite_eq_left h16]; simp [Stw.S.put, Stw.upd]
    · rw [ite_eq_left h16]
  · have done_ : ∀ s' : Stw.S, Stw.next Stw.old 16 s i .go = some s' → s'.flag = s.flag → s'.count = s.count → (s'.th i).pc = .scan (j + 1) → (∀ k, k ≠ i → (s'.th k).pc = (s.th k).pc) → (∀ k, (s'.th k).snap = (s.th k).snap) →
        ∃ s', Stw.next Stw.old 16 s i .go = some s' ∧ All L c0 s' w R ∧ (s'.th i).pc = (if 16 ≤ j then .front else .scan (j + 1)) ∧ s'.count = (if 16 ≤ j then s.count + 1 else s.count) ∧ ∀ k, k ≠ i → (s'.th k).pc = (s.th k).pc :=
      fun s' e h1 h2 h3 h4 h5 => ⟨s', e, key s' h1 h4 h5 (.inl ⟨_, h3⟩) (.inl h2), by rw [ite_eq_right h16]; exact h3, by rw [ite_eq_right h16]; exact h2, h4⟩
    cases e : Stw.next Stw.old 16 s i .go with
    | none =>
      exfalso; simp only [Stw.next, hp, ite_eq_right hn, ite_eq_right h16] at e
      split at e
      · cases e
      · split at e <;> cases e
    | some s' =>
      rw [e] at done_
      have e0 := e
      simp only [Stw.next, hp, ite_eq_right hn, ite_eq_right h16] at e
      split at e
      · cases e
        refine done_ _ rfl rfl rfl ?_ ?_ ?_
        · simp [Stw.S.put, Stw.upd]
        · intro k n; simp [Stw.S.put, Stw.upd, n]
        · intro k; by_cases n : k = i <;> simp [Stw.S.put, Stw.upd, n]
      · rename_i q
        have ji : ¬ j = i := fun e => q (.inl e)
        split at e <;> cases e
        · refine done_ _ rfl rfl rfl ?_ ?_ ?_
          · simp [Stw.S.put, Stw.upd]
          · intro k n; simp [Stw.S.put, Stw.upd, n]
          · intro k; by_cases n : k = i <;> simp [Stw.S.put, Stw.upd, n]
        · refine done_ _ rfl rfl rfl ?_ ?_ ?_
          · simp [Stw.S.put, Stw.upd, Ne.symm ji]
          · intro k n; by_cases n' : k = j <;> simp [Stw.S.put, Stw.upd, n, n', Stw.Th.seen]
          · intro k
            by_cases n : k = i
            · subst n; simp [Stw.S.put, Stw.upd, Ne.symm ji]
            · by_cases n' : k = j <;> simp [Stw.S.put, Stw.upd, n, n', Stw.Th.seen]
/-- And the program of the first thread allocates: region 0's frontier in memory is then out of date. -/
theorem All.alloc (A : All L c0 s w R) (hi : i < 16) (hp : (s.th i).pc = .run) : ∃ s', Stw.next Stw.old 16 s i .alloc = some s' ∧ All L c0 s' w R :=
  ⟨{ s with front := if i = 0 then none else s.front }, by simp only [Stw.next, hp]; exact ite_eq_right (by omega), A.flag, A.cnt, A.cntB, A.snapB, A.is, A.note⟩

/-! ## So for a whole run -/

/-- The model came here by steps that are `Calm`, and all threads are where it has them. -/
structure Sit (L : Wl) (c0 : Nat) (s : Stw.S) (w : Ws) (R : Nat → Rl) : Prop where
  reach : Stw.Reach Stw.old 16 true s
  all : All L c0 s w R
theorem Sit.inv (h : Sit L c0 s w R) : Stw.Inv 16 true s := h.reach.inv (.inl rfl)
/-- **Nothing is wrong then**: no thread runs with an address that is out of date or while the objects move, and none faults. -/
theorem Sit.good (h : Sit L c0 s w R) : s.Good := Stw.calm_good h.reach
/-- **From such a state any step of any thread that is in a piece leads to such a state**, or it is a step that is not `Calm`: the thread wakes, or joins, while another has the flag. -/
theorem Sit.piece (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (h : Sit L c0 s w R) (hi : i < 16) (nf : ¬ (R i).Fin (s.th i).pc (w.m i)) {w' : Ws} (o : w.Own κ L i w') : (∃ s' R', Sit L c0 s' w' R') ∨ ∃ a, ¬ Stw.Calm s i a := by
  obtain ⟨r, -, -, B | ⟨a, B⟩⟩ := h.all.piece ok hκ h.inv hi nf o
  · exact .inl ⟨s, _, h.reach, B⟩
  · by_cases c : Stw.Calm s i a
    · obtain ⟨s', e, B⟩ := B c
      exact .inl ⟨s', _, h.reach.step i a (fun _ => c) e, B⟩
    · exact .inr ⟨a, c⟩
end

/-! ## What is asked can be had -/

namespace Wl
def locs : List Lc := (List.range 3).map .fix ++ (List.range 7).map .sh ++ (List.range 2).map .r0 ++ (List.range 16).flatMap fun i => [.fi i 0, .fi i 1, .fi i 2, .fr i, .st i, .mi i 0, .mi i 1, .sk i]
/-- From where to where. -/
def iv (L : Wl) : Lc → Nat × Nat | .sk i => (L.lo i, L.hi i) | a => ((L.ad a).toNat, (L.ad a).toNat + 8)
theorem mem_locs : ∀ a : Lc, a.ok → a ∈ locs
  | .fix k, h => (by decide : ∀ k, k < 3 → Lc.fix k ∈ locs) k h
  | .fi i k, h => (by decide : ∀ i, i < 16 → ∀ k, k < 3 → Lc.fi i k ∈ locs) i h.1 k h.2
  | .sh k, h => (by decide : ∀ k, k < 7 → Lc.sh k ∈ locs) k h
  | .r0 k, h => (by decide : ∀ k, k < 2 → Lc.r0 k ∈ locs) k h
  | .fr i, h => (by decide : ∀ i, i < 16 → Lc.fr i ∈ locs) i h
  | .st i, h => (by decide : ∀ i, i < 16 → Lc.st i ∈ locs) i h
  | .mi i k, h => (by decide : ∀ i, i < 16 → ∀ k, k < 2 → Lc.mi i k ∈ locs) i h.1 k h.2
  | .sk i, h => (by decide : ∀ i, i < 16 → Lc.sk i ∈ locs) i h
theorem has_iv {L : Wl} {a : Lc} {y : Nat} (h : L.has a y) : (L.iv a).1 ≤ y ∧ y < (L.iv a).2 := by cases a <;> exact h
/-- Whether all is apart. -/
def chk (L : Wl) : Bool := (locs.all fun a => locs.all fun b => decide (a = b) || decide ((L.iv a).2 ≤ (L.iv b).1) || decide ((L.iv b).2 ≤ (L.iv a).1)) && locs.all fun a => decide ((L.ad a).toNat + 8 ≤ 2 ^ 64)
theorem ok_of {L : Wl} (h : L.chk = true) (rb : ∀ i, i < 16 → (i = 0 ↔ L.rb i = 0x10000040)) : L.Ok where
  sep a b ha hb y h1 h2 := by
    have q := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 a (mem_locs a ha)) b (mem_locs b hb)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at q
    have := has_iv h1; have := has_iv h2
    rcases q with (q | q) | q
    · exact q
    · omega
    · omega
  ln a ha := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 a (mem_locs a ha))
  rb := rb
end Wl

namespace Ex16
/-- Sixteen threads: windows 1 MB apart, stacks of 32 KB. -/
def L : Wl := ⟨[], 0x100000, 0x50000000, fun i => UInt64.ofNat (0x100000 * i), fun i => if i = 0 then 0x10000040 else UInt64.ofNat (0x60000000 + 0x1000 * i), fun i => UInt64.ofNat (0x30000000 + 0x1000 * i), fun i => 0x70000000 + 0x10000 * i, fun i => 0x70008000 + 0x10000 * i⟩
theorem ok : L.Ok := Wl.ok_of (by decide +kernel) (by decide)
/-- Two threads run, and the count is 3. -/
def w : Ws := ⟨write64 (write64 (write64 (fun _ => 0) (L.ad (.st 0)) 3) (L.ad (.st 1)) 3) (L.ad (.r0 0)) 6, fun _ => ⟨0, fun _ => 0, 0, false, false, false, false, fun _ => 0, 0, fun _ => ⟨0, 0⟩⟩, fun _ => 0, fun _ => []⟩
/-- **They are where the model begins.** -/
theorem all : All L 3 (Stw.init 2) w fun _ => .prog ⟨0, 0, 0⟩ where
  flag := by decide +kernel
  cnt _ := by decide +kernel
  cntB := by decide
  snapB := by decide
  is i hi := ⟨by unfold Stw.init; dsimp only; split <;> first | exact .inl rfl | exact .inr (.inr rfl), (by decide +kernel : ∀ i, i < 16 → read64 w.mem (L.ad (.st i)) = UInt64.ofNat ((Stw.init 2).th i).pc.st) i hi, fun e => by
    revert e; unfold Stw.init; dsimp only; split <;> exact nofun⟩
  note i hi g := by unfold Rl.gh Stw.init; dsimp only; split <;> exact nofun
end Ex16
end A64proof.Gcr
