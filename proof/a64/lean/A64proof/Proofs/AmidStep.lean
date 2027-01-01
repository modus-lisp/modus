import A64proof.Proofs.MidRun
import A64proof.Proofs.Together

/-!
# A collection among the other threads, step by step

While one thread collects, the others stay at a few places of the handshake: asleep in a safe region, waiting for the flag, or not begun (`stays`).  What they read there (`Rl.nd`) and write there (`Rl.md`) are few words.

* `AtRest`: what a thread reads where it is, is in `D` or in `E`; what it writes is in `D`.
* `Amid`: thread `i` is somewhere in a block (`Under`) that touches nothing of `D` and leaves `E` as it is; and every other one fits.
* `Amid.own`: **the collector makes a step.**  All others are where the model has them, or the block is at its end.
* `Amid.piece`, `Amid.prog`: **another thread makes one**, in a piece or in the program.  The block is as far as it was.
* `Amid.hand`: one goes from one thing to the next.
* `Amid.ends`: **the collection ends**, after as many steps of its own as it has to go, whatever the others do.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- The bytes that thread `i` needs as they are, where it is. -/
def Rl.nd (L : Wl) (i : Nat) (p : Stw.Pc) : Rl → Nat → Prop
  | .prog _, y => Bw (L.ad (.st i)) y ∨ Bw (L.ad (.mi i 0)) y
  | .sf C _, y => ∃ k, (k < Sf.own p ∨ k = 25) ∧ Bw (C.w k) y
  | .cm C _, y => ∃ k ∈ Sf.ownP p, Bw (C.w k) y
  | .tk C, y => ∃ k ∈ C.own p, Bw (C.w k) y
  | .co, y => Bw (L.ad (.st i)) y
/-- The bytes that it may write there as long as it stays there, in a piece. -/
def Rl.md (p : Stw.Pc) : Rl → Nat → Prop
  | .sf C _, y => ∃ k ∈ Sf.may p, k ≠ 25 ∧ Bw (C.w k) y
  | .cm C _, y => ∃ k ∈ Sf.mayP p, k ≠ 25 ∧ Bw (C.w k) y
  | .tk C, y => ∃ k ∈ C.may p, k ≠ 24 + C.me ∧ Bw (C.w k) y
  | _, _ => False

section
variable {L : Wl} {i j c0 b : Nat} {C : Sf} {T : Tk} {p q : Stw.Pc} {s s' : Stw.S} {g : Gh} {m : A64proof.A} {M' : Nat → UInt8} {v : UInt64} {w w' : Ws} {R : Nat → Rl} {r : Rl} {κ : Nat → Ans} {y : (A64proof.A × List KEv) × UInt64}
  {D E : Nat → Prop} {Q : A64proof.A → List KEv → Prop}

/-- **It is where it was, if what it needs is as it was.** -/
theorem Rl.Is.keep (ok : L.Ok) (hi : i < 16) (h : r.Is L i p m v) (K : ∀ y, r.nd L i p y → M' y = m.mem y) : r.Is L i p { m with mem := M' } v := by
  have rd : ∀ {a : UInt64}, a.toNat + 8 ≤ 2 ^ 64 → (∀ y, Bw a y → r.nd L i p y) → read64 M' a = read64 m.mem a := fun l h => rd_bytes l fun y hy => K y (h y hy)
  have ls := ok.ln (.st i) (show i < 16 from hi)
  cases r with
  | prog g =>
    exact ⟨h.1, (rd ls fun _ h => .inl h).trans h.2.1, fun e => (rd (ok.ln (.mi i 0) (show i < 16 ∧ 0 < 2 from ⟨hi, by decide⟩)) fun _ h => .inr h).trans (h.2.2 e)⟩
  | sf C g =>
    obtain ⟨hu, k, o, h, b⟩ := h
    have o16 : 16 ≤ Sf.own p := by unfold Sf.own; split <;> decide
    have sp : read64 M' (C.w 15) = read64 m.mem (C.w 15) := rd (k.ln 15 (by decide)) fun y hy => ⟨15, .inl (by omega), hy⟩
    exact ⟨hu, k, o, h.oth k fun k hk y hy => K y ⟨k, hk, hy⟩, fun e => by show _ ≤ (read64 M' (C.w 15)).toNat; rw [sp]; exact b e⟩
  | cm C g => exact ⟨h.1, h.2.1, h.2.2.oth h.1 fun k hk y hy => K y ⟨k, hk, hy⟩⟩
  | tk C => exact ⟨h.1, h.2.1, h.2.2.oth h.1 fun k hk y hy => K y ⟨k, hk, hy⟩⟩
  | co => exact ⟨h.1, (rd ls fun _ h => h).trans h.2⟩

theorem Tk.Mv.stays (h : T.Mv M' p q) (f : read64 M' (T.w 15) ≠ 0) (s : p = .asleep ∨ p.st = 0 ∨ p = .lWait ∨ ∃ b, p = .pWait b) : False := by
  cases h with
  | park h e _ =>
    have e' := h.stays s
    subst e'; exact f (e rfl)
  | _ => simp [Stw.Pc.st] at s

/-- The word with its own state is as it was, if it is in the same state. -/
theorem kept_st {C : Nat → UInt64} {l : List Nat} {n : Nat} {M : Nat → UInt8} (h : ∀ y, (∀ k ∈ l, ¬ Bw (C k) y) → M' y = M y) (ln : (C n).toNat + 8 ≤ 2 ^ 64) (e : read64 M' (C n) = read64 M (C n)) {y : Nat}
    (hy : ¬ ∃ k ∈ l, k ≠ n ∧ Bw (C k) y) : M' y = M y := by
  by_cases b : Bw (C n) y
  · exact word_eq ln e b
  · exact h y fun k hk hb => hy ⟨k, hk, fun e => b (e ▸ hb), hb⟩

/-- **While thread `j` collects a thread in a piece stays where it is.**  What it writes is in `md`.  Or its step is one that is not `Calm`: it wakes. -/
theorem All.still (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (I : Stw.Inv 16 true s) (hi : i < 16) (n : i ≠ j) (hj : (s.th j).pc.moves = true) (nf : ¬ (R i).Fin (s.th i).pc (w.m i)) (o : w.Own κ L i w') :
    (∃ r, (R i).To r ∧ (R i).nd L i (s.th i).pc = r.nd L i (s.th i).pc ∧ (R i).md (s.th i).pc = r.md (s.th i).pc ∧ All L c0 s w' (upt R i r) ∧ (∀ k, k ≠ i → w'.m k = { w.m k with mem := w'.mem } ∧ w'.lg k = w.lg k) ∧
      ∀ y, ¬ (R i).md (s.th i).pc y → w'.mem y = w.mem y) ∨ ∃ a, ¬ Stw.Calm s i a := by
  obtain ⟨y, o, rfl⟩ := o
  have h := A.is i hi
  have nt := A.note i hi
  have sB := A.snapB i hi
  have hf : s.flag = some j := (I.hold j).1 (by revert hj; cases (s.th j).pc <;> simp [Stw.Pc.moves, Stw.Pc.holds])
  have fl0 : read64 w.mem (L.ad (.sh 0)) ≠ 0 := by
    rw [A.flag, hf]; exact fun q => absurd ((Tk.fv0 fun _ => I.lt).mpr (by rw [hf]; exact q)) (by rw [hf]; exact nofun)
  have ot : ∀ k, k ≠ i → (w.put i y).m k = { w.m k with mem := (w.put i y).mem } ∧ (w.put i y).lg k = w.lg k := fun k e =>
    ⟨by show ({ upt w.th i y.1.1 k with mem := y.1.1.mem } : A64proof.A) = _; rw [show upt w.th i y.1.1 k = w.th k from ite_eq_right e]; rfl, ite_eq_right e⟩
  have out : ∀ {a : Stw.Act} {P : Prop}, (Stw.Calm s i a → False) → P ∨ ∃ a, ¬ Stw.Calm s i a := fun h => .inr ⟨_, h⟩
  have st' : ∀ {r : Rl}, r.Is L i (s.th i).pc y.1.1 y.2 → read64 y.1.1.mem (L.ad (.st i)) = read64 w.mem (L.ad (.st i)) := fun h' => (h'.st hi).trans (h.st hi).symm
  cases hr : R i with
  | prog g => rw [hr] at nf; exact absurd trivial nf
  | co => rw [hr] at nf; exact absurd trivial nf
  | sf C g =>
    rw [hr] at h nf nt
    obtain ⟨hu, k, f, h, b15⟩ := id h
    obtain rfl := f.me
    rw [← f.code, ← f.base] at o
    have d := Sf.did_own k hκ h nf o.own
    have le : L.Lets C.me (s.th C.me).pc w.mem y.1.1.mem := Sf.lets ok f hi h.fp (fun _ h => .inl h) d.kept
    have h15 : (s.th C.me).pc ≠ .sPub → read64 y.1.1.mem (C.w 15) = read64 w.mem (C.w 15) := fun e => d.kept.rd k (by decide) fun l hl => by
      have := (Sf.may_wr h.fp hl (i := C.me)).1
      exact ⟨this, by rintro rfl; exact e (Sf.may15 hl)⟩
    rcases d.to with ⟨b, eb, a, fl⟩ | ⟨p', g', mv, a, fl⟩
    · have me : (Rl.sf C { g with b := b }).Is L C.me (s.th C.me).pc y.1.1 y.2 := ⟨hu, k, f, a, fun e => by rw [h15 (e.elim (fun e => by rw [e]; exact nofun) h.one)]; exact b15 e⟩
      exact .inl ⟨.sf C { g with b := b }, ⟨_, rfl, fun u => ⟨rfl, eb.resolve_right fun q => q.1 u⟩⟩, rfl, rfl, A.put ok I le (fun _ _ => rfl) rfl sB (fun _ => by rw [hr]; exact nofun) (fl.trans A.flag) me fun g' e => by cases e; exact nt g rfl, ot,
        fun z hz => kept_st (n := 25) d.kept (k.ln 25 (by decide)) (by rw [f.w_st]; exact st' me) hz⟩
    · exact out (a := Sf.act (s.th C.me).pc) fun c => mv.stays (fl0) (stays I n hj c rfl).2
  | cm C g =>
    rw [hr] at h nf nt
    obtain ⟨k, f, h⟩ := id h
    obtain rfl := f.me
    rw [← f.code, ← f.base] at o
    have d := Sf.did_on k hκ h nf o.own
    have le : L.Lets C.me (s.th C.me).pc w.mem y.1.1.mem := Sf.lets ok f hi (h.fp k) (fun _ h => .inr h) d.kept
    rcases d.to with ⟨b, -, a, fl⟩ | ⟨p', g', mv, a, fl⟩
    · have me : (Rl.cm C { g with b := b }).Is L C.me (s.th C.me).pc y.1.1 y.2 := ⟨k, f, a⟩
      exact .inl ⟨.cm C { g with b := b }, ⟨_, rfl⟩, rfl, rfl, A.put ok I le (fun _ _ => rfl) rfl sB (fun _ => by rw [hr]; exact nofun) (fl.trans A.flag) me fun g' e => by cases e; exact nt g rfl, ot,
        fun z hz => kept_st (n := 25) d.kept (k.ok.ln 25 (by decide)) (by rw [f.w_st]; exact st' me) hz⟩
    · exact out (a := Sf.act (s.th C.me).pc) fun c => mv.stays (fl0) (stays I n hj c rfl).2
  | tk C =>
    rw [hr] at h nf
    obtain ⟨k, f, h⟩ := id h
    obtain rfl := f.me
    rw [← f.code, ← f.base] at o
    have d := Tk.did_own k hκ h nf o
    have le : L.Lets C.me (s.th C.me).pc w.mem y.1.1.mem := Tk.lets ok f hi d.kept
    rcases d.to with ⟨a, fl⟩ | ⟨p', mv, a, fl⟩
    · have me : (Rl.tk C).Is L C.me (s.th C.me).pc y.1.1 y.2 := ⟨k, f, a⟩
      exact .inl ⟨.tk C, rfl, rfl, rfl, A.put ok I le (fun _ _ => rfl) rfl sB (fun _ => by rw [hr]; exact nofun) (fl.trans A.flag) me nofun, ot,
        fun z hz => kept_st (n := 24 + C.me) d.kept (k.ln _ (by have := k.me; omega)) (by rw [f.w_st hi]; exact st' me) hz⟩
    · exact out (a := .go) fun c => mv.stays (fl0) (stays I n hj c rfl).2

/-- A thread that does not collect: what it needs is `D`'s or `E`'s, what it writes is `D`'s. -/
structure AtRest (L : Wl) (D E : Nat → Prop) (j : Nat) (r : Rl) (p : Stw.Pc) : Prop where
  nd : ∀ y, r.nd L j p y → D y ∨ E y
  md : ∀ y, r.md p y → D y

/-- **Thread `i` collects, and has `b` steps to go; the others are at their places.** -/
structure Amid (L : Wl) (c0 : Nat) (κ : Nat → Ans) (D E : Nat → Prop) (Q : A64proof.A → List KEv → Prop) (b i : Nat) (s : Stw.S) (w : Ws) (R : Nat → Rl) : Prop where
  all : All L c0 s w R
  hi : i < 16
  co : R i = .co
  mid : Under D E κ L.code L.base Q b (w.m i, w.lg i)
  /-- the flag and its own state are not others' to write -/
  fl : ∀ y, Bw (L.ad (.sh 0)) y → E y
  st : ∀ y, Bw (L.ad (.st i)) y → E y
  rest : ∀ j, j < 16 → j ≠ i → AtRest L D E j (R j) (s.th j).pc

theorem Amid.moves (A : Amid L c0 κ D E Q b i s w R) : (s.th i).pc.moves = true := by
  have := A.all.is i A.hi; rw [A.co] at this
  rcases this.1 with ⟨k, e⟩ | e <;> rw [e] <;> rfl

/-- **The collector makes a step.** -/
theorem Amid.own (ok : L.Ok) (A : Amid L c0 κ D E Q b i s w R) (o : w.Own κ L i w') : Done D Q (w.m i, w.lg i) ∨ ∃ n, b = n + 1 ∧ Amid L c0 κ D E Q n i s w' R := by
  obtain ⟨y, o, rfl⟩ := o
  have hE : ∃ y, E y := ⟨(L.ad (.sh 0)).toNat, A.fl _ (by unfold Bw; omega)⟩
  refine (A.mid.own hE o).imp_right fun ⟨⟨n, e, h1⟩, _, h3⟩ => ⟨n, e, ?_⟩
  have mm : (w.put i y).mem = y.1.1.mem := rfl
  have me : (w.put i y).m i = y.1.1 ∧ (w.put i y).lg i = y.1.2 := ⟨by show ({ upt w.th i y.1.1 i with mem := y.1.1.mem } : A64proof.A) = _; rw [show upt w.th i y.1.1 i = y.1.1 from ite_eq_left rfl], ite_eq_left rfl⟩
  refine ⟨⟨(rd_bytes (ok.ln (.sh 0) (show 0 < 7 by decide)) fun z hz => h3 z (.inr (A.fl z hz))).trans A.all.flag, fun h => absurd A.co (h i A.hi), A.all.cntB, A.all.snapB, fun j hj => ?_, A.all.note⟩, A.hi, A.co, by rw [me.1, me.2]; exact h1, A.fl, A.st, A.rest⟩
  by_cases e : j = i
  · subst e
    have q := A.all.is j hj; rw [A.co] at q
    rw [A.co, me.1]
    exact ⟨q.1, (rd_bytes (ok.ln (.st j) hj) fun z hz => h3 z (.inr (A.st z hz))).trans q.2⟩
  · have e2 : (w.put i y).m j = { w.m j with mem := y.1.1.mem } := by show ({ upt w.th i y.1.1 j with mem := y.1.1.mem } : A64proof.A) = _; rw [show upt w.th i y.1.1 j = w.th j from ite_eq_right e]; rfl
    have e3 : (w.put i y).v j = w.v j := ite_eq_right e
    rw [e2, e3]
    exact (A.all.is j hj).keep ok hj fun z hz => h3 z ((A.rest j hj e).nd z hz)

/-- **Another thread in a piece makes one.** -/
theorem Amid.piece (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (A : Amid L c0 κ D E Q b i s w R) (I : Stw.Inv 16 true s) (hj : j < 16) (n : j ≠ i) (nf : ¬ (R j).Fin (s.th j).pc (w.m j)) (o : w.Own κ L j w') :
    (∃ r, (R j).To r ∧ Amid L c0 κ D E Q b i s w' (upt R j r)) ∨ ∃ a, ¬ Stw.Calm s j a := by
  refine (A.all.still ok hκ I hj n A.moves nf o).imp_left fun ⟨r, e0, e1, e2, B, e3, e4⟩ => ⟨r, e0, B, A.hi, (ite_eq_right (Ne.symm n)).trans A.co, ?_, A.fl, A.st, fun k hk nk => ?_⟩
  · rw [(e3 i (Ne.symm n)).1, (e3 i (Ne.symm n)).2]
    exact A.mid.oth (x := (w.m i, w.lg i)) fun y hy => e4 y fun q => hy ((A.rest j hj n).md y q)
  · by_cases e : k = j
    · subst e; rw [show upt R k r k = r from ite_eq_left rfl]
      exact ⟨fun y hy => (A.rest k hk nk).nd y (by rw [e1]; exact hy), fun y hy => (A.rest k hk nk).md y (by rw [e2]; exact hy)⟩
    · rw [show upt R j r k = R k from ite_eq_right e]; exact A.rest k hk nk

/-- **Another thread's program makes one**, asleep in a safe region: whatever it writes, if that is in `D` and none of the handshake's. -/
theorem Amid.prog (ok : L.Ok) (A : Amid L c0 κ D E Q b i s w R) (I : Stw.Inv 16 true s) (hj : j < 16) (n : j ≠ i) (hr : R j = .prog g) (h : L.Prg j w.mem y.1.1.mem) (hD : ∀ z, ¬ D z → y.1.1.mem z = w.mem z) :
    Amid L c0 κ D E Q b i s (w.put j y) R := by
  refine ⟨A.all.prog ok I hj hr h, A.hi, A.co, ?_, A.fl, A.st, A.rest⟩
  have e1 : (w.put j y).m i = { w.m i with mem := y.1.1.mem } := by show ({ upt w.th j y.1.1 i with mem := y.1.1.mem } : A64proof.A) = _; rw [show upt w.th j y.1.1 i = w.th i from ite_eq_right (Ne.symm n)]; rfl
  have e2 : (w.put j y).lg i = w.lg i := ite_eq_right (Ne.symm n)
  rw [e1, e2]; exact A.mid.oth (x := (w.m i, w.lg i)) hD

/-- What a thread is at changes, or the model's state does; memory and the machines stay. -/
theorem Amid.hand (A : Amid L c0 κ D E Q b i s w R) (n : j ≠ i) (B : All L c0 s' w (upt R j r)) (hp : ∀ k, k ≠ j → (s'.th k).pc = (s.th k).pc) (f : AtRest L D E j r (s'.th j).pc) : Amid L c0 κ D E Q b i s' w (upt R j r) :=
  ⟨B, A.hi, (ite_eq_right (Ne.symm n)).trans A.co, A.mid, A.fl, A.st, fun k hk nk => by
    by_cases e : k = j
    · subst e; rw [show upt R k r k = r from ite_eq_left rfl]; exact f
    · rw [show upt R j r k = R k from ite_eq_right e, hp k e]; exact A.rest k hk nk⟩

/-- `n` steps of thread `i`'s, and between them whatever others do that leaves it `Amid` (`piece`, `prog` and `hand` say what does). -/
inductive Amid.Run (L : Wl) (c0 : Nat) (κ : Nat → Ans) (D E : Nat → Prop) (Q : A64proof.A → List KEv → Prop) (i : Nat) : Nat → Stw.S → Ws → (Nat → Rl) → Stw.S → Ws → (Nat → Rl) → Prop
  | refl {s : Stw.S} {w : Ws} {R : Nat → Rl} : Run L c0 κ D E Q i 0 s w R s w R
  | own {n : Nat} {s s' : Stw.S} {w w1 w' : Ws} {R R' : Nat → Rl} : w.Own κ L i w1 → Run L c0 κ D E Q i n s w1 R s' w' R' → Run L c0 κ D E Q i (n + 1) s w R s' w' R'
  | oth {n : Nat} {s s1 s' : Stw.S} {w w1 w' : Ws} {R R1 R' : Nat → Rl} : (∀ b, Amid L c0 κ D E Q b i s w R → Amid L c0 κ D E Q b i s1 w1 R1) → Run L c0 κ D E Q i n s1 w1 R1 s' w' R' → Run L c0 κ D E Q i n s w R s' w' R'
/-- **Whatever the others do, the collection ends**: `b` steps of its own from here at the latest, it is where `Q` holds, but for what they have written. -/
theorem Amid.ends (ok : L.Ok) {n : Nat} {R' : Nat → Rl} (r : Amid.Run L c0 κ D E Q i n s w R s' w' R') : ∀ {b : Nat}, Amid L c0 κ D E Q b i s w R →
    (∃ m s1 w1 R1 c, m ≤ n ∧ m ≤ b ∧ Amid.Run L c0 κ D E Q i m s w R s1 w1 R1 ∧ Amid L c0 κ D E Q c i s1 w1 R1 ∧ Done D Q (w1.m i, w1.lg i)) ∨ ∃ c, b = c + n ∧ Amid L c0 κ D E Q c i s' w' R' := by
  induction r with
  | refl => exact fun A => .inr ⟨_, rfl, A⟩
  | own o _ ih =>
    intro b A
    rcases A.own ok o with d | ⟨c, rfl, B⟩
    · exact .inl ⟨0, _, _, _, b, Nat.zero_le _, Nat.zero_le _, .refl, A, d⟩
    · rcases ih B with ⟨m, s1, w1, R1, c', h1, h2, r, C, d⟩ | ⟨c', rfl, C⟩
      · exact .inl ⟨m + 1, s1, w1, R1, c', by omega, by omega, .own o r, C, d⟩
      · exact .inr ⟨c', by omega, C⟩
  | oth f _ ih =>
    intro b A
    rcases ih (f b A) with ⟨m, s1, w1, R1, c', h1, h2, r, C, d⟩ | h
    · exact .inl ⟨m, s1, w1, R1, c', h1, h2, .oth f r, C, d⟩
    · exact .inr h
end
end A64proof.Gcr
