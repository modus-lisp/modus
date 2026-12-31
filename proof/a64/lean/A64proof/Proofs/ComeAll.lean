import A64proof.Proofs.SafsAll

/-!
# From the collector's entry into `park` and back

A thread comes to the collector's entry because its limit is 0 or its space is full.  If another thread has the flag, it notes region 0's count, waits in `park`, and looks at region 0's block when it is out.  Those are 68 words of the entry (`cmW`, the fourth piece of `Safs.lean`) and `park`'s 120.
`Sf.On p g m`: the thread is where the model's is at `p`, in the 68 words (`Sf.At`) or in `park` (`Sf.In`).
* `Sf.come` (`Proofs/SafsAll.lean`): at word 1306 it is at `run`.
* `Sf.did_on`, `Sf.On.oth`, `Sf.On.goes`, `Sf.next_on`: as `did_own`, `At.oth`, `At.goes` and `next_ok` there, for all of it.
-/
namespace A64proof
open Mvmproof
namespace Gcr
attribute [local instance] anyLoc
namespace Sf
section
variable {C : Sf} {g g' : Gh} {c c' j : Nat} {p p' : Stw.Pc} {R R0 : Nat → UInt64} {M M' : Nat → UInt8} {m m1 : A64proof.A} {l : List KEv} {κ : Nat → Ans} {y : A64proof.A × List KEv} {ls : List Nat}

/-! ## `park`'s words are among these -/

def pk (C : Sf) (R0 : Nat → UInt64) : Pk := ⟨C.code, C.base, C.P + 2000, C.z, C.da, C.rb, C.cb, C.cpu, R0⟩
/-- How `park` is called: SP, the record, the way back, and what stays; x13 has x24 as it was. -/
def Call (C : Sf) (g : Gh) (R0 : Nat → UInt64) : Prop := R0 31 = C.sp ∧ R0 14 = C.rc ∧ R0 30 = UInt64.ofNat (C.P + 4 * 675) ∧ C.Kr R0 ∧ (R0 24 = g.a ∧ R0 25 = g.b) ∧ R0 13 = C.K0 13
def gw : Nat → Nat | 0 => 2 | 1 => 3 | 2 => 25 | 3 => 15 | 4 => 8 | 5 => 4 | 6 => 5 | 7 => 6 | 8 => 7 | 9 => 17 | 10 => 12 | 11 => 9 | 12 => 10 | 13 => 11 | 14 => 20 | 15 => 21 | 16 => 22 | 17 => 23 | _ => 24
theorem gw_lt (i : Nat) : gw i < 26 := by unfold gw; split <;> decide
theorem gw_inj : ∀ i, i < 19 → ∀ j, j < 19 → i ≠ j → gw i ≠ gw j := by decide +kernel
theorem pw (h : C.Call g R0) {i : Nat} (hi : i < 19) : (C.pk R0).w i = C.w (gw i) := by
  obtain ⟨h1, h2, -⟩ := h
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact congrArg (· + (18446744073709551568 : UInt64)) h1
  · exact congrArg (· + (18446744073709551576 : UInt64)) h1
  · exact congrArg (· + (104 : UInt64)) h2
  · exact congrArg (· + (112 : UInt64)) h2
  · rfl
  · exact congrArg (· + (18446744073709551584 : UInt64)) h1
  · exact congrArg (· + (18446744073709551592 : UInt64)) h1
  · exact congrArg (· + (18446744073709551600 : UInt64)) h1
  · exact congrArg (· + (18446744073709551608 : UInt64)) h1
  · rfl
  · rfl
  · exact (show (C.pk R0).w 11 = 0x1000FFE8 + C.z.1 from rfl).trans (show 0x1000FFE8 + C.z.1 = C.w 9 from rfl)
  · exact (show (C.pk R0).w 12 = C.cb + 16 from rfl).trans (show C.cb + 16 = C.w 10 from rfl)
  · exact (show (C.pk R0).w 13 = 0x10000F08 + C.cpu <<< (2 : Nat).toUInt64 from rfl).trans (show 0x10000F08 + C.cpu <<< (2 : Nat).toUInt64 = C.w 11 from rfl)
  all_goals rfl

/-- What is asked of the code: the 68 words, and `park`'s. -/
structure Cok (C : Sf) : Prop where
  ok : C.Ok
  u : C.u = 3
  park : Lies C.code C.base (C.P + 2000) parkT
  svc : ∀ j ∈ [54, 85], fetch C.code C.base (C.P + 2000 + 4 * j) = some wSvc
theorem Cok.pk (k : C.Cok) (h : C.Call g R0) : (C.pk R0).Ok ∧ (C.pk R0).Svc :=
  ⟨⟨k.park, fun i hi => by rw [pw h hi]; exact k.ok.ln _ (gw_lt i), fun i hi j hj hn => by rw [pw h hi, pw h hj]; exact k.ok.ap _ (gw_lt i) _ (gw_lt j) (gw_inj i hi j hj hn), k.ok.rb0⟩, k.svc⟩

/-! ## Where the thread is -/

/-- In `park`, called from here. -/
def In (C : Sf) (p : Stw.Pc) (g : Gh) (m : A64proof.A) : Prop := ∃ R0, C.Call g R0 ∧ (C.pk R0).At false p m ∧ C.Fix m.mem ∧ read64 m.mem (C.w 14) = g.n
/-- **The thread is at the model's place `p`.** -/
def On (C : Sf) (p : Stw.Pc) (g : Gh) (m : A64proof.A) : Prop := C.At p g m ∨ C.In p g m
/-- The ends: at word 1374, or at word 1402 with region 0's new frontier and limit. -/
def End (C : Sf) (p : Stw.Pc) (g : Gh) (m : A64proof.A) : Prop := p = .run ∧ (C.F g 716 m ∨ C.F g 744 m)

/-- The words that others leave alone while it is there. -/
def ownP : Stw.Pc → List Nat
  | .pWait _ | .p3 _ => [2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 25]
  | .pPub _ | .p1 _ | .pOut _ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 25]
  | p => List.range (own p) ++ [25]
/-- The words that it may write there. -/
def mayP : Stw.Pc → List Nat | .pPub _ => [4, 5, 6, 7, 14, 15, 17] | .p1 _ => [25] | .pWait _ => [2, 3, 21, 22, 23, 24] | .p3 _ => [22, 25] | p => may p
/-- `FUTEX_WAIT` on the flag, that was not 0, for 20 ms: the time is elsewhere than in 0x543. -/
def WaitP (C : Sf) (c : KCall) (M : Nat → UInt8) : Prop := c.nr = 98 ∧ c.a1 = C.w 20 ∧ c.a2 = 128 ∧ c.a3 ≠ 0 ∧ c.a4 = C.w 2 ∧ read64 M (C.w 2) = 0 ∧ read64 M (C.w 3) = 20000000

/-- The model's steps: those of the 68 words, `park`'s, and the one from `park` back. -/
inductive MvP (C : Sf) (g : Gh) (M : Nat → UInt8) : Stw.Pc → Stw.Pc → Gh → Prop
  | here {p p' : Stw.Pc} {g' : Gh} (h : C.Mv g M p p' g') : MvP C g M p p' g'
  | park {p p' : Stw.Pc} (h : Pk.Mv false p p') (f : p = .pWait false → read64 M (C.w 20) = 0) (q : p = .p1 false → read64 M (C.w 15) = C.w 4 ∧ read64 M (C.w 17) = g.a <<< (1 : Nat).toUInt64) : MvP C g M p p' g
  | back : MvP C g M (.pOut false) (.rCnt false) g

/-- What one step does. -/
structure DidP (C : Sf) (g : Gh) (p : Stw.Pc) (m : A64proof.A) (l : List KEv) (y : A64proof.A × List KEv) : Prop where
  kept : C.Kept (mayP p) m.mem y.1.mem
  log : y.2 = l ∨ ∃ c, y.2 = ⟨c, m.mem⟩ :: l ∧ p = .pWait false ∧ (C.Wake c ∨ C.WaitP c m.mem)
  to : (∃ b, (b = g.b ∨ (p = .run ∧ b = sarW (read64 m.mem (C.w 19)) 1)) ∧ C.On p { g with b := b } y.1 ∧ read64 y.1.mem (C.w 20) = read64 m.mem (C.w 20)) ∨
    ∃ p' g', C.MvP g m.mem p p' g' ∧ C.On p' g' y.1 ∧ read64 y.1.mem (C.w 20) = read64 m.mem (C.w 20)

/-! ## Into `park` and back -/

/-- **At `park`'s first word** the thread is where the model's is when it is to publish. -/
theorem arrive (k : C.Cok) (h : C.F g 500 m) (f : C.Fix m.mem) (s : read64 m.mem (C.w 25) = 3) : C.In (.pPub false) g m := by
  obtain ⟨R, H, hu, kr, x, r14, b31, b14, b13, b30⟩ := h
  have hc : C.Call g R := ⟨b31, b14, b30, kr, x, b13⟩
  have q := k.pk hc
  refine ⟨R, hc, Pk.start q.1 ⟨⟨H.pc, H.reg, H.mem, H.fx⟩, ?_, ?_, ?_, ?_, ?_⟩ ?_ false, f, r14⟩
  · rw [pw hc (by decide)]; exact f.tab
  · rw [pw hc (by decide)]; exact f.gate
  · rw [pw hc (by decide)]; exact f.tls
  · rw [pw hc (by decide)]; exact f.num
  · rw [pw hc (by decide)]; exact f.blk
  · rw [pw hc (by decide)]; exact s

theorem In.st (h : C.In p g m) : read64 m.mem (C.w 25) = UInt64.ofNat p.st := by
  obtain ⟨R0, hc, ⟨c, -, -, s, -⟩, -⟩ := h
  rw [pw hc (by decide)] at s; exact s
theorem Kept.pk (hc : C.Call g R0) {ls : List Nat} (h : (C.pk R0).Kept ls M M') (hl : ∀ i ∈ ls, i < 19) : C.Kept (ls.map gw) M M' := fun y hy => h y fun i hi => by
  rw [pw hc (hl i hi)]; exact hy _ (List.mem_map_of_mem hi)
/-- What `park` may write: none of 8 to 14, the count or the flag. -/
theorem pmay (p : Stw.Pc) : (∀ i ∈ Pk.may p, i < 19) ∧ ∀ i ∈ (Pk.may p).map gw, i < 26 ∧ (i < 8 ∨ 14 < i) ∧ i ≠ 18 ∧ i ≠ 20 ∧ i ∈ mayP p := by
  unfold Pk.may
  split <;> simp [gw, mayP]
theorem In.places (h : C.In p g m) : p = .pPub false ∨ p = .p1 false ∨ p = .pWait false ∨ p = .p3 false ∨ p = .pOut false := by
  obtain ⟨R0, -, ⟨c, rfl, -⟩, -⟩ := h
  unfold Pk.pl; split <;> simp

/-- **One step in `park`.** -/
theorem in_did (k : C.Cok) (hκ : ∀ j M, (κ j).put M = M) (h : C.In p g m) (o : Own κ C.code C.base (m, l) y) : C.DidP g p m l y := by
  obtain ⟨R0, hc, a, f, hn⟩ := h
  obtain ⟨q, sv⟩ := k.pk hc
  have d := Pk.did_own q sv hκ a o
  obtain ⟨m1, m2⟩ := pmay p
  have kp : C.Kept ((Pk.may p).map gw) m.mem y.1.mem := Kept.pk hc d.kept m1
  have f' : C.Fix y.1.mem := f.kept k.ok kp fun j hj => by have := m2 j hj; omega
  have n' : read64 y.1.mem (C.w 14) = g.n := (kp.rd k.ok (by decide) fun j hj => by have := m2 j hj; omega).trans hn
  have fl : read64 y.1.mem (C.w 20) = read64 m.mem (C.w 20) := kp.rd k.ok (by decide) fun j hj => by have := m2 j hj; omega
  refine ⟨kp.mono fun i hi => (m2 i hi).2.2.2.2, ?_, ?_⟩
  · refine d.log.imp id fun ⟨e, c, h1, h2⟩ => ⟨c, h1, e, h2.imp (fun ⟨a, b, c⟩ => ⟨a, b.trans (pw hc (by decide)), c⟩) fun ⟨a, b, c, d, e, f, g⟩ =>
      ⟨a, b.trans (pw hc (by decide)), c, d, e.trans (pw hc (by decide)), ?_, ?_⟩⟩
    · rw [pw hc (by decide)] at f; exact f
    · rw [pw hc (by decide)] at g; exact g
  · rcases d.to with t | ⟨p', mv, t, h1, h2⟩ | ⟨rfl, t⟩
    · exact .inl ⟨g.b, .inl rfl, .inr ⟨R0, hc, t, f', n'⟩, fl⟩
    · refine .inr ⟨p', g, .park mv (fun e => ?_) (fun e => ?_), .inr ⟨R0, hc, t, f', n'⟩, fl⟩
      · have := h1 e; rw [pw hc (by decide)] at this; exact this
      · obtain ⟨⟨u, -⟩, w⟩ := h2 e
        dsimp only at u
        rw [pw hc (i := 3) (by decide), pw hc (i := 5) (by decide)] at u; rw [pw hc (i := 9) (by decide)] at w
        exact ⟨u, w.trans (congrArg (· <<< (1 : Nat).toUInt64) hc.2.2.2.2.1.1)⟩
    · -- back from it
      have rs : ∀ i, i ∈ Pk.krL → y.1.rs i = R0 i := fun i hi => by
        have : ∀ i ∈ Pk.krL, i ≠ 31 := by decide
        unfold A64proof.A.rs; rw [ite_eq_right (this i hi)]; exact t.kept i hi
      have hk : ∀ i ∈ krs 3, i ∈ Pk.krL := by decide
      refine .inr ⟨.rCnt false, g, .back, .inl ⟨700, rfl, r675 (R := fun i => y.1.rs i) k.ok f' ⟨t.pc.trans hc.2.2.1, fun _ _ => rfl, rfl, t.fx⟩ k.u.symm (fun i hi => (rs i (hk i (by rw [← k.u]; exact hi))).trans (hc.2.2.2.1 i hi))
        ⟨(rs 24 (by decide)).trans hc.2.2.2.2.1.1, (rs 25 (by decide)).trans hc.2.2.2.2.1.2⟩ (t.sp.trans hc.1) ((rs 13 (by decide)).trans hc.2.2.2.2.2) n', .inr f', ?_⟩, fl⟩
      obtain ⟨c, e, -, s, -⟩ := a
      rw [pw hc (i := 2) (by decide)] at s
      exact (kp.rd k.ok (by decide) fun j hj => by simp [Pk.may] at hj).trans s

/-! ## The whole of it -/

theorem On.st (h : C.On p g m) : read64 m.mem (C.w 25) = UInt64.ofNat p.st := h.elim At.st In.st

/-- What the places of the 68 words are. -/
theorem To.pl3 (k : C.Cok) (T : C.To g c m) : knd c = 3 ∧ pl c ≠ .clear ∧ pl c ≠ .l3 ∧ ∀ i ∈ may (pl c), i ∈ mayP (pl c) := by
  have hu : knd c = 3 := by obtain ⟨n, m', -, h⟩ := T; exact (h m.mem).pc.trans k.u
  have w : ∀ c ∈ sfCuts, knd c = 3 → pl c ≠ .clear ∧ pl c ≠ .l3 ∧ ∀ i ∈ may (pl c), i ∈ mayP (pl c) := by decide +kernel
  exact ⟨hu, w c T.cut hu⟩
theorem On.nc (k : C.Cok) (h : C.On p g m) : p ≠ .clear := by
  rcases h with ⟨c, rfl, T, -⟩ | h
  · exact (T.pl3 k).2.1
  · rcases h.places with rfl | rfl | rfl | rfl | rfl <;> nofun
/-- In the 68 words there is no system call. -/
theorem nocall (k : C.Cok) (F : C.F g c m) (he : c ∉ ends C.u) (o : Own κ C.code C.base (m, l) y) : y.2 = l := by
  have hu := F.pc
  obtain ⟨R, H, -⟩ := id F
  have w : ∀ c ∈ sfCuts, knd c = 3 → c ∈ ends 3 ∨ ((tabs (knd c))[c]?.any fun i => i != hole) = true := by decide +kernel
  rcases w c F.cut (hu.trans k.u) with w | w
  · exact absurd (by rw [k.u]; exact w) he
  · cases hi : (tabs (knd c))[c]? with
    | none => rw [hi] at w; cases w
    | some i =>
      rw [hi] at w
      rcases o.ins (k.ok.lies.ins (by rw [← hu]; exact hi) (by simpa using w) H.pc) with e | ⟨_, _, _, -, e⟩ <;> rw [e]

/-- **Whatever the thread does next**, until an end.  (`hκ`: the kernel writes nothing for these calls.) -/
theorem did_on (k : C.Cok) (hκ : ∀ j M, (κ j).put M = M) (h : C.On p g m) (he : ¬ C.End p g m) (o : Own κ C.code C.base (m, l) y) : C.DidP g p m l y := by
  rcases h with ⟨c, rfl, T, f, s⟩ | h
  · have n : C.Now c m := ⟨f, s⟩
    obtain ⟨-, c1, c2, c3⟩ := T.pl3 k
    have up : C.Did g (pl c) m l y → y.2 = l → C.DidP g (pl c) m l y := fun d e =>
      ⟨d.kept.mono c3, .inl e, d.to.imp (fun ⟨b, h1, h2, h3⟩ => ⟨b, h1.imp id fun ⟨_, h, e⟩ => ⟨h.resolve_left c2, e⟩, .inl h2, h3⟩) fun ⟨p', g', h1, h2, h3⟩ => ⟨p', g', .here h1, .inl h2, by rw [ite_eq_right c1] at h3; exact h3⟩⟩
    rcases T.own o with F | ⟨e, T', k'⟩
    · by_cases q : c ∈ ends C.u
      · rw [k.u] at q
        simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at q
        rcases q with rfl | rfl | rfl
        · exact in_did k hκ (arrive k F (f.resolve_left (by rw [k.u]; decide)) s) o
        · exact absurd ⟨rfl, .inl F⟩ he
        · exact absurd ⟨rfl, .inr F⟩ he
      · exact up (cut_did k.ok hκ F n q o) (nocall k F q o)
    · obtain ⟨m1, l1⟩ := y
      dsimp only at e T' k'
      subst e
      exact up (way_did k.ok n T' k') rfl
  · exact in_did k hκ h o

/-- **Others write**, but not to the words that are the thread's own there. -/
theorem On.oth (k : C.Cok) (h : C.On p g m) (a : ∀ i ∈ ownP p, ∀ y, Bw (C.w i) y → M' y = m.mem y) : C.On p g { m with mem := M' } := by
  rcases h with h | ⟨R0, hc, q, f, n⟩
  · obtain ⟨c, rfl, T, -⟩ := id h
    have w : ∀ c ∈ sfCuts, ∀ i, i < 26 → i < own (pl c) ∨ i = 25 → i ∈ ownP (pl c) := by decide +kernel
    have o20 : own (pl c) ≤ 20 := by unfold own; split <;> decide
    exact .inl (h.oth k.ok fun i hi => a i (w c T.cut i (by omega) hi))
  · have pp := In.places (C := C) ⟨R0, hc, q, f, n⟩
    have all : ∀ i ∈ [8, 9, 10, 11, 12, 13, 14], i ∈ ownP p := by rcases pp with rfl | rfl | rfl | rfl | rfl <;> decide
    have rd : ∀ {i}, i ∈ [8, 9, 10, 11, 12, 13, 14] → read64 M' (C.w i) = read64 m.mem (C.w i) := fun {i} h => read64_agree fun k' hk => a _ (all i h) _ (Bw.of (k.ok.ln _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega)) hk)
    have fx : C.Fix M' := ⟨(rd (by decide)).trans f.tab, (rd (by decide)).trans f.tls, (rd (by decide)).trans f.num, (rd (by decide)).trans f.blk, by
      have e : readZ M' (C.w 12) 4 = readZ m.mem (C.w 12) 4 := readZ_agree fun i hi => a 12 (all _ (by decide)) _ (Bw.of (k.ok.ln 12 (by decide)) (by omega))
      rw [e]; exact f.gate, by rw [rd (by decide)]; exact f.arm⟩
    have w : ∀ i, i < 19 → i < Pk.own p → gw i ∈ ownP p := by rcases pp with rfl | rfl | rfl | rfl | rfl <;> decide
    have o14 : Pk.own p ≤ 14 := by unfold Pk.own; split <;> decide
    exact .inr ⟨R0, hc, q.oth (k.pk hc).1 fun i hi y hy => a (gw i) (w i (by omega) hi) y (by rw [← pw hc (by omega)]; exact hy), fx, (rd (by decide)).trans n⟩

/-- **It is at an end, or it can go on.** -/
theorem On.goes (k : C.Cok) (h : C.On p g m) : C.End p g m ∨ ∃ y, Own κ C.code C.base (m, l) y := by
  have inn : ∀ {p}, C.In p g m → ∃ y, Own κ C.code C.base (m, l) y := fun ⟨R0, hc, q, _⟩ => q.goes (κ := κ) (l := l) (k.pk hc).1 (k.pk hc).2
  rcases h with h | h
  · rcases h.goes (κ := κ) (l := l) k.ok with ⟨c, hc, e, F⟩ | h'
    · rw [k.u] at hc
      simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · obtain ⟨R, H, -⟩ := id F
        -- `park`'s first word is an instruction
        have w : (parkT[0]?.any fun i => i != hole) = true := by decide +kernel
        cases hi : parkT[0]? with
        | none => rw [hi] at w; cases w
        | some i => rw [hi] at w; exact .inr ⟨_, .step (stepK_m (mstep_ins (k.park.ins hi (by simpa using w) H.pc)))⟩
      · exact .inl ⟨e.symm, .inl F⟩
      · exact .inl ⟨e.symm, .inr F⟩
    · exact .inr h'
  · exact .inr (inn h)

/-! ## And the model -/

/-- The model can take these steps too. -/
theorem nxP {c0 : Nat} {s : Stw.S} (hi : C.me < 16) (e : (s.th C.me).pc = p) (r : C.Rel c0 g s M) (h0 : (∃ e, p = .rCnt e) → (C.me = 0 ↔ C.rb = 0x10000040)) (hf : ∀ e, p = .rFr e → s.front ≠ none) (v : C.MvP g M p p' g') : C.Goes c0 s p p' g' := by
  have hn : ¬ 16 ≤ C.me := by omega
  have f0 : read64 M (C.w 20) = 0 ↔ s.flag = none := by rw [r.flag]; exact (Tk.fv0 r.lt).symm
  have a := r.snap; have b := r.snapB
  cases v with
  | here h => exact nx hi e r h0 hf h
  | park h f _ =>
    cases h with
    | pub => exact .mk' { s.put C.me { s.th C.me with pc := .p1 false } with front := if C.me = 0 then some (s.th C.me).x else s.front } _ (by simp only [Stw.next, e, ite_eq_right hn]) rfl rfl rfl rfl ⟨a, b⟩
    | park => exact .mk' (s.put C.me { s.th C.me with pc := .pWait false }) _ (by simp only [Stw.next, e, ite_eq_right hn]) rfl rfl rfl rfl ⟨a, b⟩
    | free => exact .mk' (s.put C.me { s.th C.me with pc := .p3 false }) _ (by simp only [Stw.next, e, ite_eq_right hn, ite_eq_left (f0.mp (f rfl))]) rfl rfl rfl rfl ⟨a, b⟩
    | run => exact .mk' (s.put C.me { s.th C.me with pc := .pOut false }) _ (by simp only [Stw.next, e, ite_eq_right hn]; rfl) rfl rfl rfl rfl ⟨a, b⟩
  | back => exact .mk' (s.put C.me { s.th C.me with pc := .rCnt false }) _ (by simp only [Stw.next, e, ite_eq_right hn]; rfl) rfl rfl rfl rfl ⟨a, b⟩

/-- **The code's steps are the model's**, as in `next_ok`: from the entry through `park` and back. -/
theorem next_on (k : C.Cok) (hκ : ∀ j M, (κ j).put M = M) {c0 : Nat} {s : Stw.S} (h : C.On p g m) (he : ¬ C.End p g m) (hs : (s.th C.me).pc = p) (r : C.Rel c0 g s m.mem) (h0 : (∃ e, p = .rCnt e) → (C.me = 0 ↔ C.rb = 0x10000040)) (hf : ∀ e, p = .rFr e → s.front ≠ none)
    (o : Own κ C.code C.base (m, l) y) :
    (∃ b, C.On p { g with b := b } y.1 ∧ C.Rel c0 { g with b := b } s y.1.mem) ∨
      ∃ s' p' g', Stw.next Stw.old 16 s C.me (act p) = some s' ∧ C.MvP g m.mem p p' g' ∧ (s'.th C.me).pc = p' ∧ (∀ j, j ≠ C.me → s'.th j = s.th j) ∧ C.On p' g' y.1 ∧ C.Rel c0 g' s' y.1.mem := by
  have d := did_on k hκ h he o
  have nc := h.nc k
  have k18 : read64 y.1.mem (C.w 18) = read64 m.mem (C.w 18) := d.kept.rd k.ok (by decide) (by unfold mayP; split <;> first | decide | (unfold may; split <;> decide))
  rcases d.to with ⟨b, -, a, f⟩ | ⟨p', g', mv, a, f⟩
  · exact .inl ⟨b, a, f.trans r.flag, r.lt, k18.trans r.cnt, r.cntB, r.snap, r.snapB⟩
  · obtain ⟨s', h1, h2, h3, h4, h5, h6, h7⟩ := nxP k.ok.me hs r h0 hf mv
    rw [ite_eq_right nc] at h4
    exact .inr ⟨s', p', g', h1, mv, h2, h3, a, by rw [f, h4]; exact r.flag, by rw [h4]; exact r.lt, by rw [h5]; exact k18.trans r.cnt, by rw [h5]; exact r.cntB, h6, h7⟩

/-! ## Where the code lies, and an example -/

/-- The 120 and the 68 words, where they should be, are all that is asked of the code. -/
theorem lies_on (hu : C.u = 3) (top : C.P + 2864 < 2 ^ 64) (h1 : ∀ j, j < 120 → fetch C.code C.base (C.P + 2000 + 4 * j) = parkW[j]?) (h2 : ∀ j, j < 68 → fetch C.code C.base (C.P + 4 * (648 + j)) = cmW[j]?) :
    (Lies C.code C.base C.P (tabs C.u) ∧ ∀ j ∈ [81, 155, 186, 343], knd j = C.u → fetch C.code C.base (C.P + 4 * j) = some wSvc) ∧ Lies C.code C.base (C.P + 2000) parkT ∧ ∀ j ∈ [54, 85], fetch C.code C.base (C.P + 2000 + 4 * j) = some wSvc :=
  ⟨lies_of (by omega) top (by rw [hu]; exact h2), Pk.lies_of (C := C.pk fun _ => 0) (by show C.P + 2000 + 480 < _; omega) h1⟩
end

/-- The first thread, of 16: the words alone, `park` at 0x100000. -/
def exP : Sf := { exC 0 with u := 3, code := parkW ++ (List.replicate 28 0 ++ cmW), P := 0x100000 - 2000 }
/-- Another thread has the flag. -/
def exPM : Nat → UInt8 := write64 (exM 3) (exP.w 20) 4
def exPA : A64proof.A := { pc := UInt64.ofNat (exP.P + 4 * 648), reg := fun i => if i = 9 then 0x50013000 else if i = 24 then 13 else UInt64.ofNat i, sp := 0x70000000, n := false, z := false, c := false, v := false, mem := exPM, tp := 0, q := fun _ => ⟨0, 0⟩ }
theorem ex_cok : exP.Cok := by
  obtain ⟨⟨a, b⟩, c, d⟩ := lies_on (C := exP) rfl (by decide) (by decide +kernel) (by decide +kernel)
  have q := ex_ok 0 (by decide)
  exact ⟨⟨a, b, q.me, q.ln, q.ap, q.rb0, q.da0⟩, rfl, c, d⟩
/-- **What is asked can be had.** -/
theorem ex_come : exP.On .run ⟨6, 13, 25⟩ exPA :=
  .inl (come ex_cok.ok rfl ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ rfl rfl rfl (by decide +kernel) ⟨rfl, rfl⟩ rfl rfl (by decide +kernel))
theorem ex_onrel : (({ exS .run with flag := some 1 } : Stw.S).th exP.me).pc = .run ∧ exP.Rel 3 ⟨6, 13, 25⟩ { exS .run with flag := some 1 } exPA.mem :=
  ⟨rfl, by decide +kernel, fun k hk => by cases hk; decide, by decide +kernel, by decide, rfl, by decide⟩
end Sf
end Gcr
end A64proof
