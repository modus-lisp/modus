import A64proof.Proofs.AmidOk
import A64proof.Proofs.Instance20Ready
import A64proof.Proofs.StwRuns

/-!
# A collection among the others: what is asked can be had

The first thread of `Instance20.lean` has the flag and has looked at all records; thread 1 is in a safe region, with pointers on its stack; there are no others.  Memory and the machine are as the code leaves them there, the model's state is one that a run comes to,
and `Amid` holds (`amid`): thread 1 may write its stack below the SP that it has published, what the handshake has for it to write, and nothing else.
-/
namespace A64proof
namespace DemoAm
open Mvmproof Gcr
open DemoB (G geo inG hG)
open DemoSt (env s1 readyS1 alls TR otL oth rw1 act1)
attribute [local instance] anyLoc

/-! ## The code -/

/-- `Instance20.lean`'s, that leaves out what one thread alone does not come to; with the words of `park`, of the waits, and of where the others are woken. -/
def wakW : List UInt32 := (givW.drop 27).take 7
def core : List UInt32 := DemoSt.code.take 1415 ++ (parkW ++ ((DemoSt.code.drop 1535).take 214 ++ (takW.take 91 ++ ((DemoSt.code.drop 1840).take 1834 ++ (wakW ++ DemoSt.code.drop 3681)))))
/-- The program has two words of its own, where the call returns to: `b .+4`, and `b .`; and another thread has three, a loop: `add x1,x1,#1`, `str x1,[x2]`, `b .-8`. -/
def code : List UInt32 := 0x14000001 :: 0x14000000 :: 0x91000421 :: 0xF9000041 :: 0x17FFFFFE :: core.drop 5
theorem len : DemoSt.code.length = 3711 ∧ parkW.length = 120 ∧ (takW.take 91).length = 91 ∧ wakW.length = 7 := by decide +kernel
theorem splice {c p t u : List UInt32} (l1 : c.length = 3711) (l2 : p.length = 120) (l3 : t.length = 91) (l4 : u.length = 7) {i : Nat} (h : i < 1415 ∨ (1535 ≤ i ∧ i < 1749) ∨ (1840 ≤ i ∧ i < 3674) ∨ 3681 ≤ i) :
    (c.take 1415 ++ (p ++ ((c.drop 1535).take 214 ++ (t ++ ((c.drop 1840).take 1834 ++ (u ++ c.drop 3681))))))[i]? = c[i]? := by
  have t1 : (c.take 1415).length = 1415 := by rw [List.length_take]; omega
  have t2 : ((c.drop 1535).take 214).length = 214 := by rw [List.length_take, List.length_drop]; omega
  have t3 : ((c.drop 1840).take 1834).length = 1834 := by rw [List.length_take, List.length_drop]; omega
  by_cases e : i < 1415
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt e]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), t1, l2]
    by_cases d : i < 1749
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 1535 + (i - 1415 - 120) = i by omega]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), t2, l3]
      by_cases f : i < 3674
      · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 1840 + (i - 1415 - 120 - 214 - 91) = i by omega]
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), t3, l4, List.getElem?_drop, show 3681 + (i - 1415 - 120 - 214 - 91 - 1834 - 7) = i by omega]
/-- Elsewhere it is the same. -/
theorem same {i : Nat} (h2 : 5 ≤ i) (h : i < 1415 ∨ (1535 ≤ i ∧ i < 1749) ∨ (1840 ≤ i ∧ i < 3674) ∨ 3681 ≤ i) : code[i]? = DemoSt.code[i]? := by
  refine Eq.trans ?_ (splice len.1 len.2.1 len.2.2.1 len.2.2.2 h)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 5 := ⟨i - 5, by omega⟩
  show (core.drop 5)[j]? = core[j + 5]?
  rw [List.getElem?_drop, Nat.add_comm]
section
variable {W : List UInt32} {T : List I} {x : UInt32}
theorem mvX (n : Nat) (hn : n + W.length ≤ 1158 ∨ (1278 ≤ n ∧ n + W.length ≤ 1492) ∨ (1583 ≤ n ∧ n + W.length ≤ 3417) ∨ 3424 ≤ n) (h : RtAx DemoSt.code 0x400000 (0x400404 + 4 * n) W T) : RtAx code 0x400000 (0x400404 + 4 * n) W T :=
  ⟨h.ge, h.al, fun i hi => by rw [← h.at_ i hi]; exact same (by omega) (by omega), h.top, h.dec⟩
theorem mv (n : Nat) (hn : n + W.length ≤ 1158 ∨ (1278 ≤ n ∧ n + W.length ≤ 1492) ∨ (1583 ≤ n ∧ n + W.length ≤ 3417) ∨ 3424 ≤ n) (h : RtAt DemoSt.code 0x400000 (0x400404 + 4 * n) W T) : RtAt code 0x400000 (0x400404 + 4 * n) W T := ⟨mvX n hn h.toRtAx, h.nx⟩
/-- Among the waits: the words are those. -/
theorem mvT (n : Nat) (hn : n + W.length ≤ 91) (h : RtAx DemoSt.code 0x400000 (0x400404 + 4 * (1492 + n)) W T) (e : ∀ i, i < W.length → code[1749 + n + i]? = W[i]?) : RtAx code 0x400000 (0x400404 + 4 * (1492 + n)) W T :=
  ⟨h.ge, h.al, fun i hi => by rw [← e i hi]; congr 1; omega, h.top, h.dec⟩
theorem mvF (n : Nat) (hn : n ≤ 1158 ∨ (1279 ≤ n ∧ n < 1493) ∨ (1584 ≤ n ∧ n < 3418) ∨ 3425 ≤ n) (h : fetch DemoSt.code 0x400000 (0x400400 + 4 * n) = some x) : fetch code 0x400000 (0x400400 + 4 * n) = some x := by
  rw [← h]; unfold fetch
  have : (0x400400 + 4 * n - 0x400000) / 4 = 256 + n := by omega
  rw [this, same (by omega) (by omega)]
end
/-- **The collector is there as before.** -/
theorem coll : CollAtS code 0x400000 0x400400 := by
  let C0 : Rcx := { UseS.C with code := DemoSt.code, base := 0x400000, A := 0x400404 }
  obtain ⟨E, K, F, t⟩ := DemoSt.coll.all C0 rfl rfl rfl
  obtain ⟨P, S, L⟩ := DemoSt.coll.stp C0 rfl rfl rfl
  refine ⟨⟨fun C h1 h2 h3 => ?_, by decide, ⟨256, by decide⟩⟩, fun C h1 h2 h3 => ?_⟩ <;> have h3 : C.A = 0x400404 := h3
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> rw [h1, h2, h3]
    · exact mv 1278 (by decide +kernel) E.a
    · exact mv 1306 (by decide +kernel) E.h
    · exact mv 1374 (by decide +kernel) E.i
    · exact mvX 1409 (by decide +kernel) E.b
    · exact mvF 1450 (by decide) (by decide +kernel)
    · exact mv 1450 (by decide +kernel) E.c
    · exact mv 1606 (by decide +kernel) E.d
    · exact mv 0 (by decide +kernel) K.s
    · exact mv 1708 (by decide +kernel) K.r
    · exact mv 2126 (by decide +kernel) K.g
    · exact mv 2487 (by decide +kernel) K.l
    · exact mv 2587 (by decide +kernel) F.z
    · exact mv 2680 (by decide +kernel) F.a
    · exact mv 2864 (by decide +kernel) F.b
    · exact mv 2918 (by decide +kernel) F.c
    · exact mv 3247 (by decide +kernel) F.d
    · exact mvF 3286 (by decide) (by decide +kernel)
    · exact mv 3286 (by decide +kernel) F.e
    · exact mvX 3427 (by decide +kernel) F.f
    · exact mvF 0 (by decide) t
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> rw [h1, h2, h3]
    · exact mvT 0 (by decide +kernel) P.a (by decide +kernel)
    · exact ⟨mvT 26 (by decide +kernel) P.b.toRtAx (by decide +kernel), P.b.nx⟩
    · exact mv 1583 (by decide +kernel) P.c
    · exact mv 1833 (by decide +kernel) S.r
    · exact mv 1921 (by decide +kernel) S.a
    · exact mv 2022 (by decide +kernel) S.n
    · exact mv 2026 (by decide +kernel) S.b
    · exact mv 3323 (by decide +kernel) L.e
    · exact mv 3390 (by decide +kernel) L.r
    · exact mv 3424 (by decide +kernel) L.p

/-- Where everything is. -/
def L : Wl := ⟨code, 0x400000, 0x23000000, fun i => UInt64.ofNat (0x200000 * i), fun i => if i = 0 then 0x10000040 else UInt64.ofNat (0x26000000 + 0x1000 * i), fun i => UInt64.ofNat (0x21000000 + 0x1000 * i),
  fun i => if i = 0 then 0x40000000 else if i = 1 then 0x24F00000 else 0x27000000 + 0x10000 * i, fun i => if i = 0 then 0x40100000 else if i = 1 then 0x25000010 else 0x27008000 + 0x10000 * i⟩
theorem ok : L.Ok := Wl.ok_of (by decide +kernel) (by decide)

/-! ## The model -/

/-- Thread 1 goes into a safe region; then the first one takes the flag, and looks at all 16 records. -/
def run : List (Nat × Stw.Act) := (1, .sleep) :: Stw.go 1 3 ++ (0, .collect) :: Stw.go 0 18
def s : Stw.S := (Stw.steps Stw.old 16 (Stw.init 2) run).getD (Stw.init 2)
/-- Whoever steps has the flag, or no one has. -/
def free (v : Stw.V) (n : Nat) : Stw.S → List (Nat × Stw.Act) → Bool
  | _, [] => true
  | s, (i, a) :: l => decide (s.flag = none ∨ s.flag = some i) && ((Stw.next v n s i a).map fun s => free v n s l).getD true
theorem reach_free {v : Stw.V} {n : Nat} : ∀ {l : List (Nat × Stw.Act)} {s s' : Stw.S}, Stw.Reach v n true s → free v n s l = true → Stw.steps v n s l = some s' → Stw.Reach v n true s'
  | [], _, _, h, _, e => by cases e; exact h
  | (i, a) :: l, s, s', h, f, e => by
    unfold Stw.steps at e; unfold free at f
    obtain ⟨f1, f2⟩ := Bool.and_eq_true_iff.mp f
    cases x : Stw.next v n s i a with
    | none => rw [x] at e; cases e
    | some t => rw [x] at e f2; exact reach_free (h.step i a (fun _ q => absurd (of_decide_eq_true f1) (not_or.mpr q)) x) f2 e
theorem reach : Stw.Reach Stw.old 16 true s := by
  have h : (Stw.steps Stw.old 16 (Stw.init 2) run).isSome = true := by decide +kernel
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  have e : s = x := by unfold s; rw [hx]; rfl
  rw [e]; exact reach_free (.init 2 (by decide) (by decide)) (by decide +kernel) hx
theorem at_scan : (s.th 0).pc = .scan 0 := by decide +kernel
theorem at_sleep : (s.th 1).pc = .asleep := by decide +kernel
theorem at_out : ∀ j, j < 16 → j ≠ 0 → j ≠ 1 → (s.th j).pc = .out := by decide +kernel

/-! ## The call, as if it were made now -/

def mc : A := { DemoSt.m0 with
  pc := 0x400400
  reg := fun i => if i = 28 then 0x400400 else if i = 18 then 0x10000000 else if i = 24 then 0x50000010 else if i = 25 then 0x50000010 else if i = 30 then 0x400000 else 0
  sp := 0x40080000
  mem := s1.mem }
theorem cfg {x : UInt64} (h : Cfg x) : s1.mem x.toNat = env.g x.toNat := by
  obtain ⟨r, hr, a, b⟩ := DemoSt.trC h
  have q : ∀ r ∈ TR.take 5, ∀ k, k < 24 → r.1 + k < r.2 → s1.mem (r.1 + k) = DemoSt.g (r.1 + k) := by decide +kernel
  have l : ∀ r ∈ TR.take 5, r.2 ≤ r.1 + 24 := by decide
  have := q r hr (x.toNat - r.1) (by have := l r hr; omega) (by omega)
  rw [show r.1 + (x.toNat - r.1) = x.toNat by omega] at this; exact this
theorem call : AtGc env 0x400000 0x400400 s1.mem (s1.reg 17) 0 mc where
  pc := rfl
  r28 := rfl
  r18 := rfl
  low := by decide +kernel
  top := by decide +kernel
  r24 := by dc
  heap _ _ := rfl
  cfg _ h := cfg h
  al := by decide +kernel
  tp := rfl
  r30 := ⟨0, by decide +kernel⟩
  r25 := by decide +kernel

abbrev C : Rcx := rcxS env G (fun _ => []) [] mc s1.mem code 0x400000 0x400400 0
abbrev ac : UInt64 := 0x24000000
abbrev N : Nat → UInt8 := (rcx env G mc s1.mem code 0x400000 0x400400 0).M0
theorem fits : C.Fits := Rcx.Fits.all (by decide +kernel) fun _ => trivial

/-! ## The machines -/

def T : Tk := { code := code, base := 0x400000, P := 0x400404 + 4 * 1158, z := (0, mc.q), da := 0x23000000, rb := 0x10000040, cb := 0x21000000, sp := 0x4007FED0, me := 0, K0 := fun i => if i = 17 then 0x10000040 else mc.reg i }
def F : Sf := { u := 2, code := code, base := 0x400000, P := 0x400404 + 4 * 3080, z := (0, mc.q), da := 0x23000000, rb := 0x10000040, cb := 0x21000000, sp := 0x4007FED0, me := 0, K0 := T.K0 }
def W : Nat → UInt8 := write64 (C.sK ac N 16) (C.sa ac 5) 0
def m1 : A := { mc with pc := UInt64.ofNat (T.P + 4 * 427), reg := fun i => if i = 9 then 0x23013000 else T.K0 i, sp := 0x4007FED0, mem := W }
def w : Ws := ⟨W, fun i => if i = 0 then m1 else mc, fun _ => 0, fun _ => []⟩
def R : Nat → Rl := fun i => if i = 0 then .tk T else .prog ⟨0, 0, 0⟩

theorem jn : C.Jn T F := ⟨rfl, rfl, by decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, by decide +kernel, rfl, by decide +kernel⟩
theorem tok : T.Ok := by
  obtain ⟨a, b, c, d⟩ := Tk.lies_of (C := T) (by decide) (by decide +kernel) (by decide +kernel)
  exact ⟨a, b, c, d, by decide, by decide +kernel, by unfold Ap; decide +kernel, by decide⟩
theorem tof : T.Of L 0 := ⟨rfl, rfl, rfl, rfl, by decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
/-- What the words say. -/
theorem wd : (∀ i, i < 16 → read64 W (L.ad (.st i)) = UInt64.ofNat (s.th i).pc.st) ∧ read64 W (L.ad (.sh 0)) = Tk.fv s.flag ∧ read64 W (L.ad (.r0 0)) = UInt64.ofNat (2 * (0 + s.count)) ∧ read64 W (L.ad (.mi 1 0)) = 0 := by decide +kernel
theorem tat : T.At (.scan 0) 0 (w.m 0) := by
  have h1 : T.Kr fun i => (w.m 0).rs i := by unfold Tk.Kr; decide +kernel
  have h2 : 16 = 16 ∧ (read64 W (T.w 0) = T.tb ∧ read64 W (T.w 1) = T.tok) ∧ read64 W (T.w 2) = 1 ∧ read64 W (T.w 3) = 16 ∧ (w.m 0).rs 31 = T.sp ∧ (w.m 0).rs 9 = T.tb := by decide +kernel
  have F0 : T.F 427 16 (w.m 0) := ⟨fun i => (w.m 0).rs i, ⟨rfl, fun _ _ => rfl, rfl, rfl⟩, h1, h2⟩
  exact .inl ⟨427, 16, rfl, ⟨0, _, .refl _, fun g => F0.lay tok g⟩, nofun, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-- **All are where the model has them.** -/
theorem all : All L 0 s w R where
  flag := wd.2.1
  cnt _ := wd.2.2.1
  cntB := by decide +kernel
  snapB := by decide +kernel
  is i hi := by
    by_cases e : i = 0
    · subst e; rw [at_scan]; exact ⟨tok, tof, tat⟩
    · have h := wd.1 i hi
      show (R i).Is L i _ _ _
      unfold R; rw [ite_eq_right e]
      by_cases e1 : i = 1
      · subst e1; rw [at_sleep] at h ⊢; exact ⟨.inr (.inl rfl), h, fun _ => wd.2.2.2⟩
      · rw [at_out i hi e e1] at h ⊢; exact ⟨.inr (.inr rfl), h, nofun⟩
  note i hi g := by
    by_cases e : i = 0
    · subst e; rw [at_scan]; exact nofun
    · unfold R; rw [ite_eq_right e]
      by_cases e1 : i = 1
      · subst e1; rw [at_sleep]; intro h; cases h; decide +kernel
      · rw [at_out i hi e e1]; exact nofun

/-! ## Who may write what -/

/-- The SP that thread 1 has published; the others' stacks are not there. -/
def sp (j : Nat) : Nat := if j = 1 then 0x25000000 else L.lo j
def D : Nat → Prop := L.frD 0 sp
def U : Nat → Prop := L.frE 0 sp fun _ => 0
/-- Those bytes, from where to where. -/
def DR : List (Nat × Nat) := (0x24F00000, 0x25000000) :: [1, 2, 5, 6].map fun k => L.iv (.sh k)
def UL : List Lc := .sh 0 :: ((List.range 3).map Lc.fix ++ ((List.range 16).map Lc.st ++ ((List.range 16).drop 1).flatMap fun j => [Lc.fi j 0, Lc.fi j 1, Lc.fi j 2, Lc.mi j 0, Lc.mi j 1]))
def UR : List (Nat × Nat) := UL.map L.iv
theorem inD {y : Nat} (h : D y) : ∃ r ∈ DR, r.1 ≤ y ∧ y < r.2 := by
  rcases h with ⟨k, hk, h⟩ | ⟨j, hj, n, h1, h2⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hk), h⟩
  · by_cases e : j = 1
    · subst e; exact ⟨_, List.mem_cons_self, h1, h2⟩
    · unfold sp at h2; rw [ite_eq_right e] at h2; omega
theorem inU {y : Nat} (h : U y) : ∃ r ∈ UR, r.1 ≤ y ∧ y < r.2 := by
  have m : ∀ a, a ∈ UL → L.has a y → ∃ r ∈ UR, r.1 ≤ y ∧ y < r.2 := fun a ha h => ⟨_, List.mem_map_of_mem ha, Wl.has_iv h⟩
  rcases h with h | ⟨k, hk, h⟩ | ⟨j, hj, h⟩ | ⟨j, hj, n, ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨h1, h2⟩⟩
  · exact m (.sh 0) (by decide) h
  · exact m (.fix k) ((by decide : ∀ k, k < 3 → Lc.fix k ∈ UL) k hk) h
  · exact m (.st j) ((by decide : ∀ j, j < 16 → Lc.st j ∈ UL) j hj) h
  · exact m (.fi j k) ((by decide : ∀ j, j < 16 → j ≠ 0 → ∀ k, k < 3 → Lc.fi j k ∈ UL) j hj n k hk) h
  · exact m (.mi j k) ((by decide : ∀ j, j < 16 → j ≠ 0 → ∀ k, k < 2 → Lc.mi j k ∈ UL) j hj n k hk) h
  · have h2 : y < sp j + 0 := h2; omega
theorem lowD : ∀ r ∈ DR, r.2 ≤ 0x30000000 := by decide +kernel
theorem lowU : ∀ r ∈ UR, r.2 ≤ 0x30000000 := by decide +kernel
/-- Apart from all of `l`. -/
def far (l : List (Nat × Nat)) (a : Nat) : Bool := l.all fun r => decide (a + 8 ≤ r.1 ∨ r.2 ≤ a)
theorem farD {a : Nat} (h : far DR a = true) {i : Nat} (hi : i < 8) : ¬ D (a + i) := fun q => by
  obtain ⟨r, hr, a, b⟩ := inD q; have := of_decide_eq_true (List.all_eq_true.mp h r hr); omega
theorem farU {a : Nat} (h : far UR a = true) {i : Nat} (hi : i < 8) : ¬ U (a + i) := fun q => by
  obtain ⟨r, hr, a, b⟩ := inU q; have := of_decide_eq_true (List.all_eq_true.mp h r hr); omega
/-- The same of a word's bytes, as the collector's conditions have them. -/
def farw (l : List (Nat × Nat)) (a : UInt64) : Bool := decide (a.toNat + 8 ≤ 2 ^ 64) && far l a.toNat
theorem byt {a : UInt64} (h : a.toNat + 8 ≤ 2 ^ 64) {i : Nat} (hi : i < 8) : (a + i.toUInt64).toNat = a.toNat + i := by
  rw [UInt64.toNat_add, show i.toUInt64.toNat = i from on (by omega), Nat.mod_eq_of_lt (by omega)]
theorem wD {a : UInt64} (h : farw DR a = true) {i : Nat} (hi : i < 8) : ¬ D (a + i.toUInt64).toNat := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h; rw [byt (of_decide_eq_true h1) hi]; exact farD h2 hi
theorem wU {a : UInt64} (h : farw UR a = true) {i : Nat} (hi : i < 8) : ¬ U (a + i.toUInt64).toNat := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h; rw [byt (of_decide_eq_true h1) hi]; exact farU h2 hi

/-! ## The collection keeps off -/

theorem np0 : C.np = 0 := by decide +kernel
theorem an0 : ¬ C.anA := by unfold Rcx.anA; decide +kernel
theorem act : ∀ k, k < 16 → C.act k → k = 1 := by decide +kernel
theorem lk {w : UInt64} (h : C.Lk (fun _ => []) [] w) : farw DR w = true := by
  have a1 : ∀ {k}, k < 16 → C.act k → ∀ {P : Nat → Prop}, P 1 → P k := fun hk a _ p => act _ hk a ▸ p
  cases h with
  | xa hj => exact (by decide +kernel : ∀ j, j < 3 → farw DR (C.xa j) = true) _ hj
  | r0 hk => exact (by decide +kernel : ∀ k, k < 16 → farw DR (C.rw_ k 360) = true) _ hk
  | r1 hk a => exact a1 hk a (P := fun k => farw DR (C.rw_ k 368) = true) (by decide +kernel)
  | r2 hk a => exact a1 hk a (P := fun k => farw DR (C.rw_ k 376) = true) (by decide +kernel)
  | r3 hk a => exact a1 hk a (P := fun k => farw DR (C.rw_ k 312) = true) (by decide +kernel)
  | w1 hk a => exact a1 hk a (P := fun k => farw DR (268435600 + C.win k) = true) (by decide +kernel)
  | w3 hk a _ => exact a1 hk a (P := fun k => farw DR (268435456 + (C.at_ (C.win k)).hb + 3160) = true) (by decide +kernel)
  | w4 hk a _ => exact a1 hk a (P := fun k => farw DR (268435456 + (C.at_ (C.win k)).hb + 3168) = true) (by decide +kernel)
  | p0 hj => rw [np0] at hj; omega
  | p1 hj _ => rw [np0] at hj; omega
  | po hj _ _ _ => rw [np0] at hj; omega
  | ao h _ _ => exact absurd h an0
  | _ => decide +kernel
theorem roots {c : Nat} (h : C.D c) : (0x40000000 ≤ c) ∨ c ∈ DemoSt.rL := by
  rcases h with ⟨i, rfl, _⟩ | h | h
  · exact .inl (by show 0x40000000 ≤ 0x40080000 - 304 + 8 * i; omega)
  · exact .inr (List.mem_append_left _ (rw1 h))
  · exact .inr (List.mem_append_right _ (oth h))
theorem rfar : ∀ c ∈ DemoSt.rL, far DR c = true ∧ far UR c = true := by decide +kernel
theorem hiD {y : Nat} (h : 0x30000000 ≤ y) : ¬ D y := fun q => by obtain ⟨r, hr, a, b⟩ := inD q; have := lowD r hr; omega
theorem hiU {y : Nat} (h : 0x30000000 ≤ y) : ¬ U y := fun q => by obtain ⟨r, hr, a, b⟩ := inU q; have := lowU r hr; omega
theorem aw : C.Aw D U (fun _ => []) [] where
  h y hy := by
    have : 0x30000000 ≤ y := by
      rcases hy with hy | hy | hy
      · have := hG hy; omega
      · have := inG hy; omega
      · have hy : 0x40080000 - 304 - 16 ≤ y ∧ y < 0x40080000 - 304 := hy; omega
    exact ⟨hiD this, hiU this⟩
  k w hw i hi := wD (lk hw) hi
  ar i hi := by
    have e : arW C.M0 = 0x23013080 := by decide +kernel
    rw [e]
    by_cases c : i < 8
    · exact wD (by decide +kernel) c
    · have := wD (a := 0x23013088) (by decide +kernel) (i := i - 8) (by omega)
      have e : ∀ i, i < 16 → ¬ i < 8 → (0x23013080 + i.toUInt64 : UInt64) = 0x23013088 + (i - 8).toUInt64 := by decide +kernel
      rw [e i hi c]; exact this
  om o ho := by
    rcases ho with ⟨j, hj, _⟩ | ⟨h, _⟩
    · rw [np0] at hj; omega
    · exact absurd h an0
  d c hc i hi := (roots hc).elim (fun h => hiD (by omega)) fun h => farD (rfar c h).1 hi
  r c hc _ _ _ i hi := (roots hc).elim (fun h => hiU (by omega)) fun h => farU (rfar c h).2 hi
  w c hc i hi := by
    obtain ⟨j, hj, rfl⟩ := hc
    have := (by decide +kernel : ∀ j, j < 4 → 0x40000000 ≤ (C.sw j).toNat) j hj
    exact hiU (Nat.le_trans (Nat.le_trans (by decide) this) (Nat.le_add_right _ _))
theorem oe : @Rcx.Oe ⟨D, U, True⟩ C := @Rcx.Oe.mk ⟨D, U, True⟩ C (fun i hi _ hj => wD ((by decide +kernel : ∀ i, i < 52 → farw DR (C.ea i) = true) i hi) hj) fun i hi _ hj => wD ((by decide +kernel : ∀ i, i < 5 → farw DR (C.xa i) = true) i hi) hj
theorem os : ∀ i, i < 31 → i ≠ 5 → ∀ j : Nat, j < 8 → ¬ D (C.sa ac i + j.toUInt64).toNat := fun i hi n _ hj => wD ((by decide +kernel : ∀ i, i < 31 → i ≠ 5 → farw DR (C.sa ac i) = true) i hi n) hj
theorem oF : @Ow ⟨D, U, True⟩ (C.fa ac) 51 := fun i hi _ hj => wD ((by decide +kernel : ∀ i, i < 51 → farw DR (C.fa ac i) = true) i hi) hj
theorem um : @Rcx.Um ⟨D, U, True⟩ C ac := @Rcx.Um.mk ⟨D, U, True⟩ C ac (fun i hi _ hj => wU ((by decide +kernel : ∀ i, i < 8 → i = 6 ∨ i = 7 → farw UR (C.sa ac i) = true) i (by omega) hi) hj)
  (fun i hi _ hj => wU ((by decide +kernel : ∀ i, i < 40 → farw UR (C.ea i) = true) i hi) hj)
  (fun i hi _ hj => wU ((by decide +kernel : ∀ i, i < 44 → 10 ≤ i → farw UR (C.fa ac i) = true) i hi.2 hi.1) hj)
/-- The thread's words before the collection are its own. -/
theorem hD {y : Nat} (h : D y) : T.D y := fun ⟨i, hi, b⟩ => by
  have f := (by decide +kernel : ∀ i, i < 15 → farw DR (T.w i) = true) i hi
  have := farD (Bool.and_eq_true_iff.mp f).2 (i := y - (T.w i).toNat) (by unfold Bw at b; omega)
  rw [show (T.w i).toNat + (y - (T.w i).toNat) = y by unfold Bw at b; omega] at this; exact this h

/-- **What is asked can be had**: the first thread is at the start of a collection, that others' steps are no part of. -/
theorem amid {κ : Nat → Ans} : ∃ b, Amid L 0 κ D U (@Rcx.AtEnd ⟨D, U, True⟩ (C.am D) ac []) b 0 s w (upt R 0 .co) := by
  have ha : acW s1.mem 0 = ac := DemoSt.ac_eq
  have h := Amid.ready (κ := κ) (L := L) (i := 0) (c0 := 0) (T := T) (F := F) (s := s) (w := w) (R := R) D U coll call readyS1 (t := 0) fits aw oe (by rw [ha]; exact os) (by rw [ha]; exact oF) (by rw [ha]; exact um)
    all (reach.inv (.inl rfl)) (by decide) rfl at_scan (fun _ => hD) (fun _ h => .inl h) (fun _ h => .inr (.inr (.inl ⟨0, by decide, h⟩)))
    (fun j hj n => by unfold R; rw [ite_eq_right n]; exact rest_prog hj n) jn (fun _ _ => by rw [ha]; rfl)
  rw [ha] at h; exact h
end DemoAm
end A64proof
