import A64proof.Check
import A64proof.Handler

/-!
# The hypotheses can all hold: one program, all the way

`function_returns` has many hypotheses about the program, the machine, the process's words and the run.  If no machine met
them all it would say nothing.  Here is one that does: a program of three functions, in memory as the translator writes
it, that calls, pushes and pops, keeps a word in a frame slot, stores and loads, writes a character, arms a handler and
is brought back to it by a longjmp out of a callee.  `demo_runs` has no hypothesis left.
-/
namespace A64proof
namespace Demo
open Mvmproof

/-- Where the program stores its word. -/
def cell : UInt64 := 0x50000000

def body0 : Array Ins := #[
  .op (.li 4 cell), .op (.li 0 42), .fr (.slotSet 0 4), .fr (.push 0),
  .call 1,                       -- VR := 84
  .fr (.pop 1), .op (.add 1 1 16), .op (.store 4 1 3),
  .op (.li 0 84), .serial,       -- "*"
  .setjmp none, .br (.bnnull 16) 13,
  .call 2,                       -- comes back at 11, VR being T
  .fr (.slotRef 4 0), .op (.load 16 4 3), .ret]
def body1 : Array Ins := #[.op (.add 16 0 0), .ret]
def body2 : Array Ins := #[.longjmp none]

/-! ## The words: laid out as the translator does, calls and branches by offset -/

/-- The words of an instruction at word `a`; `ent` and `adr` are where the calls and the branches go. -/
def words [Loc] (ent adr : Nat → Nat) (push pop : Nat) (a : Nat) : Ins → List UInt32
  | .op o => emit o
  | .fr o => emitF o
  | .br o t => brT o ((adr t : Int) - (a + (brT o 0).length - 1 : Nat))
  | .call g => [eBl ((ent g : Int) - a)]
  | .ret => retT
  | .serial => serialT
  | .setjmp _ => setjmpT [eBl ((push : Int) - (a + 5 : Nat))]
  | .longjmp _ => longjmpT [eBl ((pop : Int) - (a + 12 : Nat))]
  | _ => []

def starts [Loc] : Nat → List Ins → List Nat
  | a, [] => [a]
  | a, i :: l => a :: starts (a + (words (fun _ => 0) (fun _ => 0) 0 0 0 i).length) l

def pushAt : Nat := 0
def popAt : Nat := hPushT.length
def entN (n : Nat) (h : n ≤ 256) (a : Nat) (b : Array Ins) : Array Nat := letI := Loc.of n h; (starts (a + prologueT.length) b.toList).toArray
def e0 : Nat := (popAt + hPopT.length + 3) / 4 * 4
def adr0 : Array Nat := entN 1 (by decide) e0 body0
def e1 : Nat := (adr0.getD 16 0 + 3) / 4 * 4
def adr1 : Array Nat := entN 0 (by decide) e1 body1
def e2 : Nat := (adr1.getD 2 0 + 3) / 4 * 4
def adr2 : Array Nat := entN 0 (by decide) e2 body2
def entD : Nat → Nat := fun g => if g = 0 then e0 else if g = 1 then e1 else e2

def fnWords (n : Nat) (h : n ≤ 256) (adr : Array Nat) (b : Array Ins) : List UInt32 :=
  letI := Loc.of n h
  prologueT ++ (List.range b.size).flatMap fun i => words entD (adr.getD · 0) pushAt popAt (adr.getD i 0) (b.getD i .ret)

def padTo (k : Nat) (l : List UInt32) : List UInt32 := l ++ List.replicate (k - l.length) eNop

def code : Array UInt32 := (padTo e2 (padTo e1 (padTo e0 (hPushT ++ hPopT) ++ fnWords 1 (by decide) adr0 body0) ++
  fnWords 0 (by decide) adr1 body1) ++ fnWords 0 (by decide) adr2 body2).toArray

def base : Nat := 0x400000

def img : Img := { code := code, base := base, fns := #[⟨1, e0, e0, body0, adr0, #[]⟩, ⟨0, e1, e1, body1, adr1, #[]⟩, ⟨0, e2, e2, body2, adr2, #[]⟩] }
theorem placed : Placed img.prog img.code.toList img.base img.ent img.obj img.adr img.cch := Img.placedB_sound (by decide +kernel)

/-! ## The process: 1 MB of stack, no card table, no bitmaps, a kernel that takes what it is given -/

def fs : UInt64 := 0x80000000

def env : Env where
  lo := 0x40000000
  hi := 0x40100000
  T x := Cfg x ∨ Hw fs x ∨ Hs fs x
  C _ := False
  H _ := False
  fs := fs
  g _ := 0
  kern _ := { ret := 1 }

theorem cfg_lt {x : UInt64} (h : Cfg x) : 0x10000000 ≤ x.toNat ∧ x.toNat < 0x10001000 := by
  have := x.toNat_lt
  rcases h with h | h | h
  · rw [toNat_sub, show hdr.toNat = 0x10000CE0 from rfl] at h; omega
  · rw [toNat_sub, show thr.toNat = 0x10000DB8 from rfl] at h; omega
  · unfold NotCfg at h
    simp only [Classical.not_forall] at h
    obtain ⟨cfg, hc, h⟩ := h
    rw [toNat_sub] at h
    rcases hc with rfl | rfl | rfl
    · rw [show ((0x10000000 : UInt64) + UInt64.ofNat 0xE00).toNat = 0x10000E00 from rfl] at h; omega
    · rw [show ((0x10000000 : UInt64) + UInt64.ofNat 0xE18).toNat = 0x10000E18 from rfl] at h; omega
    · rw [show ((0x10000000 : UInt64) + UInt64.ofNat 0xE40).toNat = 0x10000E40 from rfl] at h; omega

theorem win_lt {x : UInt64} (h : Hw fs x ∨ Hs fs x) : 0x90000000 ≤ x.toNat ∧ x.toNat < 0x90020000 := by
  have := x.toNat_lt
  rw [hw_iff, hs_iff, toNat_sub, show fs.toNat = 0x80000000 from rfl] at h; omega

theorem env_ok : env.Ok where
  hi := by decide
  cfg _ h := .inl h
  apart x h := by
    show x.toNat < 0x40000000 ∨ 0x40100000 ≤ x.toNat
    rcases h with h | h
    · have := cfg_lt h; omega
    · have := win_lt h; omega
  tab h := absurd (show tbl env.g = 0 by decide +kernel) h
  bitsT _ h := h.elim
  hT x h := ⟨.inr h, fun h' => by have := cfg_lt h'; have := win_lt h; omega⟩
  bits cfg hc h := by
    rcases hc with rfl | rfl
    · exact absurd (show cw env.g 0xE18 = 0 by decide +kernel) h
    · exact absurd (show cw env.g 0xE40 = 0 by decide +kernel) h

theorem cell_o (i : Nat) (h : i < 8) : env.O (cell + i.toUInt64) := by
  have e : (cell + i.toUInt64).toNat = 0x50000000 + i := by
    rw [toNat_add, show cell.toNat = 0x50000000 from rfl, show i.toUInt64.toNat = i by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega]
    omega
  refine ⟨.inr (by show 0x40100000 ≤ _; omega), fun h' => ?_⟩
  rcases h' with h' | h'
  · have := cfg_lt h'; omega
  · have := win_lt h'; omega

/-! ## The machine -/

def nil : UInt64 := 0x60000001
def back : UInt64 := 0x700000

/-- About to run the program's first function, called from `back`. -/
def m0 : A where
  pc := UInt64.ofNat (base + 4 * e0)
  reg r := if r = 18 then 0x10000000 else if r = 26 then nil else if r = 30 then back else 0
  sp := 0x40100000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  tp := fs

/-- The spec's state: NIL is all that is known. -/
def s0 : S := ⟨fun v => if v = 19 then nil else 0, none, none, fun _ => 0⟩
def K0 : Nat → Bool := fun v => v != 19

theorem entry : @Entry (Loc.of 1 (by decide)) env K0 s0 [] none m0 := by
  letI := Loc.of 1 (by decide)
  refine ⟨env_ok, fun v p hp hk => ?_, ⟨rfl, rfl⟩, rfl, by decide, by decide, fun _ _ => rfl, fun _ _ => rfl, fun j w h => ?_, fun w h => ?_⟩
  · have : v = 19 := by simpa [K0] using hk
    subst this; cases hp; rfl
  · simp at h
  · cases h

theorem win0 : Win fs [⟨0, 0, 0⟩] m0.mem := by
  refine ⟨[], ⟨0, 0, 0⟩, rfl, by decide, ⟨by decide +kernel, fun i f h => ?_⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp at h

/-! ## The run -/

theorem run2 {z : Nat} {B : Act} {K : Nat → Bool} (hf : Fits 0 B.stack.length z) (ht : tpOf env B.w = fs) (h : 0 < B.hd) :
    Runs env img.prog 2 0 z B K (.thr B.hd B.thrown (B.kThrown K) B K B.w) := .longjmp (F := ⟨0, body2.toList⟩) rfl hf rfl nofun ht h

theorem run1 {z : Nat} {B : Act} {K : Nat → Bool} (hf : Fits 0 B.stack.length z) (h0 : K 0 = false) (h : B.hd = B.hd0) :
    ∃ r Kr, Runs env img.prog 1 0 z B K (.ret r Kr B.w) ∧ r.reg 16 = B.s.reg 0 + B.s.reg 0 ∧ r.reg 19 = B.s.reg 19 ∧ r.mem = B.s.mem ∧ Kr 16 = false ∧ Kr 19 = K 19 := by
  refine ⟨_, _, .op (F := ⟨0, body1.toList⟩) (o := .add 16 0 0) rfl hf rfl ⟨⟨by decide, by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩ rfl nofun
    (.ret (F := ⟨0, body1.toList⟩) rfl hf rfl h), rfl, rfl, rfl, ?_, ?_⟩
  · simp [uses, h0]
  · simp [Mvmproof.reads]
  · simp [Mvmproof.writes]
  · intro h; exact absurd h (by decide)
  · intro h; exact absurd h (by decide)
  · simp [kAfter, kdef, defs, kO, aliasMov, kill]
  · simp [kAfter, kdef, defs, kO, aliasMov, kill, other]

/-- Function 0 from instruction `pc` on ends in an `R` of which `Q`. -/
def Ex (pc : Nat) (B : Act) (K : Nat → Bool) (Q : End → Prop) : Prop := ∃ R, Runs env img.prog 0 pc 0x100000 B K R ∧ Q R

variable {pc : Nat} {B : Act} {K : Nat → Bool} {Q : End → Prop}

def F0 : Fn := ⟨1, body0.toList⟩

theorem fits (h : B.stack.length ≤ 1) : Fits F0.n B.stack.length 0x100000 := by
  show 112 + (80 + 8 * 1) + 16 * B.stack.length + 16 ≤ 0x100000; omega

theorem ex_op {o : Op} {s' : S} (hl : B.stack.length ≤ 1) (hi : F0.body[pc]? = some (.op o)) (hc : Can env K B.s o) (hs : step B.s o = .next s')
    (h : Ex (pc + 1) { B with s := outS o B.s s' } (kAfter o K) Q) (hb : pairOf B.s.reg o = none := by rfl) : Ex pc B K Q :=
  have ⟨R, r, q⟩ := h; ⟨R, .op (F := F0) rfl (fits hl) hi hc hs (by rw [hb]; nofun) r, q⟩

/-- An instruction that touches no memory. -/
theorem can {o : Op} {s : S} (h : o.ok) (h1 : Covered o = true) (h2 : ∀ v ∈ uses o, K v = false) (h3 : Mvmproof.reads s o = []) (h4 : Mvmproof.writes s o = [])
    (h5 : InAlloc o = false) (h6 : InCheck o = false) : Can env K s o :=
  ⟨h, h1, h2, by simp [h3], by simp [h4], by simp [h5], by simp [h6]⟩

theorem ex_fr {o : FOp} {B' : Act} (hl : B.stack.length ≤ 1) (hi : F0.body[pc]? = some (.fr o)) (ho : o.ok) (hu : ∀ v ∈ usesF o, K v = false)
    (hs : stepF 1 K B o = some B') (h : Ex (pc + 1) B' (kF K B o) Q) : Ex pc B K Q :=
  have ⟨R, r, q⟩ := h; ⟨R, .fr (F := F0) rfl (fits hl) hi ho hu hs r, q⟩

/-- It returned, with 126 in VR and in the cell. -/
def Done (w : List Ev) : End → Prop
  | .ret r Kr w' => w' = w ∧ r.reg 16 = 126 ∧ read64 r.mem cell = 126 ∧ Kr 16 = false
  | _ => False

/-- From the landing on: VR is T, slot 0 the cell's address. -/
theorem tail {w : List Ev} (h0 : B.stack = []) (h1 : B.slot 0 = some cell) (h2 : read64 B.s.mem cell = 126) (h3 : B.hd = 0) (h4 : B.hd0 = 0) (h5 : B.w = w) :
    Ex 13 B K (Done w) := by
  have hl : B.stack.length ≤ 1 := by simp [h0]
  refine ex_fr (o := .slotRef 4 0) (B' := B.set 4 cell) hl rfl (show okReg 4 by decide) (by simp [usesF]) (by simp [stepF, h1]) ?_
  refine ex_op (o := .load 16 4 3) hl rfl ⟨⟨by decide, by decide, by decide⟩, by decide, ?_, ?_, by simp [Mvmproof.writes], fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ rfl ?_
  · simp [uses, kF, kill]
  · intro p hp i hi
    have : p = (cell, 8) := by simpa [Mvmproof.reads, Act.set, S.set, upd] using hp
    subst this; exact cell_o i hi
  · refine ⟨_, .ret (F := F0) rfl (fits hl) rfl (h3.trans h4.symm), h5, ?_, h2, ?_⟩
    · show readZ B.s.mem cell 8 = 126; rw [← h2]; exact @readZ_8 (Loc.of 1 (by decide)) _ _
    · simp [kAfter, kdef, defs, kO, aliasMov, kill]

/-- From the `setjmp`: the callee's longjmp comes back to it. -/
theorem mid {w : List Ev} (h0 : B.stack = []) (h1 : B.slot 0 = some cell) (h2 : read64 B.s.mem cell = 126) (h3 : B.hd = 0) (h4 : B.hd0 = 0) (h5 : B.w = w)
    (hn : B.s.reg 19 = nil) (hk : K 19 = false) (ht : tpOf env w = fs) :
    Ex 10 B K (Done w) := by
  have hl : B.stack.length ≤ 1 := by simp [h0]
  have hi : ∀ K' : Nat → Bool, K' 16 = false → K' 19 = false → ∀ v ∈ uses (.bnull 16), K' v = false := fun K' a b v hv => by
    simp only [uses, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption
  -- on the way in: VR is NIL, and the callee throws
  have b : ∃ s Kt K', Runs env img.prog 0 11 0x100000 (arm K B) (kill K 16) (.thr (B.hd + 1) s Kt { arm K B with s := (arm K B).s.clobber } K' w) ∧ s.mem = B.s.mem ∧ s.reg 19 = nil ∧ Kt 19 = false := by
    subst h5
    have c := run2 (z := down F0.n B.stack.length 0x100000) (B := Act.goIn { arm K B with s := (arm K B).s.clobber } B.stack) (K := kIn (kAfter (.bnnull 16) (kill K 16)))
      (by show 112 + (80 + 8 * 0) + 16 * 0 + 16 ≤ 0x100000 - 112 - (80 + 8 * 1) - 16 * B.stack.length; omega) ht (Nat.succ_pos B.hd)
    refine ⟨_, _, _, .brNext (F := F0) (o := .bnnull 16) (t := 13) (s' := (arm K B).s.clobber) rfl (fits hl) rfl rfl (show okReg 16 by decide)
      (hi _ (by simp [kill]) (by simp [kill, other, hk])) (by simp [step, branch, arm, S.set, upd, S.clobber])
      (.callT (gs := []) (F := F0) rfl (fits hl) rfl (by decide +kernel) c), rfl, hn, ?_⟩
    simp [Mvmproof.Act.kThrown, kIn, kAfter, kdef, defs, kO, kill, other, hk]
  obtain ⟨s, Kt, K', b, bm, bn, bk⟩ := b
  let B1 : Act := { arm K B with s := (arm K B).s.clobber }
  -- back from it: VR is T
  have t : Ex 13 { land B s Kt B1 w with s := (land B s Kt B1 w).s.clobber } (kAfter (.bnnull 16) (kLand Kt B1 K')) (Done w) :=
    tail (by simp [land, B1, arm, h0]) (by simp [land, B1, arm, h1]) (by show read64 s.mem cell = 126; rw [bm, h2]) h3 h4 rfl
  obtain ⟨R, r, q⟩ := t
  refine ⟨R, .caught (gs := []) (F := F0) rfl (fits hl) rfl nofun (by rw [h5]; exact ht) hk (by omega) b (Nat.le_refl _) (.brJump (F := F0) (o := .bnnull 16) (t := 13) rfl (fits (by simp [land, B1, arm, h0])) rfl rfl (show okReg 16 by decide)
    (hi _ (by simp [kLand]) (by simp [kLand, bk])) ?_ r), q⟩
  have : (tW != nil) = true := by decide
  simp [step, branch, land, S.clobber, bn, this]
  rfl

theorem ex_call (hl : B.stack.length ≤ 1) (h0 : K 0 = false) (h : ∀ r Kr, r.reg 16 = B.s.reg 0 + B.s.reg 0 → r.reg 19 = B.s.reg 19 → r.mem = B.s.mem → Kr 16 = false → Kr 19 = kIn K 19 →
    Ex 5 (backA B r B.w) (kBack K Kr) Q) : Ex 4 B K Q := by
  obtain ⟨r, Kr, hr, r16, r19, rm, k16, k19⟩ := run1 (z := down F0.n B.stack.length 0x100000) (B := B.goIn B.stack) (K := kIn K)
    (by show 112 + (80 + 8 * 0) + 16 * 0 + 16 ≤ 0x100000 - 112 - (80 + 8 * 1) - 16 * B.stack.length; omega) (by simp [kIn, h0]) rfl
  obtain ⟨R, r', q⟩ := h r Kr r16 r19 rm k16 k19
  exact ⟨R, .call (F := F0) rfl (fits hl) rfl (by decide +kernel) hr r', q⟩

theorem ex_serial (hl : B.stack.length ≤ 1) (h0 : K 0 = false)
    (h : Ex 10 { B with s := B.s.clobber, w := .out (sarW (B.s.reg 0) 1).toUInt8 :: B.w, fp := fun _ => none } (kOut K) Q) : Ex 9 B K Q :=
  have ⟨R, r, q⟩ := h
  ⟨R, .serial (F := F0) rfl (fits hl) rfl (by show 112 + (80 + 8 * 1) + 16 * (B.stack.length + 1) + 16 ≤ 0x100000; omega) h0 (fun _ => rfl) r, q⟩

/-- From the call's return to the `setjmp`. -/
theorem after (h0 : B.stack = [some 42]) (h1 : B.slot 0 = some cell) (h3 : B.hd = 0) (h4 : B.hd0 = 0) (h5 : B.w = [])
    (h16 : B.s.reg 16 = 84) (k16 : K 16 = false) (hn : B.s.reg 19 = nil) (hk : K 19 = false) (r4 : B.s.reg 4 = cell) (k4 : K 4 = false) :
    Ex 5 B K (Done [.out 42]) := by
  refine ex_fr (o := .pop 1) (B' := { B.set 1 42 with stack := [] }) (by simp [h0]) rfl (show okReg 1 by decide) (by simp [usesF]) (by simp [stepF, h0]) ?_
  have e : kF K B (.pop 1) = kill K 1 := by simp [kF, h0]
  rw [e]
  refine ex_op (o := .add 1 1 16) (show 0 ≤ 1 by decide) rfl (can (show okReg 1 ∧ okReg 1 ∧ okReg 16 by decide) (by decide) (by simp [uses, kill, other, k16]) rfl rfl rfl rfl) rfl ?_
  refine ex_op (o := .store 4 1 3) (show 0 ≤ 1 by decide) rfl ⟨show okReg 4 ∧ okReg 1 ∧ 3 < 4 by decide, by decide, ?_, by simp [Mvmproof.reads], ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ rfl ?_
  · simp [uses, kAfter, kdef, defs, kO, aliasMov, kill, other, k4]
  · intro p hp i hi
    have : p = (cell, 8) := by simpa [Mvmproof.writes, Act.set, S.set, upd, outS, S.clobber, InBarrier, InAlloc, r4] using hp
    subst this; exact cell_o i hi
  refine ex_op (o := .li 0 84) (show 0 ≤ 1 by decide) rfl (can (show okReg 0 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl ?_
  refine ex_serial (show 0 ≤ 1 by decide) ?_ ?_
  · simp [kAfter, kdef, defs, kO, aliasMov, kill]
  refine mid rfl h1 ?_ h3 h4 (by show Ev.out (sarW 84 1).toUInt8 :: B.w = _; rw [h5, show (sarW 84 1).toUInt8 = 42 by decide +kernel]) hn (by simp [kOut, kAfter, kdef, defs, kO, aliasMov, kill, other, hk]) rfl
  show read64 (writeN B.s.mem (B.s.reg 4) (42 + B.s.reg 16) 8) cell = 126
  rw [r4, h16, @writeN_8 (Loc.of 1 (by decide)), read64_write64]; rfl

/-- From the start to the call. -/
theorem start_ok : Ex 0 (start s0 [] none 0 0 []) K0 (Done [.out 42]) := by
  refine ex_op (o := .li 4 cell) (by decide) rfl (can (show okReg 4 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl ?_
  refine ex_op (o := .li 0 42) (by decide) rfl (can (show okReg 0 by decide) (by decide) (by simp [uses]) rfl rfl rfl rfl) rfl ?_
  refine ex_fr (o := .slotSet 0 4) (by decide) rfl (show okReg 4 by decide) (by decide) rfl ?_
  refine ex_fr (o := .push 0) (by decide) rfl (show okReg 0 by decide) (by decide) rfl ?_
  refine ex_call (by decide) (by decide) fun r Kr r16 r19 rm k16 k19 => ?_
  exact after (by simp [backA, kF, stepF, start, known]; rfl) rfl rfl rfl rfl
    (by show r.reg 16 = 84; rw [r16]; rfl) k16 (by show r.reg 19 = nil; rw [r19]; rfl) (by show Kr 19 = false; rw [k19]; rfl) rfl rfl

theorem pc0 : img.prog.pad 0 = none ∧ m0.pc.toNat = img.base + 4 * img.ent 0 ∨ m0.pc.toNat = img.base + 4 * img.obj 0 := .inl (by decide +kernel)
theorem sp0 : m0.sp.toNat = env.lo + 0x100000 := by decide +kernel

theorem fn0 : img.prog.fn 0 = some F0 := rfl

theorem ret_ok {r : S} {Kr : Nat → Bool} {w' : List Ev} (h : Runs env img.prog 0 0 0x100000 (start s0 [] none 0 0 []) K0 (.ret r Kr w')) (h16 : Kr 16 = false) :
    GoesK env.kern img.code.toList img.base m0 [] (fun m' l' => m'.pc = m0.reg 30 ∧ m'.sp = m0.sp ∧ m'.reg 0 = r.reg 16 ∧
      (∀ x : UInt64, env.O x → m'.mem x.toNat = r.mem x.toNat) ∧ Win env.fs [⟨0, 0, 0⟩] m'.mem ∧ LogOkA env.O w' l') := by
  refine (function_returns placed fn0 h pc0 entry sp0 (L := [⟨0, 0, 0⟩]) (l := []) rfl win0 rfl trivial).mono ?_
  intro m' l' h
  exact ⟨h.1, h.2.1, h.2.2.2.1 16 0 rfl (by decide) h16, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- **A concrete run, with nothing assumed.**  From `m0` the machine comes back to `back` with SP as it was, 126 in x0 and
in the cell, and one byte out, "*". -/
theorem demo_runs : GoesK env.kern img.code.toList img.base m0 [] (fun m' l' => m'.pc = back ∧ m'.sp = m0.sp ∧ m'.reg 0 = 126 ∧
    read64 m'.mem cell = 126 ∧ Win fs [⟨0, 0, 0⟩] m'.mem ∧ LogOkA env.O [.out 42] l') := by
  obtain ⟨R, h, q⟩ := start_ok
  cases R with
  | ret r Kr w' gs =>
    cases gs with
    | cons => exact q.elim
    | nil =>
    obtain ⟨q1, q2, q3, q4⟩ := q
    subst q1
    refine (ret_ok h q4).mono fun m' l' h => ⟨h.1, h.2.1, h.2.2.1.trans q2, ?_, h.2.2.2.2⟩
    rw [← q3]; exact @read64_agree (Loc.of 1 (by decide)) _ _ _ fun i hi => h.2.2.2.1 _ (cell_o i hi)
  | thr => exact q.elim
  | exit => exact q.elim
  | stop => exact q.elim
  | away => exact q.elim
  | coll => exact q.elim

end Demo
end A64proof
