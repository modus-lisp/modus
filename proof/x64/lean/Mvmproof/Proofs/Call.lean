import Mvmproof.Proofs.CryptRep
import Mvmproof.Proofs.Zero
import Mvmproof.Proofs.Ask
import Mvmproof.Program
import Mvmproof.Proofs.FnAddr
import Mvmproof.Proofs.AddChk
import Mvmproof.Proofs.Cenv
import Mvmproof.Proofs.CopyArgs
import Mvmproof.Proofs.HandlerBare
import Mvmproof.Proofs.Syscall
import Mvmproof.Proofs.Traps
import Mvmproof.Proofs.FpSeg
import Mvmproof.Proofs.BlkRep
import Mvmproof.Proofs.Ctx
import Mvmproof.Proofs.GcEnd
import Mvmproof.Proofs.Sweep

/-!
# A function returns

`runs_ok`: when the program is in memory (`Placed`) and the spec has a run of function `f`
(`Runs`), the machine, started where the spec is, gets to where the run ends (`Fin`).  A run to
its `:ret`: the return address with the stack popped, the caller's RBP and RBX back, the spec's
result in the registers and the heap, every byte above the return address as it was, and the
handler stack as at the entry.  A run that ends in a longjmp: the handler's frame, the handler
stack without it, the spec's heap, and either the caller's stack as it was (a handler of the
caller's) or the stack as the handler's owner left it (`Snap`).  A run that exits: the `exit_group` call.
A run that ends in a switch away: some other context has just jumped to one saved on this stack; the
registers and the memory are the ones it left, and this stack is as the run left it (`Away`).
In all of them the kernel has been asked what the spec's run asked it (`Asked`).  By induction on the run: a
call uses the theorem for the callee's run, a `setjmp` whose body longjmps back to it the
theorem for the body's.
-/
namespace Mvmproof
variable [Gca]

/-- The machine after `f`'s return, `c` being the frame it ran in. -/
structure Ret (c : Ctx) (r : S) (Kr : Nat → Bool) (m : X) : Prop where
  rip : ∀ a : UInt64, a.toNat = c.bp.toNat + 8 → m.rip = (read64 c.M0 a).toNat
  rsp : (m.reg 4).toNat = c.bp.toNat + 16
  rbp : m.reg 5 = read64 c.M0 c.bp
  rbx : m.reg 3 = c.rbx
  regs : ∀ v p, phys v = some p → v ≠ 4 → Kr v = false → m.reg p = r.reg v
  heap : ∀ x, c.O x → m.mem x.toNat = r.mem x.toNat
  up : ∀ x : Nat, c.bp.toNat + 8 ≤ x → x < c.hi → m.mem x = c.M0 x

/-- The machine after a longjmp to the handler at depth `d` of `L`: at its frame, VR (RAX) T,
the handler stack without it, the heap the spec's `s`, VA, VL and VN `s`'s but for `Kt`. -/
structure Thrown (c : Ctx) (L : List Hfr) (d : Nat) (s : S) (g : UInt64) (Kt : Nat → Bool) (m : X) : Prop where
  fr : ∃ f, L[d]? = some f ∧ m.rip = f.ip.toNat ∧ m.reg 4 = f.rsp ∧ m.reg 5 = f.rbp
  rax : m.reg 0 = tWord
  win : Win c.fs (L.take d) m.mem
  heap : ∀ x, c.O x → m.mem x.toNat = s.mem x.toNat
  regs : ∀ v p, phys v = some p → 17 ≤ v → Kt v = false → m.reg p = s.reg v
  sb : m.sb = ⟨c.fs, g⟩

/-- The machine `ml` represented `B` (the handler stack aside), and `m` has the stack from
`ml`'s RSP up, and from `sp`, as `ml` had it. -/
def Snap (c : Ctx) (B : Act) (KB : Nat → Bool) (sp : Nat) (m : X) : Prop :=
  ∃ ml : X, ∃ HM, ARep { c with HM := HM } KB B ml ∧
    ∀ x : Nat, (ml.reg 4).toNat ≤ x → sp ≤ x → x < c.hi → m.mem x = ml.mem x

/-- The same frame, to its epilogue and its callers. -/
structure SameFr (c c' : Ctx) : Prop where
  env : c'.toEnv = c.toEnv
  bp : c'.bp = c.bp
  rbx : c'.rbx = c.rbx
  M0 : ∀ x : Nat, c.bp.toNat ≤ x → x < c.hi → c'.M0 x = c.M0 x

/-- The handler stack `L'` still has `L`'s frames up to depth `lo`. -/
def LowH (lo : Nat) (L L' : List Hfr) : Prop := L'.take (min (lo + 1) L.length) = L.take (lo + 1)

/-- The machine just after another context's jump back to this stack: the registers `r`, the bases `b`, the heap `M`,
the handler stack `h` deep, this stack from its RSP up as `B` left it (the words below nobody keeps). -/
structure Away (c : Ctx) (L : List Hfr) (n lo h : Nat) (r : Nat → UInt64) (M : Nat → UInt8) (b : Bases) (B : Act) (KB : Nat → Bool) (m : X) : Prop where
  rip : m.rip = (r 0).toNat
  regs : m.reg = r
  heap : ∀ x, c.O x → m.mem x.toNat = M x.toNat
  sb : m.sb = b
  win : ∃ L', L'.length = h + 1 ∧ h ≤ 512 ∧ Win c.fs L' m.mem ∧ LowH lo L L'
  up : ∀ x : Nat, c.bp.toNat + 8 ≤ x → (r 4).toNat ≤ x → x < c.hi → m.mem x = c.M0 x
  fr : ∃ c', SameFr c c' ∧ c'.n = n ∧ Snap c' B KB (r 4).toNat m

/-- Where a run of an activation in frame `c` ends, `h0` handlers armed at its entry, `L` the
handler stack at the run's start. -/
def Fin (c : Ctx) (h0 : Nat) (L : List Hfr) : Ends → X → Prop
  | .ret r Kr b _, m => Ret c r Kr m ∧ Win c.fs (L.take (h0 + 1)) m.mem ∧ m.sb = b
  | .thr d s g Kt B KB _, m => Thrown c L d s g Kt m ∧
      (d ≤ h0 → ∀ x : Nat, c.bp.toNat + 8 ≤ x → x < c.hi → m.mem x = c.M0 x) ∧ (h0 < d → Snap c B KB 0 m)
  | .away n lo h r M b B KB _, m => Away c L n lo h r M b B KB m
  | .exit cd s _, m => m.reg 0 = 231 ∧ m.reg 7 = cd ∧ ∀ x, c.O x → m.mem x.toNat = s.mem x.toNat
  | .stop _ s K _, m => (∀ v p, phys v = some p → K v = false → m.reg p = s.reg v) ∧ ∀ x, c.O x → m.mem x.toNat = s.mem x.toNat
  | .moved ρ R, m => c.Al ∧ Fin (c.mv ρ) h0 L R m
  | .off _, _ => True

/-- `Fin` does not look at the handler stack's bytes of the frame. -/
theorem Fin.ctx {c : Ctx} {HM : Nat → UInt8} {h0 : Nat} {L : List Hfr} {R : Ends} {m : X}
    (h : Fin { c with HM := HM } h0 L R m) : Fin c h0 L R m := by
  induction R generalizing c with
  | exit | stop => exact h
  | off => trivial
  | moved ρ R ih => exact ⟨h.1, ih (c := c.mv ρ) h.2⟩
  | ret r Kr b => exact ⟨⟨h.1.rip, h.1.rsp, h.1.rbp, h.1.rbx, h.1.regs, h.1.heap, h.1.up⟩, h.2⟩
  | thr d s g Kt B KB =>
    obtain ⟨T, a, b⟩ := h
    exact ⟨⟨T.fr, T.rax, T.win, T.heap, T.regs, T.sb⟩, a, b⟩
  | away =>
    obtain ⟨c', ⟨e1, e2, e3, e4⟩, x⟩ := h.fr
    exact ⟨h.rip, h.regs, h.heap, h.sb, h.win, h.up, c', ⟨e1, e2, e3, e4⟩, x⟩

/-- A run that began after a collection: what it says of the frame as it was before. -/
theorem Fin.mv {c : Ctx} {ρ : UInt64 → UInt64} {h0 : Nat} {L : List Hfr} {R : Ends} {m : X} (al : c.Al)
    (h : Fin (c.mv ρ) h0 L R m) : Fin c h0 L (R.mv ρ) m := by
  cases R with
  | exit | stop => exact h
  | off => trivial
  | moved ρ' R =>
    have h2 := h.2
    rw [Ctx.mv_mv al] at h2
    exact ⟨al, h2⟩
  | _ => exact ⟨al, h⟩

theorem LowH.append {lo : Nat} {L L' : List Hfr} {f : Hfr} (h : LowH lo (L ++ [f]) L') : LowH lo L L' := by
  unfold LowH at *
  have := congrArg (List.take L.length) h
  rw [List.take_take, List.take_take, List.length_append, List.length_singleton, List.take_append_of_le_length (Nat.min_le_left _ _)] at this
  rw [show min (lo + 1) L.length = min L.length (min (lo + 1) (L.length + 1)) by omega, this, Nat.min_comm, ← List.take_take, List.take_length]

theorem LowH.drop {lo hd : Nat} {L L' : List Hfr} (hl : L.length = hd + 1) (hp : 0 < hd) (h : LowH lo L.dropLast L') :
    LowH (min lo (hd - 1)) L L' := by
  unfold LowH at *
  rw [List.length_dropLast, hl, Nat.add_sub_cancel, List.dropLast_eq_take, hl, Nat.add_sub_cancel, List.take_take] at h
  rw [hl, show min (min lo (hd - 1) + 1) (hd + 1) = min (lo + 1) hd by omega, h]; congr 1; omega

theorem LowH.full {lo hd : Nat} {L L' : List Hfr} (hl : L.length = hd + 1) (hp : hd ≤ lo) (h : LowH lo L L') : L'.take (hd + 1) = L := by
  unfold LowH at h
  rw [hl, Nat.min_eq_right (by omega), List.take_of_length_le (l := L) (by omega)] at h; exact h

theorem LowH.trans {lo hd : Nat} {L L' L2 : List Hfr} (hl : L.length = hd + 1) (h1 : L'.take (hd + 1) = L) (h : LowH lo L' L2) :
    LowH lo L L2 := by
  unfold LowH at *
  have hle : hd + 1 ≤ L'.length := by have := congrArg List.length h1; rw [List.length_take] at this; omega
  have := congrArg (List.take (hd + 1)) h
  rw [List.take_take, List.take_take] at this
  rw [hl, show min (lo + 1) (hd + 1) = min (hd + 1) (min (lo + 1) L'.length) by omega, this, Nat.min_comm, ← List.take_take, h1]

/-- The frame's bytes from its RBP up are what `ARep` says of `M0`. -/
theorem ARep.fr {c c' : Ctx} {HM : Nat → UInt8} {K : Nat → Bool} {A : Act} {m : X} (hs : SameFr c c') (hn : c'.n = c.n)
    (h : ARep { c' with HM := HM } K A m) : ARep { c with HM := HM } K A m := by
  obtain ⟨e, n, bp, rbx, M0, HM0⟩ := c'
  obtain ⟨rfl, e2, e3, e4⟩ := hs
  dsimp only at e2 e3 hn e4
  subst e2 e3 hn
  have ht := h.top; have hh := h.hi
  dsimp only at ht hh
  exact { h with
    up := fun x h1 h2 => (h.up x h1 h2).trans (e4 x h1 h2)
    args := fun j w hj a e => by
      have hj' := (List.getElem?_eq_some_iff.mp hj).1
      dsimp only at e ⊢
      rw [← h.args j w hj a e]
      exact rd_congr (by omega) fun x h1 h2 => (e4 x (by omega) (by omega)).symm }

theorem SameFr.refl (c : Ctx) : SameFr c c := ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩
theorem SameFr.trans {c c1 c2 : Ctx} (h : SameFr c c1) (h' : SameFr c1 c2) : SameFr c c2 := by
  refine ⟨h'.env.trans h.env, h'.bp.trans h.bp, h'.rbx.trans h.rbx, fun x h1 h2 => ?_⟩
  have e : c1.hi = c.hi := by rw [h.env]
  rw [h'.M0 x (by rw [h.bp]; exact h1) (by rw [e]; exact h2)]; exact h.M0 x h1 h2

theorem SameFr.mv {c c' : Ctx} {ρ : UInt64 → UInt64} (h : SameFr c c') (al : c.Al) : SameFr (c.mv ρ) (c'.mv ρ) := by
  refine ⟨h.env, h.bp, congrArg ρ h.rbx, fun x h1 h2 => ?_⟩
  show mvMem ρ 0 c'.hi c'.M0 c'.M0 x = mvMem ρ 0 c.hi c.M0 c.M0 x
  rw [show c'.hi = c.hi by rw [h.env]]
  exact mvMem_congr al.2.1 al.1 al.2.2 h.M0 (Nat.zero_le _) (Nat.zero_le _) h1 h2

/-- `Fin` says of the frame what its callers see; and the frame's own size where the run ends in it. -/
theorem Fin.fr {c c' : Ctx} {h0 : Nat} {L : List Hfr} {R : Ends} {m : X} (hs : SameFr c c') (hn : c'.n = c.n ∨ ∀ d, R.to = some d → d ≤ h0)
    (ht : c.bp.toNat + 16 ≤ c.hi) (hh : c.hi < 2 ^ 64) (h : Fin c' h0 L R m) : Fin c h0 L R m := by
  induction R generalizing c c' with
  | moved ρ R ih =>
    have al : c.Al := by have := h.1; unfold Ctx.Al at *; rw [hs.env, hs.bp] at this; exact this
    exact ⟨al, ih (hs.mv al) hn ht hh h.2⟩
  | exit | stop =>
    have e := hs.env
    obtain ⟨_, n, bp, rbx, M0, HM0⟩ := c'
    cases e; exact h
  | off => trivial
  | ret r Kr b =>
    obtain ⟨e, n, bp, rbx, M0, HM0⟩ := c'
    obtain ⟨rfl, e2, e3, e4⟩ := hs
    dsimp only at e2 e3 e4
    subst e2 e3
    obtain ⟨R, W⟩ := h
    refine ⟨⟨fun a ha => ?_, R.rsp, ?_, R.rbx, R.regs, R.heap, fun x h1 h2 => ?_⟩, W⟩
    · rw [R.rip a ha]; dsimp only
      rw [rd_congr (by omega) fun x h1 h2 => e4 x (by omega) (by omega)]
    · rw [R.rbp]; exact rd_congr (by show c.bp.toNat + 8 ≤ _; omega) fun x h1 h2 => e4 x h1 (by dsimp only at h2; omega)
    · rw [R.up x h1 h2]; exact e4 x (by omega) h2
  | thr d s g Kt B KB =>
    have hs' := hs
    obtain ⟨e, n, bp, rbx, M0, HM0⟩ := c'
    obtain ⟨rfl, e2, e3, e4⟩ := hs
    dsimp only at e2 e3 hn e4
    subst e2 e3
    obtain ⟨T, u, S⟩ := h
    refine ⟨⟨T.fr, T.rax, T.win, T.heap, T.regs, T.sb⟩, fun hd x h1 h2 => (u hd x h1 h2).trans (e4 x (by omega) h2), fun hd => ?_⟩
    have hn := hn.resolve_right fun h => by have := h d rfl; omega
    subst hn
    obtain ⟨ml, HM, hA, hb⟩ := S hd
    exact ⟨ml, HM, hA.fr (c' := ⟨c.toEnv, c.n, c.bp, c.rbx, M0, HM0⟩) hs' rfl, hb⟩
  | away =>
    have hs' := hs
    obtain ⟨e, n, bp, rbx, M0, HM0⟩ := c'
    obtain ⟨rfl, e2, e3, e4⟩ := hs
    dsimp only at e2 e3 e4
    subst e2 e3
    have h : Away _ _ _ _ _ _ _ _ _ _ _ := h
    obtain ⟨c'', q1, q2⟩ := h.fr
    exact ⟨h.rip, h.regs, h.heap, h.sb, h.win, fun x h1 h2 h3 => (h.up x h1 h2 h3).trans (e4 x (by omega) h3), c'', hs'.trans q1, q2⟩

/-- The instruction a run that does not end at a jump ends at. -/
def Ends.at (code : List UInt8) (base : Nat) (m : X) : Ends → Prop
  | .exit .. => SysAt code base m 2
  | .stop o .. => StopAt code base o m
  | .moved _ R => R.at code base m
  | _ => True

/-- And what else is there where a run ends: the kernel was asked what the spec says, and an exit's
end is at its `syscall`, a refused instruction's at it. -/
def Asked (code : List UInt8) (base : Nat) (O S : UInt64 → Prop) (fs : UInt64) (V : (Nat → UInt8) → Prop) (R : Ends) (m : X) (l : List KEv) : Prop :=
  LogOk O S fs V R.log l ∧ R.at code base m

theorem Asked.mv {code : List UInt8} {base : Nat} {O S : UInt64 → Prop} {fs : UInt64} {V : (Nat → UInt8) → Prop} {ρ : UInt64 → UInt64} {R : Ends} {m : X} {l : List KEv}
    (h : Asked code base O S fs V R m l) : Asked code base O S fs V (R.mv ρ) m l := by cases R <;> exact h

theorem Ends.low_at {code : List UInt8} {base d : Nat} {m : X} (R : Ends) : (R.low d).at code base m = R.at code base m := by
  induction R with
  | moved _ _ ih => exact ih
  | _ => rfl

/-- How far down the handler stack was popped before a switch away. -/
def Ends.awayLo : Ends → Option Nat
  | .away _ lo _ _ _ _ _ _ _ => some lo
  | .moved _ R => R.awayLo
  | _ => none

/-- What `Exec`'s instructions do not touch: the FS and GS bases and the FP registers. -/
def Side (b : Bases) (fp : Nat → Option FV) (m : X) : Prop := m.fs = b.fs ∧ FRep fp m ∧ m.gs = b.gs

theorem X.sb_eq {m : X} {b : Bases} (h : m.sb = b) : m.fs = b.fs ∧ m.gs = b.gs := by subst h; exact ⟨rfl, rfl⟩

theorem Side.sb {b : Bases} {fp : Nat → Option FV} {m : X} (h : Side b fp m) : m.sb = b := by unfold X.sb; rw [h.1, h.2.2]

/-- After a call: the FP registers lost. -/
theorem Side.lost {m : X} {b : Bases} (h : m.sb = b) : Side b (fun _ => none) m := ⟨(X.sb_eq h).1, .lost _, (X.sb_eq h).2⟩

theorem Same.trans {b : Bases} {fp : Nat → Option FV} {m m' : X} (h : Same m m') (hs : Side b fp m) : Side b fp m' :=
  ⟨h.1.trans hs.1, fun f w hf => by rw [h.2.1]; exact hs.2.1 f w hf, h.2.2.trans hs.2.2⟩

/-- The machine is at a point of `f`'s run, the handler stack holding `L`. -/
structure Here (E : Env) (n z : Nat) (c : Ctx) (K : Nat → Bool) (A : Act) (L : List Hfr) (m : X) : Prop where
  rep : ARep c K A m
  env : c.toEnv = E
  slots : c.n = n
  pos : c.bp.toNat + 8 = E.lo + z
  fs : Side A.sb A.fp m
  len : L.length = A.hd + 1
  h0 : A.hd0 ≤ A.hd
  cap : A.hd ≤ 512
  win : Win E.fs L c.HM ∧ c.Tw

/-- The theorem for one run. -/
def Good (code : List UInt8) (base : Nat) (E : Env) (P : Prog) (adr : Nat → Nat → Nat)
    (f pc z : Nat) (A : Act) (K : Nat → Bool) (R : Ends) : Prop :=
  ∀ F c L m l, P.fn f = some F → Here E F.n z c K A L m → m.rip = adr f pc → LogOk E.O E.Sk E.fs E.V A.w l →
    ReachesK E.kern code base (fun m' l' => Fin c A.hd0 L R m' ∧ Asked code base E.O E.Sk E.fs E.V R m' l') m l

theorem Here.winM {E : Env} {n z : Nat} {c : Ctx} {K : Nat → Bool} {A : Act} {L : List Hfr} {m : X}
    (H : Here E n z c K A L m) (hw : E.Hw) : Win c.fs L m.mem := by
  obtain ⟨hA, rfl, _, _, _, hL, _, hc, hW⟩ := H
  exact Win.congr hw (by omega) (fun x hx => (hA.hw x hx.1).symm) hW.1

theorem Here.room {E : Env} {n z : Nat} {c : Ctx} {K : Nat → Bool} {A : Act} {L : List Hfr} {m : X}
    (h : Here E n z c K A L m) (hf : Fits n A.stack.length z) : c.room m 40 := by
  have hg := h.rep.geo; have hp := h.pos
  have e : c.lo = E.lo := by rw [← h.env]
  rw [h.slots] at hg
  unfold Fits at hf; unfold Env.room
  show c.lo + 40 ≤ _; omega

theorem Here.room96 {E : Env} {n z : Nat} {c : Ctx} {K : Nat → Bool} {A : Act} {L : List Hfr} {m : X}
    (h : Here E n z c K A L m) (hf : Fits n (A.stack.length + 7) z) : c.room m 96 := by
  have hg := h.rep.geo; have hp := h.pos
  have e : c.lo = E.lo := by rw [← h.env]
  rw [h.slots] at hg
  unfold Fits at hf; unfold Env.room
  show c.lo + 96 ≤ _; omega

theorem Here.room64 {E : Env} {n z : Nat} {c : Ctx} {K : Nat → Bool} {A : Act} {L : List Hfr} {m : X}
    (h : Here E n z c K A L m) (hf : Fits n (A.stack.length + 3) z) : c.room m 64 := by
  have hg := h.rep.geo; have hp := h.pos
  have e : c.lo = E.lo := by rw [← h.env]
  rw [h.slots] at hg
  unfold Fits at hf; unfold Env.room
  show c.lo + 64 ≤ _; omega

theorem Here.roomN {E : Env} {n z k : Nat} {c : Ctx} {K : Nat → Bool} {A : Act} {L : List Hfr} {m : X}
    (h : Here E n z c K A L m) (hf : Fits n (A.stack.length + k) z) : c.room m (40 + 8 * k) := by
  have hg := h.rep.geo; have hp := h.pos
  have e : c.lo = E.lo := by rw [← h.env]
  rw [h.slots] at hg
  unfold Fits at hf; unfold Env.room
  show c.lo + (40 + 8 * k) ≤ _; omega

theorem ofNat_nat' {x n : Nat} (h : x < n) (hn : n < 2 ^ 64) : (UInt64.ofNat x).toNat = x := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem phys_4 {v : Nat} (h : phys v = some 3) : v = 4 := phys_inj h (show phys 4 = some 3 from rfl)

theorem HasAt.drop {code c : List UInt8} {base a b : Nat} (h : HasAt code base a c b) :
    ∃ rest, code.drop (a - base) = c ++ rest := h.2.2

/-- The caller's activation after the callee's return. -/
theorem ARep.back {c : Ctx} {K K1 : Nat → Bool} {A : Act} {m m2 : X} {s1 : S} {b : Bases} {w : List Ev} (h : ARep c K A m)
    (r4 : m2.reg 4 = m.reg 4) (r5 : m2.reg 5 = m.reg 5) (r3 : m2.reg 3 = m.reg 3)
    (regs : ∀ v p, phys v = some p → v ≠ 4 → K1 v = false → m2.reg p = s1.reg v)
    (heap : ∀ x, c.O x → m2.mem x.toNat = s1.mem x.toNat)
    (up : ∀ x : Nat, (m.reg 4).toNat ≤ x → x < c.hi → m2.mem x = m.mem x) {HM : Nat → UInt8}
    (hw : ∀ x, c.H x → m2.mem x.toNat = HM x.toNat) :
    ARep { c with HM := HM } (kBack K K1) (A.back s1 b w) m2 := by
  have hg := h.geo; have hb := h.bp_big; have ht := h.top; have hh := h.hi; have hl := h.low
  unfold frameBytes at hg hb
  have rd : ∀ a : UInt64, (m.reg 4).toNat ≤ a.toNat → a.toNat + 8 ≤ c.hi → read64 m2.mem a = read64 m.mem a :=
    fun a h1 h2 => rd_congr (by omega) fun x hx1 hx2 => up x (by omega) (by omega)
  refine ⟨fun v hv hk => ?_, ⟨fun _ h => by simp [Act.back] at h, fun _ h => by simp [Act.back] at h⟩, by rw [r5]; exact h.bp,
    by rw [r4]; exact h.geo, by rw [r4]; exact hl, ht, hh, fun x hx hT => heap x ⟨hx, hT⟩, fun j w hj a e => ?_,
    fun i w hi hw a e => ?_, fun a e => ?_, fun x h1 h2 => ?_, h.args, fun _ hw => by simp [Act.back] at hw, hw⟩
  · show vget m2 v = if v = 4 ∨ spilled v then A.s.reg v else s1.reg v
    unfold kBack at hk
    by_cases h4 : v = 4 ∨ spilled v = true
    · rw [if_pos h4] at hk ⊢
      rw [← h.regs v hv hk]
      cases hp : phys v with
      | some p =>
        have : v = 4 := h4.resolve_right (by rw [phys_some_not_spilled hp]; decide)
        subst this; cases hp
        exact r3
      | none =>
        have hs := phys_none hv hp
        have ⟨l, u⟩ := h.slotIn hs (i := 0) (by decide)
        have ⟨_, u7⟩ := h.slotIn hs (i := 7) (by decide)
        have sl := slot_toNat (m := m) hs (by rw [h.bp]; omega)
        have := spilled_range hs
        rw [h.bp] at sl
        rw [show vslot m v + (0 : Nat).toUInt64 = vslot m v from UInt64.add_zero _] at l
        rw [vget_spill hp, vget_spill hp, vslot_regs r5, rd _ l (by omega)]
    · rw [if_neg h4] at hk ⊢
      split at hk
      · cases hp : phys v with
        | some p => rw [vget_phys hp]; exact regs v p hp (fun h => h4 (.inl h)) hk
        | none => exact absurd (.inr (phys_none hv hp)) h4
      · cases hk
  · have hj' := (List.getElem?_eq_some_iff.mp hj).1
    have hj' : j < A.stack.length := hj'
    rw [r4] at e
    rw [rd a (by omega) (by omega)]; exact h.stk j w hj a e
  · dsimp only at e hi; rw [rd a (by omega) (by omega)]; exact h.slots i w hi hw a e
  · dsimp only at e; rw [rd a (by omega) (by omega)]; exact h.rbx a e
  · dsimp only at h1 h2; rw [up x (by omega) h2]; exact h.up x h1 h2

section
variable {code : List UInt8} {base : Nat} {E : Env} {P : Prog} {gc : Bool} {ent obj : Nat → Nat} {adr : Nat → Nat → Nat}

theorem fetch_pad (here : Nat) (b : Nat → UInt8) (rest : List UInt8) :
    fetch here (padT b ++ rest) = some (.nop8, 8) := rfl

/-- The call pad does nothing. -/
theorem pad_ok {b b' : Nat → UInt8} {a t : Nat} (h : HasAt code base a (padT b ++ padT b') t) {m : X} (hm : m.rip = a) :
    Reaches code base (fun m' => m' = { m with rip := t }) m := by
  obtain ⟨hb, he, rest, hd⟩ := h
  rw [List.append_assoc] at hd
  have hd2 := drop_at hb hd
  refine Reaches.atF hm hb (by rw [hd]; exact fetch_pad _ _ _) ⟨_, .nop8⟩ fun m1 h1 => ?_
  cases h1
  refine Reaches.atF (m := { m with rip := a + 8 }) (r := a + 8) rfl (by omega) (by rw [show a + 8 = a + (padT b).length from rfl, hd2]; exact fetch_pad _ _ _) ⟨_, .nop8⟩ fun m2 h2 => ?_
  cases h2
  exact .done (by rw [he]; rfl)

/-- Into a function, and on to where its run ends. -/
theorem enter_ok (hP : Placed P gc code base ent obj adr) {g : Nat} {G : Fn} (hG : P.fn g = some G) {s : S}
    {up : List (Option UInt64)} {cv : Option UInt64} {K : Nat → Bool} {R : Ends} {z h : Nat} {L : List Hfr} {w : List Ev} {l : List KEv} {sb : Bases}
    (ih : Good code base E P adr g 0 z ⟨s.clobber, [], fun _ => none, up, cv, h, h, w, fun _ => none, sb⟩ K R) {m1 : X}
    (hE : Entry E G.n K s up sb m1) (hcv : ∀ w, cv = some w → m1.reg 13 = w) (hz : (m1.reg 4).toNat = E.lo + z)
    (hr : m1.rip = ent g ∨ m1.rip = obj g) (hL : L.length = h + 1) (hc : h ≤ 512) (hW : Win E.fs L m1.mem) (tw : E.Tws (m1.reg 4).toNat m1.mem) (hlg : LogOk E.O E.Sk E.fs E.V w l) :
    ReachesK E.kern code base (fun m' l' => Fin (entryCtx E G.n m1) h L R m' ∧ Asked code base E.O E.Sk E.fs E.V R m' l') m1 l := by
  obtain ⟨hn, hpro⟩ := hP.pro g G hG
  -- through the pad, if that is where the call landed
  suffices key : ∀ {m1 : X}, Entry E G.n K s up sb m1 → (∀ w, cv = some w → m1.reg 13 = w) →
      (m1.reg 4).toNat = E.lo + z → Win E.fs L m1.mem → E.Tws (m1.reg 4).toNat m1.mem → m1.rip = obj g →
      ReachesK E.kern code base (fun m' l' => Fin (entryCtx E G.n m1) h L R m' ∧ Asked code base E.O E.Sk E.fs E.V R m' l') m1 l by
    rcases hr with hr | hr
    · rcases hP.pad g G hG with he | ⟨b, b', hp⟩
      · exact key hE hcv hz hW tw (hr.trans he)
      · refine (pad_ok hp hr).transK fun m2 h2 => ?_
        subst h2
        exact key (m1 := { m1 with rip := obj g }) ⟨hE.regs, hE.kspill, hE.room, hE.top, hE.big, hE.heap, hE.args, hE.fs, hE.gs⟩
          hcv hz hW tw rfl
    · exact key hE hcv hz hW tw hr
  clear hE hcv hz hr hW tw m1
  intro m1 hE hcv hz hW tw hr
  have hroom := hE.room
  -- the prologue, and the clearing of the frame where there is one
  have go : Reaches code base (fun m2 => m2.rip = adr g 0 ∧
      ARep (entryCtx E G.n m1) K ⟨s.clobber, [], fun _ => none, up, cv, h, h, w, fun _ => none, sb⟩ m2) m1 := by
    rcases hpro with ⟨hb, hl, rest, hd⟩ | ⟨c, ⟨hb, hl, rest, hd⟩, hb2, hl2, rest2, hd2⟩
    · exact (prologue_ok hn code rest base (obj g) hb hd m1 hr).mono fun m2 ⟨r2, H⟩ => ⟨r2.trans hl.symm, H E K s up cv h h w _ sb hE hcv⟩
    · refine (prologue_ok hn code rest base (obj g) hb hd m1 hr).trans fun m2 ⟨r2, H⟩ => ?_
      have H : ARep (entryCtx E G.n m1) K ⟨s.clobber, [], fun _ => none, up, cv, h, h, w, fun _ => none, sb⟩ m2 := H E K s up cv h h w _ sb hE hcv
      have hg : (m2.reg 4).toNat + frameBytes G.n + 8 * 0 = (m1.reg 4 - 8).toNat := H.geo
      have e8 := sub8_toNat (r := m1.reg 4) (by omega)
      have l8 := toNat_lt64 (m1.reg 4)
      refine (zero_ok hn code rest2 base c hb2 hd2 m2 (r2.trans hl.symm)).mono fun m3 ⟨r3, Z⟩ => ?_
      obtain ⟨z1, z2⟩ := Z (by omega) (by unfold frameBytes at hg; omega)
      exact ⟨r3.trans hl2.symm, H.zeroed hE.kspill z1 (by show E.lo + 24 ≤ _; omega) z2⟩
  refine go.keepX.transK fun m2 ⟨⟨r2, H⟩, e⟩ => ?_
  refine ih G _ L m2 l hG ⟨H, rfl, rfl, ?_, ⟨e.1.trans hE.fs, .lost _, e.2.2.trans hE.gs⟩, hL, Nat.le_refl _, hc, hW, ?_⟩
    r2 hlg
  · show (m1.reg 4 - 8).toNat + 8 = _
    rw [sub8_toNat (by omega)]; omega
  · have e8 := sub8_toNat (r := m1.reg 4) (by omega)
    have l8 := toNat_lt64 (m1.reg 4)
    refine tw.of hE.big (by show (m1.reg 4 - 8).toNat + 8 ≤ _; omega) fun x h1 _ => ?_
    exact wr_byte (a := m1.reg 4 - 8) _ _ (by omega) (by omega)

/-- A caller in frame `c`, its activation `A` (`A0` for one who looks from outside) and the callee's end `R`, the machine at
`m'`: back after a return, or as the callee left it. -/
structure CallEnd (E : Env) (n z : Nat) (c : Ctx) (K K0 : Nat → Bool) (A A0 : Act) (L : List Hfr) (b : Nat) (R : Ends) (m' : X) : Prop where
  ret : ∀ s1 K1 sb w, R = .ret s1 K1 sb w → m'.rip = b ∧ Here E n z { c with HM := m'.mem } (kBack K K1) (A.back s1 sb w) L m'
  thr : ∀ d s g Kt B KB w, R = .thr d s g Kt B KB w → Fin c A.hd0 L (.thr d s g Kt A0 K0 w) m'
  away : ∀ n lo h r M b B KB w, R = .away n lo h r M b B KB w → Fin c A.hd0 L (.away c.n lo h r M b A0 K0 w) m'
  quits : R.quits → Fin c A.hd0 L R m'

/-- The callee's frame `cc` sits just below the return address: `m` is the caller's machine before the push of it, and
`ml` as before the call. -/
theorem callEnd {E : Env} {n z : Nat} {c cc : Ctx} {K K0 : Nat → Bool} {A A0 : Act} {L : List Hfr} {b : Nat} {R : Ends} {m ml m' : X}
    (hb : b < 2 ^ 64) (hE : c.toEnv = E) (hn : c.n = n) (hp : c.bp.toNat + 8 = E.lo + z) (hL : L.length = A.hd + 1) (h0 : A.hd0 ≤ A.hd) (hcap : A.hd ≤ 512)
    (tw : c.Tw) (hA : ARep c K A m) (hml : ARep c K0 A0 ml) (l4 : ml.reg 4 = m.reg 4) (lm : ml.mem = m.mem)
    (env : cc.toEnv = c.toEnv) (bp : cc.bp.toNat + 16 = (m.reg 4).toNat)
    (rip : ∀ a : UInt64, a.toNat = cc.bp.toNat + 8 → read64 cc.M0 a = UInt64.ofNat b) (rbp : read64 cc.M0 cc.bp = m.reg 5) (rbx : cc.rbx = m.reg 3)
    (up : ∀ x, (m.reg 4).toNat ≤ x → x < c.hi → cc.M0 x = m.mem x) (hd : ∀ d, R.to = some d → d ≤ A.hd) (F : Fin cc A.hd L R m') :
    CallEnd E n z c K K0 A A0 L b R m' := by
  obtain ⟨_, cn, cbp, crbx, cM0, cHM⟩ := cc
  subst env hE hn
  dsimp only at bp rip rbp rbx up
  have hg := hA.geo; have hbb := hA.bp_big; have ht := hA.top; have hh := hA.hi
  unfold frameBytes at hbb
  refine ⟨fun s1 K1 sb w eR => ?_, fun d s g Kt B KB w eR => ?_, fun n lo h r M b B KB w eR => ?_, fun hq => by cases R <;> first | exact F | exact hq.elim⟩
  · subst eR
    obtain ⟨R, W, eb⟩ := F
    refine ⟨?_, hA.back ?_ ?_ ?_ R.regs R.heap (fun x hx1 hx2 => ?_) (fun _ _ => rfl), rfl, rfl, hp, Side.lost eb,
      hL, h0, hcap, by rw [List.take_of_length_le (by omega)] at W; exact W, tw⟩
    · rw [R.rip (cbp + 8) (add8_toNat (by omega)), rip _ (add8_toNat (by omega)), UInt64.toNat_ofNat']; omega
    · exact u64_eq (by rw [R.rsp]; exact bp)
    · rw [R.rbp]; exact rbp
    · rw [R.rbx]; exact rbx
    · exact (R.up x (by dsimp only; omega) hx2).trans (up x hx1 hx2)
  · subst eR
    obtain ⟨T, lo, _⟩ := F
    have mem := lo (hd _ rfl)
    refine ⟨⟨T.fr, T.rax, T.win, T.heap, T.regs, T.sb⟩, fun _ x hx1 hx2 => ?_, fun _ => ⟨ml, c.HM, hml, fun x hx1 _ hx2 => ?_⟩⟩
    · exact (mem x (by dsimp only; omega) hx2).trans ((up x (by omega) hx2).trans (hA.up x (by omega) hx2))
    · rw [l4] at hx1
      rw [lm]; exact (mem x (by dsimp only; omega) hx2).trans (up x hx1 hx2)
  · subst eR
    have F : Away _ _ _ _ _ _ _ _ _ _ _ := F
    refine ⟨F.rip, F.regs, F.heap, F.sb, F.win, fun x hx1 hx3 hx2 => ?_, c, .refl c, rfl, ml, c.HM, hml, fun x hx1 hx3 hx2 => ?_⟩
    · exact (F.up x (by dsimp only; omega) hx3 hx2).trans ((up x (by omega) hx2).trans (hA.up x (by omega) hx2))
    · rw [l4] at hx1
      rw [lm]; exact (F.up x (by dsimp only; omega) hx3 hx2).trans (up x hx1 hx2)

/-- From the state just after the push of the return address `b`: back at `b` after a return,
or at the handler after a longjmp out of the callee (`ml` the machine just before the call).  With collections in the
callee, the caller's frame is moved. -/
theorem call_ok (hP : Placed P gc code base ent obj adr) (hA' : E.Apart) (hw : E.Hw) {g : Nat} {G : Fn}
    (hG : P.fn g = some G) {n z : Nat} {c : Ctx} {K K0 : Nat → Bool} {A A0 : Act} {L : List Hfr} {R : Ends}
    {m m1 ml : X} {b : Nat} {l : List KEv} (hb : b < 2 ^ 64) (hbk : ∀ i, (E.kern i).mv (UInt64.ofNat b) = UInt64.ofNat b)
    (hkr : ∀ i w, E.ra w → (E.kern i).mv w = w)
    (h : Here E n z c K A L m) (hf : Fits n A.stack.length z) (hfG : Fits G.n 0 (down n A.stack.length z))
    (hrun : Runs E P gc g 0 (down n A.stack.length z) (A.sub n) (fun v => K v || spilled v) R)
    (ih : Good code base E P adr g 0 (down n A.stack.length z) (A.sub n) (fun v => K v || spilled v) R)
    (hml : ARep c K0 A0 ml) (l4 : ml.reg 4 = m.reg 4) (lm : ml.mem = m.mem)
    (r1 : m1.reg = upd m.reg 4 (m.reg 4 - 8)) (e1 : m1.mem = write64 m.mem (m.reg 4 - 8) (UInt64.ofNat b))
    (f1 : m1.fs = m.fs ∧ m1.gs = m.gs) (hr : m1.rip = ent g ∨ m1.rip = obj g)
    (hlg : LogOk E.O E.Sk E.fs E.V A.w l) :
    ReachesK E.kern code base (fun m' l' => Asked code base E.O E.Sk E.fs E.V R m' l' ∧ CallEnd E n z c K K0 A A0 L b R m' ∧
      ∀ ρ R', R = .moved ρ R' → c.Al ∧ CallEnd E n z (c.mv ρ) K K0 (A.mv ρ) (A0.mv ρ) L b R' m') m1 l := by
  have hW := h.winM hw
  have hR : ∀ d, R.to = some d → d ≤ A.hd := fun d e => hrun.thr_le e
  obtain ⟨hA, rfl, rfl, hp, hfs, hL, hh0, hcap, _, tw⟩ := h
  have hg := hA.geo; have hbb := hA.bp_big; have ht := hA.top; have hh := hA.hi
  unfold Fits down at *
  have r40 : c.lo + 40 ≤ (m.reg 4).toNat := by omega
  unfold frameBytes at hbb
  have e8 := sub8_toNat (r := m.reg 4) (by omega)
  have r14 : m1.reg 4 = m.reg 4 - 8 := by rw [r1, upd_eq]
  have hE : Entry c.toEnv G.n (fun v => K v || spilled v) A.s (A.ups c.n) A.sb m1 := by
    refine ⟨fun v hv hk => ?_, fun v hv => by simp [hv], by rw [r14, e8]; omega,
      by have := hA.ups_top; rw [r14, e8]; omega, hh, fun x hx hT => ?_, fun j w hj a ha => ?_, f1.1.trans hfs.1, f1.2.trans hfs.2.2⟩
    · simp only [Bool.or_eq_false_iff] at hk
      rw [← hA.regs v hv hk.1]
      cases hq : phys v with
      | some p => rw [vget_phys hq, vget_phys hq, r1, upd_ne (phys_ne hq).1]
      | none => rw [phys_none hv hq] at hk; cases hk.2
    · rw [e1, wr_byte _ _ (by omega) (by omega)]; exact hA.heap x hx hT
    · have hj' := (List.getElem?_eq_some_iff.mp hj).1
      have := hA.ups_top
      rw [r14, e8] at ha
      rw [e1, rd_other _ _ (by omega) (by omega) (by omega)]; exact hA.ups hj (by omega)
  have hW1 : Win c.fs L m1.mem :=
    Win.congr hw (by omega) (fun x hx => by have := hx.1.2.2; rw [e1, wr_byte _ _ (by omega) (by omega)]) hW
  refine (enter_ok hP hG ih hE (fun w hw => by rw [r1, upd_ne (by decide)]; exact hA.cenv w hw)
    (by rw [r14, e8]; omega) hr hL hcap hW1 ((hA.tws tw).of hh (by rw [r14, e8]; omega) fun x h1 h2 => by rw [e1, wr_byte _ _ (by omega) (by omega)]) hlg).mono fun m2 _ ⟨F, o⟩ => ⟨o, ?_⟩
  -- the callee's frame sits just below the return address
  have b8 : (m1.reg 4 - 8).toNat + 16 = (m.reg 4).toNat := by rw [sub8_toNat (by rw [r14, e8]; omega)]; rw [r14, e8]; omega
  have M0' : (entryCtx c.toEnv G.n m1).M0 = write64 m1.mem (m1.reg 4 - 8) (m1.reg 5) := rfl
  -- the bytes from the caller's RSP up
  have hup : ∀ x, (m.reg 4).toNat ≤ x → (entryCtx c.toEnv G.n m1).M0 x = m.mem x := fun x hx => by
    rw [M0', wr_byte _ _ (by omega) (by omega), e1, wr_byte _ _ (by omega) (by omega)]
  have hrip : ∀ a : UInt64, a.toNat = (m1.reg 4 - 8).toNat + 8 → read64 (entryCtx c.toEnv G.n m1).M0 a = UInt64.ofNat b := fun a ha => by
    rw [M0', rd_other _ _ (by omega) (by omega) (by omega), e1, show a = m.reg 4 - 8 from u64_eq (by omega), read64_write64]
  have hrbp : read64 (entryCtx c.toEnv G.n m1).M0 (m1.reg 4 - 8) = m.reg 5 := by rw [M0', read64_write64, r1, upd_ne (by decide)]
  have hrbx : (entryCtx c.toEnv G.n m1).rbx = m.reg 3 := by show m1.reg 3 = _; rw [r1, upd_ne (by decide)]
  refine ⟨callEnd (cc := entryCtx c.toEnv G.n m1) hb rfl rfl hp hL hh0 hcap tw hA hml l4 lm rfl b8 hrip hrbp hrbx (fun x h1 _ => hup x h1) hR F, fun ρ R' eR => ?_⟩
  subst eR
  obtain ⟨⟨a1, a2, a3⟩, F⟩ := F
  have a2 : (m1.reg 4 - 8).toNat % 8 = 0 := a2
  have al : c.Al := ⟨a1, by unfold frameBytes at hg; omega, a3⟩
  have kbp : ρ c.bp = c.bp := hrun.keeps (.inl ⟨by omega, by omega⟩)
  have kb : ρ (UInt64.ofNat b) = UInt64.ofNat b := hrun.keeps (.inr hbk)
  have rd : ∀ a : UInt64, a.toNat % 8 = 0 → a.toNat + 8 ≤ c.hi →
      read64 (mvMem ρ 0 c.hi (entryCtx c.toEnv G.n m1).M0 (entryCtx c.toEnv G.n m1).M0) a = ρ (read64 (entryCtx c.toEnv G.n m1).M0 a) := fun a h1 h2 =>
    mvMem_read h1 (Nat.zero_le _) h2 a3
  refine ⟨al, callEnd (cc := (entryCtx c.toEnv G.n m1).mv ρ) hb rfl rfl hp hL hh0 hcap (tw.mv hh fun w hw => hrun.keeps (.inr fun i => hkr i w hw)) (hA.mv al kbp) (hml.mv al kbp) l4 ?_ rfl b8 (fun a ha => ?_)
    ?_ ?_ (fun x h1 h2 => ?_) hR F⟩
  · show mvMem _ _ _ _ _ = mvMem _ _ _ _ _; rw [l4, lm]
  · have ha : a.toNat = (m1.reg 4 - 8).toNat + 8 := ha
    exact (rd a (by omega) (by omega)).trans (by rw [hrip a ha, kb])
  · refine (rd (m1.reg 4 - 8) a2 (by omega)).trans ?_
    rw [hrbp]; rfl
  · show ρ (entryCtx c.toEnv G.n m1).rbx = ρ (m.reg 3); rw [hrbx]
  · exact mvMem_congr (b := (m.reg 4).toNat) (by omega) a1 a3 (fun x h1 _ => hup x h1) (Nat.zero_le _) (Nat.le_refl _) h1 h2

end

/-! ## One instruction at a time -/

theorem SegP.at {Q : X → Prop} {c : List UInt8} {R : X → X → Prop} (h : SegP Q c R) {code : List UInt8} {base a b : Nat}
    (hh : HasAt code base a c b) {m : X} (hm : m.rip = a) (hq : Q m) :
    Reaches code base (fun m' => m'.rip = b ∧ R m m') m := by
  obtain ⟨hb, rfl, rest, hd⟩ := hh
  exact h code rest base a hb hd m hm hq

theorem Seg.at {c : List UInt8} {R : X → X → Prop} (h : Seg c R) {code : List UInt8} {base a b : Nat}
    (hh : HasAt code base a c b) {m : X} (hm : m.rip = a) : Reaches code base (fun m' => m'.rip = b ∧ R m m') m :=
  (h.toP fun _ => True).at hh hm trivial

theorem outS_plain {o : Op} (h : o.marked = false) (s : S) : outS o s = s := by unfold outS; rw [h]; rfl

/-- The other forms of an op's code (`Ins.var`) do what the op does. -/
theorem var_ok {code : List UInt8} {base a b : Nat} {k : Known} {o : Op} (hh : HasAt code base a (emitV k o) b)
    {c : Ctx} {K : Nat → Bool} {A : Act} {m : X} {s' : S} (hm : m.rip = a) (hA : ARep c K A m) (hz : c.room m 40)
    {gc : Bool} (hv : o.varOk k A.s) (hc : Can gc c.toEnv K A.s o) (hst : step A.s o = .next s') :
    Reaches code base (fun m' => m'.rip = b ∧ ARep c (kAfter o K) { A with s := s' } m') m := by
  have hok := hc.ok
  obtain ⟨s0', h0, ag, r1, r2, -, -⟩ := full_step hA hc hst
  have hrd : ∀ p ∈ reads (full A.s m) o, Readable m p.1 p.2 := fun p hp i hi => by
    have := hA.out hz (hc.rd p (r1 ▸ hp) i hi).1
    exact ⟨this.1, red16 this.2⟩
  have hdr : ∀ (len : Bool) (d r : Nat), hdrOp len d r = o → k.holds (A.s.reg r) (A.s.reg 19) →
      HasAt code base a (hdrT k len d r) b →
      Reaches code base (fun m' => m'.rip = b ∧ ARep c (kAfter o K) { A with s := s' } m') m := by
    intro len d r he hk hh
    have ok : okReg d ∧ okReg r ∧ d ≠ 19 ∧ d ≠ 17 ∧ r ≠ 17 := by subst he; cases len <;> exact hok
    have us : K r = false ∧ K 19 = false := by
      subst he; cases len <;> exact ⟨hc.uses _ (by simp [hdrOp, uses]), hc.uses _ (by simp [hdrOp, uses])⟩
    have hs : o.isStore = false := by subst he; cases len <;> rfl
    have hkO : kO o = clob d := by subst he; cases len <;> rfl
    refine ((hdr_impl k len ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2).at hh hm).mono fun m' ⟨r', H⟩ => ⟨r', ?_⟩
    obtain ⟨V, F, Fr, -⟩ := H (full A.s m) s0' (by
        show k.holds (vget m r) (vget m 19)
        rw [hA.regs r ok.2.1 us.1, hA.regs 19 (by decide) us.2]; exact hk)
      (by rw [he]; exact h0) hA.full_rep (fun _ _ => rfl) (hA.stackOk hz) (by rw [he]; exact hrd)
    have := hA.frame hz ag (step_mem hs h0) V F Fr
    unfold kAfter; rw [hkO]; exact this
  cases o <;> first | exact hv.elim | skip
  case objSubtag d r => exact hdr false d r rfl hv hh
  case arrayLen d r => exact hdr true d r rfl hv hh
  case li d w =>
    simp only [step, Res.next.injEq] at h0; subst h0
    refine ((li_okG hok w (C := fun r => eMovImm r w) fun h => seg_movImm h w).at hh hm).mono fun m' ⟨r', H⟩ => ⟨r', ?_⟩
    obtain ⟨V, F, Fr⟩ := H _ hA.full_rep
    exact hA.frame hz ag rfl V F Fr

theorem asks_step {o : Op} {p : Nat × Nat} (h : o.asks = some p) {s s' : S} (hst : step s o = .next s') :
    step s.clobber o = .next s'.clobber ∧ outS o s'.clobber = outS o s' := by
  cases o <;> first
    | (cases h; done)
    | (simp only [step, Res.next.injEq] at hst; subst hst; exact ⟨rfl, rfl⟩)

theorem Can.asks {o : Op} {p : Nat × Nat} (h : o.asks = some p) {gc : Bool} {E : Env} {K : Nat → Bool} {s : S} (hc : Can gc E K s o) :
    Can gc E K s.clobber o := by
  cases o <;> first
    | (cases h; done)
    | exact ⟨hc.ok, hc.uses, hc.rd, hc.wr, hc.cfg, hc.marks⟩

/-- Code that leaves the registers, and memory but for what is free under RSP. -/
theorem ARep.quiet {c : Ctx} {K : Nat → Bool} {A : Act} {m m' : X} (h : ARep c K A m) (hap : c.Apart) (hr : m'.reg = m.reg)
    (hm : ∀ x, x < c.lo ∨ (m.reg 4).toNat ≤ x → m'.mem x = m.mem x) : ARep c K { A with s := A.s.clobber } m' := by
  have hg := h.geo; have ht := h.top; have hh := h.hi; have hb := h.bp_big
  unfold frameBytes at hg hb
  have rd : ∀ a : UInt64, (m.reg 4).toNat ≤ a.toNat → a.toNat + 8 ≤ 2 ^ 64 → read64 m'.mem a = read64 m.mem a := fun a h1 h2 =>
    rd_congr h2 fun x hx _ => hm x (.inr (by omega))
  have oth : ∀ x : UInt64, x.toNat < c.lo ∨ c.hi ≤ x.toNat → m'.mem x.toNat = m.mem x.toNat := fun x hx => hm _ (by omega)
  refine ⟨fun v hv hk => ?_, clobbered _ _, by rw [hr]; exact h.bp, by rw [hr]; exact h.geo, by rw [hr]; exact h.low, h.top, h.hi,
    fun x hx hT => (oth x hx).trans (h.heap x hx hT), fun j w hj a ha => ?_, fun i w hi hs a ha => ?_, fun a ha => ?_,
    fun x h1 h2 => (hm x (.inr (by omega))).trans (h.up x h1 h2), h.args, fun w hw => by rw [hr]; exact h.cenv w hw,
    fun x hx => (oth x (hap x hx.1)).trans (h.hw x hx)⟩
  · show vget m' v = A.s.reg v
    rw [← h.regs v hv hk]
    cases hp : phys v with
    | some p => rw [vget_phys hp, vget_phys hp, hr]
    | none =>
      rw [vget_spill hp, vget_spill hp, vslot_regs (m := m) (m' := m') (by rw [hr])]
      refine read64_agree fun i hi => ?_
      have ⟨l, u⟩ := h.slotIn (phys_none hv hp) hi
      exact hm _ (.inr l)
  · have hj' : j < A.stack.length := (List.getElem?_eq_some_iff.mp hj).1
    rw [hr] at ha
    rw [rd a (by omega) (by omega)]; exact h.stk j w hj a ha
  · rw [rd a (by omega) (by omega)]; exact h.slots i w hi hs a ha
  · rw [rd a (by omega) (by omega)]; exact h.rbx a ha

theorem op_ok {code : List UInt8} {base : Nat} {gc : Bool} {ent obj adr : Nat → Nat} {a b : Nat} {o : Op}
    (hI : InsAt code base gc ent obj adr a b (.op o)) (hbr : o.isBr = false) {c : Ctx} {K : Nat → Bool} {A : Act}
    {m : X} {s' : S} (hm : m.rip = a) (hb64 : b < 2 ^ 64) (hA : ARep c K A m) (hz : c.room m 40) (hap : c.Apart)
    (hg : gc = true → c.Cfg) (hc : Can gc c.toEnv K A.s o) (hF : m.fs = A.sb.fs)
    (hq : gc = true → bareM = false → ∀ t v, o.asks = some (t, v) → Guarded c.toEnv A.s.mem A.sb.fs (c.room m 48 ∧ guardLets A.s.mem A.sb.fs (A.s.reg t) (A.s.reg v) = true))
    (hst : step A.s o = .next s') :
    Reaches code base (fun m' => m'.rip = b ∧ ARep c (kAfter o K) { A with s := outS o s' } m') m := by
  by_cases hs : o.straight = true
  · by_cases hgm : gc = true ∧ o.marked = true
    · obtain ⟨rfl, hmk⟩ := hgm
      have hok := hc.ok
      have run : ∀ {bytes}, ImplG (kO o) o bytes → HasAt code base a bytes b → Reaches code base
          (fun m' => m'.rip = b ∧ ARep c (kAfter o K) { A with s := outS o s' } m') m := fun hi hh =>
        ((lift_gc hmk hi).at hh hm ⟨c, K, A, s', hA, hz, hap, hg, hc, hst⟩).mono
          fun m' ⟨r, H⟩ => ⟨r, H c K A s' hA hz hap hg hc hst⟩
      have runB : ∀ {bytes p}, ImplG (kO o) o bytes → o.asks = some p → HasAt code base a bytes b → Reaches code base
          (fun m' => m'.rip = b ∧ ARep c (kAfter o K) { A with s := outS o s' } m') m := by
        intro bytes p hi has hh
        obtain ⟨st1, os⟩ := asks_step has hst
        have hA1 := hA.quiet hap rfl (fun _ _ => rfl)
        refine ((lift_gc hmk hi).at hh hm ⟨c, K, _, _, hA1, hz, hap, hg, hc.asks has, st1⟩).mono fun m' ⟨r, H⟩ => ⟨r, ?_⟩
        have := H c K _ _ hA1 hz hap hg (hc.asks has) st1
        rw [os] at this; exact this
      have runG : ∀ {bytes t v} {g : Int}, bareM = false → ImplG (kO o) o bytes → o.asks = some (t, v) → okReg t → okReg v → K t = false → K v = false →
          rel32 g → (∃ T, ((a + guardEnd t v : Nat) : Int) + g = (T : Nat) ∧ GuardAt code base T) → HasAt code base a (guardT t v g ++ bytes) b → Reaches code base
          (fun m' => m'.rip = b ∧ ARep c (kAfter o K) { A with s := outS o s' } m') m := by
        intro bytes t v g hB hi has ht hv kt kv hr ⟨T, hT, hGA⟩ ⟨hb, he, rest, hd⟩
        rw [List.append_assoc] at hd
        have cf := hg rfl
        have hh : AgreeOn c.O m.mem A.s.mem := fun y hy => hA.heap y hy.1 hy.2
        have lE : guardEnd t v ≤ (guardT t v g).length := by
          simp only [guardEnd, guardT, guardCallT, List.length_append, show livesT.length = 8 from rfl, show ∀ o, (eJccTo 4 o).length = 6 from fun _ => rfl,
            show ∀ o, (eCallTo o).length = 5 from fun _ => rfl]; omega
        refine (guard_run (lo := c.lo) hA.slotsUp ht hv hr.1 hr.2 hb hd hT hGA (by rw [he, List.length_append] at hb64; omega) hm ?_).trans fun m1 ⟨r1, g1, e1⟩ => ?_
        · rw [hA.cfgRead cf (by simp [cfgWords]), hF, hA.regs t ht kt, hA.regs v hv kv]
          refine (hq rfl hB t v has).imp id fun ⟨hw, h48, hl⟩ => ⟨h48, fun w hw' i hi => ?_, by rw [guardLets_agree hh hw]; exact hl⟩
          have := (hw w hw' i hi).1; have := hA.geo; have := hA.top; omega
        · obtain ⟨st1, os⟩ := asks_step has hst
          have hA1 := hA.quiet hap g1 e1
          have hz1 : c.room m1 40 := by unfold Env.room at hz ⊢; rw [g1]; exact hz
          have hh1 : HasAt code base (a + (guardT t v g).length) bytes b := ⟨by omega, by rw [he, List.length_append]; omega, rest, drop_at hb hd⟩
          have := ((lift_gc hmk hi).at hh1 r1
            ⟨c, K, _, _, hA1, hz1, hap, hg, hc.asks has, st1⟩)
          refine this.mono fun m' ⟨r, H⟩ => ⟨r, ?_⟩
          have := H c K _ _ hA1 hz1 hap hg (hc.asks has) st1
          rw [os] at this; exact this
      have runK : ∀ {pre post rest T} {k : Int}, ImplK (kO o) o pre post → rel32 k →
          ((a + pre.length + 5 : Nat) : Int) + k = (T : Nat) → KindAt code base T → base ≤ a →
          b = a + (pre ++ eCallTo k ++ post).length → code.drop (a - base) = pre ++ eCallTo k ++ post ++ rest →
          Reaches code base (fun m' => m'.rip = b ∧ ARep c (kAfter o K) { A with s := outS o s' } m') m := by
        intro pre post rest T k hi hk hT ⟨hnT, hbT, rest', hdT⟩ hb hbe hd
        have l5 : (eCallTo k).length = 5 := rfl
        have := lift_gcK hmk hi hk.1 hk.2 hb hd hT hnT hbT (by rw [hdT, consBitT, List.append_assoc])
          (by rw [hbe, List.length_append, List.length_append, l5] at hb64; omega) hm hA hz hap (hg rfl) hc hst
        rw [hbe]; exact this
      cases o <;> first | cases hmk | skip
      all_goals
        simp only [InsAt, Op.marked, and_self, if_true] at hI
        obtain ⟨g, k, bytes, he, hh, hx⟩ := hI
      · cases hB : bareM with
        | true =>
          simp only [hB, if_true, emitGb, Option.some.injEq] at he; subst he
          exact runB (setcarB_impl hok.1 hok.2) rfl hh
        | false =>
          simp only [hB, Bool.false_eq_true, if_false, emitG, Option.some.injEq] at he; subst he
          exact runG hB (setcarB_impl hok.1 hok.2) rfl hok.1 hok.2 (hc.uses _ (by simp [uses])) (hc.uses _ (by simp [uses])) (hx hB).1 (hx hB).2 hh
      · cases hB : bareM with
        | true =>
          simp only [hB, if_true, emitGb, Option.some.injEq] at he; subst he
          exact runB (setcdrB_impl hok.1 hok.2) rfl hh
        | false =>
          simp only [hB, Bool.false_eq_true, if_false, emitG, Option.some.injEq] at he; subst he
          exact runG hB (setcdrB_impl hok.1 hok.2) rfl hok.1 hok.2 (hc.uses _ (by simp [uses])) (hc.uses _ (by simp [uses])) (hx hB).1 (hx hB).2 hh
      · cases hB : bareM with
        | true =>
          simp only [hB, if_true, emitGb, Option.some.injEq] at he; subst he
          exact runB (objSetB_impl hok.1 hok.2.1 hok.2.2) rfl hh
        | false =>
          simp only [hB, Bool.false_eq_true, if_false, emitG, Option.some.injEq] at he; subst he
          exact runG hB (objSetB_impl hok.1 hok.2.1 hok.2.2) rfl hok.1 hok.2.1 (hc.uses _ (by simp [uses])) (hc.uses _ (by simp [uses])) (hx hB).1 (hx hB).2 hh
      · cases hB : bareM with
        | true =>
          simp only [hB, if_true, emitGb, Option.some.injEq] at he; subst he
          exact runB (asetB_impl hok.1 hok.2.1 hok.2.2) rfl hh
        | false =>
          simp only [hB, Bool.false_eq_true, if_false, emitG, Option.some.injEq] at he; subst he
          exact runG hB (asetB_impl hok.1 hok.2.1 hok.2.2) rfl hok.1 hok.2.2 (hc.uses _ (by simp [uses])) (hc.uses _ (by simp [uses])) (hx hB).1 (hx hB).2 hh
      all_goals
        simp only [emitGb, emitG, ite_self, Option.some.injEq] at he
        subst he
      · obtain ⟨hk, T, hT, hkT⟩ := hx; obtain ⟨hb, he, rest, hd⟩ := hh
        exact runK (consG_impl hok.1 hok.2.1 hok.2.2.1 hok.2.2.2) hk hT hkT hb he hd
      · obtain ⟨hk, T, hT, hkT⟩ := hx; obtain ⟨hb, he, rest, hd⟩ := hh
        exact runK (allocConsG_impl hok.1 hok.2) hk hT hkT hb he hd
      · exact run (allocObjG_impl hok.1 hok.2.1 hok.2.2.1) hh
      · exact run (sapNewG_impl hok.1 hok.2.1 hok.2.2) hh
      · exact run (allocVecG_impl hok.1 hok.2.1 hok.2.2) hh
    · have hh : HasAt code base a (emit o) b := by
        cases o <;> first | (cases hs; done) | (simp only [InsAt, if_neg hgm] at hI; exact hI)
      exact ((lift_plain hc.ok hs).at hh hm ⟨c, K, A, s', hA, hz, hap, (fun h => by cases h), hc.plain, hst⟩).mono
        fun m' ⟨r, H⟩ => ⟨r, H c K A s' hA hz hap (fun h => by cases h) hc.plain hst⟩
  · have hok := hc.ok; have hu := hc.uses
    cases o <;> first | (exact absurd rfl hs) | (cases hbr; done) | skip
    case gcCheck =>
      obtain ⟨g, ⟨hg5, _⟩, hb, he, rest, hd⟩ := hI
      have l : (gcCheckT (0xE8 :: g)).length = 14 := by rw [show gcCheckT (0xE8 :: g) = checkT [] 12 5 (0xE8 :: g) from rfl, checkT_length, List.length_cons, hg5]; rfl
      rw [l] at he; subst he
      exact lift_check rfl (gcCheck_impl hb hd) hm hA hz hok hu rfl hst
    case gcCheckN n ex =>
      obtain ⟨g, ge, ⟨hg5, _⟩, hge, hb, he, rest, hd⟩ := hI
      subst he
      exact lift_check rfl (gcCheckN_impl hok.1 hok.2 (congrArg (· + 1) hg5) hge hb hd).1 hm hA hz hok hu rfl hst
    case gcCheckR r kind ex =>
      obtain ⟨g, ge, ⟨hg5, _⟩, hge, hb, he, rest, hd⟩ := hI
      subst he
      by_cases h16 : r = 16
      · subst h16
        exact lift_next rfl hA hz hok hu rfl hst fun s0' h0 =>
          ((gcCheckR_vr (congrArg (· + 1) hg5) hge hb hd).1 m (full A.s m) hm hA.full_rep (hA.stackOk hz)).1 _ h0
      · have e : kO (.gcCheckR r kind ex) = kvr := by funext v; simp [kO, kvr, h16]
        exact lift_check rfl (by rw [e]; exact (gcCheckR_impl hok h16 (congrArg (· + 1) hg5) hge hb hd).1) hm hA hz hok hu rfl hst

/-- An allocation whose marks the program follows. -/
theorem opM_ok {code : List UInt8} {base : Nat} {ent obj adr : Nat → Nat} {a b : Nat} {o : Op}
    (hI : InsAt code base true ent obj adr a b (.op o)) {c : Ctx} {K : Nat → Bool} {A : Act}
    {m : X} {s' : S} (hm : m.rip = a) (hb64 : b < 2 ^ 64) (hA : ARep c K A m) (hz : c.room m 40)
    (hg : c.Cfg) (ho : o.allocs = true) (hc : CanM c.toEnv K A.s o) (hst : step A.s o = .next s') :
    Reaches code base (fun m' => m'.rip = b ∧ ARep c (kAfter o K) { A with s := outM o A.s s' } m') m := by
  have hok := hc.ok
  have run : ∀ {bytes}, ImplG (kO o) o bytes → HasAt code base a bytes b → Reaches code base
      (fun m' => m'.rip = b ∧ ARep c (kAfter o K) { A with s := outM o A.s s' } m') m := fun hi ⟨hb, he, rest, hd⟩ => by
    rw [he]; exact lift_gcM ho hi hb hd hm hA hz hg hc hst
  have runK : ∀ {pre post rest T} {k : Int}, ImplK (kO o) o pre post → rel32 k →
      ((a + pre.length + 5 : Nat) : Int) + k = (T : Nat) → KindAt code base T → base ≤ a →
      b = a + (pre ++ eCallTo k ++ post).length → code.drop (a - base) = pre ++ eCallTo k ++ post ++ rest →
      Reaches code base (fun m' => m'.rip = b ∧ ARep c (kAfter o K) { A with s := outM o A.s s' } m') m := by
    intro pre post rest T k hi hk hT ⟨hnT, hbT, rest', hdT⟩ hb hbe hd
    have l5 : (eCallTo k).length = 5 := rfl
    rw [hbe]
    exact lift_gcKM ho hi hk.1 hk.2 hb hd hT hnT hbT (by rw [hdT, consBitT, List.append_assoc])
      (by rw [hbe, List.length_append, List.length_append, l5] at hb64; omega) hm hA hz hg hc hst
  cases o <;> first | (cases ho; done) | skip
  all_goals
    simp only [InsAt, Op.marked, and_self, if_true] at hI
    obtain ⟨g, k, bytes, he, hh, hx⟩ := hI
    simp only [emitGb, emitG, ite_self, Option.some.injEq] at he
    subst he
  · obtain ⟨hk, T, hT, hkT⟩ := hx; obtain ⟨hb, he, rest, hd⟩ := hh
    exact runK (consG_impl hok.1 hok.2.1 hok.2.2.1 hok.2.2.2) hk hT hkT hb he hd
  · obtain ⟨hk, T, hT, hkT⟩ := hx; obtain ⟨hb, he, rest, hd⟩ := hh
    exact runK (allocConsG_impl hok.1 hok.2) hk hT hkT hb he hd
  · exact run (allocObjG_impl hok.1 hok.2.1 hok.2.2.1) hh
  · exact run (sapNewG_impl hok.1 hok.2.1 hok.2.2) hh
  · exact run (allocVecG_impl hok.1 hok.2.1 hok.2.2) hh

theorem brParts_impl {o : Op} (hbr : o.isBr = true) (hn : o ≠ .br) (ho : o.ok) :
    BrImpl o (brParts o).1 (brParts o).2 := by
  cases o <;> first | (cases hbr; done) | skip
  · exact absurd rfl hn
  · exact beq_impl
  · exact bne_impl
  · exact blt_impl
  · exact bge_impl
  · exact ble_impl
  · exact bgt_impl
  · exact bvs_impl
  · exact bnull_impl ho
  · exact bnnull_impl ho

theorem br_ok {code : List UInt8} {base : Nat} {gc : Bool} {ent obj adr : Nat → Nat} {a b : Nat} {o : Op} {t : Nat}
    (hI : InsAt code base gc ent obj adr a b (.br o t)) (hbr : o.isBr = true) (ho : o.ok) {c : Ctx} {K : Nat → Bool} {A : Act}
    {m : X} (hm : m.rip = a) (hA : ARep c K A m) (hz : c.room m 40) (hu : ∀ v ∈ uses o, K v = false) :
    (∀ s', step A.s o = .next s' → Reaches code base (fun m' => m'.rip = b ∧
      ARep c (kAfter o K) { A with s := s' } m') m) ∧
    (∀ s', step A.s o = .jump s' → Reaches code base (fun m' => m'.rip = adr t ∧
      ARep c (kAfter o K) { A with s := s' } m') m) := by
  obtain ⟨off, hoff, ht, hb, he, rest, hd⟩ := hI
  have hst : o.isStore = false := by cases o <;> first | rfl | cases hbr
  have hk : kO o = fun _ => false := by cases o <;> first | rfl | cases hbr
  have hr : reads A.s o = [] := by cases o <;> first | rfl | cases hbr
  unfold brBytes at he hd
  by_cases h : o = .br
  · subst h
    rw [if_pos rfl] at he hd
    rw [eJmpTo_length] at he
    refine ⟨fun s' h => (by cases h), fun s' h => ?_⟩
    cases h
    refine ((br_impl.2 off hoff.1 hoff.2 code rest base a hb hd m (full A.s m) hm hA.full_rep).2).mono
      fun m' ⟨r, R, F⟩ => ⟨by rw [r]; omega, ?_⟩
    have := hA.frame (ds := []) hz hA.agree.none rfl R.1 R.2 F
    exact this
  · rw [if_neg h] at he hd
    rw [List.length_append, eJccTo_length] at he
    have H := lift_branch hst hk (brParts_impl hbr h ho) hoff.1 hoff.2 hb hd hm hA hz ho hu hr
    refine ⟨fun s' hs => (H.1 s' hs).mono fun m' ⟨r, h⟩ => ⟨by rw [r]; omega, h⟩,
      fun s' hs => (H.2 s' hs).mono fun m' ⟨r, h⟩ => ⟨by rw [r]; omega, h⟩⟩

theorem fr_ok {n : Nat} {K : Nat → Bool} {A A' : Act} {o : FOp} (hn : n ≤ 504) (ho : o.ok) (hs : stepF n K A o = some A') : ImplF o := by
  refine emitF_impl ho ?_
  cases o <;> first | trivial | skip
  all_goals
    simp only [stepF] at hs
    split at hs
    · simp only []; omega
    · cases hs

theorem fetch_callReg (here : Nat) (rest : List UInt8) {p : Nat} (hp : p < 16) :
    fetch here (eCallReg p ++ rest) = some (.callReg p, (eCallReg p).length) := by
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨
    p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem ARep.ret {c : Ctx} {K : Nat → Bool} {A : Act} {m m' : X} (h : ARep c K A m) (R : Returned c m m') :
    Ret c A.s K m' := by
  refine ⟨R.rip, R.rsp, R.rbp, R.rbx, fun v p hp h4 hk => ?_, fun x hx => by rw [R.mem]; exact h.heap x hx.1 hx.2,
    fun x h1 h2 => by rw [R.mem]; exact h.up x (by omega) h2⟩
  have hv : okReg v := by
    unfold phys at hp; unfold okReg; split at hp <;> first | omega | cases hp
  have ne := phys_ne hp
  rw [R.regs p (fun h3 => h4 (phys_4 (h3 ▸ hp))) ne.1 ne.2.1, ← vget_phys hp]
  exact h.regs v hv hk

/-- An indirect call up to the callee's first byte: the address to a register, the call. -/
theorem callInd_go {code : List UInt8} {base : Nat} {gc : Bool} {ent obj adr : Nat → Nat} {E : Env} {n z : Nat}
    {c : Ctx} {K : Nat → Bool} {A : Act} {L : List Hfr} {a b q g : Nat} {j : Bool} {m : X} {Q : X → List KEv → Prop} {l : List KEv}
    (hI : InsAt code base gc ent obj adr a b (.callInd j q)) (hb64 : b < 2 ^ 64) (hq : okReg q) (hkq : K q = false)
    (hw : (tgt j (A.s.reg q)).toNat = obj g + 3) (H : Here E n z c K A L m) (hm : m.rip = a)
    (k : ∀ m1 m2 : X, Here E n z c (indK q K) { A with s := A.s.clobber } L m1 → m1.reg 4 = m.reg 4 →
      m1.mem = m.mem → m2.reg = upd m1.reg 4 (m1.reg 4 - 8) →
      m2.mem = write64 m1.mem (m1.reg 4 - 8) (UInt64.ofNat b) → m2.fs = m1.fs ∧ m2.gs = m1.gs → m2.rip = obj g →
      ReachesK E.kern code base Q m2 l) :
    ReachesK E.kern code base Q m l := by
  obtain ⟨hb, he, rest, hd⟩ := hI
  have hd4 := (dest_ne q).1
  -- the register holds the function's address
  have pre : Seg ((if spilled q then loadV q 0 else []) ++ (if j then eShImm 7 (dest q) 1 else eAluImm 5 0x2D (dest q) 3)) (fun m m' =>
      ARep c K A m → ARep c (indK q K) { A with s := A.s.clobber } m' ∧ m'.reg 4 = m.reg 4 ∧
        m'.reg (dest q) = tgt j (A.s.reg q) - 3 ∧ m'.mem = m.mem) := by
    have hsub : Seg (if j then eShImm 7 (dest q) 1 else eAluImm 5 0x2D (dest q) 3) (fun m m' =>
        m'.reg = upd m.reg (dest q) (tgt j (m.reg (dest q)) - 3) ∧ m'.mem = m.mem) := by
      cases j with
      | false => exact seg_aluImm (op := .sub) (by decide) (dest_lt q) (imm := 3) (by decide) (by decide)
      | true =>
        refine (seg_shImm .sar (dest_lt q) (n := 1) (by decide)).mono fun m m' h => ⟨?_, h.2⟩
        rw [h.1]; congr 1
        show sarW _ 1 = sarW _ 1 + 3 - 3
        rw [UInt64.add_sub_cancel]
    cases hpq : phys q with
    | some p =>
      have hns := phys_some_not_spilled hpq
      have hdq : dest q = p := by simp [dest, hpq]
      rw [hdq] at hsub ⊢
      simp only [hns, Bool.false_eq_true, if_false]
      refine (Seg.nil.seq hsub).mono fun m m' ⟨m1, h1, h2⟩ hA => ?_
      subst h1
      have e : m1.reg p = A.s.reg q := by rw [← vget_phys hpq]; exact hA.regs q hq hkq
      have r' : m'.reg = upd m1.reg p (tgt j (A.s.reg q) - 3) := by rw [h2.1, e]
      refine ⟨?_, by rw [r', upd_ne (Ne.symm (phys_ne hpq).1)], by rw [r', upd_eq], h2.2⟩
      refine hA.regw (phys_ne hpq) r' h2.2 ?_ (clobbered _ _) rfl
      have := vrep_clob (s := A.s.clobber) hA.regs hpq r' h2.2
      unfold indK; simpa only [hns, Bool.false_eq_true, ↓reduceIte] using this
    | none =>
      have hs := phys_none hq hpq
      have hdq : dest q = 0 := by simp [dest, hpq]
      rw [hdq] at hsub ⊢
      simp only [hs, if_true, loadV, hpq]
      refine ((seg_load (by decide : R16 0) _).seq hsub).mono fun m m' ⟨m1, h1, h2⟩ hA => ?_
      have e : read64 m.mem (vslot m q) = A.s.reg q := by rw [← vget_spill hpq]; exact hA.regs q hq hkq
      have r1 : m1.reg = upd m.reg 0 (A.s.reg q) := by rw [h1, ← e]; rfl
      have r' : m'.reg = upd m.reg 0 (tgt j (A.s.reg q) - 3) := by rw [h2.1, r1, upd_eq, upd_upd]
      have mm : m'.mem = m.mem := by rw [h2.2, h1]
      refine ⟨?_, by rw [r', upd_ne (by decide)], by rw [r', upd_eq], mm⟩
      refine hA.regw (by decide) r' mm ?_ (clobbered _ _) rfl
      have := vrep_clob (s := A.s.clobber) hA.regs (show phys 16 = some 0 from rfl) r' mm
      unfold indK; simpa only [hs, ↓reduceIte] using this
  unfold callIndT at hd he
  rw [List.append_assoc] at hd
  refine (pre code _ base _ hb hd m hm).keepX.transK fun m1 ⟨⟨r1, hR⟩, f1⟩ => ?_
  obtain ⟨hA1, r4, rd, mm⟩ := hR H.rep
  have hd2 := drop_at hb hd
  rw [List.length_append] at he
  refine ReachesK.atF r1 (by omega) (by rw [hd2]; exact fetch_callReg _ rest (dest_lt q)) ⟨_, .callReg hd4⟩
    fun m2 hx => ?_
  cases hx
  refine k m1 _ ⟨hA1, H.env, H.slots, H.pos, f1.trans H.fs, H.len, H.h0, H.cap, H.win⟩ r4 mm rfl
    (by rw [he, Nat.add_assoc]) ⟨by rfl, by rfl⟩ ?_
  show (m1.reg (dest q)).toNat = obj g
  rw [rd, UInt64.toNat_sub, hw]
  have := toNat_lt64 (tgt j (A.s.reg q))
  simp only [UInt64.reduceToNat, Nat.reducePow]; omega

/-! ## The handler traps -/

/-- `Fin` reads the handler stack below the depths it names only. -/
theorem Fin.prefix {c : Ctx} {h0 N : Nat} {L L' : List Hfr} {R : Ends} {m : X}
    (h : Fin c h0 L' R m) (hN : L'.take N = L.take N) (h1 : h0 + 1 ≤ N) (hd : ∀ d, R.to = some d → d < N)
    (ha : ∀ lo, R.awayLo = some lo → ∀ L'', LowH lo L' L'' → LowH lo L L'') : Fin c h0 L R m := by
  have e : ∀ (l : List Hfr) (i : Nat), i ≤ N → l.take i = (l.take N).take i := fun l i hi => by
    rw [List.take_take, Nat.min_eq_left hi]
  induction R generalizing c with
  | exit | stop => exact h
  | off => trivial
  | moved ρ R ih => exact ⟨h.1, ih h.2 hd ha⟩
  | away =>
    have h : Away _ _ _ _ _ _ _ _ _ _ _ := h
    obtain ⟨L'', w1, w2, w3, w4⟩ := h.win
    exact ⟨h.rip, h.regs, h.heap, h.sb, ⟨L'', w1, w2, w3, ha _ rfl _ w4⟩, h.up, h.fr⟩
  | ret r Kr =>
    obtain ⟨R, W, eb⟩ := h
    refine ⟨R, ?_, eb⟩
    rw [e L _ h1, ← hN, ← e L' _ h1]; exact W
  | thr d s g Kt B KB =>
    obtain ⟨T, a, b⟩ := h
    have hdN := hd _ rfl
    obtain ⟨f, hf, f1⟩ := T.fr
    refine ⟨⟨⟨f, ?_, f1⟩, T.rax, ?_, T.heap, T.regs, T.sb⟩, a, b⟩
    · rw [← List.getElem?_take_of_lt hdN, ← hN, List.getElem?_take_of_lt hdN]; exact hf
    · rw [e L _ (Nat.le_of_lt hdN), ← hN, ← e L' _ (Nat.le_of_lt hdN)]; exact T.win

/-- The run after a `clearH` that left `hd - 1` handlers armed. -/
theorem Fin.low {c : Ctx} {h0 hd : Nat} {L : List Hfr} {R : Ends} {m : X} (hl : L.length = hd + 1) (h1 : h0 + 1 ≤ hd)
    (h : Fin c h0 L.dropLast R m) (h2 : ∀ d, R.to = some d → d < hd) : Fin c h0 L (R.low (hd - 1)) m := by
  induction R generalizing c with
  | moved ρ R ih => exact ⟨h.1, ih h.2 h2⟩
  | away =>
    have F : Away _ _ _ _ _ _ _ _ _ _ _ := h
    obtain ⟨L'', w1, w2, w3, w4⟩ := F.win
    exact ⟨F.rip, F.regs, F.heap, F.sb, ⟨L'', w1, w2, w3, w4.drop hl (by omega)⟩, F.up, F.fr⟩
  | _ =>
    refine Fin.prefix h (N := hd) ?_ h1 h2 fun _ e => nomatch e
    rw [List.dropLast_eq_take, hl, Nat.add_sub_cancel, List.take_take, Nat.min_self]

/-- A word of the stack is not the handler stack's. -/
theorem noh_stack {E : Env} (hw : E.Hw) {r o : UInt64} (ho : 8 ≤ o.toNat)
    (h1 : E.lo + o.toNat ≤ r.toNat) (h2 : r.toNat ≤ E.hi) : NoH E.fs (r - o) := by
  intro i hi
  apply hw.not; left
  have := toNat_lt64 r
  rw [UInt64.toNat_add, UInt64.toNat_sub, toU hi]
  omega

/-- A vreg 17 up (VA, VL, VN) is in R12, R14 or R15. -/
theorem phys_17 {v p : Nat} (hv : phys v = some p) (h : 17 ≤ v) : p ≠ 0 ∧ p ≠ 1 ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 10 ∧ p ≠ 11 := by
  unfold phys at hv; split at hv <;> first | omega | (cases hv; decide) | cases hv

/-- Where a longjmp to `A`'s handler lands, after the resume point's pops: RSP and RBP
the setjmp's, VR T, the spill slots, frame slots and operand stack the owner's as it left
them (`B` at `ml`), VA, VL and VN the thrower's. -/
theorem ARep.land {c : Ctx} {K Kt KB : Nat → Bool} {A B : Act} {s : S} {m ml m3 : X} {HM HMl : Nat → UInt8} {g : UInt64} {w : List Ev}
    (hA : ARep c K A m) (hB : ARep { c with HM := HMl } KB B ml) (hle : A.stack.length ≤ B.stack.length)
    (hag : ∀ x : Nat, (ml.reg 4).toNat ≤ x → x < c.hi → m3.mem x = ml.mem x)
    (r4 : m3.reg 4 = m.reg 4) (r5 : m3.reg 5 = m.reg 5) (r0 : m3.reg 0 = tWord)
    (rr : ∀ v p, phys v = some p → 17 ≤ v → Kt v = false → m3.reg p = s.reg v)
    (heap : ∀ x, c.O x → m3.mem x.toNat = s.mem x.toNat)
    (hH : ∀ x, c.H x → m3.mem x.toNat = HM x.toNat) :
    ARep { c with HM := HM } (kLand Kt KB) (A.land s g B w) m3 := by
  have hg := hA.geo; have hb := hA.bp_big; have ht := hA.top; have hh := hA.hi; have hl := hA.low
  have hgB := hB.geo; have hbB := hB.bp
  dsimp only at hgB hbB
  unfold frameBytes at hg hb hgB
  have rd : ∀ a : UInt64, (ml.reg 4).toNat ≤ a.toNat → a.toNat + 8 ≤ c.hi → read64 m3.mem a = read64 ml.mem a :=
    fun a h1 h2 => rd_congr (by omega) fun x hx1 hx2 => hag x (by omega) (by omega)
  have eD : (ml.reg 4).toNat + 8 * (B.stack.length - A.stack.length) = (m.reg 4).toNat := by omega
  refine ⟨fun v hv hk => ?_, ⟨fun _ h => by simp [Act.land] at h, fun _ h => by simp [Act.land] at h⟩,
    by rw [r5]; exact hA.bp, ?_, by rw [r4]; exact hl, ht, hh, fun x hx hT => heap x ⟨hx, hT⟩,
    fun j w hj a e => ?_, fun i w hi hw a e => ?_, fun a e => ?_, fun x h1 h2 => ?_, hA.args,
    fun _ hw => by simp [Act.land] at hw, hH⟩
  · show vget m3 v = (if v = 16 then tWord else if spilled v then B.s.reg v else s.reg v)
    unfold kLand at hk
    by_cases v16 : v = 16
    · subst v16
      simp only [↓reduceIte, Nat.reduceEqDiff]
      rw [vget_phys (show phys 16 = some 0 from rfl), r0]
    simp only [v16, ↓reduceIte] at hk ⊢
    by_cases hsp : spilled v = true
    · simp only [hsp, ↓reduceIte] at hk ⊢
      cases hp : phys v with
      | some p => rw [phys_some_not_spilled hp] at hsp; cases hsp
      | none =>
        have ⟨l, _⟩ := hB.slotIn hsp (i := 0) (by decide)
        have ⟨_, u7⟩ := hB.slotIn hsp (i := 7) (by decide)
        have sl := slot_toNat (m := ml) hsp (by rw [hB.bp]; dsimp only; omega)
        have := spilled_range hsp
        rw [hB.bp] at sl
        dsimp only at sl u7
        rw [show vslot ml v + (0 : Nat).toUInt64 = vslot ml v from UInt64.add_zero _] at l
        rw [vget_spill hp, vslot_regs (show m3.reg 5 = ml.reg 5 by rw [r5, hA.bp, hbB]) v, rd _ l (by omega),
          ← vget_spill hp]
        exact hB.regs v hv hk
    · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      by_cases h17 : 17 ≤ v
      · simp only [h17, ↓reduceIte] at hk
        cases hp : phys v with
        | some p => rw [vget_phys hp]; exact rr v p hp h17 hk
        | none => exact absurd (phys_none hv hp) hsp
      · simp only [h17, ↓reduceIte] at hk; cases hk
  · show (m3.reg 4).toNat + frameBytes c.n + 8 * (B.stack.drop (B.stack.length - A.stack.length)).length = c.bp.toNat
    rw [List.length_drop, r4]; unfold frameBytes; omega
  · have hj' : (B.stack.drop (B.stack.length - A.stack.length))[j]? = some (some w) := hj
    rw [List.getElem?_drop] at hj'
    have hj2 := (List.getElem?_eq_some_iff.mp hj').1
    have e' : a.toNat = (ml.reg 4).toNat + 8 * (B.stack.length - A.stack.length + j) := by rw [e, r4]; omega
    rw [rd a (by omega) (by omega)]; exact hB.stk _ w hj' a e'
  · dsimp only at e hi; rw [rd a (by omega) (by omega)]; exact hB.slots i w hi hw a e
  · dsimp only at e; rw [rd a (by omega) (by omega)]; exact hB.rbx a e
  · dsimp only at h1 h2; rw [hag x (by omega) h2]; exact hB.up x h1 h2

section
variable {code : List UInt8} {base : Nat} {E : Env} {P : Prog} {gc : Bool} {ent obj : Nat → Nat} {adr : Nat → Nat → Nat}

/-- A `setjmp`'s second way out, `m` the machine at it the first time but for what collections moved. -/
theorem land_ok (hw : E.Hw) {a n z : Nat} {k : Int} {rest : List UInt8} (hd : code.drop (a - base) = setjmpM k ++ rest) (hb : base ≤ a)
    (ha : a + (sjR + 5) < 2 ^ 64) {c : Ctx} {K Kt KB : Nat → Bool} {A B : Act} {L : List Hfr} {m m2 : X} {s : S} {g : UInt64} {w : List Ev} {f : Hfr}
    (hA : ARep c K A m) (tw : c.Tw) (env : c.toEnv = E) (hn : c.n = n) (hp : c.bp.toNat + 8 = E.lo + z) (hL : L.length = A.hd + 1) (h0 : A.hd0 ≤ A.hd)
    (hcp : A.hd ≤ 512) (hhm : A.sb.fs = E.fs) (ef : f = ⟨m.reg 4 - 24, m.reg 5, UInt64.ofNat (a + sjR)⟩) (hle : A.stack.length ≤ B.stack.length)
    (F : Fin c A.hd0 (L ++ [f]) (.thr (A.hd + 1) s g Kt B KB w) m2) :
    Reaches code base (fun m3 => m3.rip = a + (sjR + 5) ∧ Here E n z { c with HM := m3.mem } (kLand Kt KB) (A.land s g B w) L m3) m2 := by
  subst env ef
  obtain ⟨T, -, hS⟩ := F
  obtain ⟨ml, HMl, hB, hag⟩ := hS (by omega)
  obtain ⟨f2, hf2, t1, t2, t3⟩ := T.fr
  rw [List.getElem?_append_right (by omega), hL, Nat.sub_self] at hf2
  cases hf2
  refine (sj_tailM hd hb (m3 := m2) ?_).keepX.mono fun m3 ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8⟩, sy⟩ => ⟨b1, ?_⟩
  · rw [t1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have q4 : m3.reg 4 = m.reg 4 := by rw [b2, t2, u_a24, u_a16, u_a8]
  have q5 : m3.reg 5 = m.reg 5 := by rw [b6 5 (by decide) (by decide) (by decide) (by decide), t3]
  have q0 : m3.reg 0 = tWord := by rw [b6 0 (by decide) (by decide) (by decide) (by decide), T.rax]
  refine ⟨ARep.land hA hB hle (fun x h1 h2 => by rw [b7]; exact hag x h1 (Nat.zero_le _) h2) q4 q5 q0
    (fun v p hv h17 hk => ?_) (fun x hx => by rw [b7]; exact T.heap x hx) (fun _ _ => rfl),
    rfl, hn, hp, ⟨b8.trans ((X.sb_eq T.sb).1.trans hhm.symm), .lost _, sy.2.2.trans (X.sb_eq T.sb).2⟩, hL, h0, hcp, ?_⟩
  · have := phys_17 hv h17
    rw [b6 p this.2.1 (phys_ne hv).1 this.2.2.2.2.1 this.2.2.2.2.2]; exact T.regs v p hv h17 hk
  · have W := T.win
    rw [List.take_left' hL] at W
    rw [b7]; exact ⟨W, tw⟩

/-- On from where a switch back lands. -/
theorem resume_ok (hP : Placed P gc code base ent obj adr) {f z p q len lo h hd hd0 : Nat} {F : Fn} {c : Ctx} {L : List Hfr} {r : Nat → UInt64}
    {M : Nat → UInt8} {b : Bases} {B : Act} {KB : Nat → Bool} {w : List Ev} {R : Ends} {m1 : X} {l1 : List KEv} (hf : P.fn f = some F)
    (hi : F.body[p]? = some (.saveCtx q)) (hq : okReg q) (hip : P.lab (r 0) = some (f, p)) (hbp : (r 5).toNat + 8 = E.lo + z)
    (hle : len ≤ B.stack.length) (hsp : (r 4).toNat + frameBytes F.n + 8 * len = (r 5).toNat) (env : c.toEnv = E) (hn : c.n = F.n)
    (hp : c.bp.toNat + 8 = E.lo + z) (hL : L.length = hd + 1) (h0 : hd0 ≤ hd) (hlo : hd ≤ lo) (hh0 : B.hd0 = hd0)
    (tw : c.Tw) (F1 : Away c L F.n lo h r M b B KB m1) (hdR : ∀ d, R.to = some d → d ≤ hd)
    (ih : Good code base E P adr f (p + 1) z ((B.back2 r M b len h w).set q 2) (fun v => (kBack2 KB v || v == 16) && v != q) R) (hlg : LogOk E.O E.Sk E.fs E.V w l1) :
    ReachesK E.kern code base (fun m' l' => Fin c hd0 L R m' ∧ Asked code base E.O E.Sk E.fs E.V R m' l') m1 l1 := by
  subst env
  obtain ⟨c', hfr, hn', ml, HMl, hB, hag⟩ := F1.fr
  obtain ⟨L', w1, w2, w3, w4⟩ := F1.win
  obtain ⟨F2, q2, hF2, hq2, hip'⟩ := hP.lab _ _ _ hip
  rw [hf] at hF2; cases hF2
  rw [hi] at hq2; cases hq2
  have e5 : r 5 = c.bp := u64_eq (by omega)
  have hB' := hB.fr hfr (by rw [hn', hn])
  have b2 := ARep.back2 (c := c) (m' := m1) (HM := m1.mem) (M := M) (b := b) (r := r) (len := len) (h := h) (w := w) hB' hle
    (fun x h1 h2 h3 => hag x h1 h2 (by rw [hfr.env]; exact h3)) F1.regs e5
    (by rw [hn, hsp, e5]) F1.heap fun _ _ => rfl
  refine (cont_run (hP.ins _ _ _ _ hf hi) (F1.rip.trans hip') hq b2).keepX.transK fun m2 ⟨⟨r2, A2⟩, ef⟩ => ?_
  have full := w4.full hL hlo
  have hlen : hd + 1 ≤ L'.length := by have := congrArg List.length full; rw [List.length_take] at this; omega
  have H2 : Here c.toEnv F.n z { c with HM := m1.mem } (fun v => (kBack2 KB v || v == 16) && v != q)
      ((B.back2 r M b len h w).set q 2) L' m2 :=
    ⟨A2, rfl, hn, hp, Side.lost (ef.sb.trans F1.sb), w1, by show B.hd0 ≤ h; omega, w2, w3, tw⟩
  refine (ih F _ L' m2 l1 hf H2 r2 hlg).mono fun m3 l3 ⟨h3, o3⟩ => ⟨?_, o3⟩
  have h3 : Fin c hd0 L' R m3 := by
    have := Fin.ctx h3
    rwa [show ((B.back2 r M b len h w).set q 2).hd0 = hd0 from hh0] at this
  exact h3.prefix (N := hd + 1) (by rw [full, List.take_of_length_le (by omega)]) (by omega)
    (fun d e => by have := hdR d e; omega) fun _ _ _ h => .trans hL full h

end

/-! ## Seen from outside -/

/-- The end of a run, `m` the machine at its start.  After a return: back at the
return address, which is popped, the callee-saved registers back, the result in the registers and the heap, the
caller's stack and the handler stack as they were, the FS and GS bases the spec's.  After a longjmp (to a handler of the caller's or
further out): at the handler's frame, the handler stack without it, the heap the spec's, the caller's stack as it was.  After a
switch away: just after another context's jump to one saved on this stack.  After an
exit: at the `exit_group` call, the heap the spec's.  And at an instruction the CPU refuses, or the call of the
collector, the registers too.  With collections on the way, the same of the machine `m` moved (`X.mv`). -/
def Post (code : List UInt8) (base : Nat) (E : Env) (L : List Hfr) (m : X) : Ends → X → Prop
  | .ret r Kr b _, m' =>
    m'.rip = (read64 m.mem (m.reg 4)).toNat ∧ m'.reg 4 = m.reg 4 + 8 ∧
    m'.reg 5 = m.reg 5 ∧ m'.reg 3 = m.reg 3 ∧
    (∀ v p, phys v = some p → v ≠ 4 → Kr v = false → m'.reg p = r.reg v) ∧
    (∀ x, E.O x → m'.mem x.toNat = r.mem x.toNat) ∧
    (∀ x : Nat, (m.reg 4).toNat ≤ x → x < E.hi → m'.mem x = m.mem x) ∧
    Win E.fs L m'.mem ∧ m'.sb = b
  | .thr d s g Kt _ _ _, m' =>
    (∃ fr, L[d]? = some fr ∧ m'.rip = fr.ip.toNat ∧ m'.reg 4 = fr.rsp ∧ m'.reg 5 = fr.rbp) ∧
    m'.reg 0 = tWord ∧ Win E.fs (L.take d) m'.mem ∧
    (∀ x, E.O x → m'.mem x.toNat = s.mem x.toNat) ∧
    (∀ v p, phys v = some p → 17 ≤ v → Kt v = false → m'.reg p = s.reg v) ∧
    (∀ x : Nat, (m.reg 4).toNat ≤ x → x < E.hi → m'.mem x = m.mem x) ∧ m'.sb = ⟨E.fs, g⟩
  | .away _ _ _ r M b _ _ _, m' =>
    m'.rip = (r 0).toNat ∧ m'.reg = r ∧ m'.sb = b ∧ (∀ x, E.O x → m'.mem x.toNat = M x.toNat) ∧
    (∀ x : Nat, (m.reg 4).toNat ≤ x → (r 4).toNat ≤ x → x < E.hi → m'.mem x = m.mem x)
  | .exit cd s _, m' =>
    SysAt code base m' 2 ∧ m'.reg 0 = 231 ∧ m'.reg 7 = cd ∧ (∀ x, E.O x → m'.mem x.toNat = s.mem x.toNat)
  | .stop o s K _, m' =>
    StopAt code base o m' ∧ (∀ v p, phys v = some p → K v = false → m'.reg p = s.reg v) ∧ (∀ x, E.O x → m'.mem x.toNat = s.mem x.toNat)
  | .moved ρ R, m' => (m.reg 4).toNat % 8 = 0 ∧ Post code base E L (m.mv ρ E.hi) R m'
  | .off _, _ => True

/-- The function's frame `cc` sits just below the return address, at `m`'s RSP. -/
theorem Fin.post {code : List UInt8} {base : Nat} {cc : Ctx} {h : Nat} {L : List Hfr} {R : Ends} {m m' : X}
    (bp : cc.bp.toNat + 8 = (m.reg 4).toNat) (top : (m.reg 4).toNat + 8 ≤ cc.hi) (hh : cc.hi < 2 ^ 64)
    (rbp : read64 cc.M0 cc.bp = m.reg 5) (rbx : cc.rbx = m.reg 3) (up : ∀ x, (m.reg 4).toNat ≤ x → x < cc.hi → cc.M0 x = m.mem x)
    (hL : L.length = h + 1) (hd : ∀ d, R.to = some d → d ≤ h) (F : Fin cc h L R m') (o : R.at code base m') : Post code base cc.toEnv L m R m' := by
  induction R generalizing cc m with
  | exit | stop => exact ⟨o, F⟩
  | off => trivial
  | moved ρ R ih =>
    obtain ⟨⟨a1, a2, a3⟩, F⟩ := F
    refine ⟨by omega, ih (cc := cc.mv ρ) (m := m.mv ρ cc.hi) bp top hh ?_ (congrArg ρ rbx) (fun x h1 h2 => ?_) hd F o⟩
    · exact (mvMem_read a2 (Nat.zero_le _) (by omega) a3).trans (congrArg ρ rbp)
    · exact mvMem_congr (b := (m.reg 4).toNat) (by omega) a1 a3 up (Nat.zero_le _) (Nat.le_refl _) h1 h2
  | away =>
    have F : Away _ _ _ _ _ _ _ _ _ _ _ := F
    exact ⟨F.rip, F.regs, F.sb, F.heap, fun x h1 h2 h3 => (F.up x (by omega) h2 h3).trans (up x h1 h3)⟩
  | ret r Kr b =>
    obtain ⟨R, W, eb⟩ := F
    refine ⟨?_, u64_eq ?_, R.rbp.trans rbp, R.rbx.trans rbx, R.regs, R.heap, fun x h1 h2 => (R.up x (by omega) h2).trans (up x h1 h2),
      by rw [List.take_of_length_le (by omega)] at W; exact W, eb⟩
    · rw [R.rip (m.reg 4) (by omega), rd_congr (by omega) fun x h1 h2 => up x h1 (by omega)]
    · rw [R.rsp, add8_toNat (by omega)]; omega
  | thr d s g Kt B KB =>
    obtain ⟨T, lo, _⟩ := F
    exact ⟨T.fr, T.rax, T.win, T.heap, T.regs, fun x h1 h2 => (lo (hd _ rfl) x (by omega) h2).trans (up x h1 h2), T.sb⟩

/-! ## The theorem -/

/-- What the program knows of the registers at the jump away. -/
theorem ARep.left {c : Ctx} {K : Nat → Bool} {A : Act} {m m1 : X} {a : UInt64} {q : Nat} (hA : ARep c K A m)
    (hO : ∀ o ∈ [0, 0x18, 0x38, 0x28], ∀ i : Nat, i < 8 → c.O (a + o + i.toUInt64)) (hq : vget m q = a)
    (h : m1.reg 0 = read64 m.mem (vget m q + 0x28) ∧ m1.reg 3 = read64 m.mem (vget m q + 0x18) ∧
      m1.reg 4 = read64 m.mem (vget m q) ∧ m1.reg 5 = read64 m.mem (vget m q + 0x38) ∧
      ∀ p, p ≠ 0 → p ≠ 3 → p ≠ 4 → p ≠ 5 → p ≠ 11 → m1.reg p = m.reg p) :
    ∀ p w, leftR K A.s a p = some w → m1.reg p = w := by
  rw [hq] at h
  obtain ⟨h0, h3, h4, h5, hr⟩ := h
  have rd : ∀ o ∈ [0, 0x18, 0x38, 0x28], read64 m.mem (a + o) = read64 A.s.mem (a + o) := fun o ho =>
    read64_agree fun i hi => hA.heap _ (hO o ho i hi).1 (hO o ho i hi).2
  have kn : ∀ v p w, phys v = some p → p ≠ 0 → p ≠ 3 → p ≠ 4 → p ≠ 5 → p ≠ 11 → okReg v → known K A.s v = some w → m1.reg p = w := by
    intro v p w hp p0 p3 p4 p5 p11 hv hk
    unfold known at hk
    split at hk
    · cases hk
    · rename_i hn; cases hk; rw [hr p p0 p3 p4 p5 p11, ← hA.regs v hv (by simpa using hn), vget_phys hp]
  intro p w hw
  unfold leftR at hw
  split at hw
  · cases hw; rw [h0]; exact rd _ (by simp)
  · cases hw; rw [h3]; exact rd _ (by simp)
  · cases hw; rw [h4]; have := rd 0 (by simp); rwa [UInt64.add_zero] at this
  · cases hw; rw [h5]; exact rd _ (by simp)
  · exact kn 17 12 w rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hw
  · exact kn 18 14 w rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hw
  · exact kn 19 15 w rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hw
  · cases hw

theorem runs_ok {code : List UInt8} {base : Nat} {E : Env} {P : Prog} {gc : Bool} {ent obj : Nat → Nat}
    {adr : Nat → Nat → Nat} (hP : Placed P gc code base ent obj adr) (hap : E.Apart) (hw : E.Hw) (hg : gc = true → E.Cfg)
    (hmv : ∀ i f pc, (E.kern i).mv (.ofNat (adr f pc)) = .ofNat (adr f pc)) (hkr : ∀ i w, E.ra w → (E.kern i).mv w = w)
    {f pc z : Nat} {A : Act} {K : Nat → Bool} {R : Ends} (h : Runs E P gc f pc z A K R) :
    Good code base E P adr f pc z A K R := by
  induction h with
  | op hf hfit hi hbr hc hq hst _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    have hz48 := fun h => H.roomN (k := 1) h
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    exact (op_ok (hP.ins _ _ _ _ hf hi) hbr hm (hP.low _ _) hA hz hap hg hc hfs.1 (fun g hB t v h => (hq g hB t v h).imp id fun h => ⟨h.1, hz48 h.2.1, h.2.2⟩) hst).keepX.transK
      fun m' ⟨⟨r', hA'⟩, e⟩ => ih _ c L m' l hf ⟨hA', rfl, hn, hp, e.trans hfs, hL, h0, hcp, hW⟩ r' hlg
  | opM hf hfit hi hgc ho hc hst _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    subst hgc
    exact (opM_ok (hP.ins _ _ _ _ hf hi) hm (hP.low _ _) hA hz (hg rfl) ho hc hst).keepX.transK
      fun m' ⟨⟨r', hA'⟩, e⟩ => ih _ c L m' l hf ⟨hA', rfl, hn, hp, e.trans hfs, hL, h0, hcp, hW⟩ r' hlg
  | var hf hfit hi hv hc hst _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    exact (var_ok (hP.ins _ _ _ _ hf hi) hm hA hz hv hc hst).keepX.transK
      fun m' ⟨⟨r', hA'⟩, e⟩ => ih _ c L m' l hf ⟨hA', rfl, hn, hp, e.trans hfs, hL, h0, hcp, hW⟩ r' hlg
  | brNext hf hfit hi hbr ho hu hst _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    exact ((br_ok (hP.ins _ _ _ _ hf hi) hbr ho hm hA hz hu).1 _ hst).keepX.transK
      fun m' ⟨⟨r', hA'⟩, e⟩ => ih _ c L m' l hf ⟨hA', rfl, hn, hp, e.trans hfs, hL, h0, hcp, hW⟩ r' hlg
  | brJump hf hfit hi hbr ho hu hst _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    exact ((br_ok (hP.ins _ _ _ _ hf hi) hbr ho hm hA hz hu).2 _ hst).keepX.transK
      fun m' ⟨⟨r', hA'⟩, e⟩ => ih _ c L m' l hf ⟨hA', rfl, hn, hp, e.trans hfs, hL, h0, hcp, hW⟩ r' hlg
  | fr hf hfit hi ho hu hst _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    obtain ⟨e1, e2⟩ := stepF_hd hst
    exact ((fr_ok (hP.pro _ _ hf).1 ho hst).at (hP.ins _ _ _ _ hf hi) hm).keepX.transK
      fun m' ⟨⟨r', hA'⟩, e⟩ => by
        have := ih _ c L m' l hf ⟨hA' c _ _ _ hA hz (by rw [hn]; exact hst) hu, rfl, hn, hp, (stepF_sb hst) ▸ (stepF_fp hst) ▸ e.trans hfs,
          by rw [e1]; exact hL, by rw [e1, e2]; exact h0, by rw [e1]; exact hcp, hW⟩ r' (by rw [stepF_w hst]; exact hlg)
        rwa [e2] at this
  | @call f pc z A K R F g s1 K1 b w hf hfit hi hrun _ ih1 ih2 =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    obtain ⟨off, hoff, ⟨ht, hne⟩, hb, he, rest, hd⟩ := hP.ins _ _ _ _ hf hi
    have he : adr _ _ = adr _ _ + 5 := he
    refine ReachesK.atF hm hb (by rw [hd]; exact fetch_call _ rest hoff.1 hoff.2) ⟨_, .call (by rw [← he, ht]; exact hne)⟩ fun m1 hx => ?_
    cases hx
    refine (call_ok (b := adr f (pc + 1)) hP hap hw hG (hP.low _ _) (fun i => hmv i _ _) hkr H hfit hfG hrun ih1 H.rep rfl rfl
      rfl (by rw [← he]) ⟨by rfl, by rfl⟩ ?_ hlg).trans fun m' l' ⟨o, h1, _⟩ => ?_
    · refine .inl ?_
      show (_ : Int).toNat = _
      rw [← he, ht]; rfl
    · obtain ⟨r', H'⟩ := h1.ret _ _ _ _ rfl
      exact (ih2 _ _ L m' l' hf H' r' o.1).mono fun _ _ h => ⟨h.1.ctx, h.2⟩
  | @callT f pc z A K F g d s g' Kt B KB w hf hfit hi hrun ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    obtain ⟨off, hoff, ⟨ht, hne⟩, hb, he, rest, hd⟩ := hP.ins _ _ _ _ hf hi
    have he : adr _ _ = adr _ _ + 5 := he
    refine ReachesK.atF hm hb (by rw [hd]; exact fetch_call _ rest hoff.1 hoff.2) ⟨_, .call (by rw [← he, ht]; exact hne)⟩ fun m1 hx => ?_
    cases hx
    refine (call_ok (b := adr f (pc + 1)) hP hap hw hG (hP.low _ _) (fun i => hmv i _ _) hkr H hfit hfG hrun ih H.rep rfl rfl
      rfl (by rw [← he]) ⟨by rfl, by rfl⟩ ?_ hlg).mono fun m' _ ⟨o, h, _⟩ => ⟨h.thr _ _ _ _ _ _ _ rfl, o.1, trivial⟩
    refine .inl ?_
    show (_ : Int).toNat = _
    rw [← he, ht]; rfl
  | @callInd f pc z A K R F j q g s1 K1 b w hf hfit hi hq hkq hptr hrun _ ih1 ih2 =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    refine callInd_go (hP.ins _ _ _ _ hf hi) (hP.low f (pc + 1)) hq hkq (hP.ptr _ _ hptr) H hm
      fun m1 m2 H1 l4 lm r1 e1 f1 hr => ?_
    refine (call_ok hP hap hw hG (hP.low f (pc + 1)) (fun i => hmv i _ _) hkr H1 hfit hfG hrun ih1 H.rep
      l4.symm lm.symm r1 e1 f1 (.inr hr) hlg).trans fun m' l' ⟨o, h1, _⟩ => ?_
    obtain ⟨r', H'⟩ := h1.ret _ _ _ _ rfl
    exact (ih2 _ _ L m' l' hf H' r' o.1).mono fun _ _ h => ⟨h.1.ctx, h.2⟩
  | @callIndT f pc z A K F j q g d s g' Kt B KB w hf hfit hi hq hkq hptr hrun ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    refine callInd_go (hP.ins _ _ _ _ hf hi) (hP.low f (pc + 1)) hq hkq (hP.ptr _ _ hptr) H hm
      fun m1 m2 H1 l4 lm r1 e1 f1 hr => ?_
    exact (call_ok hP hap hw hG (hP.low f (pc + 1)) (fun i => hmv i _ _) hkr H1 hfit hfG hrun ih H.rep
      l4.symm lm.symm r1 e1 f1 (.inr hr) hlg).mono fun m' _ ⟨o, h, _⟩ => ⟨h.thr _ _ _ _ _ _ _ rfl, o.1, trivial⟩
  | @callG f pc z A K R F g ρ s1 K1 b w hf hfit hi hrun _ ih1 ih2 =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    obtain ⟨off, hoff, ⟨ht, hne⟩, hb, he, rest, hd⟩ := hP.ins _ _ _ _ hf hi
    have he : adr _ _ = adr _ _ + 5 := he
    refine ReachesK.atF hm hb (by rw [hd]; exact fetch_call _ rest hoff.1 hoff.2) ⟨_, .call (by rw [← he, ht]; exact hne)⟩ fun m1 hx => ?_
    cases hx
    refine (call_ok (b := adr f (pc + 1)) hP hap hw hG (hP.low _ _) (fun i => hmv i _ _) hkr H hfit hfG hrun ih1 H.rep rfl rfl
      rfl (by rw [← he]) ⟨by rfl, by rfl⟩ ?_ hlg).trans fun m' l' ⟨o, _, h1⟩ => ?_
    · refine .inl ?_
      show (_ : Int).toNat = _
      rw [← he, ht]; rfl
    · obtain ⟨al, h1⟩ := h1 _ _ rfl
      obtain ⟨r', H'⟩ := h1.ret _ _ _ _ rfl
      exact (ih2 _ _ L m' l' hf H' r' o.1).mono fun _ _ h => ⟨h.1.ctx.mv al, h.2.mv⟩
  | @callIndG f pc z A K R F j q g ρ s1 K1 b w hf hfit hi hq hkq hptr hrun _ ih1 ih2 =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    refine callInd_go (hP.ins _ _ _ _ hf hi) (hP.low f (pc + 1)) hq hkq (hP.ptr _ _ hptr) H hm
      fun m1 m2 H1 l4 lm r1 e1 f1 hr => ?_
    refine (call_ok hP hap hw hG (hP.low f (pc + 1)) (fun i => hmv i _ _) hkr H1 hfit hfG hrun ih1 H.rep
      l4.symm lm.symm r1 e1 f1 (.inr hr) hlg).trans fun m' l' ⟨o, _, h1⟩ => ?_
    obtain ⟨al, h1⟩ := h1 _ _ rfl
    obtain ⟨r', H'⟩ := h1.ret _ _ _ _ rfl
    exact (ih2 _ _ L m' l' hf H' r' o.1).mono fun _ _ h => ⟨h.1.ctx.mv al, h.2.mv⟩
  | @callGT f pc z A K F g ρ d s g' Kt B KB w hf hfit hi hrun ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    obtain ⟨off, hoff, ⟨ht, hne⟩, hb, he, rest, hd⟩ := hP.ins _ _ _ _ hf hi
    have he : adr _ _ = adr _ _ + 5 := he
    refine ReachesK.atF hm hb (by rw [hd]; exact fetch_call _ rest hoff.1 hoff.2) ⟨_, .call (by rw [← he, ht]; exact hne)⟩ fun m1 hx => ?_
    cases hx
    refine (call_ok (b := adr f (pc + 1)) hP hap hw hG (hP.low _ _) (fun i => hmv i _ _) hkr H hfit hfG hrun ih H.rep rfl rfl
      rfl (by rw [← he]) ⟨by rfl, by rfl⟩ ?_ hlg).mono fun m' _ ⟨o, _, h⟩ => ⟨⟨(h _ _ rfl).1, (h _ _ rfl).2.thr _ _ _ _ _ _ _ rfl⟩, o.1, trivial⟩
    refine .inl ?_
    show (_ : Int).toNat = _
    rw [← he, ht]; rfl
  | @callIndGT f pc z A K F j q g ρ d s g' Kt B KB w hf hfit hi hq hkq hptr hrun ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    refine callInd_go (hP.ins _ _ _ _ hf hi) (hP.low f (pc + 1)) hq hkq (hP.ptr _ _ hptr) H hm
      fun m1 m2 H1 l4 lm r1 e1 f1 hr => ?_
    exact (call_ok hP hap hw hG (hP.low f (pc + 1)) (fun i => hmv i _ _) hkr H1 hfit hfG hrun ih H.rep
      l4.symm lm.symm r1 e1 f1 (.inr hr) hlg).mono fun m' _ ⟨o, _, h⟩ => ⟨⟨(h _ _ rfl).1, (h _ _ rfl).2.thr _ _ _ _ _ _ _ rfl⟩, o.1, trivial⟩
  | @callA f pc z A K F g ρ n lo h r M b B KB w hf hfit hi hrun ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    obtain ⟨off, hoff, ⟨ht, hne⟩, hb, he, rest, hd⟩ := hP.ins _ _ _ _ hf hi
    have he : adr _ _ = adr _ _ + 5 := he
    refine ReachesK.atF hm hb (by rw [hd]; exact fetch_call _ rest hoff.1 hoff.2) ⟨_, .call (by rw [← he, ht]; exact hne)⟩ fun m1 hx => ?_
    cases hx
    refine (call_ok (b := adr f (pc + 1)) hP hap hw hG (hP.low _ _) (fun i => hmv i _ _) hkr H hfit hfG hrun ih H.rep rfl rfl
      rfl (by rw [← he]) ⟨by rfl, by rfl⟩ ?_ hlg).mono fun m' _ ⟨o, _, h⟩ => ⟨⟨(h _ _ rfl).1, H.slots ▸ (h _ _ rfl).2.away _ _ _ _ _ _ _ _ _ rfl⟩, o.1, trivial⟩
    refine .inl ?_
    show (_ : Int).toNat = _
    rw [← he, ht]; rfl
  | @callIndA f pc z A K F j q g ρ n lo h r M b B KB w hf hfit hi hq hkq hptr hrun ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    refine callInd_go (hP.ins _ _ _ _ hf hi) (hP.low f (pc + 1)) hq hkq (hP.ptr _ _ hptr) H hm
      fun m1 m2 H1 l4 lm r1 e1 f1 hr => ?_
    exact (call_ok hP hap hw hG (hP.low f (pc + 1)) (fun i => hmv i _ _) hkr H1 hfit hfG hrun ih H.rep
      l4.symm lm.symm r1 e1 f1 (.inr hr) hlg).mono fun m' _ ⟨o, _, h⟩ => ⟨⟨(h _ _ rfl).1, H.slots ▸ (h _ _ rfl).2.away _ _ _ _ _ _ _ _ _ rfl⟩, o.1, trivial⟩
  | @callX f pc z A K F g R hf hfit hi hrun hq ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    obtain ⟨off, hoff, ⟨ht, hne⟩, hb, he, rest, hd⟩ := hP.ins _ _ _ _ hf hi
    have he : adr _ _ = adr _ _ + 5 := he
    refine ReachesK.atF hm hb (by rw [hd]; exact fetch_call _ rest hoff.1 hoff.2) ⟨_, .call (by rw [← he, ht]; exact hne)⟩ fun m1 hx => ?_
    cases hx
    refine (call_ok (b := adr f (pc + 1)) hP hap hw hG (hP.low _ _) (fun i => hmv i _ _) hkr H hfit hfG hrun ih H.rep rfl rfl
      rfl (by rw [← he]) ⟨by rfl, by rfl⟩ ?_ hlg).mono fun m' _ ⟨o, h, _⟩ => ⟨h.quits hq, o⟩
    refine .inl ?_
    show (_ : Int).toNat = _
    rw [← he, ht]; rfl
  | @callIndX f pc z A K F j q g R hf hfit hi hq hkq hptr hrun hqt ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    refine callInd_go (hP.ins _ _ _ _ hf hi) (hP.low f (pc + 1)) hq hkq (hP.ptr _ _ hptr) H hm
      fun m1 m2 H1 l4 lm r1 e1 f1 hr => ?_
    exact (call_ok hP hap hw hG (hP.low f (pc + 1)) (fun i => hmv i _ _) hkr H1 hfit hfG hrun ih H.rep
      l4.symm lm.symm r1 e1 f1 (.inr hr) hlg).mono fun m' _ ⟨o, h, _⟩ => ⟨h.quits hqt, o⟩
  | ret hf hfit hi he =>
    intro F' c L m l hf' H hm hlg
    have hW := H.winM hw
    obtain ⟨hb, he', rest, hd⟩ := hP.ins _ _ _ _ hf hi
    refine (ret_ok hb hd hm H.rep).keepX.monoK fun m' ⟨R, sx⟩ => ⟨⟨H.rep.ret R, ?_, sx.sb.trans H.fs.sb⟩, hlg, trivial⟩
    rw [R.mem, ← he, List.take_of_length_le (Nat.le_of_eq H.len)]; exact hW
  | @tail f pc z A K R F g hf hfit hi he hrun ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hW := H.winM hw
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    obtain ⟨off, hoff, ht, hb, he', rest, hd⟩ := hP.ins _ _ _ _ hf hi
    have hle : ∀ d, R.to = some d → d ≤ A.hd := fun _ e => hrun.thr_le e
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, _, tw⟩ := H
    rw [List.append_assoc] at hd
    refine (teardown_ok code _ base _ hb hd m hm).keepX.transK fun m1 ⟨⟨r1, hD⟩, f1⟩ => ?_
    have D := hD c K A hA
    have hd2 := drop_at hb hd
    rw [List.length_append, eJmpTo_length] at he'
    refine ReachesK.atF r1 (by omega) (by rw [hd2]; exact fetch_of_decode (decode_jmp _ rest hoff.1 hoff.2)) ⟨_, .jmp⟩ fun m2 hx => ?_
    cases hx
    have hbb := hA.bp_big; have htop := hA.top; have hh := hA.hi
    have hfG : frameBytes G.n + 8 + 8 * 0 + 40 ≤ z := hfG
    have rsp := D.rsp
    have hE : Entry c.toEnv G.n (fun v => K v || spilled v || v == 4) A.s A.up A.sb
        { m1 with rip := ((adr f pc + teardownT.length + 5 : Nat) + off : Int).toNat } := by
      refine ⟨fun v hv hk => ?_, fun v hv => by simp [hv], ?_, ?_, hh, fun x hx hT => ?_, fun j w hj a ha => ?_, f1.1.trans hfs.1, f1.2.2.trans hfs.2.2⟩
      · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hk
        rw [← hA.regs v hv hk.1.1]
        cases hq : phys v with
        | some p =>
          have ne := phys_ne hq
          rw [vget_phys hq, vget_phys hq]
          exact D.regs p (fun h3 => hk.2 (phys_4 (h3 ▸ hq))) ne.1 ne.2.1
        | none => rw [phys_none hv hq] at hk; cases hk.1.2
      · show c.lo + 32 + frameBytes G.n ≤ (m1.reg 4).toNat; omega
      · show (m1.reg 4).toNat + 8 + 8 * A.up.length ≤ c.hi; omega
      · show m1.mem _ = _; rw [D.mem]; exact hA.heap x hx hT
      · have ha : a.toNat = (m1.reg 4).toNat + 8 + 8 * j := ha
        have hj' := (List.getElem?_eq_some_iff.mp hj).1
        show read64 m1.mem a = w
        rw [D.mem, rd_congr (M' := c.M0) (by omega) fun x h1 h2 => hA.up x (by omega) (by omega)]
        exact hA.args j w hj a (by omega)
    refine (enter_ok hP hG ih hE (fun w hw => by
      show m1.reg 13 = w; rw [D.regs 13 (by decide) (by decide) (by decide)]; exact hA.cenv w hw)
      (by show (m1.reg 4).toNat = _; omega) ?_ hL hcp (by show Win _ _ m1.mem; rw [D.mem]; exact hW)
      (tw.of hh (by show (m1.reg 4).toNat ≤ _; omega) fun x h1 h2 => by show m1.mem x = _; rw [D.mem]; exact hA.up x (by omega) h2) hlg).mono
      fun m3 _ ⟨F, o⟩ => ⟨?_, o⟩
    · refine .inl ?_; show (_ : Int).toNat = _; omega
    have e8 : m1.reg 4 - 8 = c.bp := u64_eq (by rw [sub8_toNat (by omega)]; omega)
    refine Fin.fr (c' := entryCtx c.toEnv G.n _) ⟨rfl, e8, D.rbx, fun x h1 h2 => ?_⟩ (.inr fun d e => he ▸ hle d e) (by omega) hh (he ▸ F)
    show write64 m1.mem (m1.reg 4 - 8) (m1.reg 5) x = _
    rw [e8, D.mem, D.rbp]
    by_cases h8 : c.bp.toNat + 8 ≤ x
    · rw [wr_byte _ _ (by omega) (by omega)]; exact hA.up x (by omega) h2
    · rw [show read64 c.M0 c.bp = read64 m.mem c.bp from
        rd_congr (by omega) fun y h3 h4 => (hA.up y h3 (by omega)).symm, write64_same]
      exact hA.up x h1 h2
  | @tls f pc z A K R F o hf hfit hi ho hu hB hO _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    exact ((tlsM_seg ho).at (hP.ins _ _ _ _ hf hi) hm).keepX.transK
      fun m' ⟨⟨r', hR⟩, e⟩ => ih _ c L m' l hf ⟨hR c K A A.sb hB hA hz hfs.1 hu hfs.2.2 hO, rfl, hn, hp, e.trans hfs, hL, h0, hcp, hW⟩ r' hlg
  | @blk f pc z A K R F o hf hfit hi hfit7 ho hu hfine hw hrd hM _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room96 hfit7
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    obtain ⟨g, r, hb, hT⟩ := hP.ins _ _ _ _ hf hi
    exact (blk_ok ho hA hz hap hg hu hfine hw hrd hfs.1 hM (fun h1 h2 => by have := hT h1 h2; rw [h1] at this; exact this) hb (hP.low _ _) hm).keepX.transK
      fun m' ⟨⟨r', hR⟩, e⟩ => ih _ c L m' l hf ⟨hR, rfl, hn, hp, e.trans hfs, hL, h0, hcp, hW⟩ r' hlg
  | @crypt f pc z A K R F o hf hfit hi hfit29 ho hu hfine hw hr1 hr2 _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz : c.room m (40 + 8 * 29) := H.roomN hfit29
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    exact (crypt_ok ho hA hz hu hfine hw hr1 hr2 (hP.ins _ _ _ _ hf hi) hm).trans
      fun m' l' ⟨r', e, el, hR⟩ => el ▸ ih _ c L m' l hf ⟨hR, rfl, hn, hp, e.trans hfs, hL, h0, hcp, hW⟩ r' hlg
  | @fnAddr f pc z A K R F d g w hf hfit hi hd hptr _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    obtain ⟨k, hk, ht, h4, hb⟩ := hP.ins _ _ _ _ hf hi
    have hw := hP.ptr _ _ hptr
    have eT : ((m.rip : Int) + 7 + k).toNat = obj g := by rw [hm, ht, Int.toNat_natCast]
    exact ((fnAddr_seg hd hk).at hb hm).keepX.transK
      fun m' ⟨⟨r', hR⟩, e⟩ => ih _ c L m' l hf ⟨hR c K A w hA (by rw [eT]; exact hw) (by rw [eT]; exact h4),
        rfl, hn, hp, e.trans hfs, hL, h0, hcp, hW⟩ r' hlg
  | @skip f pc z A K R F one hf hfit hi _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    obtain ⟨hb, he, rest, hd⟩ := hP.ins _ _ _ _ hf hi
    cases one with
    | false => exact ih _ c L m l hf H (by rw [hm, he]; rfl) hlg
    | true =>
      refine ReachesK.atF hm hb (by rw [hd]; rfl) ⟨_, .nop1⟩ fun m1 hx => ?_
      cases hx
      exact ih _ c L _ l hf ⟨H.rep.same rfl rfl rfl, H.env, H.slots, H.pos, H.fs, H.len, H.h0, H.cap, H.win⟩
        (by rw [he]; rfl) hlg
  | @copyArgs f pc z A K R F hf hfit hi hB hO hn _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    obtain ⟨hA, rfl, hsl, hp, hfs, hL, h0, hcp, hW⟩ := H
    exact (copy_reach (hP.ins _ _ _ _ hf hi) hA hm hfs.1 hB hO (by rw [hsl]; exact hn)).keepX.transK
      fun m' ⟨⟨r', hR⟩, e⟩ => ih _ c L m' l hf ⟨hR, rfl, hsl, hp, e.trans hfs, hL, h0, hcp, hW⟩ r' hlg
  | @setCenv f pc z A K R F q hf hfit hi hq hk _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    exact ((setCenv_seg hq).at (hP.ins _ _ _ _ hf hi) hm).keepX.transK
      fun m' ⟨⟨r', hR⟩, e⟩ => ih _ c L m' l hf ⟨hR c K A hA hk, rfl, hn, hp, e.trans hfs, hL, h0, hcp, hW⟩ r' hlg
  | @getCenv f pc z A K R F d w s' hf hfit hi hd hw' hst _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    have hb := hP.ins _ _ _ _ hf hi
    have R := lift_next (o := .li d w) rfl hA hz hd (by simp [uses]) rfl hst fun s0' h0 => by
      simp only [step, Res.next.injEq] at h0; subst h0
      refine ((getCenv_seg hd).at hb hm).mono fun m' ⟨r', H'⟩ => ?_
      exact ⟨r', H' _ w hA.full_rep (hA.stackOk hz) (hA.cenv w hw')⟩
    exact R.keepX.transK fun m' ⟨⟨r', hR⟩, e'⟩ => ih _ c L m' l hf ⟨hR, rfl, hn, hp, e'.trans hfs, hL, h0, hcp, hW⟩ r' hlg
  | @chk f pc z A K R F ck d x y s' hf hfit hi hok hu hov hst _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    obtain ⟨k, cc, e, hk, hce, h1, h2⟩ := hP.ins _ _ _ _ hf hi
    have hok' : okReg d ∧ okReg x ∧ okReg y := by cases ck <;> exact hok
    have vx := hA.regs x hok'.2.1 (hu x (by cases ck <;> simp [chkOp, uses]))
    have vy := hA.regs y hok'.2.2 (hu y (by cases ck <;> simp [chkOp, uses]))
    have h16 : 16 ≤ (m.reg 4).toNat := by have := hA.low; unfold Env.room at hz; omega
    have hov' : chkOv ck (vget m x) (vget m y) = false := by rw [vx, vy]; exact hov
    have R := lift_next (o := chkOp ck d x y) (by cases ck <;> rfl) hA hz hok hu (by cases ck <;> rfl) hst
      fun s0' h0 => by
        have e0 : s0' = ((full A.s m).set d (chkVal ck (vget m x) (vget m y))).clobber := by
          cases ck <;> (simp only [chkOp, step, Res.next.injEq] at h0; exact h0.symm)
        subst e0
        rw [show kO (chkOp ck d x y) = clob d by cases ck <;> rfl]
        exact chk_run hok'.1 hok'.2.1 hok'.2.2 hk h1 hce h2 hm hA.full_rep (hA.stackOk hz)
          (fun _ h4 h5 => hA.stackOk8 hz h4 h5) h16 hov'
    exact R.keepX.transK fun m' ⟨⟨r', hR⟩, e'⟩ => ih _ c L m' l hf ⟨hR, rfl, hn, hp, e'.trans hfs, hL, h0, hcp, hW⟩ r' hlg
  | @yield f pc z A K R F hf hfit hi h0 hO _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    obtain ⟨hA, rfl, hn, hp, hfs, hL, hh0, hcp, hW⟩ := H
    obtain ⟨k, cc, hk, hkb, hb⟩ := hP.ins _ _ _ _ hf hi
    have hr0 : read64 m.mem pollW = 0 := by
      rw [← h0]; exact read64_agree fun i hi => hA.heap _ (hO i hi).1 (hO i hi).2
    exact (yield_reach hk hb hm hr0).keepX.transK fun m' ⟨⟨er, em, _, erip⟩, ef⟩ =>
      ih _ c L m' l hf ⟨hA.clobF er em, rfl, hn, hp, ef.trans hfs, hL, hh0, hcp, hW⟩ (by rw [erip, hkb, Int.toNat_natCast]) hlg
  | @setjmp f pc z A K R F hf hfit hi hhm hlt hrun hne ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    have hW := H.winM hw
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, _, tw⟩ := H
    have hF : m.fs = c.fs := hfs.1.trans hhm
    obtain ⟨k, ⟨hk, hnA⟩, ⟨hb, hab, rest, hd⟩, e, hbe, -, rest', hde⟩ := hP.ins _ _ _ _ hf hi
    have l61 := lSjM k
    have hlo := hA.low; have hg := hA.geo; have htop := hA.top; have hhi := hA.hi
    have ha := hP.low f (pc + 1)
    unfold Env.room at hz; unfold frameBytes at hg
    have nh : ∀ o : UInt64, 8 ≤ o.toNat → o.toNat ≤ 32 → NoH m.fs (m.reg 4 - o) := fun o h1 h2 => by
      rw [hF]; exact noh_stack hw h1 (by omega) (by omega)
    refine (setjmp_runM hk hnA hd hb (by omega) hde hbe (by omega) hm (fun hB => hF.trans (hw.1 hB)) hL hlt (by rw [hF]; exact hW) (by omega)
      (nh 8 (by decide) (by decide)) (nh 16 (by decide) (by decide)) (nh 24 (by decide) (by decide))
      (nh 32 (by decide) (by decide))).keepX.transK fun m' ⟨⟨r1, r2, r3, r4, r5⟩, sx⟩ => ?_
    have hA1 : ARep c (fun v => K v && v != 16) (A.set 16 nilWord) { m with reg := upd m.reg 0 nilWord } :=
      hA.setReg (show phys 16 = some 0 from rfl) rfl rfl rfl
    have H' : Here c.toEnv F.n z { c with HM := m'.mem } (fun v => K v && v != 16) A.arm
        (L ++ [⟨m.reg 4 - 24, m.reg 5, UInt64.ofNat (adr f pc + sjR)⟩]) m' :=
      ⟨hA1.chg hw rfl (lo := (m.reg 4).toNat - 32) (by omega) (by rw [← hF]; exact r4) r2 (fun _ _ => rfl) (A.hd + 1),
        rfl, hn, hp, ⟨r3.trans hfs.1, .lost _, sx.2.2.trans hfs.2.2⟩, by simp [hL, Act.arm], by simp only [Act.arm]; omega,
        by simp only [Act.arm]; omega, by rw [← hF]; exact r5, tw⟩
    refine (ih _ _ _ m' l hf H' (by rw [r1, hab, l61]) hlg).mono fun m'' _ ⟨h, o⟩ => ⟨?_, o⟩
    refine (Fin.ctx h).prefix (N := A.hd + 1) (List.take_append_of_le_length (by omega)) (by show A.hd0 + 1 ≤ A.hd + 1; omega)
      (fun d e => ?_) fun _ _ _ h => h.append
    have := hrun.thr_le e
    simp only [Act.arm] at this
    rcases Nat.lt_or_ge d (A.hd + 1) with h1 | h1
    · exact h1
    · exact absurd (by rw [e, show d = A.hd + 1 by omega]) hne
  | @caught f pc z A K R F s g Kt B KB w hf hfit hi hhm hlt hrun1 hle hrun2 ih1 ih2 =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    have hW := H.winM hw
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, _, tw⟩ := H
    have hF : m.fs = c.fs := hfs.1.trans hhm
    obtain ⟨k, ⟨hk, hnA⟩, ⟨hb, hab, rest, hd⟩, e, hbe, -, rest', hde⟩ := hP.ins _ _ _ _ hf hi
    have l61 := lSjM k
    have hlo := hA.low; have hg := hA.geo; have htop := hA.top; have hhi := hA.hi
    have ha := hP.low f (pc + 1)
    unfold Env.room at hz; unfold frameBytes at hg
    have nh : ∀ o : UInt64, 8 ≤ o.toNat → o.toNat ≤ 32 → NoH m.fs (m.reg 4 - o) := fun o h1 h2 => by
      rw [hF]; exact noh_stack hw h1 (by omega) (by omega)
    refine (setjmp_runM hk hnA hd hb (by omega) hde hbe (by omega) hm (fun hB => hF.trans (hw.1 hB)) hL hlt (by rw [hF]; exact hW) (by omega)
      (nh 8 (by decide) (by decide)) (nh 16 (by decide) (by decide)) (nh 24 (by decide) (by decide))
      (nh 32 (by decide) (by decide))).keepX.transK fun m' ⟨⟨r1, r2, r3, r4, r5⟩, sx⟩ => ?_
    have hA1 : ARep c (fun v => K v && v != 16) (A.set 16 nilWord) { m with reg := upd m.reg 0 nilWord } :=
      hA.setReg (show phys 16 = some 0 from rfl) rfl rfl rfl
    have H' : Here c.toEnv F.n z { c with HM := m'.mem } (fun v => K v && v != 16) A.arm
        (L ++ [⟨m.reg 4 - 24, m.reg 5, UInt64.ofNat (adr f pc + sjR)⟩]) m' :=
      ⟨hA1.chg hw rfl (lo := (m.reg 4).toNat - 32) (by omega) (by rw [← hF]; exact r4) r2 (fun _ _ => rfl) (A.hd + 1),
        rfl, hn, hp, ⟨r3.trans hfs.1, .lost _, sx.2.2.trans hfs.2.2⟩, by simp [hL, Act.arm], by simp only [Act.arm]; omega,
        by simp only [Act.arm]; omega, by rw [← hF]; exact r5, tw⟩
    refine (ih1 _ _ _ m' l hf H' (by rw [r1, hab, l61]) hlg).trans fun m2 l2 ⟨h, o2⟩ => ?_
    refine (land_ok hw hd hb (by omega) hA tw rfl hn hp hL h0 hcp hhm rfl hle (Fin.ctx h)).transK fun m3 ⟨b1, H3⟩ => ?_
    exact (ih2 _ _ _ m3 l2 hf H3 (by rw [b1, hab, l61]) o2.1).mono fun _ _ h => ⟨h.1.ctx, h.2⟩
  | @caughtG f pc z A K R F ρ s g Kt B KB w hf hfit hi hhm hlt hrun1 hle hrun2 ih1 ih2 =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    have hW := H.winM hw
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, _, tw⟩ := H
    have hF : m.fs = c.fs := hfs.1.trans hhm
    obtain ⟨k, ⟨hk, hnA⟩, ⟨hb, hab, rest, hd⟩, e, hbe, -, rest', hde⟩ := hP.ins _ _ _ _ hf hi
    have l61 := lSjM k
    have hlo := hA.low; have hg := hA.geo; have htop := hA.top; have hhi := hA.hi
    have ha := hP.low f (pc + 1)
    unfold Env.room at hz; unfold frameBytes at hg
    have nh : ∀ o : UInt64, 8 ≤ o.toNat → o.toNat ≤ 32 → NoH m.fs (m.reg 4 - o) := fun o h1 h2 => by
      rw [hF]; exact noh_stack hw h1 (by omega) (by omega)
    refine (setjmp_runM hk hnA hd hb (by omega) hde hbe (by omega) hm (fun hB => hF.trans (hw.1 hB)) hL hlt (by rw [hF]; exact hW) (by omega)
      (nh 8 (by decide) (by decide)) (nh 16 (by decide) (by decide)) (nh 24 (by decide) (by decide))
      (nh 32 (by decide) (by decide))).keepX.transK fun m' ⟨⟨r1, r2, r3, r4, r5⟩, sx⟩ => ?_
    have hA1 : ARep c (fun v => K v && v != 16) (A.set 16 nilWord) { m with reg := upd m.reg 0 nilWord } :=
      hA.setReg (show phys 16 = some 0 from rfl) rfl rfl rfl
    have H' : Here c.toEnv F.n z { c with HM := m'.mem } (fun v => K v && v != 16) A.arm
        (L ++ [⟨m.reg 4 - 24, m.reg 5, UInt64.ofNat (adr f pc + sjR)⟩]) m' :=
      ⟨hA1.chg hw rfl (lo := (m.reg 4).toNat - 32) (by omega) (by rw [← hF]; exact r4) r2 (fun _ _ => rfl) (A.hd + 1),
        rfl, hn, hp, ⟨r3.trans hfs.1, .lost _, sx.2.2.trans hfs.2.2⟩, by simp [hL, Act.arm], by simp only [Act.arm]; omega,
        by simp only [Act.arm]; omega, by rw [← hF]; exact r5, tw⟩
    refine (ih1 _ _ _ m' l hf H' (by rw [r1, hab, l61]) hlg).trans fun m2 l2 ⟨h, o2⟩ => ?_
    obtain ⟨al, F2⟩ := Fin.ctx h
    have kbp : ρ c.bp = c.bp := hrun1.keeps (.inl ⟨by omega, by omega⟩)
    refine (land_ok (A := A.mv ρ) hw hd hb (by omega) (hA.mv al kbp) (tw.mv hA.hi fun w hw => hrun1.keeps (.inr fun i => hkr i w hw)) rfl hn hp hL h0 hcp hhm ?_ (by
      show (A.stack.map _).length ≤ _; rw [List.length_map]; exact hle) F2).transK fun m3 ⟨b1, H3⟩ => ?_
    · show _ = Hfr.mk (m.reg 4 - 24) (ρ (m.reg 5)) _
      rw [hA.bp, kbp]
    exact (ih2 _ _ _ m3 l2 hf H3 (by rw [b1, hab, l61]) o2.1).mono fun _ _ h => ⟨h.1.ctx.mv al, h.2.mv⟩
  | @clearH f pc z A K R R0 F hf hfit hi hhm hlt hrun e0 ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    have hW := H.winM hw
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, _, tw⟩ := H
    have hF : m.fs = c.fs := hfs.1.trans hhm
    obtain ⟨k, ⟨hk, hnA⟩, ⟨hb, hab, rest, hd⟩, e, hbe, -, rest', hde⟩ := hP.ins _ _ _ _ hf hi
    have l5 : (clearM k).length = (clearM k).length := rfl
    have hlo := hA.low; have hg := hA.geo; have htop := hA.top; have hhi := hA.hi
    have ha := hP.low f (pc + 1)
    unfold Env.room at hz; unfold frameBytes at hg
    have nh : ∀ o : UInt64, 8 ≤ o.toNat → o.toNat ≤ 32 → NoH m.fs (m.reg 4 - o) := fun o h1 h2 => by
      rw [hF]; exact noh_stack hw h1 (by omega) (by omega)
    refine (clear_runM hk hnA hd hb (by omega) hde hbe (by omega) hm (fun hB => hF.trans (hw.1 hB)) (j := A.hd - 1) (L := L)
      (by omega) (by omega) (by rw [hF]; exact hW) (by omega)
      (nh 8 (by decide) (by decide)) (nh 16 (by decide) (by decide)) (nh 24 (by decide) (by decide))
      (nh 32 (by decide) (by decide))).keepX.transK fun m' ⟨⟨r1, r2, r3, r4, r5⟩, sx⟩ => ?_
    have H' : Here c.toEnv F.n z { c with HM := m'.mem } K { A with s := A.s.clobber, hd := A.hd - 1, fp := fun _ => none } L.dropLast m' :=
      ⟨hA.chg hw rfl (lo := (m.reg 4).toNat - 32) (by omega) (by rw [← hF]; exact r4) r2 (fun _ _ => rfl) (A.hd - 1),
        rfl, hn, hp, ⟨r3.trans hfs.1, .lost _, sx.2.2.trans hfs.2.2⟩, by rw [List.length_dropLast, hL]; dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, by rw [← hF]; exact r5, tw⟩
    refine (ih _ _ _ m' l hf H' (by rw [r1, hab, l5]) hlg).mono fun m'' _ ⟨h, o⟩ => ?_
    subst e0
    exact ⟨Fin.low hL (by omega) (Fin.ctx h) fun d e => by have := hrun.thr_le e; dsimp only at this; omega,
      by rw [Ends.low_log]; exact o.1, by rw [Ends.low_at]; exact o.2⟩
  | @longjmp f pc z A K F hf hfit hi hhm hpos =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    have hW := H.winM hw
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, _, tw⟩ := H
    have hF : m.fs = c.fs := hfs.1.trans hhm
    obtain ⟨k, ⟨hk, hnA⟩, ⟨hb, hab, rest, hd⟩, e, hbe, -, rest', hde⟩ := hP.ins _ _ _ _ hf hi
    
    have hlo := hA.low; have hg := hA.geo; have htop := hA.top; have hhi := hA.hi
    have ha := hP.low f (pc + 1)
    unfold Env.room at hz; unfold frameBytes at hg
    have nh : ∀ o : UInt64, 8 ≤ o.toNat → o.toNat ≤ 32 → NoH m.fs (m.reg 4 - o) := fun o h1 h2 => by
      rw [hF]; exact noh_stack hw h1 (by omega) (by omega)
    obtain ⟨fr, hfr⟩ := getLast_of_len hL
    refine (longjmp_runM hk hnA hd hb (by omega) hde hbe (by omega) hm (fun hB => hF.trans (hw.1 hB)) (j := A.hd - 1) (by omega) (by omega)
      (by rw [hF]; exact hW) hfr (by omega)
      (nh 8 (by decide) (by decide)) (nh 16 (by decide) (by decide)) (nh 24 (by decide) (by decide))
      (nh 32 (by decide) (by decide))).keepX.monoK fun m' ⟨⟨r1, r2, r3, r0, rk, _, rC, rW⟩, sx⟩ => ⟨?_, hlg, trivial⟩
    have hC : Chg c.fs ((m.reg 4).toNat - 32) (m.reg 4).toNat m.mem m'.mem := by rw [← hF]; exact rC
    have st := hC.stack hw (r := (m.reg 4).toNat) (Nat.le_refl _) hlo (by omega)
    refine ⟨⟨⟨fr, ?_, r1, r2, r3⟩, r0, ?_, fun x hx => ?_, fun v p hv h17 hk => ?_, by rw [sx.sb, hfs.sb, ← hhm]⟩,
      fun _ x h1 h2 => ?_, fun _ => ⟨m, c.HM, hA, fun x h1 _ h2 => st x h1 h2⟩⟩
    · rw [← hfr, List.getLast?_eq_getElem?, hL, Nat.add_sub_cancel]
    · rw [show L.take A.hd = L.dropLast by rw [List.dropLast_eq_take, hL, Nat.add_sub_cancel], ← hF]; exact rW
    · rw [hC.out hw (by omega) (by omega) x hx.1 hx.2]; exact hA.heap x hx.1 hx.2
    · have hv' : okReg v := by unfold phys at hv; unfold okReg; split at hv <;> first | omega | cases hv
      have := phys_17 hv h17
      rw [rk p this.1 this.2.1 this.2.2.1 this.2.2.2.1 (phys_ne hv).1 (phys_ne hv).2.1, ← vget_phys hv]
      exact hA.regs v hv' hk
    · rw [st x (by omega) h2]; exact hA.up x (by omega) h2
  | @sys f pc z A K R F k hf hfit hi hfit3 hu hnr hO _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz : c.room m 64 := H.room64 hfit3
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    have ec := hA.kcall hu
    have hl := hlg.length
    rw [← hl] at hO ih
    exact (sys_run (hP.ins _ _ _ _ hf hi).2 hm (hA.sp64 hz) (by rw [ec]; exact hnr) (hA.wrOut hz hO)).trans
      fun m' l' ⟨r', el, ⟨M, eM, el'⟩, h⟩ => el' ▸ ih _ c L m' (.sys _ M :: l) hf ⟨hA.sysd hz hO (by rw [ec] at h; exact h), rfl, hn, hp, Side.lost (by rw [el, ec, hfs.sb]; rfl), hL, h0, hcp, hW⟩ r'
        ⟨⟨ec, fun x hx => (eM _ (hA.sOut hz hx.1)).trans (hA.heap x hx.1 hx.2)⟩, hlg⟩
  | @sysOff f pc z A K F k hf hfit hi hfit3 hu hnr hO _ =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz : c.room m 64 := H.room64 hfit3
    obtain ⟨hA, rfl, -⟩ := H
    have ec := hA.kcall hu
    rw [← hlg.length] at hO
    exact (sys_run (hP.ins _ _ _ _ hf hi).2 hm (hA.sp64 hz) (by rw [ec]; exact hnr) (hA.wrOut hz hO)).trans
      fun m' l' ⟨_, _, ⟨M, eM, el'⟩, _⟩ => el' ▸ .done ⟨trivial, ⟨⟨ec, fun x hx => (eM _ (hA.sOut hz hx.1)).trans (hA.heap x hx.1 hx.2)⟩, hlg⟩, trivial⟩
  | @sysX f pc z A K F k hf hfit hi hfit3 hu hnr =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz : c.room m 64 := H.room64 hfit3
    obtain ⟨hA, rfl, -⟩ := H
    refine (sysX_run (hP.ins _ _ _ _ hf hi).2 hm (hA.sp64 hz)).monoK fun m' ⟨h1, h2, h3⟩ => ?_
    rw [hA.kcall hu] at h2
    exact ⟨⟨(congrArg KCall.nr h2).trans hnr, congrArg KCall.a1 h2,
      fun x hx => (h3 _ (hA.sOut hz hx.1)).trans (hA.heap x hx.1 hx.2)⟩, hlg, h1⟩
  | @serial f pc z A K R F hf hfit hi hk _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    exact (serial_run (hP.ins _ _ _ _ hf hi).2 hm (hA.sp40 hz)).trans
      fun m' l' ⟨r', el, ⟨e, he, el'⟩, h⟩ => el' ▸ ih _ c L m' (e :: l) hf ⟨hA.serial hz h, rfl, hn, hp, Side.lost (el.trans hfs.sb), hL, h0, hcp, hW⟩ r'
        ⟨by rw [← hA.regs 0 (by decide) hk]; cases e <;> exact he, hlg⟩
  | @fp f pc z A K R F o A' hf hfit hi hok hu hO hB hst _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    obtain ⟨ew, e1, e2, _⟩ := stepFp_same hst
    refine ((fp_seg (gc := gc) (t := false) hok).at (hP.ins _ _ _ _ hf hi) hm).trans fun m' l' ⟨el, r', ef, hR⟩ => ?_
    subst el
    obtain ⟨hA', hF⟩ := hR c K A A' hA hz hap hg hfs.2.1 hu hO hB hst
    rw [Bool.and_false] at hA'
    have := ih _ c L m' _ hf ⟨hA', rfl, hn, hp, ⟨((X.sb_eq ef).1.trans hfs.1).trans (congrArg Bases.fs (stepFp_sb hst)).symm, hF, ((X.sb_eq ef).2.trans hfs.2.2).trans (congrArg Bases.gs (stepFp_sb hst)).symm⟩, by rw [e1]; exact hL, by rw [e1, e2]; exact h0,
      by rw [e1]; exact hcp, hW⟩ r' (by rw [ew]; exact hlg)
    rwa [e2] at this
  | @fpM f pc z A K R F o A' hf hfit hi hok hu hO hgc hbx hB hst _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    obtain ⟨ew, e1, e2, _⟩ := stepFp_same hst
    replace e1 : (A'.bit true (A.s.reg 17)).hd = A.hd := e1
    replace e2 : (A'.bit true (A.s.reg 17)).hd0 = A.hd0 := e2
    replace ew : (A'.bit true (A.s.reg 17)).w = A.w := ew
    refine ((fp_seg (gc := gc) (t := true) hok).at (hP.ins _ _ _ _ hf hi) hm).trans fun m' l' ⟨el, r', ef, hR⟩ => ?_
    subst el
    obtain ⟨hA', hF⟩ := hR c K A A' hA hz hap hg hfs.2.1 hu hO (fun _ => ⟨hgc, hB⟩) hst
    rw [hbx, Bool.and_true] at hA'
    have := ih _ c L m' _ hf ⟨hA', rfl, hn, hp, ⟨((X.sb_eq ef).1.trans hfs.1).trans (congrArg Bases.fs (stepFp_sb hst)).symm, hF, ((X.sb_eq ef).2.trans hfs.2.2).trans (congrArg Bases.gs (stepFp_sb hst)).symm⟩, by rw [e1]; exact hL, by rw [e1, e2]; exact h0,
      by rw [e1]; exact hcp, hW⟩ r' (by rw [ew]; exact hlg)
    rwa [e2] at this
  | @trap f pc z A K R F o hf hfit hi hfit' hu hfine hO _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz : c.room m (40 + 8 * o.extra) := H.roomN hfit'
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    exact (trap_run (hP.ins _ _ _ _ hf hi) hm hA hz hu hfine hO).keepX.transK fun m' ⟨⟨r', hR⟩, ef⟩ =>
      ih _ c L m' l hf ⟨hR, rfl, hn, hp, ef.trans hfs, hL, h0, hcp, hW⟩ r' hlg
  | @cpu f pc z A K R F o hf hfit hi hfit' hok hu _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz : c.room m (40 + 8 * o.extra) := H.roomN hfit'
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    have hl := hlg.length
    rw [← hl] at ih
    exact (cpu_ok hok hu hA hz (hP.ins _ _ _ _ hf hi) hm).trans fun m' l' ⟨r', el, el', h⟩ =>
      el' ▸ ih _ c L m' (.cpu _ :: l) hf ⟨h, rfl, hn, hp, Side.lost (el.trans hfs.sb), hL, h0, hcp, hW⟩ r' ⟨rfl, hlg⟩
  | @stop f pc z A K F o hf hfit hi =>
    intro F' c L m l hf' H hm hlg
    obtain ⟨hA, rfl, -⟩ := H
    exact (stop_ok hA (hP.ins _ _ _ _ hf hi) hm).monoK fun m' ⟨h1, h3, h4⟩ => ⟨⟨h3, h4⟩, hlg, h1⟩
  | @gcEnd f pc z A K F o s' hf hfit hi hok hu hst =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    obtain ⟨hA, rfl, -⟩ := H
    exact (gcEnd_ok (hP.ins _ _ _ _ hf hi) hm hA hz hok hu hst).monoK fun m' ⟨h1, h3, h4⟩ => ⟨⟨h3, h4⟩, hlg, h1⟩
  | @gcOff f pc z A K F o s' hf hfit hi hok hu hst al _ =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    obtain ⟨hA, rfl, hn, hp, hfs, _, _, _, hW⟩ := H
    exact sweepOff_ok (hP.ins _ _ _ _ hf hi) hm hA hz hok hu hst hfs.sb hW.2 hlg hp al.2 fun m' l' lg => ⟨trivial, by rw [hn] at lg; exact lg, trivial⟩
  | @gcGo f pc z A K R F o s' s2 hf hfit hi hok hu hst sw hst2 _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    have al : c.Al := ⟨sw.al.1, by have := sw.al.2; omega, hA.hi⟩
    have go := sweep_ok (hP.ins _ _ _ _ hf hi) hm hA hz hp hok hu hst sw (by rw [hn]; exact hst2) hfs.sb hW.2 hlg
    rw [hn] at go
    exact go.trans fun m' l' ⟨r', sb, lg, hR⟩ =>
      (ih _ (c.mv _) L m' l' hf ⟨hR, rfl, hn, hp, .lost sb, hL, h0, hcp, hW.1, hW.2.mv hA.hi (hkr _)⟩ r' lg).mono fun _ _ h => ⟨h.1.mv al, h.2.mv⟩
  | @still f pc z A K R F hf hfit al _ ih =>
    intro F' c L m l hf' H hm hlg
    refine (ih F' c L m l hf' H hm hlg).mono fun _ _ h => ⟨Fin.mv (by obtain ⟨hA, rfl, -, hp, -⟩ := H; exact ⟨al.1, by have := al.2; omega, hA.hi⟩) ?_, h.2.mv⟩
    rw [Ctx.mv_id]; exact h.1
  | @clone f pc z A K R F hf hfit hi hfit3 hu hst hret hOt hO _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz : c.room m 64 := H.room64 hfit3
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    exact (clone_ok hA hz hu hst hlg hret hOt hO (hP.ins _ _ _ _ hf hi).2 hm).trans fun m' l' ⟨r', el, hl', h⟩ =>
      ih _ c L m' l' hf ⟨h, rfl, hn, hp, Side.lost (el.trans hfs.sb), hL, h0, hcp, hW⟩ r' hl'
  | @signals f pc z A K R F hf hfit hi hfit6 hk hO _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hz : c.room m (40 + 8 * 6) := H.roomN hfit6
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    obtain ⟨e1, e2⟩ := hP.sig _ _ _ hf hi
    obtain ⟨-, g, hg, hh⟩ := hP.ins _ _ _ _ hf hi
    exact (sig_ok hA hz hk hO e1 e2 hg hh hm hlg).trans fun m' l' ⟨r', el, hl', h⟩ =>
      ih _ c L m' l' hf ⟨h, rfl, hn, hp, Side.lost (el.trans hfs.sb), hL, h0, hcp, hW⟩ r' hl'
  | @saveCtx f pc z A K R F q sp bp ip hf hfit hi hq hkq hk4 hO hip hbp hsp _ ih =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    obtain ⟨F1, q1, hF1, hq1, hip'⟩ := hP.lab _ _ _ hip
    rw [hf] at hF1; cases hF1
    rw [hi] at hq1; cases hq1
    have hg := hA.geo; have hb := hA.bp
    rw [hn] at hg
    have ebp : bp = m.reg 5 := by rw [hb]; exact u64_eq (by omega)
    have esp : sp = m.reg 4 := u64_eq (by omega)
    exact (save_run (hP.ins _ _ _ _ hf hi) hm hq hA hkq hk4 hO esp ebp hip').keepX.transK fun m' ⟨⟨r', hR⟩, ef⟩ =>
      ih _ c L m' l hf ⟨hR, rfl, hn, hp, ef.trans hfs, hL, h0, hcp, hW⟩ r' hlg
  | @restoreCtx f pc z A K F q hf hfit hi hq hkq hOa hO hE =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hWm := H.winM hw
    have hz := H.room hfit
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    have hl := hlg.length
    rw [← hl] at hE ⊢
    refine (leave_run (hP.ins _ _ _ _ hf hi) hm).keepX.transK fun m1 ⟨⟨hj, r11, e1, hrg⟩, ef⟩ => ?_
    have A1 := hA.window (m' := { m with mem := write64 m.mem schedLock 0 }) (v := 0) hO rfl rfl rfl
    have hlow := hA.low; have hg := hA.geo; have hh := hA.hi; have ht := hA.top
    have dp : (read64 m1.mem (c.fs + 0x10000400)).toNat ≤ 512 := by
      rw [e1]; exact Win.dep (Win.congr hw (by omega) (fun x hx => (writeN_T (M := m.mem) (v := 0) hO hx.1.1).symm) hWm) (by omega)
    unfold Env.room at hz
    obtain ⟨top, r4l, ⟨a1, a2⟩, own, oth⟩ := hE
    have al : c.Al := ⟨a1, by omega, hh⟩
    have st : ∀ x : Nat, c.lo ≤ x → x < c.hi → m1.mem x = m.mem x := fun x h1 h2 => by
      have := writeN_stack (M := m.mem) (v := 0) hO (x := UInt64.ofNat x) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact h1)
        (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact h2)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
      rw [e1]; exact this
    have tw1 : c.Tws (c.bp.toNat + 8) m1.mem := (hA.tws hW.2).of hh (Nat.le_refl _) fun x h1 h2 => st x (by omega) h2
    have far : ∀ j, ∀ x : Nat, x < c.lo ∨ c.hi ≤ x → (m1.landed (c.kern l.length) j).mem x = (c.kern l.length).oput m1.mem x := fun j x hx =>
      mvMem_out (by rw [top]; omega)
    refine .away hj fun j => .done ⟨⟨al, rfl, rfl, fun x hx => ?_, rfl, ⟨L, hL, hcp, ?_, ?_⟩, fun x h1 h3 h2 => ?_,
      c.mv _, .refl _, hn, _, c.HM, hA.mv al (own _ (by omega) (by omega)), fun x h1 h3 h2 => ?_⟩, ⟨⟨?_, hA.left hOa (hA.regs q hq hkq) hrg, fun x hx => ?_, ef.sb.trans hfs.sb, dp, tw1.2⟩, hlg⟩, trivial⟩
    · rw [far _ _ hx.1]
      show ((c.kern l.length).oth _).getD (m1.mem _) = ((c.kern l.length).oth _).getD _
      rw [e1]; congr 1; exact A1.heap x hx.1 hx.2
    · refine Win.congr hw (by omega) (fun x hx => ?_) hWm
      rw [far _ _ hx.1.2.2]
      show _ = ((c.kern l.length).oth _).getD (m1.mem _)
      rw [show (c.kern l.length).oth x.toNat = none from Classical.byContradiction fun hn => oth _ hn x rfl hx, e1]
      exact (writeN_T (M := m.mem) (v := 0) hO hx.1.1).symm
    · unfold LowH; rw [hL, Nat.min_self]
    · show mvMem _ _ (c.kern l.length).top _ _ x = mvMem _ _ _ _ _ x
      rw [top]
      have h1 : c.bp.toNat + 8 ≤ x := h1
      have h2 : x < c.hi := h2
      exact mvMem_eq a1 hh (fun y g1 g2 g3 => (st y (by omega) g3).trans (hA.up y (by omega) g3)) h3 (Nat.zero_le _) h2
    · show mvMem _ _ (c.kern l.length).top _ _ x = mvMem _ _ _ _ _ x
      rw [top]
      have h1 : (m.reg 4).toNat ≤ x := h1
      exact mvMem_eq a1 hh (fun y g1 g2 g3 => st y (by omega) g3) h3 h1 h2
    · rw [r11]; exact hA.regs q hq hkq
    · rw [e1]; exact A1.heap x hx.1 hx.2
  | @restoreOff f pc z A K F q hf hfit hi hq hkq hOa hO =>
    intro F' c L m l hf' H hm hlg
    rw [hf] at hf'; cases hf'
    have hWm := H.winM hw
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    refine (leave_run (hP.ins _ _ _ _ hf hi) hm).keepX.transK fun m1 ⟨⟨hj, r11, e1, hrg⟩, ef⟩ => ?_
    have A1 := hA.window (m' := { m with mem := write64 m.mem schedLock 0 }) (v := 0) hO rfl rfl rfl
    have dp : (read64 m1.mem (c.fs + 0x10000400)).toNat ≤ 512 := by
      rw [e1]; exact Win.dep (Win.congr hw (by omega) (fun x hx => (writeN_T (M := m.mem) (v := 0) hO hx.1.1).symm) hWm) (by omega)
    have tw1 : c.Tws (c.bp.toNat + 8) m1.mem := (hA.tws hW.2).of hA.hi (Nat.le_refl _) fun x h1 h2 => by
      have hg := hA.geo; have hl := hA.low; have hh := hA.hi
      rw [e1, ← ofNat_nat' h2 hh]
      exact writeN_stack (M := m.mem) (v := 0) hO (by rw [ofNat_nat' h2 hh]; omega) (by rw [ofNat_nat' h2 hh]; exact h2)
    exact .away hj fun j => .done ⟨trivial, ⟨⟨by rw [r11]; exact hA.regs q hq hkq, hA.left hOa (hA.regs q hq hkq) hrg,
      fun x hx => by rw [e1]; exact A1.heap x hx.1 hx.2, ef.sb.trans hfs.sb, dp, tw1.2⟩, hlg⟩, trivial⟩
  | @resume f pc z A K R F ρ p q len lo h r M b B KB w hf hfit hr1 hlo hh0 hi hq hip hbp hle hsp _ hd ih1 ih2 =>
    intro F' c L m l hf' H hm hlg
    refine (ih1 F' c L m l hf' H hm hlg).trans fun m1 l1 ⟨F1, o1⟩ => ?_
    rw [hf] at hf'; cases hf'
    exact (resume_ok (c := c.mv ρ) hP hf hi hq hip hbp hle hsp H.env H.slots H.pos H.len H.h0 hlo hh0 (H.win.2.mv H.rep.hi (by have h2 := H.env; subst h2; exact fun w hw => hr1.keeps (.inr fun i => hkr i w hw))) F1.2 hd ih2 o1.1).mono
      fun _ _ h => ⟨h.1.mv F1.1, h.2.mv⟩
  | @exit f pc z A K F hf hfit hi hk =>
    intro F' c L m l hf' H hm hlg
    obtain ⟨hA, rfl, hn, hp, hfs, hL, h0, hcp, hW⟩ := H
    refine (exit_run (hP.ins _ _ _ _ hf hi).2 hm).monoK fun m' ⟨h1, h2, h3, h4⟩ =>
      ⟨⟨h2, by rw [h3, ← hA.regs 0 (by decide) hk]; rfl, fun x hx => by rw [h4]; exact hA.heap x hx.1 hx.2⟩, hlg,
        h1⟩

/-- The same from outside: the machine is at `f`'s first byte, or its call pad's, just called (`Entry`: the return
address at RSP, `z` bytes of stack free below it), the handler stack holding `L`; where it ends is `Post`.
And the kernel was asked what the spec says, in that order, whatever it answered (`E.kern`).  Collections (`E.kern` too) leave
the addresses in the code alone (`hmv`), and what is in the watched words (`hkr`, `tw`). -/
theorem function_returns {code : List UInt8} {base : Nat} {E : Env} {P : Prog} {gc : Bool} {ent obj : Nat → Nat}
    {adr : Nat → Nat → Nat} (hP : Placed P gc code base ent obj adr) (hap : E.Apart) (hw : E.Hw) (hg : gc = true → E.Cfg)
    (hmv : ∀ i f pc, (E.kern i).mv (.ofNat (adr f pc)) = .ofNat (adr f pc)) (hkr : ∀ i w, E.ra w → (E.kern i).mv w = w)
    {f z : Nat} {F : Fn} (hf : P.fn f = some F) {s : S} {up : List (Option UInt64)} {cv : Option UInt64}
    {K : Nat → Bool} {h : Nat} {w : List Ev} {sb : Bases} {R : Ends}
    (hR : Runs E P gc f 0 z ⟨s.clobber, [], fun _ => none, up, cv, h, h, w, fun _ => none, sb⟩ K R)
    {m : X} {L : List Hfr} {l : List KEv} (hr : m.rip = ent f ∨ m.rip = obj f) (hE : Entry E F.n K s up sb m)
    (hcv : ∀ w, cv = some w → m.reg 13 = w) (hz : (m.reg 4).toNat = E.lo + z)
    (hL : L.length = h + 1) (hc : h ≤ 512) (hW : Win E.fs L m.mem) (tw : E.Tws (m.reg 4).toNat m.mem) (hlg : LogOk E.O E.Sk E.fs E.V w l) :
    ReachesK E.kern code base (fun m' l' => LogOk E.O E.Sk E.fs E.V R.log l' ∧ Post code base E L m R m') m l := by
  have h1 := hE.room; have h2 := hE.top; have h3 := hE.big
  have e8 := sub8_toNat (r := m.reg 4) (by omega)
  refine (enter_ok hP hf (runs_ok hP hap hw hg hmv hkr hR) hE hcv hz hr hL hc hW tw hlg).mono fun m' _ ⟨Fh, o⟩ => ⟨o.1, ?_⟩
  have M0' : (entryCtx E F.n m).M0 = write64 m.mem (m.reg 4 - 8) (m.reg 5) := rfl
  refine Fin.post (cc := entryCtx E F.n m) (by show (m.reg 4 - 8).toNat + 8 = _; omega) (by show _ ≤ E.hi; omega) h3 ?_ rfl (fun x hx _ => ?_)
    hL (fun d e => hR.thr_le e) Fh o.2
  · rw [M0']; exact read64_write64 ..
  · rw [M0', wr_byte _ _ (by omega) (by omega)]

end Mvmproof
