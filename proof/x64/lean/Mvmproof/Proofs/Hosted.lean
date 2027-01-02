import Mvmproof.Program

/-!
# The hosted build

What is proved of the hosted runtime's own functions (its coroutines, its collector, its threads) and of its layout is
for that build only: `Hosted` says it is the one.
-/
namespace Mvmproof
variable [Gca] [Hosted]

theorem bare_no {p : Prop} (h : bareM = true) : p := absurd (h.symm.trans Hosted.no) (by decide)
theorem pollW_hosted : pollW = stopFlag := by unfold pollW; rw [Hosted.no]; rfl
theorem hFr_h : hFr = 0x10001000 := (hFr_hosted Hosted.no).1
theorem hXt_h : hXt = 0 := (hFr_hosted Hosted.no).2

theorem hByte_h {o : Nat} : hByte o ↔ (0x10000180 ≤ o ∧ o < 0x100001A0) ∨ (0x10000400 ≤ o ∧ o < 0x10000408) ∨
    (0x10000C10 ≤ o ∧ o < 0x10000C30) ∨ (0x10001000 ≤ o ∧ o < 0x10005000) := by
  unfold hByte; rw [hFr_h, hXt_h]; omega
theorem hRbx_h {o : Nat} : hRbx o ↔ (0x10000198 ≤ o ∧ o < 0x100001A0) ∨ (0x10001000 ≤ o ∧ o < 0x10005000 ∧ 24 ≤ (o - 0x10001000) % 32) := by
  unfold hRbx; rw [hFr_h]

variable {E : Env} {P : Prog} {gc : Bool} {f pc z : Nat} {A : Act} {K : Nat → Bool} {R : Ends} {F : Fn}

/-! The three steps whose premises ask which build it is. -/

theorem Runs.opH {o : Op} {s' : S} (h1 : P.fn f = some F) (h2 : Fits F.n A.stack.length z) (h3 : F.body[pc]? = some (.op o))
    (h4 : o.isBr = false) (h5 : Can gc E K A.s o)
    (h6 : gc = true → ∀ t v, o.asks = some (t, v) → Guarded E A.s.mem A.sb.fs
      (Fits F.n (A.stack.length + 1) z ∧ guardLets A.s.mem A.sb.fs (A.s.reg t) (A.s.reg v) = true)) (h7 : step A.s o = .next s')
    (h8 : Runs E P gc f (pc + 1) z { A with s := outS o s' } (kAfter o K) R) : Runs E P gc f pc z A K R :=
  .op h1 h2 h3 h4 h5 (fun g _ => h6 g) h7 h8

theorem Runs.tlsH {o : TOp} (h1 : P.fn f = some F) (h2 : Fits F.n A.stack.length z) (h3 : F.body[pc]? = some (.tls o))
    (h4 : o.ok) (h5 : ∀ v ∈ o.uses, K v = false)
    (h6 : ∀ i : Nat, i < (o.span A.sb.fs A.sb.gs A.s).2 → E.O ((o.span A.sb.fs A.sb.gs A.s).1 + i.toUInt64))
    (h7 : Runs E P gc f (pc + 1) z { A with s := stepT A.sb.fs A.sb.gs A.s o } (kT o K) R) : Runs E P gc f pc z A K R :=
  .tls h1 h2 h3 h4 h5 bare_no h6 h7

theorem Runs.yieldH (h1 : P.fn f = some F) (h2 : Fits F.n A.stack.length z) (h3 : F.body[pc]? = some .yield)
    (h4 : read64 A.s.mem stopFlag = 0) (h5 : ∀ i : Nat, i < 8 → E.O (stopFlag + i.toUInt64))
    (h6 : Runs E P gc f (pc + 1) z { A with s := A.s.clobber } K R) : Runs E P gc f pc z A K R :=
  .yield h1 h2 h3 (by rw [pollW_hosted]; exact h4) (by rw [pollW_hosted]; exact h5) h6

end Mvmproof
