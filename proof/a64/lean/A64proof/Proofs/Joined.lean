import A64proof.Proofs.Kept
import A64proof.Proofs.Call

/-!
# A run that comes to the collector, and the collection

`function_collects` takes the machine from a function's entry to the collector's first word, when a GC check, of the function's own or of one it called, finds no room.  `coll_call` takes it from there
to the return.  `function_collected` is both: the program's memory says that the heap is as a collection asks (`Kept`), and after it the heap is so again.

This is a run that is not followed further (`Runs.gc`).  One that goes on after its collections is a run of `Runs.gcOn`; `Settled.lean` is about those.
-/
namespace A64proof.Gcr
open Mvmproof A64proof

/-- What `coll_call` asks, but for the heap's being well formed: at the machine `m`, `t` being the time. -/
structure Rcx.At (C : Rcx) (code : List UInt32) (base : Nat) (G : Geo) (m : A64proof.A) (t : UInt64) : Prop where
  code : C.code = code
  base : C.base = base
  g : C.G = G
  ent : Ent C m t
  all : C.All
  ar : C.G.At C.M0
  fi : C.Fin
  pg : C.Pg
  entC : C.EntC
  cod : C.Code
  finC : C.FinC
  a4 : 4 ≤ C.A
  tr : fetch C.code C.base (C.A - 4) = some trampW
  pc : m.pc = UInt64.ofNat (C.A - 4)

variable {E : Env} {P : Prog} {code : List UInt32} {base : Nat} {ent obj : Nat → Nat} {adr : Nat → Nat → Nat} {cch : Nat → Nat → Cache}

/-- **From a function's entry through the collection its GC check calls.**  `hk`: the heap as the program's memory has it.  `hC`: what the collector asks of the machine at its call; it may be shown from
the program's registers and memory (`AtColl`) and from the heap's being well formed there. -/
theorem function_collected (hP : Placed P code base ent obj adr cch) {f z : Nat} {F : Fn} (hf : P.fn f = some F) {s t : S}
    {up : List (Option UInt64)} {ce : Option UInt64} {hd : Nat} {L : List Hfr} {w w' : List Ev} {l : List KEv} {K Kt : Nat → Bool} {gs : List Nat} {W : Bool → UInt64 → Prop}
    (h : Runs E P f 0 z (start s up ce hd hd w) K (.coll t Kt w' gs W)) {m : A64proof.A}
    (hp : P.pad f = none ∧ m.pc.toNat = base + 4 * ent f ∨ m.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m) (hz : m.sp.toNat = E.lo + z) (htp : m.tp = tpOf E w) (hW : Win E.fs L m.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l)
    {G : Geo} (hG : G.Ok) (hM : G.Mine E) (h17 : Kt 17 = false) (hk : Kept G t.mem (t.reg 17).toNat)
    (hC : ∀ m1 l1, AtColl E m t Kt w' gs W m1 → LogOkA E.O w' l1 → Kept G m1.mem (m1.reg 24).toNat → ∃ C : Rcx, C.At code base G m1 (E.kern l1.length).ret)
    (hc : E.Gcs code base m l := by exact .none rfl) :
    GoesK E.kern code base m l (fun m2 _ => ∃ (C : Rcx) (m1 : A64proof.A) (ρ : UInt64 → UInt64) (q : Nat → Nat) (p : Nat), C.G = G ∧ AtColl E m t Kt w' gs W m1 ∧ Swept C m1 m2 ρ q p ∧
      (G.la = G.lb → Kept G.sw m2.mem (m2.reg 24).toNat)) := by
  refine (function_collects hP hf h hp hE hz htp hW hL hlog hc).bind fun m1 l1 ⟨T, o⟩ => ?_
  have k1 : Kept G m1.mem (m1.reg 24).toNat := by rw [T.regs 17 24 rfl h17]; exact hk.mach hG hM T.heap
  obtain ⟨C, c⟩ := hC m1 l1 T o k1
  have r := coll_call (l := l1) c.ent c.all c.ar c.fi c.pg c.entC c.cod c.finC c.a4 c.tr c.pc
  rw [c.code, c.base] at r
  refine r.mono fun m2 _ ⟨_, ρ, q, p, v⟩ => ⟨C, m1, ρ, q, p, c.g, T, v, fun e => ?_⟩
  have g := c.g; subst g
  exact v.kept e
end A64proof.Gcr
