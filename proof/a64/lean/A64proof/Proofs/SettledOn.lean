import A64proof.Proofs.SettledStop

/-!
# In a run whose collections may be for all, it need be shown once

As the last part of `ReadyOn.lean`, for the first thread's space with other threads stopped.

* `AliveS`: `ReadyS` for some space, the allocation limit where a collection puts it, and nothing in an arena that the collection empties.  `AliveS.pre`: then it is as a collection asks, with room for all there is,
  whatever the machine is like: nothing is asked of what is in its registers and on its stack.
* `AliveS.opM` and the others: the program's own steps keep it so.
* `either_after`: a collection of either kind leaves its heap so, or as `Alive` says for a space that is the caller's alone.  So of a run that starts with `ReadyS`, room (`FitS`) is asked for at the first collection only.
* `st_alv`: if the heap is so at the start, it is after every collection of the run; `stopped_alv`: it is after any that the run comes to.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- **All is ready for a collection for all, with room for whatever there is**, for some space that `HS` allows; and the allocation limit is where a collection puts it. -/
def AliveS (E : Env) (HS : Geo → UInt64 → Prop) (M : Nat → UInt8) (va vl tp : UInt64) : Prop :=
  ∃ G PL AL, HS G tp ∧ ReadyS E G PL AL M va tp ∧ (vl.toNat + rsv (G.hi - G.lo) ≤ G.hi ∧ vl ≠ 0) ∧ (∀ x, G.live x) ∧ G.la = G.lb
/-- The heap is as a collection of one kind or the other wants it. -/
def Alv (E : Env) (H HS : Geo → UInt64 → Prop) (M : Nat → UInt8) (va vl tp : UInt64) : Prop := Alive E H M va vl tp ∨ AliveS E HS M va vl tp

section
variable {E : Env} {H HS : Geo → UInt64 → Prop} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {M M' : Nat → UInt8} {va vl tp a : UInt64} {code : List UInt32} {base k : Nat} {m m' m0 : A64proof.A} {l0 : List KEv} {ρ : UInt64 → UInt64}

/-- **It is what a collection asks**, whatever the machine is that comes to it. -/
theorem AliveS.pre (h : AliveS E HS M va vl tp) (A : AtGc E base a M va tp m) : PreS E HS code base a M va tp m :=
  let ⟨_, _, _, hg, r, _, lv, la⟩ := h; r.pre hg lv (r.fits la) A
/-- What keeps `ReadyS`, whatever the space and the others' objects, keeps it. -/
theorem AliveS.map {va' : UInt64} (h : AliveS E HS M va vl tp) (f : ∀ G PL AL, HS G tp → vl.toNat + rsv (G.hi - G.lo) ≤ G.hi → ReadyS E G PL AL M va tp → ReadyS E G PL AL M' va' tp) : AliveS E HS M' va' vl tp :=
  let ⟨G, PL, AL, hg, r, l, c⟩ := h; ⟨G, PL, AL, hg, f G PL AL hg l.1 r, l, c⟩
theorem AliveS.vl0 (h : AliveS E HS M va vl tp) : vl ≠ 0 := let ⟨_, _, _, _, _, l, _⟩ := h; l.2

/-- **An allocation in a run**: its rule is `Runs.opM`. -/
theorem AliveS.opM {o : Op} {s s' : S} (h : AliveS E HS s.mem (s.reg 17) vl tp) (hin : InAlloc o = true) (hok : o.ok) (hst : step s o = .next s')
    (hr : ∀ G, HS G tp → (s.reg 17).toNat + sizeA s o ≤ vl.toNat + rsv (G.hi - G.lo)) (hf : ∀ G, HS G tp → NoF G s o) : AliveS E HS (outM E.g o s s').mem ((outM E.g o s s').reg 17) vl tp :=
  h.map fun G _ _ g l r => r.opM hin hok hst ⟨Nat.le_trans (hr G g) l⟩ (hf G g)
theorem AliveS.bM {o : BOp} {B B' : Act} (h : AliveS E HS B.s.mem (B.s.reg 17) vl tp) (hs : ∀ d v, o ≠ .sap d v) (hst : stepBM E.g B o = some B')
    (hr : ∀ G, HS G tp → (B.s.reg 17).toNat + o.size ≤ vl.toNat + rsv (G.hi - G.lo)) : AliveS E HS B'.s.mem (B'.s.reg 17) vl tp :=
  h.map fun G _ _ g l r => r.bM hs hst ⟨Nat.le_trans (hr G g) l⟩
theorem AliveS.mach (h : AliveS E HS M va vl tp) (hm : ∀ x : UInt64, E.O x → M' x.toNat = M x.toNat) : AliveS E HS M' va vl tp := h.map fun _ _ _ _ _ r => r.mach hm

/-- **After a collection for all**, whatever was asked of that one: there need not have been room for all, only for what counted; and there may have been objects in the arena. -/
theorem AliveS.swept {t : UInt64} {q : Nat → Nat} {p : Nat} (hH : HS G.em tp) (h : AtGc E base a M va tp m) (r : ReadyS E G PL AL M va tp)
    (S : SweptS (rcxS E G PL AL m M code base a t) (acW M tp) m m' ρ q p) : AliveS E HS m'.mem (m'.reg 24) (m'.reg 25) tp := by
  refine ⟨G.em, PL, _, hH, r.swept h S, ?_, fun _ => trivial, rfl⟩
  have e : (m'.reg 25).toNat = G.te - rsv (G.hi - G.lo) := S.x25
  have := r.sz; have := r.ok.ne
  refine ⟨?_, fun q => ?_⟩
  rotate_left
  · rw [q] at e; have z : (0 : UInt64).toNat = 0 := rfl; have := r.pos; unfold rsv at e; omega
  show _ + rsv (G.te - G.ts) ≤ G.te
  rw [e, show G.te - G.ts = G.hi - G.lo by omega]; unfold rsv; omega

/-! ## Either kind -/

/-- After two collections the space is the first again, and the arena is empty. -/
theorem Geo.em_em (G : Geo) : G.em.em.em = G.em := rfl

/-- The spaces that are allowed: with one the other, which the collection takes the heap to; and the thread's window stays. -/
structure Both (H HS : Geo → UInt64 → Prop) (tp0 : UInt64) : Prop where
  own : ∀ G tp, H G tp → tp = tp0 ∧ H G.sw tp
  all : ∀ G tp, HS G tp → tp = tp0 ∧ HS G.em tp

theorem Alv.pre (h : Alv E H HS M va vl tp) (A : AtGc E base a M va tp m) : (either E H HS code base a).pr M va tp m := h.imp Alive.pre fun h => h.pre A
theorem Alv.vl0 (h : Alv E H HS M va vl tp) : vl ≠ 0 := h.elim Alive.vl0 AliveS.vl0
theorem Alv.mach (h : Alv E H HS M va vl tp) (hm : ∀ x : UInt64, E.O x → M' x.toNat = M x.toNat) : Alv E H HS M' va vl tp := h.imp (·.mach hm) (·.mach hm)
theorem Alv.opM {o : Op} {s s' : S} (h : Alv E H HS s.mem (s.reg 17) vl tp) (hin : InAlloc o = true) (hok : o.ok) (hst : step s o = .next s')
    (hr : ∀ G, H G tp ∨ HS G tp → (s.reg 17).toNat + sizeA s o ≤ vl.toNat + rsv (G.hi - G.lo)) (hf : ∀ G, H G tp ∨ HS G tp → NoF G s o) : Alv E H HS (outM E.g o s s').mem ((outM E.g o s s').reg 17) vl tp :=
  h.imp (·.opM hin hok hst (fun G g => hr G (.inl g)) fun G g => hf G (.inl g)) (·.opM hin hok hst (fun G g => hr G (.inr g)) fun G g => hf G (.inr g))
theorem Alv.bM {o : BOp} {B B' : Act} (h : Alv E H HS B.s.mem (B.s.reg 17) vl tp) (hs : ∀ d v, o ≠ .sap d v) (hst : stepBM E.g B o = some B')
    (hr : ∀ G, H G tp ∨ HS G tp → (B.s.reg 17).toNat + o.size ≤ vl.toNat + rsv (G.hi - G.lo)) : Alv E H HS B'.s.mem (B'.s.reg 17) vl tp :=
  h.imp (·.bM hs hst fun G g => hr G (.inl g)) (·.bM hs hst fun G g => hr G (.inr g))

/-- **After a collection of either kind** the heap is as the next one wants it. -/
theorem either_after {tp0 : UInt64} (hH : Both H HS tp0) (A : AtGc E base a M va tp m) (S : (either E H HS code base a).sp M va tp m m' ρ) : Alv E H HS m'.mem (m'.reg 24) (m'.reg 25) tp :=
  S.elim (fun ⟨_, _, _, _, g, r, S⟩ => .inl (.swept (hH.own _ _ g).2 A r S)) fun ⟨_, _, _, _, _, _, g, r, S⟩ => .inr (.swept (hH.all _ _ g).2 A r S)

local notation "𝐄" => E.stX (either E H HS code base a) code base k a m0 l0

/-- **It need be shown once.**  If the heap is so where the run starts, then it is after every collection, for this thread or for all, whatever the program does between them. -/
theorem st_alv (hH : Both H HS m0.tp) (h0 : Alv E H HS m0.mem (m0.reg 24) (m0.reg 25) m0.tp) (n : Nat) : Alv E H HS ((𝐄).gc n).mem ((𝐄).gc n).va ((𝐄).gc n).vl m0.tp := by
  show Alv E H HS (gcOf _ _ _ _ _ _ _ _ n).mem (gcOf _ _ _ _ _ _ _ _ n).va (gcOf _ _ _ _ _ _ _ _ n).vl _
  unfold gcOf; split
  · rename_i h
    obtain ⟨_, M, va, tp, ρ, N1, N2, -, h2, -, h5, -, h7⟩ := Classical.choose_spec (Classical.choose_spec h).choose_spec.2.2.2.2
    obtain rfl : tp = m0.tp := h5.elim (fun ⟨_, _, _, _, g, _⟩ => (hH.own _ _ g).1) fun ⟨_, _, _, _, _, _, g, _⟩ => (hH.all _ _ g).1
    rw [h7]; exact either_after hH h2 h5
  · exact h0
/-- What `Runs.gcOn` asks, in such a run. -/
theorem alv_pre {n : Nat} (h : Alv E H HS M va vl tp) : ((𝐄).gc n).pre M va tp := pre_any fun _ A => h.pre A

variable {P : Prog} {ent obj : Nat → Nat} {adr : Nat → Nat → Nat} {cch : Nat → Nat → Cache} {f z hd : Nat} {F : Fn} {s t : S} {up : List (Option UInt64)} {ce : Option UInt64} {L : List Hfr} {w w' : List Ev}
  {K Kt : Nat → Bool} {gs : List Nat}

/-- **The first collection is enough**: where a run comes to a GC check that finds no room, and all is as that one collection asks, with room for what counts, the heap that it leaves is ready for all that come after. -/
theorem stopped_alv {W : Bool → UInt64 → Prop} {tp0 : UInt64} (hH : Both H HS tp0) (hc : Settled E code base k a) (hc' : CollAtS code base a) (hP : Placed P (blank code k) base ent obj adr cch) (hf : P.fn f = some F)
    (h : Runs 𝐄 P f 0 z (start s up ce hd hd w) K (.coll t Kt w' gs W)) (h17 : Kt 17 = false) (h18 : Kt 18 = false) (hv0 : t.reg 18 ≠ 0) (q : (𝐄.gc w'.length).pre t.mem (t.reg 17) (tpOf E w'))
    (hp : P.pad f = none ∧ m0.pc.toNat = base + 4 * ent f ∨ m0.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m0) (hz : m0.sp.toNat = E.lo + z) (htp : m0.tp = tpOf E w) (hW : Win E.fs L m0.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l0)
    (h28 : m0.reg 28 = a) (h8 : m0.sp.toNat % 8 = 0) : Alv E H HS (𝐄.gc w'.length).mem (𝐄.gc w'.length).va (𝐄.gc w'.length).vl (tpOf E w') := by
  obtain ⟨m1, m2, M1, va1, tp1, ρ, N1, N2, T, y1, y2, y5⟩ := gcX hc (either_does hc hc') hP hf h h17 h18 hv0 q hp hE hz htp hW hL hlog h28 h8
  obtain rfl : tp1 = tpOf E w' := y1.tp.symm.trans T.tp
  rw [y5]; exact either_after hH y1 y2
end
end A64proof.Gcr
