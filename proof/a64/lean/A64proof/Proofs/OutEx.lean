import A64proof.Proofs.WayEx
import A64proof.Proofs.WayOut

/-!
# What the way out asks can be had

The threads of `WayEx.lean`, when the first one has given the flag back: the second one is in its safe region, the first one is at word 3427.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoAm
open DemoSt (s1 readyS1)
attribute [local instance] Gcr.anyLoc

def F3 : Sf := { F with K0 := mc.reg }
def m3 : A := { mc with pc := UInt64.ofNat (C.A + 4 * 3427), sp := 0x4007FED0 }
def w3 : Ws := ⟨s1.mem, fun i => if i = 0 then m3 else mc, fun _ => 0, fun _ => []⟩
def g3 : Gh := ⟨0, mc.reg 24, mc.reg 25⟩
def R3 : Nat → Rl := upt R0 0 (.sf F3 g3)
theorem o3 : @Rcx.O3 ⟨L.wD 0, L.wE 0⟩ C := @Rcx.O3.mk ⟨L.wD 0, L.wE 0⟩ C i1.loc (coll.all C rfl rfl rfl).2.2.1.f i1.od
  (fun _ hj => off_of inD0 (by decide +kernel) hj) (fun _ hj => off_of inE (by decide +kernel) hj)
/-- The frame is none of the words that the piece writes. -/
theorem fr3 : ∀ n, n < 28 → ∀ k, k < 26 → Ap (C.ea n) (F3.w k) := by unfold Ap; decide +kernel
theorem fof : F3.Of L 0 := ⟨rfl, rfl, rfl, rfl, by decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem fok : F3.Ok := by
  obtain ⟨a, b⟩ := Sf.lies_of (C := F3) (by decide) (by decide +kernel) (by decide +kernel)
  exact ⟨a, b, by decide, by decide +kernel, by unfold Ap; decide +kernel, by decide, by decide⟩
theorem fat : F3.Out .run g3 (w3.m 0) := by
  refine ⟨347, by decide, rfl, fun i => (w3.m 0).rs i, ⟨?_, fun _ _ => rfl, rfl, rfl⟩, rfl, ?_, ⟨rfl, rfl⟩, ?_⟩
  · decide +kernel
  · unfold Sf.Kr; decide +kernel
  · show read64 s1.mem (F3.w 14) = 0 ∧ (w3.m 0).rs 31 = F3.sp ∧ _
    refine ⟨by decide +kernel, by decide +kernel, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
theorem all3 : All L 0 s0 w3 R3 where
  flag := all0.flag
  cnt _ := wd0.2.2.1
  cntB := all0.cntB
  snapB := all0.snapB
  is i hi := by
    by_cases e : i = 0
    · subst e
      rw [at0.1]
      refine ⟨by decide, fok, fof, ⟨347, rfl, ?_, .inl rfl, ?_⟩, by rintro (e | e) <;> cases e⟩
      · obtain ⟨c, hc, -, h⟩ := fat
        cases List.mem_singleton.mp hc
        exact ⟨0, _, .refl _, fun g => h.lay fok g⟩
      · decide +kernel
    · have := all0.is i hi
      show (R3 i).Is L i _ _ _
      rw [show R3 i = R0 i from ite_eq_right e]
      exact this
  note i hi g h := by
    by_cases e : i = 0
    · subst e; rw [show R3 0 = .sf F3 g3 from rfl] at h; cases h; decide +kernel
    · rw [show R3 i = R0 i from ite_eq_right e] at h; exact all0.note i hi g h

/-- **What the end of the collection asks can be had**: from wherever the first thread is at the end of the block that `amid` begins, it gives the flag back, and memory is as `SweptS` says. -/
theorem given {κ : Nat → Ans} {l : List KEv} {b : Nat} {s' : Stw.S} {w' : Ws} {R' : Nat → Rl} (A : Amid L 0 κ D U (@Rcx.AtEnd ⟨D, U⟩ (C.am D) ac l) b 0 s' w' R') (hp : (s'.th 0).pc = .front)
    (d : Done D (@Rcx.AtEnd ⟨D, U⟩ (C.am D) ac l) (w'.m 0, w'.lg 0)) (hs : s'.count = s.count + 1) :
    ∃ m' m5, C.Back ac mc m' m5 ∧ (∀ y, ¬ D y → w'.mem y = m'.mem y) ∧ (w'.m 0).reg = m'.reg ∧ ∃ n, All L 0 s' w' (upt R' 0 (.sf { F with K0 := m'.reg } ⟨n, m'.reg 24, m'.reg 25⟩)) := by
  have ha : acW s1.mem 0 = ac := DemoSt.ac_eq
  have h := Amid.back (κ := κ) (L := L) (i := 0) (c0 := 0) (T := T) (F := F) (s := s') (w := w') (R := R') (b := b) (l := l) (n := s.count) D U ok coll call readyS1 (t := 0) fits oe (by rw [ha]; exact oF)
    (by rw [ha]; exact A) hp (by rw [ha]; exact d) jn ⟨fok.lies, fok.svc, fok.me, fok.ln, fok.ap, fok.rb0, fok.da0⟩ ⟨fof.code, fof.base, fof.me, fof.da, fof.tp, fof.rb, fof.cb, fof.lo, fof.hi⟩ (by decide +kernel) hs
  rw [ha] at h; exact h

/-- **And the way from there**: the first thread, its frame there, is in the last piece of its own. -/
theorem home {κ : Nat → Ans} : Solo L 0 (L.wD 0) (L.wE 0) (Und (L.wD 0) (L.wE 0) κ L.code L.base (C.X3 s1.mem mc.reg []) (C.Y3 s1.mem mc.reg []) (C.Q3 s1.mem mc.reg [])) 0 s0 w3 (upt R3 0 (.prog g3)) :=
  (All.home (F := F) (K0 := mc.reg) all3 (by decide) rfl (by rw [at0.1]; exact fat) jn aps_least rfl rfl o3 ⟨rfl, rfl⟩).1
end DemoAm
end A64proof
