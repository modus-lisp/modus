import A64proof.Proofs.GenLeast
import A64proof.Proofs.Instance12

/-!
# Products with -2^62, with nothing assumed

`DemoL`: function 0 multiplies V0 by V1 and returns; behind it is a program with the instructions of both tables.  `least_run`: -2^62 times 5; `least_run'`: 2^40 times -2^62;
`one_run`: -2^62 times -1, that is 2^62; `sq_run`: -2^62 times itself, 2^124, three limbs.
-/
namespace A64proof
open Mvmproof
namespace DemoL
open Demo (fs)
open DemoG (env B0)
open DemoM (F0 room)
open Sym

def slots : Tbl → Nat → Option Nat
  | [], _ => none
  | (g, n, _) :: T, f => if g = f then some n else slots T f
theorem slots_at {T : Tbl} {f pc n : Nat} {i : Ins} (h : T.at f pc = some (n, i)) : slots T f = some n := by
  induction T with
  | nil => cases h
  | cons t T ih =>
    obtain ⟨g, m, l⟩ := t
    simp only [Tbl.at] at h; simp only [slots]
    split at h
    · rename_i e
      obtain ⟨j, _, e'⟩ := Option.map_eq_some_iff.mp h
      cases e'; exact if_pos (Nat.eq_of_beq_eq_true e)
    · rename_i e; rw [if_neg (Nat.ne_of_beq_eq_false e)]; exact ih h

/-- What the two tables say of `f` at `pc`. -/
def ask (f pc : Nat) : Option (Nat × Ins) := match mulT.at f pc with | some x => some x | none => leastT.at f pc
def mk (f n : Nat) : Fn := ⟨n, (List.range 4000).map fun pc => match ask f pc with | some x => x.2 | none => .ret⟩
def both (f : Nat) : Option Fn := match slots mulT f with
  | some n => some (mk f n)
  | none => (slots leastT f).map (mk f)

/-- The tables do not contradict each other. -/
def agree : Bool := leastT.all fun (f, n, l) => (match slots mulT f with | some m => m == n | none => true) &&
  l.all fun (_, p) => p.all fun (pc, i) => match mulT.at f pc with | some (_, j) => insEq j i | none => true
theorem agree_ok : (!!agree) = true := by decide +kernel
theorem below (T : Tbl) (hb : (T.all fun t => t.2.2.all fun p => p.2.all fun i => Nat.blt i.1 4000) = true) {f pc n : Nat} {i : Ins} (h : T.at f pc = some (n, i)) : pc < 4000 := by
  obtain ⟨l, h1, p, h2, h3⟩ := at_mem h
  exact Nat.blt_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hb _ h1) _ h2) _ h3)
theorem body {f n pc : Nat} {x : Nat × Ins} (h : ask f pc = some x) (hp : pc < 4000) : (mk f n).body[pc]? = some x.2 := by simp [mk, hp, h]

def P : Prog where
  fn f := if f = 0 then some F0 else both f
  ptr _ := none
  gen k := match k with | .mul => some 2974 | .sub => some 2976 | _ => none

theorem no0 (T : Tbl) (hT : ((T.map (·.1)).contains 0) = false) {f pc n : Nat} {i : Ins} (h : T.at f pc = some (n, i)) : f ≠ 0 := by
  rintro rfl; obtain ⟨l, h4, _⟩ := at_mem h
  have : (T.map (·.1)).contains 0 = true := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := (·.1)) h4)
  rw [hT] at this; cases this

theorem has : Has P mulT := fun f pc n i h => by
  have f0 := no0 mulT (by decide +kernel) h
  have hs := slots_at h
  refine ⟨mk f n, ?_, rfl, rfl, body (x := (n, i)) (by unfold ask; rw [h]) (below mulT (by decide +kernel) h)⟩
  show (if f = 0 then _ else _) = _
  rw [if_neg f0]; unfold both; rw [hs]

theorem has' : Has P leastT := fun f pc n i h => by
  have f0 := no0 leastT (by decide +kernel) h
  have hs := slots_at h
  obtain ⟨l, h1, p, h2, h3⟩ := at_mem h
  have ag := agree_ok; rw [Bool.not_not] at ag
  have ag := List.all_eq_true.mp ag _ h1
  simp only [Bool.and_eq_true] at ag
  have a2 := List.all_eq_true.mp (List.all_eq_true.mp ag.2 _ h2) _ h3
  have a1 := ag.1
  have hp := below leastT (by decide +kernel) h
  have hb : ∃ x, ask f pc = some x ∧ x.2 = i := by
    unfold ask
    cases e : mulT.at f pc with
    | none => exact ⟨_, h, rfl⟩
    | some x => rw [e] at a2; exact ⟨x, rfl, insEq_sound a2⟩
  obtain ⟨x, hx, rfl⟩ := hb
  refine ⟨mk f n, ?_, rfl, rfl, body hx hp⟩
  show (if f = 0 then _ else _) = _
  rw [if_neg f0]; unfold both
  cases e : slots mulT f with
  | none => simp only [hs]; rfl
  | some m => rw [e] at a1; simp only at a1; rw [eq_of_beq a1]

theorem mul_run {a b : UInt64} {w : Int} (ha : isFix a) (hb : isFix b) (hv : mulOv (sarW a 1) b = true) (e : untag a * untag b = w) :
    ∃ t Kt, Runs env P 0 0 4096 (B0 a b) (fun _ => false) (.ret t Kt []) ∧ Kt 16 = false ∧ IsBigN t.mem (t.reg 16) w := by
  obtain ⟨B', K', h, k, _, _, _, _, big, _, _, _, _, hs, _, h1, h2, hw, _⟩ :=
    mul_slow_any (V := env) (P := P) (B := B0 a b) (K := fun _ => false) (f := 0) (pc := 0) (z := 4096) (Fn := F0) (d := 16) (a := 0) (b := 1) (off := 0) has has' rfl rfl rfl rfl (by decide) rfl
      (by decide) rfl rfl rfl rfl rfl (room _ _ (by unfold prodN leastN mulN; (repeat' split) <;> decide)) (by show 112 + 80 + 16 * 2 + leastZ ≤ 4096; decide)
      (fun _ _ => .inl (by decide +kernel)) ha hb hv
  refine ⟨B'.s, K', h _ ?_, k, e ▸ big⟩
  have : (End.ret B'.s K' []) = .ret B'.s K' B'.w := by rw [hw]; rfl
  rw [this]
  exact .ret (F := F0) rfl (by rw [hs]; show 112 + (80 + 8 * 0) + 16 * 0 + 16 ≤ 4096; decide) rfl (by rw [h1, h2]; rfl)

/-- **-2^62 times 5.** -/
theorem least_run : ∃ t Kt, Runs env P 0 0 4096 (B0 0x8000000000000000 10) (fun _ => false) (.ret t Kt []) ∧ Kt 16 = false ∧ IsBigN t.mem (t.reg 16) (-5 * 2 ^ 62) :=
  mul_run (by decide) (by decide) (by decide +kernel) (by decide +kernel)
/-- **2^40 times -2^62.** -/
theorem least_run' : ∃ t Kt, Runs env P 0 0 4096 (B0 0x20000000000 0x8000000000000000) (fun _ => false) (.ret t Kt []) ∧ Kt 16 = false ∧ IsBigN t.mem (t.reg 16) (-2 ^ 102) :=
  mul_run (by decide) (by decide) (by decide +kernel) (by decide +kernel)
/-- **-2^62 times -1 is 2^62.** -/
theorem one_run : ∃ t Kt, Runs env P 0 0 4096 (B0 0x8000000000000000 0xFFFFFFFFFFFFFFFE) (fun _ => false) (.ret t Kt []) ∧ Kt 16 = false ∧ IsBigN t.mem (t.reg 16) (2 ^ 62) :=
  mul_run (by decide) (by decide) (by decide +kernel) (by decide +kernel)
/-- **-2^62 times itself is 2^124.** -/
theorem sq_run : ∃ t Kt, Runs env P 0 0 4096 (B0 0x8000000000000000 0x8000000000000000) (fun _ => false) (.ret t Kt []) ∧ Kt 16 = false ∧ IsBigN t.mem (t.reg 16) (2 ^ 124) :=
  mul_run (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end DemoL
end A64proof
