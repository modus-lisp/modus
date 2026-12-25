import A64proof.Proofs.GenSlow

/-!
# A sum that overflows, with nothing assumed

`DemoG`: function 0 adds V1 to V0 and returns.  With the greatest fixnum and 1 there it returns the bignum 2^62: `sum_run`.  Behind the overflow is a program made of the
table's instructions; whether the image's program has them is `imgcheck`'s question.
-/
namespace A64proof
open Mvmproof
namespace DemoG
open Demo (fs env_ok cfg_lt win_lt)
open Sym

/-- The functions of a table, `:ret` where it says nothing. -/
def tblFn : Tbl → Nat → Option Fn
  | [], _ => none
  | (g, n, l) :: T, f => if g = f then some ⟨n, (List.range 1000).map fun pc => (Sym.ins l pc).getD .ret⟩ else tblFn T f

theorem tblFn_ok {T : Tbl} (hb : ∀ t ∈ T, ∀ p ∈ t.2.2, p.1 < 1000) {f pc n : Nat} {i : Ins} (h : T.at f pc = some (n, i)) :
    ∃ Fn, tblFn T f = some Fn ∧ Fn.n = n ∧ Fn.body[pc]? = some i := by
  induction T with
  | nil => cases h
  | cons t T ih =>
    obtain ⟨g, m, l⟩ := t
    simp only [Tbl.at] at h; simp only [tblFn]
    split at h
    · rename_i e
      obtain ⟨j, hj, e'⟩ := Option.map_eq_some_iff.mp h
      cases e'
      rw [if_pos e]
      refine ⟨_, rfl, rfl, ?_⟩
      have : pc < 1000 := hb _ (List.mem_cons_self ..) _ (ins_mem hj)
      simp [this, hj]
    · rename_i e; rw [if_neg e]; exact ih (fun t ht => hb t (List.mem_cons_of_mem _ ht)) h

def F0 : Fn := ⟨0, [.x (.chk false 16 0 1 0), .ret]⟩
def P : Prog where
  fn f := if f = 0 then some F0 else tblFn addT f
  ptr _ := none
  gen k := match k with | .add => some 2972 | _ => none

theorem has : Has P addT := fun f pc n i h => by
  obtain ⟨Fn, h1, h2, h3⟩ := tblFn_ok (by decide +kernel) h
  have : f ≠ 0 := by
    rintro rfl; obtain ⟨l, h4, _⟩ := at_mem h
    exact absurd (show 0 ∈ addT.map (·.1) from List.mem_map_of_mem (f := (·.1)) h4) (by decide +kernel)
  exact ⟨Fn, by show (if f = 0 then _ else _) = _; rw [if_neg this]; exact h1, h2, rfl, h3⟩

/-- `Demo`'s process, with a heap. -/
def env : Env := { Demo.env with H := fun x => x.toNat % 16 = 0 }
theorem ok : env.Ok := ⟨env_ok.1, env_ok.2, env_ok.3, env_ok.4, env_ok.5, env_ok.6, fun cfg hc h => by
  rcases hc with rfl | rfl
  · exact absurd (show cw env.g 0xE18 = 0 by decide +kernel) h
  · exact absurd (show cw env.g 0xE40 = 0 by decide +kernel) h⟩

/-- 2^62 - 1 and 1; a megabyte of heap at `0x50000000`. -/
def s0 : S := ⟨fun r => if r = 0 then 0x7FFFFFFFFFFFFFFE else if r = 1 then 2 else if r = 17 then 0x50000000 else if r = 18 then 0x50100000 else if r = 19 then 0x60000001 else 0, none, none, fun _ => 0⟩
def B0 : Act := ⟨s0, [], fun _ => none, [], none, 0, 0, [], fun _ => none⟩

theorem word {a : UInt64} {n : Nat} (h : 0x90020000 ≤ a.toNat ∧ a.toNat + n ≤ 0x100000000 ∨ 0x40100000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80000000) (i : Nat) (hi : i < n) : env.O (a + i.toUInt64) := by
  have e : (a + i.toUInt64).toNat = a.toNat + i := by
    rw [toNat_add, show i.toUInt64.toNat = i by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega]; omega
  refine ⟨.inr (by show 0x40100000 ≤ _; omega), fun h' => ?_⟩
  rcases h' with h' | h'
  · have := cfg_lt h'; omega
  · have := win_lt h'; omega
theorem win {o : UInt64} {n : Nat} (h : (fs + o).toNat = 0x90000150 ∧ n = 4 ∨ (fs + o).toNat = 0x90000090 ∧ n = 8) (i : Nat) (hi : i < n) : env.O (fs + o + i.toUInt64) := by
  have e : (fs + o + i.toUInt64).toNat = (fs + o).toNat + i := by
    rw [toNat_add, show i.toUInt64.toNat = i by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega]; omega
  refine ⟨.inr (by show 0x40100000 ≤ _; omega), fun h' => ?_⟩
  rcases h' with h' | h'
  · have := cfg_lt h'; omega
  · rw [hw_iff, hs_iff, toNat_sub, e, show fs.toNat = 0x80000000 from rfl] at h'; omega
theorem away {o : UInt64} {n : Nat} (h : (fs + o).toNat = 0x90000150 ∧ n = 4 ∨ (fs + o).toNat = 0x90000090 ∧ n = 8) (i j : Nat) (hi : i < 32) (hj : j < n) :
    (0x50000000 : UInt64) + i.toUInt64 ≠ fs + o + j.toUInt64 := fun e => by
  have := congrArg UInt64.toNat e
  rw [toNat_add, toNat_add _ j.toUInt64, show i.toUInt64.toNat = i by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega,
    show j.toUInt64.toNat = j by show (UInt64.ofNat j).toNat = j; rw [UInt64.toNat_ofNat']; omega, show (0x50000000 : UInt64).toNat = 0x50000000 from rfl] at this
  omega

theorem room : Room env B0.s where
  heap := by show (0x50000000 : UInt64).toNat % 16 = 0; decide
  al := by show (0x50000000 : UInt64).toNat % 16 = 0; decide
  own := word (.inr (by show 0x40100000 ≤ (0x50000000 : UInt64).toNat ∧ (0x50000000 : UInt64).toNat + 32 ≤ 0x80000000; decide))
  room := by show (0x50000000 : UInt64).toNat + 32 < (0x50100000 : UInt64).toNat; decide
  low := by show (0x50100000 : UInt64).toNat < 2 ^ 63; decide
  notT := by show (0x50000000 : UInt64) ≠ 0xDEAD1000; decide
  nil := by show (0x60000001 : UInt64) ≠ tW; decide
  cnt := win (.inl (by decide +kernel))
  mv := win (.inr (by decide +kernel))
  sepC := away (.inl (by decide +kernel))
  sepM := away (.inr (by decide +kernel))

/-- **2^62 - 1 plus 1 is 2^62**, from the bytecode, with nothing assumed. -/
theorem sum_run : ∃ t Kt, Runs env P 0 0 4096 B0 (fun _ => false) (.ret t Kt []) ∧ Kt 16 = false ∧ IsBig t.mem (t.reg 16) (2 ^ 62) := by
  obtain ⟨B', K', h, k, _, _, _, _, big, _, _, _, _, hs, _, h1, h2, hw, _⟩ := add_slow (V := env) (P := P) (B := B0) (K := fun _ => false) (f := 0) (pc := 0) (z := 4096) (Fn := F0)
    (d := 16) (a := 0) (b := 1) (off := 0) has rfl rfl rfl (by decide) rfl (by decide) rfl rfl rfl rfl rfl room (by decide) (by decide) (by decide) (by decide +kernel)
  refine ⟨B'.s, K', h _ ?_, k, ?_⟩
  · have : (End.ret B'.s K' []) = .ret B'.s K' B'.w := by rw [hw]; rfl
    rw [this]
    exact .ret (F := F0) rfl (by rw [hs]; show 112 + (80 + 8 * 0) + 16 * 0 + 16 ≤ 4096; decide) rfl (by rw [h1, h2]; rfl)
  · have e : untag (B0.s.reg 0) + untag (B0.s.reg 1) = 2 ^ 62 := by decide +kernel
    rw [← e]; exact big

end DemoG
end A64proof
