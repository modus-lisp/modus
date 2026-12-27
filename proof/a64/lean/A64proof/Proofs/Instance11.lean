import A64proof.Proofs.GenSlow

/-!
# Results that overflow, with nothing assumed

`DemoG`: function 0 adds V1 to V0, or subtracts it, and returns.  `sum_run`: 2^62 - 1 plus 1 is the bignum 2^62.  `neg_run`: so is 0 minus -2^62, the one difference that
takes three objects.  `dif_run`: -2^62 minus 1 is the bignum -2^62 - 1.  Behind the overflow is a program made of the table's instructions; whether the image's program has them is
`imgcheck`'s question.
-/
namespace A64proof
open Mvmproof
namespace DemoG
open Demo (fs env_ok cfg_lt win_lt)
open Sym

/-- The functions of a table, `:ret` where it says nothing. -/
def tblFn : Tbl → Nat → Option Fn
  | [], _ => none
  | (g, n, l) :: T, f => if g = f then some ⟨n, (List.range 4000).map fun pc => (Sym.ins l pc).getD .ret⟩ else tblFn T f

theorem tblFn_ok {T : Tbl} (hb : ∀ t ∈ T, ∀ p ∈ t.2.2, ∀ i ∈ p.2, i.1 < 4000) {f pc n : Nat} {i : Ins} (h : T.at f pc = some (n, i)) :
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
      rw [if_pos (Nat.eq_of_beq_eq_true e)]
      refine ⟨_, rfl, rfl, ?_⟩
      obtain ⟨p, h1, h2⟩ := ins_mem hj
      have : pc < 4000 := hb _ (List.mem_cons_self ..) _ h1 _ h2
      simp [this, hj]
    · rename_i e; rw [if_neg (Nat.ne_of_beq_eq_false e)]; exact ih (fun t ht => hb t (List.mem_cons_of_mem _ ht)) h

def F0 (sub : Bool) : Fn := ⟨0, [.x (.chk sub 16 0 1 0), .ret]⟩
def T (sub : Bool) : Tbl := if sub then subT else addT
def P (sub : Bool) : Prog where
  fn f := if f = 0 then some (F0 sub) else tblFn (T sub) f
  ptr _ := none
  gen k := match sub, k with | false, .add => some 2972 | true, .sub => some 2976 | _, _ => none

theorem has (sub : Bool) : Has (P sub) (T sub) := fun f pc n i h => by
  obtain ⟨Fn, h1, h2, h3⟩ := tblFn_ok (by cases sub <;> decide +kernel) h
  have : f ≠ 0 := by
    rintro rfl; obtain ⟨l, h4, _⟩ := at_mem h
    exact absurd (show 0 ∈ (T sub).map (·.1) from List.mem_map_of_mem (f := (·.1)) h4) (by cases sub <;> decide +kernel)
  exact ⟨Fn, by show (if f = 0 then _ else _) = _; rw [if_neg this]; exact h1, h2, rfl, h3⟩

/-- `Demo`'s process, with a heap. -/
def env : Env := { Demo.env with H := fun x => x.toNat % 16 = 0 }
theorem ok : env.Ok := ⟨env_ok.1, env_ok.2, env_ok.3, env_ok.4, env_ok.5, env_ok.6, fun cfg hc h => by
  rcases hc with rfl | rfl
  · exact absurd (show cw env.g 0xE18 = 0 by decide +kernel) h
  · exact absurd (show cw env.g 0xE40 = 0 by decide +kernel) h⟩

/-- `a` and `b`; a megabyte of heap at `0x50000000`. -/
def s0 (a b : UInt64) : S :=
  ⟨fun r => if r = 0 then a else if r = 1 then b else if r = 17 then 0x50000000 else if r = 18 then 0x50100000 else if r = 19 then 0x60000001 else 0, none, none, fun _ => 0⟩
def B0 (a b : UInt64) : Act := ⟨s0 a b, [], fun _ => none, [], none, 0, 0, [], fun _ => none⟩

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
theorem away {o : UInt64} {n : Nat} (h : (fs + o).toNat = 0x90000150 ∧ n = 4 ∨ (fs + o).toNat = 0x90000090 ∧ n = 8) (i j : Nat) (hi : i < 96) (hj : j < n) :
    (0x50000000 : UInt64) + i.toUInt64 ≠ fs + o + j.toUInt64 := fun e => by
  have := congrArg UInt64.toNat e
  rw [toNat_add, toNat_add _ j.toUInt64, show i.toUInt64.toNat = i by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega,
    show j.toUInt64.toNat = j by show (UInt64.ofNat j).toNat = j; rw [UInt64.toNat_ofNat']; omega, show (0x50000000 : UInt64).toNat = 0x50000000 from rfl] at this
  omega

theorem off {i : Nat} (hi : i < 96) : ((0x50000000 : UInt64) + i.toUInt64).toNat = 0x50000000 + i := by
  rw [toNat_add, show i.toUInt64.toNat = i by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega, show (0x50000000 : UInt64).toNat = 0x50000000 from rfl]; omega

theorem room (a b : UInt64) {n : Nat} (hn : n ≤ 96) : Room env (B0 a b).s n where
  heap := fun i hi h => by show ((0x50000000 : UInt64) + i.toUInt64).toNat % 16 = 0; rw [off (by omega)]; omega
  al := by show (0x50000000 : UInt64).toNat % 16 = 0; decide
  own := word (.inr (by show 0x40100000 ≤ 0x50000000 ∧ 0x50000000 + n ≤ 0x80000000; omega))
  room := by show 0x50000000 + n < 0x50100000; omega
  low := by show (0x50100000 : UInt64).toNat < 2 ^ 63; decide
  notT := fun i hi e => by
    have := congrArg UInt64.toNat e
    rw [show (B0 a b).s.reg 17 = 0x50000000 from rfl, off (by omega), show (0xDEAD1000 : UInt64).toNat = 0xDEAD1000 from rfl] at this; omega
  nil := by show (0x60000001 : UInt64) &&& 0xF ≠ 9; decide
  cnt := win (.inl (by decide +kernel))
  mv := win (.inr (by decide +kernel))
  sepC := fun i j hi hj => away (.inl (by decide +kernel)) i j (by omega) hj
  sepM := fun i j hi hj => away (.inr (by decide +kernel)) i j (by omega) hj
  long := fun h => absurd h (by decide)

/-- The program's end, after its first instruction. -/
theorem fin {sub : Bool} {a b : UInt64} {n : Nat} {v w : Int} (h : GoesBig env (P sub) 0 0 4096 16 n (B0 a b) (fun _ => false) v) (e : v = w) :
    ∃ t Kt, Runs env (P sub) 0 0 4096 (B0 a b) (fun _ => false) (.ret t Kt []) ∧ Kt 16 = false ∧ IsBig t.mem (t.reg 16) w := by
  obtain ⟨B', K', h, k, _, _, _, _, big, _, _, _, _, hs, _, h1, h2, hw, _⟩ := h
  refine ⟨B'.s, K', h _ ?_, k, e ▸ big⟩
  have : (End.ret B'.s K' []) = .ret B'.s K' B'.w := by rw [hw]; rfl
  rw [this]
  exact .ret (F := F0 sub) rfl (by rw [hs]; show 112 + (80 + 8 * 0) + 16 * 0 + 16 ≤ 4096; decide) rfl (by rw [h1, h2]; rfl)

/-- **2^62 - 1 plus 1 is 2^62**, from the bytecode, with nothing assumed. -/
theorem sum_run : ∃ t Kt, Runs env (P false) 0 0 4096 (B0 0x7FFFFFFFFFFFFFFE 2) (fun _ => false) (.ret t Kt []) ∧ Kt 16 = false ∧ IsBig t.mem (t.reg 16) (2 ^ 62) :=
  fin (add_slow (V := env) (P := P false) (Fn := F0 false) (a := 0) (b := 1) (off := 0) (has false) rfl rfl rfl (by decide) rfl (by decide) rfl rfl rfl rfl rfl
    (room _ _ (by decide)) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

theorem sub_run {a b : UInt64} {w : Int} (ha : isFix a) (hb : isFix b) (hv : subOv a b = true) (e : untag a - untag b = w) :
    ∃ t Kt, Runs env (P true) 0 0 4096 (B0 a b) (fun _ => false) (.ret t Kt []) ∧ Kt 16 = false ∧ IsBig t.mem (t.reg 16) w :=
  fin (sub_slow (V := env) (P := P true) (Fn := F0 true) (a := 0) (b := 1) (off := 0) (has true) rfl rfl rfl (by decide) rfl (by decide) rfl rfl rfl rfl rfl
    (room _ _ (by unfold subN; split <;> decide)) (by show 112 + 80 + 16 * 2 + subZ ≤ 4096; decide) ha hb hv) e

/-- **0 minus -2^62 is 2^62.** -/
theorem neg_run : ∃ t Kt, Runs env (P true) 0 0 4096 (B0 0 0x8000000000000000) (fun _ => false) (.ret t Kt []) ∧ Kt 16 = false ∧ IsBig t.mem (t.reg 16) (2 ^ 62) :=
  sub_run (by decide) (by decide) (by decide +kernel) (by decide +kernel)
/-- **-2^62 minus 1 is -2^62 - 1.** -/
theorem dif_run : ∃ t Kt, Runs env (P true) 0 0 4096 (B0 0x8000000000000000 2) (fun _ => false) (.ret t Kt []) ∧ Kt 16 = false ∧ IsBig t.mem (t.reg 16) (-2 ^ 62 - 1) :=
  sub_run (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end DemoG
end A64proof
