import Mvmproof.Proofs.Tls

/-!
# `fn-addr`

`lea d, [rip + k]` to the function's object, `or d, 3` (its tag), the spill store.  The object is
4-aligned (`InsAt` asks it), so the `or` adds 3: the word is the one `P.ptr` takes to the function.
-/
namespace Mvmproof
variable [Gca]

/-- The `lea` bytes. -/
def leaRipB (dd : Nat) (k : Int) : List UInt8 := [rexW dd 0, 0x8D, modrm 0 dd 5] ++ le32 k

theorem fetch_leaRip (here : Nat) {dd : Nat} (hdd : dd < 16) {k : Int} (hk : rel32 k) (rest : List UInt8) :
    fetch here (leaRipB dd k ++ rest) = some (.leaRip dd (here + 7 + k), 7) := by
  have e : leaRipB dd k ++ rest = rexW dd 0 :: 0x8D :: modrm 0 dd 5 :: (le32 k ++ rest) := by
    simp [leaRipB]
  have key : decode here (rexW dd 0 :: 0x8D :: modrm 0 dd 5 :: (le32 k ++ rest)) = none ∧
      decodeX here (rexW dd 0 :: 0x8D :: modrm 0 dd 5 :: (le32 k ++ rest)) =
        (rd32 (le32 k ++ rest)).map fun x => (.leaRip dd (here + 7 + sxI32 x), 7) := by
    have : dd = 0 ∨ dd = 1 ∨ dd = 2 ∨ dd = 3 ∨ dd = 4 ∨ dd = 5 ∨ dd = 6 ∨ dd = 7 ∨ dd = 8 ∨ dd = 9 ∨
        dd = 10 ∨ dd = 11 ∨ dd = 12 ∨ dd = 13 ∨ dd = 14 ∨ dd = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl⟩
  rw [e]
  exact fetch_of_decodeX key.1 (by rw [key.2, rd32_le32, Option.map_some, sxI32_imm k hk.1 hk.2])

theorem seg_leaRip {dd : Nat} (hdd : dd < 16) {k : Int} (hk : rel32 k) :
    Seg (leaRipB dd k) (fun m m' =>
      m' = { m with rip := m'.rip, reg := upd m.reg dd (UInt64.ofNat ((m.rip : Int) + 7 + k).toNat) }) := by
  intro code rest base a hb hdrop m hm
  have hl : (leaRipB dd k).length = 7 := by simp [leaRipB, le32]
  refine Reaches.atF hm hb (by rw [hdrop]; exact fetch_leaRip a hdd hk rest) ⟨_, .leaRip⟩ fun m' hx => ?_
  subst hm
  cases hx
  exact .done ⟨by rw [hl], rfl⟩

/-- A 4-aligned word with its low two bits set is the word plus 3. -/
theorem or3 {T : Nat} (h4 : T % 4 = 0) (h : T + 3 < 2 ^ 64) : (UInt64.ofNat T ||| 3).toNat = T + 3 := by
  rw [UInt64.toNat_or, UInt64.toNat_ofNat', show (3 : UInt64).toNat = 3 from rfl,
    Nat.mod_eq_of_lt (by omega)]
  have e : T = 2 ^ 2 * (T / 4) := by omega
  rw [e, ← Nat.two_pow_add_eq_or_of_lt (by decide)]

theorem fnAddr_seg {d : Nat} (hd : okReg d) {k : Int} (hk : rel32 k) :
    Seg (fnAddrT d k) (fun m m' => ∀ c K A (w : UInt64), ARep c K A m →
      w.toNat = ((m.rip : Int) + 7 + k).toNat + 3 → ((m.rip : Int) + 7 + k).toNat % 4 = 0 →
      ARep c (kFn d K) { A with s := (A.s.set d w).clobber } m') := by
  have hor := seg_aluImm (op := .or) (by decide) (dest_lt d) (imm := 3) (by decide) (by decide)
  -- the `lea` and the `or`: the destination's register holds the tagged word, the memory is the same
  have pre := ((seg_leaRip (dest_lt d) hk).seq hor).mono (R' := fun m m2 =>
      m2.reg = upd m.reg (dest d) (UInt64.ofNat ((m.rip : Int) + 7 + k).toNat ||| 3) ∧ m2.mem = m.mem)
    fun m m2 ⟨m1, h1, h2⟩ => by
      have r1 : m1.reg = upd m.reg (dest d) (UInt64.ofNat ((m.rip : Int) + 7 + k).toNat) := by rw [h1]
      have e1 : m1.mem = m.mem := by rw [h1]
      refine ⟨?_, h2.2.trans e1⟩
      rw [h2.1, r1, upd_eq, upd_upd]; rfl
  have val : ∀ {m : X} {w : UInt64}, w.toNat = ((m.rip : Int) + 7 + k).toNat + 3 →
      ((m.rip : Int) + 7 + k).toNat % 4 = 0 → UInt64.ofNat ((m.rip : Int) + 7 + k).toNat ||| 3 = w :=
    fun {_} {w} hw h4 => UInt64.toNat_inj.mp (by rw [or3 h4 (by have := UInt64.toNat_lt w; omega), hw])
  have e : fnAddrT d k = leaRipB (dest d) k ++ eAluImm Alu.or.ext Alu.or.raxOpc (dest d) 3 ++ storeScratch d := rfl
  rw [e]
  cases hp : phys d with
  | some p =>
    have hdp : dest d = p := by simp [dest, hp]
    rw [show storeScratch d = [] by simp [storeScratch, phys_some_not_spilled hp], List.append_nil]
    refine pre.mono fun m m' h2 c K A w hA hw h4 => ?_
    rw [val hw h4, hdp] at h2
    refine (hA.setRegF hp h2.1 h2.2).mono fun v _ hk' => ?_
    simp only [kFn, Bool.or_eq_false_iff] at hk'; exact hk'.1
  | none =>
    have hs := phys_none hd hp
    have hdp : dest d = 0 := by simp [dest, hp]
    rw [show storeScratch d = storeV d 0 by simp [storeScratch, hs]]
    refine (pre.seq (seg_storeScratch_spilled hd hp)).mono fun m m' ⟨m2, h2, h3⟩ c K A w hA hw h4 => ?_
    rw [val hw h4, hdp] at h2
    refine ((hA.raxF h2.1 h2.2).setSlot hs (by rw [h3]) ?_ (by rw [h3]; rfl)).mono fun v _ hk' => ?_
    · rw [h3, h2.1, upd_eq]
    · simp only [kFn, hs, Bool.true_and, Bool.or_eq_false_iff] at hk'
      by_cases ev : v = d
      · simp [ev]
      · have hK : K v = false := by simpa [ev] using hk'.1
        have h16 : (v == 16) = false := by simpa [ev] using hk'.2
        simp [hK, h16]

end Mvmproof
