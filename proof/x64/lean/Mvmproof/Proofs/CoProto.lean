import Mvmproof.Proofs.CoWords
import Mvmproof.Proofs.Proto

/-!
# Coroutines keep the protocol

`coP` is the protocol of `Proto.lean` for coroutines: the save areas are the control page's, a computation can be entered when
its state word says made or run, and what memory must be is `GA` for everyone, `cur` the one entered, and a value in flight.
`transfer_keeps`: a call of `coroutine-transfer` leaves as the protocol wants, and when it is entered again it returns the value.
-/
namespace Mvmproof.Co
variable [Gca]
open Mvmproof

variable {ι : Type} [DecidableEq ι]

/-- The computations: where their stacks and windows are, their ids, the words a switch writes (`V`), what each knows of its globals;
and `Q`, what the program itself wants of memory when `j` is entered and the allocation pointer is `va`. -/
structure Sys (ι : Type) where
  Y : Lay ι
  gc : Bool
  G : Gc
  gs : UInt64
  id : ι → UInt64
  gp : ι → Gp
  c2 : UInt64
  V : UInt64 → Prop
  Q : ι → (Nat → UInt8) → UInt64 → Prop
  /-- where new objects go: from `h0` up to `h1`, all in `V` -/
  h0 : Nat
  h1 : Nat

variable (S : Sys ι)

/-- What `j` cannot count on: the words a switch writes, and the calling convention's words in the others' windows. -/
def Sys.W (j : ι) (y : UInt64) : Prop := (S.V y ∨ ∃ k, CcW (S.Y.fs k) y) ∧ ¬ CcW (S.Y.fs j) y
def Sys.sb (j : ι) : Bases := ⟨S.Y.fs j, S.gs⟩
/-- New objects' bytes. -/
def Sys.Hp (y : UInt64) : Prop := S.h0 ≤ y.toNat ∧ y.toNat < S.h1
/-- The allocation pointer `va` is among the new objects' bytes, a multiple of 16, and the limit `vl` leaves room for what a passed check allows (modus leaves a megabyte), there and
in region 0; and the collector's tables have a bit for each of them. -/
structure Sys.Room (M : Nat → UInt8) (va vl : UInt64) : Prop where
  lo : S.h0 ≤ va.toNat
  al : va.toNat % 16 = 0
  hi : vl.toNat + 4096 ≤ S.h1
  reg : vl.toNat + 4096 ≤ (readZ M 268435520 8).toNat + (readZ M 268435536 8).toNat
  bit : S.gc = true → ∀ a : UInt64, S.Hp a → ∀ kind j κ, BitIn (S.Y.env j κ).G kind M a
/-- Everyone's invariant. -/
def Sys.All (M : Nat → UInt8) (va vl : UInt64) : Prop := (∀ k i κ, GA (S.Y.env i κ) S.gc (S.W k) S.G (S.gp k) (S.sb k) M va) ∧ S.Room M va vl
def Sys.live (M : Nat → UInt8) (k : ι) : Prop := readZ M (S.G.state (S.id k)) 8 = 1 ∨ readZ M (S.G.state (S.id k)) 8 = 2

structure Sys.Ok : Prop where
  id : ∀ j, IdOk (S.id j)
  inj : ∀ {j k}, S.id j = S.id k → j = k
  fs : ∀ j, S.Y.fs j = sarW (S.G.dlt (S.id j)) 1
  c2 : ∀ j, (S.gp j).c2 = S.c2
  O : ∀ {y}, S.V y → S.Y.O y ∧ ∀ k, ¬ CcW (S.Y.fs k) y
  sw : WSw S.V S.G
  v2 : In8 S.V (S.c2 + 7)
  ctl : S.G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ S.G.c.toNat ∧ S.G.c.toNat < 2 ^ 48
  clr : Clr S.G S.c2
  hp : ∀ {y}, S.Hp y → S.V y
  cfg : ∀ a ∈ cfgWords, ∀ i : Nat, i < 8 → S.Y.O (a + i.toUInt64) ∧ (∀ k, ¬ CcW (S.Y.fs k) (a + i.toUInt64)) ∧ ¬ S.V (a + i.toUInt64)
  Q : ∀ {M M' : Nat → UInt8}, (∀ x, S.Y.O x → M x.toNat = M' x.toNat) → ∀ j va, S.Q j M va → S.Q j M' va
  /-- what is said of the objects below the allocation pointer stays said when it moves up -/
  Qup : ∀ {j M} {va va' : UInt64}, va.toNat ≤ va'.toNat → S.Q j M va → S.Q j M va'

def Sys.P : Proto ι where
  sv j := S.G.save (S.id j)
  sb := S.sb
  live := S.live
  I j M va vl := S.All M va vl ∧ readZ M S.G.cur 8 = shrW (S.id j) 1 ∧ readZ M (S.c2 + 7) 8 ≠ 195932341 ∧ S.Q j M va

variable {S}

theorem Sys.Ok.pass (_ : S.Ok) (j k : ι) : Pass (S.W j) (S.Y.fs j) (S.W k) (S.Y.fs k) := fun y h => by
  by_cases hk : CcW (S.Y.fs k) y
  · exact .inr hk
  · refine .inl ⟨?_, hk⟩
    rcases h with h | h
    · exact h.1
    · exact .inr ⟨j, h⟩
theorem Sys.Ok.VW (hS : S.Ok) {j : ι} {y : UInt64} (h : S.V y) : S.W j y := ⟨.inl h, (hS.O h).2 j⟩

theorem In8.rd {W : UInt64 → Prop} {a : UInt64} {M M' : Nat → UInt8} (h : In8 W a) (hM : ∀ y, W y → M y.toNat = M' y.toNat) : readZ M a 8 = readZ M' a 8 :=
  readZ_congr fun i hi => hM _ (h i hi)

theorem Sys.All.keep (h : S.All M va vl) (hS : S.Ok) (j : ι) (hM : ∀ y : UInt64, S.Y.O y → (∀ k, ¬ CcW (S.Y.fs k) y) → (∀ k, ¬ S.W k y) → M' y.toNat = M y.toNat) : S.All M' va vl := by
  refine ⟨fun k i κ => (h.1 k i κ).keepO fun y h0 h1 h2 => hM y (Lay.env_O.mp h0)
    (fun j hj => (hS.pass j k y (.inr hj)).elim h2 h1) (fun j hj => (hS.pass j k y (.inl hj)).elim h2 h1), ?_⟩
  obtain ⟨-, f, s, hf, hs, -⟩ := (h.1 j j fun _ => ⟨0, fun _ => none, fun _ => none, fun _ => 0, 0, 0, _root_.id, 0⟩).reg
  have e : ∀ {a v : UInt64}, Wd (S.Y.env j fun _ => ⟨0, fun _ => none, fun _ => none, fun _ => 0, 0, 0, _root_.id, 0⟩) (S.W j) (S.sb j).fs M a 8 v → readZ M' a 8 = readZ M a 8 := fun w =>
    readZ_congr fun i hi => by
      obtain ⟨h0, h1, h2⟩ := w.1 i hi
      exact hM _ (Lay.env_O.mp h0) (fun k hk => (hS.pass k j _ (.inr hk)).elim h2 h1) (fun k hk => (hS.pass k j _ (.inl hk)).elim h2 h1)
  refine ⟨h.2.lo, h.2.al, h.2.hi, by rw [e hf, e hs]; exact h.2.reg, fun g a ha kind i κ => (h.2.bit g a ha kind i κ).congr fun b hb => ?_⟩
  rw [← readZ_8, ← readZ_8]
  refine readZ_congr fun i hi => ?_
  obtain ⟨h0, h1, h2⟩ := hS.cfg b hb i hi
  exact hM _ h0 h1 fun k hk => hk.1.elim h2 fun ⟨k', h'⟩ => h1 k' h'

theorem Sys.Ok.proto (hS : S.Ok) : S.P.Ok S.Y where
  sv j o ho i hi := (hS.O (hS.sw.save _ (hS.id j) o ho i hi)).1
  live {M M'} h j hl := by
    have e : readZ M (S.G.state (S.id j)) 8 = readZ M' (S.G.state (S.id j)) 8 := In8.rd (hS.sw.state _ (hS.id j)) fun y hy => h y (hS.O hy).1
    show _ ∨ _; rw [← e]; exact hl
  I {M M'} h j va vl hI := by
    obtain ⟨a, b, c, d⟩ := hI
    refine ⟨a.keep hS j fun y h0 _ _ => (h y h0).symm, ?_, ?_, hS.Q h j va d⟩
    · rw [← In8.rd hS.sw.cur fun y hy => h y (hS.O hy).1]; exact b
    · rw [← In8.rd (hS.v2) fun y hy => h y (hS.O hy).1]; exact c

/-- `j` runs, and since it was entered, with memory `M0`, it left the others' save areas alone. -/
structure Sys.Runs1 (S : Sys ι) (j : ι) (M0 M : Nat → UInt8) (va vl : UInt64) : Prop where
  all : S.All M va vl
  cur : readZ M S.G.cur 8 = shrW (S.id j) 1
  oth : ∀ k, k ≠ j → (S.live M k → S.live M0 k) ∧ SameW (S.G.save (S.id k)) M M0

/-- A switch writes the words it may. -/
theorem trs_in {W : UInt64 → Prop} {G : Gc} {p : Gp} {x y v sp bp ip : UInt64} (wj : WSw W G) (h2 : In8 W (p.c2 + 7)) (ix : IdOk x) (iy : IdOk y) : ∀ q ∈ trA G p x y v sp bp ip ++ trB G y, In8 W q.1 := by
  obtain ⟨x0, x1⟩ := wj.scan _ ix
  have y0 := (wj.scan _ iy).1
  have w := wj.save _ ix
  have w0 := w 0 (by simp); rw [UInt64.add_zero] at w0
  simp only [trA, trB, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨h2, wj.last _ iy, w0, w _ (by simp), w _ (by simp), w _ (by simp), x1 _ (by simp), x1 _ (by simp), x1 _ (by simp), x1 _ (by simp), x0,
    wj.rtop, wj.mtop, wj.rwin, wj.cur, y0, wj.lock⟩

/-- **A call of `coroutine-transfer` from `j` to a live `k`.**  `M0` is memory when `j` was entered last. -/
theorem transfer_keeps (hS : S.Ok) {P : Prog} (H : Fns P) {j k : ι} {κ : Nat → Ans} (hκ : ∀ n, S.Y.Good j (κ n))
    {A : Act} {K : Nat → Bool} {z : Nat} {v va sp bp ip : UInt64} {M0 : Nat → UInt8} {s : Stt}
    (h0 : A.stack = []) (hh : A.hd = A.hd0) (hz : 6400 ≤ z) (hsb : A.sb = S.sb j) (hy : K 0 = false ∧ A.s.reg 0 = S.id k) (hv : K 1 = false ∧ A.s.reg 1 = v)
    (h17 : K 17 = false ∧ A.s.reg 17 = va) (h18 : K 18 = false) (h19 : K 19 = false ∧ A.s.reg 19 = nilWord)
    (hna : readZ A.s.mem (A.sb.fs + nargsA) 4 = 2) (R0 : S.Runs1 j M0 A.s.mem va (A.s.reg 18)) (hjk : k ≠ j) (lv : S.live A.s.mem k) (vn : v ≠ 195932341)
    (lb : P.lab ip = some (coTransfer, 169)) (hbp : bp.toNat + 8 = S.Y.lo j + z) (hsp : sp.toNat + 160 = bp.toNat) (hs : bp.toNat < S.Y.hi j ∧ S.Y.hi j < 2 ^ 61)
    (hQ : ∀ M', (∀ q : UInt64, ¬ CcW (S.Y.fs j) q → ¬ CcW (S.Y.fs k) q → M' q.toNat = left S.G (S.gp j) (S.id j) (S.id k) v sp bp ip A.s.mem q.toNat) → S.Q k M' va) :
    ∃ c M1, Runs (S.Y.env j κ) P S.gc coTransfer 0 z A K (.off (.call c M1 :: A.w)) ∨
      ∃ a r M b, Leaves S.Y S.P j M0 (.away a r M b) ∧ (let w := .away a r M b :: .call c M1 :: A.w
        Runs (S.Y.env j κ) P S.gc coTransfer 0 z A K (.off w) ∧
        (Entered S.P j κ s w → ∃ s' K', Runs (S.Y.env j κ) P S.gc coTransfer 0 z A K (.ret s' K' A.sb w) ∧
          (K' 16 = false ∧ s'.reg 16 = readZ (memAt κ s w) (S.c2 + 7) 8) ∧ (K' 17 = false ∧ ∃ va', s'.reg 17 = va' ∧ S.Runs1 j (memAt κ s w) s'.mem va' (s'.reg 18)) ∧ K' 18 = false ∧
          (K' 19 = false ∧ s'.reg 19 = nilWord) ∧ ∀ q : UInt64, ¬ CcW A.sb.fs q → s'.mem q.toNat = writeN (memAt κ s w) (S.c2 + 7) nilWord 8 q.toNat)) := by
  have ix := hS.id j; have iy := hS.id k
  have e2 : (S.gp j).c2 = S.c2 := hS.c2 j
  have hne : S.id k ≠ S.id j := fun h => hjk (hS.inj h)
  have fsb : A.sb.fs = S.Y.fs j := by rw [hsb]; rfl
  have ek : (⟨sarW (S.G.dlt (S.id k)) 1, A.sb.gs⟩ : Bases) = S.sb k := by rw [hsb]; unfold Sys.sb; rw [hS.fs k]
  have hcl : Clr S.G (S.gp j).c2 := by rw [e2]; exact hS.clr
  obtain ⟨M1, n1, alt⟩ := transfer_run (E := S.Y.env j κ) (W := S.W j) (W' := S.W k) (p := S.gp j) (p' := S.gp k) (x := S.id j) (y := S.id k) (sp := sp) (bp := bp) (ip := ip)
    H h0 hh hz hy hv h17 h18 h19 hna (by rw [hsb]; exact R0.all.1 j j κ) ⟨ix, iy, R0.cur, hne, lv⟩
    (by rw [ek]; exact R0.all.1 k j κ)
    (by rw [fsb, ← hS.fs k]; exact hS.pass j k) lb hbp hsp (by omega) (fun y hy => by
      obtain ⟨a, h1, h2⟩ := (hκ _).1 y hy
      exact ⟨a, Lay.env_O.mpr h1, h2⟩) (hκ _).2.1
  refine ⟨S.G.call (S.id k), M1, ?_⟩
  rcases alt with ⟨_, a2⟩ | ⟨M2, n2, a1, a2⟩
  · exact .inl a2
  have hct := hS.ctl
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := cpAt hct iy
  have k2 := iy.2; have c3 := hct.2.2
  have lk : ∀ o ∈ [(0 : UInt64), 0x18, 0x38, 0x28], Dj schedLock (S.G.save (S.id k) + o) := fun o ho => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · rw [UInt64.add_zero]; exact hcl.at c3 (by simp) b1 (by omega)
    · exact hcl.at c3 (by simp) b2 (by omega)
    · exact hcl.at c3 (by simp) b3 (by omega)
    · exact hcl.at c3 (by simp) b4 (by omega)
  let Me := Mvmproof.write64 M2 schedLock 0
  let Ml := left S.G (S.gp j) (S.id j) (S.id k) v sp bp ip A.s.mem
  have me : ∀ q : UInt64, ¬ CcW (S.Y.fs j) q → ¬ CcW (S.Y.fs k) q → Me q.toNat = Ml q.toNat := fun q h1 h2 => by
    show Mvmproof.write64 M2 schedLock 0 q.toNat = left _ _ _ _ _ _ _ _ _ _
    rw [left_eq]; exact writeN_pt (n2 q (by rw [fsb]; exact h1) (by rw [← hS.fs k]; exact h2))
  have rw8 : ∀ {a : UInt64}, In8 S.V a → readZ Me a 8 = readZ Ml a 8 := fun h => In8.rd h fun y hy => me y ((hS.O hy).2 j) ((hS.O hy).2 k)
  have sv : ∀ i, ∀ o ∈ [(0 : UInt64), 0x18, 0x38, 0x28], Mvmproof.read64 Me (S.G.save (S.id i) + o) = readZ Ml (S.G.save (S.id i) + o) 8 := fun i o ho => by
    rw [← readZ_8]; exact rw8 (hS.sw.save _ (hS.id i) o ho)
  have s0 : Mvmproof.read64 Me (S.G.save (S.id j) + 0) = sp := by rw [sv j 0 (by simp), UInt64.add_zero]; exact left_sp hct hcl ix iy
  have s5 : Mvmproof.read64 Me (S.G.save (S.id j) + 0x38) = bp := (sv j _ (by simp)).trans (left_bp hct hcl ix iy)
  have si : Mvmproof.read64 Me (S.G.save (S.id j) + 0x28) = ip := (sv j _ (by simp)).trans (left_ip hct hcl ix iy)
  have lv' : ∀ i, S.live Me i ↔ S.live A.s.mem i := fun i => by
    have e : readZ Me (S.G.state (S.id i)) 8 = readZ A.s.mem (S.G.state (S.id i)) 8 := (rw8 (hS.sw.state _ (hS.id i))).trans (left_st hct hcl ix iy _ (hS.id i))
    unfold Sys.live; rw [e]
  have wj := hS.sw
  have inW : ∀ q ∈ trA S.G (S.gp j) (S.id j) (S.id k) v sp bp ip ++ trB S.G (S.id k), In8 S.V q.1 := trs_in wj (by rw [e2]; exact hS.v2) ix iy
  have all' : S.All Me va (A.s.reg 18) := R0.all.keep hS j fun y _ h1 h2 => (me y (h1 j) (h1 k)).trans (wrs_in (fun h => h2 j (hS.VW h)) inW)
  have ld : ∀ o ∈ [(0 : UInt64), 0x18, 0x38, 0x28], Mvmproof.read64 M2 (S.G.save (S.id k) + o) = Mvmproof.read64 Me (S.G.save (S.id k) + o) := fun o ho =>
    (read64_write64_dj _ _ (lk o ho)).symm
  refine .inr ⟨_, _, Me, _, ⟨k, va, A.s.reg 18, hjk, (lv' k).mpr lv, ⟨?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, ek, ⟨all', ?_, ?_, hQ Me me⟩, ?_, fun i hi => ⟨fun h => (R0.oth i hi).1 ((lv' i).mp h), fun o ho => ?_⟩⟩, a1, fun h => ?_⟩
  · show some (Mvmproof.read64 M2 (S.G.save (S.id k))) = some (Mvmproof.read64 Me (S.G.save (S.id k) + 0))
    rw [← ld 0 (by simp), UInt64.add_zero]
  · exact congrArg some (ld _ (by simp))
  · exact congrArg some (ld _ (by simp))
  · exact congrArg some (ld _ (by simp))
  · exact (rw8 wj.cur).trans (left_cur hct hcl ix iy)
  · rw [rw8 (hS.v2), ← e2]; rw [show readZ Ml _ 8 = v from left_v hct hcl ix iy]; exact vn
  · intro _; show S.Y.stk j (Mvmproof.read64 Me (S.G.save (S.id j) + 0)); rw [s0]; unfold Lay.stk; omega
  · refine (?_ : Mvmproof.read64 Me (S.G.save (S.id i) + o) = _).trans ((R0.oth i hi).2 o ho)
    rw [sv i o ho, ← readZ_8]; exact left_oth hct hcl ix iy _ (hS.id i) (fun e => hi (hS.inj e)) o ho
  · obtain ⟨⟨r4, r3, r5, r0⟩, ⟨i1, i2, i3, i4⟩, i5, i6⟩ := h
    obtain ⟨s', K', run, c16, c17, c18, c19, cm⟩ := a2 ⟨(congrArg P.lab (r0.trans si)).trans lb,
      (congrArg (fun a : UInt64 => a.toNat + 8) (r5.trans s5)).trans hbp,
      ((congrArg (fun a : UInt64 => a.toNat + 160) (r4.trans s0)).trans hsp).trans (congrArg UInt64.toNat (r5.trans s5)).symm,
      by rw [hsb]; exact i5, i6, by rw [hsb]; exact i1.1 j j κ, by rw [e2]; exact i3⟩
    rw [e2] at c16 cm
    refine ⟨s', K', run, c16, ⟨c17.1, _, c17.2, ?_⟩, c18.1, c19, cm⟩
    rw [c18.2]
    have wd : ∀ {a : UInt64} {m : Nat}, In8 S.V a → IsAt a m → S.G.c.toNat / 2 ≤ m ∧ m + 8 ≤ S.G.c.toNat / 2 + 11264 →
        readZ s'.mem a 8 = readZ (memAt κ s (.away (S.G.save (S.id k)) (loadR S.G (S.id k) M2 va (A.s.reg 18)) Me ⟨sarW (S.G.dlt (S.id k)) 1, A.sb.gs⟩ :: .call (S.G.call (S.id k)) M1 :: A.w)) a 8 := fun h1 h2 h3 => by
      rw [In8.rd h1 fun y hy => cm y (by rw [fsb]; exact (hS.O hy).2 j), readZ_8, readZ_8]
      exact read64_write64_dj _ _ (hS.clr.at c3 (by simp) h2 h3)
    refine ⟨i1.keep hS j fun y _ h1 h2 => (cm y (by rw [fsb]; exact h1 j)).trans (writeN_in hS.v2 (fun h => h2 j (hS.VW h))), (wd wj.cur b7 (by omega)).trans i2, fun i hi => ?_⟩
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, -⟩ := cpAt hct (hS.id i)
    have i2 := (hS.id i).2
    refine ⟨fun h => ?_, fun o ho => ?_⟩
    · have e := wd (hS.sw.state _ (hS.id i)) d6 (by omega)
      unfold Sys.live at h; rw [e] at h; exact h
    · rw [← readZ_8, ← readZ_8]
      have ho : o ∈ [(0 : UInt64), 0x18, 0x38, 0x28] := ho
      have w := hS.sw.save _ (hS.id i) o ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl
      · exact wd w ⟨(congrArg UInt64.toNat (UInt64.add_zero (S.G.save (S.id i)))).trans d1.eq⟩ (by omega)
      · exact wd w d2 (by omega)
      · exact wd w d3 (by omega)
      · exact wd w d4 (by omega)
end Mvmproof.Co
