import A64proof.Proofs.ParkExGb

/-!
# A whole run in which another thread's cons moves, 7: what is asked where the first thread has waited for all

`rdW`: `Gb.Rd` holds where memory is `W`, the second thread being in `park` and having published its SP; `atW`, `sinceW`: that is a call of the collector, as if it were made now.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoWt
open DemoAm (farw off_of byt UR wU inU hiU far farU)
open DemoB (G geo inG hG)
open DemoSt (env s1)
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] c a

/-! ## Who may write what meanwhile -/

/-- The SP that the second thread has published. -/
def sp1 (j : Nat) : Nat := if j = 1 then 0x24FFFE10 else L.lo j
def Dg : Nat → Prop := L.frD 0 sp1
def Ug : Nat → Prop := L.frE 0 sp1 fun _ => 0
def gb : Gb := ⟨env, G, fun _ => [], [], Dg, Ug⟩
def DRg : List (Nat × Nat) := (0x24F00000, 0x24FFFE10) :: [1, 2, 5, 6].map fun k => L.iv (.sh k)
theorem inDg {y : Nat} (h : Dg y) : ∃ r ∈ DRg, r.1 ≤ y ∧ y < r.2 := by
  rcases h with ⟨k, hk, h⟩ | ⟨j, hj, n, h1, h2⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hk), h⟩
  · by_cases e : j = 1
    · subst e; exact ⟨_, List.mem_cons_self, h1, h2⟩
    · unfold sp1 at h2; rw [ite_eq_right e] at h2; omega
/-- What they need of the handshake's is as it was when the second one slept. -/
theorem inUg {y : Nat} (h : Ug y) : DemoAm.U y := by
  rcases h with h | h | h | ⟨j, hj, n, h | h | ⟨h1, h2⟩⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨j, hj, n, .inl h⟩))
  · exact .inr (.inr (.inr ⟨j, hj, n, .inr (.inl h)⟩))
  · have h2 : y < sp1 j + 0 := h2; omega
theorem lowDg : ∀ r ∈ DRg, r.2 ≤ 0x30000000 := by decide +kernel
theorem farDg {a : Nat} (h : far DRg a = true) {i : Nat} (hi : i < 8) : ¬ Dg (a + i) := fun q => by
  obtain ⟨r, hr, a, b⟩ := inDg q; have := of_decide_eq_true (List.all_eq_true.mp h r hr); omega
theorem wDg {a : UInt64} (h : farw DRg a = true) {i : Nat} (hi : i < 8) : ¬ Dg (a + i.toUInt64).toNat := off_of inDg h hi
theorem wUg {a : UInt64} (h : farw UR a = true) {i : Nat} (hi : i < 8) : ¬ Ug (a + i.toUInt64).toNat := fun q => wU h hi (inUg q)
theorem hiDg {y : Nat} (h : 0x30000000 ≤ y) : ¬ Dg y := fun q => by obtain ⟨r, hr, a, b⟩ := inDg q; have := lowDg r hr; omega
theorem hiUg {y : Nat} (h : 0x30000000 ≤ y) : ¬ Ug y := fun q => hiU h (inUg q)

/-! ## The collection keeps off -/

/-- The first thread there, as if it were at the call. -/
def mP : A := { DemoAm.mc with mem := W }
abbrev Cf : Rcx := gb.C X0 DemoAm.mc.reg mP
theorem wmW : Gb.wm X0 W = write64 W 0x230130C8 0 := by
  show write64 W (DemoAm.C.da + 0x130C8) 0 = _; rw [DemoAm.da_]; rfl
theorem mcW : callM (Gb.wm X0 W) = Mc := by rw [wmW]; rfl
abbrev ac : UInt64 := 0x24000000
theorem acf : Gb.ac X0 mP = ac := by
  show acW (callM (Gb.wm X0 W)) X0.C.z.1 = _; rw [mcW]; exact ac_eq
theorem npf : Cf.np = 0 := by decide +kernel
theorem anf : ¬ Cf.anA := by unfold Rcx.anA; decide +kernel
theorem actf : ∀ k, k < 16 → Cf.act k → k = 1 := by decide +kernel
theorem lkf {w : UInt64} (h : Cf.Lk (fun _ => []) [] w) : farw DRg w = true := by
  have a1 : ∀ {k}, k < 16 → Cf.act k → ∀ {P : Nat → Prop}, P 1 → P k := fun hk a _ p => actf _ hk a ▸ p
  cases h with
  | xa hj => exact (by decide +kernel : ∀ j, j < 3 → farw DRg (Cf.xa j) = true) _ hj
  | r0 hk => exact (by decide +kernel : ∀ k, k < 16 → farw DRg (Cf.rw_ k 360) = true) _ hk
  | r1 hk a => exact a1 hk a (P := fun k => farw DRg (Cf.rw_ k 368) = true) (by decide +kernel)
  | r2 hk a => exact a1 hk a (P := fun k => farw DRg (Cf.rw_ k 376) = true) (by decide +kernel)
  | r3 hk a => exact a1 hk a (P := fun k => farw DRg (Cf.rw_ k 312) = true) (by decide +kernel)
  | w1 hk a => exact a1 hk a (P := fun k => farw DRg (268435600 + Cf.win k) = true) (by decide +kernel)
  | w3 hk a _ => exact a1 hk a (P := fun k => farw DRg (268435456 + (Cf.at_ (Cf.win k)).hb + 3160) = true) (by decide +kernel)
  | w4 hk a _ => exact a1 hk a (P := fun k => farw DRg (268435456 + (Cf.at_ (Cf.win k)).hb + 3168) = true) (by decide +kernel)
  | p0 hj => rw [npf] at hj; omega
  | p1 hj _ => rw [npf] at hj; omega
  | po hj _ _ _ => rw [npf] at hj; omega
  | ao h _ _ => exact absurd h anf
  | _ => decide +kernel
theorem sp_ge : 0x40000000 ≤ ((X0.t DemoAm.mc.reg).sp + 304).toNat - 304 := by decide +kernel
theorem rootsf {c : Nat} (h : Cf.D c) : (0x40000000 ≤ c) ∨ c ∈ rL := by
  rcases h with ⟨i, rfl, _⟩ | h | h
  · exact .inl (Nat.le_trans sp_ge (Nat.le_add_right _ _))
  · have h : Rw (callM (Gb.wm X0 W)) 0 c := h
    rw [mcW] at h
    exact .inr (List.mem_append_left _ (rw1 h))
  · refine .inr (List.mem_append_right _ (oth ?_))
    have h : (othAt G (callM (Gb.wm X0 W)) 0).Oth (fun _ => []) [] c := h
    rw [mcW] at h; exact h
theorem rfar : ∀ c ∈ rL, far DRg c = true ∧ far UR c = true := by decide +kernel
theorem awf : Cf.Aw Dg Ug (fun _ => []) [] where
  h y hy := by
    have : 0x30000000 ≤ y := by
      rcases hy with hy | hy | hy
      · have := hG hy; omega
      · have := inG hy; omega
      · have e : 0x30000000 ≤ Cf.sp - 16 := by decide +kernel
        exact Nat.le_trans e hy.1
    exact ⟨hiDg this, fun q => hiU this (inUg q)⟩
  k w hw i hi := wDg (lkf hw) hi
  ar i hi := by
    have e : arW Cf.M0 = 0x23013080 := by decide +kernel
    rw [e]
    by_cases c : i < 8
    · exact wDg (by decide +kernel) c
    · have := wDg (a := 0x23013088) (by decide +kernel) (i := i - 8) (by omega)
      have e : ∀ i, i < 16 → ¬ i < 8 → (0x23013080 + i.toUInt64 : UInt64) = 0x23013088 + (i - 8).toUInt64 := by decide +kernel
      rw [e i hi c]; exact this
  om o ho := by
    rcases ho with ⟨j, hj, _⟩ | ⟨h, _⟩
    · rw [npf] at hj; omega
    · exact absurd h anf
  d c hc i hi := (rootsf hc).elim (fun h => hiDg (by omega)) fun h => farDg (rfar c h).1 hi
  r c hc _ _ _ i hi := (rootsf hc).elim (fun h q => hiU (by omega) (inUg q)) fun h q => farU (rfar c h).2 hi (inUg q)
  w c hc i hi := by
    obtain ⟨j, hj, rfl⟩ := hc
    have := (by decide +kernel : ∀ j, j < 4 → 0x40000000 ≤ ((rcx gb.E gb.G (callNow X0.a (X0.t DemoAm.mc.reg).sp (X0.t DemoAm.mc.reg).K0 (Gb.mz X0 mP)) (callM (Gb.mz X0 mP).mem) X0.C.code X0.C.base X0.a (Gb.tm mP)).sw j).toNat) j hj
    generalize ((rcx gb.E gb.G (callNow X0.a (X0.t DemoAm.mc.reg).sp (X0.t DemoAm.mc.reg).K0 (Gb.mz X0 mP)) (callM (Gb.mz X0 mP).mem) X0.C.code X0.C.base X0.a (Gb.tm mP)).sw j).toNat = n at this ⊢
    exact hiUg (by omega)
theorem oef : @Rcx.Oe ⟨Dg, Ug, True⟩ Cf := @Rcx.Oe.mk ⟨Dg, Ug, True⟩ Cf (fun i hi _ hj => wDg ((by decide +kernel : ∀ i, i < 52 → farw DRg (Cf.ea i) = true) i hi) hj) fun i hi _ hj => wDg ((by decide +kernel : ∀ i, i < 5 → farw DRg (Cf.xa i) = true) i hi) hj
theorem osf : ∀ i, i < 31 → i ≠ 5 → ∀ j : Nat, j < 8 → ¬ Dg (Cf.sa ac i + j.toUInt64).toNat := fun i hi n _ hj => wDg ((by decide +kernel : ∀ i, i < 31 → i ≠ 5 → farw DRg (Cf.sa ac i) = true) i hi n) hj
theorem oFf : @Ow ⟨Dg, Ug, True⟩ (Cf.fa ac) 51 := fun i hi _ hj => wDg ((by decide +kernel : ∀ i, i < 51 → farw DRg (Cf.fa ac i) = true) i hi) hj
theorem umf : @Rcx.Um ⟨Dg, Ug, True⟩ Cf ac := @Rcx.Um.mk ⟨Dg, Ug, True⟩ Cf ac (fun i hi _ hj => wUg ((by decide +kernel : ∀ i, i < 8 → i = 6 ∨ i = 7 → farw UR (Cf.sa ac i) = true) i (by omega) hi) hj)
  (fun i hi _ hj => wUg ((by decide +kernel : ∀ i, i < 40 → farw UR (Cf.ea i) = true) i hi) hj)
  (fun i hi _ hj => wUg ((by decide +kernel : ∀ i, i < 44 → 10 ≤ i → farw UR (Cf.fa ac i) = true) i hi.2 hi.1) hj)
theorem o5f : ∀ y, Bw (Cf.sa ac 5) y → Dg y := fun y h => by
  have e : Cf.sa ac 5 = L.ad (.sh 1) := by decide +kernel
  rw [e] at h
  exact .inl ⟨1, by decide, h⟩
theorem cfgM {x : UInt64} (h : Cfg x) : Mc x.toNat = env.g x.toNat := by
  obtain ⟨r, hr, a, b⟩ := DemoSt.trC h
  have q : ∀ r ∈ DemoSt.TR.take 5, ∀ k, k < 24 → r.1 + k < r.2 → Mc (r.1 + k) = DemoSt.g (r.1 + k) := by decide +kernel
  have l : ∀ r ∈ DemoSt.TR.take 5, r.2 ≤ r.1 + 24 := by decide
  have := q r hr (x.toNat - r.1) (by have := l r hr; omega) (by omega)
  rw [show r.1 + (x.toNat - r.1) = x.toNat by omega] at this; exact this
/-- The thread's words before the collection are its own. -/
theorem hDg {y : Nat} (h : Dg y) : Tl.D y := fun ⟨i, hi, b⟩ => by
  have f := (by decide +kernel : ∀ i, i < 15 → farw DRg (Tl.w i) = true) i hi
  have := farDg (Bool.and_eq_true_iff.mp f).2 (i := y - (Tl.w i).toNat) (by unfold Bw at b; omega)
  rw [show (Tl.w i).toNat + (y - (Tl.w i).toNat) = y by unfold Bw at b; omega] at this; exact this h
theorem r0 : DemoAm.mc.reg 18 = 0x10000000 ∧ DemoAm.mc.reg 24 = 0x50000010 ∧ DemoAm.mc.reg 25 = 0x50000010 := by decide +kernel
/-- **What is asked when it has waited for all can be had.** -/
theorem rd : gb.Rd L X0 DemoAm.mc.reg mP where
  coll := by rw [show X0.a = 0x400400 from DemoAm.a_]; exact coll
  low := by rw [show X0.C.sp = 0x4007FED0 from spw]; decide +kernel
  top := by rw [show X0.C.sp = 0x4007FED0 from spw]; decide +kernel
  al := by rw [show X0.C.sp = 0x4007FED0 from spw]; decide
  cfg _ h := by show callM (Gb.wm X0 W) _ = _; rw [mcW]; exact cfgM h
  r25 := by rw [r0.2.2]; decide
  rs := by show ReadyS _ _ _ _ (callM (Gb.wm X0 W)) _ _; rw [mcW, r0.2.1]; exact ready
  ww := ⟨by rw [show X0.C.da = 0x23000000 from DemoAm.da_]; decide, fun _ h => .inl ⟨2, by decide, by rw [show X0.C.da = 0x23000000 from DemoAm.da_] at h; exact h⟩⟩
  ft := Rcx.Fits.all (by decide +kernel) fun _ => trivial
  aw := awf
  oe := oef
  os := by rw [acf]; exact osf
  o5 := by rw [acf]; exact o5f
  oF := by rw [acf]; exact oFf
  um := by rw [acf]; exact umf
  hD _ h := by
    have := hDg h; rw [← et] at this; exact this
  fl _ h := .inl h
  st _ h := .inr (.inr (.inl ⟨0, by decide, h⟩))
  rp j hj n _ _ := rest_prog hj n
/-- **And so whatever the registers are that are in the frame.** -/
theorem rdW {r : Nat → UInt64} {m : A} (hm : m.mem = W) (h1 : r 18 = 0x10000000) (h2 : r 24 = 0x50000010) (h3 : r 25 = 0x50000010) : gb.Rd L X0 r m := by
  have h := rd
  have hm : m.mem = mP.mem := hm
  have eC : gb.C X0 r m = gb.C X0 DemoAm.mc.reg mP := DemoCo.gbC_eq hm (h1.trans r0.1.symm) (h2.trans r0.2.1.symm) (h3.trans r0.2.2.symm)
  have ea : Gb.ac X0 m = Gb.ac X0 mP := by unfold Gb.ac; rw [hm]
  exact {
    coll := h.coll
    low := h.low
    top := h.top
    al := h.al
    cfg := by rw [hm]; exact h.cfg
    r25 := by rw [h3]; decide
    rs := by rw [hm, h2, ← r0.2.1]; exact h.rs
    ww := h.ww
    ft := by rw [eC]; exact h.ft
    aw := by rw [eC]; exact h.aw
    oe := by rw [eC]; exact h.oe
    os := by rw [eC, ea]; exact h.os
    o5 := by rw [eC, ea]; exact h.o5
    oF := by rw [eC, ea]; exact h.oF
    um := by rw [eC, ea]; exact h.um
    hD := h.hD
    fl := h.fl
    st := h.st
    rp := h.rp }
/-- **It is a call of the collector.** -/
theorem atW {r : Nat → UInt64} {m : A} (hm : m.mem = W) (h1 : r 18 = 0x10000000) (h3 : r 25 = 0x50000010) : AtGc gb.E X0.C.base X0.a (callM (Gb.wm X0 m.mem)) (r 24) X0.C.z.1 (Gb.m0 X0 r m) :=
  callNow_at (m := Gb.mz X0 m) (K0 := (X0.t r).K0) (by show read64 (Gb.wm X0 m.mem) (frA (UInt64.ofNat X0.C.sp) 27) = _; rw [hm, wmW]; decide +kernel) h1 rd.low rd.top (fun x hx => by show callM (Gb.wm X0 m.mem) _ = _; rw [hm]; exact rd.cfg x hx) rd.al
    (by refine ⟨0, ?_⟩; show (read64 (Gb.wm X0 m.mem) (frA (UInt64.ofNat X0.C.sp) 26)).toNat = _; rw [hm, wmW]; decide +kernel) (by show r 25 ≠ 0; rw [h3]; decide)
end DemoWt
end A64proof
