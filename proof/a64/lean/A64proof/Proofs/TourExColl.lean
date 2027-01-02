import A64proof.Proofs.TourEx

/-!
# What a whole run asks can be had, when the first thread has waited for all

Memory is as the way there leaves it: the frame, the thread's mark, the time and the count are in it.

* `ready`: `ReadyS` holds of it, by `ReadyS.next`, for of what that speaks of only words have changed that it asks nothing of.
* `rd`: **what is asked there** (`Gb.Rd`) holds.
* `tour1`, `asks1`, `collects`: all is in order there, what is asked of the next step holds, and the collection begins.
-/
namespace A64proof
open Mvmproof Gcr
/-- Where nobody waits it is memory as it is. -/
theorem Gcr.Gb.wm_id {X : Cll} {M : Nat → UInt8} (l : (X.C.da + 0x130C8).toNat + 8 ≤ 2 ^ 64) (h : read64 M (X.C.da + 0x130C8) = 0) : Gb.wm X M = M := by
  funext y
  by_cases b : Bw (X.C.da + 0x130C8) y
  · exact word_eq l ((read64_write64 _ _ _).trans h.symm) b
  · exact wr_out l b
namespace DemoAm
open DemoB (G geo inG hG)
open DemoSt (env s1 readyS1 alls TR oth rw1 act1 kpL koL kp ko an0 np0 kL xL hk hx ac_eq)
attribute [local instance] Gcr.anyLoc

/-- Memory without the flag and the count. -/
def Mc : Nat → UInt8 := callM W
/-- The heap and its marks are what they were. -/
theorem hi_same {y : Nat} (h : 0x50000000 ≤ y) : Mc y = s1.mem y := by
  have ha : acW s1.mem 0 = ac := ac_eq
  have Q := stops_of call readyS1 (code := code) (t := 0)
  rw [ha] at Q
  have b : ∀ {a : UInt64}, a.toNat + 8 ≤ 0x50000000 → ¬ Bw a y := fun h' b => by unfold Bw at b; omega
  have s : ∀ i, i < 8 → (C.sa ac i).toNat + 8 ≤ 0x50000000 := by decide +kernel
  have e : ∀ i, i < 40 → (C.ea i).toNat + 8 ≤ 0x50000000 := by decide +kernel
  show write64 (write64 (write64 (C.sK ac N 16) (C.sa ac 5) 0) 0x10000FC8 0) 0x10000EE0 0 y = _
  rw [wr_out (by decide) (b (by decide)), wr_out (by decide) (b (by decide)), wr_out (Q.ln 5 (by decide)) (b (s 5 (by decide)))]
  exact (Q.kK 16 y fun j hj => b (s j hj)).trans (Q.em.fr y fun i hi => b (e i hi))

theorem hk' : kws Mc 0 = kL := by
  have : useW Mc 0 = DemoSt.u := by
    have : useW Mc 0 = ⟨(useW Mc 0).rb, (useW Mc 0).cb, (useW Mc 0).cpu, (useW Mc 0).da⟩ := rfl
    rw [this, show (useW Mc 0).rb = 0x10000040 by dc, show (useW Mc 0).cb = 0x21000000 by dc, show (useW Mc 0).cpu = 0 by dc, show (useW Mc 0).da = 0x23000000 by dc]; rfl
  show kwL (useW Mc 0) 0 (hbW Mc 0) = _
  rw [this, show hbW Mc 0 = 0 by dc]; rfl
theorem kk : kws Mc 0 = kws s1.mem 0 := hk'.trans hk.symm
theorem hu : useW Mc 0 = useW s1.mem 0 := by
  have : ∀ {a b : Use}, a.rb = b.rb → a.cb = b.cb → a.cpu = b.cpu → a.da = b.da → a = b := fun {a b} h1 h2 h3 h4 => by cases a; cases b; subst h1 h2 h3 h4; rfl
  exact this (by dc) (by dc) (by dc) (by dc)
theorem ha' : acW Mc 0 = acW s1.mem 0 := by dc
theorem rwE (c : Nat) : Rw Mc 0 c ↔ Rw s1.mem 0 c := Rw_congr (by dc) (by rw [DemoSt.hb_eq]; exact alls (by dc)) c

theorem rdy' : Rdy env G Mc 0x50000010 0 :=
  have r := readyS1.toRdy
  { ok := geo
    kept := by
      have k := r.kept
      rw [DemoSt.va1] at k
      exact k.congr geo (fun y h => hi_same (by have := inG h; omega)) fun y h => hi_same (hG h).1
    mine := DemoSt.mine
    pb := r.pb
    b := r.b
    c := r.c
    lo := by dc
    ts := by dc
    hi := by dc
    te := by dc
    whB := .inr (by dc)
    cnt := by dc
    sn := by dc
    ft := by dc
    od := by dc
    old := by dc
    fc := by dc
    c88 := by dc
    sz := r.sz
    pos := r.pos
    te64 := r.te64
    cv := r.cv
    b7 := r.b7
    al := r.al
    tsp := r.tsp
    sb := by dc
    s0 := by dc
    s1 := r.s1
    s2 := r.s2
    s3 := r.s3
    stk := r.stk
    own := by rw [kk]; exact r.own
    kap := by rw [kk]; exact r.kap
    ap := by rw [kk]; exact r.ap
    rt := fun c h => by rw [kk]; exact r.rt c ((rwE c).mp h)
    d88 := r.d88
    fix := by rw [kk]; exact r.fix }

theorem kpE : ∀ w ∈ kpL, read64 Mc w = read64 s1.mem w := alls (by dc)
theorem sameP : SameP (othAt G Mc 0) (othAt G s1.mem 0) (fun _ => []) [] := ⟨congrArg Use.cpu hu, congrArg Use.da hu, fun w h => readyS1.kr hu ha' h (kpE w (kp h))⟩
theorem an' : ¬ (othAt G Mc 0).anA := fun ⟨_, a⟩ => by
  rw [sameP.tb, sameP.rp _ .bd, readyS1.band, readyS1.or_ hu ha' readyS1.i73 (by decide), ac_eq] at a
  exact a (by dc)
theorem asl : ∀ x ∈ asL (useW s1.mem 0).da, x.toNat + 8 ≤ 0x50000000 := by rw [DemoSt.u_eq]; exact alls (by decide)
/-- **The program has brought about all that is asked**, and the way there has left it so. -/
theorem ready : ReadyS env G (fun _ => []) [] Mc 0x50000010 0 :=
  readyS1.next rdy' rfl (fun _ => id) hu ha' (by dc) (by dc) (by dc) sameP (fun y h1 h2 _ => bitAt_agree (B := G.toBm) true h1 h2 fun a h => by
      have : 0x58000000 ≤ a := (inG h).1
      have e : ∀ {M : Nat → UInt8}, (othAt G M 0).M0 = asM (useW M 0).da (acW M 0) M := rfl
      rw [e, e, hu, ha']
      have o : ∀ x ∈ asL (useW s1.mem 0).da, ¬ Bw x a := fun x hx b => by have := asl x hx; unfold Bw at b; omega
      have l' : ∀ x ∈ asL (useW s1.mem 0).da, x.toNat + 8 ≤ 2 ^ 64 := fun x hx => Nat.le_trans (asl x hx) (by decide)
      rw [asM_off l' o, asM_off l' o]; exact hi_same (by omega))
    (by rw [ite_eq_right (by dc)]; rfl) (fun h => absurd h an') (fun h => absurd h an') (by rw [kk]; exact readyS1.xap) (fun c h => by rw [kk]; exact readyS1.rO c h) fun c h => readyS1.rX c (.inl ((rwE c).mp h))

/-! ## What is asked there -/

/-- The collection, as if it had been called there. -/
abbrev Cf : Rcx := nowC gb.E gb.G gb.PL gb.AL (Gb.tm m1) (X.t mc.reg) X.C.code X.C.base X.a { m1 with tp := X.C.z.1, q := X.C.z.2 }
/-- Nobody waits for the flag. -/
theorem wmW : Gb.wm X W = W := Gb.wm_id (by decide +kernel) (by decide +kernel)
theorem Ce : gb.C X mc.reg m1 = Cf := by unfold Gb.C Gb.mz; rw [show Gb.wm X m1.mem = m1.mem from wmW]
theorem npf : Cf.np = 0 := by decide +kernel
theorem anf : ¬ Cf.anA := by unfold Rcx.anA; decide +kernel
theorem actf : ∀ k, k < 16 → Cf.act k → k = 1 := by decide +kernel
theorem lkf {w : UInt64} (h : Cf.Lk (fun _ => []) [] w) : farw DR w = true := by
  have a1 : ∀ {k}, k < 16 → Cf.act k → ∀ {P : Nat → Prop}, P 1 → P k := fun hk a _ p => actf _ hk a ▸ p
  cases h with
  | xa hj => exact (by decide +kernel : ∀ j, j < 3 → farw DR (Cf.xa j) = true) _ hj
  | r0 hk => exact (by decide +kernel : ∀ k, k < 16 → farw DR (Cf.rw_ k 360) = true) _ hk
  | r1 hk a => exact a1 hk a (P := fun k => farw DR (Cf.rw_ k 368) = true) (by decide +kernel)
  | r2 hk a => exact a1 hk a (P := fun k => farw DR (Cf.rw_ k 376) = true) (by decide +kernel)
  | r3 hk a => exact a1 hk a (P := fun k => farw DR (Cf.rw_ k 312) = true) (by decide +kernel)
  | w1 hk a => exact a1 hk a (P := fun k => farw DR (268435600 + Cf.win k) = true) (by decide +kernel)
  | w3 hk a _ => exact a1 hk a (P := fun k => farw DR (268435456 + (Cf.at_ (Cf.win k)).hb + 3160) = true) (by decide +kernel)
  | w4 hk a _ => exact a1 hk a (P := fun k => farw DR (268435456 + (Cf.at_ (Cf.win k)).hb + 3168) = true) (by decide +kernel)
  | p0 hj => rw [npf] at hj; omega
  | p1 hj _ => rw [npf] at hj; omega
  | po hj _ _ _ => rw [npf] at hj; omega
  | ao h _ _ => exact absurd h anf
  | _ => decide +kernel
theorem rootsf {c : Nat} (h : Cf.D c) : (0x40000000 ≤ c) ∨ c ∈ DemoSt.rL := by
  rcases h with ⟨i, rfl, _⟩ | h | h
  · refine .inl ?_
    have : 0x40000000 ≤ ((X.t mc.reg).sp + 304).toNat - 304 := by decide +kernel
    exact Nat.le_trans this (Nat.le_add_right _ _)
  · exact .inr (List.mem_append_left _ (rw1 ((rwE c).mp h)))
  · refine .inr (List.mem_append_right _ (oth ?_))
    have e := sameP.oth (fun _ _ _ _ h => by cases h) c
    rcases or_assoc.mpr h with h | ⟨h, -⟩
    · exact or_assoc.mp (.inl (e.mp h))
    · exact absurd h an'
theorem awf : Cf.Aw D U (fun _ => []) [] where
  h y hy := by
    have : 0x30000000 ≤ y := by
      rcases hy with hy | hy | hy
      · have := hG hy; omega
      · have := inG hy; omega
      · have e : 0x30000000 ≤ Cf.sp - 16 := by decide +kernel
        exact Nat.le_trans e hy.1
    exact ⟨hiD this, hiU this⟩
  k w hw i hi := wD (lkf hw) hi
  ar i hi := by
    have e : arW Cf.M0 = 0x23013080 := by decide +kernel
    rw [e]
    by_cases c : i < 8
    · exact wD (by decide +kernel) c
    · have := wD (a := 0x23013088) (by decide +kernel) (i := i - 8) (by omega)
      have e : ∀ i, i < 16 → ¬ i < 8 → (0x23013080 + i.toUInt64 : UInt64) = 0x23013088 + (i - 8).toUInt64 := by decide +kernel
      rw [e i hi c]; exact this
  om o ho := by
    rcases ho with ⟨j, hj, _⟩ | ⟨h, _⟩
    · rw [npf] at hj; omega
    · exact absurd h anf
  d c hc i hi := (rootsf hc).elim (fun h => hiD (by omega)) fun h => farD (rfar c h).1 hi
  r c hc _ _ _ i hi := (rootsf hc).elim (fun h => hiU (by omega)) fun h => farU (rfar c h).2 hi
  w c hc i hi := by
    obtain ⟨j, hj, rfl⟩ := hc
    have := (by decide +kernel : ∀ j, j < 4 → 0x40000000 ≤ (Cf.sw j).toNat) j hj
    exact hiU (Nat.le_trans (Nat.le_trans (by decide) this) (Nat.le_add_right _ _))
theorem acf : Gb.ac X m1 = ac := (show acW (callM (Gb.wm X W)) 0 = acW (callM W) 0 by rw [wmW]).trans (ha'.trans ac_eq)
theorem oef : @Rcx.Oe ⟨D, U, True⟩ Cf := @Rcx.Oe.mk ⟨D, U, True⟩ Cf (fun i hi _ hj => wD ((by decide +kernel : ∀ i, i < 52 → farw DR (Cf.ea i) = true) i hi) hj) fun i hi _ hj => wD ((by decide +kernel : ∀ i, i < 5 → farw DR (Cf.xa i) = true) i hi) hj
theorem osf : ∀ i, i < 31 → i ≠ 5 → ∀ j : Nat, j < 8 → ¬ D (Cf.sa ac i + j.toUInt64).toNat := fun i hi n _ hj => wD ((by decide +kernel : ∀ i, i < 31 → i ≠ 5 → farw DR (Cf.sa ac i) = true) i hi n) hj
theorem oFf : @Ow ⟨D, U, True⟩ (Cf.fa ac) 51 := fun i hi _ hj => wD ((by decide +kernel : ∀ i, i < 51 → farw DR (Cf.fa ac i) = true) i hi) hj
theorem umf : @Rcx.Um ⟨D, U, True⟩ Cf ac := @Rcx.Um.mk ⟨D, U, True⟩ Cf ac (fun i hi _ hj => wU ((by decide +kernel : ∀ i, i < 8 → i = 6 ∨ i = 7 → farw UR (Cf.sa ac i) = true) i (by omega) hi) hj)
  (fun i hi _ hj => wU ((by decide +kernel : ∀ i, i < 40 → farw UR (Cf.ea i) = true) i hi) hj)
  (fun i hi _ hj => wU ((by decide +kernel : ∀ i, i < 44 → 10 ≤ i → farw UR (Cf.fa ac i) = true) i hi.2 hi.1) hj)
theorem o5f : ∀ y, Bw (Cf.sa ac 5) y → D y := fun y h => by
  have e : Cf.sa ac 5 = L.ad (.sh 1) := by decide +kernel
  rw [e] at h
  exact .inl ⟨1, by decide, h⟩
theorem cfgM {x : UInt64} (h : Cfg x) : Mc x.toNat = env.g x.toNat := by
  obtain ⟨r, hr, a, b⟩ := DemoSt.trC h
  have q : ∀ r ∈ TR.take 5, ∀ k, k < 24 → r.1 + k < r.2 → Mc (r.1 + k) = DemoSt.g (r.1 + k) := by decide +kernel
  have l : ∀ r ∈ TR.take 5, r.2 ≤ r.1 + 24 := by decide
  have := q r hr (x.toNat - r.1) (by have := l r hr; omega) (by omega)
  rw [show r.1 + (x.toNat - r.1) = x.toNat by omega] at this; exact this

/-- **What is asked when it has waited for all can be had.** -/
theorem rd : gb.Rd L X mc.reg m1 where
  coll := by rw [a_]; exact coll
  low := by decide +kernel
  top := by decide +kernel
  al := by decide +kernel
  cfg _ h := by show callM (Gb.wm X W) _ = _; rw [wmW]; exact cfgM h
  r25 := by decide +kernel
  rs := by show ReadyS _ _ _ _ (callM (Gb.wm X W)) _ _; rw [wmW]; exact ready
  ww := ⟨by decide +kernel, fun _ h => .inl ⟨2, by decide, h⟩⟩
  ft := by rw [Ce]; exact Rcx.Fits.all (by decide +kernel) fun _ => trivial
  aw := by rw [Ce]; exact awf
  oe := by rw [Ce]; exact oef
  os := by rw [Ce, acf]; exact osf
  o5 := by rw [Ce, acf]; exact o5f
  oF := by rw [Ce, acf]; exact oFf
  um := by rw [Ce, acf]; exact umf
  hD _ h := by rw [Xt]; exact hD h
  fl _ h := .inl h
  st _ h := .inr (.inr (.inl ⟨0, by decide, h⟩))
  rp j hj n _ _ := rest_prog hj n

/-! ## And the collection begins -/

/-- The first thread has the flag, and has looked at all records; the second one sleeps. -/
def x1 : Tst := ⟨.flag X m2 mc.reg, s, R, fun j => if j = 0 then 1 else 0, []⟩
theorem frm : ∀ n, n < 28 → n ≠ 16 → read64 W (C.ea n) = m2.rs (frO.getD n 0) := by decide +kernel
/-- **All is in order there.** -/
theorem tour1 {κ : Nat → Ans} : Tour L 0 κ x1 w where
  reach := reach
  all := all
  at_ := ⟨⟨rfl, okX, here⟩, by show Rl.tk T = _; rw [Xt], frm, by decide +kernel, rfl⟩
  rest := ⟨fun j _ n => by show (R j).Ot; unfold R; rw [ite_eq_right n]; trivial, fun j _ n _ => ite_eq_right n⟩
  tal _ := ⟨by decide +kernel, 0, by decide +kernel⟩
  hist _ h := by cases h
/-- **What is asked of the next step holds**, whatever it is. -/
theorem asks1 {w' : Ws} : Asks L 0 Z x1 w 0 w' :=
  .way nofun (fun _ h => absurd (by decide +kernel : s.flag = some 0) h.2) fun _ _ _ h _ => by
    cases h
    exact ⟨rd, fun j hj n => by show AtRest L D U j (R j) _; unfold R; rw [ite_eq_right n]; exact rest_prog hj n, by decide +kernel⟩
/-- **So the collection begins**, of the heap and with all roots; or the thread has made a step on the way there. -/
theorem collects {κ : Nat → Ans} (hκ : ∀ j M, (κ j).put M = M) {w' : Ws} (o : w.Own κ L 0 w') : St L 0 κ Z x1 w w' ∨ Gon L 0 κ Z x1 w fun p => ∃ n, p = .coll X m2 mc.reg gb (w.m 0) n (w.lg 0) :=
  Tour.sFlag ok hκ nshA tour1 o asks1
end DemoAm
end A64proof
