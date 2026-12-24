import Mvmproof.Proofs.CoStart

/-!
# A memory that meets what is asked

The theorems about coroutines ask a lot of memory and of the layout.  Here is one that has it all: the main computation and one
coroutine made and not yet entered, the control page laid out as `net/hosted-coroutines.lisp` has it.  So what they ask is not
contradictory.
-/
namespace Mvmproof.Co.Ex
open Mvmproof Mvmproof.Co

/-- The control page, the thread page, the windows' base, the coroutine's stack top. -/
def CA : Nat := 0x31000000
def PG : Nat := 0x32000000
def T1 : Nat := 0x50010000
def fs1 : UInt64 := 0xFFFF0008000
def G : Gc where
  c := UInt64.ofNat (2 * CA)
  pg := UInt64.ofNat (2 * PG)
  win := 0x100000000000
  top x := if x = 2 then UInt64.ofNat T1 else 0

def Y : Lay Bool where
  lo j := if j then 0x50000000 else 0x60000000
  hi j := if j then 0x50010008 else 0x60020000
  fs j := if j then fs1 else 0
  tab _ := False

/-- In one of the ranges (start, length). -/
def Rng (l : List (Nat × Nat)) (n : Nat) : Prop := ∃ r ∈ l, r.1 ≤ n ∧ n < r.1 + r.2
def rng (l : List (Nat × Nat)) (n : Nat) : Bool := l.any fun r => Nat.ble r.1 n && Nat.blt n (r.1 + r.2)
theorem rng_iff {l : List (Nat × Nat)} {n : Nat} : rng l n = true ↔ Rng l n := by
  unfold rng Rng
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r, h, h'⟩; rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h'; exact ⟨r, h, h'⟩
  · rintro ⟨r, h, h'⟩; exact ⟨r, h, by rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; exact h'⟩

/-- No range of the one meets one of the other. -/
def apart (l l' : List (Nat × Nat)) : Bool := l.all fun r => l'.all fun s => Nat.ble (r.1 + r.2) s.1 || Nat.ble (s.1 + s.2) r.1
theorem Rng.apart {l l' : List (Nat × Nat)} {n : Nat} (h : Rng l n) (ha : apart l l' = true) : ¬ Rng l' n := by
  rintro ⟨s, hs, s1, s2⟩
  obtain ⟨r, hr, r1, r2⟩ := h
  have := List.all_eq_true.mp (List.all_eq_true.mp ha r hr) s hs
  rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at this
  omega

/-- The words a switch writes. -/
def vr : List (Nat × Nat) := [(CA + 8, 8), (CA + 0x100, 64 * 64), (CA + 0x1400, 64 * 48), (CA + 0x2800, 64 * 8), (CA + 0x2A00, 64 * 8), (PG + 78200, 8), (PG + 78136, 8), (0x10000058, 8), (0x10000FC0, 8), (0x30000018, 8)]
/-- The calling convention's words in the window at `b`; the handler frames there. -/
def cr (b : Nat) : List (Nat × Nat) := [(b + 0x10000150, 4), (b + 0x10000090, 8)]
def hr (b : Nat) : List (Nat × Nat) := [(b + 0x10000180, 32), (b + 0x10000400, 8), (b + 0x10000C10, 32), (b + 0x10001000, 0x4000)]
def tr : List (Nat × Nat) := [(0x50000000, 0x10008), (0x60000000, 0x20000)] ++ hr 0 ++ hr fs1.toNat

theorem sub_in {x b : UInt64} {lo hi : Nat} (h : b.toNat + hi ≤ 2 ^ 64) : (lo ≤ (x - b).toNat ∧ (x - b).toNat < hi) ↔ (b.toNat + lo ≤ x.toNat ∧ x.toNat < b.toNat + hi) := by
  have h1 := toNat_lt64 x; have h2 := toNat_lt64 b
  rw [UInt64.toNat_sub]; omega

theorem cc_iff {j : Bool} {y : UInt64} : CcW (Y.fs j) y ↔ Rng (cr (Y.fs j).toNat) y.toNat := by
  unfold CcW Rng cr
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  cases j
  · have a := sub_in (x := y) (b := Y.fs false + nargsA) (lo := 0) (hi := 4) (by decide)
    have b := sub_in (x := y) (b := Y.fs false + mvA) (lo := 0) (hi := 8) (by decide)
    simp only [show (Y.fs false + nargsA).toNat = 0x10000150 from rfl, show (Y.fs false + mvA).toNat = 0x10000090 from rfl, show (Y.fs false).toNat = 0 from rfl] at a b ⊢
    omega
  · have a := sub_in (x := y) (b := Y.fs true + nargsA) (lo := 0) (hi := 4) (by decide)
    have b := sub_in (x := y) (b := Y.fs true + mvA) (lo := 0) (hi := 8) (by decide)
    simp only [show (Y.fs true + nargsA).toNat = 0xFFFF0008000 + 0x10000150 from rfl, show (Y.fs true + mvA).toNat = 0xFFFF0008000 + 0x10000090 from rfl, show (Y.fs true).toNat = 0xFFFF0008000 from rfl] at a b ⊢
    omega

theorem win_iff {j : Bool} {y : UInt64} : Y.win j y ↔ Rng (hr (Y.fs j).toNat) y.toNat := by
  unfold Lay.win hByte Rng hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  have h : (Y.fs j).toNat + 0x10005000 ≤ 2 ^ 64 := by cases j <;> decide
  have a := sub_in (x := y) (b := Y.fs j) (lo := 0x10000180) (hi := 0x100001A0) (by omega)
  have b := sub_in (x := y) (b := Y.fs j) (lo := 0x10000400) (hi := 0x10000408) (by omega)
  have c := sub_in (x := y) (b := Y.fs j) (lo := 0x10000C10) (hi := 0x10000C30) (by omega)
  have d := sub_in (x := y) (b := Y.fs j) (lo := 0x10001000) (hi := 0x10005000) (by omega)
  omega

theorem O_iff {y : UInt64} : Y.O y ↔ ¬ Rng tr y.toNat := by
  unfold Lay.O Lay.T Lay.own
  refine not_congr ?_
  rw [Bool.exists_bool, win_iff, win_iff]
  unfold Lay.stk tr Rng
  simp only [List.mem_append, or_and_right, exists_or, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Y, false_or, ite_true, Bool.false_eq_true, ite_false]
  constructor
  · rintro ((h | h) | (h | h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inl (.inl (.inl h))
    · exact .inr h
  · rintro (((h | h) | h) | h)
    · exact .inr (.inl h)
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)

/-- What the two know of the globals: main has no binding stack, the coroutine its own. -/
def gp (j : Bool) : Gp := { md := if j then 2 else 0, cv := 0x20000009, c1 := 0x30000001, c2 := 0x30000011, wf := 0x66000000 }

/-- The two together.  The coroutine, when entered, counts on main being there to go back to, and having been the one that entered it. -/
def S (gc : Bool) : Sys Bool where
  Y := Y
  gc := gc
  G := G
  gs := 0x21000000
  id j := if j then 2 else 0
  gp := gp
  c2 := 0x30000011
  V y := Rng vr y.toNat
  Q j M := j = true → readZ M (G.state 0) 8 = 2 ∧ readZ M (G.last 2) 8 = 0

/-- Where `*co-value*`'s bucket is. -/
def bk : UInt64 := 0x50100089 + shlW (kvMix &&& (shlW (shrW 0x100032 8) 1 - 2)) 2 + 7

/-- The words of memory that are not 0: address, value. -/
def ws : List (Nat × Nat) :=
  [(0x10000DB8, 1), (0x10000FF8, 1), (0x10000FA0, 0x20000009), (0x20000000, 0x4000 * 256 + 0x32), (0x20000009 + 3191, 0x30000001), (0x20000009 + 3207, 0x30000011),
   (0x30000000, 354152202), (0x30000008, 2 * CA), (0x30000010, 512458890), (0x30000018, 0xDEAD0001),
   (0x10000DA8, PG), (0x10000040, 0x40000000), (0x10000050, 0x10000000),
   -- the control page: started, the windows, main's state and the coroutine's, its stack top; its save area
   (CA, 1), (CA + 0x20, 0x100000000000), (CA + 0x2800, 2), (CA + 0x2808, 1), (CA + 0x2408, T1), (CA + 0x140, T1), (CA + 0x168, 0x7000),
   -- the coroutine's window
   (fs1.toNat + 0x10000C30, fs1.toNat), (fs1.toNat + 0x10000C60, 0x65000000), (fs1.toNat + 0x10000C70, 0x66000000),
   -- the globals table
   (0x10000080, 0x50100001), (0x50100008, 0x50100011), (0x50100018, 0x50100021), (0x50100028, 0x50100031), (0x50100038, 0x50100041), (0x50100048, 0x50100051), (0x50100058, 0x50100061),
   (0x50100060, 0x50100071), (0x50100070, 0x50100089), (0x50100080, 4096 * 256 + 0x32), (bk.toNat, 0x51000001),
   -- the bucket: another symbol's cell, then `*co-value*`'s
   (0x51000000, 0x51000021), (0x51000008, 0x51000011), (0x51000010, 0x30000011), (0x51000018, 0xDEAD0001), (0x51000020, 154), (0x51000028, 0)]

def look : List (Nat × Nat) → Nat → UInt8
  | [], _ => 0
  | (a, v) :: l, x => if Nat.ble a x && Nat.blt x (a + 8) then UInt8.ofNat (v / 256 ^ (x - a)) else look l x
def M0 : Nat → UInt8 := look ws

/-- `n` bytes at `a`: the program's, nobody's calling convention's, not a switch's. -/
def good (a : UInt64) (n : Nat) (v : UInt64) : Bool :=
  (List.range n).all (fun i => let y := (a + i.toUInt64).toNat; !rng tr y && !rng (cr 0) y && !rng (cr fs1.toNat) y && !rng vr y) && readZ M0 a n == v

theorem ncc {j : Bool} {y : UInt64} (h0 : ¬ Rng (cr 0) y.toNat) (h1 : ¬ Rng (cr fs1.toNat) y.toNat) : ¬ CcW (Y.fs j) y := by
  rw [cc_iff]; cases j <;> assumption

theorem good_ok {gc : Bool} {i j : Bool} {κ : Nat → Ans} {a : UInt64} {n : Nat} {v : UInt64} (h : good a n v = true) : Wd (Y.env i κ) ((S gc).W j) (Y.fs j) M0 a n v := by
  unfold good at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun k hk => ?_, by simpa using h.2⟩
  have := h.1 k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, rng_iff] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  refine ⟨Lay.env_O.mpr (O_iff.mpr h1), ncc h2 h3, fun h => ?_⟩
  rcases h.1 with h | ⟨k, h⟩
  · exact h4 h
  · exact ncc h2 h3 h

theorem rng_of {l : List (Nat × Nat)} {a : UInt64} {r : Nat × Nat} (h : r ∈ l) {m : Nat} (ha : IsAt a m) (h1 : r.1 ≤ m ∧ m + 8 ≤ r.1 + r.2) (h2 : m + 8 ≤ 2 ^ 64) : In8 (fun y => Rng l y.toNat) a := by
  intro i hi
  have e := ha.eq
  have hi' : i.toUInt64.toNat = i := by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have := nt_add (a := a) (b := i.toUInt64) (by omega)
  exact ⟨r, h, by omega, by omega⟩

theorem ctl_ok : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48 := by decide
theorem c_half : G.c.toNat / 2 = CA := by decide

theorem sw_ok : WSw (fun y => Rng vr y.toNat) G where
  cur := rng_of (r := (CA + 8, 8)) (by simp [vr]) (m := CA + 8) ⟨by decide⟩ (by decide) (by decide)
  rtop := rng_of (r := (PG + 78200, 8)) (by simp [vr]) (m := PG + 78200) ⟨by decide⟩ (by decide) (by decide)
  rwin := rng_of (r := (PG + 78136, 8)) (by simp [vr]) (m := PG + 78136) ⟨by decide⟩ (by decide) (by decide)
  mtop := rng_of (r := (0x10000058, 8)) (by simp [vr]) (m := 0x10000058) ⟨by decide⟩ (by decide) (by decide)
  lock := rng_of (r := (0x10000FC0, 8)) (by simp [vr]) (m := 0x10000FC0) ⟨by decide⟩ (by decide) (by decide)
  last x hx := by
    obtain ⟨-, -, -, -, b, -⟩ := cpAt ctl_ok hx
    have := hx.2; rw [c_half] at b
    exact rng_of (r := (CA + 0x2A00, 64 * 8)) (by simp [vr]) b (by dsimp only; omega) (by unfold CA; omega)
  state x hx := by
    obtain ⟨-, -, -, -, -, b, -⟩ := cpAt ctl_ok hx
    have := hx.2; rw [c_half] at b
    exact rng_of (r := (CA + 0x2800, 64 * 8)) (by simp [vr]) b (by dsimp only; omega) (by unfold CA; omega)
  save x hx o ho := by
    obtain ⟨b1, b2, b3, b4, -⟩ := cpAt ctl_ok hx
    have := hx.2; rw [c_half] at b1 b2 b3 b4
    have k : ∀ {a : UInt64} {m : Nat}, IsAt a m → CA + 0x100 ≤ m ∧ m + 8 ≤ CA + 0x100 + 64 * 64 → In8 (fun y => Rng vr y.toNat) a := fun h h' =>
      rng_of (r := (CA + 0x100, 64 * 64)) (by simp [vr]) h h' (by unfold CA at h'; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · rw [UInt64.add_zero]; exact k b1 (by omega)
    · exact k b2 (by omega)
    · exact k b3 (by omega)
    · exact k b4 (by omega)
  scan x hx := by
    obtain ⟨-, -, -, -, -, -, -, b1, b2, b3, b4, b5⟩ := cpAt ctl_ok hx
    have := hx.2; rw [c_half] at b1 b2 b3 b4 b5
    have k : ∀ {a : UInt64} {m : Nat}, IsAt a m → CA + 0x1400 ≤ m ∧ m + 8 ≤ CA + 0x1400 + 64 * 48 → In8 (fun y => Rng vr y.toNat) a := fun h h' =>
      rng_of (r := (CA + 0x1400, 64 * 48)) (by simp [vr]) h h' (by unfold CA at h'; omega)
    refine ⟨k b1 (by omega), fun o ho => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · exact k b2 (by omega)
    · exact k b3 (by omega)
    · exact k b4 (by omega)
    · exact k b5 (by omega)

theorem clr_ok : Clr G 0x30000011 := by
  have a : G.rtop.toNat = 0x32013178 := by decide
  have b : G.rwin.toNat = 0x32013138 := by decide
  have c : mtop.toNat = 0x10000058 := by decide
  have d : schedLock.toNat = 0x10000FC0 := by decide
  have e : ((0x30000011 : UInt64) + 7).toNat = 0x30000018 := by decide
  have f : G.c.toNat / 2 = 0x31000000 := c_half
  constructor <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, a, b, c, d, e, f] <;> omega

theorem S_ok {gc : Bool} : (S gc).Ok where
  id j := by cases j <;> exact ⟨by decide +kernel +revert, by decide +kernel +revert⟩
  inj {j k} h := by cases j <;> cases k <;> first | rfl | exact absurd h (by decide +kernel +revert)
  fs j := by cases j <;> decide +kernel +revert
  c2 _ := rfl
  O {y} h := by
    have h : Rng vr y.toNat := h
    exact ⟨O_iff.mpr (h.apart (by decide)), fun k hk => by have hk : CcW (Y.fs k) y := hk; rw [cc_iff] at hk; cases k <;> exact h.apart (by decide) hk⟩
  sw := sw_ok
  v2 := rng_of (r := (0x30000018, 8)) (by simp [vr]) (m := 0x30000018) ⟨by decide +kernel +revert⟩ (by decide) (by decide)
  ctl := ctl_ok
  clr := clr_ok
  Q h _ q e := ⟨(In8.rd (sw_ok.state 0 ⟨by decide, by decide⟩) fun y hy => h y (O_iff.mpr (hy.apart (by decide)))).symm.trans (q e).1,
    (In8.rd (sw_ok.last 2 ⟨by decide, by decide⟩) fun y hy => h y (O_iff.mpr (hy.apart (by decide)))).symm.trans (q e).2⟩

/-- VA, inside region 0. -/
def va0 : UInt64 := 0x41000000

theorem W_near {gc : Bool} {j : Bool} {y : UInt64} (h : (S gc).W j y) : Rng (vr ++ cr 0 ++ cr fs1.toNat) y.toNat := by
  have ap : ∀ {l l' : List (Nat × Nat)} {n : Nat}, Rng l n ∨ Rng l' n → Rng (l ++ l') n := fun h => by
    rcases h with ⟨r, a, b⟩ | ⟨r, a, b⟩
    · exact ⟨r, List.mem_append_left _ a, b⟩
    · exact ⟨r, List.mem_append_right _ a, b⟩
  rcases h.1 with h | ⟨k, h⟩
  · exact ap (.inl (ap (.inl h)))
  · have h : CcW (Y.fs k) y := h
    rw [cc_iff] at h
    cases k
    · exact ap (.inl (ap (.inr h)))
    · exact ap (.inr h)


theorem _root_.Mvmproof.Co.WSw.mono {W W' : UInt64 → Prop} {G : Gc} (h : WSw W G) (m : ∀ y, W y → W' y) : WSw W' G where
  cur i hi := m _ (h.cur i hi)
  last x hx i hi := m _ (h.last x hx i hi)
  save x hx o ho i hi := m _ (h.save x hx o ho i hi)
  state x hx i hi := m _ (h.state x hx i hi)
  scan x hx := ⟨fun i hi => m _ ((h.scan x hx).1 i hi), fun o ho i hi => m _ ((h.scan x hx).2 o ho i hi)⟩
  rtop i hi := m _ (h.rtop i hi)
  rwin i hi := m _ (h.rwin i hi)
  mtop i hi := m _ (h.mtop i hi)
  lock i hi := m _ (h.lock i hi)

/-- **The invariant holds.** -/
theorem all_ok {gc : Bool} : (S gc).All M0 va0 := by
  intro k i κ
  have g : ∀ {a n v}, good a n v = true → Wd (Y.env i κ) ((S gc).W k) (Y.fs k) M0 a n v := good_ok
  have car : ∀ {a v}, a ≠ nilWord ∧ a &&& 15 = 1 ∧ good (a - 1) 8 v = true → Car (Y.env i κ) ((S gc).W k) (Y.fs k) M0 a v := fun h => ⟨h.1, h.2.1, g h.2.2⟩
  have cdr : ∀ {a v}, a ≠ nilWord ∧ a &&& 15 = 1 ∧ good (a + 7) 8 v = true → Cdr (Y.env i κ) ((S gc).W k) (Y.fs k) M0 a v := fun h => ⟨h.1, h.2.1, g h.2.2⟩
  have cO : ∀ {j : Bool} {y : UInt64}, CcW (Y.fs j) y → Y.O y := fun {j y} h => by
    rw [cc_iff] at h; rw [O_iff]
    cases j <;> exact h.apart (by decide)
  show GA (Y.env i κ) gc ((S gc).W k) G (gp k) ⟨Y.fs k, 0x21000000⟩ M0 va0
  have cell : ∀ {o k' c}, good ((gp k).cv + o) 8 c = true ∧ c ≠ nilWord ∧ c &&& 15 = 1 ∧ good (c - 1) 8 k' = true → Cell (Y.env i κ) ((S gc).W k) (gp k) (Y.fs k) M0 o k' c :=
    fun h => ⟨g h.1, h.2.1, h.2.2.1, g h.2.2.2⟩
  have hc : (gp k).cv = 0x20000009 ∧ (gp k).c1 = 0x30000001 ∧ (gp k).c2 = 0x30000011 := ⟨rfl, rfl, rfl⟩
  have arm : ∃ v, v ≠ 0 ∧ Wd (Y.env i κ) ((S gc).W k) (Y.fs k) M0 268438968 4 v := ⟨1, by decide, g (by decide +kernel)⟩
  have tab : Tab (Y.env i κ) ((S gc).W k) (Y.fs k) M0 0x30000011 :=
    ⟨⟨0x50100001, 0x50100011, 0x50100021, 0x50100031, 0x50100041, 0x50100051, 0x50100061, 0x50100071, 0x50100089, 0x100032, 0x51000001, g (by decide +kernel), cdr (by decide +kernel), cdr (by decide +kernel),
      cdr (by decide +kernel), cdr (by decide +kernel), cdr (by decide +kernel), cdr (by decide +kernel), car (by decide +kernel), car (by decide +kernel), by decide, by decide, by decide, g (by decide +kernel),
      by decide, by decide, g (by decide +kernel),
      .next (e := 0x51000021) (k := 154) (d := 0x51000011) (car (by decide +kernel)) (car (by decide +kernel)) (by decide) (cdr (by decide +kernel)) (.hit (car (by decide +kernel)))⟩, g (by decide +kernel)⟩
  have me : GMain (Y.env i κ) ((S gc).W k) (gp k) (Y.fs k) M0 ∨ GCo (Y.env i κ) ((S gc).W k) (gp k) (Y.fs k) M0 := by
    cases k
    · exact .inl ⟨g (by decide +kernel), .inl ⟨rfl, g (by decide +kernel)⟩⟩
    · exact .inr ⟨rfl, by decide, by decide, g (by decide +kernel), ⟨0x65000000, by decide, g (by decide +kernel)⟩, g (by decide +kernel), by decide, g (by decide +kernel), g (by decide +kernel)⟩
  have gs0 : Wd (Y.env i κ) ((S gc).W k) (Y.fs k) M0 (0x21000000 + 16) 8 0 := g (by decide +kernel)
  refine ⟨⟨arm, g (v := 0x20000009) (by decide +kernel), (by rw [hc.1]; decide), ⟨0x400032, g (a := 0x20000009 - 9) (by decide +kernel), by decide, by decide⟩,
    cell (o := 3191) (k' := kc) (c := 0x30000001) ⟨show good (0x20000009 + 3191) 8 0x30000001 = true by decide +kernel, by decide, by decide, by decide +kernel⟩, g (a := 0x30000001 + 7) (by decide +kernel),
    cell (o := 3207) (k' := kv) (c := 0x30000011) ⟨show good (0x20000009 + 3207) 8 0x30000011 = true by decide +kernel, by decide, by decide, by decide +kernel⟩,
    fun i hi => S_ok.VW (S_ok.v2 i hi), me, fun y hy => ⟨Lay.env_O.mpr ?_, hy.2, fun _ c hc => ?_⟩, fun _ M' hM v => ?_, ctl_ok, g (by decide +kernel), tab, ⟨g (by decide +kernel), by decide, by decide⟩,
    fun x h1 h2 => ?_, ⟨g (by decide +kernel), by decide⟩⟩,
    ⟨⟨1, by decide, g (by decide +kernel)⟩, gs0⟩, ⟨g (by decide +kernel), 0x40000000, 0x10000000, g (by decide +kernel), g (by decide +kernel), by decide⟩, S_ok.sw.mono fun y h => S_ok.VW h, fun y h => Lay.env_O.mpr (cO h)⟩
  · rcases hy.1 with h | ⟨j, h⟩
    · exact (S_ok (gc := gc).O h).1
    · exact cO h
  · have h := W_near hy
    refine Nat.le_of_not_lt fun hl => ?_
    have hc' : c.toNat + 8 ≤ 2 ^ 64 ∧ apart (vr ++ cr 0 ++ cr fs1.toNat) [(c.toNat, 8)] = true := by
      simp only [cfgWords, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide +kernel⟩
    have := (sub_in (x := y) (b := c) (lo := 0) (hi := 8) hc'.1).mp ⟨Nat.zero_le _, hl⟩
    exact h.apart hc'.2 ⟨_, List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩
  · have k0 : ∀ {a v}, good a 8 v = true → Mvmproof.read64 M' a = v := fun h => by rw [← readZ_8]; exact ((g h).keepO hM).eq
    refine ⟨fun h => ?_, .inr ⟨fun a ha i hi => Lay.env_O.mpr (O_iff.mpr ?_), ?_⟩⟩
    · have n0 : Mvmproof.read64 M' ncardsA = 0 := k0 (by decide +kernel)
      rw [n0, UInt64.lt_iff_toNat_lt] at h; exact absurd h (Nat.not_lt_zero _)
    · have : guardWords.all (fun a => (List.range 8).all (fun i => !rng tr (Y.fs k + a + i.toUInt64).toNat)) = true := by cases k <;> decide +kernel
      have := List.all_eq_true.mp (List.all_eq_true.mp this a ha) i (List.mem_range.mpr hi)
      rw [← rng_iff]; simpa using this
    · have z : Mvmproof.read64 M' (Y.fs k + ssSize) = 0 := k0 (by cases k <;> decide +kernel)
      have io : ∀ x, inOwn M' (Y.fs k) x = false := fun x => by
        unfold inOwn; rw [z]
        have : ∀ q : UInt64, decide (q < 0) = false := fun q => decide_eq_false fun h => absurd (UInt64.lt_iff_toNat_lt.mp h) (Nat.not_lt_zero _)
        rw [this, this]; rfl
      unfold guardLets; rw [io]; simp
  · have t : (List.range 64).all (fun n => good (shrW (G.c + (mulW (UInt64.ofNat (2 * n)) 16 + 18432)) 1) 8 (G.top (UInt64.ofNat (2 * n)))) = true := by decide +kernel
    have := List.all_eq_true.mp t (x.toNat / 2) (List.mem_range.mpr (by omega))
    rw [show UInt64.ofNat (2 * (x.toNat / 2)) = x from u64_eq (by rw [UInt64.toNat_ofNat']; omega)] at this
    refine ⟨g this, ?_⟩
    show (if x = 2 then UInt64.ofNat T1 else 0).toNat < 2 ^ 48
    split <;> decide
end Mvmproof.Co.Ex
