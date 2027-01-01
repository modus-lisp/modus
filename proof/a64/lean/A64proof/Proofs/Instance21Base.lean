import A64proof.Proofs.Instance20Ready

/-!
# A program that collects a full space while another thread is stopped: the process, and its run up to the GC check

The program and the image are those of `Instance20Base.lean`.  The space has room for one cons more, and all before that is one dead object, a vector of 4080 bytes; the lock arena, 1 KB, is one vector, that only thread 1 points to, from its
stack, and that holds the address of the cons which the program makes.  So when the first thread collects, the space is full to its end, and what there is, the arena with it, is more than the other space holds (`full`): there is room for
what counts, which here is what can be got at.
-/
namespace A64proof
namespace DemoFu
open Mvmproof Gcr
open Demo (nil back cfg_lt)
open DemoSt (code img placed coll TR at_n tr trF trA trC trW wn alls)
attribute [local instance] anyLoc

/-! ## The process -/

/-- The two objects that can be got at: the cons that is made, and the arena's vector. -/
def lvl : List Nat := [0x50000FF0, 0x50002000]
/-- The spaces are those of `DemoB`; with an arena behind them. -/
def G : Geo := { pb := 0x50000000, pe := 0x50003000, b := 0x58000000, c := 0x58001000, lo := 0x50000000, hi := 0x50001000, ts := 0x50001000, te := 0x50002000, la := 0x50002000, lb := 0x50002400, live := fun x => x ∈ lvl }
theorem len : G.len = 104 := by decide
theorem inG {y : Nat} (h : G.In y) : 0x58000000 ≤ y ∧ y < 0x58002000 := by unfold Bm.In at h; rw [len] at h; simp only [G] at h; omega
theorem hG {y : Nat} (h : G.H y) : 0x50000000 ≤ y ∧ y < 0x50002400 := by unfold Geo.H at h; simp only [G] at h; omega
theorem geo : G.Ok where
  bm := ⟨by decide, by decide, by decide, by decide⟩
  cov y h := by have := hG h; simp only [G]; omega
  heap y h := ⟨fun q => by have := hG h; unfold Gcr.Low at q; omega, fun q => by have := hG h; have := inG q; omega⟩
  low y h q := by have := inG h; unfold Gcr.Low at q; omega
  ft := by decide
  fl := by decide
  tl := by decide
  al := by decide
  ne := by decide
  lim := by decide

/-- What is in memory at the start; the collector's own numbers are twice what they say. -/
def ws : List (Nat × Nat) := [(0x10000040, 2 * 0x50000000), (0x10000048, 2 * 0x50001000), (0x10000050, 2 * 0x1000), (0x10000058, 2 * 0x40100000),
  (0x10000E00, 2 * 0x50000000), (0x10000E18, 2 * 0x58000000), (0x10000E40, 2 * 0x58001000),
  -- threads have been started; the table is in use; the CPU's block, its number, and the space's block in the list by that number
  (0x10000FF8, 1), (0x10000DA8, 0x23000000), (0x23013050, 1), (0x1000FFE8, 0x21000000), (0x21000010, 0), (0x10000F08, 0x10000040),
  -- the band for pieces and the arena: no pieces, and where the arena is
  (0x23013058, 0x24000000), (0x2400BC00, 0x50002000), (0x2400BC08, 0x50002400),
  -- a vector with 507 words, and that of the arena, with 125, whose first is the cons; the marks where they begin
  (0x50000000, 0x1FB32), (0x50002000, 0x7D32), (0x50002010, 0x50000FF1), (0x58000000, 1), (0x58000040, 1),
  -- the caller's record: it runs, and its stack begins there; and thread 1's: its window, that it is stopped, its SP, and where its stack begins
  (0x23013168, 3), (0x23013178, 0x40100000), (0x230131B8, 0x200000), (0x230131E8, 1), (0x230131F0, 0x25000000), (0x230131F8, 0x25000010),
  -- its stack, and its window with one value
  (0x25000000, 0x50002009), (0x25000008, 8), (0x10200090, 4), (0x10200098, 0x50000FF1)]
/-- Memory at the start: these, and zeros. -/
def g : Nat → UInt8 := Use.mm ws
theorem cfgs : Cfgs g G := ⟨by dc, by dc, by dc, by dc, by dc⟩
/-- The grains where an object may be. -/
def grs : List Nat := List.range 0x100 ++ (List.range 0x40).map (0x200 + ·)
theorem gr_of {x : Nat} (h : G.F x) (a : x % 16 = 0) : ∃ n ∈ grs, x = 0x50000000 + 16 * n := by
  unfold Geo.F at h; simp only [G] at h
  refine ⟨(x - 0x50000000) / 16, ?_, by omega⟩
  unfold grs
  rcases h with h | h
  · exact List.mem_append_left _ (List.mem_range.mpr (by omega))
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨(x - 0x50002000) / 16, List.mem_range.mpr (by omega), by omega⟩)
/-- At the start there are the two vectors. -/
theorem sta0 {x : Nat} {k : Bool} (s : Sta G g x k) : (x = 0x50000000 ∨ x = 0x50002000) ∧ k = false := by
  obtain ⟨n, hn, rfl⟩ := gr_of s.src s.al
  have t := (by dc : ∀ n ∈ grs, Gcr.bitAt g G.b G.pb (0x50000000 + 16 * n) = true → (n = 0 ∨ n = 0x200) ∧ Gcr.bitAt g G.c G.pb (0x50000000 + 16 * n) = false) n hn s.start
  exact ⟨by omega, s.kind.symm.trans t.2⟩
theorem z1 : szs g 0x50000000 false = 4080 := by dc
theorem z2 : szs g 0x50002000 false = 1024 := by dc
theorem clean (k : Bool) {n : Nat} (h : n < 0x101) : Gcr.bitAt g (G.base k) G.pb (0x50000FF0 + 16 * n) = false := by
  cases k
  · exact (by dc : ∀ n, n < 0x101 → Gcr.bitAt g (G.base false) G.pb (0x50000FF0 + 16 * n) = false) n h
  · exact (by dc : ∀ n, n < 0x101 → Gcr.bitAt g (G.base true) G.pb (0x50000FF0 + 16 * n) = false) n h
theorem clean' (k : Bool) {z : Nat} (h1 : 0x50000FF0 ≤ z) (h2 : z < 0x50002000) : Gcr.bitAt g (G.base k) G.pb z = false := by
  have e : gr G.pb z = gr G.pb (0x50000FF0 + 16 * ((z - 0x50000FF0) / 16)) := by unfold gr; simp only [G]; omega
  have := clean k (n := (z - 0x50000FF0) / 16) (by omega)
  unfold Gcr.bitAt at this ⊢; rw [e]; exact this
theorem kept0 : Kept G g 0x50000FF0 := by
  refine ⟨⟨fun x k s => ?_, fun x k y j s s' n => ?_, fun x k s e => ?_, fun k z h1 h2 => clean' k (Nat.le_trans (by decide) h1) h2, by decide, by decide⟩, fun k z h1 h2 => clean' k h1 (Nat.lt_of_lt_of_le h2 (by decide)), by decide, by decide⟩
  · obtain ⟨rfl | rfl, rfl⟩ := sta0 s
    · rw [z1]; exact ⟨by decide, .inl ⟨by decide, by decide⟩⟩
    · rw [z2]; exact ⟨by decide, .inr ⟨by decide, by decide⟩⟩
  · obtain ⟨rfl | rfl, rfl⟩ := sta0 s <;> obtain ⟨rfl | rfl, rfl⟩ := sta0 s' <;> simp only [z1, z2] <;> omega
  · obtain ⟨rfl | rfl, rfl⟩ := sta0 s <;> exact absurd e (by dc)

/-- The first thread's window is at 0. -/
def env : Env := { DemoSt.env with g := g }
theorem ok : env.Ok where
  hi := DemoSt.ok.hi
  cfg := DemoSt.ok.cfg
  apart := DemoSt.ok.apart
  tab h := absurd (show tbl g = 0 by dc) h
  bitsT _ h := h.elim
  hT := DemoSt.ok.hT
  bits _ _ _ _ h := h.elim
theorem own {x : UInt64} (h1 : 0x50000000 ≤ x.toNat) (h2 : x.toNat < 0x60000000) : env.O x := DemoSt.own h1 h2
theorem mine : G.Mine env := fun y h => by
  have : 0x50000000 ≤ y ∧ y < 0x60000000 := by
    rcases h with h | h
    · have := hG h; omega
    · have := inG h; omega
  have e : (UInt64.ofNat y).toNat = y := by rw [UInt64.toNat_ofNat']; omega
  exact own (by rw [e]; exact this.1) (by rw [e]; exact this.2)
theorem settled : Settled env code 0x400000 256 0x400400 := ⟨ok, coll.toCollAt, by dc, by decide⟩

/-! ## The run up to the collection -/

/-- There is room for one cons. -/
def m0 : A := { DemoB.m0 with
  reg := fun r => if r = 24 then 0x50000FF0 else if r = 25 then 0x50001000 else if r = 28 then 0x400400 else DemoB.m0.reg r
  mem := g
  tp := 0 }
def s0 : S := ⟨fun v => if v = 0 then 84 else if v = 17 then 0x50000FF0 else if v = 18 then 0x50001000 else if v = 19 then nil else 0, none, none, g⟩
def K0 : Nat → Bool := fun v => v != 0 && v != 17 && v != 18 && v != 19

theorem entry : @Entry (Loc.of 0 (by decide)) env K0 s0 [] none m0 := by
  letI := Loc.of 0 (by decide)
  refine ⟨ok, fun v p hp hk => ?_, ⟨rfl, rfl⟩, rfl, by dc, by dc, fun _ _ => rfl, fun _ _ => rfl, fun j w h => ?_, fun w h => ?_⟩
  · have : v = 0 ∨ v = 17 ∨ v = 18 ∨ v = 19 := by
      simp only [K0, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hk; omega
    rcases this with rfl | rfl | rfl | rfl <;> cases hp <;> rfl
  · simp at h
  · cases h
theorem win0 : Win 0 [⟨0, 0, 0⟩] m0.mem := by
  refine ⟨[], ⟨0, 0, 0⟩, rfl, by decide, ⟨by dc, fun i f h => ?_⟩, by dc, by dc, by dc⟩
  simp at h

def B0 : Act := start s0 [] none 0 0 []
def o1 : Op := .cons 1 0 19
def s1 : S := outM g o1 B0.s (match step B0.s o1 with | .next s => s | _ => B0.s)
def B1 : Act := { B0 with s := s1 }
def K1 : Nat → Bool := kAfter o1 K0
theorem k1 : o1.ok := by unfold o1 Op.ok; decide
theorem st1 : step B0.s o1 = .next (match step B0.s o1 with | .next s => s | _ => B0.s) := rfl
theorem va1 : s1.reg 17 = 0x50001000 := by dc
theorem vl1 : s1.reg 18 = 0x50001000 := by dc
theorem v1 : s1.reg 1 = 0x50000FF1 := by dc

theorem fits : Fits 0 B0.stack.length 0x100000 := by show 112 + (80 + 8 * 0) + 16 * 0 + 16 ≤ 0x100000; decide
theorem at0 : ∀ cfg, cfg = 0xE18 ∨ cfg = 0xE40 → 0x58000000 ≤ (A64proof.bitAt g cfg 0x50000FF0).toNat ∧ (A64proof.bitAt g cfg 0x50000FF0).toNat < 0x58002000 := by
  rintro _ (rfl | rfl) <;> dc
theorem fresh (j : Nat) (hj : j < 16) : (env.lend 0x50000FF0).O (0x50000FF0 + j.toUInt64) := by
  have e : (0x50000FF0 + j.toUInt64).toNat = 0x50000FF0 + j := by
    rw [toNat_add, show j.toUInt64.toNat = j by show (UInt64.ofNat j).toNat = j; rw [UInt64.toNat_ofNat']; omega, show (0x50000FF0 : UInt64).toNat = 0x50000FF0 from rfl]; omega
  have o := own (x := 0x50000FF0 + j.toUInt64) (by omega) (by omega)
  refine ⟨o.1, fun t => t.elim o.2 fun q => ?_⟩
  obtain ⟨cfg, hc, -, q⟩ := q
  have q : _ = A64proof.bitAt g cfg 0x50000FF0 := q
  have := at0 cfg hc; rw [← q] at this; omega

abbrev F0 : Fn := ⟨0, DemoMv.body0.toList⟩
/-- The cons is made, whatever the collections do. -/
theorem first {gc : Nat → Gc} {R : End} (h : Runs (wi env gc) img.prog 0 1 0x100000 B1 K1 R) : Runs (wi env gc) img.prog 0 0 0x100000 B0 K0 R := by
  refine .opM (F := F0) (o := o1) rfl fits rfl rfl (fun x h => ?_) ⟨k1, by decide, by decide, ?_, ?_, fun _ => ⟨rfl, by dc, ?_⟩, fun h => absurd h (by decide)⟩ st1 h
  · obtain ⟨cfg, hc, -, rfl⟩ := h
    have : 0x58000000 ≤ (A64proof.bitAt g cfg 0x50000FF0).toNat ∧ _ := at0 cfg hc
    have o : env.O (A64proof.bitAt g cfg 0x50000FF0) := own (by omega) (by omega)
    exact o
  · intro p hp; cases hp
  · intro p hp i hi
    have : p = (0x50000FF0, 16) := by simpa [Mvmproof.writes, show B0.s.reg 17 = 0x50000FF0 from rfl, o1] using hp
    subst this; exact fresh i hi
  · exact fun j hj => fresh j hj
theorem canGc {E : Env} : Can E K1 B1.s .gcCheck := by
  refine ⟨trivial, rfl, by decide, nofun, nofun, nofun, fun _ => ⟨?_, ?_, nofun⟩⟩
  · show (s1.reg 17).toNat < _; rw [va1]; decide
  · show (s1.reg 18).toNat < _; rw [vl1]; decide
theorem stGc : ∃ s', step B1.s .gcCheck = .gc s' := by
  show ∃ s', (match step s1 .gcCheck with | x => x) = .gc s'
  simp only [step, check, va1, vl1]; exact ⟨_, rfl⟩
/-- **It comes to the check**, and there is no room. -/
theorem before {gc : Nat → Gc} : Runs (wi env gc) img.prog 0 0 0x100000 B0 K0 (.coll s1 K1 [] [] (Held 0 K1 B1 false)) := by
  obtain ⟨s', h⟩ := stGc
  exact first (.gc (F := F0) (o := .gcCheck) (B := B1) rfl fits rfl rfl canGc h)

end DemoFu
end A64proof
