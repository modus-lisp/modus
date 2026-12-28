import A64proof.Proofs.Instance
import A64proof.Proofs.Kept

/-!
# Two objects made, and a heap that a collection can start from

`DemoB`: a program that has the collector's bitmaps among its own bytes makes a cons and an object of two slots and returns.  `kept_run`: the machine comes back with a heap that
is as a collection asks (`Kept`, and in it `Wf`), up to the allocation pointer in x24, and with a pointer to the object.  Nothing is assumed.
-/
namespace A64proof
namespace DemoB
open Mvmproof Gcr
open Demo (fs nil back cfg_lt win_lt)

/-! ## The program, in memory -/

/-- V1 := (V0 . NIL), VR := an object of two slots. -/
def body0 : Array Ins := #[.op (.cons 1 0 19), .op (.allocObj 16 2 0x32), .ret]

/-- An allocator at word `a`: the routines are at words 0 and 19. -/
def alloc [Loc] (a : Nat) (o : Op) : List UInt32 := emitA (0 - (a + siteAt o + 1 : Nat)) (19 - (a + siteAt o + 3 : Nat)) o

def ent0 : Nat := 40
def adr0 : Array Nat :=
  letI := Loc.of 0 (by decide)
  let a := ent0 + prologueT.length
  let b := a + (alloc 0 (.cons 1 0 19)).length
  let c := b + (alloc 0 (.allocObj 16 2 0x32)).length
  #[a, b, c, c + retT.length]
def code : Array UInt32 :=
  letI := Loc.of 0 (by decide)
  (Demo.padTo ent0 (bitSub 0xE18 ++ bitSub 0xE40) ++ (prologueT ++ (alloc (adr0.getD 0 0) (.cons 1 0 19) ++ (alloc (adr0.getD 1 0) (.allocObj 16 2 0x32) ++ retT)))).toArray

def img : Img := { code := code, base := 0x400000, fns := #[⟨0, ent0, ent0, body0, adr0, #[]⟩] }
theorem placed : Placed img.prog img.code.toList img.base img.ent img.obj img.adr img.cch := Img.placedB_sound (by decide +kernel)

/-! ## The heap: two spaces of 4 KB, no lock arena, two bitmaps -/

def G : Geo := { pb := 0x50000000, pe := 0x50002000, b := 0x58000000, c := 0x58001000, lo := 0x50000000, hi := 0x50001000, ts := 0x50001000, te := 0x50002000, la := 0x50002000, lb := 0x50002000 }

theorem len : G.len = 72 := by decide
theorem inG {y : Nat} (h : G.In y) : 0x58000000 ≤ y ∧ y < 0x58002000 := by unfold Bm.In at h; rw [len] at h; simp only [G] at h; omega
theorem hG {y : Nat} (h : G.H y) : 0x50000000 ≤ y ∧ y < 0x50002000 := by unfold Geo.H at h; simp only [G] at h; omega

theorem geo : G.Ok where
  bm := ⟨by decide, by decide, by decide, by decide⟩
  cov y h := hG h
  heap y h := ⟨fun q => by have := hG h; unfold Gcr.Low at q; omega, fun q => by have := hG h; have := inG q; omega⟩
  low y h q := by have := inG h; unfold Gcr.Low at q; omega
  ft := by decide
  fl := by decide
  tl := by decide
  al := by decide
  ne := by decide
  lim := by decide

/-- Memory at the start: the three config words, which are fixnums, and zeros. -/
def g (y : Nat) : UInt8 := if y = 0x10000E03 then 0xA0 else if y = 0x10000E1B then 0xB0 else if y = 0x10000E41 then 0x20 else if y = 0x10000E43 then 0xB0 else 0
theorem g0 {y : Nat} (h : 0x20000000 ≤ y) : g y = 0 := by unfold g; repeat rw [ite_eq_right (by omega)]

theorem cfgs : Cfgs g G := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem clean (k : Bool) {z : Nat} (h : G.H z) : Gcr.bitAt g (G.base k) G.pb z = false := by
  unfold Gcr.bitAt
  rw [g0 (Nat.le_trans (by decide) (inG (in_byte (B := G.toBm) k (hG h).1 (hG h).2)).1)]; simp

/-- With no object there is nothing to ask. -/
theorem kept0 : Kept G g 0x50000000 := by
  have no : ∀ x k, ¬ Sta G g x k := fun x k s => by
    have := clean false (z := x) (s.src.elim .inl fun q => .inr (.inr q))
    exact absurd (s.start.symm.trans this) (by decide)
  exact ⟨⟨fun x k s => (no x k s).elim, fun x k _ _ s => (no x k s).elim, fun x k s => (no x k s).elim, fun k z h1 h2 => clean k (.inr (.inl ⟨h1, h2⟩)), by decide, .inl (by decide), by decide, fun x k _ _ _ s => (no x k s).elim⟩,
    fun k z h1 h2 => clean k (.inl ⟨h1, h2⟩), by decide, by decide, fun _ => trivial⟩

/-! ## The process -/

/-- `Demo`'s, with the config words: the bitmaps are the program's. -/
def env : Env := { Demo.env with g := g }
theorem ok : env.Ok where
  hi := Demo.env_ok.hi
  cfg := Demo.env_ok.cfg
  apart := Demo.env_ok.apart
  tab h := absurd (show tbl g = 0 by decide +kernel) h
  bitsT _ h := h.elim
  hT := Demo.env_ok.hT
  bits _ _ _ _ h := h.elim

theorem own {x : UInt64} (h1 : 0x50000000 ≤ x.toNat) (h2 : x.toNat < 0x60000000) : env.O x := by
  refine ⟨.inr (by show 0x40100000 ≤ _; omega), fun h' => ?_⟩
  rcases h' with h' | h'
  · have := cfg_lt h'; omega
  · have := win_lt h'; omega

theorem mine : G.Mine env := fun y h => by
  have : 0x50000000 ≤ y ∧ y < 0x60000000 := by
    rcases h with h | h
    · have := hG h; omega
    · have := inG h; omega
  have e : (UInt64.ofNat y).toNat = y := by rw [UInt64.toNat_ofNat']; omega
  exact own (by rw [e]; exact this.1) (by rw [e]; exact this.2)

/-- The marks' bytes, for an object in the first 4 KB. -/
theorem bt {a : UInt64} (ha : ∀ cfg, cfg = 0xE18 ∨ cfg = 0xE40 → 0x58000000 ≤ (A64proof.bitAt g cfg a).toNat ∧ (A64proof.bitAt g cfg a).toNat < 0x58002000) {x : UInt64} (h : Bt g a x) :
    0x58000000 ≤ x.toNat ∧ x.toNat < 0x58002000 := by
  obtain ⟨cfg, hc, -, rfl⟩ := h; exact ha cfg hc

/-- A new object's bytes are the program's, and none of them has its marks. -/
theorem fresh {a : UInt64} (ha : ∀ cfg, cfg = 0xE18 ∨ cfg = 0xE40 → 0x58000000 ≤ (A64proof.bitAt g cfg a).toNat ∧ (A64proof.bitAt g cfg a).toNat < 0x58002000)
    (h1 : 0x50000000 ≤ a.toNat) (h2 : a.toNat < 0x50001000) {n : Nat} (hn : n ≤ 4096) (j : Nat) (hj : j < n) : (env.lend a).O (a + j.toUInt64) := by
  have e : (a + j.toUInt64).toNat = a.toNat + j := by
    rw [toNat_add, show j.toUInt64.toNat = j by show (UInt64.ofNat j).toNat = j; rw [UInt64.toNat_ofNat']; omega]; omega
  have o := own (x := a + j.toUInt64) (by omega) (by omega)
  exact ⟨o.1, fun t => t.elim o.2 fun q => by have := bt ha q; omega⟩

/-! ## The machine and the run -/

def m0 : A where
  pc := UInt64.ofNat (0x400000 + 4 * ent0)
  reg r := if r = 18 then 0x10000000 else if r = 24 then 0x50000000 else if r = 26 then nil else if r = 30 then back else if r = 0 then 84 else 0
  sp := 0x40100000
  n := false
  z := false
  c := false
  v := false
  mem := g
  tp := fs

/-- V0 is 42, VA the space's start. -/
def s0 : S := ⟨fun v => if v = 0 then 84 else if v = 17 then 0x50000000 else if v = 19 then nil else 0, none, none, g⟩
def K0 : Nat → Bool := fun v => v != 0 && v != 17 && v != 19

theorem entry : @Entry (Loc.of 0 (by decide)) env K0 s0 [] none m0 := by
  letI := Loc.of 0 (by decide)
  refine ⟨ok, fun v p hp hk => ?_, ⟨rfl, rfl⟩, rfl, by decide, by decide, fun _ _ => rfl, fun _ _ => rfl, fun j w h => ?_, fun w h => ?_⟩
  · have : v = 0 ∨ v = 17 ∨ v = 19 := by
      simp only [K0, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hk; omega
    rcases this with rfl | rfl | rfl <;> cases hp <;> rfl
  · simp at h
  · cases h

theorem win0 : Win fs [⟨0, 0, 0⟩] m0.mem := by
  refine ⟨[], ⟨0, 0, 0⟩, rfl, by decide, ⟨by decide +kernel, fun i f h => ?_⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp at h

def B0 : Act := start s0 [] none 0 0 []
def o1 : Op := .cons 1 0 19
def o2 : Op := .allocObj 16 2 0x32
def s1 : S := outM g o1 B0.s (match step B0.s o1 with | .next s => s | _ => B0.s)
def B1 : Act := { B0 with s := s1 }
def s2 : S := outM g o2 s1 (match step s1 o2 with | .next s => s | _ => s1)

theorem k1 : o1.ok := by unfold o1 Op.ok; decide
theorem k2 : o2.ok := by unfold o2 Op.ok; decide
theorem st1 : step B0.s o1 = .next (match step B0.s o1 with | .next s => s | _ => B0.s) := rfl
theorem st2 : step s1 o2 = .next (match step s1 o2 with | .next s => s | _ => s1) := rfl
theorem va0 : B0.s.reg 17 = 0x50000000 := rfl
theorem va1 : s1.reg 17 = 0x50000010 := by decide +kernel
theorem va2 : s2.reg 17 = 0x50000030 := by decide +kernel

theorem at0 : ∀ cfg, cfg = 0xE18 ∨ cfg = 0xE40 → 0x58000000 ≤ (A64proof.bitAt g cfg 0x50000000).toNat ∧ (A64proof.bitAt g cfg 0x50000000).toNat < 0x58002000 := by
  rintro _ (rfl | rfl) <;> decide +kernel
theorem at1 : ∀ cfg, cfg = 0xE18 ∨ cfg = 0xE40 → 0x58000000 ≤ (A64proof.bitAt g cfg 0x50000010).toNat ∧ (A64proof.bitAt g cfg 0x50000010).toNat < 0x58002000 := by
  rintro _ (rfl | rfl) <;> decide +kernel

theorem run : ∃ Kr, Runs env img.prog 0 0 0x100000 B0 K0 (.ret s2 Kr []) ∧ Kr 16 = false ∧ Kr 17 = false := by
  let F : Fn := ⟨0, body0.toList⟩
  have fits : Fits F.n B0.stack.length 0x100000 := by show 112 + (80 + 8 * 0) + 16 * 0 + 16 ≤ 0x100000; decide
  refine ⟨_, .opM (F := F) rfl fits rfl rfl (fun x h => ?_) ⟨k1, by decide, by decide, ?_, ?_, fun _ => ⟨rfl, by decide +kernel, ?_⟩, fun h => absurd h (by decide)⟩ st1
    (.opM (F := F) (o := o2) rfl fits rfl rfl (fun x h => ?_) ⟨k2, by decide, by decide, ?_, ?_, fun _ => ⟨rfl, ?_, ?_⟩, fun h => absurd h (by decide)⟩ st2 (.ret (F := F) rfl fits rfl rfl)), ?_, ?_⟩
  · have := bt at0 h; exact own (by omega) (by omega)
  · intro p hp; cases hp
  · intro p hp i hi
    have : p = (0x50000000, 16) := by simpa [Mvmproof.writes, va0] using hp
    subst this; exact fresh at0 (by decide) (by decide) (n := 16) (by decide) i hi
  · exact fun j hj => fresh at0 (by decide) (by decide) (n := 16) (by decide) j hj
  · have h : Bt g (s1.reg 17) x := h
    rw [va1] at h; have := bt at1 h; exact own (by omega) (by omega)
  · intro p hp; cases hp
  · intro p hp i hi
    show (env.lend (s1.reg 17)).O _
    have hp : p ∈ Mvmproof.writes s1 o2 := hp
    have : p.1 = 0x50000010 ∧ p.2 ≤ 32 := by
      simp only [Mvmproof.writes, o2, va1, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; decide
    rw [this.1, va1]; exact fresh at1 (by decide) (by decide) (n := 32) (by decide) i (by omega)
  · show (s1.reg 17).toNat % 16 = 0; rw [va1]; decide
  · intro j hj
    show (env.lend (s1.reg 17)).O (s1.reg 17 + _)
    rw [va1]; exact fresh at1 (by decide) (by decide) (n := 32) (by decide) j hj
  · decide
  · decide

/-- The program's own memory, after both. -/
theorem kept2 : Kept G s2.mem (s2.reg 17).toNat := by
  have q1 : Kept G s1.mem (s1.reg 17).toNat := Kept.opM (o := o1) (s := B0.s) (by exact kept0) geo cfgs rfl k1 st1 ⟨by decide +kernel, by decide +kernel⟩
    (by show ¬ Fwd G (B0.s.reg 0).toNat; unfold Fwd; decide +kernel)
  exact q1.opM (o := o2) geo cfgs rfl k2 st2 (by rw [va1]; exact ⟨by decide, by decide⟩) (by show 0x32 % 16 ≠ 15; decide)

/-- **The machine makes both objects and comes back, and the heap is as a collection asks.** -/
theorem kept_run : GoesK env.kern img.code.toList img.base m0 [] (fun m' _ => m'.pc = back ∧ m'.sp = m0.sp ∧ m'.reg 0 = 0x50000019 ∧ m'.reg 24 = 0x50000030 ∧
    Kept G m'.mem (m'.reg 24).toNat ∧ Sta G m'.mem 0x50000000 true ∧ Sta G m'.mem 0x50000010 false) := by
  obtain ⟨Kr, h, k16, k17⟩ := run
  refine (function_returns placed (F := ⟨0, body0.toList⟩) rfl h (.inl (by decide +kernel)) entry (by decide +kernel) (L := [⟨0, 0, 0⟩]) (l := []) rfl win0 rfl trivial).mono ?_
  intro m' l' ⟨h1, h2, _, h4, h5, _⟩
  have r24 : m'.reg 24 = s2.reg 17 := h4 17 24 rfl (by decide) k17
  have hb : ∀ k z, G.H z → Gcr.bitAt m'.mem (G.base k) G.pb z = Gcr.bitAt s2.mem (G.base k) G.pb z := fun k z hz => bitAt_agree k (geo.cov z hz).1 (geo.cov z hz).2 fun y hy => by
    have := h5 _ (mine y (.inr hy))
    rwa [show (UInt64.ofNat y).toNat = y by have := inG hy; rw [UInt64.toNat_ofNat']; omega] at this
  have a : G.H 0x50000000 ∧ G.H 0x50000010 := by unfold Geo.H; decide
  refine ⟨h1, h2, (h4 16 0 rfl (by decide) k16).trans (by decide +kernel), r24.trans va2, by rw [r24]; exact kept2.mach geo mine h5, ⟨by decide, by unfold Geo.F; decide, ?_, ?_⟩, ⟨by decide, by unfold Geo.F; decide, ?_, ?_⟩⟩
  · exact (hb false _ a.1).trans (by decide +kernel)
  · exact (hb true _ a.1).trans (by decide +kernel)
  · exact (hb false _ a.2).trans (by decide +kernel)
  · exact (hb true _ a.2).trans (by decide +kernel)

end DemoB
end A64proof
