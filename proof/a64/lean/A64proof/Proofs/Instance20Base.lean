import A64proof.Proofs.Instance15Base
import A64proof.Proofs.CollStopEx
import A64proof.Proofs.SettledStop

/-!
# A program that collects while another thread is stopped: the process, and its run up to the GC check

The program of `Instance15.lean`, run by the first thread, whose window is at 0, with threads started: its space is the first one, which all share, so a collection of it is for all.  Thread 1 is stopped.  On its stack, and as a value in
its window, it has the address of the cons that the first thread makes.  Behind the program are the image's words, those for other threads with them (`UseS.code`).
-/
namespace A64proof
namespace DemoSt
open Mvmproof Gcr
open Demo (nil back cfg_lt)
open DemoB (G geo inG hG)
attribute [local instance] anyLoc

/-! ## The program and the collector, in memory -/

def code : List UInt32 := DemoMv.pw ++ UseS.code
def img : Img := { code := (blank code 256).toArray, base := 0x400000, fns := #[⟨0, DemoMv.ent0, DemoMv.ent0, DemoMv.body0, DemoMv.adr0, #[]⟩] }
theorem placed : Placed img.prog (blank code 256) 0x400000 img.ent img.obj img.adr img.cch := by
  have : Placed img.prog img.code.toList img.base img.ent img.obj img.adr img.cch := Img.placedB_sound (by dc)
  rwa [show img.code.toList = blank code 256 from Code.ofArray_toList _] at this

/-! The image's words, behind 256 others, those of a program. -/
section
variable {pw : List UInt32} (l : pw.length = 256)
include l
theorem cw (j : Nat) : (pw ++ UseS.code)[256 + j]? = UseS.code[j]? := by
  rw [List.getElem?_append_right (by omega), l, Nat.add_sub_cancel_left]
theorem relocX {W : List UInt32} {T : List I} (n : Nat) (h : RtAx UseS.C.code UseS.C.base (UseS.C.A + 4 * n) W T) : RtAx (pw ++ UseS.code) 0x400000 (0x400404 + 4 * n) W T := by
  have e : UseS.C.A + 4 * n - UseS.C.base = 4 * (n + 1) := by show Use.A + 4 * n - (Use.A - 4) = _; unfold Use.A; omega
  have t : 0x2119a0c + 4 * n + 4 * W.length < 2 ^ 64 := h.top
  refine ⟨by omega, by omega, fun i hi => ?_, by omega, h.dec⟩
  have q := h.at_ i hi
  rw [e, Nat.mul_div_cancel_left _ (by decide)] at q
  rw [show (0x400404 + 4 * n - 0x400000) / 4 + i = 256 + (n + 1 + i) by omega, cw l]; exact q
theorem reloc {W : List UInt32} {T : List I} (n : Nat) (h : RtAt UseS.C.code UseS.C.base (UseS.C.A + 4 * n) W T) : RtAt (pw ++ UseS.code) 0x400000 (0x400404 + 4 * n) W T := ⟨relocX l n h.toRtAx, h.nx⟩
theorem word {x : UInt32} (n : Nat) (h : UseS.code[n]? = some x) : fetch (pw ++ UseS.code) 0x400000 (0x400400 + 4 * n) = some x := by
  unfold fetch; rw [ite_eq_left (by omega), show (0x400400 + 4 * n - 0x400000) / 4 = 256 + n by omega, cw l]; exact h
theorem coll_of : CollAtS (pw ++ UseS.code) 0x400000 0x400400 := by
  have E := UseS.codE; have R := UseS.cod; have F := UseS.codF; have P := UseS.codP; have S := UseS.codR; have L := UseS.codL
  refine ⟨⟨fun C h1 h2 h3 => ?_, by decide, ⟨256, by decide⟩⟩, fun C h1 h2 h3 => ?_⟩ <;> have h3 : C.A = 0x400404 := h3
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> rw [h1, h2, h3]
    · exact reloc l 1278 E.a
    · exact reloc l 1306 E.h
    · exact reloc l 1374 E.i
    · exact relocX l 1409 E.b
    · exact word l 1450 (by dc)
    · exact reloc l 1450 E.c
    · exact reloc l 1606 E.d
    · exact reloc l 0 R.s
    · exact reloc l 1708 R.r
    · exact reloc l 2126 R.g
    · exact reloc l 2487 R.l
    · exact reloc l 2587 F.z
    · exact reloc l 2680 F.a
    · exact reloc l 2864 F.b
    · exact reloc l 2918 F.c
    · exact reloc l 3247 F.d
    · exact word l 3286 (by dc)
    · exact reloc l 3286 F.e
    · exact relocX l 3427 F.f
    · exact word l 0 (by dc)
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> rw [h1, h2, h3]
    · exact relocX l 1492 P.a
    · exact reloc l 1518 P.b
    · exact reloc l 1583 P.c
    · exact reloc l 1833 S.r
    · exact reloc l 1921 S.a
    · exact reloc l 2022 S.n
    · exact reloc l 2026 S.b
    · exact reloc l 3323 L.e
    · exact reloc l 3390 L.r
    · exact reloc l 3424 L.p
end
theorem coll : CollAtS code 0x400000 0x400400 := coll_of (pw := DemoMv.pw) (by dc)

/-! ## The process -/

/-- What is in memory at the start; the collector's own numbers are twice what they say. -/
def ws : List (Nat × Nat) := [(0x10000040, 2 * 0x50000000), (0x10000048, 2 * 0x50001000), (0x10000050, 2 * 0x1000), (0x10000058, 2 * 0x40100000),
  (0x10000E00, 2 * 0x50000000), (0x10000E18, 2 * 0x58000000), (0x10000E40, 2 * 0x58001000),
  -- threads have been started; the table is in use; the CPU's block, its number, and the space's block in the list by that number
  (0x10000FF8, 1), (0x10000DA8, 0x23000000), (0x23013050, 1), (0x1000FFE8, 0x21000000), (0x21000010, 0), (0x10000F08, 0x10000040),
  -- the band for pieces and the arena, with nothing in it
  (0x23013058, 0x24000000),
  -- the caller's record: it runs, and its stack begins there; and thread 1's: its window, that it is in a safe region, its SP, and where its stack begins
  (0x23013168, 3), (0x23013178, 0x40100000), (0x230131B8, 0x200000), (0x230131E8, 2), (0x230131F0, 0x25000000), (0x230131F8, 0x25000010),
  -- its stack, and its window with one value
  (0x25000000, 8), (0x25000008, 0x50000001), (0x10200090, 4), (0x10200098, 0x50000001)]
/-- Memory at the start: these, and zeros. -/
def g : Nat → UInt8 := Use.mm ws
theorem wsF : ∀ p ∈ ws, p.1 + 8 ≤ 0x50000000 ∨ 0x60000000 ≤ p.1 := by dc
theorem g0 {y : Nat} (h : 0x50000000 ≤ y) (h' : y < 0x60000000) : g y = 0 := @DemoMv.mm0 ⟨false⟩ _ _ fun p hp => by have := wsF p hp; omega
theorem cfgs : Cfgs g G := ⟨by dc, by dc, by dc, by dc, by dc⟩
theorem clean (k : Bool) {z : Nat} (h : G.H z) : Gcr.bitAt g (G.base k) G.pb z = false := by
  unfold Gcr.bitAt
  have q := inG (in_byte (B := G.toBm) k (hG h).1 (hG h).2)
  rw [g0 (Nat.le_trans (by decide) q.1) (Nat.lt_of_lt_of_le q.2 (by decide))]; simp
theorem kept0 : Kept G g 0x50000000 := by
  have no : ∀ x k, ¬ Sta G g x k := fun x k s => by
    have := clean false (z := x) (s.src.elim .inl fun q => .inr (.inr q))
    exact absurd (s.start.symm.trans this) (by decide)
  exact ⟨⟨fun x k s => (no x k s).elim, fun x k _ _ s => (no x k s).elim, fun x k s => (no x k s).elim, fun k z h1 h2 => clean k (.inr (.inl ⟨h1, h2⟩)), by decide, by decide⟩,
    fun k z h1 h2 => clean k (.inl ⟨h1, h2⟩), by decide, by decide⟩

/-- The first thread's window is at 0. -/
def env : Env := { Demo.env with T := fun x => Cfg x ∨ Hw 0 x ∨ Hs 0 x, fs := 0, g := g }

/-- The system's addresses are in these. -/
def TR : List (Nat × Nat) := [(0x10000CE0, 0x10000CF8), (0x10000DB8, 0x10000DBC), (0x10000E00, 0x10000E08), (0x10000E18, 0x10000E20), (0x10000E40, 0x10000E48),
  (0x10000180, 0x10000198), (0x10010000, 0x10010FF8), (0x1000FFF0, 0x1000FFF8), (0x10000C10, 0x10000C28)]
theorem at_n {x a : UInt64} {n : Nat} (h : (x - a).toNat < n) (l : a.toNat + n < 2 ^ 64) : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
  have := x.toNat_lt; rw [toNat_sub] at h; omega
theorem trC {x : UInt64} (h : Cfg x) : ∃ r ∈ TR.take 5, r.1 ≤ x.toNat ∧ x.toNat < r.2 := by
  rcases h with h | h | h
  · exact ⟨(0x10000CE0, 0x10000CF8), by decide, at_n h (by decide)⟩
  · exact ⟨(0x10000DB8, 0x10000DBC), by decide, at_n h (by decide)⟩
  · unfold NotCfg at h
    simp only [Classical.not_forall] at h
    obtain ⟨cfg, hc, h⟩ := h
    have h := Nat.lt_of_not_le h
    rcases hc with rfl | rfl | rfl
    · exact ⟨(0x10000E00, 0x10000E08), by decide, at_n h (by decide)⟩
    · exact ⟨(0x10000E18, 0x10000E20), by decide, at_n h (by decide)⟩
    · exact ⟨(0x10000E40, 0x10000E48), by decide, at_n h (by decide)⟩
theorem trW {x : UInt64} (h : Hw 0 x ∨ Hs 0 x) : ∃ r ∈ TR.drop 5, r.1 ≤ x.toNat ∧ x.toNat < r.2 := by
  rcases h with (h | h) | (h | h)
  · exact ⟨(0x10000180, 0x10000198), by decide, at_n h (by decide)⟩
  · exact ⟨(0x10010000, 0x10010FF8), by decide, at_n h (by decide)⟩
  · exact ⟨(0x1000FFF0, 0x1000FFF8), by decide, at_n h (by decide)⟩
  · exact ⟨(0x10000C10, 0x10000C28), by decide, at_n h (by decide)⟩
theorem tr {x : UInt64} (h : env.T x) : ∃ r ∈ TR, r.1 ≤ x.toNat ∧ x.toNat < r.2 :=
  h.elim (fun h => let ⟨r, a, b⟩ := trC h; ⟨r, List.mem_of_mem_take a, b⟩) fun h => let ⟨r, a, b⟩ := trW h; ⟨r, List.mem_of_mem_drop a, b⟩
theorem trF : ∀ r ∈ TR, 0x10000000 ≤ r.1 ∧ r.2 ≤ 0x10011000 := by decide
theorem trA : ∀ r ∈ TR.take 5, ∀ q ∈ TR.drop 5, r.2 ≤ q.1 ∨ q.2 ≤ r.1 := by decide

theorem ok : env.Ok where
  hi := Demo.env_ok.hi
  cfg _ h := .inl h
  apart x h := by
    obtain ⟨r, hr, h⟩ := tr h
    have := trF r hr; exact .inl (show x.toNat < 0x40000000 by omega)
  tab h := absurd (show tbl g = 0 by dc) h
  bitsT _ h := h.elim
  hT x h := ⟨.inr h, fun h' => by
    obtain ⟨r, hr, a⟩ := trC h'; obtain ⟨q, hq, b⟩ := trW h
    have := trA r hr q hq; omega⟩
  bits _ _ _ _ h := h.elim
theorem own {x : UInt64} (h1 : 0x50000000 ≤ x.toNat) (h2 : x.toNat < 0x60000000) : env.O x :=
  ⟨.inr (by show 0x40100000 ≤ _; omega), fun h => by obtain ⟨r, hr, h⟩ := tr h; have := trF r hr; omega⟩
theorem mine : G.Mine env := fun y h => by
  have : 0x50000000 ≤ y ∧ y < 0x60000000 := by
    rcases h with h | h
    · have := hG h; omega
    · have := inG h; omega
  have e : (UInt64.ofNat y).toNat = y := by rw [UInt64.toNat_ofNat']; omega
  exact own (by rw [e]; exact this.1) (by rw [e]; exact this.2)
theorem settled : Settled env code 0x400000 256 0x400400 := ⟨ok, coll.toCollAt, by dc, by decide⟩

/-! ## The run up to the collection -/

/-- The space's end is 16 bytes behind its start: there is room for one cons. -/
def m0 : A := { DemoB.m0 with
  reg := fun r => if r = 25 then 0x50000010 else if r = 28 then 0x400400 else DemoB.m0.reg r
  mem := g
  tp := 0 }
def s0 : S := ⟨fun v => if v = 0 then 84 else if v = 17 then 0x50000000 else if v = 18 then 0x50000010 else if v = 19 then nil else 0, none, none, g⟩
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
theorem va1 : s1.reg 17 = 0x50000010 := by dc
theorem vl1 : s1.reg 18 = 0x50000010 := by dc
theorem v1 : s1.reg 1 = 0x50000001 := by dc

theorem fits : Fits 0 B0.stack.length 0x100000 := by show 112 + (80 + 8 * 0) + 16 * 0 + 16 ≤ 0x100000; decide
theorem at0 : ∀ cfg, cfg = 0xE18 ∨ cfg = 0xE40 → 0x58000000 ≤ (A64proof.bitAt g cfg 0x50000000).toNat ∧ (A64proof.bitAt g cfg 0x50000000).toNat < 0x58002000 := by
  rintro _ (rfl | rfl) <;> dc
theorem fresh (j : Nat) (hj : j < 16) : (env.lend 0x50000000).O (0x50000000 + j.toUInt64) := by
  have e : (0x50000000 + j.toUInt64).toNat = 0x50000000 + j := by
    rw [toNat_add, show j.toUInt64.toNat = j by show (UInt64.ofNat j).toNat = j; rw [UInt64.toNat_ofNat']; omega, show (0x50000000 : UInt64).toNat = 0x50000000 from rfl]; omega
  have o := own (x := 0x50000000 + j.toUInt64) (by omega) (by omega)
  refine ⟨o.1, fun t => t.elim o.2 fun q => ?_⟩
  obtain ⟨cfg, hc, -, q⟩ := q
  have q : _ = A64proof.bitAt g cfg 0x50000000 := q
  have := at0 cfg hc; rw [← q] at this; omega

abbrev F0 : Fn := ⟨0, DemoMv.body0.toList⟩
/-- The cons is made, whatever the collections do. -/
theorem first {gc : Nat → Gc} {R : End} (h : Runs (wi env gc) img.prog 0 1 0x100000 B1 K1 R) : Runs (wi env gc) img.prog 0 0 0x100000 B0 K0 R := by
  refine .opM (F := F0) (o := o1) rfl fits rfl rfl (fun x h => ?_) ⟨k1, by decide, by decide, ?_, ?_, fun _ => ⟨rfl, by dc, ?_⟩, fun h => absurd h (by decide)⟩ st1 h
  · obtain ⟨cfg, hc, -, rfl⟩ := h
    have : 0x58000000 ≤ (A64proof.bitAt g cfg 0x50000000).toNat ∧ _ := at0 cfg hc
    have o : env.O (A64proof.bitAt g cfg 0x50000000) := own (by omega) (by omega)
    exact o
  · intro p hp; cases hp
  · intro p hp i hi
    have : p = (0x50000000, 16) := by simpa [Mvmproof.writes, show B0.s.reg 17 = 0x50000000 from rfl, o1] using hp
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

end DemoSt
end A64proof
