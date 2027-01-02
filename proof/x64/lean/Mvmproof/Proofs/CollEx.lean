import Mvmproof.Proofs.CollScan

/-!
# `scan_word`'s theorem used

The numbers are a running CLI's (its low memory and maps, read 2026-12-25): the page base, the two spaces, the bitmaps.  A root holds a cons that has not been copied.
-/
namespace Mvmproof.Gcp.Ex
open Mvmproof Mvmproof.Gcp

/-- The collector's entry in the image. -/
@[reducible] def gca : Gca := ⟨0x1fe3d50, false⟩
theorem hosted : @Hosted gca := @Hosted.mk gca rfl
attribute [local instance] gca hosted

def A : Nat := 0x1fe656b
def G : Geo where
  pb := 0x2000000400
  pe := 0x2071000000
  b := 0x2071071000
  c := 0x2072055000
  lo := 0x2000000400
  hi := 0x2038000000
  ts := 0x2038000000
  te := 0x206FFFFC00
  la := 0x2070000000
  lb := 0x2070000000

/-- Memory: these words, and 0 elsewhere.  The root 0x10000060 holds the cons at 0x2000001000, `(3 . NIL)`, NIL being 0x200002C951. -/
def ws : List (Nat × Nat) := [(0x10000E00, 0x2000000400), (0x10000E18, 0x2071071000), (0x10000F98, 0xFE4000), (0x10000DA8, 0x7B4655C30000), (0x10000048, 0x2038000000), (0x10000060, 0x2000001001),
  (0x2000001000, 6), (0x2000001008, 0x200002C951), (0x2071071018, 1), (0x2072055018, 1)]
def M (a : Nat) : UInt8 := match ws.find? fun p => p.1 ≤ a ∧ a < p.1 + 8 with
  | some p => UInt8.ofNat (p.2 / 256 ^ (a - p.1))
  | none => 0

def sp : UInt64 := 0x7FFC736FC000
/-- The registers: the root's address, from-space, the end of the copies, no old space. -/
def R (p : Nat) : UInt64 := if p = 0 then 0x10000060 else if p = 1 then 0x2038000000 else if p = 3 then 0x2000000400 else if p = 13 then 0x2038000000 else 0
def m : X where
  rip := A
  reg p := if p = 4 then sp - 8 else R p
  zf := false
  sf := false
  cf := false
  of := false
  mem := M

theorem ok : G.Ok where
  bm := ⟨by decide, by decide, by decide, by decide⟩
  cov y h := by simp only [Geo.H, G] at h ⊢; omega
  heap y h := by simp only [Geo.H, Low, Bm.In, Bm.len, G] at h ⊢; omega
  low y h := by simp only [Low, Bm.In, Bm.len, G] at h ⊢; omega
  nr _ _ := id
  ft := by decide
  fl := by decide
  tl := by decide
  al := by decide
  ne := by decide
  lim := by decide
  gsl := by decide

theorem all8 {P : Nat → Prop} [DecidablePred P] {n : Nat} (h : ∀ i, i < n → P i) : ∀ i : Nat, i < n → P i := h

theorem at_ : G.At M where
  bm := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  gate := .inl (by decide +kernel)
  gsw := by simp only [Geo.H, Bm.In, Bm.len]; decide +kernel
  ts := by decide +kernel
  rgn := by simp only [Geo.H, Bm.In, Bm.len]; decide +kernel
  ar := by decide +kernel
  arw := by simp only [Geo.H, Bm.In, Bm.len]; decide +kernel

theorem stk : G.Stk M sp 8 where
  fit := by decide +kernel
  heap y h := by simp only [Geo.H, G] at h; have : sp.toNat = 0x7FFC736FC000 := rfl; unfold Off; omega
  bm y h := by simp only [Bm.In, Bm.len, G] at h; have : sp.toNat = 0x7FFC736FC000 := rfl; unfold Off; omega
  low y h := by simp only [Low] at h; have : sp.toNat = 0x7FFC736FC000 := rfl; unfold Off; omega
  rgn := by simp only [Off]; decide +kernel
  arw := by simp only [Off]; decide +kernel
  gsw := by simp only [Off]; decide +kernel

theorem cpx : Cpx scanB A A G sp 8 M R where
  tab := ⟨Nat.le_refl _, ⟨[], by decide +kernel⟩, scan_ok, by decide +kernel, fun u _ h => by unfold gcA A at h; simp only [gca] at h; omega⟩
  ok := ok
  mem := at_
  stk := stk
  r12 := rfl
  r14 := rfl
  lo := rfl
  hi := rfl

theorem pt : Pt A sp 8 (0, 0, m.xmm, fun p => m.reg (p + 15)) 0 M R [0] m where
  rip := rfl
  stk := ⟨fun _ _ => rfl, rfl, ⟨by decide +kernel, trivial⟩, by decide, fun _ _ => rfl⟩
  reg p _ h4 := by show (if p = 4 then _ else _) = _; rw [ite_eq_right h4]
  sg := rfl
  kb h := Bool.noConfusion h

theorem isp {x : Nat} {k : Bool} (h : Isp G M (read64 M (UInt64.ofNat 0x10000060)) x k) : x = 0x2000001000 ∧ k = true := by
  have e : read64 M (UInt64.ofNat 0x10000060) = 0x2000001001 := by decide +kernel
  rw [e] at h
  constructor
  · have := congrArg UInt64.toNat h.adr
    rw [on h.lt] at this; rw [← this]; decide +kernel
  · have := h.tag; cases k
    · exact absurd this (by decide +kernel)
    · rfl

/-- Memory with the cons copied. -/
def M1 : Nat → UInt8 := cpM true M 0x2000001000 0x2038000000 16
/-- NIL is no object to be copied, so that `copy_object` stops there. -/
theorem nil_ {x : Nat} (h : Isp G M1 (read64 M1 (UInt64.ofNat 0x2038000008)) x true) : False := by
  have e : read64 M1 (UInt64.ofNat 0x2038000008) = 0x200002C951 := by decide +kernel
  rw [e] at h
  have a := congrArg UInt64.toNat h.adr
  rw [on h.lt, show ((0x200002C951 : UInt64) &&& 0xFFFFFFFFFFFFFFF0).toNat = 0x200002C950 from by decide +kernel] at a
  subst a
  exact absurd h.start (by decide +kernel)
/-- What is so while it goes along the list. -/
def K (N : Nat → UInt8) (p : Nat) : Prop := N = M1 ∧ p = 0x2038000010
theorem chk : Chk G K where
  at_ := by rintro _ _ ⟨-, rfl⟩; exact ⟨by decide, by decide⟩
  nx := by rintro _ _ x ⟨rfl, rfl⟩ _ h; exact (nil_ h).elim

/-- **The root ends up with the copy**: the machine gets to the way out, the cons is at the start of the new space, the free pointer is behind it. -/
theorem run : Reaches scanB A (fun m' => m'.rip = A + 409 ∧ m'.reg 13 = 0x2038000010 ∧ read64 m'.mem 0x10000060 = 0x2038000001 ∧ read64 m'.mem 0x2038000000 = 6 ∧
    read64 m'.mem 0x2038000008 = 0x200002C951 ∧ read64 m'.mem 0x2000001000 = 0x203800000F) m := by
  have hP : Plc G 0x2000001000 0x2038000000 16 := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have nf : ¬ Fw G (UInt64.ofNat 0x2038000000) (read64 M (UInt64.ofNat 0x2000001000)) := by decide +kernel
  have hI : Isp G M (read64 M (UInt64.ofNat 0x10000060)) 0x2000001000 true :=
    ⟨by decide +kernel, by decide +kernel, by decide, .inl ⟨by decide, by decide⟩, by decide +kernel, by decide +kernel⟩
  refine (sw_ok chk cpx rfl pt (p := 0x2038000000) (c := 0x10000060) rfl (by decide) rfl (by decide) (fun i hi => ⟨(by simp only [Off]; decide +kernel : ∀ i, i < 8 → Off sp 8 (0x10000060 + i)) i hi, id⟩) (fun _ _ _ _ _ => id) (fun x k h hf => ?_) (fun x k h _ => ?_) (fun x h _ => ?_)).reaches.mono fun m' h' => ?_
  · obtain ⟨rfl, rfl⟩ := isp h; exact absurd hf nf
  · obtain ⟨rfl, rfl⟩ := isp h; exact ⟨16, hP, by decide +kernel⟩
  · obtain ⟨rfl, -⟩ := isp h; exact ⟨rfl, rfl⟩
  · obtain ⟨M', p', R', hS, k, e13, -, -, H⟩ := h'
    cases hS with
    | stay q => exact absurd hI (q _ _)
    | seen q e _ _ hy =>
      obtain ⟨rfl, rfl⟩ := isp q
      have e := congrArg UInt64.toNat e
      rw [show read64 M (UInt64.ofNat 0x2000001000) = 6 from by decide +kernel, on (by omega), show (6 : UInt64).toNat = 6 from rfl] at e
      omega
    | copy q => have := (isp q).2; exact absurd this (by decide)
    | @list _ _ _ q _ _ hC =>
      obtain ⟨rfl, -⟩ := isp q
      cases hC with
      | next q => exact (nil_ q).elim
      | stop =>
        have C := cpM_ok at_.bm ok hP true
        have rd : ∀ a : Nat, a + 8 ≤ 0x7FFC736F0000 → read64 m'.mem (UInt64.ofNat a) = read64 (write64 (cpM true M 0x2000001000 0x2038000000 16) (UInt64.ofNat 0x10000060) (UInt64.ofNat (0x2038000000 + 1))) (UInt64.ofNat a) :=
          fun a ha => rd_agree (by omega) fun b h1 h2 => H.stk.oth b (.inl (by have : sp.toNat = 0x7FFC736FC000 := rfl; omega))
        refine ⟨H.rip, (H.reg 13 (by decide) (by decide)).trans e13, ?_, ?_, ?_, ?_⟩
        · exact (rd 0x10000060 (by decide)).trans (read64_write64 _ _ _)
        · refine (rd 0x2038000000 (by decide)).trans ((rd_wr (by decide) (by decide) (by decide)).trans ((C.wd 0 (by decide)).trans ?_)); decide +kernel
        · refine (rd 0x2038000008 (by decide)).trans ((rd_wr (by decide) (by decide) (by decide)).trans ((C.wd 1 (by decide)).trans ?_)); decide +kernel
        · exact (rd 0x2000001000 (by decide)).trans ((rd_wr (by decide) (by decide) (by decide)).trans C.fwd)
end Mvmproof.Gcp.Ex
