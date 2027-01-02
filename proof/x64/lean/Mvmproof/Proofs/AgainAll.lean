import Mvmproof.Proofs.Again
import Mvmproof.Proofs.CollCall

/-!
# A check that collects, to its end

From the call of the collector at the first question of a check: the collection, the return, the second question, and either the end of the check or the end of the process.  `collN_ok` for `gc-check-n`, `collR_ok` and `collV_ok` for
`gc-check-r`.  So after a collection an allocation goes ahead exactly if what it asks for ends below the end of the space, wherever the budget has put the limit.
-/
namespace Mvmproof.Gcp
open Mvmproof

variable [Gca] [Hosted]

section
variable {C : Rcx} {s0 : UInt64} {L : List Ob} {S : Nat → Prop} {p : Nat} {M1 N : Nat → UInt8} {m m0 : X}

/-- What stays and is not among the words that are written is after the return what it was. -/
theorem Ret.stays (ho : C.Ok) (hf : C.Fin0) (E : Ended C L S p M1) (T : Ret C p M1 N m) {y : Nat} (k : C.K y) : m.mem y = N y ∧ ((∀ i, i < nW → ¬ Bw (C.wd i) y) → m.mem y = C.M0 y) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := ho.kp y k
  have bl := (ho.rt _ (hf.fr 12 (by decide))).2.1
  have sp' : (C.bp + 104).toNat = C.bp.toNat + 104 := by rw [UInt64.toNat_add]; show (_ + 104) % 2 ^ 64 = _; omega
  have fr : ¬ (C.bp.toNat ≤ y ∧ y < C.bp.toNat + 104) := fun q => by
    have := ((ho.rt _ (hf.fr ((y - C.bp.toNat) / 8) (by omega))).2.2 ((y - C.bp.toNat) % 8) (by omega)).2.2.1
    rw [show C.bp.toNat + 8 * ((y - C.bp.toNat) / 8) + (y - C.bp.toNat) % 8 = y by omega] at this
    exact this k
  have a := T.mem y h5 (by unfold Off; rw [sp']; omega)
  refine ⟨a, fun w => (a.trans (T.mm.fr y h1 ?_)).trans (E.k ho k)⟩
  rintro (q | ⟨i, hi, q⟩)
  · exact (hf.qz ho q).elim h3 h2
  · exact w i hi q

/-- **After a collection the region's block says where the program's space is**: what the heap-exhausted routine asks for. -/
theorem Ret.rgd (ho : C.Ok) (hf : C.Fin0) (gt : readZ C.M0 0x10000FF8 4 = 0 ∨ read64 C.M0 (C.G.gs + 16) = 0) (E : Ended C L S p M1) (T : Ret C p M1 N m) : (rgP m.mem m.gs = 0x10000F08 ∧ rgB m.mem m.gs = 0x10000040) ∧ Rgd m.mem (m.reg 4) m.gs C.G.ts (C.G.hi - C.G.lo) := by
  have bl := (ho.rt _ (hf.fr 12 (by decide))).2.1
  have sp' : (C.bp + 104).toNat = C.bp.toNat + 104 := by rw [UInt64.toNat_add]; show (_ + 104) % 2 ^ 64 = _; omega
  have gs : m.gs = C.G.gs := (congrArg (·.2.1) T.sg).trans ho.gs
  have off : ∀ y, C.K y → Ofr (C.bp + 104) 3 y := fun y k => ⟨by
    have fr : ¬ (C.bp.toNat ≤ y ∧ y < C.bp.toNat + 104) := fun q => by
      have := ((ho.rt _ (hf.fr ((y - C.bp.toNat) / 8) (by omega))).2.2 ((y - C.bp.toNat) % 8) (by omega)).2.2.1
      rw [show C.bp.toNat + 8 * ((y - C.bp.toNat) / 8) + (y - C.bp.toNat) % 8 = y by omega] at this
      exact this k
    unfold Off; rw [sp']; omega, id⟩
  -- a word that is read and stays
  have w8 : ∀ a : UInt64, C.Kw a → a.toNat + 8 ≤ 2 ^ 64 → (∀ i, i < nW → Ap (C.wd i) a) → read64 m.mem a = C.r a := fun a k l ap =>
    read64_agree fun i hi => (T.stays ho hf E (k i hi)).2 fun j hj q => by
      have := ap j hj; have := Bw.of l hi; unfold Bw at *; unfold Ap at *; omega
  have kg : C.Kw (C.G.gs + 16) := fun i hi => ho.own _ (.inr (.inr (.inr ⟨i, hi, rfl⟩)))
  have k4 : ∀ i : Nat, i < 4 → C.K (0x10000FF8 + i.toUInt64).toNat := fun i hi => ho.own _ (.inl ⟨(0x10000FF8, 4), by decide, by
    have := an (a := 0x10000FF8) (i := i) (by omega); rw [show (UInt64.ofNat 0x10000FF8) = 0x10000FF8 from rfl] at this
    dsimp only; omega⟩)
  have gl : (C.G.gs + 16).toNat + 8 ≤ 2 ^ 64 := by have := ho.ok.gsl; rw [UInt64.toNat_add]; show (_ + 16) % 2 ^ 64 + 8 ≤ _; omega
  have eg : readZ m.mem 0x10000FF8 4 = readZ C.M0 0x10000FF8 4 := readZ_congr fun i hi => (T.stays ho hf E (k4 i hi)).2 fun j hj q => by
    have := hf.ap0 j hj 0x10000FF8 List.mem_cons_self
    have e := an (a := 0x10000FF8) (i := i) (by omega); rw [show (UInt64.ofNat 0x10000FF8) = 0x10000FF8 from rfl] at e
    rw [e] at q; unfold Bw at q; unfold Ap at this
    have : (0x10000FF8 : UInt64).toNat = 0x10000FF8 := rfl
    omega
  have eP : rgP m.mem m.gs = 0x10000F08 := by
    unfold rgP; rw [eg, gs]
    rcases gt with g | g
    · exact ite_eq_left g
    · rw [w8 _ kg gl fun i hi => hf.ap0 i hi _ (List.mem_cons_of_mem _ List.mem_cons_self), show C.r (C.G.gs + 16) = 0 from g]
      split <;> rfl
  have m1 : ∀ {a}, a ∈ C.rd0 → read64 m.mem a = C.r a := fun {a} h => w8 a (hf.k0 a h).1 (hf.k0 a h).2 fun i hi => hf.ap0 i hi _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have r0 : (0x10000F08 : UInt64) ∈ C.rd0 := List.mem_cons_self
  have r1 : (0x10000050 : UInt64) ∈ C.rd0 := List.mem_cons_of_mem _ List.mem_cons_self
  have eB : rgB m.mem m.gs = 0x10000040 := by unfold rgB; rw [eP, m1 r0, hf.reg]; rfl
  have te := hf.te; have tm := hf.tm
  rw [T.rsp]
  refine ⟨⟨eP, eB⟩, ⟨by omega, fun _ _ => ⟨id, id⟩⟩, fun i hi => off _ (k4 i hi), fun _ i hi => ?_, fun i hi => ?_, fun o ho' i hi => ?_, ?_, ?_, by omega⟩
  · rw [gs]; exact off _ (kg i hi)
  · rw [eP]; exact off _ ((hf.k0 _ r0).1 i hi)
  · rw [eB]
    rcases ho' with rfl | rfl
    · exact off _ ((hf.kw 0 (nW_4 (by decide))).1 i hi)
    · exact off _ ((hf.k0 _ r1).1 i hi)
  · rw [eB]
    exact (read64_agree fun i hi => (T.stays ho hf E ((hf.kw 0 (nW_4 (by decide))).1 i hi)).1).trans ((T.mm.v 0 (nW_4 (by decide))).trans Vz_0)
  · rw [eB]; exact (m1 r1).trans hf.n

/-- **The first thread's collector, called at `m0`**, with all that is asked of the heap, the threads, the coroutines and the code; the heap-exhausted routine is in the code too, 1675 bytes after `scan_word`. -/
structure Site (C : Rcx) (s0 : UInt64) (m0 : X) : Prop where
  all : C.All s0
  fin : C.Fin
  code : C.Code
  codeS : C.CodeS
  en : RtAt C.code C.base gcA enT
  gc : gcA + 2017 = C.A - 8250
  tab : RtAt C.code C.base C.A scanT
  ra : RtAt C.code C.base (C.A + 1675) raT
  stk : C.G.Stk C.M0 C.sp 15
  ent : Ent C m0
  /-- the return address does not look like a pointer to an object -/
  np : ∀ x k, ¬ Isp C.G C.M0 (UInt64.ofNat (m0.rip + 5)) x k

/-- The collector is back: `p` is the end of the copies, where the free pointer is. -/
structure Back (C : Rcx) (m0 : X) (p : Nat) (m : X) : Prop where
  ret : ∃ L S M1 N, Ended C L S p M1 ∧ Ret C p M1 N m
  rip : m.rip = m0.rip + 5
  rgd : Rgd m.mem (m.reg 4) m.gs C.G.ts (C.G.hi - C.G.lo)
  r12 : m.reg 12 = UInt64.ofNat p
  r14 : m.reg 14 = UInt64.ofNat (C.lm p)
  lt : p < C.lim
  l63 : C.lim < 2 ^ 61

theorem Site.back (I : Site C s0 m0) : Reaches C.code C.base (fun m' => (∃ p, Back C m0 p m') ∨ C.Over ∧ Spent C.code C.base m') (called m0) := by
  refine (entry_ok I.ent I.all I.fin (I.en.c Hosted.no) I.gc (I.tab.c Hosted.no) I.stk).trans fun m1 ⟨R, hx, h13, h5, H⟩ => (coll_ok (fun _ => rfl) (fun _ _ _ => ⟨id, id⟩) I.all I.fin I.code I.codeS hx h13 h5 H).mono fun m2 h => (h.imp_right And.right).imp_left ?_
  rintro ⟨L, S, p, M1, N, E, T⟩
  have te := I.fin.te; have tm := I.fin.tm
  refine ⟨p, ⟨L, S, M1, N, E, T⟩, ?_, T.rgd I.all.ok I.fin.toFin0 I.all.at_.gate E |>.2, T.r12, T.r14, T.lt Hosted.no, by unfold Rcx.lim; omega⟩
  have v := I.ent.em.v 12 (by decide)
  rw [ea_fp (by omega)] at v
  have v : read64 C.M0 (UInt64.ofNat (C.bp.toNat + 8 * 12)) = UInt64.ofNat (m0.rip + 5) := v
  have r := E.rt _ (I.fin.fr 12 (by decide))
  rw [v] at r
  rcases r with ⟨-, e⟩ | ⟨o, -, i, -⟩
  · rw [T.rip]; exact (congrArg UInt64.toNat e).trans (on I.ent.rip)
  · exact absurd i (I.np _ _)

/-- After a check that collected: what is asked for, ending at `e`, ends below the end of the space, and the run is after the check with a limit above that, the registers `R` else; or it does not, and the process ends;
or it ended in the collection, the space being too full for what can be reached. -/
def Asked (C : Rcx) (m0 : X) (fin : Nat) (e : X → UInt64) (R : X → Nat → UInt64) (m' : X) : Prop :=
  (∃ p m1, Back C m0 p m1 ∧ (Went (C.lm p) C.G.ts (C.G.hi - C.G.lo) (e m1) fin m1 (R m1) m' ∨ C.lim ≤ (e m1).toNat ∧ Unfit C.code C.base m')) ∨ C.Over ∧ Spent C.code C.base m'

theorem Site.nB (I : Site C s0 m0) : C.A + 1675 ≠ gcA := by have := I.gc; omega

section
variable {a : Nat} {g0 g rest : List UInt8}

/-- **`gc-check-n`** that collects. -/
theorem Site.n (I : Site C s0 m0) {k : Nat} (k0 : 0 < k) (k1 : k < 2 ^ 31) (hb : C.base ≤ a) (h0 : g0.length = 5) (hd : C.code.drop (a - C.base) = gcCheckNT k g0 (some (0xE8 :: g)) ++ rest) :
    let q := (eLea 0 12 k).length + 9
    m0.rip = a + q → Calls (C.A + 1675) (a + q + 5 + q) g → a + q + 5 + q + 5 < 2 ^ 64 →
    Reaches C.code C.base (Asked C m0 (a + (gcCheckNT k g0 (some (0xE8 :: g))).length) (fun m => m.reg 12 + UInt64.ofNat k) fun m => upd m.reg 0 (m.reg 12 + UInt64.ofNat k)) (called m0) := by
  intro q hm hg hx
  refine I.back.trans fun m1 h => ?_
  rcases h with ⟨p, h⟩ | h
  rotate_left
  · exact .done (.inr h)
  have lt := h.lt; have l63 := h.l63
  have e : m1.reg 12 + UInt64.ofNat k = UInt64.ofNat (p + k) := by rw [h.r12, UInt64.ofNat_add]
  refine (againN_ok (I.ra.c Hosted.no) I.nB k0 k1 hb h0 hd hg hx (by rw [h.rip, hm]) h.rgd h.r12 h.r14 (C.lm_le p) (by omega)).reaches.mono fun m2 h2 => .inl ⟨p, m1, h, ?_⟩
  dsimp only
  rw [e, on (show p + k < 2 ^ 64 by omega)]
  exact h2

/-- **`gc-check-r`** that collects, the count in a register but VR.  `he`: after the collection the count is none that wraps. -/
theorem Site.r (I : Site C s0 m0) {r kind : Nat} (h16 : r ≠ 16) (hb : C.base ≤ a) (h0 : g0.length = 5) (hd : C.code.drop (a - C.base) = gcCheckRT r kind g0 (some (0xE8 :: g)) ++ rest)
    (he : ∀ p m1, Back C m0 p m1 → (checkEnd (m1.reg 12) (vget m1 r) kind).toNat < 2 ^ 63) :
    let q := (checkEndT r kind).length + 9
    m0.rip = a + q → Calls (C.A + 1675) (a + q + 5 + q) g → a + q + 5 + q + 5 < 2 ^ 64 →
    Reaches C.code C.base (Asked C m0 (a + (gcCheckRT r kind g0 (some (0xE8 :: g))).length) (fun m => checkEnd (m.reg 12) (vget m r) kind) fun m => upd m.reg 0 (checkEnd (m.reg 12) (vget m r) kind)) (called m0) := by
  intro q hm hg hx
  refine I.back.trans fun m1 h => ?_
  rcases h with ⟨p, h⟩ | h
  · exact (againR_ok (I.ra.c Hosted.no) I.nB h16 hb h0 hd hg hx (by rw [h.rip, hm]) h.rgd h.r14 (C.lm_le p) (he p m1 h) fun _ _ _ => id).reaches.mono fun m2 h2 => .inl ⟨p, m1, h, h2⟩
  · exact .done (.inr h)

/-- **`gc-check-r`** that collects, the count in VR, which is pushed before the check and popped after it. -/
theorem Site.v (I : Site C s0 m0) {kind : Nat} (hb : C.base ≤ a) (h0 : g0.length = 5) (hd : C.code.drop (a - C.base) = gcCheckRT 16 kind g0 (some (0xE8 :: g)) ++ rest)
    (hs : C.bp.toNat + 112 ≤ 2 ^ 64) (he : ∀ p m1, Back C m0 p m1 → (checkEnd (m1.reg 12) (read64 m1.mem (m1.reg 4)) kind).toNat < 2 ^ 63) :
    let q := (checkEndT 16 kind).length + 9
    m0.rip = a + 1 + q → Calls (C.A + 1675) (a + 1 + q + 5 + q) g → a + 1 + q + 5 + q + 5 < 2 ^ 64 →
    Reaches C.code C.base (Asked C m0 (a + (gcCheckRT 16 kind g0 (some (0xE8 :: g))).length) (fun m => checkEnd (m.reg 12) (read64 m.mem (m.reg 4)) kind) fun m => upd (upd m.reg 0 (read64 m.mem (m.reg 4))) 4 (m.reg 4 + 8)) (called m0) := by
  intro q hm hg hx
  refine I.back.trans fun m1 h => ?_
  rcases h with ⟨p, h⟩ | h
  · refine (againV_ok (I.ra.c Hosted.no) I.nB hb h0 hd hg hx (by rw [h.rip, hm]) ?_ h.rgd h.r14 (C.lm_le p) (he p m1 h) fun _ _ => id).reaches.mono fun m2 h2 => .inl ⟨p, m1, h, h2⟩
    obtain ⟨_, _, _, _, _, T⟩ := h.ret
    rw [T.rsp, UInt64.toNat_add]; show (_ + 104) % 2 ^ 64 + 8 ≤ _; omega
  · exact .done (.inr h)
end
end
end Mvmproof.Gcp
