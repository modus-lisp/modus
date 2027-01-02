import Mvmproof.Proofs.SiteHeld

/-!
# The collection meets what is asked of it

`Held.of`: `Held`, made from `Site` and the invariant.
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Gcp

section
variable {ι : Type} [DecidableEq ι] {S : Sys ι} {K : Fxd ι} {i : ι} {d : Dm} {m0 : X} {code : List UInt8} {base A : Nat}

namespace Now
section
variable (S K d m0 code base A)
/-- The collection, short. -/
abbrev _root_.Mvmproof.Co.Cl0 : Rcx := K.coll0 S code base A d m0
abbrev _root_.Mvmproof.Co.Cl : Rcx := K.coll S code base A d m0
end

theorem r_ (a : UInt64) : (Cl S K d m0 code base A).r a = Mvmproof.read64 (K.M1 d m0) a := rfl
theorem bp_ : (Cl S K d m0 code base A).bp = m0.reg 4 - 104 := rfl
theorem tb (h : Now S K d i m0) : (Cl S K d m0 code base A).tb = K.tb := by
  have e : K.eaX m0 13 = m0.reg 4 - 104 + 18446744073709551608 := by unfold Fxd.eaX; rfl
  have q := h.rd (j := 13) (by decide)
  rw [e] at q
  unfold Rcx.tb; rw [r_, bp_, q]; unfold Fxd.evX; rfl
theorem cb (h : Now S K d i m0) : (Cl S K d m0 code base A).cb = K.cb := by
  unfold Rcx.cb; rw [h.tb, r_]; exact h.v (by simp)
theorem me (h : Now S K d i m0) : (Cl S K d m0 code base A).me = 0 := by
  unfold Rcx.me; rw [r_, show (Cl S K d m0 code base A).z.2.1 = m0.gs from rfl, h.gs]; exact h.v (by simp)
theorem ct (h : Now S K d i m0) : (Cl S K d m0 code base A).ct = S.ct := by
  unfold Rcx.ct; rw [r_]; exact h.v (by simp)
theorem ea_ {C : Rcx} (t : C.tb = K.tb) (c : C.cb = K.cb) (b : C.bp = m0.reg 4 - 104) (z1 : C.z.1 = m0.fs) (z2 : C.z.2.1 = m0.gs) : ∀ j, j < 41 → C.ea j = K.eaX m0 j
  | 0, _ => congrArg (fun x : UInt64 => UInt64.ofNat (x.toNat + 8 * 0)) b
  | 1, _ => congrArg (fun x : UInt64 => UInt64.ofNat (x.toNat + 8 * 1)) b
  | 2, _ => congrArg (fun x : UInt64 => UInt64.ofNat (x.toNat + 8 * 2)) b
  | 3, _ => congrArg (fun x : UInt64 => UInt64.ofNat (x.toNat + 8 * 3)) b
  | 4, _ => congrArg (fun x : UInt64 => UInt64.ofNat (x.toNat + 8 * 4)) b
  | 5, _ => congrArg (fun x : UInt64 => UInt64.ofNat (x.toNat + 8 * 5)) b
  | 6, _ => congrArg (fun x : UInt64 => UInt64.ofNat (x.toNat + 8 * 6)) b
  | 7, _ => congrArg (fun x : UInt64 => UInt64.ofNat (x.toNat + 8 * 7)) b
  | 8, _ => congrArg (fun x : UInt64 => UInt64.ofNat (x.toNat + 8 * 8)) b
  | 9, _ => congrArg (fun x : UInt64 => UInt64.ofNat (x.toNat + 8 * 9)) b
  | 10, _ => congrArg (fun x : UInt64 => UInt64.ofNat (x.toNat + 8 * 10)) b
  | 11, _ => congrArg (fun x : UInt64 => UInt64.ofNat (x.toNat + 8 * 11)) b
  | 12, _ => congrArg (fun x : UInt64 => UInt64.ofNat (x.toNat + 8 * 12)) b
  | 13, _ => congrArg (· + (18446744073709551608 : UInt64)) b
  | 14, _ => congrArg (· + (18446744073709551600 : UInt64)) b
  | 15, _ => congrArg (· + (18446744073709551592 : UInt64)) b
  | 16, _ => congrArg (· + (18446744073709551568 : UInt64)) b
  | 17, _ => congrArg (· + (0x10005628 : UInt64)) z1
  | 18, _ => by simp only [Rcx.ea, Fxd.eaX]
  | 19, _ => by simp only [Rcx.ea, Fxd.eaX]
  | 20, _ => congrArg (· + (192 : UInt64)) t
  | 21, _ => congrArg (· + (128 : UInt64)) t
  | 22, _ => congrArg (· + (136 : UInt64)) t
  | 23, _ => by simp only [Rcx.ea, Fxd.eaX]
  | 24, _ => by simp only [Rcx.ea, Fxd.eaX]
  | 25, _ => congrArg (· + (80 : UInt64)) t
  | 26, _ => congrArg (· + (16 : UInt64)) z2
  | 27, _ => by simp only [Rcx.ea, Fxd.eaX]
  | 28, _ => by simp only [Rcx.ea, Fxd.eaX]
  | 29, _ => by simp only [Rcx.ea, Fxd.eaX]
  | 30, _ => congrArg (· + (248 : UInt64)) t
  | 31, _ => by simp only [Rcx.ea, Fxd.eaX]
  | 32, _ => congrArg (· + (88 : UInt64)) t
  | 33, _ => congrArg (· + (48128 : UInt64)) c
  | 34, _ => congrArg (· + (48136 : UInt64)) c
  | 35, _ => congrArg (· + (0x10005630 : UInt64)) z1
  | 36, _ => by simp only [Rcx.ea, Fxd.eaX]
  | 37, _ => by simp only [Rcx.ea, Fxd.eaX]
  | 38, _ => by simp only [Rcx.ea, Fxd.eaX]
  | 39, _ => by simp only [Rcx.ea, Fxd.eaX]
  | 40, _ => by simp only [Rcx.ea, Fxd.eaX]
  | j + 41, q => absurd q (by omega)
theorem ea (h : Now S K d i m0) {j : Nat} (hj : j < 41) : (Cl S K d m0 code base A).ea j = K.eaX m0 j := ea_ h.tb h.cb rfl rfl rfl j hj

/-! ## Where things are, for the collection -/

theorem cH (h : Now S K d i m0) {y : Nat} (q : (d.lo ≤ y ∧ y < d.hi) ∨ (K.ts d ≤ y ∧ y < K.ts d + K.n + K.xt) ∨ (d.la ≤ y ∧ y < d.lb)) : K.Hz y := by
  have := h.num; have := h.ts; unfold Fxd.Hz; omega
/-- The roots are among the words that may be, or on a stack: this one's from RBP to its top, another's up to its. -/
def Dw (S : Sys ι) (K : Fxd ι) (i : ι) (m0 : X) (c : Nat) : Prop := Rw S K i c ∨ (∃ j, ((j = i ∧ (m0.reg 4).toNat - 104 ≤ c) ∨ (j ≠ i ∧ S.Y.lo j ≤ c)) ∧ c + 8 ≤ S.tpn j ∧ c % 8 = 0)

theorem rw0 {a e : UInt64} {c : Nat} (h : Gcp.Rng a e c) (h1 : a.toNat % 8 = 0) (h2 : e.toNat % 8 = 0) : c % 8 = 0 ∧ a.toNat ≤ c ∧ c + 8 ≤ e.toNat := by
  obtain ⟨k, rfl, h3⟩ := h; omega
theorem fh (h : Now S K d i m0) (j : ι) (hj : bwin K.d60 (S.Y.fs j) ≠ 0) {o : UInt64} (ho : o = 0x10000C58 ∨ o = 0x10000C60) : Mvmproof.read64 (K.M1 d m0) (bwin K.d60 (S.Y.fs j) + o) = Mvmproof.read64 m0.mem (bwin K.d60 (S.Y.fs j) + o) :=
  h.farO (.bnd j hj (by rcases ho with rfl | rfl <;> simp))
theorem hbE (h : Now S K d i m0) (j : ι) : (Cl S K d m0 code base A).hb (S.Y.fs j) = bwin K.d60 (S.Y.fs j) := by
  unfold Rcx.hb bwin; rw [r_, h.v (a := 0x10000D60) (w := K.d60) (by simp)]
/-- What a computation has bound. -/
theorem hf (h : Now S K d i m0) (j : ι) {c : Nat} (q : (Cl S K d m0 code base A).HF (S.Y.fs j) c) : K.Zb j c := by
  refine h.bnd j c ?_
  unfold Rcx.HF at q
  rw [h.hbE] at q
  unfold Rcx.hs Rcx.hn at q; unfold Bnw
  by_cases e : bwin K.d60 (S.Y.fs j) = 0
  · obtain ⟨k, hk, -⟩ := q; rw [ite_eq_left e] at hk; exact absurd hk (by omega)
  · rwa [r_, r_, h.fh j e (.inl rfl), h.fh j e (.inr rfl)] at q
theorem rec_ (h : Now S K d i m0) : (Cl S K d m0 code base A).r ((Cl S K d m0 code base A).bp + 18446744073709551568) = K.tb + 256 := by
  have e : K.eaX m0 16 = m0.reg 4 - 104 + 18446744073709551568 := by unfold Fxd.eaX; rfl
  have q := h.rd (j := 16) (by decide)
  rw [e] at q
  rw [r_, bp_, q]; unfold Fxd.evX; rfl
theorem se (h : Now S K d i m0) : (Cl S K d m0 code base A).r ((Cl S K d m0 code base A).bp + 18446744073709551568) + 120 = K.tb + 376 := by
  rw [h.rec_, UInt64.add_assoc]; rfl
theorem tpv (h : Now S K d i m0) : (Cl S K d m0 code base A).r (K.tb + 376) = S.G.top (S.id i) := by
  rw [r_, h.farO (.low (by simp)), ← h.s.rtop]; exact h.top
theorem win (h : Now S K d i m0) : (Cl S K d m0 code base A).r ((Cl S K d m0 code base A).z.1 + 0x10000C30) = S.Y.fs i := by
  rw [show (Cl S K d m0 code base A).z.1 = m0.fs from rfl, h.fs, r_, h.farO (.low (by simp))]; exact h.cst (h.s.vf i).2

/-- An entry of the coroutines' table that is not free is a waiting computation's. -/
structure Wt (S : Sys ι) (i j : ι) (C : Rcx) (e : UInt64) : Prop where
  ne : j ≠ i
  ss : (C.r (e + 8)).toNat % 8 = 0 ∧ S.Y.lo j ≤ (C.r (e + 8)).toNat
  tp : C.r (e + 16) = S.G.top (S.id j)
  wn : C.r (e + 24) = S.Y.fs j
  rg : C.r (e + 32) = 0
  dp : (C.r (S.Y.fs j + 0x10000400)).toNat ≤ 512
theorem wt (h : Now S K d i m0) {k : Nat} (hk : k < 64) (q : (Cl S K d m0 code base A).r (S.ct + UInt64.ofNat (48 * k)) ≠ 0) : ∃ j, Wt S i j (Cl S K d m0 code base A) (S.ct + UInt64.ofNat (48 * k)) := by
  have rd : ∀ o ∈ [(0 : UInt64), 8, 16, 24, 32], (Cl S K d m0 code base A).r (S.ct + UInt64.ofNat (48 * k) + o) = Mvmproof.read64 m0.mem (S.ct + UInt64.ofNat (48 * k) + o) := fun o ho => h.farO (.ent hk ho)
  have r0 := rd 0 (by simp)
  rw [UInt64.add_zero] at r0
  rw [r0] at q
  have hS := h.ok
  have hc := hS.ctl
  have xn : (UInt64.ofNat (2 * k)).toNat = 2 * k := on (by omega)
  have ix : IdOk (UInt64.ofNat (2 * k)) := ⟨by omega, by omega⟩
  obtain ⟨-, -, -, -, -, -, -, ⟨a0⟩, ⟨a1⟩, ⟨a2⟩, ⟨a3⟩, ⟨a4⟩⟩ := cpAt hS.ctl ix
  rw [xn, show 2 * k / 2 = k by omega] at a0 a1 a2 a3 a4
  have ctn : S.ct.toNat = S.G.c.toNat / 2 + 5120 := by
    unfold Sys.ct
    rw [nt_shr1, nt_add (by show _ + 10240 < _; omega)]; show (_ + 10240) / 2 = _; omega
  have en : (S.ct + UInt64.ofNat (48 * k)).toNat = S.G.c.toNat / 2 + 48 * k + 5120 := by
    rw [UInt64.toNat_add, on (by omega), ctn]; omega
  have f0 : S.ct + UInt64.ofNat (48 * k) = shrW (S.G.scan (UInt64.ofNat (2 * k))) 1 := UInt64.toNat_inj.mp (by rw [en, a0])
  have f3 : S.ct + UInt64.ofNat (48 * k) + 24 = shrW (S.G.scan (UInt64.ofNat (2 * k)) + 48) 1 := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, en, a3]; show (_ + 24) % 2 ^ 64 = _; omega)
  have f4 : S.ct + UInt64.ofNat (48 * k) + 32 = shrW (S.G.scan (UInt64.ofNat (2 * k)) + 64) 1 := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, en, a4]; show (_ + 32) % 2 ^ 64 = _; omega)
  obtain ⟨j, ne, id, ⟨s, hs⟩, wn, rg⟩ := (h.tab _ ix).resolve_left (by rw [← f0, readZ_8]; exact q)
  rw [← f3, readZ_8] at wn
  rw [← f4, readZ_8] at rg
  have dp := (h.dep j ne).1
  rw [← id] at a1 a2
  have f1 : S.ct + UInt64.ofNat (48 * k) + 8 = S.ss j := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, en]; show (_ + 8) % 2 ^ 64 = (shrW _ 1).toNat; rw [a1]; omega)
  have f2 : S.ct + UInt64.ofNat (48 * k) + 16 = S.tp j := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, en]; show (_ + 16) % 2 ^ 64 = (shrW _ 1).toNat; rw [a2]; omega)
  rw [hS.par] at hs
  unfold parOf at hs
  split at hs
  · rename_i p
    rw [← f1, ← f2, readZ_8, readZ_8, readZ_8] at p
    refine ⟨j, ne, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rd 8 (by simp)]; exact ⟨p.2.1, p.2.2.1⟩
    · rw [rd 16 (by simp)]; exact p.2.2.2
    · rw [rd 24 (by simp)]; exact wn
    · rw [rd 32 (by simp)]; exact rg
    · rw [r_, h.farO (.dep ne)]; exact dp
  · cases hs
theorem b2 {C : Rcx} {w : UInt64} (h : (C.r (w + 0x10000400)).toNat ≤ 512) : nn (C.b2 w) = 0 := by
  have e : (C.b2 w).toNat = ((C.r (w + 0x10000400)).toNat + 18446744073709551104) % 2 ^ 64 := UInt64.toNat_add ..
  unfold nn; split <;> omega
theorem b1 {C : Rcx} {w : UInt64} : nn (C.b1 w) ≤ 512 := by
  unfold Rcx.b1; split
  · decide
  · rename_i q
    rw [slt_toNat, decide_eq_true_eq] at q; unfold nn
    split
    · rename_i c; rw [ite_eq_left (by decide), ite_eq_left c] at q; have : (512 : UInt64).toNat = 512 := rfl; omega
    · omega

/-- **Each root is one of those.** -/
theorem dw (h : Now S K d i m0) {c : Nat} (q : Rts0 (Cl0 S K d m0 code base A) c) : Dw S K i m0 c := by
  have r := h.rsp; have b := h.bp
  have q : (Cl S K d m0 code base A).RA (m0.reg 4 - 104) c ∨ (Cl S K d m0 code base A).RD c := q
  rcases q with q | ⟨-, k, hk, q0, q⟩
  · unfold Rcx.RA at q
    rw [sE_h, h.se, h.tpv, h.win] at q
    rcases q with q | q | ⟨x, hx, e⟩ | ⟨-, q⟩
    · have t := (h.s.top i).1; unfold Sys.tpn at t
      obtain ⟨a1, a2, a3⟩ := rw0 q (by omega) t
      exact .inr ⟨i, .inl ⟨rfl, by omega⟩, a3, a1⟩
    · exact .inl (.inl q)
    · exact .inl (.inr (.inl ⟨x, by unfold Rcx.mn at hx; omega, e⟩))
    · exact .inl (.inr (.inr (.inl (h.hf i q))))
  · rw [h.ct] at q0 q
    obtain ⟨j, w⟩ := h.wt hk q0
    rw [w.tp, w.wn] at q
    rcases q with q | ⟨q, -⟩ | q | q | q
    · have t := (h.s.top j).1; unfold Sys.tpn at t
      obtain ⟨a1, a2, a3⟩ := rw0 q w.ss.1 t
      exact .inr ⟨j, .inr ⟨w.ne, by have := w.ss.2; omega⟩, a3, a1⟩
    · exact absurd w.rg q
    · rcases q with ⟨x, hx, e⟩ | ⟨-, x, hx, -⟩
      · exact .inl (.inr (.inr (.inr ⟨j, w.ne, .inr (.inl ⟨x, by have := b1 (C := Cl S K d m0 code base A) (w := S.Y.fs j); omega, e⟩)⟩)))
      · rw [b2 w.dp] at hx; omega
    · exact .inl (.inr (.inr (.inr ⟨j, w.ne, .inl q⟩)))
    · exact .inl (.inr (.inr (.inr ⟨j, w.ne, .inr (.inr (h.hf j q))⟩)))
end Now
end
end Mvmproof.Co
