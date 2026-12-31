import A64proof.Proofs.ComeAll
import A64proof.Proofs.Stw

/-!
# The threads side by side: whose word is whose

`Tk`, `Sf` and `Pk` have for each place of the handshake's model the words that a thread writes there (`may`) and those that others must leave alone (`own`).  Here are all threads' words at once (`Lc`), 16 threads, each once (`Wl.Ok`):

* `Sf.lc`, `Tk.lc`: which of them a word of a thread's piece is.
* `Lc.wr i p a`: thread `i`, at `p`, may write `a`; `Lc.ow i p a`: at `p` it needs that others leave `a` alone.
* `clash`: **no two threads get in each other's way.**  Three words are written by one thread and needed by another at other times: region 0's frontier, its count and its limit; that the times do not meet is the handshake's own invariant (`Stw.Inv`).
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- A word, or a stack.  `fix`: no one writes it (where the thread table is, are there regions, are there threads); `fi`: the same, of thread `i` (its CPU's block, that one's number, its region).
`sh`: for all (the flag; does the collector sleep; how many wait; four counts of sleeps).  `r0`: region 0's count and its limit.  `fr`: the frontier in the block of thread `i`'s region.
`st`, `mi`: thread `i`'s state; the count it has noted, the SP it has published.  `sk`: its stack. -/
inductive Lc
  | fix (k : Nat) | fi (i k : Nat) | sh (k : Nat) | r0 (k : Nat) | fr (i : Nat) | st (i : Nat) | mi (i k : Nat) | sk (i : Nat)
  deriving DecidableEq, Repr
def Lc.ok : Lc → Prop
  | .fix k => k < 3 | .fi i k => i < 16 ∧ k < 3 | .sh k => k < 7 | .r0 k => k < 2 | .fr i | .st i | .sk i => i < 16 | .mi i k => i < 16 ∧ k < 2

/-- Where things are: the code; the thread table's page; of each thread TPIDR_EL0, its region's block, its CPU's block, and from where to where its stack is. -/
structure Wl where
  code : List UInt32
  base : Nat
  da : UInt64
  tp : Nat → UInt64
  rb : Nat → UInt64
  cb : Nat → UInt64
  lo : Nat → Nat
  hi : Nat → Nat

namespace Wl
def ad (L : Wl) : Lc → UInt64
  | .fix 0 => 0x10000DA8 | .fix 1 => 0x10000FF8 | .fix _ => L.da + 0x13050
  | .fi i 0 => 0x1000FFE8 + L.tp i | .fi i 1 => L.cb i + 16 | .fi i _ => 0x10000F08 + UInt64.ofNat (2 * i) <<< (2 : Nat).toUInt64
  | .sh 0 => 0x10000FC8 | .sh 1 => L.da + 0x130C0 | .sh 2 => L.da + 0x130C8 | .sh 3 => L.da + 0x130D0 | .sh 4 => L.da + 0x130D8 | .sh 5 => L.da + 0x130E0 | .sh _ => L.da + 0x130E8
  | .r0 0 => 0x10000060 | .r0 _ => 0x10000078
  | .fr i => L.rb i + 48
  | .st i => L.da + 0x13100 + UInt64.ofNat (128 * i) + 104
  | .mi i 0 => 0x10005010 + L.tp i | .mi i _ => L.da + 0x13100 + UInt64.ofNat (128 * i) + 112
  | .sk _ => 0
/-- Byte `y` is one of its. -/
def has (L : Wl) : Lc → Nat → Prop
  | .sk i, y => L.lo i ≤ y ∧ y < L.hi i
  | a, y => Bw (L.ad a) y
/-- No byte is in two of them; region 0 is the first thread's. -/
structure Ok (L : Wl) : Prop where
  sep : ∀ a b, a.ok → b.ok → ∀ y, L.has a y → L.has b y → a = b
  ln : ∀ a, a.ok → (L.ad a).toNat + 8 ≤ 2 ^ 64
  rb : ∀ i, i < 16 → (i = 0 ↔ L.rb i = 0x10000040)
end Wl

/-! ## Which word a word of a piece is -/

/-- The piece is thread `i`'s. -/
structure Sf.Of (L : Wl) (i : Nat) (C : Sf) : Prop where
  code : C.code = L.code
  base : C.base = L.base
  me : C.me = i
  da : C.da = L.da
  tp : C.z.1 = L.tp i
  rb : C.rb = if C.u = 2 then 0x10000040 else L.rb i
  cb : C.cb = L.cb i
  lo : L.lo i + 64 ≤ C.sp.toNat
  hi : C.sp.toNat + 8 ≤ L.hi i
structure Tk.Of (L : Wl) (i : Nat) (C : Tk) : Prop where
  code : C.code = L.code
  base : C.base = L.base
  me : C.me = i
  da : C.da = L.da
  tp : C.z.1 = L.tp i
  rb : C.rb = L.rb i
  cb : C.cb = L.cb i
  lo : L.lo i + 48 ≤ C.sp.toNat
  hi : C.sp.toNat + 32 ≤ L.hi i
  top : L.hi i < 2 ^ 64

/-- `f`: whose region's block it is that piece has. -/
def Sf.lc (f i : Nat) : Nat → Lc
  | 8 => .fix 0 | 9 => .fi i 0 | 10 => .fi i 1 | 11 => .fi i 2 | 12 => .fix 1 | 13 => .fix 2 | 14 => .mi i 0 | 15 => .mi i 1 | 17 => .fr f | 18 => .r0 0 | 19 => .r0 1
  | 20 => .sh 0 | 21 => .sh 1 | 22 => .sh 2 | 23 => .sh 5 | 24 => .sh 6 | 25 => .st i | _ => .sk i
def Tk.lc (i : Nat) : Nat → Lc
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => .sk i
  | 10 => .fix 0 | 11 => .fi i 0 | 12 => .fi i 1 | 13 => .fi i 2 | 14 => .fix 1 | 15 => .sh 0 | 16 => .sh 1 | 17 => .sh 3 | 18 => .sh 4 | 19 => .fr i | 20 => .mi i 1 | 21 => .sh 2 | 22 => .sh 5 | 23 => .sh 6
  | k => .st (k - 24)

theorem dn {a : UInt64} {k : Nat} (h : k ≤ a.toNat) (hk : k < 2 ^ 64 := by decide) (h0 : 0 < k := by decide) : (a + UInt64.ofNat (2 ^ 64 - k)).toNat = a.toNat - k := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 2 ^ 64 - k < 2 ^ 64 by omega)]
  have := a.toNat_lt; omega
theorem upp {a : UInt64} {k : Nat} (h : a.toNat + k < 2 ^ 64) : (a + UInt64.ofNat k).toNat = a.toNat + k := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

section
variable {L : Wl} {i j : Nat} {C : Sf} {T : Tk} {p q : Stw.Pc} {a : Lc} {s : Stw.S}

theorem Sf.Of.has (h0 : L.rb 0 = 0x10000040) (h : C.Of L i) {k y : Nat} (hk : k < 26) (hy : Bw (C.w k) y) : L.has (Sf.lc (if C.u = 2 then 0 else i) i k) y := by
  have h1 := h.lo; have h2 := h.hi
  have sk : ∀ d, 0 < d → d ≤ 64 → 8 ≤ d → Bw (C.sp + UInt64.ofNat (2 ^ 64 - d)) y → L.has (.sk i) y := fun d h0 h3 h4 q => by
    have := dn (a := C.sp) (k := d) (by omega) (by omega) h0
    unfold Bw at q; rw [this] at q; exact ⟨by omega, by omega⟩
  match k, hk with
  | 0, _ => exact sk 64 (by decide) (by decide) (by decide) hy
  | 1, _ => exact sk 56 (by decide) (by decide) (by decide) hy
  | 2, _ => exact sk 48 (by decide) (by decide) (by decide) hy
  | 3, _ => exact sk 40 (by decide) (by decide) (by decide) hy
  | 4, _ => exact sk 32 (by decide) (by decide) (by decide) hy
  | 5, _ => exact sk 24 (by decide) (by decide) (by decide) hy
  | 6, _ => exact sk 16 (by decide) (by decide) (by decide) hy
  | 7, _ => exact sk 8 (by decide) (by decide) (by decide) hy
  | 8, _ => exact hy
  | 9, _ => show Bw (0x1000FFE8 + L.tp i) y; rw [← h.tp]; exact hy
  | 10, _ => show Bw (L.cb i + 16) y; rw [← h.cb]; exact hy
  | 11, _ => show Bw (0x10000F08 + UInt64.ofNat (2 * i) <<< (2 : Nat).toUInt64) y; rw [← h.me]; exact hy
  | 12, _ => exact hy
  | 13, _ => show Bw (L.da + _) y; rw [← h.da]; exact hy
  | 14, _ => show Bw (0x10005010 + L.tp i) y; rw [← h.tp]; exact hy
  | 15, _ => show Bw (L.da + 0x13100 + UInt64.ofNat (128 * i) + 112) y; rw [← h.da, ← h.me]; exact hy
  | 16, _ => exact ⟨by have t : C.sp.toNat ≤ y := hy.1; exact Nat.le_trans (by omega) t, by have t : y < C.sp.toNat + 8 := hy.2; exact Nat.lt_of_lt_of_le t h2⟩
  | 17, _ =>
    show Bw (L.rb (if C.u = 2 then 0 else i) + 48) y
    have e : L.rb (if C.u = 2 then 0 else i) = C.rb := by
      rw [h.rb]; by_cases u : C.u = 2
      · rw [ite_eq_left u, ite_eq_left u]; exact h0
      · rw [ite_eq_right u, ite_eq_right u]
    rw [e]; exact hy
  | 18, _ | 19, _ | 20, _ => exact hy
  | 21, _ | 22, _ | 23, _ | 24, _ => show Bw (L.da + _) y; rw [← h.da]; exact hy
  | 25, _ => show Bw (L.da + 0x13100 + UInt64.ofNat (128 * i) + 104) y; rw [← h.da, ← h.me]; exact hy
  | k + 26, _ => omega

theorem Tk.Of.has (h : T.Of L i) {k y : Nat} (hk : k < 40) (hy : Bw (T.w k) y) : L.has (Tk.lc i k) y := by
  have h1 := h.lo; have h2 := h.hi; have h3 := h.top
  have sk : ∀ d, 0 < d → d ≤ 48 → 8 ≤ d → Bw (T.sp + UInt64.ofNat (2 ^ 64 - d)) y → L.has (.sk i) y := fun d h0 h3 h4 q => by
    have := dn (a := T.sp) (k := d) (by omega) (by omega) h0
    unfold Bw at q; rw [this] at q; exact ⟨by omega, by omega⟩
  have up : ∀ d, d ≤ 24 → Bw (T.sp + UInt64.ofNat d) y → L.has (.sk i) y := fun d h4 q => by
    have := upp (a := T.sp) (k := d) (by omega)
    unfold Bw at q; rw [this] at q; exact ⟨by omega, by omega⟩
  match k, hk with
  | 0, _ => exact up 0 (by decide) (by rw [show T.sp + UInt64.ofNat 0 = T.sp from UInt64.add_zero _]; exact hy)
  | 1, _ => exact up 8 (by decide) hy
  | 2, _ => exact up 16 (by decide) hy
  | 3, _ => exact up 24 (by decide) hy
  | 4, _ => exact sk 48 (by decide) (by decide) (by decide) hy
  | 5, _ => exact sk 40 (by decide) (by decide) (by decide) hy
  | 6, _ => exact sk 32 (by decide) (by decide) (by decide) hy
  | 7, _ => exact sk 24 (by decide) (by decide) (by decide) hy
  | 8, _ => exact sk 16 (by decide) (by decide) (by decide) hy
  | 9, _ => exact sk 8 (by decide) (by decide) (by decide) hy
  | 10, _ | 14, _ | 15, _ => exact hy
  | 11, _ => show Bw (0x1000FFE8 + L.tp i) y; rw [← h.tp]; exact hy
  | 12, _ => show Bw (L.cb i + 16) y; rw [← h.cb]; exact hy
  | 13, _ => show Bw (0x10000F08 + UInt64.ofNat (2 * i) <<< (2 : Nat).toUInt64) y; rw [← h.me]; exact hy
  | 16, _ | 17, _ | 18, _ | 21, _ | 22, _ | 23, _ => show Bw (L.da + _) y; rw [← h.da]; exact hy
  | 19, _ => show Bw (L.rb i + 48) y; rw [← h.rb]; exact hy
  | 20, _ => show Bw (L.da + 0x13100 + UInt64.ofNat (128 * i) + 112) y; rw [← h.da, ← h.me]; exact hy
  | k + 24, _ =>
    show Bw (L.da + 0x13100 + UInt64.ofNat (128 * k) + 104) y
    rw [← h.da, show T.da + 0x13100 + UInt64.ofNat (128 * k) + 104 = T.da + 0x13168 + UInt64.ofNat (128 * k) by rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.add_comm _ 104, ← UInt64.add_assoc 0x13100, ← UInt64.add_assoc]; rfl]
    exact hy

/-! ## Who writes what, and who needs what -/

/-- Thread `i`, at `p`, may write it. -/
def Lc.wr (i : Nat) (p : Stw.Pc) : Lc → Prop
  | .fix _ | .fi _ _ => False | .sh _ => True | .st j | .mi j _ | .sk j => j = i
  | .fr j => (j = i ∧ (p = .sPub ∨ ∃ b, p = .pPub b)) ∨ (j = 0 ∧ p = .front)
  | .r0 k => p = .clear ∧ k = 1
/-- Thread `i`, at `p`, needs that no other writes it. -/
def Lc.ow (i : Nat) (p : Stw.Pc) : Lc → Prop
  | .fix _ | .fi _ _ => True | .sh _ => False | .st j | .mi j _ | .sk j => j = i
  | .fr j => (j = i ∧ (p = .sSt ∨ ∃ b, p = .pPub b ∨ p = .p1 b ∨ p = .pOut b)) ∨ (j = 0 ∧ p = .clear)
  | .r0 _ => p = .clear

/-- **No thread writes what another one needs.** -/
theorem clash (h : Stw.Inv 16 true s) (hi : (s.th i).pc = p) (hj : (s.th j).pc = q) (n : i ≠ j) (w : a.wr i p) (o : a.ow j q) : False := by
  -- the holder has waited for all others
  have quiet : ∀ {j k : Nat}, j ≠ k → ((s.th j).pc = .front ∨ (s.th j).pc = .clear) → (s.th k).pc.quiet true = true := fun {j k} n e => by
    have fl : s.flag = some j := (h.hold j).1 (by rcases e with e | e <;> rw [e] <;> rfl)
    exact (h.own k).past (by unfold Stw.S.q Stw.S.ph; rw [fl]; rcases e with e | e <;> simp [e, Stw.Pc.passed, n])
  have one : ∀ {j k : Nat}, (s.th j).pc.holds = true → (s.th k).pc.holds = true → j = k := fun {j k} a b => by
    have := (h.hold j).1 a; rw [(h.hold k).1 b] at this; cases this; rfl
  cases a with
  | fix k => exact w
  | fi k l => exact w
  | sh k => exact o
  | st k => exact n (w.symm.trans o)
  | mi k l => exact n (w.symm.trans o)
  | sk k => exact n (w.symm.trans o)
  | r0 k => exact n (one (by rw [hi, show p = .clear from w.1]; rfl) (by rw [hj, show q = .clear from o]; rfl))
  | fr k =>
    rcases w with ⟨rfl, w⟩ | ⟨rfl, rfl⟩ <;> rcases o with ⟨e, o⟩ | ⟨e, rfl⟩
    · exact n e
    · have := quiet (Ne.symm n) (.inr hj)
      rw [hi] at this
      rcases w with rfl | ⟨b, rfl⟩ <;> cases this
    · have := quiet n (.inl hi)
      rw [hj] at this
      rcases o with rfl | ⟨b, rfl | rfl | rfl⟩ <;> cases this
    · exact n (one (by rw [hi]; rfl) (by rw [hj]; rfl))
end
/-! ## The words of each piece, so sorted -/

section
variable {L : Wl} {i j : Nat} {C : Sf} {T : Tk} {p q : Stw.Pc} {a : Lc} {s : Stw.S} {g : Gh} {m : A64proof.A} {M M' : Nat → UInt8} {v : UInt64} {f k : Nat}

theorem Sf.lc_ok (hf : f < 16) (hi : i < 16) (k : Nat) : (Sf.lc f i k).ok := by unfold lc; split <;> simp [Lc.ok, hf, hi]
theorem Tk.lc_ok (hi : i < 16) (hk : k < 40) : (Tk.lc i k).ok := by
  unfold lc; split <;> first | (simp [Lc.ok, hi]; done) | (show _ - 24 < 16; omega)

/-- The block that the piece has is its thread's region's, but where the flag is given back: there it is region 0's. -/
def Fp (f i : Nat) (p : Stw.Pc) : Prop := (p = .front ∨ p = .clear → f = 0) ∧ (p = .sPub ∨ p = .sSt ∨ (∃ b, p = .pPub b ∨ p = .p1 b ∨ p = .pOut b) → f = i)
theorem Sf.may_wr (h : Fp f i p) (hk : k ∈ may p) : k < 26 ∧ (Sf.lc f i k).wr i p := by
  unfold may at hk; split at hk <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;> (try rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> (try rcases hk with rfl | rfl | rfl | rfl | rfl | rfl) <;> (try rcases hk with rfl | rfl | rfl | rfl | rfl) <;> (try rcases hk with rfl | rfl | rfl) <;> (try subst hk) <;>
    refine ⟨by decide, ?_⟩ <;> first | rfl | trivial | exact ⟨rfl, rfl⟩ | exact .inl ⟨h.2 (.inl rfl), .inl rfl⟩ | exact .inr ⟨h.1 (.inl rfl), rfl⟩
theorem Sf.own_ow (h : Fp f i p) (hk : k < own p ∨ k = 25) : k < 26 ∧ (Sf.lc f i k).ow i p := by
  have h16 : k < 16 ∨ k = 25 ∨ k = 16 → (Sf.lc f i k).ow i p := by
    intro q
    have : k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 25] := by simp; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | trivial
  by_cases q : k < 16 ∨ k = 25 ∨ k = 16
  · exact ⟨by omega, h16 q⟩
  · unfold own at hk
    split at hk
    · obtain rfl : k = 17 := by omega
      exact ⟨by decide, .inl ⟨h.2 (.inr (.inl rfl)), .inl rfl⟩⟩
    · omega
    · omega
    · have : k = 17 ∨ k = 18 ∨ k = 19 := by omega
      rcases this with rfl | rfl | rfl
      · exact ⟨by decide, .inr ⟨h.1 (.inr rfl), rfl⟩⟩
      · exact ⟨by decide, rfl⟩
      · exact ⟨by decide, rfl⟩
    · omega

theorem Sf.mayP_wr (h : Fp f i p) (hk : k ∈ mayP p) : k < 26 ∧ (Sf.lc f i k).wr i p := by
  unfold mayP at hk; split at hk
  · rename_i b; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, ?_⟩ <;> first | rfl | exact .inl ⟨h.2 (.inr (.inr ⟨b, .inl rfl⟩)), .inr ⟨b, rfl⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk; exact ⟨by decide, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, ?_⟩ <;> first | rfl | trivial
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> refine ⟨by decide, ?_⟩ <;> first | rfl | trivial
  · exact may_wr h hk
theorem Sf.ownP_ow (h : Fp f i p) (hk : k ∈ ownP p) : k < 26 ∧ (Sf.lc f i k).ow i p := by
  have pk : ∀ b, (p = .pPub b ∨ p = .p1 b ∨ p = .pOut b) → k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 25] → k < 26 ∧ (Sf.lc f i k).ow i p := fun b hp hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, ?_⟩ <;> first | rfl | trivial | exact .inl ⟨h.2 (.inr (.inr ⟨b, hp⟩)), .inr ⟨b, hp⟩⟩
  unfold ownP at hk; split at hk
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, ?_⟩ <;> first | rfl | trivial
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, ?_⟩ <;> first | rfl | trivial
  · rename_i b; exact pk b (.inl rfl) hk
  · rename_i b; exact pk b (.inr (.inl rfl)) hk
  · rename_i b; exact pk b (.inr (.inr rfl)) hk
  · refine own_ow h ?_
    rcases List.mem_append.mp hk with hk | hk
    · exact .inl (List.mem_range.mp hk)
    · exact .inr (List.mem_singleton.mp hk)

theorem Tk.may_wr (hi : T.me = i) (hi16 : i < 16) (hk : k ∈ T.may p) : k < 40 ∧ (Tk.lc i k).wr i p := by
  have me : Tk.lc i (24 + i) = .st i := (by decide : ∀ i, i < 16 → Tk.lc i (24 + i) = .st i) i hi16
  unfold may at hk; split at hk
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> refine ⟨by decide, ?_⟩ <;> first | rfl | trivial
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, ?_⟩ <;> first | rfl | trivial
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hk
    unfold Pk.may at hn; split at hn <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    · rename_i b _ _
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨T.g_lt (by omega) _, ?_⟩ <;> first | rfl | exact .inl ⟨rfl, .inr ⟨b, rfl⟩⟩
    · subst hn; show 24 + T.me < 40 ∧ (Tk.lc i (24 + T.me)).wr i _; rw [hi, me]; exact ⟨by omega, rfl⟩
    · rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨T.g_lt (by omega) _, ?_⟩ <;> first | rfl | trivial
    · rcases hn with rfl | rfl
      · show 24 + T.me < 40 ∧ (Tk.lc i (24 + T.me)).wr i _; rw [hi, me]; exact ⟨by omega, rfl⟩
      · exact ⟨T.g_lt (by omega) _, trivial⟩
theorem Tk.own_ow (hi : T.me = i) (hi16 : i < 16) (hk : k ∈ T.own p) : k < 40 ∧ (Tk.lc i k).ow i p := by
  have me : Tk.lc i (24 + i) = .st i := (by decide : ∀ i, i < 16 → Tk.lc i (24 + i) = .st i) i hi16
  have pk : ∀ b, (p = .pPub b ∨ p = .p1 b ∨ p = .pOut b) → (Tk.lc i 19).ow i p := fun b hp => .inl ⟨rfl, .inr ⟨b, hp⟩⟩
  unfold own at hk; split at hk <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (rw [hi, me]; exact ⟨by omega, rfl⟩) | (refine ⟨by decide, ?_⟩; first | rfl | trivial)
  · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (rw [hi, me]; exact ⟨by omega, rfl⟩) | (refine ⟨by decide, ?_⟩; first | rfl | trivial)
  · rename_i b
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (rw [hi, me]; exact ⟨by omega, rfl⟩) | (refine ⟨by decide, ?_⟩; first | rfl | trivial | exact pk b (.inl rfl))
  · rename_i b
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (rw [hi, me]; exact ⟨by omega, rfl⟩) | (refine ⟨by decide, ?_⟩; first | rfl | trivial | exact pk b (.inr (.inl rfl)))
  · rename_i b
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (rw [hi, me]; exact ⟨by omega, rfl⟩) | (refine ⟨by decide, ?_⟩; first | rfl | trivial | exact pk b (.inr (.inr rfl)))
  · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (rw [hi, me]; exact ⟨by omega, rfl⟩) | (refine ⟨by decide, ?_⟩; first | rfl | trivial)

/-! ## What a step leaves as it was -/

/-- Of the words here, only such are other than before as thread `i` may write at `p`. -/
def Wl.Lets (L : Wl) (i : Nat) (p : Stw.Pc) (M M' : Nat → UInt8) : Prop := ∀ a, a.ok → ¬ a.wr i p → ∀ y, L.has a y → M' y = M y

theorem Sf.lets (ok : L.Ok) (o : C.Of L i) (hi : i < 16) (h : Fp (if C.u = 2 then 0 else i) i p) {ls : List Nat} (hl : ∀ k ∈ ls, k ∈ may p ∨ k ∈ mayP p) (K : C.Kept ls M M') : L.Lets i p M M' := fun a ha hw y hy => K y fun k hk hb => by
  obtain ⟨h1, h2⟩ := (hl k hk).elim (may_wr h) (mayP_wr h)
  have e := ok.sep _ _ ha (Sf.lc_ok (by split <;> omega) hi k) y hy (o.has ((ok.rb 0 (by decide)).mp rfl) h1 hb)
  subst e; exact hw h2
theorem Tk.lets (ok : L.Ok) (o : T.Of L i) (hi : i < 16) (K : T.Kept (T.may p) M M') : L.Lets i p M M' := fun a ha hw y hy => K y fun k hk hb => by
  obtain ⟨h1, h2⟩ := may_wr o.me hi hk
  have e := ok.sep _ _ ha (Tk.lc_ok hi h1) y hy (o.has h1 hb)
  subst e; exact hw h2

theorem Wl.Lets.rd (ok : L.Ok) (h : L.Lets i p M M') (ha : a.ok) (hn : ¬ a.wr i p) (hs : ∀ k, a ≠ .sk k) : read64 M' (L.ad a) = read64 M (L.ad a) :=
  read64_agree fun k hk => h a ha hn _ (by
    have b := Bw.of (ok.ln a ha) hk
    unfold Wl.has; split
    · exact absurd rfl (hs _)
    · exact b)
/-- What another thread needs is as it was. -/
theorem Wl.Lets.need (h : L.Lets j q M M') (I : Stw.Inv 16 true s) (hj : (s.th j).pc = q) (hi : (s.th i).pc = p) (n : j ≠ i) (ha : a.ok) (o : a.ow i p) {y : Nat} (hy : L.has a y) : M' y = M y :=
  h a ha (fun w => clash I hj hi n w o) y hy

/-- Where a piece is: only one of them gives the flag back. -/
theorem Sf.At.fp (h : C.At p g m) : Fp (if C.u = 2 then 0 else i) i p := by
  obtain ⟨c, rfl, t, -⟩ := h
  have hc := t.cut
  have hu : knd c = C.u := by
    obtain ⟨k, m', -, h⟩ := t; exact (h m.mem).pc
  have w : ∀ c ∈ sfCuts, (pl c = .front ∨ pl c = .clear → knd c = 2) ∧ (knd c = 2 → pl c = .front ∨ pl c = .clear ∨ pl c = .run) := by decide
  obtain ⟨w1, w2⟩ := w c hc
  rw [← hu]
  refine ⟨fun h => ite_eq_left (w1 h), fun h => ite_eq_right fun e => ?_⟩
  rcases w2 e with e | e | e <;> rw [e] at h <;> simp at h
theorem Sf.At.two (h : C.At p g m) (u : C.u = 2) : p = .front ∨ p = .clear ∨ p = .run := by
  obtain ⟨c, rfl, t, -⟩ := h
  have hu : knd c = C.u := by obtain ⟨k, m', -, h⟩ := id t; exact (h m.mem).pc
  exact (by decide : ∀ c ∈ sfCuts, knd c = 2 → pl c = .front ∨ pl c = .clear ∨ pl c = .run) c t.cut (hu.trans u)
theorem Sf.At.one (h : C.At p g m) (u : C.u = 1) : p ≠ .sPub := by
  obtain ⟨c, rfl, t, -⟩ := h
  have hu : knd c = C.u := by obtain ⟨k, m', -, h⟩ := id t; exact (h m.mem).pc
  exact (by decide : ∀ c ∈ sfCuts, knd c = 1 → pl c ≠ .sPub) c t.cut (hu.trans u)
theorem Sf.On.fp (k : C.Cok) (h : C.On p g m) : Fp (if C.u = 2 then 0 else i) i p := by
  rcases h with h | h
  · exact h.fp
  · rw [ite_eq_right (by rw [k.u]; decide)]
    refine ⟨fun e => ?_, fun _ => rfl⟩
    rcases Sf.In.places h with rfl | rfl | rfl | rfl | rfl <;> simp at e

theorem Tk.At.nscan (h : T.At p v m) (e : ∃ j, p = .scan j) (n : p ≠ .scan 0) : False := by
  obtain ⟨j, rfl⟩ := e
  rcases h with ⟨c, j', e, -⟩ | h
  · unfold pl at e; split at e <;> first | (cases e; done) | (cases e; exact n rfl)
  · have := h.places; simp at this

theorem Sf.At.side (ok : L.Ok) (kk : C.Ok) (o : C.Of L i) (hi : i < 16) (h : C.At p g m) (K : L.Lets j q m.mem M') (I : Stw.Inv 16 true s) (hj : (s.th j).pc = q) (hp : (s.th i).pc = p) (n : j ≠ i) : C.At p g { m with mem := M' } :=
  h.oth kk fun k hk y hy => by
    obtain ⟨h1, h2⟩ := own_ow h.fp hk
    exact K.need I hj hp n (Sf.lc_ok (by split <;> omega) hi k) h2 (o.has ((ok.rb 0 (by decide)).mp rfl) h1 hy)
theorem Sf.On.side (ok : L.Ok) (kk : C.Cok) (o : C.Of L i) (hi : i < 16) (h : C.On p g m) (K : L.Lets j q m.mem M') (I : Stw.Inv 16 true s) (hj : (s.th j).pc = q) (hp : (s.th i).pc = p) (n : j ≠ i) : C.On p g { m with mem := M' } :=
  h.oth kk fun k hk y hy => by
    obtain ⟨h1, h2⟩ := ownP_ow (h.fp kk) hk
    exact K.need I hj hp n (Sf.lc_ok (by split <;> omega) hi k) h2 (o.has ((ok.rb 0 (by decide)).mp rfl) h1 hy)
theorem Tk.At.side (kk : T.Ok) (o : T.Of L i) (hi : i < 16) (h : T.At p v m) (K : L.Lets j q m.mem M') (I : Stw.Inv 16 true s) (hj : (s.th j).pc = q) (hp : (s.th i).pc = p) (n : j ≠ i) : T.At p v { m with mem := M' } :=
  h.oth kk fun k hk y hy => by
    obtain ⟨h1, h2⟩ := own_ow o.me hi hk
    exact K.need I hj hp n (Tk.lc_ok hi h1) h2 (o.has h1 hy)
end
end A64proof.Gcr
