import Mvmproof.Proofs.WayHi

/-!
# A collection from its call to its return, while other threads run

The first thread calls the collector.  Its way in pieces (`Way.lean`), the others doing what they like all the time:

* `to_flag`: from the call to where the flag is to be taken (0x4b6 of the entry);
* `to_wait`: it takes the flag, or parks and tries again, to 0x50c;
* `to_halt`: it waits for the others, to 0x5ff; `Halt`: what is in its frame then;
* `to_give`: the collection, to where the flag is given back.
-/
namespace Mvmproof.Thr
open Mvmproof Mvmproof.Gcp
variable [Gca] [Hosted]

/-- The first thread in the handshake's words: it is the thread that `C` is about. -/
def tkOf (C : Rcx) (L : Wl) (R0 : Nat → UInt64) : Tk := ⟨C.code, C.base, gcA, C.z.1, C.z.2.1, C.z.2.2.1, L.da, cpuN 0, C.r 0x10000FF8, R0⟩
/-- What stays as it is: where the thread's things are.  `cnt`: what the thread table says of how many records there are. -/
structure One {κ : Nat → Ans} (L : Wl) (W : Om κ L) (C : Rcx) (cnt : UInt64) : Prop where
  code : C.code = L.code
  base : C.base = L.base
  A : gcA = L.A
  fs : C.z.1 = L.fs 0
  gs : C.z.2.1 = L.gs 0
  da : C.r 0x10000DA8 = L.da
  num : C.r (C.z.2.1 + 16) = 0
  sp : C.sp + 64 = C.bp
  lo : L.lo 0 + 184 ≤ C.bp.toNat
  hi : C.bp.toNat + 104 ≤ L.hi 0
  /-- what the others' programs write is none of the handshake's words, and no stack -/
  w : ∀ z, W.W z → ∀ a, a.ok L.n → ¬ L.has a z
  tk : ∀ R0, R0 5 = C.bp → (tkOf C L R0).Ok
  wt : ∀ R0, R0 5 = C.bp → (Wt.of (tkOf C L R0) 0 cnt).Ok
  n : (if cnt = 0 then 16 else cnt.toNat) = L.n

section
variable {κ : Nat → Ans} {L : Wl} {W : Om κ L} {c0 : Nat} {s s' : Stw.S} {x y : Cf} {C : Rcx} {cnt : UInt64} {m0 m : X} {w w' : Ws} {T : Tk} {Wa : Wt} {F : Rl} {z : Nat} {M M' : Nat → UInt8}

/-! ## Whose words they are -/

/-- Others than the first thread write it while they run. -/
def Lc.oth : Lc → Bool | .sh k => [1, 2, 5, 6].contains k | .st j | .mi j _ | .fr j | .sk j => j != 0 | _ => false
omit [Hosted] [Gca] in
theorem Wl.wrA.kd {W : Nat → Prop} (h : L.wrA W z) : W z ∨ ∃ a, a.ok L.n ∧ L.has a z ∧ a.oth = true := by
  rcases h with h | ⟨k, hk, h⟩ | ⟨j, hj, n, h | ⟨k, hk, h⟩ | h | h⟩
  · exact .inl h
  · exact .inr ⟨.sh k, (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; show k < 7; omega), h, List.contains_iff_mem.mpr hk⟩
  · exact .inr ⟨.st j, hj, h, bne_iff_ne.mpr n⟩
  · exact .inr ⟨.mi j k, ⟨hj, hk⟩, h, bne_iff_ne.mpr n⟩
  · exact .inr ⟨.fr j, hj, h, bne_iff_ne.mpr n⟩
  · exact .inr ⟨.sk j, hj, h, bne_iff_ne.mpr n⟩
theorem One.mine (O : One L W C cnt) (ok : L.Ok) {a : Lc} (ha : a.ok L.n) (h : L.has a z) (n : a.oth = false) : ¬ W.U z := fun q => by
  rcases (W.sub q).kd with q | ⟨b, hb, h', o⟩
  · exact O.w z q a ha h
  · rw [ok.sep a b ha hb z h h', o] at n; cases n
/-- What the first thread writes in the handshake, to where the collection begins: words, below its frame, and in it. -/
def own1 (L : Wl) (C : Rcx) (z : Nat) : Prop := (∃ k, k < 7 ∧ L.has (.sh k) z) ∨ L.has (.st 0) z ∨ L.has (.mi 0 1) z ∨ ¬ Off C.sp 15 z ∨ ∃ i, 13 ≤ i ∧ i < 17 ∧ Bw (C.ea i) z
/-- The same while it waits: the word with where its record is stays. -/
def own2 (L : Wl) (C : Rcx) (z : Nat) : Prop := (∃ k, k < 7 ∧ L.has (.sh k) z) ∨ ¬ Off C.sp 15 z ∨ ∃ i, 13 ≤ i ∧ i < 16 ∧ Bw (C.ea i) z

theorem One.bp (O : One L W C cnt) : C.sp.toNat + 64 = C.bp.toNat := by
  have e := congrArg UInt64.toNat O.sp
  have := toNat_lt64 C.sp; have := O.lo
  rw [UInt64.toNat_add, show (64 : UInt64).toNat = 64 from rfl] at e; omega
/-- A word where the collector pushes. -/
theorem One.win (O : One L W C cnt) {d : Nat} (h8 : 72 ≤ d) (h3 : d ≤ 120) (h : Bw (C.bp + (0 - UInt64.ofNat d)) z) : ¬ Off C.sp 15 z := by
  have := O.bp; have := O.lo
  unfold Bw at h; rw [dn (by omega)] at h; unfold Off; omega
/-- All of it is below RBP. -/
theorem One.low (O : One L W C cnt) (h : ¬ Off C.sp 15 z ∨ ∃ i, 13 ≤ i ∧ i < 17 ∧ Bw (C.ea i) z) : C.bp.toNat ≤ z + 184 ∧ z < C.bp.toNat := by
  have := O.bp; have := O.lo
  rcases h with h | ⟨i, h1, h2, h⟩
  · unfold Off at h; omega
  have k : ∀ d, 8 ≤ d → d ≤ 48 → Bw (C.bp + (0 - UInt64.ofNat d)) z → C.bp.toNat ≤ z + 184 ∧ z < C.bp.toNat := fun d a b h => by
    unfold Bw at h; rw [dn (by omega)] at h; omega
  obtain rfl | rfl | rfl | rfl : i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  · exact k 8 (by decide) (by decide) h
  · exact k 16 (by decide) (by decide) h
  · exact k 24 (by decide) (by decide) h
  · exact k 48 (by decide) (by decide) h

theorem Tk.keeps (ok : T.Ok) (f : T.Of L) (O : One L W C cnt) (hκ : ∀ j M, (κ j).put M = M) (e : T.R0 5 = C.bp) {p : Stw.Pc} {m' : X} {l l' : List KEv} (h : T.At p m) (ne : m.rip ≠ T.A + 0x50c) (o : StepK κ T.code T.base m l m' l') (hz : ¬ own1 L C z) :
    m'.mem z = m.mem z := by
  obtain ⟨t, -, kp⟩ := (Tk.did ok hκ h ne o).kept
  refine kp z fun k hk hb => hz ?_
  have hk : k ∈ [17, 0, 1, 3, 5, 7, 8, 9, 10, 11, 4, 12, 13, 18, 19, 20, 21] := by
    have : ∀ t, takeMay t ⊆ [17, 0, 1, 3, 5, 7, 8, 9, 10, 11, 4, 12, 13, 18, 19, 20, 21] := fun
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => by decide
      | _ + 7 => nofun
    rcases List.mem_cons.mp hk with rfl | hk
    · exact List.mem_cons_self
    · exact this t hk
  have sk : ∀ d, 72 ≤ d → d ≤ 120 → Bw (T.R0 5 + (0 - UInt64.ofNat d)) z → own1 L C z := fun d h8 h3 q => by rw [e] at q; exact .inr (.inr (.inr (.inl (O.win h8 h3 q))))
  have fw : ∀ i, 13 ≤ i → i < 17 → Bw (C.ea i) z → own1 L C z := fun i h1 h2 q => .inr (.inr (.inr (.inr ⟨i, h1, h2, q⟩)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  have q := f.has (k := k) (by omega) hb
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨0, by decide, q⟩
  · exact fw 13 (by decide) (by decide) (by show Bw (C.bp + _) z; rw [← e]; exact hb)
  · exact fw 14 (by decide) (by decide) (by show Bw (C.bp + _) z; rw [← e]; exact hb)
  · exact fw 16 (by decide) (by decide) (by show Bw (C.bp + _) z; rw [← e]; exact hb)
  · exact .inr (.inr (.inl q))
  · exact sk 72 (by decide) (by decide) hb
  · exact sk 80 (by decide) (by decide) hb
  · exact sk 88 (by decide) (by decide) hb
  · exact sk 96 (by decide) (by decide) hb
  · exact sk 104 (by decide) (by decide) hb
  · exact .inr (.inl q)
  · exact sk 112 (by decide) (by decide) hb
  · exact sk 120 (by decide) (by decide) hb
  · exact .inl ⟨1, by decide, q⟩
  · exact .inl ⟨2, by decide, q⟩
  · exact .inl ⟨5, by decide, q⟩
  · exact .inl ⟨6, by decide, q⟩

theorem Wt.keeps (ok : Wa.Ok) (f : Wa.Of L) (O : One L W C cnt) (hκ : ∀ j M, (κ j).put M = M) (e : Wa.R0 5 = C.bp) {p : Stw.Pc} {m' : X} {l l' : List KEv} (h : Wa.At p m) (ne : m.rip ≠ Wa.A + 0x5ff) (o : StepK κ Wa.code Wa.base m l m' l') (hz : ¬ own2 L C z) :
    m'.mem z = m.mem z := by
  obtain ⟨t, -, kp⟩ := (Wt.did ok hκ h ne o).kept
  refine kp z fun k hk hb => hz ?_
  have hk : k ∈ [2, 3, 4, 5, 6, 10, 11, 12] := by
    have : ∀ t, waitMay t ⊆ [2, 3, 4, 5, 6, 10, 11, 12] := fun
      | 0 | 1 | 2 | 3 => by decide
      | _ + 4 => nofun
    exact this t hk
  have sk : ∀ d, 72 ≤ d → d ≤ 120 → Bw (Wa.R0 5 + (0 - UInt64.ofNat d)) z → own2 L C z := fun d h8 h3 q => by rw [e] at q; exact .inr (.inl (O.win h8 h3 q))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  have q := f.has (j := 0) (k := k) (by omega) (by omega) hb
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inr (.inr ⟨15, by decide, by decide, by show Bw (C.bp + _) z; rw [← e]; exact hb⟩)
  · exact sk 72 (by decide) (by decide) hb
  · exact sk 80 (by decide) (by decide) hb
  · exact sk 88 (by decide) (by decide) hb
  · exact sk 96 (by decide) (by decide) hb
  · exact .inl ⟨1, by decide, q⟩
  · exact .inl ⟨3, by decide, q⟩
  · exact .inl ⟨4, by decide, q⟩

omit [Hosted] [Gca] in
/-- The bytes of a word are what it says. -/
theorem by_word {a : UInt64} (h : read64 M a = read64 M' a) (l : a.toNat + 8 ≤ 2 ^ 64) (hz : Bw a z) : M z = M' z := by
  have e := congrArg UInt64.toNat h
  unfold read64 at e; dsimp only at e
  have b : ∀ k : UInt64, k.toNat < 8 → (a + k).toNat = a.toNat + k.toNat := fun k hk => by rw [UInt64.toNat_add]; omega
  rw [b 0 (by decide), b 1 (by decide), b 2 (by decide), b 3 (by decide), b 4 (by decide), b 5 (by decide), b 6 (by decide), b 7 (by decide)] at e
  have t : ∀ (N : Nat → UInt8) y, (N y).toNat < 256 := fun N y => (N y).toNat_lt
  obtain ⟨i, hi, rfl⟩ : ∃ i, i < 8 ∧ z = a.toNat + i := ⟨z - a.toNat, by unfold Bw at hz; omega, by unfold Bw at hz; omega⟩
  have m0 := t M (a.toNat + (0 : UInt64).toNat); have m1 := t M (a.toNat + (1 : UInt64).toNat); have m2 := t M (a.toNat + (2 : UInt64).toNat); have m3 := t M (a.toNat + (3 : UInt64).toNat)
  have m4 := t M (a.toNat + (4 : UInt64).toNat); have m5 := t M (a.toNat + (5 : UInt64).toNat); have m6 := t M (a.toNat + (6 : UInt64).toNat); have m7 := t M (a.toNat + (7 : UInt64).toNat)
  have n0 := t M' (a.toNat + (0 : UInt64).toNat); have n1 := t M' (a.toNat + (1 : UInt64).toNat); have n2 := t M' (a.toNat + (2 : UInt64).toNat); have n3 := t M' (a.toNat + (3 : UInt64).toNat)
  have n4 := t M' (a.toNat + (4 : UInt64).toNat); have n5 := t M' (a.toNat + (5 : UInt64).toNat); have n6 := t M' (a.toNat + (6 : UInt64).toNat); have n7 := t M' (a.toNat + (7 : UInt64).toNat)
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  refine UInt8.toNat_inj.mp ?_
  match i, hi with
  | 0, _ => exact (by omega : (M (a.toNat + (0 : UInt64).toNat)).toNat = (M' (a.toNat + (0 : UInt64).toNat)).toNat)
  | 1, _ => exact (by omega : (M (a.toNat + (1 : UInt64).toNat)).toNat = (M' (a.toNat + (1 : UInt64).toNat)).toNat)
  | 2, _ => exact (by omega : (M (a.toNat + (2 : UInt64).toNat)).toNat = (M' (a.toNat + (2 : UInt64).toNat)).toNat)
  | 3, _ => exact (by omega : (M (a.toNat + (3 : UInt64).toNat)).toNat = (M' (a.toNat + (3 : UInt64).toNat)).toNat)
  | 4, _ => exact (by omega : (M (a.toNat + (4 : UInt64).toNat)).toNat = (M' (a.toNat + (4 : UInt64).toNat)).toNat)
  | 5, _ => exact (by omega : (M (a.toNat + (5 : UInt64).toNat)).toNat = (M' (a.toNat + (5 : UInt64).toNat)).toNat)
  | 6, _ => exact (by omega : (M (a.toNat + (6 : UInt64).toNat)).toNat = (M' (a.toNat + (6 : UInt64).toNat)).toNat)
  | 7, _ => exact (by omega : (M (a.toNat + (7 : UInt64).toNat)).toNat = (M' (a.toNat + (7 : UInt64).toNat)).toNat)
  | i + 8, h => omega

/-- Memory is as at the call, but for what is others' to write, what the first thread writes in the handshake, and its frame. -/
def As0 {κ : Nat → Ans} (L : Wl) (W : Om κ L) (C : Rcx) (m0 : X) (M : Nat → UInt8) : Prop := ∀ z, ¬ W.U z → ¬ own1 L C z → (∀ i, i < 19 → ¬ Bw (C.ea i) z) → M z = m0.mem z

/-! ## To the flag -/

/-- What the first thread has in its registers and its frame at 0x4b6: what it was called with, that it has not the flag, and that it collects. -/
structure AtFl {κ : Nat → Ans} (L : Wl) (W : Om κ L) (C : Rcx) (cnt : UInt64) (m0 : X) (w : Ws) : Prop where
  rip : (w.m 0).rip = gcA + 1206
  sg : Sgs (w.m 0) = C.z
  r5 : (w.m 0).reg 5 = C.bp
  r12 : (w.m 0).reg 12 = m0.reg 12
  r0 : (w.m 0).reg 0 = L.da + 0x13000
  r4 : (w.m 0).reg 4 = C.sp
  fr : ∀ i, i < 13 ∨ i = 17 ∨ i = 18 → read64 w.mem (C.ea i) = C.ev m0 i
  tk : read64 w.mem (C.ea 15) = 0
  kn : ∀ i ∈ [24, 26, 28, 29], read64 w.mem (C.ea i) = C.r (C.ea i)
  cn : read64 w.mem (L.ad (.fix 3)) = cnt
  as0 : As0 L W C m0 w.mem

/-- The first thread runs its program: a stretch that leaves the others' words and what they need is a program's. -/
theorem run_mid [Oth] {cnt' : UInt64} {P : X → Prop} {m1 : X} (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (O : One L W C cnt) (hD : ∀ z, W.U z → Oth.D z) (hR : ∀ a : Lc, a.ok L.n → a ≠ .sk 0 → ∀ z, L.has a z → Oth.R z) (hZ : ∀ a, ¬ Oth.Z a)
    (h : Rch L.code L.base P m1) (A : Sit L c0 s x.w (x.as .prog)) (hc : read64 x.w.mem (L.ad (.fix 3)) = cnt') (e : x.w.m 0 = m1.lay x.w.mem) :
    Wg κ L W (Mid κ L W.W c0 s.count) (fun y => ∃ s' m', Sit L c0 s' y.w (y.as .prog) ∧ read64 y.w.mem (L.ad (.fix 3)) = cnt' ∧ (s'.th 0).pc = (s.th 0).pc ∧ s'.count = s.count ∧ P m' ∧ y.w.m 0 = m'.lay y.w.mem) x := by
  have h3 : (Lc.fix 3).ok L.n := (by decide : 3 < 4)
  refine (rch_mid (J := fun s' x => Sit L c0 s' x.w (x.as .prog) ∧ read64 x.w.mem (L.ad (.fix 3)) = cnt' ∧ s'.count = s.count) ?_ ?_ ?_ ?_ h ⟨A, hc, rfl⟩ e).mono fun y ⟨s', m', a, b, c, _, d⟩ => ⟨s', m', a.1, a.2.1, b, c, d⟩
  · intro s x y ⟨A, c, n⟩ o
    obtain ⟨s', B, k⟩ := W.sit ok hκ A o
    exact ⟨s', ⟨B, (rd_bytes (ok.ln _ h3) fun z hz => k.mem z (O.mine ok h3 hz rfl)).trans c, k.cnt.trans n⟩, ⟨k.th, k.lg, k.me, k.cnt, fun z hz => k.mem z fun c => hz (hD z c)⟩⟩
  · intro s x y l ⟨A, c, n⟩ k
    exact ⟨A.prog ok A.reach.pos (upt_at _ _ _) fun a ha n z hz => k z (.inr (hR a ha n z hz)), (rd_bytes (M := x.w.mem) (ok.ln _ h3) fun z hz => k z (.inr (hR _ h3 nofun z hz))).trans c, n⟩
  · exact fun _ a h => (hZ a h).elim
  · intro s' y ⟨A, _, n⟩ k
    exact ⟨⟨s', _, A, nofun, n⟩, fun w' o => ⟨fun a ha hh z hz => k w' o z (.inr (hR a ha (by rintro rfl; cases hh) z hz)), fun z hz => k w' o z (.inl (hD z (W.inc hz)))⟩⟩
theorem run_until [Oth] {cnt' : UInt64} {P : X → Prop} {m1 : X} (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (O : One L W C cnt) (hD : ∀ z, W.U z → Oth.D z) (hR : ∀ a : Lc, a.ok L.n → a ≠ .sk 0 → ∀ z, L.has a z → Oth.R z) (hZ : ∀ a, ¬ Oth.Z a)
    (h : Rch L.code L.base P m1) (A : Sit L c0 s x.w (x.as .prog)) (hc : read64 x.w.mem (L.ad (.fix 3)) = cnt') (e : x.w.m 0 = m1.lay x.w.mem) :
    Wk κ L W (fun y => ∃ s' m', Sit L c0 s' y.w (y.as .prog) ∧ read64 y.w.mem (L.ad (.fix 3)) = cnt' ∧ (s'.th 0).pc = (s.th 0).pc ∧ s'.count = s.count ∧ P m' ∧ y.w.m 0 = m'.lay y.w.mem) x := (run_mid ok hκ O hD hR hZ h A hc e).wk

/-- **From the call to where the flag is to be taken.** -/
theorem to_flag (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (O : One L W C cnt) (A : Sit L c0 s x.w (x.as .prog)) (hc : read64 x.w.mem (L.ad (.fix 3)) = cnt) (e : x.w.m 0 = Gcp.called m0) (E : @EntA (L.run W) C m0) (hT : RtAt C.code C.base gcA enT) :
    Wg κ L W (Mid κ L W.W c0 s.count) (fun y => ∃ s', Sit L c0 s' y.w (y.as .prog) ∧ (s'.th 0).pc = (s.th 0).pc ∧ s'.count = s.count ∧ AtFl L W C cnt m0 y.w) x := by
  letI := L.run W
  have r := (E.pushes (hT.c Hosted.no)).trans fun m1 ⟨h1, R, h5, h12, H⟩ => E.upto (hT.c Hosted.no) h1 h5 h12 H
  rw [O.code, O.base] at r
  have em : x.w.mem = (Gcp.called m0).mem := congrArg X.mem e
  refine (run_mid ok hκ O (fun _ => id) (fun a h1 h2 _ h3 => ⟨a, h1, h2, h3⟩) (fun _ => id) r A hc (by rw [em, X.lay_self]; exact e)).mono fun y ⟨s', m', B, c, p, k, ⟨h, R, h5, h12, h0, H⟩, e'⟩ => ⟨s', B, p, k, ?_⟩
  have hl := E.loc
  obtain ⟨V0, em0⟩ := E.em
  have me : y.w.mem = lay y.w.mem m'.mem := congrArg X.mem e'
  have rd : ∀ i, i < 41 → (∀ z, Bw (C.ea i) z → ¬ Oth.D z) → read64 y.w.mem (C.ea i) = read64 m'.mem (C.ea i) := fun i hi hd => rd_bytes (hl.tp i hi).1 fun z hz => (congrFun me z).trans (lay_out (hd z hz))
  have fr13 : ∀ i, i < 13 → ∀ z, Bw (C.ea i) z → ¬ Oth.D z := fun i hi z hz => (E.stk z (.inl (by
    have e : C.ea i = C.fp i := by match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ => rfl
    have t := E.top
    rw [e] at hz; unfold Rcx.fp Bw at hz; rw [on (by omega)] at hz; omega))).1
  have rg : (y.w.m 0).reg = m'.reg := by rw [e']; rfl
  refine ⟨by rw [e']; exact H.riph Hosted.no, by rw [e']; exact H.sg, by rw [rg, H.reg 5 (by decide) (by decide)]; exact h5, by rw [rg, H.reg 12 (by decide) (by decide)]; exact h12, ?_, ?_, fun i hi => ?_, ?_, fun i hi => ?_, c, fun z h1 h2 h3 => ?_⟩
  · rw [rg, H.reg 0 (by decide) (by decide), h0, E.tb, O.da]
  · rw [rg, H.stk.rsp]; exact UInt64.sub_zero _
  · have hi' : i < 24 := by omega
    rw [rd i (by omega) (by
      rcases hi with hi | hi
      · exact fr13 i hi
      · exact fun z hz => (E.wO i (.inr hi) z hz).1), h.v i hi']
    unfold Rcx.va Rcx.vat
    rw [ite_eq_right (by omega), ite_eq_left (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
  · rw [rd 15 (by decide) fun z hz => (E.wO 15 (.inl rfl) z hz).1, h.v 15 (by decide)]; rfl
  · have q : i ∈ rdA ∧ 24 ≤ i ∧ i < 41 := (by decide : ∀ i ∈ [24, 26, 28, 29], i ∈ rdA ∧ 24 ≤ i ∧ i < 41) i hi
    rw [rd i q.2.2 (E.rO i q.1)]; exact h.rd em0 hl q.2.1 q.2.2
  · refine ((congrFun me z).trans (lay_out h1)).trans ?_
    have o : Off C.sp 15 z := Decidable.byContradiction fun c => h2 (.inr (.inr (.inr (.inl c))))
    by_cases c : ∃ i, i < 24 ∧ Bw (C.ea i) z
    rotate_left
    · exact h.fr z o fun i hi b => c ⟨i, hi, b⟩
    obtain ⟨i, hi, b⟩ := c
    have ge : 19 ≤ i := Nat.le_of_not_lt fun q => h3 i q b
    refine by_word ((h.v i hi).trans ?_) (hl.tp i (by omega)).1 b
    obtain rfl | rfl | rfl | rfl | rfl : i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
    · exact absurd (.inl ⟨0, by decide, b⟩) h2
    · refine absurd (.inl ⟨1, by decide, ?_⟩) h2
      have b : Bw (C.tb + 192) z := b
      rw [E.tb, O.da, UInt64.add_assoc, show (77824 : UInt64) + 192 = 0x130C0 from by decide] at b; exact b
    all_goals
      unfold Rcx.va Rcx.vat
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]

/-! ## The flag is taken -/

theorem One.tk_of (O : One L W C cnt) {R0 : Nat → UInt64} (h : R0 5 = C.bp) : (tkOf C L R0).Of L := by
  have := O.lo; have := O.hi
  exact ⟨O.code, O.base, O.A, rfl, rfl, O.fs, O.gs, by show _ ≤ (R0 5).toNat; rw [h]; omega, by show (R0 5).toNat ≤ _; rw [h]; omega⟩

/-- What the first thread has when it has taken the flag, and until all others have stopped: its frame but for what it writes there. -/
structure Held {κ : Nat → Ans} (L : Wl) (W : Om κ L) (C : Rcx) (cnt : UInt64) (m0 : X) (w : Ws) : Prop where
  fr : ∀ i, i < 13 ∨ i = 17 ∨ i = 18 → read64 w.mem (C.ea i) = C.ev m0 i
  kn : ∀ i ∈ [24, 26, 28, 29], read64 w.mem (C.ea i) = C.r (C.ea i)
  cn : read64 w.mem (L.ad (.fix 3)) = cnt
  as0 : As0 L W C m0 w.mem

/-- These are neither the others' to write nor written in the handshake. -/
theorem One.out (O : One L W C cnt) (ok : L.Ok) (h0 : 0 < L.n) (E : @EntA (L.run W) C m0) :
    (∀ i, i < 13 ∨ i = 17 ∨ i = 18 ∨ i ∈ [24, 26, 28, 29] → ∀ z, Bw (C.ea i) z → ¬ W.U z ∧ ¬ own1 L C z ∧ ¬ own2 L C z) ∧ ∀ z, Bw (L.ad (.fix 3)) z → ¬ W.U z ∧ ¬ own1 L C z ∧ ¬ own2 L C z := by
  letI := L.run W
  have lo := O.lo; have hi := O.hi
  have o12 : ∀ z, own2 L C z → own1 L C z := fun z h => h.imp_right fun h => .inr (.inr (h.imp_right fun ⟨i, a, b, c⟩ => ⟨i, a, Nat.lt_succ_of_lt b, c⟩))
  -- a word of the handshake's that is not written
  have k3 : ∀ {a : Lc}, a.ok L.n → a.oth = false → (∀ k, a ≠ .sh k) → a ≠ .st 0 → a ≠ .mi 0 1 → a ≠ .sk 0 → ∀ z, L.has a z → ¬ W.U z ∧ ¬ own1 L C z ∧ ¬ own2 L C z := fun {a} ha o n1 n2 n3 n4 z hz => by
    have q : ¬ own1 L C z := by
      rintro (⟨k, hk, q⟩ | q | q | q)
      · exact n1 k (ok.sep a (.sh k) ha hk z hz q)
      · exact n2 (ok.sep a (.st 0) ha h0 z hz q)
      · exact n3 (ok.sep a (.mi 0 1) ha ⟨h0, by decide⟩ z hz q)
      · have := O.low q
        exact n4 (ok.sep a (.sk 0) ha h0 z hz ⟨by omega, by omega⟩)
    exact ⟨O.mine ok ha hz o, q, fun c => q (o12 z c)⟩
  -- one that is none of them, and not in the frame
  have k2 : ∀ z, Oth.Free z → ¬ (¬ Off C.sp 15 z ∨ ∃ i, 13 ≤ i ∧ i < 17 ∧ Bw (C.ea i) z) → ¬ W.U z ∧ ¬ own1 L C z ∧ ¬ own2 L C z := fun z f w => by
    have q : ∀ a : Lc, a.ok L.n → a ≠ .sk 0 → ¬ L.has a z := fun a ha n h => f.2 ⟨a, ha, n, h⟩
    have q : ¬ own1 L C z := by
      rintro (⟨k, hk, c⟩ | c | c | c)
      · exact q (.sh k) hk nofun c
      · exact q (.st 0) h0 nofun c
      · exact q (.mi 0 1) ⟨h0, by decide⟩ nofun c
      · exact w c
    exact ⟨f.1, q, fun c => q (o12 z c)⟩
  refine ⟨fun i hi z hz => ?_, k3 (a := .fix 3) (by decide : 3 < 4) rfl nofun nofun nofun nofun⟩
  by_cases c : i < 13
  · have e : C.ea i = C.fp i := by match i, c with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ => rfl
    have t := E.top
    rw [e] at hz; unfold Rcx.fp Bw at hz; rw [on (by omega)] at hz
    exact k2 z (E.stk z (.inl (by omega))) fun q => by have := O.low q; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  have hi : i = 17 ∨ i = 18 ∨ i = 24 ∨ i = 26 ∨ i = 28 ∨ i = 29 := by omega
  have fw : 17 ≤ i → i < 41 → ¬ (¬ Off C.sp 15 z ∨ ∃ i, 13 ≤ i ∧ i < 17 ∧ Bw (C.ea i) z) := fun h1 h2 q => by
    rcases q with q | ⟨j, a, b, q⟩
    · exact q (E.loc.off h2 hz)
    · exact (E.loc.apn (i := i) (j := j) h2 (by omega) (by omega)).not hz q
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact k2 z (E.wO 17 (.inr (.inl rfl)) z hz) (fw (by decide) (by decide))
  · exact k2 z (E.wO 18 (.inr (.inr rfl)) z hz) (fw (by decide) (by decide))
  · exact k3 (a := .fix 0) (by decide : 0 < 4) rfl nofun nofun nofun nofun z hz
  · refine k3 (a := .fi 0 0) ⟨h0, by decide⟩ rfl nofun nofun nofun nofun z ?_
    show Bw (L.gs 0 + 16) z; rw [← O.gs]; exact hz
  · exact k3 (a := .fix 1) (by decide : 1 < 4) rfl nofun nofun nofun nofun z hz
  · exact k3 (a := .fi 0 1) ⟨h0, by decide⟩ rfl nofun nofun nofun nofun z hz
/-- Region 0's count has not changed if its word has not. -/
theorem same_count {R R' : Nat → Ro} (A : All L c0 s w R) (B : All L c0 s' w' R') (n : R 0 ≠ .co) (n' : R' 0 ≠ .co) (e : read64 w'.mem (L.ad (.r0 0)) = read64 w.mem (L.ad (.r0 0))) : s'.count = s.count := by
  have q := congrArg UInt64.toNat ((B.cnt n').symm.trans (e.trans (A.cnt n)))
  have := A.cntB; have := B.cntB
  rw [on (by omega), on (by omega)] at q; omega
theorem One.out0 (O : One L W C cnt) (ok : L.Ok) (h0 : 0 < L.n) : ∀ z, Bw (L.ad (.r0 0)) z → ¬ W.U z ∧ ¬ own1 L C z ∧ ¬ own2 L C z := fun z hz => by
  have lo := O.lo; have hi := O.hi
  have ha : (Lc.r0 0).ok L.n := (by decide : 0 < 2)
  have w : ¬ (¬ Off C.sp 15 z ∨ ∃ i, 13 ≤ i ∧ i < 17 ∧ Bw (C.ea i) z) := fun q => by
    have := O.low q
    cases ok.sep (.r0 0) (.sk 0) ha h0 z hz ⟨by omega, by omega⟩
  refine ⟨O.mine ok ha hz rfl, ?_, ?_⟩
  · rintro (⟨k, hk, q⟩ | q | q | q)
    · cases ok.sep (.r0 0) (.sh k) ha hk z hz q
    · cases ok.sep (.r0 0) (.st 0) ha h0 z hz q
    · cases ok.sep (.r0 0) (.mi 0 1) ha ⟨h0, by decide⟩ z hz q
    · exact w q
  · rintro (⟨k, hk, q⟩ | q)
    · cases ok.sep (.r0 0) (.sh k) ha hk z hz q
    · exact w (.inr (q.elim (fun q => absurd (.inl q) w) fun ⟨i, a, b, c⟩ => ⟨i, a, Nat.lt_succ_of_lt b, c⟩))

/-- What the first thread writes in the handshake is no other's own. -/
theorem One.his (O : One L W C cnt) (ok : L.Ok) (h0 : 0 < L.n) {a : Lc} (ha : a.ok L.n) (hh : a.his = true) (hz : L.has a z) : ¬ own1 L C z ∧ ¬ own2 L C z := by
  have q : ¬ own1 L C z := by
    rintro (⟨k, hk, q⟩ | q | q | q)
    · cases ok.sep a (.sh k) ha hk z hz q; cases hh
    · cases ok.sep a (.st 0) ha h0 z hz q; cases hh
    · cases ok.sep a (.mi 0 1) ha ⟨h0, by decide⟩ z hz q; cases hh
    · have := O.low q; have := O.lo; have := O.hi
      cases ok.sep a (.sk 0) ha h0 z hz ⟨by omega, by omega⟩; cases hh
  exact ⟨q, fun c => q (c.imp_right fun h => .inr (.inr (h.imp_right fun ⟨i, a, b, c⟩ => ⟨i, a, Nat.lt_succ_of_lt b, c⟩)))⟩

/-- Nor does it write there what the others' programs write. -/
theorem One.hers (O : One L W C cnt) (h0 : 0 < L.n) (hz : W.W z) : ¬ own1 L C z ∧ ¬ own2 L C z := by
  have q : ¬ own1 L C z := by
    rintro (⟨k, hk, q⟩ | q | q | q)
    · exact O.w z hz (.sh k) hk q
    · exact O.w z hz (.st 0) h0 q
    · exact O.w z hz (.mi 0 1) ⟨h0, by decide⟩ q
    · have := O.low q; have := O.lo; have := O.hi
      exact O.w z hz (.sk 0) h0 ⟨by omega, by omega⟩
  exact ⟨q, fun c => q (c.imp_right fun h => .inr (.inr (h.imp_right fun ⟨i, a, b, c⟩ => ⟨i, a, Nat.lt_succ_of_lt b, c⟩)))⟩

theorem Held.next (h : Held L W C cnt m0 w) (O : One L W C cnt) (ok : L.Ok) (h0 : 0 < L.n) (E : @EntA (L.run W) C m0) (k : ∀ z, ¬ W.U z → ¬ own1 L C z → ¬ own2 L C z → w'.mem z = w.mem z) : Held L W C cnt m0 w' := by
  letI := L.run W
  have o := O.out ok h0 E
  have ln : ∀ i, i < 41 → (C.ea i).toNat + 8 ≤ 2 ^ 64 := fun i hi => (E.loc.tp i hi).1
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, fun z h1 h2 h3 => (k z h1 h2 fun c => h2 (c.imp_right fun c => .inr (.inr (c.imp_right fun ⟨i, a, b, c⟩ => ⟨i, a, Nat.lt_succ_of_lt b, c⟩)))).trans (h.as0 z h1 h2 h3)⟩
  · exact (rd_bytes (ln i (by omega)) fun z hz => let q := o.1 i (by omega) z hz; k z q.1 q.2.1 q.2.2).trans (h.fr i hi)
  · have hi' : i < 41 := (by decide : ∀ i ∈ [24, 26, 28, 29], i < 41) i hi
    exact (rd_bytes (ln i hi') fun z hz => let q := o.1 i (.inr (.inr (.inr hi))) z hz; k z q.1 q.2.1 q.2.2).trans (h.kn i hi)
  · exact (rd_bytes (ok.ln (.fix 3) (by decide : 3 < 4)) fun z hz => let q := o.2 z hz; k z q.1 q.2.1 q.2.2).trans h.cn

omit [Hosted] [Gca] in
/-- The first thread's record. -/
theorem rec0 (a : UInt64) : (cpuN 0 <<< (6 : UInt64)) + a + 0x13100 = a + 0x13100 := by
  rw [show cpuN 0 <<< (6 : UInt64) = 0 from by decide, UInt64.zero_add]
omit [Hosted] [Gca] in
theorem neg (a b : UInt64) : a + (0 - b) = a - b := by rw [UInt64.zero_sub, UInt64.sub_eq_add_neg]

/-- **The flag is taken.** -/
theorem to_wait (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (O : One L W C cnt) (E : @EntA (L.run W) C m0) (A : Sit L c0 s x.w (x.as .prog)) (hp : (s.th 0).pc = .run) (h : AtFl L W C cnt m0 x.w) :
    Wg κ L W (Mid κ L W.W c0 s.count) (fun y => ∃ s' R0, R0 5 = C.bp ∧ R0 12 = m0.reg 12 ∧ R0 15 = m0.reg 15 ∧ Sit L c0 s' y.w (y.as (.wt (.of (tkOf C L R0) 0 cnt))) ∧ s'.count = s.count ∧ Held L W C cnt m0 y.w ∧ read64 y.w.mem (C.ea 16) = L.da + 0x13100) x := by
  have h0 := A.reach.pos
  have reg : C.r 0x10000F08 = 0 := @EntA.reg (L.run W) _ _ E
  let R0 := (x.w.m 0).reg
  have w16 : (tkOf C L R0).w 16 = 0x10000F08 := by
    show (cpuN 0 <<< (2 : UInt64)) + 0x10000F08 = _
    rw [show cpuN 0 <<< (2 : UInt64) = 0 from by decide, UInt64.zero_add]
  have r5 : R0 5 = C.bp := h.r5
  have k := O.tk R0 r5
  have f := O.tk_of r5
  have st : (tkOf C L R0).Start (x.w.m 0) := by
    refine ⟨h.rip, by show ((x.w.m 0).fs, (x.w.m 0).gs, (x.w.m 0).xmm) = (C.z.1, C.z.2.1, C.z.2.2.1); rw [← h.sg]; rfl, h.r0, ?_, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, .inr ⟨rfl, ?_⟩⟩
    · show (x.w.m 0).reg 4 = (x.w.m 0).reg 5 - 0x40
      rw [h.r4, h.r5, ← O.sp]; exact (UInt64.add_sub_cancel _ _).symm
    · rw [show (tkOf C L R0).w 2 = C.ea 15 from congrArg (· + (18446744073709551592 : UInt64)) r5]; exact h.tk
    · rw [f.w_st, (A.all.is 0 h0).st, hp]; rfl
    · exact (h.kn 24 (by decide)).trans O.da
    · exact h.kn 28 (by decide)
    · exact (h.kn 26 (by decide)).trans O.num
    · rw [w16]; exact (h.kn 29 (by decide)).trans reg
  obtain ⟨s1, n1, B⟩ := A.all.take h0 (upt_at _ _ _) hp k f st
  rw [Cf.upt_as] at B
  have B : Sit L c0 s1 x.w (x.as (.tk (tkOf C L R0))) := ⟨A.reach.step 0 _ n1, B⟩
  have cn : ∀ {s'} {y : Cf}, Sit L c0 s' y.w (y.as (.tk (tkOf C L R0))) → (∀ z, ¬ W.U z → ¬ own1 L C z → y.w.mem z = x.w.mem z) → s'.count = s.count := fun {s' y} D j =>
    same_count A.all D.all (by rw [show x.as .prog 0 = _ from upt_at _ _ _]; exact nofun) (by rw [show y.as (.tk (tkOf C L R0)) 0 = _ from upt_at _ _ _]; exact nofun)
      (rd_bytes (ok.ln (.r0 0) (by decide : 0 < 2)) fun z hz => let q := O.out0 ok h0 z hz; j z q.1 q.2.1)
  have jk : ∀ {s'} {y : Cf}, Sit L c0 s' y.w (y.as (.tk (tkOf C L R0))) → ¬ (Ro.tk (tkOf C L R0)).Fin (y.w.m 0) → (∀ z, ¬ W.U z → ¬ own1 L C z → y.w.mem z = x.w.mem z) → Mid κ L W.W c0 s.count y := fun {s' y} D nf j => by
    refine ⟨⟨s', _, D, nofun, cn D j⟩, ?_⟩
    rintro _ ⟨y1, l, o, rfl⟩
    have q := D.all.is 0 h0; rw [show y.as (.tk (tkOf C L R0)) 0 = _ from upt_at _ _ _] at q
    obtain ⟨-, k, f, q⟩ := q
    rw [← f.code, ← f.base] at o
    exact ⟨fun a ha hh z hz => Tk.keeps k f O hκ r5 q nf o (O.his ok h0 ha hh hz).1, fun z hz => Tk.keeps k f O hκ r5 q nf o (O.hers h0 hz).1⟩
  refine (piece_mid (J := fun _ w => ∀ z, ¬ W.U z → ¬ own1 L C z → w.mem z = x.w.mem z) ok hκ h0 (fun j e z h1 h2 => (e.mem z h1).trans (j z h1 h2)) ?_ jk B fun _ _ _ => rfl).mono fun y ⟨s', D, fi, j⟩ => ?_
  · intro s s' w w' R j A hr nf _ _ ⟨y, l, o, e⟩ z h1 h2
    subst e
    have q := A.all.is 0 h0; rw [hr] at q
    obtain ⟨-, k, f, q⟩ := q
    rw [← f.code, ← f.base] at o
    exact (Tk.keeps k f O hκ r5 q nf o h2).trans (j z h1 h2)
  have H : Held L W C cnt m0 y.w := Held.next (w := x.w) ⟨h.fr, h.kn, h.cn, h.as0⟩ O ok h0 E fun z h1 h2 _ => j z h1 h2
  obtain ⟨-, C2⟩ := D.all.waits h0 (upt_at _ _ _) fi (cnt := cnt) (O.wt R0 r5) O.n H.cn
  have q := D.all.is 0 h0; rw [show y.as (.tk (tkOf C L R0)) 0 = _ from upt_at _ _ _] at q
  have t := (q.2.2.2.done fi).2
  rw [Cf.upt_as] at C2
  refine ⟨s', R0, r5, h.r12, congrArg (·.2.2.2 0) (h.sg.trans (@EntA.sg (L.run W) _ _ E).symm), ⟨D.reach, C2⟩, ?_, H, ?_⟩
  · exact cn D j
  · have t := t.recd
    rw [show (tkOf C L R0).R0 5 - 48 = C.ea 16 from by rw [← neg]; exact congrArg (· + (18446744073709551568 : UInt64)) r5] at t
    exact t.trans (rec0 _)
/-! ## The others have stopped -/

/-- What is in the thread's frame then, and in the words that say that it collects: as after a call with nobody else about. -/
def hv (L : Wl) (m0 : X) : Nat → UInt64
  | 12 => UInt64.ofNat (m0.rip + 5) | 13 => L.da + 0x13000 | 14 => 2 | 15 => 1 | 16 => L.da + 0x13100 | 17 => 1 | 18 => 1 | 19 => 2 | i => m0.reg (frO.getD i 0)

/-- **The first thread has waited for the others.** -/
structure Halt {κ : Nat → Ans} (L : Wl) (W : Om κ L) (C : Rcx) (cnt : UInt64) (m0 : X) (Wa : Wt) (w : Ws) : Prop where
  v : ∀ i, i < 20 → read64 w.mem (C.ea i) = hv L m0 i
  num : read64 w.mem (C.ea 26) = 0
  r5 : Wa.R0 5 = C.bp
  r12 : Wa.R0 12 = m0.reg 12
  r15 : (w.m 0).reg 15 = m0.reg 15
  sg : ((w.m 0).fs, (w.m 0).gs, (w.m 0).xmm) = (C.z.1, C.z.2.1, C.z.2.2.1)
  wa : Wa = .of (tkOf C L Wa.R0) 0 cnt
  as0 : As0 L W C m0 w.mem

theorem to_halt (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (O : One L W C cnt) (E : @EntA (L.run W) C m0) {R0 : Nat → UInt64} (r5 : R0 5 = C.bp) (r12 : R0 12 = m0.reg 12) (r15 : R0 15 = m0.reg 15) (hW : Wa = .of (tkOf C L R0) 0 cnt)
    (A : Sit L c0 s x.w (x.as (.wt Wa))) (h : Held L W C cnt m0 x.w) (h16 : read64 x.w.mem (C.ea 16) = L.da + 0x13100) :
    Wg κ L W (Mid κ L W.W c0 s.count) (fun y => ∃ s', Sit L c0 s' y.w (y.as (.wt Wa)) ∧ (y.w.m 0).rip = Wa.A + 0x5ff ∧ s'.count = s.count ∧ Halt L W C cnt m0 Wa y.w) x := by
  have h0 := A.reach.pos
  have loc : C.Loc := @EntA.loc (L.run W) _ _ E
  have wr : Wa.R0 = R0 := by rw [hW]; rfl
  have cn : ∀ {s'} {y : Cf}, Sit L c0 s' y.w (y.as (.wt Wa)) → (∀ z, ¬ W.U z → ¬ own2 L C z → y.w.mem z = x.w.mem z) → s'.count = s.count := fun {s' y} D j =>
    same_count A.all D.all (by rw [show x.as (.wt Wa) 0 = _ from upt_at _ _ _]; exact nofun) (by rw [show y.as (.wt Wa) 0 = _ from upt_at _ _ _]; exact nofun)
      (rd_bytes (ok.ln (.r0 0) (by decide : 0 < 2)) fun z hz => let q := O.out0 ok h0 z hz; j z q.1 q.2.2)
  have jk : ∀ {s'} {y : Cf}, Sit L c0 s' y.w (y.as (.wt Wa)) → ¬ (Ro.wt Wa).Fin (y.w.m 0) → (∀ z, ¬ W.U z → ¬ own2 L C z → y.w.mem z = x.w.mem z) → Mid κ L W.W c0 s.count y := fun {s' y} D nf j => by
    refine ⟨⟨s', _, D, nofun, cn D j⟩, ?_⟩
    rintro _ ⟨y1, l, o, rfl⟩
    have q := D.all.is 0 h0; rw [show y.as (.wt Wa) 0 = _ from upt_at _ _ _] at q
    obtain ⟨-, k, f, q, -⟩ := q
    rw [← f.code, ← f.base] at o
    exact ⟨fun a ha hh z hz => Wt.keeps k f O hκ (by rw [wr]; exact r5) q nf o (O.his ok h0 ha hh hz).2, fun z hz => Wt.keeps k f O hκ (by rw [wr]; exact r5) q nf o (O.hers h0 hz).2⟩
  refine (piece_mid (J := fun _ w => ∀ z, ¬ W.U z → ¬ own2 L C z → w.mem z = x.w.mem z) ok hκ h0 (fun j e z h1 h2 => (e.mem z h1).trans (j z h1 h2)) ?_ jk A fun _ _ _ => rfl).mono fun y ⟨s', D, fi, j⟩ => ?_
  · intro s s' w w' R j A hr nf _ _ ⟨y, l, o, e⟩ z h1 h2
    subst e
    have q := A.all.is 0 h0; rw [hr] at q
    obtain ⟨-, k, f, q, -⟩ := q
    rw [← f.code, ← f.base] at o
    exact (Wt.keeps k f O hκ (by rw [wr]; exact r5) q nf o h2).trans (j z h1 h2)
  have H : Held L W C cnt m0 y.w := h.next O ok h0 E fun z h1 _ h2 => j z h1 h2
  have q := D.all.is 0 h0; rw [show y.as (.wt Wa) 0 = _ from upt_at _ _ _] at q
  have d := (q.2.2.2.1.done fi).2
  have b5 : Wa.R0 5 = C.bp := by rw [wr]; exact r5
  have tok : Wa.tok = 2 := by rw [hW]; show UInt64.ofNat (2 * 0) + 2 = 2; decide
  have da : Wa.da = L.da := by rw [hW]; rfl
  have s16 : read64 y.w.mem (C.ea 16) = L.da + 0x13100 := by
    refine (rd_bytes (loc.tp 16 (by decide)).1 fun z hz => ?_).trans h16
    have fr : @Oth.Free (L.run W) z := @EntA.stk (L.run W) _ _ E z (.inl (by have := O.low (.inr ⟨16, by decide, by decide, hz⟩); omega))
    refine j z fr.1 ?_
    rintro (⟨k, hk, c⟩ | c | ⟨i, a, b, c⟩)
    · exact fr.2 ⟨.sh k, hk, nofun, c⟩
    · exact c (loc.off (by decide) hz)
    · exact (loc.apn (i := 16) (j := i) (by decide) (by omega) (by omega)).not hz c
  refine ⟨s', D, fi, ?_, fun i hi => ?_, (H.kn 26 (by decide)).trans O.num, b5, by rw [wr]; exact r12, (d.kept 15 (by decide)).trans (by rw [wr]; exact r15), ?_, by rw [wr]; exact hW, H.as0⟩
  · exact cn D j
  · by_cases c : i < 13 ∨ i = 17 ∨ i = 18
    · refine (H.fr i c).trans ?_
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 17, _ | 18, _ => rfl
      | 13, _ | 14, _ | 15, _ | 16, _ | 19, _ => omega
      | i + 20, h => omega
    obtain rfl | rfl | rfl | rfl | rfl : i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 19 := by omega
    · have t := d.tab
      rw [show Wa.R0 5 - 8 = C.ea 13 from by rw [← neg, b5]; rfl, da] at t; exact t
    · have t := d.tk
      rw [show Wa.R0 5 - 16 = C.ea 14 from by rw [← neg, b5]; rfl, tok] at t; exact t
    · have t := d.took
      rw [show Wa.R0 5 - 24 = C.ea 15 from by rw [← neg, b5]; rfl] at t; exact t
    · exact s16
    · exact d.flag.trans tok
  · exact d.sg.trans (by rw [hW]; rfl)

/-! ## The collection -/

/-- **All that the collection asks**, when the others have stopped: `C` is the heap as it is then, and the threads' things.  `x`: the threads; `m0`: the machine that called the collector.
It is as if the collector had been called in memory `Mb` with nobody else about, and that had come to `N`: `N` is what is there now, but for what is others' to write and for what is not said (`D`). -/
structure Cld [Oth] (L : Wl) (c0 : Nat) (s : Stw.S) (x : Cf) (m0 : X) (Wa : Wt) (C : Rcx) (s0 : UInt64) (Mb N : Nat → UInt8) : Prop where
  oth : For L (x.pubd L)
  jn : Jn C L Wa
  /-- of the registers from R15 up nothing is asked -/
  sg : ((x.w.m 0).fs, (x.w.m 0).gs, (x.w.m 0).xmm) = (C.z.1, C.z.2.1, C.z.2.2.1)
  ent : EntR C { m0 with mem := Mb }
  em : Em C Mb (C.vat { m0 with mem := Mb } S20) N
  now : ∀ z, ¬ Oth.D z → x.w.mem z = N z
  all : C.All s0
  fin : C.Fin0
  code : C.Code
  codeS : C.CodeS
  enT : RtAt C.code C.base gcA enT
  A : gcA + 2017 = C.A - 8250
  scanT : RtAt C.code C.base C.A scanT
  stk : C.G.Stk C.M0 C.sp 15
  cnt : C.r 0x10000060 = UInt64.ofNat (c0 + s.count)
  lt : c0 + (s.count + 1) < 2 ^ 64
  rl : ∀ R0, (rlOf C R0).Ok
  rlO : ∀ R0, (rlOf C R0).Of L

omit [Hosted] [Gca] in
theorem ea_eq {C C' : Rcx} (bp : C.bp = C'.bp) (hz : C.z.1 = C'.z.1) : ∀ i, i < 20 → C.ea i = C'.ea i := fun i hi => by
  unfold Rcx.ea
  split
  all_goals first
    | exact absurd hi (by decide)
    | exact congrArg (· + _) bp
    | exact congrArg (· + _) hz
    | rfl
    | (unfold Rcx.fp; rw [bp])

omit [Hosted] [Gca] in
theorem hv_eq {C' : Rcx} {M : Nat → UInt8} (me : C'.me = 0) (tb : C'.tb = L.da + 0x13000) : ∀ i, i < 20 → hv L m0 i = C'.ev { m0 with mem := M } i := fun i hi => by
  match i, hi with
  | 13, _ => exact tb.symm
  | 14, _ | 19, _ => show 2 = C'.me + 2; rw [me, UInt64.zero_add]
  | 15, _ | 17, _ | 18, _ | 12, _ => rfl
  | 16, _ =>
    show L.da + 0x13100 = C'.me <<< (6 : UInt64) + C'.tb + (256 : UInt64)
    rw [me, tb, show (0 : UInt64) <<< (6 : UInt64) = 0 from by decide, UInt64.zero_add, UInt64.add_assoc, show (0x13000 : UInt64) + 256 = 0x13100 from by decide]
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl
  | i + 20, h => omega

/-- **The collection**, to where the flag is given back, or to the message that the heap is full. -/
theorem to_give [Oth] {C' : Rcx} {s0 : UInt64} {Mb N : Nat → UInt8} (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (A : Sit L c0 s x.w (x.as (.wt Wa))) (hr : (x.w.m 0).rip = Wa.A + 0x5ff) (r12 : Wa.R0 12 = m0.reg 12) (K : Cld L c0 s x m0 Wa C' s0 Mb N) :
    Wk κ L W (fun y => ∃ s', CollEnd (hiR C' fun p => (x.w.m 0).reg (p + 15)) L c0 s (x.w.lg 0) s' y.w (y.as .co)) x := by
  obtain ⟨p0, d, B⟩ := Coll.begins ok A hr
  let f : Nat → UInt64 := fun p => (x.w.m 0).reg (p + 15)
  have sg : Sgs (x.w.m 0) = (hiR C' f).z := congrArg (fun q : UInt64 × UInt64 × (Nat → XV) => (q.1, q.2.1, q.2.2, f)) K.sg
  obtain ⟨em, r⟩ := coll_rch (C := hiR C' f) hr ⟨K.jn.code, K.jn.base, K.jn.A, K.jn.sp, K.jn.bp, K.jn.fc⟩ sg d (hi_ent K.ent) (hi_all K.all) (hi_fin K.fin) (hi_code K.code) (hi_codeS K.codeS) K.enT K.A K.scanT K.stk (by rw [hi_vat]; exact hi_em K.em) K.now r12
  exact (rch_until (J := fun s y => Coll L ok (x.pubd L) c0 s y) (fun A o => let ⟨s', B, k⟩ := (W.alt o).co hκ A; ⟨s', B, k.th, k.lg, k.me, k.cnt, fun z hz => k.mem z fun c => hz (K.oth.d z c)⟩)
    (fun A k => A.own K.oth k) (fun A => A.zok K.oth) r B em).mono fun y ⟨s', m', B, e1, e2, e3, q, e4⟩ => ⟨s', (B.amid K.oth).last (e1.trans p0) e2 e3 (hi_all K.all) (hi_fin K.fin) K.cnt K.lt K.rl K.rlO q e4⟩
end
end Mvmproof.Thr
