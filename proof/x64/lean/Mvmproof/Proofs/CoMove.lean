import Mvmproof.Proofs.CoErr
import Mvmproof.Proofs.CoHeap

/-!
# The coroutine code's facts about memory after a collection

`Tr` (`CoHeap.lean`) carries one word of an object over a collection; here the chains of them the code rests on are carried: the way through the globals table to a
bucket, the bucket, the cells of the globals cache, and with them `GI`, what every function of the coroutine code counts on.
-/
namespace Mvmproof.Co
variable [Gca]
open Mvmproof Mvmproof.Co.Entry Mvmproof.Co.Bind

/-- `n` bytes at `a` where no objects live and the collector does not write. -/
def Fix (H Ch : UInt64 → Prop) (a : UInt64) (n : Nat) : Prop := ∀ i : Nat, i < n → ¬ H (a + i.toUInt64) ∧ ¬ Ch (a + i.toUInt64)

/-- The words of low memory and of the control page the coroutine code reads. -/
def lowW (G : Gc) : List (UInt64 × Nat) :=
  [(268438968, 4), (268438880, 8), (268588933, 1), (268587077, 1), (stopFlag, 8), (268438952, 8), (268439544, 4), (268439304, 8), (shrW G.c 1, 8), (shrW (G.c + 64) 1, 8)]

/-- Those stay, and those of a computation's window and its filter. -/
structure Stl (H Ch : UInt64 → Prop) (G : Gc) (md : Nat) (wf fs gs : UInt64) : Prop where
  low : ∀ q ∈ lowW G, Fix H Ch q.1 q.2
  top : ∀ x : UInt64, x.toNat % 2 = 0 → x.toNat < 128 → Fix H Ch (shrW (G.c + (mulW x 16 + 18432)) 1) 8
  gs : Fix H Ch (gs + 16) 8
  self : Fix H Ch (fs + 268438576) 8
  win : md = 2 → ∀ o ∈ [(268438624 : UInt64), 268438640], Fix H Ch (fs + o) 8
  cnt : md = 2 → ∀ k : UInt64, Fix H Ch (shrW ((k &&& 8190) + wf) 1) 1

section
variable {Ch W0 W1 : UInt64 → Prop} {M0 M1 : Nat → UInt8} {ρ : UInt64 → UInt64} {E : Env} {W W' : UInt64 → Prop} {G : Gc} {fs : UInt64} {gc : Bool} {p p' : Gp}

/-- The way through the globals table to the bucket of the mixed key `mx`, of which `Q` holds. -/
def PathT (E : Env) (W : UInt64 → Prop) (G : Gc) (fs : UInt64) (M : Nat → UInt8) (mx : UInt64) (Q : UInt64 → Prop) : Prop :=
  ∃ ht d0 d1 d2 d3 d4 d5 h v L b, Wd E W fs M 268435584 8 ht ∧ Cdr E W G fs M ht d0 ∧ Cdr E W G fs M d0 d1 ∧ Cdr E W G fs M d1 d2 ∧ Cdr E W G fs M d2 d3 ∧ Cdr E W G fs M d3 d4 ∧
    Cdr E W G fs M d4 d5 ∧ Car E W G fs M d5 h ∧ Car E W G fs M h v ∧ isObj v nilWord = true ∧ v ≠ nilWord ∧ v.toNat % 2 = 1 ∧ Wd E W fs M (v - 9) 8 L ∧
    0 < L.toNat / 256 ∧ L.toNat / 256 < 2 ^ 48 ∧ Wd E W fs M (v + shlW (mx &&& (shlW (shrW L 8) 1 - 2)) 2 + 7) 8 b ∧ Q b ∧ L &&& 255 = 50 ∧ G.hb (v - 9)

theorem nt_shl2 {a : UInt64} (h : a.toNat < 2 ^ 61) : (shlW a 2).toNat = 4 * a.toNat := by
  show (a <<< 2).toNat = _
  rw [UInt64.toNat_shiftLeft]; show a.toNat <<< 2 % 2 ^ 64 = _; rw [Nat.shiftLeft_eq]; omega

/-- A masked word picks an element of the vector. -/
theorem mask_el {mx L : UInt64} (h0 : 0 < L.toNat / 256) (h1 : L.toNat / 256 < 2 ^ 48) :
    ∃ i, i < L.toNat / 256 ∧ 7 + UInt64.ofNat (8 * i) = shlW (mx &&& (shlW (shrW L 8) 1 - 2)) 2 + 7 := by
  have a1 : (shrW L 8).toNat = L.toNat / 256 := nt_shr (by decide)
  have a2 : (shlW (shrW L 8) 1).toNat = 2 * (L.toNat / 256) := by rw [nt_shl1 (by omega), a1]
  have a3 : (shlW (shrW L 8) 1 - 2).toNat = 2 * (L.toNat / 256 - 1) := by rw [nt_sub (by rw [a2]; show 2 ≤ _; omega), a2]; show _ - 2 = _; omega
  have a4 : (mx &&& (shlW (shrW L 8) 1 - 2)).toNat ≤ 2 * (L.toNat / 256 - 1) := by rw [UInt64.toNat_and, a3]; exact Nat.and_le_right
  have a5 : (mx &&& (shlW (shrW L 8) 1 - 2)).toNat % 2 = 0 := by
    rw [UInt64.toNat_and, a3]
    have := @Nat.and_mod_two_pow mx.toNat (2 * (L.toNat / 256 - 1)) 1
    rw [show 2 ^ 1 = 2 from rfl] at this
    rw [this, Nat.mul_mod_right]; exact Nat.and_zero _
  generalize (mx &&& (shlW (shrW L 8) 1 - 2)) = y at a4 a5
  refine ⟨y.toNat / 2, by omega, ?_⟩
  rw [UInt64.add_comm]; congr 1
  exact u64_eq (by rw [ofN (by omega), nt_shl2 (by omega)]; omega)

/-- An element by its fixnum index. -/
theorem fix_el {x : UInt64} {n : Nat} (h : x.toNat % 2 = 0) (hn : x.toNat < 2 * n) (hx : x.toNat < 2 ^ 61) : x.toNat / 2 < n ∧ 7 + UInt64.ofNat (8 * (x.toNat / 2)) = shlW x 2 + 7 := by
  refine ⟨by omega, ?_⟩
  rw [UInt64.add_comm]; congr 1
  exact u64_eq (by rw [ofN (by omega), nt_shl2 (by omega)]; omega)

theorem low_even {k : UInt64} (h : k.toNat % 2 = 0) : k &&& 7 ≠ 1 := even_low h

variable (T : Tr Ch W0 W1 M0 M1 ρ E W W' G fs)
include T

theorem Tr.fx {a v : UInt64} {n : Nat} (h : Wd E W fs M0 a n v) (hs : Fix G.hb Ch a n) : Wd E W' fs M1 a n v := T.st h hs

theorem Tr.path {mx : UInt64} {Q Q' : UInt64 → Prop} (hQ : ∀ b, Lk G.hb W0 M0 b → Q b → Q' (ρ b)) (h : PathT E W G fs M0 mx Q) : PathT E W' G fs M1 mx Q' ∧ ∃ b, Lk G.hb W0 M0 b ∧ Q b := by
  obtain ⟨ht, d0, d1, d2, d3, d4, d5, h, v, L, b, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, -, -, a12, a13, a14, a15, a16, a17, a18⟩ := h
  obtain ⟨b0, l0⟩ := T.root (by simp [Rts]) a0
  obtain ⟨b1, l1⟩ := T.cdr a1 l0
  obtain ⟨b2, l2⟩ := T.cdr a2 l1
  obtain ⟨b3, l3⟩ := T.cdr a3 l2
  obtain ⟨b4, l4⟩ := T.cdr a4 l3
  obtain ⟨b5, l5⟩ := T.cdr a5 l4
  obtain ⟨b6, l6⟩ := T.cdr a6 l5
  obtain ⟨b7, l7⟩ := T.car a7 l6
  obtain ⟨b8, l8⟩ := T.car a8 l7
  have vc : Vc E W G fs M0 v L := ⟨isObj_tag a9, a12, .inl a17, a18⟩
  have vc' := T.vc vc l8
  obtain ⟨o1, o2, o3⟩ := T.nno ⟨vc'.tag, vc'.hp⟩
  obtain ⟨i, hi, eo⟩ := mask_el (mx := mx) a13 a14
  obtain ⟨b9, l9⟩ := T.el vc l8 hi eo (by rw [← UInt64.add_assoc]; exact a15)
  exact ⟨⟨_, _, _, _, _, _, _, _, _, L, _, b0, b1, b2, b3, b4, b5, b6, b7, b8, o1, o2, o3, vc'.hdr, a13, a14, by rw [UInt64.add_assoc]; exact b9, hQ _ l9 a16, a17, vc'.hp⟩, b, l9, a16⟩

theorem Tr.chain {c b : UInt64} (h : Chain E W G fs M0 c b) (l : Lk G.hb W0 M0 b) : Chain E W' G fs M1 (ρ c) (ρ b) := by
  induction h with
  | hit a => exact .hit (T.car a l).1
  | next a b n d _ ih =>
    obtain ⟨a1, l1⟩ := T.car a l
    obtain ⟨b1, l2⟩ := T.car b l1
    obtain ⟨d1, l3⟩ := T.cdr d l
    exact .next a1 b1 (T.ne (low_even (by decide)) l2 n) d1 (ih l3)

theorem Tr.chainK {k r b : UInt64} (hk : k.toNat % 2 = 0) (h : ChainK E W G fs M0 k r b) (l : Lk G.hb W0 M0 b) : ChainK E W' G fs M1 k (ρ r) (ρ b) ∧ (r = nilWord ∨ Lk G.hb W0 M0 r) := by
  induction h with
  | nil h => rw [T.nil]; exact ⟨.nil (by rw [h, T.nil]), .inl h⟩
  | hit a b =>
    obtain ⟨a1, l1⟩ := T.car a l
    obtain ⟨b1, -⟩ := T.car b l1
    rw [T.C.low (low_even hk)] at b1
    exact ⟨.hit a1 b1, .inr l1⟩
  | next a b n d _ ih =>
    obtain ⟨a1, l1⟩ := T.car a l
    obtain ⟨b1, l2⟩ := T.car b l1
    obtain ⟨d1, l3⟩ := T.cdr d l
    exact ⟨.next a1 b1 (T.ne (low_even hk) l2 n) d1 (ih l3).1, (ih l3).2⟩

omit T in
theorem look_path {k r : UInt64} {M : Nat → UInt8} : Look E W G fs M k r ↔ PathT E W G fs M (mixW k) (ChainK E W G fs M k r) := by unfold Look PathT; exact Iff.rfl
theorem Tr.skok {q : Sk} {sg : Nat → UInt64} (hk : q.key.toNat % 2 = 0) (h : Skok E W G q fs M0) : Skok E W' G ⟨q.key, ρ q.c, ρ q.v, sg⟩ fs M1 := by
  obtain ⟨h1, h2⟩ := h
  rw [look_path] at h1
  obtain ⟨p1, b, l, hb⟩ := T.path (mx := mixW q.key) (Q := ChainK E W G fs M0 q.key q.c) (Q' := ChainK E W' G fs M1 q.key (ρ q.c)) (fun b l h => (T.chainK hk h l).1) h1
  have ho := (T.chainK hk hb l).2
  refine ⟨look_path.mpr p1, ?_⟩
  rcases h2 with ⟨a, b⟩ | a
  · exact .inl ⟨by show ρ q.c = _; rw [a, T.nil], by show ρ q.v = _; rw [b]; exact T.C.low (by decide)⟩
  · exact .inr (T.cdr a (ho.resolve_left a.nn)).1

theorem Tr.sks {al : List UInt64} (ha : ∀ k ∈ al, k.toNat % 2 = 0) (h : Sks al E W G fs M0) : Sks al E W' G fs M1 := fun k hk => by
  obtain ⟨c, v, h⟩ := h k hk
  exact ⟨ρ c, ρ v, T.skok (q := ⟨k, c, v, fun _ => 0⟩) (sg := fun _ => 0) (ha k hk) h⟩

/-- The cell of a special in the cache and its value. -/
theorem Tr.gvc {L off k cl v : UInt64} {i : Nat} (h : Vc E W G fs M0 p.cv L) (l : Lk G.hb W0 M0 p.cv) (ep : p'.cv = ρ p.cv) (hi : i < L.toNat / 256) (eo : 7 + UInt64.ofNat (8 * i) = off) (hk : k.toNat % 2 = 0)
    (g : Gvc E W G p fs M0 off k cl v) : Gvc E W' G p' fs M1 off k (ρ cl) (ρ v) ∧ Lk G.hb W0 M0 v := by
  obtain ⟨a, la⟩ := T.cell h l ep hi eo hk g.cell
  obtain ⟨b, lb⟩ := T.cdr ⟨g.cell.nn, g.cell.tag, g.val, g.cell.hp⟩ la
  exact ⟨⟨a, b.at_, T.ne (by decide) lb g.nu⟩, lb⟩

/-- **What every function of the coroutine code counts on.** -/
theorem Tr.gi {gs : UInt64} (X : Stl G.hb Ch G p.md p.wf fs gs) (e1 : p'.md = p.md) (e2 : p'.cv = ρ p.cv) (e3 : p'.c1 = ρ p.c1) (e4 : p'.c2 = ρ p.c2) (e5 : p'.wf = p.wf)
    (v2 : ∀ i : Nat, i < 8 → W' (p'.c2 + 7 + i.toUInt64)) (w : ∀ y, W' y → E.O y ∧ ¬ CcW fs y ∧ (gc = true → ∀ c ∈ cfgWords, 8 ≤ (y - c).toNat))
    (st : gc = true → ∀ M' : Nat → UInt8, (∀ y : UInt64, E.O y → ¬ CcW fs y → ¬ W' y → M' y.toNat = M1 y.toNat) → ∀ v, CardIn E.G M' (p'.c2 + 7) ∧ Guarded E M' fs (guardLets M' fs p'.c2 v = true))
    (g : GI E gc W G p fs M0) : GI E gc W' G p' fs M1 := by
  have low : ∀ {a n v}, (a, n) ∈ lowW G → Wd E W fs M0 a n v → Wd E W' fs M1 a n v := fun m h => T.st h (X.low _ m)
  obtain ⟨b0, l0⟩ := T.root (by simp [Rts]) g.cv
  obtain ⟨L, h1, h2, h3, h4, h5⟩ := g.len
  have vc : Vc E W G fs M0 p.cv L := ⟨isObj_tag g.obj.1, h1, .inl h4, h5⟩
  have vc' := T.vc vc l0
  obtain ⟨o1, -, o3⟩ := T.nno ⟨vc'.tag, vc'.hp⟩
  have hL : 400 < L.toNat / 256 := by
    have a1 : (shrW L 8).toNat = L.toNat / 256 := nt_shr (by decide)
    have := toNat_lt64 L
    rw [nt_shl1 (by rw [a1]; omega), a1] at h2; omega
  obtain ⟨s1, l1⟩ := T.cell (p' := p') (i := 398) vc l0 e2 (by omega) rfl (by decide) g.s1
  obtain ⟨s2, l2⟩ := T.cell (p' := p') (i := 400) vc l0 e2 (by omega) rfl (by decide) g.s2
  exact
    { arm := g.arm.imp fun _ h => ⟨h.1, low (by simp [lowW]) h.2⟩
      cv := by rw [e2]; exact b0
      obj := by rw [e2]; exact ⟨o1, o3⟩
      len := ⟨L, by rw [e2]; exact vc'.hdr, h2, h3, h4, by rw [e2]; exact vc'.hp⟩
      s1 := by rw [e3]; exact s1
      v1 := by have := (T.cdr ⟨g.s1.nn, g.s1.tag, g.v1, g.s1.hp⟩ l1).1.at_; rwa [T.C.low (low_even g.ctl.1), ← e3] at this
      s2 := by rw [e4]; exact s2
      v2 := v2
      me := by
        rcases g.me with ⟨a, b⟩ | a
        · refine .inl ⟨T.st a X.self, ?_⟩
          rcases b with ⟨b, c⟩ | ⟨b, ⟨v, c, d⟩, e, f⟩
          · exact .inl ⟨e1.trans b, low (by simp [lowW]) c⟩
          · exact .inr ⟨e1.trans b, ⟨v, c, low (by simp [lowW]) d⟩, low (by simp [lowW]) e, low (by simp [lowW]) f⟩
        · exact .inr ⟨e1.trans a.md, a.lo, a.hi, T.st a.self X.self, a.ext.imp fun _ h => ⟨h.1, T.st h.2 (X.win a.md _ (by simp))⟩, by rw [e5]; exact T.st a.wide (X.win a.md _ (by simp)), by rw [e5]; exact a.wf,
            by rw [e5]; exact T.st a.f1 (X.cnt a.md kc), by rw [e5]; exact T.st a.f2 (X.cnt a.md kv)⟩
      w := w
      st := st
      ctl := g.ctl
      on := low (by simp [lowW]) g.on
      tab := ⟨by rw [e4]; exact (T.path (Q := Chain E W G fs M0 p.c2) (fun b l h => T.chain h l) g.tab.way).1, low (by simp [lowW]) g.tab.stop⟩
      win := ⟨low (by simp [lowW]) g.win.1, g.win.2⟩
      top := fun x a b => ⟨T.st (g.top x a b).1 (X.top x a b), (g.top x a b).2⟩
      pg := ⟨low (by simp [lowW]) g.pg.1, g.pg.2⟩ }

/-- With the percpu words, and the region the collector left. -/
theorem Tr.ga {b : Bases} (e : b.fs = fs) {va va' : UInt64} (X : Stl G.hb Ch G p.md p.wf fs b.gs) (e1 : p'.md = p.md) (e2 : p'.cv = ρ p.cv) (e3 : p'.c1 = ρ p.c1) (e4 : p'.c2 = ρ p.c2) (e5 : p'.wf = p.wf)
    (v2 : ∀ i : Nat, i < 8 → W' (p'.c2 + 7 + i.toUInt64)) (w : ∀ y, W' y → E.O y ∧ ¬ CcW fs y ∧ (gc = true → ∀ c ∈ cfgWords, 8 ≤ (y - c).toNat))
    (st : gc = true → ∀ M' : Nat → UInt8, (∀ y : UInt64, E.O y → ¬ CcW fs y → ¬ W' y → M' y.toNat = M1 y.toNat) → ∀ v, CardIn E.G M' (p'.c2 + 7) ∧ Guarded E M' fs (guardLets M' fs p'.c2 v = true))
    (rg : ∀ a ∈ [(268435520 : UInt64), 268435536], ∀ i : Nat, i < 8 → E.O (a + i.toUInt64) ∧ ¬ CcW fs (a + i.toUInt64) ∧ ¬ W' (a + i.toUInt64))
    (r1 : (readZ M1 268435520 8).toNat ≤ va'.toNat) (r2 : va'.toNat < (readZ M1 268435520 8).toNat + (readZ M1 268435536 8).toNat ∧ (readZ M1 268435520 8).toNat + (readZ M1 268435536 8).toNat < 2 ^ 61)
    (sw : WSw W' G) (g : GA E gc W G p b M0 va) : GA E gc W' G p' b M1 va' := by
  subst e
  exact
    { gi := T.gi X e1 e2 e3 e4 e5 v2 w st g.gi
      cpu := ⟨g.cpu.1.imp fun _ h => ⟨h.1, T.st h.2 (X.low (268439544, 4) (by simp [lowW]))⟩, T.st g.cpu.2 X.gs⟩
      reg := ⟨T.st g.reg.1 (X.low (268439304, 8) (by simp [lowW])), _, _, ⟨rg _ (by simp), rfl⟩, ⟨rg _ (by simp), rfl⟩, r1, r2⟩
      sw := sw
      cc := g.cc }
end
end Mvmproof.Co
