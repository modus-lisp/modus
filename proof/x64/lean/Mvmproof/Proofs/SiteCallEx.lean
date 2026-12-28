import Mvmproof.Proofs.SiteEx

/-!
# A call, in the example

At the main computation's call of the collector in the memory of `CoEx.lean`, `Need` is so: with the lock arena as it is at first (`e` false), and with none, as it is after a collection.
-/
namespace Mvmproof.Co.SiteEx
open Mvmproof
open Mvmproof.Gcp hiding Rng
open Mvmproof.Co.Ex (ws M0 PG CA CB fs1 look force force_eq osb os osb_in o0_ obs0 mk0 bmr chl chx tr cr hr Rng rng rng_iff O_iff win_iff cc_iff Y ncc vs0 vb apart S_ok)
open Mvmproof.Co.JoinEx (F1 look_app)
attribute [local instance] Gcp.Ex.gca

/-! ## At the call -/

/-- Up to where the lock arena goes: at first, and when it is empty. -/
def lbn (e : Bool) : Nat := if e then 0xC8000000 else 0xC8010000
/-- Memory, with that in the word for it. -/
def Me (e : Bool) (x : Nat) : UInt8 := force x (look ((0x6700BC08, lbn e) :: Co.Ex.ws))
def me (e : Bool) : X := { JoinEx.mc with mem := Me e }
def de (e : Bool) : Dm := ⟨0x20000000, 0x60000000, 0xC8000000, lbn e⟩
theorem me_out {e : Bool} {y : Nat} (h : ¬ (0x6700BC08 ≤ y ∧ y < 0x6700BC10)) : Me e y = M0 y := by
  unfold Me M0; rw [force_eq, force_eq]
  exact look_app (l := [(0x6700BC08, lbn e)]) (l' := Co.Ex.ws) fun p hp => by obtain rfl := List.mem_singleton.mp hp; exact h
theorem me_rd {e : Bool} {a : UInt64} (h : a.toNat + 8 ≤ 0x6700BC08 ∨ (0x6700BC10 ≤ a.toNat ∧ a.toNat + 8 ≤ 2 ^ 64)) : Mvmproof.read64 (Me e) a = Mvmproof.read64 M0 a :=
  read64_agree fun k hk => me_out (by rw [Now.byt (by omega) hk]; omega)
theorem sok : S.Ok := Co.Ex.S_ok (gc := true) (oo := Co.Ex.o0)
theorem chl1 : ((0x6700BC08, 8) : Nat × Nat) ∈ chl := by decide +kernel
theorem cwd (e : Bool) : Cwd K.toCs0 (de e) (Me e) where
  st y h := me_out fun q => (St_iff.mp h).2.2.2.2.2 (.inl ⟨(0x6700BC08, 8), chl1, q.1, q.2⟩)
  sp := .inl ⟨rfl, by cases e <;> decide +kernel, by cases e <;> decide +kernel⟩
  hi := (by decide : 0x60000000 = 0x20000000 + 0x40000000)
  ar := by cases e <;> decide
  en := by cases e <;> decide +kernel
  sl _ := by cases e <;> decide +kernel
  fl := by cases e <;> decide +kernel
  cnt := by cases e <;> decide +kernel
  d88 := by cases e <;> decide +kernel

/-- Where objects may live, the bitmaps, the bitmaps' words. -/
def hbr : List (Nat × Nat) := Co.Ex.ob ++ bmr ++ cfgWords.map fun a => (a.toNat, 8)
/-- The CDR that a switch writes, the value in flight. -/
def Fly (y : Nat) : Prop := 0x30000018 ≤ y ∧ y < 0x30000020
/-- Objects in the first space, something in the lock arena up to `l`. -/
def dl (l : Nat) : Dm := ⟨0x20000000, 0x60000000, 0xC8000000, l⟩
/-- The entry's words are no objects', nor in the bitmaps, nor the bitmaps' words. -/
def entb (m : X) : Bool := (List.range 24).all fun j => force (K.eaX m j).toNat fun n => Nat.ble (n + 8) (2 ^ 64) && apart [(n, 8)] hbr

section
variable {code : List UInt8} {base A l : Nat} {m : X} {i : Bool}

/-- **The heap at a call is that of `CoEx.lean`**, but for the value in flight. -/
structure Hpx (l : Nat) (m : X) : Prop where
  l1 : 0xC8000000 ≤ l
  l2 : l ≤ 0xC8010000
  mem : ∀ y, Rng hbr y → ¬ Fly y → m.mem y = M0 y
  ent : entb m = true

namespace Hpx
theorem m1 (H : Hpx l m) {y : Nat} (h : Rng hbr y) (n : ¬ Fly y) : K.M1 (dl l) m y = M0 y := by
  refine (puts_out fun p hp => ?_).trans (H.mem y h n)
  obtain ⟨j, h1, rfl⟩ := Now.mem_ents hp
  have := List.all_eq_true.mp H.ent j (List.mem_range.mpr h1)
  rw [force_eq, Bool.and_eq_true, Nat.ble_eq] at this
  exact ⟨this.1, fun q => Rng.apart ⟨_, List.mem_singleton_self _, q.1, q.2⟩ this.2 h⟩
theorem ob {y : Nat} (h : Rng Co.Ex.ob y) : Rng hbr y := Rng.app (.inl (Rng.app (.inl h)))
/-- An object's first word. -/
theorem fst {N : Nat → UInt8} (e : ∀ y, Rng hbr y → ¬ Fly y → N y = M0 y) {x : Nat} (a : x % 16 = 0) (h : 0x20000000 ≤ x ∧ x + 8 ≤ 0x60000000) : Mvmproof.read64 N (UInt64.ofNat x) = Mvmproof.read64 M0 (UInt64.ofNat x) :=
  rd_agree (by omega) fun b h1 h2 => e b (ob ⟨(0x20000000, 0x40000000), by simp [Co.Ex.ob], by dsimp only; omega, by dsimp only; omega⟩) (by unfold Fly; omega)
theorem bmy {y : Nat} (h : S.G.bm.In y) : Rng hbr y ∧ ¬ Fly y := by
  have r := Co.Ex.bm_iff.mp h
  exact ⟨Rng.app (.inl (Rng.app (.inr r))), fun q => r.apart (l' := [(0x30000018, 8)]) (by decide) ⟨_, List.mem_singleton_self _, q.1, q.2⟩⟩
theorem cfg_64 : (cfgWords.all fun b => Nat.ble (b.toNat + 8) 0x20000000) = true := by decide +kernel
theorem cfg {N : Nat → UInt8} (e : ∀ y, Rng hbr y → ¬ Fly y → N y = M0 y) {b : UInt64} (hb : b ∈ cfgWords) : Mvmproof.read64 N b = Mvmproof.read64 M0 b := read64_agree fun k hk => by
  have := Nat.le_of_ble_eq_true (List.all_eq_true.mp cfg_64 b hb)
  have q := Now.byt (a := b) (by omega) hk
  exact e _ (Rng.app (.inr ⟨(b.toNat, 8), List.mem_map_of_mem (f := fun a : UInt64 => (a.toNat, 8)) hb, by rw [q]; exact Nat.le_add_right _ _, by rw [q]; exact Nat.add_lt_add_left hk _⟩)) (by unfold Fly; omega)
theorem obs {N : Nat → UInt8} (e : ∀ y, Rng hbr y → ¬ Fly y → N y = M0 y) : Obs S.G.bm (fun x k => osb k x = true) N :=
  obs0.keep sok.bm.1.ok (fun _ hb => cfg e hb) fun y h => e y (bmy h).1 (bmy h).2
end Hpx

/-- The geometry of the collection. -/
abbrev Ge (code : List UInt8) (base A l : Nat) (m : X) : Geo := (K.coll S code base A (dl l) m).G
theorem ts_ : K.ts (dl l) = 0x80000000 := ite_eq_left rfl
theorem os15 {x : Nat} {k : Bool} (h : osb k x = true) : Mvmproof.read64 M0 (UInt64.ofNat x) &&& 15 ≠ 15 := by
  simpa using List.all_eq_true.mp Co.Ex.os_cr _ (osb_in h)
theorem sta_ (H : Hpx l m) {x : Nat} {k : Bool} (h : Sta (Ge code base A l m) (K.M1 (dl l) m) x k) : osb k x = true := by
  have src : (0x20000000 ≤ x ∧ x < 0x60000000) ∨ (0xC8000000 ≤ x ∧ x < l) := h.src
  have := H.l2
  exact ((Hpx.obs fun _ => H.m1).mo x k).mpr ⟨⟨h.al, Nat.zero_le _, show x < 0xD0000000 by omega⟩, h.start, h.kind⟩
theorem sze {N : Nat → UInt8} (e : ∀ y, Rng hbr y → ¬ Fly y → N y = M0 y) {x : Nat} {k : Bool} (h : osb k x = true) : szs N x k = szs M0 x k ∧ 0 < szs M0 x k ∧ 0x20000000 ≤ x ∧ x + szs M0 x k ≤ 0x51000080 ∧ (∀ y j, osb j y = true → y ≤ x ∨ x + szs M0 x k ≤ y) ∧ Mvmproof.read64 N (UInt64.ofNat x) = Mvmproof.read64 M0 (UInt64.ofNat x) := by
  obtain ⟨h1, h2, h3, -, h4⟩ := Co.Ex.sz_ h
  have := szs16 M0 x k
  have r := Hpx.fst e (o0_ h).2.1 (by omega)
  exact ⟨by unfold szs; rw [r], h1, h2, h3, h4, r⟩
theorem wf0 (H : Hpx l m) : Wf0 (Ge code base A l m) (K.M1 (dl l) m) 0x51000080 where
  obj x k h := by obtain ⟨h0, h1, h2, h3, -⟩ := sze (fun _ => H.m1) (sta_ H h); rw [h0]; exact ⟨h1, .inl ⟨h2, h3⟩⟩
  dj x k y j h h' ne := by
    have a := sze (fun _ => H.m1) (sta_ H h); have b := sze (fun _ => H.m1) (sta_ H h')
    rw [a.1, b.1]
    have h1 := a.2.2.2.2.1 _ _ (sta_ H h'); have h2 := b.2.2.2.2.1 _ _ (sta_ H h); omega
  fw x k h q := by
    rw [(sze (fun _ => H.m1) (sta_ H h)).2.2.2.2.2] at q
    exact absurd q (os15 (sta_ H h))
  clr k z h1 h2 := by
    have h1 : K.ts (dl l) ≤ z := h1; have h2 : z < K.ts (dl l) + 0x40000000 := h2
    rw [ts_] at h1 h2
    have e1 : bitAt (K.M1 (dl l) m) (S.G.bm.base k) 0 z = bitAt (K.M1 (dl l) m) (S.G.bm.base k) 0 (z / 16 * 16) := by unfold bitAt Gcp.gr; rw [show (z / 16 * 16 - 0) / 16 = (z - 0) / 16 by omega]
    refine e1.trans (Bool.eq_false_iff.mpr fun q => ?_)
    have r : 0 ≤ z / 16 * 16 ∧ z / 16 * 16 < S.G.bm.pe := ⟨Nat.zero_le _, show _ < 0xD0000000 by omega⟩
    obtain ⟨j, o⟩ : ∃ j, osb j (z / 16 * 16) = true := by
      cases k
      · exact ((Hpx.obs fun _ => H.m1).start _ (Nat.mul_mod_left _ _) r.1 r.2).mp q
      · exact ⟨true, ((Hpx.obs fun _ => H.m1).cons _ (Nat.mul_mod_left _ _) r.1 r.2).mp q⟩
    have := (sze (fun _ => H.m1) o).2.2.2.1; omega
  hi := by show 0x51000080 ≤ 0x60000000; decide
  room := by
    show 0x51000080 - 0x20000000 + (l - 0xC8000000) ≤ K.ts (dl l) + 0x40000000 - K.ts (dl l)
    have := H.l2; omega
  lt := by show K.ts (dl l) + 0x40000000 < 2 ^ 64; rw [ts_]; decide

/-- **What is asked of a call is so** with such a heap, whoever calls. -/
theorem need_ (H : Hpx l m) : Need S K (dl l) m where
  room _ := by
    have := H.l2
    refine ⟨by show l - 0xC8000000 ≤ 0x40000000; omega, fun x k h _ _ => ?_⟩
    obtain ⟨q, -, -, h3, -⟩ := sze H.mem (((Hpx.obs H.mem).mo x k).mpr h)
    have e : (dl l).hi = 0x60000000 ∧ (dl l).lb = l ∧ (dl l).la = 0xC8000000 := ⟨rfl, rfl, rfl⟩
    rw [e.1, e.2.1, e.2.2]; omega
/-- And what can be reached is not too much. -/
theorem fits_ (H : Hpx l m) : ¬ (K.coll S code base A (dl l) m).Over := fun ⟨L, p, h, q⟩ => by
  have h1 : p ≤ K.ts (dl l) + ((0x51000080 - 0x20000000) + (l - 0xC8000000)) := (wf0 H).live h
  have e : (K.coll S code base A (dl l) m).lim = K.ts (dl l) + K.n - rsv ((dl l).hi - (dl l).lo) := rfl
  rw [e, show (dl l).hi - (dl l).lo = 0x40000000 from (by decide : 0x60000000 - 0x20000000 = 0x40000000), show K.n = 0x40000000 from rfl] at q
  have := H.l2; have : rsv 0x40000000 ≤ 0xE000000 := by decide +kernel
  rw [ts_] at h1 q; omega
end

theorem hpx (e : Bool) : Hpx (lbn e) (me e) := ⟨by cases e <;> decide, by cases e <;> decide, fun y h _ => me_out fun q => h.apart (l' := [(0x6700BC08, 8)]) (by decide +kernel) ⟨_, List.mem_singleton_self _, q.1, q.2⟩, by cases e <;> decide +kernel⟩
theorem need (e : Bool) : Need S K (de e) (me e) := need_ (hpx e)

/-- **So all is known that the collector needs**, whatever its code, with something in the lock arena and with nothing. -/
theorem now (e : Bool) : Now S K (de e) false (me e) where
  s := site
  c := cwd e
  n := need e
  sb := rfl
  r14 := by cases e <;> decide +kernel
  lo := by cases e <;> decide +kernel
  hi := by cases e <;> decide +kernel
  al := by cases e <;> decide +kernel
  ok := sok
  y := Co.Ex.Y_ok
  top := by cases e <;> decide +kernel
  dep j hj := by
    cases j
    · exact absurd rfl hj
    · exact ⟨by cases e <;> decide +kernel, Co.Ex.vt_ (by cases e <;> decide +kernel) _⟩
  vt := Co.Ex.vt_ (by cases e <;> decide +kernel)
  bnd _ := tie.bd fun _ => ⟨by cases e <;> decide +kernel, by cases e <;> decide +kernel⟩
  tab := Co.Ex.tab0.keep sok fun hx ht => readZ_congr fun k hk => me_out (by
    obtain ⟨t, c, t2⟩ := ht.at sok.ctl hx
    have := hx.2
    have c2 : S.G.c.toNat / 2 = 0x61000000 := by decide
    rw [Now.byt (by rw [c.eq]; omega) hk, c.eq]; omega)
  marks := ⟨_, _, by
    have m : Mks S.G.bm (de false) (Me e) 0x41000020 0x50000000 := mk0.same sok.bm.1.ok (fun a ha => Hpx.cfg (hpx e).mem ha) (fun y hy => (hpx e).mem y (Hpx.bmy hy).1 (Hpx.bmy hy).2)
      fun y hy => me_out fun q => by have := mk0.fst hy; unfold Dm.In at this; simp only [Co.Ex.d0] at this; omega
    refine { m with obj := fun x k h => ?_, off := fun y h => m.off y ?_, rng := ⟨m.rng.1, m.rng.2.1, m.rng.2.2.1, by cases e <;> decide⟩ }
    · obtain ⟨q, h1, h2, h3, -⟩ := sze (hpx e).mem (((Hpx.obs (hpx e).mem).mo x k).mpr h)
      rw [show szs (me e).mem x k = szs M0 x k from q]; exact ⟨h1, .inl ⟨h2, Nat.le_trans h3 (by show 0x51000080 ≤ 0x60000000; decide)⟩⟩
    · have l : lbn e ≤ 0xC8010000 := by cases e <;> decide
      exact h.imp id fun h => ⟨h.1, Nat.lt_of_lt_of_le h.2 l⟩⟩
theorem held (e : Bool) : Held S (K.coll S code base A (de e) (me e)) false (me e) :=
  (now e).held (by show 0x1EFFFFB + 5 < 2 ^ 64; decide) (by show Npt S.Hb (UInt64.ofNat (0x1EFFFFB + 5)); exact ⟨fun q => absurd q (by decide), fun q => absurd q (by decide)⟩)
/-- The machine of `JoinEx.lean`. -/
theorem mc_ : JoinEx.mc = me false := by
  have m : JoinEx.mc.mem = Me false := funext fun y => by
    by_cases q : 0x6700BC08 ≤ y ∧ y < 0x6700BC10
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ y = 0x6700BC08 + k := ⟨y - 0x6700BC08, by omega, by omega⟩
      exact (by decide +kernel : ∀ k, k < 8 → M0 (0x6700BC08 + k) = Me false (0x6700BC08 + k)) k hk
    · exact (me_out q).symm
  show _ = { JoinEx.mc with mem := Me false }; rw [← m]
/-- From what the coroutines keep alone: its call. -/
theorem of_ : ∃ d, Now S K d false JoinEx.mc :=
  Now.of site tie sok Co.Ex.Y_ok rfl JoinEx.chk JoinEx.evok (fun j hj => by cases j <;> first | exact absurd rfl hj | exact ⟨by decide +kernel, Co.Ex.vt_ (by decide +kernel) _⟩) rfl fun d h => by
    rw [mc_] at h ⊢
    obtain rfl := h.uniq (cwd false) (by decide) (by decide)
    exact need false
end Mvmproof.Co.SiteEx
