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

/-- The entry's words are no objects', nor in the bitmaps, nor the bitmaps' words. -/
theorem ents_ok (e : Bool) : ((List.range 24).all fun j => force (K.eaX (me e) j).toNat fun n => Nat.ble (n + 8) (2 ^ 64) && apart [(n, 8)] (Co.Ex.ob ++ bmr ++ cfgWords.map fun a => (a.toNat, 8))) = true := by cases e <;> decide +kernel
theorem m1O {e : Bool} {y : Nat} (h : Rng (Co.Ex.ob ++ bmr ++ cfgWords.map fun a => (a.toNat, 8)) y) : K.M1 (de e) (me e) y = M0 y := by
  refine (puts_out fun p hp => ?_).trans (me_out fun q => ?_)
  · obtain ⟨j, h1, rfl⟩ := Now.mem_ents hp
    have := List.all_eq_true.mp (ents_ok e) j (List.mem_range.mpr h1)
    rw [force_eq, Bool.and_eq_true, Nat.ble_eq] at this
    exact ⟨this.1, fun q => Rng.apart ⟨_, List.mem_singleton_self _, q.1, q.2⟩ this.2 h⟩
  · exact h.apart (l' := [(0x6700BC08, 8)]) (by decide +kernel) ⟨_, List.mem_singleton_self _, q.1, q.2⟩
theorem obE {e : Bool} {y : Nat} (h : Rng Co.Ex.ob y) : K.M1 (de e) (me e) y = M0 y := m1O (Rng.app (.inl (Rng.app (.inl h))))
theorem rdE {e : Bool} {x : Nat} (h : 0x20000000 ≤ x ∧ x + 8 ≤ 0x60000000) : Mvmproof.read64 (K.M1 (de e) (me e)) (UInt64.ofNat x) = Mvmproof.read64 M0 (UInt64.ofNat x) :=
  rd_agree (by omega) fun b h1 h2 => obE ⟨(0x20000000, 0x40000000), by simp [Co.Ex.ob], by dsimp only; omega, by dsimp only; omega⟩

/-- The geometry of the collection. -/
abbrev Ge (code : List UInt8) (base A : Nat) (e : Bool) : Geo := (K.coll S code base A (de e) (me e)).G
theorem cfg_64 : (cfgWords.all fun b => Nat.ble (b.toNat + 8) 0x6700BC08) = true := by decide +kernel
theorem cfg64 {b : UInt64} (hb : b ∈ cfgWords) : b.toNat + 8 ≤ 0x6700BC08 := Nat.le_of_ble_eq_true (List.all_eq_true.mp cfg_64 b hb)
theorem obs1 (e : Bool) : Obs S.G.bm (fun x k => osb k x = true) (K.M1 (de e) (me e)) := by
  refine obs0.keep sok.bm.1.ok (fun b hb => read64_agree fun k hk => m1O (Rng.app (.inr ?_))) fun y h => m1O (Rng.app (.inl (Rng.app (.inr (Co.Ex.bm_iff.mp h)))))
  have := cfg64 hb
  have q := Now.byt (a := b) (by omega) hk
  exact ⟨(b.toNat, 8), List.mem_map_of_mem (f := fun a : UInt64 => (a.toNat, 8)) hb, by rw [q]; exact Nat.le_add_right _ _, by rw [q]; exact Nat.add_lt_add_left hk _⟩
theorem tsE (e : Bool) : K.ts (de e) = 0x80000000 := ite_eq_left rfl
theorem os15 {x : Nat} {k : Bool} (h : osb k x = true) : Mvmproof.read64 M0 (UInt64.ofNat x) &&& 15 ≠ 15 := by
  have t : (os.all fun p => !(Mvmproof.read64 M0 (UInt64.ofNat p.1) &&& 15 == 15)) = true := by decide +kernel
  simpa using List.all_eq_true.mp t _ (osb_in h)
variable {code : List UInt8} {base A : Nat} {e : Bool}
theorem staE {x : Nat} {k : Bool} (h : Sta (Ge code base A e) (K.M1 (de e) (me e)) x k) : osb k x = true := by
  have src : (0x20000000 ≤ x ∧ x < 0x60000000) ∨ (0xC8000000 ≤ x ∧ x < lbn e) := h.src
  have l : lbn e ≤ 0xC8010000 := by cases e <;> decide
  exact ((obs1 e).mo x k).mpr ⟨⟨h.al, Nat.zero_le _, show x < 0xD0000000 by omega⟩, h.start, h.kind⟩
theorem szE {x : Nat} {k : Bool} (h : osb k x = true) : szs (K.M1 (de e) (me e)) x k = szs M0 x k ∧ 0 < szs M0 x k ∧ 0x20000000 ≤ x ∧ x + szs M0 x k ≤ 0x51000080 ∧ ∀ y j, osb j y = true → y ≤ x ∨ x + szs M0 x k ≤ y := by
  obtain ⟨h1, h2, h3, -, h4⟩ := Co.Ex.sz_ h
  have := szs16 M0 x k
  exact ⟨by unfold szs; rw [rdE (by omega)], h1, h2, h3, h4⟩
theorem wf0 : Wf0 (Ge code base A e) (K.M1 (de e) (me e)) 0x51000080 where
  obj x k h := by obtain ⟨h0, h1, h2, h3, -⟩ := szE (e := e) (staE h); rw [h0]; exact ⟨h1, .inl ⟨h2, h3⟩⟩
  dj x k y j h h' ne := by
    have a := szE (e := e) (staE h); have b := szE (e := e) (staE h')
    rw [a.1, b.1]
    have h1 := a.2.2.2.2 _ _ (staE h'); have h2 := b.2.2.2.2 _ _ (staE h); omega
  fw x k h q := by
    obtain ⟨-, h1, h2, h3, -⟩ := szE (e := e) (staE h)
    have := szs16 M0 x k
    rw [rdE (by omega)] at q
    exact absurd q (os15 (staE h))
  clr k z h1 h2 := by
    have h1 : K.ts (de e) ≤ z := h1; have h2 : z < K.ts (de e) + 0x40000000 := h2
    rw [tsE] at h1 h2
    have e1 : bitAt (K.M1 (de e) (me e)) (S.G.bm.base k) 0 z = bitAt (K.M1 (de e) (me e)) (S.G.bm.base k) 0 (z / 16 * 16) := by unfold bitAt Gcp.gr; rw [show (z / 16 * 16 - 0) / 16 = (z - 0) / 16 by omega]
    refine e1.trans (Bool.eq_false_iff.mpr fun q => ?_)
    have r : 0 ≤ z / 16 * 16 ∧ z / 16 * 16 < S.G.bm.pe := ⟨Nat.zero_le _, show _ < 0xD0000000 by omega⟩
    obtain ⟨j, o⟩ : ∃ j, osb j (z / 16 * 16) = true := by
      cases k
      · exact ((obs1 e).start _ (Nat.mul_mod_left _ _) r.1 r.2).mp q
      · exact ⟨true, ((obs1 e).cons _ (Nat.mul_mod_left _ _) r.1 r.2).mp q⟩
    have := (szE (e := e) o).2.2.2.1; omega
  hi := by show 0x51000080 ≤ 0x60000000; decide
  room := by
    show 0x51000080 - 0x20000000 + (lbn e - 0xC8000000) ≤ K.ts (de e) + 0x40000000 - K.ts (de e)
    rw [tsE]; cases e <;> decide
  lt := by show K.ts (de e) + 0x40000000 < 2 ^ 64; rw [tsE]; decide

/-- **What is asked of the call is so.** -/
theorem need (e : Bool) : Need S K (de e) false (me e) where
  bnd j c h := by
    unfold Bnw at h
    cases j
    · rw [show bwin K.d60 (S.Y.fs false) = 0 by decide +kernel, ite_eq_left rfl] at h
      obtain ⟨i, h, -⟩ := h; omega
    · obtain ⟨i, h, -⟩ := h
      rw [show (if bwin K.d60 (S.Y.fs true) = 0 then 0 else nn (Mvmproof.read64 (me e).mem (bwin K.d60 (S.Y.fs true) + 0x10000C58) >>> 1)) = 0 by cases e <;> decide +kernel] at h
      omega
  last j c h1 h2 h3 := by
    cases j
    · have h2 : 0x60020000 ≤ c := h2; have h3 : c < 0x60020000 := h3; omega
    · have h2 : 0x63010000 ≤ c := h2; have h3 : c < 0x63010008 := h3
      obtain rfl : c = 0x63010000 := by omega
      exact Npt.low (by cases e <;> decide +kernel)
  fw x h q := by
    have o : osb true x = true := (obs0.mo x true).mpr (h.same sok.bm.1.ok fun y hy => (me_out fun q => (Co.Ex.bm_iff.mp hy).apart (l' := [(0x6700BC08, 8)]) (by decide +kernel) ⟨_, List.mem_singleton_self _, q.1, q.2⟩).symm)
    obtain ⟨-, h1, h2, h3, -⟩ := szE (e := e) o
    have := szs16 M0 x true
    have q : Mvmproof.read64 (Me e) (UInt64.ofNat x) &&& 15 = 15 := q
    rw [me_rd (by rw [on (by omega)]; omega)] at q
    exact absurd q (os15 o)
  fits code base A L p h := Nat.lt_of_le_of_lt (wf0.live h) (by
    show K.ts (de e) + (0x51000080 - 0x20000000 + (lbn e - 0xC8000000)) < K.ts (de e) + 0x40000000 - rsv 0x40000000
    rw [tsE]; cases e <;> decide)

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
    · cases e <;> decide +kernel
  tab := Co.Ex.tab0.keep sok fun hx ht => readZ_congr fun k hk => me_out (by
    obtain ⟨t, c, t2⟩ := ht.at sok.ctl hx
    have := hx.2
    have c2 : S.G.c.toNat / 2 = 0x61000000 := by decide
    rw [Now.byt (by rw [c.eq]; omega) hk, c.eq]; omega)
  marks := ⟨_, _, by
    have m : Mks S.G.bm (de false) (Me e) 0x41000020 0x50000000 := mk0.same sok.bm.1.ok (fun a ha => me_rd (.inl (cfg64 ha)))
      (fun y hy => me_out fun q => (Co.Ex.bm_iff.mp hy).apart (l' := [(0x6700BC08, 8)]) (by decide +kernel) ⟨_, List.mem_singleton_self _, q.1, q.2⟩)
      fun y hy => me_out fun q => by have := mk0.fst hy; unfold Dm.In at this; simp only [Co.Ex.d0] at this; omega
    refine { m with obj := fun x k h => ?_, off := fun y h => m.off y ?_, rng := ⟨m.rng.1, m.rng.2.1, m.rng.2.2.1, by cases e <;> decide⟩ }
    · have o : osb k x = true := (obs0.mo x k).mpr (h.same sok.bm.1.ok fun y hy => (me_out fun q => (Co.Ex.bm_iff.mp hy).apart (l' := [(0x6700BC08, 8)]) (by decide +kernel) ⟨_, List.mem_singleton_self _, q.1, q.2⟩).symm)
      obtain ⟨-, h1, h2, h3, -⟩ := szE (e := e) o
      have q : szs (Me e) x k = szs M0 x k := by have := szs16 M0 x k; unfold szs; rw [me_rd (by rw [on (by omega)]; omega)]
      rw [show szs (me e).mem x k = szs M0 x k from q]; exact ⟨h1, .inl ⟨h2, Nat.le_trans h3 (by show 0x51000080 ≤ 0x60000000; decide)⟩⟩
    · have l : lbn e ≤ 0xC8010000 := by cases e <;> decide
      exact h.imp id fun h => ⟨h.1, Nat.lt_of_lt_of_le h.2 l⟩⟩
theorem held (e : Bool) : Held S (K.coll S code base A (de e) (me e)) false (me e) :=
  (now e).held (by show 0x1EFFFFB + 5 < 2 ^ 64; decide) (by show Npt S.Hb (UInt64.ofNat (0x1EFFFFB + 5)); exact ⟨fun q => absurd q (by decide), fun q => absurd q (by decide)⟩)
/-- From what the coroutines keep alone: the call of `JoinEx.lean`. -/
theorem of_ : ∃ d, Now S K d false JoinEx.mc :=
  Now.of site tie sok Co.Ex.Y_ok rfl JoinEx.chk JoinEx.evok (fun j hj => by cases j <;> first | exact absurd rfl hj | decide +kernel) rfl fun d h => by
    have m : JoinEx.mc.mem = Me false := funext fun y => by
      by_cases q : 0x6700BC08 ≤ y ∧ y < 0x6700BC10
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ y = 0x6700BC08 + k := ⟨y - 0x6700BC08, by omega, by omega⟩
        exact (by decide +kernel : ∀ k, k < 8 → M0 (0x6700BC08 + k) = Me false (0x6700BC08 + k)) k hk
      · exact (me_out q).symm
    have e1 : JoinEx.mc = me false := by show _ = { JoinEx.mc with mem := Me false }; rw [← m]
    rw [e1] at h ⊢
    obtain rfl := h.uniq (cwd false) (by decide) (by decide)
    exact need false
end Mvmproof.Co.SiteEx
