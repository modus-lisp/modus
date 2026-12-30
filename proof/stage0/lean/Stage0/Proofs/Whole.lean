import Stage0.Proofs.Program
import Stage0.Proofs.Start32

/-!
# From reset to the blob

The first instructions, one by one (`boot`); the far jump, which joins the 32-bit code to the 64-bit code (`far_ok`); and so
every state of every run (`launched_safe`).
-/

namespace Stage0.Proofs
open Snpfw Snpfw.Fwl

set_option autoImplicit false
set_option linter.unusedVariables false

variable {H : Hw} {Z : Mode}

/-! ## The far jump -/

theorem word_dw {m : UInt64 → UInt8} {mem : Nat → UInt8} (h : ∀ x : UInt64, x.toNat < 2 ^ 32 → m x = mem x.toNat) {a : Nat} (ha : a + 8 ≤ 2 ^ 32) :
    word m a = dw mem a + 2 ^ 32 * dw mem (a + 4) := by
  have e : ∀ i < 8, m (.ofNat (a + i)) = mem (a + i) := fun i hi => by
    have : (UInt64.ofNat (a + i)).toNat = a + i := by rw [UInt64.toNat_ofNat']; omega
    rw [h _ (by omega), this]
  rw [word_def, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide)]
  unfold dw
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero]
  omega

theorem pow_cpos {n : Nat} (h : 32 ≤ n) : 2 ^ 32 * 2 ^ (n - 32) = 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega

theorem ready_tables {m0 : Nat → UInt8} {c0 c4 : UInt32} {e : UInt64} {m : S32} (R : Ready H m0 c0 c4 e m) {mem : UInt64 → UInt8} (h : ∀ x : UInt64, x.toNat < 2 ^ 32 → mem x = m.mem x.toNat) : Tables H.cpos mem := by
  have p := pow_cpos R.c1
  refine ⟨?_, fun i hi => ?_, fun k hk => ?_⟩
  · rw [word_dw h (by decide), R.l4.1, R.l4.2, p]
  · rw [word_dw h (by omega), show 0x801000 + 8 * i + 4 = 0x801004 + 8 * i by omega, (R.l3 i hi).1, (R.l3 i hi).2, p]
  · rw [word_dw h (by omega), show 0x802000 + 8 * k + 4 = 0x802004 + 8 * k by omega, (R.l2 k hk).1, (R.l2 k hk).2]
    split
    · rfl
    · rw [p]

/-- The far jump's bytes. -/
theorem far_bytes (H : Hw) : ∃ r, H.rom.drop (0xF000 + 260) = bytes [0xEA, 0x2F, 0x29, 0xFF, 0xFF, 0x10, 0x00] ++ r := by
  obtain ⟨rest, e⟩ := start_dec H (by decide : 260 ≤ 310)
  have : Rom.start.drop 260 = [0xEA, 0x2F, 0x29, 0xFF, 0xFF, 0x10, 0x00] ++ Rom.start.drop 267 := by decide +kernel
  rw [e, ← List.map_drop, this, List.map_append, List.append_assoc]; exact ⟨_, rfl⟩

/-! ## The ROM's bytes, as the first instructions' machine finds them -/

theorem file_start (hash : List UInt8) : ∃ a t, Rom.file hash = a ++ (Rom.start ++ t) ∧ a.length = 0xF000 := by
  unfold Rom.file
  simp only [Rom.fill, program_length]
  refine ⟨List.replicate (0 - 0) 0 ++ Rom.program ++ List.replicate (0xF000 - (0 + 11312)) 0, ?_, ?_, ?_⟩
  rotate_left
  · simp only [List.append_assoc]; rfl
  · simp only [List.length_append, List.length_replicate, program_length]

theorem file_reset {hash : List UInt8} (h : hash.length = 32) : ∃ a, Rom.file hash = a ++ (Rom.reset ++ List.replicate 13 0) ∧ a.length = 0xFFF0 := by
  have m : Rom.metadata.length = 52 := by decide +kernel
  have g : Rom.tag.length = 18 := by decide +kernel
  have q : Rom.qemuTable.length = 62 := by decide +kernel
  have r : Rom.reset.length = 3 := by decide +kernel
  unfold Rom.file
  simp only [Rom.fill, program_length, start_length, m, h, g, q, r]
  refine ⟨List.replicate (0 - 0) 0 ++ Rom.program ++ (List.replicate (0xF000 - (0 + 11312)) 0 ++ Rom.start) ++ (List.replicate (0xFE00 - (0xF000 + 310)) 0 ++ Rom.metadata) ++
    (List.replicate (0xFF00 - (0xFE00 + 52)) 0 ++ hash) ++ (List.replicate (0xFF20 - (0xFF00 + 32)) 0 ++ Rom.tag) ++ (List.replicate (0xFFA2 - (0xFF20 + 18)) 0 ++ Rom.qemuTable) ++
    List.replicate (0xFFF0 - (0xFFA2 + 62)) 0, ?_, ?_⟩
  · simp only [List.append_assoc]
  · simp only [List.length_append, List.length_replicate, program_length, start_length, m, h, g, q]

theorem romAt_start {k : Nat} (hk : k < 310) : Start.romAt (0xFFFFF000 + k) = Rom.start[k]? := by
  obtain ⟨a, t, e, ha⟩ := file_start (List.replicate 32 0)
  unfold Start.romAt Start.rom
  rw [ite_eq_left (by unfold Rom.base; omega), e, List.getElem?_append_right (by rw [ha]; unfold Rom.base; omega), ha,
    show 0xFFFFF000 + k - Rom.base - 0xF000 = k by unfold Rom.base; omega, List.getElem?_append_left (by rw [start_length]; exact hk)]

theorem romFrom_start {k : Nat} (hk : k + 8 ≤ 310) : Start.romFrom (0xFFFFF000 + k) = (Rom.start.drop k).take 8 := by
  obtain ⟨a, t, e, ha⟩ := file_start (List.replicate 32 0)
  unfold Start.romFrom Start.rom
  rw [ite_eq_left (by unfold Rom.base; omega), e, show 0xFFFFF000 + k - Rom.base = 0xF000 + k by unfold Rom.base; omega, List.drop_append,
    List.drop_eq_nil_of_le (by omega), List.nil_append, ha, Nat.add_sub_cancel_left, List.drop_append_of_le_length (by rw [start_length]; omega),
    List.take_append_of_le_length (by rw [List.length_drop, start_length]; omega)]

theorem romFrom_reset : Start.romFrom (0xFFFF0000 + 0xFFF0) = [0xE9, 0x0D, 0xF0, 0, 0, 0, 0, 0] := by
  obtain ⟨a, e, ha⟩ := file_reset (hash := List.replicate 32 0) List.length_replicate
  unfold Start.romFrom Start.rom
  rw [ite_eq_left (by decide), e, show 0xFFFF0000 + 0xFFF0 - Rom.base = 0xFFF0 by decide, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, ha, Nat.sub_self]
  decide +kernel

theorem fetch {a : Nat} (k : Nat) {l : List UInt8} (h : a = 0xFFFFF000 + k) (hk : k + 8 ≤ 310) (hl : (Rom.start.drop k).take 8 = l) : Start.romFrom a = l := by
  rw [h, romFrom_start hk, hl]

theorem rom16_start {k v : Nat} (hk : k + 1 < 310) (h : (do return Start.le16 (← Rom.start[k]?) (← Rom.start[k + 1]?)) = some v) : Start.rom16 (0xFFFFF000 + k) = some v := by
  unfold Start.rom16
  rw [romAt_start (by omega), Nat.add_assoc, romAt_start (by omega)]; exact h

theorem rom32_start {k v : Nat} (hk : k + 3 < 310) (h : (do return Start.le32 (← Rom.start[k]?) (← Rom.start[k + 1]?) (← Rom.start[k + 2]?) (← Rom.start[k + 3]?)) = some v) :
    Start.rom32 (0xFFFFF000 + k) = some v := by
  unfold Start.rom32
  rw [romAt_start (by omega), Nat.add_assoc, romAt_start (by omega), Nat.add_assoc, romAt_start (by omega), Nat.add_assoc, romAt_start (by omega)]; exact h

/-- The GDT's three segments: 32-bit code, 64-bit code, data. -/
theorem descs : Start.desc ⟨Rom.gdt, 31⟩ 8 = some (⟨8, 0, 0xFFFFFFFF, 0x9B, true⟩, false) ∧ Start.desc ⟨Rom.gdt, 31⟩ 0x10 = some (⟨0x10, 0, 0xFFFFFFFF, 0x9B, false⟩, true) ∧
    Start.desc ⟨Rom.gdt, 31⟩ 0x18 = some (⟨0x18, 0, 0xFFFFFFFF, 0x93, true⟩, false) := by
  have a1 : Start.rom32 (Rom.gdt + 8) = some 0xFFFF := rom32_start (k := 0x118) (by decide) (by decide +kernel)
  have a2 : Start.rom32 (Rom.gdt + 8 + 4) = some 0x00CF9B00 := rom32_start (k := 0x11C) (by decide) (by decide +kernel)
  have b1 : Start.rom32 (Rom.gdt + 0x10) = some 0xFFFF := rom32_start (k := 0x120) (by decide) (by decide +kernel)
  have b2 : Start.rom32 (Rom.gdt + 0x10 + 4) = some 0x00AF9B00 := rom32_start (k := 0x124) (by decide) (by decide +kernel)
  have c1 : Start.rom32 (Rom.gdt + 0x18) = some 0xFFFF := rom32_start (k := 0x128) (by decide) (by decide +kernel)
  have c2 : Start.rom32 (Rom.gdt + 0x18 + 4) = some 0x00CF9300 := rom32_start (k := 0x12C) (by decide) (by decide +kernel)
  refine ⟨?_, ?_, ?_⟩ <;> unfold Start.desc <;> rw [ite_eq_right (by decide)]
  · simp only [a1, a2]; decide +kernel
  · simp only [b1, b2]; decide +kernel
  · simp only [c1, c2]; decide +kernel

/-- The hash in the ROM's file. -/
theorem file_hash {hash : List UInt8} (h : hash.length = 32) {k : Nat} (hk : k < 32) : (Rom.file hash).getD (0xFF00 + k) 0 = hash[k]'(by omega) := by
  have m : Rom.metadata.length = 52 := by decide +kernel
  have e : ∃ a t, Rom.file hash = a ++ (hash ++ t) ∧ a.length = 0xFF00 := by
    unfold Rom.file
    simp only [Rom.fill, program_length, start_length, m, h]
    refine ⟨List.replicate (0 - 0) 0 ++ Rom.program ++ (List.replicate (0xF000 - (0 + 11312)) 0 ++ Rom.start) ++ (List.replicate (0xFE00 - (0xF000 + 310)) 0 ++ Rom.metadata) ++
      List.replicate (0xFF00 - (0xFE00 + 52)) 0, ?_, ?_, ?_⟩
    rotate_left
    · simp only [List.append_assoc]; rfl
    · simp only [List.length_append, List.length_replicate, program_length, start_length, m]
  obtain ⟨a, t, e, ha⟩ := e
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
  rfl

/-- The mode in 64-bit code, after a start with CR0 `c0`, CR4 `c4` and EFER `e`. -/
def modeOf (c0 c4 : UInt32) (e : UInt64) : Mode := ⟨(⟨0x10, 0, 0xFFFFFFFF, 0x9B, false⟩, true), ⟨Rom.gdt, 31⟩, c0 ||| 0x80000000, c4 ||| 0x20, e ||| 0x500, 2⟩

/-- The state at the 64-bit code's first instruction, and any run from it. -/
theorem enter_safe (hash : H.hash.length = 32) (pages : ∀ p, H.rmp p = true ↔ launched p) {m0 : Nat → UInt8} (rom : ∀ i < 0x10000, m0 (Rom.base + i) = (Rom.file H.hash).getD i 0)
    {s : Start.S} (f : Flat s) {c0 c4 : UInt32} {e : UInt64} {m : S32} (R : Ready H m0 c0 c4 e m) (hm : s.m32 m.cr3 m.cr4 m.efer = m) {d : Start.Seg}
    (hd : d = ⟨0x10, 0, 0xFFFFFFFF, 0x9B, false⟩) {c : C} (E : Enter H s m.cr3 m.cr4 m.efer d Rom.entry c) : ∀ n, Safe H (modeOf c0 c4 e) n (.high c) := by
  have hmem : ∀ x : UInt64, x.toNat < 2 ^ 32 → c.st.mem x = m.mem x.toNat := fun x hx => by rw [E.mem x hx, ← hm]; rfl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := E.host
  have T := ready_tables R hmem
  have hrom : ∀ i < 0x10000, c.st.mem (.ofNat (Rom.base + i)) = (Rom.file H.hash).getD i 0 := fun i hi => by
    have : (UInt64.ofNat (Rom.base + i)).toNat = Rom.base + i := by rw [UInt64.toNat_ofNat']; unfold Rom.base; omega
    rw [hmem _ (by rw [this]; unfold Rom.base; omega), this, R.rom _ (by unfold Rom.base; omega)]; exact rom i hi
  have mode : c.mode = modeOf c0 c4 e := by
    rw [E.mode, hd, f.gdtr, f.rflags, show s.cr0 = m.cr0 by rw [← hm]; rfl, R.cr0.2, R.cr4.2, R.efer, UInt64.or_assoc]; rfl
  have inv : Inv H (modeOf c0 c4 e) c := by
    refine ⟨mode, E.cr3.trans R.cr3, by rw [E.idtr]; exact f.idt, T, hrom, fun p hp => by rw [E.rmp]; exact (pages p).mpr hp, fun x hx => ?_, fun p hp => .inl ((pages p).mp (by rw [← E.rmp]; exact hp)), fun a ha => by rw [h6] at ha; cases ha⟩
    have := E.mapped x hx
    rw [E.cr3, R.cr3, walk_ok R.c1 T hx] at this
    have := (Prod.mk.inj (Option.some.inj this)).2
    unfold In
    cases hs : c.st.shared x
    · rw [hs] at this
      have : ¬ (0x600000 ≤ x.toNat ∧ x.toNat < 0x800000) := fun h => by rw [decide_eq_true h] at this; cases this
      constructor
      · intro h; cases h
      · intro h; exact absurd ⟨h.1, by omega⟩ this
    · rw [hs] at this
      have : 0x600000 ≤ x.toNat ∧ x.toNat < 0x800000 := by simpa using this
      constructor
      · intro _; omega
      · intro _; rfl
  let s0 : St := { c.st with shared := fun x => decide (0x600000 ≤ x.toNat ∧ x.toNat < 0x800000) }
  have b : ∀ h m, Begin (reS s0 h m) := fun h m => by
    refine ⟨fun x => ?_, fun p => ?_, h6, h5⟩
    · show decide _ = true ↔ _
      rw [decide_eq_true_eq]; unfold In; omega
    · show c.st.rmp p = true ↔ _
      rw [E.rmp]; exact pages p
  let x : X := ⟨(Program.code Linked.rom).length, fun r => c.reg r.num, c.zf, c.cf, fun a => rd c.st.mem a, s0⟩
  have rel : Rel x c := by
    refine ⟨?_, fun _ => rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, fun a ha => ?_, fun p h => h⟩
    · rw [E.rip]
      show Rom.entry = bpos code Rom.base (Program.code Linked.rom).length
      decide +kernel
    · show _ = decide _
      rw [Bool.eq_iff_iff, inv.shared a ha, decide_eq_true_eq]; unfold In; omega
  have told : Told H s0 := by
    refine ⟨?_, ?_, (b s0.host s0.hostMem).rmp⟩
    · show bytesAt c.st.mem 0xFFFFFF00 32 = _
      refine List.ext_getElem (by simp [bytesAt, hash]) fun k g1 g2 => ?_
      have hk : k < 32 := by rw [hash] at g2; exact g2
      simp only [bytesAt, List.getElem_map, List.getElem_range]
      rw [show 0xFFFFFF00 + k = Rom.base + (0xFF00 + k) by unfold Rom.base; omega, hrom _ (by omega)]
      exact file_hash hash hk
    · show word c.st.mem 0x806010 = _
      rw [word_dw hmem (by decide), R.cbit.1, R.cbit.2, pow_cpos R.c1, Nat.zero_add]
  have all : All (Leaves s0) x := fun h m _ => by
    refine (entry_outcome rets_ok (re x h m) (b h m) rfl).mono fun z l => ?_
    obtain ⟨a, b, l⟩ := l
    refine ⟨a, b, l.imp id ?_⟩
    rintro ⟨g1, g2, g3, g4, size, hh⟩
    exact ⟨g1, g2, g3, g4, size, hh.fits, hh.hash, hh.digest, hh.pages, hh.words, hh.asked⟩
  exact fun n => program_safe R.c1 R.c2 told n x c inv rel all

theorem lme_on (e : UInt64) : (e ||| 0x100) &&& 0x100 ≠ 0 := by
  have : (e ||| 0x100) &&& 0x100 = 0x100 := by
    apply UInt64.eq_of_toBitVec_eq; ext i; simp
    exact fun h => .inr h
  rw [this]; decide

theorem far_ok (hash : H.hash.length = 32) (pages : ∀ p, H.rmp p = true ↔ launched p) {m0 : Nat → UInt8} (rom : ∀ i < 0x10000, m0 (Rom.base + i) = (Rom.file H.hash).getD i 0)
    {c0 c4 : UInt32} {e : UInt64} : ∀ n m, Ready H m0 c0 c4 e m → Low H (modeOf c0 c4 e) n m := by
  intro n m R s f hm
  obtain ⟨he, hin, hip⟩ := low_in f hm R.eip (by decide) (by decide)
  obtain ⟨r, hb⟩ := far_bytes H
  have hd := descs.2.1
  have hb : H.rom.drop (s.eip - Rom.base) = bytes [0xEA, 0x2F, 0x29, 0xFF, 0xFF, 0x10, 0x00] ++ r := by rw [he, Nat.add_sub_cancel_left]; exact hb
  have hn : decode32 s.eip (H.rom.drop (s.eip - Rom.base)) = none := by rw [hb]; rfl
  have r0 : s.cr0 = m.cr0 := by rw [← hm]; rfl
  let c : C := ⟨Rom.entry, fun q => (s.reg q).toUInt64, false, false, 0, m.cr3, s.idtr, ⟨(⟨0x10, 0, 0xFFFFFFFF, 0x9B, false⟩, true), s.gdtr, s.cr0, m.cr4, m.efer ||| 0x400, s.eflags &&& ~~~arithFlags⟩,
    { host := H.host, nexit := 0, rmp := H.rmp, trace := [], mem := fun x => s.mem x.toNat, shared := fun x => decide (0x600000 ≤ x.toNat ∧ x.toNat < 0x800000), hostMem := H.hostMem }⟩
  have E : Enter H s m.cr3 m.cr4 m.efer ⟨0x10, 0, 0xFFFFFFFF, 0x9B, false⟩ Rom.entry c := by
    refine ⟨rfl, fun q _ => ?_, rfl, rfl, rfl, fun _ _ => rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun x hx => ?_⟩
    · show low32 (s.reg q).toUInt64 = _
      apply UInt64.toNat_inj.mp
      unfold low32
      rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, UInt32.toNat_toUInt64]
      exact Nat.mod_eq_of_lt (s.reg q).toNat_lt
    · show walk H.cpos _ m.cr3 _ = _
      rw [R.cr3]
      exact walk_ok R.c1 (ready_tables R fun x _ => by show s.mem x.toNat = _; rw [← hm]; rfl) hx
  cases n with
  | zero => trivial
  | succ n =>
  refine Safe.step ⟨.inl ?_, fun i len _ hd => by rw [hn] at hd; cases hd⟩ (noGate_low f.idt) ⟨_, .far hin ⟨0x2F, 0x29, 0xFF, 0xFF, 0x10, 0x00, r, hb, by rw [f.gdtr]; exact hd, rfl, rfl, E⟩
    (by rw [r0]; exact R.cr0.1) R.cr4.1 (by rw [R.efer]; exact lme_on e)⟩ fun w hk => ?_
  · show Rom.base ≤ ip s ∧ ip s < 2 ^ 32
    rw [hip]; decide
  · cases hk with
    | start h => exact absurd hin h
    | code32 _ h => rw [hn] at h; cases h
    | hlt32 _ h => rw [hn] at h; cases h
    | far _ h =>
      obtain ⟨b0, b1, b2, b3, s0, s1, r', h, hd', _, _, E'⟩ := h
      rw [hb] at h
      simp only [bytes, List.map_cons, List.cons_append, List.cons.injEq, Piece.byte.injEq] at h
      obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := h
      rw [f.gdtr] at hd'
      exact enter_safe hash pages rom f R hm (Prod.mk.inj (Option.some.inj (hd'.symm.trans hd))).1 E' n

/-! ## The first instructions -/

theorem first (own : ∀ p, H.rmp p = true ↔ launched p) {n : Nat} {s s' : Start.S} {cr3 cr4 : UInt32} {efer : UInt64} (l : List UInt8) (i : Start.I) (k : Nat) {b q e : Nat}
    (hb : s.cs.base = b) (hq : s.eip = q)
    (hlo : Rom.base ≤ b + q ∧ b + q < 2 ^ 32 ∧ (b + q < Rom.code32 ∨ Rom.gdt ≤ b + q)) (hi : s.idtr = ⟨0, 0xFFFF⟩) (h1 : s.eip ≤ s.cs.limit) (h2 : Start.romFrom (b + q) = l) (h3 : Start.decode s.cs.big l = some (i, k))
    (he : q + k = e) (h4 : Start.exec (H.o s) e i s = some s') (h : Safe H Z n (.low s' cr3 cr4 efer)) : Safe H Z n (.low s cr3 cr4 efer) := by
  have hi0 : ip s = b + q := by unfold ip; rw [hb, hq]
  rw [← hi0] at hlo
  have hn : ¬ In32 s := fun h => by have := h.1; have := h.2.1; omega
  have hs : Start.step H.o s = some s' := by
    unfold Start.step
    rw [ite_eq_left h1, hb, hq, h2, h3]
    show Start.exec (H.o s) (q + k) i s = _
    rw [he]; exact h4
  have hi32 : InRom (.low s cr3 cr4 efer) := ⟨hlo.1, hlo.2.1⟩
  refine (Safe.step ⟨.inl hi32, fun i len h => absurd h hn⟩ ?_ ⟨_, .start hn hs⟩ fun w hk => ?_).pred
  · rintro ⟨v, hv, q, hq, _, hr⟩
    rw [hi] at hr
    have hr := (own _).mp hr
    unfold launched at hr
    rw [page_toNat, UInt64.toNat_ofNat'] at hr
    have : q * v < 0x1000 := by rcases hq with rfl | rfl | rfl <;> omega
    simp only [Nat.zero_add] at hr
    omega
  · cases hk with
    | start _ h' => rw [hs] at h'; cases h'; exact h
    | code32 h => exact absurd h hn
    | hlt32 h => exact absurd h hn
    | far h => exact absurd h hn

/-- The first instructions' arithmetic changes only the arithmetic flags too. -/
theorem arith_flags (e o : UInt32) (z : Bool) (h : e &&& ~~~arithFlags = 2) : Start.arith e o z &&& ~~~arithFlags = 2 := by
  unfold Start.arith
  have g : ∀ a b m : UInt32, (a ||| b) &&& m = (a &&& m) ||| (b &&& m) := fun a b m => by
    apply UInt32.eq_of_toBitVec_eq; ext i; simp [Bool.and_or_distrib_right]
  have k : (if z = true then (0x40 : UInt32) else 0) &&& ~~~arithFlags = 0 := by cases z <;> decide
  rw [g, g, k, UInt32.and_assoc, UInt32.and_assoc, show (~~~0x8D5 &&& ~~~arithFlags : UInt32) = ~~~arithFlags by decide, h,
    show ((0x895 : UInt32) &&& ~~~arithFlags) = 0 by decide, UInt32.and_zero]; decide

theorem exec_reset (o : UInt32) (s : Start.S) (h1 : s.cs.big = false) (h2 : s.cs.limit = 0xFFFF) :
    Start.exec o 0xFFF3 (.jmp 0xF00D) s = some { s with eip := 0xF000 } := by
  have e : (((0xFFF3 : Nat) : Int) + 0xF00D).toNat % 65536 = 0xF000 := by decide
  unfold Start.exec
  simp only [h1, h2, Bool.false_eq_true, ite_false, e]
  exact ite_eq_left (by decide)

theorem exec_lidt (o : UInt32) (e : Nat) (s : Start.S) (h : (s.seg 3).flat) : Start.exec o e (.lidt 0xFFFFF110) s = some { s with eip := e, idtr := ⟨0, 0⟩ } := by
  have g3 : Start.rom16 0xFFFFF110 = some 0 := by
    rw [show (0xFFFFF110 : Nat) = 0xFFFFF000 + 0x110 by decide]; exact rom16_start (k := 0x110) (by decide) (by decide +kernel)
  have g4 : Start.rom32 (0xFFFFF110 + 2) = some 0 := by
    rw [show (0xFFFFF110 + 2 : Nat) = 0xFFFFF000 + 0x112 by decide]; exact rom32_start (k := 0x112) (by decide) (by decide +kernel)
  refine (ite_eq_left h).trans ?_
  rw [g3, g4]; rfl

theorem dec_lidt : Start.decode true [0x0F, 0x01, 0x1D, 0x10, 0xF1, 0xFF, 0xFF, 0xB9] = some (.lidt 0xFFFFF110, 7) := by decide +kernel

set_option maxRecDepth 65536 in
/-- From protected mode on: the data segment and the empty interrupt table, and then the 32-bit code. -/
theorem boot32 (pages : ∀ p, H.rmp p = true ↔ launched p) {mem : Nat → UInt8} (c1 cr4 : UInt32) (efer : UInt64) (h : ∀ n m, Ready H mem c1 cr4 efer m → Low H Z n m) (n : Nat) (r2 : Nat → UInt32) (ef cr3 : UInt32)
    (hef : ef &&& ~~~arithFlags = 2)
    (seg : Nat → Start.Seg) (h0 : r2 0 = c1) (pe : c1 &&& 1 = 1 ∧ (c1 = 0x11 ∨ c1 = 0x60000011) ∧ ((c1 &&& 0xFFFF0000) ||| 0x18).toNat % 65536 = 0x18) (la57 : cr4 &&& 0x1000 = 0)
    (cpuid : ∀ i, i < (read32 mem 0x810000).toNat → i < 64 → leafOf mem i = 0x8000001F → (ebxOf mem i &&& 63).toNat = H.cpos) :
    Safe H Z n (.low ⟨0xFFFFF019, r2, ef, c1, ⟨8, 0, 0xFFFFFFFF, 0x9B, true⟩, seg, ⟨Rom.gdt, 31⟩, ⟨0, 0xFFFF⟩, mem⟩ cr3 cr4 efer) := by
  have own : ∀ p, launched p → H.rmp p = true := fun p h => (pages p).mpr h
  have dg : Start.dataSeg ⟨Rom.gdt, 31⟩ 0x18 = some ⟨0x18, 0, 0xFFFFFFFF, 0x93, true⟩ := by unfold Start.dataSeg; rw [descs.2.2]; rfl
  let r3 := upd32 r2 0 ((r2 0 &&& 0xFFFF0000) ||| 0x18)
  let seg' := Start.updSeg seg 3 ⟨0x18, 0, 0xFFFFFFFF, 0x93, true⟩
  have flat : (seg' 3).flat := by simp only [seg', Start.updSeg, ite_true]; exact ⟨rfl, rfl, rfl⟩
  -- the data segment, and the empty interrupt table
  refine first pages (s' := ⟨0xFFFFF01D, r3, ef, c1, ⟨8, 0, 0xFFFFFFFF, 0x9B, true⟩, seg, ⟨Rom.gdt, 31⟩, ⟨0, 0xFFFF⟩, mem⟩)
    [0x66, 0xB8, 0x18, 0x00, 0x8E, 0xD8, 0x0F, 0x01] (.movAx 0x18) 4 (b := 0) (q := 0xFFFFF019) rfl rfl (by decide) rfl (by dsimp only; decide) (fetch 25 (by decide) (by decide) (by decide +kernel)) rfl (e := 0xFFFFF01D) (by decide) rfl ?_
  refine first pages (s' := ⟨0xFFFFF01F, r3, ef, c1, ⟨8, 0, 0xFFFFFFFF, 0x9B, true⟩, seg', ⟨Rom.gdt, 31⟩, ⟨0, 0xFFFF⟩, mem⟩)
    [0x8E, 0xD8, 0x0F, 0x01, 0x1D, 0x10, 0xF1, 0xFF] (.movSeg 3) 2 (b := 0) (q := 0xFFFFF01D) rfl rfl (by decide) rfl (by dsimp only; decide) (fetch 29 (by decide) (by decide) (by decide +kernel)) rfl (e := 0xFFFFF01F) (by decide)
    ((ite_eq_left ⟨pe.1, by decide⟩).trans (by
      show Option.map _ (Start.dataSeg ⟨Rom.gdt, 31⟩ (((r2 0 &&& 0xFFFF0000) ||| 0x18).toNat % 65536)) = _
      rw [h0, pe.2.2, dg]; rfl)) ?_
  refine first pages (s' := ⟨0xFFFFF026, r3, ef, c1, ⟨8, 0, 0xFFFFFFFF, 0x9B, true⟩, seg', ⟨Rom.gdt, 31⟩, ⟨0, 0⟩, mem⟩)
    [0x0F, 0x01, 0x1D, 0x10, 0xF1, 0xFF, 0xFF, 0xB9] (.lidt 0xFFFFF110) 7 (b := 0) (q := 0xFFFFF01F) rfl rfl (by decide) rfl (by dsimp only; decide) (fetch 31 (by decide) (by decide) (by decide +kernel)) dec_lidt (e := 0xFFFFF026) (by decide)
    (exec_lidt _ _ _ flat) ?_
  -- and the 32-bit code
  exact start32 own h n r3 _ _ cr3 cpuid pe.2.1 la57 _ ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, hef⟩ (congrArg (fun q => (⟨q, r3, ef &&& 0x40 != 0, ef &&& 1 != 0, mem, c1, cr3, cr4, efer⟩ : S32)) (show 0xFFFFF026 = K 38 by decide))


set_option maxRecDepth 65536 in
/-- **Every state of a run from the launch is as claimed**, after any number of steps. -/
theorem launched_safe {s : Start.S} {cr4 : UInt32} (L : Launch H s cr4) (cr3 : UInt32) (efer : UInt64) (n : Nat) : Safe H (modeAt s.cr0 cr4 efer) n (.low s cr3 cr4 efer) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, la57, hash, rom, pages, cpuid⟩ := L
  obtain ⟨eip, reg, eflags, cr0, cs, seg, gdtr, idtr, mem⟩ := s
  simp only at h1 h2 h3 h4 h5 h6 rom cpuid
  subst h1 h2 h4 h5 h6
  have pe : (cr0 ||| 1) &&& 1 = 1 ∧ ((cr0 ||| 1) = 0x11 ∨ (cr0 ||| 1) = 0x60000011) ∧ (((cr0 ||| 1) &&& 0xFFFF0000) ||| 0x18).toNat % 65536 = 0x18 := by
    rcases h3 with rfl | rfl <;> decide
  clear h3
  have cg : Start.codeSeg ⟨Rom.gdt, 31⟩ 8 = some ⟨8, 0, 0xFFFFFFFF, 0x9B, true⟩ := by unfold Start.codeSeg; rw [descs.1]; rfl
  have g1 : Start.rom16 (0xFFFF0000 + 0xF130) = some 31 := rom16_start (k := 0x130) (by decide) (by decide +kernel)
  have g2 : Start.rom32 (0xFFFF0000 + 0xF130 + 2) = some Rom.gdt := rom32_start (k := 0x132) (by decide) (by decide +kernel)
  let r1 := upd32 reg 0 cr0
  let r2 := upd32 r1 0 (cr0 ||| 1)
  -- the reset vector
  refine first pages (s' := ⟨0xF000, reg, 2, cr0, ⟨0xF000, 0xFFFF0000, 0xFFFF, 0x9B, false⟩, seg, ⟨0, 0xFFFF⟩, ⟨0, 0xFFFF⟩, mem⟩)
    [0xE9, 0x0D, 0xF0, 0, 0, 0, 0, 0] (.jmp 0xF00D) 3 (b := 0xFFFF0000) (q := 0xFFF0) rfl rfl (by decide) rfl (by dsimp only; decide) romFrom_reset rfl (e := 0xFFF3) (by decide) (exec_reset _ _ rfl rfl) ?_
  -- to protected mode
  refine first pages (s' := ⟨0xF007, reg, 2, cr0, ⟨0xF000, 0xFFFF0000, 0xFFFF, 0x9B, false⟩, seg, ⟨Rom.gdt, 31⟩, ⟨0, 0xFFFF⟩, mem⟩)
    [0x2E, 0x66, 0x0F, 0x01, 0x16, 0x30, 0xF1, 0x0F] (.lgdtCs 0xF130) 7 (b := 0xFFFF0000) (q := 0xF000) rfl rfl (by decide) rfl (by dsimp only; decide) (fetch 0 (by decide) (by decide) (by decide +kernel)) rfl (e := 0xF007) (by decide)
    (by simp only [Start.exec, g1, g2]; rfl) ?_
  refine first pages (s' := ⟨0xF00A, r1, 2, cr0, ⟨0xF000, 0xFFFF0000, 0xFFFF, 0x9B, false⟩, seg, ⟨Rom.gdt, 31⟩, ⟨0, 0xFFFF⟩, mem⟩)
    [0x0F, 0x20, 0xC0, 0x66, 0x83, 0xC8, 0x01, 0x0F] .getCr0 3 (b := 0xFFFF0000) (q := 0xF007) rfl rfl (by decide) rfl (by dsimp only; decide) (fetch 7 (by decide) (by decide) (by decide +kernel)) rfl (e := 0xF00A) (by decide) rfl ?_
  generalize hs : (⟨0xF00A, r1, 2, cr0, ⟨0xF000, 0xFFFF0000, 0xFFFF, 0x9B, false⟩, seg, ⟨Rom.gdt, 31⟩, ⟨0, 0xFFFF⟩, mem⟩ : Start.S) = s
  let ef := Start.arith 2 (H.o s) (cr0 ||| 1 == 0)
  subst hs
  refine first pages (s' := ⟨0xF00E, r2, ef, cr0, ⟨0xF000, 0xFFFF0000, 0xFFFF, 0x9B, false⟩, seg, ⟨Rom.gdt, 31⟩, ⟨0, 0xFFFF⟩, mem⟩)
    [0x66, 0x83, 0xC8, 0x01, 0x0F, 0x22, 0xC0, 0x66] (.orEax 1) 4 (b := 0xFFFF0000) (q := 0xF00A) rfl rfl (by decide) rfl (by dsimp only; decide) (fetch 10 (by decide) (by decide) (by decide +kernel)) rfl (e := 0xF00E) (by decide) rfl ?_
  refine first pages (s' := ⟨0xF011, r2, ef, cr0 ||| 1, ⟨0xF000, 0xFFFF0000, 0xFFFF, 0x9B, false⟩, seg, ⟨Rom.gdt, 31⟩, ⟨0, 0xFFFF⟩, mem⟩)
    [0x0F, 0x22, 0xC0, 0x66, 0xEA, 0x19, 0xF0, 0xFF] .setCr0 3 (b := 0xFFFF0000) (q := 0xF00E) rfl rfl (by decide) rfl (by dsimp only; decide) (fetch 14 (by decide) (by decide) (by decide +kernel)) rfl (e := 0xF011) (by decide) (ite_eq_left rfl) ?_
  refine first pages (s' := ⟨0xFFFFF019, r2, ef, cr0 ||| 1, ⟨8, 0, 0xFFFFFFFF, 0x9B, true⟩, seg, ⟨Rom.gdt, 31⟩, ⟨0, 0xFFFF⟩, mem⟩)
    [0x66, 0xEA, 0x19, 0xF0, 0xFF, 0xFF, 0x08, 0x00] (.ljmp 8 0xFFFFF019) 8 (b := 0xFFFF0000) (q := 0xF011) rfl rfl (by decide) rfl (by dsimp only; decide) (fetch 17 (by decide) (by decide) (by decide +kernel)) rfl (e := 0xF019) (by decide)
    ((ite_eq_left pe.1).trans (by rw [cg]; rfl)) ?_
  have mode : modeAt cr0 cr4 efer = modeOf (cr0 ||| 1) cr4 efer := by
    unfold modeAt modeOf; rw [UInt32.or_assoc, show (1 : UInt32) ||| 0x80000000 = 0x80000001 by decide]
  show Safe H (modeAt cr0 cr4 efer) n _
  rw [mode]
  exact boot32 pages (cr0 ||| 1) cr4 efer (far_ok hash pages rom) n r2 ef cr3 (arith_flags _ _ _ rfl) seg rfl pe la57 cpuid

end Stage0.Proofs
