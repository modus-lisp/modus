import Mvmproof.Proofs.CollAllEx

/-!
# A collection, used: the end of it

`Ex3.whole`: the example of `CollAllEx.lean` from the first root to the return.
-/
namespace Mvmproof.Gcp.Ex3
open Mvmproof Mvmproof.Gcp
attribute [local instance] Ex.gca Ex.hosted
open Mvmproof.Gcp.Ex (sp)

/-- Where the words are that are written. -/
def aw : List Nat := [0x10000040, 0x10000048, 0x10000D38, 0x10000060, 0x10000070, 0x10000078, 0x10000FC8, 0x10000EE0, 0x10005010, 0x10005628, 0x7B4655C00088, 0x7B4655C1BC08, 0x7B4655C1B830, 0x7B4655C1B838,
  0x7B4655C1B870, 0x7B4655C1B878, 0x7B4655C1B8B0, 0x7B4655C1B8B8, 0x7B4655C1B8F0, 0x7B4655C1B8F8, 0x7B4655C1B930, 0x7B4655C1B938, 0x7B4655C1B970, 0x7B4655C1B978, 0x7B4655C1B9B0,
  0x7B4655C1B9B8, 0x7B4655C1B9F0, 0x7B4655C1B9F8, 0x7B4655C1BA30, 0x7B4655C1BA38, 0x7B4655C1BA70, 0x7B4655C1BA78, 0x7B4655C1BAB0, 0x7B4655C1BAB8, 0x7B4655C1BAF0, 0x7B4655C1BAF8,
  0x7B4655C1BB30, 0x7B4655C1BB38, 0x7B4655C1BB70, 0x7B4655C1BB78, 0x7B4655C1BBB0, 0x7B4655C1BBB8, 0x7B4655C1BBF0, 0x7B4655C1BBF8]
/-- And those that are read. -/
def ar : List Nat := [0x10000F08, 0x10000050, 0x10000E00, 0x10000E18, 0x10000F98, 0x10000C88, 0x7FFC736FC028, 0x7FFC736FC038, 0x7B4655C00080, 0x7B4655C00058, 0x10000DA8, 0x7B4655C000C8]

theorem tb_ : C.tb = 0x7B4655C00000 := by decide +kernel
theorem cb_ : C.cb = 0x7B4655C10000 := by unfold Rcx.cb; rw [tb_]; decide +kernel
theorem da_ : C.r 0x10000DA8 = 0x7B4655BED000 := by decide +kernel
theorem wd12 : ∀ i, i < 32 → ((0x7B4655C10000 : UInt64) + UInt64.ofNat (47152 + 64 * (i / 2) + 8 * (i % 2))).toNat = aw.getD (i + 12) 0 := by decide +kernel
theorem wdE (i : Nat) (hi : i < 44) : (C.wd i).toNat = aw.getD i 0 :=
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl
  | 10, _ => by show (C.tb + 136).toNat = _; rw [tb_]; rfl
  | 11, _ => by show (C.cb + 48136).toNat = _; rw [cb_]; rfl
  | i + 12, h => by show (C.cb + UInt64.ofNat (47152 + 64 * (i / 2) + 8 * (i % 2))).toNat = _; rw [cb_]; exact wd12 i (by omega)
theorem rdE : C.rds.map UInt64.toNat = ar := by unfold Rcx.rds; rw [tb_, da_]; rfl

theorem awk : ∀ i, i < 44 → (∃ p ∈ kl, p.1 ≤ aw.getD i 0 ∧ aw.getD i 0 + 8 ≤ p.1 + p.2) ∧ aw.getD i 0 < 2 ^ 63 := by decide +kernel
theorem ark : ∀ a ∈ ar, (∃ p ∈ kl, p.1 ≤ a ∧ a + 8 ≤ p.1 + p.2) ∧ a < 2 ^ 63 := by decide +kernel
theorem awr : ∀ i, i < 44 → ∀ a ∈ 0x10000FF8 :: 16 :: ar, aw.getD i 0 + 8 ≤ a ∨ a + 8 ≤ aw.getD i 0 := by decide +kernel
theorem aww : ∀ i, i < 44 → ∀ j, j < i → aw.getD i 0 + 8 ≤ aw.getD j 0 ∨ aw.getD j 0 + 8 ≤ aw.getD i 0 := by decide +kernel

theorem fin_ : C.Fin where
  k a h := by
    have := ark a.toNat (rdE ▸ List.mem_map_of_mem h)
    exact ⟨kw this.1, by omega⟩
  kw i hi := by
    have hi : i < 44 := hi
    have := awk i hi; rw [← wdE i hi] at this
    exact ⟨kw this.1, by omega⟩
  ap i hi a h := by
    have hi : i < 44 := hi
    unfold Ap; rw [wdE i hi]
    refine awr i hi _ ?_
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (rdE ▸ List.mem_map_of_mem h))
  dj i hi j hj := by have hi : i < 44 := hi; unfold Ap; rw [wdE i hi, wdE j (by omega)]; exact aww i hi j hj
  reg := by decide +kernel
  d88 := ⟨.inl (.inr (.inl (by decide))), by decide +kernel⟩
  big := by decide
  n := by decide +kernel
  te := by decide
  al := by decide +kernel
  cv := by decide
  c88 := by decide +kernel
  tm := by decide +kernel
  arm := by decide +kernel
  tb _ := by rw [tb_, da_]; rfl
  fc := by decide +kernel
  lb _ := .inl (by decide +kernel)
  thr := by rw [da_]; decide +kernel
  fr i hi := .inl (.inl ⟨i, rfl, (by decide +kernel : ∀ i, i < 13 → bp.toNat + 8 * i < (C0.r (C0.r (bp + 18446744073709551568) + 120)).toNat) i hi⟩)
/-- What is there fits. -/
theorem fits_ : ¬ C.Over := fun ⟨_, _, h, l⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (wf0.live h) (by decide +kernel)) l)

/-! ## What comes out -/

theorem root (c : Nat) (h : c ∈ [0x7FFC736FC050, 0x10000080, 0x10000098, 0x7B4655E00000, 0x7B4655E00008, 0x7B4655F10000, 0x7B4610001018, 0x7B4610000198, 0x7B4610000C78,
    0x7B4655F21010, 0x7B4655F21018, 0x7B4630000098, 0x7B4630000C78, 0x2070200020, 0x2070200028]) : C.D c := by
  have co : ∀ {c}, C0.CR e0 c → C.D c := fun h => .inr <| .inr ⟨by decide +kernel, 0, by decide, by rw [ct]; exact h⟩
  have st : ∀ {c}, C0.TR (C0.sl 1) c → C.D c := fun h => .inr <| .inl <| .inl ⟨1, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, h⟩
  have rg : ∀ {c}, Wlk G M 0x2070200030 0x2070200000 c → C.D c := fun h => .inr <| .inl <| .inr <| .inl ⟨0, by decide, by decide +kernel, by decide +kernel, by decide +kernel, h⟩
  have nc : ¬ Skp G M 0x2070200030 0x2070200020 := fun q => absurd (kcC.symm.trans q.1.kind) (by decide)
  have sk : 0x2070200000 + szs M 0x2070200000 false = 0x2070200020 := by decide +kernel
  have ne : C0.r e0 ≠ 0 := by decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fin_.fr 2 (by decide)
  · exact .inl (.inr (.inl ⟨(208, 0x10000080), by decide, rfl⟩))
  · exact .inl (.inr (.inr (.inl ⟨0, by decide +kernel, by decide +kernel⟩)))
  · exact co ⟨ne, .inl ⟨0, by decide +kernel, by decide +kernel⟩⟩
  · exact co ⟨ne, .inl ⟨1, by decide +kernel, by decide +kernel⟩⟩
  · exact co ⟨ne, .inr (.inl ⟨by decide +kernel, 0, by decide +kernel, by decide +kernel⟩)⟩
  · exact co ⟨ne, .inr (.inr (.inl (.inl ⟨0, by decide +kernel, by decide +kernel⟩)))⟩
  · exact co ⟨ne, .inr (.inr (.inr (.inl (by decide +kernel))))⟩
  · exact co ⟨ne, .inr (.inr (.inr (.inr ⟨0, by decide +kernel, by decide +kernel⟩)))⟩
  · exact st (.inl ⟨2, by decide +kernel, by decide +kernel⟩)
  · exact st (.inl ⟨3, by decide +kernel, by decide +kernel⟩)
  · exact st (.inr (.inl ⟨0, by decide +kernel, by decide +kernel⟩))
  · exact st (.inr (.inr ⟨0, by decide +kernel, by decide +kernel⟩))
  · exact rg (.over (by decide) skS (by rw [sk]; exact .here (by decide) nc))
  · exact rg (.over (by decide) skS (by rw [sk]; exact .word (by decide) nc (.here (by decide) fun q => absurd q.1.al (by decide))))

/-- **The graph has been copied once, every root points to its copy, and the spaces are swapped.**  `q1` is the cons, `q2` the vector, `q3` the string, `p` the end of the copies. -/
theorem whole : Reaches C.code C.base (fun m' => ∃ q1 q2 q3 p : Nat, (0x2038000000 ≤ q1 ∧ q1 + 16 ≤ p ∧ 0x2038000000 ≤ q2 ∧ q2 + 32 ≤ p ∧ 0x2038000000 ≤ q3 ∧ q3 + 32 ≤ p ∧ p < 0x206EFFFC00) ∧
    -- back; the registers, R11 a root
    (m'.rip = 0x1F00000 ∧ m'.reg 4 = 0x7FFC736FC0A8 ∧ m'.reg 5 = 0x7FFC736FD000 ∧ m'.reg 0 = 0x1234 ∧ m'.reg 11 = UInt64.ofNat (q1 + 1) ∧ m'.reg 12 = UInt64.ofNat p ∧ m'.reg 14 = UInt64.ofNat (min 0x206EFFFC00 (p + 2 * (p - 0x2038000000) + 0x20000000))) ∧
    -- the spaces, the counters, the arena's end
    (read64 m'.mem 0x10000040 = 0x2038000000 ∧ read64 m'.mem 0x10000048 = 0x2000000400 ∧ read64 m'.mem 0x10000060 = 7 ∧ read64 m'.mem 0x10000EE0 = 0 ∧ read64 m'.mem 0x10000FC8 = 0 ∧ read64 m'.mem 0x7B4655C00088 = 0) ∧
    -- no marks where the objects were; nothing in the arena
    (m'.mem 0x2071071018 = 0 ∧ m'.mem 0x2072055018 = 0 ∧ ∀ a, 0x2070000000 ≤ a → a < 0x2070100000 → m'.mem a = 0) ∧
    -- a fixed root, an extra value
    (read64 m'.mem 0x10000080 = UInt64.ofNat (q3 + 9) ∧ read64 m'.mem 0x10000098 = UInt64.ofNat (q2 + 9)) ∧
    -- the coroutine's: stack, second stack, binding, window, frame
    (read64 m'.mem 0x7B4655E00000 = UInt64.ofNat (q2 + 9) ∧ read64 m'.mem 0x7B4655E00008 = 0x200002C951 ∧ read64 m'.mem 0x7B4655F10000 = UInt64.ofNat (q1 + 1) ∧
      read64 m'.mem 0x7B4610001018 = UInt64.ofNat (q3 + 9) ∧ read64 m'.mem 0x7B4610000198 = UInt64.ofNat (q1 + 1) ∧ read64 m'.mem 0x7B4610000C78 = UInt64.ofNat (q2 + 9)) ∧
    -- the stopped thread's: stack, extra value, frame
    (read64 m'.mem 0x7B4655F21010 = UInt64.ofNat (q2 + 9) ∧ read64 m'.mem 0x7B4655F21018 = 5 ∧ read64 m'.mem 0x7B4630000098 = UInt64.ofNat (q3 + 9) ∧ read64 m'.mem 0x7B4630000C78 = UInt64.ofNat (q1 + 1)) ∧
    -- and its region's: the cons; but a string's word stays, though it looks like a pointer
    (read64 m'.mem 0x2070200020 = UInt64.ofNat (q2 + 9) ∧ read64 m'.mem 0x2070200028 = 5 ∧ read64 m'.mem 0x2070200010 = 0x2000001001) ∧
    -- the objects
    (read64 m'.mem (UInt64.ofNat q1) = UInt64.ofNat (q2 + 9) ∧ read64 m'.mem (UInt64.ofNat (q1 + 8)) = 5 ∧
      read64 m'.mem (UInt64.ofNat q2) = 0x232 ∧ read64 m'.mem (UInt64.ofNat (q2 + 16)) = UInt64.ofNat (q1 + 1) ∧ read64 m'.mem (UInt64.ofNat (q2 + 24)) = UInt64.ofNat (q3 + 9) ∧
      read64 m'.mem (UInt64.ofNat q3) = 0x231 ∧ read64 m'.mem (UInt64.ofNat (q3 + 16)) = 0x2000001001 ∧ read64 m'.mem (UInt64.ofNat (q3 + 24)) = 7)) m := by
  refine (((coll_ok (fun _ => rfl) (fun _ _ _ => ⟨id, id⟩) all fin_ cod codS cpx rfl rfl pt).mono fun _ h => h.imp_right And.right).sure fits_).mono fun m3 ⟨L, S, p, M2, N, E, T⟩ => ?_
  have I2 : Inv G M L S p M2 := E.inv
  have C2 : Cur M L S p := E.cur
  have pl : p < 0x206EFFFC00 := T.lt rfl
  -- the machine's memory
  have off : ∀ b, (b < 0x7FFC736FBF00 ∨ 0x7FFC736FC0A8 ≤ b) → m3.mem b = N b := fun b hb => T.mem b (by show Off sp 15 b; have := spn; unfold Off; omega) (by
    have : (C.bp + 104).toNat = 0x7FFC736FC0A8 := rfl
    unfold Off; omega)
  -- a root is as it was at the end of the loop
  have rd : ∀ c : Nat, C.D c → (c + 8 ≤ 0x7FFC736FBF00 ∨ 0x7FFC736FC0A8 ≤ c) → read64 m3.mem (UInt64.ofNat c) = read64 M2 (UInt64.ofNat c) := fun c hc hb => by
    have r := cok.rt c hc
    refine rd_agree (by omega) fun b h1 h2 => (off b (by omega)).trans (T.mm.fr b (by omega) ?_)
    have := r.2.2 (b - c) (by omega); rw [show c + (b - c) = b by omega] at this
    rintro (q | ⟨j, hj, q⟩)
    · exact (fin_.qz cok q).elim this.2.1 this.1
    · exact this.2.2.1 (Kw.at (fin_.kw j hj).1 (fin_.kw j hj).2 q)
  -- and so is a copy
  have ro : ∀ a : Nat, 0x2038000000 ≤ a → a + 8 ≤ 0x206FFFFC00 → read64 m3.mem (UInt64.ofNat a) = read64 M2 (UInt64.ofNat a) := fun a ha ha' => by
    refine rd_agree (by omega) fun b h1 h2 => (off b (by omega)).trans (T.mm.fr b (by omega) ?_)
    rintro (q | ⟨j, hj, q⟩)
    · have ni : ¬ G.In b := by simp only [Bm.In, Bm.len, G, Ex.G]; omega
      rcases q with ⟨k, q | q⟩ | q
      · exact ni (q.in_ (by decide) (by decide))
      · exact ni (q.in_ (by decide) (by decide))
      · have q : 0x2070000000 ≤ b ∧ b < 0x2070100000 := q
        omega
    · exact (cok.kp b (Kw.at (fin_.kw j hj).1 (fin_.kw j hj).2 q)).2.1 (.inr (.inl ⟨by show 0x2038000000 ≤ b; omega, by show b < 0x206FFFFC00; omega⟩))
  -- and what is not a root is as it was at first
  have str : read64 m3.mem 0x2070200010 = 0x2000001001 := (rd_agree (a := 0x2070200010) (M' := M) (by decide) fun b h1 h2 => by
    have o := out (a := b) (by omega)
    refine (off b (by omega)).trans ((T.mm.fr b (by omega) ?_).trans (E.rest b (by omega) o.1 o.2 (fun q => by have q : 0x7FFC736FC018 ≤ b ∧ b < 0x7FFC736FC028 := q; omega) fun c hc q => by
      have := (by decide : ∀ c ∈ dl, c + 8 ≤ 0x2070200010 ∨ 0x2070200018 ≤ c) c (dL hc); omega))
    rintro (q | ⟨j, hj, q⟩)
    · exact (fin_.qz cok q).elim o.2 o.1
    · obtain ⟨p, hp, q⟩ := Kw.at (fin_.kw j hj).1 (fin_.kw j hj).2 q
      have := klr p hp; omega).trans (by decide +kernel)
  -- the words that are written
  have rw_ : ∀ i, i < 44 → aw.getD i 0 + 8 ≤ 0x7FFC736FBF00 → read64 m3.mem (C.wd i) = Vz C p (fun i => C.r (C.wd i)) i := fun i hi h => by
    rw [← T.mm.v i hi]
    exact read64_agree fun j hj => off _ (by have := Bw.of (fin_.kw i hi).2 hj; unfold Bw at this; rw [wdE i hi] at this; omega)
  have z : ∀ y, y < 0x7FFC736FBF00 → C.G.Qz y → m3.mem y = 0 := fun y h q => (off y (.inl h)).trans (T.mm.zr y (by omega) q)
  have w10 := rw_ 10 (by decide) (by decide)
  rw [show C.wd 10 = 0x7B4655C00088 by show C.tb + 136 = _; rw [tb_]; rfl] at w10
  have bd : ∀ o ∈ L, 0x2038000000 ≤ o.q ∧ o.q + o.n ≤ p := fun o h => by
    have := I2.lay.le.2 o h; have e1 : G.ts = 0x2038000000 := rfl; omega
  -- the pointers
  have p1 : Isp G M 0x2000001001 0x2000001000 true := ⟨by decide +kernel, by decide +kernel, by decide, .inl ⟨by decide, by decide⟩, by decide +kernel, by decide +kernel⟩
  have p2 : Isp G M 0x2000001019 0x2000001010 false := ⟨by decide +kernel, by decide +kernel, by decide, .inl ⟨by decide, by decide⟩, by decide +kernel, by decide +kernel⟩
  have p3 : Isp G M 0x2000001039 0x2000001030 false := ⟨by decide +kernel, by decide +kernel, by decide, .inl ⟨by decide, by decide⟩, by decide +kernel, by decide +kernel⟩
  have no : ∀ w : UInt64, ¬ w &&& 15 = 1 → ¬ w &&& 15 = 9 → ∀ x k, ¬ Isp G M w x k := fun w h1 h9 x k q => by cases k <;> first | exact h9 q.tag | exact h1 q.tag
  have nl : ∀ x k, ¬ Isp G M 0x200002C951 x k := fun x k q => by
    have e : x = 0x200002C950 := by have := congrArg UInt64.toNat q.adr; rw [on q.lt] at this; rw [← this]; decide +kernel
    have := q.start; subst e; exact absurd this (by decide +kernel)
  -- the roots
  have sc : ∀ c, C.D c → ∀ w, read64 M (UInt64.ofNat c) = w → Sc G M L w (read64 M2 (UInt64.ofNat c)) := fun c h w e => e ▸ E.rt c h
  obtain ⟨o1, h1, x1, k1, e1⟩ := (sc 0x7FFC736FC050 (root _ (by decide)) 0x2000001001 (by decide +kernel)).ptr p1
  obtain ⟨o2, h2, x2, k2, e2⟩ := (sc 0x7B4655E00000 (root _ (by decide)) 0x2000001019 (by decide +kernel)).ptr p2
  obtain ⟨o3, h3, x3, k3, e3⟩ := (sc 0x10000080 (root _ (by decide)) 0x2000001039 (by decide +kernel)).ptr p3
  -- a pointer to one of them points to its one copy
  have g1 : ∀ {v}, Sc G M L 0x2000001001 v → v = UInt64.ofNat (o1.q + 1) := fun h => by
    obtain ⟨o, h', x', _, e⟩ := h.ptr p1; cases I2.uni h1 h' (x1.trans x'.symm); exact e
  have g2 : ∀ {v}, Sc G M L 0x2000001019 v → v = UInt64.ofNat (o2.q + 9) := fun h => by
    obtain ⟨o, h', x', _, e⟩ := h.ptr p2; cases I2.uni h2 h' (x2.trans x'.symm); exact e
  have g3 : ∀ {v}, Sc G M L 0x2000001039 v → v = UInt64.ofNat (o3.q + 9) := fun h => by
    obtain ⟨o, h', x', _, e⟩ := h.ptr p3; cases I2.uni h3 h' (x3.trans x'.symm); exact e
  -- the objects
  have n1 : o1.n = 16 := by rw [(I2.src o1 h1).2, x1, k1]; exact z1
  have n2 : o2.n = 32 := by rw [(I2.src o2 h2).2, x2, k2]; exact z2
  have n3 : o3.n = 32 := by rw [(I2.src o3 h3).2, x3, k3]; exact z3
  have l1 : ¬ Lf M o1 := fun q => by have := q.1; rw [k1] at this; cases this
  have l2 : ¬ Lf M o2 := fun q => by have := q.2; rw [x2] at this; revert this; decide +kernel
  have l3 : Lf M o3 := ⟨k3, by rw [x3]; decide +kernel⟩
  have w1 : ∀ i, i < 2 → ∀ w, read64 M (UInt64.ofNat (0x2000001000 + 8 * i)) = w → Sc G M L w (read64 M2 (UInt64.ofNat (o1.q + 8 * i))) := fun i hi w e => by
    have := (I2.done C2 h1 (i := i) (by omega)).2 l1; rw [x1, e] at this; exact this
  have w2 : ∀ i, i < 4 → ∀ w, read64 M (UInt64.ofNat (0x2000001010 + 8 * i)) = w → Sc G M L w (read64 M2 (UInt64.ofNat (o2.q + 8 * i))) := fun i hi w e => by
    have := (I2.done C2 h2 (i := i) (by omega)).2 l2; rw [x2, e] at this; exact this
  have w3 : ∀ i, i < 4 → read64 M2 (UInt64.ofNat (o3.q + 8 * i)) = read64 M (UInt64.ofNat (0x2000001030 + 8 * i)) := fun i hi => by
    have := (I2.done C2 h3 (i := i) (by omega)).1 l3; rw [x3] at this; exact this
  have d1 := bd o1 h1; have d2 := bd o2 h2; have d3 := bd o3 h3
  -- the frame
  have f : ∀ q ∈ frR, m3.reg q.1 = _ := T.reg
  have f0 : ∀ c, C.D c → ∀ w, read64 M (UInt64.ofNat c) = w → ¬ w &&& 15 = 1 → ¬ w &&& 15 = 9 → read64 M2 (UInt64.ofNat c) = w := fun c h w e a b => (sc c h w e).non (no w a b)
  refine ⟨o1.q, o2.q, o3.q, p, ⟨d1.1, by omega, d2.1, by omega, d3.1, by omega, pl⟩,
    ⟨T.rip.trans (congrArg UInt64.toNat (f0 0x7FFC736FC0A0 (fin_.fr 12 (by decide)) 0x1F00000 (by decide +kernel) (by decide) (by decide))), T.rsp,
      (f (5, 0) (by decide)).trans (f0 0x7FFC736FC040 (fin_.fr 0 (by decide)) _ (by decide +kernel) (by decide) (by decide)),
      (f (0, 11) (by decide)).trans (f0 0x7FFC736FC098 (fin_.fr 11 (by decide)) _ (by decide +kernel) (by decide) (by decide)),
      (f (11, 2) (by decide)).trans e1, T.r12, T.r14.trans (congrArg UInt64.ofNat (C.lm_h rfl p))⟩,
    ⟨rw_ 0 (by decide) (by decide), rw_ 1 (by decide) (by decide), (rw_ 3 (by decide) (by decide)).trans (show C.r 0x10000060 + 1 = 7 by decide +kernel),
      (rw_ 7 (by decide) (by decide)).trans (show C.r 0x10000EE0 - 1 = 0 by decide +kernel), rw_ 6 (by decide) (by decide), w10⟩,
    ⟨z _ (by decide) (.inl ⟨false, .inl (by unfold Geo.Mk; decide +kernel)⟩), z _ (by decide) (.inl ⟨true, .inl (by unfold Geo.Mk; decide +kernel)⟩), fun a h1 h2 => z a (by omega) (.inr ⟨h1, h2⟩)⟩,
    ⟨(rd 0x10000080 (root _ (by decide)) (by decide)).trans e3, (rd 0x10000098 (root _ (by decide)) (by decide)).trans (g2 (sc _ (root _ (by decide)) _ (by decide +kernel)))⟩,
    ⟨(rd 0x7B4655E00000 (root _ (by decide)) (by decide)).trans e2, (rd 0x7B4655E00008 (root _ (by decide)) (by decide)).trans ((sc _ (root _ (by decide)) 0x200002C951 (by decide +kernel)).non nl),
      (rd 0x7B4655F10000 (root _ (by decide)) (by decide)).trans (g1 (sc _ (root _ (by decide)) _ (by decide +kernel))), (rd 0x7B4610001018 (root _ (by decide)) (by decide)).trans (g3 (sc _ (root _ (by decide)) _ (by decide +kernel))),
      (rd 0x7B4610000198 (root _ (by decide)) (by decide)).trans (g1 (sc _ (root _ (by decide)) _ (by decide +kernel))), (rd 0x7B4610000C78 (root _ (by decide)) (by decide)).trans (g2 (sc _ (root _ (by decide)) _ (by decide +kernel)))⟩,
    ⟨(rd 0x7B4655F21010 (root _ (by decide)) (by decide)).trans (g2 (sc _ (root _ (by decide)) _ (by decide +kernel))), (rd 0x7B4655F21018 (root _ (by decide)) (by decide)).trans (f0 _ (root _ (by decide)) 5 (by decide +kernel) (by decide) (by decide)),
      (rd 0x7B4630000098 (root _ (by decide)) (by decide)).trans (g3 (sc _ (root _ (by decide)) _ (by decide +kernel))), (rd 0x7B4630000C78 (root _ (by decide)) (by decide)).trans (g1 (sc _ (root _ (by decide)) _ (by decide +kernel)))⟩,
    ⟨(rd 0x2070200020 (root _ (by decide)) (by decide)).trans (g2 (sc _ (root _ (by decide)) _ (by decide +kernel))), (rd 0x2070200028 (root _ (by decide)) (by decide)).trans (f0 _ (root _ (by decide)) 5 (by decide +kernel) (by decide) (by decide)), str⟩,
    ⟨(ro _ (by omega) (by omega)).trans (g2 (w1 0 (by decide) _ (by decide +kernel))), (ro _ (by omega) (by omega)).trans ((w1 1 (by decide) 5 (by decide +kernel)).non (no _ (by decide) (by decide))),
      (ro _ (by omega) (by omega)).trans ((w2 0 (by decide) 0x232 (by decide +kernel)).non (no _ (by decide) (by decide))), (ro _ (by omega) (by omega)).trans (g1 (w2 2 (by decide) _ (by decide +kernel))),
      (ro _ (by omega) (by omega)).trans (g3 (w2 3 (by decide) _ (by decide +kernel))),
      (ro _ (by omega) (by omega)).trans ((w3 0 (by decide)).trans (by decide +kernel)), (ro _ (by omega) (by omega)).trans ((w3 2 (by decide)).trans (by decide +kernel)), (ro _ (by omega) (by omega)).trans ((w3 3 (by decide)).trans (by decide +kernel))⟩⟩
end Mvmproof.Gcp.Ex3
