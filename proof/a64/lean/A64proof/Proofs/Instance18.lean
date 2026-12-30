import A64proof.Proofs.Instance15

/-!
# A program that collects twice

As `Instance15.lean`, with two GC checks, each for more than a space holds: so the cons goes to the other space and back.  Of the heap only one thing is shown: that it is ready at the start,
before anything is made (`DemoMv.ready0`), for a program without threads and for a thread with its CPU's own space.  That it is at the first check follows by the program's own step, at the second by `st_alive`.
-/
namespace A64proof
namespace DemoTw
open Mvmproof Gcr
variable [Use.Md]
open Demo (fs nil back)
open DemoB (G geo inG hG)
attribute [local instance] anyLoc
open DemoMv (env m0 s0 K0 B0 B1 K1 s1 o1 win0 mine)

/-! ## The program, in memory -/

def ck : Op := .gcCheckN 4096 false
/-- V1 := (V0 . NIL); two GC checks for 4096 bytes; VR := V1. -/
def body0 : Array Ins := #[.op o1, .op ck, .op ck, .op (.mov 16 1), .ret]
def ent0 : Nat := 40
def adr0 : Array Nat :=
  letI := Loc.of 0 (by decide)
  let a := ent0 + prologueT.length
  let b := a + (DemoB.alloc 0 o1).length
  let c := b + (emitC ck).length
  let d := c + (emitC ck).length
  let e := d + (emit (.mov 16 1)).length
  #[a, b, c, d, e, e + retT.length]
def pw : List UInt32 :=
  letI := Loc.of 0 (by decide)
  Demo.padTo 256 (Demo.padTo ent0 (bitSub 0xE18 ++ bitSub 0xE40) ++ (prologueT ++ (DemoB.alloc (adr0.getD 0 0) o1 ++ (emitC ck ++ (emitC ck ++ (emit (.mov 16 1) ++ retT))))))
/-- All the words: the collector's behind the program's. -/
def code : List UInt32 := pw ++ Use.code

def img : Img := { code := (blank code 256).toArray, base := 0x400000, fns := #[⟨0, ent0, ent0, body0, adr0, #[]⟩] }
theorem placed : Placed img.prog (blank code 256) 0x400000 img.ent img.obj img.adr img.cch := by
  have : Placed img.prog img.code.toList img.base img.ent img.obj img.adr img.cch := Img.placedB_sound (by dk)
  rwa [show img.code.toList = blank code 256 from Code.ofArray_toList _] at this
theorem settled : Settled env code 0x400000 256 0x400400 := ⟨DemoMv.ok, DemoMv.coll_of (by dk), by dk, by decide⟩

/-! ## The two spaces -/

/-- The heap is in one space or the other, and the thread's window stays. -/
abbrev Hg : Geo → UInt64 → Prop := fun G' tp => tp = fs ∧ (G' = G ∨ G' = G.sw)
theorem closed : ∀ G' tp, Hg G' tp → tp = m0.tp ∧ Hg G'.sw tp := by
  rintro _ _ ⟨rfl, rfl | rfl⟩
  · exact ⟨rfl, rfl, .inr rfl⟩
  · exact ⟨rfl, rfl, .inl rfl⟩
/-- The process, with the collections of the machine's own run. -/
noncomputable abbrev envS : Env := env.st Hg code 0x400000 256 0x400400 m0 []

section
variable {G' : Geo} {M M' : Nat → UInt8} {va : UInt64} {x : Nat}

/-- What is so of either. -/
structure Sp (G' : Geo) : Prop where
  ok : G'.Ok
  H : ∀ y, G'.H y ↔ G.H y
  bm : G'.toBm = G.toBm
  la : G'.la = G'.lb
  at_ : 0x50000000 ≤ G'.lo ∧ G'.hi ≤ 0x50002000 ∧ 0x50000000 ≤ G'.ts ∧ G'.te ≤ 0x50002000 ∧ G'.hi = G'.lo + 4096 ∧ G'.te = G'.ts + 4096
theorem sp (h : G' = G ∨ G' = G.sw) : Sp G' := by
  rcases h with rfl | rfl
  · exact ⟨geo, fun _ => Iff.rfl, rfl, rfl, by decide⟩
  · exact ⟨geo.sw (by decide) rfl, fun _ => Geo.sw_H rfl, rfl, rfl, by decide⟩

/-- The cons is at `x`, its words the same, and the heap can be collected again. -/
structure Cell (G' : Geo) (M : Nat → UInt8) (va : UInt64) (x : Nat) : Prop where
  lo : G'.lo ≤ x
  hi : x + 16 ≤ va.toNat
  car : read64 M (UInt64.ofNat x) = 84
  cdr : read64 M (UInt64.ofNat (x + 8)) = nil
  kept : Kept G' M va.toNat
  isp : Isp G' M (UInt64.ofNat (x + 1)) x true

theorem Cell.agree (s : Sp G') (h : Cell G' M va x) (hm : ∀ x : UInt64, env.O x → M' x.toNat = M x.toNat) : Cell G' M' va x := by
  have h1 := h.lo; have h2 := h.hi; have h3 := h.kept.wf.hi; have a := s.at_
  have mine' : G'.Mine env := fun y h => mine y (h.imp (s.H y).mp fun q => by rw [← s.bm]; exact q)
  have k : ∀ y, y < 2 ^ 64 → G'.H y ∨ G'.In y → M' y = M y := fun y l q => by have := hm _ (mine' y q); rwa [on l] at this
  have rd : ∀ c, G'.lo ≤ c → c + 8 ≤ G'.hi → read64 M' (UInt64.ofNat c) = read64 M (UInt64.ofNat c) := fun c c1 c2 => rd_agree (by omega) fun y y1 y2 => k y (by omega) (.inl (.inl (by omega)))
  have hh : G'.H x := h.isp.src.h
  have hb : ∀ j, Gcr.bitAt M' (G'.base j) G'.pb x = Gcr.bitAt M (G'.base j) G'.pb x := fun j => bitAt_agree j (s.ok.cov _ hh).1 (s.ok.cov _ hh).2 fun y hy =>
    k y (hy.elim (fun q => Nat.lt_trans q.2 s.ok.bm.b) fun q => Nat.lt_trans q.2 s.ok.bm.c) (.inr hy)
  exact ⟨h1, h2, (rd x h1 (by omega)).trans h.car, (rd _ (by omega) (by omega)).trans h.cdr, h.kept.mach s.ok mine' hm,
    ⟨h.isp.eq, h.isp.al, h.isp.src, (hb false).trans h.isp.start, (hb true).trans h.isp.kind⟩⟩

theorem non (s : Sp G') {w : UInt64} (h : w.toNat < 0x50000000 ∨ 0x60000000 ≤ w.toNat) (x : Nat) (k : Bool) : ¬ Isp G' M w x k := fun q => by
  have e := q.eq; have := hG ((s.H x).mp q.src.h)
  have tk : tg k = 1 ∨ tg k = 9 := by cases k <;> simp [tg]
  omega

/-- **What a collection does** that reaches the cons. -/
theorem cell_swept {m1 m2 : A64proof.A} {c : List UInt32} {t : UInt64} {ρ : UInt64 → UInt64} {q : Nat → Nat} {p : Nat} (s : Sp G') (S : Swept (rcx env G' m1 M c 0x400000 0x400400 t) m1 m2 ρ q p)
    (h : Cell G' m1.mem va x) (R : Gcr.Reach G' m1.mem ((rcx env G' m1 M c 0x400000 0x400400 t).Kn m1) (UInt64.ofNat (x + 1))) :
    ∃ y, ρ (UInt64.ofNat (x + 1)) = UInt64.ofNat (y + 1) ∧ Cell G'.sw m2.mem (m2.reg 24) y := by
  have v := S.mv
  have o := v.obj _ _ _ R h.isp
  have P := v.ptr _ _ _ R h.isp
  have z : szs m1.mem x true = 16 := rfl
  rw [z] at o
  have w0 := (o.2.2.2 0 (by decide)).1 (.inl rfl)
  have w1 := (o.2.2.2 1 (by decide)).1 (.inl rfl)
  rw [show x + 8 * 0 = x from rfl, h.car, v.non _ (non s (.inl (by decide)))] at w0
  rw [show x + 8 * 1 = x + 8 from rfl, h.cdr, v.non _ (non s (.inr (by decide)))] at w1
  exact ⟨q x, of_n P.eq, o.1, by rw [S.x24]; exact o.2.1, w0, w1, S.kept s.la, by have := P; rwa [of_n P.eq] at this⟩
end

/-! ## Up to the first check -/

theorem fits : Fits 0 B0.stack.length 0x100000 := DemoMv.fits
theorem alive1 : Alive env Hg s1.mem (s1.reg 17) 0x50000010 fs := DemoMv.alive1 ⟨rfl, .inl rfl⟩ fun _ _ h => h.2

/-- A check for 4096 bytes finds no room, whichever space the heap is in. -/
theorem full {M : Nat → UInt8} {va vl tp : UInt64} (h : Alive env Hg M va vl tp) : vl.toNat ≤ va.toNat + 4096 ∧ va.toNat ≤ 0x50002000 ∧ vl.toNat ≤ 0x50002000 := by
  obtain ⟨G', ⟨-, h1⟩, r, l⟩ := h
  have a := (sp h1).at_; have := r.kept.lo; have := r.kept.wf.hi; omega
theorem can {E : Env} {K : Nat → Bool} {s : S} (hK : K 17 = false ∧ K 18 = false) (h1 : (s.reg 17).toNat ≤ 0x50002000) (h2 : (s.reg 18).toNat ≤ 0x50002000) : Can E K s ck := by
  have e : (s.reg 17 + UInt64.ofNat 4096).toNat = (s.reg 17).toNat + 4096 := by rw [toNat_add]; show ((s.reg 17).toNat + 4096) % 2 ^ 64 = _; omega
  refine ⟨by unfold ck Op.ok; decide, rfl, ?_, nofun, nofun, nofun, fun _ => ⟨?_, ?_, nofun⟩⟩
  · intro v hv; have : v = 17 ∨ v = 18 := by simpa [uses, ck] using hv
    rcases this with rfl | rfl; exact hK.1; exact hK.2
  · show (s.reg 17 + UInt64.ofNat 4096).toNat < 2 ^ 63; omega
  · omega
theorem noroom {s : S} (h : (s.reg 18).toNat ≤ (s.reg 17).toNat + 4096) (h1 : (s.reg 17).toNat ≤ 0x50002000) (h2 : (s.reg 18).toNat ≤ 0x50002000) : ∃ s', step s ck = .gc s' := by
  have e : (s.reg 17 + UInt64.ofNat 4096).toNat = (s.reg 17).toNat + 4096 := by rw [toNat_add]; show ((s.reg 17).toNat + 4096) % 2 ^ 64 = _; omega
  refine ⟨s.clobber, ?_⟩
  show (if slt (s.reg 17 + UInt64.ofNat 4096) (s.reg 18) then _ else _) = _
  rw [slt_lt (by omega) (by omega), decide_eq_false (by omega)]; rfl

theorem k1718 : K1 17 = false ∧ K1 18 = false := by decide
theorem fu1 : (0x50000010 : UInt64).toNat ≤ (s1.reg 17).toNat + 4096 ∧ (s1.reg 17).toNat ≤ 0x50002000 ∧ (0x50000010 : UInt64).toNat ≤ 0x50002000 := full alive1
theorem gcAt1 : Can envS K1 B1.s ck ∧ ∃ s', step B1.s ck = .gc s' :=
  have e : s1.reg 18 = 0x50000010 := DemoMv.vl1
  ⟨can k1718 fu1.2.1 (by rw [show B1.s.reg 18 = _ from e]; decide), noroom (by rw [show B1.s.reg 18 = _ from e]; exact fu1.1) fu1.2.1 (by rw [show B1.s.reg 18 = _ from e]; decide)⟩
theorem before1 : Runs envS img.prog 0 0 0x100000 B0 K0 (.coll s1 K1 [] [] (Held 0 K1 B1 false)) := by
  obtain ⟨c, s', h⟩ := gcAt1
  exact DemoMv.first (F := ⟨0, body0.toList⟩) rfl fits rfl (.gc (F := ⟨0, body0.toList⟩) (o := ck) (B := B1) rfl fits rfl rfl c h)

theorem cell1 {M : Nat → UInt8} (h : ∀ x : UInt64, env.O x → M x.toNat = s1.mem x.toNat) : Cell G M (s1.reg 17) 0x50000000 := by
  refine Cell.agree (M := s1.mem) (sp (.inl rfl)) ⟨by decide, by rw [DemoMv.va1]; decide, by dk, by dk, ?_, DemoMv.isp1 fun _ _ => rfl⟩ h
  obtain ⟨G', ⟨-, h1⟩, r, -⟩ := alive1
  rcases h1 with rfl | rfl
  · exact r.kept
  · have := r.kept.lo; rw [DemoMv.va1] at this; exact absurd this (by decide)

/-- **The first collection** takes it to the other space. -/
theorem gc0 : ∃ x, (envS.gc 0).ρ 0x50000001 = UInt64.ofNat (x + 1) ∧ Cell G.sw (envS.gc 0).mem (envS.gc 0).va x := by
  obtain ⟨m1, m2, M1, va, tp, G', t, ρ, q, p, N1, N2, T, y, ⟨-, hg⟩, r, S, k, e⟩ := settled_gc (H := Hg) (l0 := []) settled placed (F := ⟨0, body0.toList⟩) rfl before1 (by decide) (by decide) (by rw [DemoMv.vl1]; decide) alive1.pre (.inl (by dk))
    DemoMv.entry (by dk) (L := [⟨0, 0, 0⟩]) rfl win0 rfl trivial rfl (by dk)
  have e : envS.gc 0 = _ := e
  have c := cell1 T.heap
  rcases hg with rfl | rfl
  · rw [e]
    exact cell_swept (sp (.inl rfl)) S c (k false _ (.inr (.inr (.inr (.inr ⟨1, by decide, by decide, by decide, by decide, DemoMv.v1, nofun, by decide⟩)))))
  · -- the space is not the other one: VA is not in it
    have a : m1.reg 24 = s1.reg 17 := T.regs 17 24 rfl (by decide)
    have := r.kept.lo; rw [← y.r24, a, DemoMv.va1] at this; exact absurd this (by decide)

/-! ## Up to the second -/

/-- After the first. -/
noncomputable def B2 : Act := B1.gcd (envS.gc 0)
theorem alive2 : Alive env Hg B2.s.mem (B2.s.reg 17) (B2.s.reg 18) fs := st_alive (H := Hg) (E := env) (m0 := m0) (DemoMv.alive0 ⟨rfl, .inl rfl⟩) closed 0
theorem fu2 : (B2.s.reg 18).toNat ≤ (B2.s.reg 17).toNat + 4096 ∧ (B2.s.reg 17).toNat ≤ 0x50002000 ∧ (B2.s.reg 18).toNat ≤ 0x50002000 := full alive2
theorem gcAt2 : Can envS K1 B2.s ck ∧ ∃ s', step B2.s ck = .gc s' := ⟨can k1718 fu2.2.1 fu2.2.2, noroom fu2.1 fu2.2.1 fu2.2.2⟩
theorem on1 {R : End} (h : Runs envS img.prog 0 2 0x100000 B2 K1 R) : Runs envS img.prog 0 0 0x100000 B0 K0 (R.aft 0) := by
  obtain ⟨c, s', q⟩ := gcAt1
  exact DemoMv.first (F := ⟨0, body0.toList⟩) rfl fits rfl (.gcOn (F := ⟨0, body0.toList⟩) (o := ck) (B := B1) rfl fits rfl rfl c q (by decide) (by rw [show B1.s.reg 18 = _ from DemoMv.vl1]; decide) (by dk) (st_pre alive1) h)
theorem before2 : Runs envS img.prog 0 0 0x100000 B0 K0 (.coll B2.s K1 B2.w [0] (Held 0 K1 B2 false)) := by
  obtain ⟨c, s', h⟩ := gcAt2
  exact on1 (.gc (F := ⟨0, body0.toList⟩) (o := ck) (B := B2) rfl fits rfl rfl c h)

/-- **The second** takes it back. -/
theorem gc2 : ∃ x, (envS.gc 2).ρ ((envS.gc 0).ρ 0x50000001) = UInt64.ofNat (x + 1) ∧ Cell G (envS.gc 2).mem (envS.gc 2).va x := by
  obtain ⟨x, e0, c0⟩ := gc0
  obtain ⟨m1, m2, M1, va, tp, G', t, ρ, q, p, N1, N2, T, y, ⟨-, hg⟩, r, S, k, e⟩ := settled_gc (H := Hg) (l0 := []) settled placed (F := ⟨0, body0.toList⟩) rfl before2 (by decide) (by decide) alive2.vl0 alive2.pre (.inl (by dk))
    DemoMv.entry (by dk) (L := [⟨0, 0, 0⟩]) rfl win0 rfl trivial rfl (by dk)
  have e : envS.gc 2 = _ := e
  have c := c0.agree (sp (.inr rfl)) T.heap
  rcases hg with rfl | rfl
  · -- VA is behind the cons, so not in the first space
    have a : m1.reg 24 = (envS.gc 0).va := T.regs 17 24 rfl (by decide)
    have h1 := r.kept.wf.hi; rw [← y.r24, a] at h1
    have h2 := c0.lo; have h3 := c0.hi
    have h1 : (envS.gc 0).va.toNat ≤ 0x50001000 := h1
    have h2 : 0x50001000 ≤ x := h2
    omega
  · rw [e, e0]
    have w : B2.s.reg 1 = UInt64.ofNat (x + 1) := (show B2.s.reg 1 = (envS.gc 0).ρ (s1.reg 1) from rfl).trans (by rw [DemoMv.v1, e0])
    exact cell_swept (sp (.inr rfl)) S c (k false _ (.inr (.inr (.inr (.inr ⟨1, by decide, by decide, by decide, by decide, w, nofun, by decide⟩)))))

/-! ## The whole run -/

theorem whole : ∃ r Kr w, Runs envS img.prog 0 0 0x100000 B0 K0 (.ret r Kr w [0, 2]) ∧ Kr 16 = false ∧ Kr 17 = false ∧ r.reg 16 = (envS.gc 2).ρ ((envS.gc 0).ρ 0x50000001) ∧
    r.reg 17 = (envS.gc 2).va ∧ r.mem = (envS.gc 2).mem := by
  obtain ⟨c, s', h⟩ := gcAt2
  let B3 := B2.gcd (envS.gc 2)
  have hm : step B3.s (.mov 16 1) = .next (B3.s.set 16 (B3.s.reg 1)) := rfl
  refine ⟨_, _, _, on1 (.gcOn (F := ⟨0, body0.toList⟩) (o := ck) (B := B2) rfl fits rfl rfl c h (by decide) alive2.vl0 (by dk) (st_pre alive2)
    (.op (F := ⟨0, body0.toList⟩) (o := .mov 16 1) (B := B3) rfl fits rfl ⟨by unfold Op.ok; decide, rfl, by decide, nofun, nofun, nofun, nofun⟩ hm nofun (.ret (F := ⟨0, body0.toList⟩) rfl fits rfl rfl))), ?_, ?_, ?_, rfl, rfl⟩
  · decide
  · decide
  · show (envS.gc 2).ρ ((envS.gc 0).ρ (s1.reg 1)) = _; rw [DemoMv.v1]

/-- **The machine makes the cons, collects, collects again, and comes back with the cons in the space where it was made**, its words the same, the heap as the next collection asks. -/
theorem twice_run : GoesK env.kern code 0x400000 m0 [] (fun m' _ => m'.pc = back ∧ m'.sp = m0.sp ∧ ∃ x : Nat, m'.reg 0 = UInt64.ofNat (x + 1) ∧ Cell G m'.mem (m'.reg 24) x) := by
  obtain ⟨r, Kr, w, h, k16, k17, r16, r17, rm⟩ := whole
  refine (settled_returns (H := Hg) (l0 := []) settled placed (F := ⟨0, body0.toList⟩) rfl h (.inl (by dk)) DemoMv.entry (by dk) (L := [⟨0, 0, 0⟩]) rfl win0 rfl trivial rfl).mono ?_
  intro m' l' ⟨h1, h2, _, h4, h5, _⟩
  obtain ⟨x, g1, g⟩ := gc2
  refine ⟨h1.trans ((st_ok settled).gcod (b := 0xC0000) (by dk) _), h2, x, (h4 16 0 rfl (by decide) k16).trans (r16.trans g1), ?_⟩
  rw [h4 17 24 rfl (by decide) k17, r17]; exact g.agree (sp (.inl rfl)) fun x hx => (h5 x hx).trans (by rw [rm])

/-- Such a thread: threads have been started, it runs on CPU 2, and the space is that CPU's own; it collects it twice. -/
theorem twice_thread : let _ : Use.Md := ⟨true⟩; readZ DemoMv.g 0x10000FF8 4 = 1 ∧ useW DemoMv.g fs = ⟨0x22000000, 0x21000000, 2, 0x23000000⟩ ∧
    GoesK env.kern code 0x400000 m0 [] (fun m' _ => m'.pc = back ∧ m'.sp = m0.sp ∧ ∃ x : Nat, m'.reg 0 = UInt64.ofNat (x + 1) ∧ Cell G m'.mem (m'.reg 24) x) :=
  ⟨by decide +kernel, by decide +kernel, @twice_run ⟨true⟩⟩

end DemoTw
end A64proof
