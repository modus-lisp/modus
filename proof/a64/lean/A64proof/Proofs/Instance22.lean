import A64proof.Proofs.Instance18
import A64proof.Proofs.Instance21
import A64proof.Proofs.SettledOn

/-!
# A program that collects twice while another thread is stopped

The program is that of `Instance18.lean`, with two GC checks, each for more than a space holds; the process is that of `Instance21.lean`: the space is full to its end, there is a vector in the lock arena, and thread 1, that is stopped,
has the addresses of the vector and of the cons.  So the two go to the other space, and then back, where the vector now is behind the cons or before it, and no longer in the arena.
What a collection asks is shown once, of the start (`DemoFu.readyS1`), and that there is room, once, of the machine at the first call (`fitS1`); that all is ready at the second check, and that there is room, follows
(`alive2`, by `stopped_alv`).
-/
namespace A64proof
namespace DemoTs
open Mvmproof Gcr
open Demo (nil back)
open DemoSt (TR)
open DemoFu (G geo hG inG env m0 s0 K0 B0 B1 K1 s1 o1 mine okW rL readyS1)
open DemoTw (body0 ck)
attribute [local instance] anyLoc
local instance : Use.Md := ⟨false⟩

/-! ## The program, in memory -/

def code : List UInt32 := DemoTw.pw ++ UseS.code
def img : Img := { code := (blank code 256).toArray, base := 0x400000, fns := #[⟨0, DemoTw.ent0, DemoTw.ent0, body0, DemoTw.adr0, #[]⟩] }
theorem placed : Placed img.prog (blank code 256) 0x400000 img.ent img.obj img.adr img.cch := by
  have : Placed img.prog img.code.toList img.base img.ent img.obj img.adr img.cch := Img.placedB_sound (by dc)
  rwa [show img.code.toList = blank code 256 from Code.ofArray_toList _] at this
theorem coll : CollAtS code 0x400000 0x400400 := DemoSt.coll_of (pw := DemoTw.pw) (by dc)
theorem settled : Settled env code 0x400000 256 0x400400 := ⟨DemoFu.ok, coll.toCollAt, by dc, by decide⟩

abbrev F0 : Fn := ⟨0, body0.toList⟩
theorem fits : Fits 0 B0.stack.length 0x100000 := DemoFu.fits

/-! ## The spaces -/

/-- The heap is in one space or the other, the arena empty after the first collection. -/
abbrev Hg : Geo → UInt64 → Prop := fun G' tp => tp = 0 ∧ (G' = G ∨ G' = G.em ∨ G' = G.em.em)
/-- No collection is of a space that is the caller's alone. -/
abbrev No : Geo → UInt64 → Prop := fun _ _ => False
theorem both : Both No Hg 0 where
  own _ _ h := h.elim
  all := by
    rintro _ _ ⟨rfl, rfl | rfl | rfl⟩
    · exact ⟨rfl, rfl, .inr (.inl rfl)⟩
    · exact ⟨rfl, rfl, .inr (.inr rfl)⟩
    · exact ⟨rfl, rfl, .inr (.inl (Geo.em_em _))⟩
/-- The process, with the collections of the machine's own run. -/
noncomputable abbrev envS : Env := env.stX (either env No Hg code 0x400000 0x400400) code 0x400000 256 0x400400 m0 []

/-! ## What there is -/

/-- The cons is at `x`, the vector, which has it, at `v`, their words the same; and thread 1's two words, which are roots, point to them. -/
structure Two (G' : Geo) (M : Nat → UInt8) (va : UInt64) (x v : Nat) : Prop where
  ap : x + 16 ≤ v ∨ v + 1024 ≤ x
  top : x + 16 ≤ va.toNat
  car : read64 M (UInt64.ofNat x) = 84
  cdr : read64 M (UInt64.ofNat (x + 8)) = nil
  hdr : read64 M (UInt64.ofNat v) = 0x7D32
  elt : read64 M (UInt64.ofNat (v + 16)) = UInt64.ofNat (x + 1)
  stk : read64 M 0x25000000 = UInt64.ofNat (v + 9)
  val : read64 M 0x10200098 = UInt64.ofNat (x + 1)
  ic : Isp G' M (UInt64.ofNat (x + 1)) x true
  iv : Isp G' M (UInt64.ofNat (v + 9)) v false
  act : (othAt G' M 0).act 1
  r1 : (othAt G' M 0).RT 1 0x25000000
  r2 : (othAt G' M 0).RT 1 0x10200098

section
variable {G' : Geo} {PL : Nat → List Ob} {AL : List Ob} {M M' : Nat → UInt8} {va : UInt64} {x v : Nat}

theorem szv (h : Two G' M va x v) : szs M v false = 1024 := by unfold szs; rw [h.hdr]; decide

/-- So it is for whoever sees the program's bytes the same. -/
theorem Two.agree (r : ReadyS env G' PL AL M va 0) (h : Two G' M va x v) (hm : ∀ x : UInt64, env.O x → M' x.toNat = M x.toNat) : Two G' M' va x v := by
  have ho := r.ok
  have k : ∀ y, y < 2 ^ 64 → G'.H y ∨ G'.In y → M' y = M y := fun y l q => by have := hm _ (r.mine y q); rwa [Gcr.on l] at this
  have rd : ∀ a n : Nat, (∀ y, a ≤ y → y < a + n → G'.H y) → ∀ i, i + 8 ≤ n → read64 M' (UInt64.ofNat (a + i)) = read64 M (UInt64.ofNat (a + i)) := fun a n q i hi => by
    have l : ∀ y, G'.H y → y < 2 ^ 64 := fun y q => by have := (ho.cov y q).2; have := ho.bm.pe; omega
    have := l _ (q (a + i + 7) (by omega) (by omega))
    exact rd_agree (by omega) fun y y1 y2 => k y (by omega) (.inl (q y (by omega) (by omega)))
  have hi := r.kept.wf.hi
  have bl : ∀ {w y k n}, Isp G' M w y k → szs M y k = n → ∀ z, y ≤ z → z < y + n → G'.H z := fun {w y k n} s e z z1 z2 => by
    have a := (r.kept.at_ ⟨s.al, s.src, s.start, s.kind⟩).2.2; rw [e] at a
    unfold Geo.H; omega
  have bc := bl h.ic (n := 16) rfl
  have bv := bl h.iv (szv h)
  have lw : ∀ a : UInt64, a.toNat + 8 ≤ 0x30000000 → (∀ r ∈ TR, a.toNat + 8 ≤ r.1 ∨ r.2 ≤ a.toNat) → read64 M' a = read64 M a := fun a l t => rd_bytes (by omega) fun y hy => by
    have := hm _ (DemoFu.free l t hy.1 hy.2)
    rwa [Gcr.on (by have := hy.2; omega)] at this
  have sm := same_mem r hm
  have is : ∀ {w y k}, Isp G' M w y k → Isp G' M' w y k := fun {w y j} s => by
    have hh : G'.H y := s.src.elim .inl fun q => .inr (.inr q)
    have hb : ∀ j, Gcr.bitAt M' (G'.base j) G'.pb y = Gcr.bitAt M (G'.base j) G'.pb y := fun j => bitAt_agree j (ho.cov _ hh).1 (ho.cov _ hh).2 fun z hz =>
      k z (hz.elim (fun q => Nat.lt_trans q.2 ho.bm.b) fun q => Nat.lt_trans q.2 ho.bm.c) (.inr hz)
    exact ⟨s.eq, s.al, s.src, (hb false).trans s.start, (hb true).trans s.kind⟩
  exact ⟨h.ap, h.top, (rd x 16 bc 0 (by decide)).trans h.car, (rd x 16 bc 8 (by decide)).trans h.cdr, (rd v 1024 bv 0 (by decide)).trans h.hdr, (rd v 1024 bv 16 (by decide)).trans h.elt,
    (lw _ (by decide) (by decide)).trans h.stk, (lw _ (by decide) (by decide)).trans h.val, is h.ic, is h.iv, (sm.act (by decide)).mpr h.act, (sm.RT (by decide) h.act _).mpr h.r1, (sm.RT (by decide) h.act _).mpr h.r2⟩

/-- **What a collection does**: both go to the other space, and thread 1's words with them. -/
theorem two_swept {m1 m2 : A64proof.A} {t : UInt64} {ρ : UInt64 → UInt64} {q : Nat → Nat} {p : Nat} (A : AtGc env 0x400000 0x400400 M va 0 m1) (r : ReadyS env G' PL AL M va 0)
    (S : SweptS (rcxS env G' PL AL m1 M code 0x400000 0x400400 t) (acW M 0) m1 m2 ρ q p) (hs : ∀ y, G'.H y → 0x50000000 ≤ y ∧ y < 0x50002400) (h : Two G' M va x v) :
    ∃ x' v', ρ (UInt64.ofNat (x + 1)) = UInt64.ofNat (x' + 1) ∧ (G'.ts ≤ x' ∧ x' + 16 ≤ G'.te ∧ G'.ts ≤ v' ∧ v' + 1024 ≤ G'.te) ∧ Two G'.em m2.mem (m2.reg 24) x' v' := by
  have g := h.agree r A.heap
  have V := S.mv
  have p1 := s_oth A r (code := code) (t := t) (.inl ⟨1, by decide, h.act, h.r1⟩)
  have p2 := s_oth A r (code := code) (t := t) (.inl ⟨1, by decide, h.act, h.r2⟩)
  have Rv : Gcr.Reach G' m1.mem ((rcxS env G' PL AL m1 M code 0x400000 0x400400 t).KnS (acW M 0) m1) (UInt64.ofNat (v + 9)) := .kn (.inr ⟨_, p1, g.stk.symm⟩)
  have Rc : Gcr.Reach G' m1.mem ((rcxS env G' PL AL m1 M code 0x400000 0x400400 t).KnS (acW M 0) m1) (UInt64.ofNat (x + 1)) := .kn (.inr ⟨_, p2, g.val.symm⟩)
  have zv := szv g
  have zc : szs m1.mem x true = 16 := rfl
  have oc := V.obj _ _ _ Rc g.ic
  have ov := V.obj _ _ _ Rv g.iv
  have Pc := V.ptr _ _ _ Rc g.ic
  have Pv := V.ptr _ _ _ Rv g.iv
  have dj := V.inj _ _ _ _ _ _ Rc Rv g.ic g.iv (by have := g.ap; omega)
  rw [zc] at oc dj
  rw [zv] at ov dj
  have hi : p ≤ G'.te := S.kept.wf.hi
  have o1 : G'.ts ≤ q x ∧ q x + 16 ≤ p := ⟨oc.1, oc.2.1⟩
  have o2 : G'.ts ≤ q v ∧ q v + 1024 ≤ p := ⟨ov.1, ov.2.1⟩
  have non : ∀ {w : UInt64}, (w.toNat < 0x50000000 ∨ 0x60000000 ≤ w.toNat) → ρ w = w := fun {w} h => V.non _ fun y k q => by
    have e := q.eq; have q := hs y (Or.elim q.src .inl fun q => .inr (.inr q))
    have tk : tg k = 1 ∨ tg k = 9 := by cases k <;> simp [tg]
    omega
  have sw : Sw m1.mem v false 2 := .inr (by rw [g.hdr]; decide)
  have nw : ¬ Sw m1.mem v false 0 := fun h => h.elim nofun fun h => absurd h.2.1 (by decide)
  have sm := s_same A r S
  have w1 : read64 m2.mem 0x25000000 = _ := (S.rt _ p1).trans ((congrArg ρ g.stk).trans (of_n Pv.eq))
  have w2 : read64 m2.mem 0x10200098 = _ := (S.rt _ p2).trans ((congrArg ρ g.val).trans (of_n Pc.eq))
  have ec : ρ (UInt64.ofNat (x + 1)) = UInt64.ofNat (q x + 1) := of_n Pc.eq
  have ev : ρ (UInt64.ofNat (v + 9)) = UInt64.ofNat (q v + 9) := of_n Pv.eq
  refine ⟨q x, q v, ec, ⟨o1.1, by omega, o2.1, by omega⟩, dj, by rw [S.x24]; exact o1.2, ?_, ?_, ?_, ?_, w1, w2, ?_, ?_, (sm.act (by decide)).mpr h.act, (sm.RT (by decide) h.act _).mpr h.r1, (sm.RT (by decide) h.act _).mpr h.r2⟩
  · have := (oc.2.2.2 0 (by decide)).1 (.inl rfl)
    rw [show x + 8 * 0 = x from rfl, g.car, non (.inl (by decide))] at this; exact this
  · have := (oc.2.2.2 1 (by decide)).1 (.inl rfl)
    rw [show x + 8 * 1 = x + 8 from rfl, g.cdr, non (.inr (by decide))] at this; exact this
  · have := (ov.2.2.2 0 (by decide)).2 nw
    rw [show v + 8 * 0 = v from rfl, g.hdr] at this; exact this
  · have := (ov.2.2.2 2 (by decide)).1 sw
    rw [show v + 8 * 2 = v + 16 from rfl, g.elt] at this; exact this.trans ec
  · rw [← ec]; exact ⟨Pc.eq, Pc.al, .inl ⟨o1.1, Nat.lt_of_lt_of_le (by omega) hi⟩, Pc.start, Pc.kind⟩
  · rw [← ev]; exact ⟨Pv.eq, Pv.al, .inl ⟨o2.1, Nat.lt_of_lt_of_le (by omega) hi⟩, Pv.start, Pv.kind⟩
end

/-! ## Up to the first check -/

theorem k1718 : K1 17 = false ∧ K1 18 = false := by decide
theorem gcAt1 {E : Env} : Can E K1 B1.s ck ∧ ∃ s', step B1.s ck = .gc s' :=
  ⟨DemoTw.can k1718 (by rw [show B1.s.reg 17 = _ from DemoFu.va1]; decide) (by rw [show B1.s.reg 18 = _ from DemoFu.vl1]; decide),
    DemoTw.noroom (by rw [show B1.s.reg 18 = _ from DemoFu.vl1, show B1.s.reg 17 = _ from DemoFu.va1]; decide) (by rw [show B1.s.reg 17 = _ from DemoFu.va1]; decide) (by rw [show B1.s.reg 18 = _ from DemoFu.vl1]; decide)⟩
/-- The cons is made. -/
theorem first {R : End} (h : Runs envS img.prog 0 1 0x100000 B1 K1 R) : Runs envS img.prog 0 0 0x100000 B0 K0 R := by
  refine .opM (F := F0) (o := o1) rfl fits rfl rfl (fun x h => ?_) ⟨DemoFu.k1, by decide, by decide, ?_, ?_, fun _ => ⟨rfl, by dc, ?_⟩, fun h => absurd h (by decide)⟩ DemoFu.st1 h
  · obtain ⟨cfg, hc, -, rfl⟩ := h
    have : 0x58000000 ≤ (A64proof.bitAt DemoFu.g cfg 0x50000FF0).toNat ∧ _ := DemoFu.at0 cfg hc
    have o : env.O (A64proof.bitAt DemoFu.g cfg 0x50000FF0) := DemoFu.own (by omega) (by omega)
    exact o
  · intro p hp; cases hp
  · intro p hp i hi
    have : p = (0x50000FF0, 16) := by simpa [Mvmproof.writes, show B0.s.reg 17 = 0x50000FF0 from rfl, o1] using hp
    subst this; exact DemoFu.fresh i hi
  · exact fun j hj => DemoFu.fresh j hj
theorem before1 : Runs envS img.prog 0 0 0x100000 B0 K0 (.coll s1 K1 [] [] (Held 0 K1 B1 false)) := by
  obtain ⟨c, s', h⟩ := gcAt1 (E := envS)
  exact first (.gc (F := F0) (o := ck) (B := B1) rfl fits rfl rfl c h)

/-- The machine at the first call. -/
def run1 : Option (A × List KEv) := runK env.kern (blank code 256) 0x400000 61 (m0, [])
def mc : A := match run1 with | some s => s.1 | none => m0
theorem run_mc : runK env.kern (blank code 256) 0x400000 61 (m0, []) = some (mc, []) := by
  have a : run1.isSome = true := by dc
  have b : (run1.map fun s => s.2.length) = some 0 := by dc
  show run1 = _
  unfold mc
  cases e : run1 with
  | none => rw [e] at a; cases a
  | some s =>
    rw [e] at b
    have b := List.length_eq_zero_iff.mp (Option.some.inj b)
    show some s = some (s.1, []); rw [← b]
theorem mc_pc : mc.pc = 0x400400 := by dc
theorem mc_sp : mc.sp = 0x400FFF40 := by dc
theorem mc_reg : ∀ i, i < 28 → okW (mc.reg (frO.getD i 0)) = true := by dc
theorem mc_stk : ∀ i, i < 62 → okW (read64 mc.mem (UInt64.ofNat (0x400FFF40 - 304 + 8 * i))) = true := by dc
theorem mc_oth : ∀ c ∈ rL, okW (read64 mc.mem (UInt64.ofNat c)) = true := by dc
/-- There is room for what counts: this is asked here only. -/
theorem fitS1 : FitS env G (fun _ => []) [] s1.mem (s1.reg 17) 0 mc := by
  obtain ⟨h1, h2, -, -, -⟩ := DemoFu.fitS1
  refine ⟨h1, h2, fun c hc x k q => ?_, fun i hi x k q => ?_, fun i _ lt x k q => ?_⟩
  · exact okW.live (mc_oth c (hc.elim (fun h => List.mem_append_left _ (DemoFu.rw1 h)) fun h => List.mem_append_right _ (DemoFu.oth h))) q
  · exact okW.live (mc_reg i hi) q
  · rw [mc_sp] at lt q
    have lt : 0x400FFF40 - 304 + 8 * i < 0x40100000 := lt
    exact okW.live (mc_stk i (by omega)) q
theorem preS1 : (envS.gc 0).pre s1.mem (s1.reg 17) (tpOf env []) := pre_first settled run_mc mc_pc fun h => .inr (fitS1.pre readyS1 ⟨rfl, .inl rfl⟩ h)

theorem two1 : Two G s1.mem (s1.reg 17) 0x50000FF0 0x50002000 :=
  ⟨by decide, by rw [DemoFu.va1]; decide, by dc, by dc, by dc, by dc, by dc, by dc, DemoFu.ic, DemoFu.iv, by dc, .inl ⟨0, by dc, by dc⟩, .inr (.inl ⟨0, by dc, by dc⟩)⟩

/-- **The first collection** takes them to the other space. -/
theorem gc0 : ∃ PL AL x v, (envS.gc 0).ρ 0x50000FF1 = UInt64.ofNat (x + 1) ∧ 0x50001000 ≤ x ∧ Two G.em (envS.gc 0).mem (envS.gc 0).va x v ∧ ReadyS env G.em PL AL (envS.gc 0).mem (envS.gc 0).va 0 := by
  obtain ⟨m1, m2, M1, va, tp1, G', PL, AL, t, ρ, q, p, N1, N2, T, y, ⟨rfl, hg⟩, r, S, -, e⟩ := stopped_gc (H := No) (HS := Hg) (l0 := []) settled coll placed (F := F0) rfl before1 (by decide) (by decide) (by rw [DemoFu.vl1]; decide) preS1 readyS1 (.inl (by dc))
    DemoFu.entry (by dc) (L := [⟨0, 0, 0⟩]) rfl DemoFu.win0 rfl trivial rfl (by dc)
  have e : envS.gc 0 = _ := e
  have c := two1.agree readyS1 (M' := M1) fun x hx => (y.heap x hx).symm.trans (T.heap x hx)
  have a : va = s1.reg 17 := y.r24.symm.trans (T.regs 17 24 rfl (by decide))
  subst a
  obtain rfl : G' = G := by
    -- the arena is in use
    have q := (readyS1.mach (M' := M1) fun x hx => (y.heap x hx).symm.trans (T.heap x hx)).ar
    have q' := r.ar
    have n : ¬ G'.lb = 0x50002000 := fun e => by
      split at q
      · rename_i u; rw [ite_eq_left u, e] at q'; exact absurd (q'.1.2.symm.trans q.1.2) (by decide)
      · exact absurd q (by decide)
    rcases hg with rfl | rfl | rfl
    · rfl
    · exact absurd rfl n
    · exact absurd rfl n
  rw [e]
  obtain ⟨x', v', h1, h2, h3⟩ := two_swept y r S (fun y h => by have := hG h; omega) c
  exact ⟨_, _, x', v', h1, h2.1, h3, r.swept y S⟩

/-! ## Up to the second -/

/-- After the first. -/
noncomputable def B2 : Act := B1.gcd (envS.gc 0)
/-- **All is ready for the second**, with room: that follows from what was shown of the first. -/
theorem alive2 : AliveS env Hg B2.s.mem (B2.s.reg 17) (B2.s.reg 18) 0 :=
  (stopped_alv (H := No) (HS := Hg) (l0 := []) both settled coll placed (F := F0) rfl before1 (by decide) (by decide) (by rw [DemoFu.vl1]; decide) preS1 (.inl (by dc)) DemoFu.entry (by dc) (L := [⟨0, 0, 0⟩]) rfl DemoFu.win0 rfl trivial rfl
    (by dc)).elim (fun ⟨_, f, _⟩ => f.elim) id
/-- A check for 4096 bytes finds no room. -/
theorem fu2 : (B2.s.reg 18).toNat ≤ (B2.s.reg 17).toNat + 4096 ∧ (B2.s.reg 17).toNat ≤ 0x50002000 ∧ (B2.s.reg 18).toNat ≤ 0x50002000 := by
  obtain ⟨G', _, _, ⟨-, hg⟩, r, l, -⟩ := alive2
  have a : G'.hi = G'.lo + 4096 ∧ G'.hi ≤ 0x50002000 := by rcases hg with rfl | rfl | rfl <;> decide
  have := r.kept.lo; have := r.kept.wf.hi; have := l.1; omega
theorem gcAt2 : Can envS K1 B2.s ck ∧ ∃ s', step B2.s ck = .gc s' := ⟨DemoTw.can k1718 fu2.2.1 fu2.2.2, DemoTw.noroom fu2.1 fu2.2.1 fu2.2.2⟩
theorem on1 {R : End} (h : Runs envS img.prog 0 2 0x100000 B2 K1 R) : Runs envS img.prog 0 0 0x100000 B0 K0 (R.aft 0) := by
  obtain ⟨c, s', q⟩ := gcAt1 (E := envS)
  exact first (.gcOn (F := F0) (o := ck) (B := B1) rfl fits rfl rfl c q (by decide) (by rw [show B1.s.reg 18 = _ from DemoFu.vl1]; decide) (by dc) preS1 h)
theorem before2 : Runs envS img.prog 0 0 0x100000 B0 K0 (.coll B2.s K1 B2.w [0] (Held 0 K1 B2 false)) := by
  obtain ⟨c, s', h⟩ := gcAt2
  exact on1 (.gc (F := F0) (o := ck) (B := B2) rfl fits rfl rfl c h)
theorem pre2 : (envS.gc 2).pre B2.s.mem (B2.s.reg 17) 0 := alv_pre (H := No) (HS := Hg) (.inr alive2)

/-- **The second** takes them back. -/
theorem gc2 : ∃ PL AL x v, (envS.gc 2).ρ ((envS.gc 0).ρ 0x50000FF1) = UInt64.ofNat (x + 1) ∧ (0x50000000 ≤ x ∧ x + 16 ≤ 0x50001000 ∧ 0x50000000 ≤ v ∧ v + 1024 ≤ 0x50001000) ∧
    Two G.em.em (envS.gc 2).mem (envS.gc 2).va x v ∧ ReadyS env G.em.em PL AL (envS.gc 2).mem (envS.gc 2).va 0 ∧ read64 (envS.gc 2).mem 0x10000FC8 = 0 := by
  obtain ⟨PL0, AL0, x, v, e0, -, c0, r0⟩ := gc0
  obtain ⟨m1, m2, M1, va, tp1, G', PL, AL, t, ρ, q, p, N1, N2, T, y, ⟨rfl, hg⟩, r, S, -, e⟩ := stopped_gc (H := No) (HS := Hg) (l0 := []) settled coll placed (F := F0) rfl before2 (by decide) (by decide) alive2.vl0 pre2 (G' := G.em) (PL' := PL0) (AL' := AL0) r0
    (.inl (by dc)) DemoFu.entry (by dc) (L := [⟨0, 0, 0⟩]) rfl DemoFu.win0 rfl trivial rfl (by dc)
  have e : envS.gc 2 = _ := e
  have hm : ∀ x : UInt64, env.O x → M1 x.toNat = (envS.gc 0).mem x.toNat := fun x hx => (y.heap x hx).symm.trans (T.heap x hx)
  have c := c0.agree r0 hm
  obtain rfl : va = (envS.gc 0).va := y.r24.symm.trans (T.regs 17 24 rfl (by decide))
  obtain rfl : G' = G.em := by
    -- by the word that says where the space begins
    have q : G'.lo = 0x50001000 := r.lo.symm.trans (r0.mach hm).lo
    rcases hg with rfl | rfl | rfl
    · exact absurd q (by decide)
    · rfl
    · exact absurd q (by decide)
  rw [e, e0]
  obtain ⟨x', v', h1, h2, h3⟩ := two_swept y r S (fun y h => by have := hG (Geo.em_H h); omega) c
  exact ⟨_, _, x', v', h1, h2, h3, r.swept y S, S.flag⟩

/-! ## The whole run -/

theorem whole : ∃ r Kr w, Runs envS img.prog 0 0 0x100000 B0 K0 (.ret r Kr w [0, 2]) ∧ Kr 16 = false ∧ r.reg 16 = (envS.gc 2).ρ ((envS.gc 0).ρ 0x50000FF1) ∧ r.mem = (envS.gc 2).mem := by
  obtain ⟨c, s', h⟩ := gcAt2
  let B3 := B2.gcd (envS.gc 2)
  have hm : step B3.s (.mov 16 1) = .next (B3.s.set 16 (B3.s.reg 1)) := rfl
  refine ⟨_, _, _, on1 (.gcOn (F := F0) (o := ck) (B := B2) rfl fits rfl rfl c h (by decide) alive2.vl0 (by dc) pre2
    (.op (F := F0) (o := .mov 16 1) (B := B3) rfl fits rfl ⟨by unfold Op.ok; decide, rfl, by decide, nofun, nofun, nofun, nofun⟩ hm nofun (.ret (F := F0) rfl fits rfl rfl))), ?_, ?_, rfl⟩
  · decide
  · show (envS.gc 2).ρ ((envS.gc 0).ρ (s1.reg 1)) = _; rw [DemoFu.v1]

/-- **The first thread collects twice while thread 1 is stopped**, and comes back with the cons in the space where it was made, its words the same.  The vector, that began in the arena, is there too and has the cons; thread 1's words point to
where the two are now, and it may go on. -/
theorem twice_run : GoesK env.kern code 0x400000 m0 [] (fun m' _ => m'.pc = back ∧ m'.sp = m0.sp ∧ ∃ x v : Nat, m'.reg 0 = UInt64.ofNat (x + 1) ∧
    (0x50000000 ≤ x ∧ x + 16 ≤ 0x50001000 ∧ 0x50000000 ≤ v ∧ v + 1024 ≤ 0x50001000) ∧ (∃ va, Two G.em.em m'.mem va x v) ∧ read64 m'.mem 0x10000FC8 = 0) := by
  obtain ⟨r, Kr, w, h, k16, r16, rm⟩ := whole
  refine (stopped_returns (H := No) (HS := Hg) (l0 := []) settled coll placed (F := F0) rfl h (.inl (by dc)) DemoFu.entry (by dc) (L := [⟨0, 0, 0⟩]) rfl DemoFu.win0 rfl trivial rfl).mono ?_
  intro m' l' ⟨h1, h2, _, h4, h5, _⟩
  obtain ⟨_, _, x, v, g1, g2, g3, g4, g5⟩ := gc2
  have hm : ∀ x : UInt64, env.O x → m'.mem x.toNat = (envS.gc 2).mem x.toNat := fun x hx => (h5 x hx).trans (by rw [rm])
  refine ⟨h1.trans ((stX_ok (either_does settled coll)).gcod (b := 0xC0000) (by dc) _), h2, x, v, (h4 16 0 rfl (by decide) k16).trans (r16.trans g1), g2, ⟨_, g3.agree g4 hm⟩, ?_⟩
  refine (rd_bytes (by decide) fun y hy => ?_).trans g5
  have := hm _ (DemoFu.free (a := 0x10000FC8) (by decide) (by decide) hy.1 hy.2)
  rwa [Gcr.on (by have := hy.2; have : (0x10000FC8 : UInt64).toNat = 0x10000FC8 := rfl; omega)] at this

end DemoTs
end A64proof
