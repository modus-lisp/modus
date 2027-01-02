import Mvmproof.Proofs.Real
import Mvmproof.Proofs.CoPast

/-!
# The collections of the coroutines

What the collector's proof asks of a call (`Called`), from what the coroutines keep (`Sys.Chk`): the marks, which registers point to objects, that the waiting stacks are in the table it goes by, that it looks at the running
stack and at those up to their tops.
`Held` is the rest, which the coroutines' invariant does not speak of: the collector's own words, where its things are, what the thread's record says.
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Gcp

variable {ι : Type} [DecidableEq ι]

/-- No pointer to where objects live. -/
def Npt (H : UInt64 → Prop) (w : UInt64) : Prop := (w &&& 15 = 1 → ¬ H (w - 1)) ∧ (w &&& 15 = 9 → ¬ H (w - 9))

/-- What is so of the collector's words when stack `i` calls it at `m0`. -/
structure Held (S : Sys ι) (C : Rcx) (i : ι) (m0 : X) : Prop where
  /-- its own: threads are used but no other runs, nobody collects, objects are taken from the arena, the heap is one it can go through -/
  all : ∃ s0, C.All s0
  fin : C.Fin
  stk : C.G.Stk C.M0 C.sp 15
  ent : Ent C m0
  /-- objects live in the two spaces and the arena; the bitmaps, the table of the coroutines are the ones the coroutines go by -/
  h : ∀ y : UInt64, C.G.H y.toNat → S.Hb y
  bm : C.G.toBm = S.G.bm
  ct : C.ct = shrW (S.G.c + 10240) 1
  big : 65536 ≤ C.G.hi - C.G.lo ∧ C.G.te < 2 ^ 61
  /-- GS is the thread's; the region's word for a stack pointer is 0: the collector is to go by its own -/
  gs : m0.gs = S.gs
  own : C.r (rgn C.M0 + 40) = 0
  /-- the frame is not the program's, and on no other stack; what is of a stack from its top on (a coroutine's first word, where the return address would be) points to nothing, and the collector leaves it alone -/
  fr : C.bp.toNat + 104 ≤ S.Y.hi i ∧ ∀ c, C.bp.toNat ≤ c → c < C.bp.toNat + 104 → ¬ S.Y.O (UInt64.ofNat c) ∧ ∀ j, j ≠ i → ¬ S.Y.stk j (UInt64.ofNat c)
  last : ∀ j c, c % 8 = 0 → S.Y.lo j ≤ c → (S.G.top (S.id j)).toNat ≤ c → c < S.Y.hi j → C.Nul S.Hb m0 c
  /-- there are the words above the outermost frames -/
  tp : ∀ j, S.Y.lo j ≤ S.Y.tp j ∧ (S.G.top (S.id j)).toNat ≤ S.Y.tp j
  /-- no code address looks like a pointer to an object -/
  ra : ∀ w, S.Y.ra w ∨ w = UInt64.ofNat (m0.rip + 5) → Npt S.Hb w
  /-- what the collector writes is none of the handler frames, nor of what else the program knows, but for the word that stops the threads, which it clears again -/
  win : ∀ y : UInt64, (S.Y.win i y ∨ ∃ j, S.Y.hk j y) → C.Quiet y.toNat ∧ C.Unw y.toNat
  rest : ∀ y : UInt64, S.Y.O y → (∀ k, ¬ CcW (S.Y.fs k) y) → ¬ S.Hb y → ¬ S.Ch y → (C.Quiet y.toNat ∧ C.Unw y.toNat) ∨ Flag y.toNat
  /-- marks are where objects are -/
  src : ∀ x k, Gcp.Mo C.G.toBm m0.mem x k → C.G.F x

section
variable {S : Sys ι} {C : Rcx} {i : ι} {m0 : X} {r : Roots} {M : Nat → UInt8} {b : Bases}

theorem Npt.ptr {H : UInt64 → Prop} {o : Obj} {w : UInt64} (h : Npt H w) (ho : ∀ k y, o k y → H y) : ¬ PtrC o w ∧ ¬ PtrO o w := ⟨fun q => h.1 q.1 (ho _ _ q.2), fun q => h.2 q.1 (ho _ _ q.2)⟩
theorem Npt.low {H : UInt64 → Prop} {w : UInt64} (h : w.toNat % 8 = 0) : Npt H w := by
  constructor <;> intro q <;> · have := congrArg UInt64.toNat q; rw [Mvmproof.and15] at this; simp only [UInt64.reduceToNat] at this; omega

/-- What the program knows that no collection writes is as at the call when the first root is looked at. -/
theorem Held.same (H : Held S C i m0) {y : UInt64} (h1 : S.Y.O y) (h2 : ∀ k, ¬ CcW (S.Y.fs k) y) (h3 : ¬ S.Hb y) (h4 : ¬ S.Ch y) (h5 : ¬ Flag y.toNat) : C.M0 y.toNat = m0.mem y.toNat := by
  obtain ⟨s0, hC⟩ := H.all
  obtain ⟨q, u⟩ := (H.rest y h1 h2 h3 h4).resolve_right h5
  exact H.ent.kept H.fin hC.ok q.st (frame_out H.fin q.d) u

/-- A word all of them count on, and that no collection writes, is as they know it. -/
theorem Held.wd (H : Held S C i m0) (h2 : ∀ x, S.Y.O x → m0.mem x.toNat = M x.toNat) {W : ι → UInt64 → Prop} {κ : Nat → Ans} {a v : UInt64} (w : ∀ k, Wd (S.Y.env i κ) (W k) (S.Y.fs k) M a 8 v)
    (f : Fix S.Hb S.Ch a 8) (n : Ap 0x10000FC8 a) (l : a.toNat + 8 ≤ 2 ^ 64) : C.r a = v := by
  refine Eq.trans ?_ (w i).2
  rw [readZ_8]
  refine read64_agree fun k hk => ?_
  have o := Lay.env_O.mp ((w i).1 k hk).1
  have nf : ¬ Flag (a + k.toUInt64).toNat := fun q => by
    have b := Bw.of l hk
    have n : 0x10000FC8 + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ 0x10000FC8 := n
    unfold Bw at b; unfold Flag at q; omega
  exact (H.same o (fun k' => ((w k').1 k hk).2.1) (f k hk).1 (f k hk).2 nf).trans (h2 _ o)

/-- **The coroutines keep what the collector's proof asks for.** -/
theorem Held.called (H : Held S C i m0) (hS : S.Ok) (hY : S.Y.Ok) (g : S.gc = true) (ck : S.Chk i r M) (hE : EvOk S.Y.O (S.Y.stk i) (S.Y.fs i) (S.Y.V i) (.gc r M b) (.gc m0)) :
    Called C S.Y i S.Hb S.Ch m0 := by
  obtain ⟨s0, hC⟩ := H.all
  have ho := hC.ok
  obtain ⟨e, va, vl, hT, al, cu, -, r12, r14, r15⟩ := ck
  obtain ⟨e1, e2, -, e4, -⟩ := hE
  let κ : Nat → Ans := fun _ => S.Y.nilA i
  have ga := fun k => al.1 k i κ
  -- the words the switches write
  have rd : ∀ {a : UInt64}, In8 (fun y => S.V0 y ∧ ¬ S.Ch y) a → C.r a = readZ m0.mem a 8 := fun {a} h => by
    rw [readZ_8]
    refine read64_agree fun k hk => ?_
    obtain ⟨v, n⟩ := h k hk
    refine H.same (hS.O0 v).1 (hS.O0 v).2 (fun q => (hS.hb q).2.2.1 v) n fun q => ?_
    have e : a + k.toUInt64 = stopFlag + ((a + k.toUInt64).toNat - 0x10000FC8).toUInt64 := by
      refine UInt64.toNat_inj.mp ?_
      have t : ((a + k.toUInt64).toNat - 0x10000FC8).toUInt64.toNat = (a + k.toUInt64).toNat - 0x10000FC8 := toU (by unfold Flag at q; omega)
      rw [UInt64.toNat_add stopFlag, t, show stopFlag.toNat = 0x10000FC8 from rfl]; unfold Flag at q; omega
    have w := ((ga i).gi.tab.stop.1 _ (by unfold Flag at q; omega : (a + k.toUInt64).toNat - 0x10000FC8 < 8)).2.2
    rw [← e] at w
    exact w (hT.VW (j := i) (.inl v))
  -- this thread's word for its stack's top
  have tpk : ∀ k, (S.G.top (S.id k)).toNat < 2 ^ 48 := fun k => ((ga i).gi.top _ (hS.id k).1 (hS.id k).2).2
  have rtop : C.r (C.r (C.bp + 18446744073709551568) + 120) = S.G.top (S.id i) := by
    have pg := H.wd e2 (fun k => (ga k).gi.pg.1) ((hS.st i).low (268438952, 8) (by simp [lowW])) (by decide) (by decide)
    have me : C.me = 0 := by
      have g : C.z.2.1 = S.gs := by rw [← H.ent.sg]; exact H.gs
      unfold Rcx.me; rw [g]
      have gg : C.G.gs = S.gs := ho.gs.symm.trans g
      have ap := H.fin.ap 6 (nW_i Hosted.no (by decide)) (C.G.gs + 16) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have l := ho.ok.gsl
      rw [gg] at ap l
      exact H.wd e2 (fun k => (ga k).cpu.2) (hS.st i).gs ap (by rw [UInt64.toNat_add]; show (_ + 16) % 2 ^ 64 + 8 ≤ _; omega)
    have ea : C.r (C.bp + 18446744073709551568) = C.me <<< 6 + C.tb + 256 := H.ent.em.v 16 (by decide)
    have pn : S.G.pg.toNat % 2 = 0 ∧ 0 < S.G.pg.toNat ∧ S.G.pg.toNat < 2 ^ 48 := (ga i).gi.pg.2
    have ad : C.r (C.bp + 18446744073709551568) + 120 = S.G.rtop := by
      rw [ea, me, H.fin.tb Hosted.no, show C.r 0x10000DA8 = shrW S.G.pg 1 from pg]
      refine UInt64.toNat_inj.mp ?_
      have e0 : (shrW S.G.pg 1).toNat = S.G.pg.toNat / 2 := nt_shr1 _
      unfold Gc.rtop
      rw [nt_shr1, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, e0]
      simp only [UInt64.reduceToNat, show ((0 : UInt64) <<< 6).toNat = 0 from rfl]
      omega
    rw [ad, rd hS.sw0.rtop, readZ_8, read64_agree fun k hk => e2 _ (hS.O0 (hS.sw0.rtop k hk).1).1, ← readZ_8]
    exact cu.2.1.trans (hlf (by have := tpk i; omega))
  have s0e : s0 = C.bp := by have := hC.a.s0; rwa [if_pos H.own] at this
  have frm : C.bp.toNat % 8 = 0 ∧ C.bp.toNat + 104 < 2 ^ 64 := by
    have := ho.rt _ (H.fin.fr 0 (by decide)); have := ho.rt _ (H.fin.fr 12 (by decide)); omega
  have ob : ∀ k y, C.ob S.Hb m0.mem k y → S.Hb y := fun _ _ q => q.1
  have inB : ∀ {y : UInt64}, C.G.In y.toNat → S.Bb y := fun h => by show Gcp.Bm.In S.G.bm _; rw [← H.bm]; exact h
  -- the frame is not the program's
  have onS : ∀ c, C.bp.toNat ≤ c → c < C.bp.toNat + 104 → ¬ S.Y.O (UInt64.ofNat c) := fun c h1 h2 q =>
    (H.fr.2 c h1 h2).1 q
  exact
    { ok := hY
      h := H.h
      ho := fun y hy => (hS.hb hy).1
      lo := fun b hb k hk => (hS.rt b hb k hk).1
      fr := H.fr
      np := fun p hp => by
        refine Npt.ptr (H := S.Hb) ?_ ob
        rcases hp with rfl | rfl | rfl | rfl
        · refine Npt.low ?_
          rw [H.ent.rsp, UInt64.toNat_add]; show (_ + 104) % 2 ^ 64 % 8 = 0; omega
        · refine Npt.low ?_
          rw [(e1 12 va r12).2]; have := al.2.al; omega
        · refine Npt.low ?_
          rw [(e1 14 vl r14).2]; exact al.2.l8
        · rw [(e1 15 _ r15).2]
          exact ⟨fun _ h => (hS.hb h).2.2.2.2.1 rfl, fun h => absurd h (by decide)⟩
      ra := fun w hw => (H.ra w hw).ptr ob
      st := fun j w h q => (hS.hb q).1 (.inr ⟨j, .inl h⟩)
      own := fun c h1 h2 h3 => by
        by_cases t : c < (S.G.top (S.id i)).toNat
        · exact .inl ((hC.rt c).mpr (.inl (.inl ⟨(c - C.bp.toNat) / 8, by rw [s0e]; omega, by rw [sE_h, rtop]; exact t⟩)))
        · exact .inr (H.last i c h1 (by have := e4.1; rw [H.ent.rsp, UInt64.toNat_add] at this; have : S.Y.lo i ≤ (C.bp.toNat + 104) % 2 ^ 64 := this; omega) (by omega) h3)
      par := fun j hj s hs c h1 h2 h3 => by
        have ix := hS.id j
        obtain ⟨-, -, -, -, -, -, -, ⟨a0⟩, ⟨a1⟩, ⟨a2⟩, -⟩ := cpAt hS.ctl ix
        have hc := hS.ctl
        rw [hS.par] at hs
        unfold parOf at hs
        split at hs
        · rename_i q
          obtain rfl := Option.some.inj hs
          obtain ⟨sf, sc⟩ := hS.sw0.scan _ ix
          by_cases t : (S.G.top (S.id j)).toNat ≤ c
          · exact .inr (H.last j c h1 (by have := q.2.2.1; omega) t h3)
          have ctn : C.ct.toNat = S.G.c.toNat / 2 + 5120 := by
            rw [H.ct, nt_shr1, nt_add (by show _ + 10240 < _; omega)]; show (_ + 10240) / 2 = _; omega
          have i64 : (S.id j).toNat / 2 < 64 := by have := ix.2; omega
          have en : (C.ct + UInt64.ofNat (48 * ((S.id j).toNat / 2))).toNat = S.G.c.toNat / 2 + 48 * ((S.id j).toNat / 2) + 5120 := by
            rw [UInt64.toNat_add, on (by omega), ctn]; omega
          have f0 : C.ct + UInt64.ofNat (48 * ((S.id j).toNat / 2)) = S.fl j := UInt64.toNat_inj.mp (en.trans a0.symm)
          have f1 : C.ct + UInt64.ofNat (48 * ((S.id j).toNat / 2)) + 8 = S.ss j := UInt64.toNat_inj.mp (by
            rw [UInt64.toNat_add, en]; show (_ + 8) % 2 ^ 64 = (shrW _ 1).toNat; rw [a1]; omega)
          have f2 : C.ct + UInt64.ofNat (48 * ((S.id j).toNat / 2)) + 16 = S.tp j := UInt64.toNat_inj.mp (by
            rw [UInt64.toNat_add, en]; show (_ + 16) % 2 ^ 64 = (shrW _ 1).toNat; rw [a2]; omega)
          refine .inl ((hC.rt c).mpr (.inr ⟨Hosted.no, .inr ⟨fun q => ?_, _, i64, ?_, .inl ⟨(c - (readZ m0.mem (S.ss j) 8).toNat) / 8, ?_, ?_⟩⟩⟩))
          · rw [q] at ctn; have : (0 : UInt64).toNat = 0 := rfl; omega
          · rw [f0, rd (a := S.fl j) sf, q.1]; decide
          · rw [f1, rd (a := S.ss j) (sc 16 (by simp))]; omega
          · rw [f2, rd (a := S.tp j) (sc 32 (by simp)), q.2.2.2]; omega
        · cases hs
      tw := fun j _ q hq _ => H.last j _ hq.1 (by have := (H.tp j).1; have := hq.2.1; omega) (by have := (H.tp j).2; have := hq.2.1; omega) (by have := hq.2.2; omega)
      rts := fun b hb => by
        have fx : b.toNat % 8 = 0 ∧ ∃ q ∈ fixR, b.toNat = q.2 := by
          have hb := hb
          simp only [Rts, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact ⟨by decide, (208, 0x10000080), by decide, rfl⟩
          · exact ⟨by decide, (163, 0x10000FA0), by decide, rfl⟩
          · exact ⟨by decide, (178, 0x10000FB0), by decide, rfl⟩
        refine ⟨(hC.rt _).mpr (.inl (.inr (.inl fx.2))), Classical.byContradiction fun q => ?_⟩
        have := (hS.rt b (List.mem_append_left _ hb) 0 (by decide)).1
        rw [show b + (0 : Nat).toUInt64 = b from UInt64.add_zero b] at this
        exact onS b.toNat (by omega) (by omega) (by rw [UInt64.ofNat_toNat]; exact this)
      win := fun y h => ⟨fun q => (hS.hb q).1 (.inr (h.elim (fun h => ⟨i, .inr h⟩) fun ⟨j, h⟩ => ⟨j, .inr h.1⟩)), .inl (H.win y h)⟩
      rest := H.rest
      bo := fun y hy => (hS.bb (inB hy)).2.2.2.1
      co := fun b hb k hk => (hS.cfg0 b hb k hk).1
      mks := by
        have q := (al.2.mks g).mks.obs
        rw [show (S.at e).G.bm = C.G.toBm from H.bm.symm] at q
        refine (q.keep ho.ok.bm (fun b hb => read64_agree fun k hk => e2 _ (hS.cfg0 b hb k hk).1) fun y hy => ?_).self
        have t := on (ho.ok.bm.in64 hy)
        have := e2 (UInt64.ofNat y) (hS.bb (inB (by rw [t]; exact hy))).2.2.2.1
        rwa [t] at this
      src := H.src
      hd := fun x k h => by
        have q := (al.2.mks g).mks
        rw [show (S.at e).G.bm = C.G.toBm from H.bm.symm] at q
        have bme : ∀ y, C.G.In y → m0.mem y = M y := fun y hy => by
          have t := on (ho.ok.bm.in64 hy)
          have := e2 (UInt64.ofNat y) (hS.bb (inB (by rw [t]; exact hy))).2.2.2.1
          rwa [t] at this
        have s := H.src x k h
        have := ho.ok.al; have := ho.ok.lim; have := h.1.1
        have e : Mvmproof.read64 m0.mem (UInt64.ofNat x) = Mvmproof.read64 M (UInt64.ofNat x) := by
          unfold Geo.F at s
          refine rd_agree (by omega) fun b h1 h2 => ?_
          have hb : C.G.H b := by unfold Geo.H; omega
          have t := on (a := b) (by omega)
          have := e2 (UInt64.ofNat b) (hS.hb (H.h _ (by rw [t]; exact hb))).1; rwa [t] at this
        rw [e]; exact q.hdk x k (h.same ho.ok.bm fun y hy => (bme y hy).symm)
      big := H.big }

/-- A collection by `C` at `m0` that is as asked, and leaves the heap and the collector's words as it does (`Aft`), is one the coroutines can go on from. -/
def Cols (S : Sys ι) (C : Rcx) (i : ι) (m0 : X) : Prop := ∀ r M b a, EvOk S.Y.O (S.Y.stk i) (S.Y.fs i) (S.Y.V i) (.gc r M b) (.gc m0) → Moved S.Y S.Hb S.Mk S.Ch r M a C.tn → Aft C S.Y.O M a → S.Y.col i (.gc r M b) a

/-- **At a call of the collector in a coroutine's run, its code comes back, and with an answer that is as the coroutines ask**, or the process ends as the heap is too full. -/
theorem Held.swept (H : Held S C i m0) (hc : C.Code) (hc' : C.CodeS) (hT : RtAt C.code C.base gcA enT) (hG : gcA + 2017 = C.A - 8250) (htab : RtAt C.code C.base C.A scanT)
    (hS : S.Ok) (hY : S.Y.Ok) (g : S.gc = true) (hcol : Cols S C i m0)
    (ck : S.Chk i r M) (hE : EvOk S.Y.O (S.Y.stk i) (S.Y.fs i) (S.Y.V i) (.gc r M b) (.gc m0)) :
    Reaches C.code C.base (fun m' => (∃ a, S.Y.Coll i m0 a ∧ m' = m0.swept a m') ∨ C.Over ∧ Spent C.code C.base m') (Gcp.called m0) := by
  obtain ⟨s0, hC⟩ := H.all
  have eo : C.ob S.Hb = S.Mk := by unfold Rcx.ob Sys.Mk; rw [H.bm, g]
  exact called_swept hC H.fin hc hc' (hT.c Hosted.no) hG (htab.c Hosted.no) H.stk H.ent (H.called hS hY g ck hE) fun r M b a h h1 h2 => hcol r M b a h (eo ▸ h1) h2

/-- The collector's code, whole, is in the program's. -/
structure InCode (C : Rcx) (code : List UInt8) (base : Nat) : Prop where
  code_ : C.code = code
  base_ : C.base = base
  parts : C.Code
  swap : C.CodeS
  ent : RtAt C.code C.base gcA enT
  at_ : gcA + 2017 = C.A - 8250
  tab : RtAt C.code C.base C.A scanT

/-- The machine at `real n` writes that the heap is too full; whatever the answer, it comes to the system call that ends the process. -/
theorem _root_.Mvmproof.Gcp.Spent.run {O : UInt64 → Prop} {code : List UInt8} {base n : Nat} {real : Nat → X} (h : Spent code base (real n)) (hx : ExeR O code base real) : ∃ l, n < l ∧ Exits code base (real l) := by
  have ok : (real n).kcall.ok = true := by unfold KCall.ok; rw [show (real n).kcall.nr = 1 from h.nr]; rfl
  have s := hx n ⟨_, .mv (.sys (a := { ret := 0 }) (r11 := 0) (zf := false) (sf := false) (cf := false) (of := false) h.at_ (KCall.ok.comes ok) fun _ q => absurd rfl q)⟩
  obtain ⟨a, r11, zf, sf, cf, of, e⟩ : ∃ a r11 zf sf cf of, real (n + 1) = (real n).back 2 a r11 zf sf cf of := by
    have f := h.at_.2
    generalize real (n + 1) = m' at s
    cases s with
    | call c => obtain ⟨_, t, c, _⟩ := c; have := f.symm.trans c; cases this
    | mv s =>
      cases s with
      | step s => obtain ⟨i, len, _, c, x⟩ := s; have := f.symm.trans c; cases this; cases x
      | jmp c => have := f.symm.trans c.2; cases this
      | sys c _ _ => have := f.symm.trans c.2; cases this; exact ⟨_, _, _, _, _, _, rfl⟩
      | @cpu _ _ q c => have := f.symm.trans c.2.1; cases q <;> cases this
      | sse c => have := f.symm.trans c.2; cases this
      | gc _ c => exact c.elim
  obtain ⟨k, q⟩ := hx.reach (h.next a r11 zf sf cf of) (n + 1) e
  exact ⟨n + 1 + k, by omega, q⟩

/-- **The heap was too full**: at a call of the collector what can be reached is too much for the other space, and the machine has come from there to the system call that writes so, and on to `exit_group(137)`. -/
def Sys.Out (S : Sys ι) (code : List UInt8) (base : Nat) (real : Nat → X) : Prop :=
  ∃ n, CallAt code base (real n) ∧ (∃ C i, InCode C code base ∧ Held S C i (real n) ∧ C.Over) ∧ ∃ k l, n < k ∧ k < l ∧ Warns code base (real k) ∧ Exits code base (real l)

/-- **The coroutines on the real machine.**  The program's code and the collector's are in memory, and every instruction of both is taken.  If at each call of the collector its own words are as they should be (`Held`), the coroutines come
to the end their spec has, or the heap is too full at one of the calls: no collection has to be assumed to do anything. -/
theorem co_real {P : Prog} {ent obj : Nat → Nat} {adr : Nat → Nat → Nat} {D : ι → Strand} {R : ι → (Nat → Ans) → Stt → Ends} {i0 : ι} {code : List UInt8} {base : Nat} {real : Nat → X}
    (hS : S.Ok) (hY : S.Y.Ok) (g : S.gc = true)
    (size : ∀ j, S.Y.lo j + (D j).z + 8 ≤ S.Y.hi j ∧ S.Y.hi j < 2 ^ 64) (al : ∀ j, (S.Y.lo j + (D j).z) % 8 = 0) (win : ∀ j, (D j).L.length = (D j).h + 1 ∧ (D j).h ≤ 512 ∧ Win (S.Y.fs j) (D j).L m0.mem)
    (tw : ∀ j, S.Y.lo j + (D j).z ≤ S.Y.tp j ∧ S.Y.V j m0.mem)
    (K : ∀ j, Obeys S.Y S.P P S.gc D R i0 m0.stt j)
    (e0 : Entered S.P i0 (fun _ => ⟨0, fun _ => none, fun _ => none, fun _ => 0, 0, 0, _root_.id, 0⟩) m0.stt []) (z0 : (m0.reg 4).toNat = S.Y.lo i0 + (D i0).z)
    (ip0 : m0.rip = ent (D i0).f ∨ m0.rip = obj (D i0).f) (fr : ∀ k, k ≠ i0 → S.live m0.mem k → Fresh S.Y S.P ent obj D k m0.mem)
    (hP : Placed P S.gc code base ent obj adr) (hra : ∀ f pc, S.Y.ra (.ofNat (adr f pc))) (hx : ExeR S.Y.O code base real)
    (hk : Grants code base real ∨ ∀ j κ s c M w, R j κ s ≠ .off (.call c M :: w)) (h0 : real 0 = m0) {js : List ι} (hjs : ∀ j, j ∈ js)
    (held : ∀ {n i r M b}, CallAt code base (real n) → EvOk S.Y.O (S.Y.stk i) (S.Y.fs i) (S.Y.V i) (.gc r M b) (.gc (real n)) → S.Y.Low i (real n).mem → S.Chk i r M → b = S.sb i → ∃ C, InCode C code base ∧ Held S C i (real n) ∧ Cols S C i (real n)) :
    Woven code base S.Y ent obj D R i0 m0 (fun n => real (kept S.Y code base real n)) ∨ S.Out code base real := by
  refine (weave_real (E := fun m m' => (∃ C i, InCode C code base ∧ Held S C i m ∧ C.Over) ∧ Spent code base m') (protoWeave hY hS.proto (fun _ a ha i hi => (hS.cfg0 a ha i hi).1) size al win tw K e0 z0 ip0 fr) hP hra hx hk h0 hjs fun {κ st n i hh li l r M b} h1 h2 h3 h4 h5 h6 hl h7 => ?_).imp_right fun ⟨n, k, c, o, f⟩ =>
    have ⟨l, h1, h2⟩ := f.run hx
    ⟨n, c, o, n + 1 + k, l, by omega, h1, f.toWarns, h2⟩
  obtain ⟨ck, sb⟩ := (protoGc hY hS.proto size K e0 z0 fr h1 (congrArg X.stt h2) h3 h4 h5).2
  obtain ⟨C, hc, H, hcol⟩ := held h7 h6 hl ck sb
  have := H.swept hc.parts hc.swap hc.ent hc.at_ hc.tab hS hY g hcol ck h6
  rw [hc.code_, hc.base_] at this
  exact this.mono fun _ h => h.imp_right fun h => ⟨⟨C, i, hc, H, h.1⟩, h.2⟩
end
end Mvmproof.Co
