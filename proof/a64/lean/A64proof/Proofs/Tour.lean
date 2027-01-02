import A64proof.Proofs.BackAll

/-!
# A whole run: where the threads are

Sixteen threads, any one of which makes the next step.  The first one may call the collector, wait, collect, and go on, as often as it likes; the others run, poll, sleep in safe regions, and collect heaps of their own.

* `Cll`: what a call of the collector by the first thread is about: its frame, and what the others may write meanwhile.  `Cll.Ok`: what is asked of that; `Cll.Here`: the thread is at the call.
* `Gb`: what a collection is about: the heap and its objects.  `Gb.Rd`: what is asked when the thread has waited for all.
* `Pl`: **where the first thread is**, nine places, each with what has to be remembered there; `Pl.Is`: it is there.
* `Ev`: a call that has returned; `Ev.Ok`: what it has brought about.
* `Tour`: all threads are where the handshake's model has them; the first one is at its place; the count is the sum of the marks; and every call that has returned did what it should.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-! ## A call -/

/-- A call of the collector by the first thread: the collector's frame and words; what others may write, and what the thread leaves alone, while it is on the way. -/
structure Cll where
  C : Rcx
  D : Nat → Prop
  E : Nat → Prop

namespace Cll
/-- The three pieces of the handshake that the thread goes through, `r` being its registers: the look at the flag, the flag and the waits, and giving it back. -/
def k (X : Cll) (r : Nat → UInt64) : Sf := ⟨3, X.C.code, X.C.base, X.C.A + 4 * 658, X.C.z, X.C.da, X.C.rb, X.C.cb, UInt64.ofNat X.C.sp + 64, 0, fun i => if i = 13 then r 24 else r i⟩
def t (X : Cll) (r : Nat → UInt64) : Tk := ⟨X.C.code, X.C.base, X.C.A + 4 * 1158, X.C.z, X.C.da, X.C.rb, X.C.cb, UInt64.ofNat X.C.sp, 0, fun i => if i = 17 then X.C.rb else r i⟩
def f (X : Cll) (r : Nat → UInt64) : Sf := ⟨2, X.C.code, X.C.base, X.C.A + 4 * 3080, X.C.z, X.C.da, X.C.rb, X.C.cb, UInt64.ofNat X.C.sp, 0, r⟩
/-- The collector's address. -/
def a (X : Cll) : UInt64 := UInt64.ofNat (X.C.A - 4)

/-- The words of a piece (`Sf.w`) that it may write; the others it only reads. -/
def Wk (i : Nat) : Prop := i < 8 ∨ 14 ≤ i
/-- **What the way there and back leaves alone**: a byte that neither the others write nor the thread's own pieces, with the look, the flag and giving it back. -/
structure Kp (X : Cll) (y : Nat) : Prop where
  d : ¬ X.D y
  e : X.E y
  k : ∀ i, i < 26 → Wk i → i ≠ 16 → ¬ Bw ((X.k fun _ => 0).w i) y
  t : ∀ i, i < 40 → (i < 10 ∨ 15 ≤ i) → ¬ Bw ((X.t fun _ => 0).w i) y
  f : ∀ i, i < 26 → Wk i → ¬ Bw ((X.f fun _ => 0).w i) y

/-- What is asked of it.  It is about the first thread, whose stack has room for the frame; the code is there; and the words that the pieces write are none of the frame's. -/
structure Ok (L : Wl) (X : Cll) : Prop where
  code : X.C.code = L.code
  base : X.C.base = L.base
  da : X.C.da = L.da
  tp : X.C.z.1 = L.tp 0
  cb : X.C.cb = L.cb 0
  cpu : X.C.cpu = 0
  rb : X.C.rb = 0x10000040
  a : X.a.toNat + 4 = X.C.A
  lt : X.C.sp < 2 ^ 64
  lo : L.lo 0 + 64 ≤ X.C.sp
  hi : X.C.sp + 304 ≤ L.hi 0
  top : L.hi 0 < 2 ^ 64
  kk : (X.k fun _ => 0).Cok
  tk : (X.t fun _ => 0).Ok
  fk : (X.f fun _ => 0).Ok
  ent : X.C.EntC
  bak : X.C.BakC
  i1 : X.C.I1 X.D X.E
  i2 : @Rcx.I2 ⟨X.D, X.E, True⟩ X.C
  i4 : @Rcx.I4 ⟨X.D, X.E, True⟩ X.C
  o3 : @Rcx.O3 ⟨X.D, X.E, True⟩ X.C
  aps : Aps L X.D X.E 0
  ex : ∃ y, X.E y
  od : ∀ j : Nat, j < 8 → ¬ X.D (X.C.ea 29 + j.toUInt64).toNat
  /-- the frame is none of what those write; the look's word 16, which it only reads, is the frame's first -/
  apk : ∀ n, n < 30 → n ≠ 28 → ∀ i, i < 26 → i ≠ 16 → Ap (X.C.ea n) ((X.k fun _ => 0).w i)
  apt : ∀ n, n < 30 → n ≠ 28 → ∀ i, i < 40 → Ap (X.C.ea n) ((X.t fun _ => 0).w i)
  apf : ∀ n, n < 30 → n ≠ 28 → ∀ i, i < 26 → Ap (X.C.ea n) ((X.f fun _ => 0).w i)
  aps' : ∀ i, i < 26 → Ap 0x10000EF0 ((X.k fun _ => 0).w i)

/-- **The thread is at the call**, word 1278: there are threads and regions, and no test is on. -/
structure Here (X : Cll) (m : A64proof.A) : Prop where
  pc : m.pc = UInt64.ofNat (X.C.A + 4 * 1278)
  sp : m.sp = UInt64.ofNat X.C.sp + 304
  fx : (m.tp, m.q) = X.C.z
  fix : (X.k fun _ => 0).Fix m.mem
  sn : read64 m.mem 0x10000EF0 = 0
  r28 : m.reg 28 = X.a
  r18 : m.reg 18 = 0x10000000
  r30 : ∃ b, (m.reg 30).toNat = X.C.base + 4 * b

/-- The frame has the registers of the call, but for x16, which is reckoned anew when the thread has waited. -/
def Fr (X : Cll) (m0 : A64proof.A) (M : Nat → UInt8) : Prop := ∀ n, n < 28 → n ≠ 16 → read64 M (X.C.ea n) = m0.rs (frO.getD n 0)

section
variable {L : Wl} {X : Cll} {r r' : Nat → UInt64} {M M' : Nat → UInt8} {m0 : A64proof.A}

theorem Ok.spn (o : X.Ok L) : (UInt64.ofNat X.C.sp).toNat = X.C.sp := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt o.lt
theorem Ok.kok (o : X.Ok L) (r : Nat → UInt64) : (X.k r).Cok := have h := o.kk; ⟨⟨h.ok.lies, h.ok.svc, h.ok.me, h.ok.ln, h.ok.ap, h.ok.rb0, h.ok.da0⟩, h.u, h.park, h.svc⟩
theorem Ok.tok (o : X.Ok L) (r : Nat → UInt64) : (X.t r).Ok := have h := o.tk; ⟨h.lies, h.park, h.svc, h.clr, h.me, h.ln, h.ap, h.rb0⟩
theorem Ok.fok (o : X.Ok L) (r : Nat → UInt64) : (X.f r).Ok := have h := o.fk; ⟨h.lies, h.svc, h.me, h.ln, h.ap, h.rb0, h.da0⟩
theorem Ok.sp64 (o : X.Ok L) : (UInt64.ofNat X.C.sp + 64).toNat = X.C.sp + 64 := by
  have := o.hi; have := o.top
  rw [show (UInt64.ofNat X.C.sp + 64) = UInt64.ofNat X.C.sp + UInt64.ofNat 64 from rfl, upp (by rw [o.spn]; omega), o.spn]
theorem Ok.kof (o : X.Ok L) (h0 : L.rb 0 = 0x10000040) (r : Nat → UInt64) : (X.k r).Of L 0 :=
  ⟨o.code, o.base, rfl, o.da, o.tp, (o.rb.trans h0.symm).trans (ite_eq_right (by decide : ¬ (3 = 2))).symm, o.cb, by show _ ≤ (UInt64.ofNat X.C.sp + 64).toNat; rw [o.sp64]; have := o.lo; omega, by show (UInt64.ofNat X.C.sp + 64).toNat + 8 ≤ _; rw [o.sp64]; have := o.hi; omega⟩
theorem Ok.tof (o : X.Ok L) (h0 : L.rb 0 = 0x10000040) (r : Nat → UInt64) : (X.t r).Of L 0 :=
  ⟨o.code, o.base, rfl, o.da, o.tp, o.rb.trans h0.symm, o.cb, by show _ ≤ (UInt64.ofNat X.C.sp).toNat; rw [o.spn]; have := o.lo; omega, by show (UInt64.ofNat X.C.sp).toNat + 32 ≤ _; rw [o.spn]; have := o.hi; omega, o.top⟩
theorem Ok.fof (o : X.Ok L) (r : Nat → UInt64) : (X.f r).Of L 0 :=
  ⟨o.code, o.base, rfl, o.da, o.tp, o.rb.trans (ite_eq_left rfl).symm, o.cb, by show _ ≤ (UInt64.ofNat X.C.sp).toNat; rw [o.spn]; exact o.lo, by show (UInt64.ofNat X.C.sp).toNat + 8 ≤ _; rw [o.spn]; have := o.hi; omega⟩

/-- The words that no one writes are the same for all three. -/
theorem fixr (h : (X.k r).Fix M) : (X.k r').Fix M := ⟨h.tab, h.tls, h.num, h.blk, h.gate, h.arm⟩
theorem fixt (h : (X.k r).Fix M) : (X.t r').Fix M := ⟨h.tab, h.tls, h.num, h.blk, h.gate⟩
/-- They stay if their bytes do. -/
theorem Ok.fixM (o : X.Ok L) (h : (X.k r).Fix M) (e : ∀ i, 8 ≤ i → i < 14 → ∀ y, Bw ((X.k r).w i) y → M' y = M y) : (X.k r).Fix M' := by
  have k := (o.kok r).ok
  have rd : ∀ i, 8 ≤ i → i < 14 → read64 M' ((X.k r).w i) = read64 M ((X.k r).w i) := fun i h1 h2 => rd_bytes (k.ln i (by omega)) (e i h1 h2)
  exact ⟨(rd 8 (by decide) (by decide)).trans h.tab, (rd 9 (by decide) (by decide)).trans h.tls, (rd 10 (by decide) (by decide)).trans h.num, (rd 11 (by decide) (by decide)).trans h.blk,
    by rw [show readZ M' ((X.k r).w 12) 4 = readZ M ((X.k r).w 12) 4 from readZ_agree fun j hj => e 12 (by decide) (by decide) _ (Bw.of (k.ln 12 (by decide)) (by omega))]; exact h.gate,
    by rw [rd 13 (by decide) (by decide)]; exact h.arm⟩

/-- A byte of a word that is none of the others' to write. -/
theorem nD {D : Nat → Prop} {x : UInt64} (l : x.toNat + 8 ≤ 2 ^ 64) (h : ∀ j : Nat, j < 8 → ¬ D (x + j.toUInt64).toNat) : ∀ y, Bw x y → ¬ D y := fun y hy d => by
  obtain ⟨j, hj, e⟩ := Bw.ex l hy; exact h j hj (by rw [e]; exact d)
/-- Which of the words of the way in they are. -/
theorem Ok.kw_i2 (o : X.Ok L) {i : Nat} (h1 : 8 ≤ i) (h2 : i < 14) : ∃ n, n < 9 ∧ (X.k r).w i = X.C.i2 n := by
  have c : (X.k r).cpu = X.C.cpu := by rw [o.cpu]; rfl
  obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨5, by decide, rfl⟩
  · exact ⟨6, by decide, rfl⟩
  · refine ⟨7, by decide, ?_⟩
    show 0x10000F08 + (X.k r).cpu <<< (2 : Nat).toUInt64 = 0x10000F08 + X.C.cpu <<< (2 : Nat).toUInt64; rw [c]
  · exact ⟨3, by decide, rfl⟩
  · exact ⟨8, by decide, rfl⟩
/-- They are none of the others'. -/
theorem Ok.fixD (o : X.Ok L) (h : (X.k r).Fix M) (e : ∀ y, ¬ X.D y → M' y = M y) : (X.k r).Fix M' := o.fixM h fun i h1 h2 y hy => by
  obtain ⟨n, hn, q⟩ := o.kw_i2 (r := r) h1 h2
  rw [q] at hy
  exact e y (nD (@Rcx.I2.ln ⟨X.D, X.E, True⟩ X.C o.i2 n hn) (@Rcx.I2.od ⟨X.D, X.E, True⟩ X.C o.i2 n hn) y hy)

/-- The frame's words, and the thread's own that says that it collects. -/
theorem Ok.eD (o : X.Ok L) {n : Nat} (h : n < 30) (h' : n ≠ 28) : ∀ y, Bw (X.C.ea n) y → ¬ X.D y :=
  nD (o.i1.loc.tp n (by omega)) (by
    by_cases c : n < 28
    · exact @Rcx.I1.od X.D X.E X.C o.i1 n c
    · obtain rfl : n = 29 := by omega
      exact o.od)
theorem Ok.eM (o : X.Ok L) (e : ∀ y, ¬ X.D y → M' y = M y) {n : Nat} (h : n < 30) (h' : n ≠ 28) : read64 M' (X.C.ea n) = read64 M (X.C.ea n) := rd_bytes (o.i1.loc.tp n (by omega)) fun y hy => e y (o.eD h h' y hy)
theorem Ok.frD (o : X.Ok L) (h : X.Fr m0 M) (e : ∀ y, ¬ X.D y → M' y = M y) : X.Fr m0 M' := fun n hn n' => (o.eM e (by omega) (by omega)).trans (h n hn n')
theorem Ok.snD (o : X.Ok L) (e : ∀ y, ¬ X.D y → M' y = M y) : read64 M' 0x10000EF0 = read64 M 0x10000EF0 := rd_bytes (by decide) fun y hy => e y (nD (x := 0x10000EF0) (by decide) (@Rcx.I2.od ⟨X.D, X.E, True⟩ X.C o.i2 2 (by decide)) y hy)
/-- What the second piece finds in memory. -/
theorem Ok.now2 (o : X.Ok L) (h : (X.k r).Fix M) (sn : read64 M 0x10000EF0 = 0) : X.C.Now2 M := by
  have c : (X.k r).cpu = X.C.cpu := by rw [o.cpu]; rfl
  refine ⟨⟨sn, ⟨h.gate, h.tls, h.num.trans c, ?_, o.kk.ok.rb0⟩, h.tab, o.kk.ok.da0, h.arm⟩, o.rb⟩
  show read64 M (0x10000F08 + X.C.cpu <<< (2 : Nat).toUInt64) = X.C.rb
  rw [← c]; exact h.blk
/-- What ties the pieces to the frame. -/
theorem jc : X.C.Jc (X.k m0.reg) m0 := ⟨rfl, rfl, rfl, rfl, fun i hi => (ite_eq_right (by rintro rfl; revert hi; decide)).symm, rfl⟩
theorem jt : X.C.Jt (X.t r) r := ⟨rfl, rfl, rfl, rfl, rfl, fun i hi => (ite_eq_right (by rintro rfl; revert hi; decide)).symm⟩
end
end Cll

/-! ## A collection -/

/-- What a collection is about: the program's side, the heap, the objects in the pieces and in the arena; what the others may write during it, and what they need. -/
structure Gb where
  E : Env
  G : Geo
  PL : Nat → List Ob
  AL : List Ob
  D : Nat → Prop
  U : Nat → Prop

namespace Gb
/-- The time that the thread has stored, or another one after it. -/
def tm (m : A64proof.A) : UInt64 := read64 m.mem 0x1000FF00 >>> (1 : Nat).toUInt64
/-- Memory, with nobody waiting for the flag.  How many do is the others' to write; where the collector alone gives the flag back it would look at it. -/
def wm (X : Cll) (M : Nat → UInt8) : Nat → UInt8 := write64 M (X.C.da + 0x130C8) 0
/-- `m`, with TPIDR_EL0 and the vector registers of the call, which nothing on the way changes; and as if nobody waited. -/
def mz (X : Cll) (m : A64proof.A) : A64proof.A := { m with tp := X.C.z.1, q := X.C.z.2, mem := wm X m.mem }
/-- The call as if it were made at `m`, where the thread has waited for all. -/
def m0 (X : Cll) (r : Nat → UInt64) (m : A64proof.A) : A64proof.A := callNow X.a (X.t r).sp (X.t r).K0 (mz X m)
def C (g : Gb) (X : Cll) (r : Nat → UInt64) (m : A64proof.A) : Rcx := nowC g.E g.G g.PL g.AL (tm m) (X.t r) X.C.code X.C.base X.a (mz X m)
def ac (X : Cll) (m : A64proof.A) : UInt64 := acW (callM (wm X m.mem)) X.C.z.1

/-- **What is asked of memory when the thread, at `m`, has waited for all**, with nobody having the flag or waiting for it: what a program must have brought about when it calls the collector (`ReadyS`); and the others keep off. -/
structure Rd (L : Wl) (X : Cll) (r : Nat → UInt64) (m : A64proof.A) (g : Gb) : Prop where
  coll : CollAtS X.C.code X.C.base X.a
  low : g.E.lo ≤ (UInt64.ofNat X.C.sp + 304).toNat
  top : (UInt64.ofNat X.C.sp + 304).toNat ≤ g.E.hi
  al : (UInt64.ofNat X.C.sp + 304).toNat % 8 = 0
  cfg : ∀ x : UInt64, Cfg x → callM (wm X m.mem) x.toNat = g.E.g x.toNat
  r25 : r 25 ≠ 0
  rs : ReadyS g.E g.G g.PL g.AL (callM (wm X m.mem)) (r 24) X.C.z.1
  /-- how many wait for the flag is the others' to write -/
  ww : (X.C.da + 0x130C8).toNat + 8 ≤ 2 ^ 64 ∧ ∀ y, Bw (X.C.da + 0x130C8) y → g.D y
  ft : (g.C X r m).Fits
  aw : (g.C X r m).Aw g.D g.U g.PL g.AL
  oe : @Rcx.Oe ⟨g.D, g.U, True⟩ (g.C X r m)
  os : ∀ k, k < 31 → k ≠ 5 → ∀ j : Nat, j < 8 → ¬ g.D ((g.C X r m).sa (ac X m) k + j.toUInt64).toNat
  o5 : ∀ y, Bw ((g.C X r m).sa (ac X m) 5) y → g.D y
  oF : @Ow ⟨g.D, g.U, True⟩ ((g.C X r m).fa (ac X m)) 51
  um : @Rcx.Um ⟨g.D, g.U, True⟩ (g.C X r m) (ac X m)
  hD : ∀ y, g.D y → (X.t r).D y
  fl : ∀ y, Bw (L.ad (.sh 0)) y → g.U y
  st : ∀ y, Bw (L.ad (.st 0)) y → g.U y
  /-- what one needs that sleeps in the program is none of the collector's to write -/
  rp : ∀ j, j < 16 → j ≠ 0 → ∀ h p, AtRest L g.D g.U j (.prog h) p
/-- But for that count it is memory as it is. -/
theorem Rd.out {L : Wl} {X : Cll} {r : Nat → UInt64} {m : A64proof.A} {g : Gb} (h : g.Rd L X r m) {M : Nat → UInt8} {y : Nat} (n : ¬ g.D y) : wm X M y = M y := wr_out h.ww.1 fun b => n (h.ww.2 y b)
theorem Rd.rd8 {L : Wl} {X : Cll} {r : Nat → UInt64} {m : A64proof.A} {g : Gb} (h : g.Rd L X r m) {M : Nat → UInt8} {x : UInt64} (n : ∀ j : Nat, j < 8 → ¬ g.D (x + j.toUInt64).toNat) : read64 (wm X M) x = read64 M x := read64_agree fun j hj => h.out (n j hj)
end Gb

/-! ## Where the first thread is -/

/-- The places.  `prog`: in the program, or in a safe region's piece.  `p1`: words 1278 to 1305, called at `m0`.  `look`: the look at the flag, or `park`.  `p2`: words 1374 to 1491, from memory `M` and registers `r` on.  `flag`: the flag and the waits.
`coll`: the collection, that began at `m1` when the count of collections was `n`.  `give`: the flag is given back; the collector alone would be at `m`, and come back at `m5`.  `p3`: words 3427 to 3453.  `p4`: the way back without a collection. -/
inductive Pl
  | prog
  | p1 (X : Cll) (m0 : A64proof.A) (l : List KEv)
  | look (X : Cll) (m0 : A64proof.A)
  | p2 (X : Cll) (m0 : A64proof.A) (M : Nat → UInt8) (r : Nat → UInt64) (l : List KEv)
  | flag (X : Cll) (m0 : A64proof.A) (r : Nat → UInt64)
  | coll (X : Cll) (m0 : A64proof.A) (r : Nat → UInt64) (g : Gb) (m1 : A64proof.A) (n : Nat) (l : List KEv)
  | give (X : Cll) (m0 : A64proof.A) (r : Nat → UInt64) (g : Gb) (m1 m m5 : A64proof.A)
  | p3 (X : Cll) (m0 : A64proof.A) (r : Nat → UInt64) (g : Gb) (m1 m m5 : A64proof.A) (M : Nat → UInt8) (l : List KEv)
  | p4 (X : Cll) (m0 : A64proof.A) (M : Nat → UInt8) (r : Nat → UInt64) (l : List KEv)

/-- What the call as if it were made at `m1` has of the one that was made: SP, x18 and all that is in the frame, but for x16; x24 and x25 are region 0's, that the thread has read anew if it has waited. -/
structure Cll.Same (X : Cll) (r : Nat → UInt64) (m0 m1 : A64proof.A) : Prop where
  sp : (Gb.m0 X r m1).sp = m0.sp
  x18 : (Gb.m0 X r m1).reg 18 = m0.reg 18
  fr : ∀ n, n < 28 → n ≠ 16 → (Gb.m0 X r m1).rs (frO.getD n 0) = m0.rs (frO.getD n 0)

/-- **What a collection has come to**, that began at `m1` for a call at `m0`: the collector alone would be at `m` where it gives the flag back, and at `m5` when it is back; `Rcx.Back` says by `SweptS` what it has done.  Memory is now `M`: but for what others have written, and the words that are written with the flag, it is as at `m`. -/
structure Cll.Did (X : Cll) (r : Nat → UInt64) (g : Gb) (m0 m1 m m5 : A64proof.A) (M : Nat → UInt8) : Prop where
  same : X.Same r m0 m1
  back : (g.C X r m1).Back (Gb.ac X m1) (Gb.m0 X r m1) m m5
  mem : ∀ y, ¬ X.D y → ¬ g.D y → (∀ i, i < 26 → Cll.Wk i → ¬ Bw ((X.f fun _ => 0).w i) y) → M y = m.mem y

section
variable (L : Wl) (c0 : Nat) (κ : Nat → Ans)
/-- **It is there**; `e` is its mark. -/
def Pl.Is (e : UInt64) (s : Stw.S) (w : Ws) (R : Nat → Rl) : Pl → Prop
  | .prog => e = 0 ∧ ((∃ g, R 0 = .prog g) ∨ ∃ C g, R 0 = .sf C g ∧ C.u < 2)
  | .p1 X m0 l => (e = 0 ∧ X.Ok L ∧ X.Here m0) ∧ Solo L c0 X.D X.E (Und1 X.D X.E κ L.code L.base (X.C.Q1 m0 l) 0) e 0 s w R ∧ (X.k m0.reg).Fix w.mem
  | .look X m0 => (e = 0 ∧ X.Ok L ∧ X.Here m0) ∧ (∃ g, R 0 = .cm (X.k m0.reg) g) ∧ (∀ n, n < 28 → read64 w.mem (X.C.ea n) = m0.rs (frO.getD n 0)) ∧ read64 w.mem 0x10000EF0 = 0
  | .p2 X m0 M r l => (X.Ok L ∧ X.Here m0) ∧ (Solo L c0 X.D X.E (UndF X.D X.E κ L.code L.base (X.C.P2 M r l) (X.C.Q2 M r l) mk2) e 0 s w R ∧ Flow X.D X.E κ L.code L.base (X.C.P2 M r l) (X.C.Q2 M r l) mk2) ∧
      (X.k m0.reg).Fix w.mem ∧ X.Fr m0 M ∧ r 18 = m0.reg 18
  | .flag X m0 r => (e = 1 ∧ X.Ok L ∧ X.Here m0) ∧ R 0 = .tk (X.t r) ∧ X.Fr m0 w.mem ∧ read64 w.mem (X.C.ea 29) = 1 ∧ r 18 = m0.reg 18
  | .coll X m0 r g m1 n l => (e = 1 ∧ X.Ok L ∧ X.Same r m0 m1) ∧ (g.Rd L X r m1 ∧ AtGc g.E X.C.base X.a (callM (Gb.wm X m1.mem)) (r 24) X.C.z.1 (Gb.m0 X r m1) ∧ (g.C X r m1).Jn (X.t r) (X.f r)) ∧
      (g.C X r m1).r 0x10000060 = UInt64.ofNat (2 * (c0 + n)) ∧ ((s.th 0).pc = .front ∧ s.count = n + 1) ∧
      ∃ b, Amid L c0 κ g.D g.U (@Rcx.AtEnd ⟨g.D, g.U, True⟩ ((g.C X r m1).am g.D) (Gb.ac X m1) l) b 0 s w R
  | .give X m0 r g m1 m m5 => (e = 1 ∧ X.Ok L) ∧ X.Did r g m0 m1 m m5 w.mem ∧ (∃ h, R 0 = .sf (X.f m.reg) h ∧ h.a = m.reg 24 ∧ h.b = m.reg 25) ∧ ∀ n, n < 28 → read64 w.mem (X.C.ea n) = read64 m.mem (X.C.ea n)
  | .p3 X m0 r g m1 m m5 M l => X.Ok L ∧ X.Did r g m0 m1 m m5 M ∧ (Solo L c0 X.D X.E (UndF X.D X.E κ L.code L.base (X.C.P3 M m.reg l) (X.C.Q3 M m.reg l) mk3) e 0 s w R ∧ Flow X.D X.E κ L.code L.base (X.C.P3 M m.reg l) (X.C.Q3 M m.reg l) mk3) ∧
      ∀ n, n < 28 → read64 M (X.C.ea n) = read64 m.mem (X.C.ea n)
  | .p4 X m0 M r l => (e = 0 ∧ X.Ok L ∧ X.Here m0) ∧ Solo L c0 X.D X.E (Und1 X.D X.E κ L.code L.base (X.C.Q3 M r l) 0) e 0 s w R ∧ X.Fr m0 M ∧ r 18 = m0.reg 18
end
/-- What the others may write while it is there. -/
def Pl.D : Pl → Nat → Prop
  | .prog => fun _ => True
  | .p1 X _ _ | .look X _ | .p2 X _ _ _ _ | .flag X _ _ | .give X _ _ _ _ _ _ | .p3 X _ _ _ _ _ _ _ _ | .p4 X _ _ _ _ => X.D
  | .coll _ _ _ g _ _ _ => g.D
/-- What its steps, and theirs, leave alone while it is there; in the program and in the collection nothing is said. -/
def Pl.Kp : Pl → Nat → Prop
  | .prog | .coll _ _ _ _ _ _ _ => fun _ => False
  | .p1 X _ _ | .look X _ | .p2 X _ _ _ _ | .flag X _ _ | .give X _ _ _ _ _ _ | .p3 X _ _ _ _ _ _ _ _ | .p4 X _ _ _ _ => X.Kp
theorem Pl.Kp.nd {p : Pl} {y : Nat} (h : p.Kp y) : ¬ p.D y := by cases p <;> first | exact h.elim | exact Cll.Kp.d h
/-- What the first thread's own steps leave alone while it is there: a byte that the others may write too, or one that no one does, but for what the pieces write. -/
structure Cll.Ko (X : Cll) (y : Nat) : Prop where
  e : X.D y ∨ X.E y
  s : ¬ Shd y
  k : ∀ i, i < 26 → Wk i → i ≠ 16 → ¬ Bw ((X.k fun _ => 0).w i) y
  t : ∀ i, i < 25 → (i < 10 ∨ 15 ≤ i) → ¬ Bw ((X.t fun _ => 0).w i) y
  f : ∀ i, i < 26 → Wk i → ¬ Bw ((X.f fun _ => 0).w i) y
def Pl.Ko : Pl → Nat → Prop
  | .prog | .coll _ _ _ _ _ _ _ => fun _ => False
  | .p1 X _ _ | .look X _ | .p2 X _ _ _ _ | .flag X _ _ | .give X _ _ _ _ _ _ | .p3 X _ _ _ _ _ _ _ _ | .p4 X _ _ _ _ => X.Ko
/-- It is not collecting: there the count is not looked at. -/
def Pl.Fr : Pl → Prop | .coll _ _ _ _ _ _ _ => False | _ => True

/-! ## A call that has returned -/

/-- Called at `m0`, back at `m2`: without a collection; or with one, that began at `m1`. -/
inductive Ev
  | none (X : Cll) (m0 m2 : A64proof.A)
  | gc (X : Cll) (r : Nat → UInt64) (g : Gb) (m0 m1 m m5 m2 : A64proof.A)
/-- **What it has brought about.**  Without a collection the registers are as at the call, but for x16, x24 and x25.  With one they are those with which the collector alone would have come back; and what that is, `Rcx.Back` says, and by it `SweptS`, of memory as it was when the collection began. -/
def Ev.Ok : Ev → Prop
  | .none X m0 m2 => (∀ i, i < 31 → i ≠ 16 → i ≠ 24 → i ≠ 25 → m2.reg i = m0.reg i) ∧ m2.sp = m0.sp ∧ m2.pc = m0.reg 30 ∧ (m2.tp, m2.q) = X.C.z
  | .gc X r g m0 m1 m m5 m2 => X.Did r g m0 m1 m m5 m2.mem ∧ (∀ i, i < 31 → m2.reg i = m5.reg i) ∧ m2.sp = m5.sp ∧ m2.pc = m5.pc ∧ (m2.tp, m2.q) = (m5.tp, m5.q)

/-! ## All of them -/

/-- What an other thread is at: the program, a safe region's piece, or the look at the flag at the collector's entry.  A collection of a heap of its own is part of its program. -/
def Rl.Ot : Rl → Prop | .sf C _ => C.u < 2 | .tk _ | .co => False | _ => True
def Rl.Pr : Rl → Prop | .prog _ => True | _ => False
/-- A mark is put. -/
def upm (μ : Nat → UInt64) (j : Nat) (u : UInt64) : Nat → UInt64 := fun i => if i = j then u else μ i
/-- The others; one that does not run, or that is in a piece, has not counted itself. -/
structure Rest (s : Stw.S) (R : Nat → Rl) (μ : Nat → UInt64) : Prop where
  ot : ∀ j, j < 16 → j ≠ 0 → (R j).Ot
  z : ∀ j, j < 16 → j ≠ 0 → (¬ (R j).Pr ∨ (s.th j).pc ≠ .run) → μ j = 0

/-- What is said of a run at one moment: the first thread's place; the model's state; what each thread is at; the marks; the calls that have returned. -/
structure Tst where
  p : Pl
  s : Stw.S
  R : Nat → Rl
  μ : Nat → UInt64
  H : List Ev

/-- **All is in order.** -/
structure Tour (L : Wl) (c0 : Nat) (κ : Nat → Ans) (x : Tst) (w : Ws) : Prop where
  reach : Stw.Reach Stw.old 16 true x.s
  all : All L c0 x.s w x.R
  at_ : x.p.Is L c0 κ (x.μ 0) x.s w x.R
  rest : Rest x.s x.R x.μ
  tal : x.p.Fr → Tally x.μ w.mem
  hist : ∀ e ∈ x.H, e.Ok
theorem Tour.inv {L : Wl} {c0 : Nat} {κ : Nat → Ans} {x : Tst} {w : Ws} (h : Tour L c0 κ x w) : Stw.Inv 16 true x.s := h.reach.inv (.inl rfl)
end A64proof.Gcr
