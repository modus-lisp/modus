import A64proof.Proofs.WayAll

/-!
# From the flag's clearing to the program

The collecting thread has given the flag back (`Sf`, `givT`), and the others may run.  Words 3427 to 3453: the count of those who collect goes down, with a LDAXR and a STLXR; the registers come back from the frame; it returns.

* `way_out`: it is a `Flow`, as on the way in, whatever the others do meanwhile: they may count themselves too.
* `All.keepS`: while the thread gives the flag back its frame stays.  `All.home`: then it is in that last piece, and to the handshake it is the program, that runs (`Solo`).
* `atRel_back`: from where the flag is given back the collector alone would come to a machine for which `SweptS` holds: what a collection does to the program.
* `Amid.back`: so it is when the block of a collection among the others is at its end (`Amid.give`), if all was ready at the call (`ReadyS`).
* `Solo.home`: at the end of the piece the thread has the registers of that machine, SP and all, and is where that is.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- Where a run in `finFT` stops: at the LDAXR and the STLXR, and at the end. -/
def stF : List Nat := [3, 5, 26]
goes_def oA := Cs.goes finFT stF 0 Cs.init []
goes_def oB := Cs.goes finFT stF 4 Cs.init []
goes_def oD := Cs.goes finFT stF 7 Cs.init []
touch_def oAT := Cs.goesT finFT stF 0 Cs.init []
touch_def oBT := Cs.goesT finFT stF 4 Cs.init []
touch_def oDT := Cs.goesT finFT stF 7 Cs.init []
/-- The machine where the registers are back. -/
def oDl : Cs := (Cs.goes finFT stF 7 Cs.init []).2.1
theorem stopsF : ∀ j i, finFT[j]? = some i → isEx i = true → stF.contains j = true := by
  have h : ∀ j, j < finFT.length → (finFT[j]?.elim true fun i => !isEx i || stF.contains j) = true := by decide +kernel
  intro j i hi hx
  have := h j (List.getElem?_eq_some_iff.mp hi).1
  rw [hi] at this; simpa [hx] using this

section
variable {C : Rcx} {κ : Nat → Ans} {M : Nat → UInt8} {m : A64proof.A} {l l0 : List KEv} {R R0 : Nat → UInt64}

/-- What the way out is about: the frame, that is none of the others' to write; the words that all who collect use are. -/
structure Rcx.O3 [_root_.A64proof.Gcr.Oth] (C : Rcx) : Prop where
  loc : C.Loc
  f : RtAx C.code C.base (C.A + 4 * 3427) finFW finFT
  od : Ow C.ea 28
  sh : ∀ y, Shd y → _root_.A64proof.Gcr.Oth.D y
/-- x18, x24 and x25 are not from the frame. -/
def Kp3 (R0 R : Nat → UInt64) : Prop := R 18 = R0 18 ∧ R 24 = R0 24 ∧ R 25 = R0 25
/-- At the LDAXR; at the STLXR. -/
inductive Wo | lc | sc
def Rcx.P3 (C : Rcx) (M : Nat → UInt8) (R0 : Nat → UInt64) (l0 : List KEv) : Wo → UInt64 → A64proof.A → List KEv → Prop
  | .lc, _, m, l => (∃ R, Pt (C.A + 4 * 3427) C.z 3 M R m ∧ R 10 = 0x10000EE0 ∧ R 31 = UInt64.ofNat C.sp + 64 ∧ Kp3 R0 R) ∧ l = l0
  | .sc, v, m, l => (∃ R, Pt (C.A + 4 * 3427) C.z 5 M R m ∧ (R 10 = 0x10000EE0 ∧ R 11 = v + 18446744073709551615) ∧ R 31 = UInt64.ofNat C.sp + 64 ∧ Kp3 R0 R) ∧ l = l0
/-- It has counted itself until the STLXR. -/
def mk3 : Option Wo → UInt64 | some _ => 1 | none => 0
/-- **It has returned**: the registers are what the frame has. -/
structure Rcx.Q3 (C : Rcx) (M : Nat → UInt8) (R0 : Nat → UInt64) (l0 : List KEv) (m : A64proof.A) (l : List KEv) : Prop where
  log : l = l0
  mem : m.mem = M
  reg : ∀ i, i < 28 → m.reg (frO.getD i 0) = read64 M (C.ea i)
  k : Kp3 R0 m.reg
  sp : m.sp = UInt64.ofNat C.sp + 304
  pc : m.pc = read64 M (C.ea 26)
  fx : (m.tp, m.q) = C.z

/-- The frame's words from where SP is then. -/
def frE (i : Nat) : Ex := if i = 0 then .x 31 else .add (.x 31) (.k (UInt64.ofNat (if i < 18 then 8 * i else 8 + 8 * i)))
def frP : Nms := (List.range 28).map fun i => (frE i, i)
theorem frP_ok {ρ : Vl} (h : ρ.x 31 = UInt64.ofNat C.sp + 64) : ∀ p ∈ frP, p.2 < 28 ∧ p.1.w ρ = C.ea p.2 := fun p hp => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have hi := List.mem_range.mp hi
  refine ⟨hi, ?_⟩
  rw [ea_fr hi]
  have fk : ∀ i, i < 28 → i ≠ 0 → 64 + UInt64.ofNat (if i < 18 then 8 * i else 8 + 8 * i) = UInt64.ofNat (if i < 18 then 64 + 8 * i else 72 + 8 * i) := by decide
  unfold frE
  by_cases e : i = 0
  · subst e; exact h
  · rw [ite_eq_right e]
    show ρ.x 31 + UInt64.ofNat (if i < 18 then 8 * i else 8 + 8 * i) = _
    rw [h, UInt64.add_assoc, fk i hi e]

variable [_root_.A64proof.Gcr.Oth]
/-- Up to the LDAXR. -/
theorem way_o1 (h : C.O3) (H : Pt (C.A + 4 * 3427) C.z 0 M R m) (h31 : R 31 = UInt64.ofNat C.sp) (k : Kp3 R0 R) (v : UInt64) : RchK κ C.code C.base m l (C.P3 M R0 l .lc v) := by
  obtain ⟨n, m2, q, H2⟩ := segN (D := _root_.A64proof.Gcr.Oth.D) (K := _root_.A64proof.Gcr.Oth.R) oA oAT h.f.lies stopsF (by decide) H nofun off_nil off_nil
  exact (Rch.of_quiet q (fun _ => id) (fun _ => id) ⟨_, H2, rfl, congrArg (· + (64 : UInt64)) h31, k⟩).kt

/-- **The registers come back from the frame**, and it returns: words 3434 to 3453. -/
theorem way_ret (hf : RtAx C.code C.base (C.A + 4 * 3427) finFW finFT) (od : Ow C.ea 28) (H1 : Pt (C.A + 4 * 3427) C.z 7 M R m) (h31 : R 31 = UInt64.ofNat C.sp + 64) (k : Kp3 R0 R) : RchK κ C.code C.base m l (C.Q3 M R0 l) := by
  suffices hh : Rch C.code C.base (fun m' => ∀ l', l' = l → C.Q3 M R0 l m' l') m from hh.kt.mono fun _ _ ⟨q, e⟩ => q _ e
  have nm := frP_ok (C := C) (ρ := Vl.at (C.A + 4 * 3427) C.z M R) h31
  obtain ⟨n, m', q, H'⟩ := segN (D := _root_.A64proof.Gcr.Oth.D) (K := _root_.A64proof.Gcr.Oth.R) oD oDT hf.lies stopsF (by decide) H1 nofun (od.at_ frP (by decide) nm) off_nil
  refine (Rch.of_quiet q (fun _ => id) (fun _ => id) H').trans fun m1 H1 => (ret_ok hf (pc := 26) rfl H1).mono fun m2 H2 l' el => ?_
  have r : ∀ i, i < 31 → m2.reg i = (oDl.gs i).w (Vl.at (C.A + 4 * 3427) C.z M R) := fun i hi => by
    have := H2.reg i (by omega)
    unfold A64proof.A.rs at this; rw [ite_eq_right (by omega)] at this; exact this
  have rg : ∀ i, i < 28 → m2.reg (frO.getD i 0) = read64 M (C.ea i) := fun i hi => by
    have gd : ∀ i, i < 28 → oDl.gs (frO.getD i 0) = .ld (.mem 0) (frE i) 8 ∧ frO.getD i 0 < 31 := by decide
    rw [r _ (gd i hi).2, (gd i hi).1]
    show readZ M (Ex.w _ _) 8 = _
    rw [(nm (frE i, i) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)).2, readZ_8]
  refine ⟨el, H2.mem, rg, ⟨(r 18 (by decide)).trans k.1, (r 24 (by decide)).trans k.2.1, (r 25 (by decide)).trans k.2.2⟩, ?_, ?_, H2.fx⟩
  · refine (H2.reg 31 (by decide)).trans ?_
    show R 31 + 240 = _; rw [h31, UInt64.add_assoc]; rfl
  · exact H2.pc.trans ((r 30 (by decide)).symm.trans (rg 26 (by decide)))

theorem Kp3.upd {R0 R : Nat → UInt64} (k : Kp3 R0 R) {q : Nat} {u : UInt64} (h : q ∉ [18, 24, 25]) : Kp3 R0 (upd R q u) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold Kp3 Mvmproof.upd
  rw [ite_eq_right (Ne.symm h.1), ite_eq_right (Ne.symm h.2.1), ite_eq_right (Ne.symm h.2.2)]; exact k

/-- **The count goes down**, as often as it takes, whoever else collects; and the thread returns. -/
theorem way_out (h : C.O3) : Flow _root_.A64proof.Gcr.Oth.D _root_.A64proof.Gcr.Oth.R κ C.code C.base (C.P3 M R0 l0) (C.Q3 M R0 l0) mk3 := by
  intro j v m l hp
  cases j with
  | lc =>
    obtain ⟨⟨R, H, h10, h31, k⟩, e⟩ := hp; subst e
    refine .ldx (F := _root_.A64proof.Gcr.Oth.F) (t := 11) (n := 10) (o := some .sc) (h.f.lies.ins (show finFT[3]? = some (.ldaxr 11 10) from rfl) nofun H.pc) (fun u => ?_) rfl
    obtain ⟨n, m', q, H'⟩ := segN (D := _root_.A64proof.Gcr.Oth.D) (K := _root_.A64proof.Gcr.Oth.R) oB oBT h.f.lies stopsF (by decide) (H.wn (q := 11) (by decide) u) nofun off_nil off_nil
    exact (Rch.of_quiet q (fun _ => id) (fun _ => id) ⟨_, H', ⟨h10, congrArg (· + (18446744073709551615 : UInt64)) (show Mvmproof.upd R 11 u 11 = u from upd_eq ..)⟩, h31, (show Kp3 R0 (Mvmproof.upd R 11 u) from k.upd (by decide))⟩).kt
  | sc =>
    obtain ⟨⟨R, H, ⟨h10, h11⟩, h31, k⟩, e⟩ := hp; subst e
    have z := fun u hu => Rch.cbnz h.f.lies (show finFT[6]? = some (.cbnzw 12 (-3)) from rfl) (by decide) (b := 3) rfl (H.wn (q := 12) (by decide) u) hu
    refine .stx (F := _root_.A64proof.Gcr.Oth.F) (F' := _root_.A64proof.Gcr.Oth.F) (o := none) (o' := some .lc) (h.f.lies.ins (show finFT[5]? = some (.stlxr 12 11 10) from rfl) nofun H.pc) ((H.reg 10 (by decide)).trans h10) (by decide) (shd_word (.inl rfl)) h.sh ?_ ?_ rfl
      fun N q => .down q ((H.reg 11 (by decide)).trans h11)
    · refine (z 0 (.inl (upd_eq ..))).kt.bind fun m1 l1 ⟨H1, e⟩ => ?_
      subst e
      exact way_ret h.f h.od H1 h31 (k.upd (by decide))
    · exact (z 1 (.inr (upd_eq ..))).kt.mono fun m1 l1 ⟨H1, e⟩ => ⟨⟨_, H1, h10, h31, k.upd (by decide)⟩, e⟩
end

/-! ## Among the others -/
section
variable {L : Wl} {i c0 : Nat} {T : Tk} {F K : Sf} {g : Gh} {s : Stw.S} {w w' : Ws} {R : Nat → Rl} {κ : Nat → Ans} {D E : Nat → Prop} {C : Rcx} {l : List KEv} {K0 : Nat → UInt64} {U : UInt64 → A64proof.A × List KEv → UInt64 → Prop}

/-- What the thread does while it gives the flag back leaves a word that is none of the piece's. -/
theorem All.keepS (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (hi : i < 16) (hr : R i = .sf K g) (nf : ¬ K.Out (s.th i).pc g (w.m i)) (o : w.Own κ L i w') {x : UInt64} (lx : x.toNat + 8 ≤ 2 ^ 64) (ax : ∀ k, k < 26 → Ap x (K.w k)) :
    read64 w'.mem x = read64 w.mem x := by
  obtain ⟨y, o, rfl⟩ := o
  have q := A.is i hi; rw [hr] at q
  obtain ⟨-, k, f, q, -⟩ := q
  rw [← f.code, ← f.base] at o
  have Kp := (Sf.did_own k hκ q nf o.own).kept
  exact rd_bytes lx fun y hy => Kp y fun n hn b => (ax n (Sf.may_wr (q.fp (i := i)) hn).1).not hy b

/-- **The flag is given back**: the thread is in the last piece of its own, the others run or do what they like. -/
theorem All.home (A : All L c0 s w R) (hi : i < 16) (hr : R i = .sf { F with K0 := K0 } g) (h : Sf.Out { F with K0 := K0 } (s.th i).pc g (w.m i)) (J : C.Jn T F) (a : Aps L D E i) (e1 : C.code = L.code) (e2 : C.base = L.base) (h3 : @Rcx.O3 ⟨D, E, True⟩ C)
    (g24 : g.a = K0 24 ∧ g.b = K0 25) :
    Solo L c0 D E (UndF D E κ L.code L.base (C.P3 w.mem K0 (w.lg i)) (C.Q3 w.mem K0 (w.lg i)) mk3) 1 i s w (upt R i (.prog g)) ∧
      Flow D E κ L.code L.base (C.P3 w.mem K0 (w.lg i)) (C.Q3 w.mem K0 (w.lg i)) mk3 := by
  have u2 : F.u = 2 := J.fu
  obtain ⟨run, B⟩ := A.back hi hr (.inr u2) h
  obtain ⟨pc, fx, sp, x, k, -⟩ := h.regs (by show F.u < 3; omega)
  rw [← e1, ← e2]
  refine ⟨?_, by letI : _root_.A64proof.Gcr.Oth := ⟨D, E, True⟩; exact way_out h3⟩
  rw [e1, e2]
  refine Solo.ofF (o := some .lc) ?_ B hi (ite_eq_left rfl) run a rfl
  rw [← e1, ← e2]
  letI : _root_.A64proof.Gcr.Oth := ⟨D, E, True⟩
  refine way_o1 (R := (w.m i).rs) h3 ⟨?_, fun _ _ => rfl, rfl, ?_⟩ ?_ ⟨(k 18 (by decide)), x.1.trans g24.1, x.2.trans g24.2⟩ (w.v i)
  · rw [pc]; show UInt64.ofNat (F.P + 4 * (Sf.ends F.u).headD 0) = _; rw [u2, J.fP]; congr 1
  · rw [fx]; exact J.fz
  · exact sp.trans J.fsp
end

section
variable {C : Rcx} {L : List Ob} {S : Nat → Prop} {p : Nat} {M1 N : Nat → UInt8} {m m0 : A64proof.A} {t ac : UInt64} {PL : Nat → List Ob} {AL : List Ob}

/-- What the collector alone would come to from `m`, where it gives the flag back: `m5`, back in the program.  Memory is the same but for the words that it writes there. -/
structure Rcx.Back (C : Rcx) (ac : UInt64) (m0 m m5 : A64proof.A) : Prop where
  sw : ∃ ρ q p, SweptS C ac m0 m5 ρ q p
  gv : C.Gv ac m m5
  x18 : m5.reg 18 = m.reg 18
  sp : m5.sp = UInt64.ofNat C.sp + 304
  fx : (m5.tp, m5.q) = C.z
  pc : m5.pc = read64 m.mem (C.ea 26)
  /-- it still counts itself, and nobody else has done so; the time is that of its own start -/
  cnt : read64 m.mem 0x10000EE0 = 1
  tm : Tmw m.mem

theorem Bw.ex {a : UInt64} (l : a.toNat + 8 ≤ 2 ^ 64) {y : Nat} (h : Bw a y) : ∃ j : Nat, j < 8 ∧ (a + j.toUInt64).toNat = y := by
  obtain ⟨h1, h2⟩ := h
  have q := an (a := a.toNat) (i := y - a.toNat) (by omega)
  rw [UInt64.ofNat_toNat] at q
  exact ⟨y - a.toNat, by omega, by omega⟩

/-- The collection has not changed the count, nor the time of its start. -/
theorem atRel_cnt [_root_.A64proof.Gcr.Oth] (he : Ended C L S p M1) (H : C.AtRel ac p M1 m) (hC : C.Alb) (hf : C.Fin) (hg : C.Pg) (hF : C.Fs0 ac) {i : Nat} (h : i = 30 ∨ i = 31) : read64 m.mem (C.ea i) = C.r (C.ea i) := by
  obtain ⟨M3, V3, R4, e3, v3, -, E, k4, e4, H4⟩ := H
  have cv : C.G.la = C.G.lb ∨ (C.G.pb ≤ C.G.la ∧ C.G.lb ≤ C.G.pe) := E.ar.elim (fun q => .inl q.2) fun q => .inr q.2.2.2.1
  refine (rd_bytes (hf.loc.tp i (by omega)) fun y hy => (e4.fr y fun j hj => (hF.ae j (by omega) i (by omega) (.inl hj)).symm.not hy).trans
    (ca_out hC.ok.ok cv (hf.off i (by omega) y hy) fun q => ea_nh' hC hf hg (by omega) hy (.inr (.inr q)))).trans ?_
  rw [e3.v i (by omega), v3 i (by omega) (by omega) (by omega)]
  exact he.wv hC hf (by omega) (by omega) (by omega)

/-- **Where the flag is given back all is as `SweptS` says**, but for what is still to do. -/
theorem atRel_back (he : Ended C L S p M1) (H : C.AtRel ac p M1 m) (Q : Stops C m0 t ac N) (HC : @Rcx.Als Oth.none C PL AL) (hf : C.Fin) (hg : C.Pg) (hF : C.Fs ac) (hs : C.So ac) (hc : C.FinC) (hv : C.RelC) (tm : C.r 0x1000FF00 = t <<< (1 : Nat).toUInt64) : ∃ m5, C.Back ac m0 m m5 := by
  obtain ⟨m5, -, T, G⟩ := (rel_gives (m := m) he HC hf hg hF hc hv H .none .none).go
  exact ⟨m5, ⟨_, _, _, he.sweptS T Q HC.toAlb hf hg hF hs⟩, G, T.x18.trans (H.at_ hf Q.first).2.2.2.1.symm, T.sp, T.fx, (T.pc.trans (T.reg 26 (by decide)).symm).trans (G.fr 26 (by decide)),
    (@atRel_cnt _ _ _ _ _ _ _ Oth.none he H HC.toAlb hf hg hF.toFs0 30 (.inl rfl)).trans hf.col,
    ⟨t, (@atRel_cnt _ _ _ _ _ _ _ Oth.none he H HC.toAlb hf hg hF.toFs0 31 (.inr rfl)).trans tm⟩⟩
end

section
variable {D U : Nat → Prop} {C : Rcx} {L : List Ob} {S : Nat → Prop} {p : Nat} {M1 : Nat → UInt8} {m : A64proof.A} {ac : UInt64}
/-- Which words stay is no part of what is said at the end. -/
theorem Ended.unam (he : Ended (C.am D) L S p M1) : Ended C L S p M1 := ⟨he.inv, he.cur, he.rt, he.rest⟩
theorem Rcx.AtRel.unam (H : (C.am D).AtRel ac p M1 m) : C.AtRel ac p M1 m := by
  obtain ⟨M3, V3, R, e, v, x, E, k, w, H⟩ := H
  exact ⟨M3, V3, R, ⟨e.fr, e.v⟩, v, x, ⟨E.tb, E.bd, E.pb, E.b, E.c, E.ar⟩, ⟨k.sp, k.r18, k.r24, k.r25⟩, ⟨w.fr, w.v⟩, H⟩
end

section
variable {L : Wl} {i c0 n b : Nat} {T : Tk} {F : Sf} {s : Stw.S} {w : Ws} {R : Nat → Rl} {κ : Nat → Ans} {l : List KEv}
variable {E : Env} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {M : Nat → UInt8} {va tp a t : UInt64} {code : List UInt32} {base : Nat} {m0 : A64proof.A}
local notation "𝐒" => rcxS E G PL AL m0 M code base a t

/-- **The collection among the others is at its end**: the thread gives the flag back, and memory is, but for what the others have written, as it is in a run that ends in what `SweptS` says; it is still the only one that counts itself. -/
theorem Amid.back (D U : Nat → Prop) (ok : L.Ok) (hc : CollAtS code base a) (h : AtGc E base a M va tp m0) (r : ReadyS E G PL AL M va tp) (ft : (𝐒).Fits) (oe : @Rcx.Oe ⟨D, U, True⟩ 𝐒) (oF : @Ow ⟨D, U, True⟩ ((𝐒).fa (acW M tp)) 51)
    (A : Amid L c0 κ D U (@Rcx.AtEnd ⟨D, U, True⟩ ((𝐒).am D) (acW M tp) l) b i s w R) (hp : (s.th i).pc = .front) (d : Done D (@Rcx.AtEnd ⟨D, U, True⟩ ((𝐒).am D) (acW M tp) l) (w.m i, w.lg i)) (J : (𝐒).Jn T F) (k : F.Ok) (f : F.Of L i)
    (hn : (𝐒).r 0x10000060 = UInt64.ofNat (2 * (c0 + n))) (hs : s.count = n + 1) :
    (read64 w.mem 0x10000EE0 = 1 ∧ Tmw w.mem) ∧ ∃ m' m5, (𝐒).Back (acW M tp) m0 m' m5 ∧ (∀ y, ¬ D y → w.mem y = m'.mem y) ∧ (w.m i).reg = m'.reg ∧
      ∃ n, All L c0 s w (upt R i (.sf { F with K0 := m'.reg } ⟨n, m'.reg 24, m'.reg 25⟩)) := by
  obtain ⟨c1, c2, c3, c4⟩ := hc.all 𝐒 rfl rfl rfl
  obtain ⟨c5, c6, c7⟩ := hc.stp 𝐒 rfl rfl rfl
  have Q := stops_of h r (code := code) (t := t)
  obtain ⟨L1, S, p, M1, m', he, H, x, y, z⟩ := @Amid.give L i c0 b F T s w R κ ((𝐒).am D) (acW M tp) ⟨D, U, True⟩ l n ok A hp d J.am k f ((fin_of h r).am oe) Q.first (by rw [am_fa]; exact oF) hn hs
  obtain ⟨m5, B⟩ := atRel_back he.unam H.unam Q (als_of h r ft) (fin_of h r) (pg_of h r) (fs_of h r) (so_of h r) c3 c7
    ((Q.kM.rd (Q.loc.tp 31 (by decide)) fun j hj => (eaS h r (show 31 < 52 by decide)).ap h r (saS h r (show j < 31 by omega)) ((by decide : ∀ j, j < 8 → (eaL 31).ap (saL j) = true) j hj)).trans (Q.em.v 31 (by decide)))
  have o := (@Rcx.Oe.w ⟨D, U, True⟩ 𝐒 oe)
  have rd : ∀ {i : Nat}, i < 40 → read64 w.mem ((𝐒).ea i) = read64 m'.mem ((𝐒).ea i) := fun {i} hi => rd_bytes (Q.loc.tp i (by omega)) fun y hy => x y fun d => by
    obtain ⟨j, hj, e⟩ := Bw.ex (Q.loc.tp i (by omega)) hy
    exact o i (by omega) j hj (by rw [e]; exact d)
  exact ⟨⟨(rd (i := 30) (by decide)).trans B.cnt, B.tm.imp fun _ e => (rd (i := 31) (by decide)).trans e⟩, m', m5, B, x, y, z⟩
end

section
variable {L : Wl} {i c0 : Nat} {s : Stw.S} {w : Ws} {R : Nat → Rl} {D E : Nat → Prop} {C : Rcx} {l : List KEv} {U : UInt64 → A64proof.A × List KEv → UInt64 → Prop} {μ : UInt64} {m0 m m5 : A64proof.A} {ac : UInt64} {M : Nat → UInt8}

/-- **The thread is back in the program**, with the registers that the collection has made: those of `m5`.  `M`: memory when the flag had been given back; the frame was then as at `m`. -/
theorem Solo.home (S : Solo L c0 D E U μ i s w R) (d : Done D (C.Q3 M m.reg l) (w.m i, w.lg i)) (B : C.Back ac m0 m m5) (fr : ∀ n, n < 28 → read64 M (C.ea n) = read64 m.mem (C.ea n)) :
    ((∃ g, R i = .prog g) ∧ (s.th i).pc = .run ∧ All L c0 s w R) ∧ (∀ r, r < 31 → (w.m i).reg r = m5.reg r) ∧ (w.m i).sp = m5.sp ∧ (w.m i).pc = m5.pc ∧ ((w.m i).tp, (w.m i).q) = (m5.tp, m5.q) := by
  obtain ⟨m', l', g1, q, -, e⟩ := d
  have e : w.m i = m'.lay D g1 := e
  refine ⟨⟨S.pr, S.run, S.all⟩, fun r hr => ?_, ?_, ?_, ?_⟩ <;> rw [e]
  · show m'.reg r = _
    by_cases c : r = 18 ∨ r = 24 ∨ r = 25
    · rcases c with rfl | rfl | rfl
      · exact q.k.1.trans B.x18.symm
      · exact q.k.2.1.trans B.gv.k.1.symm
      · exact q.k.2.2.trans B.gv.k.2.symm
    · obtain ⟨n, hn, rfl⟩ := (by decide : ∀ r, r < 31 → ¬ (r = 18 ∨ r = 24 ∨ r = 25) → ∃ n, n < 28 ∧ frO.getD n 0 = r) r hr c
      rw [q.reg n hn, fr n hn, B.gv.fr n hn]
  · exact q.sp.trans B.sp.symm
  · exact q.pc.trans ((fr 26 (by decide)).trans B.pc.symm)
  · exact q.fx.trans B.fx.symm
end
end A64proof.Gcr
