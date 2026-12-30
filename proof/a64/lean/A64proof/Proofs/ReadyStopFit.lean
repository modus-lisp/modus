import A64proof.Proofs.ReadyStopAll

/-!
# Room at a call for all, by the machine

`ReadyS` says nothing of whether there is room for the copies.  `call_stopped` asks for room for the objects that count (`Rcx.Fits`), and tells it of memory when the collector looks at the first root.
Here the same is told of the machine at the call.  `FitS`: the objects that count (`G.live`) have room; those count that the program's words point to, that one of the 28 registers saved points to,
that a word of the caller's stack does, and that one of six words below it does, which the collector finds in its frame with whatever was there before.  `FitS.fits`: that is enough.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- Words in the collector's frame, from 304 below the caller's SP, that it does not write before it looks at them. -/
def stale : List Nat := [4, 5, 6, 7, 26, 37]

/-- **There is room for what counts**, at a call of the machine `m`. -/
structure FitS (E : Env) (G : Geo) (PL : Nat → List Ob) (AL : List Ob) (M : Nat → UInt8) (va tp : UInt64) (m : A64proof.A) : Prop where
  room : (va.toNat - G.lo) + (G.lb - G.la) ≤ G.te - G.ts ∨
    ∀ l : List (Nat × Bool), l.Pairwise (fun a b => a.1 ≠ b.1) → (∀ a ∈ l, Sta G M a.1 a.2 ∧ G.live a.1) → (l.map fun a => szs M a.1 a.2).sum ≤ G.te - G.ts
  /-- what an object that counts points to counts -/
  cls : ∀ x k i y j, Sta G M x k → G.live x → 8 * i < szs M x k → Sw M x k i → Isp G M (read64 M (UInt64.ofNat (x + 8 * i))) y j → G.live y
  /-- so does what a root points to: one of the caller's that is not on its stack, or one of the others' -/
  oth : ∀ c, Rw M tp c ∨ (othAt G M tp).Oth PL AL c → ∀ x k, Isp G M (read64 m.mem (UInt64.ofNat c)) x k → G.live x
  /-- and the registers -/
  reg : ∀ i, i < 28 → ∀ x k, Isp G M (m.reg (frO.getD i 0)) x k → G.live x
  /-- and the stack, with those six words -/
  stk : ∀ i, i ∈ stale ∨ 38 ≤ i → m.sp.toNat - 304 + 8 * i < E.hi → ∀ x k, Isp G M (read64 m.mem (UInt64.ofNat (m.sp.toNat - 304 + 8 * i))) x k → G.live x

section
variable {E : Env} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {M : Nat → UInt8} {va tp a t : UInt64} {code : List UInt32} {base : Nat} {m : A64proof.A}
variable (h : AtGc E base a M va tp m) (r : ReadyS E G PL AL M va tp)
local notation "𝐂" => rcx E G m M code base a t
local notation "𝐒" => rcxS E G PL AL m M code base a t

include h r
/-- The heap and the marks are the program's. -/
theorem s_heapM {y : Nat} (hy : G.H y ∨ G.In y) : (𝐒).M0 y = M y := by
  have lt : y < 2 ^ 64 := by
    have ho := r.ok
    rcases hy with q | q | q
    · have := (ho.cov y q).2; have := ho.bm.pe; omega
    · exact Nat.lt_trans q.2 ho.bm.b
    · exact Nat.lt_trans q.2 ho.bm.c
  have := h.heap _ (r.mine y hy)
  rw [on lt] at this
  exact (s_heap h r hy).trans this

/-- A root whose word the collector has not written. -/
theorem s_rd {c : Nat} (hc : (𝐒).D c) (n1 : ∀ i, i < 40 → c ≠ ((𝐒).ea i).toNat) (n2 : ∀ j, j < 8 → c ≠ ((𝐒).sa (acW M tp) j).toNat) : read64 (𝐒).M0 (UInt64.ofNat c) = read64 m.mem (UInt64.ofNat c) := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  have a8 := h.al
  obtain ⟨c1, c2, c3⟩ := s_D h r hc
  refine rd_agree (by omega) fun b h1 h2 => m0_off h r (code := code) (t := t) (fun j hj q => ?_) fun i hi q => ?_
  · have d := (so_of h r (code := code) (t := t) (base := base)).rt j hj c hc
    have n := n2 j hj
    have q : Bw ((𝐒).sa (acW M tp) j) b := q
    unfold Bw at q; omega
  · have e := eaS h r (code := code) (base := base) (t := t) (show i < 52 by omega)
    have n := n1 i hi
    have q : Bw ((𝐒).ea i) b := q
    rcases (by decide +kernel : ∀ i, i < 40 → (∃ n, n < 400 ∧ eaL i = .f n ∧ n % 8 = 0) ∨ ∃ n, n < 11 ∧ eaL i = .l n) i hi with ⟨n, -, k, n8⟩ | ⟨n, n1, k⟩ <;> rw [k] at e
    · obtain ⟨-, e⟩ := e; unfold Bw at q; omega
    · have := s_rL h r (i := n) (by omega) e hc; unfold Bw at q; omega

/-- **What the collector asks for**, if it is so of the machine at the call. -/
theorem FitS.fits (f : FitS E G PL AL M va tp m) : (𝐒).Fits := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  have a8 := h.al; have l2 := r.s2; have ho := r.ok
  have bit : ∀ j z, G.H z → bitAt (𝐒).M0 (G.base j) G.pb z = bitAt M (G.base j) G.pb z := fun j z hz => bitAt_agree j (ho.cov z hz).1 (ho.cov z hz).2 fun y hy => s_heapM h r (.inr hy)
  have FH : ∀ {x}, G.F x → G.H x := fun q => q.elim .inl fun q => .inr (.inr q)
  have sta : ∀ {x k}, Sta G (𝐒).M0 x k → Sta G M x k := fun {x k} s => ⟨s.al, s.src, (bit false x (FH s.src)).symm.trans s.start, (bit true x (FH s.src)).symm.trans s.kind⟩
  have isp : ∀ {w x k}, Isp G (𝐒).M0 w x k → Isp G M w x k := fun {w x k} s => ⟨s.eq, s.al, s.src, (bit false x (FH s.src)).symm.trans s.start, (bit true x (FH s.src)).symm.trans s.kind⟩
  have wd : ∀ {x k i}, Sta G M x k → 8 * i < szs M x k → read64 (𝐒).M0 (UInt64.ofNat (x + 8 * i)) = read64 M (UInt64.ofNat (x + 8 * i)) := fun {x k i} s hi => by
    obtain ⟨-, -, b⟩ := r.kept.at_ s
    have z := szs16 M x k; have hh := r.kept.wf.hi; have lim := ho.lim
    exact rd_agree (by omega) fun y h1 h2 => s_heapM h r (.inl (b.elim (fun b => .inl (by omega)) fun b => .inr (.inr (by omega))))
  have w0 : ∀ {x k}, Sta G M x k → read64 (𝐒).M0 (UInt64.ofNat x) = read64 M (UInt64.ofNat x) := fun {x k} s => wd (i := 0) s (r.kept.at_ s).1
  have sz : ∀ {x k}, Sta G M x k → szs (𝐒).M0 x k = szs M x k := fun {x k} s => by unfold szs; rw [w0 s]
  refine ⟨?_, fun x k i y j s v hi sw q => ?_, fun c hc x k q => ?_⟩
  · show ((m.reg 24).toNat - G.lo) + (G.lb - G.la) ≤ G.te - G.ts ∨ _
    rw [h.r24]
    refine f.room.imp id fun f l nd hl => ?_
    rw [show (l.map fun a => szs (𝐒).M0 a.1 a.2) = l.map fun a => szs M a.1 a.2 from List.map_congr_left fun a ha => sz (sta (hl a ha).1)]
    exact f l nd fun a ha => ⟨sta (hl a ha).1, (hl a ha).2⟩
  · have s := sta s
    rw [sz s] at hi
    rw [wd s hi] at q
    exact f.cls x k i y j s v hi (by unfold Sw at sw ⊢; rwa [w0 s] at sw) (isp q)
  · have q := isp q
    have fr : ∀ i, i < 28 → read64 (𝐒).M0 ((𝐒).ea i) = m.reg (frO.getD i 0) := fun i hi => by
      have Q := stops_of h r (code := code) (base := base) (t := t)
      refine (Q.kM.rd (Q.loc.tp i (by omega)) fun j hj => (so_of h r).fr i hi j hj).trans ((Q.em.v i (by omega)).trans ?_)
      unfold Rcx.ev; rw [ite_eq_left hi]; unfold A64proof.A.rs; rw [ite_eq_right (fr31 i hi)]
    -- a word is that one of the frame
    have at_ : ∀ {w : UInt64} {n : Nat}, IsAt M tp m.sp w (.f n) → c + 352 = m.sp.toNat + n → UInt64.ofNat c = w := fun {w n} e e' => UInt64.toNat_inj.mp (by rw [on (by have := w.toNat_lt; have := e.2; omega)]; have := e.2; omega)
    have Ea := fun {i} (hi : i < 52) => eaS h r (code := code) (base := base) (t := t) hi
    have Sa := fun {i} (hi : i < 31) => saS h r (code := code) (base := base) (t := t) hi
    have ne : ∀ {w : UInt64} {n : Nat}, IsAt M tp m.sp w (.l n) → n < 91 → c ≠ w.toNat := fun {w n} e hn e' => by have := s_rL h r (i := n) hn e hc; omega
    rcases s_Dd.mp hc with ⟨i, e, lt⟩ | o
    · subst e
      by_cases c0 : i < 4
      · exfalso
        have Q := stops_of h r (code := code) (base := base) (t := t)
        obtain ⟨v0, v1, -, v3, -, -⟩ := Q.vals
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · rw [at_ (Sa (i := 0) (by decide)) (by omega)] at q
          rw [show read64 (𝐒).M0 ((𝐒).sa (acW M tp) 0) = _ from v0] at q
          have t4 := r.tb4
          rw [show (𝐒).da + 0x13000 = (othAt G M tp).tb by rw [(s_u h r).2.2.1]; rfl] at q
          exact even_np (by omega) _ _ q
        · rw [at_ (Sa (i := 1) (by decide)) (by omega)] at q
          rw [show read64 (𝐒).M0 ((𝐒).sa (acW M tp) 1) = _ from v1] at q
          refine even_np ?_ _ _ q
          unfold Rcx.tok; rw [(s_u h r).2.1, r.cpu]; decide
        · rw [at_ (Sa (i := 3) (by decide)) (by omega)] at q
          rw [show read64 (𝐒).M0 ((𝐒).sa (acW M tp) 3) = _ from v3] at q
          have e := q.eq; have n := q.src
          have x0 : x = 0 := by have : (1 : UInt64).toNat = 1 := rfl; cases k <;> simp [tg] at e <;> omega
          rw [x0] at n; exact r.z1 (n.elim .inl fun n => .inr (.inr n))
        · rw [at_ (Sa (i := 4) (by decide)) (by omega)] at q
          have v4 : read64 (𝐒).M0 ((𝐒).sa (acW M tp) 4) = 16 := by
            have k0 : read64 ((𝐒).sC (acW M tp) (𝐂).M0) ((𝐒).sa (acW M tp) 4) = 16 := by
              unfold Rcx.sC Rcx.sK
              rw [Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide)]; exact read64_write64 _ _ _
            rw [Q.mem]; unfold Rcx.sm; split
            · rw [Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide)]; exact k0
            · exact k0
          rw [v4] at q; exact even_np (by decide) _ _ q
      · by_cases c1 : i ∈ stale ∨ 38 ≤ i
        · rw [s_rd h r hc (fun j hj e => ?_) fun j hj e => ?_] at q
          · exact f.stk i c1 lt x k q
          · have A := Ea (i := j) (by omega)
            rcases (by decide +kernel : ∀ i, i < 40 → (∃ n, n < 400 ∧ eaL i = .f n ∧ 48 ≤ n ∧ n < 352 ∧ (n - 48) / 8 ∉ stale) ∨ ∃ n, n < 11 ∧ eaL i = .l n) j hj with ⟨n, -, k, n1, n2, n3⟩ | ⟨n, n1, k⟩ <;> rw [k] at A
            · have := A.2
              rcases c1 with c1 | c1
              · exact n3 (by rw [show (n - 48) / 8 = i by omega]; exact c1)
              · omega
            · exact ne A (by omega) e
          · have A := Sa (i := j) (by omega)
            rcases (by decide +kernel : ∀ i, i < 8 → (∃ n, n < 400 ∧ saL i = .f n ∧ 48 ≤ n ∧ n < 80) ∨ ∃ n, n < 91 ∧ saL i = .l n) j hj with ⟨n, -, k, n1, n2⟩ | ⟨n, n1, k⟩ <;> rw [k] at A
            · have := A.2; omega
            · exact ne A n1 e
        · have : (8 ≤ i ∧ i < 26) ∨ (27 ≤ i ∧ i < 37) := by simp only [stale, List.mem_cons, List.not_mem_nil, or_false] at c1; omega
          have : ∃ j, j < 28 ∧ eaL j = .f (48 + 8 * i) := by
            rcases this with t | t
            · exact ⟨i - 8, by omega, by unfold eaL; rw [ite_eq_left (by omega)]; congr 1; omega⟩
            · exact ⟨i - 9, by omega, by unfold eaL; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega⟩
          obtain ⟨j, hj, k'⟩ := this
          have A := Ea (i := j) (by omega)
          rw [k'] at A
          rw [at_ A (by omega), fr j hj] at q
          exact f.reg j hj x k q
    · rw [h.tp] at o
      have R := s_R h r o
      have nS : ∀ {n}, n + 8 ≤ 352 → c + 352 ≠ m.sp.toNat + n := fun p e => (R.1.2.2 c (Nat.le_refl _) (by omega)).2.2.1 (by unfold Env.Sb; omega)
      rw [s_rd h r hc (fun j hj e => ?_) fun j hj e => ?_] at q
      · exact f.oth c o x k q
      · have A := Ea (i := j) (by omega)
        rcases (by decide +kernel : ∀ i, i < 40 → (∃ n, n < 400 ∧ eaL i = .f n) ∨ ∃ n, n < 11 ∧ eaL i = .l n) j hj with ⟨n, -, k⟩ | ⟨n, n1, k⟩ <;> rw [k] at A
        · exact nS A.1 (by have := A.2; omega)
        · exact ne A (by omega) e
      · have A := Sa (i := j) (by omega)
        rcases (by decide +kernel : ∀ i, i < 8 → (∃ n, n < 400 ∧ saL i = .f n) ∨ ∃ n, n < 91 ∧ saL i = .l n) j hj with ⟨n, -, k⟩ | ⟨n, n1, k⟩ <;> rw [k] at A
        · exact nS A.1 (by have := A.2; omega)
        · exact ne A n1 e
end
end A64proof.Gcr
