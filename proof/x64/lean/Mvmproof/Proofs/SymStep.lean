import Mvmproof.Proofs.Sym
import Mvmproof.Proofs.Hosted

/-!
# One instruction on symbols, and a whole run
-/
namespace Mvmproof
variable [Gca]

section
variable {ρ : Val} {A0 A : Act} {n : Nat} {s : Sy} {K : Nat → Bool} {E : Env} {gc : Bool}
variable {P : Prog} {f z pc : Nat} {F : Fn} {Λ : Amb}


theorem inReg_ns {d : Nat} (h : inReg d = true) (v : Nat) : (spilled d && v == 16) = false := by rw [(inReg_ok h).2]; rfl

theorem chk_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) {ck : Chk} {d a b : Nat}
    (hb : F.body[pc]? = some (.chk ck d a b)) (id : inReg d = true) (ia : inReg a = true) (ib : inReg b = true) {x y e : T}
    (hx : gr s.r a = some x) (hy : gr s.r b = some y) (he : e.w ρ = chkVal ck (x.w ρ) (y.w ρ)) (hv : chkOv ck (x.w ρ) (y.w ρ) = false) :
    Goes E P gc f z ρ A0 F.n pc A K (pc + 1) { s with r := s.r.set d (some e), cc := none } := by
  have ⟨ka, ra⟩ := H.r _ _ hx
  have ⟨kb, rb⟩ := H.r _ _ hy
  have h1 : step A.s (chkOp ck d a b) = .next (A.s.set d (e.w ρ)).clobber := by cases ck <;> simp only [chkOp, step, he, chkVal, ra, rb]
  have h2 : (chkOp ck d a b).ok := by cases ck <;> exact ⟨(inReg_ok id).1, (inReg_ok ia).1, (inReg_ok ib).1⟩
  have h3 : ∀ v ∈ uses (chkOp ck d a b), K v = false := by cases ck <;> simp [chkOp, uses, ka, kb]
  have h4 : ∀ v, kAfter (chkOp ck d a b) K v = (K v && !decide (v ∈ [d])) := fun v => by
    cases ck <;> simp [chkOp, kAfter, kO, clob, inReg_ns id, defs, kdef]
  refine ⟨_, _, ?_, fun R hR => .chk hF hz hb h2 h3 (by rw [ra, rb]; exact hv) h1 hR⟩
  exact { H with
    cc := fun _ _ _ h => by cases h
    r := fun v x h => by
      rw [h4]
      show _ ∧ upd A.s.reg d (e.w ρ) v = _
      rcases gr_set h with ⟨rfl, h'⟩ | ⟨hne, h'⟩
      · cases h'; simp [upd]
      · have := H.r _ _ h'; simp [upd, this.1, this.2, hne] }

theorem push_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) {r : Nat}
    (hb : F.body[pc]? = some (.fr (.push r))) (ir : inReg r = true) :
    Goes E P gc f z ρ A0 F.n pc A K (pc + 1) { s with st := gr s.r r :: s.st } := by
  refine ⟨_, _, ?_, fun R hR => .fr hF hz hb (inReg_ok ir).1 (by simp [usesF]) rfl hR⟩
  exact { H with
    st := ⟨fun t ht => by have ⟨ka, ra⟩ := H.r _ _ ht; simp [known, ka, ra], H.st⟩
    r := fun v x h => by have := H.r v x h; simp only [kF, inReg_ns ir, Bool.or_false]; exact this }

/-- A pop of a word nobody knows. -/
theorem pop0_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) {d : Nat}
    (hb : F.body[pc]? = some (.fr (.pop d))) (id : inReg d = true) {st : List (Option T)} (hs : s.st = none :: st) :
    Goes E P gc f z ρ A0 F.n pc A K (pc + 1) { s with r := s.r.set d none, st := st } := by
  have h0 := H.st; rw [hs] at h0
  match hA : A.stack, h0 with
  | w :: m, h0 =>
    cases w with
    | none =>
      refine ⟨{ A with stack := m }, _, ?_, fun R hR => .fr hF hz hb (inReg_ok id).1 (by simp [usesF]) (by simp only [stepF, hA]) hR⟩
      exact { H with
        st := h0.2
        r := fun v x h => by
          rcases gr_set h with ⟨_, h'⟩ | ⟨hne, h'⟩
          · cases h'
          · have := H.r _ _ h'; exact ⟨by simp only [kF, inReg_ns id, hA]; simp [this.1, hne], this.2⟩ }
    | some w =>
      refine ⟨{ A.set d w with stack := m }, _, ?_, fun R hR => .fr hF hz hb (inReg_ok id).1 (by simp [usesF]) (by simp only [stepF, hA]) hR⟩
      exact { H with
        st := h0.2
        r := fun v x h => by
          rcases gr_set h with ⟨_, h'⟩ | ⟨hne, h'⟩
          · cases h'
          · have := H.r _ _ h'; exact ⟨by simp only [kF, inReg_ns id, hA]; simp [this.1, hne], by show upd A.s.reg d w v = _; simp [upd, this.2, hne]⟩ }

theorem set_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) {i : Ins}
    (hb : F.body[pc]? = some i) {d : Nat} (id : inReg d = true) {x : T}
    {st : List (Option T)}
    (hi : (i = .fr (.pop d) ∧ s.st = some x :: st) ∨ ∃ j, i = .fr (.slotRef d j) ∧ gr s.sl j = some x ∧ st = s.st) :
    Goes E P gc f z ρ A0 F.n pc A K (pc + 1) { s with r := s.r.set d (some x), st := st } := by
  have hr : ∀ (K' : Nat → Bool), (∀ v, v = d ∨ K v = false → K' v = false) → ∀ v y, gr (s.r.set d (some x)) v = some y →
      K' v = false ∧ upd A.s.reg d (x.w ρ) v = y.w ρ := by
    intro K' hK v y h
    rcases gr_set h with ⟨rfl, h'⟩ | ⟨hne, h'⟩
    · cases h'; exact ⟨hK _ (.inl rfl), by simp [upd]⟩
    · have := H.r _ _ h'; exact ⟨hK _ (.inr this.1), by simp [upd, this.2, hne]⟩
  rcases hi with ⟨rfl, hs⟩ | ⟨j, rfl, hj, rfl⟩
  · obtain ⟨m, hst, hm⟩ : ∃ m, A.stack = some (x.w ρ) :: m ∧ SymSt ρ st m := by
      have h0 := H.st; rw [hs] at h0
      match hA : A.stack, h0 with
      | w :: m, h0 => exact ⟨m, by rw [h0.1 x rfl], h0.2⟩
    refine ⟨{ A.set d (x.w ρ) with stack := m }, _, ?_, fun R hR => .fr hF hz hb (inReg_ok id).1 (by simp [usesF]) (by simp only [stepF, hst]) hR⟩
    exact { H with
      st := hm
      r := hr _ fun v h => by simp only [kF, inReg_ns id, hst]; rcases h with rfl | h <;> simp [*] }
  · have hl : j < F.n := by
      rw [← H.len]; unfold gr at hj
      by_cases h : j < s.sl.length
      · exact h
      · rw [List.getElem?_eq_none (by omega)] at hj; cases hj
    refine ⟨A.set d (x.w ρ), _, ?_, fun R hR => .fr hF hz hb (inReg_ok id).1 (by simp [usesF]) (by simp only [stepF, hl, if_true, H.sl _ _ hj, Option.map_some]) hR⟩
    exact { H with r := hr _ fun v h => by simp only [kF, inReg_ns id]; rcases h with rfl | h <;> simp [*] }

theorem slotSet_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) {i r : Nat}
    (hb : F.body[pc]? = some (.fr (.slotSet i r))) (ir : inReg r = true) (hi : i < s.sl.length) :
    Goes E P gc f z ρ A0 F.n pc A K (pc + 1) { s with sl := s.sl.set i (gr s.r r) } := by
  refine ⟨_, K, ?_, fun R hR => .fr hF hz hb (inReg_ok ir).1 (by simp [usesF]) (by simp only [stepF, H.len ▸ hi, if_true]; rfl) hR⟩
  exact { H with
    len := by rw [List.length_set]; exact H.len
    sl := fun j y h => by
      show (if j = i then known K A.s r else A.slot j) = _
      rcases gr_set h with ⟨rfl, h'⟩ | ⟨hne, h'⟩
      · have ⟨ka, ra⟩ := H.r _ _ h'
        simp [known, ka, ra]
      · rw [if_neg hne]; exact H.sl _ _ h' }

theorem enter_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) {np : Nat}
    (hb : F.body[pc]? = some (.fr (.enter np))) (h4 : np ≤ 4) (hn : np ≤ s.sl.length) :
    Goes E P gc f z ρ A0 F.n pc A K (pc + 1) s := by
  have e : np - 4 = 0 := by omega
  refine ⟨A, _, ?_, fun R hR => .fr hF hz hb trivial (by simp [usesF]) (by simp only [stepF, e, Nat.zero_le, H.len ▸ hn, and_self, if_true]; rfl) hR⟩
  exact { H with r := fun v x h => by have := H.r v x h; simp [kF, this, show ¬ 4 < np by omega] }

theorem toU32 {i : Nat} (h : i < 2 ^ 32) : i.toUInt64.toNat = i := by
  rw [show i.toUInt64 = UInt64.ofNat i from rfl, UInt64.toNat_ofNat']; omega

theorem writeN_at (M : Nat → UInt8) (a v : UInt64) {w i : Nat} (hi : i < w) (hw : w < 2 ^ 32) :
    writeN M a v w (a + i.toUInt64).toNat = (v >>> (8 * i.toUInt64)).toUInt8 := by
  simp only [writeN, UInt64.ofNat_toNat]
  rw [show a + i.toUInt64 - a = i.toUInt64 by rw [UInt64.add_comm, UInt64.add_sub_cancel], if_pos ⟨by rw [toU32 (by omega)]; exact hi, toNat_lt64 _⟩]

theorem readZ_writeN4 (M : Nat → UInt8) (a : UInt64) {k : Nat} (hk : k < 256) : readZ (writeN M a (UInt64.ofNat k) 4) a 4 = UInt64.ofNat k := by
  have h := fun i (hi : i < 4) => writeN_at M a (UInt64.ofNat k) hi (by decide)
  simp only [readZ, List.range, List.range.loop, List.foldr]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  clear h; revert k; decide +kernel

theorem nargs_mv (fs : UInt64) (i : Nat) (hi : i < 4) : 8 ≤ (fs + nargsA + i.toUInt64 - (fs + mvA)).toNat := by
  rw [show fs + nargsA + i.toUInt64 = 0xC0 + i.toUInt64 + (fs + mvA) by
    rw [show nargsA = mvA + 0xC0 by decide, ← UInt64.add_assoc fs, UInt64.add_assoc (fs + mvA), UInt64.add_comm (fs + mvA)], UInt64.add_sub_cancel]
  have : ∀ i, i < 4 → 8 ≤ (0xC0 + i.toUInt64).toNat := by decide
  exact this i hi

theorem ccN (fs : UInt64) {i : Nat} (h : i < 4) : CcW fs (fs + nargsA + i.toUInt64) :=
  .inl (by rw [UInt64.add_comm (fs + nargsA), UInt64.add_sub_cancel, toU32 (by omega)]; exact h)
theorem ccM (fs : UInt64) {i : Nat} (h : i < 8) : CcW fs (fs + mvA + i.toUInt64) :=
  .inr (by rw [UInt64.add_comm (fs + mvA), UInt64.add_sub_cancel, toU32 (by omega)]; exact h)

/-- The memory changed, and what is known of it.  (A memory of its own, so that the kernel need not unfold it.) -/
theorem Rep1.setMem (H : Rep1 ρ A0 n s A K) {M : Nat → UInt8} {na : Option T}
    (h1 : ∀ e, na = some e → readZ M (A0.sb.fs + nargsA) 4 = e.w ρ) (h2 : ∀ y : UInt64, ¬ CcW A0.sb.fs y → M y.toNat = s.m.mm ρ y.toNat) :
    Rep1 ρ A0 n { s with na := na } { A with s := { A.s with mem := M } } K :=
  { H with r := H.r, cc := H.cc, na := h1, m := h2 }

/-! From here on the runs write the words of the hosted thread's window, or go through what does. -/
variable [Hosted]

theorem setNargs_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) (W : ∀ y, CcW A0.sb.fs y → E.O y) {k : Nat}
    (hb : F.body[pc]? = some (.tls (.setNargs k))) (hk : k < 256) :
    Goes E P gc f z ρ A0 F.n pc A K (pc + 1) { s with na := some (.k (UInt64.ofNat k)) } := by
  have hs : ∀ i : Nat, i < 4 → E.O (A.sb.fs + nargsA + i.toUInt64) := fun i hi => W _ (by rw [H.sb]; exact ccN _ hi)
  have h1 : readZ (writeN A.s.mem (A.sb.fs + nargsA) (UInt64.ofNat k) 4) (A0.sb.fs + nargsA) 4 = UInt64.ofNat k := by
    rw [H.sb]; exact readZ_writeN4 _ _ hk
  have h2 : ∀ y : UInt64, ¬ CcW A0.sb.fs y → writeN A.s.mem (A.sb.fs + nargsA) (UInt64.ofNat k) 4 y.toNat = s.m.mm ρ y.toNat := fun y hy =>
    (writeN_other _ _ _ _ _ (by rw [H.sb]; exact Nat.le_of_not_lt fun h => hy (.inl h))).trans (H.m y hy)
  refine ⟨{ A with s := { A.s with mem := writeN A.s.mem (A.sb.fs + nargsA) (UInt64.ofNat k) 4 } }, K, ?_, fun R hR => .tlsH hF hz hb hk (by simp [TOp.uses]) hs hR⟩
  exact H.setMem (fun e h => by cases h; exact h1) h2

theorem setMv_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) (W : ∀ y, CcW A0.sb.fs y → E.O y) {k : Nat}
    (hb : F.body[pc]? = some (.tls (.setMv k))) (hk : k < 256) : Goes E P gc f z ρ A0 F.n pc A K (pc + 1) s := by
  have hs : ∀ i : Nat, i < 8 → E.O (A.sb.fs + mvA + i.toUInt64) := fun i hi => W _ (by rw [H.sb]; exact ccM _ hi)
  have h1 : readZ (writeN A.s.mem (A.sb.fs + mvA) (UInt64.ofNat (2 * k)) 8) (A0.sb.fs + nargsA) 4 = readZ A.s.mem (A0.sb.fs + nargsA) 4 := by
    rw [H.sb]; exact readZ_congr fun i hi => writeN_other _ _ _ _ _ (nargs_mv _ i hi)
  have h2 : ∀ y : UInt64, ¬ CcW A0.sb.fs y → writeN A.s.mem (A.sb.fs + mvA) (UInt64.ofNat (2 * k)) 8 y.toNat = s.m.mm ρ y.toNat := fun y hy =>
    (writeN_other _ _ _ _ _ (by rw [H.sb]; exact Nat.le_of_not_lt fun h => hy (.inr h))).trans (H.m y hy)
  refine ⟨{ A with s := { A.s with mem := writeN A.s.mem (A.sb.fs + mvA) (UInt64.ofNat (2 * k)) 8 } }, K, ?_, fun R hR => .tlsH hF hz hb hk (by simp [TOp.uses]) hs hR⟩
  exact H.setMem (na := s.na) (fun e h => h1.trans (H.na e h)) h2

theorem getNargs_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) (W : ∀ y, CcW A0.sb.fs y → E.O y) {d : Nat}
    (hb : F.body[pc]? = some (.tls (.getNargs d))) (id : inReg d = true) {e : T} (he : s.na = some e) :
    Goes E P gc f z ρ A0 F.n pc A K (pc + 1) { s with r := (s.r.set 16 none).set d (some (e.shl' 1)), cc := none } := by
  refine ⟨_, _, ?_, fun R hR => .tlsH hF hz hb (inReg_ok id).1 (by simp [TOp.uses]) (fun i hi => W _ (by rw [H.sb]; exact ccN _ hi)) hR⟩
  exact { H with
    cc := fun _ _ _ h => by cases h
    r := fun v x h => by
      show (if v = d then false else K v || v == 16) = false ∧ upd A.s.reg d (readZ A.s.mem (A.sb.fs + nargsA) 4 <<< 1) v = _
      rcases gr_set h with ⟨rfl, h'⟩ | ⟨hne, h'⟩
      · cases h'; refine ⟨if_pos rfl, ?_⟩; rw [H.sb, H.na e he, T.shl'_w]; simp only [upd, if_true]; rfl
      · rcases gr_set h' with ⟨_, h2⟩ | ⟨hne', h2⟩
        · cases h2
        · have := H.r _ _ h2; simp [upd, this.1, this.2, hne, hne'] }

theorem cpuRef_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) (Gs : (ρ.x gsV).1 = A0.sb.gs) {d off : Nat}
    (hb : F.body[pc]? = some (.tls (.cpuRef d off))) (id : inReg d = true) (ho : off < 65536)
    (hc : (C.rd (T.add' (.x gsV) (.k (UInt64.ofNat off))) 8).holds ρ E gc A0.sb.fs) :
    Goes E P gc f z ρ A0 F.n pc A K (pc + 1) { s with r := s.r.set d (some (.ld s.m (T.add' (.x gsV) (.k (UInt64.ofNat off))) 8)) } := by
  have h8 := H.read hc
  have e : (T.add' (.x gsV) (.k (UInt64.ofNat off))).w ρ = A.sb.gs + UInt64.ofNat off := by rw [T.add'_w, T.x_w, T.k_w, Gs, H.sb]
  refine ⟨_, _, ?_, fun R hR => .tlsH hF hz hb ⟨(inReg_ok id).1, ho⟩ (by simp [TOp.uses]) (fun i hi => ?_) hR⟩
  · exact { H with
      r := fun v x h => by
        show ((K v || (spilled d && v == 16)) && v != d) = false ∧ upd A.s.reg d (readZ A.s.mem (A.sb.gs + UInt64.ofNat off) 8) v = _
        rcases gr_set h with ⟨rfl, h'⟩ | ⟨hne, h'⟩
        · cases h'; rw [← h8, e]; simp [upd]
        · have := H.r _ _ h'; simp [upd, this.1, this.2, hne, (inReg_ok id).2] }
  · show E.O (A.sb.gs + UInt64.ofNat off + _); rw [← e]; exact (hc i hi).1

theorem winLd_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) (Fs : (ρ.x fsV).1 = A0.sb.fs) {d a w : Nat} {x : T}
    (hb : F.body[pc]? = some (.tls (.load d a w))) (hx : gr s.r a = some x) (id : inReg d = true) (ia : inReg a = true) (hw : w < 4)
    (hc : (C.rd (T.add' (.x fsV) x) (2 ^ w)).holds ρ E gc A0.sb.fs) :
    Goes E P gc f z ρ A0 F.n pc A K (pc + 1) { s with r := s.r.set d (some (.ld s.m (T.add' (.x fsV) x) (2 ^ w))) } := by
  have h8 := H.read hc
  have ⟨ka, ra⟩ := H.r _ _ hx
  have e : (T.add' (.x fsV) x).w ρ = A.sb.fs + A.s.reg a := by rw [T.add'_w, T.x_w, Fs, H.sb, ra]
  refine ⟨_, _, ?_, fun R hR => .tlsH hF hz hb ⟨(inReg_ok id).1, (inReg_ok ia).1, hw⟩ (by simp [TOp.uses, ka]) (fun i hi => ?_) hR⟩
  · exact { H with
      r := fun v y h => by
        show ((K v && v != d) || ((spilled d || spilled a) && v == 16 && v != d)) = false ∧ upd A.s.reg d (readZ A.s.mem (A.sb.fs + A.s.reg a) (2 ^ w)) v = _
        rcases gr_set h with ⟨rfl, h'⟩ | ⟨hne, h'⟩
        · cases h'; rw [← h8, e]; simp [upd]
        · have := H.r _ _ h'; simp [upd, this.1, this.2, hne, (inReg_ok id).2, (inReg_ok ia).2] }
  · show E.O (A.sb.fs + A.s.reg a + _); rw [← e]; exact (hc i hi).1

theorem winSt_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) (Fs : (ρ.x fsV).1 = A0.sb.fs) {a v w : Nat} {x y : T}
    (hb : F.body[pc]? = some (.tls (.store a v w))) (hx : gr s.r a = some x) (hy : gr s.r v = some y) (ia : inReg a = true) (iv : inReg v = true) (hw : w < 4)
    (hc : (C.wr (T.add' (.x fsV) x) (2 ^ w)).holds ρ E gc A0.sb.fs) :
    Goes E P gc f z ρ A0 F.n pc A K (pc + 1) { s with m := .wr s.m (T.add' (.x fsV) x) y (2 ^ w) } := by
  have ⟨ka, ra⟩ := H.r _ _ hx
  have ⟨kv, rv⟩ := H.r _ _ hy
  have ⟨w1, w2⟩ := H.wrote (v := y) hc
  have e : (T.add' (.x fsV) x).w ρ = A.sb.fs + A.s.reg a := by rw [T.add'_w, T.x_w, Fs, H.sb, ra]
  refine ⟨_, _, ?_, fun R hR => .tlsH hF hz hb ⟨(inReg_ok ia).1, (inReg_ok iv).1, hw⟩ (by simp [TOp.uses, ka, kv]) (fun i hi => ?_) hR⟩
  · exact { H with
      r := fun v x h => H.r v x h
      na := fun e' h => by show readZ (writeN A.s.mem (A.sb.fs + A.s.reg a) (A.s.reg v) _) _ _ = _; rw [← e, rv, w1]; exact H.na e' h
      m := fun y' h => by show writeN A.s.mem (A.sb.fs + A.s.reg a) (A.s.reg v) _ _ = _; rw [← e, rv]; exact w2 y' h }
  · show E.O (A.sb.fs + A.s.reg a + _); rw [← e]; exact (hc i hi).1

theorem call_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (Gs : Λ.Ok ρ A0.sb) (W : ∀ y, CcW A0.sb.fs y → E.O y) {g : Nat} {S : Summ}
    (hb : F.body[pc]? = some (.call g)) (hz : frameBytes F.n + 8 * A.stack.length + 40 + (8 + S.need) ≤ z) (SU : SumOk E P gc Λ g S) (hn : S.n ≤ 4)
    (hna : s.na = some (.k (UInt64.ofNat S.na))) (h19 : gr s.r 19 = some (.k nilWord)) (ha : (List.range 19).all (fun i => (s.arg S.n i).isSome) = true)
    {e : T} (he : e.w ρ = (S.res.sub1 (s.args S.n) s.m).w ρ) (hc : ∀ c ∈ S.cs.map (·.sub1 (s.args S.n) s.m), c.holds ρ E gc A0.sb.fs) :
    Goes E P gc f z ρ A0 F.n pc A K (pc + 1)
      { s with r := [none, none, none, none, gr s.r 4, none, none, none, none, none, none, none, none, none, none, none, some e, gr s.r 17, gr s.r 18, gr s.r 19],
               cc := none, na := none, m := S.m.sub1 (s.args S.n) s.m } := by
  have hx : ∀ i, i < 19 → ((ρ.sub1 (s.args S.n) s.m).x i) = ((s.arg S.n i).getD (.k 0)).ev ρ := fun i hi => by
    simp only [Val.sub1, Sy.args, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  have hg : ∀ i, 19 ≤ i → ((ρ.sub1 (s.args S.n) s.m).x i) = ρ.x i := fun i hi => by
    simp only [Val.sub1, Sy.args, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simpa using hi)]; rfl
  have ⟨k19, r19⟩ := H.r _ _ h19
  have hK : ∀ i, K i = false → spilled i = false → (K i || spilled i) = false := fun i h h' => by rw [h, h']; rfl
  obtain ⟨s1, K1, h1, h2, h3, h4, h5⟩ := SU (ρ.sub1 (s.args S.n) s.m) (A.sub F.n) (fun v => K v || spilled v) (down F.n A.stack.length z) rfl rfl
    (by unfold down; omega)
    (fun i hi => by
      have hi19 : i < 19 := by omega
      have hs := List.all_eq_true.mp ha i (List.mem_range.mpr hi19)
      have e1 := hx i hi19
      simp only [Sy.arg, if_pos hi] at hs e1
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
      rw [hx] at e1
      have ⟨a, b⟩ := H.r _ _ hx
      refine ⟨hK i a ?_, by rw [e1]; exact b⟩
      rcases hi with h | rfl | rfl
      · unfold spilled; rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; omega
      · rfl
      · rfl)
    (hK 19 k19 rfl) r19 ⟨Gs.I, Gs.F, fun i h1 h2 h3 => by rw [hg i h1]; exact Gs.X i h1 h2 h3,
      by rw [hg _ (by decide), Gs.gs, ← H.sb]; rfl, by rw [hg _ (by decide), Gs.fs, ← H.sb]; rfl⟩
    (by show readZ A.s.mem (A.sb.fs + nargsA) 4 = _; rw [H.sb, H.na _ hna]; rfl)
    (fun y hy => by rw [show (A.sub F.n).sb = A0.sb from H.sb] at hy; exact H.m y hy)
    (fun y hy => by rw [show (A.sub F.n).sb = A0.sb from H.sb] at hy; exact W y hy)
    (fun c hh => by
      rw [show (A.sub F.n).sb = A0.sb from H.sb, ← C.sub1_holds]
      exact hc _ (List.mem_map_of_mem hh))
  refine ⟨_, _, ?_, fun R hR => .call hF (by unfold Fits; omega) hb h1 hR⟩
  refine ⟨?_, H.len, H.sl, H.st, fun _ _ _ h => (by cases h), fun _ h => (by cases h), ?_, H.up, H.hd, H.hd0, H.w, H.sb⟩
  · intro v x h
    have hv : v < 20 := by
      unfold gr at h
      by_cases hv : v < 20
      · exact hv
      · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
    show kBack K K1 v = false ∧ (if v = 4 ∨ spilled v = true then A.s.reg v else s1.reg v) = _
    have ⟨k17, r17⟩ := h4 17 (.inl rfl)
    have ⟨k18, r18⟩ := h4 18 (.inr (.inl rfl))
    have ⟨k19', r19'⟩ := h4 19 (.inr (.inr rfl))
    have hh : v = 4 ∧ gr s.r 4 = some x ∨ v = 16 ∧ e = x ∨ v = 17 ∧ gr s.r 17 = some x ∨ v = 18 ∧ gr s.r 18 = some x ∨ v = 19 ∧ gr s.r 19 = some x := by
      dsimp only at h
      generalize gr s.r 4 = a at h ⊢; generalize gr s.r 17 = b at h ⊢; generalize gr s.r 18 = c at h ⊢; generalize gr s.r 19 = d at h ⊢
      match v, hv with
      | 4, _ => exact .inl ⟨rfl, h⟩
      | 16, _ => cases h; exact .inr (.inl ⟨rfl, rfl⟩)
      | 17, _ => exact .inr (.inr (.inl ⟨rfl, h⟩))
      | 18, _ => exact .inr (.inr (.inr (.inl ⟨rfl, h⟩)))
      | 19, _ => exact .inr (.inr (.inr (.inr ⟨rfl, h⟩)))
      | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => cases h
      | n + 20, h => omega
    rcases hh with ⟨rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · have := H.r _ _ h; simp [kBack, this.1, this.2]
    · exact ⟨h2, by rw [he, T.sub1_w]; exact h3⟩
    · exact ⟨k17, r17.trans (H.r _ _ h).2⟩
    · exact ⟨k18, r18.trans (H.r _ _ h).2⟩
    · exact ⟨k19', r19'.trans (H.r _ _ h).2⟩
  · intro y hy
    show s1.mem y.toNat = _
    rw [T.sub1_mm]; exact h5 y (by rw [show (A.sub F.n).sb = A0.sb from H.sb]; exact hy)

theorem step_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (Gs : Λ.Ok ρ A0.sb) (W : ∀ y, CcW A0.sb.fs y → E.O y)
    {sum : Nat → Option Summ} (SU : ∀ g S, sum g = some S → SumOk E P gc Λ g S) {h : List (T × T)} {or or' : List Bool} {i : Ins} (hb : F.body[pc]? = some i)
    (hz : frameBytes F.n + 8 + 8 * s.st.length + 40 ≤ z) {pc' nd : Nat} {s' : Sy} {cs : List C} (hs : s.step h sum pc or i = some (pc', s', cs, or', nd))
    (hn : nd = 0 ∨ frameBytes F.n + 8 * s.st.length + 40 + nd ≤ z) (hc : ∀ c ∈ cs, c.holds ρ E gc A0.sb.fs) :
    Goes E P gc f z ρ A0 F.n pc A K pc' s' := by
  have hl : A.stack.length = s.st.length := H.st.len
  rw [← hl] at hz hn
  have hz : Fits F.n A.stack.length z := hz
  have gen : ∀ {o : Op}, i = .op o → s.step h sum pc or (.op o) = (do
      let (d, e, keep, cs) ← s.val o
      if inReg d && (uses o).all inReg then
        let (e, cs') := fixT h e
        let r := s.r.set d (some e)
        pure (pc + 1, { s with r := if kO o 16 then r.set 16 none else r, cc := if keep then s.cc else none }, cs ++ cs', or, 0)
      else none) → Goes E P gc f z ρ A0 F.n pc A K pc' s' := by
    intro o hi hh
    subst hi
    rw [hh] at hs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨⟨d, e, keep, cs0⟩, hv, hs⟩ := hs
    split at hs
    · rename_i hi
      simp only [Bool.and_eq_true, List.all_eq_true] at hi
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
      exact val_goes hF H hz hb hv hi.1 hi.2 hc
    · cases hs
  cases i
  case op o =>
    cases o
    case cmp a b | test a b =>
      simp only [Sy.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨x, hx, y, hy, hs⟩ := hs
      split at hs
      · rename_i hi
        simp only [Bool.and_eq_true] at hi
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        have ⟨ka, ra⟩ := H.r _ _ hx
        have ⟨kb, rb⟩ := H.r _ _ hy
        exact cmp_goes hF H hz hb (by simp only [step, ra, rb]; rfl) ⟨(inReg_ok hi.1).1, (inReg_ok hi.2).1⟩ (by simp [uses, ka, kb]) rfl rfl rfl rfl rfl fun _ => rfl
      · cases hs
    case cmpImm a b | testImm a b =>
      simp only [Sy.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨x, hx, hs⟩ := hs
      split at hs
      · rename_i hi
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        have ⟨ka, ra⟩ := H.r _ _ hx
        exact cmp_goes hF H hz hb (by simp only [step, ra]; rfl) (inReg_ok hi).1 (by simp [uses, ka]) rfl rfl rfl rfl rfl fun _ => rfl
      · cases hs
    case store a v w =>
      simp only [Sy.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨x, hx, y, hy, hs⟩ := hs
      split at hs
      · rename_i hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        exact store_goes hF H hz hb hx hy hi.1.1 hi.1.2 hi.2 (hc _ (List.mem_singleton.mpr rfl))
      · cases hs
    case setcdr d v =>
      simp only [Sy.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨x, hx, y, hy, hs⟩ := hs
      split at hs
      · rename_i hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        exact setcdr_goes hF H (by unfold Fits; omega) hb hx hy hi.1 hi.2 (hc _ (by simp)) (hc _ (by simp))
      · cases hs
    case aset o i v =>
      simp only [Sy.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨x, hx, j, hj, y, hy, hs⟩ := hs
      split at hs
      · rename_i hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        exact aset_goes hF H (by unfold Fits; omega) hb hx hj hy hi.1.1 hi.1.2 hi.2 (hc _ (by simp)) (hc _ (by simp))
      · cases hs
    all_goals exact gen rfl rfl
  case br o t =>
    have flags : s.step h sum pc or (.br o t) = (do
        let (cmp, a, b) ← s.cc; let (g, cs, or) ← way or o cmp a b
        pure (if g then t else pc + 1, s, cs, or, 0)) → Goes E P gc f z ρ A0 F.n pc A K pc' s' := by
      intro hh
      rw [hh] at hs
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨⟨cmp, a, b⟩, hcc, ⟨g, cs0, or0⟩, hw, hs⟩ := hs
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
      exact br_goes hF H hz hb hcc (way_ok hw hc)
    cases o
    case br =>
      simp only [Sy.step, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
      exact jmp_goes hF H hz hb
    case bnull r =>
      simp only [Sy.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨x, hx, y, hy, ⟨g, cs0, or0⟩, hw, hs⟩ := hs
      split at hs
      · rename_i hi
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        exact nil_goes (no := false) hF H hz hb hi hx hy (wayN_ok hw hc)
      · cases hs
    case bnnull r =>
      simp only [Sy.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨x, hx, y, hy, ⟨g, cs0, or0⟩, hw, hs⟩ := hs
      split at hs
      · rename_i hi
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        exact nil_goes (no := true) hF H hz hb hi hx hy (wayN_ok hw hc)
      · cases hs
    all_goals exact flags rfl
  case chk ck d a b =>
    simp only [Sy.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨x, hx, y, hy, hs⟩ := hs
    split at hs
    · rename_i hi
      simp only [Bool.and_eq_true] at hi
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
      refine chk_goes hF H hz hb hi.1.1 hi.1.2 hi.2 hx hy ?_ ?_
      · rw [fixT_w fun c hh => hc c (List.mem_append_right _ hh)]
        cases ck <;> simp only [chkVal, T.add'_w, T.sub'_w, T.mul'_w]
      · have h1 := fun c hh => hc c (List.mem_append_left _ hh)
        split at h1
        · split at h1
          · exact h1 _ (List.mem_singleton.mpr rfl)
          · rename_i hh; simpa only [T.k_w, Bool.not_eq_true] using hh
        · exact h1 _ (List.mem_singleton.mpr rfl)
    · cases hs
  case fr o =>
    cases o
    case push r =>
      simp only [Sy.step] at hs
      split at hs
      · rename_i hi
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        exact push_goes hF H hz hb hi
      · cases hs
    case pop d =>
      simp only [Sy.step] at hs
      split at hs
      · rename_i x st hst
        split at hs
        · rename_i hi
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
          cases x with
          | some x => exact set_goes hF H hz hb hi (.inl ⟨rfl, hst⟩)
          | none => exact pop0_goes hF H hz hb hi hst
        · cases hs
      · cases hs
    case slotRef d j =>
      simp only [Sy.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨x, hx, hs⟩ := hs
      split at hs
      · rename_i hi
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        exact set_goes hF H hz hb hi (.inr ⟨j, rfl, hx, rfl⟩)
      · cases hs
    case slotSet j r =>
      simp only [Sy.step] at hs
      split at hs
      · rename_i hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        exact slotSet_goes hF H hz hb hi.1 hi.2
      · cases hs
    case enter np =>
      simp only [Sy.step] at hs
      split at hs
      · rename_i hi
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        exact enter_goes hF H hz hb hi.1 hi.2
      · cases hs
    all_goals cases hs
  case skip one =>
    simp only [Sy.step, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
    exact ⟨A, K, H, fun R hR => .skip hF hz hb hR⟩
  case tls o =>
    cases o
    case setNargs k =>
      simp only [Sy.step] at hs
      split at hs
      · rename_i hi
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        exact setNargs_goes hF H hz W hb hi
      · cases hs
    case setMv k =>
      simp only [Sy.step] at hs
      split at hs
      · rename_i hi
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        exact setMv_goes hF H hz W hb hi
      · cases hs
    case getNargs d =>
      simp only [Sy.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨x, hx, hs⟩ := hs
      split at hs
      · rename_i hi
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        exact getNargs_goes hF H hz W hb hi hx
      · cases hs
    case cpuRef d off =>
      simp only [Sy.step] at hs
      split at hs
      · rename_i hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        exact cpuRef_goes hF H hz Gs.gs hb hi.1 hi.2 (hc _ (List.mem_singleton.mpr rfl))
      · cases hs
    case load d a w =>
      simp only [Sy.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨x, hx, hs⟩ := hs
      split at hs
      · rename_i hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        exact winLd_goes hF H hz Gs.fs hb hx hi.1.1 hi.1.2 hi.2 (hc _ (List.mem_singleton.mpr rfl))
      · cases hs
    case store a v w =>
      simp only [Sy.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨x, hx, y, hy, hs⟩ := hs
      split at hs
      · rename_i hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        exact winSt_goes hF H hz Gs.fs hb hx hy hi.1.1 hi.1.2 hi.2 (hc _ (List.mem_singleton.mpr rfl))
      · cases hs
    all_goals cases hs
  case call g =>
    simp only [Sy.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨S, hS, hs⟩ := hs
    split at hs
    · rename_i hi
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
      exact call_goes hF H Gs W hb (by omega) (SU g S hS) hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
        (fixT_w fun c hh => hc c (List.mem_append_right _ hh)) fun c hh => hc c (List.mem_append_left _ hh)
    · cases hs
  all_goals cases hs

/-- A run on symbols is a run. -/
theorem run_goes (hF : P.fn f = some F) (Gs : Λ.Ok ρ A0.sb) (W : ∀ y, CcW A0.sb.fs y → E.O y)
    {sum : Nat → Option Summ} (SU : ∀ g S, sum g = some S → SumOk E P gc Λ g S) {h : List (T × T)} :
    ∀ (fuel : Nat) {pc : Nat} {s : Sy} {or : List Bool} {A : Act} {K : Nat → Bool} {pc' w : Nat} {s' : Sy} {cs : List C},
      Rep1 ρ A0 F.n s A K → Sy.run h sum F fuel pc s or = (pc', s', cs, w) → w ≤ z → (∀ c ∈ cs, c.holds ρ E gc A0.sb.fs) →
      Goes E P gc f z ρ A0 F.n pc A K pc' s' ∧ frameBytes F.n + 8 + 8 * s'.st.length + 40 ≤ z := by
  intro fuel
  induction fuel with
  | zero =>
    intro pc s or A K pc' w s' cs H hr hw _
    simp only [Sy.run, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
    exact ⟨⟨A, K, H, fun R h => h⟩, hw⟩
  | succ fuel ih =>
    intro pc s or A K pc' w s' cs H hr hw hc
    simp only [Sy.run] at hr
    split at hr
    · simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
      exact ⟨⟨A, K, H, fun R h => h⟩, hw⟩
    · rename_i pc1 s1 cs1 or1 nd hst
      obtain ⟨i, hb, hst⟩ := Option.bind_eq_some_iff.mp hst
      generalize hq : Sy.run h sum F fuel pc1 s1 or1 = q at hr
      obtain ⟨q, t, cs2, w2⟩ := q
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
      obtain ⟨A1, K1, H1, r1⟩ := step_goes (z := z) hF H Gs W SU hb (by omega) hst (by split at hw <;> omega) fun c hh => hc c (List.mem_append_left _ hh)
      obtain ⟨⟨A2, K2, H2, r2⟩, h2⟩ := ih H1 hq (by omega) fun c hh => hc c (List.mem_append_right _ hh)
      exact ⟨⟨A2, K2, H2, fun R hR => r1 R (r2 R hR)⟩, h2⟩

theorem gr_none {l : List (Option T)} (h : ∀ i : Nat, l[i]? = none ∨ l[i]? = some none) {v : Nat} {e : T} (hg : gr l v = some e) : False := by
  unfold gr at hg; rcases h v with h | h <;> rw [h] at hg <;> cases hg

theorem Rep1.enter {A : Act} {m : Nat} (hm : m ≤ 4) (h0 : A.stack = []) (hr : ∀ i, i < m ∨ i = 17 ∨ i = 18 → K i = false ∧ A.s.reg i = (ρ.x i).1)
    (k19 : K 19 = false) (r19 : A.s.reg 19 = nilWord) {k : Nat} (hna : readZ A.s.mem (A.sb.fs + nargsA) 4 = UInt64.ofNat k)
    (hM : ∀ y : UInt64, ¬ CcW A.sb.fs y → A.s.mem y.toNat = (ρ.m 0).2 y.toNat) : Rep1 ρ A F.n (Sy.enter F m k) A K where
  r := fun v e h => by
    simp only [Sy.enter, gr, List.getElem?_map] at h
    by_cases hv : v < 20
    · rw [List.getElem?_range hv] at h
      simp only [Option.map_some, Option.join_some] at h
      split at h
      · cases h; exact hr v (.inl ‹_›)
      · split at h
        · cases h; exact hr v (.inr ‹_›)
        · split at h
          · cases h; subst v; exact ⟨k19, r19⟩
          · cases h
    · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
  len := by simp [Sy.enter]
  sl := fun i e h => (gr_none (fun i => by simp only [Sy.enter, List.getElem?_replicate]; split <;> simp) h).elim
  st := by rw [h0]; trivial
  cc := fun _ _ _ h => by cases h
  na := fun e h => by cases h; exact hna
  m := hM
  up := rfl
  hd := rfl
  hd0 := rfl
  w := rfl
  sb := rfl

/-- With `k` in the nargs word. -/
theorem SumOk.of_runK {g : Nat} (hF : P.fn g = some F) {sum : Nat → Option Summ} (SU : ∀ g S, sum g = some S → SumOk E P gc Λ g S)
    {h : List (T × T)} {m fuel : Nat} {or : List Bool} {k : Nat} {S : Summ} (hs : Sy.summ h sum F m fuel or k = some S) : SumOk E P gc Λ g S := by
  unfold Sy.summ at hs
  generalize hq : Sy.run h sum F fuel 0 (Sy.enter F m k) or = q at hs
  obtain ⟨pc, s, cs, w⟩ := q
  dsimp only at hs
  split at hs
  · rename_i e hb he
    split at hs
    · rename_i hc
      obtain ⟨hm, h17, h18, h19⟩ := hc
      cases hs
      intro ρ A K z h0 hhd hz hr k19 r19 Gs hna hM W hcs
      obtain ⟨⟨A', K', H, r⟩, hf⟩ := run_goes hF Gs W SU fuel (Rep1.enter hm h0 hr k19 r19 hna hM) hq hz hcs
      have hl : A'.stack.length = s.st.length := H.st.len
      refine ⟨A'.s, K', ?_, (H.r _ _ he).1, (H.r _ _ he).2, ?_, H.m⟩
      · have := r _ (.ret hF (by unfold Fits; rw [hl]; exact hf) hb (by rw [H.hd, H.hd0]; exact hhd))
        rwa [H.sb, H.w] at this
      · rintro v (rfl | rfl | rfl)
        · exact ⟨(H.r _ _ h17).1, (H.r _ _ h17).2.trans (hr 17 (by simp)).2.symm⟩
        · exact ⟨(H.r _ _ h18).1, (H.r _ _ h18).2.trans (hr 18 (by simp)).2.symm⟩
        · exact ⟨(H.r _ _ h19).1, (H.r _ _ h19).2.trans r19.symm⟩
    · cases hs
  · cases hs

theorem SumOk.of_run {g : Nat} (hF : P.fn g = some F) {sum : Nat → Option Summ} (SU : ∀ g S, sum g = some S → SumOk E P gc Λ g S)
    {h : List (T × T)} {m fuel : Nat} {or : List Bool} {S : Summ} (hs : Sy.summ h sum F m fuel or = some S) : SumOk E P gc Λ g S := .of_runK hF SU hs

/-- A summary in other words: the conditions give the old ones, and the result and the memory are the same under them. -/
theorem SumOk.of_eq {g : Nat} {S S' : Summ} (h : SumOk E P gc Λ g S) (hn : S'.n = S.n) (hz : S.need ≤ S'.need)
    (hc : ∀ (ρ : Val) (b : Bases), Λ.Ok ρ b → (∀ c ∈ S'.cs, c.holds ρ E gc b.fs) → (∀ c ∈ S.cs, c.holds ρ E gc b.fs) ∧ S.res.w ρ = S'.res.w ρ ∧
      ∀ y : UInt64, ¬ CcW b.fs y → S.m.mm ρ y.toNat = S'.m.mm ρ y.toNat) (hk : S'.na = S.na := by rfl) : SumOk E P gc Λ g S' := by
  intro ρ A K z h0 hhd hz' hr k19 r19 Gs hna hM W hcs
  obtain ⟨c1, c2, c3⟩ := hc ρ _ Gs hcs
  rw [hn] at hr; rw [hk] at hna
  obtain ⟨s1, K1, a, b, c, d, e⟩ := h ρ A K z h0 hhd (by omega) hr k19 r19 Gs hna hM W c1
  exact ⟨s1, K1, a, b, c.trans c2, d, fun y hy => (e y hy).trans (c3 y hy)⟩

end
end Mvmproof
