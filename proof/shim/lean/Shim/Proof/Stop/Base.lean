import Shim.Proof.Stop.Walk

/-!
# What STOP's proof stands on

* `Armed`'s consequences: low RAM can be got at, STOP's code is in memory, and `Armed` is kept by any step that changes neither
  the descriptor tables, CR0, CR3, CR4, the shared bytes nor the RMP, and no byte of what it protects (`armed_keep`).
* `Base`: `Armed`, and the requests and the stores since the event as `Stops` allows them.
* `Stk`: STOP's stack, below the frame the event pushed: return addresses.
* The fetch, and `Known` when an instruction has a rule (`known_eq`).
-/

namespace Shim.Stop
open Snpfw Snpfw.Fwl Stage0

set_option autoImplicit false

/-! ## Numbers -/

theorem u64_ofNat_add (a b : Nat) : (UInt64.ofNat a) + (UInt64.ofNat b) = UInt64.ofNat (a + b) := by simp [UInt64.ofNat_add]

theorem u64_toNat_ofNat_lt {a : Nat} (h : a < 2 ^ 64) : (UInt64.ofNat a).toNat = a := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem toNat_pageOf (x : UInt64) : (pageOf x).toNat = x.toNat / 4096 * 4096 := by
  unfold pageOf
  have h1 : (x % 4096).toNat = x.toNat % 4096 := by rw [UInt64.toNat_mod]; rfl
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; exact Nat.mod_le _ _), h1]
  have := Nat.mod_add_div x.toNat 4096
  omega

/-! ## The code, in low RAM -/

/-- The listing's byte at `x` in low RAM. -/
def codeAt (x : Nat) : UInt8 := Bytes.byte (x - 0x17000)

/-- The bytes `Armed.code` says are the blob's. -/
def CodeR (x : Nat) : Prop := (0x18000 ≤ x ∧ x < stoppingAt) ∨ (wipeEndAt + 8 ≤ x ∧ x < 0x1A000) ∨ (0x1A200 ≤ x ∧ x < 0x1A2B0)

/-- `n` bytes of the listing from `pc`. -/
def codeL (pc n : Nat) : List UInt8 := (List.range n).map fun i => codeAt (pc + i)

/-- The code `f`, but its first bytes `l`. -/
def ov (f : Nat → UInt8) (l : List UInt8) : Nat → UInt8 := fun i => if i < l.length then l.getD i 0 else f i

theorem ov_eq (f : Nat → UInt8) (l : List UInt8) (h : ∀ i < l.length, f i = l.getD i 0) : ov f l = f := by
  funext i; unfold ov; split
  · exact (h i (by assumption)).symm
  · rfl

theorem codeL_getD {pc n i : Nat} (hi : i < n) : (codeL pc n).getD i 0 = codeAt (pc + i) := by
  unfold codeL
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]

variable {H : Hw} {s s' : S}

theorem _root_.Shim.Armed.mem_code (h : Armed H s) {x : Nat} (hx : CodeR x) (hn : x ≠ 0x1A225) : s.st.mem (.ofNat x) = codeAt x := by
  rw [h.code x hx, if_neg hn]; rfl

theorem _root_.Shim.Armed.unshared (h : Armed H s) {x : UInt64} (hx : ¬ SharedRegion x.toNat) : s.st.shared x = false := by
  rw [Bool.eq_false_iff]; exact fun e => hx ((h.shared x).mp e)

theorem _root_.Shim.Armed.shared_eq (h : Armed H s) (x : UInt64) : s.st.shared x = decide (SharedRegion x.toNat) := by
  by_cases hx : SharedRegion x.toNat
  · rw [(h.shared x).mpr hx, decide_eq_true hx]
  · rw [h.unshared hx, decide_eq_false hx]

theorem _root_.Shim.Armed.priv_low (h : Armed H s) {x : UInt64} (hx : x.toNat < 0xA0000) : s.priv x = true := by
  unfold S.priv
  have hp := h.lowValid (pageOf x) (by rw [toNat_pageOf]; omega) (by rw [toNat_pageOf]; omega)
  rw [h.unshared (by unfold SharedRegion; omega), hp]
  simp only [Bool.not_false, Bool.and_true, decide_eq_true_eq]; omega

theorem _root_.Shim.Armed.ok_low (h : Armed H s) {x : UInt64} (hx : x.toNat < 0xA0000) : s.ok x = true := by
  have := h.priv_low hx
  unfold S.priv at this; unfold S.ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this ⊢
  exact ⟨this.1.1, by rw [this.2]; simp⟩

theorem _root_.Shim.Armed.ok_shared (h : Armed H s) {x : UInt64} (hx : SharedRegion x.toNat) : s.ok x = true := by
  unfold S.ok; rw [(h.shared x).mpr hx]
  simp only [Bool.true_or, Bool.and_true, decide_eq_true_eq]; unfold SharedRegion ramEnd at hx; omega

theorem _root_.Shim.Armed.see_low (h : Armed H s) {x : UInt64} (hx : x.toNat < 0xA0000) : s.see x = s.st.mem x := by
  unfold S.see Prim.byteSeen; rw [h.unshared (by unfold SharedRegion; omega)]; rfl

/-- The fetch at `pc`, `n` bytes of STOP's code. -/
theorem fetch_ov (h : Armed H s) {pc n : Nat} (hr : s.rip = .ofNat pc) (h1 : 0x18000 ≤ pc) (h2 : pc + n ≤ stoppingAt) :
    s.fetch = ov s.fetch (codeL pc n) := by
  refine (ov_eq _ _ fun i hi => ?_).symm
  have hi' : i < n := by simpa [codeL] using hi
  rw [codeL_getD hi']
  show s.st.mem (s.rip + _) = _
  rw [hr, u64_ofNat_add]
  exact h.mem_code (.inl ⟨by omega, by omega⟩) (by simp only [stoppingAt, low] at h2; omega)

theorem fetch_priv (h : Armed H s) {pc len : Nat} (hr : s.rip = .ofNat pc) (h2 : pc + len ≤ 0xA0000) :
    ∀ k < len, s.priv (s.rip + .ofNat k) = true := by
  intro k hk; rw [hr, u64_ofNat_add]; exact h.priv_low (by rw [u64_toNat_ofNat_lt (by omega)]; omega)

/-! ## `Armed` is kept -/

/-- What `Armed` protects of memory: the page tables, STOP's code and tables, `WIPE-END`, and the original secrets page if
`WIPE-END` is 0. -/
def Prot (we x : Nat) : Prop := (0x10000 ≤ x ∧ x < 0x16000) ∨ CodeR x ∨ (wipeEndAt ≤ x ∧ x < wipeEndAt + 8) ∨ (we = 0 ∧ Secret0 x)

/-- The CPU's state but for registers, flags and memory. -/
structure SameCtl (s s' : S) : Prop where
  idtr : s'.idtr = s.idtr
  gdtr : s'.gdtr = s.gdtr
  tr : s'.tr = s.tr
  cs : s'.cs.2 = s.cs.2
  cr0 : s'.cr0 = s.cr0
  cr3 : s'.cr3 = s.cr3
  cr4 : s'.cr4 = s.cr4
  shared : s'.st.shared = s.st.shared
  rmp : s'.st.rmp = s.st.rmp

theorem SameCtl.rfl' (s : S) : SameCtl s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameCtl.trans {s1 s2 s3 : S} (a : SameCtl s1 s2) (b : SameCtl s2 s3) : SameCtl s1 s3 :=
  ⟨b.1.trans a.1, b.2.trans a.2, b.3.trans a.3, b.4.trans a.4, b.5.trans a.5, b.6.trans a.6, b.7.trans a.7, b.8.trans a.8, b.9.trans a.9⟩

theorem armed_keep (h : Armed H s) (hc : SameCtl s s')
    (hm : ∀ x : Nat, x < 2 ^ 32 → Prot (wipeEnd s) x → s'.st.mem (.ofNat x) = s.st.mem (.ofNat x)) : Armed H s' := by
  have hwe : wipeEnd s' = wipeEnd s :=
    word_congr fun i hi => hm _ (by unfold wipeEndAt low; omega) (.inr (.inr (.inl ⟨by omega, by omega⟩)))
  have htab : ∀ x, 0x10000 ≤ x → x < 0x16000 → s'.st.mem (.ofNat x) = tableByte H.cpos x := fun x h1 h2 => by
    rw [hm x (by omega) (.inl ⟨h1, h2⟩)]; exact h.tables x h1 h2
  obtain ⟨c1, c2⟩ := cpos_of h
  refine ⟨hc.idtr.trans h.idtr, hc.gdtr.trans h.gdtr, hc.tr.trans h.tr, hc.cs.trans h.cs, by rw [hc.cr0, hc.cr4]; exact h.sse,
    hc.cr3.trans h.cr3, htab, fun x => by rw [hc.shared]; exact h.shared x, ?_,
    fun x hx => by rw [hm x (by rcases hx with h | h | h <;> (try simp only [stoppingAt, wipeEndAt, low] at h) <;> omega) (.inr (.inl hx))]; exact h.code x hx,
    fun p h1 h2 => by rw [hc.rmp]; exact h.lowValid p h1 h2, ?_⟩
  · intro x hx
    rw [hc.cr3, h.cr3, walk_shim c1 c2 htab hx, hc.shared, h.shared_eq]
  · rcases h.wipe with ⟨h0, hs⟩ | ⟨h0, hs⟩
    · refine .inl ⟨hwe.trans h0, fun i hi => ?_⟩
      rw [hm _ (by omega) (.inr (.inr (.inr ⟨h0, by unfold Secret0; omega⟩)))]; exact hs i hi
    · refine .inr ⟨hwe.trans h0, fun x h1 h2 => ?_⟩
      have := hs x h1 h2; unfold S.ok at this ⊢; rw [hc.shared, hc.rmp]; exact this

/-! ## The state after a step's loads and stores -/

theorem after_mem (s : S) (e : List Keyproof.Acc) (x : UInt64) :
    (s.after e).st.mem x = s.st.mem x ∨ ∃ a ∈ e, a.write = true ∧ a.addr = x ∧ (s.after e).st.mem x = a.val := by
  simp only [S.after]
  split
  · rename_i a ha
    have hm := List.mem_of_find?_eq_some ha
    have hx := List.find?_some ha
    rw [List.mem_reverse, List.mem_filter] at hm
    exact .inr ⟨a, hm.1, hm.2, by simpa using hx, rfl⟩
  · exact .inl rfl

theorem after_mem_nw (s : S) (e : List Keyproof.Acc) (h : ∀ a ∈ e, a.write = false) : (s.after e).st.mem = s.st.mem := by
  funext x
  rcases after_mem s e x with h1 | ⟨a, ha, hw, -⟩
  · exact h1
  · rw [h a ha] at hw; exact absurd hw (by decide)

/-- Every store of a step: outside what `Armed` protects, and to a shared byte only in the GHCB or a zero. -/
def SafeW (we : Nat) (s : S) (e : List Keyproof.Acc) : Prop :=
  ∀ a ∈ e, a.write = true → ¬ Prot we a.addr.toNat ∧ (s.st.shared a.addr = true → GhcbPage a.addr ∨ a.val = 0)

/-! ## `Base` -/

def LogOK (l : List Rec) : Prop := ∀ r ∈ l, r.write = true → r.shared = true → GhcbPage r.addr ∨ r.val = 0

structure Base (H : Hw) (s0 s : S) : Prop where
  armed : Armed H s
  trace : ∃ t, s.st.trace = s0.st.trace ++ t ∧ ∀ e ∈ t, StopRequest e
  log : ∃ l, s.log = s0.log ++ l ∧ LogOK l

variable {s0 : S} {e : List Keyproof.Acc}

theorem base_after (hb : Base H s0 s) (hw : SafeW (wipeEnd s) s e) (hc : SameCtl s s') (hmem : s'.st.mem = (s.after e).st.mem)
    (ht : s'.st.trace = s.st.trace) (hl : s'.log = (s.after e).log) : Base H s0 s' := by
  refine ⟨armed_keep hb.armed hc fun x _ hx => ?_, by rw [ht]; exact hb.trace, ?_⟩
  · rw [hmem]
    rcases after_mem s e (.ofNat x) with h1 | ⟨a, ha, hwr, hax, -⟩
    · exact h1
    · have := (hw a ha hwr).1; rw [hax, u64_toNat_ofNat_lt (by omega)] at this; exact absurd hx this
  · obtain ⟨l, hl0, hl1⟩ := hb.log
    refine ⟨l ++ e.map fun a => ⟨s.rip, a.addr, a.write, a.val, s.st.shared a.addr⟩, by rw [hl, S.after, hl0, List.append_assoc], ?_⟩
    intro r hr hwr hsh
    rcases List.mem_append.mp hr with hr | hr
    · exact hl1 r hr hwr hsh
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      exact (hw a ha hwr).2 hsh

/-- A step that only reads: memory as it was. -/
theorem base_read (hb : Base H s0 s) (hr : ∀ a ∈ e, a.write = false) (hc : SameCtl s s') (hmem : s'.st.mem = (s.after e).st.mem)
    (ht : s'.st.trace = s.st.trace) (hl : s'.log = (s.after e).log) : Base H s0 s' :=
  base_after hb (fun a ha hw => by rw [hr a ha] at hw; exact absurd hw (by decide)) hc hmem ht hl

/-! ## STOP's stack -/

/-- The stack: the event's frame ends at `b`, below it the return addresses `l`, innermost first. -/
def Stk (s : S) (l : List Nat) : Prop :=
  ∃ b, (b = 0x1FFD8 ∨ b = 0x1FFD0) ∧ s.reg 4 = .ofNat (b - 8 * l.length) ∧
    ∀ i < l.length, word s.st.mem (b - 8 * l.length + 8 * i) = l.getD i 0

/-- Where STOP's stack is. -/
def StackR (x : Nat) : Prop := 0x1FF00 ≤ x ∧ x < 0x20000

theorem stk_keep {l : List Nat} (h : Stk s l) (h4 : s'.reg 4 = s.reg 4) (hl : l.length ≤ 8)
    (hm : ∀ x, StackR x → s'.st.mem (.ofNat x) = s.st.mem (.ofNat x)) : Stk s' l := by
  obtain ⟨b, hb, hr, hw⟩ := h
  refine ⟨b, hb, h4.trans hr, fun i hi => ?_⟩
  rw [← hw i hi]; exact word_congr fun j hj => hm _ (by unfold StackR; omega)

/-! ## A step with a rule -/

theorem known_eq {ins : I} {len : Nat} (hm : Mapped H s) (hd : decode s.rip s.fetch = some (ins, len))
    (hp : ∀ k < len, s.priv (s.rip + .ofNat k) = true) (hc : ∀ q, ins ≠ .wrcr 3 q) (hf : Fresh s ins)
    (hx : exec H (s.rip + .ofNat len) s ins = some s') :
    Known H (.run s) (.run s') ∧ ∀ w, Known H (.run s) w → w = .run s' := by
  refine ⟨.step hm hd hp hf hx, fun w hk => ?_⟩
  cases hk with
  | step _ hd' _ _ hx' =>
    rw [hd] at hd'; simp only [Option.some.injEq, Prod.mk.injEq] at hd'; obtain ⟨rfl, rfl⟩ := hd'
    rw [hx] at hx'; simp only [Option.some.injEq] at hx'; rw [hx']
  | cr3 _ hd' _ _ =>
    rw [hd] at hd'; simp only [Option.some.injEq, Prod.mk.injEq] at hd'; exact absurd hd'.1 (hc _)

end Shim.Stop
