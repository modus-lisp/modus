import A64proof.Proofs.Settled
import A64proof.Proofs.HomeRuns

/-!
# The collector's own run, for code with frame slots in registers

What `Settled.lean` says of a function's code, for the code that the translator makes at run time, where a function's busiest slots are in the registers of V9-V13 (`Homes.lean`).  The run is the
bytecode's, where a slot is a slot; `P'` is what is in memory.
-/
namespace A64proof.Gcr
open Mvmproof

variable {E : Env} {H : Geo → UInt64 → Prop} {X : Kd} {code : List UInt32} {base k : Nat} {a : UInt64} {m0 : A} {l0 : List KEv} {hs : Nat → List (Nat × Nat)} {C : Nat → Nat → Cache} {P P' : Prog}
  {ent obj : Nat → Nat} {adr : Nat → Nat → Nat} {cch : Nat → Nat → Cache} {f z hd : Nat} {F : Fn} {s t r : S} {up : List (Option UInt64)} {ce : Option UInt64} {L : List Hfr} {w w' : List Ev}
  {K Kt Kr : Nat → Bool} {gs : List Nat}

/-- **It returns** as the bytecode says, whatever kinds of collection there are. -/
theorem returnsX_homes (hc : Settled E code base k a) (hX : X.Does E code base a) (Hh : HomesOk hs C P P') (hP : Placed P' (blank code k) base ent obj adr cch) (hf : P'.fn f = some F)
    (h : Runs (E.stX X code base k a m0 l0) P f 0 z (start s up ce hd hd w) K (.ret r Kr w' gs))
    (hp : P'.pad f = none ∧ m0.pc.toNat = base + 4 * ent f ∨ m0.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m0) (hz : m0.sp.toNat = E.lo + z) (htp : m0.tp = tpOf E w) (hW : Win E.fs L m0.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l0)
    (h28 : m0.reg 28 = a) : GoesK E.kern code base m0 l0 (Back (E.stX X code base k a m0 l0) gs L r Kr w' m0) := by
  obtain ⟨R', b, c⟩ := runs_homes Hh h (J.nil fun _ => Hh.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
  obtain ⟨r', Kr', rfl, hm, al⟩ := c.ret
  refine (returnsX hc hX hP hf b hp hE hz htp hW hL hlog h28).mono fun m' l' ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, fun v p e hv hk => ?_, fun x hx => ?_, h6, h7, h8⟩
  · exact (h4 v p e hv ((al v (by omega)).2.trans hk)).trans (al v (by omega)).1
  · rw [h5 x hx, hm]

/-- With nothing taken for granted of the collector. -/
theorem settled_returns_homes (hc : Settled E code base k a) (Hh : HomesOk hs C P P') (hP : Placed P' (blank code k) base ent obj adr cch) (hf : P'.fn f = some F)
    (h : Runs (E.st H code base k a m0 l0) P f 0 z (start s up ce hd hd w) K (.ret r Kr w' gs))
    (hp : P'.pad f = none ∧ m0.pc.toNat = base + 4 * ent f ∨ m0.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m0) (hz : m0.sp.toNat = E.lo + z) (htp : m0.tp = tpOf E w) (hW : Win E.fs L m0.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l0)
    (h28 : m0.reg 28 = a) : GoesK E.kern code base m0 l0 (Back (E.st H code base k a m0 l0) gs L r Kr w' m0) :=
  returnsX_homes hc (own_does hc) Hh hP hf h hp hE hz htp hW hL hlog h28

/-- **What a collection was**, as the kind says: `settled_gc_homes` is of one kind. -/
theorem gcX_homes {W : Bool → UInt64 → Prop} (hc : Settled E code base k a) (hX : X.Does E code base a) (Hh : HomesOk hs C P P') (hP : Placed P' (blank code k) base ent obj adr cch) (hf : P'.fn f = some F)
    (h : Runs (E.stX X code base k a m0 l0) P f 0 z (start s up ce hd hd w) K (.coll t Kt w' gs W)) (h17 : Kt 17 = false) (h18 : Kt 18 = false) (hv0 : t.reg 18 ≠ 0) (q : ((E.stX X code base k a m0 l0).gc w'.length).pre t.mem (t.reg 17) (tpOf E w'))
    (hp : P'.pad f = none ∧ m0.pc.toNat = base + 4 * ent f ∨ m0.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m0) (hz : m0.sp.toNat = E.lo + z) (htp : m0.tp = tpOf E w) (hW : Win E.fs L m0.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l0)
    (h28 : m0.reg 28 = a) (h8 : m0.sp.toNat % 8 = 0) :
    ∃ t' Kt' W', Alike t Kt t' Kt' ∧ (∀ x, W false x → ∃ h, W' h x) ∧ ∃ m1 m2 M1 va1 tp1 ρ N1 N2, AtColl (E.stX X code base k a m0 l0) m0 t' Kt' w' gs W' m1 ∧ AtGc E base a M1 va1 tp1 m1 ∧ X.sp M1 va1 tp1 m1 m2 ρ ∧
      (E.stX X code base k a m0 l0).gc w'.length = { gcM m2 ρ N1 N2 with pre := E.prX X code base k a m0 l0 w'.length } := by
  obtain ⟨R', b, c⟩ := runs_homes Hh h (J.nil fun _ => Hh.cch0 _) _ _ (Rel.refl (.inr fun _ => rfl))
  cases R' <;> first | cases c; done | skip
  rename_i t' Kt' w1 gs1 W'
  obtain ⟨al, rfl, rfl, hw⟩ := c
  exact ⟨t', Kt', W', al, hw, gcX hc hX hP hf b ((al.2 17 (by omega)).2.trans h17) ((al.2 18 (by omega)).2.trans h18) (by rw [(al.2 18 (by omega)).1]; exact hv0) (by rw [al.1, (al.2 17 (by omega)).1]; exact q) hp hE hz htp hW hL hlog h28 h8⟩

/-- **What a collection was** (`settled_gc`): the bytecode's run comes to a GC check that finds no room.  The machine's state there is `t'`, the bytecode's `t` but for V9-V13.  Every word that
the bytecode's activations hold, in V9-V13 apart, the collection reached, though it may be in a slot's register. -/
theorem settled_gc_homes {W : Bool → UInt64 → Prop} (hc : Settled E code base k a) (Hh : HomesOk hs C P P') (hP : Placed P' (blank code k) base ent obj adr cch) (hf : P'.fn f = some F)
    (h : Runs (E.st H code base k a m0 l0) P f 0 z (start s up ce hd hd w) K (.coll t Kt w' gs W)) (h17 : Kt 17 = false) (h18 : Kt 18 = false) (hv0 : t.reg 18 ≠ 0) (q : Pre E H t.mem (t.reg 17) (tpOf E w'))
    (hp : P'.pad f = none ∧ m0.pc.toNat = base + 4 * ent f ∨ m0.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m0) (hz : m0.sp.toNat = E.lo + z) (htp : m0.tp = tpOf E w) (hW : Win E.fs L m0.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l0)
    (h28 : m0.reg 28 = a) (h8 : m0.sp.toNat % 8 = 0) :
    ∃ t' Kt' W', Alike t Kt t' Kt' ∧ ∃ m1 m2 M1 va1 tp1 G t1 ρ q p N1 N2, AtColl (E.st H code base k a m0 l0) m0 t' Kt' w' gs W' m1 ∧ AtGc E base a M1 va1 tp1 m1 ∧ H G tp1 ∧ Ready E G M1 va1 tp1 ∧
      Swept (rcx E G m1 M1 code base a t1) m1 m2 ρ q p ∧ (∀ x, W false x → Reach G m1.mem ((rcx E G m1 M1 code base a t1).Kn m1) x) ∧
      (E.st H code base k a m0 l0).gc w'.length = { gcM m2 ρ N1 N2 with pre := E.prX (own E H code base a) code base k a m0 l0 w'.length } := by
  obtain ⟨t', Kt', W', al, hw, m1, m2, M1, va1, tp1, ρ, N1, N2, T, y1, ⟨G, t1, q, p, y2, y3, y4⟩, y5⟩ := gcX_homes hc (own_does hc) Hh hP hf h h17 h18 hv0 (pre_any fun _ _ => q) hp hE hz htp hW hL hlog h28 h8
  exact ⟨t', Kt', W', al, m1, m2, M1, va1, tp1, G, t1, ρ, q, p, N1, N2, T, y1, y2, y3, y4, fun x hx => (hw x hx).elim fun h hx => .kn (known_of y1 y3 (T.held h x hx)), y5⟩

end A64proof.Gcr
