import Shim.Proof.C.HLdS
import Shim.Proof.C.HDec

/-!
# C: the host twins, an instruction's decoding at a known address

`decA_eq`, `decT_eq`, `decS_eq`: at a point (or in STOP) at a known address, the decoding is what `DecTab.lean`'s lemma for it
says.  And the kinds at the points a return goes to, and at the stubs.
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false

variable {H : Hw} {s0 s sa s' : S}

theorem decA_eq (hs : SF H s0) {p : Pt} (hI : Inv H s0 p s) (ht : p.isTail = false) {o : Nat}
    (hr : s.rip = .ofNat (blobAt + o)) (hb : o + 16 ≤ 0xFFE8) {r : Option (I × Nat)}
    (hD : DecL (.ofNat (blobAt + o)) (codeAt o) r) : decode s.rip s.fetch = r := by
  have hv := hI.valid
  have hf := fetch_at hs hI (posOf_le hv (by simp [ht])) hr hb
  exact (dec_of (s := s) (L := codeAt o) (by simp [codeAt]) (fun i hi => by
    have hi' : i < 16 := by simpa [codeAt] using hi
    rw [codeAt_getD o hi']; exact hf i hi') (by rw [hr]; exact hD)).2

theorem decT_eq {p : Pt} (hI : Inv H s0 p s) (ht : p.isTail = true) {o : Nat} (hr : s.rip = .ofNat (low o))
    (hb : 0x9000 ≤ o ∧ o + 16 ≤ 0xB000) {r : Option (I × Nat)} (hD : DecL (.ofNat (low o)) (codeAt o) r) :
    decode s.rip s.fetch = r := by
  have hx' : ∀ i < 16, (UInt64.ofNat (low o + i)).toNat = low o + i := fun i hi => by
    rw [UInt64.toNat_ofNat']; unfold low; omega
  exact (dec_of (s := s) (L := codeAt o) (by simp [codeAt]) (fun i hi => by
    have hi' : i < 16 := by simpa [codeAt] using hi
    show s.st.mem (s.rip + .ofNat i) = _
    rw [codeAt_getD o hi', hr, u64_ofNat_add, hI.mem _ (ghcb_out (by rw [hx' i hi']; unfold ghcb low; omega)),
      memAt_code ht (by rw [hx' i hi']; unfold low; omega) (by rw [hx' i hi']; unfold low; omega), hx' i hi',
      show low o + i - 0x17000 = o + i by unfold low; omega]) (by rw [hr]; exact hD)).2

theorem decS_eq (hA : Armed H s) {pc n : Nat} (hr : s.rip = .ofNat pc) (hb : 0x18000 ≤ pc) (hn : n ≤ 16)
    (hn2 : pc + n ≤ stoppingAt) {r : Option (I × Nat)} (hD : DecL (.ofNat pc) (Shim.Stop.codeL pc n) r) :
    decode s.rip s.fetch = r := by
  have hf := Shim.Stop.fetch_ov hA hr hb hn2
  exact (dec_of (s := s) (L := Shim.Stop.codeL pc n) (by simpa [Shim.Stop.codeL] using hn)
    (fun i hi => fetch_getD hf hi) (by rw [hr]; exact hD)).2

/-- Where a return goes, by its point. -/
theorem impl_at {p : Pt} (hI : Inv H s0 p s) (h : (kindAt (addrOf p)).impl = true) : (kindAt s.rip.toNat).impl = true := by
  rw [hI.rip, tn (by have := addrOf_lt hI.valid; omega)]; exact h

theorem kind_stub0 : ∀ v < 256, kindAt (0x19000 + 7 * v) = .x := by decide +kernel
theorem kind_stub1 : ∀ v < 256, kindAt (0x19002 + 7 * v) = .xa := by decide +kernel

end Shim.Proof.C
