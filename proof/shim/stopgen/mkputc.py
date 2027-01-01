#!/usr/bin/env python3
"""PUTC, IO-INFO and the GHCB exit (generated text of proofs, appended to StepP.lean)."""
import sys
out = sys.argv[1]
t = open(out).read()
t = t[:t.rindex("end Shim.Stop")]
U = "AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte"
o = []


def head(pc):
    return ["theorem n_%05X : StepAt H s0 s 0x%05X := by" % (pc, pc), "  intro l hb hr hk hl ha",
            "  enter Shim.Proof.code_%04X Shim.Proof.dec_l_%04X" % (pc - 0x17000, pc - 0x17000)]


# register steps in PUTC (and the JMP)
for pc, nxt, how in [(0x199AF, 0x199B2, "simp [exec]; rfl"), (0x199B2, 0x199B7, "xsimp"), (0x199B7, 0x1985B, "xsimp")]:
    base = ("base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl" if how.startswith("simp [exec]")
            else "base_k hb (safe_nil _ _) safeL_nil _ _ _ _")
    stk = "(stk_keep hk (by simp [S.set]) (by omega) fun _ _ => rfl)" if how.startswith("simp [exec]") else \
          "(stk_keep hk (by simp) (by omega) fun _ _ => by simp)"
    mem = "" if how.startswith("simp [exec]") else ", after_nil_mem"
    o += head(pc) + ["  refine ⟨_, by %s, ?_⟩" % how,
                     "  exact good_of (pc := 0x%05X) (%s) %s hl rfl (by decide)" % (nxt, base, stk),
                     "    (by simp only [%s%s]; exact putc_keep ha (by first | rfl | simp [S.set] | simp) (by first | exact ha.2.1 | (simp only [after_nil_mem]; exact ha.2.1) | (simp only [after_ld_mem]; exact ha.2.1)))" % (U, mem), ""]
# the stores into the GHCB: (pc, next, address, bytes, the form)
stores = [(0x1985B, 0x19867, 0xC1FF3F0, 8, "q"), (0x19867, 0x19873, 0xC1FF3F8, 8, "q"), (0x19873, 0x1987B, 0xC1FF1F8, 8, "q"),
          (0x1987B, 0x19887, 0xC1FF390, 8, "q"), (0x19887, 0x1988F, 0xC1FF398, 8, "q"), (0x1988F, 0x1989B, 0xC1FF3A0, 8, "q"),
          (0x1989B, 0x198A3, 0xC1FF3F7, 1, "imm"), (0x198A3, 0x198AB, 0xC1FF3FE, 1, "imm"), (0x198AB, 0x198B5, 0xC1FFFFA, 2, "imm"),
          (0x198B5, 0x198C0, 0xC1FFFFC, 4, "d")]
for pc, nxt, a, n, form in stores:
    if form == "imm":
        x = "x_storeImm (A := .ofNat 0x%X) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (fun i hi => (ghcb_ok hA (a := 0x%X) (n := %d) (by decide) (by decide) i hi).1)" % (a, a, n)
    else:
        w = "Keyproof.W.q" if form == "q" else "Keyproof.W.d"
        x = "x_store (w := %s) (by decide) rfl (A := .ofNat 0x%X) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (ghcb_ok hA (a := 0x%X) (by decide) (by decide))" % (w, a, a)
    o += head(pc) + ["  have hA := hb.armed",
                     "  refine ⟨_, %s, ?_⟩" % x,
                     "  obtain ⟨hb', hk', hm⟩ := ghcb_post (a := 0x%X) (n := %d) hb hk hl (by decide) (by decide) (.ofNat (0x%05X + %d))" % (a, n, pc, nxt - pc),
                     "  exact good_of (pc := 0x%05X) hb' hk' hl rfl (by decide)" % nxt,
                     "    (by simp only [%s]; exact putc_keep ha rfl (ek_ghcb ha.2.1 (by decide) hm))" % U, ""]
# the call of the GHCB exit
o += head(0x198C0) + [
    "  obtain ⟨hp, he, hpo⟩ := ha",
    "  have hl2 : l.length ≤ 2 := by rcases hp with rfl | ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;> simp",
    "  obtain ⟨hx, hb', hk', hm⟩ := call_post hb hk hl2 (H := H) (0x198E0 : UInt64) (.ofNat (0x198C0 + 5))",
    "  refine ⟨_, hx, good_of (pc := 0x198E0) hb' hk' (by simp; omega) rfl (by decide) ?_⟩",
    "  simp only [%s]" % U,
    "  exact ⟨⟨l, rfl, hp, by unfold PutsOn at hpo ⊢; simpa using hpo⟩, ek_keep he hm⟩", ""]
# the GHCB exit
G = "(∃ l', l = 0x198C5 :: l' ∧ PutcStk l' ∧ PutsOn l' s.reg)"
for pc, nxt, how, pat, facts in [
        (0x198E0, 0x198E5, "xsimp", "⟨⟨l', h1, h2, h3⟩, h4⟩", "⟨⟨l', h1, h2, by unfold PutsOn at h3 ⊢; simpa using h3⟩, h4, by simp⟩"),
        (0x198E5, 0x198E7, "xsimp", "⟨⟨l', h1, h2, h3⟩, h4, h5⟩", "⟨⟨l', h1, h2, by unfold PutsOn at h3 ⊢; simpa using h3⟩, h4, by simp [h5], by simp⟩"),
        (0x198E7, 0x198EC, "xsimp", "⟨⟨l', h1, h2, h3⟩, h4, h5, h6⟩",
         "⟨⟨l', h1, h2, by unfold PutsOn at h3 ⊢; simpa using h3⟩, h4, by simp [h5], by simp [h6], by first | rfl | (simp; done) | (simp; rfl)⟩")]:
    o += head(pc) + ["  refine ⟨_, by %s, ?_⟩" % how, "  obtain %s := ha" % pat,
                     "  exact good_of (pc := 0x%05X) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl" % nxt,
                     "    rfl (by decide) (by simp only [%s, after_nil_mem]; exact %s)" % (U, facts), ""]
o += head(0x198EC) + [
    "  obtain ⟨hq, h4, h5, h6, h7⟩ := ha",
    "  refine ⟨_, by simp [exec, h7]; rfl, ?_⟩",
    "  refine good_of (pc := 0x198EE) (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)",
    "    (stk_keep hk rfl (by omega) fun _ _ => rfl) hl rfl (by decide) ⟨hq, h4, by simp [h5, h6] <;> rfl⟩", ""]
o += head(0x198EE) + [
    "  obtain ⟨hq, h4, h5⟩ := ha",
    "  refine ⟨_, by simp [exec, Prim.vmgexitMsr]; rfl, ?_⟩",
    "  exact good_of (pc := 0x198F2) (base_req hb (e := .msr s.msr) (.inl (by rw [h5]; rfl)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)",
    "    (stk_keep hk rfl (by omega) fun _ _ => rfl) hl rfl (by decide) ⟨hq, h4⟩", ""]
o += head(0x198F2) + [
    "  obtain ⟨⟨l', rfl, hp, hpo⟩, he⟩ := ha",
    "  have hl2 : l'.length ≤ 2 := by rcases hp with rfl | ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;> simp",
    "  obtain ⟨hx, hb', hk', hm⟩ := ret_post hb hk hl2 (H := H) (next := .ofNat (0x198F2 + 1))",
    "  refine ⟨_, hx, good_of (pc := 0x198C5) hb' hk' (by omega) rfl (by decide) ?_⟩",
    "  simp only [%s]" % U,
    "  exact ⟨hp, by rw [hm]; exact he, by unfold PutsOn at hpo ⊢; simpa using hpo⟩", ""]
# after the exit: the host's answer
o += head(0x198C5) + [
    "  have hA := hb.armed",
    "  refine ⟨_, x_load (A := .ofNat 0xC1FF398) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (fun i hi => (ghcb_ok hA (a := 0xC1FF398) (n := 8) (by decide) (by decide) i hi).1), ?_⟩",
    "  exact good_of (pc := 0x198CD) (base_k hb (safe_ld _ _ _ _) (safeL_at (a := 0xC1FF398) (n := 8) (by decide) (by decide)) _ _ _ _)",
    "    (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)",
    "    (by simp only [%s, after_ld_mem]; exact putc_keep ha (by first | rfl | simp [S.set] | simp) (by first | exact ha.2.1 | (simp only [after_nil_mem]; exact ha.2.1) | (simp only [after_ld_mem]; exact ha.2.1)))" % U, ""]
o += head(0x198CD) + [
    "  refine ⟨_, by simp [exec]; rfl, ?_⟩",
    "  exact good_of (pc := 0x198CF) (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)",
    "    (stk_keep hk (by simp [S.set]) (by omega) fun _ _ => rfl) hl rfl (by decide) (putc_keep ha (by first | rfl | simp [S.set] | simp) ha.2.1)", ""]
o += head(0x198CF) + [
    "  refine ⟨_, by xsimp, ?_⟩",
    "  exact good_of (pc := 0x198D1) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl",
    "    rfl (by decide) (by simp only [%s, after_nil_mem]; exact putc_keep ha (by first | rfl | simp [S.set] | simp) (by first | exact ha.2.1 | (simp only [after_nil_mem]; exact ha.2.1) | (simp only [after_ld_mem]; exact ha.2.1)))" % U, ""]
o += head(0x198D1) + [
    "  refine ⟨_, by xsimp, ?_⟩",
    "  by_cases hc : Keyproof.cond s.fl 5 = true",
    "  · exact good_of (pc := 0x1983C) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl",
    "      (by simp [hc]) (by decide) (by simp only [%s, after_nil_mem]; exact ⟨hl, .inr ha.2.1⟩)" % U,
    "  · exact good_of (pc := 0x198D7) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl",
    "      (by simp [hc]) (by decide) (by simp only [%s, after_nil_mem]; exact putc_keep ha (by first | rfl | simp [S.set] | simp) (by first | exact ha.2.1 | (simp only [after_nil_mem]; exact ha.2.1) | (simp only [after_ld_mem]; exact ha.2.1)))" % U, ""]
o += head(0x198D7) + [
    "  have hA := hb.armed",
    "  refine ⟨_, x_load (A := .ofNat 0xC1FF1F8) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (fun i hi => (ghcb_ok hA (a := 0xC1FF1F8) (n := 8) (by decide) (by decide) i hi).1), ?_⟩",
    "  exact good_of (pc := 0x198DF) (base_k hb (safe_ld _ _ _ _) (safeL_at (a := 0xC1FF1F8) (n := 8) (by decide) (by decide)) _ _ _ _)",
    "    (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)",
    "    (by simp only [%s, after_ld_mem]; exact putc_keep ha (by first | rfl | simp [S.set] | simp) (by first | exact ha.2.1 | (simp only [after_nil_mem]; exact ha.2.1) | (simp only [after_ld_mem]; exact ha.2.1)))" % U, ""]
# IO-INFO's RET: to the space's caller, into PUTS, or into HEX
o += head(0x198DF) + [
    "  obtain ⟨hp, he, hpo⟩ := ha",
    "  rcases hp with rfl | ⟨r, hr', rfl⟩ | ⟨r, hr', rfl⟩",
    "  · obtain ⟨hx, hb', hk', hm⟩ := ret_post (l := []) hb hk (by decide) (H := H) (next := .ofNat (0x198DF + 1))",
    "    refine ⟨_, hx, good_of (pc := 0x197FA) hb' hk' (by decide) rfl (by decide) ?_⟩",
    "    exact ⟨rfl, by rw [hm]; exact he⟩",
    "  · obtain ⟨hx, hb', hk', hm⟩ := ret_post hb hk (by simp) (H := H) (next := .ofNat (0x198DF + 1))",
    "    refine ⟨_, hx, good_of (pc := 0x199CC) hb' hk' (by simp) rfl (by decide) ?_⟩",
    "    obtain ⟨h6, h7⟩ := hpo rfl",
    "    exact ⟨⟨r, hr', rfl⟩, by rw [hm]; exact he, by simpa using h6, by simpa using h7⟩",
    "  · obtain ⟨hx, hb', hk', hm⟩ := ret_post hb hk (by simp) (H := H) (next := .ofNat (0x198DF + 1))",
    "    refine ⟨_, hx, good_of (pc := 0x19A05) hb' hk' (by simp) rfl (by decide) ?_⟩",
    "    exact ⟨⟨r, hr', rfl⟩, by rw [hm]; exact he⟩", ""]
t += "\n".join(o) + "\nend Shim.Stop\n"
open(out, "w").write(t)
