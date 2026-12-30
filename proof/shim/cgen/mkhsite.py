#!/usr/bin/env python3
"""mkhsite.py LEANDIR -- write Shim/Proof/C/HSiteA.lean, HSiteS.lean and HDisp.lean: for every instruction of DecTab.lean's
three lists, the host twins' step from it (`Goal`), by `gen_site` or by the lemma for its kind of site (`HSp.lean`,
`HSite0.lean`); and the dispatch over each list."""
import re, sys

d = sys.argv[1]
t = open(d + '/Shim/Proof/C/DecTab.lean').read()

def lst(name):
    m = re.search(r'def %s : List Nat := \[(.*?)\]' % name, t, re.S)
    return [int(x.strip(), 16) for x in m.group(1).split(',')]

A, T, S = lst('offsAL'), lst('offsTL'), lst('pcsSL')

NL = '(fun x => ldp_noLoad _ _ _ x rfl)'
NORET = '(fun h => nomatch h)'
NXT = '(fun x => by rw [nxt hr (exec_rip _ _ _ x rfl) (by decide)]; decide)'
JMPK = '(fun x => by rw [jmp_rip x]; decide)'
CALLK = '(fun x => by rw [call_rip x]; decide)'
AT = ('simp only [Shim.Stop.At, Shim.Stop.AtM, Shim.Stop.AtM1, Shim.Stop.AtM2, Shim.Stop.AtM3, Shim.Stop.AtM4, Shim.Stop.AtM5, '
      'Shim.Stop.AtM6, Shim.Stop.AtM7, Shim.Stop.AtM8, Nat.reduceLT, reduceIte] at ha')
TERM0 = '(hn0 (.inr (by rw [hr, tn (by decide)]; decide +kernel))).elim'
T2 = '(a := t2.reg 0) (b := t2.reg 2) (f := t2.fl)'

def gen(hld=NL, hret=NORET):
    return 'gen_site c hr (by decide) hd (by decide) %s %s' % (hld, hret)

def keep(fr, k, k2, ld=NL, hk1=NXT):
    return ('keep_site c hd (by simp) (by simp) (by simp) %s (fun _ _ _ => %s) .%s .%s hr (by decide) (by decide) (by decide) '
            '(fun _ _ h => h) %s' % (ld, fr, k, k2, hk1))

def movbl(k): return 's_movbl c .%s hr (by decide) hd (by decide) (by decide) (by decide)' % k
def two(name): return '%s c hr (by decide) hd (by decide) (by decide)' % name
def jnz(k2, jz, k0, pc, term='termT'):
    return ('jnz_site c .%s hr (by decide) %s hd (by decide) (by decide) (fun z1 z2 h => %s z1 z2 '
            '(by rwa [show kindAt %s = .%s by decide] at h))' % (k2, term, jz, pc, k0))

# Steps 0 to 5
specA = {
    0x6F: movbl('c1'), 0x256: movbl('c1'), 0x28CD: movbl('r0'),
    0x71: 's_cmpA c (by decide) hr (by decide) hd (by decide) (by decide)',
    0x76: jnz('c4', 'jz_c3', 'c3', '(bA 0x76)'), 0x260: jnz('c4', 'jz_c3', 'c3', '(bA 0x260)'),
    0x7E: jnz('eq', 'jz_c5', 'c5', '(bA 0x7E)'), 0x268: jnz('eq', 'jz_c5', 'c5', '(bA 0x268)'),
    0x28D1: jnz('r0', 'jz_r0j', 'r0j', '(bA 0x28D1)'),
    0x7C: two('s_testdx'), 0x266: two('s_testdx'), 0x15D: two('s_cr3'),
    0x1DA: 's_1DA hs hI hr c hd', 0x1F2: 's_pvalidate c hr hd',
    0x258: two('s_and'), 0x25D: two('s_cmp21'), 0x276: two('s_vmgexit'), 0x28EE: two('s_vmgexit'), 0x27A: two('s_rdmsr'),
    0x27C: 's_27C hs hI hr c hd',
    0x28C5: 's_ldsh c hr (by decide) hd (.inl (by decide)) (by decide)',
    0x28D7: 's_ldsh c hr (by decide) hd (.inr (by decide)) (by decide)',
    0x28CF: two('s_testax'), 0x28DF: 's_28DF hs hI hr c hd',
    0x29BC: 's_movzx c hr (by decide) hd (by decide) (by decide) (ld_29BC hs hI hr)',
    0x29CC: 's_inc c (by decide) (by decide) hr (by decide) hd (by decide) (by decide)',
    0x29CF: keep('fr_jmp _', 'r0', 'r0', hk1=JMPK),
}
TERMA = [0x283C, 0x283F, 0x2842, 0x2847, 0x2849, 0x284E, 0x2850, 0x2854, 0x2855, 0x2856]
def ldret(o): return gen('(ld_ret hs hI (ne_main0 hI hr (by decide)) ht)', '(fun _ _ => ret_%X hs hI hr c.h1)' % o)
genA = {
    0x007: gen('(ld_007 hs hI hr)'), 0x3F: gen('(ld_03F hs hI hr)'), 0x93: gen('(ld_093 hs hI hr)'),
    0xB4: gen('(ld_0B4 hs hI hr)'),
    0x160: gen('(fun x => ld_lgdt hs hI ⟨rfl, rfl, rfl, by decide⟩ (.inl x))'),
    0x170: gen('(fun x => ld_lgdt hs hI ⟨rfl, rfl, rfl, by decide⟩ (.inr x))'),
    0x204: gen('(ld_take hs hI (.inl rfl) (.inl rfl) hr)'), 0x209: gen('(ld_take hs hI (.inr rfl) (.inr rfl) hr)'),
    0x22F: ldret(0x22F), 0x24A: ldret(0x24A), 0x26E: ldret(0x26E), 0x28F2: ldret(0x28F2), 0x29D4: ldret(0x29D4),
}
specT = {0x9039: 's_9039 hs hI hr c hd'}
genT = {0x900F: gen('(ld_900F hs hI hr)')}

# STOP
def setax(fr):
    return 's_setax c hr (by decide) hd ⟨rfl, rfl⟩ (by simp) (by simp) (by simp) (fun _ _ _ => %s) (by decide) (by decide)' % fr
def tox(ld, fr):
    return 'to_x c hd (by simp) (by simp) (by simp) %s (%s) %s' % (ld, fr, NXT)
def sret(body):
    return '(fun x => by %s; %s)' % (AT, body)
RGO = 'rw [retS_go hb hk hl (by decide) x]'
specS = {
    0x19700: keep('fr_cli', 'xa', 'xa'), 0x19701: keep('fr_cld', 'xa', 'xa'),
    0x19702: 's_movzxAl c hr hd',
    0x19706: tox('(fun x => ldS_rsp hA hk hl (by decide) x)', 'fr_ld4 %s 13 _ (by decide)' % T2),
    0x1970A: tox('(fun x => ldS_rsp hA hk hl (by decide) x)', 'fr_ld4 %s 14 _ (by decide)' % T2),
    0x1970F: tox(NL, 'fr_rdcr %s 15 (by decide)' % T2),
    0x19713: tox('(fun x => ldS_inc hA hr (by decide) x)', 'fr_incm %s _' % T2),
    0x1971A: tox('(fun x => ldS_rel hA hr (by decide) x)', 'fr_ldr %s 1 _ (by decide)' % T2),
    0x19721: ('s_alu c (by decide) (by decide) (.inr (.inr ⟨_, rfl⟩)) hr (by decide) hd .x .y (by decide) (by decide) '
              '(fun _ _ _ => .inr (.inl rfl)) (.inl rfl) (fun h => nomatch h)'),
    0x19725: 's_jcc c .y (by decide) hr (by decide) hd (by decide) (fun h => h) (by decide) (by decide)',
    0x1972B: keep('fr_call _', 'y', 'y', hk1=CALLK),
    0x19998: 's_xor c (.inl rfl) hr (by decide) hd .y .z1 (by decide) (by decide) (fun _ _ _ _ _ h0 _ => (h0 rfl).2.trans (h0 rfl).1.symm)',
    0x1999A: ('s_alu c (by decide) (by decide) (.inr (.inl rfl)) hr (by decide) hd .z1 .z2 (by decide) (by decide) '
              '(fun _ _ h => .inl h) (.inr (.inl rfl)) (fun h => nomatch h)'),
    0x1999C: ('s_xor c (.inr rfl) hr (by decide) hd .z2 .z3 (by decide) (by decide) (fun _ _ _ _ h _ h2 => by '
              'obtain ⟨a, b, e1, e2⟩ := h2 rfl; exact ⟨by rw [e1, e2]; exact h.1, by rw [a, b]⟩)'),
    0x1999E: ('s_alu c (by decide) (by decide) (.inr (.inl rfl)) hr (by decide) hd .z3 .eq (by decide) (by decide) '
              '(fun _ _ h => .inl h.1) (.inr (.inr rfl)) (fun _ _ _ h => h)'),
    0x1983A: '(c.n1 (.inr (by rw [nxt hr (exec_rip _ _ _ (known_exec hd (by simp) c.h1) rfl) (by decide)]; exact term_1983C))).elim',
    0x198C5: 's_ldsh c hr (by decide) hd (.inl (by decide)) (by decide)',
    0x198D7: 's_ldsh c hr (by decide) hd (.inr (by decide)) (by decide)',
    0x198CD: movbl('r0'), 0x198CF: two('s_testax'),
    0x198D1: jnz('r0', 'jz_r0j', 'r0j', '0x198D1', 'termS'),
    0x198DF: keep('fr_ret', 'r0', 'r0', '(fun x => ldS_ret hA hk hl x)',
                  sret('obtain ⟨hp, -, -⟩ := ha; rcases hp with rfl | ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;> %s <;> decide' % RGO)),
    0x198EE: two('s_vmgexit'),
    0x199BC: ('s_movzx c hr (by decide) hd (by decide) (by decide) (fun x => ldS_movzx hA (by %s; rw [ea_rsi]; '
              'have h3 := ha.2.2; unfold Shim.Stop.InStr at h3; omega) x)' % AT),
    0x199CC: 's_inc c (by decide) (by decide) hr (by decide) hd (by decide) (by decide)',
    0x199CF: keep('fr_jmp _', 'r0', 'r0', hk1=JMPK),
    0x19A05: 's_inc c (by decide) (by decide) hr (by decide) hd (by decide) (by decide)',
    0x19A07: 's_jcc c .r0 (by decide) hr (by decide) hd (by decide) (fun h => h.2) (by decide) (by decide)',
    0x199EB: 's_flk c hr (by decide) hd ⟨rfl, rfl⟩ (by simp) (by simp) (by simp) (fun _ _ => fr_rot _ _ _ (by decide)) (by decide) (by decide)',
    0x199EF: setax('fr_mov0r _ _ (by decide) (by decide)'),
    0x19A0D: keep('fr_ret', 'r0', 'r0', '(fun x => ldS_ret hA hk hl x)',
                  sret('obtain ⟨⟨r, hr\', rfl⟩, -⟩ := ha; simp only [Shim.Stop.hexRets, List.mem_cons, List.not_mem_nil, or_false] '
                       'at hr\'; rcases hr\' with rfl | rfl | rfl | rfl | rfl <;> %s <;> decide' % RGO)),
    0x197F0: setax('fr_mov0i _ _ (by decide)'), 0x197FA: setax('fr_mov0r _ _ (by decide) (by decide)'),
}
for o in [0x19950, 0x19954, 0x19958, 0x1995C, 0x19960, 0x19964, 0x19968, 0x1996C, 0x19970, 0x19975, 0x1997A, 0x1997F, 0x19984,
          0x19989, 0x1998E, 0x19993]:
    specS[o] = keep('fr_pxor _ _ _', 'y', 'y')
for o in [0x197DC, 0x19802, 0x19816, 0x1982E]:
    specS[o] = keep('fr_lea 6 _ (by decide)', 'r0', 'r0')
for o in [0x197E3, 0x19809, 0x1981D, 0x19835]:
    specS[o] = keep('fr_call _', 'r0', 'r0', hk1=CALLK)
TERMS = [0x1983C, 0x1983F, 0x19842, 0x19847, 0x19849, 0x1984E, 0x19850, 0x19854, 0x19855, 0x19856]
LDR = '(fun x => ldS_ret hA hk hl x)'
genS = {
    0x19778: gen('(fun x => ldS_rel hA hr (by decide) x)'), 0x197A9: gen('(fun x => ldS_rel hA hr (by decide) x)'),
    0x19822: gen('(fun x => ldS_rel hA hr (by decide) x)'),
    0x199FC: gen('(fun x => ldS_movzx hA (by %s; exact ea_digits ha.2.2.2 ha.2.2.1) x)' % AT),
    0x198F2: gen(LDR, sret('obtain ⟨⟨l\', rfl, -, -⟩, -⟩ := ha; %s; decide' % RGO).replace('(fun x', '(fun _ x')),
    0x199AE: gen(LDR, sret('obtain ⟨rfl, -⟩ := ha; %s; decide' % RGO).replace('(fun x', '(fun _ x')),
    0x199D4: gen(LDR, sret('obtain ⟨⟨r, hr\', rfl⟩, -⟩ := ha; simp only [Shim.Stop.putsRets, List.mem_cons, List.not_mem_nil, '
                           'or_false] at hr\'; rcases hr\' with rfl | rfl | rfl | rfl | rfl <;> %s <;> decide' % RGO)
             .replace('(fun x', '(fun _ x')),
}

HDR = '''namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

variable {H : Hw} {pv : Nat → UInt64} {s0 sa t1 t2 t1' t2' : S}
'''

def site_A(o):
    sig = ('theorem sA_%04X (hs : SF H s0) {p : Pt} (hI : Inv H s0 p t1) (ht : p.isTail = false) (hr : t1.rip = .ofNat (bA 0x%04X))\n'
           '    (c : Ctx H pv t1 t2 t1\' t2\') (hn0 : ¬ End0 t1) : Goal t1\' t2\' := by\n' % (o, o))
    if o in TERMA:
        return sig + '  exact ' + TERM0 + '\n'
    body = specA.get(o) or genA.get(o) or gen()
    return sig + ('  have hd := decA_eq hs hI ht (o := 0x%04X) hr (by decide) dA_%04X\n  exact %s\n' % (o, o, body))

def site_T(o):
    sig = ('theorem sT_%04X (hs : SF H s0) {p : Pt} (hI : Inv H s0 p t1) (ht : p.isTail = true) (hr : t1.rip = .ofNat (low 0x%04X))\n'
           '    (c : Ctx H pv t1 t2 t1\' t2\') (hn0 : ¬ End0 t1) : Goal t1\' t2\' := by\n' % (o, o))
    body = specT.get(o) or genT.get(o) or gen()
    return sig + ('  have hd := decT_eq hI ht (o := 0x%04X) hr (by decide) dT_%04X\n  exact %s\n' % (o, o, body))

def site_S(o):
    sig = ('theorem sS_%05X (hst : Shim.Stop.StopInv H sa t1) (hr : t1.rip = .ofNat 0x%05X)\n'
           '    (c : Ctx H pv t1 t2 t1\' t2\') (hn0 : ¬ End0 t1) : Goal t1\' t2\' := by\n' % (o, o))
    if o in TERMS:
        return sig + '  exact ' + TERM0 + '\n'
    body = specS.get(o) or genS.get(o) or gen()
    return sig + ('  obtain ⟨hA, hb, l, hk, hl, ha⟩ := atS hst hr (by decide)\n'
                  '  have hd := decS_eq hA hr (by decide) (by decide) (by decide) dS_%05X\n  exact %s\n' % (o, body))

def write(name, imp, doc, items):
    out = [imp, '', '/-! Generated by proof/shim/cgen/mkhsite.py from `DecTab.lean`: %s  Do not edit. -/' % doc, '', HDR]
    out += items
    out.append('end Shim.Proof.C')
    open(d + '/Shim/Proof/C/%s.lean' % name, 'w').write('\n'.join(out) + '\n')

half = len(A) // 2
write('HSiteA1', 'import Shim.Proof.C.HSite0', 'the host twins\' step from each instruction of steps 0 to 5 (first half).',
      [site_A(o) for o in A[:half]])
write('HSiteA2', 'import Shim.Proof.C.HSite0', 'the host twins\' step from each instruction of steps 0 to 5 (second half), and of the last step.',
      [site_A(o) for o in A[half:]] + [site_T(o) for o in T])
write('HSiteS', 'import Shim.Proof.C.HSite0', 'the host twins\' step from each instruction of STOP.', [site_S(o) for o in S])

def disp(name, stmt, pre, lname, items, mk):
    out = ['theorem %s %s := by' % (name, stmt)] + pre
    out.append('  simp only [%s, List.mem_cons, List.not_mem_nil, or_false] at ho' % lname)
    out.append('  rcases ho with ' + ' | '.join(['rfl'] * len(items)))
    for x in items:
        out.append('  · exact ' + mk(x))
    out.append('')
    return '\n'.join(out)

D = []
D.append(disp('hstep_A', '(hs : SF H s0) {p : Pt} (hI : Inv H s0 p t1) (ht : p.isTail = false) (c : Ctx H pv t1 t2 t1\' t2\')\n'
              '    (hn0 : ¬ End0 t1) : Goal t1\' t2\'',
              ['  obtain ⟨o, ho, ha⟩ := pt_offs hI.valid ht', '  have hr : t1.rip = .ofNat (bA o) := by rw [hI.rip, ha]; rfl'],
              'offsAL', A, lambda o: 'sA_%04X hs hI ht hr c hn0' % o))
D.append(disp('hstep_T', '(hs : SF H s0) {p : Pt} (hI : Inv H s0 p t1) (ht : p.isTail = true) (c : Ctx H pv t1 t2 t1\' t2\')\n'
              '    (hn0 : ¬ End0 t1) : Goal t1\' t2\'',
              ['  obtain ⟨o, ho, ha⟩ := pt_offsT hI.valid ht', '  have hr : t1.rip = .ofNat (low o) := by rw [hI.rip, ha]'],
              'offsTL', T, lambda o: 'sT_%04X hs hI ht hr c hn0' % o))
D.append(disp('hstep_S0', '(hst : Shim.Stop.StopInv H sa t1) {pc : Nat} (ho : pc ∈ Shim.Stop.stopPcs) (hr : t1.rip = .ofNat pc)\n'
              '    (c : Ctx H pv t1 t2 t1\' t2\') (hn0 : ¬ End0 t1) : Goal t1\' t2\'', [],
              'Shim.Stop.stopPcs', S, lambda o: 'sS_%05X hst hr c hn0' % o))
write('HDisp', 'import Shim.Proof.C.HSiteA1\nimport Shim.Proof.C.HSiteA2\nimport Shim.Proof.C.HSiteS',
      'the host twins\' step from every instruction, by where it is.', D)
