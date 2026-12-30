"""gen.py > ../lean/Shim/Proof/Known.lean: `Known.lean`, from head.lean (its header and library), sites.lean (the sites written
out) and hand.txt (bodies for sites of the generated shape, keyed by site name); every other site is `kreg` / `ktreg`.
`gen.py KIND nodisp`: only KIND's site lemmas, to check one part alone (after head.lean and sites.lean)."""
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
HAND = {}
try:
    txt = open(os.path.join(here, 'hand.txt')).read()
    for m in re.finditer(r'^@@ (\S+)\n(.*?)(?=^@@ |\Z)', txt, re.S | re.M):
        HAND[m.group(1)] = m.group(2).rstrip('\n')
except FileNotFoundError:
    pass

main = [0x000,0x005,0x006,0x007,0x00B,0x00E,0x011,0x014,0x017,0x01A,0x01F,0x022,0x025,0x02B,0x030,0x035,0x03A,0x041,0x047,0x04D,0x052,0x058,0x05E,0x063,0x068,0x06A,0x06F,0x071,0x076,0x07C,0x07E,0x084,0x089,0x08E,0x096,0x09B,0x09D,0x0A5,0x0AA,0x0AF,0x0B7,0x0BC,0x0BF,0x0C7,0x0CC,0x0CF,0x0D7,0x0DC,0x0DF,0x0E7,0x0EC,0x0EF,0x0F7,0x0FC,0x0FF,0x107,0x10C,0x111,0x114,0x12E,0x139,0x13E,0x155,0x15A,0x15D,0x160,0x168,0x16D,0x170,0x178,0x17E,0x184,0x189,0x18F,0x195,0x19A,0x1A0,0x1A6,0x1AB,0x1B1,0x1B7,0x1BC,0x1C3,0x1C8,0x1CD,0x1D5,0x1DA]
kinds = [
  # name, binders, term(o), offsets, a2
  ('main', '', '(.main {o})', main, False),
  ('pd', '{j : Nat} ', '(.pd j {o})', [0x119,0x11C,0x120,0x126,0x128], False),
  ('zap', '{j : Nat} ', '(.zap j {o})', [0x143,0x149,0x14D,0x14F], False),
  ('take', '{t : TakeC} {k : Nat} ', '(.take t k {o})', [0x1DC,0x1E1,0x1E6,0x1E9,0x1EB,0x1F0,0x1F2,0x204,0x209,0x212,0x215,0x217,0x21F,0x226,0x229,0x22F], True),
  ('pv', '{t : TakeC} {k : Nat} {ok : Bool} ', '(.pv t k {o} ok)', [0x1F6,0x1FC,0x1FE], True),
  ('share', '{c : ShareC} {k : Nat} ', '(.share c k {o})', [0x230,0x235,0x23A,0x241,0x244,0x24A], True),
  ('psc', '{c : PscC} {k : Nat} ', '(.psc c k {o})', [0x24B,0x24E,0x251,0x256,0x258,0x25D,0x260,0x266,0x268,0x26E], True),
  ('msr', '{c : MsrC} {k : Nat} ', '(.msr c k {o})', [0x26F,0x274,0x276,0x27A,0x27C], True),
  ('puts', '{n : Nat} ', '(.puts n {o})', [0x29BC,0x29BF,0x29C1,0x29C7,0x29CC,0x29CF,0x29D4], True),
  ('putc', '{n : Nat} ', '(.putc n {o})', [0x29AF,0x29B2,0x29B7], True),
  ('io', '{n : Nat} ', '(.io n {o})', [0x285B,0x2867,0x2873,0x287B,0x2887,0x288F,0x289B,0x28A3,0x28AB,0x28B5,0x28C0,0x28C5,0x28CD,0x28CF,0x28D1,0x28D7,0x28DF], True),
  ('exit', '{n : Nat} ', '(.exit n {o})', [0x28E0,0x28E5,0x28E7,0x28EC,0x28EE,0x28F2], True),
  ('refuse', '{q : Pt} {c : Nat} ', '(.refuse q c {o})', [0x283C,0x283F,0x2842,0x2847,0x2849,0x284E,0x2850,0x2854,0x2855,0x2856], True),
  ('tail', '', '(.tail {o})', [0x9000,0x9005,0x900A,0x9011,0x9013,0x901A,0x9020,0x9026,0x902C,0x9031,0x9034,0x9039], False),
]
SITES = set(re.findall(r'^theorem k_(\w+) ', open(os.path.join(here, 'sites.lean')).read(), re.M))
out = []
w = out.append
ONLY = sys.argv[1].split(',') if len(sys.argv) > 1 else None
NODISP = len(sys.argv) > 2
for (nm, binders, term, offs, a2) in kinds:
    if ONLY and nm not in ONLY: continue
    for o in offs:
        h = '0x%X' % o
        site = '%s_%04X' % (nm, o)
        t = term.format(o=h)
        if site in SITES: continue
        w('theorem k_%s %s(hs : SF H s0) (hI : Inv H s0 %s s) : ∃ w, Known H (.run s) w := by' % (site, binders, t))
        if site in HAND:
            w(HAND[site])
        elif nm == 'tail':
            w('  ktreg (fun f => by rw [code_%04X]; exact dec_l_%04X f)' % (o, o))
        else:
            w('  kreg (fun f => by rw [code_%04X]; exact dec_b_%04X f)' % (o, o))
    # dispatch
    if NODISP: continue
    if nm == 'main':
        w('theorem k_main {o : Nat} (hs : SF H s0) (hI : Inv H s0 (.main o) s) : ∃ w, Known H (.run s) w := by')
        w('  have hv := hI.valid')
        w('  simp only [Pt.valid, mainOffs, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hv')
        w('  rcases hv with ' + ' | '.join(['rfl'] * len(offs)))
        for o in offs:
            w('  · exact k_main_%04X hs hI' % o)
    elif nm == 'tail':
        w('theorem k_tail {o : Nat} (hs : SF H s0) (hI : Inv H s0 (.tail o) s) : ∃ w, Known H (.run s) w := by')
        w('  have hv := hI.valid')
        w('  simp only [Pt.valid, tailOffs, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hv')
        w('  rcases hv with ' + ' | '.join(['rfl'] * len(offs)))
        for o in offs:
            w('  · exact k_tail_%04X hs hI' % o)
    else:
        vars_ = re.findall(r'\{(\w+) : (\w+)\}', binders)
        tt = term.format(o='o')
        w('theorem k_%s %s{o : Nat} (hs : SF H s0) (hI : Inv H s0 %s s) : ∃ w, Known H (.run s) w := by' % (nm, binders, tt))
        w('  have hv := hI.valid')
        w('  have ho : %s := by' % ' ∨ '.join('o = 0x%X' % o for o in offs))
        if nm in ('pd', 'zap'):
            lst = 'pdOffs' if nm == 'pd' else 'zapOffs'
            w('    simp only [Pt.valid, %s, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hv; omega' % lst)
        elif nm == 'refuse':
            w('    simp only [Pt.valid, termOffs, Bool.and_eq_true, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hv; omega')
        elif nm == 'msr':
            w('    rcases c with c | _ <;> vsimp hv <;> omega')
        elif nm in ('io', 'exit'):
            w('    vsimp hv; simp only [ioOffs, exitOffs, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hv; omega')
        else:
            w('    vsimp hv; omega')
        w('  rcases ho with ' + ' | '.join(['rfl'] * len(offs)))
        for o in offs:
            w('  · exact k_%s_%04X hs hI' % (nm, o))

if not ONLY:
    blob = []
    for (nm, binders, term, offs, a2) in kinds:
        if nm != 'tail': blob += offs
    blob += [0x3F, 0x93, 0xA2, 0xB4, 0x21C]
    lows = [o for (nm, b, t, offs, a) in kinds if nm == 'tail' for o in offs] + [0x900F, 0x9018]
    w('')
    w('/-- At every point the model has a rule (Closure\'s `inv_known`). -/')
    w('theorem known {p : Pt} (hS : Start H s0) (hI : Inv H s0 p s) : ∃ w, Known H (.run s) w := by')
    w('  have hs := sf_of_start hS')
    w('  cases p with')
    for c, a in [('main o','k_main'),('low i','k_low'),('sec i','k_sec'),('zsec i','k_zsec'),('cpuid i','k_cpuid'),
                 ('pd j o','k_pd'),('zap j o','k_zap'),('take t k o','k_take'),('pv t k o ok','k_pv'),('zpage t k i','k_zpage'),
                 ('share c k o','k_share'),('psc c k o','k_psc'),('msr c k o','k_msr'),('puts n o','k_puts'),('putc n o','k_putc'),
                 ('io n o','k_io'),('exit n o','k_exit'),('tail o','k_tail'),('kmov i','k_kmov'),('kzero i','k_kzero'),
                 ('refuse q c o','k_refuse')]:
        w('  | %s => exact %s hs hI' % (c, a))
    w('')
    w('end Shim.Proof.Kn')
    w('')
    w('namespace Shim.Proof')
    w('open Shim')
    w('')
    w('/-- The offsets of the points\' instructions: in the blob, and (the last step) in low RAM. -/')
    w('def blobSites : List Nat := [' + ', '.join('0x%X' % o for o in blob) + ']')
    w('def lowSites : List Nat := [' + ', '.join('0x%X' % o for o in lows) + ']')
    w('')
    w('theorem addrOf_sites {p : Pt} (hv : p.valid = true) :')
    w('    (∃ o ∈ blobSites, addrOf p = blobAt + o) ∨ (∃ o ∈ lowSites, addrOf p = low o) := by')
    w('  cases p with')
    for (nm, binders, term, offs, a2) in kinds:
        vs = re.findall(r'\{(\w+) : (\w+)\}', binders)
        pat = term.format(o='o').strip('()').lstrip('.')
        side = 'inr' if nm == 'tail' else 'inl'
        w('  | %s =>' % pat)
        w('    have ho : %s := by' % ' ∨ '.join('o = 0x%X' % o for o in offs))
        if nm == 'main':
            w('      simp only [Pt.valid, mainOffs, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hv; omega')
        elif nm == 'tail':
            w('      simp only [Pt.valid, tailOffs, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hv; omega')
        elif nm in ('pd', 'zap'):
            lst = 'pdOffs' if nm == 'pd' else 'zapOffs'
            w('      simp only [Pt.valid, %s, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hv; omega' % lst)
        elif nm == 'refuse':
            w('      simp only [Pt.valid, termOffs, Bool.and_eq_true, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hv; omega')
        elif nm == 'msr':
            w('      rcases c with c | _ <;> vsimp hv <;> omega')
        elif nm in ('io', 'exit'):
            w('      vsimp hv; simp only [ioOffs, exitOffs, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hv; omega')
        else:
            w('      vsimp hv; omega')
        w('    rcases ho with ' + ' | '.join(['rfl'] * len(offs)))
        w('    all_goals exact .%s ⟨_, by decide, rfl⟩' % side)
    for c, o in [('low i', 0x3F), ('sec i', 0x93), ('zsec i', 0xA2), ('cpuid i', 0xB4), ('zpage t k i', 0x21C)]:
        w('  | %s => exact .inl ⟨0x%X, by decide, rfl⟩' % (c, o))
    w('  | kmov i => exact .inr ⟨0x900F, by decide, rfl⟩')
    w('  | kzero i => exact .inr ⟨0x9018, by decide, rfl⟩')
    w('')
    w('theorem blobSites_starts : ∀ o ∈ blobSites, o ∈ Bytes.starts ∧ o < 0x10000 := by decide +kernel')
    w('theorem lowSites_starts : ∀ o ∈ lowSites, o ∈ Bytes.starts ∧ 0x1000 ≤ o ∧ o < 0x10000 := by decide +kernel')
    w('')
    w('theorem addrOf_lt {p : Pt} (hv : p.valid = true) : addrOf p < 2 ^ 64 := by')
    w('  rcases addrOf_sites hv with ⟨o, ho, e⟩ | ⟨o, ho, e⟩')
    w('  · have := (blobSites_starts o ho).2; rw [e]; unfold blobAt; omega')
    w('  · have := (lowSites_starts o ho).2.2; rw [e]; unfold low; omega')
    w('')
    w('/-- A point\'s instruction is one of the listing\'s. -/')
    w('theorem addrOf_shim {p : Pt} (hv : p.valid = true) : addrOf p ∈ shimAddrs := by')
    w('  unfold shimAddrs')
    w('  rcases addrOf_sites hv with ⟨o, ho, e⟩ | ⟨o, ho, e⟩')
    w('  · rw [e]; exact List.mem_append_left _ (List.mem_map.mpr ⟨o, (blobSites_starts o ho).1, rfl⟩)')
    w('  · rw [e]; obtain ⟨h1, h2, -⟩ := lowSites_starts o ho')
    w('    exact List.mem_append_right _ (List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨h1, by simp; omega⟩, rfl⟩)')
    w('')
    w('/-- The kernel\'s first instruction is not one of the shim\'s. -/')
    w('theorem kernelAt_not_shim : kernelAt ∉ shimAddrs := by decide +kernel')
    w('')
    w('end Shim.Proof')
if not ONLY:
    sys.stdout.write(open(os.path.join(here, 'head.lean')).read() + open(os.path.join(here, 'sites.lean')).read())
print('\n'.join(out))
