import re
p = '/home/claude/modus/.claude/worktrees/agent-a9b1d217aac32ff5b/proof/shim/lean/Shim/Proof/Stop/Inv.lean'
t = open(p).read()
a = t.index("def AtM (pc : Nat)")
b = t.index("  | _ => False", a)
body = t[a:b]
head_end = body.index("  match pc with\n") + len("  match pc with\n")
head = body[:head_end]
arms_txt = body[head_end:]
# split arms: an arm starts with "  | 0x"; comments "  -- " kept with the next arm
lines = arms_txt.split("\n")
arms = []
cur = []
for ln in lines:
    if ln.startswith("  | 0x") and any(l.startswith("  | 0x") for l in cur):
        arms.append(cur); cur = []
    cur.append(ln)
if cur:
    arms.append(cur)
def first_pc(arm):
    for l in arm:
        m = re.match(r"  \| (0x[0-9A-F]+)", l)
        if m: return int(m.group(1), 16)
bounds = [0x19730, 0x1978B, 0x197C8, 0x1983A, 0x1985B, 0x19950, 0x199AF]
groups = [[] for _ in range(len(bounds) + 1)]
for arm in arms:
    pcs = [int(x, 16) for l in arm for x in re.findall(r"0x1[0-9A-F]{4}\b", l.split("=>")[0]) if l.lstrip().startswith("|")]
    g = sum(1 for bd in bounds if min(pcs) >= bd)
    assert all(sum(1 for bd in bounds if q >= bd) == g for q in pcs), (hex(min(pcs)), pcs)
    groups[g].append(arm)
sig = "(pc : Nat) (l : List Nat) (s : S) : Prop :=\n  let m := s.st.mem; let x := s.xmm; let g := s.reg; let D := s.df = false\n  match pc with\n"
out = ""
for i, arms_g in enumerate(groups):
    out += "/-- `AtM`, part %d. -/\ndef AtM%d %s" % (i + 1, i + 1, sig)
    for arm in arms_g:
        out += "\n".join(l for l in arm if l.strip()) + "\n"
    out += "  | _ => False\n\n"
disp = "/-- What holds at STOP's instruction `pc`, with `l` the return addresses on its stack (in eight parts, so that each match is\nshort for the kernel). -/\ndef AtM (pc : Nat) (l : List Nat) (s : S) : Prop :=\n"
names = ["AtM%d" % (i + 1) for i in range(len(groups))]
expr = names[-1] + " pc l s"
for bd, nm in reversed(list(zip(bounds, names))):
    expr = "if pc < 0x%05X then %s pc l s else %s" % (bd, nm, "\n    " + expr if False else expr)
disp += "  " + expr + "\n"
# remove the old doc comment above AtM
doc = t.rfind("/--", 0, a)
t = t[:doc] + out + disp + t[b + len("  | _ => False\n"):]
open(p, 'w').write(t)
print([len(g) for g in groups])
