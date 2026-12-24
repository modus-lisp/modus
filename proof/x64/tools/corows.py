"""corows.py DUMP > lean/Mvmproof/CoRowsBody.lean   (DUMP: the path of an image dump without its .txt)
The rows of %CO-ENTRY's bindings: the 56 specials of %WITH-COMPUTATION-STATE saved, bound, and unbound again.  A row is what differs between two of a kind: the addresses
of its three stretches, a branch's other target, the slots, the key, the place in the globals cache.  Nothing rests on this file being right: `imgcheck` compares the stretches
made of the rows with the image's."""
import re, subprocess, sys
SAVE, BIND, UNBIND = (1021, 6846), (6849, 13770), (14874, 22187)
out = subprocess.run([sys.executable, __file__.replace('corows', 'fnlit'), sys.argv[1], '@X', '%CO-ENTRY=x:0-30333'], capture_output=True, text=True, check=True).stdout
ins = [x.strip() for x in re.findall(r'\.(?:[^,\[\]]|\[[^\]]*\])+(?=[,\]])', out[out.index('def xP'):out.index('/-- All')])]
ins = ['.' + x.lstrip('.') for x in ins]
def nums(i): return [int(x) for x in re.findall(r'\d+', ins[i])]
def rows(a, b, save):
    o = []; p = a
    while p < b:
        if save:
            cell = nums(p)[1]; p1 = nums(p + 1)[-1]; x = nums(p1 + 4)[-1]; p2 = nums(p1 + 9)[-1]
            key = nums(p2)[1]; cs = nums(p2 + 1)[1]; val = nums(p2 + 5)[0]; e = p2 + 6
        else:
            x = nums(p + 5)[-1]; cell = nums(p + 6)[1]; p1 = nums(p + 7)[-1]; p2 = nums(p1 + 5)[-1]
            key = nums(p2)[1]; val = nums(p2 + 1)[1]; cs = nums(p2 + 2)[1]; e = p2 + 5
        o.append((p, p1, p2, x, cell, val, key, cs)); p = e
    assert p == b
    return o
def lst(name, doc, r):
    print(f'/-- {doc} -/\ndef {name} : List Row := [')
    print(',\n'.join('  ' + ', '.join('⟨' + ', '.join(map(str, q)) + '⟩' for q in r[i:i + 3]) for i in range(0, len(r), 3)) + ']\n')
print('''import Mvmproof.Program

/-! Made by `tools/corows.py` from a dump of the image; `imgcheck` compares what the rows stand for with the image. -/
namespace Mvmproof.Co.Entry

/-- One special's save, binding or unbinding in `%co-entry`. -/
structure Row where
  /-- the first instructions of its three stretches -/
  p0 : Nat
  p1 : Nat
  p2 : Nat
  /-- a branch's target when threads are not armed, or the log is on -/
  x : Nat
  /-- the slot of the shallow cell -/
  cell : Nat
  /-- the slot of the saved word, or of the word to bind -/
  val : Nat
  key : UInt64
  cs : UInt64
  deriving DecidableEq, Repr, Inhabited
''')
lst('saves', 'The saves.', rows(*SAVE, True))
lst('binds', 'The bindings.', rows(*BIND, False))
lst('unbinds', 'The unbindings, the last bound first.', rows(*UNBIND, False))
print('end Mvmproof.Co.Entry')
