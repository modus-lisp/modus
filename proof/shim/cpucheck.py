#!/usr/bin/env python3
"""cpucheck.py WORKDIR CPUCHECK [N] -- the instructions this model adds to keyproof's, against the CPU this runs on.

The forms the shim uses that keyproof's decoder does not have and that run in user mode (MOV r8, imm8; ADD/OR/AND/CMP with EAX or
RAX and an imm32; MOVZX from a byte register; ROL and ROR by an immediate), with RAX and RCX in place of the shim's registers, are
assembled (GNU as) into a test that loads RAX, RCX and the six arithmetic flags from random inputs, runs it, and saves them again
(keyproof's cpucheck.py's harness, unchanged).  CPUCHECK (CpuCheck.lean) decodes the same bytes with this model's decoder, runs them
with its `exec`, and compares, but for the flags the manual leaves undefined.  The system instructions (CR, LGDT, LIDT, LTR, WRMSR,
VMGEXIT, PVALIDATE, CLI) cannot run in user mode: decodecheck.py compares their decoding with objdump's, and the simulation
(Simulate.lean) runs them; the REP string instructions are loads and stores, and the simulation's end state checks them.
"""
import os
import random
import subprocess
import sys

W, CHECK = sys.argv[1], sys.argv[2]
N = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
os.makedirs(W, exist_ok=True)

AF, OF = 0x10, 0x800
forms = [(i, 0) for i in ["mov al,0x5", "mov cl,0xfe", "add eax,0x12345678", "cmp eax,0xc1ff013",
                          "add rax,0x200000", "add rax,-0x80000000", "cmp rax,0x7fffffff", "movzx eax,al", "movzx ecx,al",
                          "movzx eax,cl"]]
forms += [(i, AF) for i in ["or eax,0x600", "or eax,0xb100", "and eax,0xfff", "and eax,0x80000000", "or rax,0x10000", "and rax,-0x1000"]]
# count 1 by the C1 encoding (as written, GNU as picks D1): rol rax,1; ror rax,1; rol rcx,1; ror rcx,1
forms += [(i, 0) for i in [".byte 0x48,0xc1,0xc0,0x01", ".byte 0x48,0xc1,0xc8,0x01", ".byte 0x48,0xc1,0xc1,0x01", ".byte 0x48,0xc1,0xc9,0x01"]]
forms += [(i, OF) for i in ["rol rax,4", "ror rax,8", "rol rcx,0x3f", "ror rcx,0x21", "rol rax,0x20", "ror rax,0x3f"]]

asm = [".intel_syntax noprefix", ".text"]
for k, (ins, _) in enumerate(forms):
    asm += [".globl t%d" % k, "t%d:" % k, "movdqu xmm0, [rdi]", "movdqu xmm1, [rdi+16]", "mov rax, [rdi+32]", "mov rcx, [rdi+40]",
            "pushfq", "pop rdx", "and rdx, -0x8d6", "mov r8, [rdi+48]", "and r8, 0x8d5", "or rdx, r8", "push rdx",
            "popfq", ".globl s%d" % k, "s%d:" % k, ins, ".globl e%d" % k, "e%d:" % k,
            "pushfq", "pop rdx", "mov [rsi+48], rdx", "movdqu [rsi], xmm0", "movdqu [rsi+16], xmm1", "mov [rsi+32], rax",
            "mov [rsi+40], rcx", "ret"]
open(os.path.join(W, "forms.s"), "w").write("\n".join(asm) + "\n")
c = ["#include <stdio.h>", "#include <stdint.h>", "#include <stdlib.h>", "#include <string.h>"]
c += ["extern void t%d(uint8_t *, uint8_t *); extern uint8_t s%d[], e%d[];" % (k, k, k) for k in range(len(forms))]
c += ["typedef void (*fn)(uint8_t *, uint8_t *);",
      "fn ts[] = {%s}; uint8_t *ss[] = {%s}; uint8_t *es[] = {%s};" % (", ".join("t%d" % k for k in range(len(forms))),
                                                                      ", ".join("s%d" % k for k in range(len(forms))),
                                                                      ", ".join("e%d" % k for k in range(len(forms)))),
      "unsigned masks[] = {%s};" % ", ".join(str(m) for _, m in forms),
      "static void hex(uint8_t *p, int n) { for (int i = 0; i < n; i++) printf(\"%02x\", p[i]); printf(\" \"); }",
      "int main(int argc, char **argv) { int n = atoi(argv[1]); srand(atoi(argv[2]));",
      "  for (int k = 0; k < %d; k++) for (int j = 0; j < n; j++) {" % len(forms),
      "    uint8_t in[56], out[56]; for (int i = 0; i < 56; i++) in[i] = rand();",
      "    int s = j % 8; if (s == 1) memcpy(in + 16, in, 16); if (s == 2) memset(in, 0, 16); if (s == 3) memset(in + 16, 0, 16);",
      "    if (s == 4) { memset(in + 36, j & 0x10 ? 0xff : 0, 4); memset(in + 44, 0, 4); in[40] = j & 0xF; in[41] = 0; }",
      "    if (s == 5) memcpy(in + 40, in + 32, 8);",
      "    ts[k](in, out); printf(\"%d %u \", k, masks[k]); hex(ss[k], es[k] - ss[k]); hex(in, 56); hex(out, 56); printf(\"\\n\"); }",
      "  return 0; }"]
open(os.path.join(W, "cpucheck.c"), "w").write("\n".join(c) + "\n")
subprocess.run(["gcc", "-O1", "-Wl,-z,noexecstack", "-o", os.path.join(W, "cpucheck-run"), os.path.join(W, "cpucheck.c"), os.path.join(W, "forms.s")], check=True)
cases = subprocess.run([os.path.join(W, "cpucheck-run"), str(N), str(random.randrange(1 << 30))], capture_output=True, text=True,
                       check=True).stdout
r = subprocess.run([CHECK], input=cases, capture_output=True, text=True)
names = [f for f, _ in forms]
out = r.stdout.splitlines()
bad = [l for l in out if l.startswith("FAIL")]
for l in bad[:20]:
    k = int(l.split()[1])
    print(l.replace("FAIL %d" % k, "FAIL `%s'" % names[k], 1))
summary = [l for l in out if l.startswith("checked")]
if r.returncode or bad or not summary:
    sys.exit("FAIL cpucheck: %d of %d cases differ%s" % (len(bad), len(forms) * N, r.stderr[-500:]))
print("PASS cpucheck: %d forms, %d random cases each, the model and this CPU agree: %s" % (len(forms), N, summary[0]))
