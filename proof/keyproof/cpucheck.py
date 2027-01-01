#!/usr/bin/env python3
"""cpucheck.py WORKDIR CPUCHECK [N] -- the model's instructions against the CPU this runs on.

Each instruction form the crypto block uses that is not a plain load or store, with registers in place of the block's, is assembled
(GNU as) into a test that loads XMM0, XMM1, RAX, RCX and the six arithmetic flags from random inputs, runs it, and saves them again.
CPUCHECK (CpuCheck.lean) decodes the same bytes with the model's decoder, runs them with `exec` and `Ops.intel`, and compares all of
it, but for the flags the manual leaves undefined.  Inputs: N random ones a form, a quarter of them with the two operands equal, or
one of them zero, or small, so that equal, zero and carry cases come up.  The CPU must have AES-NI, PCLMULQDQ and SSE4.1.
"""
import os
import random
import subprocess
import sys

W, CHECK = sys.argv[1], sys.argv[2]
N = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
os.makedirs(W, exist_ok=True)

AF, OF = 0x10, 0x800
forms = [(i, 0) for i in ["pxor xmm0,xmm1", "movdqa xmm0,xmm1", "ptest xmm0,xmm1", "pshufb xmm0,xmm1", "paddd xmm0,xmm1",
                          "aesenc xmm0,xmm1", "aesenclast xmm0,xmm1", "pcmpeqb xmm0,xmm1", "pmovmskb eax,xmm1",
                          "movdqu xmm0,xmm1", "pxor xmm0,xmm0", "ptest xmm1,xmm1"]]
forms += [("pshufd xmm0,xmm1,%#x" % k, 0) for k in (0x93, 0xB4, 0x4E, 0x1B, 0x00, 0xE4, 0x39, 0xFF)]
forms += [("pslldq xmm0,%d" % k, 0) for k in (1, 4, 8, 15, 16)]
forms += [("aeskeygenassist xmm0,xmm1,%#x" % k, 0) for k in (0, 1, 2, 4, 8, 0x10, 0x20, 0x40, 0x9B)]
forms += [("pclmulqdq xmm0,xmm1,%#x" % k, 0) for k in (0, 1, 0x10, 0x11)]
forms += [(i, 0) for i in ["add eax,ecx", "add rax,rcx", "add ecx,eax", "sub rax,rcx", "cmp rax,rcx", "cmp eax,ecx", "cmp ecx,0xfa0",
                          "cmp ecx,0x1c0a0", "add rcx,0x20", "add rcx,-8", "dec ecx", "inc eax", "sete al", "setne cl",
                          "mov ecx,eax", "mov rcx,rax", "mov eax,0x180", "lea rcx,[rax+3]", "lea rcx,[rax+rcx*1+0x10]"]]
forms += [(i, AF) for i in ["xor eax,ecx", "xor eax,eax", "test eax,ecx", "test rax,rcx", "test rcx,rcx", "test ecx,0xf", "and eax,-13",
                           "or eax,ecx"]]
forms += [(i, AF) for i in ["sar rcx,1", "shl rax,1", "shr rcx,1"]]
forms += [(i, AF | OF) for i in ["shr ecx,0x10", "shr ecx,4", "shl ecx,7", "shl eax,7", "shr rax,0x21", "sar rcx,0x3f"]]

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
