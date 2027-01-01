#!/usr/bin/env python3
"""snp-stage0-blob.py -- the attested builder as a stage-0 blob (docs/snp-stage0.md, "The
builder under stage 0").

  snp-stage0-blob.py kernel BUILDER.efi
      print the kernel's file offset and size: the bytes the UEFI builder's stub copies to
      0x100000 (boot-uefi-x64 EMIT-UEFI-ENTRY-STUB: lea rsi,[rip+K]; mov rdi,0x100000;
      mov ecx,SIZE; cld; rep movsb), found by that instruction sequence and checked against it
  snp-stage0-blob.py assemble SHIM BUILDER.efi OUT.blob [PAD]
      OUT = SHIM zero-padded to PAD (default 0x10000) + the kernel, byte for byte
  snp-stage0-blob.py release-rom STAGE0.rom [BLOB]
      exit 0 only if this is a release ROM, by the tag at 0xFF20 (one from before the tag would run
      without SEV-SNP), and, given BLOB, the one for it.  The release scripts ask this first
  snp-stage0-blob.py ram-mb BUILDER.efi.layout
      print the RAM the builder's layout is drawn for (:RAM-END), in MB: the guest's -m

Nothing here changes a byte of the kernel: the blob holds it exactly as builder.efi carries it
(the PE file is only its container now).  A release's inputs are not in the blob: the builder
reads them from fw_cfg and checks them against HOST_DATA (lib/bare-build-host.lisp).
"""
import hashlib
import re
import struct
import sys

PAD = 0x10000
BLOB_CAP = 0x6000000          # stage 0 reads at most 96 MB (stage0/stage0.fw)


def pe_sections(b):
    pe = struct.unpack_from("<I", b, 0x3C)[0]
    if b[pe:pe + 4] != b"PE\0\0":
        sys.exit("not a PE image")
    nsec, = struct.unpack_from("<H", b, pe + 6)
    optsz, = struct.unpack_from("<H", b, pe + 20)
    sec = pe + 24 + optsz
    out = []
    for i in range(nsec):
        name = b[sec + 40 * i:sec + 40 * i + 8].rstrip(b"\0").decode()
        vsize, va, rsize, rptr = struct.unpack_from("<IIII", b, sec + 40 * i + 8)
        out.append((name, va, vsize, rptr, rsize))
    return out


def kernel_range(b):
    """(file offset, size) of the kernel in the builder image."""
    pat = bytes([0x48, 0xBF, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0xB9])
    hits = []
    for name, va, vsize, rptr, rsize in pe_sections(b):
        if name != ".text":
            continue
        stub = b[rptr:rptr + min(rsize, 0x4000)]
        i = stub.find(pat)
        while i >= 0:
            # lea rsi,[rip+rel32] just before: 48 8D 35 rel32
            if i >= 7 and stub[i - 7:i - 4] == bytes([0x48, 0x8D, 0x35]):
                rel, = struct.unpack_from("<i", stub, i - 4)
                src_va = va + i + rel                       # RIP = the next instruction (the mov)
                size, = struct.unpack_from("<I", stub, i + len(pat))
                if stub[i + len(pat) + 4:i + len(pat) + 7] == bytes([0xFC, 0xF3, 0xA4]):
                    hits.append((rptr + (src_va - va), size))
            i = stub.find(pat, i + 1)
    if len(hits) != 1:
        sys.exit("snp-stage0-blob: expected one kernel copy in the stub, found %d" % len(hits))
    off, size = hits[0]
    if off + size > len(b):
        sys.exit("snp-stage0-blob: the kernel runs past the end of the image")
    return off, size


def main():
    if len(sys.argv) >= 3 and sys.argv[1] == "kernel":
        b = open(sys.argv[2], "rb").read()
        off, size = kernel_range(b)
        print(off, size)
    elif len(sys.argv) in (3, 4) and sys.argv[1] == "release-rom":
        b = open(sys.argv[2], "rb").read()
        if len(b) != 0x10000 or b[0xFF20:0xFF40] != b"snp-stage0 release".ljust(32, b"\0"):
            sys.exit("%s is not a stage-0 release ROM: %r" % (sys.argv[2], b[0xFF20:0xFF40].rstrip(b"\0")))
        if len(sys.argv) == 4 and b[0xFF00:0xFF20] != hashlib.sha256(open(sys.argv[3], "rb").read()).digest():
            sys.exit("%s is not the stage 0 for %s" % (sys.argv[2], sys.argv[3]))
    elif len(sys.argv) == 3 and sys.argv[1] == "ram-mb":
        m = re.search(r":RAM-END\s+#x([0-9A-Fa-f]+)", open(sys.argv[2]).read())
        if not m:
            sys.exit("snp-stage0-blob: no :RAM-END in " + sys.argv[2])
        print(int(m.group(1), 16) >> 20)
    elif len(sys.argv) in (5, 6) and sys.argv[1] == "assemble":
        shim = open(sys.argv[2], "rb").read()
        b = open(sys.argv[3], "rb").read()
        pad = int(sys.argv[5], 0) if len(sys.argv) == 6 else PAD
        if len(shim) > pad:
            sys.exit("snp-stage0-blob: the shim is %d bytes, more than the pad %#x" % (len(shim), pad))
        off, size = kernel_range(b)
        blob = shim + bytes(pad - len(shim)) + b[off:off + size]
        if len(blob) > BLOB_CAP:
            sys.exit("snp-stage0-blob: %d bytes, more than stage 0's %d MB" % (len(blob), BLOB_CAP >> 20))
        open(sys.argv[4], "wb").write(blob)
        print("%s: %d bytes = shim %d (pad %#x) + kernel %d"
              % (sys.argv[4], len(blob), len(shim), pad, size))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
