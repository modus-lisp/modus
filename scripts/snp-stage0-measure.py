#!/usr/bin/env python3
"""snp-stage0-measure.py ROM VMSA.bin [VMSA.bin ...] -- the SEV-SNP launch measurement of a
QEMU guest started with `-bios ROM` (no -kernel) and one VMSA page per vCPU.

Written from the SNP firmware ABI (56860, SNP_LAUNCH_UPDATE: the PAGE_INFO chain, SHA-384) and
from QEMU's own code for what it hands the PSP (hw/i386/pc_sysfw_ovmf.c: the GUIDed table at
the end of the ROM; target/i386/sev.c: the SEV metadata and the page type of each descriptor),
not from sev-snp-measure, so the two can check each other (scripts/make-attested-builder.sh, stage0/ddc.sh).
The VMSA pages are an input: they are KVM's initial register state, which sev-snp-measure models
(`--dump-vmsa`); deriving them independently is not attempted here.

It also prints what QEMU would find in the ROM, parsed the way QEMU parses it.
"""
import hashlib, struct, sys, uuid

PAGE = 4096
FOOTER_GUID = "96b582de-1fb2-45f7-baea-a366c55a082d"
METADATA_GUID = "dc886566-984a-4798-a75e-5585a7bf67cc"
RESET_BLOCK_GUID = "00f771de-1a7e-4fcb-890e-68c77e2fb44e"
# SNP_LAUNCH_UPDATE page types (SNP ABI): what QEMU's snp_metadata_desc_to_page_type maps to
NORMAL, VMSA, ZERO, UNMEASURED, SECRETS, CPUID = 1, 2, 3, 4, 5, 6
DESC_PAGE_TYPE = {1: ZERO, 2: SECRETS, 3: CPUID}       # SNP_SEC_MEM, SNP_SECRETS, CPUID
VMSA_GPA = 0xFFFFFFFFF000                              # the VMSA's RMP GPA as the PSP records it


def le_guid(s):
    return uuid.UUID(s).bytes_le


def ovmf_table(rom):
    """QEMU pc_system_parse_ovmf_flash + pc_system_ovmf_table_find: {guid: data}."""
    end = len(rom) - (32 + 16)
    assert rom[end:end + 16] == le_guid(FOOTER_GUID), "no OVMF table footer"
    tot = struct.unpack_from("<H", rom, end - 2)[0] - 16 - 2
    assert 0 < tot <= end - 2, "bad table size"
    table, ptr, out = rom[end - 2 - tot:end - 2], tot, {}
    while ptr >= 18:
        guid = table[ptr - 16:ptr]
        ln = struct.unpack_from("<H", table, ptr - 18)[0]
        assert 18 <= ln <= ptr, "corrupt table entry"
        out[str(uuid.UUID(bytes_le=guid))] = table[ptr - ln:ptr - 18]
        ptr -= ln
    return out


def sev_metadata(rom, table):
    """QEMU pc_system_parse_sev_metadata: [(base, len, type)]."""
    off = struct.unpack_from("<I", table[METADATA_GUID])[0]
    md = len(rom) - off
    sig, ln, ver, n = struct.unpack_from("<4sIII", rom, md)
    assert sig == b"ASEV" and 16 <= ln <= len(rom) - md, "bad SEV metadata"
    return ver, [struct.unpack_from("<III", rom, md + 16 + 12 * i) for i in range(n)]


class Digest:
    def __init__(self):
        self.ld = bytes(48)

    def page(self, ptype, gpa, contents):
        info = (self.ld + contents + struct.pack("<HBB", 0x70, ptype, 0)
                + bytes([0, 0, 0, 0]) + struct.pack("<Q", gpa))
        assert len(info) == 0x70
        self.ld = hashlib.sha384(info).digest()

    def data(self, gpa, data):
        for i in range(0, len(data), PAGE):
            self.page(NORMAL, gpa + i, hashlib.sha384(data[i:i + PAGE]).digest())

    def empty(self, ptype, gpa, size):
        for i in range(0, size, PAGE):
            self.page(ptype, gpa + i, bytes(48))


def main():
    rom = open(sys.argv[1], "rb").read()
    vmsas = [open(p, "rb").read() for p in sys.argv[2:]]
    assert len(rom) % 65536 == 0
    table = ovmf_table(rom)
    reset = struct.unpack_from("<I", table[RESET_BLOCK_GUID])[0]
    ver, descs = sev_metadata(rom, table)
    print(f"# ROM {len(rom)} bytes at {2**32 - len(rom):#x}; SEV-ES reset block (AP entry) {reset:#x}")
    print(f"# SEV metadata version {ver}:")
    for base, size, t in descs:
        print(f"#   {base:#010x} +{size:#x} type {t}")
    d = Digest()
    d.data(2**32 - len(rom), rom)                         # sev_encrypt_flash: the whole ROM
    for base, size, t in descs:                           # then snp_populate_metadata_pages
        assert base % PAGE == 0 and size % PAGE == 0
        d.empty(DESC_PAGE_TYPE.get(t, ZERO), base, size)
    for v in vmsas:
        assert len(v) == PAGE
        d.page(VMSA, VMSA_GPA, hashlib.sha384(v).digest())
    print(d.ld.hex())


if __name__ == "__main__":
    main()
