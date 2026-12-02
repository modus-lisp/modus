#!/usr/bin/env python3
"""sev-hashes-table.py OVMF KERNEL OUT.bin [--append STR] [--initrd FILE]
Write the SEV hashes table QEMU would put in an SEV guest launched with -kernel KERNEL
(kernel-hashes=on) -- sev-snp-measure's construction, the one VPSBG's measurements match -- and
print the guest-physical address OVMF (AmdSevX64, PcdQemuHashTableBase) reads it from.

On a machine without SEV, QEMU writes no table, and AmdSevX64's BlobVerifierLibSevHashes then
refuses every -kernel blob (no table: EFI_ACCESS_DENIED).  test/snp/sev-hashes-boot.sh writes this
table into guest memory over QEMU's gdbstub before the first instruction, so the firmware's own
hash check -- VerifyBlob: SHA-256 of the whole blob vs the table, CpuDeadLoop on a mismatch -- runs
under plain QEMU/TCG exactly as it would in the SEV guest."""
import sys
from sevsnpmeasure.ovmf import OVMF
from sevsnpmeasure.sev_hashes import SevHashes

a = sys.argv[1:]
append = ''; initrd = None
if '--append' in a: k = a.index('--append'); append = a[k + 1]; del a[k:k + 2]
if '--initrd' in a: k = a.index('--initrd'); initrd = a[k + 1]; del a[k:k + 2]
ovmf, kernel, out = a
gpa = OVMF(ovmf).sev_hashes_table_gpa()
open(out, 'wb').write(SevHashes(kernel, initrd, append).construct_table())
print(hex(gpa))
