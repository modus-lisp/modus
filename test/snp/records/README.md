# SEV-SNP reports from real hardware

| file | what |
|---|---|
| `2026-10-08-ec2-c6a-report.bin` | ATTESTATION_REPORT from an EC2 `c6a.large` SEV-SNP guest (AMD EPYC 7R13, us-east-2, Amazon Linux 2023, kernel 6.18, VMPL0), taken through configfs-tsm with REPORT_DATA = SHA-512 of the guest's Ed25519 SSH host key |
| `2026-10-08-ec2-c6a-aux.bin` | the auxiliary blob returned with it: the certificate table holding the VLEK |
| `2026-10-08-ec2-c6a-hostkey.txt` | the host key as OpenSSH recorded it on connecting (not as the guest printed it) |

Re-verify, no AWS account needed (fetches the VLEK chain from AMD's KDS):

    python3 test/snp/kds-fetch.py test/snp/records/2026-10-08-ec2-c6a-report.bin /some/dir --aux test/snp/records/2026-10-08-ec2-c6a-aux.bin
    python3 test/snp/verify-report.py test/snp/records/2026-10-08-ec2-c6a-report.bin \
        --hostkey-b64 "$(cat test/snp/records/2026-10-08-ec2-c6a-hostkey.txt)" --vcek /some/dir/vcek.pem --chain /some/dir/chain.pem

Result 2026-10-08: signed_by VLEK, VLEK <- ASVK (SEV-VLEK-Milan) <- ARK-Milan
(the same ARK as `test/snp/amd-milan-chain.pem`), signature valid, report_data
== SHA-512(host key): **PASS**.  Controls: one bit flipped in the measurement
-> signature INVALID, FAIL; a different host key -> report_data False, FAIL.

The measurement (`7a89ccea…`) is of **AWS's UEFI firmware**, not of a modus
image: EC2 boots its own firmware, so this run proves the verifier against the
real AMD signing chain, not the DDC'd image.  That still needs a host where we
supply the OVMF (docs/snp-guest.md, the rental kit).

## 2026-12-16: snp-stage0 on our own host, measurement PREDICTED and MATCHED

| file | what |
|---|---|
| `2026-12-16-stage0-epyc7c13.rom` | the stage 0 ROM (the one of then: `scripts/snp-stage0.sh payload.bin`, up to commit 84aa7f30), sha256 `0f5cb4c0…` |
| `2026-12-16-stage0-epyc7c13-payload.bin` | the test payload it runs (`--payload`), sha256 `d8095824…` |
| `2026-12-16-stage0-epyc7c13-report.bin` | the ATTESTATION_REPORT the payload got from the PSP itself (VMPCK0, AES-256-GCM, SNP_GUEST_REQUEST through the GHCB) |
| `2026-12-16-stage0-epyc7c13-serial.log` | the guest's serial output, the report in hex included |
| `2026-12-16-stage0-epyc7c13-vcek.pem` | the VCEK from AMD KDS for that chip and reported TCB |

Host: AMD EPYC 7C13 (Milan), Proxmox kernel 6.14.11-9-bpo12-pve (`kvm_amd sev_snp=Y`,
`debug_swap=Y`), QEMU 11.1.3, `-machine q35,confidential-guest-support=sev0 -object
sev-snp-guest,id=sev0,cbitpos=51,reduced-phys-bits=1 -cpu EPYC-Milan -smp 1 -m 512 -bios ROM`.
Report version 3, policy `0x30000`, VMPL 0, signed by the VCEK, current TCB `0xd518000000000004`
(reported `0xd517000000000004`).

    measurement (report, 0x90)    ced04005468f8440670fd6b7b5076dc4721ae699d2a53f6a0f8ca8bb2d261c361271ac853cb0ba450e897d82a61a2910
    snp-stage0-measure.py ROM     ced04005468f8440670fd6b7b5076dc4721ae699d2a53f6a0f8ca8bb2d261c361271ac853cb0ba450e897d82a61a2910
    sev-snp-measure --vcpus 1     ced04005468f8440670fd6b7b5076dc4721ae699d2a53f6a0f8ca8bb2d261c361271ac853cb0ba450e897d82a61a2910

Re-verify:

    python3 test/snp/verify-report.py test/snp/records/2026-12-16-stage0-epyc7c13-report.bin \
        --vcek test/snp/records/2026-12-16-stage0-epyc7c13-vcek.pem --chain test/snp/amd-milan-chain.pem \
        --measurement "$(sev-snp-measure --mode snp --vcpus 1 --vcpu-type EPYC-Milan --ovmf test/snp/records/2026-12-16-stage0-epyc7c13.rom)" \
        --report-data "$(python3 -c "print(b'modus snp-stage0 payload: attestation report request'.ljust(64, b'\0').hex())")"

Result: chain VCEK <- ASK <- ARK-Milan, signature valid, measurement and report_data match:
**PASS**.  Controls (`test/snp/stage0-snp.sh`, up to 84aa7f30): one measurement byte changed -> signature
INVALID; a ROM for another blob (the payload + one zero byte) is predicted `d76c464f…` and the
PSP measured `d76c464f…`.

## 2026-12-28: the attested builder on the proved stage 0 (`2026-12-28-builder-40f53763/`)

The builder of commit 40f53763, measurement `bf6993e7…c47fd000`.  `*-round.txt`, `*-report.bin`, `*-manifest.txt`: the
linux-x64 and zip targets of release 20261227, built in SEV-SNP guests, SBCL's bytes, both verifiers passing.  `ddc.txt`:
SBCL, CCL and ABCL.  `inj.txt`: 56 events injected into the running builder.  `machine.txt`: 40 cases on the plain
machine.  `refusal.txt`, `fault.txt`, `hole*.txt`, `gcm.txt`, `s0.txt` (stage 0), `proof.txt` (Lean and nanoda).

**That builder was never released, and must not be**: its key scan gave the PSP's keys to a host that single-steps
(docs/attested-release.md, "No small piece").

## 2026-12-28: the builder after review (`2026-12-28-builder-6f517310/`)

Measurement `3354b889…7b5c2ec0`.  The same files, without the zip; `machine.txt` has the crypto block under 64 sets of
keys, and the scan of 40f53763 caught by it.
`twice.txt` runs its one failed case again: that one sent a second NMI, which a CPU holds back until an IRET.

`stage0-36f77e30/`: the same blob, byte for byte, under the stage 0 that reads each page's first and last byte after PVALIDATE; measurement
`08f5fa7c…aeacee`.  linux-x64 again, 54 cases on the plain machine (what the crypto block's registers depend on among them), and
the ROM by SBCL, CCL and ABCL.
