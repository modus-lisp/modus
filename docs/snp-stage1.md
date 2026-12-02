# A fixed first stage for measured SEV-SNP boots

The attested builder used to BE the measured-boot UKI, so its launch measurement changed with
every release and a verifier had to diverse-double-compile (DDC) the whole modus builder each
time to know what the measurement stood for.  Stage 1 (`scripts/snp-stage1.s`) is the UKI
instead: a 4.5 KB EFI application that loads ONE blob, checks its SHA-256 against a hash it was
given, and either halts or starts the blob.  The blob is the builder (its UKI, `.inputs` and all).
The blob is not measured; the hash it must have is, so the launch measurement still commits to
exactly one builder.

## What it does

1. Takes the expected hash, 64 lowercase hex digits, from the command line when there is one
   (`LoadedImage->LoadOptions`: QEMU's `-append`, which the SEV hashes table also measures), and
   must then be exactly those 64 digits; with no command line, from its own `.cmdline` section,
   which must be exactly 64 bytes.  Anything else halts.
2. Allocates 96 MiB + 4 KB of pages (the firmware's; private, encrypted memory under SEV) and
   reads `\modus\stage2.efi` from the first volume (`EFI_SIMPLE_FILE_SYSTEM_PROTOCOL`, in
   `LocateHandleBuffer` order) that has it, into those pages.  More than 96 MiB halts.  Until step
   4 the blob is opaque bytes: nothing in it is read but by the hash.
3. SHA-256 of those pages (FIPS 180-4, plain x86-64; no SHA extensions).
4. Compares with the expected hash.  Unequal: a line on ConOut, then `cli; hlt` forever.
5. Equal: `gBS->LoadImage(SourceBuffer = the same pages)` and `gBS->StartImage`.  No
   ExitBootServices: the blob gets the firmware in the state it would have had as the `-kernel`
   image, by the same two calls OVMF's own `-kernel` path makes (`QemuLoadKernelImage`).

Why that handoff is sound under SEV-SNP: the pages hashed are the pages loaded, and they are
guest-private (`AllocatePages` memory is mapped encrypted; the FAT driver copies the file out of
its shared DMA bounce buffers into them).  The host cannot change private pages -- under SNP a
host write to one makes it unusable to the guest, it does not change its contents -- and nothing
else runs in the guest between the comparison and the load but the measured firmware.  So there
is no window between check and use.  The blob then does whatever it did as the UKI: the builder
calls ExitBootServices itself, finds its `.inputs` in its own loaded image, and asks the PSP for
its report -- whose measurement is stage 1's.

**VPSBG takes no command line.**  Their API's only measured-boot setting is
`POST /servers/{id}/measured-boot {"kernel_image_id": N}` (`StoreMeasuredBootRequest` has that one
property; the upload takes only the file), and every measurement that has matched theirs was
computed with `--append ''`.  So on VPSBG the hash is embedded: stage 1's code is identical for
every release and only the UKI's 64-byte `.cmdline` section differs.  The blob goes on the
server's ESP as `/boot/efi/modus/stage2.efi`, staged from Ubuntu before the image is attached,
as the October rounds staged their inputs; the firmware's FAT driver on virtio-scsi reads it.

## What a verifier checks

Once, for stage 1:

* `scripts/snp-stage1.sh OUT` assembles `scripts/snp-stage1.s` with GNU as and with LLVM's
  assembler and refuses to write OUT unless both give the same bytes and neither left a
  relocation: the source IS the file, headers included (one section; every reference resolved by
  the assembler).  372 instructions, 1528 bytes of code; the rest is constants (the SHA-256
  tables, two GUIDs, the messages) and zeroed variables.  Read the source; there is nothing else.

For each release:

1. The published blob (the builder UKI with its `.inputs`) hashes to H.  That blob is what the
   existing attested-builder checks are about (its inputs, its reproducibility, SBCL's DDC of
   it); stage 1 adds nothing to that and takes nothing away.
2. Rebuild the stage-1 UKI: `scripts/make-uki.py stage1.efi uki.efi osrel cmdline` with
   `cmdline` = H (64 bytes, no newline) and the published `osrel`.
3. Recompute the launch measurement from that UKI and VPSBG's published firmware
   (`OVMF_SEV_MEASUREDBOOT_4M.fd`, sha256 e4ac90be...), as the scripts do:
   `sev-snp-measure --mode snp --vcpus 1 --vcpu-family 25 --vcpu-model 1 --vcpu-stepping 1
   --guest-features 0x1 --ovmf FW --kernel uki.efi --append ''`, and require the report's
   measurement (and its VCEK chain, report_data, ...) as before.

Where a provider passes a command line, the UKI is the same for every release (empty `.cmdline`)
and step 2 is replaced by `--append H` in step 3.

The firmware caveat in docs/vpsbg-snp-status.md ("A hole in the firmware": an unmeasured
`etc/boot/shim` fw_cfg file runs in place of the measured UKI) applies to stage 1 exactly as it
did to the builder UKI.

## Tested (test/snp/stage1-boot.sh)

VPSBG's measured-boot firmware under plain QEMU/TCG with the SEV hashes table placed where OVMF
reads it, so OVMF's own VerifyBlob checks the UKI and the command line as under SEV; the blob is
the attested builder's UKI (51,330,048 bytes) on a FAT disk:

| case | result |
|---|---|
| hash in `.cmdline`, blob on virtio-scsi (VPSBG's shape) | `stage1: match`, the builder runs: `AB-MEMMAP layout fits`, `AB-INPUTS loader step=10`, the build starts |
| same UKI, one byte of the blob flipped | `stage1: HALT: hash mismatch`, nothing from the builder |
| hash as the command line, empty `.cmdline`, virtio-blk | the builder runs |
| a command line naming another hash | `HALT: hash mismatch` |
| no command line and no `.cmdline` | `HALT: no valid expected hash` |
| a command line that is not 64 hex digits | `HALT: no valid expected hash` |
| no volume with the blob | `HALT: no blob` |

Under TCG, reading and hashing the 51 MB blob takes ~50 s (the builder's clock reads 62.5 s at
its first line, against 10.6 s when it is the UKI itself); the plain SHA-256 runs at hundreds of
MB/s on the EPYC.  The builder's memory-map check still passes with stage 1's 96 MiB of pages
and the blob's loaded copy below the firmware's top.

Launch measurements of these UKIs under VPSBG's firmware (stage1.efi sha256 87b85f89...), for the
builder UKI above (sha256 44b646bb...):

    .cmdline = 44b646bb..., no command line (VPSBG)    3704e444169eeba4d712607fb3aeea2f03e0a09029137b4712fed01e5ec32b6912cabc537f2433844cc3273897d8e6fe
    .cmdline = the tampered blob's hash                b3c83fd8cfae4cba781c1364c81e4876dc8791a5e197e0913f822638f47aa45f6eb02761a4135b930ea1abba0f00e4ca
    empty .cmdline, command line 44b646bb...           675c0d7e0e23ccb7bca11a338d4ca0109a3b1bd827757ecd1f7034136ca1d72283fa12866975c8560a4c864fce981791
    empty .cmdline, command line = tampered hash       83801e2f5a9ba27933f9bfd8b568687506f7b880018b101504d16fe46ae9f91389503f0a2d8d9d6debb2e61fc9c256e7

The launch measurement is a function of stage 1 and H alone: computed twice it is the same, it
changes when `.cmdline` (or the command line) names another hash, and the blob's bytes are not an
input to it at all -- the good and the tampered boots above had the same UKI and the same table,
and only stage 1 told them apart.

## The other transport: the network (not built)

The first design had stage 1 listen on a port, take one blob over TCP and close.  VPSBG's
firmware has no network stack (no VirtioNetDxe, SNP, MNP, TCP or HTTP in AmdSevX64), so that is
our own code, all of it running BEFORE the hash check on bytes from the network.  Sized against
this file's 372 instructions, using the firmware's `VIRTIO_DEVICE_PROTOCOL` (Virtio10Dxe binds
the modern NIC and gives shared-page allocation under SEV, so no capability walk or IOMMU code):

| part | instructions (estimate) |
|---|---|
| find the NIC (PciIo / VirtioDevice handles, 1af4:1041), features VERSION_1 + ACCESS_PLATFORM, status sequence | 60 |
| two virtqueues in shared pages: rings, RX buffers posted, TX, poll the used ring, notify | 150 |
| Ethernet demux, answer ARP for our address (reply to the SYN's source MAC: no ARP requests, no gateway lookup) | 50 |
| IPv4: check header, length, protocol, destination; build replies with checksums | 60 |
| TCP, one passive connection: SYN -> SYN-ACK (MSS option), in-order data only, cumulative ACKs, copy into the private pages with the cap, FIN -> FIN-ACK, RST otherwise; pseudo-header checksum | 250 |
| the address, port and timeout (a measured section), a TSC deadline, reset the NIC before handing off | 40 |
| **total** | **~600 (+150 without VIRTIO_DEVICE_PROTOCOL)** |

So about 2.5 KB more code, 2.5x stage 1 as it stands, all of it parsing attacker-chosen packets
with nothing yet checked.  A memory-safety bug there is code execution under stage 1's
measurement, which no hash comparison afterwards can undo.  The disk transport puts no parser of
ours in front of the check: the FAT and virtio-scsi drivers that read the file are the measured
firmware's, and the firmware's boot manager has already connected and read that disk before
stage 1 runs.  Both are equally sound about the bytes -- the hash binds them -- but the disk is
the one with the smaller thing to DDC.
