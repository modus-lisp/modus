# snp-stage1.s -- the first stage of a measured SEV-SNP boot: a whole EFI application (PE32+,
# headers included) that loads ONE blob, checks its SHA-256 against an expected hash it was
# given, and either halts or hands the blob to the firmware's LoadImage/StartImage.
# (scripts/snp-stage1.sh assembles it with GNU as AND with LLVM's assembler and requires the
# two outputs to be byte-identical; docs/snp-stage1.md says what a verifier checks.)
#
# Under measured boot this file, as a UKI (scripts/make-uki.py adds .osrel and .cmdline), is the
# -kernel blob: OVMF hashes it against the launch-measured SEV hashes table before it runs, so the
# launch measurement covers this code and the expected hash.  The blob is NOT measured; the hash
# it must have is.
#
# The expected hash, 64 lowercase hex digits, comes from
#   1. the command line (LoadedImage->LoadOptions, UTF-16), when there is one: QEMU's -append,
#      which the SEV hashes table also covers -- it must then be exactly those 64 digits;
#   2. else this image's own .cmdline section, which must be exactly 64 bytes (VPSBG's measured
#      boot takes no command line, so the hash is embedded and the UKI differs per blob).
# Anything else halts.
#
# The blob is the file \modus\stage2.efi on the first volume (EFI_SIMPLE_FILE_SYSTEM_PROTOCOL,
# in the order LocateHandleBuffer returns them) that has it.  Until its hash has been compared
# it is opaque bytes: read (at most CAP bytes, else halt) into pages this program allocated --
# private (encrypted) memory under SEV, so nothing outside the guest can change them -- hashed
# THERE, and the same pages are what LoadImage loads.  No ExitBootServices here: the blob gets
# the firmware exactly as it would have as the -kernel image (OVMF's own -kernel path is the
# same LoadImage + StartImage).
#
# Halting: a message on ConOut, then cli; hlt forever (as OVMF's CpuDeadLoop, nothing runs).
#
# Only local labels, one section, no relocations: the assembler resolves everything, and the
# section's bytes ARE the file.

        .text
        .code64

        .equ    CAP,     0x06000000             # the largest blob: 96 MiB
        .equ    CAPPAGES, CAP / 4096 + 1        # room for CAP + 1 bytes (the overflow probe)
        .equ    TEXTRVA, 0x1000                 # where the section is mapped

        # EFI_BOOT_SERVICES offsets
        .equ    BS_ALLOCATE_PAGES,  0x28
        .equ    BS_HANDLE_PROTOCOL, 0x98
        .equ    BS_LOAD_IMAGE,      0xC8
        .equ    BS_START_IMAGE,     0xD0
        .equ    BS_LOCATE_HANDLE_BUFFER, 0x138

# ------------------------------------------------------------------ PE32+ headers (file 0..0x400)
filestart:
        .ascii  "MZ"
        .org    0x3C
        .long   0x40                            # e_lfanew
        .ascii  "PE\0\0"
        .short  0x8664                          # Machine: x86-64
        .short  1                               # NumberOfSections
        .long   0, 0, 0                         # TimeDateStamp, PointerToSymbolTable, NumberOfSymbols
        .short  0xF0                            # SizeOfOptionalHeader
        .short  0x0022                          # EXECUTABLE_IMAGE | LARGE_ADDRESS_AWARE
opthdr:
        .short  0x20B                           # PE32+
        .byte   0, 0                            # linker version
        .long   rawend - text                   # SizeOfCode
        .long   0, 0                            # SizeOfInitializedData, SizeOfUninitializedData
        .long   entry - text + TEXTRVA          # AddressOfEntryPoint
        .long   TEXTRVA                         # BaseOfCode
        .quad   0x10000000                      # ImageBase (relocated freely: no fixups needed)
        .long   0x1000, 0x200                   # SectionAlignment, FileAlignment
        .short  0, 0, 0, 0, 0, 0                # OS, image, subsystem versions
        .long   0                               # Win32VersionValue
        .long   TEXTRVA + ((textend - text + 0xFFF) & ~0xFFF)   # SizeOfImage
        .long   text - filestart                # SizeOfHeaders
        .long   0                               # CheckSum
        .short  10                              # Subsystem: EFI application
        .short  0                               # DllCharacteristics
        .quad   0x10000, 0x10000, 0, 0          # stack and heap reserve/commit
        .long   0                               # LoaderFlags
        .long   16                              # NumberOfRvaAndSizes
        .fill   16, 8, 0                        # data directories: none (no relocations needed)
sections:
        .ascii  ".text\0\0\0"
        .long   textend - text                  # VirtualSize
        .long   TEXTRVA                         # VirtualAddress
        .long   rawend - text                   # SizeOfRawData
        .long   text - filestart                # PointerToRawData
        .long   0, 0                            # relocations, line numbers
        .short  0, 0
        .long   0xE0000060                      # CODE | INITIALIZED_DATA | EXECUTE | READ | WRITE
        # make-uki.py appends its section entries here; the headers end at 0x400
        .org    0x400

# ------------------------------------------------------------------ code (RVA 0x1000)
text:
entry:
        and     $-16, %rsp                      # never returns: an aligned frame of our own
        sub     $0x40, %rsp                     # shadow space + two stack arguments
        mov     %rcx, image_handle(%rip)
        mov     0x60(%rdx), %rax                # SystemTable->BootServices
        mov     %rax, bs(%rip)
        mov     0x40(%rdx), %rax                # SystemTable->ConOut
        mov     %rax, conout(%rip)
        lea     msg_start(%rip), %rcx
        call    print

# ---- the expected hash
        mov     image_handle(%rip), %rcx
        lea     guid_loaded_image(%rip), %rdx
        lea     loaded_image(%rip), %r8
        mov     bs(%rip), %rax
        call    *BS_HANDLE_PROTOCOL(%rax)
        test    %rax, %rax
        jnz     fail_expect
        mov     loaded_image(%rip), %rbx
        mov     48(%rbx), %eax                  # LoadOptionsSize
        test    %eax, %eax
        jz      from_section
        cmp     $130, %eax                      # 64 UTF-16 digits + a UTF-16 NUL, nothing else
        jne     fail_expect
        mov     56(%rbx), %rsi                  # LoadOptions
        cmpw    $0, 128(%rsi)
        jne     fail_expect
        mov     $2, %ecx                        # UTF-16: 2 bytes per digit
        jmp     parse
from_section:                                   # this image's own .cmdline section
        mov     64(%rbx), %rdi                  # ImageBase
        mov     0x3C(%rdi), %eax
        add     %rdi, %rax                      # the PE header
        movzwl  6(%rax), %ecx                   # NumberOfSections
        movzwl  20(%rax), %edx                  # SizeOfOptionalHeader
        lea     24(%rax,%rdx), %rdx             # the section table
        mov     name_cmdline(%rip), %r8
1:      test    %ecx, %ecx
        jz      fail_expect
        cmp     %r8, (%rdx)
        je      2f
        add     $40, %rdx
        dec     %ecx
        jmp     1b
2:      cmpl    $64, 8(%rdx)                    # VirtualSize: exactly the 64 digits
        jne     fail_expect
        mov     12(%rdx), %esi                  # VirtualAddress
        add     %rdi, %rsi
        mov     $1, %ecx
parse:                                          # %rsi: 64 digits, %rcx bytes apart
        lea     expected(%rip), %rdi
        mov     $32, %r10d
3:      call    hexdigit
        shl     $4, %eax
        mov     %eax, %r9d
        call    hexdigit
        or      %r9d, %eax
        mov     %al, (%rdi)
        inc     %rdi
        dec     %r10d
        jnz     3b
        lea     expected(%rip), %rsi
        lea     msg_expect_hex(%rip), %rdi
        call    tohex
        lea     msg_expect(%rip), %rcx
        call    print

# ---- the blob: \modus\stage2.efi from the first volume that has it, into private pages
        xor     %ecx, %ecx                      # AllocateAnyPages
        mov     $2, %edx                        # EfiLoaderData
        mov     $CAPPAGES, %r8d
        lea     buf(%rip), %r9
        mov     bs(%rip), %rax
        call    *BS_ALLOCATE_PAGES(%rax)
        test    %rax, %rax
        jnz     fail_blob
        mov     $2, %ecx                        # ByProtocol
        lea     guid_simple_fs(%rip), %rdx
        xor     %r8d, %r8d
        lea     nhandles(%rip), %r9
        lea     handles(%rip), %rax
        mov     %rax, 0x20(%rsp)
        mov     bs(%rip), %rax
        call    *BS_LOCATE_HANDLE_BUFFER(%rax)
        test    %rax, %rax
        jnz     fail_blob
        xor     %r12d, %r12d                    # the handle to try
4:      cmp     nhandles(%rip), %r12
        jae     fail_blob
        mov     handles(%rip), %rax
        mov     (%rax,%r12,8), %rcx
        inc     %r12
        lea     guid_simple_fs(%rip), %rdx
        lea     simple_fs(%rip), %r8
        mov     bs(%rip), %rax
        call    *BS_HANDLE_PROTOCOL(%rax)
        test    %rax, %rax
        jnz     4b
        mov     simple_fs(%rip), %rcx
        lea     root(%rip), %rdx
        call    *8(%rcx)                        # OpenVolume
        test    %rax, %rax
        jnz     4b
        mov     root(%rip), %rcx
        lea     file(%rip), %rdx
        lea     blob_name(%rip), %r8
        mov     $1, %r9d                        # EFI_FILE_MODE_READ
        movq    $0, 0x20(%rsp)
        call    *8(%rcx)                        # Open
        test    %rax, %rax
        jnz     4b
        xor     %r13d, %r13d                    # bytes read so far
5:      mov     $CAP + 1, %eax                  # ask for one byte more than CAP in all
        sub     %r13, %rax
        mov     %rax, size(%rip)
        mov     file(%rip), %rcx
        lea     size(%rip), %rdx
        mov     buf(%rip), %r8
        add     %r13, %r8
        call    *0x20(%rcx)                     # Read
        test    %rax, %rax
        jnz     fail_blob
        mov     size(%rip), %rax
        test    %rax, %rax
        jz      6f                              # end of file
        add     %rax, %r13
        cmp     $CAP, %r13
        ja      fail_big
        jmp     5b
6:      mov     %r13, blob_size(%rip)

# ---- measure the private copy
        mov     buf(%rip), %rsi
        mov     %r13, %rcx
        call    sha256
        lea     state(%rip), %rsi               # the digest, big-endian, into `digest'
        lea     digest(%rip), %rdi
        mov     $8, %ecx
7:      mov     (%rsi), %eax
        bswap   %eax
        mov     %eax, (%rdi)
        add     $4, %rsi
        add     $4, %rdi
        dec     %ecx
        jnz     7b
        lea     digest(%rip), %rsi
        lea     msg_blob_hex(%rip), %rdi
        call    tohex
        lea     msg_blob(%rip), %rcx
        call    print
        lea     digest(%rip), %rsi
        lea     expected(%rip), %rdi
        mov     $32, %ecx
        repe cmpsb
        jne     fail_mismatch

# ---- equal: hand the same pages to the firmware's loader
        lea     msg_match(%rip), %rcx
        call    print
        xor     %ecx, %ecx                      # BootPolicy FALSE
        mov     image_handle(%rip), %rdx        # parent
        xor     %r8d, %r8d                      # no device path: the image is in memory
        mov     buf(%rip), %r9                  # SourceBuffer: the bytes just hashed
        mov     blob_size(%rip), %rax
        mov     %rax, 0x20(%rsp)                # SourceSize
        lea     child(%rip), %rax
        mov     %rax, 0x28(%rsp)                # &ImageHandle
        mov     bs(%rip), %rax
        call    *BS_LOAD_IMAGE(%rax)
        test    %rax, %rax
        jnz     fail_load
        mov     child(%rip), %rcx
        xor     %edx, %edx
        xor     %r8d, %r8d
        mov     bs(%rip), %rax
        call    *BS_START_IMAGE(%rax)
        lea     msg_returned(%rip), %rcx
        jmp     halt

fail_expect:    lea     msg_no_expect(%rip), %rcx
                jmp     halt
fail_blob:      lea     msg_no_blob(%rip), %rcx
                jmp     halt
fail_big:       lea     msg_big(%rip), %rcx
                jmp     halt
fail_mismatch:  lea     msg_mismatch(%rip), %rcx
                jmp     halt
fail_load:      lea     msg_load(%rip), %rcx
halt:   and     $-16, %rsp                      # (a halt can come from inside a subroutine)
        call    print
        cli
8:      hlt
        jmp     8b

# ------------------------------------------------------------------ subroutines
# hexdigit: the digit at (%rsi) -> %eax (0..15), %rsi += %rcx.  A UTF-16 digit's high byte must
# be 0.  Anything but 0-9 a-f halts.
hexdigit:
        movzbl  (%rsi), %eax
        cmp     $2, %ecx
        jne     1f
        cmpb    $0, 1(%rsi)
        jne     fail_expect
1:      add     %rcx, %rsi
        sub     $0x30, %eax                     # '0'
        cmp     $9, %eax
        jbe     2f
        sub     $0x31, %eax                     # 'a' - '0'
        cmp     $5, %eax
        ja      fail_expect
        add     $10, %eax
2:      ret

# tohex: 32 bytes at %rsi -> 64 lowercase digits at %rdi
tohex:
        lea     hexdigits(%rip), %rdx
        mov     $32, %ecx
1:      movzbl  (%rsi), %eax
        shr     $4, %eax
        movzbl  (%rdx,%rax), %eax
        mov     %al, (%rdi)
        movzbl  (%rsi), %eax
        and     $15, %eax
        movzbl  (%rdx,%rax), %eax
        mov     %al, 1(%rdi)
        inc     %rsi
        add     $2, %rdi
        dec     %ecx
        jnz     1b
        ret

# print: the NUL-terminated ASCII string at %rcx -> ConOut (widened to UTF-16 in `wide')
print:
        sub     $0x28, %rsp                     # shadow space; aligns the call below
        lea     wide(%rip), %rdx
        xor     %eax, %eax
1:      movzbl  (%rcx), %eax
        mov     %ax, (%rdx)
        inc     %rcx
        add     $2, %rdx
        test    %eax, %eax
        jnz     1b
        mov     conout(%rip), %rcx
        lea     wide(%rip), %rdx
        call    *8(%rcx)                        # OutputString
        add     $0x28, %rsp
        ret

# sha256: FIPS 180-4 over %rcx bytes at %rsi -> `state' (eight 32-bit words, host order)
sha256:
        mov     %rsi, sha_ptr(%rip)
        mov     %rcx, sha_rem(%rip)
        mov     %rcx, sha_len(%rip)
        lea     sha_init(%rip), %rsi
        lea     state(%rip), %rdi
        mov     $32, %ecx
        rep movsb
1:      cmpq    $64, sha_rem(%rip)
        jb      2f
        mov     sha_ptr(%rip), %rsi
        call    compress
        addq    $64, sha_ptr(%rip)
        subq    $64, sha_rem(%rip)
        jmp     1b
2:      lea     pad(%rip), %rdi                 # the last 1 or 2 blocks
        xor     %eax, %eax
        mov     $128, %ecx
        rep stosb
        lea     pad(%rip), %rdi
        mov     sha_ptr(%rip), %rsi
        mov     sha_rem(%rip), %rcx
        rep movsb
        movb    $0x80, (%rdi)
        mov     $64, %ebx
        cmpq    $56, sha_rem(%rip)
        jb      3f
        mov     $128, %ebx
3:      mov     sha_len(%rip), %rax
        shl     $3, %rax                        # the length in bits, big-endian, at the end
        bswap   %rax
        lea     pad(%rip), %rdi
        mov     %rax, -8(%rdi,%rbx)
        lea     pad(%rip), %rsi
        call    compress
        cmpq    $56, sha_rem(%rip)
        jb      4f
        lea     pad+64(%rip), %rsi
        call    compress
4:      ret

# compress: one 64-byte block at %rsi into `state'.  a..h = r8d..r15d.
compress:
        lea     w(%rip), %rdi
        xor     %ebp, %ebp
1:      mov     (%rsi,%rbp,4), %eax             # W[0..15]: the block, big-endian
        bswap   %eax
        mov     %eax, (%rdi,%rbp,4)
        inc     %ebp
        cmp     $16, %ebp
        jb      1b
2:      mov     -60(%rdi,%rbp,4), %eax          # W[i-15]
        mov     %eax, %ebx
        ror     $7, %ebx
        mov     %eax, %ecx
        ror     $18, %ecx
        xor     %ecx, %ebx
        shr     $3, %eax
        xor     %eax, %ebx                      # s0
        mov     -8(%rdi,%rbp,4), %eax           # W[i-2]
        mov     %eax, %ecx
        ror     $17, %ecx
        mov     %eax, %edx
        ror     $19, %edx
        xor     %edx, %ecx
        shr     $10, %eax
        xor     %eax, %ecx                      # s1
        add     %ecx, %ebx
        add     -64(%rdi,%rbp,4), %ebx          # W[i-16]
        add     -28(%rdi,%rbp,4), %ebx          # W[i-7]
        mov     %ebx, (%rdi,%rbp,4)
        inc     %ebp
        cmp     $64, %ebp
        jb      2b
        lea     state(%rip), %rax
        mov     (%rax), %r8d
        mov     4(%rax), %r9d
        mov     8(%rax), %r10d
        mov     12(%rax), %r11d
        mov     16(%rax), %r12d
        mov     20(%rax), %r13d
        mov     24(%rax), %r14d
        mov     28(%rax), %r15d
        xor     %ebp, %ebp
3:      mov     %r12d, %eax                     # S1(e)
        ror     $6, %eax
        mov     %r12d, %ebx
        ror     $11, %ebx
        xor     %ebx, %eax
        mov     %r12d, %ebx
        ror     $25, %ebx
        xor     %ebx, %eax
        mov     %r12d, %ebx                     # Ch(e,f,g)
        and     %r13d, %ebx
        mov     %r12d, %ecx
        not     %ecx
        and     %r14d, %ecx
        xor     %ecx, %ebx
        add     %ebx, %eax
        add     %r15d, %eax
        lea     sha_k(%rip), %rdx
        add     (%rdx,%rbp,4), %eax
        add     (%rdi,%rbp,4), %eax             # T1
        mov     %r8d, %ebx                      # S0(a)
        ror     $2, %ebx
        mov     %r8d, %ecx
        ror     $13, %ecx
        xor     %ecx, %ebx
        mov     %r8d, %ecx
        ror     $22, %ecx
        xor     %ecx, %ebx
        mov     %r8d, %ecx                      # Maj(a,b,c)
        and     %r9d, %ecx
        mov     %r8d, %edx
        and     %r10d, %edx
        xor     %edx, %ecx
        mov     %r9d, %edx
        and     %r10d, %edx
        xor     %edx, %ecx
        add     %ecx, %ebx                      # T2
        mov     %r14d, %r15d                    # h = g, g = f, f = e, e = d + T1
        mov     %r13d, %r14d
        mov     %r12d, %r13d
        mov     %r11d, %r12d
        add     %eax, %r12d
        mov     %r10d, %r11d                    # d = c, c = b, b = a, a = T1 + T2
        mov     %r9d, %r10d
        mov     %r8d, %r9d
        mov     %eax, %r8d
        add     %ebx, %r8d
        inc     %ebp
        cmp     $64, %ebp
        jb      3b
        lea     state(%rip), %rax
        add     %r8d, (%rax)
        add     %r9d, 4(%rax)
        add     %r10d, 8(%rax)
        add     %r11d, 12(%rax)
        add     %r12d, 16(%rax)
        add     %r13d, 20(%rax)
        add     %r14d, 24(%rax)
        add     %r15d, 28(%rax)
        ret

# ------------------------------------------------------------------ constants
        .balign 8
guid_loaded_image:                              # 5B1B31A1-9562-11D2-8E3F-00A0C969723B
        .long   0x5B1B31A1
        .short  0x9562, 0x11D2
        .byte   0x8E, 0x3F, 0x00, 0xA0, 0xC9, 0x69, 0x72, 0x3B
guid_simple_fs:                                 # 964E5B22-6459-11D2-8E39-00A0C969723B
        .long   0x964E5B22
        .short  0x6459, 0x11D2
        .byte   0x8E, 0x39, 0x00, 0xA0, 0xC9, 0x69, 0x72, 0x3B
name_cmdline:
        .ascii  ".cmdline"
blob_name:                                      # L"\\modus\\stage2.efi"
        .short  0x5C, 0x6D, 0x6F, 0x64, 0x75, 0x73, 0x5C
        .short  0x73, 0x74, 0x61, 0x67, 0x65, 0x32, 0x2E, 0x65, 0x66, 0x69, 0
hexdigits:
        .ascii  "0123456789abcdef"
sha_init:
        .long   0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a
        .long   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
sha_k:
        .long   0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5
        .long   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174
        .long   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da
        .long   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967
        .long   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85
        .long   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070
        .long   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3
        .long   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
msg_start:      .asciz  "stage1: start\r\n"
msg_expect:     .ascii  "stage1: expect "
msg_expect_hex: .fill   64, 1, 0x3F
                .asciz  "\r\n"
msg_blob:       .ascii  "stage1: blob   "
msg_blob_hex:   .fill   64, 1, 0x3F
                .asciz  "\r\n"
msg_match:      .asciz  "stage1: match, starting the blob\r\n"
msg_no_expect:  .asciz  "stage1: HALT: no valid expected hash\r\n"
msg_no_blob:    .asciz  "stage1: HALT: no blob\r\n"
msg_big:        .asciz  "stage1: HALT: blob larger than the cap\r\n"
msg_mismatch:   .asciz  "stage1: HALT: hash mismatch\r\n"
msg_load:       .asciz  "stage1: HALT: LoadImage refused the blob\r\n"
msg_returned:   .asciz  "stage1: HALT: the blob returned\r\n"

# ------------------------------------------------------------------ variables (zeroed)
        .balign 8
image_handle:   .quad   0
bs:             .quad   0
conout:         .quad   0
loaded_image:   .quad   0
handles:        .quad   0
nhandles:       .quad   0
simple_fs:      .quad   0
root:           .quad   0
file:           .quad   0
buf:            .quad   0
size:           .quad   0
blob_size:      .quad   0
child:          .quad   0
sha_ptr:        .quad   0
sha_rem:        .quad   0
sha_len:        .quad   0
state:          .fill   32, 1, 0
expected:       .fill   32, 1, 0
digest:         .fill   32, 1, 0
w:              .fill   256, 1, 0
pad:            .fill   128, 1, 0
wide:           .fill   256, 1, 0
textend:
        .balign 512, 0
rawend:
