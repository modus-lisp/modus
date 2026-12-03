/* stage0-qemu-parse.c -- run QEMU's OWN firmware-table parsing on a ROM, without QEMU or SEV.
 *
 * test/snp/stage0-offline.sh extracts, verbatim, from a QEMU source tree:
 *   hw/i386/pc_sysfw_ovmf.c  pc_system_parse_ovmf_flash, pc_system_ovmf_table_find  (ovmf.inc)
 *   target/i386/sev.c        pc_system_parse_sev_metadata                            (meta.inc)
 *                            sev_es_parse_reset_block, sev_es_find_reset_vector      (reset.inc)
 * and compiles them against the few stubs below, then prints what QEMU's SNP launch would use:
 * the AP reset address and each SEV metadata descriptor (snp_populate_metadata_pages' input). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <assert.h>

typedef struct { uint8_t data[16]; } QemuUUID;
static int qemu_uuid_parse(const char *s, QemuUUID *u) {       /* big-endian field order */
    int j = 0;
    for (int i = 0; s[i] && j < 16; i++) {
        if (s[i] == '-') continue;
        unsigned v; sscanf(s + i, "%2x", &v); u->data[j++] = v; i++;
    }
    return j == 16 ? 0 : -1;
}
static QemuUUID qemu_uuid_bswap(QemuUUID u) {                  /* to the in-memory GUID layout */
    QemuUUID r = u;
    r.data[0] = u.data[3]; r.data[1] = u.data[2]; r.data[2] = u.data[1]; r.data[3] = u.data[0];
    r.data[4] = u.data[5]; r.data[5] = u.data[4]; r.data[6] = u.data[7]; r.data[7] = u.data[6];
    return r;
}
static bool qemu_uuid_is_equal(const QemuUUID *a, const QemuUUID *b) { return !memcmp(a, b, 16); }
#define le16_to_cpu(x) (x)
#define TARGET_PAGE_SIZE 4096
#define error_report(...) (fprintf(stderr, __VA_ARGS__), fputc('\n', stderr))
#define g_malloc malloc
#define g_memdup2(p, n) memcpy(malloc(n), (p), (n))

/* include/hw/i386/pc.h */
typedef enum { SEV_DESC_TYPE_UNDEF, SEV_DESC_TYPE_SNP_SEC_MEM, SEV_DESC_TYPE_SNP_SECRETS,
               SEV_DESC_TYPE_CPUID, SEV_DESC_TYPE_SNP_KERNEL_HASHES = 0x10 } ovmf_sev_metadata_desc_type;
typedef struct __attribute__((__packed__)) OvmfSevMetadataDesc {
    uint32_t base; uint32_t len; ovmf_sev_metadata_desc_type type; } OvmfSevMetadataDesc;
typedef struct __attribute__((__packed__)) OvmfSevMetadata {
    uint8_t signature[4]; uint32_t len; uint32_t version; uint32_t num_desc;
    OvmfSevMetadataDesc descs[]; } OvmfSevMetadata;
/* target/i386/sev.c */
#define OVMF_TABLE_FOOTER_GUID "96b582de-1fb2-45f7-baea-a366c55a082d"   /* pc_sysfw_ovmf.c */
#define SEV_INFO_BLOCK_GUID "00f771de-1a7e-4fcb-890e-68c77e2fb44e"
typedef struct __attribute__((__packed__)) SevInfoBlock { uint32_t reset_addr; } SevInfoBlock;
bool pc_system_ovmf_table_find(const char *entry, uint8_t **data, int *data_len);

#include "ovmf.inc"
#include "meta.inc"
#include "reset.inc"

int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "rb");
    static uint8_t rom[16 << 20];
    size_t n = fread(rom, 1, sizeof rom, f);
    pc_system_parse_ovmf_flash(rom, n);
    pc_system_parse_sev_metadata(rom, n);
    uint32_t addr;
    if (sev_es_find_reset_vector(rom, n, &addr)) { puts("no reset vector"); return 1; }
    printf("reset_addr %#x\n", addr);
    OvmfSevMetadata *m = pc_system_get_ovmf_sev_metadata_ptr();
    if (!m) { puts("no SEV metadata"); return 1; }
    printf("metadata version %u, %u descriptors\n", m->version, m->num_desc);
    for (uint32_t i = 0; i < m->num_desc; i++)
        printf("desc %#010x +%#x type %d\n", m->descs[i].base, m->descs[i].len, m->descs[i].type);
    return 0;
}
