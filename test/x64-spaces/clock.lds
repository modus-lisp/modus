/* one page, as the file is so is it in memory; the numbers are at its end */
VERSION { LINUX_2.6 { global: __vdso_clock_gettime; __vdso_gettimeofday; __vdso_time; clock_gettime; gettimeofday; time; local: *; }; }
PHDRS { all PT_LOAD FLAGS(5) FILEHDR PHDRS; dyn PT_DYNAMIC FLAGS(4); }
SECTIONS {
  . = SIZEOF_HEADERS;
  .hash : { *(.hash) } :all .gnu.hash : { *(.gnu.hash) } .dynsym : { *(.dynsym) } .dynstr : { *(.dynstr) }
  .gnu.version : { *(.gnu.version) } .gnu.version_d : { *(.gnu.version_d) }
  .dynamic : { *(.dynamic) } :all :dyn
  .rodata : { *(.rodata*) } :all
  .text : { *(.text*) } :all
  ASSERT(. <= 0xFC0, "the code runs into the numbers")
  numbers = 0xFC0;
  /DISCARD/ : { *(.note*) *(.eh_frame*) *(.comment) *(.data*) *(.bss*) *(.got*) *(.plt*) }
}
