SECTIONS { . = 0; .all : { *(.start) *(.text*) *(.rodata*) *(.data*) *(.bss*) } /DISCARD/ : { *(.note*) *(.comment*) *(.eh_frame*) *(.dyn*) *(.gnu*) *(.hash*) *(.interp) } }
