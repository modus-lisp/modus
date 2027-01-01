/* newer.c -- what the sound service of a later Android asks of its system, and Android 15 has not: preloaded into it. */
int AIBinder_Class_setTransactionCodeToFunctionNameMap(void *c, const char **names, unsigned long n) { return 0; }
int AApexInfo_create(void **info) { *info = 0; return 1; }          /* it is of no module */
void AApexInfo_destroy(void *info) {}
const char *AApexInfo_getName(const void *info) { return ""; }
