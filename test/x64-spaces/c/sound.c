/* sound.c -- sound for net/x64-linux-sound.lisp (../sound.py).
   play FORMAT RATE CHANNELS HZ MS: a sine at half of full strength by the real library, and waits until it was heard.
   tell: what the server says of itself; a stream stopped, gone on with, emptied, made quieter, run dry; its times.
   eager: writes three times what it was asked for, and from then on only what it is asked for.
   bad N: a rule broken, the Nth.   noise SEED: 200 connections that say nonsense, some of it nearly right. */
#include <errno.h>
#include <math.h>
#include <poll.h>
#include <pulse/pulseaudio.h>
#include <pulse/simple.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>
static unsigned char b[1 << 22];
static int sine(const pa_sample_spec *s, double hz, int ms, double most) {
  int n = (long)s->rate * ms / 1000, i, c; unsigned char *p = b;
  for (i = 0; i < n; i++) for (c = 0; c < s->channels; c++) {
    double v = most * sin(2 * M_PI * hz * i / s->rate); int w;
    switch (s->format) {
      case PA_SAMPLE_U8: *p++ = 128 + (int)(v * 127); break;
      case PA_SAMPLE_S16LE: w = v * 32767; memcpy(p, &w, 2); p += 2; break;
      case PA_SAMPLE_S24LE: w = v * 8388607; memcpy(p, &w, 3); p += 3; break;
      case PA_SAMPLE_S32LE: w = v * 2147483647.0; memcpy(p, &w, 4); p += 4; break;
      default: { float f = v; memcpy(p, &f, 4); p += 4; }
    } }
  return p - b;
}
static pa_mainloop *l; static int done, asked, events;
static void turn(int ms) { pa_usec_t end = pa_rtclock_now() + ms * 1000; while (!done && pa_rtclock_now() < end) { pa_mainloop_prepare(l, 5000); pa_mainloop_poll(l); pa_mainloop_dispatch(l); } done = 0; }
static void sink(pa_context *c, const pa_sink_info *i, int eol, void *u) { if (eol) done = 1; else printf("sink %s: %s, %d Hz, %d channels\n", i->name, i->description, i->sample_spec.rate, i->sample_spec.channels); }
static void source(pa_context *c, const pa_source_info *i, int eol, void *u) { if (eol) { printf("sources: %s\n", eol < 0 ? "error" : "none more"); done = 1; } else printf("A SOURCE\n"); }
static void server(pa_context *c, const pa_server_info *i, void *u) { printf("server %s, plays to %s, would record from %s\n", i->server_name, i->default_sink_name, i->default_source_name); done = 1; }
static void input(pa_context *c, const pa_sink_input_info *i, int eol, void *u) { if (eol) done = 1; else printf("stream %s at %d%%%s\n", i->name, (int)(pa_cvolume_avg(&i->volume) * 100 / PA_VOLUME_NORM), i->corked ? ", stopped" : ""); }
static void ok(pa_stream *s, int good, void *u) { printf("%s%s\n", (char *)u, good ? "" : ": NO"); done = 1; }
static void cok(pa_context *c, int good, void *u) { printf("%s%s\n", (char *)u, good ? "" : ": refused"); done = 1; }
static void more(pa_stream *s, size_t n, void *u) { asked += n; }
static void dry(pa_stream *s, void *u) { events |= 1; } static void began(pa_stream *s, void *u) { events |= 2; }
static int tell(void) {
  l = pa_mainloop_new(); pa_context *c = pa_context_new(pa_mainloop_get_api(l), "the tester"); pa_context_connect(c, 0, PA_CONTEXT_NOAUTOSPAWN, 0);
  while (pa_context_get_state(c) < PA_CONTEXT_READY) pa_mainloop_iterate(l, 1, 0);
  if (pa_context_get_state(c) != PA_CONTEXT_READY) { printf("no server: %s\n", pa_strerror(pa_context_errno(c))); return 1; }
  pa_context_get_server_info(c, server, 0); turn(3000); pa_context_get_sink_info_list(c, sink, 0); turn(3000); pa_context_get_source_info_list(c, source, 0); turn(3000);
  pa_context_set_sink_volume_by_index(c, 0, pa_cvolume_set(&(pa_cvolume){0}, 2, 100), cok, "the desk's volume"); turn(3000);
  pa_context_exit_daemon(c, cok, "the end of the server"); turn(3000);
  pa_sample_spec ss = {PA_SAMPLE_S16LE, 48000, 1}; pa_buffer_attr a = {-1, 19200, 9600, 1920, -1};
  pa_stream *r = pa_stream_new(c, "in", &ss, 0); pa_stream_connect_record(r, 0, 0, 0); while (pa_stream_get_state(r) < PA_STREAM_READY) pa_mainloop_iterate(l, 1, 0); printf("recording: %s\n", pa_stream_get_state(r) == PA_STREAM_READY ? "YES" : pa_strerror(pa_context_errno(c)));
  pa_stream *s = pa_stream_new(c, "a tone", &ss, 0); pa_stream_set_write_callback(s, more, 0); pa_stream_set_underflow_callback(s, dry, 0); pa_stream_set_started_callback(s, began, 0);
  pa_stream_connect_playback(s, 0, &a, PA_STREAM_START_CORKED | PA_STREAM_INTERPOLATE_TIMING | PA_STREAM_AUTO_TIMING_UPDATE, 0, 0); while (pa_stream_get_state(s) < PA_STREAM_READY) pa_mainloop_iterate(l, 1, 0);
  const pa_buffer_attr *g = pa_stream_get_buffer_attr(s); printf("ready %d: %u %u %u, writable %zu\n", pa_stream_get_state(s) == PA_STREAM_READY, g->tlength, g->prebuf, g->minreq, pa_stream_writable_size(s));
  sine(&ss, 1000, 1000, 0.5); pa_stream_write(s, b, 19200, 0, 0, 0); pa_context_get_sink_input_info_list(c, input, 0); turn(3000); turn(100); printf("asked %d, events %d\n", asked - 19200, events);
  pa_stream_cork(s, 0, ok, "on"); turn(3000); turn(100); printf("asked for more: %d, events %d\n", asked > 19200 && asked % 960 == 0, events);
  turn(400); printf("events %d\n", events); events = 0;
  pa_stream_set_buffer_attr(s, &a, ok, "lengths"); turn(3000);
  pa_context_set_sink_input_volume(c, pa_stream_get_index(s), pa_cvolume_set(&(pa_cvolume){0}, 1, PA_VOLUME_NORM / 2), cok, "half as loud"); turn(3000);
  pa_stream_write(s, b, 19200, 0, 0, 0); turn(100); pa_stream_flush(s, ok, "emptied"); turn(3000); turn(200);
  pa_stream_write(s, b, 9600, 0, 0, 0); pa_context_get_sink_input_info_list(c, input, 0); turn(3000); pa_stream_drain(s, ok, "heard"); turn(3000);
  pa_stream_update_timing_info(s, ok, "times"); turn(3000); const pa_timing_info *t = pa_stream_get_timing_info(s); pa_usec_t us = 0; int neg; pa_stream_get_latency(s, &us, &neg);
  printf("written %ld, all read %d, clocks %d, latency %d ms\n", (long)t->write_index, t->read_index == t->write_index, t->synchronized_clocks, (int)(us / 1000));
  pa_stream_disconnect(s); while (pa_stream_get_state(s) < PA_STREAM_FAILED) pa_mainloop_iterate(l, 1, 0); pa_context_disconnect(c); printf("over\n"); return 0;
}
/* a program that writes more than it was asked for, and then only when asked again */
static int eager(void) {
  l = pa_mainloop_new(); pa_context *c = pa_context_new(pa_mainloop_get_api(l), "eager"); pa_context_connect(c, 0, PA_CONTEXT_NOAUTOSPAWN, 0); while (pa_context_get_state(c) < PA_CONTEXT_READY) pa_mainloop_iterate(l, 1, 0);
  pa_sample_spec ss = {PA_SAMPLE_S16LE, 48000, 1}; pa_buffer_attr a = {-1, 19200, -1, 1920, -1}; pa_stream *s = pa_stream_new(c, "much", &ss, 0); pa_stream_set_write_callback(s, more, 0);
  pa_stream_connect_playback(s, 0, &a, 0, 0, 0); while (pa_stream_get_state(s) < PA_STREAM_READY) pa_mainloop_iterate(l, 1, 0);
  sine(&ss, 1000, 1000, 0.5); int at = 60000; pa_stream_write(s, b, at, 0, 0, 0); asked = 0; pa_usec_t end = pa_rtclock_now() + 5000000;
  while (at < 96000 && pa_rtclock_now() < end) { turn(20); if (asked) { int n = pa_stream_writable_size(s); asked = 0; if (n > 96000 - at) n = 96000 - at; pa_stream_write(s, b + at, n, 0, 0, 0); at += n; } }
  pa_stream_drain(s, ok, "heard"); turn(3000); printf("written %d\n", at); return 0;
}
static int s; typedef unsigned u32;
static void dial(void) { struct sockaddr_un a = {AF_UNIX, "/run/modus/pulse"}; s = socket(AF_UNIX, SOCK_STREAM, 0); if (connect(s, (void *)&a, sizeof a)) { perror("connect"); exit(1); } }
static unsigned char *q; static void u8(int x) { *q++ = x; } static void u32s(u32 x) { u8(x >> 24); u8(x >> 16); u8(x >> 8); u8(x); } static void L(u32 x) { u8('L'); u32s(x); }
static void head(u32 command) { q = b + 20; L(command); L(7); }
static int post(u32 channel, u32 flags) { u32 n = q - b - 20; u32 h[5] = {htonl(n), htonl(channel), 0, 0, htonl(flags)}; memcpy(b, h, 20); return send(s, b, n + 20, MSG_NOSIGNAL); }
static void auth(void) { head(8); L(32); u8('x'); u32s(256); memset(q, 0, 256); q += 256; post(-1, 0); }
static void create(int kind, int channels, u32 rate, u32 most) {
  head(3); u8('a'); u8(kind); u8(channels); u32s(rate); u8('m'); u8(channels); for (int i = 0; i < channels; i++) u8(0); L(-1); u8('N'); L(most); u8('0'); L(-1); L(-1); L(-1); L(0); u8('v'); u8(channels); for (int i = 0; i < channels; i++) u32s(65536);
  for (int i = 0; i < 9; i++) u8('0'); u8('P'); u8('N'); for (int i = 0; i < 7; i++) u8('0'); post(-1, 0);
}
static u32 get32(unsigned char *p) { return p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3]; }
/* the next message's command and its first number after the tag; -1 at the end, -2 after a while */
static int hear(u32 *first) {
  unsigned char h[20], *m = b + (1 << 21); int n = 0, r; struct pollfd p = {s, POLLIN}; if (poll(&p, 1, 2500) <= 0) return -2;
  while (n < 20) { if ((r = read(s, h + n, 20 - n)) <= 0) return -1; n += r; } int len = get32(h); n = 0; while (n < len) { if ((r = read(s, m + n, len - n)) <= 0) return -1; n += r; }
  if (first) *first = len >= 15 ? get32(m + 11) : 0; return get32(m + 1);
}
int main(int n, char **v) {
  setbuf(stdout, 0);
  if (!strcmp(v[1], "tell")) return tell();
  if (!strcmp(v[1], "eager")) return eager();
  if (!strcmp(v[1], "play")) {
    pa_sample_spec ss = {pa_parse_sample_format(v[2]), atoi(v[3]), atoi(v[4])}; int e = 0; pa_simple *p = pa_simple_new(0, "the player", PA_STREAM_PLAYBACK, 0, "a tone", &ss, 0, 0, &e);
    if (!p) { printf("no: %s\n", pa_strerror(e)); return 1; } int k = sine(&ss, atof(v[5]), atoi(v[6]), 0.5), at, m = pa_frame_size(&ss) * 1000;
    for (at = 0; at < k; at += m) if (pa_simple_write(p, b + at, k - at < m ? k - at : m, &e)) { printf("write: %s\n", pa_strerror(e)); return 1; }
    e = 0; pa_simple_drain(p, &e); printf("heard: %s\n", pa_strerror(e)); pa_simple_free(p); return 0;
  }
  if (!strcmp(v[1], "bad")) {
    u32 x; int k = atoi(v[2]), r; dial(); if (k > 1) { auth(); hear(&x); }
    switch (k) {
      case 0: head(20); post(-1, 0); break;                               /* a question before the greeting */
      case 1: head(8); u8('t'); u8('x'); u8(0); post(-1, 0); break;       /* a string for a number */
      case 2: { u32 h[5] = {htonl(1 << 30), -1}; send(s, h, 20, 0); break; }  /* a thousand million bytes */
      case 3: head(8); post(-1, 0); break;                                /* nothing where its values are */
      case 4: head(10); u8('t'); u8('a'); post(-1, 0); break;             /* a string without an end */
      case 5: head(20); post(-1, 0x80000000u); break;                     /* shared memory */
      case 6: head(8); L(32); u8('x'); u32s(0xfffffff0); post(-1, 0); break;  /* more bytes than there are */
      case 7: create(3, 2, 48000, -1); hear(&x); q = b + 20 + 64; { u32 id = x; u32 h[5] = {htonl(64), htonl(id), htonl(1), 0, 0}; memcpy(b, h, 20); send(s, b, 84, 0); } break;  /* sound far away */
      case 8: create(3, 0, 48000, -1); break;                             /* no channels */
      case 9: create(1, 2, 48000, -1); printf("%d ", hear(&x)); printf("%u, ", x); create(3, 2, 7, -1); printf("%d ", hear(&x)); printf("%u, ", x);     /* a kind and a rate we do not play; more streams than 32; a command nobody has: errors, no more */
        for (int i = 0; i < 33; i++) { create(3, 2, 48000, 4096); r = hear(&x); } printf("%d %u, ", r, x); head(200); post(-1, 0); printf("%d ", hear(&x)); printf("%u\n", x); return 0;
    }
    while ((r = hear(0)) >= 0); printf(r == -1 ? "over\n" : "STILL THERE\n"); return 0;
  }
  srand(atoi(v[2]));
  for (int i = 0; i < 200; i++) {
    dial(); auth(); u32 id = 0; if (i % 2) { int r; hear(&id); create(rand() % 3 ? 3 : 5, 1 + rand() % 3, 8000 << rand() % 3, rand() % 2 ? -1 : rand() % 5000); r = hear(&id); }
    for (int j = 0; j < 40; j++) {
      head(rand() % 90); int m = rand() % 6; if (rand() % 2) L(id); while (m--) switch (rand() % 9) { case 0: case 1: L(rand() % 3 ? rand() % 9 : -(rand() % 9)); break; case 2: u8('N'); break; case 3: u8('t'); u8('d'); u8(0); break; case 4: u8('1'); break;
        case 5: u8('v'); u8(2); u32s(rand()); u32s(1); break; case 6: u8(rand()); break; case 7: u8('P'); u8('N'); break; case 8: u8('T'); u32s(1); u32s(2); }
      if (rand() % 4 == 0) { int k = rand() % 5000; for (m = 0; m < k; m++) q[m] = rand(); q += k; }
      if (post(rand() % 3 ? -1 : id, rand() % 4 ? 0 : rand() % 5) < 0) break;
    }
    close(s);
  }
  printf("noise over\n"); return 0;
}
