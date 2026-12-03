#!/usr/bin/env python3
"""lossy-relay.py -- a bad Internet path between a QEMU guest NIC and its netdev, no root.

QEMU sends every frame through two filter-redirectors (one per direction) to this relay over
127.0.0.1 TCP chardevs (4-byte big-endian length + frame), and takes them back the same way:

  -chardev socket,id=ga,host=127.0.0.1,port=P0  -chardev socket,id=gb,host=127.0.0.1,port=P1
  -chardev socket,id=ha,host=127.0.0.1,port=P2  -chardev socket,id=hb,host=127.0.0.1,port=P3
  -object filter-redirector,id=rg,netdev=n0,queue=rx,outdev=ga,indev=gb    guest -> netdev
  -object filter-redirector,id=rh,netdev=n0,queue=tx,outdev=ha,indev=hb    netdev -> guest

Each direction: a bottleneck of RATE Mbit/s with a QUEUE-byte tail-drop buffer, then random
loss LOSS, then one-way delay DELAY ms +- JITTER ms (jitter reorders).  Prints the four ports
on stdout, one line, then serves until QEMU disconnects.  Listens on 127.0.0.1 only.

  lossy-relay.py [--loss 0.03] [--delay 40] [--jitter 10] [--rate 20] [--queue 65536] [--seed 1]
"""
import argparse, heapq, random, socket, struct, sys, threading, time

ap = argparse.ArgumentParser()
ap.add_argument("--loss", type=float, default=0.03)
ap.add_argument("--delay", type=float, default=40.0)
ap.add_argument("--jitter", type=float, default=10.0)
ap.add_argument("--rate", type=float, default=20.0)
ap.add_argument("--queue", type=int, default=65536)
ap.add_argument("--seed", type=int, default=1)
ap.add_argument("--stats", help="file to write per-direction counts to at exit")
a = ap.parse_args()

lsocks = []
for i in range(4):
    s = socket.socket(); s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    s.bind(("127.0.0.1", 0)); s.listen(1); lsocks.append(s)
print(" ".join(str(s.getsockname()[1]) for s in lsocks), flush=True)

def recv_exact(c, n):
    b = b""
    while len(b) < n:
        x = c.recv(n - len(b))
        if not x: raise EOFError
        b += x
    return b

stats = {}
done = threading.Event()

class Dir:
    def __init__(self, name, cin, cout, seed):
        self.name, self.cin, self.cout = name, cin, cout
        self.rng = random.Random(seed)
        self.lock = threading.Condition()
        self.heap = []; self.n = 0
        self.busy_until = 0.0          # when the bottleneck finishes what it holds
        self.st = dict(frames=0, queue_drop=0, loss_drop=0, sent=0)
        stats[name] = self.st
    def reader(self):
        try:
            while True:
                ln = struct.unpack(">I", recv_exact(self.cin, 4))[0]
                f = recv_exact(self.cin, ln)
                now = time.monotonic(); self.st["frames"] += 1
                bps = a.rate * 1e6 / 8
                backlog = max(0.0, self.busy_until - now) * bps
                if backlog + len(f) > a.queue:
                    self.st["queue_drop"] += 1; continue
                self.busy_until = max(self.busy_until, now) + len(f) / bps
                if self.rng.random() < a.loss:
                    self.st["loss_drop"] += 1; continue
                t = self.busy_until + (a.delay + self.rng.uniform(-a.jitter, a.jitter)) / 1000.0
                with self.lock:
                    heapq.heappush(self.heap, (t, self.n, f)); self.n += 1
                    self.lock.notify()
        except (EOFError, OSError):
            done.set()
            with self.lock: self.lock.notify()
    def writer(self):
        while not done.is_set():
            with self.lock:
                while not self.heap and not done.is_set(): self.lock.wait(0.5)
                if done.is_set(): return
                t, _, f = self.heap[0]
                dt = t - time.monotonic()
                if dt > 0: self.lock.wait(dt); continue
                heapq.heappop(self.heap)
            try:
                self.cout.sendall(struct.pack(">I", len(f)) + f); self.st["sent"] += 1
            except OSError:
                done.set(); return

conns = []
for s in lsocks:
    c, _ = s.accept(); c.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1); conns.append(c); s.close()
dirs = [Dir("guest->host", conns[0], conns[1], a.seed), Dir("host->guest", conns[2], conns[3], a.seed + 1)]
ts = []
for d in dirs:
    for fn in (d.reader, d.writer):
        t = threading.Thread(target=fn, daemon=True); t.start(); ts.append(t)
done.wait()
if a.stats:
    with open(a.stats, "w") as fh:
        for k, v in stats.items(): fh.write(f"{k} {v}\n")
