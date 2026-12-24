"""abguest.py -- start the attested builder's guest for the tests here, and take its results.

BUILDER_DIR is what scripts/make-attested-builder.sh leaves (stage0.rom, builder.blob,
builder.efi.layout).  QEMU=..., SNP_CPUS=... (taskset -c).  QEMU's sockets are unix sockets in the
work directory: nothing listens on the network.
"""
import base64
import hashlib
import importlib.util
import io
import os
import re
import subprocess
import tarfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
TREE = os.path.normpath(os.path.join(HERE, "../.."))
QEMU = os.environ.get("QEMU", "/mnt/data-fast/claude/qemu-snp/build/qemu-system-x86_64")
CPUS = os.environ.get("SNP_CPUS", "96-127,224-255")
_spec = importlib.util.spec_from_file_location("ab_results", TREE + "/scripts/ab-results.py")
ab_results = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(ab_results)

END = rb"AB-STOP|GUEST-STOPPED|AB-AUTORUN-DIED|HALT"


def layout_word(builder, key):
    t = open(builder + "/builder.efi.layout").read()
    return int(re.search(r":" + key + r"\s+#x([0-9A-Fa-f]+)", t).group(1), 16)


def plain_rom(builder):
    """The TEST ROM that runs BUILDER's blob on a plain machine (the release ROM runs only under SNP),
    made beside it once."""
    rom, blob = builder + "/stage0-TEST-ONLY-plain.rom", builder + "/builder.blob"
    want = hashlib.sha256(open(blob, "rb").read()).digest()
    if not os.path.exists(rom) or open(rom, "rb").read()[0xFF00:0xFF20] != want:
        subprocess.run(["sh", TREE + "/scripts/snp-stage0.sh", "--test-plain", blob, rom], check=True,
                       stdout=subprocess.DEVNULL)
    return rom


def archive(path, targets, files):
    """A release archive: the recipe TARGETS (its text), FILES (name -> bytes).  -> its SHA-256, hex."""
    recipe = "(:modus-release-recipe 1 :repos () :targets (%s))\n" % targets
    with tarfile.open(path, "w", format=tarfile.USTAR_FORMAT) as t:
        for name, data in sorted({"build/recipe.sexp": recipe.encode(), **files}.items()):
            i = tarfile.TarInfo(name)
            i.size = len(data)
            t.addfile(i, io.BytesIO(data))
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


class Guest:
    """One guest.  HOST_DATA: 64 hex digits = an SEV-SNP guest with that HOST_DATA, "" = an SNP
    guest given none, None = a plain KVM (or ACCEL) machine, started by the plain TEST ROM."""

    def __init__(self, builder, work, inputs, target, host_data=None, serial=None, extra=(), accel="kvm",
                 rom=None, blob=None, cpu=None):
        os.makedirs(work, exist_ok=True)
        self.builder, self.work = os.path.abspath(builder), os.path.abspath(work)
        self.serial = self.work + "/serial.txt"
        self.qmp_path = self.work + "/qmp.sock"
        for p in (self.serial, self.qmp_path):
            if os.path.exists(p):
                os.unlink(p)
        rom = rom or (plain_rom(self.builder) if host_data is None else self.builder + "/stage0.rom")
        mem = str(layout_word(self.builder, "RAM-END") >> 20)
        machine = ["-machine", "q35", "-cpu", cpu or ("max" if accel == "tcg" else "host")]
        if host_data is not None:
            hd = ",host-data=" + base64.b64encode(bytes.fromhex(host_data)).decode() if host_data else ""
            machine = ["-machine", "q35,confidential-guest-support=sev0", "-object",
                       "sev-snp-guest,id=sev0,cbitpos=51,reduced-phys-bits=1" + hd, "-cpu", "EPYC-Milan"]
        cmd = ["taskset", "-c", CPUS, QEMU, "-accel", accel, *machine, "-smp", "1", "-m", mem,
               "-bios", rom,
               "-fw_cfg", "name=opt/modus/blob,file=" + (blob or self.builder + "/builder.blob"),
               "-nodefaults", "-display", "none", "-no-reboot", "-monitor", "none",
               "-qmp", "unix:" + self.qmp_path + ",server=on,wait=off",
               "-serial", serial or "file:" + self.serial, *extra]
        if inputs:
            cmd += ["-fw_cfg", "name=opt/modus/inputs,file=" + inputs]
        if target is not None:
            with open(self.work + "/target.txt", "w") as f:
                f.write(target)
            cmd += ["-fw_cfg", "name=opt/modus/target,file=" + self.work + "/target.txt"]
        self.log = open(self.work + "/qemu.log", "wb")
        self.q = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=self.log, stderr=subprocess.STDOUT)

    def out(self):
        try:
            return open(self.serial, "rb").read()
        except FileNotFoundError:
            return b""

    def wait(self, pat, limit):
        t = time.time()
        while time.time() - t < limit:
            if re.search(pat, self.out()):
                return True
            if self.q.poll() is not None:
                return re.search(pat, self.out()) is not None
            time.sleep(0.5)
        return False

    def results(self, out=None):
        """The files the guest left: name -> bytes.  None when there is no done marker."""
        out = out or self.work + "/got"
        try:
            got = ab_results.fetch(ab_results.Qmp(self.qmp_path), self.builder + "/builder.efi.layout", out)
        except SystemExit as e:
            if e.code == 3:
                return None
            raise RuntimeError(str(e.code))
        return {n: open(os.path.join(out, os.path.basename(n)), "rb").read() for n, _, _ in got}

    def memory(self, addr, n):
        return ab_results.Qmp(self.qmp_path).memory(addr, n, self.work + "/.pmem")

    def kill(self):
        if self.q.poll() is None:
            self.q.kill()
        self.q.wait()
        self.log.close()
        if os.path.exists(self.qmp_path):
            os.unlink(self.qmp_path)
