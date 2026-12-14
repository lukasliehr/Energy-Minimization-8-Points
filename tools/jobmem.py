"""Memory and processor limits of the builds (2026-12-14; at most 50 GB of memory and 16 threads on the shared build
server). Used by `mk.py`, `rebuild.py`, `amal.py`.

* `SLICE` (e.g. `opt8.slice`): every `lean` process runs in a scope of this systemd user slice, whose limits
  bound the whole build. Set once (until the next reboot) with
      systemctl --user set-property --runtime opt8.slice MemoryMax=46G MemorySwapMax=0 CPUQuota=1600%
  The scope of a process keeps its own `MemoryMax` (`MEMJOB`/`MEMCAP` of the callers): a runaway elaboration
  stops there.
* Every process is measured: its peak resident memory and its processor time (`/usr/bin/time`), printed in the
  log line of the module as `… s  x.xx GB  y.y cpu` (the parsers of the logs read `^(\\S+)\\s+([0-9.]+) s` and are
  not affected).
* `MEMBUDGET` (GB, 0 = off): a module starts only if the memory of the running modules and its own estimate stay
  within the budget; the first module always starts. The memory of a running module is the larger of its
  estimate and its present anonymous memory (`memory.stat` of its scope). Estimates: the peaks measured in
  earlier logs (`MEMTAB`: comma-separated files, later ones win) times `MEMMARGIN` (1.1), else the first
  matching rule of `MEMRULES` (`regex=GB;regex=GB;…`), else `MEMDEF` (GB, 3).
"""
import itertools, os, re

SLICE = os.environ.get("SLICE", "")
BUDGET = float(os.environ.get("MEMBUDGET", "0") or 0)
DEF = float(os.environ.get("MEMDEF", "3"))
MARGIN = float(os.environ.get("MEMMARGIN", "1.1"))
RULES = [(re.compile(r.rsplit("=", 1)[0]), float(r.rsplit("=", 1)[1]))
         for r in os.environ.get("MEMRULES", "").split(";") if r.strip()]
LINE = re.compile(r"^(\S+)\s+[0-9.]+ s\s+([0-9.]+) GB")
CG = "/sys/fs/cgroup/user.slice/user-%d.slice/user@%d.service" % (os.getuid(), os.getuid())
_count = itertools.count()


def _table():
    t = {}
    for f in filter(None, os.environ.get("MEMTAB", "").split(",")):
        for l in open(os.path.expanduser(f)):
            m = LINE.match(l)
            if m:
                t[m.group(1)] = float(m.group(2))
    return t


TAB = _table()


def estimate(m):
    if m in TAB:
        return TAB[m] * MARGIN
    for r, gb in RULES:
        if r.search(m):
            return gb
    return DEF


class Job:
    """the command of one module: `cmd()` for `subprocess`, then `gb()` (peak) after it ended"""

    def __init__(self, module, memmax, argv, tmpdir):
        self.module = module
        self.unit = "opt8-%d-%d" % (os.getpid(), next(_count))
        self.rssfile = os.path.join(tmpdir, self.unit + ".rss")
        self.est = estimate(module)
        pre = ["systemd-run", "--user", "--scope", "-q", "--unit=" + self.unit] + (["--slice=" + SLICE] if SLICE else [])
        self.argv = pre + ["-p", "MemoryMax=" + memmax, "/usr/bin/time", "-f", "%M %U %S", "-o", self.rssfile] + argv

    def anon(self):
        """present anonymous memory of the scope in GB (0 if it is not there, yet or any more)"""
        p = os.path.join(CG, SLICE, self.unit + ".scope", "memory.stat") if SLICE else \
            os.path.join(CG, "app.slice", self.unit + ".scope", "memory.stat")
        try:
            for l in open(p):
                if l.startswith("anon "):
                    return int(l.split()[1]) / 2 ** 30
        except OSError:
            pass
        return 0.0

    def measure(self):
        """(peak resident memory in GB, processor time user + system in s) of the ended process"""
        try:
            last = open(self.rssfile).read().strip().split("\n")[-1].split()
            os.remove(self.rssfile)
            return int(last[0]) / 2 ** 20, float(last[1]) + float(last[2])
        except (OSError, ValueError, IndexError):
            return float("nan"), float("nan")


def committed(running):
    """the memory (GB) that the running jobs (a list of `Job`) may need"""
    return sum(max(j.est, j.anon()) for j in running) if BUDGET else 0.0


def fits(module, used, nrunning):
    """may `module` start beside `nrunning` jobs that need `used` GB (from `committed`)?"""
    return not BUDGET or not nrunning or used + estimate(module) <= BUDGET
