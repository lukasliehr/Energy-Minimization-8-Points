"""Settings of the `lean` processes of the build (2026-12-13); used by `rebuild.py`, `mk.py`.

Three settings that change nothing in the sources and nothing in what is checked:

* `-j1`: one thread per process. The build is parallel over the modules; the parallel elaboration inside one
  process costs CPU time (12 to 37 % more on the proof modules measured).
* `-Dlinter.all=false`: no linters (they only warn).
* `GLIBC_TUNABLES`: the big numbers of the kernel checks are allocated by GMP through `malloc`. By default every
  block above 128 kB is its own `mmap`, so every new number is paid with page faults of 4 kB (1.4 million faults
  in a leaf of 3 s). With the tunables the blocks up to 32 MB come from the heap, the heap grows in steps of
  256 MB, is never given back, and is advised for huge pages (the server has them on `madvise` only).

`LEANFLAGS` replaces the flags, `MALLOCTUNE=0` switches the tunables off (for comparisons).
"""
import os

FLAGS = os.environ.get("LEANFLAGS", "-j1 -Dlinter.all=false").split()
TUNE = ("glibc.malloc.hugetlb=1:glibc.malloc.mmap_threshold=33554432:"
        "glibc.malloc.top_pad=268435456:glibc.malloc.trim_threshold=4294967296")


def tune(env):
    """the environment of a `lean` process with the tunables of `malloc` (unless the caller has set them)"""
    if os.environ.get("MALLOCTUNE", "1") != "0":
        env.setdefault("GLIBC_TUNABLES", TUNE)
    return env
