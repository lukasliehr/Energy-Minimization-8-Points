#!/usr/bin/env python3
"""Put the files of a part that `tune.py` has emitted again into the proof tree (2026-12-13).

  install_tuned.py <experiment root> <cell[@k/n]>  [<experiment root> <cell[@k/n]> …]
  install_tuned.py -f <file with lines "CHOSEN <cell[@k/n]> <variant> <experiment root>">
  install_tuned.py --spec <cell> [k/n …]      `Spec/<cell>.lean` for these parts (default: the whole cell)

For every part: the generated files of `<experiment root>/pilot/Direct8/Cells/<tag>/` (data, certificate with
its bounds, rows, prepared data, the parts of the check, `PARTS`, `debug.log`) replace those of
`~/8Opt/pilot/Direct8/Cells/<tag>/`, and `Part.lean` is written again for the new parts of the check
(`spec.part`, not compiled here: `mk.py Direct8.Main` compiles everything, the kernel checks included).
The old files of the part go to `~/8Opt/backup/cells-before-tuning/<tag>/` (first call only).
"""
import os, re, shutil, sys

HOME = os.path.expanduser("~")
MAIN = os.path.join(HOME, "8Opt/pilot/Direct8/Cells")
BACK = os.path.join(HOME, "8Opt/backup/cells-before-tuning")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cells, spec

GEN = re.compile(r"^(Data|Cert|Rows|Prep|LeafP|LeafF|LeafB\d+|LeafC\d+)\.lean$|^PARTS$|^debug\.log$")


def install(root, name):
    cell, tag, k_, n_ = cells.tag_of(name)
    src = os.path.join(root, "pilot/Direct8/Cells", tag)
    dst = os.path.join(MAIN, tag)
    parts = open(os.path.join(src, "PARTS")).read().split()
    need = ["Data.lean", "Cert.lean", "Rows.lean", "PARTS", "debug.log"] + [p + ".lean" for p in parts]
    if "LeafP" in parts:
        need.append("Prep.lean")
    for f in need:
        assert os.path.exists(os.path.join(src, f)), (name, f)
    log = open(os.path.join(src, "debug.log")).read()
    m = re.search(r"final lhs/rhs = ([0-9.e+-]+)", log)
    assert m and float(m.group(1)) < 1 and "BOUNDS ok true" in log, (name, m and m.group(1))
    # the digits of the test rows with the bounds of the certificate (up to one bit more than printed)
    dg = re.search(r"digits of the test rows: log (\d+) < (\d+)", log)
    assert dg and int(dg.group(1)) + 2 <= int(dg.group(2)), (name, "digits", dg and dg.groups())
    os.makedirs(dst, exist_ok=True)
    bk = os.path.join(BACK, tag)
    if not os.path.exists(bk) and os.listdir(dst):
        os.makedirs(bk)
        for f in os.listdir(dst):
            if GEN.match(f) or f == "Part.lean":
                shutil.copy2(os.path.join(dst, f), os.path.join(bk, f))
    for f in os.listdir(dst):
        if GEN.match(f):
            os.remove(os.path.join(dst, f))
    for f in need:
        # a new modification time, so that `mk.py` compiles the file again
        shutil.copyfile(os.path.join(src, f), os.path.join(dst, f))
    # `Part.lean` for the new parts of the check; the compilation is left to `mk.py`
    spec.lean = lambda proj, f, mem="20G", timeout="3600": (0, "written")
    rc = spec.part(name)
    c2 = re.search(r"def c2 : Ctx := mkCtx (\d+) (\d+) (\d+) (\d+)", open(os.path.join(dst, "Data.lean")).read())
    print("installed %-28s c2 = mkCtx %s, %d parts of the check, lhs/rhs = %s" % (name, " ".join(c2.groups()), len(parts), m.group(1)), flush=True)
    return rc


def main():
    a = sys.argv[1:]
    jobs = []
    if a and a[0] == "--spec":
        # `Spec/<cell>.lean` again for another list of parts (a cell that is now one part): not compiled here
        spec.lean = lambda proj, f, mem="20G", timeout="3600": (0, "written\n'x' depends on axioms: [propext]")
        return spec.cell(a[1], a[2:] or ["0/1"])
    if a and a[0] == "-f":
        for l in open(a[1]):
            f = l.rstrip("\n").split("\t")
            if f[0] == "CHOSEN":
                jobs.append((f[3], f[1]))
    else:
        jobs = list(zip(a[0::2], a[1::2]))
    bad = [n for r, n in jobs if install(os.path.expanduser(r), n)]
    print("##### installed %d parts%s" % (len(jobs) - len(bad), (", failed: " + " ".join(bad)) if bad else ""))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
