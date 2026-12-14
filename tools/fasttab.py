#!/usr/bin/env python3
"""Tables of the tail proof with fast lookups (a change of the analytic part, for the time of the kernel).

The tables of the radical tower (`Fin a → Fin b → … → MeanRadical`) are nested vector literals `![![…]]` in the
published repository. The kernel needs about 0.03 ms for one step of a lookup in such a literal (`Matrix.vecCons`,
`Fin.cons`), 0.8 ms for an entry of a table with 16 x 16 x 16 entries, and the statements that are decided by the
kernel spend nearly all their time there (the arithmetic of the tower is 400 times cheaper). Here the body of
such a definition becomes `qTabN <name>Tab`, with the table `<name>Tab`: a nested list of the quadruples of
coordinates, read by `nthR` (helpers in `N_signed_mean/N_radical_arithmetic.lean` of the copy).
Names, types and values of the tables are the same; no statement changes.

  fasttab.py <file.lean> ...     rewrites the definitions in place (files of the copy in ROOT/pilot)
"""
import re, sys

# only the tables with at least `MIN` entries (environment, default 128): small tables are also unfolded by
# `simp` and `norm_num` in proofs of the tail, which expect the vector literals
MIN = int(__import__("os").environ.get("MIN", "128"))
DEF = re.compile(r"^((?:noncomputable )?def \w+ : )((?:Fin \d+ → )+)MeanRadical :=\s*$")


def convert(lit):
    n = 0

    def inner(m):
        nonlocal n
        parts = [p.strip() for p in m.group(1).split(",")]
        assert len(parts) == 4, m.group(0)[:80]
        n += 1
        return "(" + ", ".join(parts) + ")"
    out = re.sub(r"!\[([^\[\]]*)\]", inner, lit)
    out = out.replace("![", "[")
    assert "!" not in out
    return out, n


def main():
    for f in sys.argv[1:]:
        lines = open(f, encoding="utf-8").read().split("\n")
        k = 0; done = 0
        while k < len(lines) - 1:
            m = DEF.match(lines[k])
            if m and lines[k + 1].lstrip().startswith("!["):
                levels = m.group(2).count("Fin")
                size = 1
                for v in re.findall(r"Fin (\d+)", m.group(2)):
                    size *= int(v)
                if size < MIN:
                    k += 1
                    continue
                lit, n = convert(lines[k + 1].strip())
                ty = "List (" * (levels - 1) + "List Q4" + ")" * (levels - 1)
                name = re.search(r"def (\w+) :", m.group(1)).group(1)
                lines[k] = ("/-- the coordinates of the entries of `%s` -/\ndef %sTab : %s :=\n  %s\n" % (name, name, ty, lit) +
                            m.group(1) + m.group(2) + "MeanRadical :=")
                lines[k + 1] = "  qTab%d %sTab" % (levels, name)
                done += 1
            k += 1
        if done:
            open(f, "w", encoding="utf-8").write("\n".join(lines))
        print("%s: %d tables" % (f, done))


if __name__ == "__main__":
    main()
