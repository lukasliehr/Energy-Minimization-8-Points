#!/usr/bin/env python3
"""The contraction checks of the negative part (`ThomsonNegative/Certificate/Correction/q*/Contract*`) as ONE
`decide +kernel` per witness (2026-12-13).

Published: per cell `qXX` and witness `w` two modules `ContractWW_0`, `ContractWW_1` with one declaration per
center `k`: `(centerEquation Source.rWn residual (centersW k) R L Wd k).check = true`. All checks of a witness
evaluate the same 68 left polynomials `Source.rWn j` at the radix; the kernel caches them inside one declaration
only, so one declaration `allBelow K (fun k => …)` costs about 0.4 of the separate ones. The names and statements
of the single checks stay (`allBelow_at`, no evaluation), so `WitnessWW` is unchanged. Afterwards `ContractWW`
holds everything and the two part modules are deleted.

  negcontract.py [<tree>]        default ~/8Opt/pilot; idempotent (converted witnesses are skipped)
"""
import os, re, sys

T = os.path.expanduser(sys.argv[1] if len(sys.argv) > 1 else "~/8Opt/pilot")
D = os.path.join(T, "ThomsonNegative/Certificate/Correction")
TH = re.compile(r"^theorem contraction(\d+)_(\d+) : \(centerEquation (\S+) (\S+) \(centers(\d+) (\d+)\) (\d+) (\d+) (\d+) (\d+)\)\.check=true := by decide \+kernel$")
done = conv = 0
for cell in sorted(x for x in os.listdir(D) if re.match(r"^q\d+$", x)):
    cd = os.path.join(D, cell)
    for f in sorted(os.listdir(cd)):
        m = re.match(r"^Contract(\d+)\.lean$", f)
        if not m:
            continue
        ww = m.group(1)
        agg = open(os.path.join(cd, f)).read()
        parts = re.findall(r"^import ThomsonNegative\.Certificate\.Correction\.%s\.(Contract%s_\d+)$" % (cell, ww), agg, re.M)
        if not parts:
            done += 1
            continue
        heads, thms = [], []
        for p in parts:
            src = open(os.path.join(cd, p + ".lean")).read().split("\n")
            i = next(n for n, l in enumerate(src) if l.startswith("theorem "))
            heads.append("\n".join(src[:i]))
            body = [l for l in src[i:] if l.strip()]
            assert body[-1] == "end ThomsonNegative.Certificate.Correction.%s" % cell, (p, body[-1])
            for l in body[:-1]:
                t = TH.match(l)
                assert t, (p, l)
                thms.append(t.groups())
        assert all(h == heads[0] for h in heads), (cell, ww, "headers differ")
        w = thms[0][0]
        ks = [int(t[1]) for t in thms]
        assert ks == list(range(len(ks))), (cell, ww, ks)
        for t in thms:
            assert t[0] == w and t[4] == w and t[1] == t[5] == t[9] and t[2:4] == thms[0][2:4] and t[6:9] == thms[0][6:9], t
        L, R, a, b, c = thms[0][2], thms[0][3], thms[0][6], thms[0][7], thms[0][8]
        K = len(ks)
        p = "(fun k => (centerEquation %s %s (centers%s k) %s %s %s k).check)" % (L, R, w, a, b, c)
        head = heads[0].replace("set_option maxHeartbeats 20000000", "set_option maxHeartbeats 0")
        head = re.sub(r"(^import [^\n]+\n)(?!import)", r"\1import ThomsonNegative.Structure.Packed.AllBelowAt\n", head, count=1, flags=re.M)
        out = [head.rstrip("\n"), "",
               "/-- all %d contraction checks of witness %s in one declaration (`tools/pilot/negcontract.py`) -/" % (K, w),
               "theorem contraction%s_all : allBelow %d %s=true := by decide +kernel" % (w, K, p)]
        for k in ks:
            out.append("theorem contraction%s_%d : (centerEquation %s %s (centers%s %d) %s %s %s %d).check=true :=\n"
                       "  allBelow_at %d %s contraction%s_all %d (by decide)" % (w, k, L, R, w, k, a, b, c, k, K, p, w, k))
        out.append("end ThomsonNegative.Certificate.Correction.%s" % cell)
        open(os.path.join(cd, f), "w").write("\n".join(out) + "\n")
        for p_ in parts:
            os.remove(os.path.join(cd, p_ + ".lean"))
        conv += 1
print("converted %d witnesses, %d already converted" % (conv, done))
