#!/usr/bin/env python3
"""The 30 cells of the theorem for all `s >= 0` and a driver for the generators of one cell.

The table mirrors the Lean sources of the published proof: index and bounds (`Blueprint/Cover.lean`), centre and
halfwidth (`RootControlsAll_<cell>.lean`), degree, order of the Taylor models, profile and balance
(`ThomsonCompact/Target/Bench/<module>.lean`).

Usage: cells.py list
       cells.py run <cell> <stage> [<stage> ...]     stages: centres select family fit dirs wit emit lean leaves kernel perr
                                                     (`<cell>@<i>/<n>`: the part `i` of `n` equal parts in `x`)
       cells.py env <cell>                           print the environment of the cell
Environment: ROOT (default ~/8Opt), PROCS, NODES, DEGL, DEGC, W, S1, S2, ... are passed on.
"""
import os, pickle, subprocess, sys
from fractions import Fraction as F

# (index, name, Lean module, degree, centre, halfwidth, order N, profile (-1, D, B, C, A), balance cR)
CELLS = [
    (0, "base_A_01", "baseA01", 12, "1/5", "1/5", 12, "5,2,2,2,2", 0),
    (1, "base_A_05", "baseA05", 12, "1", "3/5", 17, "5,2,2,2,2", 0),
    (2, "base_A_08", "baseA08", 12, "8/5", "3/10", 14, "5,2,2,2,2", 0),
    (3, "base_B_00", "baseB00", 12, "11/5", "3/10", 14, "5,2,2,2,2", 0),
    (4, "base_B_02", "baseB02", 12, "13/5", "1/5", 13, "5,2,2,2,2", 0),
    (5, "base_B_04", "baseB04", 12, "33/10", "1/2", 21, "5,2,2,2,2", 0),
    (6, "base_B_09", "baseB09", 12, "4", "1/5", 16, "5,2,2,2,2", 0),
    (7, "base_B_11", "baseB11", 12, "22/5", "1/2", 22, "5,2,2,2,2", 0),
    (8, "base_B_15", "baseB15", 12, "26/5", "3/10", 17, "5,2,2,2,2", 0),
    (9, "base_B_18", "baseB18", 12, "29/5", "3/10", 16, "5,2,2,2,2", 0),
    (10, "base_B_21", "baseB21", 12, "32/5", "3/10", 16, "5,2,2,2,2", 0),
    (11, "base_B_24", "baseB24", 12, "7", "3/10", 15, "5,2,2,2,2", 0),
    (12, "base_B_26", "baseB26", 12, "38/5", "2/5", 16, "5,2,2,2,2", 0),
    (13, "base_B_30", "baseB30", 12, "169/20", "9/20", 17, "5,2,2,2,2", 0),
    (14, "base_B_35", "baseB35", 12, "46/5", "7/20", 15, "5,2,2,2,2", 0),
    (15, "base_B_38", "baseB38", 12, "49/5", "3/10", 14, "5,2,2,2,2", 0),
    (16, "base_B_41", "baseB41", 12, "211/20", "9/20", 16, "5,2,2,2,2", 0),
    (17, "base_C_00", "baseC00", 12, "207/16", "33/16", 27, "5,2,2,2,2", 0),
    (18, "base_C_07", "baseC07", 12, "31/2", "1/2", 15, "1,4,4,2,2", 0),
    (19, "finite_d14_c18", "finited14c18", 14, "75/4", "11/4", 28, "1,6,4,2,2", 0),
    (20, "finite_d14_c23", "finited14c23", 14, "49/2", "3", 28, "1,6,4,2,2", 0),
    (21, "finite_d14_c29", "finited14c29", 14, "61/2", "3", 32, "1,6,4,2,2", 0),
    (22, "finite_d14_c35", "finited14c35", 14, "73/2", "3", 27, "1,6,4,2,2", 0),
    (23, "finite_d14_c41", "finited14c41", 14, "41", "3/2", 17, "1,6,4,2,2", 0),
    (24, "finite_d14_c44", "finited14c44", 14, "91/2", "15/4", 29, "1,6,4,2,2", 0),
    (25, "finite_d14_c50", "finited14c50", 14, "50", "3/2", 17, "1,6,4,2,2", 0),
    (26, "finite_d16_c56", "finited16c56", 16, "56", "6", 25, "1,2,10,2,2", 56),
    (27, "finite_d16_c68", "finited16c68", 16, "72", "10", 30, "1,2,10,2,2", 72),
    (28, "extension_d16_c84_h2", "extensiond16c84h2", 16, "84", "3", 18, "1,2,10,2,2", 84),
    (29, "extension_d18_c92_h2", "extensiond18c92h2", 18, "92", "5", 22, "1,2,12,2,2", 92),
]
BY_NAME = {c[1]: c for c in CELLS}
# the cover of `Blueprint/Cover.lean`: `lower i = centre - halfwidth`, `upper i = centre + halfwidth`
LOWER = ["0", "2/5", "13/10", "19/10", "12/5", "14/5", "19/5", "39/10", "49/10", "11/2", "61/10", "67/10", "36/5", "8", "177/20",
         "19/2", "101/10", "87/8", "15", "16", "43/2", "55/2", "67/2", "79/2", "167/4", "97/2", "50", "62", "81", "87"]
UPPER = ["2/5", "8/5", "19/10", "5/2", "14/5", "19/5", "21/5", "49/10", "11/2", "61/10", "67/10", "73/10", "8", "89/10", "191/20",
         "101/10", "11", "15", "16", "43/2", "55/2", "67/2", "79/2", "85/2", "197/4", "103/2", "62", "82", "87", "97"]
for (i, name, mod, D, c, h, N, prof, cR) in CELLS:
    assert F(c) - F(h) == F(LOWER[i]) and F(c) + F(h) == F(UPPER[i]), name
    assert sum(int(v) for v in prof.split(",")) == D + 1, name


def dec(q):
    """An exact decimal string of a fraction with a denominator `2^a 5^b`."""
    q = F(q)
    s = "%.12f" % float(q)
    assert F(s) == q, q
    return s.rstrip("0").rstrip(".") if "." in s else s


def environment(name):
    """`name` is a cell or a sub-cell `<cell>@<i>/<n>`: the part `i` of `n` equal parts of the cell in `x`."""
    sub = None
    if "@" in name:
        name, part = name.split("@")
        sub = tuple(int(v) for v in part.split("/"))
    i, name, mod, D, c, h, N, prof, cR = BY_NAME[name]
    root = os.environ.get("ROOT", os.path.expanduser("~/8Opt"))
    env = dict(os.environ)
    # `WORKTAG`: a suffix of the working directory, for variants of the generation of one part side by side
    wtag = os.environ.get("WORKTAG", "")
    env.update({"DEG": str(D), "PROFILE": prof, "CR": str(cR), "ORDER": str(N), "CELL": name, "CELLMOD": mod, "CELLIDX": str(i),
                "WORK": os.path.join(root, "cells", name, "work" + wtag), "TABDIR": os.path.join(root, "cells", "tab"),
                "PKG8": os.path.join(root, "baseline/LeanCode/CertificatesLean/package"),
                "LEANSRC": os.path.join(root, "baseline/LeanCode/AllS")})
    if sub is not None:
        k_, n_ = sub
        lam = F(1, n_); x0 = F(2 * k_ + 1 - n_, n_)
        env.update({"SUBX0": str(x0), "SUBLAM": str(lam), "WORK": os.path.join(root, "cells", name, "sub%d_%d" % (k_, n_), "work" + wtag),
                    "CELLSUB": "%d/%d" % sub})
        c = str(F(c) + F(h) * x0); h = str(F(h) * lam)
    for k, v in (("GRIDDEN", "8"), ("NODES", "28"), ("PROCS", "28"), ("OMP_NUM_THREADS", "4"), ("START", "pubc"), ("W", "256"), ("S1", "88"), ("S2", "110")):
        env.setdefault(k, v)
    return env, dec(c), dec(h)


def tag_of(name):
    """The Lean name of a cell or of a part of a cell: `<cell>_p<i>of<n>`."""
    if "@" in name:
        cell, part = name.split("@")
        k_, n_ = (int(v) for v in part.split("/"))
    else:
        cell, k_, n_ = name, 0, 1
    return cell, "%s_p%dof%d" % (cell, k_, n_), k_, n_


def lean_names(name):
    cell, tag, k_, n_ = tag_of(name)
    i, _, mod, D, c, h, N, prof, cR = BY_NAME[cell]
    t = n_.bit_length() - 1
    assert n_ == 1 << t, "the number of parts is a power of two"
    p = 2 * k_ + 1 - n_
    sc = "(%s, %d)" % ("true" if p < 0 else "false", abs(p))
    root = os.environ.get("ROOT", os.path.expanduser("~/8Opt"))
    proj = os.path.join(root, "pilot")
    tc = "targetCoeffs" if cR else "targetCoeffsU"
    ns = "Inputs." + mod
    target = "((%s %s.C %s.P %s.M %s.sT %s.A).drop 1)" % (tc, ns, ns, ns, ns, ns)
    desc = ("the part %d of %d of the cell `%s`" % (k_, n_, cell)) if n_ > 1 else "the cell `%s`" % cell
    return {"cell": cell, "tag": tag, "mod": mod, "t": t, "sc": sc, "proj": proj, "target": target, "desc": desc,
            "cdir": os.path.join(proj, "Direct8", "Cells", tag), "idir": os.path.join(proj, "Direct8", "Cells", "Inputs")}


def write_lean(name, env):
    """The Lean modules of a cell or of a part before the evaluation: the computable copy of the inputs and the
    debug evaluation (which prints the bounds of the rows)."""
    L = lean_names(name)
    os.makedirs(L["cdir"], exist_ok=True); os.makedirs(L["idir"], exist_ok=True)
    src = open(os.path.join(env["LEANSRC"], "ThomsonCompact/Target/Bench/%s.lean" % L["mod"])).read()
    inp = "\n".join(l for l in src.split("\n") if not l.startswith("theorem "))
    inp = inp.replace("noncomputable ", "").replace("ThomsonCompact.Target.Bench.%s" % L["mod"], "Direct8.Inputs.%s" % L["mod"])
    open(os.path.join(L["idir"], L["mod"] + ".lean"), "w").write(inp)
    open(os.path.join(L["cdir"], "Debug.lean"), "w").write(
        "import Direct8.Cells.%(tag)s.Data\nimport Direct8.V2.Dbg\nimport Direct8.Cells.Inputs.%(mod)s\n\n"
        "open Direct8 Direct8.V2 ThomsonCompact.Target in\n#eval dbgCell \"%(tag)s\" Inputs.%(mod)s.C Cells.%(tag)s.c2 %(t)d %(sc)s\n"
        "  %(target)s Inputs.%(mod)s.A Cells.%(tag)s.cert0\n" % L)
    return L["cdir"], L["tag"]


def pow2up(x):
    return 1 << max(0, (x - 1).bit_length())


def write_leaves(name, bounds, mem, budget):
    """The Lean modules of a cell or of a part after the evaluation: the certificate with its bounds, the rows of the
    points (computed at elaboration) and the parts of the check. `bounds`, `mem`: the lines `BOUNDS`, `MEMORY` of the
    debug evaluation; `budget`: bytes of intermediate numbers of one declaration."""
    L = lean_names(name)
    b = dict(zip(bounds[0::2], bounds[1::2]))
    assert b["ok"] == "true", "flags of the stages"
    rb, eM, eR, Q, E, one, nd, emax = (int(b[k]) for k in ("rb", "eM", "eR", "Q", "E", "one", "nd", "emax"))
    rbB = pow2up(rb); eB = pow2up(max(eM, eR)); qB = Q + Q // 4 + 1; eT = E + E // 4 + 1
    lhs = qB + nd * 2 ** emax * eT
    print("bounds: Q = %.6f, 2 n E = %.6f; with the bounds of the certificate lhs/rhs = %.6f" %
          (Q / one, nd * 2 ** emax * E / one, lhs / one))
    if lhs >= one:
        print("=== %s: the final inequality fails" % name)
        return 1
    estB, estC = int(mem[0]), int(mem[1])
    cb = max(1, min(nd, budget // max(estB, 1))); cc = max(1, min(nd, budget // max(estC, 1)))
    chB = [(lo, min(cb, nd - lo)) for lo in range(0, nd, cb)]; chC = [(lo, min(cc, nd - lo)) for lo in range(0, nd, cc)]
    L.update({"rbB": rbB, "eB": eB, "qB": qB, "eT": eT, "nd": nd})
    cd = L["cdir"]
    open(os.path.join(cd, "Cert.lean"), "w").write(
        "import Direct8.Cells.%(tag)s.Data\n\nnamespace Direct8.Cells.%(tag)s\n\n/-- the certificate of %(desc)s -/\n"
        "def cert : Direct8.V2.Cert2 :=\n  { cert0 with rbB := %(rbB)d, eB := %(eB)d, qB := %(qB)d, eT := %(eT)d }\n\nend Direct8.Cells.%(tag)s\n" % L)
    rows = "import Direct8.Cells.%(tag)s.Cert\nimport Direct8.V2.RowsLit\nimport Direct8.Cells.Inputs.%(mod)s\n\n" \
           "/-! The rows of the points of %(desc)s, computed at elaboration; the kernel compares them with the rows that it\n" \
           "computes (`LeafB*.lean`). -/\n\nset_option maxRecDepth 100000\nnamespace Direct8.Cells.%(tag)s\nopen Direct8 Direct8.V2 ThomsonCompact.Target\n\n" % L
    if len(chB) > 1:
        # one evaluation for all points (every call of `rowsEval` computes the prepared data of the cell again)
        rows += "/-- the rows of all points -/\nnoncomputable def rowsAll : List Nat :=\n  rows%% (rowsEval Inputs.%s.C c2 %d %s %s Inputs.%s.A cert 0 %d)\n\n" % (
            L["mod"], L["t"], L["sc"], L["target"], L["mod"], nd)
        for k, (lo, cnt) in enumerate(chB):
            rows += "noncomputable def rows%d : List Nat := (rowsAll.drop %d).take %d\n\n" % (k, lo, cnt)
    else:
        for k, (lo, cnt) in enumerate(chB):
            rows += "noncomputable def rows%d : List Nat :=\n  rows%% (rowsEval Inputs.%s.C c2 %d %s %s Inputs.%s.A cert %d %d)\n\n" % (
                k, L["mod"], L["t"], L["sc"], L["target"], L["mod"], lo, cnt)
    rows += "noncomputable def rows : List Nat := %s\n\nend Direct8.Cells.%s\n" % (" ++ ".join("rows%d" % k for k in range(len(chB))), L["tag"])
    open(os.path.join(cd, "Rows.lean"), "w").write(rows)
    head = "import Direct8.Cells.%(tag)s.Rows\n\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n" \
           "open Direct8 Direct8.V2 ThomsonCompact.Target in\n" % L
    names = []
    # Several parts of the rows: the prepared data of the cell (stage A, tables) is a literal that one part of the
    # check compares with the data that the kernel computes, and the parts of the rows start from the literal.
    # Otherwise every part of the rows would compute the prepared data again (most of its time).
    shared = len(chB) > 1 and os.environ.get("PREPLIT", "1") != "0"
    for f in ("Prep.lean", "LeafP.lean"):
        if os.path.exists(os.path.join(cd, f)):
            os.remove(os.path.join(cd, f))
    if shared:
        open(os.path.join(cd, "Prep.lean"), "w").write(
            "import Direct8.Cells.%(tag)s.Cert\nimport Direct8.V2.PrepLit\nimport Direct8.Cells.Inputs.%(mod)s\n\n"
            "/-! The prepared data of %(desc)s (stage A, the tables of the moment blocks), computed at elaboration; the\n"
            "kernel compares it with the data that it computes (`LeafP.lean`). -/\n\nset_option maxRecDepth 1000000\n"
            "namespace Direct8.Cells.%(tag)s\nopen Direct8 Direct8.V2 ThomsonCompact.Target\n\nnoncomputable def prepLit : Prep :=\n"
            "  prep%% (prepCell Inputs.%(mod)s.C c2 %(t)d %(sc)s %(target)s Inputs.%(mod)s.A cert)\n\nend Direct8.Cells.%(tag)s\n" % L)
        open(os.path.join(cd, "LeafP.lean"), "w").write(
            "import Direct8.Cells.%(tag)s.Prep\n\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n"
            "open Direct8 Direct8.V2 ThomsonCompact.Target in\n"
            "/-- The prepared data of %(desc)s, by kernel evaluation. -/\ntheorem Direct8.Cells.%(tag)s.leafP :\n"
            "    prepCell Inputs.%(mod)s.C Cells.%(tag)s.c2 %(t)d %(sc)s\n      %(target)s Inputs.%(mod)s.A Cells.%(tag)s.cert =\n"
            "      Cells.%(tag)s.prepLit := by\n  decide +kernel\n" % L)
        names.append("LeafP")
    for k, (lo, cnt) in enumerate(chB):
        if shared:
            open(os.path.join(cd, "LeafB%d.lean" % k), "w").write(
                "import Direct8.Cells.%s.Prep\n" % L["tag"] + head +
                "/-- The rows of the points %d, …, %d of %s, by kernel evaluation from the prepared data. -/\n"
                "theorem Direct8.Cells.%s.leafB%d :\n    checkBP Cells.%s.prepLit Cells.%s.cert %d %d Cells.%s.rows%d = true := by\n  decide +kernel\n"
                % (lo, lo + cnt - 1, L["desc"], L["tag"], k, L["tag"], L["tag"], lo, cnt, L["tag"], k))
        else:
            open(os.path.join(cd, "LeafB%d.lean" % k), "w").write(head +
                "/-- The rows of the points %d, …, %d of %s, by kernel evaluation. -/\ntheorem Direct8.Cells.%s.leafB%d :\n"
                "    checkB Inputs.%s.C Cells.%s.c2 %d %s\n      %s Inputs.%s.A Cells.%s.cert %d %d Cells.%s.rows%d = true := by\n  decide +kernel\n"
                % (lo, lo + cnt - 1, L["desc"], L["tag"], k, L["mod"], L["tag"], L["t"], L["sc"], L["target"], L["mod"], L["tag"], lo, cnt, L["tag"], k))
        names.append("LeafB%d" % k)
    for k, (lo, cnt) in enumerate(chC):
        open(os.path.join(cd, "LeafC%d.lean" % k), "w").write(head +
            "/-- The rows %d, …, %d of the test of %s, by kernel evaluation. -/\ntheorem Direct8.Cells.%s.leafC%d :\n"
            "    checkC Cells.%s.c2 Cells.%s.cert Cells.%s.rows %d %d = true := by\n  decide +kernel\n"
            % (lo, lo + cnt - 1, L["desc"], L["tag"], k, L["tag"], L["tag"], L["tag"], lo, cnt))
        names.append("LeafC%d" % k)
    open(os.path.join(cd, "LeafF.lean"), "w").write(head +
        "/-- The conditions of the check of %s that do not depend on the rows. -/\ntheorem Direct8.Cells.%s.leafF :\n"
        "    checkF Cells.%s.c2 Cells.%s.cert Cells.%s.rows.length = true := by\n  decide +kernel\n" % (L["desc"], L["tag"], L["tag"], L["tag"], L["tag"]))
    names.append("LeafF")
    open(os.path.join(cd, "PARTS"), "w").write(" ".join(names) + "\n")
    print("parts: %d of the rows (%d points each), %d of the test (%d rows each)" % (len(chB), cb, len(chC), cc))
    return 0


def lean_stage(name, env, budget):
    """Compile the data, evaluate (bounds of the rows), write the certificate and the parts of the check."""
    L = lean_names(name)
    def lean(f):
        r = subprocess.run(["./lean.sh", os.path.join("Direct8", "Cells", f)], cwd=L["proj"], capture_output=True, text=True)
        return r.returncode, r.stdout + r.stderr
    for f in (os.path.join("Inputs", L["mod"] + ".lean"), os.path.join(L["tag"], "Data.lean")):
        rc, out = lean(f)
        print(out.strip().split("\n")[-1][:300], flush=True)
        if rc:
            print(out[:3000]); return rc
    rc, out = lean(os.path.join(L["tag"], "Debug.lean"))
    open(os.path.join(L["cdir"], "debug.log"), "w").write(out)
    return leaves_from(name, out, budget, rc)


def leaves_from(name, out, budget, rc=0):
    """The certificate with its bounds and the parts of the check from the output of the debug evaluation."""
    keep = [l for l in out.split("\n") if l.startswith(("cell ", "points", "test", "digits", "times", "sizes", "BOUNDS ok", "MEMORY")) or "error" in l]
    print("\n".join(l[:400] for l in keep), flush=True)
    bl = [l for l in out.split("\n") if l.startswith("BOUNDS ")]
    ml = [l for l in out.split("\n") if l.startswith("MEMORY ")]
    if rc or not bl:
        return rc or 1
    mem = ml[0].split()
    return write_leaves(name, bl[0].split()[1:], (mem[mem.index("point") + 1], mem[mem.index("test") + 1]), budget)


def leaves_stage(name, env):
    """Write the parts of the check again from the stored output of the debug evaluation (stage `lean`)."""
    L = lean_names(name)
    return leaves_from(name, open(os.path.join(L["cdir"], "debug.log")).read(), int(float(env.get("MEMGB", "6")) * 1e9))


def perr_stage(name, env):
    """The bounds of the errors of the rows of all candidate points (indices `i0 <= i1 <= i2 <= 8 + GRIDHI`), with
    the data of the certificate of `name` (compiled by the stage `lean`) -> WORK/perr.pkl. The test multiplies
    these bounds with the witness, so the selection of the points can avoid points with large bounds (`PERR`)."""
    L = lean_names(name)
    hi = 8 + int(env.get("GRIDHI", "8"))
    open(os.path.join(L["cdir"], "DebugErr.lean"), "w").write(
        "import Direct8.Cells.%(tag)s.Data\nimport Direct8.V2.Dbg\nimport Direct8.Cells.Inputs.%(mod)s\n\n"
        "open Direct8 Direct8.V2 ThomsonCompact.Target in\n#eval dbgErrs Inputs.%(mod)s.C Cells.%(tag)s.c2 %(t)d %(sc)s\n"
        "  %(target)s Inputs.%(mod)s.A Cells.%(tag)s.cert0 %(hi)d\n" % dict(L, hi=hi))
    r = subprocess.run(["./lean.sh", os.path.join("Direct8", "Cells", L["tag"], "DebugErr.lean")], cwd=L["proj"], capture_output=True, text=True)
    out = r.stdout + r.stderr
    rows = [l.split() for l in out.split("\n") if l.startswith("PERR ")]
    if r.returncode or len(rows) < 2:
        print(out[:3000]); return r.returncode or 1
    o = rows[0]
    tab = {(int(a), int(b), int(c)): (int(eM), int(eR)) for _, a, b, c, eM, eR in rows[1:]}
    fr = int(o[6])
    pickle.dump({"origin": (int(o[2]), int(o[3])), "fr": fr, "tab": tab}, open(os.path.join(env["WORK"], "perr.pkl"), "wb"))
    import math
    lg = sorted(math.log2(v[0] + int(o[2])) - fr for v in tab.values())
    print("errors of the rows of %d points (sum over the directions, with the origin): 2^%.1f (smallest), 2^%.1f (median), "
          "2^%.1f (90%%), 2^%.1f (largest); %s" % (len(tab), lg[0], lg[len(lg) // 2], lg[len(lg) * 9 // 10], lg[-1], out.strip().split("\n")[-1][:120]))
    return 0


def kernel_stage(name):
    """Compile the certificate, the rows and the parts of the check (kernel evaluation), one after another."""
    L = lean_names(name)
    parts = open(os.path.join(L["cdir"], "PARTS")).read().split()
    tot = 0.0; peak = 0
    for f in ["Cert", "Rows"] + (["Prep"] if "LeafP" in parts else []) + parts:
        r = subprocess.run(["./lean.sh", os.path.join("Direct8", "Cells", L["tag"], f + ".lean")], cwd=L["proj"], capture_output=True, text=True)
        out = (r.stdout + r.stderr).strip()
        last = out.split("\n")[-1]
        print(last[:300], flush=True)
        if r.returncode:
            print(out[:3000]); print("=== %s: %s failed" % (name, f)); return 1
        import re
        m = re.search(r"([0-9.]+) s wall, ([0-9.]+) s user, ([0-9]+) kB", last)
        if m and f.startswith("Leaf"):
            tot += float(m.group(2)); peak = max(peak, int(m.group(3)))
    print("=== %s: KERNEL OK, %d parts, %.1f s user, peak %.1f GB" % (name, len(parts), tot, peak / 1e6), flush=True)
    return 0


def run(name, stages):
    env, c, h = environment(name)
    here = os.path.dirname(os.path.abspath(__file__))
    os.makedirs(env["WORK"], exist_ok=True); os.makedirs(env["TABDIR"], exist_ok=True)
    degL = env.get("DEGL", "10"); degC = env.get("DEGC", "4")
    cdir, tag = write_lean(name, env) if "emit" in stages else (None, None)
    cmds = {"select": ["pipe2.py", c, h, "4"], "family": ["gen6.py", "family", c, h], "fit": ["gen6.py", "fit", degL, "3"],
            "centres": ["gen6.py", "centres", c, h],
            "dirs": ["gen7.py", "dirs"], "wit": ["gen7.py", "fit", degC]}
    if cdir:
        cmds["emit"] = ["emit8.py", os.path.join(cdir, "Data.lean")]
    extra = {"fit": {"BITSL": env.get("BITSL", "62")}, "dirs": {"FORCE": env.get("FORCE", "diag")},
             "family": {"OMP_NUM_THREADS": "1", "OPENBLAS_NUM_THREADS": "1", "MKL_NUM_THREADS": "1"},
             "centres": {"OMP_NUM_THREADS": "1", "OPENBLAS_NUM_THREADS": "1", "MKL_NUM_THREADS": "1"},
             "emit": {"NS": "Direct8.Cells.%s" % tag, "DEGC": degC, "COMPUTABLE": "1"}}
    import time
    for st in stages:
        print("=== %s: %s  [%s]" % (name, st, time.strftime("%H:%M:%S")), flush=True)
        if st == "lean":
            rc = lean_stage(name, env, int(float(env.get("MEMGB", "6")) * 1e9))
        elif st == "kernel":
            rc = kernel_stage(name)
        elif st == "perr":
            rc = perr_stage(name, env)
        elif st == "leaves":
            rc = leaves_stage(name, env)
        else:
            e = dict(env); e.update(extra.get(st, {}))
            rc = subprocess.run([sys.executable, os.path.join(here, cmds[st][0])] + cmds[st][1:], env=e).returncode
        if rc:
            print("=== %s: stage %s failed (%d)" % (name, st, rc), flush=True)
            return rc
    return 0


if __name__ == "__main__":
    if sys.argv[1] == "list":
        for cc in CELLS:
            print("%2d %-22s D=%d  s = %s + %s x  N=%d  profile [%s]%s" % (cc[0], cc[1], cc[3], cc[4], cc[5], cc[6], cc[7],
                  "  balance %d" % cc[8] if cc[8] else ""))
    elif sys.argv[1] == "env":
        env, c, h = environment(sys.argv[2])
        print(" ".join("%s=%s" % (k, env.get(k, "")) for k in ("DEG", "PROFILE", "CR", "ORDER", "WORK", "TABDIR", "SUBX0", "SUBLAM")), c, h)
    else:
        sys.exit(run(sys.argv[2], sys.argv[3:]))
