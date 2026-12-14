#!/usr/bin/env python3
"""The direct check of the height model of a cell and the enclosures of its target coefficients.

  rootgen.py try <cell> ...     evaluate the check with the compiled code (parameters, the constants `κ`)
  rootgen.py gen <cell> ...     Direct8/Cells/Target/<module>.lean (needs `try` before), compiled
  rootgen.py all                both for all cells

The height model `A = ofPQ C aP aQ e` and the exponent `sT` are the data of `ThomsonCompact.Target.Bench.<module>`
of the existing proof; the check (`Direct8/Root/Check.lean`, soundness `Direct8/Root/Sound.lean`) proves
`Encl C A (aS ∘ exponent)` by the signs of the stationarity equation at `p ∓ e`, in a context of the order
`N + KX`. The module has the interface of `ThomsonCompact.Target.Cells.<module>` of the existing proof
(`good`, `hA`, `hm`, `target_encl`) and the exponent of the cell (`exponent`, `domain`).
Environment: ROOT, KX (default 6), NX (60), JX (7).
"""
import json, os, re, subprocess, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cells

ROOT = os.environ.get("ROOT", os.path.expanduser("~/8Opt"))
PROJ = os.path.join(ROOT, "pilot")
KX = int(os.environ.get("KX", "6")); NX = int(os.environ.get("NX", "60")); JX = int(os.environ.get("JX", "7"))
W = 530; S = 256


def lit(q):
    q = F(q)
    return str(q.numerator) if q.denominator == 1 else "%d / %d" % (q.numerator, q.denominator)


def data(mod):
    src = open(os.path.join(PROJ, "Direct8", "Cells", "Inputs", mod + ".lean")).read()
    d = {k: int(re.search(r"def %s : Nat := (0x[0-9a-f]+)" % k, src).group(1), 16) for k in ("aP", "aQ", "sP", "sQ")}
    d["N"] = int(re.search(r"def C : Ctx := mkCtx (\d+) 256 264 530", src).group(1))
    d["eA"] = int(re.search(r"def A : TM := ofPQ C aP aQ (\d+)", src).group(1))
    d["es"] = int(re.search(r"def sT : TM := ofPQ C sP sQ (\d+)", src).group(1))
    return d


def lean(f):
    r = subprocess.run(["./lean.sh", f], cwd=PROJ, capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr).strip()


def try_cell(name):
    i, _, mod, D, c, h, N, prof, cR = cells.BY_NAME[name]
    d = data(mod)
    assert d["N"] == N
    os.makedirs(os.path.join(PROJ, "Direct8", "Cells", "Target"), exist_ok=True)
    f = os.path.join("Direct8", "Cells", "Target", mod + "Try.lean")
    open(os.path.join(PROJ, f), "w").write(
        "import Direct8.Root.Dbg\nimport Direct8.Cells.Inputs.%s\n\nopen Direct8.Inputs.%s in\n"
        "#eval Direct8.Root.tryRoot %d %d %d %d P aP aQ %d sP sQ %d\n" % (mod, mod, N, KX, NX, JX, d["eA"], d["es"]))
    rc, out = lean(f)
    m = re.search(r"KAPPA (\d+) (\d+) (\d+)", out)
    ok = "check true" in out
    info = [l for l in out.split("\n") if l.startswith(("order", "H("))]
    print("%-22s %s  %s" % (name, "OK" if ok else "FAILED", " | ".join(x[:110] for x in info)), flush=True)
    if rc or not m or not ok:
        print(out[-1500:]); return 1
    json.dump({"k": KX, "nX": NX, "jX": JX, "kappa": [int(v) for v in m.groups()]},
              open(os.path.join(PROJ, "Direct8", "Cells", "Target", mod + ".json"), "w"))
    return 0


TARGET = {
    12: ("targetCoeffsU", "(fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![%(pl)s]).coeff (j.val + 1)) :=\n"
         "  targetTMs_sound good (by norm_num) hs domain hA Bench.%(mod)s.P (by decide) ![%(pl)s] hm\n    Bench.%(mod)s.ok j\n"),
    14: ("targetCoeffsU", "(fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![%(pl)s]).coeff (j.val + 1)) :=\n"
         "  targetTMs14_sound good (by norm_num) hs domain hA Bench.%(mod)s.P (by decide) ![%(pl)s] hm\n    Bench.%(mod)s.ok j\n"),
}
RIESZ = ("targetCoeffs", "(hfunR %(cR)d exponent ![%(pl)s] j) := by\n"
         "  have h := targetTMsR_sound good (by norm_num) hs domain hA Bench.%(mod)s.P (by decide)\n"
         "    ![%(pl)s] hm Bench.%(mod)s.ok j\n"
         "  have hc : ((Bench.%(mod)s.P.cR : ℕ) : ℝ) = %(cR)d := by rw [show Bench.%(mod)s.P.cR = %(cR)d from rfl]; norm_num\n"
         "  exact h.congr (fun x _ => by rw [hc])\n")


def gen_cell(name):
    i, _, mod, D, c, h, N, prof, cR = cells.BY_NAME[name]
    d = data(mod)
    par = json.load(open(os.path.join(PROJ, "Direct8", "Cells", "Target", mod + ".json")))
    k = par["k"]; ka, klo, khi = par["kappa"]
    mask = (1 << W) - 1
    c0 = (d["sP"] & mask) - (d["sQ"] & mask); c1 = ((d["sP"] >> W) & mask) - ((d["sQ"] >> W) & mask)
    assert d["sP"] >> (2 * W) == 0 and d["sQ"] >> (2 * W) == 0
    d0 = 0 if F(c) * 2 ** S == c0 else 1; d1 = 0 if F(h) * 2 ** S == c1 else 1
    assert abs(F(c) * 2 ** S - c0) <= d0 and abs(F(h) * 2 ** S - c1) <= d1 and d0 + d1 <= d["es"], (name, d0, d1, d["es"])
    assert F(c) - F(h) >= 0
    pl = ", ".join(prof.split(","))
    tf, tproof = TARGET[D] if D in TARGET else RIESZ
    v = dict(mod=mod, cell=name, i=i, D=D, N=N, k=k, c=lit(c), h=lit(h), c0=c0, c1=c1, d0=d0, d1=d1, es=d["es"], eA=d["eA"],
             nX=par["nX"], jX=par["jX"], ka=ka, klo=klo, khi=khi, pl=pl, cR=cR, tf=tf)
    aff = ("  affine_encl %%s Bench.%(mod)s.sP Bench.%(mod)s.sQ %(es)d (%(c0)d) (%(c1)d) (%(c)s) (%(h)s) %(d0)d %(d1)d\n"
           "    (by decide +kernel) (by decide +kernel)\n"
           "    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)\n") % v
    o = ("import Direct8.Root.Sound\nimport ThomsonCompact.Packed.Params\nimport ThomsonCompact.Target.Bench.%(mod)s\n\n"
         "/-! The height model and the target coefficients of the cell `%(cell)s` (index %(i)d, degree %(D)d), without the\n"
         "root models of the existing proof: the height model `Bench.%(mod)s.A` is checked directly (`rootChk`, kernel\n"
         "evaluation of `Direct8.Root.rootCheck` in the order %(N)d + %(k)d; soundness `Direct8.Root.root_encl`).\n"
         "Generated by `tools/pilot/rootgen.py`. -/\n\n"
         "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n"
         "namespace Direct8.Cells.Target.%(mod)s\n"
         "open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root\n\n"
         "/-- the exponent on the cell -/\nnoncomputable def exponent (x : ℝ) : ℝ := %(c)s + %(h)s * x\n\n"
         "theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by\n"
         "  have h1 := hx.1\n  have h2 := hx.2\n  unfold exponent\n  linarith\n\n"
         "abbrev c : Ctx := mkCtx %(N)d 256 264 530\n"
         "theorem good : Good %(N)d 256 264 530 := good_prod %(N)d (by decide +kernel)\n"
         "theorem good' : Good (%(N)d + %(k)d) 256 264 530 := good_prod (%(N)d + %(k)d) (by decide +kernel)\n\n"
         "/-- the exponent, in the context of the cell -/\n"
         "theorem hs : Encl c Bench.%(mod)s.sT (fun x => exponent x) :=\n" + aff % "good" +
         "\n/-- the exponent, in the context of the check of the height -/\n"
         "theorem hs' : Encl (mkCtx (%(N)d + %(k)d) 256 264 530)\n"
         "    (ofPQ (mkCtx (%(N)d + %(k)d) 256 264 530) Bench.%(mod)s.sP Bench.%(mod)s.sQ %(es)d) (fun x => exponent x) :=\n" + aff % "good'" +
         "\n/-- the check of the height model, by kernel evaluation -/\n"
         "theorem rootChk : rootCheck (mkCtx %(N)d 256 264 530) (mkCtx (%(N)d + %(k)d) 256 264 530) Bench.%(mod)s.P %(nX)d %(jX)d\n"
         "    %(ka)d\n    %(klo)d\n    %(khi)d\n"
         "    Bench.%(mod)s.aP Bench.%(mod)s.aQ %(eA)d\n"
         "    (ofPQ (mkCtx (%(N)d + %(k)d) 256 264 530) Bench.%(mod)s.sP Bench.%(mod)s.sQ %(es)d) = true := by\n  decide +kernel\n\n"
         "/-- **the height model of the cell** -/\n"
         "theorem hA : Encl c Bench.%(mod)s.A (fun x => aS (exponent x)) :=\n  root_encl good good' hs' domain rootChk\n\n"
         "theorem hm : Profile.Valid %(D)d ![%(pl)s] := ⟨by simp [Fin.sum_univ_succ], by decide⟩\n\n"
         "/-- **the enclosures of the target coefficients of the cell** -/\n"
         "theorem target_encl (j : Fin %(D)d) :\n"
         "    Encl c ((%(tf)s c Bench.%(mod)s.P [%(pl)s] Bench.%(mod)s.sT Bench.%(mod)s.A).getD (j.val + 1) zeroTM)\n      " + tproof +
         "\n#print axioms target_encl\n\nend Direct8.Cells.Target.%(mod)s\n") % v
    f = os.path.join("Direct8", "Cells", "Target", mod + ".lean")
    open(os.path.join(PROJ, f), "w").write(o)
    rc, out = lean(f)
    ax = [l for l in out.split("\n") if "depends on axioms" in l]
    print("%-22s %s  %s  %s" % (name, "TARGET OK" if not rc else "FAILED", ax[0][-60:] if ax else "", out.split("\n")[-1][-60:]), flush=True)
    if rc:
        print(out[:4000])
    return rc


if __name__ == "__main__":
    names = sys.argv[2:] if len(sys.argv) > 2 else [cc[1] for cc in cells.CELLS]
    bad = []
    for nm in names:
        if sys.argv[1] in ("try", "all") and try_cell(nm):
            bad.append(nm); continue
        if sys.argv[1] in ("gen", "all") and gen_cell(nm):
            bad.append(nm)
    print("##### failed: %s" % (" ".join(bad) or "none"))
    sys.exit(1 if bad else 0)
