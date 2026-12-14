#!/usr/bin/env python3
"""The physical data of the variance bound on the packed arithmetic (`N_radical_pack.lean`).

The tables come from `data/tail_tables/variance_physical.json` (the tables of the published repository, exact
rationals). Written into the tree (`AllS/Units/N_GI/N_variance_sharp`):

  N_pack_tables.lean            the packed tables (rows as natural numbers) and their entries
  N_pack_data.lean              the basis table, the scalars, the small tables, with their decoding lemmas
  N_physical_data_exact.lean    `varianceLinearData_exact`, `varianceMData_exact`, `varianceProjected*Data_exact`
  N_operator_data_exact.lean    `varianceAFromData_exact`
  N_rotation_table_checks.lean  the three statements about the rotation tables
  N_rotation_data_exact.lean    `varianceRotationCoeffData_exact`, `varianceProjectedMData_symm`
  N_contraction_data_exact.lean the contraction (`PARTS` contains `C`)

and the tables of `N_physical_data.lean`, `N_variance_radical_data.lean` are defined by the packed tables.

  gen_varpack.py <tree> [<parts>]      parts: letters of T(ables) D(ata) P(hysical) O(perator) R(otation) C(ontraction)
"""
import json, os, re, sys
from fractions import Fraction as Fr
from math import lcm
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from packtab import to_g, pack_entry, B

sys.set_int_max_str_digits(0)
TREE = sys.argv[1] if len(sys.argv) > 1 else "."
PARTS = sys.argv[2] if len(sys.argv) > 2 else "TDPORC"
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "..", "data", "tail_tables", "variance_physical.json")
V = os.path.join(TREE, "AllS/Units/N_GI/N_variance_sharp")


def K(*x):
    return tuple(Fr(v) for v in x)


def mul(x, y):
    x0, x1, x2, x3 = x; y0, y1, y2, y3 = y
    return (x0*y0 + 2*x1*y1 - (x2*y2 + 2*x3*y3)/7 + 4*(x2*y3 + x3*y2)/7,
            x0*y1 + x1*y0 + 2*(x2*y2 + 2*x3*y3)/7 - (x2*y3 + x3*y2)/7,
            x0*y2 + 2*x1*y3 + x2*y0 + 2*x3*y1,
            x0*y3 + x1*y2 + x2*y1 + x3*y0)


def add(x, y): return tuple(a + b for a, b in zip(x, y))
def neg(x): return tuple(-a for a in x)
def smul(c, x): return tuple(Fr(c) * a for a in x)


ZERO = K(0, 0, 0, 0); ONE = K(1, 0, 0, 0)
h = K(Fr(-1, 7), Fr(2, 7), 0, 0); z = K(0, 0, 1, 0); r2 = K(Fr(8, 7), Fr(-2, 7), 0, 0)
sin = [K(0, Fr(1, 2), 0, 0), K(1, 0, 0, 0)]
cos = [K(0, Fr(1, 2), 0, 0), ZERO]
par = [K(-1, 0, 0, 0), K(1, 0, 0, 0)]
mer = [K(-1, Fr(-1, 2), 0, 0), K(1, 0, 0, 0)]
w = [K(1, 0, 0, 0), K(1, Fr(1, 2), 0, 0)]
iw = [K(Fr(3, 8), Fr(-1, 8), 0, 0)] * 2 + [K(Fr(1, 8), 0, 0, 0)]
acos = [K(1, 0, 0, 0), K(0, Fr(1, 2), 0, 0), ZERO, K(0, Fr(-1, 2), 0, 0), K(-1, 0, 0, 0), K(0, Fr(-1, 2), 0, 0), ZERO,
        K(0, Fr(1, 2), 0, 0)]
asin = [ZERO, K(0, Fr(1, 2), 0, 0), K(1, 0, 0, 0), K(0, Fr(1, 2), 0, 0), ZERO, K(0, Fr(-1, 2), 0, 0), K(-1, 0, 0, 0),
        K(0, Fr(-1, 2), 0, 0)]
layer = [1, -1, 1, -1, 1, -1, 1, -1]


def rot_raw(j, p, b):
    if j == 0:
        return neg(smul(layer[p], mul(z, acos[p]))) if b == 0 else smul(layer[p], asin[p])
    if j == 1:
        return neg(smul(layer[p], mul(z, asin[p]))) if b == 0 else neg(smul(layer[p], acos[p]))
    return ONE if b == 0 else ZERO


# ---- the scalars: name -> (first index, values, Lean expressions of the values)
SCAL = {}
SCAL_FLAT = []


def scal(name, vals, exprs):
    SCAL[name] = (len(SCAL_FLAT), exprs)
    SCAL_FLAT.extend(vals)


scal("one", [ONE], ["1"])
scal("h", [h], ["hK"])
scal("ncos", [neg(c) for c in cos], ["-cosK %d" % t for t in range(2)])
scal("zs", [mul(z, s) for s in sin], ["zK * sinK %d" % t for t in range(2)])
scal("nzs", [neg(mul(z, s)) for s in sin], ["-(zK * sinK %d)" % t for t in range(2)])
scal("nd", [neg(add(mul(h, cos[t]), mul(r2, par[t]))) for t in range(2)],
     ["-(hK * cosK %d + r2K * parK %d)" % (t, t) for t in range(2)])
scal("m2s", [smul(-2, s) for s in sin], ["ofRat (-2) * sinK %d" % t for t in range(2)])
scal("p2s", [smul(2, s) for s in sin], ["-(ofRat (-2) * sinK %d)" % t for t in range(2)])
scal("m2zm", [smul(-2, mul(z, m)) for m in mer], ["ofRat (-2) * (zK * merK %d)" % t for t in range(2)])
scal("r2w", [mul(r2, x) for x in w], ["r2K * wK %d" % t for t in range(2)])
scal("w", list(w), ["wK %d" % t for t in range(2)])
scal("m175", [K(Fr(-17, 5), 0, 0, 0)], ["-ofRat (17/5)"])
scal("c225", [K(Fr(22, 5), 0, 0, 0)], ["ofRat (22/5)"])
scal("iw", list(iw), ["iwK %d" % j for j in range(3)])


def I(name, t=0):
    return SCAL[name][0] + t


def kq(x):
    return tuple(Fr(v) for v in x)


def load():
    d = json.load(open(DATA))

    def conv(x):
        if isinstance(x[0], str):
            return tuple(Fr(v) for v in x)
        return [conv(y) for y in x]
    return {k: conv(v) for k, v in d.items()}


def flat(x):
    if isinstance(x, tuple):
        return [x]
    return [e for y in x for e in flat(y)]


def natlist(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


HEAD = '''set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace Blueprint.Thomson.Tail.Implementation
open ThomsonCompact.TailC.PK Finset KQ
'''
FOOT = "\nend Blueprint.Thomson.Tail.Implementation\n"
NXT = lambda p, t: (p + (1 if t == 0 else 2)) % 8
FPF = ", ".join("fpf_%d_%d" % (p, t) for p in range(8) for t in range(2))


def main():
    tabs = load()
    # the block operator as a table 16 x 16 (the right side of `varianceAFromData_exact`)
    A16 = [[tabs["A"][i // 2][i % 2][j % 2] if i // 2 == j // 2 else ZERO for j in range(16)] for i in range(16)]
    RR = [[rot_raw(j, l // 2, l % 2) for l in range(16)] for j in range(3)]
    D = 1
    ents = [e for k in ("B", "L", "M", "S", "PL", "PM", "RP", "RC") for e in flat(tabs[k])] + flat(A16) + flat(RR) + SCAL_FLAT
    for e in ents:
        for v in to_g(e):
            D = lcm(D, Fr(v).denominator)
    mx = max(abs(int(Fr(v) * D)) for e in ents for v in to_g(e))
    assert mx < B, mx
    print("common denominator", D, "; largest digit", mx.bit_length(), "bits")

    def row(entries):
        r = 0
        for i, e in enumerate(entries):
            c = [Fr(v) * D for v in to_g(e)]
            assert all(v.denominator == 1 for v in c)
            r += pack_entry([int(v) for v in c]) << (1024 * i)
        return r
    t2 = lambda t: natlist([row(r) for r in t])
    t3 = lambda t: "[" + ",\n  ".join(natlist([row(r) for r in e]) for e in t) + "]"

    def write(name, text):
        open(os.path.join(V, name), "w").write(text)
        print("wrote", name, len(text))

    # ------------------------------------------------------------------ tables
    if "T" in PARTS:
        write("N_pack_tables.lean", '''import AllS.Units.N_GI.N_signed_mean.N_radical_pack

/-!
# The tables of the variance bound, packed

Generated by `tools/pilot/gen_varpack.py` from `data/tail_tables/variance_physical.json` (the tables of the
published repository): the entries as polynomials in `G = 7 z` with the common denominator `vpD`
(`N_radical_pack.lean`), a row of a table as one natural number. The tables `varianceLinearData`, `varianceMData`,
`varianceSliceProjectionData`, `varianceProjectedLinearData`, `varianceProjectedMData` and
`varianceRotationProjectionData` are defined by these rows.
-/

namespace Blueprint.Thomson.Tail.Implementation
open ThomsonCompact.TailC.PK

/-- the common denominator of the packed tables -/
def vpD : ℕ := %d

theorem vpD_ne : vpD ≠ 0 := by decide

/-- `varianceLinearData` -/
def vpL : List ℕ := %s
/-- `varianceMData`: for each contact the rows -/
def vpM : List (List ℕ) := %s
/-- `varianceSliceProjectionData` -/
def vpS : List ℕ := %s
/-- `varianceProjectedLinearData` -/
def vpPL : List ℕ := %s
/-- `varianceProjectedMData`: for each contact the rows -/
def vpPM : List (List ℕ) := %s
/-- `varianceRotationProjectionData` -/
def vpRP : List ℕ := %s

noncomputable def lE (r i : ℕ) : PN := lkE (nthR 0 vpL r) i
noncomputable def mE (e i j : ℕ) : PN := lkE (nthR 0 (nthR [] vpM e) i) j
noncomputable def sE (i j : ℕ) : PN := lkE (nthR 0 vpS i) j
noncomputable def plE (e i : ℕ) : PN := lkE (nthR 0 vpPL e) i
noncomputable def pmE (e i j : ℕ) : PN := lkE (nthR 0 (nthR [] vpPM e) i) j
noncomputable def rpE (i j : ℕ) : PN := lkE (nthR 0 vpRP i) j

end Blueprint.Thomson.Tail.Implementation
''' % (D, t2(tabs["L"]), t3(tabs["M"]), t2(tabs["S"]), t2(tabs["PL"]), t3(tabs["PM"]), t2(tabs["RP"])))
        # the definitions of the tables
        f = os.path.join(V, "N_variance_radical_data.lean")
        s = open(f).read()
        if "varianceRotationProjectionDataTab" in s:
            s = re.sub(r"/-- the coordinates of the entries of `varianceRotationProjectionData` -/\ndef varianceRotationProjectionDataTab[^\n]*\n[^\n]*\n"
                       r"noncomputable def varianceRotationProjectionData : Fin 16 → Fin 16 → MeanRadical :=\n  qTab2 varianceRotationProjectionDataTab\n",
                       "/-- the table of the rotation projection, by its packed rows (`N_pack_tables.lean`) -/\n"
                       "noncomputable def varianceRotationProjectionData : Fin 16 → Fin 16 → MeanRadical :=\n"
                       "  fun i j => KQ.toMR (decQ vpD (rpE i.val j.val))\n", s)
            assert "varianceRotationProjectionDataTab" not in s
            s = s.replace("import AllS.Units.N_GI.N_signed_mean.N_radical_arithmetic\n",
                          "import AllS.Units.N_GI.N_signed_mean.N_radical_arithmetic\nimport AllS.Units.N_GI.N_variance_sharp.N_pack_tables\n", 1)
            open(f, "w").write(s); print("changed N_variance_radical_data.lean")
        f = os.path.join(V, "N_physical_data.lean")
        s = open(f).read()
        if "varianceMDataTab" in s:
            for nm, tab, ar, body in (
                    ("varianceLinearData", "varianceLinearDataTab", "Fin 16 → Fin 16 → MeanRadical", "fun r i => KQ.toMR (decQ vpD (lE r.val i.val))"),
                    ("varianceMData", "varianceMDataTab", "Fin 16 → Fin 16 → Fin 16 → MeanRadical", "fun e i j => KQ.toMR (decQ vpD (mE e.val i.val j.val))"),
                    ("varianceSliceProjectionData", "varianceSliceProjectionDataTab", "Fin 16 → Fin 16 → MeanRadical", "fun i j => KQ.toMR (decQ vpD (sE i.val j.val))"),
                    ("varianceProjectedLinearData", "varianceProjectedLinearDataTab", "Fin 16 → Fin 16 → MeanRadical", "fun e i => KQ.toMR (decQ vpD (plE e.val i.val))"),
                    ("varianceProjectedMData", "varianceProjectedMDataTab", "Fin 16 → Fin 16 → Fin 16 → MeanRadical", "fun e i j => KQ.toMR (decQ vpD (pmE e.val i.val j.val))")):
                pat = (r"/-- the coordinates of the entries of `%s` -/\ndef %s[^\n]*\n[^\n]*\ndef %s : [^\n]*\n  qTab\d %s\n"
                       % (nm, tab, nm, tab))
                assert re.search(pat, s), nm
                s = re.sub(pat, "/-- by its packed rows (`N_pack_tables.lean`) -/\ndef %s : %s :=\n  %s\n" % (nm, ar, body), s)
            assert "DataTab" not in s
            open(f, "w").write(s); print("changed N_physical_data.lean")

    # ------------------------------------------------------------------ data
    sc_lemmas = []
    for name, (idx, exprs) in SCAL.items():
        for t, ex in enumerate(exprs):
            suffix = "" if len(exprs) == 1 else "_%d" % t
            sc_lemmas.append("theorem vpSc_%s%s : dec vpD (scE %d) = %s := by\n  rw [← decQ_eq]; decide +kernel\n"
                             % (name, suffix, idx + t, ex))
        if len(exprs) == 2:
            ex = exprs[0].replace("K 0", "K t")
            sc_lemmas.append("theorem vpSc_%s (t : Fin 2) : dec vpD (scE (%d + t.val)) = %s := by\n"
                             "  fin_cases t\n  · exact vpSc_%s_0\n  · exact vpSc_%s_1\n" % (name, idx, ex, name, name))
    if "D" in PARTS:
        write("N_pack_data.lean", '''import AllS.Units.N_GI.N_variance_sharp.N_physical_data

/-!
# The basis table, the scalars and the small tables of the variance bound for the packed arithmetic

Generated by `tools/pilot/gen_varpack.py`. `vp*_dec`: the packed table is the table (the kernel compares the
entries). The scalars of the identities are the entries of the row `vpSc`; `vpSc_*` are their values.
(Not in the published repository: added for the time of the build.)
-/

''' + HEAD + '''
/-- `meanBasisData`, the rows -/
def vpB : List ℕ := %s
/-- the right side of `varianceAFromData_exact`, as a table -/
def vpA : List ℕ := %s
/-- `varianceRotationCoeffData` -/
def vpRC : List ℕ := %s
/-- `varianceRotationRawData j p b`, the entry `b + 2 p` of the row `j` -/
def vpRR : List ℕ := %s
/-- the scalars -/
def vpSc : ℕ := %d

def bE (r i : ℕ) : PN := lkE (nthR 0 vpB r) i
def aE (i j : ℕ) : PN := lkE (nthR 0 vpA i) j
def rcE (j i : ℕ) : PN := lkE (nthR 0 vpRC j) i
def rrE (j l : ℕ) : PN := lkE (nthR 0 vpRR j) l
def scE (k : ℕ) : PN := lkE vpSc k

/-! ## The scalars -/

def r2K : KQ := ⟨8/7, -2/7, 0, 0⟩
def sinK (k : Fin 2) : KQ := if k = 0 then ⟨0, 1/2, 0, 0⟩ else ⟨1, 0, 0, 0⟩
def cosK (k : Fin 2) : KQ := if k = 0 then ⟨0, 1/2, 0, 0⟩ else 0
def parK (k : Fin 2) : KQ := if k = 0 then ⟨-1, 0, 0, 0⟩ else ⟨1, 0, 0, 0⟩
def merK (k : Fin 2) : KQ := if k = 0 then ⟨-1, -1/2, 0, 0⟩ else ⟨1, 0, 0, 0⟩
def wK (k : Fin 2) : KQ := if k = 0 then ⟨1, 0, 0, 0⟩ else ⟨1, 1/2, 0, 0⟩
def iwK (j : Fin 3) : KQ := if j = 2 then ⟨1/8, 0, 0, 0⟩ else ⟨3/8, -1/8, 0, 0⟩

theorem varianceHeightData_K : varianceHeightData = toMR hK := rfl
theorem varianceZData_K : varianceZData = toMR zK := rfl
theorem varianceRadiusSquareData_K : varianceRadiusSquareData = toMR r2K := rfl
theorem varianceSineData_K (k : Fin 2) : varianceSineData k = toMR (sinK k) := by
  unfold varianceSineData sinK; split <;> rfl
theorem varianceCosineData_K (k : Fin 2) : varianceCosineData k = toMR (cosK k) := by
  unfold varianceCosineData cosK; split
  · rfl
  · exact toMR_zero.symm
theorem varianceParityData_K (k : Fin 2) : varianceParityData k = toMR (parK k) := by
  unfold varianceParityData parK; split <;> rfl
theorem varianceMeridianData_K (k : Fin 2) : varianceMeridianData k = toMR (merK k) := by
  unfold varianceMeridianData merK; split <;> rfl
theorem varianceWeightData_K (k : Fin 2) : varianceWeightData k = toMR (wK k) := by
  unfold varianceWeightData wK; split <;> rfl
theorem varianceRotationInverseWeightData_K (j : Fin 3) : varianceRotationInverseWeightData j = toMR (iwK j) := by
  unfold varianceRotationInverseWeightData iwK; split <;> rfl

%s
theorem decQ_zero (D : ℚ) : decQ D (0, 0) = 0 := by
  ext <;> simp [decQ, cs, dig_def]

theorem dec_zero (D : ℚ) : dec D (0, 0) = 0 := by rw [← decQ_eq, decQ_zero]

/-! ## The tables -/

theorem vpB_dec : ∀ r i : Fin 16, meanBasisData r i = toMR (decQ vpD (bE r.val i.val)) := by decide +kernel

theorem vpA_dec : ∀ i j : Fin 16,
    (if ((finProdFinEquiv (m:=8) (n:=2)).symm i).1=((finProdFinEquiv (m:=8) (n:=2)).symm j).1 then
      varianceBlockAData ((finProdFinEquiv (m:=8) (n:=2)).symm i).1
        ((finProdFinEquiv (m:=8) (n:=2)).symm i).2 ((finProdFinEquiv (m:=8) (n:=2)).symm j).2 else 0) =
      toMR (decQ vpD (aE i.val j.val)) := by decide +kernel

theorem vpRC_dec : ∀ (j : Fin 3) (i : Fin 16), varianceRotationCoeffData j i = toMR (decQ vpD (rcE j.val i.val)) := by
  decide +kernel

theorem vpRR_dec : ∀ (j : Fin 3) (p : Fin 8) (b : Fin 2),
    varianceRotationRawData j p b = toMR (decQ vpD (rrE j.val (b.val + 2 * p.val))) := by decide +kernel

/-- the entries of the tables as numbers -/
def BK (p : Fin 8) (b : Fin 2) (i : Fin 16) : KQ := dec vpD (bE (b.val + 2 * p.val) i.val)

theorem varianceBasisKernel_K (p : Fin 8) (b : Fin 2) (i : Fin 16) : varianceBasisKernel p b i = toMR (BK p b i) := by
  unfold varianceBasisKernel BK
  rw [vpB_dec, decQ_eq, finProdFinEquiv_apply_val]

theorem varianceLinearData_K (r i : Fin 16) : varianceLinearData r i = toMR (dec vpD (lE r.val i.val)) := by
  rw [← decQ_eq]; rfl
theorem varianceMData_K (e i j : Fin 16) : varianceMData e i j = toMR (dec vpD (mE e.val i.val j.val)) := by
  rw [← decQ_eq]; rfl
theorem varianceSliceProjectionData_K (i j : Fin 16) :
    varianceSliceProjectionData i j = toMR (dec vpD (sE i.val j.val)) := by
  rw [← decQ_eq]; rfl
theorem varianceProjectedLinearData_K (e i : Fin 16) :
    varianceProjectedLinearData e i = toMR (dec vpD (plE e.val i.val)) := by
  rw [← decQ_eq]; rfl
theorem varianceProjectedMData_K (e i j : Fin 16) :
    varianceProjectedMData e i j = toMR (dec vpD (pmE e.val i.val j.val)) := by
  rw [← decQ_eq]; rfl
theorem varianceRotationProjectionData_K (i j : Fin 16) :
    varianceRotationProjectionData i j = toMR (dec vpD (rpE i.val j.val)) := by
  rw [← decQ_eq]; rfl
theorem varianceRotationCoeffData_K (j : Fin 3) (i : Fin 16) :
    varianceRotationCoeffData j i = toMR (dec vpD (rcE j.val i.val)) := by
  rw [vpRC_dec, decQ_eq]

theorem varianceBlockEntry_val : ∀ (i : Fin 16) (b : Fin 2), (varianceBlockEntry i b).val = b.val + 2 * (i.val / 2) := by
  decide

/-! the numbers of the contacts -/
%s
''' % (t2(tabs["B"]), t2(A16), t2(tabs["RC"]), t2(RR), row(SCAL_FLAT), "\n".join(sc_lemmas),
       "\n".join("theorem fpf_%d_%d : ((finProdFinEquiv ((%d : Fin 8), (%d : Fin 2)) : Fin 16) : ℕ) = %d := rfl"
                 % (p_, t_, p_, t_, t_ + 2 * p_) for p_ in range(8) for t_ in range(2))) + FOOT)

    # ------------------------------------------------------------------ physical data
    if "P" in PARTS:
        kM = "\n".join('''theorem vpM_key_%d_%d : ∀ i j : Fin 16,
    eqK 1 (dot3F (fM %d %d %d i.val j.val) 12) (vpD * vpD) (ent (mE %d i.val j.val)) = true := by
  decide +kernel
''' % (p, t, p, t, NXT(p, t), t + 2 * p) for p in range(8) for t in range(2))
        kPM = "\n".join('''theorem vpPM_key_%d : ∀ i j : Fin 16,
    eqK 1 (dot3F (fPM %d i.val j.val) 4) (vpD * vpD) (ent (pmE %d i.val j.val)) = true := by
  decide +kernel
''' % (e, e, e) for e in range(16))
        write("N_physical_data_exact.lean", '''import AllS.Units.N_GI.N_variance_sharp.N_pack_data

/-!
# The physical data of the variance bound, by the packed arithmetic

Generated by `tools/pilot/gen_varpack.py`. The four kernels are sums of products of entries of the tables; the
kernel of Lean computes the sums on the packed tables (`dot3F`) and compares them with the entries (`eqK`):
`varianceLinearKernel` (4 products), `varianceMKernel` (12), `varianceProjectedLinearFromData` (2),
`varianceProjectedMFromData` (4), for all entries. The statements are the ones of the published repository,
where they are 28 modules `N_physical_data_row_*` on the coordinates as rational vectors (683 s).
-/

''' + HEAD + '''
/-! ## `varianceLinearKernel` -/

/-- the four products of `varianceLinearKernel (p, t) i`; `n` is the other end of the contact -/
def fL (p t n i : ℕ) : ℕ → PN × PN × PN
  | 0 => (scE (%(m2s)d + t), bE (0 + 2 * p) i, scE %(one)d)
  | 1 => (scE (%(p2s)d + t), bE (0 + 2 * n) i, scE %(one)d)
  | 2 => (scE (%(m2zm)d + t), bE (1 + 2 * p) i, scE %(one)d)
  | 3 => (scE (%(m2zm)d + t), bE (1 + 2 * n) i, scE %(one)d)
  | _ => ((0, 0), (0, 0), (0, 0))

theorem vpL_key : ∀ (e : Fin 8 × Fin 2) (i : Fin 16),
    eqK 1 (dot3F (fL e.1.val e.2.val (contactNext e).val i.val) 4) (vpD * vpD)
      (ent (lE (e.2.val + 2 * e.1.val) i.val)) = true := by
  decide +kernel

/-- `varianceLinearKernel` as a number -/
def LK (e : ContactIndex) (i : Fin 16) : KQ :=
  ofRat (-2) * (sinK e.2 * (BK e.1 0 i - BK (contactNext e) 0 i) +
    zK * merK e.2 * (BK e.1 1 i + BK (contactNext e) 1 i))

theorem varianceLinearKernel_K (e : ContactIndex) (i : Fin 16) : varianceLinearKernel e i = toMR (LK e i) := by
  rw [varianceLinearKernel, LK, toMR_smul]
  simp only [varianceZData_K, varianceSineData_K, varianceMeridianData_K, varianceBasisKernel_K, toMR_mul, toMR_add,
    toMR_sub]

theorem LK_sum (e : ContactIndex) (i : Fin 16) :
    LK e i = ∑ k ∈ range 4, dec vpD (fL e.1.val e.2.val (contactNext e).val i.val k).1 *
      dec vpD (fL e.1.val e.2.val (contactNext e).val i.val k).2.1 *
      dec vpD (fL e.1.val e.2.val (contactNext e).val i.val k).2.2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, fL, vpSc_one, vpSc_m2s, vpSc_p2s, vpSc_m2zm, LK, BK,
    Fin.val_zero, Fin.val_one]
  ring

theorem varianceLinearData_exact (e : ContactIndex) (i : Fin 16) :
    varianceLinearKernel e i = varianceLinearData (finProdFinEquiv e) i := by
  rw [varianceLinearKernel_K, LK_sum, pk_close vpD_ne _ 4 (by norm_num) _ (vpL_key e i), varianceLinearData_K,
    finProdFinEquiv_apply_val]
#print axioms varianceLinearData_exact

/-! ## `varianceMKernel` -/

/-- the twelve products of `varianceMKernel (p, t) i j`; `n` is the other end of the contact -/
def fM (p t n i j : ℕ) : ℕ → PN × PN × PN
  | 0 => (scE %(h)d, bE (0 + 2 * p) i, bE (0 + 2 * p) j)
  | 1 => (scE %(h)d, bE (1 + 2 * p) i, bE (1 + 2 * p) j)
  | 2 => (scE %(h)d, bE (0 + 2 * n) i, bE (0 + 2 * n) j)
  | 3 => (scE %(h)d, bE (1 + 2 * n) i, bE (1 + 2 * n) j)
  | 4 => (scE (%(ncos)d + t), bE (0 + 2 * p) i, bE (0 + 2 * n) j)
  | 5 => (scE (%(zs)d + t), bE (0 + 2 * p) i, bE (1 + 2 * n) j)
  | 6 => (scE (%(nzs)d + t), bE (1 + 2 * p) i, bE (0 + 2 * n) j)
  | 7 => (scE (%(nd)d + t), bE (1 + 2 * p) i, bE (1 + 2 * n) j)
  | 8 => (scE (%(ncos)d + t), bE (0 + 2 * p) j, bE (0 + 2 * n) i)
  | 9 => (scE (%(zs)d + t), bE (0 + 2 * p) j, bE (1 + 2 * n) i)
  | 10 => (scE (%(nzs)d + t), bE (1 + 2 * p) j, bE (0 + 2 * n) i)
  | 11 => (scE (%(nd)d + t), bE (1 + 2 * p) j, bE (1 + 2 * n) i)
  | _ => ((0, 0), (0, 0), (0, 0))

%(kM)s
theorem vpM_key (e : ContactIndex) (i j : Fin 16) :
    eqK 1 (dot3F (fM e.1.val e.2.val (contactNext e).val i.val j.val) 12) (vpD * vpD)
      (ent (mE (e.2.val + 2 * e.1.val) i.val j.val)) = true := by
  rcases e with ⟨p, t⟩
  fin_cases p <;> fin_cases t
  exacts [%(kMlist)s]

/-- `varianceMKernel` as a number -/
def MK (e : ContactIndex) (i j : Fin 16) : KQ :=
  hK * ((BK e.1 0 i * BK e.1 0 j + BK e.1 1 i * BK e.1 1 j) +
      (BK (contactNext e) 0 i * BK (contactNext e) 0 j + BK (contactNext e) 1 i * BK (contactNext e) 1 j)) -
    (cosK e.2 * BK e.1 0 i * BK (contactNext e) 0 j - zK * sinK e.2 * BK e.1 0 i * BK (contactNext e) 1 j +
      zK * sinK e.2 * BK e.1 1 i * BK (contactNext e) 0 j +
      (hK * cosK e.2 + r2K * parK e.2) * BK e.1 1 i * BK (contactNext e) 1 j) -
    (cosK e.2 * BK e.1 0 j * BK (contactNext e) 0 i - zK * sinK e.2 * BK e.1 0 j * BK (contactNext e) 1 i +
      zK * sinK e.2 * BK e.1 1 j * BK (contactNext e) 0 i +
      (hK * cosK e.2 + r2K * parK e.2) * BK e.1 1 j * BK (contactNext e) 1 i)

theorem varianceMKernel_K (e : ContactIndex) (i j : Fin 16) : varianceMKernel e i j = toMR (MK e i j) := by
  simp only [varianceMKernel, varianceDotKernel, varianceFrameKernel, MK, varianceHeightData_K, varianceZData_K,
    varianceRadiusSquareData_K, varianceSineData_K, varianceCosineData_K, varianceParityData_K,
    varianceBasisKernel_K, toMR_mul, toMR_add, toMR_sub]

theorem MK_sum (e : ContactIndex) (i j : Fin 16) :
    MK e i j = ∑ k ∈ range 12, dec vpD (fM e.1.val e.2.val (contactNext e).val i.val j.val k).1 *
      dec vpD (fM e.1.val e.2.val (contactNext e).val i.val j.val k).2.1 *
      dec vpD (fM e.1.val e.2.val (contactNext e).val i.val j.val k).2.2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, fM, vpSc_h, vpSc_ncos, vpSc_zs, vpSc_nzs, vpSc_nd, MK, BK,
    Fin.val_zero, Fin.val_one]
  ring

theorem varianceMData_exact (e : ContactIndex) (i j : Fin 16) :
    varianceMKernel e i j = varianceMData (finProdFinEquiv e) i j := by
  rw [varianceMKernel_K, MK_sum, pk_close vpD_ne _ 12 (by norm_num) _ (vpM_key e i j), varianceMData_K,
    finProdFinEquiv_apply_val]
#print axioms varianceMData_exact

/-! ## `varianceProjectedLinearFromData` -/

/-- the two products of `varianceProjectedLinearFromData e i` -/
def fPL (e i : ℕ) : ℕ → PN × PN × PN
  | 0 => (sE (0 + 2 * (i / 2)) i, lE e (0 + 2 * (i / 2)), scE %(one)d)
  | 1 => (sE (1 + 2 * (i / 2)) i, lE e (1 + 2 * (i / 2)), scE %(one)d)
  | _ => ((0, 0), (0, 0), (0, 0))

theorem vpPL_key : ∀ e i : Fin 16,
    eqK 1 (dot3F (fPL e.val i.val) 2) (vpD * vpD) (ent (plE e.val i.val)) = true := by
  decide +kernel

theorem varianceProjectedLinearData_exact (e i : Fin 16) :
    varianceProjectedLinearFromData e i = varianceProjectedLinearData e i := by
  have h : varianceProjectedLinearFromData e i = toMR (∑ k ∈ range 2, dec vpD (fPL e.val i.val k).1 *
      dec vpD (fPL e.val i.val k).2.1 * dec vpD (fPL e.val i.val k).2.2) := by
    simp only [varianceProjectedLinearFromData, Fin.sum_univ_two, varianceSliceProjectionData_K,
      varianceLinearData_K, varianceBlockEntry_val, Fin.val_zero, Fin.val_one, Finset.sum_range_succ,
      Finset.sum_range_zero, fPL, vpSc_one, ← toMR_mul, ← toMR_add]
    congr 1
    ring
  rw [h, pk_close vpD_ne _ 2 (by norm_num) _ (vpPL_key e i), varianceProjectedLinearData_K]
#print axioms varianceProjectedLinearData_exact

/-! ## `varianceProjectedMFromData` -/

/-- the four products of `varianceProjectedMFromData e i j` -/
def fPM (e i j : ℕ) : ℕ → PN × PN × PN
  | 0 => (sE (0 + 2 * (i / 2)) i, sE (0 + 2 * (j / 2)) j, mE e (0 + 2 * (i / 2)) (0 + 2 * (j / 2)))
  | 1 => (sE (0 + 2 * (i / 2)) i, sE (1 + 2 * (j / 2)) j, mE e (0 + 2 * (i / 2)) (1 + 2 * (j / 2)))
  | 2 => (sE (1 + 2 * (i / 2)) i, sE (0 + 2 * (j / 2)) j, mE e (1 + 2 * (i / 2)) (0 + 2 * (j / 2)))
  | 3 => (sE (1 + 2 * (i / 2)) i, sE (1 + 2 * (j / 2)) j, mE e (1 + 2 * (i / 2)) (1 + 2 * (j / 2)))
  | _ => ((0, 0), (0, 0), (0, 0))

%(kPM)s
theorem vpPM_key (e i j : Fin 16) :
    eqK 1 (dot3F (fPM e.val i.val j.val) 4) (vpD * vpD) (ent (pmE e.val i.val j.val)) = true := by
  fin_cases e
  exacts [%(kPMlist)s]

theorem varianceProjectedMData_exact (e i j : Fin 16) :
    varianceProjectedMFromData e i j = varianceProjectedMData e i j := by
  have h : varianceProjectedMFromData e i j = toMR (∑ k ∈ range 4, dec vpD (fPM e.val i.val j.val k).1 *
      dec vpD (fPM e.val i.val j.val k).2.1 * dec vpD (fPM e.val i.val j.val k).2.2) := by
    simp only [varianceProjectedMFromData, Fin.sum_univ_two, varianceSliceProjectionData_K,
      varianceMData_K, varianceBlockEntry_val, Fin.val_zero, Fin.val_one, Finset.sum_range_succ,
      Finset.sum_range_zero, fPM, ← toMR_mul, ← toMR_add]
    congr 1
    ring
  rw [h, pk_close vpD_ne _ 4 (by norm_num) _ (vpPM_key e i j), varianceProjectedMData_K]
#print axioms varianceProjectedMData_exact
''' % dict(one=I("one"), h=I("h"), ncos=I("ncos"), zs=I("zs"), nzs=I("nzs"), nd=I("nd"), m2s=I("m2s"), p2s=I("p2s"),
           m2zm=I("m2zm"), kM=kM, kPM=kPM,
           kMlist=", ".join("vpM_key_%d_%d i j" % (p, t) for p in range(8) for t in range(2)),
           kPMlist=", ".join("vpPM_key_%d i j" % e for e in range(16))) + FOOT)

    # ------------------------------------------------------------------ the operator
    if "O" in PARTS:
        write("N_operator_data_exact.lean", '''import AllS.Units.N_GI.N_variance_sharp.N_pack_data

/-!
# The block form of the operator of the variance bound, by the packed arithmetic

Generated by `tools/pilot/gen_varpack.py`. `varianceAFromData i j` is a sum of eighteen products of entries of the
tables (sixteen contacts, the multiple of the identity, the rotation projection); the kernel computes the sum on
the packed tables and compares it with the block table (`vpA_key`: all 256 entries).
(In the published repository: 16 modules `N_operator_data_row_*`, 106 s.)
-/

''' + HEAD + '''
/-- the eighteen products of `varianceAFromData i j` -/
def fA (i j : ℕ) (k : ℕ) : PN × PN × PN :=
  if k < 16 then (scE (%(r2w)d + k %% 2), lE k i, lE k j)
  else if k = 16 then (if i = j then scE %(m175)d else (0, 0), scE %(one)d, scE %(one)d)
  else (scE %(c225)d, rpE i j, scE %(one)d)

theorem vpA_key : ∀ i j : Fin 16, eqK 1 (dot3F (fA i.val j.val) 18) (vpD * vpD) (ent (aE i.val j.val)) = true := by
  decide +kernel

theorem toMR_ite17 (i j : Fin 16) :
    (if i = j then (![17/5,0,0,0] : MeanRadical) else 0) = toMR (if i = j then ofRat (17/5) else 0) := by
  split
  · rfl
  · exact toMR_zero.symm

theorem varianceAFromData_exact (i j : Fin 16) : varianceAFromData i j=
    if ((finProdFinEquiv (m:=8) (n:=2)).symm i).1=((finProdFinEquiv (m:=8) (n:=2)).symm j).1 then
      varianceBlockAData ((finProdFinEquiv (m:=8) (n:=2)).symm i).1
        ((finProdFinEquiv (m:=8) (n:=2)).symm i).2 ((finProdFinEquiv (m:=8) (n:=2)).symm j).2 else 0 := by
  rw [vpA_dec, decQ_eq, ← pk_close vpD_ne (fA i.val j.val) 18 (by norm_num) _ (vpA_key i j)]
  simp only [varianceAFromData, Fintype.sum_prod_type, Fin.sum_univ_eight, Fin.sum_univ_two,
    varianceRadiusSquareData_K, varianceWeightData_K, varianceLinearData_K, varianceRotationProjectionData_K,
    toMR_ite17, %(fpf)s, ← toMR_mul, ← toMR_add, ← toMR_sub, ← toMR_smul]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, fA, Nat.reduceLT, Nat.reduceMod, Nat.reduceAdd,
    Nat.lt_irrefl, reduceIte, Nat.reduceEqDiff, vpSc_one, vpSc_r2w_0, vpSc_r2w_1, vpSc_c225]
  by_cases hij : i = j
  · subst hij
    simp only [reduceIte, vpSc_m175]
    ring
  · have hv : ¬ i.val = j.val := fun h => hij (Fin.ext h)
    simp only [if_neg hij, if_neg hv, dec_zero]
    ring
#print axioms varianceAFromData_exact
''' % dict(one=I("one"), r2w=I("r2w"), m175=I("m175"), c225=I("c225"), fpf=FPF) + FOOT)

    # ------------------------------------------------------------------ the rotation tables
    if "R" in PARTS:
        write("N_rotation_table_checks.lean", '''import AllS.Units.N_GI.N_variance_sharp.N_pack_data

/-!
# The rotation tables of the variance bound, by the packed arithmetic

Generated by `tools/pilot/gen_varpack.py`; the statements of the published repository.
-/

''' + HEAD + '''
theorem toMR_one : toMR 1 = ![1,0,0,0] := rfl

/-- the three products of `varianceRotationFromCoeff i k` -/
def fRP (i k : ℕ) : ℕ → PN × PN × PN
  | 0 => (scE %(iw0)d, rcE 0 i, rcE 0 k)
  | 1 => (scE %(iw1)d, rcE 1 i, rcE 1 k)
  | 2 => (scE %(iw2)d, rcE 2 i, rcE 2 k)
  | _ => ((0, 0), (0, 0), (0, 0))

theorem vpRP_key : ∀ i k : Fin 16,
    eqK 1 (dot3F (fRP i.val k.val) 3) (vpD * vpD) (ent (rpE i.val k.val)) = true := by
  decide +kernel

theorem varianceRotationFromCoeff_exact : ∀i j,varianceRotationFromCoeff i j=varianceRotationProjectionData i j := by
  intro i j
  have h : varianceRotationFromCoeff i j = toMR (∑ k ∈ range 3, dec vpD (fRP i.val j.val k).1 *
      dec vpD (fRP i.val j.val k).2.1 * dec vpD (fRP i.val j.val k).2.2) := by
    simp only [varianceRotationFromCoeff, Fin.sum_univ_three, varianceRotationInverseWeightData_K,
      varianceRotationCoeffData_K, Fin.val_zero, Fin.val_one, Fin.val_two, Finset.sum_range_succ,
      Finset.sum_range_zero, fRP, vpSc_iw_0, vpSc_iw_1, vpSc_iw_2, ← toMR_mul, ← toMR_add]
    congr 1
    ring
  rw [h, pk_close vpD_ne _ 3 (by norm_num) _ (vpRP_key i j), varianceRotationProjectionData_K]

/-- the two terms of the slice projection -/
def fS (i j : ℕ) : ℕ → PN × PN × PN
  | 0 => (if i = j then scE %(one)d else (0, 0), scE %(one)d, scE %(one)d)
  | 1 => (negE (rpE i j), scE %(one)d, scE %(one)d)
  | _ => ((0, 0), (0, 0), (0, 0))

theorem vpS_key : ∀ i j : Fin 16,
    eqK 1 (dot3F (fS i.val j.val) 2) (vpD * vpD) (ent (sE i.val j.val)) = true := by
  decide +kernel

theorem varianceSliceProjectionData_exact : ∀i j,
    varianceSliceProjectionData i j=(if i=j then ![1,0,0,0] else 0)-varianceRotationProjectionData i j := by
  intro i j
  rw [varianceSliceProjectionData_K, ← pk_close vpD_ne (fS i.val j.val) 2 (by norm_num) _ (vpS_key i j),
    varianceRotationProjectionData_K]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, fS, vpSc_one, dec_negE, mul_one, zero_add]
  by_cases hij : i = j
  · subst hij
    simp only [reduceIte, vpSc_one]
    rw [← sub_eq_add_neg, toMR_sub, toMR_one]
  · have hv : ¬ i.val = j.val := fun h => hij (Fin.ext h)
    simp only [if_neg hij, if_neg hv, dec_zero]
    rw [zero_add, toMR_neg, zero_sub]

theorem vpS_block : ∀ i j : Fin 16,
    ((finProdFinEquiv (m:=8) (n:=2)).symm i).1≠((finProdFinEquiv (m:=8) (n:=2)).symm j).1 →
    sE i.val j.val = (0, 0) := by
  decide +kernel

theorem varianceSliceProjectionData_block : ∀i j,
    ((finProdFinEquiv (m:=8) (n:=2)).symm i).1≠((finProdFinEquiv (m:=8) (n:=2)).symm j).1 →
    varianceSliceProjectionData i j=0 := by
  intro i j h
  rw [varianceSliceProjectionData_K, vpS_block i j h, dec_zero, toMR_zero]

#print axioms varianceRotationFromCoeff_exact
#print axioms varianceSliceProjectionData_exact
#print axioms varianceSliceProjectionData_block
''' % dict(one=I("one"), iw0=I("iw", 0), iw1=I("iw", 1), iw2=I("iw", 2)) + FOOT)
        write("N_rotation_data_exact.lean", '''import AllS.Units.N_GI.N_variance_sharp.N_rotation_table_checks

/-!
# The rotation coefficients and the symmetry of the projected table, by the packed arithmetic

Generated by `tools/pilot/gen_varpack.py`; the statements of the published repository (there 19 modules).
-/

''' + HEAD + '''
/-- the sixteen products of `varianceRotationCoeffKernel j i` -/
def fRC (j i : ℕ) (l : ℕ) : PN × PN × PN := (rrE j l, bE l i, scE %(one)d)

theorem vpRC_key : ∀ (j : Fin 3) (i : Fin 16),
    eqK 1 (dot3F (fRC j.val i.val) 16) (vpD * vpD) (ent (rcE j.val i.val)) = true := by
  decide +kernel

theorem varianceRotationCoeffData_exact (j : Fin 3) (i : Fin 16) :
    varianceRotationCoeffKernel j i=varianceRotationCoeffData j i := by
  have h : varianceRotationCoeffKernel j i = toMR (∑ l ∈ range 16, dec vpD (fRC j.val i.val l).1 *
      dec vpD (fRC j.val i.val l).2.1 * dec vpD (fRC j.val i.val l).2.2) := by
    simp only [varianceRotationCoeffKernel, vpRR_dec, decQ_eq, varianceBasisKernel_K, BK, ← toMR_mul, ← toMR_sum]
    congr 1
    have e : (8 * 2 : ℕ) = 16 := rfl
    rw [sum_fin_mul' 2 (fun l => dec vpD (rrE j.val l) * dec vpD (bE l i.val)) 8, e]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp only [fRC, vpSc_one, mul_one]
  rw [h, pk_close vpD_ne _ 16 (by norm_num) _ (vpRC_key j i), varianceRotationCoeffData_K]

theorem vpPM_symm : ∀ e i j : Fin 16, pmE e.val i.val j.val = pmE e.val j.val i.val := by
  decide +kernel

theorem varianceProjectedMData_symm (e i j : Fin 16) : varianceProjectedMData e i j=varianceProjectedMData e j i := by
  rw [varianceProjectedMData_K, varianceProjectedMData_K, vpPM_symm]

#print axioms varianceRotationCoeffData_exact
#print axioms varianceProjectedMData_symm
''' % dict(one=I("one")) + FOOT)

    # ------------------------------------------------------------------ the contraction
    if "C" in PARTS:
        f = os.path.join(V, "N_contraction_data_exact.lean")
        cur = open(f).read()
        a = cur.index("/-- the coordinates of the entries of `varianceBlockAData` -/")
        b = cur.index("def varianceCubicKernelQ")
        keep = cur[a:b]
        keys = "\n".join('''theorem varianceContraction_key_%d : ∀ j k : Fin 16, (%d : Fin 16) ≤ j → j ≤ k →
    cubOk (varianceSymAUQ (%d : Fin 16) j k) (dot3F (fC %d j.val k.val) 48) = true := by
  decide +kernel
''' % (i, i, i, i) for i in range(16))
        write("N_contraction_data_exact.lean", '''import AllS.Units.N_GI.N_variance_sharp.N_contraction_symmetry
import AllS.Units.N_GI.N_signed_mean.N_radical_fast

/-!
# The contraction of the variance bound

The symmetrised contraction `varianceSymAUData` is the cubic kernel `varianceCubicKernelData`. In the published
repository every pair `i ≤ j` is a module of its own (136 modules, 8 s each). Here the kernel decides all sorted
triples: the left side on the coordinates (`N_radical_fast.lean`; the table `varianceUniformUData` has large
rationals), the right side, a sum of 48 products of entries of small tables, by the packed arithmetic
(`N_radical_pack.lean`). The second half of this file is generated by `tools/pilot/gen_varpack.py`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace Blueprint.Thomson.Tail.Implementation
open ThomsonCompact.TailC.PK Finset KQ

''' + keep + '''/-! ## The cubic kernel, packed -/

/-- the 48 products of `varianceCubicKernelData i j k`: three for each contact `l / 3` -/
def fC (i j k : ℕ) (l : ℕ) : PN × PN × PN :=
  if l %% 3 = 0 then (scE (%(w)d + (l / 3) %% 2), plE (l / 3) i, pmE (l / 3) j k)
  else if l %% 3 = 1 then (scE (%(w)d + (l / 3) %% 2), plE (l / 3) j, pmE (l / 3) i k)
  else (scE (%(w)d + (l / 3) %% 2), plE (l / 3) k, pmE (l / 3) i j)

/-- `(2/3) ·` the value of the packed sum, in the coordinates -/
def cubQ (r : ℕ × ℕ × Bool) : Q4 :=
  (2 / (3 * ((vpD : ℚ) * vpD * vpD)) * ((red10 (dz r) 0 : ℚ) - 7 * (red10 (dz r) 2 : ℚ)),
   2 / (3 * ((vpD : ℚ) * vpD * vpD)) * (14 * (red10 (dz r) 2 : ℚ)),
   2 / (3 * ((vpD : ℚ) * vpD * vpD)) * (7 * (red10 (dz r) 1 : ℚ) - 49 * (red10 (dz r) 3 : ℚ)),
   2 / (3 * ((vpD : ℚ) * vpD * vpD)) * (98 * (red10 (dz r) 3 : ℚ)))

/-- the entries are in range and the number is the value of the packed sum -/
def cubOk (q : Q4) (r : ℕ × ℕ × Bool) : Bool := r.2.2 && decide (q = cubQ r)

theorem cubQ_eq (r : ℕ × ℕ × Bool) : qv (cubQ r) = toMR (ofRat (2/3) * resK ((vpD : ℚ) * vpD * vpD) r) := by
  unfold cubQ resK
  ext m
  fin_cases m <;> simp [qv, toMR, gk, ofRat] <;> ring

theorem varianceCubicKernelData_K (i j k : Fin 16) (hok : (dot3F (fC i.val j.val k.val) 48).2.2 = true) :
    varianceCubicKernelData i j k =
      toMR (ofRat (2/3) * resK ((vpD : ℚ) * vpD * vpD) (dot3F (fC i.val j.val k.val) 48)) := by
  rw [← pk_dot3 _ _ _ (fC i.val j.val k.val) 48 (by norm_num) hok]
  simp only [varianceCubicKernelData, Fintype.sum_prod_type, Fin.sum_univ_eight, Fin.sum_univ_two,
    varianceWeightData_K, varianceProjectedLinearData_K, varianceProjectedMData_K, %(fpf)s, ← toMR_mul, ← toMR_add,
    ← toMR_smul]
  congr 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, fC, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd,
    Nat.reduceEqDiff, reduceIte, vpSc_w_0, vpSc_w_1]
  ring

%(keys)s
theorem varianceContraction_key : ∀ i : Fin 16, ∀ j k : Fin 16, i ≤ j → j ≤ k →
    cubOk (varianceSymAUQ i j k) (dot3F (fC i.val j.val k.val) 48) = true := by
  intro i
  fin_cases i
  exacts [%(keylist)s]

theorem varianceContractionData_sorted (i j k : Fin 16) (hij : i≤j) (hjk : j≤k) :
    varianceSymAUData i j k=varianceCubicKernelData i j k := by
  have hk := varianceContraction_key i j k hij hjk
  simp only [cubOk, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hok, hq⟩ := hk
  rw [varianceSymAUData_qv, hq, cubQ_eq, varianceCubicKernelData_K i j k hok]

theorem varianceContractionData_exact (i j k : Fin 16) :
    varianceSymAUData i j k=varianceCubicKernelData i j k :=
  symmetric_triple_ext varianceSymAUData varianceCubicKernelData
    varianceSymAUData_swap12 varianceSymAUData_swap23 varianceCubicKernelData_swap12 varianceCubicKernelData_swap23
    varianceContractionData_sorted i j k
#print axioms varianceContractionData_exact
''' % dict(w=I("w"), fpf=FPF, keys=keys,
           keylist=", ".join("varianceContraction_key_%d" % i for i in range(16))) + FOOT)


if __name__ == "__main__":
    main()
