# Energy minimization for eight points on the sphere

This repository contains a Lean 4 formalization as well as numerical certificates of results from the paper
**Energy minimization for eight points on the sphere** by **Liudmyla Kryvonos**,
**Lukas Liehr** and **Mitchell A. Taylor**.

> [!NOTE]
> **Branch `Updated_Verification`: a faster Lean verification of the same two theorems.**
> [Showcase.lean](Showcase.lean) and [comparator.json](comparator.json) are those of `main`, and so are the
> statements of both theorems. A clean build of the theorem for every $s\gt-2$ needs 5,134 s of CPU time,
> against 63,841 s for the proof on `main` (12.4 times less). See [This version](#this-version); the published
> proof is unchanged on `main`.

![The Coulomb-optimal square antiprism on the unit sphere, rotating about its axis.](Visualization/square-antiprism.svg)

The animation shows $X(a_1)$ with $a_1\approx0.314089367889$. The two
squares lie at heights $\pm\sqrt{a_1}$, with relative rotation by $\pi/4$.
The configuration rotates about its axis. Its Coulomb energy is
approximately $19.675287861233$.

## Lean-verified statements

In order to state the formalized result we define for eight distinct points $Y=(y_1,\ldots,y_8)$ on the unit sphere
$S^2\subset\mathbb{R}^3$ the quantities
```math
\begin{aligned}
E_s(Y)&=\frac1s\sum_{1\le i\lt j\le8}\lVert y_i-y_j\rVert^{-s},\qquad s>-2,\ s\ne0,\\
E_0(Y)&=-\sum_{1\le i\lt j\le8}\log\lVert y_i-y_j\rVert.
\end{aligned}
```
For $s\gt0$ the factor $1/s$ does not change the minimizers; for $s\lt0$ it turns
minimizing $E_s$ into maximizing the sum of the distance powers.
For $0\lt a\lt1$, let $X(a)$ be the square antiprism formed by two squares
at heights $\pm\sqrt a$, each of radius $\sqrt{1-a}$, with relative
rotation $\pi/4$. Congruence means equality up to an orthogonal
transformation and a permutation of the points. We provide a Lean verification of the following statement.

**Theorem.** The following two statements hold.

**(i) Global optimality for all exponents.** For each $s\gt-2$, the function
$a\mapsto E_s(X(a))$ has a unique stationary parameter $a_s\in(0,1)$,
with $a_0=(2\sqrt{58}-13)/7$. For every $s\gt-2$ and every configuration
$Y$ of eight distinct points on $S^2$, $E_s(Y)\ge E_s(X(a_s))$, with
equality if and only if $Y$ is congruent to $X(a_s)$. Moreover, the minimal
logarithmic ($s=0$) and Coulomb ($s=1$) energies are

```math
\begin{aligned}
E_0(X(a_0))={}&-12\log 2-6\log(1-a_0)-4\log(1+6a_0+a_0^2),\\
E_1(X(a_1))={}&\frac{4\sqrt{2}+2}{\sqrt{1-a_1}}
+\frac{8}{\sqrt{2-\sqrt{2}+(2+\sqrt{2})a_1}}\\
&+\frac{8}{\sqrt{2+\sqrt{2}+(2-\sqrt{2})a_1}}.
\end{aligned}
```

**(ii) Completely monotone potentials.** There exist a smooth function
$f:(0,\infty)\to\mathbb{R}$ and a configuration $Y$ of eight distinct
points on $S^2$ such that
$(-1)^k f^{(k)}(t)\gt0$ for every integer $k\ge0$ and every $t\gt0$,
$\lim_{t\downarrow0}f(t)=\infty$, and

```math
\sum_{1\le i\lt j\le8}f\bigl(\lVert y_i-y_j\rVert^2\bigr)
\lt\sum_{1\le i\lt j\le8}f\bigl(\lVert x_i(a)-x_j(a)\rVert^2\bigr)
\qquad\text{for every }a\in(0,1),
```

where $x_1(a),\ldots,x_8(a)$ are the vertices of $X(a)$.
Thus no square antiprism minimizes the energy associated with $f$.

<table><tr><td>

**Dependencies:** The two proved theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

</td></tr></table>

## This version

The proofs changed; the statements did not. [Showcase_WithProofs.lean](Showcase_WithProofs.lean) differs from
`main` only in its imports, in comments, and in five lines of the case $s\ge0$, which now comes from
`Direct8.all_s_global_optimality`.

- **Cells for $s\ge0$.** The 30 cells of the published proof have new certificates, all checked by one
  generic checker with a proof of soundness, and the optimal heights on the cells are checked directly
  (next section).
- **Tail and analytic parts for $s\ge0$.** The published arguments, in trimmed copies: theorems that the
  proof does not use are removed, the large tables of the tail are decided in a packed arithmetic, and only
  the needed part of Mathlib is imported ([MathPart.lean](MathPart.lean)).
- **Negative exponents.** The published certificate and checkers; only the organization of the Lean
  modules changed (section on negative exponents below).
- **Layout and settings.** 1,275 modules are merged into 69 larger ones, since loading Mathlib costs about
  2 s per module ([tools/MERGED.txt](tools/MERGED.txt) lists the groups). The lakefile
  runs every `lean` process with one thread and without linters, since Lake already builds the modules in
  parallel. Neither changes what is checked.

| clean build | modules | CPU time | factor |
| --- | ---: | ---: | ---: |
| `main`: global optimality for every $s\gt-2$ | 16,286 | 63,841 s | |
| this version: the same theorem | 3,941 | **5,134 s** | **12.4** |
| `main`: the case $s\ge0$ (`ThomsonCompact.Main.Final`) | 11,930 | 58,638 s | |
| this version: the case $s\ge0$ (`Direct8.all_s_global_optimality`) | 531 | 2,093 s | 28.0 |

Conditions. `main`: the record of its complete build (`lake build`, 28 parallel jobs) on the same server,
with the CPU time of every module sampled from `/proc`; this sampling stays about 10 % below `/usr/bin/time`
for that build. This version: `/usr/bin/time` of clean builds with the scripts in [tools](tools) on
13 December 2026 (`rebuild.py`, 12 parallel jobs; the theorem for every $s\gt-2$ in 13 min 45 s of wall time,
at most 9.9 GB of memory for one module), with the settings of the lakefile and the `GLIBC_TUNABLES` of
[Building](#building); `rebuild.py` writes no C files, which `lake build` also writes. With these settings
for the published modules as well (about 17 % less time for them, estimated from a sample), the factors
are 10.5 and 23.1. The counterexample (16 modules, about 90 s) is in neither number. A `lake build` of
this branch as committed is in [Building](#building).

## Computer-assisted proof for all nonnegative exponents

The Lean proof of global optimality in (i) for $s\ge0$ covers $[0,97]$ by the 30 cells of the
published proof, each with an exact certificate checked by the Lean kernel, and treats $s\ge97$ by
the published analytic argument with exact algebraic certificates.

On every cell the published proof needs Gram matrices that are positive definite and satisfy a
polynomial identity. In this version every cell has a new certificate of a factor form, in
[Direct8](Direct8). On a cell $s=s_0+hx$, $x\in[-1,1]$, every Gram matrix is

```math
W_b(x)=L_b(x)\,\bigl(I+\Delta_b(x)\bigr)\,L_b(x)^{\mathsf T}
```

with an explicit lower triangular matrix $L_b(x)$ of polynomials. The correction $\Delta_b(x)$ is a
combination of fixed symmetric directions whose coefficients are not part of the data: a polynomial
left witness for the linear system of the identity at rational test points shows that they exist and
are so small that $W_b(x)$ is positive definite (`certificate_of_system` in
[Direct8/V2/All.lean](Direct8/V2/All.lean)). Polynomials are packed into single natural numbers, so
that the kernel evaluates whole rows with a few multiplications of big integers. A Boolean checker
evaluates the certificate by `decide +kernel`, and its soundness theorem `part_certificate`
([Direct8/V2/All2.lean](Direct8/V2/All2.lean)) gives the certificate of the published proof for every
$x$ of a part of a cell when the checker returns `true`. The 30 cells, of degrees 12, 14, 16 and 18,
are checked in 33 parts ([Direct8/Cells](Direct8/Cells)). The enclosures of the optimal heights $a_s$
on the cells are checked directly with packed Taylor models (`root_encl` in
[Direct8/Cells/Target/All.lean](Direct8/Cells/Target/All.lean)) instead of by the interval models of
the published proof. In the record of the published build, the certificates of the cells took
41,605 s of CPU time and the height models 4,774 s.

The root, the cover and the tail $s\ge97$ are the published proofs in trimmed copies
([AllS](AllS), [Blueprint](Blueprint), [ThomsonCompact](ThomsonCompact), [Lean_Code](Lean_Code)):
theorems that the final theorem does not use are removed, and the large tables of the tail, with
entries in $\mathbb{Q}(\sqrt2,z)$, are read from packed lists and decided in a packed arithmetic (each
of the four largest table families is one module instead of 136). The scripts that generated the new
certificates are in [tools](tools).

The directory [Certificates/Nonnegative_s](Certificates/Nonnegative_s) contains an independent
computer-assisted proof that $X(a_s)$ is the unique global minimizer, up to congruence,
for every real $s\gt0$ and for logarithmic energy at $s=0$. The proof uses
exact interval certificates on 111 closed intervals covering $[0,124]$,
together with an analytic argument and exact computational checks for
$s\ge124$. The certificate data and
[verification records](Certificates/Nonnegative_s/verification)
are included. Instructions for reproducing the computations are in
[CAP.md](Certificates/Nonnegative_s/CAP.md).

## Computer-assisted proof for negative exponents

The Lean proof of global optimality in (i) for $-2\lt s\lt0$, in
[ThomsonNegative](ThomsonNegative), subtracts an exactly summable centroid term from the
energy and covers $q=(s+2)/2\in[0,1]$ by five cells, each with an exact certificate checked by the
Lean kernel. The certificate data are part of the Lean source. At $s=-2$ the minimizers are exactly
the configurations with centroid zero, so uniqueness fails there.

This is the published proof with the same certificate and the same checkers; only the Lean modules
are organized differently. The contraction checks of a witness are one kernel decision instead of
eleven, the column checks of the factored matrix identities are grouped, tables defined by long
pattern matches are balanced search trees, large numerals are raw literals, the coordinate identities
use a fixed `simp only` set, and the second of two definitions named `allBelow` is renamed
`allBelowC`. Up to that name, all theorems keep their published statements. In the clean build above
the negative part took 3,079 s (sum over its 3,405 modules), against 5,348 s for the published modules
built with the same settings.

For the independent computation on $-2\lt s\le0$, the five witnesses and
instructions for running the Python checker are in
[Certificates/Negative_s](Certificates/Negative_s). The result for each cell
is in the [verification summary](Certificates/Negative_s/verification/SUMMARY.json).

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and two theorem statements,
  with `sorry` in place of the proofs (as on `main`).
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions
  and statements with complete proofs.
- [Direct8/Cells/Spec/All.lean](Direct8/Cells/Spec/All.lean): `Direct8.all_s_global_optimality`,
  global optimality for every $s\ge0$ from the 30 cells.
- [Direct8/V2/All2.lean](Direct8/V2/All2.lean): `part_certificate`, the soundness theorem of the
  checker of the cells.
- [ThomsonNegative/Finalization/All.lean](ThomsonNegative/Finalization/All.lean):
  `negative_s_global_optimality`, global optimality for every $-2\lt s\lt0$.
- [LeanCode/Monotonic/Proof.lean](LeanCode/Monotonic/Proof.lean): the
  counterexample for completely monotone potentials (as on `main`).
- [comparator.json](comparator.json): Comparator configuration for the
  two theorems and their definitions in the two showcase files (as on `main`).

Merged modules are named `All.lean` (or `All1.lean`, `All2.lean`, …) in their directory;
[tools/MERGED.txt](tools/MERGED.txt) lists the modules joined in each of them.

## Repository layout

| Path | Contents |
| --- | --- |
| [Direct8](Direct8) | The 30 cells for $0\le s\le97$: checker, its soundness proof, certificates, heights, and the theorem for every $s\ge0$. |
| [AllS](AllS), [Blueprint](Blueprint), [ThomsonCompact](ThomsonCompact), [Lean_Code](Lean_Code) | Root, cover, tail ($s\ge97$) and the analytic parts for $s\ge0$, trimmed from the published proof. |
| [ThomsonNegative](ThomsonNegative) | Global optimality for every exponent $-2\lt s\lt0$. |
| [MathPart.lean](MathPart.lean) | The modules of Mathlib that the proof of global optimality uses. |
| [LeanCode/Monotonic](LeanCode/Monotonic) | Counterexample for completely monotone potentials (as on `main`). |
| [Certificates](Certificates) | Independent certificates and checkers for every exponent $s\gt-2$ (as on `main`). |
| [tools](tools) | The scripts that generated the new certificates and this layout, and the build scripts of the measurements. |
| [Visualization](Visualization) | The animation above, an SVG file of 33 kB, and the program that writes it. |

The published Lean proof, with the certificates that it carries and their Python checkers
(`LeanCode/CertificatesLean`), is on `main`.

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To compile the proofs and both
showcase files, run

```sh
lake exe cache get
lake build
```

`Showcase.lean` produces two expected `sorry` warnings, and `Showcase_WithProofs.lean` prints the
axioms of both theorems: `propext`, `Classical.choice` and `Quot.sound`.
The other warnings of the build (deprecated tactic names, large exponents that the elaborator
leaves unevaluated) do not affect the proofs.
A complete build compiles 3,958 modules of this repository on top of Mathlib, and
`.lake/build` needs about 4.3 GB of disk space.

One module needs up to about 10 GB of memory. Lake builds as many modules at once as the machine has
hardware threads; `LEAN_NUM_THREADS` sets a smaller number, for example `LEAN_NUM_THREADS=5 lake build`
with 64 GB of memory. On Linux with glibc the big-number arithmetic of the kernel checks is faster when
`malloc` takes blocks of up to 32 MB from the heap instead of mapping each of them separately; the
measurements above use

```sh
export GLIBC_TUNABLES=glibc.malloc.hugetlb=1:glibc.malloc.mmap_threshold=33554432:glibc.malloc.top_pad=268435456:glibc.malloc.trim_threshold=4294967296
```

A clean `lake build` of this branch as committed took 8,915 s of CPU time (7,876 s user, 1,039 s
system) and 31 min 10 s of wall time with 5 parallel jobs (`LEAN_NUM_THREADS=5` and the setting
above), at most 9.9 GB for one module. That number includes the C files that Lake writes, the
counterexample and both showcase files. It was measured on 14 December 2026 on the same server while
other jobs kept it at a load of 50 to 70; under such load, builds there took 1.35 to 1.5 times as long
as on the quiet 13 December of the measurements in [This version](#this-version).
