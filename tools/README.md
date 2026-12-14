# Tools

The scripts that produced this version of the proof: the generators of the new certificates of the cells,
the transformations of the Lean modules, and the build scripts of the measurements in the main
[README](../README.md). None of them is needed to check the proof; `lake build` checks everything.

They were written for the working tree in which this version was developed: the proof tree next to a
build of the published repository (`main`), with the published certificate package
`LeanCode/CertificatesLean/package` of `main` and intermediate files of the generators. They document how
the files were produced rather than run from this directory as they are.

| scripts | purpose |
| --- | --- |
| `cells.py`, `auto.py`, `autoq.sh`, `autoq2.sh`, `queue.sh`, `gen6.py`, `gen7.py`, `cert6.py`, `model6.py`, `emit8.py`, `tune.py`, `install_tuned.py`, `mkexp.sh`, `spec.py`, `specq.py`, `respec.py`, `rootgen.py`, `layout12.py`, `layoutgen.py` | the certificates of the 30 cells (`Direct8/`): centres, factors, directions, witnesses, working precisions, the Lean data of the parts, the theorems of the cells, and the direct check of the heights |
| `fork.py`, `shake.py`, `merge.py`, `amal.py`, `MERGED.txt` | the self-contained tree, the removal of unused theorems, and the merged modules (`MERGED.txt`: the groups of this layout, with the modules of the published proof in each) |
| `fasttab.py`, `packtab.py`, `gen_centered.py`, `gen_cspack.py`, `gen_grammirror.py`, `gen_meanpack.py`, `gen_varpack.py`, `data/tail_tables/` | the packed tables and the packed arithmetic of the tail |
| `negcontract.py`, `negcolumns.py`, `negtables.py`, `negrawlit.py`, `negrawsimp.py`, `negrename.py` | the changes of the Lean modules of the negative part |
| `mk.py`, `mk2.py`, `rebuild.py`, `leanenv.py`, `jobmem.py`, `final_full.sh`, `ab_full.sh`, `abcompare.py`, `groupgain.py`, `stmtfull.sh` | builds, timings, and the comparison of the statement with the published one |
| `pipe.py`, `pipe2.py`, `pipe3.py`, `explore1.py`, `explore2.py`, `emit6.py` | numerical studies and the first version of the checker |

Every script starts with a description of what it does and how it is called.
