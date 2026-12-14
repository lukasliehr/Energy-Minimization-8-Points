#!/bin/bash
# The statement of `Thomson.all_s_global_optimality` (every s > -2) in the environment of the published repository:
# compiles cells/scratch/PubStmt.lean against the build of ~/8Opt/baseline only and writes
# cells/scratch/stmt_hash_full_pub.txt; compare with `stmt_hash_full.txt` of `Direct8/StmtHashFull.lean`.
set -e
export PATH=$HOME/.elan/bin:$PATH
B=$HOME/8Opt/baseline/.lake
LP=$B/build/lib/lean
for p in $B/packages/*; do LP=$LP:$p/.lake/build/lib/lean; done
cd $HOME/8Opt/cells/scratch
[ -e lean-toolchain ] || cp $HOME/8Opt/baseline/lean-toolchain .
LEAN_PATH=$LP systemd-run --user --scope -q -p MemoryMax=30G lean PubStmt.lean
