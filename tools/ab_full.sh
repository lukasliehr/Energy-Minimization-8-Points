#!/bin/bash
# A/B timing on a busy server (2026-12-14): two clean builds of the theorem for every s > -2 at the same time,
# JOBS each (default 7), in the slice opt8.slice (at most 46 GiB, 16 CPUs; see tools/pilot/jobmem.py):
#   A = the tree with the light modules merged    ~/8Opt/amal/pilot   build directory build$RUN_A (default H)
#   B = yesterday's layout (LIGHT=0, run G)        ~/8Opt/amalG/pilot  build directory build$RUN_B (default G2)
# Both see the same load, so the ratio of their processor times is the gain of the change. Then the statement hashes
# of A. Logs: cells/logs/rebuild${RUN}1.{log,time}.
set -e
RUN_A=${RUN_A:-H}; RUN_B=${RUN_B:-G2}; J=${JOBS:-7}
cd ~/8Opt/tools/pilot
free -g | sed -n 2p; uptime
export SLICE=${SLICE:-opt8.slice} MEMBUDGET=${MEMBUDGET:-20} MEMJOB=${MEMJOB:-14G} MEMDEF=${MEMDEF:-3}
export MEMRULES=${MEMRULES:-'^Direct8\.Cells\.(finite_d16|extension_d16|extension_d18)\w*\.Leaf=10;^Direct8\.Cells\.finite_d14\w*\.Leaf=7;^Direct8\.Cells\.\w+\.Leaf=4.5'}
L=~/8Opt/cells/logs
(ROOT=~/8Opt/amal SELF=1 /usr/bin/time -v -o $L/rebuild${RUN_A}1.time python3 rebuild.py Direct8.Full build$RUN_A $J > $L/rebuild${RUN_A}1.log 2>&1 || echo "REBUILD $RUN_A FAILED") &
(ROOT=~/8Opt/amalG SELF=1 /usr/bin/time -v -o $L/rebuild${RUN_B}1.time python3 rebuild.py Direct8.Full build$RUN_B $J > $L/rebuild${RUN_B}1.log 2>&1 || echo "REBUILD $RUN_B FAILED") &
wait
for R in $RUN_A $RUN_B; do
  echo "== $R"; tail -1 $L/rebuild${R}1.log | cut -c1-200
  grep -E "Elapsed|User time|System time|Maximum resident" $L/rebuild${R}1.time
  grep "Direct8.Full " $L/rebuild${R}1.log | cut -c1-200
done
uptime
cd ~/8Opt/amal/pilot
cp ~/8Opt/pilot/Direct8/StmtHashFull.lean Direct8/StmtHashFull.lean
export PATH=$HOME/.elan/bin:$PATH
LP=$HOME/8Opt/amal/pilot/build$RUN_A
for p in $HOME/8Opt/baseline/.lake/packages/*; do LP=$LP:$p/.lake/build/lib/lean; done
LEAN_PATH=$LP systemd-run --user --scope -q --slice=$SLICE -p MemoryMax=20G lean Direct8/StmtHashFull.lean 2>&1 | tail -3
diff <(sort stmt_hash.txt) <(sort ~/8Opt/cells/scratch/stmt_hash_small.txt) && echo "S>=0 STATEMENT SAME"
diff <(sort stmt_hash_full.txt) <(sort ~/8Opt/cells/scratch/stmt_hash_full_pub.txt) && echo "S>-2 STATEMENT SAME AS PUBLISHED"
