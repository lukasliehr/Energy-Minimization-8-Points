#!/bin/bash
# Timed clean build of the theorem for every s > -2 from the amalgamated tree, then both statement hashes.
#   RUN=H JOBS=14 final_full.sh        (build directory amal/pilot/build$RUN, logs cells/logs/rebuild${RUN}1.*)
# Since 2026-12-14 inside the slice opt8.slice (at most 46 GiB, 16 CPUs; see tools/pilot/jobmem.py) with the
# memory-aware start of the modules: estimates from MEMTAB (logs of earlier builds), rules for the cells.
set -e
RUN=${RUN:-H}
cd ~/8Opt/tools/pilot
free -g | sed -n 2p; uptime
export SLICE=${SLICE:-opt8.slice} MEMBUDGET=${MEMBUDGET:-40} MEMJOB=${MEMJOB:-14G} MEMDEF=${MEMDEF:-3}
export MEMRULES=${MEMRULES:-'^Direct8\.Cells\.(finite_d16|extension_d16|extension_d18)\w*\.Leaf=10;^Direct8\.Cells\.finite_d14\w*\.Leaf=7;^Direct8\.Cells\.\w+\.Leaf=4.5'}
ROOT=~/8Opt/amal SELF=1 /usr/bin/time -v -o ~/8Opt/cells/logs/rebuild${RUN}1.time python3 rebuild.py Direct8.Full build$RUN ${JOBS:-14} > ~/8Opt/cells/logs/rebuild${RUN}1.log 2>&1 || echo "REBUILD FAILED"
tail -2 ~/8Opt/cells/logs/rebuild${RUN}1.log | cut -c1-200
grep -E "Elapsed|User time|System time|Maximum resident" ~/8Opt/cells/logs/rebuild${RUN}1.time
grep "Direct8.Full " ~/8Opt/cells/logs/rebuild${RUN}1.log | cut -c1-200
uptime
cd ~/8Opt/amal/pilot
cp ~/8Opt/pilot/Direct8/StmtHashFull.lean Direct8/StmtHashFull.lean
export PATH=$HOME/.elan/bin:$PATH
LP=$HOME/8Opt/amal/pilot/build$RUN
for p in $HOME/8Opt/baseline/.lake/packages/*; do LP=$LP:$p/.lake/build/lib/lean; done
LEAN_PATH=$LP systemd-run --user --scope -q --slice=$SLICE -p MemoryMax=20G lean Direct8/StmtHashFull.lean 2>&1 | tail -3
diff <(sort stmt_hash.txt) <(sort ~/8Opt/cells/scratch/stmt_hash_small.txt) && echo "S>=0 STATEMENT SAME"
diff <(sort stmt_hash_full.txt) <(sort ~/8Opt/cells/scratch/stmt_hash_full_pub.txt) && echo "S>-2 STATEMENT SAME AS PUBLISHED"
