#!/bin/bash
# usage: autoq2.sh <log name> <procs> <memcap> <cell> ...   the automatic pipeline with fewer processes (large degrees)
PY=$HOME/Lean4CAP-data/venv/bin/python
cd $HOME/8Opt/tools/pilot
log=$HOME/8Opt/cells/logs/$1.log; procs=$2; cap=$3; shift 3
for c in "$@"; do
  echo "##### $c start $(date +%T)" >> $log
  PROCS=$procs MEMCAP=$cap MEMGB=6 $PY auto.py $c 3 >> $log 2>&1
  echo "##### $c end $(date +%T)" >> $log
done
echo "##### queue finished $(date +%T)" >> $log
