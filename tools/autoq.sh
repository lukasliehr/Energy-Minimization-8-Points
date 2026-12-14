#!/bin/bash
# usage: autoq.sh <log name> <cell> ...   the automatic pipeline for the cells, one after another
PY=$HOME/Lean4CAP-data/venv/bin/python
cd $HOME/8Opt/tools/pilot
log=$HOME/8Opt/cells/logs/$1.log; shift
for c in "$@"; do
  echo "##### $c start $(date +%T)" >> $log
  MEMCAP=35G MEMGB=6 $PY auto.py $c 3 >> $log 2>&1
  echo "##### $c end $(date +%T)" >> $log
done
echo "##### queue finished $(date +%T)" >> $log
