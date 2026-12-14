#!/bin/bash
# usage: queue.sh <log name> <stages (quoted)> <cell> [<cell> ...]   runs the cells one after another
PY=$HOME/Lean4CAP-data/venv/bin/python
cd $HOME/8Opt/tools/pilot
log=$HOME/8Opt/cells/logs/$1.log; shift
stages=$1; shift
for c in "$@"; do
  mkdir -p $HOME/8Opt/cells/$c
  echo "##### $c start $(date +%T)" >> $log
  /usr/bin/time -f "$c: %e s wall, %M kB" systemd-run --user --scope -q -p MemoryMax=50G $PY cells.py run $c $stages > $HOME/8Opt/cells/$c/gen.log 2>&1
  echo "##### $c done $(date +%T) rc=$?" >> $log
  grep -h "witness of degree\|with the scaling\|failed\|Error\|selected\|residual of the Gram\|nodes [0-9]*:\|L(x):" $HOME/8Opt/cells/$c/gen.log >> $log
done
echo "##### queue finished $(date +%T)" >> $log
