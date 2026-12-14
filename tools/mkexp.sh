#!/bin/bash
# Make experiment trees ~/8Opt/exp<N> for tools/pilot/tune.py from the template ~/8Opt/exp: copies of the
# modules of the checker with their build `buildX` (no Mathlib, about 100 MB), links to the baseline and to the
# tables of the cells. The proof tree ~/8Opt/pilot is not touched.
#   usage: mkexp.sh <N> [<N> …]        then: ROOT=~/8Opt/exp<N> python3 tools/pilot/tune.py <part> <variant> …
set -e
for i in "$@"; do
  d=$HOME/8Opt/exp$i
  if [ -e "$d" ]; then echo "$d exists"; continue; fi
  mkdir -p "$d/cells"
  cp -r "$HOME/8Opt/exp/pilot" "$d/pilot"
  rm -rf "$d"/pilot/Direct8/Cells/*_p*of*
  ln -sfn "$HOME/8Opt/baseline" "$d/baseline"
  ln -sfn "$HOME/8Opt/cells/tab" "$d/cells/tab"
  sed -i "s#8Opt/exp/pilot#8Opt/exp$i/pilot#" "$d/pilot/lean.sh"
  echo "made $d"
done
