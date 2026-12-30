#!/usr/bin/env bash
set -euo pipefail
ulimit -s 262144
export LEAN_NUM_THREADS=1
for file in Bounds/*.lean Challenge.lean Solution.lean; do
  mod=${file%.lean}
  mod=${mod//\//.}
  echo "Checking $mod"
  leanchecker --verbose "$mod"
  echo "PASS $mod"
done
