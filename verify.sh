#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C.UTF-8
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

audit=()
for version in v010 v020; do
  while read -r theorem; do
    audit+=(--theorem "$theorem")
  done < "scripts/lean/audit-$version.txt"
done
python3 scripts/lean_gate.py --root . --module Erdos411 \
  --module Erdos411.FirstRatio --module Erdos411.Slow \
  --theorem Erdos411.RisingArc.exponent_bound "${audit[@]}"

python3 checks/411_check.py --self-test
python3 checks/411_check.py
for name in search_cycles search_r2_egyptian; do
  cc -O2 "search/$name.c" -o "$tmp/$name"
  "$tmp/$name" --self-test
done
bash gate0/verify.sh
