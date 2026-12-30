#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

echo 'Running planted failures and positive controls'
python3 calibration/verify.py --self-test
node calibration/reverse.mjs --self-test
python3 bounds/verify.py --self-test

# The calibration writes its own constants. Compare them in isolation.
cp calibration/verify.py "$tmp/"
python3 "$tmp/verify.py"
cmp calibration/constants.json "$tmp/constants.json"
python3 calibration/verify.py --witnesses | sort > "$tmp/python"
node calibration/reverse.mjs | sort > "$tmp/node"
cmp "$tmp/python" "$tmp/node"
test "$(wc -l < "$tmp/python")" -eq 3627
python3 - "$tmp/python" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
digest = sha256(Path(sys.argv[1]).read_bytes().rstrip(b"\n")).hexdigest()
if digest != "70c93b9bb9c6da93db51dc2377bd390198461be4bb8c34f9244cd4cbc0e2677f":
    sys.exit("Unexpected reverse test digest")
print("PASS 3627 matching reverse tests", digest)
PY

python3 bounds/verify.py --write-constants "$tmp/bounds.json"
cmp bounds/constants.json "$tmp/bounds.json"
python3 bounds/prefixes.py
python3 bounds/period5.py
