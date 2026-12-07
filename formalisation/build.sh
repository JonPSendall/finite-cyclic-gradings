#!/bin/bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT/project"
command -v lake >/dev/null; command -v lean >/dev/null; command -v git >/dev/null; command -v python3 >/dev/null
python3 "$ROOT/verify_package.py"
lean --version
# Uses the retained upstream Lake manifest; do not run lake update.
lake --no-cache build
python3 - <<'PIN'
import json, subprocess, pathlib
for p in json.load(open('lake-manifest.json'))['packages']:
    q=pathlib.Path('.lake/packages')/p['name']
    got=subprocess.check_output(['git','-C',str(q),'rev-parse','HEAD'],text=True).strip()
    assert got==p['rev'],(p['name'],got,p['rev'])
print('Dependency pins: PASS')
PIN
mkdir -p "$ROOT/build_objects"
while IFS= read -r m; do
    lake env /bin/bash -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; exec lean --root="$2" -o "$1/$3.olean" "$2/$3.lean"' _ "$ROOT/build_objects" "$ROOT/project" "$m"
done < "$ROOT/module_order.txt"
lake env /bin/bash -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; exec lean "$2"' _ "$ROOT/build_objects" "$ROOT/audit_targets.lean" > "$ROOT/fresh_axioms.log"
lake env /bin/bash -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; exec lean "$2"' _ "$ROOT/build_objects" "$ROOT/check_targets.lean" > "$ROOT/fresh_types.log"
python3 "$ROOT/compare_axioms.py" "$ROOT/fresh_axioms.log"
echo 'Source build and 336-target axiom comparison: PASS'
