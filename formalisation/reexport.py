# Run after build.sh. Supply absolute path to compatible pinned lean4export binary.
from pathlib import Path
import json,subprocess,sys,os
root=Path(__file__).resolve().parent
s=json.loads((root/'evidence/export_selection.json').read_text())
args=['lake','--no-cache','env','/bin/bash','-c','export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; shift; exec "$@"','_',str(root/'build_objects'),str(Path(sys.argv[1]).resolve()),*s['modules'],'--',*s['declarations']]
with (root/'fresh_export.ndjson').open('wb') as f: subprocess.run(args,cwd=root/'project',stdout=f,check=True)
print('Fresh export produced; compare coverage, types and axioms, then run compatible independent checker. Byte identity across different builds is not assumed.')
