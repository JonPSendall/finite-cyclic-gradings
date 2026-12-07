from pathlib import Path
import json,re,sys
root=Path(__file__).resolve().parent
expected={x['declaration']:set(x['fresh_axioms']) for x in json.loads((root/'evidence/AXIOM_COMPARISON_327.json').read_text())}
expected.update({k:set(v) for k,v in json.loads((root/'evidence/V8_AXIOMS_9.json').read_text()).items()})
found={}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]",Path(sys.argv[1]).read_text()):
    found[m[1]]={s.strip() for s in m[2].split(',') if s.strip()}
for m in re.finditer(r"'([^']+)' does not depend on any axioms",Path(sys.argv[1]).read_text()):found[m[1]]=set()
assert expected==found,{'missing':sorted(expected.keys()-found.keys()),'unexpected':sorted(found.keys()-expected.keys()),'mismatch':sorted(k for k in expected.keys()&found.keys() if expected[k]!=found[k])}
print(f'{len(found)} exact axiom sets match recorded results')
