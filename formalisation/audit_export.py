from pathlib import Path
import json,sys
root=Path(__file__).resolve().parent
expected=json.loads((root/'evidence/EXTENDED_COVERAGE.json').read_text())
path=Path(sys.argv[1]) if len(sys.argv)>1 else root/'evidence/EXTENDED_336.ndjson'
names={0:''}; found={}; axioms=set(); records=0
def register(kind,declaration):
    name=names[declaration['name']]
    if kind=='axiom': axioms.add(name)
    if name in expected['targets']:
        assert name not in found,name
        found[name]=kind
with path.open() as f:
    for line in f:
        row=json.loads(line);records+=1
        if records==1:
            assert row['meta']['format']['version']=='3.1.0'
            assert row['meta']['lean']['githash']=='5045d0056413266e57c625dcd7c365b10e377c52'
        if 'in' in row:
            if 'str' in row: part=row['str'];value=part['str']
            else: part=row['num'];value=str(part['i'])
            prefix=names[part['pre']];names[row['in']]=(prefix+'.' if prefix else '')+value
        for kind in ('thm','def','opaque','axiom','quot'):
            if kind in row:register(kind,row[kind])
        if 'inductive' in row:
            for kind in ('types','ctors','recs'):
                for declaration in row['inductive'][kind]:register(kind,declaration)
assert found==expected['targets'],{'missing':sorted(set(expected['targets'])-set(found)),'extra':sorted(set(found)-set(expected['targets']))}
assert sorted(axioms)==expected['exported_axioms'],sorted(axioms)
print(f'{len(found)} designated declarations; {records:,} records; permitted axioms {sorted(axioms)}; coverage PASS (not a kernel check)')
