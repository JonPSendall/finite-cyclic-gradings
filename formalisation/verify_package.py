from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
records=json.loads((root/'MANIFEST.json').read_text())['files']
for r in records:
    p=root/r['path']
    assert p.is_file() and p.stat().st_size==r['bytes'],r['path']
    with p.open('rb') as f: assert hashlib.file_digest(f,'sha256').hexdigest()==r['sha256'],r['path']
print(f'{len(records)}/{len(records)} file hashes PASS')
