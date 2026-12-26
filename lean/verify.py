"""Replay in a separate, initially empty directory using Lean and mathlib 4.19.0."""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
from argparse import ArgumentParser
import json, os, re, shutil, subprocess
root = Path(__file__).resolve().parent
m = json.loads((root/'manifest.json').read_text('utf8'))
p = ArgumentParser(description=__doc__)
p.add_argument('--lean',default='lean')
p.add_argument('--jobs',type=int,default=1)
p.add_argument('--hashes',action='store_true',help='Check digests, order and saved audits without starting Lean.')
p.add_argument('--kernel',action='store_true',help='Run an additional kernel replay after compiling the modules.')
a = p.parse_args()
seen = set()
for item in m['modules']:
    n = item['module']
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',n): raise ValueError(n)
    f = root/(n+'.lean')
    if sha256(f.read_bytes()).hexdigest() != item['sha256']: raise ValueError(f)
    missing = [x for x in item['imports'] if not x.startswith(('Mathlib','Std','Aesop','Batteries','Qq','Lean')) and x not in seen]
    if missing: raise ValueError((n,missing))
    seen.add(n)
print('Source digests and order checked for',len(seen),'modules',flush=True)
trace = json.loads((root/'checks.json').read_text('utf8'))
assert trace['prefix'] == 534
assert [x['module'] for x in trace['added']] == [x['module'] for x in m['modules'][trace['prefix']:]]
for r,item in zip(trace['added'],m['modules'][trace['prefix']:]):
    n = item['module']
    assert r['source_sha256'] == item['sha256'], n
    data = (root/(n+'.log')).read_bytes() if n in m['audit'] else b''
    assert len(data)==r['output_bytes'] and sha256(data).hexdigest()==r['output_sha256'], n
    if 'run' in r:
        run=r['run']
        assert run['module']==n and run['sha256']==item['sha256'] and run['status']==0,n
        assert run['output_sha256']==r['output_sha256'],n
        assert run['argv']==['-j','1','-DwarningAsError=true','-o',n+'.olean',n+'.lean'],n
declarations=set()
for n in m['audit']:
    recorded=(root/(n+'.log')).read_text('utf8')
    statements=re.findall(r'^#print axioms (\S+)',(root/(n+'.lean')).read_text('utf8'),re.M)
    assert statements and 'error:' not in recorded and 'warning:' not in recorded,n
    for d in statements:
        found=re.search(re.escape("'"+d+"' depends on axioms: ")+r'\[([^]]*)\]',recorded)
        assert found and set(found[1].split(', '))<={'propext','Classical.choice','Quot.sound'},d
        declarations.add(d)
print('Saved dependency audit:',len(declarations),'different declarations;',len(trace['added']),'additional module records',flush=True)
if a.hashes: raise SystemExit(0)
exe = shutil.which(a.lean) or str(Path(a.lean).resolve())
version = subprocess.check_output([exe,'--version'],text=True).strip()
if not re.search(r'\b4\.19\.0\b', version): raise RuntimeError('Expected Lean 4.19.0. Found '+version)
print(version,flush=True)
with TemporaryDirectory(prefix='lean98-') as tmp:
    initial = [str(Path(s).resolve()) for s in os.environ.get('LEAN_PATH','').split(os.pathsep) if s]
    env = dict(os.environ,LEAN_PATH=os.pathsep.join([tmp]+initial))
    for j,item in enumerate(m['modules'],1):
        n = item['module']
        src=n+'.lean'
        shutil.copyfile(root/src,Path(tmp)/src)
        print(f'[{j}/{len(seen)}] {src}',flush=True)
        cmd=[exe,'-j',str(a.jobs),'-DwarningAsError=true','-o',n+'.olean',src]
        r=subprocess.run(cmd,cwd=tmp,env=env,capture_output=True)
        t=(r.stdout+r.stderr).decode('utf8','replace').replace('\r','')
        if t: print(t,flush=True)
        r.check_returncode()
        if n in m['audit']:
            statements=re.findall(r'^#print axioms (\S+)',(root/src).read_text('utf8'),re.M)
            for d in statements:
                found=re.search(re.escape("'"+d+"' depends on axioms: ")+r'\[([^]]*)\]',t)
                if not found or not set(found[1].split(', '))<={'propext','Classical.choice','Quot.sound'}:
                    raise ValueError('Unexpected dependencies: '+d)
    if a.kernel:
        import kernel
        kernel.run(root,Path(tmp),exe)
print('Checked all modules and dependency audits.')
