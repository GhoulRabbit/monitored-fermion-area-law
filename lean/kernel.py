"""Replay the declarations from Lean 4.19.0 object files, in dependency order.
Use verify.py --kernel to create the objects in a fresh directory first.
The object files must be from a trusted build of these sources.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import os, json, subprocess, shutil, sys
script = "import Lean\nimport Lean.Replay\n\nopen Lean\n\ndef main (args : List String) : IO Unit := do\n  let [importFile, moduleList] := args | throw <| IO.userError \"Expected imports and modules\"\n  initSearchPath (← findSysroot)\n  let imports := (← IO.FS.lines importFile).map fun s => ({ module := s.trim.toName } : Import)\n  let mut env ← importModules imports {} 0\n  IO.println s!\"Imported {imports.size} external roots\"\n  let mut total := 0\n  let mut skipped := 0\n  let mut dup := 0\n  let mut count := 0\n  for file in (← IO.FS.lines moduleList) do\n    let (m, _region) ← readModuleData file.trim\n    let mut batch : Std.HashMap Name ConstantInfo := {}\n    let mut n := 0\n    let mut d := 0\n    for ci in m.constants do\n      if ci.isUnsafe || ci.isPartial then\n        skipped := skipped + 1\n        continue\n      if let .axiomInfo _ := ci then\n        throw <| IO.userError s!\"New axiom {ci.name} in {file}\"\n      if let some old := env.find? ci.name then\n        if old.type != ci.type || old.levelParams != ci.levelParams then\n          throw <| IO.userError s!\"Duplicate type conflict {ci.name} in {file}\"\n        if old.value? true != ci.value? true then\n          throw <| IO.userError s!\"Duplicate value conflict {ci.name} in {file}\"\n        d := d+1\n        continue\n      batch := batch.insert ci.name ci\n      n := n+1\n    try\n      env ← Environment.replay batch env\n    catch ex =>\n      IO.eprintln s!\"REJECTED {file}: {ex}\"\n      throw ex\n    for (nm, _) in batch do\n      unless (env.find? nm).isSome do throw <| IO.userError s!\"Replay omitted {nm}\"\n    total := total+n\n    dup := dup+d\n    count := count+1\n    IO.println s!\"PASS {count} {(System.FilePath.mk file.trim).fileName.getD file} {n} {d}\"\n    if count % 10 == 0 then (← IO.getStdout).flush\n  IO.println s!\"REPLAY_OK modules {count} declarations {total} exact_duplicates {dup} unsafe_or_partial {skipped}\"\n"
def run(folder, objects, lean):
    modules = json.loads((folder / 'manifest.json').read_text('utf8'))['modules']
    assert len(modules)==600
    local = {e['module'] for e in modules}
    prior = set()
    groups = [0,500,534,567,573,578,600]
    search = [str(objects.resolve())] + [str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(search))
    for e in modules:
        name=e['module']
        if sha256((folder/(name+'.lean')).read_bytes()).hexdigest()!=e['sha256']: raise ValueError(name)
        if not (objects/(name+'.olean')).is_file(): raise ValueError(name)
        if {u for u in e['imports'] if u in local} - prior: raise ValueError(name+' order')
        prior.add(name)
    with TemporaryDirectory(prefix='replay-') as temp:
        d=Path(temp)
        (d/'Replay.lean').write_text(script,encoding='utf8')
        def put(filename,lines):
            (d/filename).write_text('\n'.join(lines)+'\n',encoding='utf8')
        for first,end in zip(groups,groups[1:]):
            selected = modules[first:end]
            internal = {e['module'] for e in selected}
            imports = sorted({u for e in selected for u in e['imports'] if u not in internal} | {'Init'})
            paths = [(objects/(e['module']+'.olean')).resolve() for e in selected]
            put('imports.txt',imports)
            put('modules.txt',map(str,paths))
            print('GROUP',first+1,end,flush=True)
            r=subprocess.run([lean,'-j','1','-DwarningAsError=true','--run','Replay.lean','imports.txt','modules.txt'],cwd=d,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log=r.stdout.decode('utf8','replace').replace('\r','')
            print(log,end='',flush=True)
            r.check_returncode()
            if 'PANIC' in log or 'REJECTED' in log or f'REPLAY_OK modules {len(selected)} ' not in log: raise RuntimeError('replay failed')
            if [l.split()[2] for l in log.splitlines() if l.startswith('PASS ')] != [p.name for p in paths]: raise RuntimeError('unexpected order')
    print('All',len(modules),'modules replayed.',flush=True)
if __name__=='__main__':
    run(Path(__file__).resolve().parent,Path(sys.argv[1]),shutil.which(sys.argv[2]) if len(sys.argv)>2 else 'lean')
