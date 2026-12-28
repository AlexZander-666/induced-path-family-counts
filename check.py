"""Rebuild each local module and check every requested axiom report.
Usage: python3 -B check.py /path/to/packages /new/output/directory
Use binaries of Lean 4.33.1 on PATH. The packages directory must be prebuilt.
"""
from pathlib import Path
import sys, json, re, hashlib, shutil, os, subprocess, time
allowed={'Classical.choice','Quot.sound','propext'}
def check(raw,names):
    rows=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",raw,re.M)
    if len(names)!=len(set(names)) or [r[0] for r in rows]!=names or not names:
        raise ValueError('missing, extra or reordered declaration')
    for name,dep in rows:
        if set(x.strip() for x in dep.split(',') if x.strip())-allowed:
            raise ValueError('dependency outside allowlist for '+name)
    return len(rows)
def controls():
    s="'P' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n"
    check(s,['P'])
    for b in [s.replace('Quot.sound','sorryAx'),s.replace(']',''),'',s+s]:
        try:check(b,['P'])
        except ValueError:continue
        raise ValueError('accepted malformed axiom output')
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def main():
    controls()
    src=Path(__file__).resolve().parent/'lean'
    pkgs=Path(sys.argv[1]).resolve()
    out=Path(sys.argv[2]).resolve()
    out.mkdir(mode=0o700)
    raw=(src/'sources.sha256').read_text().splitlines()
    locks={line[66:]:line[:64] for line in raw}
    if {x.name for x in src.glob('*.lean')}!={k for k in locks if k.endswith('.lean')}:raise ValueError('incomplete sources')
    for k,v in locks.items():
        if sha(src/k)!=v:raise ValueError(k)
        shutil.copyfile(src/k,out/k)
    env=dict(os.environ,LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',GIT_OPTIONAL_LOCKS='0')
    paths=[str(out)]
    for p in json.loads((out/'lake-manifest.json').read_text())['packages']:
        d=pkgs/p['name']
        def git(*args):return subprocess.check_output(['git','-C',d,*args],text=True,env=env).strip()
        if git('rev-parse','HEAD')!=p['rev'] or git('status','--porcelain','--untracked-files=no'):
            raise ValueError('locked dependency mismatch '+p['name'])
        paths.append(str(d/'.lake/build/lib/lean'))
    env['LEAN_PATH']=os.pathsep.join(paths)
    def run(args,log,negative=False):
        t=time.monotonic()
        cmd=args
        if 'LEAN_REPLAY_LOCK' in env:cmd=['flock',env['LEAN_REPLAY_LOCK'],*args]
        r=subprocess.run(cmd,cwd=out,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (out/log).write_text(r.stdout)
        print(' '.join(args),r.returncode,round(time.monotonic()-t,3),flush=True)
        if (r.returncode!=0)!=negative:raise ValueError(log+': '+r.stdout[-500:])
        return r.stdout
    if 'version 4.33.1,' not in run(['lean','--version'],'version.log'):raise ValueError('Lean version')
    files=[k for k in locks if k.endswith('.lean')]
    for f in files:
        m=f[:-5]
        res=run(['lean','-j1','-DwarningAsError=true','-o',m+'.olean',f],m+'.compile')
        if f=='Audit.lean':
            names=re.findall(r'^#print axioms (\S+)$',(out/f).read_text(),re.M)
            print('axiom reports',check(res,names))
        replay=run(['leanchecker','-v',m],m+'.replay')
        if 'replaying '+m not in replay.splitlines():raise ValueError('module replay '+m)
    old=(out/'Control.lean').read_text()
    bad=old.replace('1) g = (2,2)','1) g = (2,0)')
    if bad==old:raise ValueError('mutation did not apply')
    (out/'Wrong.lean').write_text(bad)
    if 'is false' not in run(['lean','-j1','Wrong.lean'],'negative.log',True):raise ValueError('wrong failure')
    (out/'Wrong.lean').rename(out/'Wrong.lean.txt')
    if any(sha(out/k)!=v or sha(src/k)!=v for k,v in locks.items()):raise ValueError('changed source')
    print('PASS',len(files),'modules')
if __name__=='__main__':main()
