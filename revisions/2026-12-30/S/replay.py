"""S contains all original local Lean modules and tests."""
from pathlib import Path as P
import os,sys,json,subprocess as sp,time,datetime,hashlib,shutil,re,resource,tomllib
def need(v,msg):
 if not v:raise ValueError(msg)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def manifest(f):
 rows=f.read_text().splitlines()
 d={r[66:]:r[:64] for r in rows}
 need(len(d)==len(rows) and d and all(re.fullmatch('[0-9a-f]{64}  .+',r) for r in rows),str(f))
 return d
def source(S):
 files=manifest(S/'SHA256SUMS')
 need(all(not p.is_symlink() for p in S.rglob('*')),'link')
 need(set(files)=={str(p.relative_to(S)) for p in S.rglob('*') if p.is_file() and p!=S/'SHA256SUMS'},'S file set')
 for f,h in files.items(): need(sha(S/f)==h,f)
 L=S/'lean'; g=json.loads((S/'graph.json').read_text())
 mods=manifest(L/'sources.sha256')
 for f,h in manifest(S/'upstream.sha256').items():
  need(f=='lakefile.toml' or mods[f]==h,f)
 need({p.name for p in L.iterdir()}==set(mods)|{'sources.sha256'},'module set')
 for f,h in mods.items():need(sha(L/f)==h,f)
 need(g['order']==[f[:-5] for f in mods if f.endswith('.lean')]==tomllib.loads((L/'lakefile.toml').read_text())['lean_lib'][0]['roots'],'order')
 need(len(g['order'])==72 and set(g['local'])==set(g['order']),'module count')
 for i,m in enumerate(g['order']):
  im=re.findall('^import (\\S+)',(L/(m+'.lean')).read_text(),re.M)
  need([n for n in im if not n.startswith('Mathlib.')]==g['local'][m] and set(g['local'][m])<=set(g['order'][:i]),m)
 return sha(S/'SHA256SUMS'),mods,g
def setup(S,O,pkg,tc):
 env=dict(PATH=str(tc)+'/bin:/usr/bin:/bin',HOME=str(P.home()),LC_ALL='C.UTF-8',GIT_OPTIONAL_LOCKS='0',TMPDIR=str(O),
   LAKE_CACHE_DIR=str(O/'empty-cache'),LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1',RAYON_NUM_THREADS='1')
 bins={m:sha(tc/'bin'/m) for m in ('lean','leanchecker')}
 paths=[str(O)];deps={}
 for row in json.loads((S/'lean/lake-manifest.json').read_text())['packages']:
  name=row['name']; d=(pkg/name).resolve(strict=True)
  def git(*args):return sp.check_output(['git','-C',d,*args],text=True,env=env).strip()
  need(git('rev-parse','HEAD')==row['rev'] and not git('status','--porcelain','-uno'),name)
  lib=(d/'.lake/build/lib/lean').resolve()
  if lib.is_dir():paths.append(str(lib))
  else:need(name=='Cli',name)
  deps[name]=dict(rev=row['rev'],library=str(lib) if lib.is_dir() else None)
 need(len(deps)==9 and len(paths)==9,'package count')
 for d in paths[1:]+[str(tc/'lib/lean')]:
  for p in (S/'lean').glob('*.lean'):
   need(not (P(d)/(p.stem+'.olean')).exists() and not (P(d)/p.stem).is_dir(),'shadow '+p.name)
 env['LEAN_PATH']=os.pathsep.join(paths)
 return env,deps,bins
def main():
 pkg,tc,out=map(lambda f:P(f).resolve(),sys.argv[1:])
 S=P(__file__).resolve().parent
 sid,mods,g=source(S)
 out.mkdir(mode=0o700)
 (out/'empty-cache').mkdir()
 env,deps,bins=setup(S,out,pkg,tc)
 evidence=dict(start=now(),S=sid,runner=sha(P(__file__)),dependencies=deps,compiler=bins,toolchain=str(tc),packageRoot=str(pkg),env=env,actions=[],modules=[],negative={})
 print('START',sid,now(),flush=True)
 for f in mods:shutil.copyfile(S/'lean'/f,out/f)
 need(not list(out.rglob('*.olean*')) and not list((out/'empty-cache').iterdir()),'dirty')
 def run(cmd,log,stdin=None,errors=0):
  start=time.monotonic()
  r=sp.run(cmd,cwd=out,env=env,input=stdin,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
  (out/log).write_text(r.stdout)
  ev=dict(cmd=cmd,log=log,seconds=round(time.monotonic()-start,3),exit=r.returncode,utc=now())
  print(json.dumps(ev),flush=True)
  evidence['actions'].append(ev)
  if errors:
   need(r.returncode==1 and r.stdout.count('error:')==r.stdout.count('Tactic `decide` proved that the proposition')==r.stdout.count('is false')==errors,log+r.stdout[-1200:])
   evidence['negative'][log]=errors
  else:need(r.returncode==0 and 'sorryAx' not in r.stdout,log+r.stdout[-1400:])
  return r.stdout
 version=run(['lean','--version'],'version.log')
 need('version 4.33.1,' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version,'version')
 evidence['version']=version.strip()
 lean=['lean','-j1','-DwarningAsError=true']
 for m in g['order']:
  run(lean+['-o',m+'.olean',m+'.lean'],m+'.compile')
  txt=run(['leanchecker','-v',m],m+'.replay')
  need(txt.splitlines()==['replaying '+m],m)
  evidence['modules'].append(m)
 for p in sorted((S/'tests').glob('*.txt')):
  run(lean+['--stdin'],p.stem+'.test',p.read_text(),{'examples':5,'parent':1,'bits':4,'tree':1,'dead':1,'repeat':1}.get(p.stem,0))
 need(source(S)==(sid,mods,g) and setup(S,out,pkg,tc)==(env,deps,bins),'source or environment drift')
 need(all(sha(out/f)==h for f,h in mods.items()),'copied sources')
 evidence['files']={p.name:sha(p) for p in sorted(out.iterdir()) if p.is_file()}
 evidence.update(end=now(),status='BUILD_REPLAY_TEST_PASS',maxRSSKiB=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
 (out/'run.json').write_text(json.dumps(evidence,indent=2,sort_keys=True)+'\n')
 print('PASS',len(evidence['modules']),sid,flush=True)
if __name__=='__main__':main()
