from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from replay import *
def census():
 base,folder=map(lambda x:P(x).resolve(),sys.argv[1:])
 data=json.loads((base/'run.json').read_text())
 S=P(__file__).resolve().parent
 sid,mods,g=source(S)
 need(sid==data['S'] and data['status']=='BUILD_REPLAY_TEST_PASS','wrong input')
 env,deps,bins=setup(S,base,P(data['packageRoot']),P(data['toolchain']))
 need((env,deps,bins)==(data['env'],data['dependencies'],data['compiler']),'drift')
 for f,h in data['files'].items():need(sha(base/f)==h,f)
 folder.mkdir(mode=0o700)
 env['TMPDIR']=str(folder)
 script=P('census.lean.in').read_text().replace('TARGETS',json.dumps(g['order']))
 (folder/'census.lean.txt').write_text(script)
 r=sp.run(['lean','-j1','-DwarningAsError=true','--stdin'],input=script,cwd=base,env=env,text=True,capture_output=True)
 (folder/'stdout.jsonl').write_text(r.stdout)
 (folder/'stderr.log').write_text(r.stderr)
 need(r.returncode==0,r.stderr[-800:]+r.stdout[:800]+r.stdout[-800:])
 rows=[json.loads(l) for l in r.stdout.splitlines()]
 modules={m[1]:(m[2],m[3]) for m in rows if m[0]=='module'}
 need(set(g['order'])<=set(modules),'missing module')
 # Use the imported data of the five project roots; Lean itself is also loaded by the audit.
 closure=set()
 def visit(m):
  if m in closure:return
  closure.add(m)
  for dep in modules[m][1]:visit(dep)
 for m in g['roots']:visit(m)
 paths=[P(p) for p in env['LEAN_PATH'].split(':')]+[P(data['toolchain'])/'lib/lean']
 def digest(p):
  with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
 imported={}
 for m in sorted(closure):
  f=m.replace('.','/')+'.olean'
  hits=[d/f for d in paths if (d/f).is_file()]
  need(len(hits)==1,m+str(hits))
  p=hits[0]
  parts=[p]+[P(str(p)+suffix) for suffix in ('.server','.private') if P(str(p)+suffix).exists()]
  imported[m]={'path':str(p),'files':{q.name:digest(q) for q in parts},'imports':modules[m][1],'constants':modules[m][0]}
  if m in g['order']:need(p.parent==base and imported[m]['files'][p.name]==data['files'][p.name],m)
 (folder/'imports.json').write_text(json.dumps(imported,indent=2,sort_keys=True)+'\n')
 print('PASS',now(),'modules',len(closure),'constants',sum(modules[k][0] for k in g['order']),'S',sid,'V',sha(base/'run.json'))
if __name__=='__main__':census()
