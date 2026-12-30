from pathlib import Path as P
import csv,json,hashlib,sys,collections
def need(x,msg):
 if not x:raise ValueError(msg)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_bytes())
def normalized(folder):
 raw=read(folder/'imports.json')
 return {k:{s:v for s,v in rec.items() if s!='path'} for k,rec in raw.items()}
def main():
 S=P(__file__).resolve().parent
 B=P(sys.argv[1]).resolve()
 R=read(S/'reference.json')
 V=read(B/'build/run.json')
 need(V['status']=='BUILD_REPLAY_TEST_PASS' and V['S']==sha(S/'SHA256SUMS'),'input')
 need(V['compiler']==R['compiler'] and V['modules']==read(S/'graph.json')['order'],'compiler or modules')
 need(len(V['actions'])==157 and sum(V['negative'].values())==13,'action coverage')
 need(sha(B/'audit/stdout.jsonl')==R['inventory'],'inventory')
 need(normalized(B/'audit')==read(S/'imports.json'),'import closure')
 rows=[json.loads(l)for l in (B/'audit/stdout.jsonl').read_text().splitlines()]
 c=[r for r in rows if r[0]=='constant']
 d={(r[1],r[2]):r for r in c}
 need(len(c)==len(d)==2297 and len(set(r[2] for r in c))==2296,'constants')
 for r in c:
  need(r[3]!='axiom' and not (set(r[-1])-{'Classical.choice','propext','Quot.sound'}),'axiom')
 skips=[r for r in c if r[4] or r[5]]
 need(len(skips)==45 and all(x[2].endswith('._unsafe_rec') for x in skips),'replay exclusions')
 with (S/'explicit.tsv').open()as f: declared=list(csv.DictReader(f,delimiter='\t'))
 need(len(declared)==len({(x['module'],x['name']) for x in declared})==1041,'declarations')
 for x in declared:
  row=d[x['module'],x['name']]
  need(not row[4] and not row[5] and ','.join(sorted(row[-1]))==x['transitive_axioms'] and ' '.join(row[6].split())==x['type'],x['name'])
 print('PASS 72 modules, 1041 explicit declarations, 2297 records, 45 partial helpers excluded from kernel replay, 13 rejected controls')
if __name__=='__main__':main()
