"""Small independent reference checks. Not part of the polynomial algorithm."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb, factorial, prod
import json

from interface import LIVE, OPS, merge, run
from pathcount import count_paths, coefficients, forced, pairings, validate, decimal
from first_check import partitions, paths

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def interpret(tree):
    """Rebuild edges by testing each leaf pair at its lowest common ancestor.

    A leaf is exposed to an ancestor iff no right attachment along the way
    forgets it. No state or production transition is used to obtain the graph.
    """
    paths_to_leaves = {}
    op_at = {}
    nodes = []
    subtrees = []

    def go(t, prefix):
        if type(t) is int:
            paths_to_leaves[t] = prefix
            node = t
        else:
            op, a, b = t
            op_at[prefix] = op
            node = [op, go(a,prefix+'0'), go(b,prefix+'1')]
        nodes.append(node)
        subtrees.append(t)
        return len(nodes)-1

    go(tree,'')
    def exposed(path, depth):
        return all(path[i]=='0' or op_at[path[:i]]!='A'
                   for i in range(depth,len(path)))
    frontier = {v for v,p in paths_to_leaves.items() if exposed(p,0)}
    edges = set()
    for a,b in combinations(sorted(paths_to_leaves),2):
        p,q = paths_to_leaves[a],paths_to_leaves[b]
        i = next(i for i,(x,y) in enumerate(zip(p,q)) if x!=y)
        if op_at[p[:i]] != 'U' and exposed(p,i+1) and exposed(q,i+1):
            edges.add((a,b))
    return sorted(paths_to_leaves), edges, frontier, nodes, subtrees


def state(subset, edges, frontier):
    """Read component and degree conditions directly from the induced graph."""
    if not subset:
        return 'E'
    adj = {v:set() for v in subset}
    for i,j in edges:
        if i in subset and j in subset:
            adj[i].add(j)
            adj[j].add(i)
    parts = []
    todo = set(subset)
    while todo:
        comp = {todo.pop()}
        stack = list(comp)
        while stack:
            v = stack.pop()
            for w in adj[v] & todo:
                todo.remove(w)
                comp.add(w)
                stack.append(w)
        if (sum(len(adj[v]) for v in comp) != 2*(len(comp)-1)
                or any(len(adj[v])>2 for v in comp)):
            return 'X'
        marked = comp & frontier
        if len(marked)==1 and len(adj[next(iter(marked))]) <= 1:
            parts.append('S' if len(comp)==1 else 'P')
        else:
            parts.append('F')
    if len(parts)==1:
        return parts[0]
    return 'D' if len(parts)==2 and 'F' not in parts else 'X'


def subsets(vertices):
    return (frozenset(x) for k in range(len(vertices)+1)
            for x in combinations(vertices,k))


def representative(q, off):
    v = off
    if q in 'ES':
        return v, ({v} if q=='S' else set())
    if q=='X':
        return ('U',v,('U',v+1,v+2)), {v,v+1,v+2}
    return ({'P':'A','D':'U','F':'J'}[q],v,v+1), {v,v+1}


def verify_states():
    tables = {}
    for op in OPS:
        law = {}
        for a,b in product(LIVE+'X',repeat=2):
            left,x = representative(a,0)
            right,y = representative(b,3)
            _,edges,frontier,_,_ = interpret((op,left,right))
            expected = state(x | y,edges,frontier)
            assert merge(op,a,b) == expected, (op,a,b,expected)
            if expected != 'X':
                law[LIVE.index(a),LIVE.index(b)] = LIVE.index(expected)
        tables[op] = law
    print('direct state representatives: 108/108, live', [len(tables[o]) for o in OPS])
    return tables


def hist(vec):
    return tuple(vec.count(i) for i in range(5))


def verify_pairings(tables):
    checked = labelled = 0
    for op, law in tables.items():
        pairs = [(x,y,z) for (x,y),z in law.items()]
        for h in range(5):
            by_words = defaultdict(Counter)
            for row in product(pairs,repeat=h):
                a = hist(tuple(v[0] for v in row))
                b = hist(tuple(v[1] for v in row))
                out = tuple(v[2] for v in row)
                by_words[a,b][out] += 1
                labelled += 1
            hs = sorted({hist(v) for v in product(range(5),repeat=h)})
            for a,b in product(hs, repeat=2):
                actual = dict(pairings(op,a,b))
                seen = Counter()
                for word, multiplicity in by_words[a,b].items():
                    p = hist(word)
                    assert actual[p]==multiplicity, (op,a,b,p,actual,multiplicity)
                    seen[p] += 1
                assert set(seen) == set(actual)
                for p,nwords in seen.items():
                    assert nwords*prod(map(factorial,p)) == factorial(h)
                checked += 1
    print('pairing counts h=0..4: margin pairs',checked,'live word pairs',labelled)


def verify_weights():
    got = {(k,a,b):w for a,b,terms in coefficients(8) for k,w in terms}
    want = Counter()
    num = 0
    for k in range(9):
        for partition in partitions(k):
            sizes = list(map(len,partition))
            a = sizes.count(1)
            b = len(sizes)-a
            want[k,a,b] += prod((-1)**(r-1)*factorial(r-1) for r in sizes)
            num += 1
        assert sum(abs(v) for (m,_,_),v in want.items() if m==k) == factorial(k)
    assert got == dict(want)
    print('partition inversion through k=8:',num,'partitions,',len(got),'weights')


def trichotomy(family, n, heavy_from):
    # Direct coverage via bit operations. Repetition is allowed in forced tuples.
    once_or_more = twice_or_more = 0
    for t,m in enumerate(family):
        twice_or_more |= (once_or_more & m) if t < heavy_from else m
        once_or_more |= m
    assert once_or_more < 1 << n
    return once_or_more.bit_count(), (once_or_more ^ twice_or_more).bit_count()


def direct_family_counts(masks,n):
    answer = Counter()
    for k in range(n+1):
        for choice in combinations(masks,k):
            u,s = trichotomy(choice,n,k)
            answer[k,u,s] += 1
    return answer


def all_expr(off,n):
    if n==1:
        yield off
        return
    for m in range(1,n):
        for left in all_expr(off,m):
            for right in all_expr(off+m,n-m):
                for op in OPS:
                    yield op,left,right


def test_tree(tree, test_forced):
    vs, edges, frontier, nodes, _ = interpret(tree)
    n = len(vs)
    assert vs == list(range(n))
    reference = paths(n, edges)
    for x in subsets(vs):
        expected = state(x, edges, frontier)
        assert run(tree,x)==expected, (tree,x,expected)
        assert (expected in ('F','S','P')) == (x in reference)
    masks = sorted(sum(1<<v for v in x) for x in reference)
    want = direct_family_counts(masks,n)
    tested = 0
    def check_forced(a,b,table):
        nonlocal tested
        if not test_forced:
            return
        raw = Counter(trichotomy(t,n,a) for t in product(masks,repeat=a+b))
        assert raw==table, (tree,a,b,raw,table)
        tested += 1
    ans = count_paths(n,sorted(edges),nodes,check_forced)
    expected_keys = {(k,u,s) for k in range(n+1) for u in range(n+1) for s in range(u+1)}
    assert set(ans)==expected_keys
    assert all(val==want[key] for key,val in ans.items()), (tree,ans,want)
    for k in range(n+1):
        assert sum(v for key,v in ans.items() if key[0]==k)==comb(len(masks),k)
    return len(ans),tested,ans,edges


def check_intermediate(tree,a,b):
    *_,nodes,subtrees = interpret(tree)
    n = (len(nodes)+1)//2
    raw_count = 0
    def observe(t,table):
        nonlocal raw_count
        vertices, edges, frontier, _, _ = interpret(subtrees[t])
        options = []
        for x in subsets(vertices):
            q = state(x,edges,frontier)
            if q!='X':
                options.append((LIVE.index(q), sum(1<<v for v in x)))
        expected = defaultdict(Counter)
        for choice in product(options,repeat=a+b):
            vec = tuple(v for v,_ in choice)
            p,q = hist(vec[:a]),hist(vec[a:])
            key = trichotomy([m for _,m in choice],n,a)
            expected[vec][key] += 1
            raw_count += 1
        words = Counter()
        for vec,poly in expected.items():
            p,q = hist(vec[:a]),hist(vec[a:])
            assert table[p,q]==poly,(t,p,q,poly,table.get((p,q)))
            words[p,q] += 1
        assert words.keys()==table.keys()
        assert all(num*prod(map(factorial,p+q))==factorial(a)*factorial(b)
                   for (p,q),num in words.items())
    forced(nodes,a,b,observe)
    print('internal direct assignments',n,a,b,len(nodes),'nodes',raw_count,'assignments')


def verify_cases():
    digest = sha256()
    expressions=outputs=forced_tables=0
    for n in range(1,5):
        per_graph = {}
        for expr in all_expr(0,n):
            cells,m,table,edges = test_tree(expr,True)
            assert per_graph.setdefault(tuple(sorted(edges)),table)==table
            expressions += 1
            outputs += cells
            forced_tables += m
            digest.update(str(sorted(table.items())).encode())
        print('ordered trees n',n,'distinct labelled edge sets encountered',len(per_graph))
    print('exhaustive expressions',expressions,'output cells',outputs,
          'forced tables',forced_tables,'sha256',digest.hexdigest())
    def fold(op,labels):
        head,*tail = labels
        for v in tail:
            head = (op,head,v)
        return head
    both_arms = ('J',('U',('A',1,0),('A',3,4)),2)
    cases = {
        'P5-two-arms':both_arms,
        'P5-forget-both':('A',2,('U',('A',1,0),('A',3,4))),
        'P5-chain':('A',0,('A',1,('A',2,('A',3,4)))),
        'star':('J',0,fold('U',range(1,5))),
        'C4+isolates':('U',('J',('U',0,2),('U',1,3)),('U',4,5)),
        'K2+isolates':('U',('J',0,1),fold('U',range(2,6))),
        'two-P3':('U',('J',('U',0,2),1),('J',4,('U',3,5))),
        'edgeless':fold('U',range(6)),
        'K6':fold('J',range(6)),
    }
    same = []
    for name,tree in cases.items():
        cells,_,table,edges = test_tree(tree,False)
        n = max(k for k,_,_ in table)
        if name.startswith('P5'):
            same.append((table,edges))
        if name=='edgeless':
            assert all(v==(comb(n,k) if s==u==k else 0) for (k,u,s),v in table.items())
        if name=='K2+isolates':
            assert forced(interpret(tree)[3],0,2)==Counter({(1,0):6,(2,0):35,(3,0):8})
        cover = min(k for (k,u,s),v in table.items() if u==n and v)
        part = min(k for (k,u,s),v in table.items() if u==s==n and v)
        if name=='star':
            assert (cover,part)==(2,3)
        print(name, 'cells',cells,'families',sum(table.values()),'minima',cover,part)
    assert same[0]==same[1]==same[2]
    check_intermediate(both_arms,2,1)
    check_intermediate(('A',2,('U',('A',1,0),('A',3,4))),1,2)
    check_intermediate(('A',('U',0,2),('A',1,3)),2,2)


def invalid_cases():
    cases = [
        (0,[],[]),
        (1,[(0,0)],[0]),
        (2,[],[0,0,['U',0,1]]),
        (2,[(0,1)],[0,1,['U',0,1]]),
        (2,[],[0,1,['A',0,1]]),
        (2,[(0,1),(1,0)],[0,1,['J',0,1]]),
        (2,[],[0,1,['U',1,1]]),
        (3,[(0,1),(1,2)],[0,1,['A',0,1],2,['J',2,3]]),
        (3,[],[0,1,['U',0,1],2,['U',0,3]]),
    ]
    for sample in cases:
        try:
            validate(*sample)
        except ValueError:
            continue
        raise AssertionError(('invalid input accepted',sample))
    assert decimal(10**5000+7)=='1'+'0'*4999+'7'
    print('invalid cases rejected',len(cases),'decimal 5001 digits OK')


if __name__ == '__main__':
    verify_pairings(verify_states())
    verify_weights()
    verify_cases()
    invalid_cases()
    print('PASS')
