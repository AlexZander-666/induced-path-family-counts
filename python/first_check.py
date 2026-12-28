"""Tiny controls only. Enumeration in this file is not the proposed algorithm."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, prod
from interface import merge, run, LIVE, ACCEPT, OPS, allowed


def paths(n, edges):
    # Direct definition from an ordering, with reversal collapsed by vertex set.
    edges = {frozenset(edge) for edge in edges}
    return {frozenset(p) for m in range(1, n+1) for p in permutations(range(n), m)
            if all((frozenset((p[i], p[j])) in edges) == (j == i+1)
                   for i, j in combinations(range(m), 2))}


def us(family, mult=None):
    total = Counter()
    for path, w in zip(family, [1]*len(family) if mult is None else mult):
        for v in path:
            total[v] += w
    return len(total), list(total.values()).count(1)


def partitions(k):
    if not k:
        yield ()
        return
    for old in partitions(k-1):
        yield old+((k-1,),)
        for i in range(len(old)):
            yield old[:i]+(old[i]+(k-1,),)+old[i+1:]


def bad_optional_closure(tree, chosen):
    # Single fault: let a path close by choice at any ancestor. Keep multiplicities.
    if isinstance(tree, int):
        result = Counter({'S' if tree in chosen else 'E':1})
    else:
        op, l, r = tree
        result = Counter()
        for a, c in bad_optional_closure(l, chosen).items():
            for b, d in bad_optional_closure(r, chosen).items():
                result[merge(op,a,b)] += c*d
    # Keep a port as is, or mark it closed. At the root count only marked paths.
    result['F'] += result['S']+result['P']
    return result


def main():
    for op in OPS:
        print(op, 'live cells',len(allowed(op)), 'rows/cols',LIVE+'X')
        for a in LIVE+'X':
            print(a, ''.join(merge(op,a,b) for b in LIVE+'X'))
    p3 = ('J', ('U', 0, 2), 1)
    tri = ('J', ('J', 0, 2), 1)
    for name, tree, edges, root in [
            ('P3',p3,[(0,1),(1,2)],'F'),('K3',tri,[(0,1),(1,2),(0,2)],'X')]:
        actual = paths(3, edges)
        classified = {frozenset(x) for d in range(4) for x in combinations(range(3), d)
                      if run(tree,x) in ACCEPT}
        assert actual == classified and len(actual) == 6
        assert run(tree, range(3)) == root
        sides = (frozenset((0,1)), frozenset((1,2)))
        assert set(sides) <= actual and us(sides)==(3,2)
        print(name, 'full', root, 'overlap', us(sides),
              'distinct pairs', sorted(Counter(map(us,combinations(actual,2))).items()))
    edge = paths(2, [(0,1)])
    distinct = Counter(map(us, combinations(edge,2)))
    multiset = Counter(map(us, combinations_with_replacement(edge,2)))
    assert (distinct[2,0],multiset[2,0]) == (0,1)
    print('K2 distinct/repetition at (2,0)',distinct[2,0],multiset[2,0])
    # Restrict both children to one chosen slot. Same state marginals.
    for left,right in [('ES','ES'),('ESS','EES')]:
        aligned = Counter()
        for l,r in product(sorted(set(permutations(left))),sorted(set(permutations(right)))):
            aligned[''.join(sorted(merge('J',x,y) for x,y in zip(l,r)))] += 1
        print('margins',left,right,'all label counts',sorted(aligned.items()))
        assert aligned == (Counter(EF=2,SS=2) if len(left)==2 else Counter(SSS=3,EFS=6))
    # A singleton retained as a port is also a root path, never a second choice.
    tree = ('U',('U',0,1),2)
    assert run(tree,{0})=='S'
    solo = {0}
    good_closure = int(run(tree,solo) in ACCEPT)
    bad_closure = bad_optional_closure(tree,solo)['F']
    assert (good_closure,bad_closure)==(1,3)
    forgot = ('A',2,('U',0,1))
    assert run(('J',forgot,3),{0,3})=='X'
    assert run(('J',('J',2,('U',0,1)),3),{0,3})=='F'
    assert run(('J',('J',forgot,3),4),{0,3})=='X'
    assert run(('A',2,('U',0,1)),{0})=='F'
    assert run(('A',2,('U',0,1)),{0,1})=='X'
    assert run(('A',2,('U',0,1)),{0,1,2})=='F'
    assert run(('A',0,1),{0,1})=='P'
    assert run(('A',('A',0,1),2),{0,1,2})=='F'
    print('one singleton in 3 levels: unique vs optional closures',good_closure,bad_closure)
    print('forget right S/D with empty left: F/X; D with selected centre: F')
    # k may be up to n, so pad the edge by four isolated vertices.
    six = paths(6, [(0,1)])
    counts = {}
    for mult in [(2,3),(3,2),(2,4),(3,3)]:
        counts[mult] = Counter(us(x,mult) for x in product(six,repeat=2))
        assert counts[mult] == Counter({(1,0):6,(2,0):35,(3,0):8})
        print('heavy',mult,sorted(counts[mult].items()))
    wrong = Counter(us(x,(2,3)) for x in permutations(six,2))
    assert wrong[2,0]==34 and wrong[1,0]==0
    print('premature distinct at (2,0)',wrong[2,0],'vs',counts[2,3][2,0])
    for k in (5,6):
        types = Counter(tuple(sorted(map(len,p))) for p in partitions(k)
                        if len(p)==2 and min(map(len,p))>=2)
        assert types == (Counter({(2,3):10}) if k==5 else Counter({(2,4):15,(3,3):10}))
        value = 0
        for t,num in sorted(types.items()):
            mu = prod((-1)**(r-1)*factorial(r-1) for r in t)
            value += num*mu
            print('type / occurrences / mu / total',t,num,mu,num*mu)
        assert value==(-20 if k==5 else 130)
    # A forced equality must cancel with an accidental equality before division.
    a = sum(us(x)==(2,0) for x in product(edge,repeat=2))
    b = sum(us((p,),(2,))==(2,0) for p in edge)
    assert a==b==1
    print('ordered K2 cell actual and premature deletion:',a-b,0-b)
    print('controls OK')


if __name__ == '__main__':
    main()
