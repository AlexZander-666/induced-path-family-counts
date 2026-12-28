"""Uniform exact counting of sets of distinct induced paths.

Input JSON: n >= 1, edges as pairs in range(n), nodes in postorder (or any
bottom-up order). Each node is a vertex index or [op,left_index,right_index].
U = false twins, J = true twins, A = attachment retaining the left frontier.
The last node is the root. The output is one decimal k u s count per line,
including zero counts. This file and interface.py use only the standard library.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, factorial, prod
import json
import sys

from interface import OPS, LIVE, ACCEPT, allowed

E, S, P, D, F = range(5)
ACCEPT_INDEX = tuple(i for i, state in enumerate(LIVE) if state in ACCEPT)


def validate(n, edges, nodes):
    """Check the explicit graph and the supplied oriented binary expression."""
    def idx(i, upper):
        return type(i) is int and 0 <= i < upper

    if type(n) is not int or n < 1 or len(nodes) != 2*n-1:
        raise ValueError('need a nonempty full tree with n leaves')
    pending = set()
    for pair in edges:
        u, v = pair
        if not idx(u,n) or not idx(v,n) or u == v:
            raise ValueError('not a simple graph on range(n)')
        key = (min(u,v), max(u,v))
        if key in pending:
            raise ValueError('duplicate edge')
        pending.add(key)
    free = {}
    labels = set()
    for t, node in enumerate(nodes):
        if type(node) is int:
            if not idx(node,n) or node in labels:
                raise ValueError('invalid or repeated leaf')
            free[t] = {node}
            labels.add(node)
            continue
        op, l, r = node
        if (op not in OPS or not idx(l,t) or not idx(r,t) or l == r
                or l not in free or r not in free):
            raise ValueError('bad operation or child consumed more than once')
        x, y = free.pop(l), free.pop(r)
        if op != 'U':
            for u in x:
                for v in y:
                    e = (min(u,v),max(u,v))
                    if e not in pending:
                        raise ValueError('decomposition inserts an absent edge')
                    pending.remove(e)
        free[t] = x if op == 'A' else x | y
    if pending or len(labels) != n or set(free) != {len(nodes)-1}:
        raise ValueError('graph and expression disagree')


@lru_cache(maxsize=4096)
def fac_product(hist):
    return prod(factorial(x) for x in hist)


@lru_cache(maxsize=32768)
def pairings(op, rows, cols):
    """For each output histogram, count pairs per fixed parent vector.

    The input counts are per fixed child vector. No extra row or column
    factorials occur. These are transport tables on the live cells only.
    """
    if sum(rows) != sum(cols):
        return ()
    row, col = list(rows), list(cols)
    cells = allowed(op)
    free = [(i,j,t) for i,j,t in cells if i and j
            and not (op == 'A' and j == D)]
    out = [0]*5
    denom = 1
    # In an attachment, the only live cell in column D is (S,D).
    if op == 'A':
        if col[D] > row[S]:
            return ()
        out[F] = col[D]
        row[S] -= col[D]
        denom = factorial(col[D])
        col[D] = 0
    answer = Counter()

    def rec(pos, divisor):
        if pos == len(free):
            ee = row[E] - sum(col[1:])
            if ee < 0:
                return
            if ee != col[E] - sum(row[1:]):
                raise ArithmeticError('inconsistent empty cell')
            hist = out.copy()
            hist[E] = ee
            divisor *= factorial(ee)
            for i,j,t in cells:
                if (i == E) != (j == E):
                    value = col[j] if i == E else row[i]
                    hist[t] += value
                    divisor *= factorial(value)
            hist = tuple(hist)
            w, rem = divmod(fac_product(hist), divisor)
            if rem or sum(hist) != sum(rows):
                raise ArithmeticError('parent normalization')
            answer[hist] += w
            return
        i,j,t = free[pos]
        for v in range(min(row[i], col[j])+1):
            row[i] -= v
            col[j] -= v
            out[t] += v
            rec(pos+1, divisor*factorial(v))
            out[t] -= v
            row[i] += v
            col[j] += v

    rec(0, denom)
    return tuple(answer.items())


def leaf_table(a, b):
    return {((a-i, i, 0, 0, 0), (b-j, j, 0, 0, 0)):
            Counter({(int(i+j > 0), int(i == 1 and j == 0)): 1})
            for i in range(a+1) for j in range(b+1)}


def combine(op, left, right):
    """Entries are per concrete state vector, not totals over permutations."""
    table = defaultdict(Counter)
    for (rl, rh), vl in left.items():
        for (cl, ch), vr in right.items():
            light = pairings(op, rl, cl)
            if not light:
                continue
            heavy = pairings(op, rh, ch)
            if not heavy:
                continue
            conv = Counter()
            for (ul, sl), x in vl.items():
                for (ur, sr), y in vr.items():
                    conv[ul+ur, sl+sr] += x*y
            for pl, ml in light:
                for ph, mh in heavy:
                    dest = table[pl,ph]
                    factor = ml*mh
                    for key, value in conv.items():
                        dest[key] += factor*value
    return dict(table)


def forced(nodes, a, b, observe=None):
    """T[a,b] for named singleton and heavy blocks; coincident paths allowed."""
    leaf = leaf_table(a,b)
    active = {}
    for t, node in enumerate(nodes):
        if type(node) is int:
            table = leaf
        else:
            op,l,r = node
            table = combine(op, active.pop(l), active.pop(r))
        active[t] = table
        if observe is not None:
            observe(t, table)
    result = Counter()
    for (p,q), poly in active[len(nodes)-1].items():
        if any(p[i] or q[i] for i in range(5) if i not in ACCEPT_INDEX):
            continue
        factor, rem = divmod(factorial(a)*factorial(b),
                             fac_product(p)*fac_product(q))
        if rem:
            raise ArithmeticError('root normalization')
        for key, value in poly.items():
            result[key] += value*factor
    return result


def derangement_cycles(n):
    """Number of permutations of m points with b cycles, all of length >= 2."""
    counts = [[0]*(n+1) for _ in range(n+1)]
    counts[0][0] = 1
    for m in range(2,n+1):
        for b in range(1,m//2+1):
            counts[m][b] = (m-1)*(counts[m-1][b]+counts[m-2][b-1])
    return counts


def coefficients(n):
    """Yield a,b and all nonzero (k,weight) for their shared forced table."""
    cycles = derangement_cycles(n)
    for a in range(n+1):
        for b in range((n-a)//2+1):
            terms = []
            for k in range(a+2*b,n+1):
                w = comb(k,a) * cycles[k-a][b]
                if w:
                    terms.append((k, -w if (k-a-b)%2 else w))
            yield a,b,terms


def count_paths(n, edges, nodes, observe=None):
    """Return all counts keyed by (k,u,s). Graph labels are indices 0,...,n-1."""
    validate(n,edges,nodes)
    total = Counter()
    for a,b,terms in coefficients(n):
        tab = forced(nodes,a,b)
        if observe is not None:
            observe(a,b,tab)
        for k,w in terms:
            for (u,s), val in tab.items():
                total[k,u,s] += w*val
    result = {}
    for k in range(n+1):
        fact = factorial(k)
        for u in range(n+1):
            for s in range(u+1):
                val, rem = divmod(total[k,u,s], fact)
                if rem or val < 0:
                    raise ArithmeticError(('inversion',k,u,s,total[k,u,s]))
                result[k,u,s] = val
    return result


def decimal(x):
    """Avoid machine-dependent caps on a single decimal conversion."""
    chunks = []
    while x >= 10**9:
        x, rest = divmod(x,10**9)
        chunks.append(f'{rest:09d}')
    return str(x)+''.join(reversed(chunks))


def main():
    graph = json.load(sys.stdin)
    result = count_paths(graph['n'],graph['edges'],graph['nodes'])
    for key, value in result.items():
        print(*key, decimal(value))


if __name__ == '__main__':
    main()
