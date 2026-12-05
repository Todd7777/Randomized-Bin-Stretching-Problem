#!/usr/bin/env python
# exactcat.py: exact value of a catalog of input streams on m bins. Used by lbcheck.py.
# python3 exactcat.py runs a self-test.
from fractions import Fraction
from math import gcd
from itertools import product

try:
    from gmpy2 import mpq as _Q

    def _toF(x):
        return Fraction(int(x.numerator), int(x.denominator))
except Exception:
    _Q = Fraction

    def _toF(x):
        return Fraction(x)

class Trie:
    def __init__(self, items):
        self.items = [tuple(int(x) for x in s) for s in items]
        self.k = len(self.items)
        self.children = [dict()]
        self.ended = [[]]
        self.parent = [(-1, 0)]
        for s, seq in enumerate(self.items):
            node = 0
            for x in seq:
                nxt = self.children[node].get(x)
                if nxt is None:
                    nxt = len(self.children)
                    self.children.append({})
                    self.ended.append([])
                    self.parent.append((node, x))
                    self.children[node][x] = nxt
                node = nxt
            self.ended[node].append(s)
        self.n = len(self.children)

    def bracket(self, node=0):
        out = []
        while True:
            ch = self.children[node]
            if len(ch) == 1 and not self.ended[node]:
                (x, node), = ch.items()
                out.append(str(x))
                continue
            break
        ch = self.children[node]
        if not ch:
            return ' '.join(out)
        parts = []
        if self.ended[node]:
            parts.append('.')
        for x, c in sorted(ch.items()):
            sub = self.bracket(c)
            parts.append((str(x) + ' ' + sub).strip())
        return (' '.join(out) + ' [' + ' | '.join(parts) + ']').strip()

def _moves(L, i, m):
    prev = None
    for b in range(m):
        if L[b] == prev:
            continue
        prev = L[b]
        n = list(L)
        n[b] += i
        n.sort()
        yield tuple(n)

def best_response(trie, m, w, tiebreak=True):
    k = trie.k
    w = [int(x) for x in w]
    assert all(x >= 0 for x in w)
    if tiebreak:
        BIG = 1 + sum(sum(s) for s in trie.items)
        W = [x * BIG + 1 for x in w]
    else:
        W = w
    wend = [sum(W[s] for s in e) for e in trie.ended]
    children = [sorted(c.items()) for c in trie.children]
    memo = {}

    def V(n, L):
        key = (n, L)
        r = memo.get(key)
        if r is not None:
            return r
        val = wend[n] * L[-1]
        for i, c in children[n]:
            best = None
            for nl in _moves(L, i, m):
                x = V(c, nl)
                if best is None or x < best:
                    best = x
            val += best
        memo[key] = val
        return val

    cost = [None] * k
    stack = [(0, (0,) * m)]
    V(0, (0,) * m)
    while stack:
        n, L = stack.pop()
        for s in trie.ended[n]:
            cost[s] = L[-1]
        for i, c in children[n]:
            best = None
            for nl in _moves(L, i, m):
                x = V(c, nl)
                if best is None or x < best[0]:
                    best = (x, nl)
            stack.append((c, best[1]))
    value = sum(a * b for a, b in zip(w, cost))
    return value, tuple(cost)

def br_rational(trie, m, mu):
    mu = [Fraction(x) for x in mu]
    den = 1
    for x in mu:
        den = den * x.denominator // gcd(den, x.denominator)
    w = [int(x * den) for x in mu]
    val, cost = best_response(trie, m, w)
    return Fraction(val, den), cost

def _gauss_unique(A, b):
    n = len(A[0])
    M = [[_Q(v) for v in row] + [_Q(c)] for row, c in zip(A, b)]
    r = 0
    piv = []
    for j in range(n):
        p = next((i for i in range(r, len(M)) if M[i][j] != 0), None)
        if p is None:
            return None
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][j]
        M[r] = [v * inv for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][j] != 0:
                f = M[i][j]
                Mi, Mr = M[i], M[r]
                M[i] = [x - f * y for x, y in zip(Mi, Mr)]
        piv.append(j)
        r += 1
    for i in range(r, len(M)):
        if M[i][n] != 0:
            return None
    return [M[i][n] for i in range(n)]

def _verify_game(rows, v, mu, lam):
    k = len(rows[0])
    if any(x < 0 for x in mu) or sum(mu) != 1 or any(x < 0 for x in lam) or sum(lam) != 1:
        return False
    if min(sum(a * b for a, b in zip(mu, r)) for r in rows) != v:
        return False
    if max(sum(l * r[s] for l, r in zip(lam, rows)) for s in range(k)) != v:
        return False
    return True

def _game_float_guided(rows):
    import numpy as np
    from scipy.optimize import linprog
    C = np.array(rows, dtype=float)
    n, k = C.shape
    A_ub = np.hstack([-C, np.ones((n, 1))])
    res = linprog(np.concatenate([np.zeros(k), [-1.0]]), A_ub=A_ub, b_ub=np.zeros(n),
                  A_eq=np.concatenate([np.ones(k), [0.0]])[None, :], b_eq=[1.0],
                  bounds=[(0, None)] * k + [(None, None)], method='highs-ds')
    if res.status != 0:
        return None
    mu_f = res.x[:k]
    v_f = res.x[k]
    lam_f = -np.asarray(res.ineqlin.marginals)
    for tol in (1e-9, 1e-7, 1e-11):
        S = [s for s in range(k) if mu_f[s] > tol]
        T = [p for p in range(n) if C[p] @ mu_f - v_f < 1e-7]
        A = [[rows[p][s] for s in S] + [-1] for p in T] + [[1] * len(S) + [0]]
        sol = _gauss_unique(A, [0] * len(T) + [1])
        if sol is None:
            continue
        mu = [_Q(0)] * k
        for s, x in zip(S, sol[:-1]):
            mu[s] = x
        v = sol[-1]
        P = [p for p in range(n) if lam_f[p] > tol]
        U = [s for s in range(k) if lam_f @ C[:, s] > v_f - 1e-7]
        A = [[rows[p][s] for p in P] + [-1] for s in U] + [[1] * len(P) + [0]]
        sol = _gauss_unique(A, [0] * len(U) + [1])
        if sol is None:
            continue
        lam = [_Q(0)] * n
        for p, x in zip(P, sol[:-1]):
            lam[p] = x
        if sol[-1] != v:
            continue
        if _verify_game(rows, v, mu, lam):
            return v, mu, lam
    return None

def _game_simplex(rows):
    n = len(rows)
    k = len(rows[0])
    T = [[_Q(rows[p][s]) for p in range(n)] + [_Q(1 if j == s else 0) for j in range(k)] + [_Q(1)]
         for s in range(k)]
    z = [_Q(1)] * n + [_Q(0)] * k + [_Q(0)]
    basis = [n + s for s in range(k)]
    while True:
        e = next((j for j in range(n + k) if z[j] > 0), None)
        if e is None:
            break
        best = None
        for i in range(k):
            if T[i][e] > 0:
                ratio = T[i][-1] / T[i][e]
                if best is None or ratio < best[0] or (ratio == best[0] and basis[i] < basis[best[1]]):
                    best = (ratio, i)
        if best is None:
            raise ArithmeticError('unbounded matrix game LP (a row with a zero?)')
        r = best[1]
        inv = 1 / T[r][e]
        T[r] = [v * inv for v in T[r]]
        for i in range(k):
            if i != r and T[i][e] != 0:
                f = T[i][e]
                T[i] = [x - f * y for x, y in zip(T[i], T[r])]
        f = z[e]
        z = [x - f * y for x, y in zip(z, T[r])]
        basis[r] = e
    total = -z[-1]
    t = [_Q(0)] * n
    for i, bv in enumerate(basis):
        if bv < n:
            t[bv] = T[i][-1]
    x = [-z[n + s] for s in range(k)]
    v = 1 / total
    lam = [a * v for a in t]
    mu = [a * v for a in x]
    return v, mu, lam

def matrix_game(rows, use_float=True):
    rows = [tuple(int(x) for x in r) for r in rows]
    out = None
    if use_float:
        try:
            out = _game_float_guided(rows)
        except ImportError:
            out = None
    if out is None:
        out = _game_simplex(rows)
    v, mu, lam = out
    if not _verify_game(rows, v, mu, lam):
        raise ArithmeticError('matrix game certificates failed')
    return _toF(v), [_toF(x) for x in mu], [_toF(x) for x in lam]

def solve_catalog(items, m, verbose=False, maxit=100000, init_rows=None):
    trie = Trie(items)
    k = trie.k
    rows = []
    seen = set()

    def add(c):
        if c not in seen:
            seen.add(c)
            rows.append(c)
            return True
        return False

    for c in (init_rows or []):
        add(tuple(c))
    add(best_response(trie, m, [1] * k)[1])
    for s in range(k):
        add(best_response(trie, m, [1 if j == s else 0 for j in range(k)])[1])
    it = 0
    while True:
        it += 1
        v, mu, lam = matrix_game(rows)
        br, cost = br_rational(trie, m, mu)
        if verbose:
            print('  it %d rows %d  v %.9f  br %.9f' % (it, len(rows), float(v), float(br)), flush=True)
        if br == v:
            break
        assert br < v
        if not add(cost):
            raise ArithmeticError('best response already present but value differs')
        if it > maxit:
            raise ArithmeticError('too many iterations')
    mix = [(rows[p], lam[p]) for p in range(len(rows)) if lam[p] != 0]
    return dict(value=v, prior=mu, mixture=mix, rows=rows, iters=it, trie=trie)

def lower_bound(items, m, mu):
    return br_rational(Trie(items), m, mu)[0]

def _pareto(vectors):
    vs = sorted(set(vectors))
    keep = []
    for v in vs:
        if not any(all(a <= b for a, b in zip(u, v)) for u in keep):
            keep = [u for u in keep if not all(a <= b for a, b in zip(v, u))]
            keep.append(v)
    return keep

def payoffs(items, m, limit=None):
    trie = Trie(items)
    memo = {}
    children = [sorted(c.items()) for c in trie.children]

    def rec(n, L):
        key = (n, L)
        r = memo.get(key)
        if r is not None:
            return r
        base = tuple((s, L[-1]) for s in trie.ended[n])
        result = [base]
        for i, c in children[n]:
            opts = []
            for nl in _moves(L, i, m):
                opts.extend(rec(c, nl))
            opts = _pareto_named(opts)
            if limit and len(result) * len(opts) > 4 * limit:
                raise MemoryError('too many Pareto vectors')
            result = [u + v for u in result for v in opts]
            if limit and len(result) > limit:
                raise MemoryError('too many Pareto vectors')
        result = _pareto_named(result)
        memo[key] = result
        return result

    def _pareto_named(vs):
        if not vs:
            return vs
        norm = {}
        for v in vs:
            d = tuple(sorted(v))
            norm[tuple(c for _, c in d)] = d
        keep = _pareto(list(norm))
        return [norm[x] for x in keep]

    res = rec(0, (0,) * m)
    out = []
    for v in res:
        d = dict(v)
        out.append(tuple(d[s] for s in range(trie.k)))
    return _pareto(out)

def brute_payoffs(items, m):
    trie = Trie(items)
    edges = [(n, x, c) for n in range(trie.n) for x, c in sorted(trie.children[n].items())]
    eid = {(n, x): j for j, (n, x, c) in enumerate(edges)}
    vecs = set()
    for choice in product(range(m), repeat=len(edges)):
        cost = [None] * trie.k
        stack = [(0, (0,) * m)]
        while stack:
            n, L = stack.pop()
            for s in trie.ended[n]:
                cost[s] = max(L)
            for x, c in trie.children[n].items():
                b = choice[eid[(n, x)]]
                nl = list(L)
                nl[b] += x
                stack.append((c, tuple(nl)))
        vecs.add(tuple(cost))
    return _pareto(list(vecs))

def value_from_rows(rows):
    v, mu, lam = matrix_game(rows)
    return v, mu, lam

def offline_packing(seq, m, g):
    order = sorted(range(len(seq)), key=lambda j: -seq[j])
    loads = [0] * m
    assign = [None] * len(seq)

    def rec(t):
        if t == len(order):
            return True
        j = order[t]
        tried = set()
        for b in range(m):
            if loads[b] in tried or loads[b] + seq[j] > g:
                continue
            tried.add(loads[b])
            loads[b] += seq[j]
            assign[j] = b
            if rec(t + 1):
                return True
            loads[b] -= seq[j]
        return False

    return assign if rec(0) else None

def report(items, m, g, verbose=False, pareto_limit=20000, name=''):
    items = [tuple(s) for s in items]
    packs = [offline_packing(s, m, g) for s in items]
    assert all(p is not None for p in packs), 'a stream does not pack'
    sol = solve_catalog(items, m, verbose=verbose)
    v = sol['value']
    rec = dict(name=name, m=m, capacity=g, k=len(items), streams=[list(s) for s in items],
               offline_packing=packs, value_units=str(v), value=str(v / g), value_float=float(v / g),
               prior=[str(x) for x in sol['prior']],
               mixture=[[list(c), str(wt)] for c, wt in sol['mixture']],
               shape=sol['trie'].bracket(), cut_iterations=sol['iters'])
    try:
        P = payoffs(items, m, limit=pareto_limit)
        rec['pareto_rows'] = [list(r) for r in P]
        v2, _, _ = matrix_game(P)
        rec['pareto_value_units'] = str(v2)
        assert v2 == v, ('Pareto enumeration disagrees', v2, v)
    except MemoryError:
        rec['pareto_rows'] = None
    return rec

if __name__ == '__main__':
    import json
    tests = [
        ('cap17 3 streams', 3, 17, [[5, 5, 4, 3, 17, 17], [5, 5, 4, 13, 7, 17], [5, 5, 4, 13, 12, 12]], Fraction(1337, 1122)),
        ('cap10 4 streams', 3, 10, [[3, 3, 3, 10, 10, 1], [3, 3, 3, 7, 7, 7], [3, 3, 3, 2, 10, 7, 2], [3, 3, 3, 2, 5, 10, 4]], Fraction(203, 170)),
        ('cap11', 3, 11, [[3, 3, 3, 2, 11, 11], [3, 3, 3, 5, 8, 11], [3, 3, 3, 8, 8, 8]], Fraction(131, 110)),
        ('m2 7/6', 2, 3, [[1, 3, 2], [1, 1, 2, 2]], None),
    ]
    for name, m, g, items, want in tests:
        r = report(items, m, g, name=name)
        print(name, r['value'], r['value_float'], 'prior', r['prior'], 'shape', r['shape'], 'iters', r['cut_iterations'],
              'pareto', r['pareto_rows'])
        if want is not None:
            assert Fraction(r['value']) == want, (r['value'], want)
    print('exactcat self-test passed')
