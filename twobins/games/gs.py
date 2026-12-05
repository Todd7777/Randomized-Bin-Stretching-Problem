# gs.py: exact game value of a catalog of input streams on m bins, by Pareto enumeration. Used by lbcheck.py.
import sys
from fractions import Fraction as F
from itertools import product

sys.setrecursionlimit(100000)

def pareto(vectors):
    vs = sorted(set(vectors))
    keep = []
    for v in vs:
        dominated = False
        for u in keep:
            ok = True
            for a, b in zip(u, v):
                if a > b:
                    ok = False
                    break
            if ok:
                dominated = True
                break
        if not dominated:
            keep.append(v)
    return keep

class Game:
    def __init__(self, items, m):
        self.items = [tuple(int(z) for z in s) for s in items]
        for s in self.items:
            assert all(z > 0 for z in s), 'job sizes must be positive integers'
        self.m = int(m)
        self.n = len(self.items)
        self.memo1 = {}
        self.memo = {}

    def single(self, i, pos, loads):
        s = self.items[i]
        if pos == len(s):
            return loads[-1]
        key = (i, pos, loads)
        r = self.memo1.get(key)
        if r is not None:
            return r
        z = s[pos]
        best = None
        prev = None
        for b in range(self.m):
            if loads[b] == prev:
                continue
            prev = loads[b]
            nxt = list(loads)
            nxt[b] += z
            nxt.sort()
            v = self.single(i, pos + 1, tuple(nxt))
            if best is None or v < best:
                best = v
        self.memo1[key] = best
        return best

    def _groups(self, alive, pos):
        base = [None] * self.n
        groups = {}
        for i in alive:
            if len(self.items[i]) == pos:
                base[i] = True
            else:
                groups.setdefault(self.items[i][pos], []).append(i)
        return base, groups

    def rec(self, alive, pos, loads):
        n = self.n
        if len(alive) == 1:
            i = alive[0]
            v = [None] * n
            v[i] = self.single(i, pos, loads)
            return [tuple(v)]
        key = (alive, pos, loads)
        r = self.memo.get(key)
        if r is not None:
            return r
        flags, groups = self._groups(alive, pos)
        base = [loads[-1] if f else None for f in flags]
        result = [tuple(base)]
        for z, members in groups.items():
            mem = tuple(members)
            options = []
            prev = None
            for b in range(self.m):
                if loads[b] == prev:
                    continue
                prev = loads[b]
                nxt = list(loads)
                nxt[b] += z
                nxt.sort()
                options.extend(self.rec(mem, pos + 1, tuple(nxt)))
            options = self._pareto_on(options, mem)
            result = [tuple(x if x is not None else y for x, y in zip(u, v)) for u in result for v in options]
        self.memo[key] = result
        return result

    @staticmethod
    def _pareto_on(vectors, members):
        proj = {}
        for v in vectors:
            proj.setdefault(tuple(v[i] for i in members), v)
        return [proj[k] for k in pareto(list(proj))]

    def payoffs(self):
        return pareto(self.rec(tuple(range(self.n)), 0, (0,) * self.m))

    def witness(self, target):
        m, n = self.m, self.n
        place = [[None] * len(s) for s in self.items]

        def go(alive, pos, bins):
            if len(alive) == 1:
                i = alive[0]
                cur = list(bins)
                for p in range(pos, len(self.items[i])):
                    z = self.items[i][p]
                    done = False
                    for b in range(m):
                        nxt = cur[:]
                        nxt[b] += z
                        if self.single(i, p + 1, tuple(sorted(nxt))) <= target[i]:
                            place[i][p] = b
                            cur = nxt
                            done = True
                            break
                    if not done:
                        raise ArithmeticError('witness: no completion')
                if max(cur) > target[i]:
                    raise ArithmeticError('witness: target not met')
                return
            flags, groups = self._groups(alive, pos)
            for i in alive:
                if flags[i] and max(bins) > target[i]:
                    raise ArithmeticError('witness: ended stream above target')
            for z, members in groups.items():
                mem = tuple(members)
                done = False
                for b in range(m):
                    nxt = list(bins)
                    nxt[b] += z
                    opts = self.rec(mem, pos + 1, tuple(sorted(nxt)))
                    if any(all(v[i] <= target[i] for i in mem) for v in opts):
                        for i in mem:
                            place[i][pos] = b
                        go(mem, pos + 1, nxt)
                        done = True
                        break
                if not done:
                    raise ArithmeticError('witness: no branch')

        go(tuple(range(n)), 0, [0] * m)
        return place

def payoffs(items, m):
    return Game(items, m).payoffs()

def check_policy(items, m, place):
    n = len(items)
    for i in range(n):
        assert len(place[i]) == len(items[i])
        assert all(0 <= b < m for b in place[i])
    for i in range(n):
        for j in range(i + 1, n):
            L = 0
            while L < len(items[i]) and L < len(items[j]) and items[i][L] == items[j][L]:
                L += 1
            assert list(place[i][:L]) == list(place[j][:L]), 'policy is not causal on streams %d, %d' % (i, j)
    costs = []
    for s, pl in zip(items, place):
        loads = [0] * m
        for z, b in zip(s, pl):
            loads[b] += z
        costs.append(max(loads))
    return tuple(costs)

def brute_payoffs(items, m, limit=20000000):
    items = [tuple(s) for s in items]
    nodes = sorted({s[:j + 1] for s in items for j in range(len(s))}, key=lambda t: (len(t), t))
    idx = {p: i for i, p in enumerate(nodes)}
    paths = [[idx[s[:j + 1]] for j in range(len(s))] for s in items]
    if m ** max(0, len(nodes) - 1) > limit:
        raise ValueError('too many policies for brute force: %d nodes' % len(nodes))
    vecs = set()
    for rest in product(range(m), repeat=max(0, len(nodes) - 1)):
        assign = (0,) + rest
        cost = []
        for s, path in zip(items, paths):
            loads = [0] * m
            for z, nd in zip(s, path):
                loads[assign[nd]] += z
            cost.append(max(loads))
        vecs.add(tuple(cost))
    return pareto(vecs)

def brute_payoffs_np(items, m, limit=400000000, chunk=2000000):
    import numpy as np
    items = [tuple(int(z) for z in s) for s in items]
    nodes = sorted({s[:j + 1] for s in items for j in range(len(s))}, key=lambda t: (len(t), t))
    idx = {p: i for i, p in enumerate(nodes)}
    paths = [[idx[s[:j + 1]] for j in range(len(s))] for s in items]
    nn = len(nodes)
    total = m ** max(0, nn - 1)
    if total > limit:
        raise ValueError('too many policies for brute force: %d nodes' % nn)
    vecs = set()
    for a in range(0, total, chunk):
        code = np.arange(a, min(total, a + chunk), dtype=np.int64)
        assign = np.zeros((len(code), nn), dtype=np.int64)
        for j in range(nn - 1, 0, -1):
            assign[:, j] = code % m
            code = code // m
        costs = []
        ar = np.arange(assign.shape[0])
        for s, path in zip(items, paths):
            loads = np.zeros((assign.shape[0], m), dtype=np.int64)
            for z, nd in zip(s, path):
                loads[ar, assign[:, nd]] += z
            costs.append(loads.max(axis=1))
        c = np.unique(np.stack(costs, axis=1), axis=0)
        vecs.update(pareto([tuple(int(x) for x in r) for r in c]))
    return pareto(vecs)

def _solve(A, b):
    n = len(A)
    M = [list(map(F, r)) + [F(v)] for r, v in zip(A, b)]
    for j in range(n):
        p = next((i for i in range(j, n) if M[i][j] != 0), None)
        if p is None:
            return None
        M[j], M[p] = M[p], M[j]
        pv = M[j][j]
        M[j] = [v / pv for v in M[j]]
        for i in range(n):
            if i != j and M[i][j] != 0:
                f = M[i][j]
                M[i] = [x - f * y for x, y in zip(M[i], M[j])]
    return [r[-1] for r in M]

def _small_game(R):
    n, k = len(R), len(R[0])
    assert all(x > 0 for r in R for x in r)
    nv = n + 1 + k

    def col(j):
        if j < n:
            return [R[j][c] for c in range(k)] + [F(1)]
        if j == n:
            return [F(-1)] * k + [F(0)]
        return [F(1) if c == j - n - 1 else F(0) for c in range(k)] + [F(0)]

    cost = [F(0)] * nv
    cost[n] = F(1)
    rhs = [F(0)] * k + [F(1)]
    c0 = max(range(k), key=lambda c: R[0][c])
    basis = [0, n] + [n + 1 + c for c in range(k) if c != c0]
    while True:
        Bcols = [col(j) for j in basis]
        Bm = [[Bcols[j][i] for j in range(k + 1)] for i in range(k + 1)]
        xB = _solve(Bm, rhs)
        assert xB is not None and all(v >= 0 for v in xB)
        BT = [[Bcols[i][j] for j in range(k + 1)] for i in range(k + 1)]
        y = _solve(BT, [cost[j] for j in basis])
        enter = None
        inb = set(basis)
        for j in range(nv):
            if j in inb:
                continue
            a = col(j)
            rc = cost[j] - sum(yy * aa for yy, aa in zip(y, a))
            if rc < 0:
                enter = j
                break
        if enter is None:
            break
        d = _solve(Bm, col(enter))
        best = None
        for i in range(k + 1):
            if d[i] > 0:
                ratio = xB[i] / d[i]
                if best is None or ratio < best[0] or (ratio == best[0] and basis[i] < basis[best[1]]):
                    best = (ratio, i)
        assert best is not None, 'unbounded LP (cannot happen)'
        basis[best[1]] = enter
    w = [F(0)] * n
    tval = None
    for j, v in zip(basis, xB):
        if j < n:
            w[j] = v
        elif j == n:
            tval = v
    mu = [-y[c] for c in range(k)]
    return tval, mu, w

def maximin(rows):
    R = [tuple(F(x) for x in r) for r in rows]
    n, k = len(R), len(R[0])
    work = []
    for c in range(k):
        i = min(range(n), key=lambda i: (R[i][c], sum(R[i])))
        if i not in work:
            work.append(i)
    i = min(range(n), key=lambda i: sum(R[i]))
    if i not in work:
        work.append(i)
    while True:
        v, mu, w = _small_game([R[i] for i in work])
        bi, bv = None, None
        for i in range(n):
            val = sum(a * b for a, b in zip(mu, R[i]))
            if bv is None or val < bv:
                bi, bv = i, val
        if bv >= v:
            break
        assert bi not in work
        work.append(bi)
    mix = [(work[j], w[j]) for j in range(len(work)) if w[j] != 0]
    assert all(x >= 0 for x in mu) and sum(mu) == 1
    assert all(x > 0 for _, x in mix) and sum(x for _, x in mix) == 1
    lower = min(sum(a * b for a, b in zip(mu, r)) for r in R)
    upper = max(sum(x * R[i][c] for i, x in mix) for c in range(k))
    assert lower == upper == v, (lower, upper, v)
    return v, mu, mix

def offline_packing(stream, m, g):
    order = sorted(range(len(stream)), key=lambda i: -stream[i])
    if sum(stream) > m * g:
        return None
    assign = [None] * len(stream)
    dead = set()

    def go(p, loads):
        if p == len(order):
            return True
        key = (p, tuple(sorted(loads)))
        if key in dead:
            return False
        z = stream[order[p]]
        seen = set()
        for b in range(m):
            if loads[b] in seen or loads[b] + z > g:
                continue
            seen.add(loads[b])
            loads[b] += z
            assign[order[p]] = b
            if go(p + 1, loads):
                return True
            loads[b] -= z
        dead.add(key)
        return False

    return assign if go(0, [0] * m) else None

def solve_catalog(items, m, g=None, with_policies=True):
    G = Game(items, m)
    rows = G.payoffs()
    v, mu, mix = maximin(rows)
    out = dict(rows=len(rows), value=v if g is None else v / g, prior=mu,
               mixture=[(rows[i], x) for i, x in mix])
    if with_policies:
        pol = []
        for i, x in mix:
            pl = G.witness(rows[i])
            c = check_policy(G.items, m, pl)
            assert all(a <= b for a, b in zip(c, rows[i]))
            pol.append(dict(weight=x, costs=c, placement=pl))
        k = len(items)
        upper = max(sum(p['weight'] * p['costs'][c] for p in pol) for c in range(k))
        assert upper == v
        out['policies'] = pol
    return out
