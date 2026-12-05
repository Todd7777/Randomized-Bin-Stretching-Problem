#!/usr/bin/env python
# tbgcheckr.py: tbgcheck.py with an optional root. Only the streams that start with the root are checked.
# python3 tbgcheckr.py CERT.json [CERT.json ...]   (or selftest)
import sys
import json
import itertools
from fractions import Fraction
try:
    from gmpy2 import mpq as Q
except ImportError:
    Q = Fraction

sys.setrecursionlimit(100000)

class Fam:
    def __init__(self, g):
        self.g = g
        self.full = 2 * g
        self._ch = {}
        self._W = {}
        self._f = {}

    def subset_sums(self, ms):
        sums = {0}
        for x in ms:
            sums |= {a + x for a in sums}
        return sums

    def packs(self, ms):
        s = sum(ms)
        if s > self.full:
            return False
        return any(s - self.g <= a <= self.g for a in self.subset_sums(ms))

    def children(self, ms):
        r = self._ch.get(ms)
        if r is not None:
            return r
        g = self.g
        s = sum(ms)
        out = []
        if s < self.full:
            if s >= g and g in self.subset_sums(ms):
                cand = [self.full - s]
            else:
                cand = range(1, min(g, self.full - s) + 1)
            for i in cand:
                c = tuple(sorted(ms + (i,)))
                if self.packs(c):
                    out.append((i, c))
        self._ch[ms] = out
        return out

    def forced(self, ms):
        if ms in self._f:
            return self._f[ms]
        ch = self.children(ms)
        if not ch:
            r = ()
        elif len(ch) == 1:
            sub = self.forced(ch[0][1])
            r = None if sub is None else (ch[0][0],) + sub
        else:
            r = None
        self._f[ms] = r
        return r

    def states(self, ms):
        s = sum(ms)
        return sorted(a for a in self.subset_sums(ms) if 2 * a <= s)

    def W(self, ms):
        r = self._W.get(ms)
        if r is not None:
            return r
        s = sum(ms)
        rest = self.forced(ms)
        out = {}
        if rest is not None:
            for l in self.states(ms):
                out[l] = clair(s, l, rest)
        else:
            chW = [(i, self.W(c)) for i, c in self.children(ms)]
            for l in self.states(ms):
                h = s - l
                worst = None
                for i, Wc in chW:
                    a = Wc[min(l + i, h)]
                    b = Wc[l]
                    v = a if a < b else b
                    if worst is None or v > worst:
                        worst = v
                out[l] = worst
        self._W[ms] = out
        return out

def clair(s, l, seq):
    h = s - l
    best = None
    for bits in itertools.product((0, 1), repeat=len(seq)):
        a, b = l, h
        for x, t in zip(seq, bits):
            if t:
                a += x
            else:
                b += x
        v = max(a, b)
        if best is None or v < best:
            best = v
    return best

def check(cert, log=print, stop_on_fail=False):
    g = int(cert['g'])
    bound = Fraction(cert['value_units'])
    root = tuple(int(x) for x in cert.get('root', ()))
    A = cert.get('absorb')
    A = None if A is None else Fraction(A)
    strat = {}
    is_mm = cert.get('kind') == 'multiset-markov'
    mstrat = {}
    if is_mm:
        for k, p in cert['strategy'].items():
            p = Fraction(p)
            if p < 0 or p > 1:
                raise ValueError('probability out of range at %s' % k)
            mstrat[k] = Q(p.numerator, p.denominator)
    else:
        for k, v in cert['strategy'].items():
            d = {}
            for i, l, p in v:
                p = Fraction(p)
                if p < 0 or p > 1:
                    raise ValueError('probability out of range at %s' % k)
                d[(int(i), int(l))] = Q(p.numerator, p.denominator)
            strat[k] = d
    F = Fam(g)
    one = Q(1)
    worst = None
    worst_seq = None
    nodes = 0
    leaves = 0
    used = set()
    stack = [((), (), {0: one}, Q(0))]
    while stack:
        seq, ms, dist, acc = stack.pop()
        nodes += 1
        s = sum(ms)
        key = ','.join(map(str, seq))
        if is_mm:
            mk = ','.join(map(str, ms))
            ent = {}
            for i, c in F.children(ms):
                for l in dist:
                    v = mstrat.get('%s|%d|%d' % (mk, l, i))
                    if v is not None:
                        ent[(i, l)] = v
            if ent:
                used.add(mk)
        else:
            ent = strat.get(key, {})
            if ent:
                used.add(key)
        for i, c in F.children(ms):
            if len(seq) < len(root) and i != root[len(seq)]:
                continue
            rest = F.forced(c)
            if rest is not None:
                full = (i,) + rest
                cost = acc
                for l, m in dist.items():
                    cost += m * clair(s, l, full)
                leaves += 1
                if worst is None or cost > worst:
                    worst, worst_seq = cost, seq + full
                continue
            Wc = F.W(c)
            nd = {}
            na = acc
            for l, m in dist.items():
                h = s - l
                if l == h:
                    mv = ((l, m),)
                else:
                    l1 = min(l + i, h)
                    p = ent.get((i, l))
                    if p is None:
                        p = one if Wc[l1] <= Wc[l] else Q(0)
                    mv = ((l1, m * p), (l, m * (one - p)))
                for lt, mass in mv:
                    if mass == 0:
                        continue
                    if A is not None and Wc[lt] <= A:
                        na += mass * Wc[lt]
                    else:
                        nd[lt] = nd.get(lt, 0) + mass
            if not nd:
                leaves += 1
                if worst is None or na > worst:
                    worst, worst_seq = na, seq + (i,)
                continue
            stack.append((seq + (i,), c, nd, na))
    unused = [k for k in strat if k not in used] if not is_mm else []
    W0 = F.W(())[0]
    wf = Fraction(int(worst.numerator), int(worst.denominator))
    ok = wf <= bound
    log('CHECK root %s ' % (list(root),) + 'g %d absorb %s: nodes %d leaves %d; max expected cost over all streams = %s = %.12f units '
        '(= %.12f); claimed %s = %.12f; deterministic W = %d; unused strategy prefixes %d; %s; worst stream %s' % (
            g, A, nodes, leaves, wf if wf.denominator < 10 ** 30 else '(big)', float(wf), float(wf) / g, bound,
            float(bound), W0, len(unused), 'PASS' if ok else 'FAIL', worst_seq))
    return ok, wf

def selftest(log=print):
    for g in range(2, 8):
        F = Fam(g)

        def bw(ms, l):
            s = sum(ms)
            h = s - l
            best = h
            for i in range(1, g + 1):
                c = tuple(sorted(ms + (i,)))
                if not F.packs(c):
                    continue
                v = min(bw(c, min(l + i, h)), bw(c, l))
                best = max(best, v)
            return best
        from functools import lru_cache
        bw = lru_cache(maxsize=None)(bw)
        bad = 0
        tot = 0
        seen = set()
        todo = [()]
        while todo:
            ms = todo.pop()
            if ms in seen:
                continue
            seen.add(ms)
            for l in F.states(ms):
                tot += 1
                if F.W(ms)[l] != bw(ms, l):
                    bad += 1
            for i, c in F.children(ms):
                todo.append(c)
        log('selftest g %d: %d states of the reduced family, W mismatches vs brute force: %d' % (g, tot, bad))
        assert bad == 0

if __name__ == '__main__':
    if sys.argv[1] == 'selftest':
        selftest()
    else:
        allok = True
        for fn in sys.argv[1:]:
            cert = json.load(open(fn))
            ok, w = check(cert)
            allok &= ok
        sys.exit(0 if allok else 1)
