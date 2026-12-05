#!/usr/bin/env python
# ubcheck2.py: a second check of upper certificates of the complete two-bin game, written apart from tbgcheck.py.
# python3 ubcheck2.py CERT.json [CERT.json ...]   (or selftest)
import sys
import json
import time
import itertools
from fractions import Fraction
try:
    from gmpy2 import mpq as Q
except ImportError:
    Q = Fraction

sys.setrecursionlimit(20000)

class Two:
    def __init__(self, g):
        self.g = g
        self.vt = {}

    def kids(self, s, S):
        g = self.g
        out = []
        for i in range(1, min(g, 2 * g - s) + 1):
            S2 = S | (S << i)
            s2 = s + i
            lo = s2 - g if s2 > g else 0
            if (S2 >> lo) & ((1 << (g - lo + 1)) - 1):
                out.append((i, S2))
        return out

    def V(self, ms, s, S):
        t = self.vt.get(ms)
        if t is not None:
            return t
        g = self.g
        st = [l for l in range(s // 2 + 1) if (S >> l) & 1]
        if s >= g and (S >> g) & 1:
            r = 2 * g - s
            t = {l: max(s - l, l + r) for l in st}
        else:
            t = {l: s - l for l in st}
            for i, S2 in self.kids(s, S):
                ms2 = tuple(sorted(ms + (i,)))
                T = self.V(ms2, s + i, S2)
                for l in st:
                    h = s - l
                    a = T[l + i if l + i < h else h]
                    b = T[l]
                    v = a if a < b else b
                    if v > t[l]:
                        t[l] = v
        self.vt[ms] = t
        return t

def check(cert, log=print):
    g = int(cert['g'])
    claim = Fraction(cert['value_units'])
    root = tuple(int(x) for x in cert.get('root', ()))
    if cert.get('absorb') not in (None, 'null'):
        raise ValueError('absorbing certificates are not handled by this checker')
    strat = {}
    for k, v in cert['strategy'].items():
        q = tuple(int(x) for x in k.split(',')) if k else ()
        d = {}
        for i, l, p in v:
            p = Fraction(p)
            if not (0 <= p <= 1):
                raise ValueError('probability out of range')
            d[(int(i), int(l))] = Q(p.numerator, p.denominator)
        strat[q] = d
    active = set()
    for q in strat:
        for k in range(len(q) + 1):
            active.add(q[:k])
    T = Two(g)
    one = Q(1)
    zero = Q(0)
    worst = None
    worst_at = None
    nodes = expanded = short_a = short_b = 0
    stack = [((), (), 0, 1, {0: one})]
    t0 = time.time()
    while stack:
        q, ms, s, S, dist = stack.pop()
        nodes += 1
        c = sum(m * (s - l) for l, m in dist.items())
        if worst is None or c > worst:
            worst, worst_at = c, (q, 'stop')
        if q not in active and len(q) >= len(root):
            if s >= g and (S >> g) & 1:
                r = 2 * g - s
                c = sum(m * max(s - l, l + r) for l, m in dist.items())
                short_b += 1
                if c > worst:
                    worst, worst_at = c, (q, 'single job %d' % r)
                continue
            if len(dist) == 1:
                (l, m), = dist.items()
                c = m * T.V(ms, s, S)[l]
                short_a += 1
                if c > worst:
                    worst, worst_at = c, (q, 'minimax from state %d' % l)
                continue
        expanded += 1
        ent = strat.get(q, {})
        for i, S2 in T.kids(s, S):
            if len(q) < len(root) and i != root[len(q)]:
                continue
            ms2 = tuple(sorted(ms + (i,)))
            Vc = None
            nd = {}
            for l, m in dist.items():
                h = s - l
                if l == h:
                    nd[l] = nd.get(l, zero) + m
                    continue
                l1 = l + i if l + i < h else h
                p = ent.get((i, l))
                if p is None:
                    if Vc is None:
                        Vc = T.V(ms2, s + i, S2)
                    p = one if Vc[l1] <= Vc[l] else zero
                if p != 0:
                    nd[l1] = nd.get(l1, zero) + m * p
                if p != 1:
                    nd[l] = nd.get(l, zero) + m * (one - p)
            nd = {k: v for k, v in nd.items() if v != 0}
            stack.append((q + (i,), ms2, s + i, S2, nd))
    wf = Fraction(int(worst.numerator), int(worst.denominator))
    ok = wf <= claim
    log('UBCHECK2 g %d root %s: max expected cost over all streams = %s = %.12f units (= %.12f g); claimed %s ; '
        '%s ; nodes %d expanded %d shortcut-minimax %d shortcut-single-job %d ; worst at %s (%.1fs)' % (
            g, list(root), wf, float(wf), float(wf) / g, claim, 'PASS' if ok else 'FAIL', nodes, expanded, short_a,
            short_b, worst_at, time.time() - t0))
    return ok, wf

def selftest(log=print):
    for g in range(2, 9):
        T = Two(g)
        memo = {}

        def bw(ms, s, S, l):
            key = (ms, l)
            if key in memo:
                return memo[key]
            h = s - l
            best = h
            for i, S2 in T.kids(s, S):
                ms2 = tuple(sorted(ms + (i,)))
                a = bw(ms2, s + i, S2, min(l + i, h))
                b = bw(ms2, s + i, S2, l)
                best = max(best, min(a, b))
            memo[key] = best
            return best
        bad = tot = 0
        seen = set()
        todo = [((), 0, 1)]
        while todo:
            ms, s, S = todo.pop()
            if ms in seen:
                continue
            seen.add(ms)
            Vt = T.V(ms, s, S)
            for l, v in Vt.items():
                tot += 1
                if v != bw(ms, s, S, l):
                    bad += 1
            for i, S2 in T.kids(s, S):
                todo.append((tuple(sorted(ms + (i,))), s + i, S2))
        log('selftest V g %d: %d (multiset, state) pairs of the complete family, mismatches %d' % (g, tot, bad))
        assert bad == 0
    c = dict(g=3, value_units='7/2', strategy={'1': [[1, 0, '1/2']]})
    ok, w = check(c, log)
    assert ok and w == Fraction(7, 2)
    c['value_units'] = '17/5'
    ok, w = check(c, log)
    assert not ok
    import random
    rng = random.Random(1)
    for g in (4, 5, 6):
        T = Two(g)
        strat = {}
        def rec(q, ms, s, S, depth):
            if depth == 3:
                return
            for i, S2 in T.kids(s, S):
                if rng.random() < 0.5:
                    ents = []
                    for l in range(0, s // 2 + 1):
                        if (S >> l) & 1 and 2 * l < s:
                            ents.append([i, l, str(Fraction(rng.randint(0, 4), 4))])
                    if ents:
                        strat.setdefault(','.join(map(str, q)), []).extend(ents)
                rec(q + (i,), tuple(sorted(ms + (i,))), s + i, S2, depth + 1)
        rec((), (), 0, 1, 0)
        cert = dict(g=g, value_units=str(10 * g), strategy=strat)
        ok, w = check(cert, lambda x: None)
        ent = {}
        for k, v in strat.items():
            q = tuple(int(x) for x in k.split(',')) if k else ()
            for i, l, p in v:
                ent[(q, i, l)] = Fraction(p)
        best = Fraction(0)

        def walk(q, ms, s, S, dist):
            nonlocal best
            e = sum(m * (s - l) for l, m in dist.items())
            best = max(best, e)
            for i, S2 in T.kids(s, S):
                ms2 = tuple(sorted(ms + (i,)))
                Vc = T.V(ms2, s + i, S2)
                nd = {}
                for l, m in dist.items():
                    h = s - l
                    if l == h:
                        nd[l] = nd.get(l, 0) + m
                        continue
                    l1 = min(l + i, h)
                    p = ent.get((q, i, l))
                    if p is None:
                        p = Fraction(1) if Vc[l1] <= Vc[l] else Fraction(0)
                    nd[l1] = nd.get(l1, 0) + m * p
                    nd[l] = nd.get(l, 0) + m * (1 - p)
                walk(q + (i,), ms2, s + i, S2, {k: v for k, v in nd.items() if v})
        walk((), (), 0, 1, {0: Fraction(1)})
        log('selftest random strategy g %d: checker %s, brute force over all sequences %s -> %s' % (
            g, w, best, 'EQUAL' if w == best else 'DIFFERENT'))
        assert w == best
    log('selftest PASS')

if __name__ == '__main__':
    if sys.argv[1] == 'selftest':
        selftest()
    else:
        allok = True
        for fn in sys.argv[1:]:
            cert = json.load(open(fn))
            ok, w = check(cert)
            allok &= ok
        print('UBCHECK2 SUMMARY: %d certificates, %s' % (len(sys.argv) - 1, 'ALL PASS' if allok else 'SOME FAIL'))
        sys.exit(0 if allok else 1)
