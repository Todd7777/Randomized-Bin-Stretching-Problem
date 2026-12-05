#!/usr/bin/env python
# lbcheck.py: checks lower certificates (catalog and prior) of the two-bin game with three exact solvers.
# python3 lbcheck.py CATS.json   (loads exactcat.py, gs.py and second_replay_copy.py from this folder)
import os
import sys
import json
import time
from fractions import Fraction as F
CA = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, CA)
import exactcat as X
import gs

SR = {}
src = open(CA + '/second_replay_copy.py').read()
exec(compile(src[:src.index('def solve_square')], 'second_replay_prefix', 'exec'), SR)

def packing(seq, g):
    n = len(seq)
    best = {0: ()}
    for k, x in enumerate(seq):
        nb = dict(best)
        for s, idx in best.items():
            if s + x <= g and s + x not in nb:
                nb[s + x] = idx + (k,)
        best = nb
    tot = sum(seq)
    for s, idx in best.items():
        if tot - s <= g:
            return idx
    return None

def main():
    cats = json.load(open(sys.argv[1]))
    allok = True
    for c in cats:
        g = int(c['capacity'])
        items = [tuple(int(x) for x in s) for s in c['streams']]
        mu = [F(x) for x in c['prior']]
        v = F(c['value'])
        vu = v * g
        t0 = time.time()
        ok = sum(mu) == 1 and min(mu) >= 0 and len(set(items)) == len(items)
        packs = []
        for s in items:
            idx = packing(s, g)
            ok &= idx is not None and all(1 <= x <= g for x in s)
            if idx is not None:
                b0 = [s[k] for k in idx]
                b1 = [s[k] for k in range(len(s)) if k not in idx]
                ok &= sum(b0) <= g and sum(b1) <= g
                packs.append([b0, b1])
        r1 = X.lower_bound(items, 2, mu)
        sol = X.solve_catalog(items, 2)
        den = 1
        for x in mu:
            den = den * x.denominator // __import__('math').gcd(den, x.denominator)
        w = [int(x * den) for x in mu]
        r2 = F(SR['best_response'](items, 2, w), den)
        rows = gs.Game([list(s) for s in items], 2).payoffs()
        r3 = F(gs.maximin(rows)[0])
        good = ok and r1 == vu and sol['value'] == vu and r2 == vu and r3 == vu
        allok &= good
        print('%s: g %d k %d claimed %s = %.10f | packings %s | exactcat prior-BR %s, catalog value %s | '
              'second_replay prior-BR %s | gs.py value %s (%d Pareto rows) | %s (%.1fs)' % (
                  c['name'], g, len(items), v, float(v), 'ok' if ok else 'BAD', r1 / g, sol['value'] / g, r2 / g,
                  r3 / g, len(rows), 'AGREE' if good else 'DISAGREE', time.time() - t0), flush=True)
        print('   streams %s ; prior %s ; packings %s' % ([list(s) for s in items], [str(x) for x in mu], packs))
    print('lbcheck: %s' % ('ALL AGREE' if allok else 'SOME DISAGREE'))
    sys.exit(0 if allok else 1)

if __name__ == '__main__':
    main()
