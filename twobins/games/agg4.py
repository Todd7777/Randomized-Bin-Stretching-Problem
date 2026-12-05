#!/usr/bin/env python
# agg4.py: combines the checked maxima of a split of the complete two-bin game into one bound.
# python3 agg4.py G fm=none|totalT|M1;M2;... A=GLOB B=GLOB C=GLOB [target=U] [tag=x] [needC=1]
import sys
import os
import json
import glob
import re
from fractions import Fraction

def packable(ms, g):
    s = sum(ms)
    if s > 2 * g:
        return False
    S = 1
    for x in ms:
        S |= S << x
    lo = max(0, s - g)
    return any((S >> v) & 1 for v in range(lo, g + 1))

def partitions(n, minpart=1):
    if n == 0:
        yield ()
        return
    for p in range(minpart, n + 1):
        for rest in partitions(n - p, p):
            yield (p,) + rest

def main():
    g = int(sys.argv[1])
    target = None
    fm = set()
    fmspec = 'none'
    globs = {'A': [], 'B': [], 'C': []}
    needC = True
    tag = 'x'
    for arg in sys.argv[2:]:
        k, v = arg.split('=', 1)
        if k == 'fm':
            fmspec = v
            if v.startswith('total'):
                T = int(v[5:])
                for n in range(2, T + 1):
                    for M in partitions(n):
                        if len(M) >= 2:
                            fm.add(M)
            elif v != 'none':
                for m in v.split(';'):
                    if m:
                        fm.add(tuple(sorted(int(x) for x in m.split('.'))))
        elif k in globs:
            globs[k] += v.split(',')
        elif k == 'target':
            target = Fraction(v)
        elif k == 'needC':
            needC = bool(int(v))
        elif k == 'tag':
            tag = v
    for a in range(1, g):
        fm.add((a,))
    req = [(g,)]

    def rec(pi):
        ms = tuple(sorted(pi))
        for c in range(1, g + 1):
            if not packable(ms + (c,), g):
                continue
            m2 = tuple(sorted(ms + (c,)))
            if m2 in fm:
                rec(pi + (c,))
            else:
                req.append(pi + (c,))
    for a in range(1, g):
        rec((a,))
    assert len(set(req)) == len(req)
    reqset = set(req)

    A, B, C = {}, {}, {}
    reA = re.compile(r'CHECK root \[([0-9, ]*)\] g (\d+) .*?max expected cost over all streams = ([0-9/]+) = '
                     r'.*?claimed ([0-9/]+) = .*?; (PASS|FAIL);')
    reB = re.compile(r'UBCHECK2 g (\d+) root \[([0-9, ]*)\]: max expected cost over all streams = ([0-9/]+) = '
                     r'.*?claimed ([0-9/]+) ; (PASS|FAIL) ;')
    nconf = 0
    for pat in globs['A']:
        for fn in glob.glob(pat):
            mt = os.path.getmtime(fn)
            for line in open(fn):
                m = reA.match(line)
                if m and int(m.group(2)) == g:
                    r = tuple(int(x) for x in m.group(1).split(',') if x.strip())
                    rec_ = (mt, Fraction(m.group(3)), Fraction(m.group(4)), m.group(5) == 'PASS', fn)
                    if r in A and A[r][1] != rec_[1]:
                        nconf += 1
                    if r not in A or mt > A[r][0]:
                        A[r] = rec_
    for pat in globs['B']:
        for fn in glob.glob(pat):
            mt = os.path.getmtime(fn)
            for line in open(fn):
                m = reB.match(line)
                if m and int(m.group(1)) == g:
                    r = tuple(int(x) for x in m.group(2).split(',') if x.strip())
                    rec_ = (mt, Fraction(m.group(3)), Fraction(m.group(4)), m.group(5) == 'PASS', fn)
                    if r in B and B[r][1] != rec_[1]:
                        nconf += 1
                    if r not in B or mt > B[r][0]:
                        B[r] = rec_
    for pat in globs['C']:
        for fn in glob.glob(pat):
            mt = os.path.getmtime(fn)
            for line in open(fn):
                line = line.strip()
                if not line:
                    continue
                d = json.loads(line)
                if int(d['g']) != g:
                    continue
                r = tuple(d['root'])
                cons = True
                for sigma, mu in (d.get('rootpath') or []):
                    if len(sigma) < len(r) and mu != {'0': '1'}:
                        cons = False
                rec_ = (mt, bool(d['pass']), Fraction(d['claimed']), str(d.get('mode', 'verify')),
                        Fraction(d['max_achieved']) if d.get('max_achieved') not in (None, 'None') else None, cons,
                        bool(d.get('attained')), fn)
                if r not in C or mt > C[r][0]:
                    C[r] = rec_
    val = {}
    missA, missB, missC, disAB, badC, incons, notclaim = [], [], [], [], [], [], []
    for r in req:
        a, b, c = A.get(r), B.get(r), C.get(r)
        if a is None:
            missA.append(r)
        if b is None:
            missB.append(r)
        if needC and c is None:
            missC.append(r)
        if a is None or b is None:
            continue
        if a[1] != b[1]:
            disAB.append(r)
            continue
        v = a[1]
        if not a[3]:
            notclaim.append(r)
        if needC:
            if c is None:
                continue
            if c[3].startswith('exact'):
                okc = (c[4] == v)
            else:
                okc = c[1] and c[2] == a[2] and v <= c[2]
            if not okc:
                badC.append(r)
                continue
            if not c[5]:
                incons.append(r)
                continue
        val[r] = v
    P = lambda L: [list(x) for x in L[:12]]
    print('AGG4 g %d tag %s: forced multisets beyond singletons (%s): %s' % (
        g, tag, fmspec, sorted(m for m in fm if len(m) > 1)))
    print('AGG4 g %d: required roots %d ; with M(r) from A = B%s: %d ; missing A %d %s ; missing B %d %s ; missing C %d %s ; '
          'A != B %d %s ; C not confirming %d %s ; inconsistent forced path %d %s ; conflicting duplicate records %d' % (
              g, len(req), ' and C' if needC else '', len(val), len(missA), P(missA), len(missB), P(missB),
              len(missC), P(missC), len(disAB), P(disAB), len(badC), P(badC), len(incons), P(incons), nconf))
    print('AGG4 g %d: roots whose certificate does NOT attain its own claim (exact maximum above the claimed value; '
          'M(r) is used): %d %s' % (g, len(notclaim), [(list(r), str(A[r][1]), str(A[r][2])) for r in notclaim[:8]]))
    out = dict(g=g, tag=tag, fm=fmspec, required=len(req), certified=len(val))
    if val:
        U = max(val.values())
        arg = sorted(r for r in val if val[r] == U)
        print('AGG4 g %d: max over certified roots U = %s units = %s g = %.12f ; attained at %d roots: %s' % (
            g, U, U / g, float(U / g), len(arg), [list(r) for r in arg[:90]]))
        top = sorted(val, key=lambda r: (-val[r], r))
        nxt = [r for r in top if val[r] < U][:8]
        print('AGG4 g %d: next values below the max: %s' % (
            g, [(list(r), str(val[r] / g), round(float(val[r] / g), 9)) for r in nxt]))
        if target is not None:
            above = sorted(r for r in val if val[r] > target)
            at = sorted(r for r in val if val[r] == target)
            print('AGG4 g %d: roots with M(r) > target %s: %d %s ; roots with M(r) == target: %d' % (
                g, target, len(above), [(list(r), str(val[r])) for r in above[:20]], len(at)))
            if fmspec == 'none' and g % 3 == 0 and target == Fraction(7 * g, 6):
                k = g // 3
                small = set((x, y) for x in range(1, k + 1) for y in range(1, k + 1))
                print('AGG4 g %d: {roots at 7/6} == {(a, b): a, b <= g/3}: %s (%d vs %d)' % (
                    g, set(at) == small, len(at), len(small)))
        complete = len(val) == len(req)
        print('AGG4 g %d: %s' % (g, ('COMPLETE: every required root has an exact maximum confirmed by A, B%s -> '
                                     'val_g <= %s (= %.12f)' % (' and C' if needC else '', U / g, float(U / g)))
                                 if complete else 'INCOMPLETE (%d of %d roots)' % (len(val), len(req))))
        out.update(U=str(U), U_over_g=str(U / g), argmax=[list(r) for r in arg], complete=complete,
                   values={','.join(map(str, r)): str(val[r]) for r in sorted(val)})
    else:
        print('AGG4 g %d: no certified root' % g)
    os.makedirs('out_agg', exist_ok=True)
    with open('out_agg/agg4_g%d_%s.json' % (g, tag), 'w') as f:
        json.dump(out, f)

if __name__ == '__main__':
    main()
