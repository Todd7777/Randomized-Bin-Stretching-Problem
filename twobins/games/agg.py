#!/usr/bin/env python
# agg.py: combines rooted certificates of the two-bin game and their check logs into one upper bound.
# python3 agg.py G [LOG ...] [split=a:b,...]   (reads out/rcert_gG_*.json)
import sys
import json
import glob
import re
from fractions import Fraction

g = int(sys.argv[1])
split = []
args = []
for x in sys.argv[2:]:
    if x.startswith('split='):
        split = [tuple(int(y) for y in r.split(':')) for r in x[6:].split(',') if r]
    else:
        args.append(x)
sys.argv = sys.argv[:2] + args
certs = {}
for fn in glob.glob('out/rcert_g%d_*.json' % g):
    d = json.load(open(fn))
    certs[tuple(d['root'])] = Fraction(d['value_units'])
need = set((a, b) for a in range(1, g) for b in range(1, g + 1)) | {(g,)}
for (a, b) in split:
    assert a + b < g
    need.discard((a, b))
    need |= set((a, b, c) for c in range(1, g + 1))
missing = sorted(need - set(certs))
extra = sorted(set(certs) - need)
passA, passB, failA, failB = set(), set(), set(), set()
for fn in sys.argv[2:]:
    for line in open(fn):
        m = re.match(r'CHECK root \[([0-9, ]*)\] g (\d+) .*claimed ([0-9/]+) = .*; (PASS|FAIL);', line)
        if m and int(m.group(2)) == g:
            r = tuple(int(x) for x in m.group(1).split(',') if x.strip())
            ok = m.group(4) == 'PASS' and r in certs and Fraction(m.group(3)) == certs[r]
            (passA if ok else failA).add(r)
        m = re.match(r'UBCHECK2 g (\d+) root \[([0-9, ]*)\]: .* claimed ([0-9/]+) ; (PASS|FAIL) ;', line)
        if m and int(m.group(1)) == g:
            r = tuple(int(x) for x in m.group(2).split(',') if x.strip())
            ok = m.group(4) == 'PASS' and r in certs and Fraction(m.group(3)) == certs[r]
            (passB if ok else failB).add(r)
allc = certs
certs = {r: v for r, v in allc.items() if r in need}
for r in sorted(set(allc) - need):
    print('AGG g %d: extra certificate %s (value %s g) not used; checkers: A %s, B %s' % (
        g, r, allc[r] / g, 'PASS' if r in passA else ('FAIL' if r in failA else '-'),
        'PASS' if r in passB else ('FAIL' if r in failB else '-')))
failA &= set(certs)
failB &= set(certs)
U = max(certs.values()) if certs else None
arg = sorted([r for r in certs if certs[r] == U]) if certs else []
top = sorted(certs, key=lambda r: -certs[r])[:8]
print('AGG g %d: roots %d (missing %d, extra %d); tbgcheckr PASS %d FAIL %d ; ubcheck2 PASS %d FAIL %d' % (
    g, len(certs), len(missing), len(extra), len(passA & set(certs)), len(failA), len(passB & set(certs)), len(failB)))
if U is not None:
    print('AGG g %d: max over roots U = %s units = %s g = %.12f ; attained at %s' % (g, U, U / g, float(U / g), arg))
    print('AGG g %d: top roots %s' % (g, [(r, str(certs[r] / g), round(float(certs[r] / g), 9)) for r in top]))
complete = not missing and not failA and not failB and passA >= set(certs) and passB >= set(certs)
print('AGG g %d: %s' % (g, 'COMPLETE: every root certified by both checkers -> val_g <= %s' % (U / g) if complete
                        else 'INCOMPLETE (missing %s ; failA %s ; failB %s)' % (missing[:10], sorted(failA)[:10],
                                                                               sorted(failB)[:10])))
