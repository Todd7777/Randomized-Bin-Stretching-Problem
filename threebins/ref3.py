#!/usr/bin/env python3
# ref3.py: a slow reference checker of rg3.cpp certificates in exact arithmetic.
# python3 ref3.py FILE [--procs P]

import sys
import time
from fractions import Fraction
from itertools import product, combinations_with_replacement

MAXDIGITS = 18
LAZY_F = 10 ** 6

class Fail(Exception):
    def __init__(self, check, state, reason):
        Exception.__init__(self, reason)
        self.check = check
        self.state = state
        self.reason = reason

def fm_feasible(cons):
    lows, ups, tcons = [], [], []
    for (a, bx, c0, s) in cons:
        if bx == 0:
            tcons.append((Fraction(a), Fraction(c0), s))
        elif bx > 0:
            ups.append((Fraction(-a, bx), Fraction(-c0, bx), s))
        else:
            lows.append((Fraction(a, -bx), Fraction(c0, -bx), s))
    for (la, lc, ls) in lows:
        for (ua, uc, us) in ups:
            tcons.append((la - ua, lc - uc, ls or us))
    lo = hi = None
    lo_s = hi_s = False
    for (a, c0, s) in tcons:
        if a == 0:
            if s:
                if not c0 < 0:
                    return False
            elif not c0 <= 0:
                return False
            continue
        v = -c0 / a
        if a > 0:
            if hi is None or v < hi:
                hi, hi_s = v, s
            elif v == hi and s:
                hi_s = True
        else:
            if lo is None or v > lo:
                lo, lo_s = v, s
            elif v == lo and s:
                lo_s = True
    if lo is None or hi is None:
        return True
    if lo < hi:
        return True
    return lo == hi and not lo_s and not hi_s

def m4_system(nu, types):
    cons = [(-1, 0, 0, True),
            (1, 0, -1, False),
            (0, -1, 0, False),
            (0, 1, -1, True)]
    if nu == 1:
        cons.append((-1, 1, 0, True))
    else:
        cons.append((1, -1, 0, False))
    for (n, e, b) in types:
        if n == 0:
            cons.append((0, 1, e, False))
            cons.append((0, -1, -e, False))
            continue
        cons.append((b, -1, -e, False))
        cons.append((b - n, 1, e - b, True))
        if b >= 1:
            cons.append((1, 0, -1, True))
    return cons

def m4_allowed(nu, types):
    return fm_feasible(m4_system(nu, types))

_TAB = {(2, 0): [(3, 4), (1, 4), (1, 2)],
        (3, 0): [(2, 4), (1, 4), (1, 2), (1, 1)],
        (3, 1): [(4, 4), (3, 4), (1, 4), (1, 3)]}

def table_interval(n, e, b, nu):
    eps = e - nu
    if eps == -1:
        return (1, 4) if b == 0 else None
    if eps == n - 1:
        return (1, 4) if b == n else None
    return _TAB[(n, eps)][b]

def table_joint(nu, types):
    lo, hi = 1, 4
    for (n, e, b) in types:
        iv = table_interval(n, e, b, nu)
        if iv is None:
            return None
        lo = max(lo, iv[0])
        hi = min(hi, iv[1])
    return (lo, hi) if lo <= hi else None

def can_split(H, cap):
    total = 0
    for i, h in enumerate(H):
        total += (i + 1) * h
    if total > 3 * cap:
        return False
    items = []
    for C in range(len(H), 0, -1):
        items.extend([C] * H[C - 1])
    states = {(0, 0, 0)}
    for C in items:
        nxt = set()
        for g in states:
            for i in range(3):
                if g[i] + C <= cap:
                    ng = list(g)
                    ng[i] += C
                    ng.sort()
                    nxt.add(tuple(ng))
        if not nxt:
            return False
        states = nxt
    return True

class Game:

    def __init__(self, k, r, w):
        self.k, self.r, self.w = k, r, list(w)
        self.K = len(self.w)
        self.F = k * r
        self.W = sum(self.w)
        self.cap = k - 1
        self.nf = k + 3 * self.K
        self.B = max(3 * self.F + 2, 3 * (k - 1), 1).bit_length()
        self.mask = (1 << self.B) - 1
        self.qoff = [self.B * (k + 3 * j) for j in range(self.K)]
        self._split = {}
        self._cnu = {}
        self._m4 = {}
        self._joint = {}
        self._resp = {}

    def in_bounds(self, N, H, q):
        return (N <= 3 * self.F and max(H) <= 3 * (self.k - 1)
                and max(q) <= 3 * self.F + 2)

    def encode(self, vals):
        key = 0
        s = 0
        for v in vals:
            key |= v << s
            s += self.B
        return key

    def decode(self, key):
        B, m = self.B, self.mask
        return [(key >> (B * i)) & m for i in range(self.nf)]

    def splits(self, H):
        v = self._split.get(H)
        if v is None:
            v = can_split(H, self.cap)
            self._split[H] = v
        return v

    def _cnu_gen(self, N, H):
        F, r, B = self.F, self.r, self.B
        for nu in (0, 1):
            if N == 0 and nu == 0:
                continue
            for c in range(F):
                N2 = N + c + nu
                if N2 > 3 * F:
                    break
                C = c // r
                if C >= 1:
                    H2 = list(H)
                    H2[C - 1] += 1
                    H2 = tuple(H2)
                    if not self.splits(H2):
                        continue
                else:
                    H2 = H
                pre = N2
                s = B
                for h in H2:
                    pre |= h << s
                    s += B
                yield (c, nu, pre)

    def cnu(self, N, H):
        if self.F > LAZY_F:
            return self._cnu_gen(N, H)
        ck = (N, H)
        L = self._cnu.get(ck)
        if L is None:
            L = list(self._cnu_gen(N, H))
            self._cnu[ck] = L
        return L

    def m4(self, nu, types):
        ck = (nu, tuple(sorted(types)))
        v = self._m4.get(ck)
        if v is None:
            v = m4_allowed(nu, ck[1])
            self._m4[ck] = v
        return v

    def joint(self, N, ne, nu):
        ck = (N == 0, ne, nu)
        L = self._joint.get(ck)
        if L is not None:
            return L
        L = []
        K = self.K
        if N == 0:
            if nu == 1:
                L.append(((7,) * K, False))
        else:
            per = []
            for (n, e) in ne:
                byb = {}
                for o in range(8):
                    ok = True
                    b = 0
                    for i in range(3):
                        bit = (o >> i) & 1
                        if i < 3 - n:
                            if bit == 0:
                                ok = False
                                break
                        elif bit == 0:
                            b += 1
                    if ok:
                        byb.setdefault(b, []).append(o)
                per.append(sorted(byb.items()))
            for choice in product(*per):
                types = tuple((ne[j][0], ne[j][1], choice[j][0]) for j in range(K))
                if self.m4(nu, types):
                    allb = all(ch[0] >= 1 for ch in choice)
                    for os in product(*[ch[1] for ch in choice]):
                        L.append((os, allb))
        self._joint[ck] = L
        return L

    def resp(self, j, q, c, o):
        ck = (j, q, c, o)
        R = self._resp.get(ck)
        if R is None:
            off, B, m = self.qoff[j], self.B, self.mask
            seen = []
            for i in range(3):
                nq = list(q)
                nq[i] += c + ((o >> i) & 1)
                nq.sort()
                if nq[2] > m:
                    continue
                code = (nq[0] << off) | (nq[1] << (off + B)) | (nq[2] << (off + 2 * B))
                if code not in seen:
                    seen.append(code)
            R = tuple(seen)
            self._resp[ck] = R
        return R

    def unpack(self, key):
        k, K = self.k, self.K
        f = self.decode(key)
        N = f[0]
        H = tuple(f[1:k])
        qs = [tuple(f[k + 3 * j:k + 3 * j + 3]) for j in range(K)]
        ne = tuple((3 - q.count(0), q[0] + q[1] + q[2] - N) for q in qs)
        return N, H, qs, ne

    def payoff(self, key):
        N, H, qs, ne = self.unpack(key)
        return sum(self.w[j] * qs[j][2] for j in range(self.K))

    def iter_nonidle(self, key):
        N, H, qs, ne = self.unpack(key)
        K = self.K
        jc = (self.joint(N, ne, 0), self.joint(N, ne, 1))
        for (c, nu, pre) in self.cnu(N, H):
            for (os, allb) in jc[nu]:
                if allb and c == 0 and nu == 0:
                    continue
                yield c, nu, os, pre, [self.resp(j, qs[j], c, os[j]) for j in range(K)]

    def check_moves(self, key, T, D):
        N, H, qs, ne = self.unpack(key)
        K = self.K
        jc = (self.joint(N, ne, 0), self.joint(N, ne, 1))
        resp = self.resp
        cnt = idle = 0
        for (c, nu, pre) in self.cnu(N, H):
            for (os, allb) in jc[nu]:
                if allb and c == 0 and nu == 0:
                    idle += 1
                    continue
                cnt += 1
                ok = False
                if K == 1:
                    for c1 in resp(0, qs[0], c, os[0]):
                        t2 = D.get(pre | c1)
                        if t2 is not None and t2 <= T:
                            ok = True
                            break
                elif K == 2:
                    r2 = resp(1, qs[1], c, os[1])
                    for c1 in resp(0, qs[0], c, os[0]):
                        p1 = pre | c1
                        for c2 in r2:
                            t2 = D.get(p1 | c2)
                            if t2 is not None and t2 <= T:
                                ok = True
                                break
                        if ok:
                            break
                else:
                    lists = [resp(j, qs[j], c, os[j]) for j in range(K)]
                    for combo in product(*lists):
                        s = pre
                        for x in combo:
                            s |= x
                        t2 = D.get(s)
                        if t2 is not None and t2 <= T:
                            ok = True
                            break
                if not ok:
                    return cnt, idle, (c, nu, os)
        return cnt, idle, None

def bits_str(o):
    return ''.join(str((o >> i) & 1) for i in range(3))

def parse_num(t, where):
    if len(t) > MAXDIGITS or not t.isdigit():
        raise Fail(1, where[0], 'line %d: %r is not a decimal integer of at most %d digits'
                   % (where[1], t[:40], MAXDIGITS))
    return int(t)

def read_cert(path):
    viol = {}

    def bad(check, state, reason):
        if check not in viol:
            viol[check] = (state, reason)

    g = None
    keys, Ts, D = [], [], {}
    k = r = K = T0 = n = F = 0
    w = []
    ntok = 0
    lineno = 0
    have_header = False
    with open(path, 'rb') as fh:
        for raw in fh:
            lineno += 1
            line = raw[:-1] if raw.endswith(b'\n') else raw
            s = line.lstrip(b' \t')
            if not s or s[:1] == b'#':
                continue
            if b'\r' in line or b'\x0b' in line or b'\x0c' in line:
                raise Fail(1, len(keys) if have_header else -1,
                           'line %d: separator other than space or tab' % lineno)
            toks = line.split()
            if not have_header:
                if toks[0] != b'RG3CERT':
                    raise Fail(1, -1, 'line %d: header must start with RG3CERT' % lineno)
                nums = [parse_num(t, (-1, lineno)) for t in toks[1:]]
                if len(nums) < 3:
                    raise Fail(1, -1, 'line %d: header too short' % lineno)
                k, r, K = nums[0], nums[1], nums[2]
                if not 1 <= K <= 8:
                    raise Fail(1, -1, 'header: K = %d not in [1, 8]' % K)
                if len(nums) != K + 5:
                    raise Fail(1, -1, 'header: %d tokens, expected %d' % (len(toks), K + 6))
                w = nums[3:3 + K]
                T0 = nums[3 + K]
                n = nums[4 + K]
                if k < 2 or r < 1 or min(w) < 1 or n < 1:
                    raise Fail(1, -1, 'header: value out of range (k >= 2, r >= 1, w >= 1, n >= 1)')
                g = Game(k, r, w)
                F = g.F
                ntok = k + 3 * K + 1
                have_header = True
                continue
            sid = len(keys)
            if sid >= n:
                raise Fail(1, -1, 'line %d: data after the %d state lines' % (lineno, n))
            if len(toks) != ntok:
                raise Fail(1, sid, 'line %d: %d tokens, expected %d' % (lineno, len(toks), ntok))
            if not all(len(t) <= MAXDIGITS and t.isdigit() for t in toks):
                for t in toks:
                    parse_num(t, (sid, lineno))
            vals = [int(t) for t in toks]
            N = vals[0]
            H = tuple(vals[1:k])
            q = vals[k:k + 3 * K]
            T = vals[-1]
            for j in range(K):
                if not q[3 * j] <= q[3 * j + 1] <= q[3 * j + 2]:
                    raise Fail(1, sid, 'line %d: triple of copy %d not sorted' % (lineno, j + 1))
            if sid == 0:
                if N != 0 or any(H) or any(q):
                    bad(2, 0, 'state 0 is not the root')
                elif T > T0:
                    bad(2, 0, 'root potential %d > T0 %d' % (T, T0))
            sumH = sum((i + 1) * h for i, h in enumerate(H))
            if N > 3 * F:
                bad(4, sid, 'N = %d > 3F = %d' % (N, 3 * F))
            elif not g.splits(H):
                bad(4, sid, 'H does not split into three groups with sums <= k - 1')
            elif sumH > 0 and N < r * sumH + 1:
                bad(4, sid, 'N = %d < r sum(H) + 1 = %d' % (N, r * sumH + 1))
            elif N == 0 and any(q):
                bad(4, sid, 'N = 0 but a rounded load is positive')
            elif N >= 1:
                for j in range(K):
                    qq = q[3 * j:3 * j + 3]
                    nj = 3 - qq.count(0)
                    ej = sum(qq) - N
                    if nj < 1 or ej < 0 or ej > nj - 1:
                        bad(4, sid, 'copy %d: n = %d, e = %d not in [0, n - 1]' % (j + 1, nj, ej))
                        break

            P = sum(w[j] * q[3 * j + 2] for j in range(K))
            if P > T:
                bad(5, sid, 'payoff %d > T = %d' % (P, T))
            if g.in_bounds(N, H, q):
                key = g.encode(vals[:-1])
                if key in D:
                    if 3 not in viol:
                        bad(3, sid, 'same key as state %d' % keys.index(key))
                else:
                    D[key] = T
            else:
                key = None
                if 4 not in viol:
                    bad(4, sid, 'value out of range')
            keys.append(key)
            Ts.append(T)
    if not have_header:
        raise Fail(1, -1, 'no header line')
    if len(keys) != n:
        raise Fail(1, -1, 'file has %d state lines, header says %d' % (len(keys), n))
    return dict(game=g, keys=keys, Ts=Ts, D=D, viol=viol, k=k, r=r, K=K, w=w, T0=T0, n=n)

_GL = {}

def _chunk(args):
    a, b = args
    g, keys, Ts, D = _GL['g'], _GL['keys'], _GL['Ts'], _GL['D']
    tot = idl = 0
    for sid in range(a, b):
        cnt, idle, bm = g.check_moves(keys[sid], Ts[sid], D)
        tot += cnt
        idl += idle
        if bm is not None:
            return tot, idl, sid, bm
    return tot, idl, None, None

def describe(g, key, bm):
    c, nu, os = bm
    N, H, qs, ne = g.unpack(key)
    return ('no response for move c = %d nu = %d bits %s at N = %d q %s'
            % (c, nu, ' '.join(bits_str(o) for o in os), N,
               ' '.join(','.join(map(str, q)) for q in qs)))

def check6(cert, procs=1):
    g, keys, Ts, D = cert['game'], cert['keys'], cert['Ts'], cert['D']
    n = len(keys)
    tot = idl = 0
    if procs <= 1:
        for sid in range(n):
            cnt, idle, bm = g.check_moves(keys[sid], Ts[sid], D)
            tot += cnt
            idl += idle
            if bm is not None:
                raise Fail(6, sid, describe(g, keys[sid], bm))
        return tot, idl
    import multiprocessing as mp
    _GL.update(g=g, keys=keys, Ts=Ts, D=D)
    step = max(1, min(20000, n // (procs * 8) + 1))
    chunks = [(a, min(n, a + step)) for a in range(0, n, step)]
    ctx = mp.get_context('fork')
    pool = ctx.Pool(procs)
    failure = None
    try:
        for res in pool.imap_unordered(_chunk, chunks):
            tot += res[0]
            idl += res[1]
            if res[2] is not None:
                failure = (res[2], res[3])
                break
    finally:
        pool.terminate()
        pool.join()
    if failure is not None:
        raise Fail(6, failure[0], describe(g, keys[failure[0]], failure[1]))
    return tot, idl

def check_file(path, procs=1):
    t0 = time.time()
    cert = read_cert(path)
    viol = cert['viol']
    if viol:
        c = min(viol)
        raise Fail(c, viol[c][0], viol[c][1])
    t1 = time.time()
    m, idle = check6(cert, procs)
    t2 = time.time()
    g = cert['game']
    line = ('PASS k %d r %d weights %s T0 %d states %d moves %d bound %d/%d'
            % (cert['k'], cert['r'], ','.join(map(str, cert['w'])), cert['T0'], cert['n'],
               m, cert['T0'], g.W * g.F))
    info = 'idle %d read %.1fs moves %.1fs' % (idle, t1 - t0, t2 - t1)
    return line, info

def split_brute(H, cap):
    m = len(H)
    rng = [range(h + 1) for h in H]
    for g1 in product(*rng):
        s1 = sum((i + 1) * g1[i] for i in range(m))
        if s1 > cap:
            continue
        rest = [H[i] - g1[i] for i in range(m)]
        for g2 in product(*[range(x + 1) for x in rest]):
            s2 = sum((i + 1) * g2[i] for i in range(m))
            if s2 > cap:
                continue
            s3 = sum((i + 1) * (rest[i] - g2[i]) for i in range(m))
            if s3 <= cap:
                return True
    return False

def selftest():
    errors = 0
    types = [(n, e, b) for n in (1, 2, 3) for e in range(n) for b in range(n + 1)]
    Dg = 36
    pts = [(i, j) for i in range(1, Dg + 1) for j in range(Dg)]

    def grid_ok(nu, tps):
        for (i, j) in pts:
            if (1 if j < i else 0) != nu:
                continue
            good = True
            for (n, e, b) in tps:
                if b >= 1 and i >= Dg:
                    good = False
                    break
                if not (b * i <= e * Dg + j < b * Dg + (n - b) * i):
                    good = False
                    break
            if good:
                return True
        return False

    count = allowed = 0
    for size in (1, 2, 3):
        for tps in combinations_with_replacement(types, size):
            for nu in (0, 1):
                a = m4_allowed(nu, tps)
                gr = grid_ok(nu, tps)
                tb = table_joint(nu, tps) is not None
                count += 1
                allowed += a
                if a != gr or a != tb:
                    errors += 1
                    print('M4 mismatch nu %d types %s: elim %s grid %s table %s'
                          % (nu, tps, a, gr, tb))
    print('selftest M4: %d systems (1 to 3 copies), %d allowed, elimination = grid = table'
          % (count, allowed) if errors == 0 else 'selftest M4: %d errors' % errors)
    Df = 6
    e2 = 0
    for (n, e, b) in types:
        for i in range(1, Df + 1):
            for j in range(Df):
                formula = (b == 0 or i < Df) and b * i <= e * Df + j < b * Df + (n - b) * i
                found = False
                r0 = range(3 * i, 3 * Df)
                r1 = range(0, 3 * i)
                target = 3 * (e * Df + j)
                for fs in product(*([r0] * b + [r1] * (n - b))):
                    if sum(fs) == target:
                        found = True
                        break
                if found != formula:
                    e2 += 1
                    print('box-sum mismatch type %s t=%d/%d x=%d/%d' % ((n, e, b), i, Df, j, Df))
    errors += e2
    print('selftest box sums: %s' % ('ok' if e2 == 0 else '%d errors' % e2))
    for nu in (0, 1):
        if m4_allowed(nu, [(0, 0, 0)]) != (nu == 1):
            errors += 1
            print('N = 0 mismatch nu %d' % nu)
    e3 = 0
    tested = 0
    for k in range(2, 7):
        cap = k - 1
        m = k - 1

        def rec(i, cur, total):
            if i == m:
                yield tuple(cur)
                return
            C = i + 1
            h = 0
            while total + C * h <= 3 * cap + C:
                cur.append(h)
                for x in rec(i + 1, cur, total + C * h):
                    yield x
                cur.pop()
                h += 1
        for H in rec(0, [], 0):
            tested += 1
            if can_split(H, cap) != split_brute(H, cap):
                e3 += 1
                print('split mismatch k %d H %s' % (k, H))
    errors += e3
    print('selftest splits: %d multisets, %s' % (tested, 'ok' if e3 == 0 else '%d errors' % e3))
    print('SELFTEST %s' % ('PASS' if errors == 0 else 'FAIL (%d errors)' % errors))
    return errors == 0

def main(argv):
    if len(argv) >= 2 and argv[1] == '--selftest':
        return 0 if selftest() else 1
    if len(argv) < 2:
        print('usage: ref3.py CERT [--procs P] | ref3.py --selftest')
        return 3
    path = argv[1]
    procs = 1
    if '--procs' in argv:
        procs = int(argv[argv.index('--procs') + 1])
    try:
        line, info = check_file(path, procs)
    except Fail as f:
        print('FAIL check %d state %d: %s' % (f.check, f.state, f.reason))
        sys.stdout.flush()
        return 1
    print(line)
    sys.stdout.flush()
    sys.stderr.write('ref3: %s\n' % info)
    return 0

if __name__ == '__main__':
    try:
        rc = main(sys.argv)
    except MemoryError:
        print('ERROR out of memory')
        rc = 3
    except Exception as ex:
        import traceback
        traceback.print_exc()
        print('ERROR internal: %r' % (ex,))
        rc = 3
    sys.exit(rc)
