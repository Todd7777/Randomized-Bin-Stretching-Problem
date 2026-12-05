#!/usr/bin/env python3
# sim.py: the second two-bin simulator. Runs the lottery of an rg2.cpp certificate on real inputs, in exact arithmetic.
# python3 sim.py CERT exhaustive D=60 L=4 [procs=P]   (or random n=100000 seed=1, special, beam L=12 B=2000 D=N)
import sys
import os
import time
import random
from fractions import Fraction
from math import gcd

def cdiv(a, b):
    return -((-a) // b)

def lcm(a, b):
    return a // gcd(a, b) * b

def splits(H, cap):
    tot = sum(H)
    if tot > 2 * cap:
        return False
    lo = tot - cap
    if lo <= 0:
        return True
    m = 1
    for x in H:
        m |= m << x
    m &= (1 << (cap + 1)) - 1
    return (m >> lo) != 0

class Cert:
    def __init__(self, path):
        t0 = time.time()
        with open(path) as f:
            head = f.readline().split()

            def g(name):
                return head[head.index(name) + 1]
            self.k = int(g('k'))
            self.r = int(g('r'))
            self.x2 = int(g('x2'))
            self.w = [int(x) for x in g('weights').split(',')]
            self.root = int(g('root'))
            D = {}
            hc = {}
            pc = {}
            for line in f:
                if line[0] == '#' or not line.strip():
                    continue
                a, b, c = line.split('|')
                N, T = a.split()
                b = b.strip()
                H = () if b == '-' else tuple(sorted(int(x) for x in b.split()))
                H = hc.setdefault(H, H)
                P = tuple(pc.setdefault(qq, tuple(int(y) for y in qq.split(','))) for qq in c.split())
                D[(H, int(N), P)] = int(T)
        self.D = D
        self.K = len(self.w)
        self.W = sum(self.w)
        self.F = self.k * self.r
        self.path = path
        print('cert %s: k %d r %d F %d x2 %d weights %s K %d, %d states, root %d, bound %s (%.0fs load)'
              % (path, self.k, self.r, self.F, self.x2, self.w, self.K, len(D), self.root,
                 Fraction(self.root, self.W * self.F), time.time() - t0), flush=True)
        root = ((), 0, tuple((0, 0) for _ in range(self.K)))
        assert D.get(root) == self.root, 'root state missing or wrong potential'

class SimFail(Exception):
    pass

class Stats:
    def __init__(self):
        self.nodes = 0
        self.steps = 0
        self.fail = 0
        self.fails = []
        self.bestX = Fraction(0)
        self.bestseq = None
        self.cnt = {}

    def inc(self, key, n=1):
        self.cnt[key] = self.cnt.get(key, 0) + n

    def merge(self, o):
        self.nodes += o.nodes
        self.steps += o.steps
        self.fail += o.fail
        self.fails += o.fails[:max(0, 20 - len(self.fails))]
        if o.bestX > self.bestX:
            self.bestX = o.bestX
            self.bestseq = o.bestseq
        for kk, v in o.cnt.items():
            self.inc(kk, v)

class Sim:

    def __init__(self, cert, M, tie='small', order='lex'):
        self.ct = cert
        self.M = M
        assert M % cert.F == 0
        self.q = M // cert.F
        self.tie = tie
        K = cert.K
        if order == 'lex':
            self.resp = list(range(1 << K))
        elif order == 'rev':
            self.resp = list(range((1 << K) - 1, -1, -1))
        else:
            self.resp = None
        self.pk = {}
        self.bestXi = -1

    def root(self):
        K = self.ct.K
        key = ((), 0, tuple((0, 0) for _ in range(K)))
        return (tuple((0, 0) for _ in range(K)), 0, (), self.ct.root, key)

    def splitsH(self, H):
        v = self.pk.get(H)
        if v is None:
            v = splits(H, self.ct.k - 1)
            self.pk[H] = v
        return v

    def check_node(self, st, stats):
        loads, V, H, T, key = st
        ct = self.ct
        P = key[2]
        X = 0
        pay = 0
        for j, (A, B) in enumerate(loads):
            mx = A if A > B else B
            u, v = P[j]
            if mx > v * self.q:
                raise SimFail('real max load exceeds v_j*q')
            X += ct.w[j] * mx
            pay += ct.w[j] * v
        if pay > T:
            raise SimFail('payoff sum w_j v_j %d > T %d' % (pay, T))
        if X * ct.F > ct.root * self.M:
            raise SimFail('BOUND EXCEEDED: X %d F %d root %d M %d' % (X, ct.F, ct.root, self.M))
        return X

    def step(self, st, S, stats):
        loads, V, H, Tprev, keyprev = st
        ct = self.ct
        q = self.q
        F = ct.F
        K = ct.K
        if not (0 < S <= self.M):
            raise SimFail('bad size')
        stats.steps += 1
        N = cdiv(V, q)
        P = []
        info = []
        for (A, B) in loads:
            ca = cdiv(A, q)
            cb = cdiv(B, q)
            if ca < cb:
                lo = 0
            elif cb < ca:
                lo = 1
            else:
                if self.tie == 'first':
                    lo = 0
                elif self.tie == 'small':
                    lo = 0 if A <= B else 1
                else:
                    lo = 0 if A >= B else 1
                if ca > 0:
                    stats.inc('tie_u_eq_v')
            if lo == 0:
                Llo, Lup, u, v = A, B, ca, cb
            else:
                Llo, Lup, u, v = B, A, cb, ca
            P.append((u, v))
            info.append((lo, Llo, Lup, u, v))
        key = (H, N, tuple(P))
        if key != keyprev:
            raise SimFail('state from real loads %r differs from chosen successor %r' % (key, keyprev))
        T = ct.D.get(key)
        if T is None:
            raise SimFail('OUTSIDE: state %r not in certificate' % (key,))
        if T > Tprev or T != Tprev:
            raise SimFail('potential mismatch %r vs %r' % (T, Tprev))
        c = cdiv(S, q) - 1
        t = S - c * q
        C = c // ct.r
        N2 = cdiv(V + S, q)
        nu = N2 - N - c
        if nu not in (0, 1):
            raise SimFail('nu = %d' % nu)
        if N == 0 and nu != 1:
            raise SimFail('nu = 0 at N = 0')
        if N2 > 2 * F:
            raise SimFail('volume cap violated (input not packable?)')
        gapV = N * q - V
        if t == gapV:
            stats.inc('t_eq_gapV')
        if c == 0 and nu == 0:
            stats.inc('c0nu0')
        if c == F - 1 and t == q:
            stats.inc('size_exactly_F')
        if t == q:
            stats.inc('size_exactly_c+1')
        if C == 0 and c > 0:
            stats.inc('coarse0_c>0')
        if C >= 1:
            H2 = tuple(sorted(H + (C,)))
            if not self.splitsH(H2):
                raise SimFail('Lemma (i) violated: H2 %r does not split' % (H2,))
        else:
            H2 = H
        pats = []
        free00 = free11 = False
        nfree = 0
        opts = []
        for j in range(K):
            lo, Llo, Lup, u, v = info[j]
            e = u + v - N
            if e not in (0, 1):
                raise SimFail('Lemma (ii): e = %d' % e)
            if u == 0 and e != 0:
                raise SimFail('Lemma (ii): u = 0 but e = 1')
            a = cdiv(Llo + S, q)
            b = cdiv(Lup + S, q)
            o = a - u - c
            o2 = b - v - c
            if o not in (0, 1) or o2 not in (0, 1):
                raise SimFail('overflow bit not 0/1')
            if u == 0:
                if (o, o2) != (1, nu):
                    raise SimFail('Lemma (iii) u=0 violated')
            elif e == 0 and nu == 1:
                if (o, o2) != (1, 1):
                    raise SimFail('Lemma (iii) e=0 nu=1 violated')
            elif e == 1 and nu == 0:
                if (o, o2) != (0, 0):
                    raise SimFail('Lemma (iii) e=1 nu=0 violated')
            else:
                nfree += 1
                if (o, o2) == (0, 0):
                    free00 = True
                if (o, o2) == (1, 1):
                    free11 = True
                if t == (u * q - Llo) or t == (v * q - Lup):
                    stats.inc('t_eq_gapL')
            pats.append((o, o2))
            sl = (a, v) if a <= v else (v, a)
            su = (u, b) if u <= b else (b, u)
            af = u + c + o
            slf = (af, v) if af <= v else (v, af)
            suf = (u, v + c + o2)
            if sl != slf or su != suf:
                raise SimFail('transition formula mismatch')
            opts.append((sl, su))
        if free00 and free11:
            raise SimFail('Lemma (iv) violated')
        if nfree >= 2:
            stats.inc('x2_relevant')
        D = ct.D
        chosen = None
        if self.resp is not None:
            for rsp in self.resp:
                P2 = tuple(opts[j][(rsp >> j) & 1] for j in range(K))
                T2 = D.get((H2, N2, P2))
                if T2 is not None and T2 <= T:
                    chosen = (rsp, P2, T2)
                    break
        else:
            for rsp in range(1 << K):
                P2 = tuple(opts[j][(rsp >> j) & 1] for j in range(K))
                T2 = D.get((H2, N2, P2))
                if T2 is not None and T2 <= T and (chosen is None or T2 < chosen[2]):
                    chosen = (rsp, P2, T2)
        if chosen is None:
            raise SimFail('STUCK: state %r T %d move c %d nu %d pats %r; options %r'
                          % (key, T, c, nu, pats, opts))
        rsp, P2, T2 = chosen
        if T2 < T:
            stats.inc('potential_drop')
        nl = []
        for j in range(K):
            lo = info[j][0]
            A, B = loads[j]
            upper = (rsp >> j) & 1
            target = lo if upper == 0 else 1 - lo
            if target == 0:
                A += S
            else:
                B += S
            nl.append((A, B))
        return (tuple(nl), V + S, H2, T2, (H2, N2, P2))

def run_sequence(ct, sizes, tie, order, stats, label=''):
    M = ct.F
    for s in sizes:
        M = lcm(M, s.denominator)
    sim = Sim(ct, M, tie, order)
    st = sim.root()
    best = Fraction(0)
    try:
        sim.check_node(st, stats)
        for i, s in enumerate(sizes):
            S = s.numerator * (M // s.denominator)
            st = sim.step(st, S, stats)
            X = sim.check_node(st, stats)
            stats.nodes += 1
            E = Fraction(X, ct.W * M)
            if E > best:
                best = E
            if E > stats.bestX:
                stats.bestX = E
                stats.bestseq = (label, [str(x) for x in sizes[:i + 1]])
    except SimFail as ex:
        stats.fail += 1
        if len(stats.fails) < 20:
            stats.fails.append((label, [str(x) for x in sizes], str(ex)[:600]))
    return best

def packable(sizes):
    M = 1
    for s in sizes:
        M = lcm(M, s.denominator)
    ints = [s.numerator * (M // s.denominator) for s in sizes]
    tot = sum(ints)
    if tot > 2 * M or any(x > M for x in ints):
        return False
    lo = tot - M
    if lo <= 0:
        return True
    if M > 4 * 10 ** 6:
        if len(ints) > 18:
            raise ValueError('packable: input too fine and too long to decide')
        sums = {0}
        for x in ints:
            sums |= {y + x for y in sums if y + x <= M}
        return any(y >= lo for y in sums)
    m = 1
    mask = (1 << (M + 1)) - 1
    for x in ints:
        m = (m | (m << x)) & mask
    return (m >> lo) != 0

_G = {}

def _dfs(sim, st, bits, total, depth, L, D, unit, stats, seq, maskD):
    X = sim.check_node(st, stats)
    stats.nodes += 1
    if X > sim.bestXi:
        sim.bestXi = X
        E = Fraction(X, sim.ct.W * sim.M)
        if E > stats.bestX:
            stats.bestX = E
            stats.bestseq = ('D=%d' % D, ['%d/%d' % (j, D) for j in seq])
    if depth == L:
        return
    for j in range(1, D + 1):
        nt = total + j
        if nt > 2 * D:
            break
        nb = (bits | (bits << j)) & maskD
        lo = nt - D
        if lo > 0 and (nb >> lo) == 0:
            continue
        seq.append(j)
        try:
            st2 = sim.step(st, j * unit, stats)
            _dfs(sim, st2, nb, nt, depth + 1, L, D, unit, stats, seq, maskD)
        except SimFail as ex:
            stats.fail += 1
            if len(stats.fails) < 20:
                stats.fails.append(('D=%d' % D, ['%d/%d' % (x, D) for x in seq], str(ex)[:600]))
        seq.pop()

def _task(args):
    prefix, = args
    ct = _G['ct']
    D, L, tie, order = _G['D'], _G['L'], _G['tie'], _G['order']
    M = lcm(D, ct.F)
    unit = M // D
    sim = Sim(ct, M, tie, order)
    stats = Stats()
    maskD = (1 << (D + 1)) - 1
    st = sim.root()
    bits, total = 1, 0
    try:
        for j in prefix[:-1]:
            st = sim.step(st, j * unit, Stats())
            bits = (bits | (bits << j)) & maskD
            total += j
        j = prefix[-1]
        st = sim.step(st, j * unit, stats)
        bits = (bits | (bits << j)) & maskD
        total += j
    except SimFail as ex:
        stats.fail += 1
        stats.fails.append(('D=%d' % D, ['%d/%d' % (x, D) for x in prefix], str(ex)[:600]))
        return stats
    try:
        _dfs(sim, st, bits, total, len(prefix), L, D, unit, stats, list(prefix), maskD)
    except SimFail as ex:
        stats.fail += 1
        stats.fails.append(('D=%d' % D, ['%d/%d' % (x, D) for x in prefix], str(ex)[:600]))
    return stats

def beam(ct, D, L, B, extra, tie, order, seed):
    rng = random.Random(seed)
    M = lcm(D * extra, ct.F)
    U = M // D
    e1 = M // (D * extra)
    cands = set([e1, 2 * e1])
    for j in range(1, D + 1):
        for d in (-1, 0, 1):
            S = j * U + d * e1
            if 0 < S <= M:
                cands.add(S)
    cands = sorted(cands)
    sim = Sim(ct, M, tie, order)
    stats = Stats()
    st = sim.root()
    sim.check_node(st, stats)
    maskM = (1 << (M + 1)) - 1
    bm = [(st, (), 1, 0)]
    t0 = time.time()
    for depth in range(L):
        ch = []
        for (st, seq, bits, tot) in bm:
            for S in cands:
                nt = tot + S
                if nt > 2 * M:
                    break
                nb = (bits | (bits << S)) & maskM
                lo = nt - M
                if lo > 0 and (nb >> lo) == 0:
                    continue
                try:
                    st2 = sim.step(st, S, stats)
                    X = sim.check_node(st2, stats)
                except SimFail as ex:
                    stats.fail += 1
                    if len(stats.fails) < 20:
                        stats.fails.append(('beam', ['%d/%d' % (x, M) for x in seq + (S,)], str(ex)[:600]))
                    continue
                stats.nodes += 1
                E = Fraction(X, ct.W * M)
                if E > stats.bestX:
                    stats.bestX = E
                    stats.bestseq = ('beam M=%d' % M, [str(Fraction(x, M)) for x in seq + (S,)])
                ch.append((st2[3], X, rng.random(), st2, seq + (S,), nb, nt))
        ch.sort(key=lambda z: (-z[0], -z[1], z[2]))
        keep = ch[:B // 2]
        rest = ch[B // 2:]
        rng.shuffle(rest)
        keep += rest[:B - len(keep)]
        bm = [(z[3], z[4], z[5], z[6]) for z in keep]
        print('   beam depth %d: %d children, best E %s = %.6f (%.0fs)' % (
            depth + 1, len(ch), stats.bestX, float(stats.bestX), time.time() - t0), flush=True)
        if not bm:
            break
    return stats

def exhaustive(ct, D, L, tie, order, procs):
    import multiprocessing as mp
    _G.update(ct=ct, D=D, L=L, tie=tie, order=order)
    stats = Stats()
    M = lcm(D, ct.F)
    sim = Sim(ct, M, tie, order)
    st = sim.root()
    sim.check_node(st, stats)
    tasks = []
    if L <= 1:
        tasks = [((j,),) for j in range(1, D + 1)]
    else:
        for j1 in range(1, D + 1):
            try:
                s1 = sim.step(st, j1 * (M // D), stats)
                X = sim.check_node(s1, stats)
            except SimFail as ex:
                stats.fail += 1
                if len(stats.fails) < 20:
                    stats.fails.append(('D=%d' % D, ['%d/%d' % (j1, D)], str(ex)[:600]))
                continue
            stats.nodes += 1
            E = Fraction(X, ct.W * M)
            if E > stats.bestX:
                stats.bestX = E
                stats.bestseq = ('D=%d' % D, ['%d/%d' % (j1, D)])
            for j2 in range(1, D + 1):
                if j1 + j2 <= 2 * D and (j1 + j2 <= D or True):
                    tasks.append(((j1, j2),))
    random.Random(7).shuffle(tasks)
    t0 = time.time()
    with mp.Pool(procs) as pool:
        for i, s in enumerate(pool.imap_unordered(_task, tasks, chunksize=1)):
            stats.merge(s)
            if (i + 1) % max(1, len(tasks) // 10) == 0:
                print('   %d/%d tasks, %d nodes, %d fails, best E %s = %.6f (%.0fs)' % (
                    i + 1, len(tasks), stats.nodes, stats.fail, stats.bestX, float(stats.bestX),
                    time.time() - t0), flush=True)
    return stats

def fam_partition(rng, F):
    dens = [F, 2 * F, 3 * F, 4 * F, 6 * F, 12 * F, 60 * F, 7, 11, 13, 97, 1000, 997, 1009 * F, 3, 6, 9, 18]
    jobs = []
    for b in range(2):
        cap = Fraction(1) if rng.random() < 0.8 else Fraction(rng.randint(1, 100), 100)
        left = cap
        while left > 0:
            den = rng.choice(dens)
            mode = rng.random()
            if mode < 0.3:
                x = Fraction(rng.randint(1, den), den)
            elif mode < 0.5:
                c = rng.randint(1, F)
                eps = Fraction(rng.choice([0, 1, -1]), rng.choice([F * 7, F * 1000, F * 64]))
                x = Fraction(c, F) + eps
            elif mode < 0.75:
                x = Fraction(1, rng.choice([F * 5, F * 13, 1000, 997, 4 * F, 2 * F + 1]))
            else:
                x = Fraction(rng.randint(1, 3), 3) + Fraction(rng.choice([0, 1, -1]), rng.choice([F * 9, 1000, 81]))
            if x <= 0:
                continue
            if x > left:
                x = left
            jobs.append(x)
            left -= x
            if rng.random() < 0.05:
                break
    rng.shuffle(jobs)
    return jobs

def fam_sand_big(rng, F):
    n = rng.choice([F, 2 * F, 3 * F, 5 * F, 7, 13, 97, 200, 333])
    sand = Fraction(1, n)
    a = rng.randint(1, max(1, n // 2))
    b = rng.randint(0, max(0, n // 2))
    jobs = [sand] * (a + b)
    big1 = 1 - a * sand
    big2 = 1 - b * sand
    bigs = []
    if rng.random() < 0.5:
        bigs = [big1, big2]
    else:
        for big in (big1, big2):
            if big <= 0:
                continue
            cut = Fraction(rng.randint(1, 5), 6) * big
            if rng.random() < 0.5:
                bigs += [cut, big - cut]
            else:
                bigs.append(big)
    bigs = [x for x in bigs if x > 0]
    rng.shuffle(bigs)
    return jobs + bigs

def fam_boundary(rng, F):
    for _ in range(100):
        L = rng.randint(2, 9)
        jobs = []
        for _ in range(L):
            c = rng.randint(1, F)
            d = rng.choice([0, 1, -1, 2, -2])
            jobs.append(Fraction(c, F) + Fraction(d, F * rng.choice([2, 3, 100, 1000])))
        jobs = [x for x in jobs if 0 < x <= 1]
        if jobs and packable(jobs):
            return jobs
    return [Fraction(1, 3)]

def special_inputs(F):
    out = []
    th = Fraction(1, 3)
    base = [[th, th, 2 * th, 2 * th], [th, th, Fraction(1)], [th, th], [Fraction(1, 6)] * 4 + [Fraction(2, 3)] * 2,
            [Fraction(1, 6), Fraction(1, 6), th, Fraction(1)], [Fraction(1, 2)] * 4, [Fraction(1)] * 2]
    out += [('classic', x) for x in base]
    deltas = [Fraction(1, F * m) for m in (1, 2, 3, 4, 6, 7)] + [Fraction(1, 1000), Fraction(1, 997),
                                                                    Fraction(1, 3 * F), Fraction(1, 10 ** 6)]
    for b in base[:2]:
        L = len(b)
        for d in deltas:
            for signs in range(3 ** L):
                x = []
                s = signs
                for i in range(L):
                    x.append(b[i] + (s % 3 - 1) * d)
                    s //= 3
                if all(0 < y <= 1 for y in x) and packable(x):
                    out.append(('classic-pert', x))
    G = 4 * F
    for i in range(1, G + 1):
        a = Fraction(i, G)
        for j in range(1, G + 1):
            b = Fraction(j, G)
            for x in ([a, a, b, b], [a, a, b], [a, b, a, b]):
                if packable(x):
                    out.append(('aabb', x))
        x = [a, a, Fraction(1)]
        if packable(x):
            out.append(('aa1', x))
    for n in (F, 2 * F, 3 * F, 4 * F, 6 * F, 7, 13, 97, 101, 1000):
        sand = Fraction(1, n)
        for a in range(0, 2 * n + 1, max(1, n // 12)):
            jobs = [sand] * a
            if a == 0:
                continue
            for tail in ([1, 1], [Fraction(1, 2)] * 4, [th] * 6, [2 * th, 2 * th, th, th]):
                tail = [Fraction(y) for y in tail]
                x = jobs + tail
                while x and not packable(x):
                    x = x[:-1]
                if len(x) > a:
                    out.append(('sand-big', x))
            if a <= n:
                x = jobs + [1 - a * sand, Fraction(1)] if a < n else jobs + [Fraction(1)]
                if packable(x):
                    out.append(('sand-fill', x))
    return out

def run_trace(ct, sizes, tie, order):
    M = ct.F
    for x in sizes:
        M = lcm(M, x.denominator)
    sim = Sim(ct, M, tie, order)
    st = sim.root()
    stats = Stats()
    K = ct.K
    places = [[] for _ in range(K)]
    for x in sizes:
        S = x.numerator * (M // x.denominator)
        old = st[0]
        st = sim.step(st, S, stats)
        sim.check_node(st, stats)
        for j in range(K):
            places[j].append(0 if st[0][j][0] != old[j][0] else 1)
    strs = []
    for j in range(K):
        f = places[j][0] if places[j] else 0
        strs.append(''.join('a' if b == f else 'b' for b in places[j]))
    loads = [(Fraction(A, M), Fraction(B, M)) for (A, B) in st[0]]
    return loads, strs

def fr(x):
    return str(x) if x.denominator != 1 else str(x.numerator)

def behaviour(ct, tie, order, extra):
    th, sx, te, tt = Fraction(1, 3), Fraction(1, 6), Fraction(1, 10), Fraction(1, 30)
    W = ct.W
    pw = [Fraction(wj, W) for wj in ct.w]
    tag = '%s tie=%s order=%s' % (os.path.basename(ct.path), tie, order)
    print('BEHAVIOUR %s | copies with probabilities %s' % (tag, ', '.join(fr(x) for x in pw)))
    for name, seq in (('(1/3,1/3)', [th, th]), ('(1/6,1/6)', [sx, sx]), ('(1/10,1/10)', [te, te])):
        loads, strs = run_trace(ct, seq, tie, order)
        same = sum((p for p, (A, B) in zip(pw, loads) if min(A, B) == 0), Fraction(0))
        print('  SAMEBIN %s: P[first two jobs in the same bin] = %s   per copy: %s' % (
            name, fr(same), ' '.join(strs)))
    for name, seq in (('(1/3,1/3)', [th, th]), ('(1/6,1/6,1/6,1/6)', [sx] * 4), ('(1/6,1/6,1/3)', [sx, sx, th]),
                      ('20 x 1/30', [tt] * 20)):
        loads, strs = run_trace(ct, seq, tie, order)
        dist = {}
        for p, (A, B) in zip(pw, loads):
            a = min(A, B)
            dist[a] = dist.get(a, Fraction(0)) + p
        ea = sum((a * p for a, p in dist.items()), Fraction(0))
        print('  SMALLER LOAD after %s: %s ; E[smaller] = %s   per copy: %s' % (
            name, ', '.join('P[%s] = %s' % (fr(a), fr(dist[a])) for a in sorted(dist)), fr(ea), ' '.join(strs)))
    streams = [('(1/3,1/3,2/3,2/3)', [th, th, 2 * th, 2 * th]), ('(1/3,1/3,1)', [th, th, Fraction(1)]),
               ('(1/6,1/6,1/3,1)', [sx, sx, th, Fraction(1)]), ('(1/6,1/6,1/3,2/3,2/3)', [sx, sx, th, 2 * th, 2 * th]),
               ('(1/6 x4,1)', [sx] * 4 + [Fraction(1)]), ('(1/6 x4,2/3,2/3)', [sx] * 4 + [2 * th, 2 * th]),
               ('(1/30 x20,1)', [tt] * 20 + [Fraction(1)]), ('(1/30 x20,2/3,2/3)', [tt] * 20 + [2 * th, 2 * th]),
               ('(1/10,1/10,4/5,1)', [te, te, Fraction(4, 5), Fraction(1)]),
               ('(1/2,1/2,1/2,1/2)', [Fraction(1, 2)] * 4), ('(1/4,1/4,1/2,1)', [Fraction(1, 4)] * 2 + [Fraction(1, 2), Fraction(1)])]
    for i, e in enumerate(x for x in extra.split(';') if x):
        streams.append(('worst-found#%d (%s)' % (i + 1, e), [Fraction(y) for y in e.split(',')]))
    bound = Fraction(ct.root, ct.W * ct.F)
    for name, seq in streams:
        if not packable(seq):
            print('  COST %s: not packable, skipped' % name)
            continue
        loads, strs = run_trace(ct, seq, tie, order)
        E = sum((p * max(A, B) for p, (A, B) in zip(pw, loads)), Fraction(0))
        per = ' '.join('%s:%s' % (fr(max(A, B)), s_) for (A, B), s_ in zip(loads, strs))
        print('  COST %s: E[cost] = %s = %.6f (bound %s; ratio %.6f)   per copy cost:placement %s' % (
            name, fr(E), float(E), fr(bound), float(E / bound), per))

def main():
    path = sys.argv[1]
    mode = sys.argv[2]
    opt = dict(a.split('=', 1) for a in sys.argv[3:])
    tie = opt.get('tie', 'small')
    order = opt.get('order', 'lex')
    ct = Cert(path)
    t0 = time.time()
    stats = Stats()
    if mode == 'exhaustive':
        D = int(opt['D'])
        L = int(opt['L'])
        procs = int(opt.get('procs', os.environ.get('SLURM_CPUS_PER_TASK', '1')))
        stats = exhaustive(ct, D, L, tie, order, procs)
        what = 'exhaustive D=%d L=%d' % (D, L)
    elif mode == 'random':
        n = int(opt.get('n', 10000))
        rng = random.Random(int(opt.get('seed', 1)))
        fams = [fam_partition, fam_sand_big, fam_boundary]
        for i in range(n):
            fam = fams[i % 3]
            x = fam(rng, ct.F)
            if not x or any(not (0 < y <= 1) for y in x) or sum(x) > 2:
                stats.inc('skipped_not_packable')
                continue
            run_sequence(ct, x, tie, order, stats, label=fam.__name__)
            if (i + 1) % max(1, n // 10) == 0:
                print('   %d/%d inputs, %d nodes, %d fails, best E %s = %.6f (%.0fs)' % (
                    i + 1, n, stats.nodes, stats.fail, stats.bestX, float(stats.bestX), time.time() - t0),
                    flush=True)
        what = 'random n=%d' % n
    elif mode == 'special':
        ins = special_inputs(ct.F)
        for lab, x in ins:
            run_sequence(ct, x, tie, order, stats, label=lab)
        what = 'special (%d inputs)' % len(ins)
    elif mode == 'behaviour':
        for o in opt.get('orders', order).split(','):
            behaviour(ct, tie, o, opt.get('extra', ''))
        return 0
    elif mode == 'beam':
        D = int(opt.get('D', 4 * ct.F))
        L = int(opt.get('L', 10))
        B = int(opt.get('B', 1000))
        extra = int(opt.get('extra', 10))
        stats = beam(ct, D, L, B, extra, tie, order, int(opt.get('seed', 1)))
        what = 'beam D=%d L=%d B=%d extra=%d' % (D, L, B, extra)
    else:
        raise SystemExit('unknown mode')
    bound = Fraction(ct.root, ct.W * ct.F)
    print('SUMMARY %s | %s tie=%s order=%s | nodes %d steps %d | FAILS %d | max E[cost] %s = %.8f | bound %s = %.8f '
          '| ratio %.8f | %.0fs' % (os.path.basename(path), what, tie, order, stats.nodes, stats.steps, stats.fail,
                                    stats.bestX, float(stats.bestX), bound, float(bound),
                                    float(stats.bestX / bound), time.time() - t0), flush=True)
    print('  worst input:', stats.bestseq)
    print('  counters:', sorted(stats.cnt.items()))
    for f in stats.fails[:10]:
        print('  FAIL:', f)
    return 1 if stats.fail else 0

if __name__ == '__main__':
    sys.exit(main())
