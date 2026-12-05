#!/usr/bin/env python3
# vr2b.py: exact tools for the complete two-bin game at granularity g, written apart from the other checkers.
# python3 vr2b.py mklist|cover|catlp|rootedtest|selftest|smallcerts|check|vtime|cats ...
import sys, json, time, random, itertools
from fractions import Fraction
import os
if os.environ.get('VR2_MPQ') == '1':
    import gmpy2
    Q = gmpy2.mpq
else:
    Q = Fraction

sys.setrecursionlimit(1000000)

class Game:
    def __init__(self, g):
        self.g = g
        self.memo = {}
        self.masks = [(1 << k) - 1 for k in range(2 * g + 4)]

    def feasible(self, SS2, T2):
        g = self.g
        if T2 > 2 * g:
            return False
        lo = T2 - g if T2 > g else 0
        return ((SS2 >> lo) & self.masks[g - lo + 1]) != 0

    def V(self, SS, l):
        g = self.g
        T = SS.bit_length() - 1
        big = T - l
        if big >= g:
            return big
        key = (SS << 6) | l
        r = self.memo.get(key)
        if r is not None:
            return r
        best = big
        masks = self.masks
        V = self.V
        smax = g if 2 * g - T > g else 2 * g - T
        for s in range(1, smax + 1):
            SS2 = SS | (SS << s)
            T2 = T + s
            lo = T2 - g if T2 > g else 0
            if ((SS2 >> lo) & masks[g - lo + 1]) == 0:
                continue
            ll = l + s if l + s < big else big
            a = V(SS2, ll)
            if a <= best:
                continue
            b = V(SS2, l)
            m = a if a < b else b
            if m > best:
                best = m
        self.memo[key] = best
        return best

    def frontier(self, SS, L):
        fm = self.__dict__.setdefault('fmemo', {})
        key = (SS, L)
        r = fm.get(key)
        if r is not None:
            return r
        g = self.g
        T = SS.bit_length() - 1
        cands = {tuple(T - l for l in L)}
        smax = g if 2 * g - T > g else 2 * g - T
        V = self.V
        for s in range(1, smax + 1):
            SS2 = SS | (SS << s)
            T2 = T + s
            if not self.feasible(SS2, T2):
                continue
            tg = []
            newN = set()
            for l in L:
                big = T - l
                ll = l + s if l + s < big else big
                nl = ll if V(SS2, ll) <= V(SS2, l) else l
                if T2 - nl >= g:
                    tg.append((True, T2 - nl))
                else:
                    tg.append((False, nl))
                    newN.add(nl)
            if not newN:
                cands.add(tuple(v for _, v in tg))
            elif len(newN) == 1:
                (x,) = newN
                vx = V(SS2, x)
                cands.add(tuple(v if ab else vx for ab, v in tg))
            else:
                NL = tuple(sorted(newN))
                idx = {x: i for i, x in enumerate(NL)}
                for c in self.frontier(SS2, NL):
                    cands.add(tuple(v if ab else c[idx[v]] for ab, v in tg))
        cl = sorted(cands, reverse=True)
        res = []
        for v in cl:
            if not any(all(wi >= vi for wi, vi in zip(w, v)) for w in res):
                res.append(v)
        res = tuple(res)
        fm[key] = res
        return res

    def bstar_less(self, SS, T, l, s, SS2=None):
        if SS2 is None:
            SS2 = SS | (SS << s)
        big = T - l
        ll = l + s if l + s < big else big
        return self.V(SS2, ll) <= self.V(SS2, l)

def ss_of(seq):
    SS = 1
    for x in seq:
        SS |= SS << x
    return SS

class Cert:
    def __init__(self, path):
        with open(path) as f:
            d = json.load(f)
        self.path = path
        self.g = int(d['g'])
        self.root = tuple(int(x) for x in (d.get('root') or ()))
        self.value = Q(d['value_units'])
        self.default = d.get('default')
        self.absorb = d.get('absorb')
        self.forced = d.get('forced')
        self.bad = []
        self.strat = {}
        nent = 0
        for k, lst in d['strategy'].items():
            key = tuple(int(x) for x in k.split(',')) if k != '' else ()
            ent = {}
            for item in lst:
                s, l, p = int(item[0]), int(item[1]), Q(item[2])
                if not (0 <= p <= 1):
                    self.bad.append(('prob_out_of_range', key, s, l, str(p)))
                if (s, l) in ent:
                    self.bad.append(('duplicate', key, s, l))
                ent[(s, l)] = p
                nent += 1
            self.strat[key] = ent
        self.nkeys = len(self.strat)
        self.nent = nent
        self.prefixes = set()
        for key in self.strat:
            for i in range(1, len(key) + 1):
                self.prefixes.add(key[:i])
        if self.default != 'bstar':
            self.bad.append(('unknown_default', self.default))
        if self.absorb is not None:
            self.bad.append(('absorb_not_null', self.absorb))

class Checker:

    def __init__(self, game, cert, target=None, mode='verify', maxfail=20):
        self.G = game
        self.C = cert
        self.g = game.g
        self.target = cert.value if target is None else Q(str(target))
        self.mode = mode
        self.achieved = Q(-1)
        self.argmax = None
        self.fails = []
        self.nfail = 0
        self.maxfail = maxfail
        self.stats = dict(trie=0, free=0, free_single=0, free_absorbed=0, free_Upruned=0,
                          free_explored=0, free_revisit=0)

    def record(self, val, where):
        if val > self.achieved:
            self.achieved = val
            self.argmax = where
        if val > self.target:
            self.nfail += 1
            if len(self.fails) < self.maxfail:
                self.fails.append((where, str(val)))

    def step(self, SS, T, mu, s, entries):
        G = self.G
        SS2 = SS | (SS << s)
        mu2 = {}
        for l, m in mu.items():
            p = entries.get((s, l)) if entries else None
            if p is None:
                p = 1 if G.bstar_less(SS, T, l, s, SS2) else 0
            big = T - l
            ll = l + s if l + s < big else big
            if p == 1:
                mu2[ll] = mu2.get(ll, 0) + m
            elif p == 0:
                mu2[l] = mu2.get(l, 0) + m
            else:
                mu2[ll] = mu2.get(ll, 0) + m * p
                mu2[l] = mu2.get(l, 0) + m * (1 - p)
        return SS2, mu2

    def run(self):
        C, G, g = self.C, self.G, self.g
        self.rootpath = []
        if C.root:
            a = C.root[0]
            sigma = (a,)
            SS = ss_of(sigma)
            mu = {0: Q(1)}
            for r in C.root[1:]:
                T = SS.bit_length() - 1
                SS2 = SS | (SS << r)
                if not G.feasible(SS2, T + r):
                    raise ValueError('root infeasible')
                SS, mu = self.step(SS, T, mu, r, C.strat.get(sigma))
                sigma = sigma + (r,)
                self.rootpath.append([list(sigma), {str(l): str(m) for l, m in sorted(mu.items())}])
            self.dfs(sigma, SS, mu)
        else:
            for a in range(1, g + 1):
                self.dfs((a,), ss_of((a,)), {0: Q(1)})
        return self

    def dfs(self, sigma, SS, mu):
        C, G, g = self.C, self.G, self.g
        self.stats['trie'] += 1
        T = SS.bit_length() - 1
        stop = sum(m * (T - l) for l, m in mu.items())
        self.record(stop, sigma)
        entries = C.strat.get(sigma)
        smax = g if 2 * g - T > g else 2 * g - T
        for s in range(1, smax + 1):
            SS2 = SS | (SS << s)
            if not G.feasible(SS2, T + s):
                continue
            SS2, mu2 = self.step(SS, T, mu, s, entries)
            child = sigma + (s,)
            if child in C.prefixes:
                self.dfs(child, SS2, mu2)
            else:
                self.free(child, SS2, T + s, mu2)

    def free(self, sigma, SS, T, mu):
        g = self.g
        self.stats['free'] += 1
        A = 0
        N = {}
        for l, m in mu.items():
            if m == 0:
                continue
            if T - l >= g:
                A += m * (T - l)
            else:
                N[l] = m
        if self.mode == 'exact':
            val = self.free_exact(SS, T, N, A, {})
            self.record(val, sigma)
        elif self.mode in ('verify2', 'exact2'):
            G = self.G
            if not N:
                self.stats['free_absorbed'] += 1
                self.record(A, sigma)
                return
            if len(N) == 1:
                self.stats['free_single'] += 1
                (l, m), = N.items()
                self.record(A + m * G.V(SS, l), sigma)
                return
            if self.mode == 'verify2':
                stop = A + sum(m * (T - l) for l, m in N.items())
                self.record(stop, sigma)
                U = A + sum(m * G.V(SS, l) for l, m in N.items())
                if U <= self.target:
                    self.stats['free_Upruned'] += 1
                    return
            self.stats['free_explored'] += 1
            L = tuple(sorted(N))
            ms = [N[l] for l in L]
            best = None
            for c in G.frontier(SS, L):
                v = sum(mi * ci for mi, ci in zip(ms, c))
                if best is None or v > best:
                    best = v
            self.record(A + best, sigma)
        else:
            self.free_verify(sigma, SS, T, N, A, set())

    def free_children(self, SS, T, N, A):
        G, g = self.G, self.g
        smax = g if 2 * g - T > g else 2 * g - T
        for s in range(1, smax + 1):
            SS2 = SS | (SS << s)
            T2 = T + s
            if not G.feasible(SS2, T2):
                continue
            N2 = {}
            A2 = A
            for l, m in N.items():
                big = T - l
                ll = l + s if l + s < big else big
                nl = ll if G.V(SS2, ll) <= G.V(SS2, l) else l
                nbig = T2 - nl
                if nbig >= g:
                    A2 += m * nbig
                else:
                    N2[nl] = N2.get(nl, 0) + m
            yield s, SS2, T2, N2, A2

    def free_verify(self, sigma, SS, T, N, A, visited):
        G = self.G
        if not N:
            self.stats['free_absorbed'] += 1
            self.record(A, sigma)
            return
        if len(N) == 1:
            self.stats['free_single'] += 1
            (l, m), = N.items()
            self.record(A + m * G.V(SS, l), sigma)
            return
        stop = A + sum(m * (T - l) for l, m in N.items())
        self.record(stop, sigma)
        U = A + sum(m * G.V(SS, l) for l, m in N.items())
        if U <= self.target:
            self.stats['free_Upruned'] += 1
            return
        key = (SS, tuple(sorted(N.items())), A)
        if key in visited:
            self.stats['free_revisit'] += 1
            return
        visited.add(key)
        self.stats['free_explored'] += 1
        for s, SS2, T2, N2, A2 in self.free_children(SS, T, N, A):
            self.free_verify(sigma + (s,), SS2, T2, N2, A2, visited)

    def free_exact(self, SS, T, N, A, memo):
        G = self.G
        if not N:
            return A
        if len(N) == 1:
            (l, m), = N.items()
            return A + m * G.V(SS, l)
        key = (SS, tuple(sorted(N.items())), A)
        r = memo.get(key)
        if r is not None:
            return r
        best = A + sum(m * (T - l) for l, m in N.items())
        for s, SS2, T2, N2, A2 in self.free_children(SS, T, N, A):
            v = self.free_exact(SS2, T2, N2, A2, memo)
            if v > best:
                best = v
        memo[key] = best
        return best

class Brute:
    def __init__(self, g):
        self.g = g
        self.pk = {}
        self.vm = {}

    def packable(self, M):
        r = self.pk.get(M)
        if r is None:
            T = sum(M)
            sums = {0}
            for x in M:
                sums = sums | {y + x for y in sums}
            r = any(T - self.g <= y <= self.g for y in sums) and all(x <= self.g for x in M)
            self.pk[M] = r
        return r

    def V(self, M, l):
        key = (M, l)
        r = self.vm.get(key)
        if r is not None:
            return r
        T = sum(M)
        big = T - l
        best = big
        for s in range(1, self.g + 1):
            M2 = tuple(sorted(M + (s,)))
            if not self.packable(M2):
                continue
            a = self.V(M2, min(l + s, big))
            b = self.V(M2, l)
            best = max(best, min(a, b))
        self.vm[key] = best
        return best

    def cert_max(self, cert):
        g = self.g
        best = [Fraction(-1), None]
        count = [0]

        def rec(seq, M, mu):
            count[0] += 1
            T = sum(M)
            cost = sum(m * (T - l) for l, m in mu.items())
            if cost > best[0]:
                best[0], best[1] = cost, seq
            entries = cert.strat.get(seq, {})
            for s in range(1, g + 1):
                M2 = tuple(sorted(M + (s,)))
                if not self.packable(M2):
                    continue
                mu2 = {}
                for l, m in mu.items():
                    p = entries.get((s, l))
                    if p is None:
                        a = self.V(M2, min(l + s, T - l))
                        b = self.V(M2, l)
                        p = Fraction(1) if a <= b else Fraction(0)
                    else:
                        p = Fraction(str(p))
                    ll = min(l + s, T - l)
                    if p != 0:
                        mu2[ll] = mu2.get(ll, 0) + m * p
                    if p != 1:
                        mu2[l] = mu2.get(l, 0) + m * (1 - p)
                rec(seq + (s,), M2, mu2)

        if cert.root:
            seq = (cert.root[0],)
            M = seq
            mu = {0: Fraction(1)}
            for r in cert.root[1:]:
                T = sum(M)
                M2 = tuple(sorted(M + (r,)))
                entries = cert.strat.get(seq, {})
                mu2 = {}
                for l, m in mu.items():
                    p = entries.get((r, l))
                    if p is None:
                        a = self.V(M2, min(l + r, T - l))
                        b = self.V(M2, l)
                        p = Fraction(1) if a <= b else Fraction(0)
                    else:
                        p = Fraction(str(p))
                    ll = min(l + r, T - l)
                    if p != 0:
                        mu2[ll] = mu2.get(ll, 0) + m * p
                    if p != 1:
                        mu2[l] = mu2.get(l, 0) + m * (1 - p)
                seq, M, mu = seq + (r,), M2, mu2
            rec(seq, M, mu)
        else:
            for a in range(1, g + 1):
                rec((a,), (a,), {0: Fraction(1)})
        return best[0], best[1], count[0]

class FakeCert:
    def __init__(self, g, strat, root=(), value=Fraction(0)):
        self.g = g
        self.root = tuple(root)
        self.value = value
        self.strat = strat
        self.prefixes = set()
        for key in strat:
            for i in range(1, len(key) + 1):
                self.prefixes.add(key[:i])
        self.bad = []

def random_strategy(g, depth, rng, probs):
    strat = {}

    def gen(seq):
        if len(seq) > depth:
            return
        T = sum(seq)
        ent = {}
        for s in range(1, g + 1):
            for l in range(0, T // 2 + 1):
                ent[(s, l)] = rng.choice(probs)
        strat[seq] = ent
        for s in range(1, g + 1):
            if T + s <= 2 * g:
                gen(seq + (s,))

    for a in range(1, g + 1):
        gen((a,))
    return strat

def packing(stream, g):
    T = sum(stream)
    if any(x > g or x < 1 for x in stream):
        return None
    reach = {0: None}
    for i, x in enumerate(stream):
        new = {}
        for sm in reach:
            t = sm + x
            if t <= g and t not in reach and t not in new:
                new[t] = (sm, i)
        reach.update(new)
    for sm in reach:
        if T - g <= sm <= g:
            idx = set()
            cur = sm
            while cur != 0:
                prev, i = reach[cur]
                idx.add(i)
                cur = prev
            A = [stream[i] for i in sorted(idx)]
            B = [stream[i] for i in range(len(stream)) if i not in idx]
            assert sum(A) <= g and sum(B) <= g and sorted(A + B) == sorted(stream)
            return A, B
    return None

def catalog_br(streams, prior):
    children = {}
    ends = {}
    for S, y in zip(streams, prior):
        S = tuple(S)
        for i in range(len(S) + 1):
            children.setdefault(S[:i], set())
            if i < len(S):
                children[S[:i]].add(S[i])
        ends[S] = ends.get(S, 0) + y
    memo = {}

    def B(sig, l):
        key = (sig, l)
        if key in memo:
            return memo[key]
        T = sum(sig)
        val = ends.get(sig, 0) * (T - l)
        for s in sorted(children[sig]):
            ll = min(l + s, T - l)
            val += min(B(sig + (s,), ll), B(sig + (s,), l))
        memo[key] = val
        return val

    return B((), 0)

def catalog_pareto(streams):
    streams = [tuple(S) for S in streams]
    n = len(streams)
    children = {}
    for S in streams:
        for i in range(len(S) + 1):
            children.setdefault(S[:i], set())
            if i < len(S):
                children[S[:i]].add(S[i])
    through = {}
    for j, S in enumerate(streams):
        for i in range(len(S) + 1):
            through.setdefault(S[:i], []).append(j)
    memo = {}

    def pmin(vecs):
        vecs = list(set(vecs))
        out = []
        for v in vecs:
            dom = False
            for w in vecs:
                if w != v and all(wi <= vi for wi, vi in zip(w, v)):
                    dom = True
                    break
            if not dom:
                out.append(v)
        return out

    def P(sig, l):
        key = (sig, l)
        if key in memo:
            return memo[key]
        T = sum(sig)
        idx = through[sig]
        pos = {j: k for k, j in enumerate(idx)}
        base = [None] * len(idx)
        for j in idx:
            if streams[j] == sig:
                base[pos[j]] = T - l
        sets = [[tuple(base)]]
        for s in sorted(children[sig]):
            ch = sig + (s,)
            ll = min(l + s, T - l)
            opts = []
            for nl in (ll, l):
                for v in P(ch, nl):
                    full = [None] * len(idx)
                    for k, j in enumerate(through[ch]):
                        full[pos[j]] = v[k]
                    opts.append(tuple(full))
            sets.append(opts)
        res = []
        for combo in itertools.product(*sets):
            vec = [None] * len(idx)
            for part in combo:
                for k, x in enumerate(part):
                    if x is not None:
                        vec[k] = x
            res.append(tuple(vec))
        res = pmin(res)
        memo[key] = res
        return res

    return P((), 0)

def check_catalog(name, g, streams, prior, claimed=None, pareto=True):
    out = {'name': name, 'g': g, 'nstreams': len(streams)}
    prior = [Fraction(p) for p in prior]
    out['prior_ok'] = all(p >= 0 for p in prior) and sum(prior) == 1
    packs = []
    for S in streams:
        pk = packing(S, g)
        packs.append(pk)
    out['packings_ok'] = all(pk is not None for pk in packs)
    out['packings'] = [[list(a), list(b)] if pk else None for pk in packs for (a, b) in [pk if pk else ([], [])]]
    br = catalog_br(streams, prior)
    out['br_units'] = str(br)
    out['br_stretch'] = str(br / g)
    if pareto:
        vecs = catalog_pareto(streams)
        out['n_pareto'] = len(vecs)
        mn = min(sum(p * c for p, c in zip(prior, v)) for v in vecs)
        out['pareto_min_units'] = str(mn)
        out['pareto_agrees'] = (mn == br)
    if claimed is not None:
        out['claimed'] = str(claimed)
        out['matches_claim'] = (br / g == Fraction(claimed))
    return out

def cmd_selftest(outdir):
    rng = random.Random(20261115)
    ok = True
    for g in range(2, 10):
        G = Game(g)
        B = Brute(g)
        for a in range(1, g + 1):
            B.V((a,), 0)
        bad = 0
        for (M, l), v in list(B.vm.items()):
            if G.V(ss_of(M), l) != v:
                bad += 1
        print(f'selftest V g={g}: {len(B.vm)} states compared, mismatches={bad}', flush=True)
        ok &= (bad == 0)
    for g in (3, 4, 5, 6, 7):
        for t in range(4):
            strat = random_strategy(g, 2 if g <= 5 else 1, rng,
                                    [Q(0), Q(1), Q(1, 2), Q(1, 3), Q(3, 4)])
            C = FakeCert(g, strat)
            G = Game(g)
            ck = Checker(G, C, target=Fraction(10 ** 6), mode='exact').run()
            bm, bseq, cnt = Brute(g).cert_max(C)
            same = (Fraction(str(ck.achieved)) == bm)
            ok &= same
            ck2 = Checker(Game(g), C, target=Fraction(10 ** 6), mode='exact2').run()
            same2 = (Fraction(str(ck2.achieved)) == bm)
            ok &= same2
            w1 = Checker(G, C, target=bm, mode='verify2').run()
            w2 = Checker(G, C, target=bm - Fraction(1, 10 ** 9), mode='verify2').run()
            ok &= (w1.nfail == 0 and w2.nfail > 0)
            print(f'selftest frontier g={g} t={t}: exact2={ck2.achieved} same={same2} verify2@max fails={w1.nfail} '
                  f'verify2@max-eps fails={w2.nfail} frontier_states={len(G.__dict__.get("fmemo", {}))}', flush=True)
            v1 = Checker(G, C, target=bm, mode='verify').run()
            v2 = Checker(G, C, target=bm - Fraction(1, 10 ** 9), mode='verify').run()
            ok &= (v1.nfail == 0 and v2.nfail > 0)
            print(f'selftest random g={g} t={t}: exact={ck.achieved} brute={bm} ({cnt} streams) '
                  f'same={same} verify@max fails={v1.nfail} verify@max-eps fails={v2.nfail}', flush=True)
    print('SELFTEST', 'PASS' if ok else 'FAIL', flush=True)
    return ok

def cmd_smallcerts(paths, brute_upto, exact_upto=9):
    ok = True
    for p in paths:
        C = Cert(p)
        G = Game(C.g)
        t0 = time.time()
        vv = Checker(G, C, mode='verify').run()
        vm = Checker(G, C, target=Fraction(str(C.value)) - Fraction(1, 10 ** 12), mode='verify').run()
        line = (f'smallcert {p} g={C.g} claimed={C.value} bad={C.bad} keys={C.nkeys} '
                f'verify_fails={vv.nfail} attained={vv.achieved == C.value} '
                f'verify(claimed-eps)_fails={vm.nfail}')
        good = (vv.nfail == 0 and vv.achieved == C.value and vm.nfail > 0 and not C.bad)
        if C.g <= exact_upto:
            ck = Checker(G, C, mode='exact').run()
            line += f' exact_max={ck.achieved}'
            good &= (ck.achieved == C.value)
        if C.g <= brute_upto:
            bm, bseq, cnt = Brute(C.g).cert_max(C)
            line += f' brute_max={bm} over {cnt} streams'
            good &= (bm == Fraction(str(C.value)))
        line += f' {"OK" if good else "MISMATCH"} ({time.time() - t0:.1f}s)'
        print(line, flush=True)
        ok &= good
    print('SMALLCERTS', 'PASS' if ok else 'FAIL', flush=True)

def cmd_rootedtest(paths, brute_upto):
    ok = True
    n = 0
    for p in paths:
        C = Cert(p)
        g = C.g
        roots = [C.root] if C.root else ([(g,)] + [(a, b) for a in range(1, g) for b in range(1, g + 1)])
        B = Brute(g)
        for r in roots:
            C.root = tuple(r)
            e1 = Checker(Game(g), C, target=10 ** 6, mode='exact').run()
            e2 = Checker(Game(g), C, target=10 ** 6, mode='exact2').run()
            line = f'rooted {p} root={r} exact={e1.achieved} exact2={e2.achieved}'
            good = (e1.achieved == e2.achieved)
            if g <= brute_upto:
                bm, bseq, cnt = B.cert_max(C)
                good &= (Fraction(str(e1.achieved)) == bm)
                line += f' brute={bm} ({cnt} streams)'
                v1 = Checker(Game(g), C, target=bm, mode='verify').run()
                v2 = Checker(Game(g), C, target=bm - Fraction(1, 10 ** 9), mode='verify').run()
                w1 = Checker(Game(g), C, target=bm, mode='verify2').run()
                w2 = Checker(Game(g), C, target=bm - Fraction(1, 10 ** 9), mode='verify2').run()
                good &= (v1.nfail == 0 and v2.nfail > 0 and w1.nfail == 0 and w2.nfail > 0)
            n += 1
            ok &= good
            if not good or len(roots) == 1 or r == roots[-1]:
                print(line, 'OK' if good else 'MISMATCH', flush=True)
    print(f'ROOTEDTEST {n} rooted cases', 'PASS' if ok else 'FAIL', flush=True)

def cmd_check(paths, global_value, resfile):
    games = {}
    gv = Q(global_value) if global_value else None
    with open(resfile, 'a') as fo:
        for p in paths:
            t0 = time.time()
            C = Cert(p)
            if C.g not in games:
                games[C.g] = Game(C.g)
            G = games[C.g]
            ck = Checker(G, C, mode=os.environ.get('VR2_MODE', 'verify')).run()
            rec = dict(path=p, g=C.g, root=list(C.root), claimed=str(C.value), nkeys=C.nkeys,
                       mode=ck.mode, arith=Q.__name__ if hasattr(Q, '__name__') else str(Q),
                       nentries=C.nent, bad=[list(map(str, b)) for b in C.bad], nfail=ck.nfail,
                       fails=ck.fails[:5], max_achieved=str(ck.achieved),
                       argmax=list(ck.argmax) if ck.argmax else None,
                       attained=(ck.achieved == C.value), stats=ck.stats,
                       forced=C.forced, secs=round(time.time() - t0, 2),
                       vstates=len(G.memo))
            rec['pass'] = (ck.nfail == 0 and not C.bad)
            rec['rootpath'] = ck.rootpath
            if gv is not None:
                rec['le_global'] = (C.value <= gv)
            fo.write(json.dumps(rec) + '\n')
            fo.flush()
            print(f"check {p} root={C.root} claimed={C.value} pass={rec['pass']} attained={rec['attained']} "
                  f"max_achieved={ck.achieved} nfail={ck.nfail} keys={C.nkeys} {rec['secs']}s "
                  f"stats={ck.stats}", flush=True)

def cmd_vtime(g):
    t0 = time.time()
    G = Game(g)
    vals = {}
    for a in range(1, g + 1):
        vals[a] = G.V(ss_of((a,)), 0)
    print(f'vtime g={g}: V(first job a) = {vals}; max = {max(vals.values())}; states={len(G.memo)}; '
          f'{time.time() - t0:.1f}s', flush=True)

def catalog_lp(name, g, streams, claimed=None):
    import numpy as np
    from scipy.optimize import linprog
    vecs = catalog_pareto(streams)
    n = len(streams)
    R = np.array(vecs, dtype=float)
    k = len(vecs)
    c = np.zeros(n + 1); c[-1] = -1
    A_ub = np.hstack([-R, np.ones((k, 1))]); b_ub = np.zeros(k)
    A_eq = np.zeros((1, n + 1)); A_eq[0, :n] = 1
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[1], bounds=[(0, None)] * n + [(None, None)],
                  method='highs')
    yf = res.x[:n]
    out = {'name': name, 'g': g, 'n_pareto': k, 'lp_value_float_units': float(-res.fun)}
    best = None
    for D in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6):
        y = [Fraction(float(x)).limit_denominator(D) for x in yf]
        y = [max(x, Fraction(0)) for x in y]
        s = sum(y)
        if s == 0:
            continue
        y = [x / s for x in y]
        br = catalog_br(streams, y)
        if best is None or br > best[0]:
            best = (br, y)
    br, y = best
    out['prior'] = [str(x) for x in y]
    out['prior_br_units'] = str(br)
    out['prior_br_stretch'] = str(br / g)
    c2 = np.zeros(k + 1); c2[-1] = 1
    A2 = np.hstack([R.T, -np.ones((n, 1))]); b2 = np.zeros(n)
    Aeq2 = np.zeros((1, k + 1)); Aeq2[0, :k] = 1
    res2 = linprog(c2, A_ub=A2, b_ub=b2, A_eq=Aeq2, b_eq=[1], bounds=[(0, None)] * k + [(None, None)],
                   method='highs')
    lf = res2.x[:k]
    bestl = None
    for D in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6):
        lam = [Fraction(float(x)).limit_denominator(D) for x in lf]
        lam = [max(x, Fraction(0)) for x in lam]
        s = sum(lam)
        if s == 0:
            continue
        lam = [x / s for x in lam]
        worst = max(sum(lam[i] * vecs[i][j] for i in range(k)) for j in range(n))
        if bestl is None or worst < bestl[0]:
            bestl = (worst, lam)
    worst, lam = bestl
    out['lottery_support'] = [[list(vecs[i]), str(lam[i])] for i in range(k) if lam[i] > 0]
    out['lottery_max_units'] = str(worst)
    out['exact_catalog_value'] = str(br / g) if br == worst else None
    if claimed is not None:
        out['claimed'] = str(claimed)
        out['matches'] = (br == worst and br / g == Fraction(claimed))
    return out

def cmd_catlp(files):
    allok = True
    for path in files:
        with open(path) as f:
            cats = json.load(f)
        for c in cats:
            r = catalog_lp(c['name'], int(c['capacity']), c['streams'], c.get('value'))
            allok &= bool(r.get('matches'))
            print('CATLP', json.dumps(r), flush=True)
    r = catalog_lp('canonical_g21', 21, [[7, 7, 7, 21], [7, 7, 14, 14]], Fraction(7, 6))
    allok &= bool(r.get('matches'))
    print('CATLP', json.dumps(r), flush=True)
    print('CATLP', 'ALL MATCH' if allok else 'SOME MISMATCH', flush=True)

def cmd_cats(files_and_g, extra_canonical):
    allok = True
    for g, path in files_and_g:
        with open(path) as f:
            cats = json.load(f)
        for c in cats:
            r = check_catalog(c['name'], int(c['capacity']), c['streams'], c['prior'], c.get('value'))
            ok = r['prior_ok'] and r['packings_ok'] and r.get('pareto_agrees', True) and r.get('matches_claim', True)
            allok &= ok
            print('CAT', json.dumps(r), 'OK' if ok else 'BAD', flush=True)
    for g, k in extra_canonical:
        streams = [[k, k, k, 3 * k], [k, k, 2 * k, 2 * k]]
        r = check_catalog(f'canonical_g{g}', g, streams, ['1/2', '1/2'], Fraction(7, 6))
        ok = r['prior_ok'] and r['packings_ok'] and r.get('pareto_agrees', True) and r.get('matches_claim', True)
        allok &= ok
        print('CAT', json.dumps(r), 'OK' if ok else 'BAD', flush=True)
    print('CATS', 'ALL OK' if allok else 'SOME BAD', flush=True)

def required_roots(g, split11):
    roots = [(g,)]
    for a in range(1, g):
        for b in range(1, g + 1):
            if split11 and (a, b) == (1, 1):
                continue
            roots.append((a, b))
    if split11:
        for c in range(1, g + 1):
            roots.append((1, 1, c))
    return roots

def root_file(outdir, g, root):
    return f"{outdir}/rcert_g{g}_{'_'.join(map(str, root))}.json"

def cmd_mklist(g, split11, outdir, n, i):
    import os
    files = [root_file(outdir, g, r) for r in required_roots(g, split11)]
    sized = sorted(((os.path.getsize(f) if os.path.exists(f) else 0, f) for f in files), reverse=True)
    loads = [0] * n
    assign = [[] for _ in range(n)]
    for sz, f in sized:
        k = min(range(n), key=lambda j: (loads[j], j))
        loads[k] += sz + 2000
        assign[k].append(f)
    for f in reversed(assign[i]):
        print(f)

def cmd_cover(g, split11, global_stretch, resfiles):
    import os
    gv = Fraction(global_stretch) * g
    recs = {}
    for rf in resfiles:
        if not os.path.exists(rf):
            continue
        with open(rf) as f:
            for ln in f:
                ln = ln.strip()
                if not ln:
                    continue
                r = json.loads(ln)
                key = tuple(r['root'])
                if key not in recs or (r['pass'] and not recs[key]['pass']):
                    recs[key] = r
    req = required_roots(g, split11)
    missing = [r for r in req if r not in recs]
    failed = [r for r in req if r in recs and not recs[r]['pass']]
    above = [r for r in req if r in recs and Fraction(recs[r]['claimed']) > gv]
    vals = [Fraction(recs[r]['claimed']) for r in req if r in recs]
    mx = max(vals) if vals else None
    crit = sorted(r for r in req if r in recs and Fraction(recs[r]['claimed']) == mx) if mx is not None else []
    notatt = [r for r in req if r in recs and not recs[r]['attained']]
    print(f'COVER g={g} split11={split11} required={len(req)} found={len(req) - len(missing)} '
          f'missing={missing[:10]} failed={failed[:10]} above_global={above[:10]}', flush=True)
    print(f'COVER g={g} max_claimed_units={mx} stretch={mx / g if mx is not None else None} '
          f'global_claim={gv} critical_roots={crit}', flush=True)
    print(f'COVER g={g} certificates whose own claimed value was not attained by an explicit stream: {notatt[:20]}',
          flush=True)
    ok_split = True
    if split11:
        rp = set()
        for c in range(1, g + 1):
            r = recs.get((1, 1, c))
            if r is None:
                ok_split = False
                continue
            rp.add(json.dumps(r['rootpath'][0]))
        ok_split &= (rp == {json.dumps([[1, 1], {'0': '1'}])})
        print(f'COVER g={g} split (1,1): decisions after (1,1) over the {g} sub-certificates = {sorted(rp)}; '
              f'consistent_together={ok_split}', flush=True)
    secs = sum(recs[r]['secs'] for r in req if r in recs)
    allok = (not missing and not failed and not above and ok_split and mx is not None and mx == gv)
    print(f'COVER g={g} total check seconds={secs:.0f}  RESULT: {"UPPER BOUND CERTIFIED" if allok else "NOT CERTIFIED"}'
          f' (val_g <= {mx / g if mx is not None else None})', flush=True)

if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'mklist':
        cmd_mklist(int(sys.argv[2]), sys.argv[3] == '1', sys.argv[4], int(sys.argv[5]), int(sys.argv[6]))
        raise SystemExit(0)
    if cmd == 'cover':
        cmd_cover(int(sys.argv[2]), sys.argv[3] == '1', sys.argv[4], sys.argv[5:])
        raise SystemExit(0)
    if cmd == 'catlp':
        cmd_catlp(sys.argv[2:])
        raise SystemExit(0)
    if cmd == 'rootedtest':
        cmd_rootedtest(sys.argv[3:], int(sys.argv[2]))
        raise SystemExit(0)
    if cmd == 'selftest':
        cmd_selftest(None)
    elif cmd == 'smallcerts':
        cmd_smallcerts(sys.argv[3:], int(sys.argv[2]))
    elif cmd == 'check':
        with open(sys.argv[4]) as f:
            paths = [ln.strip() for ln in f if ln.strip()]
        cmd_check(paths, sys.argv[2], sys.argv[3])
    elif cmd == 'vtime':
        cmd_vtime(int(sys.argv[2]))
    elif cmd == 'cats':
        args = sys.argv[2:]
        fg, canon = [], []
        mode = 0
        for a in args:
            if a == '--':
                mode = 1
                continue
            x, y = a.split(':')
            if mode == 0:
                fg.append((int(x), y))
            else:
                canon.append((int(x), int(y)))
        cmd_cats(fg, canon)
    else:
        raise SystemExit('unknown command')
