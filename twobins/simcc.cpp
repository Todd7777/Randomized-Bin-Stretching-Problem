// simcc.cpp: sim.py in C++, for certificates too large for Python. Random packable inputs, exact integer loads.
// g++ -O2 -std=c++17 -o simcc simcc.cpp && ./simcc CERT n=100000 seed=1 [tie=0|1|2] [order=0|1]
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <string>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <random>
#include <bitset>
#include <map>
using namespace std;
typedef long long ll;
typedef __int128 i128;

static int k, r, x2, K, F, W; static vector<int> w; static ll rootT;
static unordered_map<string, uint16_t> D;
static const ll Q = 720720; static ll M;

static string keyof(int N, const vector<int> &H, const vector<pair<int,int>> &P) {
  string s; s.push_back((char)N); s.push_back((char)H.size());
  for (int c : H) s.push_back((char)c);
  for (auto &p : P) { s.push_back((char)p.first); s.push_back((char)p.second); }
  return s;
}
static bool splits(const vector<int> &H, int cap) {
  int tot = 0; for (int c : H) tot += c; if (tot > 2 * cap) return false;
  vector<char> can(cap + 1, 0); can[0] = 1;
  for (int c : H) for (int s = cap; s >= c; s--) if (can[s - c]) can[s] = 1;
  for (int s = 0; s <= cap; s++) if (can[s] && tot - s <= cap) return true;
  return false;
}
static ll cdiv(ll a, ll b) { return a >= 0 ? (a + b - 1) / b : -((-a) / b); }

struct Run { vector<ll> A, B; ll V; vector<int> H; int T; string key; };
static ll nsteps = 0, nfail = 0, nodes = 0, cnt_tie = 0, cnt_x2rel = 0, cnt_tgap = 0, cnt_c0nu0 = 0, cnt_drop = 0;
static double bestE = 0; static ll bestXn = 0, bestXd = 1; static vector<ll> bestSeq;
static int tierule = 0, ordrule = 0;

static bool fail(const char *msg, const vector<ll> &seq) {
  nfail++;
  if (nfail <= 10) { printf("FAIL: %s; input (base units of 1/%lld):", msg, M); for (ll x : seq) printf(" %lld", x); printf("\n"); }
  return false;
}

static bool step(Run &R, ll S, const vector<ll> &seq) {
  nsteps++;
  ll q = Q; int N = (int)cdiv(R.V, q);
  vector<pair<int,int>> P(K); vector<int> lo(K); vector<ll> Llo(K), Lup(K);
  for (int j = 0; j < K; j++) {
    ll a = R.A[j], b = R.B[j]; int ca = (int)cdiv(a, q), cb = (int)cdiv(b, q); int l;
    if (ca < cb) l = 0; else if (cb < ca) l = 1;
    else { if (ca > 0) cnt_tie++; l = tierule == 0 ? (a <= b ? 0 : 1) : tierule == 1 ? (a >= b ? 0 : 1) : 0; }
    lo[j] = l; Llo[j] = l == 0 ? a : b; Lup[j] = l == 0 ? b : a;
    P[j] = l == 0 ? make_pair(ca, cb) : make_pair(cb, ca);
  }
  string key = keyof(N, R.H, P);
  if (key != R.key) return fail("state from real loads differs from chosen successor", seq);
  auto it = D.find(key); if (it == D.end()) return fail("OUTSIDE: state not in certificate", seq);
  int T = it->second; if (T != R.T) return fail("potential mismatch", seq);
  int c = (int)cdiv(S, q) - 1; ll t = S - (ll)c * q; int C = c / r;
  int N2 = (int)cdiv(R.V + S, q); int nu = N2 - N - c;
  if (nu < 0 || nu > 1) return fail("nu not 0/1", seq);
  if (N == 0 && nu != 1) return fail("nu=0 at N=0", seq);
  if (N2 > 2 * F) return fail("volume cap", seq);
  if (t == (ll)N * q - R.V) cnt_tgap++;
  if (c == 0 && nu == 0) cnt_c0nu0++;
  vector<int> H2 = R.H; if (C >= 1) { H2.push_back(C); sort(H2.begin(), H2.end()); if (!splits(H2, k - 1)) return fail("Lemma (i): H2 does not split", seq); }
  bool f00 = false, f11 = false; int nfree = 0;
  vector<pair<int,int>> sl(K), su(K);
  for (int j = 0; j < K; j++) {
    int u = P[j].first, v = P[j].second, e = u + v - N;
    if (e < 0 || e > 1) return fail("Lemma (ii): e", seq);
    if (u == 0 && e != 0) return fail("Lemma (ii): u=0,e=1", seq);
    int a = (int)cdiv(Llo[j] + S, q), b = (int)cdiv(Lup[j] + S, q);
    int o = a - u - c, o2 = b - v - c;
    if (o < 0 || o > 1 || o2 < 0 || o2 > 1) return fail("overflow bit", seq);
    if (u == 0) { if (o != 1 || o2 != nu) return fail("Lemma (iii) u=0", seq); }
    else if (e == 0 && nu == 1) { if (o != 1 || o2 != 1) return fail("Lemma (iii) e0nu1", seq); }
    else if (e == 1 && nu == 0) { if (o != 0 || o2 != 0) return fail("Lemma (iii) e1nu0", seq); }
    else { nfree++; if (o == 0 && o2 == 0) f00 = true; if (o == 1 && o2 == 1) f11 = true; }
    sl[j] = a <= v ? make_pair(a, v) : make_pair(v, a);
    su[j] = make_pair(u, b);
    int af = u + c + o; pair<int,int> slf = af <= v ? make_pair(af, v) : make_pair(v, af);
    if (sl[j] != slf || su[j] != make_pair(u, v + c + o2)) return fail("transition formula mismatch", seq);
  }
  if (f00 && f11) return fail("Lemma (iv)", seq);
  if (nfree >= 2) cnt_x2rel++;
  int chosen = -1, T2 = 0; string k2;
  for (int i = 0; i < (1 << K); i++) {
    int rsp = ordrule == 0 ? i : (1 << K) - 1 - i;
    vector<pair<int,int>> P2(K); for (int j = 0; j < K; j++) P2[j] = ((rsp >> j) & 1) ? su[j] : sl[j];
    string kk = keyof(N2, H2, P2); auto it2 = D.find(kk);
    if (it2 != D.end() && it2->second <= T) { chosen = rsp; T2 = it2->second; k2 = kk; break; }
  }
  if (chosen < 0) return fail("STUCK: no listed successor with potential <= current", seq);
  if (T2 < T) cnt_drop++;
  for (int j = 0; j < K; j++) {
    int up = (chosen >> j) & 1; int tgt = up == 0 ? lo[j] : 1 - lo[j];
    if (tgt == 0) R.A[j] += S; else R.B[j] += S;
  }
  R.V += S; R.H = H2; R.T = T2; R.key = k2;
  return true;
}

static bool checknode(Run &R, const vector<ll> &seq) {
  const string &kk = R.key; int Hn = (unsigned char)kk[1];
  i128 X = 0; ll pay = 0;
  for (int j = 0; j < K; j++) {
    int v = (unsigned char)kk[2 + Hn + 2 * j + 1];
    ll mx = max(R.A[j], R.B[j]); if (mx > (ll)v * Q) return fail("max load > v*q", seq);
    X += (i128)w[j] * mx; pay += (ll)w[j] * v;
  }
  if (pay > R.T) return fail("payoff > potential", seq);
  if (X * F > (i128)rootT * M) return fail("BOUND EXCEEDED", seq);
  nodes++;
  double E = (double)X / ((double)W * M);
  if (E > bestE) { bestE = E; bestXn = (ll)X; bestXd = (ll)W * M; bestSeq = seq; }
  return true;
}

static bool packable(const vector<ll> &s) {
  int n = (int)s.size(); ll tot = 0; for (ll x : s) { if (x <= 0 || x > M) return false; tot += x; }
  if (tot > 2 * M) return false; if (tot <= M) return true;
  if (n > 22) return false;
  for (ll m = 0; m < (1LL << n); m++) { ll a = 0; for (int i = 0; i < n; i++) if ((m >> i) & 1) a += s[i]; if (a <= M && tot - a <= M) return true; }
  return false;
}

static int behmode = 0;
static int exD = 0, exL = 0, j1a = 1, j1b = 1 << 30; static ll exU = 0; static vector<ll> exseq;
typedef bitset<256> BS;
static void dfs(const Run &R, const BS &bits, int total, int depth) {
  if (depth == exL) return;
  for (int j = 1; j <= exD; j++) {
    if (depth == 0 && (j < j1a || j > j1b)) continue;
    int nt = total + j; if (nt > 2 * exD) break;
    BS nb = bits | (bits << j);
    int lo = nt - exD; bool ok = (lo <= 0);
    for (int t = (lo > 0 ? lo : 0); !ok && t <= exD; t++) if (nb[t]) ok = true;
    if (!ok) continue;
    Run R2 = R; exseq.push_back((ll)j * exU);
    if (step(R2, (ll)j * exU, exseq) && checknode(R2, exseq)) dfs(R2, nb, nt, depth + 1);
    exseq.pop_back();
  }
}

static ll gcdll(ll a, ll b) { if (a < 0) a = -a; if (b < 0) b = -b; while (b) { ll t = a % b; a = b; b = t; } return a; }
static string frs(ll x, ll den) { ll g = gcdll(x, den); if (g == 0) g = 1; x /= g; den /= g; return den == 1 ? to_string(x) : to_string(x) + "/" + to_string(den); }
static bool runseq(const vector<ll> &sz, Run &R, vector<string> &pl) {
  R.A.assign(K, 0); R.B.assign(K, 0); R.V = 0; R.T = (int)rootT; R.H.clear();
  { vector<int> H0; vector<pair<int,int>> P0(K, {0, 0}); R.key = keyof(0, H0, P0); }
  pl.assign(K, ""); vector<int> first(K, -1); vector<ll> seq;
  for (ll x : sz) {
    vector<ll> oldA = R.A; seq.push_back(x);
    if (!step(R, x, seq) || !checknode(R, seq)) return false;
    for (int j = 0; j < K; j++) { int b = (R.A[j] != oldA[j]) ? 0 : 1; if (first[j] < 0) first[j] = b; pl[j] += (b == first[j]) ? 'a' : 'b'; }
  }
  return true;
}
static void behaviour() {
  ll th = M / 3, sx = M / 6, te = M / 10, tt = M / 30;
  auto rep = [&](int n, ll x) { return vector<ll>(n, x); };
  auto cat = [&](vector<ll> a, const vector<ll> &b) { a.insert(a.end(), b.begin(), b.end()); return a; };
  struct NS { string name; vector<ll> s; };
  vector<NS> pairs = {{"(1/3,1/3)", {th, th}}, {"(1/6,1/6)", {sx, sx}}, {"(1/10,1/10)", {te, te}}};
  vector<NS> pre = {{"(1/3,1/3)", {th, th}}, {"(1/6,1/6,1/6,1/6)", rep(4, sx)}, {"(1/6,1/6,1/3)", {sx, sx, th}}, {"20 x 1/30", rep(20, tt)}};
  vector<NS> streams = {{"(1/3,1/3,2/3,2/3)", {th, th, 2 * th, 2 * th}}, {"(1/3,1/3,1)", {th, th, M}}, {"(1/6,1/6,1/3,1)", {sx, sx, th, M}},
    {"(1/6,1/6,1/3,2/3,2/3)", {sx, sx, th, 2 * th, 2 * th}}, {"(1/6 x4,1)", cat(rep(4, sx), {M})}, {"(1/6 x4,2/3,2/3)", cat(rep(4, sx), {2 * th, 2 * th})},
    {"(1/30 x20,1)", cat(rep(20, tt), {M})}, {"(1/30 x20,2/3,2/3)", cat(rep(20, tt), {2 * th, 2 * th})}, {"(1/10,1/10,4/5,1)", {te, te, 8 * te, M}},
    {"(1/2,1/2,1/2,1/2)", rep(4, M / 2)}, {"(1/4,1/4,1/2,1)", {M / 4, M / 4, M / 2, M}}};
  printf("BEHAVIOUR simcc tie=%d order=%d | copies with weights", tierule, ordrule); for (int x : w) printf(" %d", x); printf(" (W=%d)\n", W);
  for (auto &ns : pairs) { Run R; vector<string> pl; if (!runseq(ns.s, R, pl)) { printf("  FAIL on %s\n", ns.name.c_str()); continue; }
    ll same = 0; for (int j = 0; j < K; j++) if (min(R.A[j], R.B[j]) == 0) same += w[j];
    printf("  SAMEBIN %s: P = %s   per copy:", ns.name.c_str(), frs(same, W).c_str()); for (auto &q : pl) printf(" %s", q.c_str()); printf("\n"); }
  for (auto &ns : pre) { Run R; vector<string> pl; if (!runseq(ns.s, R, pl)) { printf("  FAIL on %s\n", ns.name.c_str()); continue; }
    map<ll, ll> dist; i128 ea = 0; for (int j = 0; j < K; j++) { ll a = min(R.A[j], R.B[j]); dist[a] += w[j]; ea += (i128)w[j] * a; }
    printf("  SMALLER LOAD after %s:", ns.name.c_str()); for (auto &kv : dist) printf(" P[%s] = %s", frs(kv.first, M).c_str(), frs(kv.second, W).c_str());
    printf(" ; E[smaller] = %s   per copy:", frs((ll)ea, (ll)W * M).c_str()); for (auto &q : pl) printf(" %s", q.c_str()); printf("\n"); }
  for (auto &ns : streams) { Run R; vector<string> pl; if (!runseq(ns.s, R, pl)) { printf("  FAIL on %s\n", ns.name.c_str()); continue; }
    i128 e = 0; for (int j = 0; j < K; j++) e += (i128)w[j] * max(R.A[j], R.B[j]);
    printf("  COST %s: E[cost] = %s   per copy cost:placement", ns.name.c_str(), frs((ll)e, (ll)W * M).c_str());
    for (int j = 0; j < K; j++) printf(" %s:%s", frs(max(R.A[j], R.B[j]), M).c_str(), pl[j].c_str()); printf("\n"); }
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage\n"); return 2; }
  ll n = 10000; unsigned seed = 1;
  for (int i = 2; i < argc; i++) {
    if (!strncmp(argv[i], "n=", 2)) n = atoll(argv[i] + 2);
    else if (!strncmp(argv[i], "seed=", 5)) seed = atoi(argv[i] + 5);
    else if (!strncmp(argv[i], "tie=", 4)) tierule = atoi(argv[i] + 4);
    else if (!strncmp(argv[i], "order=", 6)) ordrule = atoi(argv[i] + 6);
    else if (!strncmp(argv[i], "exh=", 4)) sscanf(argv[i] + 4, "%d,%d", &exD, &exL);
    else if (!strncmp(argv[i], "j1=", 3)) sscanf(argv[i] + 3, "%d,%d", &j1a, &j1b);
    else if (!strcmp(argv[i], "beh")) behmode = 1;
  }
  FILE *f = fopen(argv[1], "r"); if (!f) { perror("open"); return 2; }
  static char line[1 << 16];
  if (!fgets(line, sizeof line, f)) return 2;
  { string h = string(" ") + line; auto g = [&](const char *nm) { string p = string(" ") + nm + " "; size_t a = h.find(p); a += p.size(); size_t b = h.find_first_of(" \n", a); return h.substr(a, b - a); };
    k = atoi(g("k").c_str()); r = atoi(g("r").c_str()); x2 = atoi(g("x2").c_str()); rootT = atoll(g("root").c_str());
    string ws = g("weights"); size_t p = 0; while (p < ws.size()) { size_t q2 = ws.find(',', p); if (q2 == string::npos) q2 = ws.size(); w.push_back(atoi(ws.substr(p, q2 - p).c_str())); p = q2 + 1; } }
  K = (int)w.size(); F = k * r; W = 0; for (int x : w) W += x; M = (ll)F * Q;
  if (2 * F > 255) { fprintf(stderr, "F too large for byte keys\n"); return 2; }
  ll nst = 0;
  while (fgets(line, sizeof line, f)) {
    if (line[0] == '#' || line[0] == '\n') continue;
    char *p = line; int N = (int)strtol(p, &p, 10); int T = (int)strtol(p, &p, 10);
    while (*p == ' ') p++; if (*p != '|') { fprintf(stderr, "parse\n"); return 2; } p++;
    vector<int> H; while (*p == ' ') p++;
    if (*p == '-') { p++; } else { while (*p != '|') { while (*p == ' ') p++; if (*p == '|') break; H.push_back((int)strtol(p, &p, 10)); } }
    while (*p != '|') p++; p++;
    vector<pair<int,int>> P;
    for (int j = 0; j < K; j++) { int u = (int)strtol(p, &p, 10); if (*p != ',') { fprintf(stderr, "parse2\n"); return 2; } p++; int v = (int)strtol(p, &p, 10); P.push_back({u, v}); }
    sort(H.begin(), H.end());
    D[keyof(N, H, P)] = (uint16_t)T; nst++;
  }
  fclose(f);
  printf("simcc: cert %s k %d r %d F %d x2 %d K %d W %d, %lld states, root %lld, bound %lld/%lld = %.10f\n", argv[1], k, r, F, x2, K, W, nst, rootT, rootT, (ll)W * F, (double)rootT / (W * F));
  fflush(stdout);
  { vector<int> H0; vector<pair<int,int>> P0(K, {0, 0}); auto it = D.find(keyof(0, H0, P0)); if (it == D.end() || it->second != rootT) { printf("FAIL root\n"); return 1; } }
  if (behmode) { behaviour(); printf("  (steps %lld, fails %lld)\n", nsteps, nfail); return nfail ? 1 : 0; }
  if (exD > 0) {
    if (M % exD != 0) { fprintf(stderr, "D must divide M\n"); return 2; }
    exU = M / exD;
    Run R; R.A.assign(K, 0); R.B.assign(K, 0); R.V = 0; R.T = (int)rootT;
    { vector<int> H0; vector<pair<int,int>> P0(K, {0, 0}); R.key = keyof(0, H0, P0); }
    checknode(R, exseq);
    BS b0; b0[0] = 1;
    dfs(R, b0, 0, 0);
    printf("SUMMARY simcc %s | exhaustive D=%d L=%d first job in [%d,%d] tie=%d order=%d | nodes %lld steps %lld | FAILS %lld | max E[cost] %lld/%lld = %.10f | bound %.10f | ratio %.10f\n",
           argv[1], exD, exL, j1a, j1b > exD ? exD : j1b, tierule, ordrule, nodes, nsteps, nfail, bestXn, bestXd, bestE, (double)rootT / (W * F), bestE / ((double)rootT / (W * F)));
    printf("  worst input (in units of 1/%d):", exD); for (ll x : bestSeq) printf(" %lld", x / exU); printf("\n");
    return nfail ? 1 : 0;
  }
  mt19937_64 rng(seed);
  auto U = [&](ll a, ll b) { return a + (ll)(rng() % (unsigned long long)(b - a + 1)); };
  ll ninputs = 0, nskip = 0;
  for (ll it = 0; it < n; it++) {
    vector<ll> s; int fam = (int)(it % 4);
    if (fam == 0) {
      for (int b = 0; b < 2; b++) {
        ll left = (rng() % 5 == 0) ? U(1, M) : M;
        while (left > 0) {
          int md = (int)(rng() % 6); ll x;
          if (md == 0) x = U(1, M);
          else if (md == 1) { ll cc = U(1, F); ll d[] = {0, 1, -1, 2, -2, Q / 7, -(Q / 7), Q / 1000}; x = cc * Q + d[rng() % 8]; }
          else if (md == 2) { ll d[] = {1, 2, Q / 16, Q / 13, Q / 5, Q / 3, Q / 2}; x = d[rng() % 7]; }
          else if (md == 3) { ll t3 = M / 3 * U(1, 3); ll d[] = {0, 1, -1, Q / 9, -(Q / 9), Q / 11}; x = t3 + d[rng() % 6]; }
          else if (md == 4) { x = U(1, Q); }
          else { x = U(1, 4) * (M / 4) + (ll)(rng() % 3) - 1; }
          if (x <= 0) continue; if (x > left) x = left; s.push_back(x); left -= x; if (rng() % 25 == 0) break;
        }
      }
      shuffle(s.begin(), s.end(), rng);
    } else if (fam == 1) {
      ll dens[] = {F, 2LL * F, 3LL * F, 5LL * F, 7, 13, 16, 90, 144};
      ll nn = dens[rng() % 9]; ll sand = M / nn; ll a = U(1, max(1LL, nn / 2)), b2 = U(0, nn / 2);
      for (ll i = 0; i < a + b2; i++) s.push_back(sand);
      vector<ll> big = {M - a * sand, M - b2 * sand};
      vector<ll> bb;
      for (ll x : big) { if (x <= 0) continue; if (rng() % 2) { ll cut = x / 6 * U(1, 5); if (cut > 0 && cut < x) { bb.push_back(cut); bb.push_back(x - cut); } else bb.push_back(x); } else bb.push_back(x); }
      shuffle(bb.begin(), bb.end(), rng); for (ll x : bb) s.push_back(x);
    } else if (fam == 2) {
      int L = (int)U(2, 9);
      for (int i = 0; i < L; i++) { ll cc = U(1, F); ll d[] = {0, 1, -1, Q / 2, -(Q / 2), Q / 3, -(Q / 3), 2, -2}; ll x = cc * Q + d[rng() % 9]; if (x > 0 && x <= M) s.push_back(x); }
    } else {
      ll th = M / 3; vector<ll> base = (rng() % 2) ? vector<ll>{th, th, 2 * th, 2 * th} : vector<ll>{th, th, M};
      ll d[] = {0, 1, -1, Q, -Q, Q / 2, -(Q / 2), Q / 7, -(Q / 7)};
      for (ll x : base) { ll y = x + d[rng() % 9]; if (y > 0 && y <= M) s.push_back(y); }
    }
    if (s.empty() || (fam >= 2 && !packable(s))) { nskip++; continue; }
    ninputs++;
    Run R; R.A.assign(K, 0); R.B.assign(K, 0); R.V = 0; R.T = (int)rootT;
    { vector<int> H0; vector<pair<int,int>> P0(K, {0, 0}); R.key = keyof(0, H0, P0); }
    vector<ll> seq;
    for (ll x : s) { seq.push_back(x); if (!step(R, x, seq)) break; if (!checknode(R, seq)) break; }
    if ((it + 1) % (n / 10 > 0 ? n / 10 : 1) == 0) { printf("  %lld/%lld inputs, %lld steps, %lld fails, best E %.10f\n", it + 1, n, nsteps, nfail, bestE); fflush(stdout); }
  }
  printf("SUMMARY simcc %s | random n=%lld (%lld packable run, %lld skipped) tie=%d order=%d | nodes %lld steps %lld | FAILS %lld | max E[cost] %lld/%lld = %.10f | bound %.10f | ratio %.10f\n",
         argv[1], n, ninputs, nskip, tierule, ordrule, nodes, nsteps, nfail, bestXn, bestXd, bestE, (double)rootT / (W * F), bestE / ((double)rootT / (W * F)));
  printf("  counters: tie_u_eq_v %lld x2_relevant %lld t_eq_gapV %lld c0nu0 %lld potential_drop %lld\n", cnt_tie, cnt_x2rel, cnt_tgap, cnt_c0nu0, cnt_drop);
  printf("  worst input (base units of 1/%lld):", M); for (ll x : bestSeq) printf(" %lld", x); printf("\n");
  return nfail ? 1 : 0;
}
