// v1.cpp: V1, a reference checker of two-bin and three-bin certificates. Last line PASS (exit 0) or FAIL.
// g++ -O2 -std=c++17 -o v1 v1.cpp && ./v1 FILE
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
typedef long long ll;
typedef __int128 i128;

struct Trip { int n, e, b; };

static bool coupled(int m, int nu, const vector<Trip>& tr) {
  for (ll d = 1; d <= m; ++d)
    for (ll a = 0; a <= d; ++a) {
      ll U = d, L = 0;
      if (nu == 1) U = min(U, a); else L = max(L, a);
      for (const Trip& t : tr) {
        U = min(U, (ll)(t.n - t.b) * a + (ll)(t.b - t.e) * d);
        L = max(L, (ll)t.b * a - (ll)t.e * d);
      }
      if (U > L) return true;
    }
  return false;
}

static bool odo(vector<size_t>& idx, const vector<size_t>& lim) {
  for (size_t j = idx.size(); j-- > 0;) {
    if (++idx[j] < lim[j]) return true;
    idx[j] = 0;
  }
  return false;
}

static int patterns(int m, int K) {
  vector<Trip> all;
  for (int n = 1; n <= m; ++n)
    for (int e = 0; e < n; ++e)
      for (int b = 0; b <= n; ++b) all.push_back({n, e, b});
  ll allowed = 0, total = 0;
  for (int nu = 0; nu <= 1; ++nu) {
    vector<size_t> idx(K, 0), lim(K, all.size());
    for (bool more = true; more; more = odo(idx, lim), ++total) {
      vector<Trip> tr;
      for (int j = 0; j < K; ++j) tr.push_back(all[idx[j]]);
      if (!coupled(m, nu, tr)) continue;
      ++allowed;
      printf("%d", nu);
      for (const Trip& t : tr) printf(" %d%d%d", t.n, t.e, t.b);
      printf("\n");
    }
  }
  fprintf(stderr, "patterns m=%d K=%d: %lld allowed of %lld (copies in order)\n", m, K, allowed, total);
  return 0;
}

static int M, K, kk, rr, FF;
static vector<ll> w;
static ll T0;
static int stride;
static vector<int> dat;
static vector<ll> Tv;
static vector<long> lineOf;
static unordered_map<string, size_t> D;
static unordered_map<string, bool> splitMemo;

[[noreturn]] static void fail(const string& why) { printf("FAIL %s\n", why.c_str()); exit(1); }
static string at(long ln) { return "line " + to_string(ln) + ": "; }

static string s128(i128 v) {
  string s;
  do { s += char('0' + (int)(v % 10)); v /= 10; } while (v > 0);
  return string(s.rbegin(), s.rend());
}

static bool num(const string& s, ll& v) {
  if (s.empty() || s.size() > 18 || s.find_first_not_of("0123456789") != string::npos) return false;
  v = stoll(s);
  return true;
}

static bool numList(const string& s, vector<ll>& out) {
  for (size_t p0 = 0;; ) {
    const size_t p = s.find(',', p0);
    ll x = 0;
    if (!num(s.substr(p0, p == string::npos ? string::npos : p - p0), x)) return false;
    out.push_back(x);
    if (p == string::npos) return true;
    p0 = p + 1;
  }
}

static vector<string> toks(const string& line) {
  vector<string> t(1);
  for (char ch : line)
    if (ch != ' ' && ch != '\t') t.back() += ch;
    else if (!t.back().empty()) t.emplace_back();
  if (t.back().empty()) t.pop_back();
  return t;
}

static bool splittable(const vector<int>& h) {
  const string key((const char*)h.data(), h.size() * sizeof(int));
  auto it = splitMemo.find(key);
  if (it != splitMemo.end()) return it->second;
  ll sum = 0;
  for (int C = 1; C < kk; ++C) sum += (ll)C * h[C];
  bool ok = sum <= (ll)M * (kk - 1);
  set<vector<int>> cur = {vector<int>(M, 0)};
  for (int C = kk - 1; ok && C >= 1; --C)
    for (int c = 0; ok && c < h[C]; ++c) {
      set<vector<int>> nxt;
      for (vector<int> v : cur)
        for (int i = 0; i < M; ++i)
          if (v[i] + C <= kk - 1) {
            vector<int> u = v;
            u[i] += C;
            sort(u.begin(), u.end());
            nxt.insert(u);
          }
      cur.swap(nxt);
      ok = !cur.empty();
    }
  return splitMemo[key] = ok;
}

static string desc(const vector<ll>& s, ll T) {
  ostringstream o;
  o << "N=" << s[0] << " H={";
  for (int C = 1, first = 1; C < kk; ++C) {
    if (s[C] > M * (kk - 1)) { o << (first ? "" : ",") << s[C] << "x" << C; first = 0; continue; }
    for (ll c = 0; c < s[C]; ++c, first = 0) o << (first ? "" : ",") << C;
  }
  o << "} q=";
  for (int j = 0; j < K; ++j)
    for (int i = 0; i < M; ++i) o << (i ? "," : "(") << s[kk + j * M + i] << (i == M - 1 ? ")" : "");
  o << " T=" << T;
  return o.str();
}

static void addState(long ln, const vector<ll>& s, ll T) {
  auto where = [&]() { return at(ln) + desc(s, T); };
  const ll N = s[0];
  const ll* q = &s[kk];
  for (int j = 0; j < K; ++j)
    for (int i = 0; i + 1 < M; ++i)
      if (q[j * M + i] > q[j * M + i + 1]) fail("(C1) q_" + to_string(j + 1) + " is not nondecreasing, " + where());
  if (Tv.empty()) {
    for (int x = 0; x < stride; ++x)
      if (s[x] != 0) fail("(C2) the first state is not sigma_0, " + where());
    if (T > T0) fail("(C2) T(sigma_0) > T0 = " + to_string(T0) + ", " + where());
  }
  i128 cnt = 0, sumH = 0;
  for (int C = 1; C < kk; ++C) { cnt += s[C]; sumH += (i128)C * s[C]; }
  if (N > (ll)M * FF) fail("(C4) (A1) N > mF, " + where());
  if (cnt > (i128)M * (kk - 1)) fail("(C4) (A1) H is not m-splittable, " + where());
  vector<int> h(kk, 0);
  for (int C = 1; C < kk; ++C) h[C] = (int)s[C];
  if (!splittable(h)) fail("(C4) (A1) H is not m-splittable, " + where());
  if (cnt > 0 && (i128)N < (i128)rr * sumH + 1) fail("(C4) (A1) H is not empty and N < r*sum(H)+1, " + where());
  for (int j = 0; j < K; ++j) {
    int n = 0;
    i128 sq = 0;
    for (int i = 0; i < M; ++i) { n += q[j * M + i] > 0; sq += q[j * M + i]; }
    const string cj = " for copy " + to_string(j + 1) + ", ";
    if (N == 0 && n > 0) fail("(C4) (A2) N = 0 but q_j is not 0" + cj + where());
    if (N >= 1 && n == 0) fail("(C4) (A2) N >= 1 but n_j = 0" + cj + where());
    if (N >= 1 && (sq - N < 0 || sq - N > n - 1)) fail("(C4) (A2) e_j is not in [0, n_j-1]" + cj + where());
  }
  i128 pay = 0;
  for (int j = 0; j < K; ++j) pay += (i128)w[j] * q[j * M + M - 1];
  if (pay > T) fail("(C5) pay = " + s128(pay) + " > T, " + where());
  vector<int> si(s.begin(), s.end());
  const string key((const char*)si.data(), stride * sizeof(int));
  auto it = D.find(key);
  if (it != D.end()) fail("(C3) the state of line " + to_string(lineOf[it->second]) + " is listed again, " + where());
  D[key] = Tv.size();
  dat.insert(dat.end(), si.begin(), si.end());
  Tv.push_back(T);
  lineOf.push_back(ln);
}

static void checkMoves(ll& A, ll& I) {
  const int full = (1 << M) - 1;
  vector<int> hp(kk, 0), succ(stride);
  for (size_t s = 0; s < Tv.size(); ++s) {
    const int* st = &dat[s * stride];
    const int N = st[0], *q = st + kk;
    const ll T = Tv[s];
    vector<vector<int>> masks(K);
    vector<size_t> mlim(K);
    vector<Trip> tr(K);
    for (int j = 0; j < K; ++j) {
      int n = 0, sq = 0;
      for (int i = 0; i < M; ++i) { n += q[j * M + i] > 0; sq += q[j * M + i]; }
      tr[j].n = n;
      tr[j].e = sq - N;
      for (int o = 0; o <= full; ++o) {
        bool ok = N >= 1 || o == full;
        for (int i = 0; i < M; ++i)
          if (q[j * M + i] == 0 && !((o >> i) & 1)) ok = false;
        if (ok) masks[j].push_back(o);
      }
      mlim[j] = masks[j].size();
    }
    for (int c = 0; c < FF; ++c)
      for (int nu = 0; nu <= 1; ++nu) {
        if (N == 0 && nu == 0) continue;
        if (N + c + nu > M * FF) continue;
        const int C = c / rr;
        for (int x = 1; x < kk; ++x) hp[x] = st[x];
        if (C >= 1 && (++hp[C], !splittable(hp))) continue;
        vector<size_t> bi(K, 0);
        for (bool more = true; more; more = odo(bi, mlim)) {
          bool idle = c == 0 && nu == 0;
          for (int j = 0; j < K; ++j) {
            tr[j].b = 0;
            for (int i = 0; i < M; ++i) tr[j].b += q[j * M + i] > 0 && !((masks[j][bi[j]] >> i) & 1);
            if (tr[j].b == 0) idle = false;
          }
          if (N >= 1 && !coupled(M, nu, tr)) continue;
          ++A;
          if (idle) { ++I; continue; }
          bool answered = false;
          vector<size_t> ri(K, 0), rlim(K, M);
          for (bool rm = true; rm && !answered; rm = odo(ri, rlim)) {
            succ[0] = N + c + nu;
            for (int x = 1; x < kk; ++x) succ[x] = hp[x];
            for (int j = 0; j < K; ++j) {
              int* qj = &succ[kk + j * M];
              for (int i = 0; i < M; ++i) qj[i] = q[j * M + i];
              qj[ri[j]] += c + ((masks[j][bi[j]] >> ri[j]) & 1);
              sort(qj, qj + M);
            }
            auto it = D.find(string((const char*)succ.data(), stride * sizeof(int)));
            answered = it != D.end() && Tv[it->second] <= T;
          }
          if (answered) continue;
          string bits;
          for (int j = 0; j < K; ++j)
            for (int i = 0; i < M; ++i) bits += string(j && !i ? "," : "") + char('0' + ((masks[j][bi[j]] >> i) & 1));
          fail("(C6) no response answers the move c=" + to_string(c) + " nu=" + to_string(nu) + " o=" + bits +
               " (bits by rank, per copy), " + at(lineOf[s]) + desc(vector<ll>(st, st + stride), T));
        }
      }
  }
}

static void setParams(ll k, ll r, const vector<ll>& ws) {
  if (k < 2) fail("(C1) k < 2");
  if (r < 1) fail("(C1) r < 1");
  if (ws.empty() || ws.size() > 3) fail("(C1) the number K of weights is not in 1..3");
  for (ll x : ws) if (x < 1) fail("(C1) a weight is 0");
  if (k > 64 || r > 4096 || k * r > 4096) fail("(limit) V1 handles k <= 64 and F = kr <= 4096 only");
  kk = (int)k; rr = (int)r; FF = kk * rr; K = (int)ws.size(); w = ws; stride = kk + M * K;
}

static void parseTwoState(long ln, const string& line) {
  const vector<string> t = toks(line);
  const string bad = "(C1) " + at(ln) + "not a two-bin state line: " + line;
  vector<ll> s(stride, 0);
  ll T = 0, prev = 1, C = 0;
  if (t.size() < 4 || !num(t[0], s[0]) || !num(t[1], T) || t[2] != "|") fail(bad);
  size_t p = 3;
  while (p < t.size() && t[p] != "|") ++p;
  if (p == t.size() || p == 3) fail(bad);
  for (size_t i = 3; i < p && !(p == 4 && t[3] == "-"); ++i, prev = C, ++s[C]) {
    if (!num(t[i], C)) fail(bad);
    if (C < 1 || C > kk - 1) fail("(C1) " + at(ln) + "an element of H is outside {1,...,k-1}: " + line);
    if (C < prev) fail("(C1) " + at(ln) + "the elements of H are not in nondecreasing order: " + line);
  }
  if (t.size() - p - 1 != (size_t)K) fail(bad);
  for (int j = 0; j < K; ++j) {
    vector<ll> pr;
    if (!numList(t[p + 1 + j], pr) || pr.size() != 2) fail(bad);
    s[kk + 2 * j] = pr[0];
    s[kk + 2 * j + 1] = pr[1];
  }
  addState(ln, s, T);
}

int main(int argc, char** argv) {
  if (argc == 4 && string(argv[1]) == "--patterns") {
    const int m = atoi(argv[2]), Kp = atoi(argv[3]);
    if (m >= 2 && m <= 5 && Kp >= 1 && Kp <= 3) return patterns(m, Kp);
  }
  if (argc != 2 || argv[1][0] == '-') {
    fprintf(stderr, "usage: v1 FILE | v1 --patterns m K   (2<=m<=5, 1<=K<=3)\n");
    return 2;
  }
  ifstream in(argv[1], ios::binary);
  if (!in) fail("cannot open " + string(argv[1]));
  long ln = 0;
  string line;
  auto next = [&]() -> bool {
    if (!getline(in, line)) return false;
    ++ln;
    if (in.eof()) fail("(C1) " + at(ln) + "the last line does not end with a newline");
    return true;
  };
  if (!next()) fail("(C1) the file is empty");
  vector<string> t = toks(line);
  if (t.size() >= 4 && t[0] == "#" && t[1] == "rounded-game" && t[2] == "potential" && t[3] == "certificate:") {
    M = 2;
    ll k = 0, r = 0, x2 = 0;
    vector<ll> ws;
    set<string> seen;
    if ((t.size() - 4) % 2 != 0) fail("(C1) line 1: the header keywords and values do not pair up");
    for (size_t i = 4; i < t.size(); i += 2) {
      const string &key = t[i], &val = t[i + 1];
      if (!seen.insert(key).second) fail("(C1) line 1: the keyword " + key + " appears twice");
      bool ok = true;
      if (key == "k") ok = num(val, k);
      else if (key == "r") ok = num(val, r);
      else if (key == "x2") ok = num(val, x2);
      else if (key == "root") ok = num(val, T0);
      else if (key == "mode") ok = val == "rounded";
      else if (key == "weights") ok = numList(val, ws);
      else fail("(C1) line 1: unknown header keyword " + key);
      if (!ok) fail("(C1) line 1: bad value " + val + " of the keyword " + key);
    }
    if (seen.size() != 6) fail("(C1) line 1: the header lacks one of k, r, x2, weights, mode, root");
    setParams(k, r, ws);
    if (!next() || line.empty() || line[0] != '#') fail("(C1) line 2 does not begin with #");
    while (next()) parseTwoState(ln, line);
  } else {
    M = 3;
    auto comment = [](const string& s) {
      const size_t p = s.find_first_not_of(" \t");
      return p == string::npos || s[p] == '#';
    };
    while (comment(line))
      if (!next()) fail("(C1) the file has no header line");
    t = toks(line);
    if (t[0] != "RG3CERT") fail("(C1) " + at(ln) + "neither a two-bin header nor an RG3CERT header");
    vector<ll> v(t.size(), 0);
    for (size_t i = 1; i < t.size(); ++i)
      if (!num(t[i], v[i])) fail("(C1) " + at(ln) + "bad header token " + t[i]);
    if (t.size() < 4 || (ll)t.size() != v[3] + 6) fail("(C1) " + at(ln) + "the header does not have K+6 tokens");
    const ll K3 = v[3], n = v[5 + K3];
    T0 = v[4 + K3];
    if (n < 1) fail("(C1) " + at(ln) + "the header has n < 1");
    setParams(v[1], v[2], vector<ll>(v.begin() + 4, v.begin() + 4 + K3));
    ll cnt = 0;
    while (next()) {
      if (comment(line)) continue;
      if (++cnt > n) fail("(C1) " + at(ln) + "more than n = " + to_string(n) + " state lines");
      t = toks(line);
      if ((ll)t.size() != stride + 1) fail("(C1) " + at(ln) + "a state line needs k+3K+1 tokens: " + line);
      vector<ll> s(stride, 0);
      ll T = 0;
      for (int x = 0; x <= stride; ++x)
        if (!num(t[x], x < stride ? s[x] : T)) fail("(C1) " + at(ln) + "bad token " + t[x]);
      addState(ln, s, T);
    }
    if (cnt != n) fail("(C1) the header announces n = " + to_string(n) + " state lines, the file has " + to_string(cnt));
  }
  if (Tv.empty()) fail("(C2) the file lists no state");
  ll A = 0, I = 0;
  checkMoves(A, I);
  i128 W = 0, a = T0, b;
  for (ll x : w) W += x;
  const i128 den = b = W * FF;
  while (b != 0) { const i128 r = a % b; a = b; b = r; }
  string ws;
  for (int j = 0; j < K; ++j) ws += (j ? "," : "") + to_string(w[j]);
  printf("PASS m %d k %d r %d weights %s T0 %lld states %zu moves %lld nonidle %lld W %s F %d bound %lld/%s = %s/%s\n",
         M, kk, rr, ws.c_str(), T0, Tv.size(), A, A - I, s128(W).c_str(), FF, T0, s128(den).c_str(),
         s128(T0 / a).c_str(), s128(den / a).c_str());
  return 0;
}
