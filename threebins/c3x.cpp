// c3x.cpp: a third checker of rg3.cpp certificates, written apart from c3a and c3b. One line, PASS (exit 0) or FAIL.
// g++ -O2 -std=c++17 -fopenmp -o c3x c3x.cpp && ./c3x FILE
// Without OpenMP: g++ -O2 -std=c++17 -Iserial -o c3x c3x.cpp
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
#include <omp.h>

typedef unsigned long long u64;
typedef long long i64;
typedef unsigned __int128 u128;

static const u64 NONE = ~0ULL;

[[noreturn]] static void verdictFail(int check, const std::string& state, const std::string& why) {
  printf("FAIL check %d state %s: %s\n", check, state.c_str(), why.c_str());
  fflush(stdout);
  exit(1);
}
[[noreturn]] static void unsupported(const std::string& why) {
  printf("UNSUPPORTED: %s\n", why.c_str());
  fflush(stdout);
  exit(2);
}
[[noreturn]] static void internalError(const std::string& why) {
  printf("INTERNAL ERROR: %s\n", why.c_str());
  fflush(stdout);
  exit(3);
}
#define ENSURE(c)                                                                          \
  do {                                                                                     \
    if (!(c)) internalError(std::string("c3x.cpp line ") + std::to_string(__LINE__) + ": " #c); \
  } while (0)

static std::string str(u64 v) { return std::to_string(v); }
static std::string str128(u128 v) {
  if (v == 0) return "0";
  std::string s;
  while (v) { s += char('0' + (int)(v % 10)); v /= 10; }
  std::reverse(s.begin(), s.end());
  return s;
}
static double now() {
  return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}

static bool splitsInto3(const std::vector<int>& cnt, int cap) {
  long tot = 0;
  for (size_t C = 1; C < cnt.size(); C++) tot += (long)C * cnt[C];
  if (tot > 3L * cap) return false;
  std::set<std::array<int, 3>> cur;
  cur.insert({0, 0, 0});
  for (size_t C = 1; C < cnt.size(); C++)
    for (int rep = 0; rep < cnt[C]; rep++) {
      std::set<std::array<int, 3>> nxt;
      for (const auto& g : cur)
        for (int i = 0; i < 3; i++)
          if (g[i] + (int)C <= cap) {
            std::array<int, 3> h = g;
            h[i] += (int)C;
            std::sort(h.begin(), h.end());
            nxt.insert(h);
          }
      if (nxt.empty()) return false;
      cur.swap(nxt);
    }
  return true;
}

static int pk = 0, pr = 0, pK = 0, pF = 0;
static u64 pW[8], pT0 = 0, pN = 0;
static int KL = 0;

static std::vector<uint16_t> arena;
static std::vector<u64> potRow;
static std::vector<uint32_t> rowId;
static std::map<std::vector<u64>, u64> bigKeys;
static std::vector<uint32_t> slots;
static u64 slotMask = 0;

static inline u64 hashKey(const uint16_t* key) {
  u64 h = 0x243F6A8885A308D3ULL;
  for (int i = 0; i < KL; i++) {
    h ^= key[i];
    h *= 0x9E3779B97F4A7C15ULL;
    h ^= h >> 29;
  }
  h ^= h >> 32;
  h *= 0xD6E8FEB86659FD93ULL;
  h ^= h >> 32;
  return h;
}
static inline u64 findRow(const uint16_t* key) {
  u64 i = hashKey(key) & slotMask;
  for (;;) {
    const uint32_t s = slots[i];
    if (s == UINT32_MAX) return NONE;
    if (memcmp(&arena[(size_t)s * KL], key, sizeof(uint16_t) * KL) == 0) return s;
    i = (i + 1) & slotMask;
  }
}
static u64 insertRow(uint32_t s) {
  const uint16_t* key = &arena[(size_t)s * KL];
  u64 i = hashKey(key) & slotMask;
  for (;;) {
    const uint32_t t = slots[i];
    if (t == UINT32_MAX) { slots[i] = s; return NONE; }
    if (memcmp(&arena[(size_t)t * KL], key, sizeof(uint16_t) * KL) == 0) return t;
    i = (i + 1) & slotMask;
  }
}

static std::map<std::vector<int>, bool> splitCache;
static std::vector<int> lastCnt;
static bool lastSplit = false;
static std::string check4(const u64* v) {
  const u64 N = v[0];
  if (N > 3ULL * pF) return "N=" + str(N) + " exceeds 3F=" + str(3ULL * pF);
  u128 S = 0;
  for (int C = 1; C <= pk - 1; C++) S += (u128)C * v[C];
  if (S > (u128)(3 * (pk - 1))) return "the classes of H sum to " + str128(S) + " > 3(k-1), so H does not split";
  std::vector<int> cnt(pk, 0);
  for (int C = 1; C <= pk - 1; C++) cnt[C] = (int)v[C];
  bool sp;
  if (!lastCnt.empty() && cnt == lastCnt) sp = lastSplit;
  else {
    auto it = splitCache.find(cnt);
    if (it == splitCache.end()) { sp = splitsInto3(cnt, pk - 1); splitCache[cnt] = sp; }
    else sp = it->second;
    lastCnt = cnt;
    lastSplit = sp;
  }
  if (!sp) return "H does not split into three groups with class sums <= k-1";
  if (S > 0 && (u128)N < (u128)pr * S + 1)
    return "H is not empty and N=" + str(N) + " < r*sum(H)+1=" + str128((u128)pr * S + 1);
  for (int j = 0; j < pK; j++) {
    const u64* q = v + pk + 3 * j;
    if (N == 0) {
      if (q[0] || q[1] || q[2]) return "N=0 but copy " + str(j + 1) + " has a positive rounded load";
    } else {
      const int n = (q[0] > 0) + (q[1] > 0) + (q[2] > 0);
      if (n == 0) return "N>=1 but copy " + str(j + 1) + " has no nonempty bin";
      const u128 s = (u128)q[0] + q[1] + q[2];
      if (s < (u128)N || s - N > (u128)(n - 1))
        return "copy " + str(j + 1) + " has e=sum(q)-N outside [0, n_j-1] (n_j=" + str(n) + ")";
    }
  }
  return "";
}

struct CopyM4 {
  bool valid[8];
  int b[8];
  int lo[8][6], up[8][6];
};

struct Scratch {
  std::vector<u64> memoVal;
  std::vector<uint32_t> memoStamp;
  uint32_t stamp = 0;
  std::vector<uint8_t> tup[2];
  std::vector<uint8_t> allB[2];
  std::vector<uint16_t> base, buf;
  u64 moves = 0;
  void init() {
    size_t m = 1;
    for (int j = 0; j < pK; j++) m *= 6;
    memoVal.assign(m, 0);
    memoStamp.assign(m, 0);
    base.assign(KL, 0);
    buf.assign(KL, 0);
  }
};

static std::vector<uint32_t> hidRow;
static std::vector<u64> hMask;

static void enumTuples(int j, const CopyM4* cm, const int* lo, const int* up, int alive, bool allB,
                       uint8_t* cur, std::vector<uint8_t>& out, std::vector<uint8_t>& outB) {
  if (j == pK) {
    out.insert(out.end(), cur, cur + pK);
    outB.push_back(allB ? 1 : 0);
    return;
  }
  for (int o = 0; o < 8; o++) {
    if (!cm[j].valid[o]) continue;
    int nl[6], nh[6], a = 0;
    for (int m = 0; m < 6; m++) {
      nl[m] = std::max(lo[m], cm[j].lo[o][m]);
      nh[m] = std::min(up[m], cm[j].up[o][m]);
      if (((alive >> m) & 1) && nl[m] < nh[m]) a |= 1 << m;
    }
    if (!a) continue;
    cur[j] = (uint8_t)o;
    enumTuples(j + 1, cm, nl, nh, a, allB && cm[j].b[o] >= 1, cur, out, outB);
  }
}

static std::string tripleStr(const int* t) {
  return "(" + str(t[0]) + "," + str(t[1]) + "," + str(t[2]) + ")";
}

static bool checkRow(u64 row, Scratch& sc, std::string* why) {
  const uint16_t* key = &arena[(size_t)row * KL];
  const int N = key[0];
  const u64 T = potRow[row];
  int q[8][3];
  for (int j = 0; j < pK; j++)
    for (int i = 0; i < 3; i++) q[j][i] = key[pk + 3 * j + i];
  for (int nu = 0; nu < 2; nu++) { sc.tup[nu].clear(); sc.allB[nu].clear(); }
  if (N == 0) {
    for (int j = 0; j < pK; j++) sc.tup[1].push_back(7);
    sc.allB[1].push_back(0);
  } else {
    CopyM4 cm[8];
    for (int j = 0; j < pK; j++) {
      const int n = (q[j][0] > 0) + (q[j][1] > 0) + (q[j][2] > 0);
      const int e = q[j][0] + q[j][1] + q[j][2] - N;
      ENSURE(n >= 1 && e >= 0 && e <= n - 1);
      for (int o = 0; o < 8; o++) {
        bool ok = true;
        int b = 0;
        for (int i = 0; i < 3; i++) {
          const int bit = (o >> i) & 1;
          if (q[j][i] == 0) { if (bit == 0) ok = false; }
          else if (bit == 0) b++;
        }
        cm[j].valid[o] = ok;
        cm[j].b[o] = b;
        for (int m = 0; m < 6; m++) {
          const int Tm = 2 * m + 1;
          cm[j].lo[o][m] = b * Tm - 12 * e;
          cm[j].up[o][m] = (n - b) * Tm + 12 * (b - e);
        }
      }
    }
    for (int nu = 0; nu < 2; nu++) {
      int lo[6], up[6], alive = 0;
      for (int m = 0; m < 6; m++) {
        const int Tm = 2 * m + 1;
        lo[m] = (nu == 0) ? Tm : 0;
        up[m] = (nu == 1) ? Tm : 12;
        if (lo[m] < up[m]) alive |= 1 << m;
      }
      uint8_t cur[8];
      enumTuples(0, cm, lo, up, alive, true, cur, sc.tup[nu], sc.allB[nu]);
    }
  }
  const u64 hm = hMask[hidRow[row]];
  int pw6[9];
  pw6[0] = 1;
  for (int j = 1; j <= pK; j++) pw6[j] = pw6[j - 1] * 6;
  for (int c = 0; c <= pF - 1; c++) {
    const int C = c / pr;
    for (int nu = 0; nu < 2; nu++) {
      if (N == 0 && nu == 0) continue;
      if (N + c + nu > 3 * pF) continue;
      if (C >= 1 && !((hm >> C) & 1)) continue;
      const size_t ntup = sc.allB[nu].size();
      if (ntup == 0) continue;
      for (int i = 0; i < KL; i++) sc.base[i] = key[i];
      sc.base[0] = (uint16_t)(N + c + nu);
      if (C >= 1) sc.base[C] = (uint16_t)(key[C] + 1);
      int nt[8][3][2][3];
      bool fits[8][3][2];
      for (int j = 0; j < pK; j++)
        for (int i = 0; i < 3; i++)
          for (int o = 0; o < 2; o++) {
            int t3[3] = {q[j][0], q[j][1], q[j][2]};
            t3[i] += c + o;
            std::sort(t3, t3 + 3);
            fits[j][i][o] = (t3[2] <= 65535);
            for (int z = 0; z < 3; z++) nt[j][i][o][z] = t3[z];
          }
      if (++sc.stamp == 0) {
        std::fill(sc.memoStamp.begin(), sc.memoStamp.end(), 0);
        sc.stamp = 1;
      }
      auto cell = [&](int combo) -> u64 {
        if (sc.memoStamp[combo] == sc.stamp) return sc.memoVal[combo];
        u64 res = NONE;
        bool ok = true;
        for (int i = 0; i < KL; i++) sc.buf[i] = sc.base[i];
        for (int j = 0; j < pK; j++) {
          const int d = (combo / pw6[j]) % 6, i = d / 2, o = d % 2;
          if (!fits[j][i][o]) { ok = false; break; }
          for (int z = 0; z < 3; z++) sc.buf[pk + 3 * j + z] = (uint16_t)nt[j][i][o][z];
        }
        if (ok && N + c + nu <= 65535) {
          const u64 r2 = findRow(sc.buf.data());
          if (r2 != NONE) res = potRow[r2];
        }
        sc.memoStamp[combo] = sc.stamp;
        sc.memoVal[combo] = res;
        return res;
      };
      for (size_t ti = 0; ti < ntup; ti++) {
        const uint8_t* tp = &sc.tup[nu][ti * pK];
        if (c == 0 && nu == 0 && sc.allB[nu][ti]) continue;
        sc.moves++;
        int ii[8] = {0, 0, 0, 0, 0, 0, 0, 0};
        bool ok = false;
        for (;;) {
          int combo = 0;
          for (int j = 0; j < pK; j++) combo += (2 * ii[j] + ((tp[j] >> ii[j]) & 1)) * pw6[j];
          const u64 v = cell(combo);
          if (v != NONE && v <= T) { ok = true; break; }
          int j = 0;
          while (j < pK && ii[j] == 2) { ii[j] = 0; j++; }
          if (j == pK) break;
          ii[j]++;
        }
        if (!ok) {
          if (why) {
            std::string d = "N=" + str(N) + " H=(";
            for (int C2 = 1; C2 <= pk - 1; C2++) d += (C2 > 1 ? "," : "") + str(key[C2]);
            d += ") q=";
            for (int j = 0; j < pK; j++) d += tripleStr(q[j]);
            d += " T=" + str(T) + "; move c=" + str(c) + " nu=" + str(nu) + " bits(rank1,2,3)=";
            for (int j = 0; j < pK; j++) {
              if (j) d += "/";
              for (int i = 0; i < 3; i++) d += char('0' + ((tp[j] >> i) & 1));
            }
            int listed = 0;
            u64 least = NONE;
            for (int combo = 0; combo < pw6[pK]; combo++) {
              bool mine = true;
              for (int j = 0; j < pK; j++) {
                const int dd = (combo / pw6[j]) % 6;
                if ((dd % 2) != ((tp[j] >> (dd / 2)) & 1)) mine = false;
              }
              if (!mine) continue;
              const u64 v = cell(combo);
              if (v != NONE) { listed++; least = std::min(least, v); }
            }
            d += ": no response reaches a listed state with potential <= " + str(T) + " (" + str(listed) +
                 " responses reach listed states" + (listed ? ", least potential " + str(least) : std::string()) + ")";
            *why = d;
          }
          return false;
        }
      }
    }
  }
  return true;
}

static bool tableAllowed(int nu, const std::vector<std::array<int, 3>>& types) {
  int lo = 1, hi = 4;
  for (const auto& ty : types) {
    const int n = ty[0], e = ty[1], b = ty[2], eps = e - nu;
    int a, z;
    if (eps == -1) { if (b != 0) return false; a = 1; z = 4; }
    else if (eps == n - 1) { if (b != n) return false; a = 1; z = 4; }
    else if (n == 2 && eps == 0) { const int I[3][2] = {{3, 4}, {1, 4}, {1, 2}}; a = I[b][0]; z = I[b][1]; }
    else if (n == 3 && eps == 0) { const int I[4][2] = {{2, 4}, {1, 4}, {1, 2}, {1, 1}}; a = I[b][0]; z = I[b][1]; }
    else if (n == 3 && eps == 1) { const int I[4][2] = {{4, 4}, {3, 4}, {1, 4}, {1, 3}}; a = I[b][0]; z = I[b][1]; }
    else internalError("table case");
    lo = std::max(lo, a);
    hi = std::min(hi, z);
  }
  return lo <= hi;
}
static int midpointAllowed(int nu, const std::vector<std::array<int, 3>>& types, int* X) {
  for (int m = 0; m < 6; m++) {
    const int Tm = 2 * m + 1;
    int lo = (nu == 0) ? Tm : 0, up = (nu == 1) ? Tm : 12;
    for (const auto& ty : types) {
      const int n = ty[0], e = ty[1], b = ty[2];
      lo = std::max(lo, b * Tm - 12 * e);
      up = std::min(up, (n - b) * Tm + 12 * (b - e));
    }
    if (lo < up) { *X = lo; return m; }
  }
  return -1;
}

static bool splitBrute(std::vector<int>& items, size_t i, int* g, int cap) {
  if (i == items.size()) return true;
  for (int z = 0; z < 3; z++)
    if (g[z] + items[i] <= cap) {
      g[z] += items[i];
      const bool ok = splitBrute(items, i + 1, g, cap);
      g[z] -= items[i];
      if (ok) return true;
    }
  return false;
}

static int selftest() {
  int bad = 0;
  std::vector<std::array<int, 3>> TY;
  for (int n = 1; n <= 3; n++)
    for (int e = 0; e <= n - 1; e++)
      for (int b = 0; b <= n; b++) TY.push_back({n, e, b});
  ENSURE(TY.size() == 20);
  i64 allowed[2] = {0, 0}, mism = 0, witBad = 0;
  for (int nu = 0; nu < 2; nu++)
    for (u64 mask = 0; mask < (1ULL << 20); mask++) {
      std::vector<std::array<int, 3>> ty;
      for (int i = 0; i < 20; i++)
        if ((mask >> i) & 1) ty.push_back(TY[i]);
      int X = -1;
      const int m = midpointAllowed(nu, ty, &X);
      const bool a = (m >= 0), t = tableAllowed(nu, ty);
      if (a != t) mism++;
      if (!a) continue;
      allowed[nu]++;
      const i64 T = 2 * m + 1;
      bool ok = (X >= 0 && X < 12) && ((T > X) == (nu == 1));
      for (const auto& tyv : ty) {
        const i64 n = tyv[0], e = tyv[1], b = tyv[2];
        const i64 P = 12 * e + X - b * T, Q = b * (12 - T) + (n - b) * T;
        if (!(Q > 0 && P >= 0 && P < Q)) { ok = false; break; }
        const i64 f0 = T * Q + P * (12 - T), f1 = P * T, tq = T * Q, one = 12 * Q;
        if (b > 0 && !(f0 >= tq && f0 < one)) ok = false;
        if (n - b > 0 && !(f1 >= 0 && f1 < tq)) ok = false;
        if (b * f0 + (n - b) * f1 != (12 * e + X) * Q) ok = false;
      }
      if (!ok) witBad++;
    }
  printf("selftest 1: midpoint test vs SPEC3 Table 3.2 on 2 x 2^20 sets of types: %lld mismatches\n", mism);
  printf("selftest 1: allowed sets nu=0 %lld, nu=1 %lld (SPEC3 3.8 Part D says 2816 each)\n", allowed[0], allowed[1]);
  printf("selftest 2: explicit witnesses failing the definition: %lld\n", witBad);
  if (mism || witBad || allowed[0] != 2816 || allowed[1] != 2816) bad++;
  std::mt19937_64 g(20261117);
  i64 tests = 0, sm = 0;
  for (int k = 2; k <= 9; k++)
    for (int rep = 0; rep < 3000; rep++) {
      std::vector<int> cnt(k, 0), items;
      const int m = (int)(g() % 12);
      for (int t = 0; t < m; t++) {
        const int C = 1 + (int)(g() % (k - 1));
        cnt[C]++;
        items.push_back(C);
      }
      std::sort(items.rbegin(), items.rend());
      int gg[3] = {0, 0, 0};
      tests++;
      if (splitsInto3(cnt, k - 1) != splitBrute(items, 0, gg, k - 1)) sm++;
    }
  printf("selftest 3: split test vs brute force: %lld cases, %lld mismatches\n", tests, sm);
  if (sm) bad++;
  printf("SELFTEST %s\n", bad ? "FAIL" : "PASS");
  return bad ? 1 : 0;
}

static bool parseNum(const char* b, const char* e, u64& v) {
  const long len = e - b;
  if (len < 1 || len > 18) return false;
  u64 x = 0;
  for (const char* p = b; p < e; p++) {
    if (*p < '0' || *p > '9') return false;
    x = x * 10 + (u64)(*p - '0');
  }
  v = x;
  return true;
}

int main(int argc, char** argv) {
  if (argc == 2 && strcmp(argv[1], "--selftest") == 0) return selftest();
  if (argc != 2) {
    fprintf(stderr, "usage: c3x <certificate> | c3x --selftest\n");
    return 2;
  }
  const double t0 = now();
  FILE* f = fopen(argv[1], "rb");
  if (!f) unsupported(std::string("cannot open ") + argv[1]);
  char* line = nullptr;
  size_t cap = 0;
  ssize_t len;
  u64 lineNo = 0, count = 0;
  bool haveHeader = false;
  std::vector<const char*> tb, te;
  std::vector<u64> v;
  u64 first4 = NONE, first5 = NONE;
  std::string why4, why5, why2;
  bool rootBad = false;
  while ((len = getline(&line, &cap, f)) != -1) {
    lineNo++;
    const bool nl = (len > 0 && line[len - 1] == '\n');
    const char* b = line;
    const char* e = line + (nl ? len - 1 : len);
    if (!nl) verdictFail(1, haveHeader ? str(count) : "-", "line " + str(lineNo) + " does not end with a newline");
    const char* s = b;
    while (s < e && (*s == ' ' || *s == '\t')) s++;
    if (s == e || *s == '#') continue;
    tb.clear();
    te.clear();
    while (s < e) {
      if (*s == ' ' || *s == '\t') { s++; continue; }
      tb.push_back(s);
      while (s < e && *s != ' ' && *s != '\t') s++;
      te.push_back(s);
    }
    const std::string L = "line " + str(lineNo) + ": ";
    if (!haveHeader) {
      if (!(te[0] - tb[0] == 7 && memcmp(tb[0], "RG3CERT", 7) == 0))
        verdictFail(1, "-", L + "the first line that is not blank or a comment must start with RG3CERT");
      if (tb.size() < 4) verdictFail(1, "-", L + "the header is too short");
      v.assign(tb.size(), 0);
      for (size_t i = 1; i < tb.size(); i++)
        if (!parseNum(tb[i], te[i], v[i])) verdictFail(1, "-", L + "header token " + str(i + 1) + " is not a number of 1 to 18 digits");
      const u64 k = v[1], r = v[2], K = v[3];
      if (K < 1 || K > 8) verdictFail(1, "-", L + "K is not in 1..8");
      if (tb.size() != K + 6) verdictFail(1, "-", L + "the header has " + str(tb.size()) + " tokens, expected K+6=" + str(K + 6));
      if (k < 2) verdictFail(1, "-", L + "k < 2");
      if (r < 1) verdictFail(1, "-", L + "r < 1");
      for (u64 j = 0; j < K; j++)
        if (v[4 + j] < 1) verdictFail(1, "-", L + "weight w_" + str(j + 1) + " < 1");
      pT0 = v[4 + K];
      pN = v[5 + K];
      if (pN < 1) verdictFail(1, "-", L + "n < 1");
      if (k > 64) unsupported("k > 64");
      if (r > 4096 || k * r > 4096) unsupported("F = k r > 4096");
      if (pN >= 0xFFFFFFF0ULL) unsupported("n >= 2^32 - 16");
      pk = (int)k; pr = (int)r; pK = (int)K; pF = pk * pr;
      for (int j = 0; j < pK; j++) pW[j] = v[4 + j];
      KL = pk + 3 * pK;
      haveHeader = true;
      continue;
    }
    if (count >= pN) verdictFail(1, str(count), L + "more than n=" + str(pN) + " state lines");
    if (tb.size() != (size_t)KL + 1)
      verdictFail(1, str(count), L + str(tb.size()) + " tokens, expected k+3K+1=" + str(KL + 1));
    v.assign(KL + 1, 0);
    for (int i = 0; i <= KL; i++)
      if (!parseNum(tb[i], te[i], v[i])) verdictFail(1, str(count), L + "token " + str(i + 1) + " is not a number of 1 to 18 digits");
    for (int j = 0; j < pK; j++) {
      const u64* q = &v[pk + 3 * j];
      if (!(q[0] <= q[1] && q[1] <= q[2])) verdictFail(1, str(count), L + "the triple of copy " + str(j + 1) + " is not sorted");
    }
    const u64 id = count;
    if (id == 0) {
      for (int i = 0; i < KL; i++)
        if (v[i] != 0) rootBad = true;
      if (rootBad) why2 = "state 0 is not the root (N, every h_C and every q must be 0)";
      else if (v[KL] > pT0) { rootBad = true; why2 = "the root's potential " + str(v[KL]) + " exceeds T0=" + str(pT0); }
    }
    if (first4 == NONE) {
      const std::string w = check4(v.data());
      if (!w.empty()) { first4 = id; why4 = w; }
    }
    if (first5 == NONE) {
      u128 pay = 0;
      for (int j = 0; j < pK; j++) pay += (u128)pW[j] * v[pk + 3 * j + 2];
      if (pay > (u128)v[KL]) { first5 = id; why5 = "payoff sum_j w_j q_{j,3}=" + str128(pay) + " exceeds T=" + str(v[KL]); }
    }
    bool small = true;
    for (int i = 0; i < KL; i++)
      if (v[i] > 65535) small = false;
    if (small) {
      for (int i = 0; i < KL; i++) arena.push_back((uint16_t)v[i]);
      potRow.push_back(v[KL]);
      rowId.push_back((uint32_t)id);
    } else {
      std::vector<u64> kv(v.begin(), v.begin() + KL);
      if (!bigKeys.count(kv)) bigKeys[kv] = id;
      else {
        bigKeys[kv] = std::min(bigKeys[kv], id);
      }
    }
    count++;
  }
  free(line);
  fclose(f);
  if (!haveHeader) verdictFail(1, "-", "no header line");
  if (count < pN) verdictFail(1, str(count), "the file ends after " + str(count) + " state lines, the header says n=" + str(pN));
  if (rootBad) verdictFail(2, "0", why2);

  const u64 rows = rowId.size();
  {
    u64 capSlots = 16;
    while (capSlots < 2 * rows + 2) capSlots <<= 1;
    slots.assign(capSlots, UINT32_MAX);
    slotMask = capSlots - 1;
  }
  u64 dup = NONE, dupOf = NONE;
  for (u64 rw = 0; rw < rows; rw++) {
    const u64 other = insertRow((uint32_t)rw);
    if (other != NONE) { dup = rowId[rw]; dupOf = rowId[other]; break; }
  }
  if (!bigKeys.empty()) {
  }
  if (dup != NONE) verdictFail(3, str(dup), "same key as state " + str(dupOf));
  if (first4 != NONE) verdictFail(4, str(first4), why4);
  if (first5 != NONE) verdictFail(5, str(first5), why5);
  ENSURE(bigKeys.empty() && rows == count);
  for (u64 rw = 0; rw < rows; rw++) ENSURE(rowId[rw] == rw);
  const double t1 = now();

  hidRow.assign(rows, 0);
  {
    std::unordered_map<std::string, uint32_t> hix;
    std::vector<std::vector<int>> hs;
    std::string hb((size_t)(pk - 1), '\0');
    for (u64 rw = 0; rw < rows; rw++) {
      const uint16_t* key = &arena[rw * KL];
      for (int C = 1; C <= pk - 1; C++) hb[C - 1] = (char)key[C];
      auto it = hix.find(hb);
      if (it == hix.end()) {
        const uint32_t id = (uint32_t)hs.size();
        hix.emplace(hb, id);
        std::vector<int> cnt(pk, 0);
        for (int C = 1; C <= pk - 1; C++) cnt[C] = key[C];
        hs.push_back(cnt);
        hidRow[rw] = id;
      } else hidRow[rw] = it->second;
    }
    hMask.assign(hs.size(), 0);
    for (size_t h = 0; h < hs.size(); h++)
      for (int C = 1; C <= pk - 1; C++) {
        std::vector<int> c2 = hs[h];
        c2[C]++;
        if (splitsInto3(c2, pk - 1)) hMask[h] |= 1ULL << C;
      }
    fprintf(stderr, "[c3x] %llu states, %zu distinct H, parse and checks 1-5 %.1f s\n", (u64)rows, hs.size(), t1 - t0);
  }

  std::atomic<u64> minFail(NONE);
  u64 totalMoves = 0;
#pragma omp parallel reduction(+ : totalMoves)
  {
    Scratch sc;
    sc.init();
#pragma omp for schedule(dynamic, 512)
    for (i64 rw = 0; rw < (i64)rows; rw++) {
      if ((u64)rw > minFail.load(std::memory_order_relaxed)) continue;
      if (!checkRow((u64)rw, sc, nullptr)) {
        u64 cur = minFail.load();
        while ((u64)rw < cur && !minFail.compare_exchange_weak(cur, (u64)rw)) {
        }
      }
    }
    totalMoves += sc.moves;
  }
  if (minFail.load() != NONE) {
    Scratch sc;
    sc.init();
    std::string why;
    const bool again = checkRow(minFail.load(), sc, &why);
    ENSURE(!again);
    verdictFail(6, str(minFail.load()), why);
  }
  fprintf(stderr, "[c3x] check 6: %llu non-idle moves, %d threads, %.1f s (total %.1f s)\n", totalMoves,
          omp_get_max_threads(), now() - t1, now() - t0);
  std::string ws;
  u64 W = 0;
  for (int j = 0; j < pK; j++) { ws += (j ? "," : "") + str(pW[j]); W += pW[j]; }
  printf("PASS k %d r %d weights %s T0 %llu states %llu moves %llu bound %llu/%s\n", pk, pr, ws.c_str(), pT0,
         (u64)rows, totalMoves, pT0, str128((u128)W * (u128)pF).c_str());
  fflush(stdout);
  return 0;
}
