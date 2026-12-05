// enum.cpp: derives the allowed moves of the three-bin game from real loads on a grid, in exact integer arithmetic.
// g++ -O2 -std=c++17 -o enum enum.cpp && ./enum NMAX D [D ...]   or   ./enum direct
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <set>
#include <array>
#include <string>
#include <algorithm>
typedef long long ll;
typedef unsigned long long u64;

static const int NT = 6;
static const int TN[NT] = {1,2,2,3,3,3};
static const int TE[NT] = {0,0,1,0,1,2};
static const char* TNAME[NT] = {"(1,0)","(2,0)","(2,1)","(3,0)","(3,1)","(3,2)"};
static int typeIndex(int n,int e){ for(int i=0;i<NT;i++) if(TN[i]==n&&TE[i]==e) return i; return -1; }
static ll cdiv(ll a, ll d){ return (a + d - 1) / d; }
static void die(const char* m){ fprintf(stderr,"FATAL %s\n",m); printf("FATAL %s\n",m); exit(2); }

static int zeroCount(int code){ int ne=code&7,g=(code>>3)&7,z=0; for(int i=0;i<3;i++) if((ne>>i&1)&&!(g>>i&1)) z++; return z; }
static bool validCode(int code,int ty){ int ne=code&7,g=(code>>3)&7; if(__builtin_popcount(ne)!=TN[ty]) return false;
  for(int i=0;i<3;i++) if(!(ne>>i&1)&&!(g>>i&1)) return false; return true; }

static const char* ROWS[8] = {
 "0 1 12 2 123 23 3",  "0 1 12 2 012 23 3",  "0 1 01 2 01 123 3",  "0 1 01 2 01 012 3",
 "1 0 0 12 0 123 23",  "1 0 0 12 0 012 23",  "1 0 0 01 0 01 123",  "1 0 0 01 0 01 012" };
static int ROWNU[8], TAB[8][NT];
static void parseRows(){
  for(int r=0;r<8;r++){ char buf[64]; strcpy(buf,ROWS[r]); char* tok=strtok(buf," "); ROWNU[r]=atoi(tok);
    for(int t=0;t<NT;t++){ tok=strtok(NULL," "); int m=0; for(char* p=tok;*p;p++) m|=1<<(*p-'0'); TAB[r][t]=m; } }
}
static bool P1(int K,const int* ty,int nu,const int* b){
  for(int r=0;r<8;r++){ if(ROWNU[r]!=nu) continue; bool ok=true;
    for(int j=0;j<K;j++) if(!(TAB[r][ty[j]]>>b[j]&1)){ok=false;break;} if(ok) return true; }
  return false;
}
struct Fr{ ll p,q; };
static bool lt(Fr a,Fr b){ return a.p*b.q < b.p*a.q; }
static bool P2(int K,const int* ty,int nu,const int* b){
  for(int X4=1;X4<=3;X4+=2){
    Fr G={0,1},H={1,1},x0={X4,4};
    if(nu==1){ if(lt(G,x0)) G=x0; } else { if(lt(x0,H)) H=x0; }
    for(int j=0;j<K;j++){ int n=TN[ty[j]],e=TE[ty[j]];
      if(b[j]<n){ Fr g={4*e+X4-4*b[j],4*(n-b[j])}; if(lt(G,g)) G=g; }
      if(b[j]>=1){ Fr h={4*e+X4,4*b[j]}; if(lt(h,H)) H=h; } }
    if(lt(G,H)) return true;
  }
  return false;
}
struct Ineq{ ll a,bt,c; bool strict; };
static bool fmFeasible(const std::vector<Ineq>& sys){
  std::vector<Ineq> lo,up,rest;
  for(auto&q:sys){ if(q.bt>0) lo.push_back(q); else if(q.bt<0) up.push_back(q); else rest.push_back(q); }
  for(auto&L:lo) for(auto&U:up){ ll m1=-U.bt,m2=L.bt; rest.push_back({m1*L.a+m2*U.a,0,m1*L.c+m2*U.c,L.strict||U.strict}); }
  std::vector<Ineq> lo2,up2,cons;
  for(auto&q:rest){ if(q.a>0) lo2.push_back(q); else if(q.a<0) up2.push_back(q); else cons.push_back(q); }
  for(auto&L:lo2) for(auto&U:up2){ ll m1=-U.a,m2=L.a; cons.push_back({0,0,m1*L.c+m2*U.c,L.strict||U.strict}); }
  for(auto&q:cons){ if(q.strict){ if(!(q.c>0)) return false; } else { if(!(q.c>=0)) return false; } }
  return true;
}
static bool P3(int K,const int* ty,int nu,const int* b){
  std::vector<Ineq> s;
  s.push_back({1,0,0,false}); s.push_back({-1,0,1,true});
  s.push_back({0,1,0,true});  s.push_back({0,-1,1,false});
  if(nu==1) s.push_back({-1,1,0,true}); else s.push_back({1,-1,0,false});
  for(int j=0;j<K;j++){ int n=TN[ty[j]],e=TE[ty[j]];
    s.push_back({1,-(ll)b[j],(ll)e,false});
    s.push_back({-1,(ll)(n-b[j]),(ll)(b[j]-e),true});
    if(b[j]>=1) s.push_back({0,-1,1,true}); }
  return fmFeasible(s);
}
static bool PRED(int which,int K,const int* ty,int nu,const int* b){
  return which==1?P1(K,ty,nu,b):which==2?P2(K,ty,nu,b):P3(K,ty,nu,b); }

struct GT {
  int D,Nmax; std::vector<u64> R; std::vector<unsigned char> NUv; std::vector<int> seen;
  size_t i3(int N,int X,int T) const { return ((size_t)(N-1)*D+X)*(D+1)+T; }
  size_t i4(int N,int X,int T,int ty) const { return i3(N,X,T)*NT+ty; }
};
static void runGT(GT& g){
  int D=g.D,Nmax=g.Nmax;
  g.R.assign((size_t)Nmax*D*(D+1)*NT,0); g.NUv.assign((size_t)Nmax*D*(D+1),255); g.seen.assign((size_t)(Nmax+1)*NT,0);
  for(int N=1;N<=Nmax;N++) for(int X=0;X<D;X++){
    ll M=(ll)N*D-X;
    for(int T=1;T<=D;T++){ ll nu=cdiv(M+T,D)-N; if(nu!=(T>X?1:0)) die("nu formula"); g.NUv[g.i3(N,X,T)]=(unsigned char)nu; }
    for(ll L1=0;L1<=M;L1++) for(ll L2=0;L1+L2<=M;L2++){
      ll L[3]={L1,L2,M-L1-L2},C[3],F[3],cs=0; int ne=0;
      for(int i=0;i<3;i++){ C[i]=cdiv(L[i],D); cs+=C[i]; F[i]=C[i]*D-L[i]; if(L[i]>0) ne|=1<<i; }
      int n=__builtin_popcount(ne); ll e=cs-N; int ty=typeIndex(n,(int)e);
      if(ty<0) die("unexpected type"); if(N<n-e) die("type below N threshold");
      g.seen[N*NT+ty]=1;
      for(int T=1;T<=D;T++){ int gb=0;
        for(int i=0;i<3;i++){ ll gr=cdiv(L[i]+T,D)-C[i]; if(gr!=(T>F[i]?1:0)) die("bin bit formula"); if(gr) gb|=1<<i; }
        g.R[g.i4(N,X,T,ty)] |= 1ULL<<(ne|(gb<<3)); }
    }
  }
}
typedef std::array<u64,7> Sig;
static std::set<Sig> sigsOf(const GT& g,int N,bool onlyQuarter){
  std::set<Sig> s;
  for(int X=0;X<g.D;X++){ if(onlyQuarter && !(4*X==g.D || 4*X==3*g.D)) continue;
    for(int T=1;T<=g.D;T++){ Sig z; z[0]=g.NUv[g.i3(N,X,T)]; for(int t=0;t<NT;t++) z[1+t]=g.R[g.i4(N,X,T,t)]; s.insert(z); } }
  return s;
}
static size_t P64(int K){ size_t P=1; for(int j=0;j<K;j++) P*=64; return P; }
static void jointReal(const std::set<Sig>& sigs,int K,const int* ty,std::vector<char>& out){
  size_t P=P64(K); out.assign(2*P,0);
  for(auto& s:sigs){ std::vector<int> cs[4]; bool empty=false;
    for(int j=0;j<K;j++){ u64 m=s[1+ty[j]]; if(!m){empty=true;break;} for(int c=0;c<64;c++) if(m>>c&1) cs[j].push_back(c); }
    if(empty) continue; size_t base=(size_t)s[0]*P;
    if(K==1){ for(int a:cs[0]) out[base+a]=1; }
    else if(K==2){ for(int a:cs[0]) for(int b:cs[1]) out[base+a*64+b]=1; }
    else { for(int a:cs[0]) for(int b:cs[1]) for(int c:cs[2]) out[base+((size_t)a*64+b)*64+c]=1; } }
}
static void decode(size_t key,int K,int& nu,int* code){ for(int j=K-1;j>=0;j--){ code[j]=key%64; key/=64; } nu=(int)key; }
static void jointPred(int which,int K,const int* ty,std::vector<char>& out){
  size_t P=P64(K); out.assign(2*P,0);
  for(size_t key=0;key<2*P;key++){ int nu,code[4],b[4]; decode(key,K,nu,code); bool ok=true;
    for(int j=0;j<K;j++){ if(!validCode(code[j],ty[j])){ok=false;break;} b[j]=zeroCount(code[j]); }
    if(ok && PRED(which,K,ty,nu,b)) out[key]=1; }
}
static size_t cKey(int K,int nu,const int* b){ size_t k=nu; for(int j=0;j<K;j++) k=k*4+b[j]; return k; }
#include <map>
static int ipow(int a,int k){ int r=1; while(k--) r*=a; return r; }
static void tupleOf(int idx,int K,int* ty){ for(int j=K-1;j>=0;j--){ ty[j]=idx%NT; idx/=NT; } }
static bool typeExists(int ty,int N){ return N>=TN[ty]-TE[ty]; }

static void predictorAgreement(){
  for(int K=1;K<=4;K++){ long total=0,acc=0,d12=0,d13=0;
    for(int idx=0;idx<ipow(NT,K);idx++){ int ty[4]; tupleOf(idx,K,ty);
      int nb=1; for(int j=0;j<K;j++) nb*=TN[ty[j]]+1;
      for(int nu=0;nu<2;nu++) for(int bi=0;bi<nb;bi++){ int b[4],r=bi; for(int j=0;j<K;j++){ b[j]=r%(TN[ty[j]]+1); r/=TN[ty[j]]+1; }
        bool p1=P1(K,ty,nu,b),p2=P2(K,ty,nu,b),p3=P3(K,ty,nu,b); total++; acc+=p1; d12+=(p1!=p2); d13+=(p1!=p3); } }
    printf("PREDICTORS K=%d patterns=%ld accepted=%ld P1!=P2:%ld P1!=P3:%ld\n",K,total,acc,d12,d13); }
}
static void rowsReport(const GT& g,int N){
  std::map<std::array<int,7>,std::pair<int,int>> rows;
  for(int X=0;X<g.D;X++) for(int T=1;T<=g.D;T++){ std::array<int,7> r; r[0]=g.NUv[g.i3(N,X,T)];
    for(int t=0;t<NT;t++){ u64 m=g.R[g.i4(N,X,T,t)]; int bm=0; for(int c=0;c<64;c++) if(m>>c&1) bm|=1<<zeroCount(c); r[1+t]=bm; }
    rows.emplace(r,std::make_pair(X,T)); }
  int nmax=0,matched=0;
  for(auto& A:rows){ bool maximal=true;
    for(auto& B:rows){ if(A.first==B.first||A.first[0]!=B.first[0]) continue; bool sub=true;
      for(int t=1;t<7;t++) if((A.first[t]&~B.first[t])!=0){sub=false;break;} if(sub){maximal=false;break;} }
    if(!maximal) continue; nmax++; int which=-1;
    for(int r=0;r<8;r++){ bool eq=(ROWNU[r]==A.first[0]); for(int t=0;t<NT&&eq;t++) if(TAB[r][t]!=A.first[1+t]) eq=false; if(eq) which=r; }
    if(which>=0) matched++;
    printf("  ROW nu=%d",A.first[0]); for(int t=0;t<NT;t++){ printf(" %s{",TNAME[t]); for(int b=0;b<4;b++) if(A.first[1+t]>>b&1) printf("%d",b); printf("}"); }
    printf("  witness X/D=%d/%d T/D=%d/%d  = %s\n",A.second.first,g.D,A.second.second,g.D,which>=0?ROWS[which]:"NOT A TABLE-1 ROW"); }
  printf("  D=%d N=%d distinct_rows=%zu maximal=%d maximal_equal_to_a_Table1_row=%d (Table 1 has 8)\n",g.D,N,rows.size(),nmax,matched);
}
static void compareGT(const GT& g,int N){
  int miss=0; for(int t=0;t<NT;t++) if((g.seen[N*NT+t]!=0)!=typeExists(t,N)) miss++;
  printf("D=%d N=%d types_seen_vs_rule_mismatch=%d\n",g.D,N,miss);
  std::set<Sig> S=sigsOf(g,N,false), SQ=sigsOf(g,N,true);
  for(int K=1;K<=3;K++){ long nt=0,np=0,nr=0,pnr=0,rnp=0,qdiff=0,cp=0,cr=0,cpnr=0,crnp=0;
    for(int idx=0;idx<ipow(NT,K);idx++){ int ty[4]; tupleOf(idx,K,ty); bool ex=true; for(int j=0;j<K;j++) if(!typeExists(ty[j],N)) ex=false;
      if(!ex) continue; nt++;
      std::vector<char> R,RQ,Pd; jointReal(S,K,ty,R); jointReal(SQ,K,ty,RQ); jointPred(1,K,ty,Pd);
      std::set<size_t> cR,cP;
      for(size_t k=0;k<R.size();k++){ np+=Pd[k]; nr+=R[k]; pnr+=(Pd[k]&&!R[k]); rnp+=(R[k]&&!Pd[k]); qdiff+=(R[k]!=RQ[k]);
        if(R[k]||Pd[k]){ int nu,code[4],b[4]; decode(k,K,nu,code); for(int j=0;j<K;j++) b[j]=zeroCount(code[j]);
          if(R[k]) cR.insert(cKey(K,nu,b)); if(Pd[k]) cP.insert(cKey(K,nu,b)); } }
      cp+=cP.size(); cr+=cR.size();
      for(auto k:cP) if(!cR.count(k)) cpnr++; for(auto k:cR) if(!cP.count(k)) crnp++; }
    printf("D=%d N=%d K=%d tuples=%ld | labeled: pred=%ld real=%ld pred_not_real=%ld real_not_pred=%ld | counts: pred=%ld real=%ld pred_not_real=%ld real_not_pred=%ld | x-in-{1/4,3/4}-only differs=%ld\n",
      g.D,N,K,nt,np,nr,pnr,rnp,cp,cr,cpnr,crnp,(g.D%4?-1L:qdiff)); }
}

static void directCheck(int D,int Nmax,int K){
  GT g; g.D=D; g.Nmax=Nmax; runGT(g);
  for(int N=1;N<=Nmax;N++){
    size_t P=P64(K),TT=ipow(NT,K); std::vector<bool> lit(TT*2*P,false); long tuplesSeen=0;
    for(int X=0;X<D;X++){ ll M=(ll)N*D-X; std::vector<std::array<ll,3>> vs;
      for(ll a=0;a<=M;a++) for(ll b=0;a+b<=M;b++) vs.push_back({a,b,M-a-b});
      for(int T=1;T<=D;T++){ int nu=(int)(cdiv(M+T,D)-N); std::vector<int> ty(vs.size()),cd(vs.size());
        for(size_t i=0;i<vs.size();i++){ int ne=0,gb=0; ll cs=0;
          for(int q=0;q<3;q++){ ll L=vs[i][q],C=cdiv(L,D); cs+=C; if(L>0) ne|=1<<q; if(cdiv(L+T,D)-C) gb|=1<<q; }
          ty[i]=typeIndex(__builtin_popcount(ne),(int)(cs-N)); cd[i]=ne|(gb<<3); }
        size_t n=vs.size();
        if(K==2){ for(size_t i=0;i<n;i++) for(size_t j=0;j<n;j++){ tuplesSeen++;
            lit[((size_t)(ty[i]*NT+ty[j])*2+nu)*P+cd[i]*64+cd[j]]=true; } }
        else { for(size_t i=0;i<n;i++) for(size_t j=0;j<n;j++) for(size_t k=0;k<n;k++){ tuplesSeen++;
            lit[((size_t)((ty[i]*NT+ty[j])*NT+ty[k])*2+nu)*P+((size_t)cd[i]*64+cd[j])*64+cd[k]]=true; } } } }
    std::set<Sig> S=sigsOf(g,N,false); long diff=0,real=0;
    for(int idx=0;idx<(int)TT;idx++){ int t4[4]; tupleOf(idx,K,t4); std::vector<char> R; jointReal(S,K,t4,R);
      for(size_t k=0;k<2*P;k++){ bool l=lit[(size_t)idx*2*P+k]; real+=l; if(l!=(R[k]!=0)) diff++; } }
    printf("DIRECT D=%d N=%d K=%d load_tuples=%ld literal_patterns=%ld factorized_differs=%ld\n",D,N,K,tuplesSeen,real,diff); }
}
#ifndef ENUM_NO_MAIN
int main(int argc,char** argv){
  parseRows(); setvbuf(stdout,NULL,_IONBF,0);
  if(argc<2){ fprintf(stderr,"usage\n"); return 1; }
  if(!strcmp(argv[1],"direct")){ directCheck(12,3,2); directCheck(24,3,2); directCheck(6,3,3); directCheck(12,1,3); return 0; }
  int Nmax=atoi(argv[1]); predictorAgreement();
  for(int a=2;a<argc;a++){ GT g; g.D=atoi(argv[a]); g.Nmax=Nmax; runGT(g);
    for(int N=1;N<=Nmax;N++) compareGT(g,N);
    rowsReport(g,Nmax); }
  printf("DONE\n"); return 0;
}
#endif
