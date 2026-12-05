// spec3cmp.cpp: compares the tables of allowed moves with the moves that enum.cpp derives from real loads.
// g++ -O2 -std=c++17 -o spec3cmp spec3cmp.cpp && ./spec3cmp   (needs enum.cpp in this folder)
#define ENUM_NO_MAIN
#include "enum.cpp"

struct Iv{ int lo,hi; bool none; };
static Iv specAllowed(int n,int e,int b,int nu){
  int eps=e-nu;
  if(eps==-1) return b==0?Iv{1,4,false}:Iv{0,0,true};
  if(eps==n-1) return b==n?Iv{1,4,false}:Iv{0,0,true};
  static const int T20[3][2]={{3,4},{1,4},{1,2}};
  static const int T30[4][2]={{2,4},{1,4},{1,2},{1,1}};
  static const int T31[4][2]={{4,4},{3,4},{1,4},{1,3}};
  if(n==2&&eps==0) return Iv{T20[b][0],T20[b][1],false};
  if(n==3&&eps==0) return Iv{T30[b][0],T30[b][1],false};
  if(n==3&&eps==1) return Iv{T31[b][0],T31[b][1],false};
  die("specAllowed unreachable"); return Iv{0,0,true};
}
static bool specJoint(int N,int K,const int* n,const int* e,const int* rankBits,int nu){
  if(N==0){ if(nu!=1) return false; for(int j=0;j<K;j++) if(rankBits[j]!=7) return false; return true; }
  int lo=1,hi=4;
  for(int j=0;j<K;j++){ int emp=3-n[j];
    for(int i=0;i<emp;i++) if(!(rankBits[j]>>i&1)) return false;
    int b=0; for(int i=emp;i<3;i++) if(!(rankBits[j]>>i&1)) b++;
    Iv I=specAllowed(n[j],e[j],b,nu); if(I.none) return false;
    lo=std::max(lo,I.lo); hi=std::min(hi,I.hi); }
  return lo<=hi;
}
static bool specFM(int K,const int* n,const int* e,const int* b,int nu){
  std::vector<std::pair<int,int>> LOW={{0,0}},UP={{0,-1}};
  if(nu==1) UP.push_back({1,0}); else LOW.push_back({1,0});
  for(int j=0;j<K;j++){ if(b[j]<=e[j]) UP.push_back({n[j]-b[j],e[j]-b[j]}); else LOW.push_back({b[j],e[j]}); }
  Fr lo={0,1},hi={1,1};
  for(auto&L:LOW) for(auto&U:UP){ int a=L.first-U.first,rhs=L.second-U.second;
    if(a==0&&rhs<=0) return false;
    if(a>0){ Fr v={rhs,a}; if(lt(v,hi)) hi=v; }
    if(a<0){ Fr v={-rhs,-a}; if(lt(lo,v)) lo=v; } }
  return lt(lo,hi);
}
static int rankBitsFromB(int n,int b){ int emp=3-n,r=7; for(int i=emp;i<emp+b;i++) r&=~(1<<i); return r; }

static const char* CELLNAME[8]={"A","B","C1","C2","D1","D2","D3","D4"};
static const int LINE_M[6]={1,2,2,3,3,3}, LINE_D[6]={0,0,1,0,1,2};
static const char* SIGNS[8]={"++++++","+++-++","+-+-++","+-+--+","--+-++","--+--+","-----+","------"};
static const ll SAMPLE[8][4]={{1,8,1,2},{1,5,1,2},{1,3,1,2},{3,4,7,8},{1,4,1,8},{1,2,1,4},{3,4,3,8},{9,10,1,2}};
static const char* T36[20]={
 "D1 D2 D3 D4","A B C1 C2","C1 C2 D1 D2 D3 D4","A B C1 C2","A B","D3 D4","D1 D2 D3 D4","A B C1 C2 D1 D2",
 "B C1 C2 D1 D2 D3 D4","A B C1 C2","A B","A","C2 D2 D3 D4","C1 C2 D1 D2 D3 D4","A B C1 C2 D1 D2","A B C1 D1",
 "D4","D3 D4","D1 D2 D3 D4","A B C1 C2 D1 D2 D3"};
static int cellMask(const char* s){ int m=0; char buf[64]; strcpy(buf,s); for(char* p=strtok(buf," ");p;p=strtok(NULL," ")) for(int c=0;c<8;c++) if(!strcmp(p,CELLNAME[c])) m|=1<<c; return m; }
static int cellOf(ll tp,ll tq,ll xp,ll xq){
  auto s=[&](int m,int d){ ll v=xp*tq-(m*tp-d*tq)*xq; return v>0?1:(v<0?-1:0); };
  int t1=s(1,0),t2=s(2,0),t21=s(2,1),t3=s(3,0),t31=s(3,1),t32=s(3,2);
  int c=-1,cnt=0;
  if(t3>0){c=0;cnt++;}
  if(t2>0&&t3<0){c=1;cnt++;}
  if(t1>0&&t2<0&&t31>0){c=2;cnt++;}
  if(t1>0&&t31<0){c=3;cnt++;}
  if(t31>0&&t1<0){c=4;cnt++;}
  if(t21>0&&t1<0&&t31<0){c=5;cnt++;}
  if(t32>0&&t21<0){c=6;cnt++;}
  if(t32<0){c=7;cnt++;}
  return cnt==1?c:-1-cnt;
}
static bool lemmaA(int n,int e,int b,ll xp,ll xq,ll tp,ll tq){
  ll S=e*xq*tq+xp*tq;
  bool a1= b*tp*xq <= S;
  bool a2= S < (n-b)*tp*xq + b*xq*tq;
  bool a3= (b==0) || (tp<tq);
  return a1&&a2&&a3;
}

typedef __int128 i128;
static ll gcdll(ll a,ll b){ if(a<0)a=-a; if(b<0)b=-b; while(b){ ll t=a%b; a=b; b=t; } return a; }
struct Q{ ll p,q; };
static Q mk(i128 p,i128 q){ if(q<0){p=-p;q=-q;} ll g=gcdll((ll)p,(ll)q); if(g==0) g=1; return Q{(ll)(p/g),(ll)(q/g)}; }
static Q add(Q a,Q b){ return mk((i128)a.p*b.q+(i128)b.p*a.q,(i128)a.q*b.q); }
static Q sub(Q a,Q b){ return mk((i128)a.p*b.q-(i128)b.p*a.q,(i128)a.q*b.q); }
static Q mul(Q a,Q b){ return mk((i128)a.p*b.p,(i128)a.q*b.q); }
static Q dvd(Q a,Q b){ return mk((i128)a.p*b.q,(i128)a.q*b.p); }
static bool qlt(Q a,Q b){ return (i128)a.p*b.q<(i128)b.p*a.q; }
static bool qeq(Q a,Q b){ return a.p==b.p&&a.q==b.q; }
static ll qceil(Q a){ ll f=a.p/a.q; if(a.p%a.q!=0 && a.p>0) f++; if(a.p<0 && a.p%a.q!=0) {} return f; }
static void qprint(Q a){ printf("%lld/%lld",a.p,a.q); }

static bool witness(int N,int K,const int* ty,int nu,const int* b,Q& Vout,Q& tout,Q loads[][3],bool print){
  for(int X4=1;X4<=3;X4+=2){
    Q x0={X4,4}, G={0,1}, H={1,1}; bool anyb=false;
    if(nu==1){ if(qlt(G,x0)) G=x0; } else { if(qlt(x0,H)) H=x0; }
    for(int j=0;j<K;j++){ int n=TN[ty[j]],e=TE[ty[j]]; if(b[j]>=1) anyb=true;
      if(b[j]<n){ Q g=mk(4*e+X4-4*b[j],4*(n-b[j])); if(qlt(G,g)) G=g; }
      if(b[j]>=1){ Q h=mk(4*e+X4,4*b[j]); if(qlt(h,H)) H=h; } }
    if(!qlt(G,H)) continue;
    Q t = qlt(H,Q{1,1}) ? H : (anyb ? dvd(add(G,Q{1,1}),Q{2,1}) : Q{1,1});
    Q V=sub(Q{N,1},x0); bool ok=true;
    for(int j=0;j<K;j++){ int n=TN[ty[j]],e=TE[ty[j]],a=n-b[j];
      if(N<n-e) return false;
      Q S=add(Q{e,1},x0), one={1,1};
      Q W=add(mul(Q{a,1},t),mul(Q{b[j],1},sub(one,t)));
      Q r=dvd(sub(S,mul(Q{b[j],1},t)),W);
      for(int i=0;i<3;i++){ if(i>=n){ loads[j][i]=Q{0,1}; continue; }
        ll m=(i==0)?(N+e-n+1):1;
        Q f=(i<b[j])?add(t,mul(r,sub(one,t))):mul(r,t);
        loads[j][i]=sub(Q{m,1},f); }
      Q sum={0,1}; int ne=0,zeros=0; ll cs=0;
      for(int i=0;i<3;i++){ Q L=loads[j][i]; sum=add(sum,L); if(qlt(L,Q{0,1})) ok=false;
        ll c=qceil(L); cs+=c; if(L.p>0) ne++;
        ll grow=qceil(add(L,t))-c; if(grow!=0&&grow!=1) ok=false;
        if(L.p>0 && grow==0) zeros++; if(L.p==0 && grow!=1) ok=false; }
      if(!qeq(sum,V) || ne!=n || cs-N!=e || zeros!=b[j]) ok=false; }
    ll nuv=qceil(add(V,t))-qceil(V); if(qceil(V)!=N || nuv!=nu) ok=false;
    if(!ok) die("witness verification failed");
    Vout=V; tout=t;
    if(print){ printf("    witness: N=%d V=",N); qprint(V); printf(" t="); qprint(t); printf(" (job size c+t, any c>=0)");
      for(int j=0;j<K;j++){ printf("  copy%d%s loads=(",j+1,TNAME[ty[j]]); for(int i=0;i<3;i++){ qprint(loads[j][i]); printf(i<2?", ":")"); } }
      printf("\n"); }
    return true;
  }
  return false;
}

static const int TRIPLE_N[20]={1,1,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3};
static const int TRIPLE_E[20]={0,0,0,0,0,1,1,1,0,0,0,0,1,1,1,1,2,2,2,2};
static const int TRIPLE_B[20]={0,1,0,1,2,0,1,2,0,1,2,3,0,1,2,3,0,1,2,3};
static void tables(){
  int bad1=0,bad2=0,bad3=0,bad4=0,bad5=0; long pts=0;
  for(int c=0;c<8;c++){ ll tp=SAMPLE[c][0],tq=SAMPLE[c][1],xp=SAMPLE[c][2],xq=SAMPLE[c][3];
    bool sq= tp>0&&tp<tq&&xp>0&&xp<xq; int cc=cellOf(tp,tq,xp,xq);
    for(int l=0;l<6;l++){ ll v=xp*tq-(LINE_M[l]*tp-LINE_D[l]*tq)*xq; char s=v>0?'+':(v<0?'-':'0'); if(s!=SIGNS[c][l]) bad1++; }
    if(!sq||cc!=c) bad1++;
    for(int k=0;k<20;k++){ bool inT=(cellMask(T36[k])>>c)&1; if(inT!=lemmaA(TRIPLE_N[k],TRIPLE_E[k],TRIPLE_B[k],xp,xq,tp,tq)) bad2++; }
    int nu=(tp*xq>xp*tq)?1:0; if(nu!=ROWNU[c]) bad4++;
    for(int ty=0;ty<NT;ty++){ int m=0; for(int b=0;b<=TN[ty];b++) if(lemmaA(TN[ty],TE[ty],b,xp,xq,tp,tq)) m|=1<<b; if(m!=TAB[c][ty]) bad4++; } }
  for(int k=0;k<20;k++) for(int nu=0;nu<2;nu++){ int cm=cellMask(T36[k]); int pos=0;
    for(int i=0;i<4;i++) if(cm>>(4*nu+i)&1) pos|=1<<i;
    Iv I=specAllowed(TRIPLE_N[k],TRIPLE_E[k],TRIPLE_B[k],nu); int ip=0; if(!I.none) for(int i=I.lo;i<=I.hi;i++) ip|=1<<(i-1);
    if(ip!=pos) bad3++; }
  for(int T=1;T<=120;T++) for(int X=0;X<120;X++) for(int k=0;k<20;k++){ int n=TRIPLE_N[k],e=TRIPLE_E[k],b=TRIPLE_B[k]; pts++;
    bool sp = (b<=e) ? (X < (n-b)*T-(e-b)*120) : (X >= b*T-e*120); if(b>=1 && T>=120) sp=false;
    if(sp!=lemmaA(n,e,b,X,120,T,120)) bad5++; }
  printf("TABLES  T3.5 sample points/signs bad=%d | T3.6 cells vs my Lemma A at sample points bad=%d | T3.2/3.7 TAB vs T3.6 intervals bad=%d | cells A..D4 = my rows C1..C8 bad=%d | 3.1(iv) one-inequality form vs Lemma A on %ld grid cases bad=%d\n",bad1,bad2,bad3,bad4,pts,bad5);
}
static void countLevel(){
  for(int K=1;K<=4;K++){ long tot=0,mine=0,spec=0,snd=0,loose=0,fmd=0;
    for(int idx=0;idx<ipow(NT,K);idx++){ int ty[4],n[4],e[4]; tupleOf(idx,K,ty); for(int j=0;j<K;j++){ n[j]=TN[ty[j]]; e[j]=TE[ty[j]]; }
      int nb=1; for(int j=0;j<K;j++) nb*=n[j]+1;
      for(int nu=0;nu<2;nu++) for(int bi=0;bi<nb;bi++){ int b[4],rb[4],r=bi; for(int j=0;j<K;j++){ b[j]=r%(n[j]+1); r/=n[j]+1; rb[j]=rankBitsFromB(n[j],b[j]); }
        bool m=P1(K,ty,nu,b), s=specJoint(3,K,n,e,rb,nu), f=specFM(K,n,e,b,nu); tot++; mine+=m; spec+=s;
        if(m&&!s){ snd++; if(snd<=20){ printf("  SOUNDNESS-BUG K=%d nu=%d",K,nu); for(int j=0;j<K;j++) printf(" %s b=%d",TNAME[ty[j]],b[j]); printf("\n");
            Q V,t,L[4][3]; witness(3,K,ty,nu,b,V,t,L,true); } }
        if(s&&!m) loose++; if(f!=s) fmd++; } }
    printf("COUNT K=%d patterns=%ld mine=%ld spec3=%ld mine_not_spec3(SOUNDNESS)=%ld spec3_not_mine(LOOSENESS)=%ld spec3_table!=spec3_fm=%ld\n",K,tot,mine,spec,snd,loose,fmd); }
}
static void rankLevel(){
  for(int K=1;K<=3;K++){ long tot=0,mine=0,spec=0,snd=0,loose=0;
    for(int idx=0;idx<ipow(NT,K);idx++){ int ty[4],n[4],e[4]; tupleOf(idx,K,ty); for(int j=0;j<K;j++){ n[j]=TN[ty[j]]; e[j]=TE[ty[j]]; }
      for(int nu=0;nu<2;nu++) for(int v=0;v<ipow(8,K);v++){ int rb[4],b[4],r=v; bool emptyOk=true;
        for(int j=0;j<K;j++){ rb[j]=r%8; r/=8; int emp=3-n[j]; b[j]=0;
          for(int i=0;i<3;i++){ bool bit=rb[j]>>i&1; if(i<emp&&!bit) emptyOk=false; if(i>=emp&&!bit) b[j]++; } }
        bool m=emptyOk&&P1(K,ty,nu,b), s=specJoint(3,K,n,e,rb,nu); tot++; mine+=m; spec+=s; snd+=(m&&!s); loose+=(s&&!m); } }
    printf("RANK  K=%d bit-vector patterns=%ld mine=%ld spec3=%ld mine_not_spec3(SOUNDNESS)=%ld spec3_not_mine(LOOSENESS)=%ld\n",K,tot,mine,spec,snd,loose); }
}
static void stateLevel(int Nmax){
  for(int N=0;N<=Nmax;N++){ std::vector<std::array<int,3>> trip;
    for(int u=0;u<=N+2;u++) for(int v=u;v<=N+2;v++) for(int w=v;w<=N+2;w++){ int n=(u>0)+(v>0)+(w>0),e=u+v+w-N;
      if(N==0){ if(u==0&&v==0&&w==0) trip.push_back({u,v,w}); continue; }
      if(n>=1 && e>=0 && e<=n-1) trip.push_back({u,v,w}); }
    for(int K=1;K<=3;K++){ long st=0,tot=0,mine=0,spec=0,snd=0,loose=0; int T=(int)trip.size();
      for(int idx=0;idx<ipow(T,K);idx++){ int n[4],e[4],ty[4],r=idx; st++;
        for(int j=0;j<K;j++){ auto q=trip[r%T]; r/=T; n[j]=(q[0]>0)+(q[1]>0)+(q[2]>0); e[j]=q[0]+q[1]+q[2]-N; ty[j]=typeIndex(n[j],e[j]); }
        for(int nu=0;nu<2;nu++) for(int v=0;v<ipow(8,K);v++){ int rb[4],b[4],rr=v; bool emptyOk=true,all1=true;
          for(int j=0;j<K;j++){ rb[j]=rr%8; rr/=8; if(rb[j]!=7) all1=false; int emp=3-n[j]; b[j]=0;
            for(int i=0;i<3;i++){ bool bit=rb[j]>>i&1; if(i<emp&&!bit) emptyOk=false; if(i>=emp&&!bit) b[j]++; } }
          bool m = (N==0) ? (nu==1&&all1) : (emptyOk&&P1(K,ty,nu,b));
          bool s = specJoint(N,K,n,e,rb,nu); tot++; mine+=m; spec+=s; snd+=(m&&!s); loose+=(s&&!m); } }
      printf("STATE N=%d K=%d rounded-load tuples=%ld patterns=%ld mine=%ld spec3=%ld mine_not_spec3(SOUNDNESS)=%ld spec3_not_mine(LOOSENESS)=%ld\n",N,K,st,tot,mine,spec,snd,loose); } }
}
static void subsets(){
  int rowMask[8]={0}; for(int r=0;r<8;r++) for(int k=0;k<20;k++) if(TAB[r][typeIndex(TRIPLE_N[k],TRIPLE_E[k])]>>TRIPLE_B[k]&1) rowMask[r]|=1<<k;
  for(int nu=0;nu<2;nu++){ long cm=0,cs=0,cf=0,d1=0,d2=0; Iv I[20]; for(int k=0;k<20;k++) I[k]=specAllowed(TRIPLE_N[k],TRIPLE_E[k],TRIPLE_B[k],nu);
    for(int mask=0;mask<(1<<20);mask++){ bool m=false; for(int r=0;r<8;r++) if(ROWNU[r]==nu && (mask&~rowMask[r])==0) m=true;
      bool s=true; int nn[20],ee[20],bb[20],K=0;
      for(int k=0;k<20&&s;k++) if(mask>>k&1){ if(I[k].none) s=false; nn[K]=TRIPLE_N[k]; ee[K]=TRIPLE_E[k]; bb[K]=TRIPLE_B[k]; K++; }
      for(int k=0;k<20&&s;k++) if(mask>>k&1) for(int l=k+1;l<20&&s;l++) if(mask>>l&1) if(std::max(I[k].lo,I[l].lo)>std::min(I[k].hi,I[l].hi)) s=false;
      bool f=true; if(K>0) f=specFM(K,nn,ee,bb,nu);
      cm+=m; cs+=s; cf+=f; d1+=(m!=s); d2+=(s!=f); }
    printf("SUBSETS nu=%d of the 20 (n,e,b) types: allowed mine=%ld spec3_pairwise=%ld spec3_fm=%ld mine!=spec3=%ld spec3_pairwise!=fm=%ld (SPEC3 3.8 states 2816)\n",nu,cm,cs,cf,d1,d2); }
}
static void witnessesAll(){
  long ok=0,tot=0;
  for(int K=1;K<=3;K++) for(int idx=0;idx<ipow(NT,K);idx++){ int ty[4]; tupleOf(idx,K,ty); int nb=1; for(int j=0;j<K;j++) nb*=TN[ty[j]]+1;
    for(int nu=0;nu<2;nu++) for(int bi=0;bi<nb;bi++){ int b[4],r=bi; for(int j=0;j<K;j++){ b[j]=r%(TN[ty[j]]+1); r/=TN[ty[j]]+1; }
      if(!P1(K,ty,nu,b)) continue; tot++; Q V,t,L[4][3]; if(witness(3,K,ty,nu,b,V,t,L,false)) ok++; } }
  printf("WITNESS every count pattern accepted by me (K<=3, N=3): %ld, explicit exact witness built and verified: %ld\n",tot,ok);
  { int ty[2]={4,0},b[2]={0,1}; Q V,t,L[4][3]; printf("  example (row C4: nu=0, (3,1) all bits 1, (1,0) bit 0):\n"); witness(2,2,ty,0,b,V,t,L,true); }
}
static void groundTruth(int D,int Nmax){
  GT g; g.D=D; g.Nmax=Nmax; runGT(g);
  for(int N=1;N<=Nmax;N++){ std::set<Sig> S=sigsOf(g,N,false);
    for(int K=1;K<=3;K++){ long nt=0,np=0,nr=0,snd=0,loose=0;
      for(int idx=0;idx<ipow(NT,K);idx++){ int ty[4],n[4],e[4]; tupleOf(idx,K,ty); bool ex=true;
        for(int j=0;j<K;j++){ n[j]=TN[ty[j]]; e[j]=TE[ty[j]]; if(!typeExists(ty[j],N)) ex=false; } if(!ex) continue; nt++;
        std::vector<char> R; jointReal(S,K,ty,R); size_t P=P64(K);
        for(size_t key=0;key<2*P;key++){ int nu,code[4],rb[4]; decode(key,K,nu,code); bool cons=true;
          for(int j=0;j<K;j++){ int ne=code[j]&7,gb=(code[j]>>3)&7; if(__builtin_popcount(ne)!=n[j]){cons=false;break;}
            int pos=0,bits=0; for(int i=0;i<3;i++) if(!(ne>>i&1)){ if(gb>>i&1) bits|=1<<pos; pos++; }
            for(int i=0;i<3;i++) if(ne>>i&1){ if(gb>>i&1) bits|=1<<pos; pos++; } rb[j]=bits; }
          if(!cons){ if(R[key]) die("realized pattern with wrong type"); continue; }
          bool s=specJoint(N,K,n,e,rb,nu); np+=s; nr+=R[key]; snd+=(R[key]&&!s); loose+=(s&&!R[key]); } }
      printf("GRID-vs-SPEC3 D=%d N=%d K=%d tuples=%ld spec3_allows=%ld grid_realizes=%ld realized_but_spec3_forbids(SOUNDNESS)=%ld spec3_allows_not_realized=%ld\n",D,N,K,nt,np,nr,snd,loose); } }
}
int main(){
  parseRows(); setvbuf(stdout,NULL,_IONBF,0);
  tables(); countLevel(); rankLevel(); stateLevel(6); subsets(); witnessesAll();
  groundTruth(24,4); groundTruth(60,4);
  printf("DONE\n"); return 0;
}
