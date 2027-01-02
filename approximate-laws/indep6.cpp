// Independent lower-bound check for S_6 (no code or data shared with search.cpp or gen.py; no symmetry reduction).
// w(f(g),f(h)) = f(w(g,h)) for every automorphism f, so w fails on all or none of each Aut(S_6)-orbit of pairs.
// |Aut(S_6)| = 1440. The outer automorphism is built here from the action of S_6 on its six synthematic totals.
// An approximate law fails on at most floor(518400/100) = 5184 < 4*1440 pairs, so on at most THREE orbits of size 1440.
// Take four disjoint sets of K such orbits: w vanishes on all of at least one set. If |w|<=2m+1, two distinct reduced
// words of lengths <=m and <=m+1 agree there. Each set: fingerprint every reduced word; no coincidence => excluded.
// usage: indep6 m K passes pairseed hashseed set
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
using namespace std;typedef uint64_t u64;typedef array<char,6> Pm;
vector<Pm> el;map<Pm,int> id;Pm mul(Pm a,Pm b){Pm c;for(int i=0;i<6;i++)c[i]=b[a[i]];return c;}
int inv(int a){Pm c;for(int i=0;i<6;i++)c[el[a][i]]=i;return id[c];}
int K;struct Ctx{vector<uint16_t>N;vector<u64>T;}C; // tables [letter][k][state]
template<class F>void rec(int len,int d,int last,uint16_t st[][64],F&f){const uint16_t*s=st[d];
 for(int l=0;l<4;l++){if(l==3-last)continue;
  if(d==len-1){const u64*t=&C.T[l*(size_t)K*720];u64 h=0;for(int k=0;k<K;k++)h+=t[k*720+s[k]];f(h);}
  else{const uint16_t*t=&C.N[l*(size_t)K*720];for(int k=0;k<K;k++)st[d+1][k]=t[k*720+s[k]];rec(len,d+1,l,st,f);}}}
template<class F>void all(int len,F mk){ // split by first 3 letters over 2 threads
 vector<array<int,3>>P;for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)if(b!=3-a&&c!=3-b)P.push_back({a,b,c});
 atomic<int>nx{0};vector<thread>th;for(int t=0;t<2;t++)th.emplace_back([&,t]{auto f=mk(t);uint16_t st[40][64];int i;while((i=nx++)<(int)P.size()){for(int k=0;k<K;k++)st[0][k]=id.at(Pm{0,1,2,3,4,5});for(int d=0;d<3;d++)for(int k=0;k<K;k++)st[d+1][k]=C.N[(P[i][d]*(size_t)K+k)*720+st[d][k]];rec(len,3,P[i][2],st,f);}});for(auto&x:th)x.join();}
int main(int c,char**v){int m=atoi(v[1]);K=atoi(v[2]);int pass=atoi(v[3]);mt19937_64 r(atoi(v[4]));
 for(int v=0;v<46656;v++){Pm p;int t=v,seen=0;for(int i=0;i<6;i++){p[i]=t%6;t/=6;seen|=1<<p[i];}if(seen==63){id[p]=el.size();el.push_back(p);}}
 // synthemes = partitions of 6 points into 3 pairs; totals = 5 synthemes covering all 15 pairs
 typedef set<set<int>> Syn;vector<Syn>syn;for(auto&p:el){Syn q{{p[0],p[1]},{p[2],p[3]},{p[4],p[5]}};if(find(syn.begin(),syn.end(),q)==syn.end())syn.push_back(q);}
 auto disj=[&](const Syn&a,const Syn&b){for(auto&x:a)if(b.count(x))return false;return true;};
 vector<set<Syn>>tot;int ns=syn.size();
 for(int a=0;a<ns;a++)for(int b=a+1;b<ns;b++)if(disj(syn[a],syn[b]))for(int c=b+1;c<ns;c++)if(disj(syn[a],syn[c])&&disj(syn[b],syn[c]))for(int d=c+1;d<ns;d++)if(disj(syn[a],syn[d])&&disj(syn[b],syn[d])&&disj(syn[c],syn[d]))for(int e=d+1;e<ns;e++)if(disj(syn[a],syn[e])&&disj(syn[b],syn[e])&&disj(syn[c],syn[e])&&disj(syn[d],syn[e]))tot.push_back({syn[a],syn[b],syn[c],syn[d],syn[e]});
 vector<int>phi(720);for(int g=0;g<720;g++){Pm q;for(int t=0;t<(int)tot.size();t++){set<Syn>im;for(auto&y:tot[t]){Syn z;for(auto&pr:y){set<int>w;for(int x:pr)w.insert(el[g][x]);z.insert(w);}im.insert(z);}q[t]=find(tot.begin(),tot.end(),im)-tot.begin();}phi[g]=id.at(q);}
 {bool hom=true;for(int a=0;a<720;a++)for(int b=0;b<720;b++)hom&=phi[id[mul(el[a],el[b])]]==id[mul(el[phi[a]],el[phi[b]])];set<int>im(phi.begin(),phi.end());
  int tr=id[Pm{1,0,2,3,4,5}],mv=0;for(int i=0;i<6;i++)mv+=el[phi[tr]][i]!=i;
  printf("elements %zu synthemes %d totals %zu; phi homomorphism %d bijective %d; image of a transposition moves %d points\n",el.size(),ns,tot.size(),(int)hom,(int)(im.size()==720),mv);if(!hom||im.size()!=720||mv!=6)return 1;}
 set<pair<int,int>>used;vector<pair<int,int>>S;
 while((int)S.size()<4*K){int a=r()%720,b=r()%720;if(used.count({a,b}))continue;set<pair<int,int>>orb;for(int g=0;g<720;g++){Pm gi=el[inv(g)];int c1=id[mul(mul(gi,el[a]),el[g])],c2=id[mul(mul(gi,el[b]),el[g])];orb.insert({c1,c2});orb.insert({phi[c1],phi[c2]});}
  if(orb.size()!=1440)continue;used.insert(orb.begin(),orb.end());S.push_back({a,b});}
 int only=-1;if(c>6){r.seed(atoi(v[5]));only=atoi(v[6]);}
 for(int set=0;set<4;set++){if(only>=0&&set!=only)continue;
  printf("set %d pairs:",set);for(int k=0;k<K;k++)printf(" %d,%d",S[set*K+k].first,S[set*K+k].second);puts("");C.N.assign(4*K*720,0);C.T.assign(4*K*720,0);vector<u64>z(K*720);for(auto&x:z)x=r();
  for(int k=0;k<K;k++){auto[a,b]=S[set*K+k];int L[4]={a,b,inv(b),inv(a)};for(int l=0;l<4;l++)for(int s=0;s<720;s++){int t=id[mul(el[s],el[L[l]])];C.N[(l*K+k)*720+s]=t;C.T[(l*K+k)*720+s]=z[k*720+t];}}
  u64 tot=0,dA=0,dB=0,nB=0;
  for(int q=0;q<pass;q++){auto in=[&](u64 h){return (int)(((unsigned __int128)h*pass)>>64)==q;};
   vector<u64>A[2];size_t na=1,w=4;for(int i=1;i<=m;i++,w*=3)na+=w;A[0].reserve(na/pass*1.03+1000);A[0].resize(0);
   // one shared vector with atomic index
   vector<u64>&V=A[0];V.resize(na/pass*1.03+1000);atomic<size_t>n{0};
   {u64 h=0;for(int k=0;k<K;k++)h+=z[k*720+id[Pm{0,1,2,3,4,5}]];if(in(h))V[n++]=h;}
   // lengths 1..3 single thread, >=4 threaded
   for(int len=1;len<=min(3,m);len++){auto f=[&](u64 h){if(in(h))V[n++]=h;};uint16_t st[40][64];for(int k=0;k<K;k++)st[0][k]=id[Pm{0,1,2,3,4,5}];rec(len,0,-9,st,f);}
   struct W{vector<u64>*V;atomic<size_t>*n;int q,pass;vector<u64>b;void fl(){size_t i=n->fetch_add(b.size());if(i+b.size()>V->size()){puts("overflow");exit(1);}copy(b.begin(),b.end(),V->begin()+i);b.clear();}
     void operator()(u64 h){if((int)(((unsigned __int128)h*pass)>>64)==q){b.push_back(h);if(b.size()>=4096)fl();}}~W(){if(b.size())fl();}};
   for(int len=4;len<=m;len++)all(len,[&](int){return W{&V,&n,q,pass,{}};});
   V.resize(n);tot+=n;{size_t h=V.size()/2;nth_element(V.begin(),V.begin()+h,V.end());thread a([&]{sort(V.begin(),V.begin()+h);});sort(V.begin()+h,V.end());a.join();}
   for(size_t i=1;i<V.size();i++)dA+=V[i]==V[i-1];
   // index
   u64 lo=(u64)((((unsigned __int128)q)<<64)/pass),span=(u64)((((unsigned __int128)1)<<64)/pass - (pass==1));int sh=0;while((span>>sh)>>27)sh++;vector<uint32_t>ix((span>>sh)+3);{size_t j=0;for(size_t b=0;b<ix.size();b++){while(j<V.size()&&((V[j]-lo)>>sh)<b)j++;ix[b]=j;}}
   atomic<u64>hit{0},cnt{0};
   struct Q{vector<u64>*V;vector<uint32_t>*ix;u64 lo;int sh,q,pass;atomic<u64>*hit,*cnt;u64 c=0,h0=0;void operator()(u64 h){if((int)(((unsigned __int128)h*pass)>>64)==q){c++;size_t b=(h-lo)>>sh;for(uint32_t j=(*ix)[b];j<(*ix)[b+1];j++)if((*V)[j]==h)h0++;}}~Q(){*hit+=h0;*cnt+=c;}};
   all(m+1,[&](int){return Q{&V,&ix,lo,sh,q,pass,&hit,&cnt};});dB+=hit;nB+=cnt;}
  printf("set %d: words len<=%d: %lu, len %d: %lu; coincidences within: %lu, between: %lu\n",set,m,tot,m+1,nB,dA,dB);fflush(stdout);}
}
