// incremental annealing for (S,T)-bad planar n-sets. args S T n seed seconds out [iters]
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; typedef array<long,2> Pt;
int S,T,n; mt19937_64 R; const long M=1000000; double U(){return (R()>>11)*0x1p-53;}
struct Pr{u X,Y;}; vector<Pr> rad; vector<int> byMax[20]; // quad index lists by max element
int qid[20][20][20][20]; signed char o3[20][20][20]; vector<Pt> P;
struct Cov{unsigned short c[6];}; vector<Cov> cv; vector<char> unc; int nunc;
int ori(int i,int j,int k){long x=(P[j][0]-P[i][0])*(P[k][1]-P[i][1])-(P[j][1]-P[i][1])*(P[k][0]-P[i][0]);return x>0?1:x<0?-1:0;}
Pr mk(int i,int j,int k,int l){int a=o3[i][j][k],b=o3[i][j][l],c=o3[i][k][l],d=o3[j][k][l];u X=0,Y=0;(d>0?X:Y)|=1u<<i;(c<0?X:Y)|=1u<<j;(b>0?X:Y)|=1u<<k;(a<0?X:Y)|=1u<<l;return {X,Y};}
u cls[6];
bool rec(int v,u A,int ua,int ub){ if(v==n)return true; bool isA=A>>v&1;int lo=isA?0:S,used=isA?ua:ub,mx=isA?S:T;
 for(int c=0;c<min(used+1,mx);c++){cls[lo+c]|=1u<<v;u me=cls[lo+c];bool ok=true;
  for(int q:byMax[v]){u X=rad[q].X,Y=rad[q].Y;u mine=(X>>v&1)?X:Y,oth=(X>>v&1)?Y:X;if(mine&~me)continue;for(int o=isA?S:0;o<(isA?S+T:S);o++)if(!(oth&~cls[o])){ok=false;break;}if(!ok)break;}
  if(ok&&rec(v+1,A,isA?max(ua,c+1):ua,isA?ub:max(ub,c+1)))return true; cls[lo+c]&=~(1u<<v);}
 return false;}
bool solve(u A){memset(cls,0,sizeof cls);bool r=rec(0,A,0,0);if(r)for(int i=0;i<S+T;i++)cv[A].c[i]=cls[i];return r;}
bool viol(const Cov&c,u X,u Y){bool x=false,y=false;for(int i=0;i<S;i++)x|=!(X&~c.c[i]);if(!x)return false;for(int j=S;j<S+T;j++)y|=!(Y&~c.c[j]);return y;}
bool initAll(){ for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)if(!(o3[i][j][k]=ori(i,j,k)))return false;
 rad.clear();for(auto&b:byMax)b.clear();for(int l=3;l<n;l++)for(int k=2;k<l;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++){qid[i][j][k][l]=rad.size();byMax[l].push_back(rad.size());rad.push_back(mk(i,j,k,l));}
 cv.assign(1u<<n,{});unc.assign(1u<<n,0);nunc=0;for(u A=0;A<(1u<<n);A++)if(!solve(A)){unc[A]=1;nunc++;}return true;}
// try move point m to p; accept if new count<=cap
vector<u> uncL;
bool mv(int m,Pt p,int cap){ Pt old=P[m];P[m]=p; vector<array<int,3>> ch; // changed triples
 for(int a=0;a<n;a++)if(a!=m)for(int b=a+1;b<n;b++)if(b!=m){int t[3]={a,b,m};sort(t,t+3);int s=ori(t[0],t[1],t[2]);if(!s){P[m]=old;return false;}if(s!=o3[t[0]][t[1]][t[2]])ch.push_back({t[0],t[1],t[2]});}
 if(ch.empty())return true;
 for(auto&t:ch)o3[t[0]][t[1]][t[2]]*=-1; vector<pair<int,Pr>> oldq; 
 for(auto&t:ch)for(int d=0;d<n;d++)if(d!=t[0]&&d!=t[1]&&d!=t[2]){int w[4]={t[0],t[1],t[2],d};sort(w,w+4);int q=qid[w[0]][w[1]][w[2]][w[3]];Pr r=mk(w[0],w[1],w[2],w[3]);if(r.X!=rad[q].X||r.Y!=rad[q].Y){oldq.push_back({q,rad[q]});rad[q]=r;}}
 vector<pair<u,Cov>> log; vector<u> nowcov,nowunc; int cnt=nunc; bool ok=true;
 for(u A:uncL){ bool rel=false; for(auto&oq:oldq){u X=oq.second.X,Y=oq.second.Y; if((!(X&~A)&&!(Y&A))||(!(Y&~A)&&!(X&A))){rel=true;break;}} if(!rel)continue; if(solve(A)){nowcov.push_back(A);cnt--;} }
 u full=(1u<<n)-1; 
 for(auto&oq:oldq){ if(!ok)break; u X=rad[oq.first].X,Y=rad[oq.first].Y,rest=full&~(X|Y); for(int sw=0;sw<2&&ok;sw++,swap(X,Y)){ u sub=rest; for(;;){ u A=X|sub; if(!unc[A]&&viol(cv[A],X,Y)){ Cov c=cv[A]; if(solve(A))log.push_back({A,c}); else {log.push_back({A,c});unc[A]=2;nowunc.push_back(A);if(++cnt>cap){ok=false;break;}} } if(!sub)break; sub=(sub-1)&rest; } } }
 // a formerly uncovered & now covered set has a fresh cover computed with all new pairs, fine
 if(!ok||cnt>cap){ for(u A:nowunc)unc[A]=0; for(size_t i=log.size();i--;)cv[log[i].first]=log[i].second; for(size_t i=oldq.size();i--;)rad[oldq[i].first]=oldq[i].second; for(auto&t:ch)o3[t[0]][t[1]][t[2]]*=-1; P[m]=old; return false;}
 for(u A:nowcov)unc[A]=0; for(u A:nowunc)unc[A]=1; vector<u> L; for(u A:uncL)if(unc[A])L.push_back(A); for(u A:nowunc)L.push_back(A); uncL.swap(L); nunc=cnt; return true;}
int main(int c,char**v){S=atoi(v[1]);T=atoi(v[2]);n=atoi(v[3]);R.seed(atoi(v[4]));double t1=time(0)+atof(v[5]);ofstream out(v[6]);long IT=c>7?atol(v[7]):300000;
 int gb=1e9;long runs=0,tot=0;map<int,int> hist;int found=0;
 while(time(0)<t1){ do{P.assign(n,{});for(auto&p:P)p={(long)(R()%M),(long)(R()%M)};}while(!initAll()); uncL.clear();for(u A=0;A<(1u<<n);A++)if(unc[A])uncL.push_back(A);
  int best=nunc;long it=0,last=0; for(;(it<IT||best<=5)&&nunc;it++){ if(!(it&255)&&time(0)>=t1)break; double f=min(1.0,it/(double)IT),Te=0.5*pow(0.15,f); int m=R()%n;Pt p=P[m]; if(U()<.07)p={(long)(R()%M),(long)(R()%M)};else{double sc=M*pow(.5,1+U()*10);p[0]+=lround((2*U()-1)*sc);p[1]+=lround((2*U()-1)*sc);}
    if(p[0]<0||p[1]<0||p[0]>=M||p[1]>=M)continue; int cap=nunc+(int)floor(-log(U()+1e-15)*Te*max(1.0,nunc*0.02)); mv(m,p,cap); if(nunc<best){best=nunc;last=it;} if(it-last>(best<=5?IT*4:IT/5))break;}
  runs++;tot+=it;gb=min(gb,best);hist[best]++; out<<"run "<<runs<<" it "<<it<<" best "<<best<<" end "<<nunc<<" t "<<(long)(time(0))<<" global "<<gb<<endl;
  if(nunc&&nunc<=2){out<<"NEAR "<<nunc<<" part "<<uncL[0];for(auto&p:P)out<<" "<<p[0]<<","<<p[1];out<<endl;}
  if(!nunc){ vector<Pt> Q=P; initAll(); out<<(nunc?"INCONSISTENT":"BAD")<<' '<<n;for(auto&p:Q)out<<' '<<p[0]<<','<<p[1];out<<endl; if(++found>=(c>8?atoi(v[8]):1))break;}
 }
 out<<"HIST";for(auto&[a,b]:hist)out<<' '<<a<<':'<<b;out<<" iters "<<tot<<"\nEND"<<endl;}
