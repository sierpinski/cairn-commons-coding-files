// stdin: name n m edges.. ; direct Ehrhart count vs formula
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef vector<ll> P;
int n; vector<vector<int>> nb; vector<int> x;
// vertices relabelled so each i>0 has an earlier neighbour; x[0]=0
ll cnt(int i,int t){ if(i==n) return 1; int lo=-1e9,hi=1e9; for(int j:nb[i]){lo=max(lo,x[j]-t);hi=min(hi,x[j]+t);} if(lo>hi)return 0;
 if(i==n-1) return hi-lo+1; ll s=0; for(x[i]=lo;x[i]<=hi;x[i]++) s+=cnt(i+1,t); return s;}
map<vector<int>,ll> cls; 
void en(int i,int s){ if(i==n){int r=2*s+1; vector<int>c(r); for(int v:x)c[((v%r)+r)%r]++; for(int a:c)if(!a)return; sort(c.begin(),c.end()); cls[c]++; return;}
 int lo=-1e9,hi=1e9; for(int j:nb[i]){lo=max(lo,x[j]-s);hi=min(hi,x[j]+s);} for(int v=lo;v<=hi;v++){x[i]=v;en(i+1,s);} }
P mul(const P&a,const P&b){P c(a.size()+b.size()-1);for(size_t i=0;i<a.size();i++)for(size_t j=0;j<b.size();j++)c[i+j]+=a[i]*b[j];return c;}
ll C(int a,int b){if(b<0||b>a)return 0;ll r=1;for(int i=1;i<=b;i++)r=r*(a-b+i)/i;return r;}
int main(){ vector<P> A(13); for(int c=1;c<=9;c++){vector<int>p(c);iota(p.begin(),p.end(),0);A[c]=P(c);do{int d=0;for(int i=0;i+1<c;i++)d+=p[i]>p[i+1];A[c][d]++;}while(next_permutation(p.begin(),p.end()));}
 string nm;int m;ll tot=0,bad=0,badg=0,badx=0; map<int,int> byn; while(cin>>nm>>n>>m){ vector<vector<int>>g(n);for(int i=0;i<m;i++){int a,b;cin>>a>>b;g[a].push_back(b);g[b].push_back(a);}
 vector<int>pos(n,-1),o{0};pos[0]=0;for(size_t k=0;k<o.size();k++)for(int w:g[o[k]])if(pos[w]<0){pos[w]=o.size();o.push_back(w);} assert((int)o.size()==n);
 nb.assign(n,{});for(int i=0;i<n;i++)for(int w:g[o[i]])if(pos[w]<i)nb[i].push_back(pos[w]); x.assign(n,0);
 int d=n-1; P L; int T=d+1; if(n>=9)T=d; for(int t=0;t<=T;t++)L.push_back(cnt(1,t));
 P h(T+1); for(int k=0;k<=T;k++)for(int i=0;i<=k;i++)h[k]+=((i&1)?-1:1)*C(n,i)*L[k-i];
 P f(T+1); for(int s=0;2*s+1<=n;s++){cls.clear();x.assign(n,0);en(1,s);for(auto&[c,k]:cls){P q{1};for(int a:c)q=mul(q,A[a]);for(size_t i=0;i<q.size();i++)f[i+s]+=k*q[i];}}
 // gamma by peeling
 P r(h.begin(),h.begin()+d+1),ga;bool ok=true;for(int j=0;2*j<=d;j++){ll c=r[j];ga.push_back(c);if(c<0)ok=false;for(int i=0;i<=d-2*j;i++)r[i+j]-=c*C(d-2*j,i);} for(ll v:r)if(v)ok=false;
 tot++;byn[n]++;bad+=(h!=f);badg+=!ok; if(nm[0]!='_'||h!=f||!ok){cout<<nm<<" n="<<n<<" match="<<(h==f)<<" h*=";for(int i=0;i<=d;i++)cout<<h[i]<<" ";cout<<" gamma=";for(ll v:ga)cout<<v<<" ";cout<<(ok?"ok":"BAD")<<endl;}
 } cout<<"TOTAL "<<tot<<" formula mismatches "<<bad<<" gamma failures "<<badg<<"; by n:";for(auto[a,b]:byn)cout<<" "<<a<<":"<<b;cout<<endl;}
