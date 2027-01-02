// stdin: graphs "n m u v u v ..."; prints L_0..L_{T} with T=(n-1)/2 : #x in Z^n, x_0=0, |xi-xj|<=t on edges
#include <bits/stdc++.h>
using namespace std; int n,m; vector<int> adj[12]; int x[12];
unsigned long long rec(int i,int t){ int lo=-1000,hi=1000; for(int j:adj[i]){lo=max(lo,x[j]-t);hi=min(hi,x[j]+t);} if(lo>hi)return 0; if(i==n-1)return hi-lo+1; unsigned long long s=0; for(int v=lo;v<=hi;v++){x[i]=v;s+=rec(i+1,t);} return s;}
int main(){ while(scanf("%d %d",&n,&m)==2){ vector<pair<int,int>>e(m); vector<vector<int>>A(n,vector<int>(n)); for(auto&p:e){scanf("%d %d",&p.first,&p.second);A[p.first][p.second]=A[p.second][p.first]=1;}
 // order: greedy max back-degree
 vector<int> ord,pos(n,-1); int b=0; for(int i=0;i<n;i++) if(accumulate(A[i].begin(),A[i].end(),0)>accumulate(A[b].begin(),A[b].end(),0)) b=i; ord.push_back(b);pos[b]=0;
 while((int)ord.size()<n){int best=-1,bd=-1;for(int i=0;i<n;i++)if(pos[i]<0){int c=0;for(int j:ord)c+=A[i][j]; if(c>bd){bd=c;best=i;}} pos[best]=ord.size();ord.push_back(best);}
 for(int i=0;i<n;i++){adj[i].clear();for(int j=0;j<i;j++)if(A[ord[i]][ord[j]])adj[i].push_back(j);}
 x[0]=0; for(int t=0;t<=(n-1)/2;t++) printf("%llu ",rec(1,t)); puts("");}}
