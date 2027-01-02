"""Types straight from the definition. For opposite-sign points (m'-m=k odd) q(i,m)<q(j,m') <=> 2xi<2xj+kM.
Record = for each ordered (i,j), truth values for all odd k in [-K,K], K large enough that outside all are constant."""
import networkx as nx,itertools,random,sys
from collections import Counter,defaultdict
from math import comb
from networkx.generators.atlas import graph_atlas_g
def pts(G,t):
    o=list(nx.bfs_tree(G,0));x={0:0}
    def rec(k):
        if k==len(o): yield tuple(x[i] for i in range(len(o)));return
        v=o[k];N=[x[u] for u in G[v] if u in o[:k]]
        for c in range(max(N)-t,min(N)+t+1): x[v]=c; yield from rec(k+1)
        x.pop(v,None)
    yield from rec(1)
def typ(x,t):
    n=len(x);M=2*t+1;K=2*n+1
    return tuple(tuple(2*x[i]<2*x[j]+k*M for k in range(-K,K+1,2)) for i in range(n) for j in range(n))
def blocks(x,t):
    """explicit points on the line in a big window, grouped into blocks; returns r, cyclic sizes, checks"""
    n=len(x);M=2*t+1;W=3*n+4
    P=sorted((2*x[i]+m*M,m%2,i,m) for i in range(n) for m in range(-W,W+1))
    B=[];
    for p in P:
        if B and B[-1][0][1]==p[1]: B[-1].append(p)
        else: B.append([p])
    w={(p[2],p[3]):k for k,b in enumerate(B) for p in b}
    rs={w[i,m+1]-w[i,m] for i in range(n) for m in range(-2,2)}
    assert len(rs)==1; r=rs.pop(); assert r%2==1
    a=w[0,0]
    for st in range(a-r,a+r):
        V=[p[2] for b in B[st:st+r] for p in b]; assert sorted(V)==list(range(n))
    return r,tuple(len(b) for b in B[a:a+r])
E_={}
def eul(c):
    if c not in E_:
        p=[0]*c
        for w in itertools.permutations(range(c)): p[sum(w[i]>w[i+1] for i in range(c-1))]+=1
        E_[c]=p
    return E_[c]
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b): c[i+j]+=u*v
    return c
def test(G,T):
    n=len(G);data=defaultdict(dict);info={}
    at=defaultdict(dict)
    for t in range(T+1):
        C=Counter()
        for x in pts(G,t):
            y=typ(x,t);C[y]+=1
            if y not in info or random.random()<.02:
                b=blocks(x,t); assert info.setdefault(y,b)==b
            if C[y]==1: at[t][y]=x
        for y,c in C.items(): data[y][t]=c
    checks=0
    for y,(r,c) in info.items():
        s=(r-1)//2;q=[1]
        for a in c:q=mul(q,eul(a))
        for t in range(T+1):
            e=sum(q[i]*comb(t-s-i+n-1,n-1) for i in range(len(q)) if t-s-i>=0)
            assert data[y].get(t,0)==e,(G.edges,y,t,data[y],e);checks+=1
    # bijection with X_s, fibres = block sizes cyclically (2x_i mod r)
    for s in range(0,min(T,(n-1)//2)+1):
        r=2*s+1;X=[x for x in pts(G,s) if len({v%r for v in x})==r]
        ty=[y for y in info if info[y][0]==r]
        assert len(X)==len(ty)=={typ(x,s) for x in X}.__len__() and {typ(x,s) for x in X}==set(ty)
        for x in X:
            a=2*x[0]%r; assert info[typ(x,s)][1]==tuple(sum(2*v%r==(a+j)%r for v in x) for j in range(r))
    return len(info),checks
random.seed(1);N=Ty=Ch=0
for G in graph_atlas_g():
    if 2<=len(G)<=5 and nx.is_connected(G):
        a,b=test(G,{2:8,3:7,4:6,5:4}[len(G)]);N+=1;Ty+=a;Ch+=b
print("atlas n<=5:",N,"graphs",Ty,"types",Ch,"(type,t) checks OK",flush=True)
L=[("P6",nx.path_graph(6),3),("C6",nx.cycle_graph(6),3),("star6",nx.star_graph(5),3),("K33",nx.complete_bipartite_graph(3,3),4),("K6",nx.complete_graph(6),4),("C7",nx.cycle_graph(7),3),("K3,4",nx.complete_bipartite_graph(3,4),3)]
k=0
while k<6:
    G=nx.gnp_random_graph(6,.45,seed=random.randrange(10**8))
    if nx.is_connected(G):L.append((f"rand6 m={G.number_of_edges()}",G,3));k+=1
for nm,G,T in L: print(nm,"t<=",T,*test(G,T),"OK",flush=True)
