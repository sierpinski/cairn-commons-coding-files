"""h*(P_G^*) = sum_{s>=0} z^s sum_x prod_j A_{|x^-1(j)|}(z), over x in Z^V (x_0=0) with |x_i-x_j|<=s on edges
and x mod (2s+1) onto Z/(2s+1).  Compared with Ehrhart interpolation by direct lattice point counting."""
import itertools, subprocess, networkx as nx
from math import comb, prod
from networkx.generators.atlas import graph_atlas_g
def eul(n):
    a=[1]
    for m in range(2,n+1):
        a=[(k+1)*(a[k] if k<len(a) else 0)+(m-k)*(a[k-1] if k else 0) for k in range(m)]
    return a
A={n:eul(n) for n in range(1,12)}
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def lips(G,t):
    order=list(nx.bfs_tree(G,0)); pos={v:i for i,v in enumerate(order)}
    back=[[pos[u] for u in G[v] if pos[u]<i] for i,v in enumerate(order)]
    x=[0]*len(order)
    def rec(i):
        if i==len(order): yield x; return
        lo=max(x[j] for j in back[i])-t; hi=min(x[j] for j in back[i])+t
        for v in range(lo,hi+1):
            x[i]=v; yield from rec(i+1)
    return rec(1)
def rhs(G):
    n=len(G); h=[0]*n; ntypes=0
    for s in range((n-1)//2+1):
        M=2*s+1; tally={}
        for x in lips(G,s):
            c=[0]*M
            for v in x: c[v%M]+=1
            if min(c)>0:
                k=tuple(sorted(c)); tally[k]=tally.get(k,0)+1
        for k,m in tally.items():
            p=[1]
            for c in k: p=mul(p,A[c])
            for i,v in enumerate(p): h[i+s]+=m*v
            ntypes+=m
    return h
def lhs(G):  # full degree-d interpolation, no palindromicity assumed
    n=len(G); d=n-1
    L=[sum(1 for _ in lips(G,t)) for t in range(d+1)]
    return [sum((-1)**i*comb(d+1,i)*L[j-i] for i in range(j+1)) for j in range(d+1)]
if __name__=='__main__':
    c={}
    for G in graph_atlas_g():
        n=len(G)
        if 2<=n<=6 and nx.is_connected(G):
            a,b=lhs(G),rhs(G); assert a==b,(G.edges(),a,b); c[n]=c.get(n,0)+1
    print('formula = lattice count, all degrees, connected graphs by order:',c,flush=True)
    subprocess.run(['g++','-O3','-o','count','count.cpp'],check=True,stderr=subprocess.DEVNULL)
    # n=7 half of coefficients against the C++ counter
    gs=[G for G in graph_atlas_g() if len(G)==7 and nx.is_connected(G)]
    inp=''.join(f"7 {G.number_of_edges()} "+' '.join(f"{u} {v}" for u,v in G.edges())+"\n" for G in gs)
    out=subprocess.run(['./count'],input=inp,capture_output=True,text=True).stdout.splitlines()
    for G,l in zip(gs,out):
        L=list(map(int,l.split())); H=[sum((-1)**i*comb(7,i)*L[j-i] for i in range(j+1)) for j in range(4)]
        r=rhs(G); assert r[:4]==H and r==r[::-1]
    print('n=7 ok',len(gs))
    import random
    random.seed(1); done=0
    while done<60:
        n=random.choice([8,9]); G=nx.gnp_random_graph(n,random.uniform(.3,.8),seed=random.randrange(10**9))
        if not nx.is_connected(G): continue
        inp=f"{n} {G.number_of_edges()} "+' '.join(f"{u} {v}" for u,v in G.edges())
        L=list(map(int,subprocess.run(['./count'],input=inp,capture_output=True,text=True).stdout.split()))
        H=[sum((-1)**i*comb(n,i)*L[j-i] for i in range(j+1)) for j in range((n-1)//2+1)]
        r=rhs(G); assert r[:len(H)]==H and r==r[::-1]; done+=1
    print('random connected graphs on 8-9 vertices ok',done)
