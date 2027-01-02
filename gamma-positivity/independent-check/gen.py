import networkx as nx,random
from networkx.generators.atlas import graph_atlas_g
def out(nm,G):
    G=nx.convert_node_labels_to_integers(G);print(nm,len(G),G.number_of_edges(),*[v for e in G.edges for v in e])
for G in graph_atlas_g():
    if len(G)>=2 and nx.is_connected(G): out("_atlas",G)
for n in range(2,10):
    out(f"path{n}",nx.path_graph(n))
    if n>2: out(f"cycle{n}",nx.cycle_graph(n))
    out(f"K{n}",nx.complete_graph(n))
    if n>3: out(f"star{n}",nx.star_graph(n-1))
for a,b in [(2,3),(3,3),(3,4),(4,4),(2,6),(3,5),(4,5)]: out(f"K{a},{b}",nx.complete_bipartite_graph(a,b))
out("cube",nx.hypercube_graph(3))
random.seed(7);k=0
while k<60:
    n=random.choice([8,8,9]);G=nx.gnp_random_graph(n,random.uniform(.25,.7),seed=random.randrange(10**9))
    if nx.is_connected(G): out(f"_rand{n}",G);k+=1
