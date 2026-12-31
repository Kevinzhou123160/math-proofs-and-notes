# A quantitative bound for the length of an even product relation

This note is an optional strengthening of Sections 2–4 of [ThirdTerm](ThirdTerm.md). It changes neither the main asymptotic estimate nor its status relative to prior work.

## A small subgraph of prescribed excess

Write $e(G)$ and $v(G)$ for the numbers of edges and vertices, and $\xi(G)=e(G)-v(G)$. The degree of a loop is two. Graphs here are finite undirected multigraphs.

**Lemma.** Suppose $G$ has minimum degree at least two, $m$ edges, and excess $E\ge 2d$ for an integer $d\ge1$. It contains a subgraph $G'$ of minimum degree at least two with

$$
 \xi(G')\ge d,\qquad e(G')\le
 12\,m\,\frac dE\left(1+4\left\lceil\log_{5/4}
 \left\lceil 2E/d\right\rceil\right\rceil\right).
 \tag{A}
$$

In particular $e(G')=O(m(d/E)\log(2E/d))$.

**Proof.** Discard connected components all of whose vertices have degree two. They have zero excess. Decompose the remaining edges into chains whose internal vertices have degree two and whose endpoints have degree at least three. A chain may have coincident endpoints. These chains partition the edges, since successively continuing through degree-two vertices either ends at a branching vertex or belongs to a discarded component.

Whenever a chain has length $\ell>4m/E$, delete its $\ell$ edges and $\ell-1$ internal vertices, keeping the endpoints for now. This lowers excess by exactly one. Repeatedly remove vertices of degree zero or one and discard any new components consisting entirely of vertices of degree two. These operations cannot decrease the excess. Recompute chains and repeat, keeping the original threshold $4m/E$. The chains removed at different steps use disjoint sets of original edges. Thus fewer than $E/4$ long chains are removed. At every step after pruning, the excess is at most $E$, because the sum of the nonnegative quantities $\deg(v)-2$ over the surviving vertices is at most its initial value.

Replace each remaining chain by a single edge, retaining loops and parallel edges. Each replacement preserves excess. The resulting graph $H$ has minimum degree at least three, excess in $[3E/4,E]$ and at most $2E$ vertices, because $v(H)\le\sum_v(\deg(v)-2)=2\xi(H)$. Each edge of $H$ represents at most $4m/E$ original edges.

Put $T=\lceil2E/d\rceil$ and $R=\lceil\log_{5/4}T\rceil$. Choose an inclusion-maximal family of pairwise vertex-disjoint closed balls of radius $R$ in $H$. At most $d$ of these balls have at least $T$ vertices. Call all other chosen balls small.

For each small ball, write $B_j$ for the concentric ball of radius $j$. As $|B_0|=1$ and $|B_R|<T$, there is some $1\le j\le R$ with $|B_j|<5|B_{j-1}|/4$. All incidences at vertices of $B_{j-1}$ belong to edges within $B_j$. Thus

$$
 e(H[B_j])\ge3|B_{j-1}|/2>|B_j|.
$$

A breadth-first tree of $B_j$ has at least two edges of $H[B_j]$ outside it. Take two such edges and the tree paths from their endpoints to the center. The union of the paths is a tree, allowing a single root vertex if both edges are loops there. Adding two distinct non-tree edges gives excess exactly one with at most $2+4R$ edges. If there are at least $d$ small balls, the disjoint union of $d$ such subgraphs works.

Otherwise the total number $c$ of centers is at most $2d$. Maximality of the family ensures every vertex lies within distance $2R$ of some center. Form a breadth-first forest with these $c$ roots, assigning each vertex to one closest root and choosing a parent of smaller distance along that root's tree. A simultaneous breadth-first search realizes this assignment. The forest has $v(H)-c$ edges, leaving $\xi(H)+c\ge d+c$ edges outside it. Take $d+c$ such edges and all forest paths from their endpoints to their roots. The retained forest has at most $c$ components. Hence the resulting subgraph has excess at least $d$ and at most $(d+c)(1+4R)\le 3d(1+4R)$ edges.

In either case expand the selected edges back into their original chains. Their internal vertices are pairwise disjoint. Expansion preserves the excess and multiplies the number of edges by at most $4m/E$. Finally prune vertices of degree at most one. This proves (A). $\square$

## Application

Write $B=\pi(N)$, $r=\pi(\sqrt N)$, $s=\pi(N^{1/3})$, and $L=N^{1/3}/\log N$. Put $\Delta=|A|-B-r$. There are absolute constants $C_1,C_2$ for which every sufficiently large $N$ and $\Delta\ge C_1 s$ force two disjoint subsets of $A$ of equal positive even cardinality $k$ and equal products, with

$$
 k\le C_2\,r\,\frac{s}{u}\log(2u/s),
 \qquad u=\min(\Delta,r).
 \tag{B}
$$

Indeed the bipartite core in Section 2 of ThirdTerm has excess at least $\Delta-2$. By deleting one edge and pruning after each step, reduce the excess to $E=\lfloor u/2\rfloor$. This value is attained since the excess never drops by more than one per step and ends at zero. The number of edges of the resulting core satisfies $m\le2(r+1+E)=O(r)$ by summing degrees on the left. Set $d=\lceil C_0 L\rceil$, with $C_0$ from the record argument. Since $s\asymp L$, we have $E\ge2d$ on taking $C_1$ large enough. Apply (A). The final subgraph is in the original bipartite graph, so all labels, the large-prime representation and every estimate of Section 3 hold there. Its excess is at least $d$, so Section 4 gives the desired two disjoint subsets. Their combined size is at most the edge count in (A), yielding (B).

For instance, for each $0<\varepsilon<1/2$, if

$$
 |A|\ge\pi(N)+\pi(\sqrt N)
 +C\varepsilon^{-1}\log(2/\varepsilon)\pi(N^{1/3})
$$

and $N$ is sufficiently large depending on $\varepsilon$, then $k\le\varepsilon\,\pi(\sqrt N)$. Here $C$ is absolute. This follows from (B), since $\log(2x)/x$ is decreasing for $x\ge 2$ and $r/s\to\infty$. In particular if $\Delta/s\to\infty$, then $k=o(\pi(\sqrt N))$. This still leaves the fixed-order question open.
