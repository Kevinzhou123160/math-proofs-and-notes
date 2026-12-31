# The third term for sets with distinct subset products

**Kevinzhou123160** · 31 December 2026 · Prepared with OpenAI Codex assistance. This is a mathematical manuscript. No priority claim is made.

For a set $A\subseteq[N]=\{1,\ldots,N\}$, let
$$
   \sigma(A)=\#\{p\ {\rm prime}:p^2\mid a\ \text{for some }a\in A\}.
$$

Write $\pi(x)$ for the prime-counting function and set
$$
      B=\pi(N),\qquad r=\pi(\sqrt N),\qquad
      z=N^{1/3},\qquad s=\pi(z).
$$
For $0\le u\le r$ integral, let $f_u(N)$ be the maximum size of $A\subseteq[N]$ with $\sigma(A)\le u$ such that all subsets of $A$, including the empty subset, have different products.

## Main results

**Theorem 1.** Uniformly over $0\le u\le r$, with $a=\min(u,s)$,
$$
  B+\frac{r+u}{2}+\frac a3+\frac{s-a}{14}-o(s)
       \le f_u(N)\le B+\frac{r+u}{2}+O(s).
$$
Both bounds still hold when $\sigma(A)=u$ is required. In particular, the third term has order $\pi(N^{1/3})$ at every value of the parameter. Section 10 gives the stronger uniform lower coefficient $37/240+(83/240)\min\{2u/(3s),1\}$ up to $o(1)$. In particular, at the two endpoints we obtain
$$
 \begin{aligned}
 B+r/2+(37/240-o(1))s &\le f_0(N)\le B+r/2+O(s),\\
 B+r+(1/2-o(1))s &\le f_r(N)\le B+r+O(s).
 \end{aligned}
$$
**Improved coefficients.** The companion [eight-prime construction](EightPrime.md) improves the uniform lower coefficient to
$$
 \frac{59}{200}+\frac{41}{200}\min\left\{\frac{2u}{3s},1\right\}
$$
up to $o(1)$. It uses Sections 5 and 7 directly, so Sections 8 and 10 are optional.

Here $u=0$ is the squarefree case and $u=r$ is the unrestricted case. The exact coefficients in the third terms remain undetermined.

[Raghavan, *Sharp bounds for sets with distinct subset products*](https://doi.org/10.1007/s10474-025-01578-4) resolved [Erdős problem 795](https://www.erdosproblems.com/795). [Theorems 1.3–1.6 and 2.7 of that paper](https://arxiv.org/abs/2501.02695) give the first two terms, including an upper error of $O(N^{5/12})$, and an unrestricted lower construction with coefficient $1/3$ at the cube-root prime scale. The unrestricted function is [OEIS A401472](https://oeis.org/A401472). We build on Raghavan's prime factor graph. A bipartite representation separating the two factor positions was also used in an earlier [Lean proof of the two-term upper estimate](https://github.com/facebookresearch/atlas-lean/pull/19644). We count many edge selections with identical prime incidences and control the remaining small-prime exponents by restricting to smooth labels. A four-color argument permits the same precision for the squarefree and intermediate cases. The lower bounds use two different finite configurations and a matching of primes across the size cutoffs.

**Theorem 2.** There is an absolute constant $C$ such that for all sufficiently large $N$, if
$$
                 |A|>B+\frac{r+\sigma(A)}2+Cs,
$$
then for every prime power $Q\le s/\log N$, $Q\ge2$, there are disjoint subsets $S,T\subseteq A$ with
$$
        0<|S|=|T|\le5r,\qquad Q\mid |S|,\qquad
                     \prod_{a\in S}a=\prod_{a\in T}a.
$$
The two subsets may depend on $Q$. For any fixed $\varepsilon>0$ the upper length bound can be replaced by $\varepsilon r$ upon allowing $C$ to depend on $\varepsilon$, as shown in Section 9. Taking $Q=2$ already gives Theorem 1's upper bound. The [quantitative refinement](Length.md) gives a length depending on the excess above the first two terms. Theorem 2 does not require a prescribed exact common size and does not settle [Erdős problem 425(ii)](https://www.erdosproblems.com/425).

All logarithms are natural except when a base is indicated. The upper bounds need only Chebyshev's estimates $\pi(x)\asymp x/\log x$. For the constructions we also use the prime number theorem and its short-interval version.

## 1. Two counting lemmas

**Orientation lemma.** Let a loopless multigraph have $n$ vertices, $m$ distinguishable edges, and minimum degree at least two. We claim that some prescribed indegree sequence admits at least
$$
                  (3/\sqrt8)^{2(m-n)} \tag{1}
$$
orientations.

Write $d_v$ for the degrees and $o$ for the number of odd-degree vertices. Pair up the incident edge ends at each vertex, leaving just one unpaired end at each odd-degree vertex. Such pairings decompose the edges into closed trails and $o/2$ open trails. Formally, join the two ends of each edge, and also join the ends paired at any vertex. The resulting components on the set of ends are cycles and paths. Orient each component consistently in either direction. The orientation of the original graph so obtained has indegrees $\lfloor d_v/2\rfloor$ or $\lceil d_v/2\rceil$ everywhere.

At a vertex of degree $d$, put $a=\lfloor d/2\rfloor$. The number of local pairings is $d!/(2^a a!)$. A fixed balanced or nearly balanced orientation is compatible with $(d-a)!$ local pairings, since each incident end in the minority direction must be paired to a different end in the other direction. Each compatible global pairing determines the directions of its component trails from the given orientation. Counting pairing-orientation pairs therefore gives at least
$$
           2^{o/2}\prod_v 2^{-\lfloor d_v/2\rfloor}
                 \binom{d_v}{\lfloor d_v/2\rfloor}
$$
distinct orientations. There are at most $2^o$ indegree sequences among them, so some sequence occurs at least
$$
 \prod_v b(d_v)\quad\text{times},\qquad
 b(d)=2^{-d/2}\binom d{\lfloor d/2\rfloor}.
$$
Here $b(2)=1$. For $d=2a\ge2$ the ratio $b(d+1)/b(d)$ is $(2a+1)/(\sqrt2(a+1))\ge3/\sqrt8$, while for odd $d$ it equals $\sqrt2$. Thus $b(d)\ge(3/\sqrt8)^{d-2}$, which proves (1).

**Divisibility lemma.** If a family of distinct subsets of a ground set of size $m\ge1$ has more than $(m+1)^{Q-1}$ members, with $Q=p^h\ge2$ a prime power, then two different members $S,T$ satisfy $Q\mid |S\setminus T|$.

Work over $\mathbb F_p$. For each $S$, consider the coefficient of $t^{Q-1}$ in
$$
            (1+t)^{Q-1}\prod_{i\in S}(1+t(1-X_i)).
$$
This is a multilinear polynomial of degree at most $Q-1$ in the variables $X_i$. On the incidence vector of $T$, the expression before coefficient extraction becomes $(1+t)^{Q-1+|S\setminus T|}$. Write $Q-1+|S\setminus T|=aQ+b$ with $0\le b<Q$. Since $(1+t)^Q=1+t^Q$ over $\mathbb F_p$, this becomes $(1+t^Q)^a(1+t)^b$. The indicated coefficient is 1 precisely when $b=Q-1$, equivalently $Q\mid |S\setminus T|$, and zero otherwise. If no two different members worked, the evaluation matrix would be the identity. Its rank is at most the number of multilinear monomials of degree at most $Q-1$, bounded by $(m+1)^{Q-1}$ by listing their indices with zero padding. This proves the lemma.

## 2. The two largest prime factors and their remainders

Fix $Q$ in the range of Theorem 2 and suppose that the stated pair does not exist. Form a multigraph on the primes at most $N$ and two auxiliary vertices of weight 1. The edge for a label $a\in A$ has as its endpoints the two largest prime factors of $a$, with multiplicity. If there is only one prime factor, use an auxiliary vertex for the other endpoint. For $a=1$ use both distinct auxiliary vertices. This graph may have loops and parallel edges. An endpoint larger than $\sqrt N$ is called large. The other endpoints are called small. No two large vertices are adjacent.

Divide every label by the product of the weights of its two endpoints. Call the resulting integer its remainder. Let $R$ be the logarithm of the number of distinct products of remainders over arbitrary edge subsets. Each prime in a remainder is at most $z$, since two factors at least as large have been removed. Thus
$$
      R\le s\log(1+N\log_2 N)=O(z)=o(r).
$$
We will prove the stronger estimate $R=O(s)$.

First suppose any subgraph has been made bipartite by splitting some vertices into two copies of their original weight, without copying any edge. If $m,n$ are its edge and vertex counts after splitting, then
$$
                        m\le n+O(R+s). \tag{2}
$$
To see this, remove vertices of degree at most one repeatedly. This never decreases the excess, defined as the number of edges minus the number of vertices. Put $d=\lceil C_0(R+s)\rceil$ for a sufficiently large absolute $C_0$. If the resulting excess is at least $d$, remove one edge at a time, each time again pruning vertices of degree at most one. Excess decreases by at most one per step and ultimately reaches zero. We therefore obtain a subgraph of minimum degree at least two with excess exactly $d$.

Let $m'$ denote its number of edges. The large vertices form an independent set, so at most $m'/2$ large vertices remain. There are at most $2(r+2)$ small vertices after splitting. Consequently
$$
          m'\le m'/2+2(r+2)+d,\qquad m'\le5r
$$
for large $N$, since $d=o(r)$.

By the orientation lemma some indegree sequence has at least $(9/8)^d$ orientations. For each one select the edges directed from left to right. The selection determines the orientation. It has fixed degrees at every vertex, given by outdegrees at left vertices and indegrees at right vertices. The selections therefore have a common cardinality and the same products of endpoint weights. Since
$$
 (Q-1)\log(N+1)\le 2s,\qquad
             d\log(9/8)>R+2s
$$
for $C_0$ sufficiently large, more than $(m'+1)^{Q-1}$ of the selections also have the same product of remainders. Apply the divisibility lemma to these selections and cancel their common labels. We obtain a forbidden pair of equal cardinality at most $5r$. This proves (2).

In particular, for $z\le X\le N$ the subfamily supported on primes at most $X$ satisfies
$$
    \#\{a\in A:\text{every prime divisor of }a\text{ is at most }X\}
                    \le 2\pi(X)+O(R+s). \tag{3}
$$
Indeed duplicate every available vertex, one copy on each side, and assign all edges across the partition. This costs at most $2\pi(X)+4$ vertices.

To bound $R$, primes at most $\sqrt z$ contribute at most $(1+N\log_2N)^{\pi(\sqrt z)}=\exp(o(s))$ choices of valuations. For the others use intervals
$$
         (z/2^{j+1},z/2^j]\cap(\sqrt z,z],\qquad j\ge0.
$$
If a prime $q$ in the interval occurs in a remainder, the largest prime factor of its full label is at most $N/q^2\le 4^{j+1}z$, since the second-largest prime factor is at least $q$ too. For a nonempty interval $2^j<\sqrt z$, so $4^{j+1}z<4z^2\le N$ for sufficiently large $N$. By (3), at most $O(4^j s+R)$ labels can contribute. Each has at most six prime factors above $\sqrt z=N^{1/6}$. The sum of all exponents in this interval is therefore $M=O(4^j s+R)$, while its number of prime coordinates is $v=O(2^{-j}s)$, using Chebyshev's bounds.

Stars and bars gives at most $\binom{M+v}v$ records in this interval. Their logarithmic count is at most
$$
        v\log(e(1+M/v))
          \ll 2^{-j}s\bigl(1+j+\log(1+R/s)\bigr),
$$
where empty intervals have zero contribution. The inequality uses that $v\log(e(1+M/v))$ increases with both arguments. Summing over $j$ yields
$$
        R\ll s(1+\log(1+R/s)).
$$
Since $(1+\log(1+x))/x\to0$, this implies $R=O(s)$.

Finally, there are at most $O(s)$ edge-disjoint cycles of lengths two or four, allowing a pair of loops at a common vertex as a two-edge cycle. Otherwise take $\lceil C_1s\rceil$ such cycles for a sufficiently large fixed $C_1$, and on each choose one of its two alternating sets. All selections have the same degree at every vertex. Their number is $2^{\lceil C_1s\rceil}$, exceeding $\exp(R+2s)$, and all edges involved number $O(s)=o(r)$. As before the divisibility lemma gives a forbidden pair. It follows that discarding $O(s)$ edges makes the graph have at most one edge on each pair of endpoints, by pairing parallel edges. Also (2) now reads
$$
                      m\le n+O(s) \tag{4}
$$
for every subgraph made bipartite as described above.


## 3. A four-color lemma

Temporarily set aside every small vertex that has a loop, together with all edges incident to such vertices. There are at most $\sigma(A)$ of these vertices. We claim that among the remaining $t$ small vertices one can keep at least $t/2-O(s)$ so that they and all the large vertices induce a bipartite graph. Work with the simple graph after the parallel-edge deletions in Section 2.

Use four colors, written $(g,c)$ with $g,c\in\{0,1\}$, on the small vertices. We seek the following conditions.

* Adjacent small vertices cannot have identical colors.
* Among the small neighbors of any one large vertex, the colors in each fixed group $g$ must have identical $c$.

Then either group of small vertices, taken together with all large vertices, gives a bipartite graph. Indeed use $c$ for the side of each small vertex, and place each large vertex opposite its neighbors from the chosen group.

In the graph on the current small vertices and all large ones, denote by $d(v)$ the number of small neighbors of a small vertex $v$ and by $k(w)$ the number of neighbors of a large vertex $w$. Define
$$
    W(v)=d(v)+\sum_{w\sim v,\ w\ {\rm large}}\min(2,k(w)-1).
$$
Repeatedly remove a small vertex $v$ with $W(v)\le3$, recomputing at each step. A coloring of the remaining vertices can be extended in reverse order at the removed vertices. A colored small neighbor forbids one color, and a large neighbor forbids at most one per represented group, hence at most $\min(2,k(w)-1)$ altogether. This also works if some of the remaining vertices are left uncolored throughout, with the conditions imposed only on colored vertices.

It suffices to prove that the residual small set has $O(s)$ vertices. Write $t_0$ for its size, $a$ for the number of edges among its vertices, and
$$
       b=\sum_{w:\,k(w)>0}(k(w)-1).
$$
All degrees from now through the end of the section are taken in this residual graph. We may omit isolated large vertices. Since $W(v)\ge4$ and $k\min(2,k-1)\le3(k-1)$ for every positive integer $k$, we have
$$
         4t_0\le\sum_v W(v)\le2a+3b. \tag{5}
$$
For any independent set of $\alpha$ small vertices, keep them on the same side and place the large vertices opposite. Split each of the other small vertices into one copy on each side. All edges can be realized since an edge not already present has a split endpoint. Applying (4) cancels the count of large vertices and gives
$$
                        a+b\le2t_0-\alpha+O(s). \tag{6}
$$
Take a maximum independent set of the small-vertex graph. By keeping the vertices preceding all their neighbors in a random ordering of that graph,
$$
 \alpha\ge\sum_v\frac1{d(v)+1}\ge
 \sum_v\frac{4-d(v)}6=\frac{2t_0-a}{3}. \tag{7}
$$
The second inequality is the discrete bound
$$
     \frac1{d+1}-\frac{4-d}{6}=\frac{(d-1)(d-2)}{6(d+1)}\ge0
$$
for nonnegative integers $d$. Substituting (7) into (6) gives $2a+3b\le4t_0+O(s)$. Thus (5) and both inequalities in (7) are within $O(s)$ of equality.

Indeed, writing $\alpha=(2t_0-a)/3+\Delta$, (6) gives $2a+3b+3\Delta\le4t_0+O(s)$, where $\Delta\ge0$. We spell out the implications.

* The vertices with $d(v)\notin\{1,2\}$ number $O(s)$, and the sum of their small degrees is $O(s)$, by the displayed difference in (7).
* At most $O(s)$ vertices have $W(v)>4$. Large vertices of degree two or at least four have $O(s)$ incident edges altogether, since their individual contribution to the gap in (5) is $3(k-1)-k\min(2,k-1)$, equal to 1 for $k=2$ and $k-3$ for $k\ge4$.
* Away from these exceptions, a small vertex has $4=W(v)=d(v)+2h_v$, where $h_v$ is its number of large neighbors of degree three. Thus it has $d(v)=2$ and $h_v=1$. Large neighbors of degree one impose no constraints.

In particular $a=t_0+O(s)$ and $\alpha=t_0/3+O(s)$. Delete the exceptional small vertices just described. The remaining small-vertex graph has maximum degree two, so consists of paths, cycles and isolated vertices. A triangle has independence number one, while every other component on $l$ vertices has independence number at least $2l/5$. Comparing with the upper bound on $\alpha$, all but $O(s)$ small vertices lie in triangles. Each such triangle consists of three nonexceptional vertices whose two small neighbors already lie within it.

If the three vertices of such a triangle share the same degree-three large neighbor, these four vertices give a four-cycle. The cycles so obtained from these triangles are edge-disjoint. By Section 2 only $O(s)$ triangles have this form. For all remaining triangles, assign the large vertices independent fair sides. In a triangle keep one vertex, or two if their required sides differ, where a small vertex requires the side opposite its degree-three large neighbor. With probability at least $1/2$ two different required sides occur because at least two such large neighbors are different. Large vertices of degree one can be repositioned freely after these choices. Thus some assignment keeps at least
$$
                    t_0/2-O(s)
$$
small vertices in a bipartite induced graph with the large vertices. Split the others as before. The same argument as (6) gives $a+b\le3t_0/2+O(s)$, whereas (5) and $a=t_0+O(s)$ give $a+b\ge5t_0/3-O(s)$. Consequently $t_0=O(s)$, as required.

Leave the residual vertices uncolored and extend the colors in reverse order. The larger group contains at least $t/2-O(s)$ of the original $t$ small vertices and has the desired property.

## 4. Completing the upper bound

Let $p_0$ count the vertices set aside because of loops. Split each of these vertices and each of the small vertices outside the group found in Section 3 into one copy on either side. All edges, including the loops, can now be realized across the partition. There were $B+2$ vertices before splitting, and the number of additional copies is at most
$$
              p_0+(r+2-p_0)/2+O(s)\le(r+\sigma(A))/2+O(s).
$$
Applying (4) and restoring the $O(s)$ parallel edges removed at the start proves Theorem 2 and the upper bound in Theorem 1.

## 5. Two squarefree constructions

**Seven primes.** For seven distinct primes $u_0,\ldots,u_6$, denote a product by listing its indices. Use the following eleven labels, in the displayed order.
$$
         24,\quad 0,\quad 456,\quad 2,\quad 035,\quad 236,\quad
         05,\quad 134,\quad 346,\quad 125,\quad 016 .
$$
For example $24$ denotes $u_2u_4$ and $0$ denotes $u_0$. Every three-index label contains exactly one index from $\{0,2,4\}$.

To verify distinct subset products, denote the signed coefficients in a relation by $a,b,c,d,e,f,g,h,i,j,k\in\{-1,0,1\}$ in the displayed order. The seven prime exponents give
$$
\begin{array}{lll}
 b+e+g+k=0,&h+j+k=0,&a+d+f+j=0,\\
 e+f+h+i=0,&a+c+h+i=0,&c+e+g+j=0,\\
 c+f+i+k=0 .
\end{array}
$$
Substitution gives $h=-j-k$, $e=c+j+2k$, $a=f+j+2k$, and $g=-2(c+j+k)$. Hence $g=0,\ c=-j-k,\ e=k$, whence $b=-2k$ forces $b=k=0$. Then $a=f+j$ and $d=-2(f+j)$, so $a=d=0,\ f=-j$. Finally $i=2j$ gives $i=j=0$, and all coefficients vanish.

**A chain of triangles.** Set $X=\sqrt N$. We adapt the chain of triangles from [Raghavan, proof of Theorem 1.6](https://arxiv.org/pdf/2501.02695#page=12). We need the count of primes on either side of $X$ to a precision $o(\pi(z))$. We use the short-interval prime number theorem, for example [Guth and Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=2). Uniformly for $X^{3/5}\le v\le X/2$,
$$
         \pi(X+v)-\pi(X)\sim v/\log X,\qquad
         \pi(X)-\pi(X-v)\sim v/\log X. \tag{8}
$$
For clarity, partition either interval into pieces of lengths between $X^{3/5}/2$ and $X^{3/5}$ by taking $\lceil v/X^{3/5}\rceil$ equal parts. All left endpoints are comparable to $X$. The cited corollary applies to each piece, since $3/5>17/30$, and $\log x\sim\log X$ uniformly there.

For any given list of distinct primes at most $X$, discard those in $(X-X^{3/5},X]$, costing $O(X^{3/5})=o(\pi(z))$ primes. Pair the rest consecutively in decreasing order, omitting at most one prime, and write $q_i>s_i$ for the $i$-th pair. Take the $i$-th prime $p_i>X$. We have $p_iq_i\le N$ for all pairs. Indeed, for $q_i\le X/2$, the interval $(X,2X]$ suffices for all pairs. Otherwise write $q_i=X-v$. Then $i\le1+(\pi(X)-\pi(X-v))/2$, so by (8) we have $p_i\le X+v$ and $p_iq_i\le X^2$.

For $w\ge1$ such pairs take the triangle labels $p_iq_i,p_is_i,q_is_i$ for each $i$, the bridges $s_iq_{i+1}$ for $1\le i<w$, and every prime in $(X,N]$ except the $p_i$. Unique factorization removes the isolated primes from any relation. At each triangle vertex the incident signed coefficients must sum to zero. In particular, the support of a relation uses even degree at every vertex, so it cannot contain a bridge, by summing degrees on one side of the cut. The remaining triangles support only the zero relation by alternation around an odd cycle.

If there are no pairs, take all primes in $(X,N]$. Thus for any input list of $l$ primes at most $X$, we have obtained at least $B-r+3l/2-o(s)$ squarefree labels with distinct subset products, using only primes in the list and those in $(X,N]$. The error is uniform in $l$, and in subsequent applications the primes on the list will not be used in any other labels.

## 6. The lower bound at every value of the parameter

Let $a=\min(u,s)$. Among the primes at most $z$, designate $a$ primes as allowed to occur squared. Partition these $a$ primes into triples, apart from at most two leftovers. On each triple take the seven labels in [Raghavan, Theorem 1.4](https://arxiv.org/pdf/2501.02695#page=12). Explicitly, for $p,q,v$ take
$$
            p^2q,\ p^2v,\ p^2,\ qv,\ p^3,\ q^3,\ v^3 .
$$
These have distinct subset products. Indeed, a relation with coefficients $a',b',c',d',e',f',g'\in\{-1,0,1\}$ after cancellation has $a'+d'+3f'=b'+d'+3g'=0$. Thus $f'=g'=0$ and $a'=b'=-d'$. At $p$ one has $2(a'+b'+c')+3e'=0$, forcing $e'=0$ and $c'=2d'$, hence all coefficients vanish. Use both the prime and its square on any leftovers.

Among the $s-a$ remaining primes up to $z$, group consecutive primes in sevens and use the eleven squarefree labels in Section 5. Use just the prime on each of at most six leftovers. All labels used so far are at most $z^3=N$, and distinct prime groups have disjoint supports.

Of the $r-s$ primes in $(z,\sqrt N]$, use the prime and its square for any $u-a$ chosen primes. Pair the remaining ones with large primes and assemble a chain of triangles as in Section 5, including all unused primes in $(\sqrt N,N]$. It loses $O(N^{3/10}+1)=o(s)$ labels uniformly, including when the chain is empty.

The resulting set has $\sigma(A)=u$. Its size is at least
$$
 \begin{aligned}
  &(B-r)+2(u-a)+\tfrac32(r-s-u+a)
       +\tfrac73 a+\tfrac{11}7(s-a)-o(s)\\
  &\qquad = B+\tfrac12(r+u)+\tfrac13a+\tfrac1{14}(s-a)-o(s).
 \end{aligned}
$$
This proves the uniform lower bound, even for exact equality $\sigma(A)=u$.
## 7. Improving the unrestricted coefficient

[Raghavan's Theorem 1.4](https://arxiv.org/pdf/2501.02695#page=12) uses seven labels on three primes at most $z$. We modify one label so that one of the primes can be taken from **above** $z$. Enough such primes are available to pair nearly all the primes below $z$.

Take distinct primes $q,s\le z<p$ with $p^2\max(q,s)\le N$. Use the seven integers
$$
                p^2q,\quad p^2s,\quad p^2,\quad qs,\quad p,\quad q^3,\quad s^3 .
$$
The fifth entry replaces the cube in Raghavan's construction. All seven belong to $[N]$. A putative coincidence of subset products gives coefficients $a,b,c,d,e,f,g\in\{-1,0,1\}$ on this list after cancellation. At $q,s$ the equations imply $f=g=0$ and $a=b=-d$, since $a+d,b+d$ have absolute value at most two and are multiples of three. At $p$ we get $2(a+b+c)+e=0$, forcing $e=0$ and $c=2d$, whence all coefficients vanish.

Fix $0<\delta<1/2$. List all primes at most $(1-\delta)z$ in decreasing order and pair consecutive terms, leaving at most one unpaired. Write $q_i>s_i$ for pair $i$, and let $p_i$ be the $i$-th prime strictly greater than $z$. We claim $p_i^2 q_i\le N$ for every pair once $N$ is sufficiently large in terms of $\delta$.

Put $x=q_i/z$. If $x\le1/4$, the primes in $(z,2z]$ already suffice for all pairs by the prime number theorem. Otherwise $x\in[1/4,1-\delta]$, and uniformly on this compact interval
$$
 \frac{i}{\pi(z)}=\frac{1-\delta-x}{2}+o(1),\qquad
 \frac{\pi(z/\sqrt x)-\pi(z)}{\pi(z)}=x^{-1/2}-1+o(1).
$$
The first formula follows from $\pi((1-\delta)z)-\pi(q_i)=2i-2$. Convexity gives $x^{-1/2}-1\ge(1-x)/2$, leaving a margin of $\delta/2$ over the required proportion. Thus $p_i\le z/\sqrt x=\sqrt{N/q_i}$, as claimed.

Start with every prime at most $N$ and every prime square at most $N$. For each triple $p_i,q_i,s_i$ replace the six original labels by the seven displayed above. The prime supports of these triples are disjoint and no unused prime occurs inside a triple. Unique factorization and the verified local property give distinct subset products. The size is
$$
                B+r+\left\lfloor\frac{\pi((1-\delta)z)}2\right\rfloor .
$$
Letting $\delta$ decrease to zero now gives
$$
 \liminf_{N\to\infty}
 \frac{f_r(N)-\pi(N)-\pi(\sqrt N)}{\pi(N^{1/3})}\ge\frac12 .
 \tag{9}
$$

## 8. Improving the squarefree coefficient

For $u=0$ the lower coefficient can be increased to $37/240$. Use the eleven squarefree labels of Section 5. Write $H=\{0,2,4\}$ and $K=\{1,3,5,6\}$ for the two index classes. Every three-index label uses one member of $H$ and two of $K$. We can therefore use the smaller primes for either class.

Set $a=7/10$ and take $0<\eta<1/10$. In the interval $(az,(1-\eta)z]$ list primes in decreasing order and group consecutive primes in fours for $K$. If the largest prime in one such group is $xz$, request three primes larger than $z$ but at most $x^{-2}z$ for $H$. Separately, among primes at most $az$, group consecutive primes in decreasing order in threes for $H$. If the largest prime in one of these triples is $xz$, request four primes larger than $z$ but at most $x^{-1/2}z$ for $K$. Discard incomplete groups. Both forms of request ensure that every three-index label is at most $N$.

Assign the primes above $z$ in increasing order to requests sorted by increasing upper bound. The total demand is at most $(4/3+o(1))\pi(z)$, so primes through $3z$ suffice in number. To check the upper bounds, fix $1\le y\le3$. By the prime number theorem, the number of requested primes whose upper bounds are at most $yz$, divided by $\pi(z)$, is at most
$$
 D(y)=\frac34(1-\eta-\max(a,y^{-1/2}))_+
        +\frac43(a-y^{-2})_+
$$
up to a uniform $o(1)$. The normalized supply is $y-1+o(1)$. No request occurs for $y<\min((1-\eta)^{-2},a^{-1/2})>1$. When the second term is zero, $D(y)\le(3/8)(y-1)$ by convexity. When it is positive,
$$
 y-1-D(y)\ge
 y-1-\frac34(1-y^{-1/2})-\frac43(a-y^{-2}).
$$
Use
$$
 y^{-1/2}\ge\frac{2}{1+y}\ge\frac{39-9y}{32},
 \qquad y^{-2}\ge\frac43-\frac{16y}{27},
$$
by the arithmetic-geometric mean inequality and tangent lines at $5/3$ and $3/2$, respectively. The last lower bound for $y-1-D(y)$ is at least
$$
          \frac{49}{5760}-\frac{11y}{10368}\ge\frac{23}{4320}.
$$
Thus all requests can be filled for sufficiently large $N$. The assigned primes are at most $3z$, so one- and two-index labels are also at most $N$, and all primes used are below $X=\sqrt N$ for large $N$.

The number of groups is now
$$
       g=\left(\frac{1-\eta-a}{4}+\frac a3+o(1)\right)\pi(z).
$$
Use Section 5 on all remaining primes through $X=\sqrt N$. For the $7g$ primes used in the groups we get $11g$ labels in place of $3(7g)/2$, yielding an additional term $g/2-o(\pi(z))$, so letting $\eta$ tend to zero yields
$$
             \liminf_{N\to\infty}\frac{f_0(N)-B-r/2}{\pi(z)}
                 \ge \frac{1-a}{8}+\frac a6=\frac{37}{240}.
$$

## 9. An arbitrarily small constant in the length bound

We give the promised refinement of Theorem 2. Fix $0<\varepsilon<1$. In the proof of (2) use the same $d=\lceil C_0(R+s)\rceil$ but first truncate excess to $D_0=\lceil Kd\rceil$, where $K$ is a sufficiently large constant depending on $\varepsilon$. If the original excess is below $D_0$, (2) already holds with the new constant. Otherwise, since $d=o(r)$, the truncated graph still has at most $5r$ edges for sufficiently large $N$.

While the current excess $D$ exceeds $d$, discard any components consisting only of degree-two vertices. They have excess zero. Decompose the remaining graph into chains with internal vertices of degree two and endpoints of degree at least three, allowing coincident endpoints. Suppressing all chains preserves excess, and leaves a multigraph of minimum degree at least three. It has at most $2D$ vertices and $3D$ edges by the degree sum. Hence a longest chain contains at least a $1/(3D)$ fraction of the current edges.

Delete this chain and its internal vertices, keeping the endpoints, then prune vertices of degree at most one. Before pruning the excess has dropped by exactly one. Pruning cannot decrease it further. Moreover the new core has no greater excess than the old one, since on either core twice the excess equals the sum of the nonnegative terms $\deg(v)-2$, each of which can only decrease or disappear. This process loses edges at every step and must reach excess $d$. On the way it goes through every intermediate integer excess. Thus the remaining edge count is at most
$$
 5r\prod_{j=d+1}^{D_0}\left(1-\frac1{3j}\right)
 \le 5r\left(\frac{d+1}{D_0+1}\right)^{1/3}\le\varepsilon r
$$
for sufficiently large $K$. Now apply the orientation and divisibility lemmas to that smaller graph. We get (2) with an implied constant depending on $\varepsilon$ if no pair of common size at most $\varepsilon r$ exists. Every subsequent bound in Sections 2–4 remains valid with such constants. In particular the bounded-length cycles used there still occupy $O_\varepsilon(s)=o(r)$ edges altogether. This proves the refinement.
## 10. A uniform interpolation of the two lower coefficients

The two endpoint constructions can be used at the same time. In fact, uniformly for $0\le u\le r$, even with $\sigma(A)=u$ required,
$$
 f_u(N)\ge B+\frac{r+u}{2}
    +\left(\frac{37}{240}+\frac{83}{240}
                    \min\left\{\frac{2u}{3s},1\right\}-o(1)\right)s .
 \tag{10}
$$
This strengthens the elementary uniform construction in Section 6.

Fix $0<\delta<1/2$ and set $Z=(1-\delta)z$, $s'=\pi(Z)$, $c=(1-\delta)^{-1/2}$, and $\lambda=7/10$. Put
$$
                 h=\min(\lfloor u/3\rfloor,\lfloor s'/2\rfloor).
$$
Take the $2h$ largest primes up to $Z$ and group them into consecutive pairs in decreasing order. These are the two smaller primes of the seven-label construction in Section 7. Choose $a\in[0,1]$ so that these are precisely the primes in $(aZ,Z]$. In $(\lambda aZ,aZ]$, group consecutive primes in decreasing order in fours to serve as the index class $K$ of Section 8. Among the primes up to $\lambda aZ$, group consecutive primes in decreasing order in threes to serve as the class $H$. In the latter two intervals leave incomplete groups unused for now.

If $xZ$ is the largest prime in a group, request distinct primes greater than $z$ according to these rules.

| Group | Number requested | Upper bound on each requested prime |
|---|---:|---:|
| Pair, Section 7 | 1 | $cz x^{-1/2}$ |
| Four primes in $K$ | 3 | $cz x^{-2}$ |
| Three primes in $H$ | 4 | $cz x^{-1/2}$ |

The first and third limits ensure that a product of one smaller prime and two requested primes is at most $N$, including a repeated requested prime. The second ensures that a product of two smaller primes and one requested prime is at most $N$, since $c(1-\delta)^2\le1$.

We again assign primes above $z$ in increasing order of the requested upper bounds. The total number needed is at most $4s/3$, so primes up to $3z$ suffice in number. No request has upper bound below $cz$. For $1\le y\le 3/c$ the number with upper bounds at most $cyz$, divided by $s$, is at most $(1-\delta)D_a(y)+o(1)$, where
$$
 D_a(y)=
  \tfrac12(1-\max(a,y^{-2}))
   +\tfrac34(a-\max(\lambda a,y^{-1/2}))_+
   +\tfrac43(\lambda a-y^{-2})_+ .
$$
This follows from the consecutive grouping, with at most one partially counted group per interval. The error is uniform in $a,y$, since $\pi(tz)/\pi(z)=t+o(1)$ uniformly for $0\le t\le3$ by the prime number theorem and monotonicity, first on a fixed fine mesh and then between mesh points.

For each $y\ge1$, write $v=y^{-2}$ and $w=y^{-1/2}$, so $v\le w$. For $a\le v$ we have $D_a(y)=\tfrac12(1-v)$. For $v\le a\le w$ the expression is convex in $a$, being the sum of an affine function and a positive part of an affine function. On $w\le a\le1$ it is nondecreasing. Indeed, where $\lambda a\le w$ the first two terms together have slope $1/4$. Where $\lambda a>w$, we also have $\lambda a>v$, and the total slope is $-1/2+(3/4)(1-\lambda)+(4/3)\lambda>0$. Consequently
$$
         D_a(y)\le\max\{\tfrac12(1-y^{-2}),D_1(y)\}\le y-1.
$$
The first endpoint is bounded by convexity, and the estimate on $D_1(y)$ is precisely the calculation of Section 8 with $\eta=0$. The normalized supply $cy-1+o(1)$ exceeds the required $(1-\delta)(y-1)+o(1)$ by a margin at least $c-1+o(1)$. Thus every request can be filled for all sufficiently large $N$, uniformly in $u$.

Let $g$ be the number of seven-prime groups from Section 8. All primes used so far are at most $3z<\sqrt N$ for large $N$. We have
$$
  7h+11g\ \text{labels on}\ 3h+7g\ \text{primes},
  \qquad \sigma=3h .
$$
Use both a prime and its square on $u-3h$ of the remaining primes below or equal to $\sqrt N$. There is room for this choice. Indeed if $h=\lfloor s'/2\rfloor$ then $g=0$. Otherwise $u=O(s)$, $g=O(s)$, and $s=o(r)$. Use the chain of triangles in Section 5 on all the remaining primes through $\sqrt N$. The sets of prime factors used by different constructions are disjoint. Counting labels yields
$$
 \begin{aligned}
 |A|&\ge 7h+11g+2(u-3h)+(B-r)
        +\tfrac32(r-u-7g)-o(s)\\
    &= B+(r+u)/2+h+g/2-o(s).
 \end{aligned}
$$
The number of small primes left after choosing the ordinary pairs is $s'-2h=\pi(aZ)$. Uniformly in $a$,
$$
 g=\left(\frac{1-\lambda}{4}+\frac{\lambda}{3}\right)(s'-2h)+o(s).
$$
Consequently $h+g/2=(37/240)s'+(83/240)\min(2u/3,s')+o(s)$. As $s'=(1-\delta+o(1))s$, taking $\delta$ arbitrarily small proves (10).
