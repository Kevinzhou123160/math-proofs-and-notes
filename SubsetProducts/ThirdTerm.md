# The order of the third term for distinct subset products

**Kevinzhou123160 · 31 December 2026 · Research manuscript with OpenAI Codex assistance.**

Let $f(N)$ be the maximum size of $A\subseteq[N]$ such that any two different subsets of $A$ have different products, including the empty product.

**Theorem.** As $N\to\infty$,
$$
 f(N)=\pi(N)+\pi(\sqrt N)+\Theta(\pi(N^{1/3})).
 \tag{1}
$$

[Raghavan's paper](https://arxiv.org/abs/2501.02695) answered [Erdős problem 795](https://www.erdosproblems.com/795) with the first two terms and an $O(N^{5/12})$ error. Its Theorem 1.4 gives the lower bound with additional term $\frac13\pi(N^{1/3})-O(1)$. We improve the upper error to the order of that additional term, and give a construction with lower coefficient $1/2-o(1)$ in place of $1/3$. The leading constant in the third term is left undetermined. The prime factor graph is inspired by [Raghavan's method](https://doi.org/10.1007/s10474-025-01578-4). The ingredients below are an asymmetric bipartite representation, a count of orientations with common indegrees, and a localized count of small-prime valuations.

Throughout, $\pi(x)$ denotes the number of primes at most $x$. We use the prime number theorem for the lower construction, while the upper argument needs only Chebyshev’s bounds $\pi(x)\asymp x/\log x$. Put $B=\pi(N), r=\pi(\sqrt N)$ and $z=N^{1/3}$. We prove the following stronger upper bound. For some absolute $C$ and every sufficiently large $N$, if
$$
                 |A|>B+r+C\pi(z), \tag{2}
$$
then there exist two disjoint subsets of $A$ of the same positive even size at most $Cr$ having the same product.

## 1. Counting orientations

Let a loopless multigraph have $n$ vertices, $m$ distinguishable edges, and minimum degree at least two. We claim that some prescribed indegree sequence admits at least
$$
                  (3/\sqrt8)^{2(m-n)} \tag{3}
$$
orientations.

Write $d_v$ for the degrees and $o$ for the number of odd-degree vertices. Pair up the incident edge ends at each vertex, leaving just one unpaired end at each odd-degree vertex. Such pairings decompose the edges into closed trails and $o/2$ open trails. Formally, join the two ends of each edge, and also join the ends paired at any vertex. The resulting components on the set of ends are cycles and paths. Orient each component consistently in either direction. The original orientation so obtained has indegrees $\lfloor d_v/2\rfloor$ or $\lceil d_v/2\rceil$ everywhere.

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
Here $b(2)=1$. For $d=2a\ge2$ the ratio $b(d+1)/b(d)$ is $(2a+1)/(\sqrt2(a+1))\ge3/\sqrt8$, while for odd $d$ it equals $\sqrt2$. Thus $b(d)\ge(3/\sqrt8)^{d-2}$, which proves (3).

## 2. A bipartite graph with few vertices

Use one left vertex for each prime $z<p\le N$ and one right vertex for each prime $z<p\le\sqrt N$. Also use a vertex of weight 1 on each side. For every $a\in A$, take its prime factors exceeding $z$, counted with multiplicity, and pad with ones to get two numbers. There are at most two such prime factors. Put the larger number on the left and the smaller on the right, and join the corresponding vertices by an edge labeled $a$. This is always possible since the smaller factor is at most $\sqrt N$. Equal factors correspond to two distinct copies of a vertex. Parallel edges are allowed and their labels distinguish them.

The graph has at most $B+r+2$ vertices. Repeatedly remove vertices of degree zero or one, together with their incident edges. Let $n,m$ be the remaining vertex and edge counts, and write $D=m-n$. Then
$$
             D\ge |A|-B-r-2 . \tag{4}
$$
For the proof of (2) we may assume $D>0$. In particular the remaining graph has minimum degree at least two. For every subset $S$ of its vertices we have
$$
             \sum_{v\in S}d_v\le 2|S|+2D, \tag{5}
$$
since the sum of all excess degrees $d_v-2$ is $2D$ and each is nonnegative.

Use (3) and take the orientations with a fixed indegree sequence. For each orientation select exactly the edges directed from left to right. This selection determines the orientation. All these selections have the same degree at every vertex, since on the left one takes outdegrees and on the right indegrees. Hence they have the same cardinality and their products have identical valuations at every prime $p>z$, including when a prime occurs on both sides.

For a selection $S$ record the valuations of its product at all primes $q\le z$.

## 3. The number of small-prime records

Set $L=z/\log N$, so $\pi(z)\asymp L$. The primes $q\le\sqrt z$ contribute at most
$$
        (1+N\log_2 N)^{\pi(\sqrt z)}=\exp(o(L))
$$
records, since the product contains at most $N$ factors from $[N]$.

For integers $j\ge0$, let
$$
  I_j=(z/2^{j+1},z/2^j]\cap(\sqrt z,z].
$$
The number $s_j$ of primes in $I_j$ is $O(2^{-j}L)$ by the elementary prime counting bound, since $\log(\sqrt z)=(\log N)/6$.

If an edge label is divisible by a prime $q\in I_j$, it either meets a vertex of weight 1 or has two prime endpoints $p,p'>z$. In the latter case $pp'q\le N=z^3$, so both $p,p'\le 2^{j+1}z$. The total number of vertices of weight at most $2^{j+1}z$, including the two extra vertices, is $O(2^jL)$, again by the prime counting bound. By (5) the number of edges whose labels can contribute to this interval is $O(2^jL+D)$. Each label has at most six prime factors greater than $\sqrt z=N^{1/6}$, counting multiplicity. The sum of the nonnegative exponents in a record restricted to $I_j$ is therefore at most $M_j=O(2^jL+D)$.

By stars and bars the number of possibilities on that interval is at most $\binom{M_j+s_j}{s_j}$. Its logarithm is at most
$$
 s_j\log\bigl(e(1+M_j/s_j)\bigr)
 \ll 2^{-j}L\bigl(1+j+\log(1+D/L)\bigr), \tag{6}
$$
with zero contribution for $s_j=0$. The last estimate uses that $u\log(e(1+v/u))$ increases in both $u,v>0$, so upper bounds may be substituted for both parameters. Summing the geometric series shows that the logarithm of the total number of records is
$$
                O\bigl(L(1+\log(1+D/L))\bigr). \tag{7}
$$

## 4. Getting a relation of even order

Since $(1+\log(1+x))/x\to0$, (3) and (7) show that if $D\ge C_0L$ for a sufficiently large absolute $C_0$, some valuation record has more than $m+1$ selections. Here $\log(m+1)=O(\log N)=o(L)$. They all have the same size and product.

Among any $t>m+1$ distinct equal-size subsets of an $m$-element set there are two, $S,T$, for which $|S\setminus T|$ is even. If every such difference were odd, the binary Gram matrix of the $t$ incidence vectors would have diagonal entries equal to the common size modulo two, and off-diagonal entries equal to the opposite bit. It would equal the identity or the sum of the identity and the all-ones matrix, of rank at least $t-1>m$, an impossibility. Thus $S\setminus T,T\setminus S$ have the same positive even cardinality and equal products.

To bound the size of the relation, assume (2) with sufficiently large fixed $C$, so that (4) ensures $D\ge C_0L$. If $D$ is exceptionally large we can delete edges one by one and recompute the 2-core until its excess drops to $\lceil C_0L\rceil$. A single edge deletion lowers excess by one, and subsequent removal of vertices of degree at most one never decreases it further. At the end of a process deleting every edge the excess is zero, so the desired value is attained.

In the final bipartite core every left vertex has degree at least two, so the number of left vertices is at most $m/2$. There are at most $r+1$ right vertices. Consequently
$$
      m=n+D\le m/2+r+1+\lceil C_0L\rceil,\qquad m=O(r).
$$
All orientation and valuation estimates apply to this core. A quantitative refinement of this length estimate is given in the [short-relation supplement](ShortRelation.md). This proves the stronger assertion (2) after enlarging $C$ to cover the length bound, and hence the upper bound in (1).

## 5. Raising the lower coefficient from one third to one half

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
 \frac{f(N)-\pi(N)-\pi(\sqrt N)}{\pi(N^{1/3})}\ge\frac12 .
 \tag{8}
$$
This proves the lower side of (1) and improves the coefficient in the earlier construction.

The upper proof applies even when one merely excludes disjoint equal-product pairs of equal, even size up to $C\pi(\sqrt N)$. It does not determine the sharp third coefficient or solve the fixed-order problem [Erdős 425(ii)](https://www.erdosproblems.com/425).
