# A uniform length refinement for equal subset products

This note strengthens Theorem 2 of [PrimeProducts](PrimeProducts.md) using the [small subgraph lemma](ShortRelation.md). All constants below are absolute. Use the notation $B=\pi(N)$, $r=\pi(\sqrt N)$, $z=N^{1/3}$, $s=\pi(z)$ and $\sigma(A)=\#\{p:p^2\mid a\text{ for some }a\in A\}$.

**Theorem.** There exist constants $C_1,C_2>0$ such that for all sufficiently large $N$, all real $h$ with

$$
                       C_1s\log N\le h\le r,
$$

and every $A\subseteq [N]$ with

$$
 |A|> B+\frac{r+\sigma(A)}2
          +C_2 s\,\frac rh\log\frac{2r}h ,
 \tag{1}
$$

each prime power $2\le Q\le s/\log N$ admits disjoint $S,T\subseteq A$ with

$$
 0< |S|=|T|\le h,\qquad Q\mid |S|,\qquad
 \prod_{a\in S}a=\prod_{a\in T}a.
$$

In particular, for any fixed $\eta>0$, an excess of $\eta r$ over $B+(r+\sigma(A))/2$ forces a relation of common size $O_\eta(N^{1/3})$ for each such $Q$.

## 1. Local control of the remainder records

Fix $Q$ and assume there is no such relation of common size at most $h$. Use the graph in Section 2 of PrimeProducts, with two largest factors of each label as endpoints. Write $a^\circ$ for the remainder after dividing out those factors. Define

$$
 R_h=\max_{\mathcal C\subseteq A,\ |\mathcal C|\le h}
        \log\#\left\{\prod_{a\in S}a^\circ:S\subseteq\mathcal C\right\}.
$$

We claim

$$
                            R_h=O(s) .\tag{2}
$$

For any such $\mathcal C$, and $z\le X\le N$, restrict to its labels whose prime factors are at most $X$. Make this graph bipartite by splitting all vertices, with at most $2\pi(X)+4$ vertices after splitting. If its excess were at least $\lceil30(R_h+s)\rceil$, prune vertices of degree at most one and use the orientation lemma to produce at least

$$
 \exp\big(30(R_h+s)\log(9/8)\big)>\exp(R_h+2s)
$$

distinct edge selections with the same degree at each vertex. Dividing by the number of possible remainder products leaves more than $\exp(2s)\ge (N+1)^{Q-1}$ selections with the same cardinality and same product. The divisibility lemma and cancellation give the forbidden pair, since the entire original family $\mathcal C$ has at most $h$ labels. Thus

$$
 \#\{a\in\mathcal C : p\mid a\Rightarrow p\le X\}
      \le 2\pi(X)+O(R_h+s).
$$

The dyadic argument of Section 2 now works within each $\mathcal C$. In detail, primes at most $\sqrt z$ contribute $o(s)$ to the logarithm. For the other primes in $(z/2^{j+1},z/2^j]$, any contributing label has all prime factors at most $4^{j+1}z$. Consequently there are at most $O(4^js+R_h)$ such labels. Their total number of prime factors above $\sqrt z$, with multiplicity, is of the same order or smaller. On $O(2^{-j}s)$ prime coordinates the logarithmic record count is thus at most

$$
 O(2^{-j}s(1+j+\log(1+R_h/s))).
$$

Sum over $j$ and take the maximum over $\mathcal C$ to get $R_h\ll s(1+\log(1+R_h/s))$, proving (2). In particular the constants here do not depend on $h$.

## 2. Replacing the split-graph excess estimate

Set $d=\lceil30(R_h+s)\rceil$, $v=r/h\ge1$, and

$$
                  E=\lceil Kd v\log(2v)\rceil ,
$$

where $K$ is a sufficiently large absolute constant chosen below. If $C_1$ is chosen sufficiently large after $K$, then $2d\le E\le r$. Indeed $d\le C_3s$ by (2), while $\log(2v)\le\log N$ for large $N$ and $h\ge C_1s\log N$.

For any subgraph made bipartite by splitting some vertices into two copies without copying edges, assume its excess is at least $E$. Prune leaves and isolated vertices, then repeatedly delete one edge and prune again until the excess is exactly $E$. This stopping value is reached because the excess decreases by at most one per step. The remaining graph has $m'\le 2(2(r+2)+E)\le7r$ edges for large $N$, since the large vertices are independent and have minimum degree at least two.

By the small subgraph lemma there is a subgraph of minimum degree at least two with excess at least $d$ and at most

$$
 C_4\,m'\,\frac dE\log\frac{2E}d
 \ \le\ \frac{7 C_4}K\frac{\log(4Kv\log(2v))}{\log(2v)} h
 \ \le\ \frac{7 C_4}K
       \left(2+\frac{\log(4K)}{\log 2}\right)h
$$

edges. Here $C_4$ is absolute, and $K$ can be chosen to make the last quantity at most $h$. Applying the two counting lemmas to this subgraph with the local remainder bound gives a contradiction as in Section 1. We conclude that every split bipartite subgraph satisfies

$$
                   m\le n+O(sv\log(2v)). \tag{3}
$$

## 3. Completion

There are only $O(s)$ edge-disjoint cycles of lengths two or four, allowing a pair of loops at one vertex as a two-edge cycle. Otherwise take $\lceil C_5s\rceil$ such cycles with $C_5$ sufficiently large in terms of the constant in (2). The total number of edges is at most $4\lceil C_5s\rceil\le h$ for large $N$. Alternating selections and the local record bound then contradict the divisibility lemma. Consequently deleting $O(s)$ edges suffices to remove parallel copies.

Apply Sections 3–4 of PrimeProducts with $O(sv\log(2v))$ in place of $O(s)$ in all error terms. This is legitimate because $v\log(2v)\ge\log2$, the bounded-cycle estimates just proved are stronger than required, and (3) is the split-graph bound used throughout those sections. The result is

$$
             |A|\le B+(r+\sigma(A))/2+O(sv\log(2v)),
$$

contrary to (1) with $C_2$ sufficiently large. For the final assertion take $h=C_6 s\log N$ with $C_6\ge C_1$ and $C_6> C_2/\eta$. Then $C_2sv\log(2v)<\eta r$ and $h=O_\eta(N^{1/3})$ by Chebyshev's estimates. $\square$
