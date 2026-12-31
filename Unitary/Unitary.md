# A subpower bound for the iterates of the unitary totient

Kevinzhou123160 · 31 December 2026

**Abstract.** Let $R^*(n)$ count the iterations of the unitary totient required to
reach $1$. We prove the estimate $R^*(n)=o(n^\epsilon)$ for every
$\epsilon>0$ suggested by Erdős and Subbarao in 1972. More precisely,
$\log R^*(n)\le(\sqrt{2}+o(1))(\log n)^{3/4}(\log\log n)^{1/4}$.
The proof counts the distinct prime divisors occurring along one
trajectory. To describe a large prime we start from its latest ancestor
with an input from a small prime, and bound the information needed to
recover the intermediate exponents. The argument extends to a class of
decreasing multiplicative functions.

## 1. The question

The unitary totient is the multiplicative function

$$
\varphi^*(n)=\prod_{p^a\parallel n}(p^a-1),
  \qquad R^*(n)=\min\{j\ge0:(\varphi^*)^{\circ j}(n)=1\}.
$$

Here $p^a\parallel n$ means $a\ge1$ and $a=\nu_p(n)$, and the zeroth
iterate is the identity. We have $R^*(1)=0$. In
[Erdős and Subbarao (1972), p. 125](https://www.math.ualberta.ca/~subbarao/documents/Subbarao1.pdf#page=7), the authors suggested that $R^*(n)=o(n^\epsilon)$
for every $\epsilon>0$. Lal [(1974)](https://doi.org/10.1090/S0025-5718-1974-0335419-3) tabulated data through $10^5$.
The height sequence is [OEIS A049865](https://oeis.org/A049865).
We prove the proposed estimate under the following general hypotheses.

**Theorem 1.** Let $f$ be a multiplicative function taking positive integer values, with

$$
f(p^a)<p^a\quad\text{for every prime power }p^a,\qquad
  2\mid f(p^a)\quad\text{if }p\text{ is odd}.
\tag{1}
$$

Put $R_f(n)=\min\{j\ge0:f^{\circ j}(n)=1\}$ and $L=\log X$. Then

$$
\log\max_{1\le n\le X}R_f(n)
 \le (\sqrt{2}+o(1))\,L^{3/4}(\log L)^{1/4}\qquad (X\to\infty),
\tag{2}
$$

uniformly in $f$. In particular $R^*(n)=o(n^\epsilon)$ for each
$\epsilon>0$.

We use natural logarithms unless a base is displayed.
Fix $n\le X$ and set $n_j=f^{\circ j}(n)$ for $0\le j\le R_f(n)$.
By (1), every step before the first $1$ strictly decreases
the integer. A small full prime power $p^a\parallel n_j$ forces a definite
relative decrease. To treat the other steps, which can be much shorter,
we count the possible prime bases along this particular trajectory.

## 2. Counting the prime bases

**Lemma 2.** For $2\le Y\le X$, put $B=\lceil\log_2 X\rceil$ and
$K=\lfloor L/\log Y\rfloor$. The number of distinct primes dividing
at least one $n_j$ is at most

$$
P=Y+(B+YB^2)B(B+1)\binom{B+2K}{K}^{\!2}.
\tag{3}
$$

**Proof.** Draw a row for each $n_j$. Its vertices are the primes $p>Y$ dividing
$n_j$. Write $a_j(p)=\nu_p(n_j)$ and attach the full power $p^{a_j(p)}$
to the vertex. A prime in two different rows gives two distinct
vertices. Draw an edge from $p$ in row $j$ to $q$ in row $j+1$ if
$q\mid f(p^{a_j(p)})$. Give this edge weight

$$
w_j(p,q)=q^{\nu_q(f(p^{a_j(p)}))}.
$$

Every weight exceeds $Y$. At each $p$ the product of outgoing weights
divides the odd part of $f(p^{a_j(p)})$ and is thus at most
$p^{a_j(p)}/2$ by (1).

Mark every vertex of row $0$. Mark a vertex $q$ in a later row $j$ if
$q\mid f(p^a)$ for some $p^a\parallel n_{j-1}$ with $p\le Y$.
A marked vertex can also have incoming edges. At an unmarked vertex
multiplicativity implies that the product of all incoming weights
equals its full power. In particular it has a predecessor.

**Ancestors.**
Fix a vertex $z$ in row $t$.
Let $A_j$ be the vertices in row $j$ having a directed path to $z$,
allowing paths of length zero. Some ancestor is marked, by tracing
predecessors back as necessary. Choose a marked ancestor $r\in A_s$
with $s$ maximal. Then $A_t=\{z\}$ and all $A_j$ for $s\le j\le t$
are nonempty. For $s\le j<t$ all vertices of $A_{j+1}$ are unmarked,
with all their predecessors in $A_j$.

For a subset $S$ in row $j$ put $M(S)=\prod_{p\in S}p^{a_j(p)}$,
with empty product $1$. Let $e_j$ count edges from $A_j$ to the
complement of $A_{j+1}$ in row $j+1$. Multiplying the weights from
$A_j$ gives

$$
M(A_{j+1})Y^{e_j}\le 2^{-|A_j|}M(A_j)
  \qquad(s\le j<t).
\tag{4}
$$

Indeed, the edges entering $A_{j+1}$ account for the entire first
factor on the left, and each other edge accounts for at least $Y$.
Since $M(A_s)\le X$, multiplication of (4) yields

$$
t-s\le\sum_{j=s}^{t-1}|A_j|\le B,\qquad
  \sum_{j=s}^{t-1}e_j\le K.
\tag{5}
$$

**Descendants of the chosen ancestor.**
Let $D_j\subseteq A_j$ consist of the vertices reachable from $r$,
and set $U_j=A_j\setminus D_j$. Every edge into $U_{j+1}$ comes from
$U_j$, since a predecessor in $D_j$ would make the endpoint reachable
from $r$. For $q\in D_{j+1}$ put

$$
c_j(q)=\sum_{p\in U_j}\nu_q(f(p^{a_j(p)})),\qquad
 c_j=\sum_{q\in D_{j+1}} c_j(q).
$$

The outgoing weights from $U_j$ account for $M(U_{j+1})$ and for all
the powers $q^{c_j(q)}$. Thus

$$
M(U_{j+1})Y^{c_j}\le M(U_j),\qquad
  \sum_{j=s}^{t-1}c_j\le K.
\tag{6}
$$

**Recovery of the endpoint.**
The starting base $r$ divides $n$ or one of the integers

$$
f(p^a),\qquad p\le Y,\quad 1\le a\le B,\quad p^a\le X.
$$

Each such integer has at most $B$ different prime divisors. Since $n$
is fixed, this gives at most $B+YB^2$ choices for $r$. Record its full
exponent, at most $B$, and the length $t-s$, at most $B$. Relative
times suffice, because $f$ is fixed.

Starting at $D_s=\{r\}$, suppose the full powers in $D_j$ are known.
Form the increasing list of prime bases $q>Y$ dividing

$$
T_j=\prod_{p\in D_j}f(p^{a_j(p)}).
$$

Each vertex in $D_{j+1}$ has a predecessor in $D_j$, by following a
path from $r$ to it and then to $z$. Every extra base in the list
lies outside $A_{j+1}$, and uses at least one of the $e_j$ edges.
For each position in this list record two nonnegative integers.
The first is $1$ for an extra base, $0$ otherwise. The second is
$0$ for an extra base and $c_j(q)$ otherwise. Delete the extra bases.
At each retained $q$ the full exponent is exactly
$\nu_q(T_j)+c_j(q)$, since no input from a small prime is possible
there. This recovers the full powers in $D_{j+1}$.

Concatenate the lists of positions in order of increasing $j$. Their
total length is at most

$$
\sum_{j=s}^{t-1}\bigl(|D_{j+1}|+e_j\bigr)
 \le B+K,
$$

using (5) and $|A_t|=1\le |A_s|$. Pad the two records
with zeros to length $B+K$. Each has sum at most $K$ by
(5) and (6), hence at most
$\binom{B+2K}{K}$ possibilities by stars and bars.
No separators are needed. At each step $T_j$ determines the current
list length before the next entries are read. Thus the data uniquely
recover $D_t=\{z\}$, including when $s=t$. Counting the data and
adding at most $Y$ small primes proves (3).
$\square$

**Example.**
Both kinds of records can be necessary in the same step. With
$f=\varphi^*$ and $Y=2$, consider

$$
n_0=736=2^5\cdot23,\quad n_1=682=2\cdot11\cdot31,\quad
 n_2=300=2^2\cdot3\cdot5^2.
$$

For the endpoint $z=5$ in row $2$, the latest marked ancestor is
$r=31$ in row $1$, coming from $2^5-1$. Here $A_1=\{11,31\}$,
$D_1=\{31\}$ and $U_1=\{11\}$. The list for $T_1=30$ is $(3,5)$.
The first record $(1,0)$ removes $3$, while the second $(0,1)$
raises the exponent of $5$ from $1$ to $2$ because $11-1=2\cdot5$.

## 3. Counting the steps

**Proof of Theorem 1.** Fix $2\le Z\le X$. If $n_j>1$ has a full prime power
$p^a\parallel n_j$ with $p^a\le Z$, then

$$
\log n_j-\log n_{j+1}
 \ge -\log(1-1/Z)\ge 1/Z.
$$

This follows from $f(p^a)\le p^a-1$ and multiplicativity.
Summing the logarithmic decreases gives at most $ZL$ such steps.

Every other $n_j>1$ has at most $\lfloor L/\log Z\rfloor$ distinct
prime divisors. By Lemma 2 each comes from a fixed list
of length at most $P$ along this trajectory and has exponent at most
$B$. Recording these pairs in increasing order of prime base and padding
with blanks, we obtain, by strict decrease,

$$
R_f(n)\le ZL+(1+PB)^{\lfloor L/\log Z\rfloor}.
\tag{7}
$$

For large $X$ set

$$
\log Y=\sqrt{L\log L},\qquad
  \log Z=\sqrt{2}\,L^{3/4}(\log L)^{1/4}.
$$

Now $K\sim\sqrt{L/\log L}$ and $B\sim L/\log 2$, so

$$
\log\binom{B+2K}{K}
 \le K\log\frac{\mathrm e(B+2K)}{K}
 \le \left(\tfrac12+o(1)\right)\sqrt{L\log L}.
$$

It follows from (3) that
$\log(1+PB)\le(2+o(1))\sqrt{L\log L}$. Substitution into
(7) gives (2). Taking $f=\varphi^*$ and $X=n$
proves the assertion for $R^*$ because $L^{3/4}(\log L)^{1/4}=o(L)$.
$\square$

## 4. The least integer of a given height

The bound also gives a superpolynomial lower estimate for the least
member of each height class, an extremal quantity considered in
[Lal (1974)](https://doi.org/10.1090/S0025-5718-1974-0335419-3).

**Corollary 3.** Let $m_k$ be the least integer with $R^*(m_k)=k$
([OEIS A003271](https://oeis.org/A003271)). Then

$$
\liminf_{k\to\infty}
 \frac{\log m_k\,(\log\log k)^{1/3}}{(\log k)^{4/3}}
 \ge \left(\frac{3}{16}\right)^{1/3}.
$$

**Proof.** Every value of $\varphi^*$ has finitely many preimages, since each
$p^a\parallel n$ satisfies $p^a\le \varphi^*(n)+1$. Thus bounded heights
occur only finitely often, and all heights occur because iteration
decreases the height by one. Write $u=\log k$ and $v=\log m_k$.
Theorem 1 gives $u^4\le (4+o(1))v^3\log v$. If
$v\ge u^{4/3}$ the desired lower bound follows at once. Otherwise
$\log v\le(4/3)\log u$, giving the stated constant.
$\square$

The separate question in [Erdős and Subbarao (1972), p. 125](https://www.math.ualberta.ca/~subbarao/documents/Subbarao1.pdf#page=7) of whether some fixed $c>0$ gives
$R^*(n)<c\log n$ for infinitely many $n$ remains outside this argument.
