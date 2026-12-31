# A complementary elementary upper bound for totient heights

This note is independent of the prime formulas in [the main argument](Shapiro.md). We retain its notation. In particular $F$ is completely additive with $F(2)=1$ and $F(p)=F(p-1)$ for every odd prime. We have $F(n)\le H(n)\le F(n)+1$.

**Proposition.** Put $z=17\cdot 2^{31}$ and $t=z/2^{36}=17/32$. Then

$$
\sum_{n\ge1}\frac{z^{F(n)}}{n^{36}}\le\frac{112}{45}.
$$

As a consequence,

$$
\limsup_{N\to\infty}\frac{\sum_{n\le N}H(n)}{N\log N}
\le\frac{35}{\log z}<\frac1{\log 2}.
$$

**Proof.** Set $v(n)=z^{F(n)}n^{-36}$ and $V(N)=\sum_{n\le N,\,n\text{ odd}}v(n)$, with $V(0)=0$. The function $v$ is completely multiplicative, with $v(2)=t$. Write every odd prime uniquely as $p=2^k m+1$, where $k\ge1$ and $m$ is odd. Then

$$
v(p)=\left(\frac{2^k m}{2^k m+1}\right)^{36}t^k v(m).
$$

We show $V(N)<K=7/6$ by strong induction for $N\ge1$. Assume the bound at all nonnegative integers smaller than $N$, and split the sum over odd primes $p\le N$ into three classes.

1. If $m=1$, then $k$ is a power of two. Indeed, an odd factor $d>1$ of $k$ would make $2^{k/d}+1$ a proper divisor of $2^k+1$. All these exponents except $1,2,4$ are multiples of $8$. The contribution is at most
   $$
   t(2/3)^{36}+t^2(4/5)^{36}+t^4(16/17)^{36}
   +\frac{t^8}{1-t^8}<\frac{33}{2000}.
   $$
   The first two terms together are less than $1/1000$, the third is less than $9/1000$, and the fourth is less than $13/2000$.
2. If $3\mid m$, writing $m=3u$ gives $u\le N/6$. Summing over all exponents gives an upper bound
   $$
   \frac{t}{1-t}\,v(3)V(\lfloor N/6\rfloor)
   \le \frac{t}{1-t}\, t(2/3)^{36}K<\frac1{1000}.
   $$
3. If $m>1$ and $3\nmid m$, then $p>3$. Since $2\equiv-1\bmod 3$, one parity of $k$ is forbidden for each such $m$. The sum of $t^k$ over the other parity is at most $t/(1-t^2)<3/4$. For $N\ge 2$ the sum of the weights $v(m)$ over eligible $m$ is at most $V(\lfloor N/2\rfloor)-1<K-1$. For $N=1$ it vanishes. This class therefore contributes less than $1/8$.

Combining the classes,

$$
\sum_{\substack{p\le N\\p\text{ odd prime}}} v(p)
<\frac{33}{2000}+\frac1{1000}+\frac18
=\frac{57}{400}<\frac17.
$$

Every odd integer exceeding $1$ has an odd prime factor. Hence

$$
V(N)\le1+\sum_{\substack{p\le N\\p\text{ odd prime}}}v(p)V(\lfloor N/p\rfloor)
< 1+\frac{K}{7}=K.
$$

This closes the induction. Restoring powers of $2$ gives $\sum_{n\ge1}v(n)\le K/(1-t)=112/45$.

The arithmetic–geometric mean inequality yields
$$
(\log z)\sum_{n\le N}F(n)-36\log(N!)\le N\log(112/45)-N\log N.
$$
Using $H(n)\le F(n)+1$ and $\log(N!)\le N\log N$ proves the upper bound. It is strict relative to $1/\log2$ because $z>2^{35}$. $\square$

In particular, for $35/\log z<a\le36/\log z$,

$$
\#\{n\le N:H(n)\ge a\log n\}
\le \frac{112z}{45}N^{36-a\log z}=o(N).
$$

Indeed, every integer counted has $v(n)\ge n^{a\log z-36}/z\ge N^{a\log z-36}/z$. Combining both elementary estimates with the normal-order theorem cited in the main argument places the constant $b$ in the interval

$$
\left[\frac6{\log400}-1,\frac{35}{\log(17\cdot2^{31})}-1\right].
$$
