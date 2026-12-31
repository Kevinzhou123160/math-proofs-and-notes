# Strict bounds for the normal order of totient height

Kevinzhou123160 · 31 December 2026

[Lean proof of both asymptotics](Lean/BalBhatnagar.lean) · [External dependencies and replay](Lean/README.md) · [Axiom report](Lean/full-verified.txt)

**Abstract**

Let $H(n)$ count the iterations of Euler's totient function required to
reach $1$. Two elementary weighted sums show that any normal-order
constant for $H(n)/\log n$ lies between $6/\log400$ and
$35/\log(17\cdot2^{31})$. These bounds exclude both values proposed
by Erdős and Subbarao in 1972. Together with the recent normal-order
theorem of Plasma AI they yield the two prime asymptotics proposed
by Bal and Bhatnagar, with a unique common constant in $(0,1)$.
The weighted sums also give exponential bounds for individual classes
of the completely additive modification of $H$.

## 1. The endpoint question

For $n\ge1$ put

$$
H(n)=\min\{j\ge0:\varphi^{\circ j}(n)=1\},
 \qquad S(N)=\sum_{n=1}^{N}H(n).
$$

Here $\varphi$ is Euler's totient, $\varphi^{\circ0}$ is the identity,
$H(1)=0$, and $S(0)=0$. All logarithms are natural.
Pillai's extremal bounds [[6]](https://doi.org/10.1090/S0002-9904-1929-04800-6) give, for $n\ge2$,

$$
\left\lfloor\frac{\log n-\log2}{\log3}\right\rfloor+1\le H(n)\le\left\lfloor\frac{\log n}{\log2}\right\rfloor+1.
$$

Both endpoint slopes occur along infinite sequences. Indeed,
$H(2^k)=k$ and $H(2\cdot3^k)=k+1$.
Erdős and Subbarao [[4, p. 125, question (ii)]](https://www.math.ualberta.ca/~subbarao/documents/Subbarao1.pdf#page=7) asked whether
$H(n)/\log n$ tends to a constant for almost all $n$, and whether
such a constant is one of these endpoints. Plasma AI [[7, Theorem 1.1]](https://github.com/plasma-ai/erdos-408/blob/4ea44bf911f8668aec10ec25c4b309e8ed476666/paper/totient_iterates.tex)
has established existence. Our first theorem answers the endpoint
question independently of that existence result.

**Theorem 1.** Put

$$
Z=17\cdot 2^{31},\qquad \lambda_{-}=\frac6{\log400},
 \qquad \lambda_{+}=\frac{35}{\log Z}.
$$

Then

$$
\lambda_{-}\le\liminf_{N\to\infty}\frac{S(N)}{N\log N}
 \le\limsup_{N\to\infty}\frac{S(N)}{N\log N}\le\lambda_{+}.
$$

For every $\epsilon>0$ there is a $\delta>0$ such that, with
$2\le n\le N$, all but $O_\epsilon(N^{1-\delta})$ integers satisfy

$$
\lambda_{-}-\epsilon< H(n)/\log n <\lambda_{+}+\epsilon.
$$

Consequently any limit on a set of natural density one belongs to
$[\lambda_{-},\lambda_{+}]$, an interval strictly inside $(1/\log3,1/\log2)$.

The endpoints of our interval are approximately $1.001425$ and
$1.439099$. We use $\lambda_{-}>1$ in the prime asymptotics below.

## 2. Two elementary weighted sums

Use the completely additive function $F$ of Erdős, Granville,
Pomerance and Spiro [[3, p. 166]](https://math.dartmouth.edu/~carlp/iterate.pdf), determined by

$$
F(1)=0,\qquad F(2)=1,\qquad F(p)=F(p-1)\quad(p>2\text{ prime}).
$$

These rules are recursive in the size of the argument. From
$\varphi(n)=\prod_{p^a\parallel n} p^{a-1}(p-1)$ we obtain
$F(\varphi(n))=F(n)-\mathbf{1}_{2\mid n}$. Since $\varphi(n)$ is even for
$n>2$, this gives

$$
F(n)=H(n)-\mathbf{1}_{\{n>1,\ n\ \mathrm{odd}\}}.
$$

We exploit the complete multiplicativity of both

$$
w(n)=\frac{n^5}{400^{F(n)}},\qquad v(n)=\frac{Z^{F(n)}}{n^{36}}.
$$

**Lemma 2.** $\sum_{n\ge1} w(n)\le6$.

*Proof.* Write $W(N)=\sum_{n\le N}w(n)$. At the primes $2,3,5,7,11,13,17,19$
the respective values of $F$ are $1,1,2,2,3,3,4,3$. We have

$$
\frac{1}{(1-w(2))(1-w(3))}=\frac{10000}{3611}<\frac{14}{5}.
$$

The six remaining weights are less than $20,106,3,6,1,39$ thousandths,
respectively. Their sum is less than $1/5$. Applying
$\prod_i(1-u_i)\ge1-\sum_i u_i$ for $0\le u_i\le1$ shows that
the total weight of the integers with all prime factors at most $19$ is

$$
\prod_{p\le19}(1-w(p))^{-1}<\frac{14}{5}\cdot\frac{5}{4}=\frac72.
$$

Also $W(9)\ge w(1)+w(2)+w(3)+w(9)=329049/160000>2$.

For a prime $p>19$, set $m=(p-1)/2$. We have $m\ge10$ and

$$
w(p)=\left(\frac p{p-1}\right)^5w(2)w(m)
 \le\frac{2}{25}\left(\frac{21}{20}\right)^5 w(m)<\frac{5}{48}w(m).
$$

We prove $W(N)<6$ by strong induction. The estimate for small prime
factors settles $N\le20$. For $N>20$, distinct primes give distinct
$m\le\lfloor N/2\rfloor$, so

$$
\sum_{19<p\le N}w(p)
 \le\frac5{48}\bigl(W(\lfloor N/2\rfloor)-W(9)\bigr)<\frac5{12}.
$$

Every integer outside the first estimate has a prime factor $p>19$.
Counting it once for each such prime factor gives an upper bound by
positivity. Hence

$$
W(N)\le\frac72+\sum_{19<p\le N}w(p)W(\lfloor N/p\rfloor)
 <\frac72+6\cdot\frac5{12}=6.
$$

The partial sums increase, proving the lemma. □

**Lemma 3.** $\sum_{n\ge1} v(n)\le112/45$.

*Proof.* Let $t=v(2)=17/32$, $K=7/6$, and
$V(N)=\sum_{m\le N,\ m\ {\text{odd}}}v(m)$.
We prove $V(N)\le K$ by strong induction, starting with $V(0)=0$.
Write each odd prime $p\le N$ uniquely as $p=2^k m+1$, with $k\ge1$
and $m$ odd. Thus $m\le\lfloor N/2\rfloor$ and

$$
v(p)=\left(\frac{2^km}{2^km+1}\right)^{36}t^kv(m).
$$

We bound the weight of these primes in three classes.

*The case $m=1$.*
For $k\le10$, primality of $2^k+1$ requires $k\in\{1,2,4,8\}$.
Indeed, if $k=ad$ with $d>1$ odd, then $2^a+1$ is a proper divisor.
The total contribution is at most

$$
\sum_{k\in\{1,2,4,8\}}\frac{Z^k}{(2^k+1)^{36}}
   +\frac{t^{11}}{1-t}
 \le\frac{147}{10000}+\frac{23}{10000}=\frac{17}{1000}.
$$

These finite inequalities follow by clearing denominators.

*The case $3\mid m$.*
Writing $m=3u$ and summing over all exponents bounds this part by

$$
\frac{t}{1-t}\,v(3)V(\lfloor N/6\rfloor)
 \le 2 v(3) K<\frac{1}{2000},
$$

since $v(3)=Z/3^{36}<10^{-6}$.

*The case $m>1$ and $3\nmid m$.*
As $2\equiv-1\bmod3$, one parity of $k$ makes $2^km+1$ divisible
by $3$, and the candidate exceeds $3$. Thus the sum of $t^k$ over
admissible exponents at fixed $m$ is at most $t/(1-t^2)<3/4$.
For $N\ge2$ the weights $v(m)$ in this class sum to at most
$V(\lfloor N/2\rfloor)-1\le K-1$. For $N=1$ the class is empty.
This part contributes at most $(3/4)(K-1)=1/8$.

Together these bounds give

$$
\sum_{2<p\le N}v(p)
 \le\frac{17}{1000}+\frac1{2000}+\frac18
 =\frac{57}{400}<\frac17.
$$

Every odd integer exceeding $1$ has an odd prime factor. Therefore

$$
V(N)\le 1+\sum_{2<p\le N}v(p)V(\lfloor N/p\rfloor)
 \le 1+\frac K7=K,
$$

completing the induction. Restoring all powers of $2$ gives the bound
$K/(1-t)=112/45$. □

*Proof of Theorem 1.* Apply the arithmetic–geometric mean inequality separately to the
first $N$ values of $w$ and $v$. Taking logarithms gives

$$
\begin{aligned}
 (\log400)\sum_{n\le N}F(n)&\ge5\log(N!)+N\log N-N\log6,\\
 (\log Z)\sum_{n\le N}F(n)&\le36\log(N!)-N\log N+N\log(112/45).
\end{aligned}
$$

The first assertion follows from $\log(N!)=N\log N+O(N)$ and
$0\le H(n)-F(n)\le1$.

If $H(n)\le a\log n$, then $w(n)\ge n^{5-a\log400}$. Similarly
$H(n)\ge b\log n$ gives $v(n)\ge n^{b\log Z-36}/Z$.
For $5/\log400\le a<\lambda_{-}$ and $\lambda_{+}<b\le36/\log Z$ this gives

$$
\begin{aligned}
 \#\{n\le N:H(n)\le a\log n\}&\le 6N^{a\log400-5},\\
 \#\{n\le N:H(n)\ge b\log n\}&\le (112Z/45)N^{36-b\log Z}.
\end{aligned}
$$

Both exponents are strictly below one. Choosing $a,b$ sufficiently
close to the two endpoints proves the exceptional-set estimate.
Finally $e<3$ and
$e^3>\sum_{j=0}^8 3^j/j!=89641/4480>20$ give
$1/\log3<1<\lambda_{-}$. The inequality $Z>2^{35}$ gives $\lambda_{+}<1/\log2$. □

## 3. The common constant in the prime formulas

We now use the normal-order theorem of Plasma AI [[7, Theorem 1.1]](https://github.com/plasma-ai/erdos-408/blob/4ea44bf911f8668aec10ec25c4b309e8ed476666/paper/totient_iterates.tex).
It gives a real $\alpha$ with

$$
\tag{1}
 \sum_{n\le N}\bigl(H(n)-\alpha\log n\bigr)^2
 \ll\frac{N(\log N)^2}{(\log\log N)^5}.
$$

In particular $H(n)/\log n$ tends to $\alpha$ on a set of natural density one,
meaning that the proportion of its elements in $[1,N]$ tends to $1$.
The paper uses $H(1)=0$. Its accompanying Lean formalization counts
at least one iteration, which gives $1$ at $n=1$ and agrees at all
$n\ge2$. The latter convention adds exactly $1$ to both $S(N)$ and
the sum in (1) for $N\ge1$.

**Theorem 4 (Erdős–Subbarao endpoint question).** The limit on a set of density one exists and satisfies

$$
\frac1{\log3}<1<\lambda_{-}\le\alpha\le\lambda_{+}<\frac1{\log2}.
$$

In particular neither proposed endpoint is the normal-order constant.

*Proof.* Apply Theorem 1 to the limit supplied by [[7]](https://github.com/plasma-ai/erdos-408/blob/4ea44bf911f8668aec10ec25c4b309e8ed476666/paper/totient_iterates.tex). □

Let $\pi(N)$ count the primes at most $N$, and let $p_N$ be the
$N$th prime, with $p_1=2$.

**Theorem 5 (Bal–Bhatnagar asymptotics).** There is a unique constant $b\in(0,1)$ such that

$$
\frac{N^2}{S(N)}+\frac{(bN)^2}{S(\lfloor bN\rfloor)}
     \sim \pi(N),\qquad \frac{p_N}{S(N)}\longrightarrow\frac1{1+b}.
$$

It is $b=\alpha-1$, so $\lambda_{-}-1\le b\le\lambda_{+}-1$.

*Proof.* Cauchy–Schwarz applied to (1) yields

$$
S(N)=\alpha\log(N!)+O\left(\frac{N\log N}{(\log\log N)^{5/2}}\right)
 \sim\alpha N\log N.
$$

By Theorem 4, $b=\alpha-1$ is strictly between $0$ and $1$.
For $M=\lfloor bN\rfloor$ we have $M\sim bN$ and $\log M\sim\log N$,
so $S(M)\sim\alpha bN\log N$. All denominators are eventually positive.
By the prime number theorem,

$$
\frac{N^2}{S(N)}+\frac{(bN)^2}{S(M)}
 \sim\frac{1+b}{\alpha}\frac{N}{\log N}
 =\frac{N}{\log N}\sim\pi(N).
$$

Also $p_N\sim N\log N$, so $p_N/S(N)\to1/\alpha=1/(1+b)$.
The latter limit determines $b$ uniquely.
In fact the first relation alone determines $b$. For any fixed $c>0$
the same calculation gives

$$
\lim_{N\to\infty}\frac{1}{\pi(N)}
 \left(\frac{N^2}{S(N)}+\frac{(cN)^2}{S(\lfloor cN\rfloor)}\right)
 =\frac{1+c}{\alpha}.
$$

Theorem 5 gives the two asymptotic relations in
[[2, Conjectures 1 and 2]](https://arxiv.org/pdf/1903.09619v3) in the existence formulation of
[[5]](https://github.com/lefttosolve2/open-math-agents/blob/eb48d9968b9f024dda1f087d6f3b1e054725c155/statements/arxiv-1903.09619.lean). The numerical estimate $b\approx0.22996$ proposed
in the original paper remains unverified.

## 4. Counting individual heights

Following Bal [[1, Section 8]](https://arxiv.org/abs/2308.00455v3), now count classes for the
*completely additive* height $F$. Write

$$
N_h=\#\{n\ge1:F(n)=h\},\qquad P_h=\#\{p\text{ prime}:F(p)=h\}.
$$

The conjectures in [[1]](https://arxiv.org/abs/2308.00455v3) concern precise asymptotic equivalents
for $N_h,P_h$ and a central limit law for $\log p$ at a fixed height.
We obtain exponential bounds and necessary conditions on the constants.

**Proposition 6.** Let $L=Z^{1/35}>2$ and $U=400^{1/6}<e$. Then

$$
\frac{N_h}{L^h}\longrightarrow\infty,\qquad
 \frac{N_h}{U^h}\longrightarrow0,\qquad
 \limsup_{h\to\infty} P_h^{1/h}=\limsup_{h\to\infty} N_h^{1/h}.
$$

These three assertions are elementary. In addition,
$\liminf_{h\to\infty} N_h^{1/h}\ge e^{1/\alpha}$.

*Proof.* By Lemma 2, the total $w$-weight of a single class tends to
zero as $h\to\infty$. Every class is finite, and

$$
o(400^h)=\sum_{F(n)=h}n^5\ge\sum_{j=1}^{N_h}j^5\ge N_h^6/6.
$$

For the other direction fix $C>0$ and take $X=CL^h$.
Lemma 3 gives

$$
\#\{n\le X:F(n)>h\}\le X^{36} Z^{-h}
     \sum_{F(n)>h}v(n)=o(L^h).
$$

Each odd $m\le X$ with $F(m)\le h$ maps to $2^{h-F(m)}m$ of
height $h$. This map is injective since its input is the odd part
of its output. Hence $N_h\ge(C/2-o(1))L^h$. The constant $C$ was
arbitrary.

By unique factorization, for $0<r<1$ we have the identity

$$
\sum_{h\ge0}N_h r^h=\prod_{h\ge1}(1-r^h)^{-P_h}
$$

in the extended nonnegative reals. Since
$r^h\le-\log(1-r^h)\le r^h/(1-r)$, this product is finite exactly when
$\sum_h P_h r^h$ converges. The root test proves equality of the two
upper exponential rates.

Finally take $X=\exp(h/(\alpha+\epsilon))$ for fixed $\epsilon>0$.
By [[7]](https://github.com/plasma-ai/erdos-408/blob/4ea44bf911f8668aec10ec25c4b309e8ed476666/paper/totient_iterates.tex), all but $o(X)$ integers up to $X$ have $F(n)\le h$.
Applying the same injection and then letting $\epsilon\downarrow0$
gives the additional lower bound. □

For the original height define $C_h=\#\{n:H(n)=h\}$.
For $h\ge2$ the even integers in this class are exactly $2m$ with
$F(m)=h-1$, contributing $N_{h-1}$ terms. The odd ones are the odd
members of the class $F(m)=h-1$, contributing $N_{h-1}-N_{h-2}$.
Consequently

$$
C_h=2N_{h-1}-N_{h-2},\qquad N_{h-1}\le C_h\le 2N_{h-1}.
$$

Thus the same bounds and exponential rates hold for $C_h$.

**Proposition 7.** Suppose $N_h\sim C_NB^h$ and $P_h\sim C_P B^h/h$ with $B>1$ and
$C_N,C_P>0$. Then $C_P=1$. If the conditional distribution of
$(\log p-\mu h)/(\sigma\sqrt h)$ over primes with $F(p)=h$ also
tends to the standard normal law for some $\sigma>0$, then

$$
\max\left\{\log B,\frac{\log Z+\log B}{36}\right\}
  <\mu<\frac{\log400-\log B}{5}.
$$

*Proof.* As $r\uparrow 1/B$, the logarithm of the preceding generating
series is $\log(1/(1-Br))+O(1)$. The terms beyond first order in the
logarithm of the product contribute $O(1)$ because
$\sum_hP_hB^{-2h}<\infty$. Its first-order terms sum to
$\sum_h P_hr^h\sim C_P\log(1/(1-Br))$ by comparing tails.
Thus $C_P=1$.

Under the additional hypothesis, a positive proportion of the
$P_h$ primes lie below $\exp(\mu h-\sigma\sqrt h)$.
Counting available integers forces $\log B<\mu$, since
$e^{-\sigma\sqrt h}=o(1/h)$. The same primes contribute at least
a constant multiple of

$$
h^{-1}\exp\bigl((\log B+\log Z-36\mu)h+36\sigma\sqrt h\bigr)
$$

to the series in Lemma 3. Convergence forces the
coefficient of $h$ to be negative. The positive proportion above
$\exp(\mu h+\sigma\sqrt h)$ and Lemma 2 similarly give
$\log B+5\mu<\log400$. □

## Attribution
The deduction of the prime formulas from the mean height and the
prime number theorem also appears in the reduction by kkvirani
[[5]](https://github.com/lefttosolve2/open-math-agents/blob/eb48d9968b9f024dda1f087d6f3b1e054725c155/statements/arxiv-1903.09619.lean). Existence of the normal order is due to Plasma AI
[[7]](https://github.com/plasma-ai/erdos-408/blob/4ea44bf911f8668aec10ec25c4b309e8ed476666/paper/totient_iterates.tex). OpenAI Codex assisted with the mathematical arguments,
the manuscript and the accompanying verification files.

## References

1. [H. S. Bal (2026). *Completely additive height functions. Profile laws, Matula bounds, and inverse growth*. arXiv:2308.00455v3](https://arxiv.org/abs/2308.00455v3).
2. [H. S. Bal and G. Bhatnagar (2020). *Prime number conjectures from the Shapiro class structure*. Integers **20**, A11](https://arxiv.org/pdf/1903.09619v3).
3. [P. Erdős, A. Granville, C. Pomerance and C. Spiro (1990). *On the normal behavior of the iterates of some arithmetic functions*. Progr. Math. **85**, 165–204](https://math.dartmouth.edu/~carlp/iterate.pdf).
4. [P. Erdős and M. V. Subbarao (1972). *On the iterates of some arithmetic functions*. Lecture Notes in Math. **251**, 119–125](https://www.math.ualberta.ca/~subbarao/documents/Subbarao1.pdf#page=7).
5. [Left to Solve (2026). *Prime number conjectures from the Shapiro class structure*. Problem statement](https://github.com/lefttosolve2/open-math-agents/blob/eb48d9968b9f024dda1f087d6f3b1e054725c155/statements/arxiv-1903.09619.lean) and [second reduction by kkvirani](https://github.com/lefttosolve2/open-math-agents/blob/1b2b28286c0737b023e488b7a41bb69210a2d32c/reductions/arxiv-1903.09619.R2.lean).
6. [S. S. Pillai (1929). *On a function connected with φ(n)*. Bull. Amer. Math. Soc. **35**, 837–841](https://doi.org/10.1090/S0002-9904-1929-04800-6).
7. [Plasma AI (2026). *The normal order of the number of iterations of Euler’s function*. Manuscript](https://github.com/plasma-ai/erdos-408/blob/4ea44bf911f8668aec10ec25c4b309e8ed476666/paper/totient_iterates.tex) with [Lean source](https://github.com/plasma-ai/erdos-408/blob/4ea44bf911f8668aec10ec25c4b309e8ed476666/Solution.lean).
