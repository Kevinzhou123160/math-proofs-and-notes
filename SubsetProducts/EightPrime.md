# A uniform lower bound using thirteen squarefree labels on eight primes

This note uses only the triangle chain of Section 5 and the modified three-prime construction of Section 7 of [PrimeProducts.md](PrimeProducts.md). It gives an alternative to Sections 8 and 10, with a larger coefficient. The proof uses no computer verification.

Let $B=\pi(N)$, $X=\sqrt N$, $r=\pi(X)$, $z=N^{1/3}$ and $s=\pi(z)$. Let $\sigma(A)$ be the number of primes whose square divides at least one element of $A$.

**Theorem.** For each integer $0\le u\le r$ there is a set $A\subseteq[N]$ with distinct subset products and $\sigma(A)=u$, satisfying uniformly
$$
 |A|\ge B+\frac{r+u}{2}
 +\left(\frac{59}{200}+\frac{41}{200}
            \min\left\{\frac{2u}{3s},1\right\}-o(1)\right)s.
$$
In particular the squarefree lower coefficient is at least $59/200=0.295$.

## 1. The squarefree configuration

For eight distinct primes $q_0,\ldots,q_7$, write each squarefree product as a list of its indices. Use the following thirteen labels in this order.
$$
 123,\quad 025,\quad 057,\quad 147,\quad 045,\quad 047,\quad
 046,\quad 245,\quad 267,\quad 35,\quad 3,\quad 012,\quad 156.
$$
For example, $025=q_0 q_2 q_5$ and $3=q_3$.

In a relation obtained by canceling two equal subset products, write the coefficients as $a,b,c,d,e,f,g,h,i,j,k,l,m\in\{-1,0,1\}$ in the displayed order. The exponent equations for rows 0 through 7 are
$$
\begin{array}{ll}
 b+c+e+f+g+l=0, & a+d+l+m=0,\\
 a+b+h+i+l=0, & a+j+k=0,\\
 d+e+f+g+h=0, & b+c+e+h+j+m=0,\\
 g+i+m=0, & c+d+f+i=0.
\end{array}
$$
Multiply the eight equations, read across each row, by $(-1,2,-1,-1,-1,2,2,-1)$ and add. This gives
$$
                    6m-3f+j-k=0.
$$
Since $|3f-j+k|\le5$, we get $m=0$. Then $f=0$ and $j=k$. The equation at 3 gives $a=-2j$, hence $a=j=k=0$. The equations at 1, 6 and 7 now give $d=-l$, $i=-g$, $c=l+g$. Subtracting the equation at 5 from that at 0 gives $h=g+l=c$. At 4 this yields $e+2g=0$, hence $e=g=i=0$. At 5 we get $b+2c=0$, forcing $b=c=0$ and then all remaining coefficients zero. This proves distinctness.

Two features of the list control the prime sizes.

* Each three-index label contains an index in $\{0,1,2\}$. The only three-index label involving 3 is $123$.
* No three-index label contains both 3 and 4.

The gain over the squarefree chain benchmark is $13-3\cdot8/2=1$ per configuration.

## 2. Grouping and deadlines

Fix $0<\delta<1/2$. Let $Z=(1-\delta)z$, $c=(1-\delta)^{-1/2}$, $s'=\pi(Z)$ and $\lambda=77/100$. Set
$$
 h=\min(\lfloor u/3\rfloor,\lfloor s'/2\rfloor).
$$
Take the $2h$ largest primes at most $Z$ in consecutive descending pairs. Choose $0\le a\le1$ such that their interval is $(aZ,Z]$, for example $aZ$ equal to the largest remaining prime or zero if none remain. In $(0,\lambda aZ]$ group the primes in threes and in $(\lambda aZ,aZ]$ group them in sixes, each list in consecutive decreasing order. Set aside incomplete groups.

For each group let $xZ$ be the largest prime in it. Request distinct primes strictly greater than $z$ with the following upper bounds.

| Group | Use of its smaller primes | Requests above $z$ |
| --- | --- | --- |
| Pair | The two smaller primes $q,v$ of Section 7 | One prime $p\le cz x^{-1/2}$ |
| Triple | Indices $0,1,2$ in the new configuration | Four primes for $4,5,6,7$ through $cz x^{-1/2}$, and one for $3$ through $cz x^{-2}$ |
| Six | Indices $0,1,2,5,6,7$ in the new configuration | Two primes for $3,4$ through $cz x^{-2}$ |

For a pair use $p^2q,p^2v,p^2,qv,p,q^3,v^3$. These have distinct subset products by Section 7 and count all three primes toward $\sigma$. Each triple or six uses the thirteen squarefree labels above. The size guarantees follow from
$$
 (xZ)(cz x^{-1/2})^2=N,\qquad
 (xZ)^2(cz x^{-2})=(1-\delta)^{3/2}N\le N .
$$
For the triple groups, index 3 is only used with two smaller primes in the three-index labels. In a six group, no cubic label has both of the larger primes. All assigned primes will be at most $3z<X$ for large $N$, so the one- and two-index labels also obey the bound.

## 3. Simultaneous allocation

Sort all requests by increasing deadline and assign primes above $z$ in increasing order. In total at most $5s/3$ are needed, while $\pi(3z)-\pi(z)\sim2s$. Thus primes through $3z$ suffice provided every prefix with earlier deadlines fits. No deadline is below $cz$.

For $1\le y\le3/c$ put $v=y^{-2}$ and $w=y^{-1/2}$. A deadline $cz x^{-1/2}$ is at most $cyz$ exactly when $x\ge v$, and a deadline $cz x^{-2}$ is at most $cyz$ exactly when $x\ge w$. Among all small primes up to $aZ$, the requests of the latter kind occur at the same rate $1/3$ for triples and sixes. Thus the number of requests with deadline at most $cyz$, divided by $s$, is at most $(1-\delta)D_a(y)+o(1)$, where
$$
 D_a(y)=\tfrac12(1-\max(a,v))
 +\tfrac13(a-w)_+
 +\tfrac43(\lambda a-v)_+ .
$$
Indeed, each list has at most one group crossing each threshold. The error is uniform in $a,y$ by $\pi(tz)/s=t+o(1)$ uniformly on $0\le t\le3$, obtained by monotonicity and the prime number theorem on a fixed fine mesh.

For $0\le a\le v$ we have $D_a(y)=(1-v)/2\le y-1$, by convexity of $y^{-2}$. On $[v,1]$ the expression is convex in $a$. It remains to check $a=1$. If $\lambda\le v$, then $D_1(y)=(1-y^{-1/2})/3\le(y-1)/6$. Otherwise
$$
 y-1-D_1(y)= y-\tfrac43+\tfrac13y^{-1/2}-\tfrac43\lambda+\tfrac4{3y^2}.
$$
The tangent at $y=36/25$ gives $y^{-1/2}\ge5/4-125y/432$. Therefore
$$
 y-1-D_1(y)\ge\frac{1171}{1296}y+\frac4{3y^2}-\frac{583}{300}>0.
$$
The final inequality follows by applying arithmetic-geometric mean to two equal halves of the linear term and the inverse-square term, since $9(1171/1296)^2>(583/300)^3$.

The normalized supply $cy-1+o(1)$ exceeds $(1-\delta)(y-1)+o(1)$ by at least $c-1+o(1)>0$ uniformly. All requests are therefore satisfied for large $N$ at fixed $\delta$.

## 4. The coefficient

Write $g$ for the number of completed triples and sixes combined. Uniformly in $a$,
$$
 g=\left(\frac{\lambda}{3}+\frac{1-\lambda}{6}\right)(s'-2h)+o(s)
   =\frac{59}{200}(s'-2h)+o(s).
$$
The special groups have used $3h+8g$ primes and supplied $7h+13g$ labels, with $\sigma=3h$. Use the prime and its square on any further $u-3h$ of the remaining primes through $X$. If $h=\lfloor s'/2\rfloor$, then $g=0$ and there are enough. Otherwise $u,g=O(s)=o(r)$ so again there are enough. Use the chain of Section 5 on the other $r-u-8g$ primes through $X$ together with the primes above $X$. All groups have disjoint prime supports, and the final set has exactly $\sigma(A)=u$. Counting gives
$$
\begin{aligned}
 |A|&\ge 7h+13g+2(u-3h)+B-r+\tfrac32(r-u-8g)-o(s)\\
 &= B+\frac{r+u}2+h+g-o(s).
\end{aligned}
$$
Now $2h=\min(2u/3,s')+O(1)$ and $s'=(1-\delta+o(1))s$. The replacement of $s'$ by $s$ in
$$
 \frac{59}{200}s'+\frac{41}{200}\min(2u/3,s')
$$
costs at most $(s-s')/2$. Taking $\delta$ arbitrarily small proves the uniform estimate.
