# Exact enumeration of cubic fields by the least height of an exceptional unit

**Kevinzhou123160** · 31 December 2026 · Prepared with OpenAI Codex assistance

Call $u$ exceptional if both $u$ and $1-u$ are units in the ring of integers. Let $E_3(H)$ count isomorphism classes of cubic fields over $\mathbb Q$ admitting such a unit with absolute multiplicative Weil height at most $H$. Every exceptional unit in a cubic field generates it. This paper uses the classification results of Lu and Okazaki–Hoshi, cited below. It does not use the Vojta height inequality.

## 1. Exact count

Write $T=H^3$ and put
$$
 \mathcal R=\{3,5,12,54,66,1259,2389\}.
$$
**Theorem.** If $T$ is an integer at least three, then
$$
 E_3(H)=2T-2-\#\{r\in\mathcal R:r\le T-3\}.
 \tag{1}
$$
The number of non-Galois fields is $T-1$. In particular, for every **integer** $H\ge14$ the exact answer is
$$
 \boxed{E_3(H)=2H^3-9.}
$$
At $H=13$ the answer is $2H^3-8$, since the last repetition has yet to enter.

For every real $H>1$ define
$$
 A=\left\lfloor\frac{T^3-T^2+1}{T^2+T}\right\rfloor,
 \qquad C=\left\lfloor\frac{T^3-3T^2+1}{T^2-T}\right\rfloor .
$$
The two counts, with $\mathbf1$ denoting an indicator, are
$$
\begin{aligned}
 E_3^{\rm nonGal}(H)
 &=\mathbf1_{T^3-T-1\ge0}+\mathbf1_{T^3-T^2-1\ge0}
       +\max(0,A-1),\\
 E_3^{\rm cyclic}(H)
 &=\max(0,C+2)-\#\{r\in\mathcal R:r\le C\}.
\end{aligned} \tag{2}
$$
For $H\le1$ both counts vanish. The formulas apply at the endpoints of the height intervals.

## 2. Parametrizing all the units

For earlier work on identifying the families and the small fields see [Leutbecher and Martinet, Section 4.2](https://www.numdam.org/article/AST_1982__94__87_0.pdf#page=14). The minimal polynomial is monic cubic with integral coefficients and takes values $\pm1$ at $0$ and $1$. Conversely any root of such an irreducible polynomial is exceptional by taking norms. Once these two signs $(\epsilon_0,\epsilon_1)$ are fixed, the polynomial is
$$
 z^3+a z^2+(\epsilon_1-1-\epsilon_0-a)z+\epsilon_0,\qquad a\in\mathbb Z.
$$
The six associates of a unit under complementation and inversion generate the same field. Complementation sends the sign pair to $(-\epsilon_1,-\epsilon_0)$ and inversion to $(\epsilon_0,\epsilon_0\epsilon_1)$. Thus $(1,-1)$ is fixed and the other three patterns form a single orbit. Two types of representatives suffice,
$$
 C_a(z)=z^3+a z^2-(a+3)z+1,\quad
 A_a(z)=z^3+a z^2-(a+1)z-1 .
$$
These are irreducible since neither $1$ nor $-1$ is a root. Inversion and complementation each take $C_a$ to $C_{-a-3}$. In the second case the transformations preserving the sign pair $(-1,-1)$ are the identity and $z\mapsto z/(z-1)$, which takes $A_a$ to $A_{-a-5}$. Hence take $a\ge-1$ in the first family and $a\ge-2$ in the second.

The discriminants are respectively
$$
 (a^2+3a+9)^2,\qquad (a^2+5a+3)^2-32 .
$$
All $C_a$ are cyclic. In the $A_a$ family the parameters $-2,-1,0$ give discriminants $-23,-31,-23$, respectively. Parameter $1$ gives discriminant $49$ and hence a cyclic field. All $a\ge2$ have positive nonsquare discriminant, since $a^2+5a+3\ge17$ and the preceding square is more than $32$ below its square.

## 3. Counting the cyclic fields

Let $a\ge-1$. There is one root of $C_a$ in each of $(-\infty,-1),(0,1),(1,\infty)$, by evaluation at $-1,0,1$. The Mahler measure of a monic unit polynomial is the product of the absolute values of those roots outside the unit circle. Here it equals the reciprocal of the middle root. It is unchanged by inversion. This measure is exactly the cube of the height of any root, and is the same throughout the six associates. Its value is the unique root greater than one of
$$
 z^3-(a+3)z^2+a z+1.
$$
At $T>1$ this polynomial is nonnegative precisely when $a\le C$. The remaining cyclic orbit represented by $A_1$ generates the same field as $C_{-1}$, since $-z^3A_1(-1/z)=C_{-2}(z)$. Section 4 below shows that its smallest measure is the same as for $C_{-1}$.

Changing $z$ to $-z$ identifies the field from $C_a$ with Shanks's simplest cubic field of parameter $a$. By [Okazaki's theorem as recorded by Hoshi, Theorem 5.2(1)](https://www.numdam.org/item/JTNB_2017__29_2_549_0.pdf#page=17), the only repeated parameters for $a\ge-1$ belong to the four groups
$$
 \{-1,5,12,1259\},\quad \{0,3,54\},\quad \{1,66\},\quad \{2,2389\}.
$$
All parameters in a group give the same field. See also [Hoshi, Theorem 1.4](https://arxiv.org/pdf/0810.3374#page=3). The four groups are distinct, since their first parameters have pairwise coprime polynomial discriminants, and a nontrivial number field cannot have discriminant of absolute value one. Thus exactly the later entries in each group are discarded once they enter the cutoff. No other sign pattern gives a cyclic field except the associates of $A_1$. This proves the second formula in (2).

## 4. Minimizing the nonconstant sign orbit

Suppose first $a\ge1$. Write $x,y,z$ for the three roots of $A_a$, where
$$
 -a-1<x<-1<y<0<1<z.
$$
These inequalities follow by evaluating the polynomial at $-a-1,-1,0,1$ and using the positive leading coefficient. Also $y+z=-a-x<1$. Up to reciprocation there are three possible measures for the orbit, represented by $u$, $1-u$ and $u/(u-1)$. They are respectively
$$
 (-x)z=1/|y|,\qquad (1-x)(1-y)=1/(z-1),\qquad z/(z-1).
$$
The second exceeds the first, as their difference is $1-y+x(y+z-1)>0$. The third exceeds the second. Thus the minimum is the root greater than one of
$$
 z^3-(a+1)z^2-a z+1 ,
$$
whose roots are $-1/x,-1/y,-1/z$. The condition on $T>1$ is exactly $a\le A$. When $a=1$ the polynomial is the same as that for the cyclic minimum at parameter $-1$, as claimed.

For $a\ge2$ these fields are pairwise nonisomorphic by [Lu, Theorem 1.1](https://arxiv.org/pdf/2612.01250#page=1). Indeed $A_a$ is Lu's polynomial with parameter $a+1$, and our sign normalization has selected just one polynomial of this type per orbit. The number admitted here is $\max(0,A-1)$.

Three parameters of signature $(1,1)$ remain. Let $p>1$ solve $p^3-p-1=0$ and let $q>1$ solve $q^3-q^2-1=0$. The unique real roots of $A_0,A_{-2},A_{-1}$ are $p,p^2,q$ respectively, since $p^2(p^2-1)^2=1$. The first two give one field and the third gives a different field, by the squarefree discriminants. For a unit with one real conjugate $v>1$ and two complex conjugates, the three measures up to inversion are
$$
 v,\quad\max(v-1,1/(v-1)),\quad v/(v-1).
$$
Indeed the complex conjugates have equal absolute values and the absolute norm is one for each transform. For $v=p$ and $q$ the minimum is $v$, using $1<p<q<3/2$. For $v=p^2$ it is $p$, using $p^2-1=1/p$. These families exhaust the sign orbits, so no other solution in either field can lower these minima. This proves (2) and also shows all the minima exceed one.

## 5. Integer cutoffs

If $T\ge3$ is integral, the two ratios before taking floors in (2) are
$$
 T-2+\frac{2T+1}{T(T+1)},\qquad
 T-2-\frac{2T-1}{T(T-1)}.
$$
Both proper fractions lie strictly between zero and one. Thus $A=T-2$, $C=T-3$, and both indicators in (2) are one. Adding proves (1).

[Exact arithmetic and sample enumeration](cubic_count.py) accompany this note. The formulas use existing classifications for the field identifications. We make no claim of priority for those classifications or of a Lean implementation.
