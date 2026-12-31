# How many exceptional units generate the same field?

**Kevinzhou123160** · 31 December 2026 · Prepared with OpenAI Codex assistance

This paper is a sequel to [New integral points on hyperbolic curves](OpenCurves.md). It uses the external bounded-degree truncated Vojta inequality **(V)** stated there. Neither formal verification of this deduction nor priority is claimed.

## 1. A single orbit in almost all of the exceptional fields

Let $K$ be a number field, $S$ a finite set of places including all the archimedean ones, and $d\ge4$. In any finite extension $L/K$, write $S_L$ for the places over $S$. An exceptional $S_L$-unit is an element $u$ with $u,1-u\in\mathcal O_{L,S_L}^\times$. Call it new if $K(u)=L$. Define the $S_L$-Lenstra constant $M_{S_L}(L)$ as the largest size of a set of elements of $\mathcal O_{L,S_L}$ whose pairwise differences are units. This is finite by reduction at a prime outside $S_L$. The same notation applies to $K$.

**Theorem 1.** Assume (V). Put
$$
 \theta=\frac{d-2}{2d-2},\qquad \delta=\frac{1}{16d(d-1)^2}.
$$
Among the degree-$d$ extensions $L/K$ of relative discriminant norm at most $X$ admitting at least one new exceptional $S_L$-unit, all but $O(X^{\theta-\delta})$ satisfy all of the following.

1. The normal closure acts on the $K$-embeddings of $L$ as $S_d$.
2. There are exactly six new exceptional $S_L$-units in $L$. For any one of them $u$, they are
$$
 u,\quad 1-u,\quad 1/u,\quad 1/(1-u),\quad u/(u-1),\quad (u-1)/u .
$$
3. $M_{S_L}(L)=\max(3,M_S(K))$.

Here and throughout, the fields are counted up to $K$-isomorphism. The denominator is at least a positive constant times $X^\theta(\log X)^{3\,\mathrm{rank}(\mathcal O_{K,S}^\times)}$ by [the unconditional lower bound](Lower.md). Thus the proportion of exceptions tends to zero with a power saving. For ordinary units over $\mathbb Q$ the constant is exactly three in the conclusion. We can remove the word *new* there, since there are no exceptional rational units and an $S_d$ point field has no proper intermediate field.

For comparison, [Lu, Theorems 1.1–1.4](https://arxiv.org/pdf/2612.01250#page=1) proves much stronger individual finiteness and orbit conclusions for particular signatures and unit ranks. The result here is statistical within the exceptional family, with no upper bound on the unit rank and with arbitrary fixed ground field and $S$. We allow infinitely many exceptions. The restriction $d\ge4$ is material for the argument.

## 2. Rigidity for two punctured lines

Let $C,C'$ be smooth geometrically integral projective curves of genus zero over $K$. Remove reduced divisors $D,D'$ of the same geometric cardinality $t\ge3$, obtaining $U,U'$. Fix separated finite-type models over $\mathcal O_{K,S}$ of the two opens. Take $d\ge t+1$ and put
$$
 k=d+1-t,\qquad T=\frac{k}{2d-2},\qquad
 \kappa=\frac{t-2}{2d(d-1)},\qquad
 D_L=\mathrm{Nm}_{K/\mathbb Q}\mathfrak d_{L/K}.
$$

**Theorem 2.** Assume (V). The number of degree-$d$ extensions $L/K$ with $D_L\le X$ possessing new integral points $P$ on $U$ and $Q$ on $U'$ for which **no** $K$-isomorphism $(C,D)\to(C',D')$ sends $P$ to $Q$ is $O(X^{T-\delta})$. Restricted to full symmetric group, the sharper bound is
$$
 O_\epsilon(X^{T-\kappa+\epsilon}).
$$
The isomorphisms in this assertion are of marked generic fibres as pairs with an unordered boundary. There is no requirement that they preserve the chosen integral models.

In particular, two nonisomorphic marked curves with the same $t$ have power-sparse overlap among the fields they generate. For one marked curve, the new integral points in a typical field lie in one orbit under the finite group of automorphisms of the pair. The conclusion allows only part of that orbit to meet the model. If the model is invariant under all these automorphisms, an orbit that meets the model is entirely integral.

The proof will use two facts. Paying for two different coordinates of a *single embedding* costs only one label in the discriminant. At equality of dimensions the two collections of coordinates must be related one at a time. A differential calculation with moving roots then forces a fixed projective linear transformation.

## 3. A differential lemma for moving roots

Let $F$ be an algebraically closed field of characteristic zero. Work over $F$ with two copies of the projective line. Put their punctures at $\infty,a_1,\ldots,a_{t-1}$ and $\infty,b_1,\ldots,b_{t-1}$ respectively. Let
$$
 B(Z)=\prod_{j=1}^{t-1}(Z-a_j),\qquad
 f(Z)=f_0(Z)+B(Z)\sum_{j=0}^{k-1}u_jZ^j ,
$$
where $f_0$ is monic of degree $d$ and nonzero at all $a_j$, and the $u_j$ are independent variables. In a finite extension $E$ of $F(u_0,\ldots,u_{k-1})$ let $x_1,\ldots,x_d$ be the distinct roots of $f$. Suppose $y_i\in E$ are nonconstant, avoid the second boundary and satisfy
$$
 dy_i\wedge dx_i=0\quad(1\le i\le d),\qquad
 \prod_i(y_i-b_j)\in F^\times\quad(1\le j\le t-1).
 \tag{1}
$$

**Lemma.** If $k\ge2$, a single Möbius transformation $R$ over $F$ takes the first set of punctures to the second, and $y_i=R(x_i)$ for all $i$.

**Proof.** All differentials are relative to $F$. Write $\partial_j$ for the extensions of the commuting partial derivatives in the $u_j$. They exist and commute by separability. Each $dx_i$ is nonzero, since
$$
 \partial_j x_i=-x_i^jB(x_i)/f'(x_i).
$$
Fix a finite puncture $b$ of the second line. Define $h_i$ by $d\log(y_i-b)=h_i\,dx_i$, using (1). Exterior differentiation gives $dh_i\wedge dx_i=0$. The product condition gives $\sum_i h_i\,dx_i=0$. The $d$ forms $dx_i$ have rank $k$ by the displayed Vandermonde matrix. Their relation space has dimension $t-1$ and is spanned by the vectors $(1/(x_i-a_j))_i$. Indeed these give relations by the constant products for $f$, and any linear combination vanishing at all $x_i$ has numerator of degree at most $t-2$ with $d$ distinct roots. Consequently
$$
 B(x_i)h_i=P(x_i)
$$
for a common polynomial $P\in E[Z]$ of degree at most $t-2$.

For $1\le j\le k-1$, the operator $\partial_j-x_i^j\partial_0$ kills $x_i$ and $h_i$. Thus $(\partial_j-Z^j\partial_0)P$ vanishes at all $x_i$. Its degree is at most $(t-2)+(k-1)=d-2$, giving
$$
 \partial_j P = Z^j\partial_0 P\qquad(1\le j\le k-1). \tag{2}
$$
We have $k\ge2$. Taking $n=t-1$ and iterating with $j=1$ gives $\partial_1^n P=Z^n\partial_0^n P$. Comparing degrees shows both sides vanish. By (2) we obtain $\partial_j^nP=0$ for every $j$.

It follows that $P\in F[u_0,\ldots,u_{k-1},Z]$. Indeed the common constants of the partial derivatives in $E$ are $F$ by separability and the differential criterion for algebraic dependence in characteristic zero. If $\partial^n a=0$ and $\partial v=1$, successive subtraction of $(\partial^{n-1}a)v^{n-1}/(n-1)!$ writes $a$ as a polynomial in $v$ over the constants of $\partial$. Apply this in the variables $u_j$ successively. Commutativity and uniqueness of polynomial coefficients preserve the remaining derivative conditions.

Change variables from $u_0$ to $q=\sum_{j=0}^{k-1}u_jZ^j$. Equations (2) are now vanishing of all other parameter derivatives at fixed $q,Z$, whence $P(Z)=P_*(Z,q)$ for $P_*\in F[Z,T]$. At $Z=x_i$ we have $q=-f_0(x_i)/B(x_i)$. Consequently $h_i=H_b(x_i)$ for a single rational function
$$
 H_b(Z)=B(Z)^{-1}P_*(Z,-f_0(Z)/B(Z))
$$
over $F$ with poles only at the first punctures.

Use two distinct punctures $b,b'$. From
$$
 H_b(x_i)(y_i-b)=H_{b'}(x_i)(y_i-b')
$$
and $dy_i\ne0$, we obtain $y_i=R(x_i)$ for a single nonconstant rational function $R$ over $F$. For every finite target puncture, $R'/(R-b)=H_b$ has no poles outside the source punctures. A zero or a pole of $R-b$ is a simple pole of its logarithmic differential in characteristic zero. Thus the inverse image of all $t$ target punctures lies among the $t$ source punctures. If $n=\deg R$, Riemann–Hurwitz gives at least $tn-(2n-2)$ distinct points in that inverse image. Since $t>2$ this forces $n=1$, as required. $\square$

## 4. Counting pairs with partial labellings

We give the reductions to the two earlier papers precisely, because a pair of coordinates can now cost a single label. First restrict to the full symmetric group. Choose one offending pair $(P,Q)$ per field. Let
$$
 z=\sum_{i=1}^d (P_i,Q_i)\in\mathrm{Sym}^d(C\times C')(K)
$$
use the same embeddings for both lists. The paired divisors are distinct because either marginal recovers the field up to isomorphism. The $P_i$ are distinct and the $Q_i$ are distinct.

Assume to the contrary that along an unbounded sequence of dyadic shells $X/2<D_L\le X$ we have $\gg X^\rho$ such divisors for some $\rho>T-\kappa$. Each conjugate on either curve has height $O(\log X)$ and log canonical height at least $(\kappa-\tau)\log D_L-O_\tau(1)$ for any $\tau>0$, by [Open curves, Section 2](OpenCurves.md). The paired divisors also have height $O(\log X)$ by functoriality on the product. Split both curves and their punctures over a fixed extension. Fix the boundary evaluation ratios for each marginal on the shell, as in [Open curves, Section 3](OpenCurves.md). This costs a power of $\log X$, so decrease $\rho$ slightly and retain the strict inequality. In the coordinates of Section 3 both monic root polynomials now have prescribed nonzero values at the finite punctures.

Apply [Projective curves, Section 5](Projective.md) to the paired divisors. That construction takes place in fixed projective space and uses only bounded-degree concentration, rationality of the divisors and their height bound. Let $r\ge1$ be the concentration dimension. On the smooth family $\Omega$ over its parameter base, pass to an irreducible geometric component of the finite étale cover ordering the pairs, shrinking so both projections have distinct roots. The tangent space relative to the base at the generic point embeds in the direct sum of the two spaces of root variations. In fact the two unordered root lists recover a paired divisor up to finitely many matchings, and after ordering everything this map is an immersion on the open of distinct roots. Each marginal's boundary ratios are constant in the relative directions. This follows as in Section 3 of the earlier paper, since each concentrated fibre lies in its two prescribed evaluation loci by minimality and the fibres form a dense union. On a geometric generic fibre those ratios are constants. Each ambient space of marginal variations allowed by the boundary evaluations therefore has dimension $k$ and projects injectively onto **any** $k$ of the roots. The actual tangent image in that space could be smaller. Indeed a varying polynomial is a multiple of $B$ with quotient of degree at most $k-1$, and all the roots are simple and off the boundary. Both marginals together can consequently be recovered infinitesimally by keeping both coordinates of any $k$ indices.

Select $r$ independent coordinate differentials from these $2d$ entries. Write $s$ for the number of **distinct indices** used. Such a choice gives the following bound on the shell exponent,
$$
 \rho\ \le\ \gamma_s-r\kappa,\qquad
 \gamma_s=\frac{s}{d}-\frac{s(s-1)}{2d(d-1)}. \tag{3}
$$
Here are the details of the transfer. The partial cover in a single entry records the paired divisor and an ordered list of the $s$ selected pairs. On the component reached by our ordering its map to the parameter space and the $r$ chosen curve coordinates is generically finite by independence. In the $m$-fold relative product every component above the unlabelled product has the same dominance and generic finiteness, by smooth projection to the individual entries as in [Open curves, Section 4](OpenCurves.md). Apply the blow-up and resolution of [Projective curves, Sections 6–7](Projective.md), keeping the full selected pairs in the graph closure and using as target the product of a projective space for the parameters and the $rm$ chosen curve factors. Both types of coordinate are integral off their respective punctures. The pullbacks of the coordinate boundaries therefore contribute zero to the truncated counts at all good primes, exactly as in the log canonical comparison of [Open curves, Section 2](OpenCurves.md). Each of the $rm$ coordinates contributes at least the indicated height, even when two come from one pair.

The field needed for each list is generated by the chosen $s$ embeddings of $L$. Knowing the image of $P$ identifies the image of $Q$ under the same embedding, since $K(P)=L$. The group $S_d$ acts on all ordered lists of length $s$. For a permutation with support $a\ge2$ the probability of moving such a list is $1-\binom{d-a}s/\binom ds$. Dividing by $a$, the maximum is reached at $a=2$ by decreasing successive differences of the numerator, and equals $\gamma_s$. Averaging over powers of inertia and using the union bound over the $m$ fields, as in [Projective curves, Section 4](Projective.md), gives normalized log discriminant at most $m\gamma_s\log X+O_m(1)$. If $\rho>\gamma_s-r\kappa$, take a congruence exponent $\lambda$ strictly between them and positive. The congruence and coefficient-grid argument of those papers, applied after removing the projected exceptional sets of (V), gives lower coefficient $mr(\kappa-\tau)+(m-1)\lambda-O(1)$ and upper coefficient $m\gamma_s+O(\eta(m+1))$ for $\log X$. Take $\tau,\eta$ small enough and $m$ large to contradict the strict inequality. This proves (3).

We have $\gamma_k-k\kappa=T$. For $1\le j\le k$,
$$
 \gamma_j-\gamma_{j-1}=\frac{d-j}{d(d-1)}
 \ \ge\ \frac{t-1}{d(d-1)}>2\kappa.
$$
If $r>k$, use $s\le k$ by the injective projection above. If $r<k$, use $s\le r$. In either case (3) gives $\rho\le T-\kappa$. Thus $r=k$. If the two differentials at any single index were independent, we could extend them to a basis of coordinate differentials with $s\le k-1$. This also gives $\rho\le T-\kappa$. Consequently
$$
 dx_i\wedge dy_i=0\quad\text{on the geometric generic fibre for every }i . \tag{4}
$$

## 5. Finishing the rigidity argument

No $x_i$ or $y_i$ can be constant on a geometric generic component of the ordered fibres. Here is a precise reason. If one were, take the closure of the image of the ordered component under projection to the base and that single coordinate. It would be generically finite over the base, since the coordinate in its function field would be algebraic over the base function field. On a nonempty base open the possible coordinate values would be bounded in number. The ordered component maps onto the unlabelled family by finite étaleness and connectedness. Thus over each parameter of our sequence in that open every retained divisor would contain one of a bounded number of values as a marginal root. Each such value determines the $K$-isomorphism class of the field. This contradicts the choice of one divisor per field and the growing fibre sizes. One can equally apply the argument after a finite base extension to split the geometric generic components, using the union of the finitely many images above the original base.

It follows from (4) that the differential of the first marginal alone has rank $k$, since each $dy_i$ is a multiple of the nonzero $dx_i$ and all $2d$ differentials together have rank $k$. Its image is therefore dense in the affine $k$-space of monic polynomials with the prescribed evaluations. In particular the geometric generic function field is finite over the rational function field in those $k$ coefficients. The lemma of Section 3 applies. It gives a single isomorphism of the marked lines taking every $x_i$ to its $y_i$.

There are only finitely many such isomorphisms over the algebraic closure of the original number field. They are determined by the images of three fixed punctures, even if the lemma is used over a larger field. The locus on the ordered product where one of them relates all pairs is a finite union of closed sets, invariant under simultaneous permutation. It contains the generic point of our component, so it contains every retained tuple on the open. Finally, at a $K$-rational paired divisor each Galois conjugate of an isomorphism taking all the $P_i$ to the corresponding $Q_i$ has the same property. The isomorphism is unique since $d\ge3$, hence descends to $K$. This contradicts the defining choice of the pairs.

We have proved the symmetric-group bound by dyadic summation. For proper transitive groups use [Open curves, Theorem D](OpenCurves.md) on the first marginal alone. Since $\kappa>\delta$, this completes Theorem 2. $\square$

## 6. Exceptional units and the Lenstra constant

Apply Theorem 2 to two copies of the standard model of the line minus $0,1,\infty$. The automorphism group of the marked line is the six-element group in Theorem 1. Each map preserves the unit conditions, and distinct maps cannot agree at an element of degree at least three because their equality gives a nonzero polynomial of degree at most two. Together with [Open curves, Theorem D](OpenCurves.md) this proves the first two assertions outside the stated exceptional set.

Any exceptional set of size at least two can be translated and scaled by a unit so that it contains $0,1$. All other elements are exceptional units. In a field of full symmetric group every element outside $K$ generates $L$ over $K$, by maximality of a point stabilizer. If the set lies entirely in $K$, its size is at most $M_S(K)$, since $\mathcal O_{L,S_L}^\times\cap K=\mathcal O_{K,S}^\times$. Otherwise choose a new exceptional unit $u$ from the set. If there is a fourth element $v$ we have two possibilities.

* If $v\in K$, it belongs to the finite set of exceptional $S$-units of $K$, by the unit equation theorem. For each such $v$, $u-v$ is a unit, so $u$ is integral on the line with the additional puncture $v$ after at most a fixed enlargement of $S$.
* If $v\notin K$, outside the previous exceptions we have $v=\gamma(u)$ for a nonidentity permutation $\gamma$ of the three punctures, acting by a Möbius transformation. Such a transformation has two distinct geometric fixed points in characteristic zero, at most one of which is a puncture. Hence $Z-\gamma(Z)$ has a zero on the open line. Its poles are confined to the original punctures. Since $u-\gamma(u)$ is a unit, $u$ avoids all these additional zeros in reduction away from finitely many fixed primes. Equivalently, one can use the model on which $Z$, $1-Z$ and $Z-\gamma(Z)$ are invertible.

There are only finitely many resulting marked curves and each has at least four punctures. [Open curves, Theorem B](OpenCurves.md) bounds their total number of fields by
$$
 O_\epsilon\left(X^{(d-3)/(2d-2)+\epsilon}\right).
$$
This is absorbed by $O(X^{\theta-\delta})$. Conversely an exceptional set from $K$ persists over $L$ and $0,1,u$ always gives a set of size three. This proves Theorem 1. $\square$

For the ordinary unit equation over $\mathbb Q$ the number of degree-$d$ monic irreducible polynomials with constant coefficient and value at one both equal to $\pm1$, ordered by the discriminant of the **field**, is consequently six times the number of fields under consideration up to an additive $O(X^{\theta-\delta})$. Indeed a full symmetric point field has trivial automorphism group, so its six primitive solutions have distinct minimal polynomials. On all exceptional fields the number of solutions per field is uniformly bounded by the unit equation bound used in [Lower bounds, Section 6](Lower.md).

## 7. A sharper saving for three punctures

For applications to height counts it is useful to sharpen the exception estimate in Theorem 1 to
$$
 O_\epsilon(X^{\theta-\kappa+\epsilon}),\qquad
 \kappa=\frac1{2d(d-1)} .
 \tag{5}
$$
Theorem 2 already gives this estimate for pairs in $S_d$ fields, and the extra-puncture term in Section 6 is smaller. We show that **all** fields with group smaller than $S_d$ admitting a new exceptional unit meet the same bound. Here the base is the split three-punctured line and $k=d-2$.

Apply the one-marginal construction of [Open curves, Sections 3–4](OpenCurves.md) to prime divisors in shells. We use that the dual tangent matroid from Section 3 of that paper has rank $l=d-r\ge2$ and every two columns are independent. The cost of a selected basis is bounded by the largest, over nonidentity elements of the group, of the probability that a uniform group translate of the basis meets the support, divided by the size of the support.

A support of size at least three costs at most $1/3\le\theta$. If there are transpositions, their graph is a union of $h\ge2$ complete blocks of equal size $a=d/h\ge2$, by transitivity and properness. Choose any edge and extend its two endpoints to a dual basis $B$ of size $l$. Its number of internal edges satisfies
$$
 e(B)\ge\max(1,l-h)\ge\frac{l+1}{2h}
 \ge\frac{(a-1)(l+1)}{2(d-1)}.
$$
The first inequality follows by summing $\binom b2\ge b-1$ over blocks and using the chosen edge. For the second split at $l=2h$. The third follows from $d=ha$. All edges are conjugate, so a given transposition misses a uniformly translated complementary basis with probability $e(B)/(d(a-1)/2)$. Its normalized cost is at most
$$
 \frac12-\frac{l+1}{2d(d-1)}=\theta+(r-1)\kappa.
$$
The chosen dual basis may depend on the specialized transposition graph, since all the finitely many bases are included before the avoidance of the exceptional sets. Averaging over inertia powers, then subtracting the geometric contribution $r\kappa$, gives $\theta-\kappa$ at every concentration dimension. This proves (5). $\square$
