# Rigidity of new integral points at the endpoint $d=t$

**Kevinzhou123160** · 31 December 2026 · Prepared with OpenAI Codex assistance

This appendix to [Rigidity](Rigidity.md) uses the same bounded-degree truncated Vojta inequality (V) as [Open curves](OpenCurves.md). It gives a power saving when the number of punctures equals the degree, including the exceptional-unit problem for cubic fields. There is no restriction on the permutation group. The argument has not been formalized.

## 1. The theorem

Let $K$ be a number field of degree $N$ and let $S$ be a finite set of its places including the archimedean ones. Take smooth projective geometrically integral curves $C,C'$ of genus zero over $K$. Remove reduced divisors $D,D'$ of the same geometric cardinality $d\ge3$. Use any fixed separated finite-type models of the resulting opens over $\mathcal O_{K,S}$. For a degree-$d$ field $L/K$, count a pair of points $P,Q$ on the respective opens when each generates $L$ over $K$ and extends to an integral point over $\mathcal O_{L,S_L}$, where $S_L$ lies over $S$.

**Theorem.** Assume (V). Among fields with relative discriminant norm $D_L\le X$, the number up to $K$-isomorphism with such a pair for which no $K$-isomorphism $(C,D)\to(C',D')$ sends $P$ to $Q$ is
$$
 O_\epsilon\left(X^{1/(3d-4)+\epsilon}\right). \tag{1}
$$
Boundaries are unordered. Since $d\ge3$, this saves a power over the individual exponent $1/(2d-2)$ in [Open curves, Theorem B].

## 2. Concentration and the two labels

Choose one offending pair per field, and record the rational divisor
$$
 z=\sum_{\sigma:L\hookrightarrow\overline K}(P^\sigma,Q^\sigma)
 \quad\text{in }Z=\mathrm{Sym}^d(C\times C').
$$
These divisors are distinct, even on projecting to either marginal. The $d$ conjugates on each marginal are distinct. Suppose a sequence of dyadic shells $X/2<D_L\le X$ has at least $X^\rho$ such divisors for some $\rho>1/(3d-4)$.

On each side the symmetric power in degree $d$ is a projective $d$-space over $K$, since there is a $K$-rational effective divisor of that degree and over the algebraic closure every divisor of that degree is linearly equivalent to it. Choose fixed projective coordinates on each side. Put $H_1,H_2$ for the logarithmic projective heights of the two marginals, multiplied by $N$ as in [Projective](Projective.md). On the first side $H_1=d h_0(P)+O(1)$, where $h_0$ is the degree-one normalized height of [Projective, §3]. Indeed the pullback of the hyperplane class to $C^d$ has degree one on each factor, and all geometric degree-zero line bundles on $C$ are trivial. The same applies to the other side. Therefore the log canonical height of a single label on marginal $i$ is
$$
 \frac{d-2}{d}H_i+O(1). \tag{2}
$$
Both $H_i$ are $O(\log X)$ and each label has log canonical height at least $(\kappa-\tau)\log D_L-O_\tau(1)$, with
$$
 \kappa=\frac{d-2}{2d(d-1)},
$$
by [Open curves, §2]. The paired height is $O(\log X)$ too, by the fixed maps on the product of the conjugates.

Split both curves and all punctures over a fixed finite extension $K'/K$, taking one marked point on each line to infinity. By [Open curves, §3] both tuples of boundary evaluation ratios have at most a power of $\log X$ possible values. Fix them on each shell, decreasing $\rho$ slightly but keeping the strict inequality. The two monic binary forms in affine coordinates now have the shapes
$$
 f_u(Z)=f_0(Z)+u B_1(Z),\qquad
 g_v(Z)=g_0(Z)+v B_2(Z), \tag{3}
$$
where each $B_i$ is the product of the $d-1$ distinct finite puncture factors on that line. Both $f_0,g_0$ are monic of degree $d$ and nonzero at the respective finite punctures.

Use [Projective, §5] and [Rigidity, §4] on the paired divisors, with minimum concentration dimension $r$. The choice of $k=d+1-t=1$ only makes the two spaces of allowed marginal variations one-dimensional. All other geometric uses of the concentration and blow-up arguments are unchanged. In particular the fixed-evaluation conditions hold on every concentration variety in the chosen sequence. Otherwise a proper bounded-degree intersection would contain all retained points, contrary to nonconcentration. Their relative differentials vanish on the smooth parameter family by density. Root lifting is étale over the distinct-root open. Since a nonzero variation of the first polynomial in (3) is a scalar multiple of $B_1$, any one of its root variations detects it, and likewise for the second. Thus the relative tangent space of the ordered family injects into the two coordinates of any one pair, so $1\le r\le2$.

If $r=2$, use the two independent coordinates of one pair. Their field is just the selected image of $L$, of normalized discriminant cost $1/d$ per divisor in the relative power, as in [Rigidity, §4]. In this single-label case there is no group dependence, by transitivity. The log canonical height lower bound for both coordinates gives
$$
 \rho\le1/d-2\kappa=1/[d(d-1)]\le1/(3d-4),
$$
a contradiction. The last inequality is $(d-2)^2\ge0$. The case $r=1$ needs a larger height contribution than (2) alone guarantees from the discriminant.

## 3. An integral-point bound on a moving paired curve

Let $Y\subset Z$ be any of the projective concentration curves of the sequence. These curves are geometrically integral of bounded degree and lie over the two pencils in (3), whose coefficients may vary. Both projections of $Y$ to the pencils are nonconstant because the retained divisors on $Y$ come from growing numbers of distinct fields, which either marginal determines. In particular horizontal and vertical images do not occur. We prove uniformly for $H\ge1$ that
$$
 \#\{z\in Y\text{ retained}:\max(H_1,H_2)\le H\}
   \ll (1+H)^c\exp(H/2) . \tag{4}
$$
We use [Paredes–Sasyk, Theorem 1.9](https://arxiv.org/pdf/2101.12174#page=3) and their [§5.2, box definition before Remark 5.11](https://arxiv.org/pdf/2101.12174#page=29). In a fixed affine space, an integral curve of bounded degree $D$ over $K$ has $O(B^{1/D}\log(2B))$ integral points in the box of archimedean side $B^{1/[K:\mathbb Q]}$, with constants independent of the curve. A geometrically integral curve not defined over $K$ has boundedly many $K$-points by intersection with a distinct conjugate and Bézout. Thus this distinction presents no problem below.

**The image in the two affine pencils.** Choose integral representatives of the two marginal coordinate vectors whose entries generate one of a fixed finite list of integral ideal class representatives. Multiply by units to balance archimedean sizes as in [Height counting, §4](HeightCount.md). All conjugates of all coordinates then have size $O(\exp(H/N))$. Over $K'$ the actual nonzero evaluations at the punctures used for normalization are fixed linear forms in these vectors. Each is a unit outside a fixed finite set $S'$ of places of $K'$, since away from this set the vectors are primitive and all conjugates avoid the marked points in reduction. Each evaluation has logarithmic height $O(1+H)$ over the fixed field $K'$. By the unit theorem there are only a power of $1+H$ choices for their values. Fix both values. Recall (3), namely
$$
 f_u(Z)=f_0(Z)+u B_1(Z),\qquad g_v(Z)=g_0(Z)+v B_2(Z),
$$
where $B_i$ is the product of the $d-1$ distinct finite puncture factors of that line. Neither $f_0$ nor $g_0$ vanishes at its finite punctures. The coordinates $u,v$ vary in two affine lines. For each fixed pair of actual evaluations, the integral coordinate vectors over $K$ are related to $u,v$ by an affine linear embedding over a fixed splitting field. This uses that the affine chart determined by a given nonzero evaluation is the monic normalization, up to a fixed rescaling once the two evaluations have been chosen.

If the affine image curve in the $(u,v)$-plane is not a line, it has degree at least two. Its image in the integral coordinate vectors has the same degree, uniformly bounded since the maps to the two projective pencils have bounded degrees. For example homogenizing their affine coordinates on the normalization of $Y$ requires only the sum of the two polar divisors. The cited affine curve estimate with $B\ll\exp(H)$ proves (4). The chosen pairs have distinct first marginals, so passing to the image introduces no multiplicity here.

**The line case.** Otherwise $v=A u+B$ with $A\ne0$, since both projections are nonconstant. Let $n$ be the degree of the map from the normalization of $Y$ to the $u$-line, equal to the corresponding degree for $v$. First suppose $n=1$. At the geometric generic point, the unlabelled matching defines an isomorphism of the two degree-$d$ root covers over $\overline K(u)$. In detail the generic paired divisor is finite étale of degree $d$ and maps bijectively on geometric points to each of the two root schemes, hence isomorphically. Those schemes are integral. Indeed $u=-f_0(x)/B_1(x)$ is a rational map of degree $d$ on the first projective line, and the same assertion holds on the other line. Thus the isomorphism extends to an isomorphism of the two smooth projective source lines. It matches the fibres above infinity because the parameter change is affine. These fibres consist precisely of the two sets of punctures. The resulting marked isomorphism matches the pairs over the generic point of $Y$, hence on every retained divisor of $Y$ by closedness. Uniqueness on $d\ge3$ distinct points gives descent to $K$, contradicting the choice of the pairs.

It remains to prove (4) for $n\ge2$. Write $Z=\mathrm{Sym}^d(C\times C')$ with marginal maps $p_i$ to the two projective $d$-spaces. Use the line bundle
$$
 \mathcal L=p_1^*\mathcal O(1)\otimes p_2^*\mathcal O(1)
$$
defined over $K$. The marginal map $Z\to\mathbb P^d\times\mathbb P^d$ is finite, since it is projective with finite fibres. Indeed two unordered multisets admit only finitely many matchings, even over the collision loci. Thus $\mathcal L$ is ample. Fix an integer $b\ge1$ making $\mathcal L^b$ very ample on $Z$ and use its complete system in fixed coordinates over $K$. The curve $Y$ now has degree $2bn\ge4b$ and the height of a retained divisor is $b(H_1+H_2)+O(1)$. Choose integral representatives up to the fixed ideal classes and balance them as before. Their archimedean sizes are $O(\exp(2bH/N))$.

The $b$-th power of the product of the two chosen puncture evaluations is a fixed linear form on these coordinates over the splitting field. Its value is an $S'$-unit after a fixed enlargement of $S'$. Indeed the pulled-back $b$-th powers of products of marginal coordinates span a base-point-free subsystem on $Z$. After spreading out away from finitely many places at least one such power has unit value in a primitive representative. The ratio of the puncture evaluation section to this power is a unit, since the corresponding marginal coordinates are nonzero in reduction and both marginal divisors avoid the punctures there. The number of actual values of the puncture section is again at most a power of $1+H$, by the fixed-field unit theorem and the height of the coordinates.

For each nonzero value the slice of the cone of the curve image has affine degree exactly $2bn$. Indeed the projective closure of the slice is a linear embedding of that curve, with homogenizing coordinate given by the specified linear form divided by its nonzero value. The affine curve estimate with $B\ll\exp(2bH)$ gives the factor $\exp(H/n)\le\exp(H/2)$. The auxiliary embedding power cancels. This proves (4).

## 4. The larger height contribution

In the concentrated family choose $\rho_0<\rho$ close to $\rho$ and discard all pairs with $\max H_i\le 2\rho_0\log X$. By (4) this removes $o(X^\rho)$ points, preserving the nonconcentration property. Retain a positive proportion on a subsequence for which a fixed marginal realizes the larger height. It varies on the geometric generic fibre. Indeed if the marginal were constant there, the closure of its graph image over the parameter base would be generically finite over the base. On an open this would bound the number of values per parameter, contrary to the distinct fields on each fibre in the sequence. The same argument works for any single root on the ordered component, or one may use the root variation calculation in §2.

In relative dimension one use this single label. By (2) the log canonical height contribution is at least $2(d-2)\rho_0\log X/d-O(1)$. To spell out the application of [Rigidity, §4], the relative $j$-fold power records the chosen label of each of $j$ paired divisors. It is generically finite over the parameter space times $j$ copies of the chosen curve. The recorded coordinates avoid their punctures in reduction at every good place of the compositum, and the normalized joint log discriminant is at most $j\log X/d+O_j(1)$ by [Projective, §4]. The big bundle, finite projections of the exceptional loci, congruence lemma and grid are those of [Projective, §§5–7], with the paired divisors in the fixed projective embedding of $Z$. The boundary is treated exactly as in [Open curves, §2]. For any $0<\lambda<\rho$ the simultaneous blow-up therefore gives
$$
 j\,2(d-2)\rho_0/d+(j-1)\lambda-O(1)
 \le j/d+\eta O(j+1)
$$
after taking the limit in the sequence of shells at that fixed power. The $O(1)$ on the left and the coefficient in the last bound are independent of $j$. Choose $\eta$ arbitrarily small and $j$ sufficiently large, then let $\rho_0$ and $\lambda$ increase to $\rho$. It follows that
$$
 \rho\le \frac1d-\frac{2(d-2)}d\rho ,
$$
again a contradiction. This proves (1) by dyadic summation.

## 5. Cubic exceptional units

For $d=3$ and the line minus $0,1,\infty$, the exception count for two inequivalent new exceptional $S_L$-units is $O_\epsilon(X^{1/5+\epsilon})$. The six associates of a degree-three generator under the marked automorphisms are all distinct because two different projective transformations agree at most on a quadratic divisor. They all satisfy the same unit conditions. Every cubic extension has no nontrivial intermediate field. Consequently outside the indicated exceptions the six-unit and Lenstra-constant assertions of [Rigidity, Theorem 1] hold also for cubic fields. The fourth-puncture contribution in that proof is polylogarithmic here by [Open curves, Theorem B].

The symmetric-group assertion cannot be included with a power saving. For ordinary units over $\mathbb Q$ take
$$
 f_j(Z)=Z^3+jZ^2-(j+3)Z+1,\qquad j\in\mathbb Z .
$$
These are the simplest cubic polynomials up to sign change. They have no rational root since $f_j(1)=-1$ and $f_j(-1)=2j+3$ are nonzero. Their discriminants are $(j^2+3j+9)^2$, so they give cyclic cubic fields with an exceptional generator. Taking $|j|$ at most a small fixed multiple of $X^{1/4}$ gives $\gg X^{1/4}$ distinct fields by the uniform per-field unit bound in [Lower, §6](Lower.md). This is the full individual exponent. For the ordinary rational cubic problem the [classification-based height enumeration](CubicHeights.md) gives stronger unconditional information.

## 6. A specialization corollary for the moving pencils

There is a related result about the Galois group, despite the different generic groups that can arise at this endpoint. Work with one punctured genus-zero curve as above. Each integral orbit divisor $x$ determines the $K$-pencil $\ell_x$ spanned by $x$ and the boundary divisor $D$, viewed as two points of $\mathrm{Sym}^d C=\mathbb P^d_K$. This pencil is base-point-free, since the divisors are disjoint. Let $G_x$ denote the arithmetic group of its generic divisor on $d$ letters. Let $H_x$ denote the group of the point $x$ itself, in the action on its conjugates. It is a subgroup of $G_x$ up to conjugacy by specialization over the distinct-root open.

**Corollary.** Assuming (V), all but $O_\epsilon(X^{1/(3d-4)+\epsilon})$ of the integral orbit divisors in degree $d$, $D_L\le X$, have $H_x=G_x$ up to permutation conjugacy. More generally if $j\ge2$ is fixed, those with $[G_x:H_x]\ge j$ number at most
$$
 O_\epsilon\left(X^{1/(d+j(d-2))+\epsilon}\right). \tag{5}
$$
No assertion that $G_x$ itself is constant as $x$ varies is needed. The corresponding bound by marginal logarithmic height $H_1\le H$ is $O((1+H)^c\exp(H/j))$ without (V).

Indeed over the fixed splitting field the pencil $\ell_x$ is precisely the projective line in (3) for its prescribed boundary ratios, with point at infinity $D$. At height at most $H$ only a power of $1+H$ such pencils occur by the unit calculation for evaluation ratios. Fix one pencil and one possible subgroup $A=H_x$ of $S_d$. The finite morphism
$$
 \pi:C^d/A\longrightarrow\mathrm{Sym}^d C
$$
is étale over the distinct-root open. There the degree-$d$ divisor $x$ lifts to a $K$-point of the quotient by the fixed-coset criterion. Above the distinct-root open of the pencil the arithmetic components correspond to $G_x$-orbits on $S_d/A$. Each has degree at least $|G_x|/|A|\ge j$ on the pencil by orbit-stabilizer. Components containing rational points on this open are geometrically integral, since they are smooth integral curves with a rational point over a perfect field. Thus we can count on their projective closures separately. There are boundedly many, of degrees bounded uniformly in the pencil.

As in §3, embed the quotient using a fixed very ample power $\pi^*\mathcal O(b)$. Each component closure has projective degree $b$ times its degree on the pencil, hence at least $bj$, and the height at our lift is $bH_1+O(1)$. Take integral representatives as in §3 and fix the actual value of the $b$-th power of the chosen puncture evaluation. This value is again a unit outside a fixed finite set by the base-point-free subsystem pulled back from the symmetric power. For each choice the affine cone slice and the same integral curve estimate give $O((1+H)\exp(H/j))$ representatives. Summing the bounded and polylogarithmic choices proves the unconditional height statement.

For (5) take a counterexample shell of exponent $\rho>1/(d+j(d-2))$, and first discard the points with $H_1\le j\rho_0\log X$, where $\rho_0<\rho$ is close to $\rho$. The unconditional height statement makes their number $o(X^\rho)$. The available pencils cost only a power of $\log X$ by (V) on $C$ with the punctures as boundary. Fixing a pencil leaves minimum concentration dimension one, since the sets grow and lie in lines. Use the same single-label calculation as in §4 with canonical contribution at least $j(d-2)\rho_0\log X/d-O(1)$. Letting $\rho_0$ tend to $\rho$ yields $\rho\le1/d-j(d-2)\rho/d$, a contradiction. This proves the corollary.
