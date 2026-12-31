# Counting new algebraic points by discriminant via partial labellings of divisors

**Kevinzhou123160** · 31 December 2026 · Prepared with OpenAI Codex assistance. All upper bounds are relative to the external input (V). This application has not been formalized.

## 1. Statement and scope

Let $K$ be a number field, $C/K$ a smooth projective geometrically integral curve of genus $g\ge2$, and $d\ge2$. For a finite extension $L/K$ write
$$
 D_L=N_{K/\mathbb Q}\mathfrak d_{L/K}.
$$
An $L$-new point is a point $P$ of $C$ with $K(P)=L$. Fix a transitive permutation group $G\le S_d$, up to conjugacy. Let $N_{C,G}(X)$ count degree-$d$ closed points of $C$ whose residue fields $L$ satisfy $D_L\le X$ and have Galois group $G$ in the action of the normal closure on their embeddings. Counting $K$-isomorphism classes of such fields admitting a new point gives a number at most $N_{C,G}(X)$.

For a permutation $\sigma$ on a finite set $I$ write $\mathrm{ind}_I(\sigma)$ for $|I|$ minus its number of cycles, including fixed points. Omit the subscript for $I=\{1,\ldots,d\}$. Define
$$
 s(G)=\min_{\sigma\in G,\ \sigma\ne1}|\mathrm{supp}(\sigma)|,\quad
 a(G)=\min_{\sigma\in G,\ \sigma\ne1}\mathrm{ind}(\sigma),\quad
 \beta=\max_{\sigma\in G,\ \sigma\ne1}
 \frac{1-1/\mathrm{ord}(\sigma)}{\mathrm{ind}(\sigma)}.
$$
For $1\le r\le d$, let $\mathcal O$ range over the $G$-orbits on ordered lists of $r$ distinct letters. Put
$$
 b_r(G)=\max_{\mathcal O,\ \sigma\ne1}
 \frac{\mathrm{ind}_{\mathcal O}(\sigma)}
 {|\mathcal O|\,\mathrm{ind}(\sigma)},\qquad
 \kappa=\frac{g-1}{d(g+d-1)}.
$$

**Theorem.** Assume the bounded-degree Vojta inequality (V) below. For every $\epsilon>0$,
$$
 N_{C,G}(X)\ll_{K,C,d,\epsilon} X^{A(G)+\epsilon},\qquad
 A(G)=\max_{1\le r\le d}\big(b_r(G)-r\kappa\big)
 \le \frac{d}{s(G)(g+d-1)}<\beta=\frac1{s(G)}<\frac1{a(G)}. \tag{1}
$$
In particular the question of an upper bound $O(X^{\beta-\delta})$ has a positive answer under (V), with $\delta=(g-1)/(2s(G)(g+d-1))$. In degree two we get $O_\epsilon(X^{1/(g+1)+\epsilon})$. The implied constants need not be effective.

**Density consequence.** In the family of all degree-$d$ extensions, or of the $S_d$ extensions alone, over any number field $K$, the proportion admitting a new point tends to zero with a power saving. This includes arbitrary fixed local specifications of degree-$d$ étale algebras at finitely many places. More generally, for a prescribed group it suffices to have a lower bound $\gg X^{c}$ for the size of the family with $c>A(G)$. In particular the weak Malle lower bound $X^{1/a(G)-o(1)}$ suffices for that family. For a finite union of families one can compare the largest numerator and denominator exponents. If the group is given only as an abstract group, take the finite union over the appropriate transitive actions.

These conclusions concern the [Khawaja–Siksek conjecture, Definition 2 and Conjecture 3](https://arxiv.org/pdf/2511.15635#page=2). The numerator estimate (1) by itself does not supply denominator lower bounds for all prescribed groups and local conditions. For the full degree-$d$ family the elementary denominator proof in §9 suffices.

## 2. Sources and the height input

[Khawaja–Siksek II](https://arxiv.org/pdf/2612.18897) give sufficient conditions using abc and field-counting hypotheses. [Mocanu–Ţurcaş](https://arxiv.org/abs/2610.08753) treat covers of elliptic curves under additional hypotheses. The [Barcau–Ţurcaş quadratic preprint](https://arxiv.org/abs/2612.34903) already claims the degree-two density conclusion over arbitrary number fields with a logarithmic saving, without (V). Our degree-two statement counts closed points and gives a power bound assuming (V). No priority claim is made. Sections 10–12 give lower bounds from linear systems, matching growth exponents for fixed covers, and a refinement by the dimension of a linear system.

The concentration on a variable low-dimensional subvariety, random congruence hyperplane, fibre power, and final coefficient grid follow [Barreto–Price, *Concentration of rational points, Hypothesis K, and the weak Manin conjecture*, §§4–5](https://hexagonmath.org/pdf/2612.02325v1#page=9). Their Lemma 4.1 is the source of §5 below. We give the details in the range needed here. The change is to perform concentration downstairs on $K$-rational divisors and apply bounded-degree Vojta upstairs on a cover labelling just enough entries to obtain a positive canonical height. This uses a discriminant budget that depends on the number of labels.

For any variety and line bundle $B$ over a fixed finite extension of $K$, use $h_{B,K}=[K:\mathbb Q]h_B^{\mathrm{abs}}$ on algebraic points. In particular, over a common field $H/K$, the finite-place terms carry the factor $1/[H:K]$. For projective space write $h_K$ for the hyperplane height. We use the following empty-boundary specialization of the standard bounded-degree truncated Vojta inequality, as stated in [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L233-L268).

**(V).** For smooth projective geometrically integral $W/K'$, where $K'/K$ is any fixed finite extension, a big line bundle $B$, any fixed degree bound $R$ and any $\eta>0$, there is a proper closed subset outside which every $w$ with $H=K'(w)$ and $[H:K']\le R$ satisfies
$$
 h_{K_W,K}(w)\le
 \frac{\log D_H}{[H:K]}+\eta h_{B,K}(w)+O(1).
 \tag{2}
$$
Indeed $[K:\mathbb Q]\log|\mathrm{Disc}(H)|/[H:\mathbb Q]$ equals the indicated term plus $\log|\mathrm{Disc}(K)|$. See also the [statement of the truncated version](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/Vojta.lean#L47-L64) and the [verification report for the external results](https://math.mit.edu/~drew/abc-lean/). The same normalization works if the relative discriminant in the cited inequality is taken over $K'$, by the tower formula. We use no effectiveness. This paper treats (V) as an external input and does not verify its proof.

## 3. Two height bounds for a single orbit

Fix a nonconstant $K$-morphism $\psi:C\to\mathbb P^1$, obtained from any nonconstant rational function. Put $h_0(P)=h_K(\psi(P))/\deg\psi$. For a fixed line bundle $M$ on $C_{\overline K}$ of degree $u$, and each $\xi>0$, we have
$$
 (u-\xi)h_0(P)-O_\xi(1)\le h_{M,K}(P)
 \le (u+\xi)h_0(P)+O_\xi(1). \tag{3}
$$
This follows by clearing denominators and bounding below heights of positive-degree divisors on a curve. One can first take a smaller rational $\xi$. The nonnegative function $h_0$ is constant on every $K$-conjugate orbit. This construction and the discriminant lower bound below work also in genera zero and one.

Let $P_1,\ldots,P_d$ be the distinct conjugates of a degree-$d$ point $P$, let $L=K(P)$, and write $z=(P_1,\ldots,P_d)$. On $C^d$ put $\Delta_*=\sum_{i<j}\Delta_{ij}$, with each two-coordinate diagonal counted once. We claim
$$
 \tfrac12\log D_L-O(1)
 \le h_{\Delta_*,K}(z)
 \le d(g+d-1+\xi)h_0(P)+O_\xi(1). \tag{4}
$$

For the first bound take a smooth proper model of $C$ outside a fixed finite set of places, which we enlarge to include all residue characteristics at most $d$. At every remaining prime $\mathfrak p$, inertia in the normal closure $M_L/K$ is tame cyclic. Fix a place $v$ of $M_L$ above $\mathfrak p$, an inertia generator $\sigma$ there, and a cycle of length $e$ on the $P_i$. All points in this cycle reduce to the same point and are defined locally over the fixed field of $\langle\sigma^e\rangle$ inside $(M_L)_v$. That local field has ramification index $e$ over $K_{\mathfrak p}$. Every pair in the cycle therefore contributes at least $e(v/\mathfrak p)/e$ to the order of the pulled-back diagonal at $v$. Indeed the two sections agree modulo the maximal ideal over the smaller field and the map into the proper model extends there. Summing over $v\mid\mathfrak p$ with weight $(\log Nv)/[M_L:K]$, the cycle contributes at least
$$
 \binom e2\frac{\log N\mathfrak p}{e}
     =\tfrac12(e-1)\log N\mathfrak p .
$$
All cycles together give $\frac12\mathrm{ind}(\sigma)\log N\mathfrak p$, half the local discriminant contribution of $L/K$ by the tame discriminant formula. At the finitely many remaining places effective-divisor local heights are bounded below off the divisor. One can also see uniformity by compactness, since only finitely many local extensions of bounded degree occur at each fixed place. The missing finite discriminant terms are bounded because local extensions of bounded degree have bounded discriminant at each fixed prime. This proves the lower bound uniformly in $P$.

For the upper bound, for each divisor $D=P_1+\cdots+P_d$ of distinct geometric points, choose a line bundle $M$ of degree $g+d-1$ with $H^0(C,M(-D))=0$. This is possible since degree-$g-1$ effective line bundles lie in a proper subset of $\mathrm{Pic}^{g-1}$, by the dimension of the symmetric power, with negative degree immediate in genus zero. Evaluation at $D$ is injective, hence an isomorphism by Riemann–Roch. The evaluation determinant of a basis of $H^0(C,M)$ is a section of $\boxtimes_i M$ nonzero at $z$. It vanishes along every $\Delta_{ij}$, hence its divisor dominates $\Delta_*$. The nonvanishing opens of these sections cover the complement of the diagonals. A finite subcover exists by Noetherianity. For one of these finitely many sections the effective residual divisor misses $z$. Comparing heights and using (3) proves the upper bound in (4).

Combining (3) and (4), for each $\tau>0$ we have, for every conjugate,
$$
 h_{K_C,K}(P_i)\ge(\kappa-\tau)\log D_L-O_\tau(1).
 \tag{5}
$$
For the upper bound apply (2) on $C$ with $R=d$, $B=K_C$ and $\eta=1/2$. Outside a fixed finite set,
$$
 h_{K_C,K}(P)\le (2/d)\log D_L+O(1).
$$
Fix a projective embedding $\mathrm{Sym}^dC\subset\mathbb P^s$ over $K$ and write $x=P_1+\cdots+P_d\in\mathrm{Sym}^d C(K)$. Functoriality under the quotient $C^d\to\mathrm{Sym}^d C$ and comparison with an ample external product on $C^d$ give
$$
 h_K(x)\ll \log(2D_L). \tag{6}
$$
The finitely many exceptions may be absorbed into the constant. Thus the sets counted in (1) are finite by Northcott.

## 4. The discriminant of partially labelled divisors

If $\sigma$ has order $e$, then
$$
 \mathrm{ind}(\sigma)
 =\frac1e\sum_{j=1}^{e-1}|\mathrm{supp}(\sigma^j)|
 \ge (1-1/e)s(G)
$$
by Burnside's lemma. A nontrivial power of prime order of an element of smallest support still has smallest support, and all its nonidentity powers have that same support. Hence $\beta=1/s(G)$. The strict inequality $\beta<1/a(G)$ follows by taking the maximum over finitely many nonidentity permutations. For an orbit $\mathcal O$ of ordered lists of length $r$, choose a uniform list. Each coordinate is uniform among the $d$ letters by transitivity. The probability that $\sigma^j$ moves the list is at most $r|\mathrm{supp}(\sigma^j)|/d$, and also at most 1. Taking the same average yields
$$
 b_r(G)\le\min(\beta,r/d),\qquad b_1(G)=1/d. \tag{7}
$$
Consequently $A(G)\ge1/(g+d-1)>0$ and
$$
 A(G)\le\max_{u\ge0}\big(\min(\beta,u/d)-u\kappa\big)
 =\beta(1-d\kappa)=\beta d/(g+d-1).
$$

Take $m$ degree-$d$ orbits in our family with respective fields $L_i$. In each orbit select an ordered list of $r$ different points. Let $E/K$ be the compositum of the fields generated by these selected points, and $H=EK'$ for a fixed number field $K'\supseteq K$. Then
$$
 \frac{\log D_H}{[H:K]}\le b_r(G)\sum_{i=1}^m\log D_{L_i}
     +O_{K,d,m,K'}(1). \tag{8}
$$
To see this, remove residue characteristics at most $d$ and primes ramified in $K'/K$. The joint normal closure of the $L_i$ has group in $S_d^m$, so at any remaining place inertia is tame cyclic. In the set of $K$-embeddings of $E$ a uniform embedding induces a uniform list in the relevant orbit $\mathcal O_i$ in each block. This uses only that each projection is a surjection of transitive Galois sets, which has equal-size fibres. For any power of an inertia generator, the probability of moving the joint list is at most the sum of the probabilities of moving its blocks. Averaging over the cyclic group, including the identity, gives the normalized permutation index of inertia on embeddings of $E$, bounded by the sum of the normalized indices in the $m$ orbits. This is at most $b_r(G)$ times the sum of the $m$ ordinary indices on $d$ letters. The tame discriminant formula proves (8) for $E$ away from the excluded places. Base extension from $E$ to $EK'$ is unramified at those same good places. At the excluded ones use the uniform degree bound $[H:K]\le [K':K]\,(d!)^m$. This proof requires no disjointness of the fields or their normal closures.

## 5. Concentration and a transverse congruence

Assume the estimate (1) fails. Since $A(G)>0$, dyadic summation reduces the proof to showing that, for each $\rho>A(G)$, the shell $X/2<D_L\le X$ has $O(X^\rho)$ points. We may thus suppose along an unbounded sequence of $X$ that our shell gives at least $X^\rho$ distinct $K$-rational divisors in the fixed projective embedding. Denote the set by $A_X$. All points have height $O(\log X)$ by (6).

### Choosing a family

For a closed set we use the sum of the projective degrees of all geometric irreducible components, including those of smaller dimension.

As in Barreto–Price §4, pass to a subsequence and take the smallest $r$ for which some geometrically integral $Y_X\subseteq\mathrm{Sym}^d C$ over $\overline K$, of dimension $r$ and bounded degree, contains at least a fixed positive proportion of $A_X$. The choice $r=d$ is available. Put $A'_X=A_X\cap Y_X$, $N=|A'_X|\gg X^\rho$, so $r\ge1$. For every fixed $D$, uniformly in proper closed $Z\subsetneq Y_X$ of degree at most $D$,
$$
 |A'_X\cap Z|=o(N). \tag{9}
$$
Otherwise a component of $Z$ contradicts minimality.

Let $D_1$ bound $\deg Y_X$ and $\nu$ be the degree-$D_1$ Veronese embedding. A projective subvariety of degree $\le D_1$ is cut out set-theoretically by forms of degree $D_1$. For instance, a general projection to dimension $r+1$ separates a fixed exterior point from the image of the variety, a hypersurface of degree at most $D_1$, and one can increase the degree by multiplication. Ambient linear-space cases are immediate. Thus $Y_X=\nu^{-1}(\langle\nu(Y_X)\rangle)$ set-theoretically. By (9) the span equals the span of $\nu(A'_X)$. Its Grassmannian parameter $t_X$ is $K$-rational and
$$
 h_K(t_X)=O(\log X) \tag{10}
$$
in Plücker coordinates, by taking minors of a spanning matrix of bounded size with rows from $\nu(A'_X)$.

Fix the dimension of the span along a subsequence. Take a minimal-dimensional closed integral $T$ over $K$ in this Grassmannian containing infinitely many of the $t_X$, and pass to that subsequence. No proper geometric closed subset of $T$ contains infinitely many of them. Indeed the closure of any subsequence of $K$-points descends to $K$, and a containment in a proper geometric closed subset makes this closure proper. In particular $T$ is geometrically integral since $K$-points on distinct conjugate components lie in their intersections.

Over a dense smooth open of $T$ the incidence family of reduced inverse images of the linear spans under $\nu$ has geometrically integral fibres of dimension $r$, equal to $Y_X$ at $t_X$. Here one may take the reduction of the incidence scheme, discard nondominant components, and use generic flatness and constructibility of geometric integrality and dimension. The geometric generic fibre of the reduction is reduced in characteristic zero. Its general fibres are reduced after shrinking, so their supports at $t_X$ give the stated identification. The family lies in $T\times\mathrm{Sym}^d C$ by density and has a dense open of divisors with distinct support since each $A'_X$ consists of such divisors. Shrink to a nonempty affine open $\Omega$ in this family, smooth over the smooth part of $T$, with geometrically integral fibres of dimension $r$, all representing divisors with distinct support. Choose affine coordinates $t$ in a Plücker chart and $x=(x_1,\ldots,x_s)$ in a fixed affine chart of the symmetric power embedding so that $\Omega$ is cut out by fixed equations and an inequation $J(t,x)\ne0$ with integral coefficients, after refinement if necessary. Its fibres at $t_X$ omit only $o(N)$ points by (9), since the complements have bounded degree. We discard these points and keep the notation $A'_X,N$.

After inverting finitely many primes the resulting models are smooth of the specified relative dimension on this open. Call a point good at $\mathfrak p$ if the pair $(t_X,x)$ has integral coordinates there and $J(t_X,x)$ is a unit. Write $q=N\mathfrak p$. A hyperplane in the affine $x$-space over the residue field is called transverse at a reduction if it contains that reduction and its differential is nonzero on the fibre tangent space there.

### Congruence lemma of Barreto–Price

Fix $0<\lambda<\mu<\rho$. For each fixed integer $D\ge1$, for all sufficiently large members of the sequence there are a prime $\mathfrak p$ with $X^\lambda\le q\le X^\mu$ and an affine hyperplane $\bar\Lambda$ over its residue field such that the good points of $A'_X$ at which $\bar\Lambda$ is transverse after reduction span the degree-$D$ monomial space of $Y_X$. This means that every polynomial of total degree $\le D$ vanishing on those points vanishes on the whole affine part of $Y_X$, even if the polynomial has coefficients in $\overline K$.

Here are proof details, following [Barreto–Price, Lemma 4.1](https://hexagonmath.org/pdf/2612.02325v1#page=10). Each point is bad at only $O(1)$ primes in this range, by (6), (10), the product formula and the fixed inequation. Write $w_{\mathfrak p}=\log q/q$. The prime ideal theorem gives
$$
 \sum_{\mathfrak p}w_{\mathfrak p}=(\mu-\lambda+o(1))\log X.
$$
The weighted sum of counts of bad points is $O(N\max w_{\mathfrak p})=o(N)$. Group the good points at each such prime by their common reduction. When $r=1$, some prime has at least $N/2$ good points. There are $O(q)$ reductions, by the bounded equations of a smooth affine fibre of dimension one. Hence some class has $\gg N/q\to\infty$ points. A transverse hyperplane through this reduction exists by smoothness, and Bézout gives spanning.

For $r\ge2$ let $h$ be the number of degree-at-most-$D$ monomials in $s$ variables. Fix $L_0>16h^2$. A class of size $>N/(L_0q)$ is called heavy. Write $B_{\mathfrak p}$ for the number of points in heavy classes. We show
$$
 \sum_{\mathfrak p}w_{\mathfrak p}B_{\mathfrak p}=o(N\log X). \tag{11}
$$
Choose two coordinate functions algebraically independent on $Y_X$, possible as $r\ge2$. Fix an integer $n\ge1$ and sample $l=\binom{n+2}2$ distinct points uniformly without replacement. Form the square matrix of monomials of degree at most $n$ in these two coordinates. Its determinant is nonzero with probability $1-o(1)$ by revealing one row at a time. At any dependent step the new point lies on a proper section by a polynomial of degree at most $n$ determined by the earlier rows, so (9) applies uniformly.

Let $c_{\mathfrak p}$ count sampled rows in good classes previously hit at $\mathfrak p$, and put $S=\sum_{\mathfrak p}c_{\mathfrak p}\log q$. If the determinant is nonzero, the product formula after subtracting the first row of each good class from its other rows gives
$$
 S\le C l n\log X+O_n(1),
$$
where $C$ is independent of $n$. In detail the other rows of a good class have all entries divisible by $\mathfrak p$ after subtraction. The remaining rows cost at most their largest entry at a finite place, and each archimedean determinant bound adds at most the factorial factor. Each monomial row has projective height at most $n h_K(x)$ since the constant entry is included. Even if the determinant vanishes, $S=O_n(\log X)$ by charging each repeat to a pair of distinct points and bounding the primes dividing a nonzero coordinate difference by its height. Thus $\mathbb E S\le (Cln+o(1))\log X$ for each fixed $n$.

Conditioned on the $i$-th sampled point being in a particular heavy class, the probability of a previous hit is at least $(i-1)/(4L_0q)$ for large $X$. Indeed the chance of missing it is at most $(1-1/(2L_0q))^{i-1}$ since $N/q\to\infty$ uniformly. Consequently
$$
 \mathbb E S\ge \frac{\binom l2}{4L_0N}\sum_{\mathfrak p}w_{\mathfrak p}B_{\mathfrak p}.
$$
Taking the upper limit for fixed $n$ and then letting $n\to\infty$ proves (11), because $n/l\to0$.

Choose a prime with at least $N/2$ good points in nonheavy classes, and let $A''$ be those points. Take an embedding into $\mathbb C$, and identify the monomial span on $Y_X$ with $\mathbb C^{h'}$, $h'\le h$. Denote the evaluation vectors by $v_x$. Every linear hyperplane through the origin contains fewer than $|A''|/h'$ such vectors by (9), since their $K$-linear rank is unchanged over $\mathbb C$. There is an invertible complex matrix $B$ making $u_x=Bv_x/\|Bv_x\|$ satisfy
$$
 \sum_{x\in A''}u_xu_x^*=(|A''|/h')I .
$$
Indeed minimize $\sum_x\log\|Bv_x\|$ with $|\det B|=1$. If the largest singular value tends to infinity, pass to a converging sequence of its right singular directions. Every vector outside the limiting perpendicular hyperplane has expansion at least a fixed multiple of the largest singular value. The others have expansion at least that value to the power $-(h'-1)$. The strict hyperplane bound forces the objective to tend to infinity. A minimum therefore exists and differentiation under left multiplication by exponentials of traceless Hermitian matrices gives the assertion.

Choose a uniformly random affine linear form over the residue field. Sum $u_xu_x^*$ over points where this form vanishes modulo $\mathfrak p$, obtaining $\Sigma$. Its expectation is $aI$ with $a=|A''|/(qh')$. At distinct reductions the evaluations are independent in pairs. The squared Frobenius norm therefore satisfies
$$
 \mathbb E\|\Sigma-aI\|_{\mathrm F}^2
 \le q^{-1}\sum_{\text{classes }B}|B|^2
 \le N^2/(L_0q^2).
$$
Removing the points where the differential vanishes on the fibre tangent space costs at most $N/q^{r+1}$ in expected operator norm since this failure together with vanishing imposes $r+1$ independent linear conditions. The expected operator norm of the resulting deviation from $aI$ is at most $N/(q\sqrt{L_0})+N/q^{r+1}<a$. Some choice therefore leaves a positive definite sum, which says precisely that these transverse points span. Ranks are unchanged over algebraic extensions of $K$. This proves the lemma.

Importantly, the degree $D$ in this congruence lemma is chosen **after** fixing the fibre power and its Vojta exceptional set. The exponents $\lambda,\mu$ and the family were chosen before the degree.

## 6. The partial labelling and the blow-up

Fix $A(G)<\lambda<\mu<\rho$. Let $b=\dim T$. For any $m\ge2$ write $\Omega^{[m]}$ for the $m$-fold fibre power over the chosen smooth open of $T$. It is smooth and geometrically integral of dimension $b+mr$, by smoothness, geometrically integral fibres and irreducibility of the base.

Over the open of $\mathrm{Sym}^d C$ consisting of divisors with distinct support, the space of ordered choices of $r$ distinct entries is a finite étale cover. It is the quotient of the ordering torsor by permutations of the $d-r$ unlabelled letters. Pull it back to $\Omega$. Over $\overline K$, one component $B$ of this pullback has a dominant generically finite map to $T\times C^r$ given by the recorded $r$ coordinates and the parameter.

To verify this, first take a component of the **fully** ordered cover over $\Omega_{\overline K}$. It is finite étale surjective since $\Omega_{\overline K}$ is smooth and integral. Over the field $\overline K(T)$ its function field has transcendence degree $r$ and is generated by the $d$ point coordinates, as the base divisor is recovered from the list. Apply the fixed finite morphism $\psi$ of §3 to each coordinate. These $d$ functions generate a subfield over which the full function field is algebraic. Select $r$ algebraically independent functions among them. Retaining just the corresponding $r$ labelled points gives a component of the partial cover. Indeed the map between these covers is finite étale, so its image on this component is open and closed and connected. Its projection to $T\times C^r$ is dominant by independence and generically finite by dimension.

In the $m$-fold fibre power of $B$ over $T$ take a geometric component $B_m$ dominating $T\times C^{rm}$. Such a component exists by dominance on the generic fibre of each factor, since a dense open in $C^r$ is attained there after passing to an algebraic closure of the generic base field. Irrespective of any splitting of the fibre power, $B_m$ is finite étale surjective over $\Omega^{[m]}_{\overline K}$, as a connected component of a finite étale cover of this smooth connected variety. All this data descends to some finite extension $K'/K$ fixed after $m$ is fixed. A point of $B_m$ over a given tuple is specified by its $r$ ordered labels in each block. No choices of the unrecorded labels are needed to define it over a field containing $K'$.

Compactify $B_m$ by taking the closure of its graph in the product of the projective parameter space $T$, the $m$ projective $x$-spaces and $C^{rm}$, and take a projective resolution $R_m$ over $K'$ leaving the smooth open $B_m$ unchanged. Choose a finite linear projection $T\to\mathbb P^b$ in Plücker coordinates by taking $b+1$ linear forms with no common zero on $T$. Its pullback of the hyperplane bundle is the Plücker bundle. In dimension zero use a point. The resulting morphism
$$
 R_m\longrightarrow \mathbb P^b\times C^{rm}
$$
is dominant generically finite between smooth varieties. Its differential has a nonzero determinant in characteristic zero, whose zero divisor is effective. Consequently outside a proper closed set, at a point $y$ over parameters $t$ with marked coordinates $P_{ij}$, we have
$$
 h_{K_{R_m},K}(y)\ge
 \sum_{i=1}^{m}\sum_{j=1}^{r} h_{K_C,K}(P_{ij})
 -(b+1)h_K(t)-O_m(1). \tag{12}
$$
In particular the term involving the base height appears only once, with coefficient independent of $m$.

Write $\check{\mathbb P}^s$ for the dual projective space. In $\Omega^{[m]}\times\check{\mathbb P}^s$ take the open on which the differential of the affine equation of the hyperplane $\Lambda$ is nonzero on each of the $m$ fibre tangent spaces, without requiring the equations to vanish. Pull this open back to $B_m\times\check{\mathbb P}^s$ and call it $U$. In it the common incidence scheme
$$
 Z_0=\{\Lambda(x_i)=0\ \text{for every }1\le i\le m\}
$$
is smooth of codimension $m$ wherever nonempty. Indeed each equation has nonzero differential in its own factor and zero differential in the other fibre factors, and passing to $B_m$ is étale. The scheme is nonempty by repeating a smooth point and choosing a transverse hyperplane there, using surjectivity of the cover.

Blow up the closure of $Z_0$ in $R_m\times\check{\mathbb P}^s$ and take a projective resolution leaving the smooth blow-up over $U$ unchanged. Denote the resulting morphism by $\pi:W\to R_m\times\check{\mathbb P}^s$. Let $E$ be the closure of the exceptional divisor over $U$, with coefficient one on each component. The relative canonical divisor is effective by the Jacobian determinant and has coefficient $m-1$ along $E$ by the smooth blow-up formula. Hence over $U\setminus Z_0$, for the unique lift $w$ of $(y,\Lambda)$, we have
$$
 h_{K_W,K}(w)\ge h_{K_{R_m},K}(y)
 -(s+1)h_K(\Lambda)+(m-1)h_{E,K}(w)-O_m(1).
 \tag{13}
$$

Take as big line bundle on $W$ the pullback of the sum of the Plücker, $m$ projective $x$-space and dual hyperplane classes. It is big since the resulting map is generically finite onto its image. Its height at such a lift is
$$
 h_{B_W,K}(w)=h_K(t)+\sum_{i=1}^m h_K(x_i)+h_K(\Lambda)+O_m(1).
 \tag{14}
$$
Apply (2) to $W/K'$ for the degree bound $(d!)^m$ and a fixed small $\eta>0$. This yields a proper closed exceptional set.

## 7. Avoiding the exceptional set downstairs

Set $M=\Omega^{[m]}\times\check{\mathbb P}^s$ and $M'=B_m\times\check{\mathbb P}^s$, over $K'$. The map $M'\to M$ is finite étale surjective. Remove from $M'$ the complement of $U$, the closure in $M'$ of $Z_0$, the locus where we exclude the ramification divisor in (12), and the image under $\pi$ of the exceptional set in (2). In the last case intersect the projective image with $M'$. All four are contained in proper closed subsets, since $\pi$ is projective birational and the excluded loci have dimension smaller than $\dim M'$. The finite union has a proper closed image in $M$. Call the complement $M^\circ$. Every geometric lift to $M'$ of every point of $M^\circ$ is suitable. In particular no rational section of the labelling cover is required.

Choose a polynomial $\Phi(t,x_1,\ldots,x_m,\Lambda)$ with coefficients in $K'$, homogeneous in the $s+1$ hyperplane coordinates, vanishing on $M\setminus M^\circ$ and nonzero somewhere on $M$. This can be done by taking the closure of the excluded locus in the affine times projective coordinate space and separating a point of the open complement by a homogeneous equation. If desired, the product over $K$-conjugates has coefficients in $K$ and remains nonzero on $M$ by geometric integrality. Its nonvanishing locus meets the fibres over a dense open in $T$ by dominance and constructibility. Consequently for all large sequence members the specialization at $t_X$ is nonzero on $\Omega_{t_X}^{\,m}\times\check{\mathbb P}^s$. This step uses the generic choice of the parameter sequence in §5, including for proper subsets defined over an extension of $K$.

Take $D\ge1$ bounding the degree of $\Phi$ in each individual $x_i$ block and in each coefficient of $\Lambda$. Apply the congruence lemma with this $D$, obtaining $\mathfrak p$, $\bar\Lambda$ and a spanning set $S_X\subset A'_X$ of transverse good points. For large $X$ the prime is outside every finite set imposed by the now fixed geometric construction. Let $p$ be its underlying rational prime. Fix an integral basis of $\mathcal O_K$. Lift each coefficient of an affine equation for $\bar\Lambda$ to $\beta_j\in\mathcal O_K$ with coordinates in $\{0,\ldots,p-1\}$ in that basis. Such lifts exist by surjectivity of $\mathcal O_K/p\to\mathcal O_K/\mathfrak p$. The grid
$$
 \mathcal L=\prod_{j=0}^s\{\beta_j+p n: n=0,\ldots,D\}
$$
consists of nonzero coefficient vectors with the prescribed reduction. Each coordinate set has $D+1$ distinct elements in characteristic zero. For every resulting hyperplane
$$
 h_K(\Lambda)\le [K:\mathbb Q]\log p+O_m(1)
 \le [K:\mathbb Q]\mu\log X+O_m(1). \tag{15}
$$
All conjugates of the coefficients are $O_m(p)$, and the finite-place height contributions of this integral vector are nonpositive.

There is a tuple from $S_X^m$ and a coefficient vector in $\mathcal L$ at which $\Phi(t_X,\cdot,\cdot)\ne0$. Indeed if it vanished on all such choices, hold the tuple fixed and use univariate interpolation in the coefficient variables one at a time. It would vanish for arbitrary hyperplane coefficients. Now hold all but one $x_i$ block fixed in $S_X$ and use the spanning property to replace that block by any point of $\Omega_{t_X}$ over $\overline K$. Repeat this successively for every block. This would give identical vanishing on the fibre, contradicting the choice of $\Phi$. The same argument works with coefficients in $K'$ since spanning is a rank condition stable under scalar extension.

Choose such a downstairs tuple and any lift in $M'$. Its unique preimage $w$ under $\pi$ is outside the Vojta exceptional set. Its field $H=K'(w)$ is exactly the compositum of $K'$ and the fields of the $mr$ selected points of $C$. This follows in both directions because the labelled coordinates are morphisms on the open, the other coordinates are $K$-rational, and the inverse of $\pi$ there is defined over $K'$. Thus $[H:K']\le(d!)^m$ and (8) applies.

We check the local gain with the full degree normalization. All the open schemes, finite étale morphisms and the smooth blow-up on $U$ spread out away from a fixed finite set of primes, as do the equality of $E$ with the exceptional divisor on that open and its defining ideal there. At **every** prime $v$ of $H$ over $\mathfrak p$, the downstairs tuple extends in the good model of $M$ by construction. Its lift to $M'$ extends by finiteness. The special point is in $U$ since transversality was imposed downstairs, and the original $w$ extends over the discrete valuation ring by properness of the blow-up. The ideal of the centre is generated in this chart by the $m$ equations $\Lambda(x_i)$. They lie in $\mathfrak p\mathcal O_{K,\mathfrak p}$ since the hyperplane and entries are $K$-rational and have the prescribed reductions. At least one is nonzero in characteristic zero. The minimum of their $v$-orders is therefore at least $e(v/\mathfrak p)$, and gives the order of the pullback of $E$ by the defining property of a blow-up. Thus
$$
 h_{E,K}(w)\ge
 \frac{1}{[H:K]}\sum_{v\mid\mathfrak p}e(v/\mathfrak p)\log Nv-O_m(1)
 =\log N\mathfrak p-O_m(1)\ge\lambda\log X-O_m(1).
 \tag{16}
$$
Other good finite places have nonnegative local contributions and the remaining local heights of the fixed effective divisor are bounded below off its support. This proves the gain for a possibly nonrational lift, with no lost residue-degree factor.

## 8. The exponent

Let $C_x,C_t$ bound the coefficients of $\log X$ in (6) and (10) along the sequence, independently of $m$. Put $C_\Lambda=[K:\mathbb Q]\mu$. The bounded terms may depend on $m$. Equations (5), (12), (13), (15) and (16) give
$$
 h_{K_W,K}(w)\ge
 \big[mr(\kappa-\tau)+(m-1)\lambda
 -(b+1)C_t-(s+1)C_\Lambda\big]\log X-O_m(1),
$$
since each $D_{L_i}$ lies in $(X/2,X]$. On the other hand (2), (8), (14) and (15) give
$$
 h_{K_W,K}(w)\le
 \big[mb_r(G)+\eta(mC_x+C_t+C_\Lambda)\big]\log X+O_m(1).
$$
As $\lambda>A(G)$, choose $\tau,\eta>0$ so small that
$$
 r(\kappa-\tau)+\lambda-b_r(G)-\eta C_x>0.
$$
Then fix $m$ sufficiently large that this positive difference multiplied by $m$ exceeds
$$
 \lambda+(b+1)C_t+(s+1)C_\Lambda+\eta(C_t+C_\Lambda).
$$
The two bounds are incompatible as $X$ tends to infinity. The order of choices is legitimate because the family and the coefficients $C_t,C_x,C_\Lambda$ are determined before $m$. The Vojta exception and congruence degree are fixed only afterwards. This proves (1).

**Example of the refined exponent.** For $S_d$,
$$
 b_r(S_d)=\frac{r(2d-r-1)}{2d(d-1)}.
$$
Indeed for a permutation moving $k$ letters, the probability of moving a random ordered list of $r$ distinct letters is $1-\binom{d-k}r/\binom dr$. As a function of integer $k$ this vanishes at zero and has nonincreasing increments $\binom{d-k-1}{r-1}/\binom dr$. Its ratio to $k$ for $k\ge2$ is largest at $k=2$. Averaging over powers by Burnside proves the upper bound and a transposition attains it. For $d=2$ the maximum in (1) occurs at $r=1$ and equals $1/(g+1)$.

## 9. A denominator for arbitrary fixed local data and the symmetric group

For clarity we include an elementary lower bound for the number of $S_d$ fields with any prescribed collection of degree-$d$ local étale algebras at finitely many places of $K$, including archimedean places. The method is related to the polynomial count of [Ellenberg–Venkatesh, §3](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n2-p11.pdf#page=16). Their Theorem 1.1 gives a stronger lower bound for unrestricted $S_d$ fields of degree $d>2$.

Write $n=[K:\mathbb Q]$. Consider monic polynomials
$$
 f(z)=z^d+a_1z^{d-1}+\cdots+a_d,\qquad a_i\in\mathcal O_K.
$$
At each specified finite place the desired étale algebra is represented by a separable monic integral polynomial, using integral primitive elements in each factor and translating them to separate their minimal polynomials. A sufficiently small coefficient neighbourhood still represents that algebra by Hensel factorization and Krasner's lemma. Impose the resulting congruences. At three other sufficiently large finite places for $d\ge3$, require squarefree factorizations of cycle types $(d)$, $(d-1,1)$ and $(2,1,\ldots,1)$. Such polynomials exist over the finite residue fields. For $d=2$ require an irreducible reduction at one new place. These are compatible fixed congruences by the Chinese remainder theorem. They force irreducibility and Galois group $S_d$. Indeed the $d$-cycle gives transitivity and the $(d-1)$-cycle makes a point stabilizer transitive on the remaining letters, so the group is doubly transitive. Conjugating the transposition now gives every transposition.

For real $Y$ large, place each $(a_i/Y^i)_{1\le i\le d}$ at the archimedean embeddings in a fixed bounded open box of positive volume realizing the requested signatures. Such a box exists by choosing at each real place a separable polynomial with the required numbers of real roots and conjugate pairs. At complex places there is only one possible étale algebra. Scaling the variable by $Y$ preserves the signatures. Lattice counting in the fixed congruence classes gives
$$
 \gg Y^{nd(d+1)/2}
$$
polynomials, since the $i$-th coefficient ranges over all embeddings in a box of scale $Y^i$. Every root has all its conjugates of absolute value $\ll Y$ by the bound for roots of the scaled polynomial. The discriminant norm of the polynomial is $\ll Y^{nd(d-1)}$ by multiplying squared root differences. This bounds $D_L$ for the generated field because the polynomial order has discriminant divisible by the field discriminant.

For any fixed $K$-isomorphism class of $L$, each such polynomial producing $L$ provides an algebraic integer in a fixed representative of $L$, and different polynomials cannot have the same element since they are monic irreducible. Under the archimedean embeddings of $L$, distinct integers have sup distance at least 1 by their nonzero integral norm. Packing in a box of scale $O(Y)$ and real dimension $nd$ bounds the number per field by $O(Y^{nd})$ with a constant independent of $L$. Thus there are $\gg Y^{nd(d-1)/2}$ fields. Taking $Y$ to be a sufficiently small fixed multiple of $X^{1/(nd(d-1))}$ gives $\gg X^{1/2}$ fields.

Since $s(G)\ge2$ in every action, the total number of fields with new points among all degree-$d$ fields is
$$
 \ll_{K,C,d,\epsilon}X^{d/(2(g+d-1))+\epsilon}.
$$
Its exponent is strictly less than $1/2$ for small $\epsilon$. The same power saving in the density holds for any union of families including the $S_d$ family with the fixed local conditions. No lower count for a general transitive group has been assumed in this argument.


## 10. Comparing closed points and fields

We record a short argument for the needed uniformity using the same height input. Stronger uniformity for varying curves under Lang's conjecture is classical, see [Pacelli, *Uniform boundedness for rational points*](https://arxiv.org/abs/alg-geom/9601004).

**Lemma.** Under (V), for fixed $C,K,d$ the number of $L$-new points is bounded uniformly over all $[L:K]=d$.

Choose $m$ with $m\kappa/2>2/d$. Apply (2) to $C^m$ with $B=K_{C^m}$, $\eta=1/2$ and degree bound $d$. Every tuple of $L$-new points has field of definition $L$. By (5) with $\tau=\kappa/2$ its canonical height is at least $(m\kappa/2)\log D_L-O(1)$. Outside a fixed proper closed set $Z\subset C^m$ its height would be at most $(2/d)\log D_L+O(1)$. For all sufficiently large $D_L$ we deduce
$$
  \big(C(L)_{\mathrm{new}}\big)^m\subset Z.
$$
Choose a section of an exterior product of fixed very ample line bundles, nonzero somewhere on $C^m$ and vanishing on $Z$. This is possible by taking a hypersurface in a Segre embedding. If the number of new points exceeds the degree of every individual factor bundle, the section vanishes identically by replacing one coordinate at a time by all points of the curve. This is a contradiction. For bounded $D_L$, (6) and Northcott finish the proof.

Consequently counting fields or counting closed points in (1) changes the answer by at most a bounded multiplicative factor. Different closed points with a common residue-field isomorphism class give distinct $L$-new points on choosing an isomorphism to one representative.

## 11. Matching lower exponents from linear systems

Suppose that $C$ carries a base-point-free $K$-linear system of degree $d$ and projective dimension $u\ge1$. Write $G$ for the arithmetic permutation group of its generic divisor over $K(\mathbb P^u)$ on the $d$ points. Then under (V) the number of distinct $K$-isomorphism classes of degree-$d$ fields with this permutation group, $D_L\le X$, and an $L$-new point on $C$ is
$$
 \gg X^{(u+1)/(2g+2d-2)}. \tag{17}
$$
The analogous lower bound for closed points only does not use (V).

Indeed the incidence variety of a marked point in a divisor of the system is a projective bundle over $C$, hence geometrically integral. Projection to the system is finite flat of degree $d$, since the universal zero scheme is a relative effective Cartier divisor of degree $d$ on a family of smooth curves. Equivalently this is the base change of the universal finite flat divisor over the symmetric power. Let $\mathcal A$ be the rank-$d$ algebra of the cover. Its trace determinant is a nonzero section of $(\det\mathcal A)^{-2}$. This convention retains multiplicities at branch points. Its degree on $\mathbb P^u$ is
$$
 e=2g+2d-2.
$$
To see this, restrict to a general pencil. It remains base-point-free because a general second section avoids the finitely many zeros of the first one. The total space over the pencil is then $C$. Riemann–Roch on $\mathbb P^1$ gives $1-g=\chi(\mathcal A|_{\mathbb P^1})=d+\deg\det(\mathcal A|_{\mathbb P^1})$. The trace determinant can thus be written as a fixed homogeneous polynomial of degree $e$.

We explain why sufficiently many specializations have the full group, without a quantitative version of Hilbert irreducibility. Over a nonempty affine open of the parameter space take the normal closure as a finite étale $G$-torsor. Ordinary Hilbert irreducibility gives one $K$-point $t_0$ with connected specialization of this torsor. In its Galois field choose by Chebotarev one good prime for each conjugacy class of $G$ realizing that class, omitting primes at which $t_0$ is outside the given good open after reduction. At these finitely many primes require a new parameter to have the same reduction as $t_0$ in the open. The finite étale model gives the same Frobenius classes in $G$. No proper subgroup can meet every conjugacy class, since the action on its cosets is transitive of degree greater than one and contains a derangement by the fixed-point average. Hence every such specialization has full group and its divisor is a single closed point.

Take primitive tuples $\mathbf a\in\mathcal O_K^{u+1}$ in these congruence classes with the modulus of every archimedean conjugate of each entry between $Y$ and $2Y$. Here primitive means the entries generate the unit ideal, and the chosen residue vector is nonzero at each specified prime. There are $\gg Y^{n(u+1)}$ projectively distinct tuples, with $n=[K:\mathbb Q]$. For completeness, first sieve out common divisibility at any fixed finite set of additional primes using lattice counting. The resulting limiting proportion is bounded below independently of that set by a positive constant times $\prod_{\mathfrak p}(1-(N\mathfrak p)^{-(u+1)})>0$. For a further common prime factor $\mathfrak q$, we have $N\mathfrak q\ll Y^n$ from any nonzero entry. Distinct elements of $\mathfrak q$ have sup distance at least $(N\mathfrak q)^{1/n}$ under all embeddings by the norm. Packing gives $O(Y^n/N\mathfrak q)$ possibilities for each coordinate. Summing over primes of norm above a fixed large cutoff therefore removes at most an arbitrarily small multiple of $Y^{n(u+1)}$. Lastly any two primitive tuples for the same projective point differ by a unit with all conjugates of absolute value at most 2. There are only finitely many such units.

Outside a fixed set of primes the incidence algebra, determinant line and polynomial spread out, and the specialization in primitive coordinates has order discriminant given locally by the value of the homogeneous trace determinant up to a unit. The maximal-order discriminant divides this. At the fixed excluded primes use bounded local discriminants. Clearing a fixed denominator of the polynomial and taking norms therefore gives $D_L\ll Y^{ne}$. Distinct parameters give distinct effective divisors. Taking $Y$ to be a small fixed multiple of $X^{1/(ne)}$ and using §10 proves (17).

**Sharp cases.** A degree-$d$ morphism $C\to\mathbb P^1$ gives $u=1$. In the regular permutation action all nonidentity elements are fixed-point-free on the letters and so (7) gives $A(G)=1/(g+d-1)$. For $G=S_d$ the calculation in §8 gives
$$
 b_r(S_d)-r\kappa=\frac{r}{g+d-1}-\frac{r(r-1)}{2d(d-1)}.
$$
The maximum is attained at $r=1$ whenever $g\ge(d-1)^2$. Thus for any such pencil in either of these cases the number of fields has exact growth exponent $1/(g+d-1)$, in the sense $X^{1/(g+d-1)+o(1)}$. In particular this applies to quadratic points when the curve admits a degree-two map to $\mathbb P^1$ over $K$. No local conditions are imposed for this lower bound.


## 12. The role of the dimension of a linear system

There is a useful refinement that also separates logarithmic from polynomial growth. For the different problem of counting by point height and imposing rigidity under a gonal map, see [*Counting algebraic points of bounded degree on curves*](https://arxiv.org/abs/2505.04219). We count by the field discriminant.

**A fixed cover.** For every fixed degree-$d$ morphism $\varphi:C\to\mathbb P^1$ over $K$, the number of distinct fields obtained from irreducible fibres above $\mathbb P^1(K)$ with $D_L\le X$ is
$$
 X^{1/(g+d-1)+o(1)}. \tag{18}
$$
The same is true if one retains only fibres with the full generic arithmetic group. Indeed §11 gives the lower bound. For the upper bound the divisors in §5 all lie on a single pencil inside the symmetric power, so $r=1$ in any polynomial-size counterexample. The saving in §8 then applies as soon as $\lambda>b_1(G)-\kappa=1/(g+d-1)$, independently of the group. Sum over the finitely many possible transitive actions. This result is conditional on (V). Related earlier bounds for Galois covers over $\mathbb Q$ under abc are due to [König and Legrand](https://arxiv.org/abs/1904.05051).

**All degree-$d$ points.** Put $u_d=0$ if there is no positive-dimensional base-point-free $K$-linear system of degree $d$, and otherwise let $u_d$ be the largest projective dimension of such a system. We use actual line bundles on $C/K$. Assume first $u_d\ge1$. In (1) we can replace $A(G)$ by
$$
 A_{u_d}(G)=\max_{1\le r\le u_d}\big(b_r(G)-r\kappa\big). \tag{19}
$$
To prove this, the classes of the divisors being counted lie in $\mathrm{Pic}^d(C)(K)$. If nonempty, translate this space to the Jacobian $J$ by one fixed class. The Abel map and (6) bound the canonical height attached to a symmetric ample line bundle on $J$ by $O(\log X)$ for the points in a shell. By Mordell–Weil and the positive definite Néron–Tate form modulo torsion, their classes number at most $O((1+\log X)^{\mathrm{rank}\,J(K)/2})$.

Suppose the bound with (19) fails at an exponent strictly greater than $A_{u_d}(G)$. Keep only the most frequent class in each counterexample shell. Its size still exceeds $X^\rho$ on a subsequence for some $\rho>A_{u_d}(G)$ by taking a slightly smaller exponent. Its divisors lie in a single complete linear system. A positive-dimensional complete system containing an irreducible degree-$d$ divisor has no base point. Otherwise the fixed part is Galois invariant, and containing one of the $d$ conjugates forces it to contain them all, leaving a zero-dimensional system. Hence each such positive-dimensional fibre has dimension at most $u_d$. The degrees of the Abel fibres in the fixed symmetric power embedding are uniformly bounded, for example by restricting the fixed projective graph of the Abel map to fixed-codimension linear sections in the target. Thus the minimal $r$ of §5 is at most $u_d$, and the rest of the proof goes through with (19).

Write $M_d(X)$ for the count of all degree-$d$ field isomorphism classes admitting new points, without a prescribed group. It follows from (17), (19) and (7) that
$$
 X^{(u_d+1)/(2(g+d-1))}
 \ll M_d(X)
 \ll_\epsilon X^{\,\max_G A_{u_d}(G)+\epsilon}
 \qquad (u_d\ge1). \tag{20}
$$
For $u_d=1$ we get the exact exponent $1/(g+d-1)$ even allowing all fields and all possible sources of points. In particular this applies when $d$ is the geometric gonality and a map of that degree exists over $K$. A system of dimension at least two would yield a pencil of smaller degree over $\overline K$ by imposing one base point and removing the fixed part.

For $d\ge2g+2$ and any degree-$d$ line bundle over $K$, Riemann–Roch gives $u_d=d-g$ and the complete linear system has generic group $S_d$. Indeed very ampleness makes the incidence of two ordered distinct points in a divisor a projective bundle over $C^2\setminus\Delta$. It is geometrically irreducible, so the geometric group is doubly transitive. A section with one double zero and otherwise simple zeros exists since the line bundle twisted by $-2P$ is base-point-free for each geometric $P$. A general section of that twist has simple zeros away from $P$ and does not vanish at $P$. Varying the original section in a pencil with second section nonzero at all zeros of the first section gives simple ramification at that parameter and no other ramification in the same fibre. Over the complex numbers a small loop around it permutes just those two roots, giving a transposition. This proves the group assertion. In particular the $S_d$ field count has the lower exponent $(d-g+1)/(2(g+d-1))$, which tends to $1/2$ along the admissible degrees. For earlier lower bounds on special classes of curves see [Beneish and Keyes](https://arxiv.org/abs/2103.16672).

**Absence of positive-dimensional systems.** If $u_d=0$, then $M_d(X)$ is either identically zero or satisfies
$$
 M_d(X)\asymp (1+\log X)^{j/2}
 \tag{21}
$$
for all large $X$, for an integer $0\le j\le\mathrm{rank}\,J(K)$. This statement counts all fields, with no group or local conditions.

To see this, write $\Gamma\subset J(K)$ for the subgroup represented by $K$-rational divisors of degree zero. It is finitely generated. For each degree $e$ let $H_e$ be the set of classes represented by effective $K$-rational divisors of that degree. If no $K$-rational divisor of degree $e$ exists it is empty. Otherwise fix one $K$-rational divisor $D_e$ of that degree. Then $H_e$ equals the intersection of $[D_e]+\Gamma$ with the geometric Abel image $W_e$. In fact for a line bundle defined over $K$ the dimension of its section space is preserved by scalar extension. By Faltings's Mordell–Lang theorem for subvarieties of abelian varieties applied after translation, $H_e$ is a finite union of cosets of subgroups of $\Gamma$.

Every class with an irreducible divisor now has exactly one effective divisor, by $u_d=0$ and the fixed-part argument. Consequently degree-$d$ closed points correspond bijectively to
$$
 H_d\ \setminus\ \bigcup_{1\le e<d}\big(H_e+H_{d-e}\big).
$$
This is a finite union of cosets minus another such union. For each original coset intersect the exclusions with it. Exclusions of equal rank are cosets of finite-index subgroups inside the given coset, so after a finite subdivision they delete whole cosets. The remaining exclusions are of smaller rank and have strictly smaller lattice-counting order. Unless the set is empty, let $j$ be the largest surviving rank. In a canonical height ball of radius parameter $T$, meaning canonical height $\le T$, this set has size $\asymp (1+T)^{j/2}$ by the positive definite height form.

Finally on these classes canonical height plus one and $\log(2D_L)$ are comparable. One direction follows from (6). For the reverse direction the Abel map on the locus $h^0=1$ has a regular inverse to the unique effective divisor. Over a fixed finite extension one can take a Poincaré bundle and use cohomology and base change on the constant-section-dimension locus. The one-dimensional space of sections gives the divisor, independent of the trivialization. On a finite open cover this inverse is represented by homogeneous forms of bounded degree in projective coordinates. Its height is bounded above by a constant times canonical height plus a constant. The quotient $C^d\to\mathrm{Sym}^d C$ is finite, so a pullback of the fixed ample height bounds the individual $h_0(P_i)$ from above up to a linear comparison. Equation (4) now bounds $\log D_L$. The class count and §10 prove (21).

---

**Status.** The argument for projective curves uses only the empty-boundary case of (V). Its applicability in families of variable labellings rests on the fixed degree bound after $m$ has been chosen. The argument makes no assertion about an independent proof of (V), nor about complete resolution of arbitrary-group cases without a denominator estimate.
