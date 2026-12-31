# Prescribing elliptic-curve ranks over every finite subfield of a quadratic tower

**Kevinzhou123160** · 31 December 2026 · Prepared with OpenAI Codex assistance

**A supplement on local conditions and normal closures**

Let
$$
 E:\qquad y^2+(x+1)y=x^3+x^2+1 .
$$
This is [Cremona 38b1, LMFDB 38.b2](https://www.lmfdb.org/EllipticCurve/Q/38b1/). We use two places of multiplicative reduction to control the local behavior of a tower while prescribing the rank of this single rational elliptic curve. A direct descent for its initial group is included in Section 5.

## 1. Statement

**Theorem.** Fix an arbitrary sequence $\epsilon_j\in\{0,1\}$ for $j\ge1$. Let $b$ be any real-valued function on the rational primes with $b(p)\ge2$ and $b(p)\to\infty$ as $p\to\infty$. There is an algebraic extension $K_\infty/\mathbb Q$ with all of the following properties.

1. Its finite subfields are exactly one chain
   $$
     \mathbb Q=K_0\subset K_1\subset K_2\subset\cdots,\qquad
     [K_j:\mathbb Q]=2^j,\qquad K_\infty=\bigcup_{j\ge0}K_j .
   $$
2. With $r_j=\sum_{i=1}^j\epsilon_i$ we have
   $$
     E(K_j)\simeq\mathbb Z/5\mathbb Z\oplus\mathbb Z^{r_j},\qquad
     E(K_j)/E(K_{j-1})\simeq\mathbb Z^{\epsilon_j}\quad(j\ge1).
   $$
3. The normal closure $N$ of $K_\infty$ over $\mathbb Q$ is totally real and has the Northcott property. Thus $N$ contains only finitely many elements of bounded absolute logarithmic Weil height.
4. At every rational prime $p$, each completion of $N$ has degree at most $b(p)$ over $\mathbb Q_p$ and ramification index at most two. At $2$ and $19$ the completions are unramified of degree at most two.
5. The action of $\operatorname{Gal}(N/\mathbb Q)$ on the tree of embeddings of the $K_j$ is the full automorphism group of the rooted infinite binary tree.

The groups in part 2 refer to the chain of subfields of $K_\infty$. No rank assertion for the larger field $N$ is needed. The construction is a deduction from the quadratic-twist methods of Mazur and Rubin and the evenness of the $2$-torsion dimension of Tate–Shafarevich groups over number fields. We specify these inputs next.

## 2. Quadratic twists with finitely many local prescriptions

We use [Mazur and Rubin, *Ranks of twists of elliptic curves and Hilbert’s tenth problem*, arXiv:0904.3709v3](https://arxiv.org/pdf/0904.3709v3), abbreviated MR. Write
$$
 s(C)=\dim_{\mathbb F_2}\operatorname{Sel}_2(C/K)
$$
for an elliptic curve $C$ over a number field $K$. We invoke their $\mathrm{XT}_2(K)$, meaning that $\dim_{\mathbb F_2}\mathrm{Sha}(C/K)[2]$ is even for every such $C$. This follows from [OpenAI, *Finiteness of Tate–Shafarevich groups of abelian varieties over number fields*, Theorem 1.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/README.md) and the [Cassels–Tate pairing for a polarization induced by a rational divisor](https://arxiv.org/pdf/math/9911267#page=3). For the former input see also the [independent verification report](https://math.mit.edu/~drew/openai-bsd/). For an elliptic curve use the origin divisor. The pairing on the full finite group is perfect and alternating, so its primary elementary divisors occur in equal pairs. Only this evenness consequence is used.

**Local lemma.** Let $A/K$ have $A(K)[2]=0$, and let $v_0$ be a finite place of multiplicative reduction with odd valuation of the minimal discriminant. Fix a finite set $S$ of places excluding $v_0$, with prescribed squareclasses in $K_v^\times/K_v^{\times2}$ for $v\in S$. For either $\epsilon=0$ or $1$ there are infinitely many $d\in K^\times/K^{\times2}$ such that

* $d$ realizes these local squareclasses and gives either the split or the unramified quadratic algebra at $v_0$,
* $A^d(K)\simeq\mathbb Z^\epsilon$,
* some odd rational prime $p$ outside any preassigned finite set is unramified in the normal closure of $K/\mathbb Q$, and exactly one prime of $K$ over $p$ has odd valuation on $d$. That prime has absolute residue degree one.

Here and below one prescribes a quadratic étale algebra by the squareclass in its presentation $K_v[T]/(T^2-d)$.

**Proof.** First choose $c$ by weak approximation with the prescribed local classes and trivial class at $v_0$. Replace $A$ temporarily by $C=A^c$. Quadratic twisting preserves the $2$-torsion representation. At $v_0$ this is a local isomorphism. Write $M=K(A[2])$. Irreducibility of the two-division cubic follows from $A(K)[2]=0$, and its discriminant class equals the class of the curve discriminant $\Delta$. The latter has odd valuation at $v_0$. Hence $\operatorname{Gal}(M/K)=S_3$.

We will adjust $s(C)$, keeping every subsequent twisting class a square at $S$. At each operation we may enlarge the finite set of protected places. The following three steps give the details.

**Changing parity.** If $s(C)\not\equiv\epsilon\bmod 2$, choose a totally positive prime element $\pi$ of $K$ with the following local behavior. It represents the nonsplit unramified quadratic class at $v_0$ and is a square unit at all other finite places in $S$, all other bad places of $C$, and all other dyadic places. To see existence, choose unit residues to sufficient precision at these finitely many places. The unramified class has a unit representative also at a dyadic place. Use the Chinese remainder theorem to obtain a totally positive element in these residues, adding a sufficiently large positive rational multiple of the modulus if necessary. A prime ideal in the same narrow ray class has a totally positive generator in the indicated residues. Choose it away from the finite set in question. Denote this odd prime by $\mathfrak l$.

The Hilbert symbol $(\Delta,\pi)_{v_0}$ equals $-1$, since the norms from an unramified quadratic extension are precisely the elements of even valuation. At every place other than $v_0,\mathfrak l$ the symbol is $1$. Indeed at an odd place of good reduction the discriminant has even valuation and $\pi$ is a unit, and at the remaining places $\pi$ is locally a square. By reciprocity $(\Delta,\pi)_{\mathfrak l}=-1$. Thus Frobenius at $\mathfrak l$ acts on the three nonzero two-torsion points as a transposition. One may see this from the unramified sign character corresponding to $K(\sqrt\Delta)$, since the local valuation of $\pi$ is one.

By [MR, Lemmas 2.10 and 2.11, p. 7](https://arxiv.org/pdf/0904.3709v3#page=7), the local norm index is zero at $v_0$ by odd multiplicative valuation and unramified twisting. It is one at $\mathfrak l$ by the transposition and ramification there, and zero elsewhere. Kramer's parity formula [MR, Theorem 2.7, p. 6](https://arxiv.org/pdf/0904.3709v3#page=6) therefore reverses the parity of the Selmer dimension. Replace $C$ by $C^\pi$ in this case. If the initial parity agrees, leave $C$ unchanged.

**Decreasing by two.** Now $s(C)\ge\epsilon$ with the desired parity. Apply the proof of [MR, Proposition 5.2, p. 14](https://arxiv.org/pdf/0904.3709v3#page=14) whenever $s(C)\ge2$. In that proof enlarge the ray modulus $8\Delta_C\infty$ to include all finite places of $S$ and $v_0$ to sufficient precision, using any integral discriminant of the current curve. This modification is allowed because [MR, Lemma 3.6, p. 10](https://arxiv.org/pdf/0904.3709v3#page=10) supplies an automorphism trivial on $MK^{\rm ab}$ evaluating two independent Selmer classes to a basis of $C[2]$. In particular it is trivial on the enlarged ray class field. Chebotarev gives a good odd prime with that Frobenius in a finite Galois extension containing the ray field, $M$ and the splitting fields of the two cocycles. Its totally positive generator is a local square at the protected places. Localization at this prime is onto the two-dimensional unramified subspace, so [MR, Corollary 3.4(i)](https://arxiv.org/pdf/0904.3709v3#page=9) decreases $s$ by two. Iterate until $s(C)=\epsilon$.

**Preserving the result and introducing a new prime.** Write the current curve as $A^{d_0}$ and take a ray class field $R$ whose modulus is a multiple of $8\Delta_{A^{d_0}}\infty$ for an integral model of the current curve. Make the modulus large enough to impose local squareness also at $S$ and $v_0$. A $3$-cycle on $M$ is trivial on $M\cap R$, since every abelian quotient of $S_3$ kills $A_3$. Hence Chebotarev gives infinitely many primes $\mathfrak p$ splitting completely in $R$ and having Frobenius a $3$-cycle in $M$. Require absolute residue degree one. This is possible since the Chebotarev set has positive density, whereas primes of residue degree at least two have density zero. Exclude all rational primes underneath the support of $d_0$, the primes ramified in the normal closure of $K$, and the preassigned finite set. Also exclude the finitely many primes below the protected places and above $2$.

Take the corresponding totally positive ray generator $\rho$ of $\mathfrak p$. By the proof of [MR, Proposition 4.2, p. 11](https://arxiv.org/pdf/0904.3709v3#page=11), twisting by $\rho$ leaves the Selmer dimension unchanged. All bad and dyadic places and the infinite places split, and the only ramified prime has no nonzero local two-torsion. Then $d=d_0\rho$ has the asserted valuations over $p$ below $\mathfrak p$. Distinct choices with distinct underlying rational primes give distinct squareclasses.

Finally, the Kummer exact sequence and $\mathrm{XT}_2(K)$ give rank exactly $\epsilon$, since $A^d(K)[2]=0$ and $s(A^d)=\epsilon\le1$. Only finitely many twists have any nonzero torsion by [MR, Lemma 5.5, pp. 16–17](https://arxiv.org/pdf/0904.3709v3#page=16). Indeed the torsion points of $A$ of degree at most two over $K$ form a finite set by canonical heights and Northcott, and each nonzero point belongs to at most one such anti-invariant group. Indeed any nonzero two-torsion point would have degree three by irreducibility of the two-division cubic, so the two signs on a nonzero point of degree at most two are distinct. Removing those twists proves the lemma. $\square$

If $F=K(\sqrt d)$ and $\sigma$ is its involution, put $M^-=\{P\in A(F):\sigma P=-P\}$. Then $M^-\simeq A^d(K)$, while
$$
 2M^-\subseteq (1-\sigma)A(F)\subseteq M^-,
 \qquad A(F)/A(K)\simeq (1-\sigma)A(F).
$$
For $\epsilon=0,1$ the quotient is therefore $\mathbb Z^\epsilon$ and the sequence splits as a sequence of abelian groups.

## 3. The new prime and the normal closure

Suppose $K$ has normal closure $N_0$ over $\mathbb Q$, and form $F=K(\sqrt d)$ with the prime $p$ supplied by the lemma. Write $\Omega$ for the set of embeddings of $K$ in $N_0$. The normal closure of $F$ is
$$
 N_1=N_0\big(\sqrt{\tau(d)}:\tau\in\Omega\big).
$$
For each prime $w$ of $N_0$ over $p$, exactly one $\tau\in\Omega$ has $v_w(\tau(d))$ odd. In fact, the number of embeddings inducing a given prime of $K$ at $w$ is its local degree. The unique prime of odd valuation has degree one, and $p$ is unramified in $N_0$. By conjugating $w$, each embedding occurs in this way. Every nonempty product of distinct $\tau(d)$ therefore has an odd valuation somewhere, proving independence of their squareclasses. By Kummer theory,
$$
 \operatorname{Gal}(N_1/N_0)\simeq(\mathbb Z/2\mathbb Z)^\Omega.
$$
In its action on the extensions of the embeddings this is the full group of independent interchanges of the two children of each vertex in $\Omega$.

At each $w$ the local extensions from even valuations are unramified because $p$ is odd. The one with odd valuation is ramified. Hence the inertia group above $w$ acts by the one corresponding interchange and generates a group of order two. Its conjugates together generate $\operatorname{Gal}(N_1/N_0)$. It follows that any subfield of $N_1$ normal over $\mathbb Q$ and unramified at $p$ lies inside $N_0$. Indeed its fixing subgroup contains all these inertia groups.

## 4. Constructing the tower

For the displayed curve $E$ we have $c_4=1$ and $\Delta=-608=-2^5\cdot19$. Both places of multiplicative reduction have odd discriminant valuation. Also $E(\mathbb Q)\simeq\mathbb Z/5\mathbb Z$ by Section 5. The two-division cubic is irreducible and remains so over each field of degree a power of two, since a root would generate a cubic subfield. In particular $E(K_j)[2]=0$ throughout.

Write $N_j$ for the normal closure of $K_j$ over $\mathbb Q$, with $N_0=\mathbb Q$. At the start of step $j$ we maintain at least two places of $K_{j-1}$ over $\{2,19\}$ of absolute local degree one. Initially these are $2$ and $19$. Choose one of these places for $v_0$. All other places over $\{2,19\}$ are required to split in $K_j/K_{j-1}$. The distinguished place is either split or unramified quadratic by the lemma. The other degree-one place splits into two degree-one places, sustaining the induction. At all these places $E$ retains multiplicative reduction, and the chosen degree-one place has exactly its original discriminant valuation.

Impose splitting at all archimedean places and at every place above a rational prime $p\notin\{2,19\}$ satisfying either of the following conditions.
* The prime $p$ is ramified in $N_{j-1}$.
* We have $b(p)<2^{j+1}$.

These are finite lists. At the same step consider the finite set
$$
 B_j=\{\alpha\in\overline{\mathbb Q}:
 [\mathbb Q(\alpha):\mathbb Q]\le 2^{\,2^j-1},\ h(\alpha)\le j\}.
$$
Here $h$ denotes the absolute logarithmic Weil height, and finiteness follows from Northcott's theorem. For the new rational prime in the local lemma exclude all primes ramifying in the normal closures of the fields generated by members of $B_j$.

Apply the local lemma to $A=E$ over $K_{j-1}$ with $\epsilon=\epsilon_j$, and set $K_j=K_{j-1}(\sqrt d)$. Its final group calculation proves part 2. By Section 3, the group of $N_j$ over $N_{j-1}$ realizes every independent interchange of siblings. The action at height $j$ restricts onto the group at height $j-1$. Induction gives the full automorphism group of the rooted binary tree of height $j$, whose order is $2^{2^j-1}$. Passing to inverse limits proves part 5 for $N=\bigcup_j N_j$.

**Subfields.** The only blocks containing a fixed leaf in this finite tree action are the sets of descendants of its ancestors, including the leaf itself. Indeed, if a block contains at least two leaves, take the lowest vertex whose descendant set contains the block. The block meets both child subtrees. Automorphisms supported in either child subtree fix a leaf of the block in the other, so preserve the block. By transitivity within each child subtree the block contains every descendant of the vertex. The Galois correspondence identifies intermediate fields between $\mathbb Q$ and $K_j$ with subgroups containing the leaf stabilizer, hence with these blocks. The field from the ancestor at depth $i$ is $K_i$. Every finite subfield of the union is contained in one stage, proving part 1.

**Northcott property.** If $\alpha\in B_j\cap N_j$, its full normal closure lies in $N_j$ and is unramified at the new prime of step $j$. By Section 3, $\alpha\in N_{j-1}$. Since $[N_j:\mathbb Q]=2^{2^j-1}$, an element first entering $N$ at step $j\ge1$ must therefore have height greater than $j$. Elements of any bounded height all lie in one finite stage and are finite in number. The splitting at infinity makes $K_j$ totally real, hence the same is true of its normal closure and the union. This proves part 3.

**Completions.** At $2$ and $19$ the prescribed splitting gives only unramified completions of degree one or two at every stage of the original tower. Their local composita also have degree at most two. For any other $p$, if all places above $p$ split in a step, passing to the normal closure introduces no new local extension either. This follows by forming the compositum of all conjugates inside a fixed algebraic closure of $\mathbb Q_p$.

As long as $N_j$ is unramified at $p$, every completion there has degree at most $2^j$, since the original local fields are unramified with degrees powers of two at most $2^j$. At the first step $j$ where ramification occurs, the completion of $N_{j-1}$ is unramified of degree at most $2^{j-1}$. The new completion is a compositum of quadratic extensions of that local field. For odd $p$ the local squareclass group has order four and the unique unramified quadratic extension occurs in the maximal multiquadratic extension. Hence the relative degree is at most four and the ramification index at most two. All later steps split at this prime. Any step $j$ at which the completion can increase has $2^{j+1}\le b(p)$ by the imposed splitting. Its resulting degree is bounded by $2^{j+1}$ in either case. For fixed $p$, eventually all steps split there. This proves the bounds for $N$ itself and completes part 4. $\square$

## 5. A direct computation of the initial Mordell–Weil group

The coordinates
$$
 X=4x,\qquad Y=4(2y+x+1)
$$
give the model
$$
 Y^2=f(X)=X^3+5X^2+8X+80.
$$
The cubic is irreducible modulo $3$. Let $u^3+u^2-2u+2=0$ and put $L=\mathbb Q(u)$, $\theta=u^2+4u-2$. Direct substitution gives $f(\theta)=0$. The defining cubic of $u$ has discriminant $-152$. Its order is maximal, since the only other possible index is two and $-38$ is not a field discriminant modulo four. The discriminant of $f$ is $-2^{13}\cdot19$, so $\mathcal O_L[1/2]=\mathbb Z[1/2][\theta]$.

The field $L$ has signature $(1,1)$ and Minkowski bound
$$
 \frac4\pi\frac{3!}{3^3}\sqrt{152}<4.
$$
There is no ideal of norm three by irreducibility of the cubic of $u$ modulo three. The factorization modulo two is $U^2(U+1)$. The ramified prime of norm two is $(u)$, since $N_{L/\mathbb Q}u=-2$, and the other prime of norm two is principal by the factorization of $(2)$. Thus the class number is one.

Let $(X,Y)$ be a rational affine point. The norm of $\delta=X-\theta$ is $Y^2\ne0$. We first show that its fractional ideal is a square. At an odd rational prime $\ell$ with $v_\ell(X)<0$, the leading term of $f$ shows that $3v_\ell(X)$ is even, so all valuations of $\delta$ there are even. If $X$ is $\ell$-integral, at most one prime above $\ell$ divides $\delta$, and that prime has residue degree one. Indeed the reduction $\theta\mapsto X\bmod\ell$ determines the whole residue map by the equality of orders away from two. Evenness now follows from the norm.

At two, first consider the unramified degree-one place. There $u\equiv3\bmod4$ by its equation, hence $\theta\equiv3\bmod4$. We claim
$$
 \delta\in\mathbb Q_2^{\times2}(1+4\mathbb Z_2).
$$
If $x$ is $2$-integral then $X\in4\mathbb Z_2$, which proves the claim. Otherwise $v_2(x)$ is negative and even. Indeed the original equation forces $v_2(y)<v_2(x)$ and then $2v_2(y)=3v_2(x)$. Thus $v_2(X)\le0$. Dividing $f(X)$ by $X-\theta$ gives
$$
 G(X)=X^2+(5+\theta)X+(8+5\theta+\theta^2).
$$
Both lower coefficients are divisible by four at this place, so $G(X)/X^2\in1+4\mathbb Z_2$. The claim follows from $\delta G(X)=Y^2$. In particular the valuation of $\delta$ here is even, and the norm forces even valuation at the remaining prime over two.

By class number one we have $\delta=\eta z^2$ with $z\in L^\times$ and $\eta$ a unit of norm one. These units form an infinite cyclic group by Dirichlet's theorem, since the only roots of unity are $\pm1$ and $-1$ has norm $-1$. The element $\eta_0=1-u+u^2$ is such a unit. Its inverse is $3-u-u^2$ and its real image is positive. It is $3\bmod4$ at the degree-one dyadic place. Hence it represents the unique nonsquare class in the group of norm-one units. The local condition just proved excludes that class, since every odd $2$-adic unit square is $1\bmod4$. Thus $X-\theta$ is a square in $L$.

For completeness take the three conjugates $r_i$ of a square root of $X-\theta$, with common sign chosen so that $\prod_i r_i=-Y$. Put $s_1=\sum_i r_i$, $s_2=\sum_{i<j}r_i r_j$, both rational. Expansion yields
$$
 f(X+h)-(-Y-s_1h)^2=h(h-s_2)^2 .
$$
The line on the left is tangent at the rational point with abscissa $X+s_2$ and passes through $(X,-Y)$. Hence $(X,Y)$ is twice a rational point by the chord-and-tangent law, including the case of triple contact. Every rational point is divisible by two. Finite generation now gives rank zero.

Finally $P=(1,1)$ on the original model satisfies $2P=(-1,1)$ and $3P=(-1,-1)=-2P$, so it has order five. At the good primes $3,5$, direct substitution gives respectively $4$ and $9$ affine points. Thus $\#E(\mathbb F_3)=5$ and $\#E(\mathbb F_5)=10$. Injectivity of prime-to-residue-characteristic torsion under good reduction first bounds the prime-to-three torsion by five, then rules out three-primary torsion. This proves $E(\mathbb Q)\simeq\mathbb Z/5\mathbb Z$.

## 6. A single normal extension containing all rank sequences

**Corollary.** Fix the function $b$ of Section 1. One can choose a single totally real Galois extension $\mathcal N/\mathbb Q$ with the Northcott and completion bounds of parts 3 and 4 which contains a field $K_\omega$ satisfying the whole theorem for each infinite binary sequence $\omega$. Each path field has the specified full binary-tree group for its own normal closure inside $\mathcal N$. For two different sequences the corresponding fields are linearly disjoint over the finite field indexed by their longest common prefix. Moreover
$$
 E(\mathcal N)\simeq\mathbb Z/5\mathbb Z\oplus
 \bigoplus_{i=1}^\infty\mathbb Z.
$$

**Proof.** Index fields by finite words and start with $K_{\varnothing}=\mathbb Q$. Enumerate nonempty binary words in order of increasing length, breaking ties lexicographically. At operation $m$ write the next word as $s\epsilon$ with $\epsilon\in\{0,1\}$. Construct $K_{s\epsilon}$ by a quadratic step over $K_s$ using this $\epsilon$. The local degree-one places over $\{2,19\}$ are maintained separately along each path. At every step impose splitting also above $3$ and $5$.

Write $\mathcal N_{m-1}$ for the normal compositum of all fields constructed before operation $m$. Use $m$ in place of the step index in the height and local bounds of Section 4. Require the new prime of the local lemma to be unramified in the entire $\mathcal N_{m-1}$ and require splitting above all rational primes already ramified in that compositum. These extra finite exclusions are permitted. In Section 3 the same argument applies with $\mathcal N_{m-1}$ in place of the normal closure of $K_s$, since it is Galois and contains all the conjugates of $K_s$. Thus
$$
 [\mathcal N_m:\mathcal N_{m-1}]=2^{[K_s:\mathbb Q]}
 \le 2^{\,2^{m-1}}.
$$
Inertia at the new prime still generates this kernel by conjugation. The bound $[\mathcal N_m:\mathbb Q]\le2^{2^m-1}$ follows by multiplication. The Northcott argument therefore applies to $\mathcal N=\bigcup_m\mathcal N_m$. At the two special primes all the local fields still lie in the unique unramified quadratic extension. Elsewhere the local arguments of Section 4 apply at operation $m$, since the old compositum, if unramified, has local degree at most $2^{m-1}$. This proves the local assertions.

For each infinite word $\omega$, take the union $K_\omega$ over its finite prefixes. Restricting Section 3 to this path gives the full binary-tree action at each level, so all conclusions concerning its subfields and groups hold as before. At every operation the assigned quadratic extension remains quadratic over the previous normal compositum, by the odd valuation at a prime unramified in that compositum. Consequently the compositum of the fields indexed by any finite prefix-closed set of words has degree $2^k$ over $\mathbb Q$, where $k$ is the number of nonempty words in the set. Apply this to the union of two finite paths. Counting common edges gives linear disjointness over the field of the longest common prefix, first at finite stages and then for the infinite paths.

Finally both $3$ and $5$ split completely in $\mathcal N$. Good reduction there and the counts in Section 5 show that the torsion of $E(\mathcal N)$ is exactly $\mathbb Z/5\mathbb Z$. Let $H$ be the quotient by torsion. A bounded canonical height on $H$ allows only finitely many elements, by the bounded difference between canonical height and half the height of the $x$-coordinate and the Northcott property of $\mathcal N$. Every finite-rank subgroup $D$ of $H$ is finitely generated. Choose a basis in $D$ of $D\otimes\mathbb Q$, subtract integer multiples of the basis elements to put all rational coefficients in $[0,1)$, and apply the triangle inequality for the square root of the canonical height on the rational span. The resulting representatives have bounded height, hence there are finitely many. As $H$ is countable, enumerate its elements and intersect $H$ with the successive finite-dimensional rational spans. These intersections are finitely generated free abelian groups and each is saturated in the next, so the successive inclusions split. Thus $H$ is free. Its rank is infinite by the path with every increment one, proving the displayed decomposition. $\square$

## 7. Normal closures of finite families

The same construction gives quantitative statements for the larger fields. For a finite prefix-closed set $U$ of binary words containing the empty word let $N_U$ be the compositum of the normal closures of $K_w$ with $w\in U$. Then
$$
 [N_U:\mathbb Q]=
 2^{\,\sum_{w\in U,\ w\ne\varnothing}2^{|w|-1}},\qquad
 \operatorname{rank}E(N_U)\ \ge\
 \sum_{w\in U,\ w\ {\rm ends\ in}\ 1}2^{|w|-1}.
$$
Indeed, when adjoining the normal closure of $K_{s\epsilon}$, the relative degree is at most $2^{[K_s:\mathbb Q]}$ by adjoining one square root per embedding of $K_s$. Section 6 gives equality even over the entire compositum of earlier normal closures, so equality holds for any such prefix-closed subfamily. For two paths the degree formula implies that their normal closures are linearly disjoint over the normal closure of their common prefix field, by first considering finite truncations.

For the rank bound, choose a nontorsion point $P$ in the anti-invariant subgroup for each step $K_{s1}/K_s$. Take one image of $P$ for each embedding of $K_s$, extending that embedding in one of the two possible ways. The independent sibling interchanges of Section 3 invert one of these points at a time and fix all the others, while fixing the earlier normal compositum. In a rational linear relation modulo the old Mordell–Weil space, subtracting the transform by a single interchange forces the corresponding coefficient to vanish. Thus this operation adds at least $2^{|s|}$ independent vectors. Summing the contributions proves the bound.

In particular for all words of length at most $h$ the normal compositum has rank at least $(4^h-1)/3$. Along the single path with every increment equal to one the degree-$2^h$ field has rank exactly $h$, while its normal closure has rank at least $2^h-1$.
