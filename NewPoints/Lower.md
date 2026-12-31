# A discriminant lower bound for integral points on a punctured genus-zero curve

**Kevinzhou123160** · 31 December 2026 · Prepared with OpenAI Codex assistance

This note gives an unconditional lower bound. It separates the Hilbert irreducibility step from the count of lattice points. The argument is a mathematical proof and has not been formally verified. No claim of priority is made.

Sections 10 and 11 strengthen the lower bound by a logarithmic factor and give matching orders for the count by height. Our field count $N_d$ is denoted by $M_d$ in the [companion upper bound](OpenCurves.md).

## 1. Statement

Let $K$ be a number field of degree $k$ over $\mathbb Q$, and let $C/K$ be a smooth projective geometrically integral curve of genus zero. Allow $C(K)$ to be empty. Let $B$ be a reduced effective divisor defined over $K$ of degree $t\ge3$, so its geometric support consists of $t$ points. Put $U=C\setminus B$. Fix a finite set $S$ of places, including the archimedean places, and a separated finite-type model $\mathcal U/\mathcal O_{K,S}$ with generic fibre $U$. Write $S_L$ for the places of $L$ above $S$.

Let $N_d(X)$ count $K$-isomorphism classes of degree-$d$ extensions $L/K$ such that
$$
 \mathrm N_{K/\mathbb Q}\mathfrak d_{L/K}\le X,\qquad
 \exists P\in\mathcal U(\mathcal O_{L,S_L})\quad K(P)=L.
$$
Here the field of definition is taken on the generic fibre. Absolute discriminants give an equivalent bound after multiplication by the fixed factor $|D_K|^d$.

**Theorem.** Suppose $d\ge t$ and there is one such closed point $P_0$ of degree $d$, with residue field $L_0$. Then for sufficiently large $X$,
$$
 \boxed{N_d(X)\gg X^{(d+1-t)/(2d-2)}.}
$$
The implied constant may depend on all fixed data, including $P_0$. At any prescribed finite set of **nonarchimedean** places one may additionally require $L\otimes_K K_v\simeq L_0\otimes_K K_v$. If $d\ge t+1$, the normal closure of $L/K$ may simultaneously be required to have permutation group $S_d$.

Section 10 strengthens this bound by an explicit logarithmic factor when boundary values can vary. The proof also permits $P_0$ to be replaced by a reduced effective $K$-divisor of degree $d$ all of whose closed points are integral over their respective fields. In the local condition one then uses the degree-$d$ étale algebra of the divisor. We do not assert an analogous statement for an arbitrary specified Galois group or archimedean signature.

## 2. A family with fixed boundary values

Let $D_0$ be the seed divisor, let $\mathcal L=\mathcal O_C(D_0)$, and choose its section $s_0$ with divisor $D_0$. Its restriction trivializes $\mathcal L|_B$. Set
$$
 m=d-t+1,\qquad V=H^0(C,\mathcal L(-B)).
$$
After extension to $\overline K$ the line bundle $\mathcal L(-B)$ becomes $\mathcal O_{\mathbb P^1}(d-t)$. Consequently $\dim_K V=m\ge1$, and this bundle is globally generated. These conclusions descend by field extension and do not require a coordinate on $C$ over $K$.

Choose a $K$-basis $v_1,\ldots,v_m$ of $V$. For $x\in\mathbb A^m$ put
$$
 s_x=s_0+\sum_{i=1}^m x_i v_i,\qquad D_x=(s_x)_0 .
$$
Every $s_x$ has the same nonzero restriction to $B$, so every $D_x$ is a degree-$d$ divisor supported in $U$. The parameters give distinct divisors. Indeed, two sections with the same divisor differ by a scalar, which must be one by restriction to $B$.

The incidence scheme $Z=\{(Q,x):s_x(Q)=0\}$ is geometrically integral. Over $U$ it is locally an affine-space bundle of relative dimension $m-1$, since evaluation of $V$ is surjective there. Its projection to $\mathbb A^m$ is finite because it is proper with finite fibres. It is finite locally free of rank $d$, as also proved below. Over the nonempty open $W$ of reduced divisors, it is a connected finite étale cover of degree $d$. The origin belongs to $W$.

## 3. Integrality and finite local restrictions

Enlarge $S$ temporarily to a finite set $T$ containing the prescribed finite places. Outside $T$, spread out the smooth proper curve, the finite étale boundary, the line bundle, and the sections, so that $s_0$ trivializes the line bundle along the boundary and all $v_i$ vanish there. Require also that the open complement of the boundary is identified with the given model over $\mathcal O_{K,T}$. This is possible by finite presentation, spreading out the generic-fibre isomorphism and its inverse. No assertion about good reduction at the original bad places is needed.

For $x\in\mathcal O_K^m$, each point of $D_x$ is integral at every place above $v\notin T$. Indeed, extend the point to the valuation ring using properness. The extended section $s_x$ vanishes along it since it vanishes generically, so the reduction cannot lie in the boundary where $s_x$ is a trivialization.

At each finite $v\in T$, restrict $x$ to a sufficiently small neighbourhood of $0$ in $K_v^m$. The fibre $D_x$ has the same étale $K_v$-algebra as $D_0$, with its points close to the corresponding points of $D_0$. Here is a justification that also covers nonsplit fibres. Choose a finite Galois extension $M/K_v$ splitting $D_0$. Around the $d$ distinct geometric points of $D_0$ choose disjoint small neighbourhoods in $C(M)$, permuted by the local Galois group. Since the zeros are simple, the nonarchimedean implicit function theorem gives one nearby zero in each neighbourhood for parameters sufficiently near $0$. These are all the zeros by the degree count. The matching is equivariant, and a matched point has exactly the same stabilizer as the original point. In particular the corresponding residue fields inside $M$ agree.

For $v\notin S$ the matched points remain integral for the **original** model. Over any of the local residue fields, the integral points of a finite-type model form an open subset of its generic-fibre points in the local topology. To see this near a given integral point, take an affine chart of the model containing its reduction. The generic point of the section belongs to that chart. Its finitely many coordinate generators remain integral on a sufficiently small neighbourhood, and the defining equations already hold there. Apply this observation in each of the finitely many fields in the matching. Thus finitely many conditions $x\equiv0\pmod{\mathfrak p_v^{e_v}}$ suffice. At prescribed places belonging to $S$, use the same argument for the étale algebra without any integrality requirement.

These local conditions really give global integral sections. For a point over a number field, integral coordinates in a completion belong to the corresponding localization if they belong to the field. Thus the point extends over each required local ring, and by finite presentation over a neighbourhood of each such prime. These extensions glue by separatedness. In particular the temporary enlargement to $T$ has not changed the integral-point problem.

## 4. A full congruence class with irreducible fibres

We give the argument to avoid any need for uniform quantitative Hilbert estimates. Let $G\le S_d$ be the arithmetic monodromy group of $Z_W\to W$ on its geometric fibre. It is transitive by connectedness. Use the connected finite étale $G$-torsor $\widetilde W\to W$ of its Galois closure, shrinking $W$ away from an additional proper closed subset if needed. The original cover on this open is the associated $d$-point cover.

By Hilbert irreducibility over $K$, take $x_*\in W(K)$ with connected $G$-torsor fibre. Equivalently the specialization is a Galois field extension of $K$ with group $G$. One can apply the ordinary polynomial form to a primitive element of the function field of $\widetilde W$ over $K(x_1,\ldots,x_m)$, after shrinking to where its equation presents the cover. This only needs irreducibility over $K(x_1,\ldots,x_m)$, including if the Galois closure contains a constant extension. See [Serre, *Topics in Galois Theory*, §§3.3–3.4](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=38).

Take a principal open neighbourhood of $x_*$ inside this open and spread it and the torsor out away from finitely many places. For **each conjugacy class of $G$**, choose a different good prime outside $T$ whose Frobenius in the specialized extension at $x_*$ belongs to that class. This is possible by [Chebotarev's theorem](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=268). Omit the finitely many primes at which $x_*$ is nonintegral or does not reduce into the chosen open. Impose $x\equiv x_*$ modulo each chosen prime. This makes sense even if $x_*$ has denominators at other primes.

For each such $x\in\mathcal O_K^m$ the specialization lies in the chosen open and has the same reduced $G$-torsor at each selected prime. Its Galois image $H\le G$, defined up to conjugacy, therefore meets every conjugacy class **in $G$**. This implies $H=G$. Indeed, if $H$ is proper the transitive action on $G/H$ has average fixed-point count one, but the identity fixes more than one point, so some element fixes none. Its class misses $H$. Using the torsor here avoids confusing cycle types in $S_d$ with conjugacy classes in $G$.

The Chinese remainder theorem combines all these conditions with those at $T$ into one coset
$$
 x\in x_0+\mathfrak a^{\oplus m}\subset\mathcal O_K^m
$$
of a nonzero integral ideal in every coordinate. All its divisors are prime and integral and have the full generic arithmetic monodromy. The parameters need not approximate $x_*$ at the original bad places.

## 5. The discriminant of the universal family

This step gives the exponent $2d-2$ even on a nonsplit conic. Let $P=\mathbb P(H^0(C,\mathcal L))$ parametrize lines of sections. The universal zero divisor $\mathcal D\subset C\times P$ has ideal $\mathcal L^{-1}\boxtimes\mathcal O_P(-1)$. Its projection $\pi$ to $P$ is finite, again by properness and finite fibres. Push the ideal sequence to $P$. Since $H^0(C,\mathcal L^{-1})=H^1(C,\mathcal O_C)=0$, one obtains
$$
 0\longrightarrow\mathcal O_P\longrightarrow\mathcal A:=\pi_*\mathcal O_{\mathcal D}
 \longrightarrow H^1(C,\mathcal L^{-1})\otimes_K\mathcal O_P(-1)
 \longrightarrow0 .
$$
The right side has rank $d-1$ by Riemann–Roch. Thus $\mathcal A$ is locally free of rank $d$, and its determinant is $\mathcal O_P(1-d)$ up to a constant one-dimensional $K$-space. The determinant of the trace pairing is a section of $(\det\mathcal A)^{-2}$, hence a homogeneous form of degree $2d-2$ up to a choice of scalar. See [Stacks Project, Tag 0BVH](https://stacks.math.columbia.edu/tag/0BVH).

Pull back to $x\mapsto[s_x]$. The actual lift $s_x$ trivializes the tautological line, and the sequence splits as a sequence of modules over $K[x_1,\ldots,x_m]$ because its quotient is free. Choose lifts $b_2,\ldots,b_d$ of a fixed basis of that quotient. In the resulting basis $1,b_2,\ldots,b_d$, the discriminant is a polynomial $\Delta(x)$ of total degree at most $2d-2$. Indeed it is the homogeneous section evaluated at the affine-linear lift $s_x$, up to a constant. Equivalently, two basis trivializations of the determinant line on affine space differ by a polynomial unit, hence by an element of $K^\times$.

Choose one nonzero $q\in\mathcal O_K$ clearing all coefficients in the multiplication table of this basis over the polynomial ring. For each integral parameter with field fibre $L_x$, the span over $\mathcal O_K$ of
$$
 1,\ q b_2(x),\ldots,q b_d(x)
$$
is closed under multiplication and is a full order in $L_x$. Its discriminant is $q^{2(d-1)}\Delta(x)$. The field discriminant ideal divides this principal ideal, as follows by comparing bases over each local discrete valuation ring. This handles every prime simultaneously, without a monogeneity assumption.

If $Y\ge1$ and $|\sigma(x_i)|\le Y$ for all $i$ and all $k$ embeddings $\sigma:K\hookrightarrow\mathbb C$, the order bound gives
$$
 \mathrm N\mathfrak d_{L_x/K}
 \le |\mathrm N_{K/\mathbb Q}(q^{2d-2}\Delta(x))|
 \le C_1 Y^{k(2d-2)} . \tag{1}
$$
Complex conjugate embeddings both occur in this product.

## 6. Uniform multiplicity and the count

Choose a fixed finite extension $F/K$ over which three points of $B$ are individually rational. Over $F$ the curve is a projective line. Choose a coordinate $u$ taking these points to $0,1,\infty$. Both $u$ and $1-u$ are invertible regular functions on $U_F$. After enlarging a fixed finite set of places $T_F$ of $F$ containing those over $S$, these functions and their inverses extend to the base-changed model over the corresponding ring of integers. This enlargement is used solely for an upper bound on multiplicity.

Fix a representative $L\subset\overline K$ of a counted $K$-isomorphism class and set $E=FL$. Every integral point over $L$ gives
$$
 (u(P),1-u(P))\in (\mathcal O_{E,T_E}^{\times})^2,
 \qquad T_E=\{w:w\mid T_F\}.
$$
The coordinate is injective on points. We have $[E:F]\le d$, so $|T_E|\le d|T_F|$, and the rank of the displayed product group is at most $2(d|T_F|-1)$ by the unit theorem. [Beukers and Schlickewei, Theorem 1.1](https://webspace.science.uu.nl/~beuke106/s-units.pdf) bound the number of solutions of $x+y=1$ in the rational-power closure of a finitely generated subgroup of rank $R$ in $(\mathbb C^\times)^2$ by $2^{8R+8}$. This bound applies in particular to the subgroup itself. Thus the number of integral points in $U(L)$ is bounded independently of $L$.

For each parameter whose field is $K$-isomorphic to $L$, transport its point by any such isomorphism into $U(L)$. Integrality is preserved. Distinct parameters cannot give the same point, since a point generating $L$ determines its degree-$d$ prime divisor on $C$, and the parameter-to-divisor map is injective. This proves uniform boundedness of the number of parameters per field.

In the Minkowski embedding the coset in §4 is a translate of a full lattice of real rank $km$. The bounds on all embeddings in (1) cut out a dilation of a fixed bounded body with nonempty interior. It contains $\gg Y^{km}$ lattice points for large $Y$, for instance by taking a smaller box in lattice coordinates. Set $Y=(X/C_1)^{1/(k(2d-2))}$ and divide this count by the uniform multiplicity bound. The result is
$$
 N_d(X)\gg X^{m/(2d-2)}.
$$
The same value of $k$ in the lattice rank and the norm bound explains why the final exponent is independent of the degree of $K$.

**Real signatures.** At a real place $v$ for which $C(K_v)$ is nonempty, let $b_v$ be the number of real punctures. We may simultaneously require the number of real embeddings of $L$ over $v$ to be
$$
 b_v+j_v,\qquad 0\le j_v\le d-t,\qquad j_v\equiv d-t\pmod 2 .
$$
Indeed, in $V(K_v)$ choose a direction for which the degree-$(d-t)$ residual divisor after removing $B$ has $j_v$ simple real points and the remaining points in nonreal conjugate pairs, all distinct and disjoint from $B$. This is possible on a real projective line. The full section has simple zeros. Restrict $x/Y$ at this embedding to a small open box about that direction inside the unit box, scaling the direction down beforehand. The rescaled section $s_x/Y$ is a perturbation by $s_0/Y$, so the number of real roots is as prescribed uniformly for large $Y$, after choosing the box with closure in the corresponding open set. At a real place where the conic has no real points the number of real embeddings is necessarily zero. These simultaneous restrictions leave a body containing a box of full real dimension, so the same exponent follows.

## 7. Generic symmetric monodromy when $d\ge t+1$

Work over an algebraic closure in characteristic zero. Because $m\ge2$, for any two distinct points of $U$ the two evaluation conditions on $V$ are independent. Consequently the incidence variety of ordered distinct pairs in a fibre is an affine-space bundle over $U^2\setminus\mathrm{diag}$, before restriction to the reduced-fibre open. It is geometrically irreducible, proving double transitivity of the geometric monodromy.

Choose a coordinate $z$ on the geometric projective line with one puncture at infinity. Write $b(z)$ for the product of the linear factors for the other punctures and $f_0(z)$ for the polynomial of the seed section. Then $\deg f_0=d$, $\deg b=t-1$, and they have no common root. The equation on $U$ is
$$
 R(z)+h(z)=0,\qquad R=f_0/b,\qquad \deg h\le d-t .
$$
In particular we may put $h=az+b_0$. At a multiple root the parameter pair must be
$$
 (a,b_0)=(-R'(z),zR'(z)-R(z)).
$$
This map to its image is birational. In the image function field the ratio of the differentials $db_0/da$ equals $-z$, as is seen by pullback, and $R''$ is not identically zero because $R$ has simple poles. Thus a general image point gives just one multiple root. That root is double by the same second derivative test. Varying $b_0$ transversely gives a transposition in geometric monodromy. Explicitly, over $\mathbb C$ the two roots near the double root are exchanged around a small loop in $b_0$, while the other simple roots continue separately. No root is at a puncture, and the leading coefficient stays nonzero. A doubly transitive group containing a transposition contains all transpositions. This proves the $S_d$ assertion in §1.

## 8. Three rational punctures and exceptional units

There is a seed-free application. Fix $0\ne c\in\mathcal O_K$ and $d\ge3$. Count fields with a generator $\alpha$ for which $\alpha$ and $c-\alpha$ are units in the full ring of integers. Then even restricting to fields with normal closure group $S_d$, the count is
$$
 \gg_{K,c,d} X^{(d-2)/(2d-2)}. \tag{2}
$$
For $c=1$ these generators are exceptional units. Here generation is over $K$.

Indeed take the family
$$
 f_h(z)=z^d-c^{d-1}z-1+z(z-c)h(z),\qquad
 h\in\mathcal O_K[z],\quad\deg h\le d-3.
$$
It has $d-2$ parameters. The polynomials are monic and $f_h(0)=f_h(c)=-1$, so every root is integral and both it and its difference from $c$ are units. This remains true at primes dividing $c$, even though the two finite punctures then coincide on reduction. The generic incidence is geometrically integral by the argument of §2, with generically reduced fibres by characteristic zero. No integrality approximation or preassigned irreducible seed is needed. The auxiliary specialization in §4 is still obtained by Hilbert irreducibility. For $d\ge4$ the proof of §7 applies unchanged.

For $d=3$ the corresponding rational map has degree three and is given, up to a sign, by
$$
 R(z)=z+c-\frac1{z(z-c)}.
$$
The derivative has numerator $z^2(z-c)^2+2z-c$. In the shifted coordinate $w=z-c/2$ this is $(w^2-c^2/4)^2+2w$, which is not a square over the algebraic closure. Indeed a monic quadratic whose square has no cubic term has no linear term, so its square cannot have linear term $2w$. The numerator is nonzero at the finite poles, and infinity is a simple pole of the map. A zero of the derivative has multiplicity at most two because the map has degree three. It follows that some critical point is simple. Its branch fibre has just one double point, yielding a transposition. Transitivity now gives $S_3$. Apply §§4–6, or the usual polynomial discriminant bound in §5, to conclude (2).

**Absolute generators.** One may even require $\mathbb Q(\alpha)=L$. Let $K^*$ be a fixed finite extension of $K$ Galois over $\mathbb Q$. Both in degree three and in higher degrees the geometric and arithmetic monodromy groups of this family are $S_d$. Consequently the generic splitting field is regular over $K$, and composing it with $K^*$ gives the product group $S_d\times\mathrm{Gal}(K^*/K)$. Apply the congruence argument of §4 to the product torsor. This ensures that the specialized $f_h$ remains irreducible over $K^*$.

Choose parameters in this coset for which the coefficient of $z^{d-1}$ in $f_h$ generates $K$ over $\mathbb Q$. This coefficient is the leading parameter of $h$, including when $d=3$. The excluded choices lie in finitely many proper subfields, hence in finitely many rational linear subspaces of strictly smaller dimension in the parameter lattice. They cost $O(Y^{k(d-2)-1})$ points in the box of §6. The $k$ conjugates of $f_h$ under the embeddings of $K$ into $K^*$ are then distinct monic irreducibles over $K^*$. Each divides the minimal polynomial of $\alpha$ over $\mathbb Q$, since the latter is invariant under $\mathrm{Gal}(K^*/\mathbb Q)$. This forces degree at least $kd=[L:\mathbb Q]$ and proves the assertion. The count can also forget the embedding of $K$, at a loss of at most $[K:\mathbb Q]$ choices of that embedding per absolute field.

**Relation to the literature.** Khawaja and Siksek prove density zero for exceptional cubic fields over $\mathbb Q$ in [*New Algebraic Points on Curves*, Theorem 7](https://arxiv.org/pdf/2511.15635#page=4). Their [*On the unit equation in cubic fields*, Theorem 3](https://arxiv.org/pdf/2606.02244#page=1) states infinitude and density zero for each fixed nonzero integer $c$ when the point generates the field. The lower bound (2) gives exponent $1/4$ in that setting and is consistent with density zero. For $c=1$ the cubic case also follows from the pairwise nonisomorphism in [Lu, Theorem 1.1](https://arxiv.org/pdf/2612.01250#page=1) and the quartic growth of the polynomial discriminants of that one-parameter family. Explicit families of exceptional fields in higher degrees appear in [Aruna and Vanchinathan, Theorem 4.1](https://arxiv.org/pdf/2306.17556#page=9). We make no claim that these special cases or their exponents are first obtained here.

The existence hypothesis for arbitrary models is substantive. For example, even on the ordinary three-punctured line, local restrictions can obstruct every unit-equation solution, as in [Triantafillou's theorem](https://arxiv.org/abs/2003.02414). Formula (2) imposes no such local restrictions. The lower bound by itself does not decide any density in a larger family.


## 9. Why the symmetric-group assertion has a degree restriction

For $d=t$ the arithmetic monodromy of the pencil need not be symmetric. Even counting all integral points for the model, there need not be a single field with symmetric group. The two examples below concern $K=\mathbb Q$ and no inverted finite primes.

**Three punctures with a local condition.** Use the smooth model
$$
 \mathrm{Spec}\,\mathbb Z[y,1/((3y-1)(2-3y))],\qquad x=3y-1 .
$$
Its generic fibre is the three-punctured line. In any cubic field generated by such an integral point, both $x$ and $1-x$ are units congruent to $-1$ modulo $3$. Their norms must both be $-1$, by reduction modulo $3$ of the determinant of multiplication. The minimal polynomial of $x$ consequently has the form
$$
 f(X)=X^3+hX^2-(h+3)X+1 .
$$
Its discriminant is $(h^2+3h+9)^2$, forcing group $A_3$. A seed exists with $h=12$, when
$$
 f(3Y-1)/27=Y^3+3Y^2-4Y+1 .
$$
The latter polynomial has no rational root, so a root gives an integral $y$ of degree three. The norm conditions ensure that both required factors are units. The theorem gives $\gg X^{1/4}$ distinct cyclic cubic fields for this model.

**A projective-line complement for each even degree.** Let $d=t=2m\ge4$ and use the complement in $\mathbb P^1_{\mathbb Z}$ of the sections $\pm 3,\ldots,\pm 3m$. Put
$$
 b(Z)=\prod_{j=1}^m(Z^2-9j^2).
$$
For an integral point of degree $d$, take its primitive integral minimal polynomial $F(Z)$, with no monicity assumption. For each puncture $a$ we must have $F(a)=\pm1$. In fact, over a local splitting field factor the homogenization into linear forms with integral coefficients primitive at the given prime. Their product is primitive on reduction, so the scalar relating it to the original primitive form is a local unit. Thus a prime dividing $F(a)$ would make one of the conjugate points reduce to the puncture $a$ at a place above that prime. This also proves the converse integrality criterion.

All these values are congruent modulo $3$, so they have the same sign. Hence $F(Z)=q b(Z)\pm1$ for a nonzero integer $q$. It is even, and the square of a root generates a proper degree-$m$ subfield. Thus its degree-$d$ permutation group cannot be $S_d$. For a seed use $F(Z)=2 b(Z)+1$. Its reciprocal polynomial is Eisenstein at $2$, and $F(a)=1$ at each puncture, so the seed is indeed irreducible and integral.


## 10. A logarithmic gain from varying the boundary values

Write $F_B=H^0(B,\mathcal O_B)$, an étale $K$-algebra of dimension $t$, and write $\mathcal O_B^{\rm int}$ for the product of the rings of integers of its field factors. Let $S_0$ consist of the finite places of $S$ at which no local condition is imposed. For $v\in S_0$ let $g_v$ be the total number of places over $v$ in the factors of $F_B$. Put
$$
 \rho=\operatorname{rank}\big((\mathcal O_B^{\rm int})^\times\big)
      +\sum_{v\in S_0}g_v .
$$
Thus $\rho$ is the rank of the unit group of the product ring with the primes above $S_0$ inverted. In particular we keep the diagonal base-field unit directions. Under the hypotheses of §1 we have the stronger estimate
$$
 \boxed{N_d(X)\gg X^{(d+1-t)/(2d-2)}(\log X)^\rho .}\tag{3}
$$
The finite local conditions of §1 and the real signatures in §6 are permitted. If the original family of §2 has full arithmetic monodromy $S_d$, this group can also be imposed in (3). In particular this holds when $d\ge t+1$.

### 10.1. Parameters and distinct divisors

Identify $\mathcal L|_B$ with $\mathcal O_B$ by $s_0|_B$, and choose a $K$-linear right inverse $j:F_B\to H^0(C,\mathcal L)$ of restriction. This exists since $H^1(C,\mathcal L(-B))=0$. Write
$$
 s_0=j(1)+\sum_i z_i^0 v_i,\qquad
 s(u,x)=j(u)+\sum_i(z_i^0+x_i)v_i .
$$
We will take $x\in\mathcal O_K^m$ and $u\in\mathcal O_B^{\rm int}\cap F_B^\times$, where $u$ is a unit outside $S_0$.

Choose a maximal multiplicatively independent set of units of $\mathcal O_B^{\rm int}$, including as many directions as the full unit rank. For each place $w$ over $v\in S_0$ choose in its field factor a generator of a positive principal power of the prime ideal at $w$, using finiteness of the ideal class group. Give this element component one in all the other factors. This gives $\rho$ elements in total. For any required finite set of congruences away from $S_0$ we may replace them by positive powers to ensure they are congruent to one to the prescribed precision. Their residue classes there are units in finite rings.

Take all products $u$ of these elements with exponents between $0$ and $\lfloor c_0\log Y\rfloor$, where $c_0>0$ is sufficiently small that all archimedean absolute values of the products are $O(Y^{1/2})$. Such a constant exists by bounding the logarithms of the finitely many generators at every embedding. These choices give $\gg(\log Y)^\rho$ distinct values by valuations and independence.

Outside a fixed finite set the spreading argument of §3 applies with the chosen right inverse and unit restriction $u$. At the remaining finite places outside $S_0$ where integrality or local conditions must be imposed, require $u$ sufficiently close to one and $x$ sufficiently close to zero. This uses precisely the open neighbourhoods in §3, with the extra parameter $u$. When the full symmetric group is requested, choose also the auxiliary primes in §4 outside all these places and $S_0$. At those primes take $u$ close to one and $x$ close to $x_*$. The degree-$d$ étale algebras then have the same local isomorphism types as at $(1,x_*)$. At the selected unramified primes these types give all conjugacy classes of $S_d$ by their cycle shapes. Any Galois image in $S_d$ realizing all of them is $S_d$, by the fixed-point argument of §4. Here it matters that the group being imposed is the full symmetric group. For a proper generic group of the smaller family with $u=1$, the enlarged family need not carry the same torsor. We address irreducibility in that case in §10.3.

At each $v\in S_0$, impose on $x_1$ a single congruence making $v(z_1^0+x_1)$ a fixed finite integer. This is possible since $m\ge1$. If $z_1^0$ is integral, take the sum congruent to one modulo the prime. If $z_1^0$ has negative valuation, its valuation already persists on adding any integral $x_1$.

At every infinite place, real or complex, require $x/Y$ to lie in a fixed small open box with the first coordinate centred at a nonzero value. At a real place the conditions in §6 are compatible with this, since the required directions form a nonempty open set and the hyperplane on which the first coordinate vanishes has empty interior. Use boxes small enough that, for any two parameters satisfying them and $Y$ sufficiently large, the ratios
$$
 \frac{\sigma(z_1^0+x'_1)}{\sigma(z_1^0+x_1)}
$$
are within distance strictly less than $1/2$ of one at **all** embeddings $\sigma:K\hookrightarrow\mathbb C$. Such boxes exist by continuity of division away from zero.

Suppose two chosen sections have the same divisor. Then $s(u',x')=\lambda s(u,x)$ for some $\lambda\in K^\times$. The equality $u'=\lambda u$ gives $v(\lambda)=0$ at all finite places outside $S_0$. Inside $S_0$ the same conclusion follows from the fixed valuation of the first kernel coordinate. Thus $\lambda\in\mathcal O_K^\times$. The displayed ratios are exactly the conjugates of $\lambda$. It follows that $|\mathrm N_{K/\mathbb Q}(\lambda-1)|<1$, forcing $\lambda=1$ by integrality. Consequently $u'=u$ and $x'=x$. This is why dividing the count of units by the base-field unit rank would unnecessarily lose powers of the logarithm.

The $x$ conditions above form one fixed congruence class independent of $u$. Hence the archimedean boxes of §6 give $\gg Y^{km}(\log Y)^\rho$ distinct divisors. At real places the perturbation $j(u)/Y$ tends uniformly to zero, so the same signatures are available.

### 10.2. Discriminant control

In a fixed $K$-basis of $H^0(C,\mathcal L)$ the coefficients of all these sections have bounded denominators and absolute values $O(Y)$ at every archimedean embedding. Clear the denominators by a fixed scalar and use a fixed integral multiple of the homogeneous discriminant form of §5. Away from a fixed finite set, the section is primitive locally because its restriction to $B$ is a unit there. The universal finite locally free algebra and its determinant identification in §5 spread out away from a fixed finite set, by finite presentation. Pulling back along such a primitive section gives a local order in every field fibre, with discriminant equal up to a local unit to the value of the chosen integral form. At the finitely many remaining places the discriminant exponents of degree-$d$ fields are uniformly bounded.

For the last assertion, in each local factor take the maximal unramified subextension and a uniformizer for the totally ramified extension of degree $e$. Its Eisenstein polynomial generates the integer ring, and the valuation of its derivative at the uniformizer is at most $e-1+e\,v(e)$, where $v$ is the normalized base valuation. Indeed, the nonzero derivative terms have distinct valuations modulo $e$, and the leading term has that valuation. Taking the norm of the different and summing over factors gives a bound in terms of $v$ and $d$ alone. Consequently (1) remains valid with a changed constant, since the integral discriminant form has degree $2d-2$.

### 10.3. A uniform bound on the reducible divisors

Here we count every divisor that splits over $K$ into two positive-degree effective divisors, including nonreduced divisors. This argument also gives an alternative to the Hilbert step if no group is requested.

Fix a possible splitting $d=e+f$ with $e,f>0$. There is at most one line bundle class of each degree on $C$ over $K$, since degree-zero line bundles become trivial on the geometric projective line and hence have a nonzero section over $K$ by base change. If one degree has no line bundle there is nothing to count. Otherwise fix the bundles $\mathcal L_e,\mathcal L_f$, an identification $\mathcal L_e\otimes\mathcal L_f\simeq\mathcal L$, and bases of their section spaces. A split divisor then arises as the product of section classes $[p_e],[p_f]$.

Use the absolute multiplicative projective height $H$. The multiplication map of these two spaces of sections has no projective base points because a product of two nonzero sections on the geometric curve is nonzero. Hence
$$
 H([p_e])H([p_f])\ll H([p_ep_f])=H([s(u,x)])\ll Y .
$$
For an elementary verification, the ratio of the norm of the product to the product of sup norms has a positive minimum at each local place after normalization by compactness. Outside finitely many places this ratio equals one, since the reduction of the bilinear system has no base points. Multiply the local inequalities with the usual absolute height weights. Each individual height is therefore $O(Y)$.

Choose integral coordinates for each $[p_e]$ whose coefficient ideal is one of a fixed finite set of integral ideal class representatives. Multiply by a unit to make every archimedean absolute value of every coordinate $O(Y)$. Indeed the weighted average of the logarithms of the archimedean sup norms is $\log H([p_e])+O(1)$ with the ideal fixed. Dirichlet's unit lattice permits balancing these logarithms to within a bounded amount of that average. Do the same for $[p_f]$.

Trivialize the two line bundles along $B$ over $F_B$. The restriction values of both normalized factors are units outside a **fixed** finite set of places of $F_B$. To see this, exclude $S_0$, primes of the chosen coefficient ideals, all denominators of the maps and identifications, and primes of bad reduction of the multiplication map. Include primes dividing the fixed comparison scalar between the boundary trivializations of the product and the factors or its inverse. Then both factors are locally primitive and so is their product, by the absence of base points on reduction. The scalar relating that product to $s(u,x)$ is a local unit since the latter is primitive too. The restrictions of both factors are integral, and their product is a unit in every component, proving the assertion.

Each factor restriction has bounded denominators and archimedean sizes $O(Y)$ because restriction is a fixed linear map. In a fixed number field the number of such units outside a fixed finite set is $O((1+\log Y)^M)$ for a fixed $M$. Indeed the lower bounds on finite valuations and the archimedean upper bounds, together with the product formula, bound all logarithmic coordinates by $O(1+\log Y)$ in absolute value. Apply the unit lattice theorem in each field factor. All these bounds are independent of $u$.

For each value of the restriction, the affine space of possible $p_e$ has dimension
$$
 m_e=h^0(C,\mathcal L_e(-B))=\max(0,e+1-t).
$$
Choose $m_e$ among the original coordinates that together determine a point of this affine space. Each is in $\mathcal O_K$ with archimedean sizes $O(Y)$, giving at most $O(Y^{km_e})$ choices. Counting both factors shows that there are at most
$$
 O\!\left(Y^{k(m_e+m_f)}(1+\log Y)^{M'}\right)
$$
such divisors. Here $m_e+m_f\le m-1$, since $e,f\ge1$, $t\ge3$ and $d\ge t$. This is negligible compared with $Y^{km}$, even after summing over the finitely many splittings. Thus the required number of prime divisors remains. The uniform multiplicity argument of §6 finishes the proof of (3).

For instance, for the three punctures $0,c,\infty$ and no finite local conditions, one obtains $\rho=3\operatorname{rank}(\mathcal O_K^\times)+3|S_0|$ in the $S$-unit version. In the ordinary unit version with $S_0=\varnothing$ the gain is $(\log X)^{3\operatorname{rank}(\mathcal O_K^\times)}$. To apply (3) to the standard family, take an integral seed from §8. The affine spaces with fixed boundary obtained from different monic members of that family agree, so their arithmetic monodromy is still $S_d$.


In this three-puncture application the stronger absolute-generation condition in §8 is compatible with (3). At the auxiliary primes keep the conjugacy classes in $S_d\times\mathrm{Gal}(K^*/K)$ of the original family of §8. They are determined by the splitting type in $S_d$ and the independent, fixed Frobenius class for $K^*/K$. Thus the same congruences force the full product group. For each fixed $u$ the leading coefficient of the polynomial is nonzero and fixed by restriction at infinity. Its next coefficient after monic normalization is an affine-linear function of the kernel parameters with a nonzero linear part, since the kernel contains the section $z^{d-2}(z-c)$. Avoiding the proper subfields of $K$ therefore removes $O(Y^{km-1})$ choices per $u$, uniformly. Indeed each proper rational affine subspace in fixed integral-basis coordinates has at most that many lattice points in a box of side $O(Y)$, by projecting off a coordinate determined by the others. The proof of absolute generation in §8 applies.

## 11. The matching order of growth for the height of the divisor

For this section impose no local restrictions in addition to integrality. Let $S_f$ be the finite places in $S$, and put
$$
 \rho_S=\operatorname{rank}\big((\mathcal O_B^{\rm int})^\times\big)+\sum_{v\in S_f}g_v.
$$
Use a fixed $K$-basis of $H^0(C,\mathcal L)$ to give divisor classes $[s]\in|\mathcal L|(K)$ their absolute multiplicative projective height $H$. All degree-$d$ effective divisors lie in this one linear system, by the genus-zero argument of §10.3. Count fields as in §1, replacing the discriminant condition by the existence of a generating integral point with $H([s])\le Y$ for its prime divisor. Under the same existence hypothesis we have the unconditional two-sided estimate
$$
 \boxed{N_d^{\rm ht}(Y)\asymp Y^{k(d+1-t)}(\log Y)^{\rho_S}.} \tag{4}
$$
The lower bound follows from §10 since every constructed section has projective height $O(Y)$, and rescaling $Y$ by a fixed constant does not change the order of growth. For the upper bound we count divisors. One has to control every prime outside $S$, including the original places of bad reduction, to obtain exactly the exponent $\rho_S$.

Use the balanced integral coordinates $s=(s_0',\ldots,s_d')$ of §10.3, with coefficient ideal $\mathfrak b$ in a fixed finite list, and each $|\sigma(s_i')|\ll Y$. Let $u=s|_B$ in the fixed trivialization and $N(s)=\mathrm N_{F_B/K}(u)$, a homogeneous polynomial of degree $t$. All components of $u$ have bounded denominators since restriction is a fixed linear map. We claim that their valuations outside the places over $S$ have only finitely many possibilities, uniformly in $s$.

The morphism $C^d\to |\mathcal L|$ taking an ordered tuple to its effective divisor exists over $K$. Over a splitting field it is the usual product of linear forms on the projective line and descends since the divisor uniquely determines the projective section. On $U^d$ it lands in $N\ne0$. The pullbacks of the degree-zero quotients
$$
 \frac{(s_i')^t}{N(s)}\qquad(0\le i\le d)
$$
are therefore regular functions on $U^d$. There is a single nonzero $q\in\mathcal O_K$ such that all these functions multiplied by $q$ take integral values on the original model $\mathcal U^d$ outside $S$, over arbitrary finite extensions. In fact take a finite affine open cover of that model. On each chart a regular function of the generic fibre belongs to the localization of the chart ring at nonzero base integers. Clear all these finitely many denominators. This argument only needs the values of the chosen extensions on integral sections, so torsion on a model chart causes no difficulty.

All conjugates of a generating integral point give, in a common finite extension, an integral tuple outside $S$. The displayed values on that tuple belong to $K$, so for every finite $v\notin S$ one obtains
$$
 v(N(s))\le v(q)+t\min_i v(s_i')=v(q)+t\,v(\mathfrak b).
$$
The valuation on the left is the sum of the valuations of the components of $u$ above $v$, weighted by their residue degrees. The fixed lower bounds coming from the denominators of $u$ and this upper bound together prove the claim. In particular only finitely many primes outside $S$ can contribute at all.

It follows that $u$ lies in finitely many cosets of the unit group of the product ring with the places above $S_f$ inverted. Its archimedean absolute values are $O(Y)$ and its denominators are bounded. The product formula and the unit lattice theorem, as in §10.3, give $O((1+\log Y)^{\rho_S})$ possibilities. Once $u$ is fixed, $m$ independent coordinates determine $s$, so there are $O(Y^{km})$ possibilities. This proves the upper bound in (4).

In the full symmetric-group cases of §10, (4) also holds with this group imposed, by the unrestricted upper bound and the restricted construction. Equation (4) concerns the height of a prime divisor and does not give an unconditional upper bound in terms of the field discriminant.


In particular for $U=\mathbb P^1\setminus\{0,c,\infty\}$ and the model of §8, let $H(\alpha)$ be the ordinary absolute multiplicative Weil height of an $S$-unit solution. The height of its degree-$d$ prime divisor in coefficient coordinates is comparable to $H(\alpha)^d$. Indeed the map taking $d$ linear factors to their product has no base points, so its height is comparable to the product of their heights by the same local argument as in §10.3. The conjugates of $\alpha$ all have the same height. Thus, for $d\ge3$, the number of degree-$d$ fields over $K$ generated by such a solution of height $\le H$ has order of growth
$$
 H^{kd(d-2)}(\log H)^{3\operatorname{rank}(\mathcal O_{K,S}^\times)} .
$$
The same order holds for the number of solutions of relative degree $d$ in a fixed algebraic closure, by uniform multiplicity and the fixed number of embeddings.

**Related height counts.** The divisor parameter space has a toric description. The boundary is the union of the hyperplanes obtained by evaluation at the geometric punctures. When the evaluation map is surjective, its complementary coordinates come from the kernel. General toric integral-point counts include [Santens, Theorem 1.1](https://arxiv.org/pdf/2312.13914#page=2). That theorem assumes that invertible regular functions on the open variety over the base field are constant. In the split three-puncture situation the ratios of the evaluation coordinates give nonconstant units, so this assumption is significant. The proof of (4) above uses the explicit lattice and restriction maps, and separates prime divisors from composite divisors.
