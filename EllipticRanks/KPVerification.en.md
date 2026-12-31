# Exact ranks in quadratic towers with full rational two-torsion

**Kevinzhou123160** · 31 December 2026 · Prepared with OpenAI Codex assistance

## Verification and addendum to @alinamuliak’s Left to Solve argument

**Source and attribution.** The quadratic tower, the preliminary twist at each step and the idea of preserving selected primes by making them inert are due here to **@alinamuliak**, [Left to Solve, note 3063260 on MO 334853, 24 December 2026](https://lefttosolve.com/api/desk/board?problem=mo-334853&since=0). That note identified a local condition in the proof of Koymans and Pagano that needed checking. Sections 1–3 below verify it and supply details of the construction. The extra local prescriptions in Section 4 and the finite-field check in Section 5 are supplementary observations. This is a mathematical exposition, with no claim of priority for the tower argument or of a formal verification.

[The question](https://mathoverflow.net/questions/334853) asks whether every positive integer is the exact rank of an elliptic curve over some number field.

**Theorem.** For every $n\ge1$ one can find an elliptic curve $E/\mathbb Q$ with full rational two-torsion and a tower
$$
 \mathbb Q=K_1\subset K_2\subset\cdots\subset K_n,\qquad
 [K_{j+1}:K_j]=2,\qquad \operatorname{rank}E(K_j)=j.
$$
Thus rank $n$ occurs in degree $2^{n-1}$. The curve is fixed along this finite tower and may depend on $n$. The argument uses the rank-one twist construction of Koymans and Pagano and requires no hypothesis on Tate–Shafarevich groups.

## 1. Good choices of prime ideals

Throughout, [KP] refers to P. Koymans and C. Pagano, [*Elliptic curves of rank one over number fields*, arXiv:2505.16910v1](https://arxiv.org/pdf/2505.16910v1). Page references use that version.

Over a number field $K$, write
$$
 E:\quad y^2=(x-a_1)(x-a_2)(x-a_3),\qquad a_i\in\mathcal O_K
$$
with distinct roots. For $\{i,j,k\}=\{1,2,3\}$ call a prime ideal $\mathfrak p$ a witness for the pair $\{i,j\}$ if

* $\mathfrak p=(\pi)$ with $\pi$ totally positive, $\pi\equiv1\bmod 8\mathcal O_K$, and $|\mathcal O_K/\mathfrak p|>5$,
* $v_{\mathfrak p}(a_i-a_j)$ is odd and positive, and $a_k-a_i$ is a nonzero square modulo $\mathfrak p$.

Having at least $m$ such primes per pair is [KP, Definition 1.2, p. 2](https://arxiv.org/pdf/2505.16910v1#page=2), called $m$-genericity. Witnesses for different pairs are disjoint. All those we use have residue characteristic greater than three.

At such a prime, reduction gives one double root and one distinct simple root. The discriminant has positive valuation and $c_4$ is a unit, as is seen after translating one root to zero. Thus the model has multiplicative reduction. In fact the node is split. The norm of the prime is $1\bmod 8$ by total positivity and the congruence on $\pi$, so $-1$ is a square in the residue field. The two tangent slopes have squares congruent to $a_i-a_k$.

For a squareclass $d\in K^\times/K^{\times2}$, the twist $E^d$ can be written with roots $da_i$ after choosing a representative of $d$. A square unit at a witness preserves the two conditions on the roots. A nonsquare unit there preserves multiplicative reduction. If a squareclass is locally represented by units at a finite list of primes, it has an integral representative which is a unit at each of them. Indeed, use weak approximation to multiply by a square giving valuation zero there. Then clear the remaining denominators by a square of an integer of $K$ coprime to the listed primes.

## 2. The local information in the rank-one construction

**Lemma.** Let $C/K$ have a model as above with three designated witnesses of residue characteristic greater than three per pair. Let $W$ be a finite set of places disjoint from these nine primes. There are infinitely many squareclasses $b$ such that
$$
 \operatorname{rank} C^b(K)=1,\qquad b\in K_v^{\times2}\quad(v\in W).
$$

**Proof.** We extract this from the proof of [KP, Theorem 1.3, p. 3](https://arxiv.org/pdf/2505.16910v1#page=3). The local conclusion requires keeping track of two successive twists.

First arrange global root number $-1$. If it already holds, take $q=1$. Otherwise follow [KP, Lemma 3.1, pp. 9–10](https://arxiv.org/pdf/2505.16910v1#page=9). Choose the exceptional place $v_0$ among the designated witnesses for the first pair. The proof chooses a totally positive prime element $q$ which is a nonsquare unit at $v_0$, a square unit at all places above $6$, and a square at every other bad place of $C$. We may require $q$ to be a square unit also at all finite places in $W$. These are compatible additional congruences in the same prime-selection argument. Explicitly, impose $1$ modulo $8$ and each protected odd prime, prescribe a nonzero nonsquare residue at $v_0$, and use the Chinese remainder theorem. A totally positive element in this residue class is obtained by adding a sufficiently large positive rational integer multiple of the modulus. Take a prime ideal in its narrow ray class. The defining ray equivalence gives a totally positive generator with the required residues. The congruence modulo $8$ ensures local squareness at all dyadic places by Hensel's lemma.

This adjustment leaves the root number calculation in Lemma 3.1 unchanged. The split multiplicative place $v_0$ becomes nonsplit and the other old bad places are unchanged. At the new prime $(q)$ the residue characteristic is greater than three. Twisting a good model by a uniformizer gives additive potentially good reduction and minimal discriminant valuation six. Write $Q=|\mathcal O_K/(q)|$. Since $q$ is totally positive and congruent to one modulo eight, $Q\equiv1\bmod4$. Thus [KP, Lemma 2.2(ii), p. 5](https://arxiv.org/pdf/2505.16910v1#page=5) gives local root number $(-1)^{\lfloor Q/2\rfloor}=+1$. This uses the cardinality of the residue field itself. The curve $C^q$ remains $2$-generic, since the other designated primes retain their witness conditions.

Now work with $C^q$. In [KP, p. 10, just after (3.2)](https://arxiv.org/pdf/2505.16910v1#page=10), the set $T$ may be any finite set containing the archimedean places, those above $6$ and all places of bad reduction of this curve. Include $W$ in $T$. In the terminology of that paper, [Theorem 3.9, p. 17](https://arxiv.org/pdf/2505.16910v1#page=17) supplies an auxiliary twist and [Theorem 3.5, p. 13](https://arxiv.org/pdf/2505.16910v1#page=13) gives infinitely many suitable twisting classes $t$. By [Definition 3.2, condition (P1), p. 10](https://arxiv.org/pdf/2505.16910v1#page=10), each $t$ is locally trivial at every place in $T$. This is verified in the construction on [p. 16](https://arxiv.org/pdf/2505.16910v1#page=16). The proof of [Theorem 3.3, pp. 11–12](https://arxiv.org/pdf/2505.16910v1#page=11) gives rank exactly one for each suitable twist. Indeed the $2$-Selmer dimension is three, the rational two-torsion has dimension two and condition (P4) provides positive rank. Thus $b=qt$ has the asserted properties. Multiplication by the fixed class $q$ preserves infinitude. $\square$

For the original tower argument, the places to be protected are already bad for $C$ and remain bad for $C^q$. The extra congruences at other places are used for the strengthening in Section 4.

## 3. The induction

Suppose $E/K$ has $M+3$ chosen witnesses per pair. For each pair reserve $M$ of them for the next stage and designate the other three for the lemma. Choose $c\in\mathcal O_K$ by the Chinese remainder theorem to be a nonsquare unit at the reserved primes and a square unit at the designated primes. Apply the lemma to $C=E^c$ with $W$ the reserved primes. The designated primes witness $3$-genericity for $C$ and all the reserved primes remain places of multiplicative reduction.

For any of the resulting classes $b$ put $d=cb$. Then $E^d(K)$ has rank one, and $d$ has the class of a nonsquare unit at each reserved prime. Discard the possible single trivial class $d=1$ in $K^\times/K^{\times2}$. This also handles the case $M=0$. The remaining classes give infinitely many quadratic extensions $L=K(\sqrt d)$.

Every reserved prime $\mathfrak p=(\pi)$ is inert and unramified in $L$. Consequently $\mathfrak p\mathcal O_L=(\pi)$ is prime, the same generator is totally positive and still congruent to $1$ modulo $8$, and the valuation of $a_i-a_j$ is unchanged. The nonzero square $a_k-a_i$ stays a nonzero square in the larger residue field. Thus the original $E/L$ has at least $M$ witnesses per pair. For the nontrivial automorphism of $L/K$, the two eigenspaces on $E(L)\otimes_{\mathbb Z}\mathbb Q$ identify with $E(K)\otimes\mathbb Q$ and $E^d(K)\otimes\mathbb Q$ by quadratic descent. Hence
$$
 \operatorname{rank} E(L)=\operatorname{rank} E(K)+1.
$$

To start, take $3n$ distinct rational primes $p\equiv1\bmod 8$ per pair, disjoint across pairs. For a prime assigned to $\{i,j\}$ with $i<j$, require
$$
 (a_i,a_j,a_k)\equiv(0,p,1)\pmod {p^2}.
$$
The three integers can be chosen simultaneously by the Chinese remainder theorem. The roots are distinct and each assigned prime is a witness. Designate three primes per pair and apply the lemma with every other chosen prime in $W$. Take an integral representative of the resulting class which is a unit at all the protected primes. The rank-one twist of this initial curve is our $E/\mathbb Q$, with at least $3(n-1)$ witnesses per pair. Starting with $K_1=\mathbb Q$, the step just proved gives $n-1$ successive quadratic extensions and the asserted ranks. $\square$

## 4. Addendum on completions

The same conclusion holds starting at an arbitrary number field $F$ with $K_1=F$ and $E/F$. Fix a finite set $S$ of places of $F$, including all archimedean places. At each step one may prescribe a quadratic étale $K_{j,v}$-algebra at every place $v$ of $K_j$ above $S$, after $K_j$ has been chosen. In particular when $F$ is totally real, every field in the tower can be taken totally real by requiring the split algebra at every real place.

Indeed, choose all the initial primes away from $S$ and $6$ in the trivial narrow ray class modulo $8\mathcal O_F$ with all real places included. Infinitely many such primes exist by the prime ideal theorem for ray classes. Use their totally positive generators $\pi\equiv1\bmod 8$ in place of $p$ in the construction modulo $(\pi)^2$. The primes subsequently reserved remain disjoint from the places above $S$.

In each induction step choose the class of $c$ at those additional places to represent the required local algebras. This is possible simultaneously with the unit conditions of Section 3 by weak approximation and openness of local squareclasses. Clear denominators by a square preserving the unit conditions. Include the additional places in $W$ in Section 2. Then $d=cb$ has exactly the local classes of $c$ there. Even if all the prescribed algebras split, the infinitude of classes from the lemma allows deletion of the trivial class. The degree of the final extension over $F$ is $2^{n-1}$.

## 5. A finite-field check

The residue fields at inert primes need not have prime order. The last step of [KP, Lemma 2.8, pp. 8–9](https://arxiv.org/pdf/2505.16910v1#page=8) can be checked directly over every odd finite field of size $Q>5$. After elimination the equation is
$$
 A x^2+B y^2=Cz^2+D,\qquad ABC\ne0,
$$
with $x,y,z$ required to be nonzero. Choose $z\ne0$ with $u=Cz^2+D\ne0$, which excludes at most two nonzero values. The conic $Ax^2+By^2=u$ has at least $Q-1$ affine points. Indeed, dividing by $A$ gives a split product in two independent linear coordinates if $-B/A$ is a square, and otherwise a norm from the quadratic extension. The nonzero fiber has respectively $Q-1$ or $Q+1$ elements. At most four solutions have $xy=0$, leaving the required point. This supplies an elementary verification without a prime-order restriction on the residue fields.
