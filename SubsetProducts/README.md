# Distinct subset products

**Kevinzhou123160 · 31 December 2026 · With OpenAI Codex assistance**

Let $f(N)$ be the largest size of a subset of $\{1,\dots,N\}$ in which different subsets have different products. [Rushil Raghavan](https://arxiv.org/pdf/2501.02695#page=1) answered [Erdős problem 795](https://www.erdosproblems.com/795) by proving the two-term asymptotic. Here the new target is the size of the remainder.

[The proof](ThirdTerm.md) gives

$$
 f(N)=\pi(N)+\pi(\sqrt N)+\Theta(\pi(N^{1/3})).
$$

The lower bound has coefficient $1/2-o(1)$ at this scale. The exact third coefficient remains open. The upper bound combines a bipartite graph of large prime factors, a count of orientations with prescribed indegrees, and a count of the possible valuations at small primes. A [supplement](ShortRelation.md) shortens the equal-product relation when the excess grows.

[An independent Python check](verify.py) enumerates small multigraphs, verifies the encoding and the lower constructions, and tests the parity argument on sample sets. Run `python verify.py` with assertions enabled. Both arguments are paper proofs and do not require this computation.

## Interpolating between squarefree and unrestricted labels

Let $\sigma(A)$ count the primes whose squares divide at least one element of $A$, let $r=\pi(\sqrt N)$ and $s=\pi(N^{1/3})$. For $0\le u\le r$, impose either $\sigma(A)=u$ or $\sigma(A)\le u$. The [uniform theorem](PrimeProducts.md) gives, for either maximum,
$$
 f_u(N)=\pi(N)+\frac{r+u}{2}+\Theta(s).
$$
The [eight-prime construction](EightPrime.md) gives the lower coefficient
$$
 \frac{59}{200}+\frac{41}{200}\min\left(\frac{2u}{3s},1\right)-o(1)
$$
at the scale $s$. In particular the squarefree endpoint has coefficient at least $0.295-o(1)$.

The [length estimate](Length.md) bounds the sizes of two equal-product subsets when the set is above the threshold. A prescribed prime power $Q\le s/\log N$ may be required to divide their common size. The exact-size question in Erdős 425(ii) is outside this result.

Run `python verify_uniform.py` to check the finite constructions, all 8,192 subsets of the thirteen-label configuration, and the coefficient identities. No external Python packages are required.

## 中文摘要

在前 $N$ 个正整数中取一个集合，要求它的任意两个不同子集的元素乘积不同。Raghavan 已经证明了 Erdős 第 795 题的前两项渐近式。本文证明，去掉这两项后，余项与不超过 $N^{1/3}$ 的素数个数同阶。下界的系数从 $1/3$ 提高到至少 $1/2-o(1)$。尚未确定精确系数。这份加强结果没有作为原题的首次解答申报。

进一步限制集合中可以出现平方因子的素数种类数为 $u$，第二项变成 $(\pi(\sqrt N)+u)/2$。对整个范围，第三项仍与 $\pi(N^{1/3})$ 同阶。用八个素数组成十三个无平方因子的整数，可以把平方自由情形的第三项下界系数提高到 $0.295-o(1)$。
