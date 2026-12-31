# Distinct subset products

**Kevinzhou123160 · 31 December 2026 · With OpenAI Codex assistance**

Let $f(N)$ be the largest size of a subset of $\{1,\dots,N\}$ in which different subsets have different products. [Rushil Raghavan](https://arxiv.org/pdf/2501.02695#page=1) answered [Erdős problem 795](https://www.erdosproblems.com/795) by proving the two-term asymptotic. Here the new target is the size of the remainder.

[The proof](ThirdTerm.md) gives

$$
 f(N)=\pi(N)+\pi(\sqrt N)+\Theta(\pi(N^{1/3})).
$$

The lower bound has coefficient $1/2-o(1)$ at this scale. The exact third coefficient remains open. The upper bound combines a bipartite graph of large prime factors, a count of orientations with prescribed indegrees, and a count of the possible valuations at small primes. A [supplement](ShortRelation.md) shortens the equal-product relation when the excess grows.

[An independent Python check](verify.py) enumerates small multigraphs, verifies the encoding and the lower constructions, and tests the parity argument on sample sets. Run `python verify.py` with assertions enabled. Both arguments are paper proofs and do not require this computation.

## 中文摘要

在前 $N$ 个正整数中取一个集合，要求它的任意两个不同子集的元素乘积不同。Raghavan 已经证明了 Erdős 第 795 题的前两项渐近式。本文证明，去掉这两项后，余项与不超过 $N^{1/3}$ 的素数个数同阶。下界的系数从 $1/3$ 提高到至少 $1/2-o(1)$。尚未确定精确系数。这份加强结果没有作为原题的首次解答申报。
