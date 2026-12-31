# Strict bounds for the normal order of totient height

**Kevinzhou123160 · 31 December 2026**

[Article (PDF)](Shapiro.pdf) · [English text](Shapiro.md) · [中文全文](Shapiro.zh.md) · [LaTeX](Shapiro.tex) · [Lean sources and checks](Lean/)

Let $H(n)$ be the number of iterates of Euler's totient needed to reach one, with $H(1)=0$, and put $S(N)=\sum_{n\le N}H(n)$. The main elementary estimates give

$$
\frac1{\log3}<1<\frac{6}{\log400}\le\alpha
\le\frac{35}{\log(17\cdot2^{31})}<\frac1{\log2}.
$$

Here $\alpha$ denotes the limit of $H(n)/\log n$ in natural density. [Plasma AI](https://github.com/plasma-ai/erdos-408/tree/4ea44bf911f8668aec10ec25c4b309e8ed476666) proved existence. The exclusion of both suggested endpoint values answers the last sentence of [Erdős and Subbarao, question (ii), p. 125](https://www.math.ualberta.ca/~subbarao/documents/Subbarao1.pdf#page=7) independently of the existence theorem.

Combining the estimates with the Plasma AI result and the prime number theorem gives a unique $0<b=\alpha-1<1$ for which

$$
\frac{N^2}{S(N)}+\frac{(bN)^2}{S(\lfloor bN\rfloor)}\sim\pi(N),
\qquad \frac{p_N}{S(N)}\longrightarrow\frac1{1+b}.
$$

This proves the two asymptotics of [Bal and Bhatnagar, Conjectures 1 and 2](https://arxiv.org/pdf/1903.09619v3) in the existence formulation of [Left to Solve](https://lefttosolve.com/p/arxiv-1903.09619). The numerical estimate $b\approx0.22996$ remains unproved. The reduction of the two limits to mean height and the prime number theorem was also given by [kkvirani](https://github.com/lefttosolve2/open-math-agents/blob/1b2b28286c0737b023e488b7a41bb69210a2d32c/reductions/arxiv-1903.09619.R2.lean). Further consequences in Section 4 concern the exponential growth of individual classes.

## Verification

[BalBhatnagar.lean](Lean/BalBhatnagar.lean) proves the exact existence statement in an external Lean project, importing the quantitative normal-order theorem from Plasma AI. The [full replay log](Lean/full-verified.txt) includes the axiom reports for the imported result and the final theorem. See the [reproduction instructions and attribution](Lean/README.md). The additional growth results in Section 4 are paper proofs.

Run `python verify.py` from this directory to check the finite rational inequalities in the paper and in the [alternative upper estimate](Upper.md). The script uses the Python standard library. OpenAI Codex contributed to the mathematical arguments, text and verification files.
