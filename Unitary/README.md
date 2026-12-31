# A subpower bound for the iterates of the unitary totient

**Kevinzhou123160 · 31 December 2026 · With OpenAI Codex assistance**

[Paper (PDF)](Unitary.pdf) · [English](Unitary.md) · [中文全文](Unitary.zh.md) · [LaTeX](Unitary.tex)

In the final paragraph of [Erdős and Subbarao (1972), p. 125](https://www.math.ualberta.ca/~subbarao/documents/Subbarao1.pdf#page=7), the authors suggest that the iteration count $R^*(n)$ for the unitary totient is smaller in order than every fixed positive power of $n$. The proof here gives

$$
 \log\max_{n\le X}R^*(n)\le
 (\sqrt2+o(1))(\log X)^{3/4}(\log\log X)^{1/4}.
$$

The same estimate holds uniformly for every positive-integer-valued multiplicative function $f$ with $f(p^a)<p^a$ at every prime power and $f(p^a)$ even at odd prime powers. The proof bounds the number of different prime divisors seen along a trajectory, by recording how exponents are lost or combined at each step. A corollary gives a lower bound for the first occurrence of each height.

The separate question about $R^*(n)<c\log n$ for infinitely many $n$ remains open in this work. The sequences are [A049865](https://oeis.org/A049865) and [A003271](https://oeis.org/A003271).

This is a paper proof. [The optional check](check_records.py) tests the reconstruction argument on finite examples. Run `python check_records.py` with Python 3.10 or later and assertions enabled. No numerical experiment is required for the theorem. OpenAI Codex assisted with the derivation, writing and computation.
