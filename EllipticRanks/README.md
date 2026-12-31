# Exact ranks of elliptic curves

**Kevinzhou123160** · 31 December 2026 · Prepared with OpenAI Codex assistance

## Prescribing ranks by changing the field

[Proof for MO 334853](MO334853.en.md) · [Original question](https://mathoverflow.net/questions/334853)

Fix $E:y^2+y=x^3-x^2$. For any prescribed binary sequence, there is a quadratic tower, starting at $\mathbb Q$, along which $E$ gains exactly the chosen number of free generators at each step. Its torsion group stays cyclic of order five. The infinite tower can be chosen to have the Northcott property. In particular every positive rank $n$ occurs over some field of degree $2^n$.

The proof combines Mazur–Rubin with the number-field theorem on finiteness of Tate–Shafarevich groups. There is also an earlier, different argument in LTS note 3063260 by @alinamuliak, cited in the manuscript. The question allows the ground field to vary.

### Two supplements to MO 334853

- [Verification and addendum](KPVerification.en.md) checks the local condition in [@alinamuliak’s argument, note 3063260](https://lefttosolve.com/api/desk/board?problem=mo-334853&since=0). Using Koymans–Pagano, this construction realizes rank $n$ in degree $2^{n-1}$, with a curve allowed to depend on $n$. It needs no finiteness conjecture about Tate–Shafarevich groups.
- [Finite subfields and local degrees](LocalTower.en.md) uses a different fixed curve with two places of multiplicative reduction. The finite subfields of the constructed extension form a single chain, the rank increments can be prescribed, and the normal closure can satisfy local degree bounds. The proof uses Mazur–Rubin and the parity consequence of the external finiteness theorem cited there.

Both supplements are mathematical manuscripts. The first explicitly credits the source of the tower construction.

## Reading a rank from two representation counts

[Proof for MO 462632](MO462632.en.md) · [中文](MO462632.zh.md) · [Counts](check_counts.py) · [Original question](https://mathoverflow.net/questions/462632)

For primes $p\equiv1\pmod 6$, the curve $Y^2=X^3+6p^2 X-7p^3$ has rank at most two. A two-isogeny descent proves the upper bound and the obstruction $p=a^2+144b^2$ at rank two. Yoshida's results and the rank equality over $\mathbb Q$ give the parity and the exact rank. The examples $p=193,313$ distinguish a necessary condition from a sufficient one.

Run `python check_counts.py` with Python 3.10 or later. It checks the finite examples and arithmetic tests below 40,000. It does not compute Mordell–Weil ranks independently.

## 中文摘要

- [MO 334853](MO334853.en.md) 允许数域随 $n$ 变化。固定曲线 $y^2+y=x^3-x^2$，依次取二次扩张，可让秩按事先指定的任意 0、1 序列增长。每层挠子群都恰有五个元素。取每步加一，就在次数 $2^n$ 的数域上得到恰好为 $n$ 的秩。
- [MO 462632](MO462632.zh.md) 对指定的素数族给出精确秩判别。若 $p\not\equiv1\pmod{24}$，秩为一。其余情形只需比较 $x^2+2y^2+6z^2=p$ 中 $y,z$ 同为奇数和同为偶数的两种整数解数。相等时秩为二，不等时秩为零。

The manuscripts are mathematical applications of external results. See the [independent verification record for the external BSD and finiteness statements](https://math.mit.edu/~drew/openai-bsd/). The deductions here have not been formalized in Lean. No priority claim is made.
