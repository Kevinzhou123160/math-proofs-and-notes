# Mathematical proofs and research notes

**Kevinzhou123160** · Prepared with OpenAI Codex assistance

Each entry links to a mathematical argument. The accompanying notes distinguish the original question, previous results, deductions made here and the scope of the checks. These are research manuscripts for independent review.

| Topic | Main result | Materials |
| --- | --- | --- |
| [Totient height](Shapiro/) | Strict interior bounds for the normal-order constant. The two Bal–Bhatnagar asymptotics follow with one common parameter. | [Paper](Shapiro/Shapiro.pdf) · [English](Shapiro/Shapiro.md) · [中文](Shapiro/Shapiro.zh.md) · [Lean theorem](Shapiro/Lean/BalBhatnagar.lean) · [Replay](Shapiro/Lean/) |
| [Distinct subset products](SubsetProducts/) | The third term has order $\pi(N^{1/3})$ uniformly from squarefree to unrestricted sets. | [Uniform proof](SubsetProducts/PrimeProducts.md) · [Construction](SubsetProducts/EightPrime.md) · [Short relations](SubsetProducts/Length.md) |
| [Unitary totient iteration](Unitary/) | A subpower upper bound for the iteration count suggested by Erdős and Subbarao, uniform over a class of multiplicative functions. | [Paper](Unitary/Unitary.pdf) · [English](Unitary/Unitary.md) · [中文](Unitary/Unitary.zh.md) · [Checks](Unitary/check_records.py) |
| [Elliptic curve ranks](EllipticRanks/) | Prescribed rank increments in quadratic towers and an exact criterion for a prime twist family. | [MO 334853](EllipticRanks/MO334853.en.md) · [MO 462632](EllipticRanks/MO462632.en.md) · [中文](EllipticRanks/MO462632.zh.md) |
| [New points on curves](NewPoints/) | Counting by field discriminant via partial labellings, with a sharp exponent for exceptional units under (V). The count by height is unconditional. | [Projective](NewPoints/Projective.md) · [Integral](NewPoints/OpenCurves.md) · [Lower bounds](NewPoints/Lower.md) |
| [Exceptional units](NewPoints/Rigidity.md) | One orbit in almost all the exceptional fields under (V). An exact cubic count by minimum height, independent of (V). | [Cubic formula](NewPoints/CubicHeights.md) · [Calculator](NewPoints/cubic_count.py) · [Height asymptotics](NewPoints/HeightCount.md) |

[SHA256SUMS](SHA256SUMS) records file hashes for a checkout without newline conversion. Dates refer to the manuscripts. Publication here makes no claim of priority, external peer review or acceptance by a problem repository.
