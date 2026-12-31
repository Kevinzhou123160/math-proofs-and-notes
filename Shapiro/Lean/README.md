# Lean checks for totient height

Lean 4.35.0-rc3 with [Plasma AI's Erdős 408 project](https://github.com/plasma-ai/erdos-408/tree/4ea44bf911f8668aec10ec25c4b309e8ed476666), pinned at `4ea44bf911f8668aec10ec25c4b309e8ed476666`, and its Mathlib revision `c55e6e786f49471c72fbddbec5415808896aec1e`.

## Scope

- [Endpoints.lean](Endpoints.lean) proves `BB.density_separation` and `BB.endpoint_exclusion`. Only elementary facts about iterated totients from the external project are needed here. The two weighted sums are bounded in [Moment.lean](Moment.lean) and [Upper.lean](Upper.lean).
- [Alpha.lean](Alpha.lean) proves `BB.alpha_interval` for any limit of the normalized height sums and `BB.strict_interval` for the two explicit constants.
- [Bridge.lean](Bridge.lean) defines `BB.Rate`, the statement of [`Erdos408.normal_order_rate`](https://github.com/plasma-ai/erdos-408/blob/4ea44bf911f8668aec10ec25c4b309e8ed476666/Solution.lean#L30-L38). [Variance.lean](Variance.lean) and [Dilation.lean](Dilation.lean) supply the two mean limits. [PNT435.lean](PNT435.lean) proves the required prime number theorem limits.
- [FromRate.lean](FromRate.lean) checks the implication with the exact private definitions and limit expressions from [the target statement](https://github.com/lefttosolve2/open-math-agents/blob/eb48d9968b9f024dda1f087d6f3b1e054725c155/statements/arxiv-1903.09619.lean). The explicit argument `normalOrder : BB.Rate` is a hypothesis. The [axiom output](verified.txt) for this implication does not on its own verify the imported normal-order theorem.
- [Stronger.lean](Stronger.lean) checks that the second limit determines the parameter uniquely. It also checks the joint conclusion with the explicit interval, given `BB.Rate`.
- [BalBhatnagar.lean](BalBhatnagar.lean) imports `Solution`, supplies `Erdos408.normal_order_rate` to the implication and proves `OMA.S_arxiv_1903_09619.main` with no extra hypothesis. [Full replay](full-verified.txt) records the axiom lists of the upstream theorem and the final declaration.

The exact statement includes existence of a common parameter. It contains no decimal estimate for the parameter. The separate class counts in the article are paper results. This is an external Lean build with its own pinned dependencies. It has not been checked by the default Left to Solve build.

## Replay

Use a short path and a machine with the Lean toolchain and enough space for Mathlib. In a shell starting in this directory, with Python 3.10+, Git and elan installed, use a **fresh** checkout directory.

```sh
proof_dir="$PWD"
git clone https://github.com/plasma-ai/erdos-408.git plasma
cd plasma
git checkout --detach 4ea44bf911f8668aec10ec25c4b309e8ed476666
lake exe cache get
lake build Solution PrimeNumberTheoremAnd.Wiener
lake env python3 "$proof_dir/replay.py" --full
```

For a shorter replay ending with the implication, build `Erdos408.Additive PrimeNumberTheoremAnd.Wiener` and omit `--full`.

The script uses a fresh temporary output directory. The recorded checks used the pinned compiler and Mathlib cache with `lean -j2 -DautoImplicit=false` and the upstream import closure built directly. The displayed axioms are `propext`, `Classical.choice` and `Quot.sound`. Older names for a few tactics and lemmas can produce deprecation warnings.

## Attribution

The source files in this directory are provided under the [Apache License 2.0](LICENSE). This is a separate project by Kevinzhou123160 with OpenAI Codex assistance.

- The original statement is from Left to Solve. The imported header and proof are changed. The reduction through the two means follows [kkvirani's R2](https://github.com/lefttosolve2/open-math-agents/blob/1b2b28286c0737b023e488b7a41bb69210a2d32c/reductions/arxiv-1903.09619.R2.lean).
- The PNT component adapts [longvvy's proof](https://github.com/lefttosolve2/open-math-agents/blob/2abcad96ea394084dfeca77f4b63bb5e1af7ff2e/proofs/arxiv-1903.09619.R2.H1.lean) and work by Alex Kontorovich, Terence Tao and [the PrimeNumberTheoremAnd contributors](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd). The detailed source and modification notice is in [PNT435.lean](PNT435.lean).
- The normal order and upstream additive-height theory are due to [Plasma AI and the authors credited by that project](https://github.com/plasma-ai/erdos-408/blob/4ea44bf911f8668aec10ec25c4b309e8ed476666/README.md). Their source files and dependencies are fetched separately.
