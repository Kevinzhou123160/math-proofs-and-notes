import Bridge
import Alpha
import PNT435

/-!
The result type and private definitions below are the LTS statement
arxiv-1903.09619.lean. The only argument is the external Plasma input.
-/

namespace OMA.S_arxiv_1903_09619

open Filter
open scoped Topology

private noncomputable def height (n : ℕ) : ℕ :=
  sInf {k : ℕ | (Nat.totient^[k]) n = 1}

private noncomputable def heightSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (height k : ℝ)

private noncomputable def countingApproximation (b : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 / heightSum n +
    (b * (n : ℝ)) ^ 2 / heightSum ⌊b * (n : ℝ)⌋₊

/-- Conjectures 1 and 2 of Bal and Bhatnagar (https://arxiv.org/abs/1903.09619).
The same positive constant b appears in the two asymptotic formulas
for the prime-counting function and the nth prime in terms of sums
of totient iteration heights. The paper gives the numerical
estimate 0.22996 for b. -/
theorem from_normal_order (normalOrder : BB.Rate) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧
      Tendsto (fun n : ℕ =>
        countingApproximation b n / (Nat.primeCounting n : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => (Nat.nth Nat.Prime (n - 1) : ℝ) / heightSum n)
        atTop (𝓝 (1 / (1 + b))) := by
  exact BB.problem_of_rate_and_primes normalOrder BB.pnt

end OMA.S_arxiv_1903_09619

#print axioms BB.W_lt_six
#print axioms BB.upper_bound
#print axioms BB.endpoint_exclusion
#print axioms BB.density_separation
#print axioms BB.height_upper
#print axioms BB.alpha_interval
#print axioms BB.strict_interval
#print axioms BB.average_interval_of_rate
#print axioms BB.height_lower
#print axioms BB.average_of_rate
#print axioms BB.pnt
#print axioms OMA.S_arxiv_1903_09619.from_normal_order
