import Upper
import Exceptional

/-!
# Excluding the two Euler-iteration endpoints

This answers the final sentence of question (ii) on page 125 of Erdős and
Subbarao, "On the iterates of some arithmetic functions" (1972).
The proof is independent of the existence of a normal order.
-/

open Filter
open scoped Topology
noncomputable section

namespace BB

/-- A fixed open interval strictly inside the Pillai endpoints contains the
normalized totient height outside a set of natural density zero. -/
theorem density_separation :
    ∃ a : ℝ, 1 < a ∧ a < 1 / Real.log 2 ∧
      Tendsto (fun N : ℕ => (((Finset.Icc 2 N).filter (fun n =>
        (hgt n : ℝ) / Real.log n ≤ 1 ∨ a ≤ (hgt n : ℝ) / Real.log n)).card : ℝ) / N)
        atTop (𝓝 0) :=
  density_of_upper upper_bound

/-- Neither proposed endpoint can be the limit in natural density. -/
theorem endpoint_exclusion (α : ℝ)
    (hlim : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ => (((Finset.Icc 2 N).filter (fun n =>
        |(hgt n : ℝ) / Real.log n - α| < ε)).card : ℝ) / N) atTop (𝓝 1)) :
    1 / Real.log 3 < α ∧ α < 1 / Real.log 2 :=
  endpoints_of_upper upper_bound α hlim

end BB

#print axioms BB.density_separation
#print axioms BB.endpoint_exclusion
