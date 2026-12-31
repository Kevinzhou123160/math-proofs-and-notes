import Erdos408.Additive
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From the mean square estimate to the first moment

Cauchy–Schwarz bounds the normalized sum of the errors by a function of
log log N tending to zero. The logarithmic main term is normalized using
the elementary two-sided bounds for the logarithm of a factorial.
-/

open Filter Finset
open scoped Topology
namespace BB

private theorem normalized_log_sum :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, Real.log n) / ((N : ℝ) * Real.log N))
      atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun N : ℕ => 1 - (1 : ℝ) / Real.log N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
    have hN' : (1 : ℝ) < N := by exact_mod_cast hN
    have hpos := Real.log_pos hN'
    have hden : 0 < (N : ℝ) * Real.log N := mul_pos (zero_lt_one.trans hN') hpos
    have hI : Icc 1 N = Ioc 0 N := Finset.Icc_add_one_left_eq_Ioc 0 N
    rw [hI, le_div_iff₀ hden]
    calc
      _ = (N : ℝ) * Real.log N - N := by field_simp
      _ ≤ _ := Real.le_sum_log_nat N
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
    have hN' : (1 : ℝ) < N := by exact_mod_cast hN
    have hden := mul_pos (zero_lt_one.trans hN') (Real.log_pos hN')
    have hI : Icc 1 N = Ioc 0 N := Finset.Icc_add_one_left_eq_Ioc 0 N
    rw [hI, div_le_iff₀ hden, one_mul]
    simpa only [Nat.floor_natCast] using Real.sum_log_le' hN'.le

private theorem normalized_error_sum (u : ℕ → ℝ) (C : ℝ)
    (hv : ∀ᶠ x : ℝ in atTop, ∑ n ∈ Icc 1 ⌊x⌋₊, (u n)^2 ≤
      C * x * Real.log x ^ 2 / Real.log (Real.log x) ^ 5) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, u n) / ((N : ℝ) * Real.log N))
      atTop (𝓝 0) := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hcast)
  have hpow : Tendsto (fun N : ℕ => Real.log (Real.log N) ^ 5) atTop atTop :=
    (tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)).comp hloglog
  have hlim : Tendsto (fun N : ℕ => Real.sqrt (C / Real.log (Real.log N) ^ 5))
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using ((tendsto_const_nhds (x := C)).div_atTop hpow).sqrt
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun _ => abs_nonneg _
  · filter_upwards [hcast.eventually hv, eventually_gt_atTop (1 : ℕ)] with N hV hN
    rw [Nat.floor_natCast] at hV
    have hN' : (1 : ℝ) < N := by exact_mod_cast hN
    have hden := mul_pos (zero_lt_one.trans hN') (Real.log_pos hN')
    simp only [Function.comp_apply]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, div_pow, div_le_iff₀ (pow_pos hden 2)]
    calc
      _ ≤ (N : ℝ) * ∑ n ∈ Icc 1 N, u n ^ 2 := by
        simpa [Nat.card_Icc] using (sq_sum_le_card_mul_sum_sq (s := Icc 1 N) (f := u))
      _ ≤ (N : ℝ) * (C * N * Real.log N ^ 2 / Real.log (Real.log N) ^ 5) :=
        mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _)
      _ = _ := by ring

/-- The mean square estimate for the iterated totient height implies its first-moment limit. -/
theorem tendsto_fsum (α C : ℝ)
    (hv : ∀ᶠ x : ℝ in Filter.atTop, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ((Erdos408.f n : ℝ) - α * Real.log n) ^ 2 ≤
      C * x * Real.log x ^ 2 / Real.log (Real.log x) ^ 5) :
    Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (Erdos408.f n : ℝ)) /
      ((N : ℝ) * Real.log N)) Filter.atTop (𝓝 α) := by
  have herr := normalized_error_sum (fun n => (Erdos408.f n : ℝ) - α * Real.log n) C hv
  have h := herr.add (normalized_log_sum.const_mul α)
  simp only [zero_add, mul_one] at h
  refine h.congr' (Eventually.of_forall ?_)
  intro N
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end BB
