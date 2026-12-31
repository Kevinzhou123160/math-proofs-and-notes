import Endpoints
import Bridge

/-!
# A quantitative interval for the Shapiro normal order constant

The argument uses the two elementary moment bounds. The interval theorem
applies to any proposed limit of the normalized height sums.
-/

open Filter Erdos408 BB.High
open scoped Topology
noncomputable section

namespace BB

private theorem z_gt_one : 1 < High.z := by norm_num [High.z]

private theorem upper_single (n N : ℕ) (hn : 1 ≤ n) (hu : n ≤ N) :
    (hgt n : ℝ) * Real.log High.z - 35 * Real.log N ≤
      (N : ℝ) * High.v n - 1 + Real.log High.z := by
  have hn0 : (0:ℝ) < n := by positivity
  have hN0 : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hz : 0 < High.z := zero_lt_one.trans z_gt_one
  have hv : 0 < High.v n := by unfold High.v; positivity
  have hl := Real.log_le_sub_one_of_pos (mul_pos hN0 hv)
  rw [Real.log_mul hN0.ne' hv.ne', High.v, Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hF : (hgt n : ℝ) ≤ (F n : ℝ) + 1 := by
    by_cases h : n = 1
    · simp [h, hgt_one, F_one]
    have hn2 : 2 ≤ n := by omega
    rw [hgt_eq_f h]
    rcases Nat.even_or_odd n with he | ho
    · rw [f_eq_F_of_even hn2 he]
      exact le_add_of_nonneg_right zero_le_one
    · rw [f_eq_F_add_one_of_odd hn2 ho, Nat.cast_add, Nat.cast_one]
  have ha := mul_le_mul_of_nonneg_right hF (Real.log_pos z_gt_one).le
  have hb := Real.log_le_log hn0 (Nat.cast_le.mpr hu)
  unfold High.v
  linarith only [hl,ha,hb]

theorem height_upper (N : ℕ) :
    hsum N * Real.log High.z ≤
      35 * N * Real.log N + (2 + Real.log High.z) * N := by
  have h := Finset.sum_le_sum (s := Finset.Icc 1 N) (fun n hn =>
    upper_single n N (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_one] at h
  have hv := mul_le_mul_of_nonneg_left (High.total_bound N) (Nat.cast_nonneg (α := ℝ) N)
  unfold hsum
  linarith only [h,hv,Nat.cast_nonneg (α := ℝ) N]

theorem alpha_interval (a : ℝ)
    (hs : Tendsto (fun N : ℕ => hsum N / ((N : ℝ) * Real.log N)) atTop (𝓝 a)) :
    6 / Real.log 400 ≤ a ∧ a ≤ 35 / Real.log (17 * 2 ^ 31) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  constructor
  · have hzero : Tendsto (fun N : ℕ => (10 : ℝ) / Real.log N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    have hl : Tendsto (fun N : ℕ => 6 - (10 : ℝ) / Real.log N) atTop (𝓝 6) := by
      simpa using (tendsto_const_nhds (x := (6 : ℝ))).sub hzero
    rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<400))]
    apply le_of_tendsto_of_tendsto hl (hs.mul_const (Real.log 400))
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hn : 0 < (N : ℝ) := by positivity
    have hp : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    have heq : 6 - 10 / Real.log N =
        (6 * N * Real.log N - 10 * N) / ((N : ℝ) * Real.log N) := by
      field_simp
    change 6 - 10 / Real.log N ≤ hsum N / ((N : ℝ) * Real.log N) * Real.log 400
    rw [heq, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (height_lower N (by omega)) (by positivity)
  · let c := 2 + Real.log High.z
    have hzero : Tendsto (fun N : ℕ => c / Real.log N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    have hr : Tendsto (fun N : ℕ => 35 + c / Real.log N) atTop (𝓝 35) := by
      simpa using (tendsto_const_nhds (x := (35 : ℝ))).add hzero
    change a ≤ 35 / Real.log High.z
    rw [le_div_iff₀ (Real.log_pos z_gt_one)]
    apply le_of_tendsto_of_tendsto (hs.mul_const (Real.log High.z)) hr
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hn : 0 < (N : ℝ) := by positivity
    have hp : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    have heq : 35 + c / Real.log N =
        (35 * N * Real.log N + c * N) / ((N : ℝ) * Real.log N) := by
      field_simp
    change hsum N / ((N : ℝ) * Real.log N) * Real.log High.z ≤ 35 + c / Real.log N
    rw [heq, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (height_upper N) (by positivity)

theorem strict_interval :
    1 < 6 / Real.log 400 ∧ 35 / Real.log (17 * 2 ^ 31) < 1 / Real.log 2 := by
  constructor
  · rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<400)), one_mul]
    exact log400_lt
  · have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    change 35 / Real.log High.z < 1 / Real.log 2
    rw [div_lt_div_iff₀ (Real.log_pos z_gt_one) h2, one_mul]
    have he := Real.log_lt_log (by positivity : (0:ℝ) < 2 ^ 35)
      (by norm_num [High.z] : (2:ℝ) ^ 35 < High.z)
    rw [Real.log_pow] at he
    norm_num only [Nat.cast_ofNat] at he
    exact he

theorem average_interval_of_rate (r : Rate) :
    ∃ a : ℝ, 6 / Real.log 400 ≤ a ∧ a ≤ 35 / Real.log (17 * 2 ^ 31) ∧
      Tendsto (fun N : ℕ => hsum N / ((N : ℝ) * Real.log N)) atTop (𝓝 a) := by
  obtain ⟨b,-,-,hs,-⟩ := average_of_rate r
  exact ⟨1 + b,(alpha_interval _ hs).1,(alpha_interval _ hs).2,hs⟩

end BB

#print axioms BB.alpha_interval
#print axioms BB.strict_interval
