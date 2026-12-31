import Moment

/-!
# Density separation in the question of Erdős and Subbarao (1972, p. 125)

The two finite moment bounds imply that the normalized iteration count
avoids fixed neighborhoods of both Pillai endpoints on a set of density one.
No normal-order theorem is needed in this argument.
-/

open Filter Erdos408
open scoped Topology

noncomputable section

namespace BB

private theorem exc_hgt_le {n : ℕ} (hn : 2 ≤ n) :
    (hgt n : ℝ) ≤ F n + 1 := by
  rw [hgt_eq_f (by omega : n ≠ 1)]
  rcases Nat.even_or_odd n with he | ho
  · rw [f_eq_F_of_even hn he]
    exact le_add_of_nonneg_right zero_le_one
  · rw [f_eq_F_add_one_of_odd hn ho, Nat.cast_add, Nat.cast_one]

private theorem exc_exp_le {x y : ℝ} (hy : 0 < y) (h : x ≤ Real.log y) :
    Real.exp x ≤ y := by
  simpa only [Real.exp_log hy] using Real.exp_le_exp.mpr h

private theorem exc_weight {z a δ : ℝ} (hz : 1 < z)
    (hδl : δ ≤ 6 - Real.log 400) (hδu : δ ≤ a * Real.log z - 35)
    {n : ℕ} (hn : 2 ≤ n)
    (he : (hgt n : ℝ) / Real.log n ≤ 1 ∨ a ≤ (hgt n : ℝ) / Real.log n) :
    Real.exp ((δ - 1) * Real.log n) ≤ w n + z * (z ^ F n / (n : ℝ) ^ 36) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hz0 : 0 < z := by linarith
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  rcases he with hl | hu
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply exc_exp_le (by unfold w; positivity)
    have hF : (F n : ℝ) ≤ Real.log n := by
      have := (div_le_iff₀ hln).mp hl
      rw [one_mul] at this
      exact (Nat.cast_le.mpr (F_le_hgt n (by omega))).trans this
    rw [w, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    have hc := mul_le_mul_of_nonneg_right hF
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 400))
    linarith only [hc, mul_le_mul_of_nonneg_right hδl hln.le]
  · apply le_add_of_nonneg_of_le (w_nonneg n)
    apply exc_exp_le (by positivity)
    have hF := ((le_div_iff₀ hln).mp hu).trans (exc_hgt_le hn)
    rw [Real.log_mul hz0.ne' (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    have hc := mul_le_mul_of_nonneg_right hF (Real.log_pos hz).le
    linarith only [hc, mul_le_mul_of_nonneg_right hδu hln.le]

private theorem exc_count {z a δ : ℝ} (hz : 1 < z)
    (hδl : δ ≤ 6 - Real.log 400) (hδu : δ ≤ a * Real.log z - 35)
    (hδ1 : δ ≤ 1) (N : ℕ)
    (hu : (∑ n ∈ Finset.Icc 1 N, z ^ F n / (n : ℝ) ^ 36) ≤ 112 / 45) :
    ((((Finset.Icc 2 N).filter (fun n => (hgt n : ℝ) / Real.log n ≤ 1 ∨
      a ≤ (hgt n : ℝ) / Real.log n)).card : ℝ) * Real.exp ((δ - 1) * Real.log N))
      ≤ 6 + z * (112 / 45) := by
  let s := (Finset.Icc 2 N).filter (fun n => (hgt n : ℝ) / Real.log n ≤ 1 ∨
      a ≤ (hgt n : ℝ) / Real.log n)
  have hz0 : 0 < z := by linarith
  have hsub : s ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨h2, hN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Icc.mpr ⟨by omega, hN⟩
  calc
    _ = ∑ _n ∈ s, Real.exp ((δ - 1) * Real.log N) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ s, (w n + z * (z ^ F n / (n : ℝ) ^ 36)) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hn', he⟩ := Finset.mem_filter.mp hn
      obtain ⟨h2, hN⟩ := Finset.mem_Icc.mp hn'
      refine le_trans ?_ (exc_weight hz hδl hδu h2 he)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left
        (Real.log_le_log (by positivity) (Nat.cast_le.mpr hN)) (sub_nonpos.mpr hδ1)
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (w n + z * (z ^ F n / (n : ℝ) ^ 36)) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun n _ _ => add_nonneg (w_nonneg n) (by positivity))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (W_lt_six N).le (mul_le_mul_of_nonneg_left hu hz0.le)

private theorem exc_density {z a : ℝ} (hz : 1 < z)
    (ha : 35 < a * Real.log z)
    (hu : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N, z ^ F n / (n : ℝ) ^ 36) ≤ 112 / 45) :
    Tendsto (fun N : ℕ => (((Finset.Icc 2 N).filter (fun n =>
      (hgt n : ℝ) / Real.log n ≤ 1 ∨ a ≤ (hgt n : ℝ) / Real.log n)).card : ℝ) / N)
      atTop (𝓝 0) := by
  let δ := min (6 - Real.log 400) (min (a * Real.log z - 35) 1)
  have hδ : 0 < δ := lt_min (sub_pos.mpr log400_lt) (lt_min (sub_pos.mpr ha) zero_lt_one)
  have hl : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun N : ℕ => Real.exp (δ * Real.log N)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hl.const_mul_atTop hδ)
  have hzero : Tendsto (fun N : ℕ => (6 + z * (112 / 45)) / Real.exp (δ * Real.log N))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · exact Eventually.of_forall (fun N => by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hN0 : 0 < (N : ℝ) := by positivity
    have hc := exc_count (δ := δ) (a := a) hz (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) N (hu N)
    have hmul : Real.exp (δ * Real.log N) = Real.exp ((δ - 1) * Real.log N) * N := by
      rw [show δ * Real.log N = (δ - 1) * Real.log N + Real.log N by ring,
          Real.exp_add, Real.exp_log hN0]
    apply (div_le_div_iff₀ hN0 (Real.exp_pos _)).mpr
    rw [hmul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc hN0.le

/-- A fixed interval strictly between the two endpoints contains the normalized
totient height for a set of integers of natural density one. -/
theorem density_of_upper
    (upper_bound : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N,
      ((17 : ℝ) * 2 ^ 31) ^ F n / (n : ℝ) ^ 36) ≤ 112 / 45) :
    ∃ a : ℝ, 1 < a ∧ a < 1 / Real.log 2 ∧
      Tendsto (fun N : ℕ => (((Finset.Icc 2 N).filter (fun n =>
        (hgt n : ℝ) / Real.log n ≤ 1 ∨ a ≤ (hgt n : ℝ) / Real.log n)).card : ℝ) / N)
        atTop (𝓝 0) := by
  let z := (17 : ℝ) * 2 ^ 31
  have hz : 1 < z := by norm_num [z]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall : (1 : ℝ) < 1 / Real.log 2 := by
    rw [lt_div_iff₀ h2, one_mul]
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have hbig : 35 / Real.log z < 1 / Real.log 2 := by
    rw [div_lt_div_iff₀ (Real.log_pos hz) h2, one_mul]
    have he := Real.log_lt_log (by positivity : (0 : ℝ) < 2 ^ 35)
      (by norm_num [z] : (2 : ℝ) ^ 35 < z)
    rw [Real.log_pow] at he
    norm_num [z] at he ⊢
    exact he
  obtain ⟨a, h, ha⟩ := exists_between (max_lt hsmall hbig)
  exact ⟨a, (max_lt_iff.mp h).1, ha,
    exc_density hz ((div_lt_iff₀ (Real.log_pos hz)).mp (max_lt_iff.mp h).2) upper_bound⟩

/-- Every limit in natural density of the normalized totient height is strictly
between the two proposed endpoints. This implication does not require a proof
of existence or any information about the distribution of primes. -/
theorem endpoints_of_upper
    (upper_bound : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N,
      ((17 : ℝ) * 2 ^ 31) ^ F n / (n : ℝ) ^ 36) ≤ 112 / 45)
    (α : ℝ)
    (hlim : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ => (((Finset.Icc 2 N).filter (fun n =>
        |(hgt n : ℝ) / Real.log n - α| < ε)).card : ℝ) / N) atTop (𝓝 1)) :
    1 / Real.log 3 < α ∧ α < 1 / Real.log 2 := by
  obtain ⟨a, -, ha, hden⟩ := density_of_upper upper_bound
  have hinter (ε : ℝ) (hε : 0 < ε) : ∃ x : ℝ, |x - α| < ε ∧ 1 < x ∧ x < a := by
    by_contra! h
    have hbad : (1 : ℝ) ≤ 0 := by
      apply le_of_tendsto_of_tendsto (hlim ε hε) hden
      refine Eventually.of_forall fun N => ?_
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (α := ℝ) N)
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro n hn
      obtain ⟨hn, hx⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨hn, ?_⟩
      rcases le_or_gt ((hgt n : ℝ) / Real.log n) 1 with hl | hl
      · exact Or.inl hl
      · exact Or.inr (h _ hx hl)
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hbad
  have hl : 1 ≤ α := by
    by_contra! hh
    obtain ⟨x, hx, hx1, -⟩ := hinter (1 - α) (by linarith)
    linarith only [hx1, (abs_lt.mp hx).2]
  have hu : α ≤ a := by
    by_contra! hh
    obtain ⟨x, hx, -, hxa⟩ := hinter (α - a) (by linarith)
    linarith only [hxa, (abs_lt.mp hx).1]
  have h3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
    linarith [Real.exp_one_lt_d9]
  refine ⟨lt_of_lt_of_le ?_ hl, hu.trans_lt ha⟩
  rw [div_lt_iff₀ (by linarith : 0 < Real.log 3), one_mul]
  exact h3

end BB
