import Smooth
import Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A weighted lower bound for average totient height
The external definition "f" counts positive iterates. The target starts at zero.
Both are handled here, including the value at one.
-/

open Filter Erdos408
open scoped Topology
noncomputable section

namespace BB

def hgt (n : ℕ) : ℕ := sInf {k : ℕ | (Nat.totient^[k]) n = 1}
def hsum (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, (hgt n : ℝ)

theorem W_lt_six (N : ℕ) : W N < 6 :=
  W_lt_six_of_bounds smooth_bound W_nine N

theorem hgt_one : hgt 1 = 0 := by
  have h : 0 ∈ {k : ℕ | (Nat.totient^[k]) 1 = 1} := by simp
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le h)

theorem f_one : f 1 = 1 := by
  have h : 1 ∈ {k : ℕ | 1 ≤ k ∧ Nat.totient^[k] 1 = 1} := by simp
  exact le_antisymm (Nat.sInf_le h) (Nat.sInf_mem ⟨1, h⟩).1

theorem hgt_eq_f {n : ℕ} (hn : n ≠ 1) : hgt n = f n := by
  unfold hgt Erdos408.f
  congr 1
  ext k
  change (Nat.totient^[k]) n = 1 ↔ 1 ≤ k ∧ (Nat.totient^[k]) n = 1
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra! hk
    obtain rfl : k = 0 := by omega
    exact hn h
  · exact And.right

theorem hsum_eq_fsum_sub {N : ℕ} (hN : 1 ≤ N) :
    hsum N = (∑ n ∈ Finset.Icc 1 N, (f n : ℝ)) - 1 := by
  unfold hsum
  rw [eq_sub_iff_add_eq]
  have hmem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun n => (f n : ℝ)) hmem]
  rw [hgt_one, f_one, Nat.cast_zero, Nat.cast_one, zero_add, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun n hn => by rw [hgt_eq_f (Finset.mem_erase.mp hn).1]

theorem F_le_hgt (n : ℕ) (hn : 1 ≤ n) : F n ≤ hgt n := by
  by_cases h : n = 1
  · simp [h, F_one]
  rw [hgt_eq_f h]
  have hn2 : 2 ≤ n := by omega
  rcases Nat.even_or_odd n with he|ho
  · exact le_of_eq (f_eq_F_of_even hn2 he).symm
  · rw [f_eq_F_add_one_of_odd hn2 ho]
    omega

private theorem pointwise (n N : ℕ) (hn : 1 ≤ n) (hN : 0 < N) :
    Real.log N + 5 * Real.log n - (hgt n : ℝ) * Real.log 400 ≤ (N : ℝ) * w n - 1 := by
  have hn0 : 0 < (n : ℝ) := by positivity
  have hw : 0 < w n := by unfold w; positivity
  have hp := Real.log_le_sub_one_of_pos (mul_pos (Nat.cast_pos.mpr hN) hw)
  rw [Real.log_mul (by positivity) hw.ne', w, Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hp
  have hmono : (F n : ℝ) * Real.log 400 ≤ (hgt n : ℝ) * Real.log 400 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (F_le_hgt n hn)) (Real.log_nonneg (by norm_num))
  unfold w
  norm_num only [Nat.cast_ofNat] at hp
  linarith

theorem height_lower (N : ℕ) (hN : 0 < N) :
    6 * N * Real.log N - 10 * N ≤ hsum N * Real.log 400 := by
  have h := Finset.sum_le_sum (s := Finset.Icc 1 N)
    (fun n hn => pointwise n N (Finset.mem_Icc.mp hn).1 hN)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum] at h
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_one] at h
  have hw := mul_le_mul_of_nonneg_left (W_lt_six N).le (Nat.cast_nonneg (α := ℝ) N)
  have hl := Real.le_sum_log_nat N
  have hio : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hio] at hl
  unfold hsum
  unfold W at hw
  linarith only [h, hw, hl]

theorem log400_lt : Real.log 400 < 6 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 400)]
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    (400 : ℝ) < 2.718 ^ (6 : ℕ) := by norm_num
    _ < Real.exp 1 ^ (6 : ℕ) := by gcongr
    _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num

theorem alpha_gt_one (a : ℝ)
    (hs : Tendsto (fun N : ℕ => hsum N / ((N : ℝ) * Real.log N)) atTop (𝓝 a)) : 1 < a := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun N : ℕ => (10 : ℝ) / Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hl : Tendsto (fun N : ℕ => 6 - (10 : ℝ) / Real.log N) atTop (𝓝 6) := by
    simpa using (tendsto_const_nhds (x := (6 : ℝ))).sub hzero
  have hr := hs.mul_const (Real.log 400)
  have ha : 6 ≤ a * Real.log 400 := by
    apply le_of_tendsto_of_tendsto hl hr
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hn : 0 < (N : ℝ) := by positivity
    have hp : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    have heq : 6 - 10 / Real.log N =
        (6 * N * Real.log N - 10 * N) / ((N : ℝ) * Real.log N) := by
      field_simp
    change 6 - 10 / Real.log N ≤ hsum N / ((N : ℝ) * Real.log N) * Real.log 400
    rw [heq, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (height_lower N (by omega)) (by positivity)
  by_contra! h
  have := mul_le_mul_of_nonneg_right h (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 400))
  linarith [log400_lt]

end BB
