import WeightBase
import Mathlib.Tactic.Choose
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Erdos408 Finset

namespace BB

/-- Every prime factor above 19 points to an integer m ≥ 10 of
strictly smaller height through p = 2m + 1. -/
private theorem shifted_weight {m : ℕ} (hm : 10 ≤ m) (hp : Nat.Prime (2*m+1)) :
    w (2*m + 1) ≤ (5:ℝ) / 48 * w m := by
  have hf : F (2*m + 1) = 1 + F m := by
    rw [F_prime_of_ne_two hp (by omega), Nat.add_sub_cancel,
      F_mul (by decide) (by omega), F_two]
  have hm' : (10:ℝ) ≤ m := by exact_mod_cast hm
  have hpow : (2 * (m : ℝ) + 1)^5 ≤ (5:ℝ) / 48 * 400 * (m:ℝ)^5 := by
    calc
      _ ≤ ((21:ℝ) / 10 * m)^5 :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  unfold w
  rw [hf, pow_add, pow_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [← mul_div_assoc]
  calc
    _ ≤ ((5:ℝ) / 48 * 400 * (m:ℝ)^5) / (400 * 400^F m) :=
      div_le_div_of_nonneg_right hpow (by positivity)
    _ = _ := by field_simp

private theorem pair_of_nonsmooth {N n : ℕ} (hn : n ∈ Icc 1 N \ smooth N) :
    ∃ a : ℕ × ℕ, a ∈ Icc 10 (N/2) ×ˢ Icc 1 (N/2) ∧
      n = (2*a.1 + 1) * a.2 ∧ w n ≤ (5:ℝ)/48 * w a.1 * w a.2 := by
  obtain ⟨hin, hout⟩ := mem_sdiff.mp hn
  have hnpos := (mem_Icc.mp hin).1
  have hnN := (mem_Icc.mp hin).2
  have hex : ¬ ∀ p ∈ n.primeFactors, p ≤ 19 :=
    fun h => hout (mem_filter.mpr ⟨hin, h⟩)
  obtain ⟨p, h⟩ := not_forall.mp hex
  obtain ⟨hpn, hpgt⟩ := not_imp.mp h
  have hp := Nat.prime_of_mem_primeFactors hpn
  have hd := Nat.dvd_of_mem_primeFactors hpn
  have hple := Nat.le_of_dvd hnpos hd
  obtain ⟨m, rfl⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hd
  have hkle : 2*k ≤ n := hk ▸ Nat.mul_le_mul_right k (by omega)
  have hkne : k ≠ 0 := by
    intro he
    rw [he, mul_zero] at hk
    omega
  refine ⟨(m,k), mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
    mem_Icc.mpr ⟨by omega, by omega⟩⟩, hk, ?_⟩
  rw [hk, w_mul]
  exact mul_le_mul_of_nonneg_right (shifted_weight (by omega) hp) (w_nonneg _)

/-- Inject the nonsmooth integers into pairs (m,k) with n = (2m+1)k.
All prime divisibility restrictions can then be discarded by positivity. -/
private theorem nonsmooth_weight (N : ℕ) :
    (∑ n ∈ Icc 1 N \ smooth N, w n) ≤
      (5:ℝ)/48 * (∑ m ∈ Icc 10 (N/2), w m) * W (N/2) := by
  classical
  choose! e he hn hw using (fun n (h : n ∈ Icc 1 N \ smooth N) => pair_of_nonsmooth h)
  calc
    _ ≤ ∑ a ∈ Icc 10 (N/2) ×ˢ Icc 1 (N/2), (5:ℝ)/48 * w a.1 * w a.2 := by
      refine sum_le_sum_of_injOn e ?_ ?_ hw ?_
      · intro i hi j hj hij
        rw [hn i hi, hn j hj, hij]
      · intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
        exact he i hi
      · intro a _ _
        exact mul_nonneg (mul_nonneg (by norm_num) (w_nonneg _)) (w_nonneg _)
    _ = _ := by
      rw [sum_product]
      simp only [← mul_sum]
      rw [← sum_mul, ← mul_sum]
      rfl

private theorem tail_le_four {M : ℕ} (hM : W M < 6) (h9 : (2:ℝ) < W 9) :
    (∑ m ∈ Icc 10 M, w m) ≤ 4 := by
  by_cases h : 9 ≤ M
  · have hd : Disjoint (Icc 10 M) (Icc 1 9) := by
      rw [Finset.disjoint_left]
      simp only [mem_Icc]
      omega
    have hu : Icc 10 M ∪ Icc 1 9 = Icc 1 M := by
      ext i
      simp only [mem_union, mem_Icc]
      omega
    have hh : (∑ m ∈ Icc 10 M, w m) + W 9 = W M := by
      unfold W
      rw [← sum_union hd, hu]
    linarith
  · have he : Icc 10 M = ∅ := by
      ext i
      simp only [mem_Icc, notMem_empty, iff_false]
      omega
    rw [he, sum_empty]
    norm_num

/-- The two finite bounds imply a uniform bound for the entire weighted sum. -/
theorem W_lt_six_of_bounds
    (smooth_bound : ∀ N : ℕ, (∑ n ∈ smooth N, w n) < (7:ℝ)/2)
    (W_nine : (2:ℝ) < W 9) (N : ℕ) : W N < 6 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hz : N = 0
    · simp [hz, W]
    have hh : W (N/2) < 6 := ih _ (by omega)
    have hpos : 0 ≤ W (N/2) := sum_nonneg fun n _ => w_nonneg n
    have ht := tail_le_four hh W_nine
    have hb : (∑ n ∈ Icc 1 N \ smooth N, w n) ≤ (5:ℝ)/48 * 4 * 6 :=
      (nonsmooth_weight N).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) hh.le hpos (by norm_num))
    have hs : smooth N ⊆ Icc 1 N := filter_subset _ _
    unfold W
    rw [← sum_sdiff hs]
    linarith [smooth_bound N]

end BB
