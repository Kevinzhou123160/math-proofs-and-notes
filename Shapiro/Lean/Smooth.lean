import WeightBase

/-! Elementary finite Euler product estimate for the smooth part of the weight. -/

open Erdos408
noncomputable section
namespace BB

private def supported (N : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ P)

private theorem support_step (N : ℕ) (P : Finset ℕ) {p : ℕ} (hp : p ≠ 0) :
    (1 - w p) * (∑ n ∈ supported N (insert p P), w n) ≤
      ∑ n ∈ supported N P, w n := by
  let A := supported N (insert p P)
  have hd : A.filter (fun n => p ∣ n) ⊆ A.image (p * ·) := by
    intro n hn
    obtain ⟨han, m, rfl⟩ := Finset.mem_filter.mp hn
    obtain ⟨hi, hpr⟩ := Finset.mem_filter.mp han
    obtain ⟨hpos, hN⟩ := Finset.mem_Icc.mp hi
    have hnz : p * m ≠ 0 := by omega
    have hmz : m ≠ 0 := by
      intro h
      exact hnz (by rw [h, mul_zero])
    have hmd : m ∣ p * m := dvd_mul_left _ _
    exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hmz,
        le_trans (Nat.le_of_dvd hpos hmd) hN⟩,
        Finset.Subset.trans (Nat.primeFactors_mono hmd hnz) hpr⟩, rfl⟩
  have hc : A.filter (fun n => ¬ p ∣ n) ⊆ supported N P := by
    intro n hn
    obtain ⟨han, hnd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hi, hpr⟩ := Finset.mem_filter.mp han
    refine Finset.mem_filter.mpr ⟨hi, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp (hpr hq) with h | h
    · subst q
      exact (hnd (Nat.dvd_of_mem_primeFactors hq)).elim
    · exact h
  have hd' := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hd
    (fun n _ _ => w_nonneg n)
  have hc' := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hc
    (fun n _ _ => w_nonneg n)
  rw [Finset.sum_image (mul_right_injective₀ hp).injOn] at hd'
  simp_rw [w_mul] at hd'
  rw [← Finset.mul_sum] at hd'
  have hsplit := Finset.sum_filter_add_sum_filter_not A (fun n => p ∣ n) w
  change (1 - w p) * (∑ n ∈ A, w n) ≤ _
  linarith only [hd', hc', hsplit]

private theorem finite_product (N : ℕ) (P : Finset ℕ)
    (h : ∀ p ∈ P, p ≠ 0 ∧ w p < 1) :
    (∑ n ∈ supported N P, w n) ≤ ∏ p ∈ P, (1 - w p)⁻¹ := by
  induction P using Finset.induction_on with
  | empty =>
    have hsub : supported N ∅ ⊆ {1} := by
      intro n hn
      obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hn
      have he : n.primeFactors = ∅ :=
        Finset.Subset.antisymm hp (Finset.empty_subset _)
      have hnz := Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hi).1
      exact Finset.mem_singleton.mpr ((Nat.primeFactors_eq_empty.mp he).resolve_left hnz)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub
      (fun n _ _ => w_nonneg n)
    simpa using hle
  | @insert p P hp ih =>
    obtain ⟨hp0,hp1⟩ := h p (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hp, mul_comm, ← div_eq_mul_inv]
    apply (le_div_iff₀ (sub_pos.mpr hp1)).mpr
    rw [mul_comm]
    exact le_trans (support_step N P hp0)
      (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))

private theorem value3 : F 3 = 1 := by
  rw [F_prime_of_ne_two (by norm_num : Nat.Prime 3) (by decide)]
  exact F_two

private theorem value4 : F 4 = 2 := by
  rw [show (4 : ℕ) = 2*2 by decide, F_mul (by decide) (by decide), F_two]

private theorem value5 : F 5 = 2 := by
  rw [F_prime_of_ne_two (by norm_num : Nat.Prime 5) (by decide)]
  exact value4

private theorem value7 : F 7 = 2 := by
  rw [F_prime_of_ne_two (by norm_num : Nat.Prime 7) (by decide),
    show (7 : ℕ) - 1 = 2*3 by decide, F_mul (by decide) (by decide), F_two, value3]

private theorem value9 : F 9 = 2 := by
  rw [show (9 : ℕ) = 3*3 by decide, F_mul (by decide) (by decide), value3]

private theorem value11 : F 11 = 3 := by
  rw [F_prime_of_ne_two (by norm_num : Nat.Prime 11) (by decide),
    show (11 : ℕ) - 1 = 2*5 by decide, F_mul (by decide) (by decide), F_two, value5]

private theorem value13 : F 13 = 3 := by
  rw [F_prime_of_ne_two (by norm_num : Nat.Prime 13) (by decide),
    show (13 : ℕ) - 1 = 3*4 by decide, F_mul (by decide) (by decide), value3, value4]

private theorem value17 : F 17 = 4 := by
  rw [F_prime_of_ne_two (by norm_num : Nat.Prime 17) (by decide),
    show (17 : ℕ) - 1 = 4*4 by decide, F_mul (by decide) (by decide), value4]

private theorem value19 : F 19 = 3 := by
  rw [F_prime_of_ne_two (by norm_num : Nat.Prime 19) (by decide),
    show (19 : ℕ) - 1 = 2*9 by decide, F_mul (by decide) (by decide), F_two, value9]

private def smallPs : Finset ℕ := {2,3,5,7,11,13,17,19}

private theorem smallPs_good : ∀ p ∈ smallPs, p ≠ 0 ∧ w p < 1 := by
  intro p hp
  simp only [smallPs, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [w, F_two, value3, value5, value7, value11, value13, value17, value19]

private theorem smallPs_bound : (∏ p ∈ smallPs, (1 - w p)⁻¹) < (7 : ℝ)/2 := by
  norm_num [smallPs, Finset.prod_insert, w, F_two, value3, value5, value7,
    value11, value13, value17, value19]

theorem smooth_bound (N : ℕ) : (∑ n ∈ smooth N, w n) < (7:ℝ)/2 := by
  have keys : ∀ p : Fin 20, p.val.Prime → p.val ∈ smallPs := by decide
  have sub : smooth N ⊆ supported N smallPs := by
    intro n hn
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hi, ?_⟩
    intro q hq
    have hq19 : q ≤ 19 := hp q hq
    exact keys ⟨q,by omega⟩ (Nat.prime_of_mem_primeFactors hq)
  exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun n _ _ => w_nonneg n))
    (lt_of_le_of_lt (finite_product N smallPs smallPs_good) smallPs_bound)

theorem W_nine : (2:ℝ) < W 9 := by
  have sub : ({1,2,3,9} : Finset ℕ) ⊆ Finset.Icc 1 9 := by decide
  have hlo : (2:ℝ) < ∑ n ∈ ({1,2,3,9} : Finset ℕ), w n := by
    norm_num [Finset.sum_insert, w, F_one, F_two, value3, value9]
  exact lt_of_lt_of_le hlo (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun n _ _ => w_nonneg n))

end BB
