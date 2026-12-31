import PrimeNumberTheoremAnd.Wiener
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @longvvy
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from open-math-agents, proof arxiv-1903.09619.R2.H1 (#374739).
-- https://github.com/lefttosolve2/open-math-agents/blob/2abcad96ea394084dfeca77f4b63bb5e1af7ff2e/proofs/arxiv-1903.09619.R2.H1.lean
-- The proof through chebyshev_asymptotic is adapted via
-- proofs/Constant7a.c7a_lt_14_797075.R1.H1.lean from the project
-- https://github.com/AlexKontorovich/PrimeNumberTheoremAnd at 55270df807
-- by Alex Kontorovich, Terence Tao and the project's contributors,
-- under the Apache License 2.0. The retained portions come from
-- PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean
-- and PrimeNumberTheoremAnd/Consequences.lean.
--
-- Changes for the Plasma AI distribution on Lean 4.35.0-rc3:
-- import the vendored PrimeNumberTheoremAnd.Wiener instead of carrying its
-- port here, isolate the remaining helper declarations, adjust theorem names
-- and present the two limits from R2.H1 directly, without the OMA import.
-- This module and the standalone PNT module are alternatives.

namespace BB.PNTProof

set_option maxHeartbeats 1200000

section PNTX_Base
open Filter Real

/-- log^b x / x^a goes to zero at infinity if a is positive. -/
theorem tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end PNTX_Base

-- Ported from PrimeNumberTheoremAnd: Consequences.lean (selected lemmas up to chebyshev_asymptotic)
section PNTX_Conseq

section PNTConseq
open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Asymptotics MeasureTheory intervalIntegral
open scoped Chebyshev

/-- If u ~ v and u-w = o(v) then w ~ v. -/
theorem equivalent_add_isLittleO {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (u - w) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← sub_sub_self u w]
  exact huv.sub_isLittleO hwu

theorem WeakPNT' : Tendsto (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) atTop (nhds 1) := by
  have : (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) =
      (fun N ↦ (∑ n ∈ range N, Λ n)/N + Λ N / N) := by
    ext N
    have : N ∈ Iic N := mem_Iic.mpr (le_refl _)
    rw [← Finset.sum_erase_add _ _ this, ← Nat.Iio_eq_range, Iic_erase]
    exact add_div _ _ _

  rw [this, ← add_zero 1]
  apply Tendsto.add _root_.WeakPNT
  convert squeeze_zero (f := fun N ↦ Λ N / N) (g := fun N ↦ log N / N) (t₀ := atTop) ?_ ?_ ?_
  · intro N
    exact div_nonneg vonMangoldt_nonneg (cast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right vonMangoldt_le_log (cast_nonneg N)
  have := tendsto_pow_log_div_pow_atTop 1 1 Real.zero_lt_one
  simp only [rpow_one] at this
  exact this.comp (tendsto_natCast_atTop_atTop (R := ℝ))

/-- An alternate form of the Weak PNT. -/
theorem WeakPNT'' : ψ ~[atTop] (fun x ↦ x) := by
    rw [(by rfl : ψ = (fun x ↦ ψ x))]
    simp_rw [Chebyshev.psi_eq_sum_Icc]
    apply IsEquivalent.trans (v := fun x ↦ (⌊x⌋₊:ℝ))
    · rw [isEquivalent_iff_tendsto_one]
      · convert! Tendsto.comp WeakPNT' tendsto_nat_floor_atTop
        infer_instance
      rw [eventually_iff]
      simp only [ne_eq, cast_eq_zero, floor_eq_zero, not_lt, mem_atTop_sets,
        Set.mem_ofPred_eq]
      use 1
      simp only [imp_self, implies_true]
    apply IsLittleO.isEquivalent
    rw [← isLittleO_neg_left]
    apply IsLittleO.of_bound
    intro ε hε
    simp only [Pi.sub_apply, neg_sub, norm_eq_abs, eventually_atTop]
    use ε⁻¹
    intro b hb
    have hb' : 0 ≤ b := le_of_lt (lt_of_lt_of_le (inv_pos_of_pos hε) hb)
    rw [abs_of_nonneg, abs_of_nonneg hb']
    · apply LE.le.trans _ ((inv_le_iff_one_le_mul₀' hε).mp hb)
      linarith [Nat.lt_floor_add_one b]
    rw [sub_nonneg]
    exact floor_le hb'

/-- `√x · log x = o(x)` as `x → ∞`. -/
lemma isLittleO_sqrt_mul_log : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] _root_.id := by
  have : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] fun x ↦ x := by
    refine (isLittleO_mul_iff_isLittleO_div ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx; exact (sqrt_ne_zero hx.le).mpr hx.ne'
    · convert! isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 2 with x
      rw [div_sqrt, sqrt_eq_rpow]
  exact this

theorem chebyshev_asymptotic : θ ~[atTop] id := by
  refine equivalent_add_isLittleO WeakPNT'' (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, ?_⟩
    simp only [one_mul, eventually_atTop]
    exact ⟨2, fun x hx ↦ by
      rw [Pi.sub_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by bound : 0 ≤ 2 * √x * log x)]
      exact (abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))).symm ▸
        Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)⟩
  · simpa only [mul_assoc] using! isLittleO_sqrt_mul_log.const_mul_left 2

end PNTConseq

end PNTX_Conseq

open Filter Asymptotics Real
open scoped Topology

/-- Abel summation transfers the asymptotic for θ to the prime count. -/
private theorem counting_limit :
    Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) * Real.log n / n) atTop (𝓝 1) := by
  have hθ : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (v := (id : ℝ → ℝ))
      ((eventually_gt_atTop 0).mono fun _ hx => hx.ne')).mp chebyshev_asymptotic
  have h := hθ.add Chebyshev.integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero
  rw [add_zero] at h
  refine (h.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.log_pos (show (1 : ℝ) < n by linarith)
  have hn0 : (0 : ℝ) < n := by linarith
  have heq := Chebyshev.primeCounting_eq_theta_div_log_add_integral hn'
  rw [Nat.floor_natCast] at heq
  simp only [Function.comp_apply, heq]
  field_simp

/-- At the nth prime, the counting limit gives n log p / p → 1.
Taking logarithms also gives log n / log p → 1. -/
private theorem nth_limit
    (hπ : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) * Real.log n / n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (Nat.nth Nat.Prime (n - 1) : ℝ) / ((n : ℝ) * Real.log n))
      atTop (𝓝 1) := by
  let p (n : ℕ) := Nat.nth Nat.Prime (n - 1)
  have hbound (n : ℕ) : n < p n := by
    unfold p
    have := Nat.add_two_le_nth_prime (n - 1)
    omega
  have hp : Tendsto p atTop atTop :=
    tendsto_atTop_mono (fun n => (hbound n).le) tendsto_id
  have hcount (n : ℕ) (hn : 0 < n) : Nat.primeCounting (p n) = n := by
    unfold Nat.primeCounting Nat.primeCounting' p
    rw [Nat.count_succ, if_pos (Nat.prime_nth_prime _)]
    change Nat.primeCounting' (Nat.nth Nat.Prime (n - 1)) + 1 = n
    rw [Nat.primeCounting'_nth_eq, Nat.sub_add_cancel hn]
  have h : Tendsto (fun n : ℕ => (n : ℝ) * log (p n) / p n) atTop (𝓝 1) := by
    refine (hπ.comp hp).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply, hcount n hn]
  have ht : Tendsto (fun n : ℕ => log (p n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hp)
  have hlog : Tendsto (fun n : ℕ => log n / log (p n)) atTop (𝓝 1) := by
    have hsmall : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using
        (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    have h₁ := (h.log one_ne_zero).mul ht.inv_tendsto_atTop
    have h₂ := (h₁.sub (hsmall.comp ht)).add_const 1
    rw [mul_zero, sub_zero, zero_add] at h₂
    refine h₂.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hp1 : (1 : ℝ) < p n := by exact_mod_cast hn.trans (hbound n)
    have hp0 : (0 : ℝ) < p n := by linarith
    have hl := Real.log_pos hp1
    simp only [Function.comp_apply, Pi.inv_apply, Real.log_div (by positivity : (n : ℝ) * log (p n) ≠ 0)
      hp0.ne', Real.log_mul hn0.ne' hl.ne']
    field_simp
    ring
  have hfinal := (h.mul hlog).inv₀ (by norm_num)
  rw [one_mul, inv_one] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hp1 : (1 : ℝ) < p n := by exact_mod_cast hn.trans (hbound n)
  have hl := Real.log_pos hp1
  change ((n : ℝ) * log (p n) / p n * (log n / log (p n)))⁻¹ =
    (p n : ℝ) / (n * log n)
  rw [div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ hl.ne', inv_div]

theorem _root_.BB.pnt :
    Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) * Real.log n / n)
      atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (Nat.nth Nat.Prime (n - 1) : ℝ) / ((n : ℝ) * Real.log n))
      atTop (𝓝 1) := by
  exact ⟨counting_limit, nth_limit counting_limit⟩

end BB.PNTProof

#print axioms BB.pnt
