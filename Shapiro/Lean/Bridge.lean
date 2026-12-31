import Moment
import Variance
import Dilation
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Nth

/-!
# Formal interface with Plasma AI's result and the two limits

The source of the statement "Rate" is theorem Erdos408.normal_order_rate in
plasma-ai/erdos-408 at 4ea44bf911f8668aec10ec25c4b309e8ed476666, Solution.lean.
Its proof is supplied externally. The prime asymptotics are separated from it.
The limits reduction follows the argument in the LTS reduction R2 by @kkvirani.
-/
open Filter Erdos408
open scoped Topology
noncomputable section

namespace BB

def Rate : Prop :=
  ∃ α : ℝ, 1 / Real.log 3 ≤ α ∧ α ≤ 1 / Real.log 2 ∧ ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((f n : ℝ) - α * Real.log n) ^ 2 ≤
        C * x * Real.log x ^ 2 / Real.log (Real.log x) ^ 5 ∧
      (((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
          Real.log n / Real.log (Real.log n) < |(f n : ℝ) - α * Real.log n|).card : ℝ) ≤
        C * (x / Real.log (Real.log x) ^ 3 + √x)

def PrimeLimits : Prop :=
  Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) * Real.log n / n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (Nat.nth Nat.Prime (n - 1) : ℝ) / ((n : ℝ) * Real.log n)) atTop (𝓝 1)

def Average : Prop :=
  ∃ b : ℝ, 0 < b ∧ b < 1 ∧
    Tendsto (fun n : ℕ => hsum n / ((n : ℝ) * Real.log n)) atTop (𝓝 (1 + b)) ∧
    Tendsto (fun n : ℕ => hsum ⌊b * (n : ℝ)⌋₊ / (b * (n : ℝ) * Real.log n)) atTop (𝓝 (1 + b))

def countingApproximation (b : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)^2 / hsum n + (b * (n : ℝ))^2 / hsum ⌊b * (n : ℝ)⌋₊

def Problem : Prop :=
  ∃ b : ℝ, 0 < b ∧ b < 1 ∧
    Tendsto (fun n : ℕ => countingApproximation b n / (Nat.primeCounting n : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (Nat.nth Nat.Prime (n - 1) : ℝ) / hsum n) atTop (𝓝 (1 / (1 + b)))

/-- The entire averaged-height step in the second reduction, using only the
    independently stated normal order theorem. -/
theorem average_of_rate (r : Rate) : Average := by
  obtain ⟨a, -, hmax, C, hv⟩ := r
  have h0 := tendsto_fsum a C (hv.mono fun _ h => h.1)
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinf : Tendsto (fun n : ℕ => (n : ℝ) * Real.log n) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlog
  have h1 : Tendsto (fun n : ℕ => (1:ℝ) / ((n:ℝ)*Real.log n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hinf
  have ht := h0.sub h1
  rw [sub_zero] at ht
  have hs : Tendsto (fun n : ℕ => hsum n / ((n:ℝ) * Real.log n)) atTop (𝓝 a) := by
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hsum_eq_fsum_sub hn, sub_div]
  have hlo := alpha_gt_one a hs
  have hhi : a < 2 := by
    refine hmax.trans_lt ((div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr ?_)
    linarith [Real.log_two_gt_d9]
  have hb : 0 < a - 1 := by linarith
  refine ⟨a - 1, hb, by linarith, ?_⟩
  rw [show 1 + (a - 1) = a by ring]
  exact ⟨hs, tendsto_dilation hsum a (a-1) hb hs⟩

theorem problem_of_limits (hprime : PrimeLimits) (havg : Average) : Problem := by
  obtain ⟨b,hb,hb',hA,hB⟩ := havg
  obtain ⟨hp,hnth⟩ := hprime
  have hpos : 0 < 1 + b := by linarith
  have hne := hpos.ne'
  have Apos := hA.eventually_const_lt hpos
  have Bpos := hB.eventually_const_lt hpos
  have Ppos := hp.eventually_const_lt (show (0:ℝ) < 1 by norm_num)
  refine ⟨b,hb,hb',?_,?_⟩
  · have ha := (tendsto_const_nhds (x := (1:ℝ))).div hA hne
    have hb2 := (tendsto_const_nhds (x := b)).div hB hne
    have h := (ha.add hb2).div hp one_ne_zero
    rw [← add_div, div_self hne, div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1, Apos, Bpos, Ppos] with n hn ha' hb'' hp'
    have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hs0 : hsum n ≠ 0 := by
      intro h0
      rw [h0, zero_div] at ha'
      exact lt_irrefl _ ha'
    have hs1 : hsum ⌊b * (n:ℝ)⌋₊ ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hb''
      exact lt_irrefl _ hb''
    have hp0 : (Nat.primeCounting n : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hp'
      exact lt_irrefl _ hp'
    simp only [Pi.div_apply, countingApproximation]
    field_simp
  · have h := hnth.div hA hne
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1, Apos] with n hn ha'
    have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hs0 : hsum n ≠ 0 := by
      intro h0
      rw [h0, zero_div] at ha'
      exact lt_irrefl _ ha'
    simp only [Pi.div_apply]
    field_simp

theorem problem_of_rate_and_primes (r : Rate) (hprime : PrimeLimits) : Problem :=
  problem_of_limits hprime (average_of_rate r)

end BB
