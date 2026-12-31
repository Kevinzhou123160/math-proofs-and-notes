import Erdos408.Additive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The weighted sum for the Bal–Bhatnagar problem. -/
open Erdos408
noncomputable section

namespace BB

def w (n : ℕ) : ℝ := (n : ℝ)^5 / (400 : ℝ) ^ F n

def W (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, w n

def smooth (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ 19)

theorem w_nonneg (n : ℕ) : 0 ≤ w n := by
  unfold w
  positivity

theorem w_mul (a b : ℕ) : w (a*b) = w a * w b := by
  by_cases ha : a = 0
  · simp [ha, w]
  by_cases hb : b = 0
  · simp [hb, w]
  unfold w
  rw [F_mul ha hb, pow_add, Nat.cast_mul, mul_pow, div_mul_div_comm]

@[simp] theorem w_one : w 1 = 1 := by simp [w, F_one]
@[simp] theorem w_two : w 2 = (2 : ℝ) / 25 := by norm_num [w, F_two]

end BB
