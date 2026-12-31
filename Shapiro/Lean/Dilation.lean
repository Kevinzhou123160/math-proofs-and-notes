import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

namespace BB

/-- A fixed positive dilation and integer rounding preserve an asymptotic
    normalized by the first power of the size and one logarithm. -/
theorem tendsto_dilation (S : ℕ → ℝ) (a b : ℝ) (hb : 0 < b)
    (hs : Tendsto (fun n : ℕ => S n / ((n : ℝ) * Real.log n)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => S ⌊b * (n : ℝ)⌋₊ / (b * (n : ℝ) * Real.log n)) atTop (𝓝 a) := by
  let m : ℕ → ℕ := fun n => ⌊b * (n : ℝ)⌋₊
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_mul_atTop b hb
  have hmc : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hr : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 b) :=
    (tendsto_nat_floor_mul_div_atTop hb.le).comp hn
  have hf : Tendsto (fun n => (m n : ℝ) / (b * n)) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp (hn.const_mul_atTop hb)
  have hl : Tendsto (fun n => Real.log (m n) / Real.log n) atTop (𝓝 1) := by
    have h := (hr.log hb.ne').div_atTop (Real.tendsto_log_atTop.comp hn)
    have h' := h.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at h'
    refine h'.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop (1 : ℝ)),
      hmc.eventually (eventually_gt_atTop (0 : ℝ))] with n hn1 hm0
    change Real.log ((m n : ℝ) / n) / Real.log n + 1 = _
    have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn1
    rw [Real.log_div hm0.ne' hn0.ne', sub_div, div_self (Real.log_pos hn1).ne']
    ring
  have h := ((hs.comp hm).mul hf).mul hl
  rw [mul_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hmc.eventually (eventually_gt_atTop (1 : ℝ))] with n hm1
  have hm0 : (0 : ℝ) < m n := zero_lt_one.trans hm1
  have hlog : 0 < Real.log (m n) := Real.log_pos hm1
  change S (m n) / ((m n : ℝ) * Real.log (m n)) *
    ((m n : ℝ) / (b * n)) * (Real.log (m n) / Real.log n) =
    S (m n) / (b * (n : ℝ) * Real.log n)
  rw [div_mul_div_comm, div_mul_div_comm]
  field_simp

end BB
