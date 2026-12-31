import Alpha
import PNT435

/-!
# Uniqueness of the parameter and bounds for the same witness

The second limit determines b by itself. Both asymptotics and the
mean-height formula hold for this parameter. All the hypotheses about
normal order are contained in the single input BB.Rate.
-/

open Filter
open scoped Topology
noncomputable section

namespace BB

def NthLimit (b : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (Nat.nth Nat.Prime (n - 1) : ℝ) / hsum n)
    atTop (𝓝 (1 / (1 + b)))

def Both (b : ℝ) : Prop :=
  0 < b ∧ b < 1 ∧
    Tendsto (fun n : ℕ => countingApproximation b n / (Nat.primeCounting n : ℝ))
      atTop (𝓝 1) ∧ NthLimit b

def MeanSlope (a : ℝ) : Prop :=
  Tendsto (fun n : ℕ => hsum n / ((n : ℝ) * Real.log n)) atTop (𝓝 a)

theorem unique_nth_limit {b c : ℝ} (hb : NthLimit b) (hc : NthLimit c) : b = c := by
  have e := tendsto_nhds_unique hb hc
  rw [one_div, one_div, inv_inj] at e
  exact add_left_cancel e

theorem nth_of_mean (b : ℝ) (hb : 0 < b) (hm : MeanSlope (1 + b)) :
    NthLimit b := by
  have hpos : 0 < 1 + b := by linarith
  unfold MeanSlope at hm
  have h := pnt.2.div hm hpos.ne'
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1, hm.eventually_const_lt hpos] with n hn hA
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hs0 : hsum n ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hA
    exact lt_irrefl _ hA
  simp only [Pi.div_apply]
  field_simp

theorem common_parameter_of_rate (r : Rate) :
    ∃ b : ℝ, Both b ∧ MeanSlope (1 + b) ∧
      6 / Real.log 400 ≤ 1 + b ∧ 1 + b ≤ 35 / Real.log (17 * 2 ^ 31) ∧
      ∀ c : ℝ, NthLimit c → c = b := by
  obtain ⟨b,hb,hb',hm,-⟩ := average_of_rate r
  obtain ⟨c,-,-,hp,hn⟩ := problem_of_rate_and_primes r pnt
  have hn' := nth_of_mean b hb hm
  obtain rfl := unique_nth_limit hn hn'
  obtain ⟨ha,hz⟩ := alpha_interval _ hm
  exact ⟨_, ⟨hb,hb',hp,hn⟩, hm, ha, hz, fun _ hh => unique_nth_limit hh hn⟩

theorem unique_of_rate (r : Rate) : ∃! b : ℝ, Both b := by
  obtain ⟨b,hb,-,-,-,hu⟩ := common_parameter_of_rate r
  exact ⟨b,hb,fun c hc => hu c hc.2.2.2⟩

end BB

#print axioms BB.common_parameter_of_rate
#print axioms BB.unique_of_rate
