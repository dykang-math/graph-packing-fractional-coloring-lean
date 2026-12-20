module

public import Papers.Shared.Probability.CoinMGF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Shared.Coins

open scoped Classical

open MeasureTheory PermutationStats

variable {I : Type*} [Fintype I] {p : Bias I}
  {f : (I → Bool) → ℝ} {ν : I → ℝ} {z : ℝ}

theorem exp_envelope {x r z : ℝ} (hz : 0 ≤ z) :
    flag (r < |x|) * Real.exp (z*r) ≤ Real.exp (z*x) + Real.exp (-z*x) := by
  by_cases h : r < |x|
  · rw [flag,ite_eq_left h,one_mul]
    have hb := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le hz)
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx] at hb
      exact hb.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    rw [abs_of_nonpos hx,mul_neg,← neg_mul] at hb
    exact hb.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  rw [flag,ite_eq_right h,zero_mul]
  exact add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

variable [LinearOrder I]

/-- Two-sided exponential Markov bound for independent biased bits.
The order may be chosen separately for each experiment. -/
theorem Differences.tail (h : Differences p f ν) (hz : 0 ≤ z)
    (hv : ∀ i, z * ν i ≤ 1) (r : ℝ) :
    p.law.real {x | r < |f x - p.avg f|} ≤
      2 * Real.exp (z^2 * (∑ i, p.prob i * ν i^2) - z*r) := by
  have h₁ := h.mgf (z := z) (by rw [abs_of_nonneg hz]; exact hv)
  have h₂ := h.mgf (z := -z) (by rw [abs_neg,abs_of_nonneg hz]; exact hv)
  rw [neg_sq] at h₂
  have hh := p.avg_mono (fun x => exp_envelope (x := f x - p.avg f) (r := r) hz)
  rw [p.avg_mul_right,p.avg_flag,p.avg_add] at hh
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _),two_mul]
  exact hh.trans (add_le_add h₁ h₂)

end Papers.Shared.Coins
