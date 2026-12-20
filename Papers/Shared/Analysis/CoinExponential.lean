module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Shared.Coins

open scoped Classical

variable {p v x y z a u : ℝ}

theorem exp_quadratic (h : |u| ≤ 1) : Real.exp u ≤ 1 + u + u^2 := by
  have he := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h)
  linarith only [he]

/-- Centered Bernoulli exponential moment, retaining the factor p
when the successful value is rare. -/
theorem coin_mgf (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : |u| ≤ 1) :
    p * Real.exp ((1-p)*u) + (1-p)*Real.exp (-p*u) ≤ Real.exp (p*u^2) := by
  have hr := sub_nonneg.mpr hp'
  have h₁ : |(1-p)*u| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hp])).trans hu
  have h₂ : |-p*u| ≤ 1 := by
    rw [abs_mul,abs_neg,abs_of_nonneg hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp').trans hu
  apply (add_le_add (mul_le_mul_of_nonneg_left (exp_quadratic h₁) hp)
    (mul_le_mul_of_nonneg_left (exp_quadratic h₂) hr)).trans
  apply le_trans _ (Real.add_one_le_exp (p*u^2))
  linarith only [sq_nonneg (p*u)]

theorem coin_step (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : a = p*x + (1-p)*y)
    (hd : |x-y| ≤ v) (hz : |z| * v ≤ 1) (r : ℝ) :
    p * Real.exp (z*(x-r)) + (1-p)*Real.exp (z*(y-r)) ≤
      Real.exp (z^2*p*v^2) * Real.exp (z*(a-r)) := by
  have hu : |z*(x-y)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hd (abs_nonneg z)).trans hz
  have he := coin_mgf hp hp' hu
  have he' : p * (z*(x-y))^2 ≤ z^2*p*v^2 := by
    rw [mul_pow,← mul_assoc,mul_comm p]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg z) hp)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (he.trans (Real.exp_le_exp.mpr he')) (Real.exp_pos (z*(a-r))).le)
  rw [add_mul,mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  have hx : (1-p)*(z*(x-y)) + z*(a-r) = z*(x-r) := by rw [ha]; ring
  have hy : -p*(z*(x-y)) + z*(a-r) = z*(y-r) := by rw [ha]; ring
  rw [hx,hy]

end Papers.Shared.Coins
