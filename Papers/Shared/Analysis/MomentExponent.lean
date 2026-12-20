module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical

variable {η ν : ℝ}

def momentOrder (η : ℝ) : ℕ := ⌈(η ^ 2)⁻¹⌉₊

theorem momentOrder_zpow (η : ℝ) : momentOrder η = ⌈η ^ (-2 : ℤ)⌉₊ := by
  simp [momentOrder, zpow_neg]

theorem momentOrder_pos (hη : 0 < η) : 0 < momentOrder η :=
  Nat.ceil_pos.mpr (by positivity)

theorem inv_sq_le_momentOrder (η : ℝ) : (η ^ 2)⁻¹ ≤ (momentOrder η : ℝ) :=
  Nat.le_ceil _

theorem threshold_pos (hη : 0 < η) (hν : 0 ≤ ν) :
    0 < ν + η * (1 + ν) := by positivity

theorem threshold_lower (hη : 0 < η) (ν : ℝ) : (1 + η) * ν ≤ ν + η * (1 + ν) := by
  linarith

theorem threshold_ratio_le (hη : 0 < η) (hν : 0 ≤ ν) :
    ν / (ν + η * (1 + ν)) ≤ 1 / (1 + η) := by
  rw [div_le_div_iff₀ (threshold_pos hη hν) (by positivity), one_mul, mul_comm]
  exact threshold_lower hη ν

theorem reciprocal_le_linear (hη : 0 < η) (hu : η ≤ 1) :
    1 / (1 + η) ≤ 1 - η / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hu)]

theorem reciprocal_le_exp (hη : 0 < η) (hu : η ≤ 1) :
    1 / (1 + η) ≤ Real.exp (-η / 2) := by
  apply (reciprocal_le_linear hη hu).trans
  convert Real.add_one_le_exp (-η / 2) using 1
  ring

theorem moment_exponent_le (hη : 0 < η) :
    (momentOrder η : ℝ) * (-η / 2) ≤ -1 / (2 * η) := by
  calc
    _ ≤ (η ^ 2)⁻¹ * (-η / 2) :=
      mul_le_mul_of_nonpos_right (inv_sq_le_momentOrder η) (by linarith)
    _ = _ := by field_simp

theorem reciprocal_pow_le_exp (hη : 0 < η) (hu : η ≤ 1) :
    (1 / (1 + η)) ^ momentOrder η ≤ Real.exp (-1 / (2 * η)) := by
  calc
    _ ≤ Real.exp (-η / 2) ^ momentOrder η :=
      pow_le_pow_left₀ (by positivity) (reciprocal_le_exp hη hu) _
    _ = _ := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (moment_exponent_le hη)

theorem threshold_pow_le_exp (hη : 0 < η) (hu : η ≤ 1) (hν : 0 ≤ ν) :
    (ν / (ν + η * (1 + ν))) ^ momentOrder η ≤ Real.exp (-1 / (2 * η)) :=
  (pow_le_pow_left₀ (by positivity) (threshold_ratio_le hη hν) _).trans
    (reciprocal_pow_le_exp hη hu)

end Papers.Shared.PermutationStats
