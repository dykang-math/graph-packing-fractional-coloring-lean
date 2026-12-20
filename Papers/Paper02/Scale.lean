module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
def scale (d : ℕ) : ℝ := 2 * (d:ℝ) ^ ((1:ℝ)/100)
def theta (M : ℝ) := 1/M^40
def sigma (M : ℝ) := 1/M^50
def gamma (M : ℝ) := 1/M^70
def time (M : ℝ) (j : ℕ) := (1-theta M)^j

theorem scale_pos {d : ℕ} (h : 0 < d) : 0 < scale d := by
  unfold scale
  positivity

theorem scale_power (d : ℕ) : (scale d / 2)^100 = (d:ℝ) := by
  rw [scale,mul_div_cancel_left₀ _ (two_ne_zero' ℝ),one_div]
  simpa using Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) d) (n := 100) (by decide)

theorem scale_lower {d : ℕ} {a : ℝ} (hd : a^100 ≤ (d:ℝ)) : 2*a ≤ scale d := by
  have hn : 0 ≤ scale d := by unfold scale; positivity
  apply (le_div_iff₀' (by norm_num : (0:ℝ)<2)).mp
  rcases le_total 0 a with ha|ha
  · exact (pow_le_pow_iff_left₀ ha (by positivity : 0 ≤ scale d/2) (by decide : 100 ≠ 0)).mp
      (hd.trans_eq (scale_power d).symm)
  exact ha.trans (by positivity)

theorem scale_eventually (R : ℝ) :
    ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D, R ≤ scale d := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((R/2)^100)
  refine ⟨k+1,by omega,fun d hd => ?_⟩
  have h : (k:ℝ) ≤ d := by exact_mod_cast Nat.le_of_succ_le hd
  simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using scale_lower (hk.le.trans h)

theorem gamma_room {d : ℕ} {b : ℝ} (h : 16 ≤ scale d) (hb : (d:ℝ) ≤ b) :
    1 ≤ b*gamma (scale d) := by
  have hm : 0 < scale d := by linarith
  rw [gamma,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  refine le_trans ?_ hb
  conv_rhs => rw [← scale_power d,div_pow]
  rw [le_div_iff₀ (by positivity),← show (scale d)^70 * (scale d)^30 = (scale d)^100 from (pow_add _ _ _).symm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_trans (by norm_num : (2:ℝ)^100 ≤ 16^30)
    (pow_le_pow_left₀ (by norm_num) h 30)

end Papers.Paper02
