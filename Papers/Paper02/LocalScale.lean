module

public import Papers.Paper02.LocalRound
public import Papers.Paper02.Reductions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
variable {M n d b m : ℝ} {j : ℕ}

variable {r : ℝ} {D : ℕ}

def packingConstant : ℝ := 1/100000

theorem log_scale (hd : 0 < D) :
    Real.log (scale D) = Real.log 2 + (1/100)*Real.log D := by
  have hp : 0 < (D:ℝ) := Nat.cast_pos.mpr hd
  rw [scale,Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hp _).ne',Real.log_rpow hp]

theorem log_two_lower : 1/2 ≤ Real.log 2 := by
  simpa only [one_div,show (1:ℝ)-(2:ℝ)⁻¹ = (2:ℝ)⁻¹ by norm_num] using
    Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)

theorem high_ratio (hn : 0 < n) (hl : n ≤ 2*D*b)
    (hu : (D:ℝ)*b ≤ packingConstant*n*L r D) :
    50000 ≤ L r D := by
  unfold packingConstant at hu
  apply le_of_mul_le_mul_right _ hn
  linarith only [hl,hu]

theorem level_from_log (hr : 2 ≤ r) (hd : 0 < D) (ha : 50000 ≤ L r D) :
    Large (scale D) ∧ L r D/100000 ≤ Real.log D ∧
    L r D/200 ≤ (level r (scale D):ℝ)+1 := by
  have hp : 0 < r := by linarith only [hr]
  have hr₂ := Real.log_le_log (by norm_num) hr
  have hlog := log_two_lower.trans hr₂
  have he : L r D * Real.log r = Real.log D := by
    have hl : 1 < L r D := by linarith only [ha]
    have hi : 1 < Real.log D / Real.log r := (lt_max_iff.mp hl).resolve_left (lt_irrefl 1)
    rw [L,max_eq_right hi.le,div_mul_cancel₀ _ (by linarith only [hlog])]
  have h0 : 0 ≤ L r D := by linarith only [ha]
  have hu := mul_le_mul_of_nonneg_left hlog h0
  have hM := log_scale hd
  refine ⟨?_,by linarith only [hu,he,h0],?_⟩
  · rw [Large,← Real.log_le_log_iff (by positivity) (scale_pos hd),Real.log_pow]
    norm_num
    have hm := mul_le_mul_of_nonneg_right ha
      (show 0 ≤ Real.log 2 by linarith only [log_two_lower])
    linarith only [hM,hm,he,mul_le_mul_of_nonneg_left hr₂ h0,log_two_lower]
  apply le_trans _ (Nat.lt_floor_add_one (Real.log (scale D)/Real.log (2*r))).le
  rw [le_div_iff₀ (Real.log_pos (by linarith only [hr] : 1 < 2*r)),
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne']
  linarith only [hM,he,mul_le_mul_of_nonneg_left hr₂ h0,log_two_lower]

/-- All global restrictions follow with one constant, uniform in r, b and n. -/
theorem local_scale (hr : 2 ≤ r) (hn : 0 < n) (hl : n ≤ 2*D*b)
    (hu : (D:ℝ)*b ≤ packingConstant*n*L r D) :
    Large (scale D) ∧ (D:ℝ)*b ≤ Real.log D*n ∧
      128*((D:ℝ)*b) ≤ (level r (scale D):ℝ)*n := by
  have hd : 0 < D := Nat.pos_of_ne_zero (by
    intro e
    rw [e,Nat.cast_zero,mul_zero,zero_mul] at hl
    exact hn.not_ge hl)
  have ha := high_ratio hn hl hu
  have ⟨hg,hb,hk⟩ := level_from_log hr hd ha
  unfold packingConstant at hu
  exact ⟨hg,by linarith only [hu,mul_le_mul_of_nonneg_right hb hn.le],
    by linarith only [hn,hu,mul_le_mul_of_nonneg_right ha hn.le,mul_le_mul_of_nonneg_right hk hn.le]⟩

end Papers.Paper02
