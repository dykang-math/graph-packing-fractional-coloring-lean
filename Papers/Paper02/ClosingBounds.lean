module

public import Papers.Paper02.Regime
public import Papers.Paper02.ScoreTransfer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
variable {M n d b m : ℝ} {j : ℕ}

namespace Regime
variable (h : Regime M d b n) (hw : Window M n m j)
include h hw

theorem many_rows : 32*M^2*(d+1) ≤ m := by
  have hm := h.large.pos
  have hd : 1 ≤ d := h.large.one.trans h.md
  have hl : 256*M^5 ≤ b := by
    apply le_trans _ (h.low.trans h.db)
    rw [show (99:ℕ) = 94+5 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right
      ((show 256 ≤ M by linarith only [h.large.size]).trans (h.large.pow (by decide))) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 4*M^3 by positivity)
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ M^5 by positivity),
    mul_le_mul_of_nonneg_left hl h.dp.le,h.product,mul_le_mul_of_nonneg_left hw.nm hm.le]

theorem m_one : 1 ≤ m := by
  apply le_trans _ (h.many_rows hw)
  have hd := h.dp
  linarith only [one_le_pow₀ (n := 2) h.large.one,
    mul_nonneg (sq_nonneg M) hd.le]

omit hw in
theorem final_loss (hw : Window M n m (last M)) :
    M*(d+1+(2*m*d/n)*(2*m*b/n)) ≤ m/16 := by
  have hm := h.large.pos
  have hp := hw.mp
  have hn := h.np
  have hl : M*(d+1) ≤ m/32 := by
    have hM := h.large.pow (k := 2) (by decide)
    linarith only [h.many_rows hw,mul_le_mul_of_nonneg_right hM
      (show 0 ≤ d+1 by have := h.dp; positivity)]
  have hq : M*((2*m*d/n)*(2*m*b/n)) ≤ m/32 := by
    have h₁ : m*M^2 ≤ 2*n := by
      have hh := h.large.stop
      rw [le_div_iff₀ (by positivity)] at hh
      linarith only [mul_le_mul_of_nonneg_right hw.bounds.2 (sq_nonneg M),
        mul_le_mul_of_nonneg_right hh hn.le]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h.sparse (show 0 ≤ M*m by positivity),
      mul_le_mul_of_nonneg_right h₁ hn.le,sq_pos_of_pos hn]
  linarith only [hl,hq]

end Regime

theorem Large.tolerance_le (h : Large M) : tolerance M ≤ sigma M/2 := by
  have hm := h.pos
  rw [tolerance,← mul_div_assoc,div_le_iff₀ hm]
  linarith only [mul_le_mul_of_nonneg_right (show 8 ≤ M by linarith only [h.size]) h.sig.le]

end Papers.Paper02
