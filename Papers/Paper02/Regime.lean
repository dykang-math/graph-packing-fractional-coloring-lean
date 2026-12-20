module

public import Papers.Paper02.Calendar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
variable {M n d b m : ℝ} {j : ℕ}

/-- Common quantitative consequences of the graph hypotheses in both iterations. -/
structure Regime (M d b n : ℝ) : Prop where
  large : Large M
  low : M^99 ≤ d
  high : d ≤ M^100
  db : d ≤ b
  bn : b ≤ n
  sparse : d*b ≤ M/1024*n
  dense : n ≤ 2*d*b

theorem Large.log_bound (h : Large M) : 100 * Real.log M ≤ M/1024 := by
  have hm := h.pos
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.mpr hm
  have h0 := Real.log_le_sub_one_of_pos hs
  have h1 : Real.log M = 2*Real.log (Real.sqrt M) := by
    simpa [Real.sq_sqrt hm.le] using Real.log_pow (Real.sqrt M) 2
  have h2 : Real.sqrt M ≤ M/204800 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith only [mul_le_mul_of_nonneg_left h.size hm.le,h.size]⟩
  linarith only [h0,h1,h2]

theorem regime_of_scale {D : ℕ} (h : Large (scale D)) (hd : (D:ℝ) ≤ b) (hb : b ≤ n)
    (hu : (D:ℝ)*b ≤ Real.log D*n) (hl : n ≤ 2*D*b) :
    Regime (scale D) D b n := by
  have hm := h.pos
  have hpow := scale_power D
  have hlow : scale D^99 ≤ (D:ℝ) := by
    rw [← hpow,div_pow,le_div_iff₀ (by positivity),show scale D^100 = scale D^99 * scale D
      from pow_succ _ _]
    exact mul_le_mul_of_nonneg_left ((show (2:ℝ)^100 ≤ 2^200 by norm_num).trans h) (by positivity)
  have hhi : (D:ℝ) ≤ scale D^100 :=
    hpow.symm.le.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  refine ⟨h,hlow,hhi,hd,hb,hu.trans ?_,hl⟩
  have htt := Real.log_le_log (show 0 < (D:ℝ) from (by positivity : 0 < scale D^99).trans_le hlow) hhi
  rw [Real.log_pow] at htt
  norm_num at htt
  exact mul_le_mul_of_nonneg_right (htt.trans h.log_bound) ((Nat.cast_nonneg _).trans (hd.trans hb))

namespace Regime

variable (h : Regime M d b n)
include h

theorem dp : 0 < d := by have := h.large.pos; exact (by positivity : 0 < M^99).trans_le h.low

theorem bp : 0 < b := h.dp.trans_le h.db

theorem np : 0 < n := h.bp.trans_le h.bn

theorem md : M ≤ d := (h.large.pow (by decide)).trans h.low

theorem mn : M ≤ n := h.md.trans (h.db.trans h.bn)

theorem product : d*b ≤ M*n := h.sparse.trans
  (mul_le_mul_of_nonneg_right (by linarith only [h.large.pos]) h.np.le)

theorem room {a : ℝ} (ha : d ≤ a) : 1 ≤ a*gamma M := by
  have := h.large.pos
  rw [gamma,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  exact (pow_le_pow_right₀ h.large.one (show 70 ≤ 99 by decide)).trans (h.low.trans ha)

end Regime

/-- Size invariant in the original normalization. -/
def Sized (M n m : ℝ) (j : ℕ) := |m/n - time M j| ≤ j*sigma M

structure Window (M n m : ℝ) (j : ℕ) : Prop where
  large : Large M
  np : 0 < n
  stage : j ≤ last M
  sized : Sized M n m j

namespace Window

variable (h : Window M n m j)
include h

theorem err : (j:ℝ)*sigma M ≤ time M j / 1024 := by
  apply (h.large.relative h.stage).trans
  exact div_le_div_of_nonneg_left (h.large.time_pos j).le (by norm_num)
    (by linarith only [one_le_pow₀ (n := 4) h.large.one])

theorem bounds : time M j*n/2 ≤ m ∧ m ≤ 2*time M j*n := by
  obtain ⟨hl,hu⟩ := abs_le.mp h.sized
  constructor
  · rw [show time M j*n/2 = time M j/2*n by ring,← le_div_iff₀ h.np]
    linarith only [hl,h.err,h.large.time_pos j]
  · rw [← div_le_iff₀ h.np]
    linarith only [hu,h.err,h.large.time_pos j]

theorem mp : 0 < m :=
  (half_pos (mul_pos (h.large.time_pos _) h.np)).trans_le h.bounds.1

theorem nm : n ≤ 4*M^2*m := by
  have := h.large.pos
  have h0 := h.large.time_low h.stage
  rw [div_le_iff₀ (by positivity)] at h0
  linarith only [mul_le_mul_of_nonneg_left h.bounds.1 (sq_nonneg M),
    mul_le_mul_of_nonneg_right h0 h.np.le]

theorem degree : (time M j+j*sigma M)*n ≤ 2*m := by
  have hl := (abs_le.mp h.sized).1
  rw [← le_div_iff₀ h.np]
  rw [mul_div_assoc]
  linarith only [hl,h.err,h.large.time_pos j]

theorem line : 7*m/8 ≤ (15*time M j/16-j*sigma M)*n := by
  have hu := (abs_le.mp h.sized).2
  rw [← div_le_iff₀ h.np]
  rw [show 7*m/8/n = (7/8)*(m/n) by ring]
  linarith only [hu,h.err,h.large.time_pos j]

end Window

end Papers.Paper02
