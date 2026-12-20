module

public import Papers.Paper02.Scale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
variable {M n d b m : ℝ} {j : ℕ}

/-- A fixed absolute lower bound. No dependence on the larger degree or the order. -/
def Large (M : ℝ) := (2:ℝ)^200 ≤ M

theorem Large.size (h : Large M) : 10^15 ≤ M :=
  le_trans (by norm_num : (10:ℝ)^15 ≤ 2^200) h

theorem Large.pos (h : Large M) : 0 < M := by linarith only [h.size]

theorem Large.one (h : Large M) : 1 ≤ M := by linarith only [h.size]

theorem Large.pow {k : ℕ} (h : Large M) (hk : 0 < k) : M ≤ M^k := by
  simpa using pow_le_pow_right₀ h.one hk

theorem Large.th (h : Large M) : 0 < theta M := by
  have := h.pos
  unfold theta
  positivity

theorem Large.th_le (h : Large M) : theta M ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num)
    ((show 2 ≤ M by linarith only [h.size]).trans (h.pow (by decide)))

theorem Large.step (h : Large M) : 0 < 1-theta M := by linarith only [h.th_le]

theorem Large.sig (h : Large M) : 0 < sigma M := by
  have := h.pos
  unfold sigma
  positivity

theorem Large.gam (h : Large M) : 0 < gamma M := by
  have := h.pos
  unfold gamma
  positivity

theorem time_succ (M : ℝ) (j : ℕ) : time M (j+1) = time M j * (1-theta M) :=
  pow_succ _ _

theorem Large.time_pos (h : Large M) (j : ℕ) : 0 < time M j :=
  pow_pos h.step _

theorem Large.time_anti (h : Large M) : Antitone (time M) := fun _ _ hj =>
  pow_le_pow_of_le_one h.step.le (sub_le_self _ h.th.le) hj

def last (M : ℝ) := sInf {j : ℕ | time M j ≤ 1/M^2}

theorem Large.stop (h : Large M) : time M (last M) ≤ 1/M^2 := by
  have := h.pos
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one h.step.le (sub_lt_self 1 h.th)
  obtain ⟨j,hj⟩ := (hh.eventually (gt_mem_nhds (show (0:ℝ)<1/M^2 by positivity))).exists
  exact Nat.sInf_mem (s := {j : ℕ | time M j ≤ 1/M^2}) ⟨j,le_of_lt hj⟩

theorem before_stop (h : j < last M) : 1/M^2 < time M j :=
  lt_of_not_ge fun hh => h.not_ge (Nat.sInf_le (s := {j : ℕ | time M j ≤ 1/M^2}) hh)

theorem Large.last_pos (h : Large M) : 0 < last M := by
  have := h.pos
  by_contra! hh
  have ht := h.stop
  rw [Nat.eq_zero_of_le_zero hh,time,pow_zero,le_div_iff₀ (by positivity)] at ht
  linarith only [h.pow (k := 2) (by decide),ht,h.size]

/-- Bernoulli's inequality suffices in place of an asymptotically tight stopping time. -/
theorem Large.length (h : Large M) : (last M:ℝ) ≤ M^42 := by
  have hp := h.pos
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h.last_pos.ne'
  have h₁ : 1/M^2 < (1-theta M)^k := before_stop (show k < last M by omega)
  have h₂ : (1+(k:ℝ)*theta M) * (1-theta M)^k ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith only [h.th] :
      -2 ≤ theta M) k) (pow_nonneg h.step.le _)).trans
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith only [h.th]) h.step.le)
      (by nlinarith only [sq_nonneg (theta M)])
  have h₃ := (mul_lt_mul_of_pos_left h₁ (by have := h.th; positivity :
    0 < 1+(k:ℝ)*theta M)).trans_le h₂
  rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),one_mul] at h₃
  have h₄ : ((k:ℝ)+1)*theta M ≤ M^2 := by linarith only [h.th_le,h₃]
  rw [theta,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),← pow_add] at h₄
  simpa [hk] using h₄

theorem Large.time_low (h : Large M) (hj : j ≤ last M) :
    1/(2*M^2) ≤ time M j := by
  have := h.pos
  refine le_trans ?_ (h.time_anti hj)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h.last_pos.ne'
  rw [hk,time_succ,show 1/(2*M^2) = 1/M^2*(1/2) by ring]
  exact mul_le_mul (before_stop (show k < last M by omega)).le
    (by linarith only [h.th_le]) (by norm_num) (h.time_pos _).le

theorem Large.elapsed (h : Large M) (hj : j ≤ last M) : (j:ℝ) ≤ M^42 :=
  (Nat.cast_le.mpr hj).trans h.length

theorem Large.drift (h : Large M) (hj : j ≤ last M) :
    (j:ℝ)*sigma M ≤ 1/M^8 := by
  have := h.pos
  apply (mul_le_mul_of_nonneg_right (h.elapsed hj) h.sig.le).trans_eq
  unfold sigma
  field_simp

theorem Large.fourth_drift (h : Large M) (hj : j ≤ last M) :
    (j:ℝ)*gamma M ≤ 1/M^28 := by
  have := h.pos
  apply (mul_le_mul_of_nonneg_right (h.elapsed hj) h.gam.le).trans_eq
  unfold gamma
  field_simp

theorem Large.relative (h : Large M) (hj : j ≤ last M) :
    (j:ℝ)*sigma M ≤ time M j / (1024*M^4) := by
  have := h.pos
  refine (h.drift hj).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (h.time_low hj) (by positivity))
  field_simp
  linarith only [h.size,h.pow (k := 2) (by decide)]

end Papers.Paper02
