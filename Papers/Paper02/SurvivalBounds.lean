module

public import Papers.Paper02.Regime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
variable {M n d b m : ℝ} {j : ℕ}

/-- Reciprocal weight budget for the polynomial-gap theorem. -/
def guardWeight (M : ℝ) (j : ℕ) := time M j + (1 - time M j)/M

theorem guardWeight_eq (M : ℝ) (j : ℕ) :
    guardWeight M j = 1/M + (1-1/M)*time M j := by
  unfold guardWeight
  ring

theorem guardWeight_drop (M : ℝ) (j : ℕ) :
    guardWeight M (j+1) = guardWeight M j - theta M*((1-1/M)*time M j) := by
  rw [guardWeight_eq,guardWeight_eq,time_succ]
  ring

theorem Large.reciprocal (h : Large M) : 1/M ≤ 1/2 := by
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h.size])

theorem Large.guard (h : Large M) (j : ℕ) : 1/M ≤ guardWeight M j := by
  rw [guardWeight_eq]
  exact le_add_of_nonneg_right (mul_nonneg (by linarith only [h.reciprocal]) (h.time_pos _).le)

theorem Large.guard_pos (h : Large M) (j : ℕ) : 0 < guardWeight M j :=
  (one_div_pos.mpr h.pos).trans_le (h.guard j)

theorem Large.budget (h : Large M) (j : ℕ) : 1/guardWeight M j ≤ M := by
  apply (one_div_le_one_div_of_le (one_div_pos.mpr h.pos) (h.guard j)).trans_eq
  rw [one_div_one_div]

theorem Window.tiny (h : Window M n m j) :
    j*sigma M ≤ (1/M)/16 * time M j := by
  have hp := h.large.pos
  rw [show (1/M)/16*time M j = time M j/(16*M) by ring]
  exact (h.large.relative h.stage).trans
    (div_le_div_of_nonneg_left (h.large.time_pos j).le (by positivity)
      (by linarith only [h.large.pow (k := 4) (by decide),hp]))

theorem Window.heavy_guard (h : Window M n m j) :
    (1-1/(8*M))*m ≤ (time M j-j*sigma M)*n := by
  rw [← div_le_iff₀ h.np, mul_div_assoc,show 1/(8*M) = (1/M)/8 by ring]
  have hs := abs_le.mp h.sized
  have hut := mul_le_mul_of_nonneg_left (show m/n ≤ time M j + j*sigma M by linarith only [hs.2])
    (show 0 ≤ 1-(1/M)/8 by linarith only [h.large.reciprocal])
  linarith only [hut,h.tiny,mul_nonneg (one_div_pos.mpr h.large.pos).le
    (mul_nonneg (Nat.cast_nonneg j) h.large.sig.le)]

theorem guard_error {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1/2) :
    (1+u/16)^2*(1-2*u) ≤ (1-u)*(1-u/2)*(1-u/16) := by
  linarith only [h₀,sq_nonneg u,mul_le_mul_of_nonneg_right h₁ (sq_nonneg u)]

/-- The density gap absorbs both the size error and the balancing loss. -/
theorem Window.incompatible (h : Window M n m j) (hρ : d*b ≤ (1-2/M)*n) :
    (time M j + j*sigma M)^2*(d*b) ≤
      (1-1/M)*time M j*((1-1/(2*M))*m) := by
  have hu := h.large.reciprocal
  have hp := h.large.time_pos j
  have hn := h.np
  have hs := h.tiny
  have h₁ : time M j + j*sigma M ≤ (1+(1/M)/16)*time M j := by linarith only [hs]
  have h₂ : (1-(1/M)/16)*time M j*n ≤ m := by
    rw [← le_div_iff₀ hn]
    linarith only [hs,(abs_le.mp h.sized).1]
  rw [show 2/M = 2*(1/M) by ring] at hρ
  rw [show 1/(2*M) = (1/M)/2 by ring]
  have a : 0 ≤ 1-2*(1/M) := by linarith only [hu]
  have c := h.large.sig
  calc
    _ ≤ ((1+(1/M)/16)*time M j)^2 * ((1-2*(1/M))*n) :=
      (mul_le_mul_of_nonneg_left hρ (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ _)
          (mul_nonneg a hn.le))
    _ = ((1+(1/M)/16)^2*(1-2*(1/M)))*(time M j^2*n) := by ring
    _ ≤ ((1-1/M)*(1-(1/M)/2)*(1-(1/M)/16))*(time M j^2*n) :=
      mul_le_mul_of_nonneg_right (guard_error (one_div_pos.mpr h.large.pos).le hu) (by positivity)
    _ = (1-1/M)*time M j*((1-(1/M)/2)*((1-(1/M)/16)*time M j*n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by linarith only [hu]))
      (mul_nonneg (by linarith only [hu]) hp.le)

end Papers.Paper02
