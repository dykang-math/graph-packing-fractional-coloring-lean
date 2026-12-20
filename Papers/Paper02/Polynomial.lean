module

public import Papers.Paper02.SurvivalRound
public import Papers.Paper02.Reductions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared.Draws Papers.Shared.PermutationStats Trials
variable {V W I : Type} {H : SimpleGraph V} {G : SimpleGraph W}
  {X Y : Finset V} {U : Finset W} {x y : V} {u v : W} {i k : I}
  {M n m d b : ℝ} {j : ℕ}

open Papers.Shared
variable {B : Arena V W} {s s' : Stage V W} {Φ : ℝ → ℝ} {Q : V → W → ℝ} {e : V ≃ W}


theorem inverse_scale (D : ℕ) :
    Real.rpow (D:ℝ) (-(1:ℝ)/100) = 2 / scale D := by
  change (D:ℝ) ^ (-(1:ℝ)/100) = _
  rw [neg_div,Real.rpow_neg (Nat.cast_nonneg _),scale]
  simp only [div_mul_eq_div_div,div_self (two_ne_zero' ℝ),one_div]

variable [Fintype V] [Fintype W]

theorem ordered_polynomial (H : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableRel G.Adj]
    (he : Fintype.card V = Fintype.card W) (ho : H.maxDegree ≤ G.maxDegree)
    (hm : Large (scale H.maxDegree)) (hl : 1 ≤ Real.log H.maxDegree)
    (h : (H.maxDegree:ℝ)*G.maxDegree ≤
      (1-Real.rpow (H.maxDegree:ℝ) (-(1:ℝ)/100))*Fintype.card V) :
    Packs H G := by
  by_cases hd : 2 * H.maxDegree * G.maxDegree < Fintype.card V
  · exact sauer_spencer H G he hd
  have hn : (Fintype.card V:ℝ) ≤ 2*H.maxDegree*G.maxDegree := by
    exact_mod_cast le_of_not_gt hd
  rw [inverse_scale] at h
  have hp := hm.pos
  have hu := h.trans (mul_le_mul_of_nonneg_right
    ((sub_le_self _ (by positivity)).trans hl) (Nat.cast_nonneg _))
  exact polynomial_process (Arena.ofGraphs_valid H G he ho hm hn hu) h

/-- Theorem 1.4. Both the size and log thresholds are fixed before the order. -/
theorem theorem14 : Theorem14 := by
  obtain ⟨D,hD,hM⟩ := scale_eventually (2^200)
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp 1)
  refine ⟨max D k,hD.trans_le (le_max_left ..),?_⟩
  intro n V W _ _ hv hw H G _ _ hd h
  have hm : Large (scale (min H.maxDegree G.maxDegree)) :=
    hM _ ((le_max_left ..).trans hd)
  have hx := hk.trans_le (Nat.cast_le.mpr ((le_max_right ..).trans hd))
  have hl := Real.log_le_log (Real.exp_pos 1) hx.le
  rw [Real.log_exp] at hl
  rcases le_total H.maxDegree G.maxDegree with ho|ho
  · rw [min_eq_left ho] at hm hl h
    rw [← hv] at h
    exact ordered_polynomial H G (hv.trans hw.symm) ho hm hl h
  rw [min_eq_right ho] at hm hl h
  rw [← hw,mul_comm] at h
  exact (ordered_polynomial G H (hw.trans hv.symm) ho hm hl h).symm

/-- The quantitative consequence after Theorem 1.4, with the same exponent 100. -/
theorem polynomial_threshold :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W], Fintype.card V = n → Fintype.card W = n →
        ∀ (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj],
          C*(1/ε)^100 ≤ (min H.maxDegree G.maxDegree : ℕ) →
          (H.maxDegree:ℝ)*G.maxDegree ≤ (1-ε)*n → Packs H G := by
  obtain ⟨D,hD,th⟩ := theorem14
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  refine ⟨D,hd,?_⟩
  intro ε hp he n V W _ _ hv hw H G _ _ hgap h
  have hlow := one_le_pow₀ (n := 100) ((one_le_div hp).mpr he)
  have h₁ := (le_mul_of_one_le_right (Nat.cast_nonneg D) hlow).trans hgap
  have h₂ := scale_lower ((le_mul_of_one_le_left (by positivity) hd).trans hgap)
  refine th n V W hv hw H G (Nat.cast_le.mp h₁) (h.trans ?_)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sub_le_sub_left
  rw [inverse_scale,div_le_iff₀ (by exact (by positivity : 0 < 2*(1/ε)).trans_le h₂)]
  have e := (div_le_iff₀ hp).mp (show 2/ε ≤ _ from (by simpa only [mul_one_div] using h₂))
  rwa [mul_comm]

end Papers.Paper02
