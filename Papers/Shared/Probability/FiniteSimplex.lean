module

public import Papers.Shared.Probability.LawMixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

variable {I V : Type*} [Fintype I] {t : ℝ}

def Law.blend (p q : Law I) (ht : t ∈ Set.Icc (0:ℝ) 1) : Law I where
  mass i := (1-t)*p.mass i+t*q.mass i
  nonneg i := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (p.nonneg i))
    (mul_nonneg ht.1 (q.nonneg i))
  total := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    p.total,q.total,mul_one,mul_one,sub_add_cancel]

theorem Law.blend_avg (p q : Law I) (ht : t ∈ Set.Icc (0:ℝ) 1) (f : I → ℝ) :
    (p.blend q ht).avg f = (1-t)*p.avg f+t*q.avg f := by
  simp only [avg,blend,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Least squares on a finite simplex, including when the coordinate set is empty. -/
theorem minimum_cost [Nonempty I] (W : Finset V) (b : I → V → ℝ) :
    ∃ p : Law I, ∀ q : Law I, (∑ x ∈ W, (p.avg fun i => b i x)^2) ≤
      ∑ x ∈ W, (q.avg fun i => b i x)^2 := by
  let T : Set (I → ℝ) := {w | ∀ i, w i ∈ Set.Icc (0:ℝ) 1} ∩ {w | ∑ i, w i = 1}
  have hT : IsCompact T := by
    have hj : Continuous (fun w : I → ℝ => ∑ i, w i) :=
      continuous_finsetSum _ (fun i _ => continuous_apply i)
    exact (isCompact_pi_infinite (fun _ => isCompact_Icc)).inter_right
      (isClosed_eq hj continuous_const)
  have ht (p : Law I) : p.mass ∈ T := ⟨fun i => ⟨p.nonneg i,p.mass_le i⟩,p.total⟩
  let f := fun w : I → ℝ => ∑ x ∈ W, (∑ i, b i x * w i)^2
  have hf : Continuous f :=
    continuous_finsetSum _ (fun x _ =>
      (continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))).pow 2)
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨w,hw,h⟩ := hT.exists_isMinOn ⟨_,ht (Law.point i)⟩ hf.continuousOn
  exact ⟨⟨w,fun i => (hw.1 i).1,hw.2⟩,fun q => h (ht q)⟩

/-- With positive current loss, any point in the opposite half-space gives
a strictly better point by moving a short distance along the segment. -/
theorem descent {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, (1-t)^2*a + t^2*b < a := by
  have hp : 0 < a+b := by positivity
  let t := a/(a+b)
  have ht : 0 < t := div_pos ha hp
  have he : t*(a+b) = a := div_mul_cancel₀ _ hp.ne'
  refine ⟨t,⟨ht.le,(div_le_one hp).mpr (le_add_of_nonneg_right hb)⟩,?_⟩
  linarith only [congrArg (t * ·) he,mul_pos ht ha]

theorem square_mix (W : Finset V) (a b : V → ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hc : (∑ x ∈ W, a x*b x) ≤ 0) :
    (∑ x ∈ W, ((1-t)*a x+t*b x)^2) ≤
      (1-t)^2 * (∑ x ∈ W, (a x)^2) + t^2 * (∑ x ∈ W, (b x)^2) := by
  have hj : 0 ≤ 2*(1-t)*t := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2)) ht.1
  apply le_trans _ (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hj hc))
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun i _ => by ring))

end Papers.Shared.Draws
