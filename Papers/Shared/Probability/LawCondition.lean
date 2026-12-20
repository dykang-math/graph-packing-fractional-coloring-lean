module

public import Papers.Shared.Probability.FiniteLaw

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical
open Papers.Shared.PermutationStats

variable {Ω V I : Type*} [Fintype Ω] {p : Law Ω} {E F : Ω → Prop} {f g : Ω → ℝ}

theorem Law.meet_le (p : Law Ω) (E F : Ω → Prop) :
    p.prob (fun ω => E ω ∧ F ω) ≤ p.prob F :=
  p.prob_mono (fun _ _ hh => hh.2)

theorem Law.joint_iff {a : ℝ} :
    p.prob (fun ω => E ω ∧ F ω) ≤ a*p.prob F ↔
      (0 < p.prob F → p.cond E F ≤ a) := by
  rcases (p.prob_nonneg F).eq_or_lt with he|he
  · have ht := p.meet_le E F
    rw [← he,mul_zero]
    simpa [← he] using ht
  rw [imp_iff_right he,cond,div_le_iff₀ he]

def Law.after (p : Law Ω) (F : Ω → Prop) (hf : 0 < p.prob F) : Law Ω where
  mass ω := flag (F ω)*p.mass ω / p.prob F
  nonneg ω := div_nonneg (mul_nonneg (flag_nonneg _) (p.nonneg ω)) hf.le
  total := by
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ hf.ne'

theorem Law.after_prob (p : Law Ω) (F : Ω → Prop) (hf : 0 < p.prob F) (E : Ω → Prop) :
    (p.after F hf).prob E = p.cond E F := by
  have hh (ω) : flag (E ω ∧ F ω) = flag (E ω)*flag (F ω) := by
    by_cases he : E ω <;> simp [flag,he]
  simp only [cond,prob,avg,after,hh,div_eq_mul_inv,mul_assoc,Finset.sum_mul]

open MeasureTheory
variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

def fromMeasure : Law Ω where
  mass ω := μ.real {ω}
  nonneg _ := measureReal_nonneg
  total := by rw [sum_measureReal_singleton,Finset.coe_univ,probReal_univ]

theorem fromMeasure_prob (E : Ω → Prop) : (fromMeasure μ).prob E = μ.real {ω | E ω} := by
  rw [Law.prob_sum,show {ω | E ω} = (↑(Finset.univ.filter E) : Set Ω) by ext; simp,
    ← sum_measureReal_singleton]
  rfl

theorem fromMeasure_cond (E F : Ω → Prop) :
    (fromMeasure μ).cond E F = μ.real ({ω | E ω} ∩ {ω | F ω}) / μ.real {ω | F ω} := by
  rw [Law.cond,fromMeasure_prob,fromMeasure_prob]
  rfl

end Papers.Shared.Draws
