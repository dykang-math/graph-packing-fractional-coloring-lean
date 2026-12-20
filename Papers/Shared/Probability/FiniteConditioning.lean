module

public import Papers.Shared.Probability.UniformBijections
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical

open MeasureTheory Listed

variable {Ω : Type*}

/-- The discrete uniform law conditioned on membership in a finite set. -/
def given (C : Finset Ω) : @Measure Ω ⊤ :=
  @ProbabilityTheory.cond Ω ⊤ (law Ω) C

variable [Fintype Ω] {C : Finset Ω}

theorem law_pos (hc : C.Nonempty) : 0 < (law Ω).real C := by
  have : Nonempty Ω := hc.to_set.nonempty
  rw [law_finset]
  exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hc)) (Nat.cast_pos.mpr Fintype.card_pos)

theorem given_probability (hc : C.Nonempty) : @IsProbabilityMeasure Ω ⊤ (given C) := by
  let : MeasurableSpace Ω := ⊤
  have : Nonempty Ω := hc.to_set.nonempty
  apply ProbabilityTheory.cond_isProbabilityMeasure
  intro he
  have hp := law_pos hc
  rw [Measure.real, he, ENNReal.toReal_zero] at hp
  exact lt_irrefl _ hp

theorem given_real (hc : C.Nonempty) (B : Set Ω) :
    (given C).real B = ((C.filter fun x => x ∈ B).card : ℝ) / C.card := by
  let : MeasurableSpace Ω := ⊤
  have : Nonempty Ω := hc.to_set.nonempty
  have he : B ∩ (C : Set Ω) = (C.filter fun x => x ∈ B : Finset Ω) := by
    ext x
    simp [and_comm]
  rw [given, cond_real_eq_ratio (by trivial : MeasurableSet (C : Set Ω)), he,
    law_finset, law_finset, div_div_div_cancel_right₀
      (show (Fintype.card Ω : ℝ) ≠ 0 from (Nat.cast_pos.mpr Fintype.card_pos).ne')]

theorem given_singleton (hc : C.Nonempty) (x : Ω) :
    (given C).real {x} = if x ∈ C then 1 / (C.card : ℝ) else 0 := by
  rw [given_real hc]
  have hf : (C.filter fun y => y ∈ ({x} : Set Ω)) = if x ∈ C then {x} else ∅ := by
    ext y
    by_cases hx : x ∈ C
    · simp [hx, and_iff_right_of_imp (show y = x → y ∈ C from fun he => he.symm ▸ hx)]
    · simp [hx]
      rintro hy rfl
      exact hx hy
  convert congrArg (fun t : Finset Ω => (t.card : ℝ) / C.card) hf using 1
  · congr 3
  · split <;> simp

/-- Conditional expectation as a sum against the point masses of the conditional law. -/
def mean (C : Finset Ω) (X : Ω → ℝ) : ℝ :=
  ∑ σ, X σ * (given C).real {σ}

theorem mean_eq_sum_div (hc : C.Nonempty) (X : Ω → ℝ) :
    mean C X = (∑ σ ∈ C, X σ) / C.card := by
  unfold mean
  rw [div_eq_mul_inv, Finset.sum_mul]
  calc
    _ = ∑ σ, if σ ∈ C then X σ * (C.card : ℝ)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [given_singleton hc]
      split <;> simp
    _ = _ := by rw [← Finset.sum_filter]; simp

theorem mean_eq_expect (hc : C.Nonempty) (X : Ω → ℝ) :
    mean C X = C.expect X := by
  rw [mean_eq_sum_div hc, Finset.expect_eq_sum_div_card]

theorem mean_le_iff_sum_le (hc : C.Nonempty) {X : Ω → ℝ} {ν : ℝ} :
    mean C X ≤ ν ↔ (∑ σ ∈ C, X σ) ≤ ν * C.card := by
  rw [mean_eq_sum_div hc, div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hc))]

theorem mean_nonneg (hc : C.Nonempty) {X : Ω → ℝ} (hx : ∀ σ, 0 ≤ X σ) :
    0 ≤ mean C X := by
  rw [mean_eq_sum_div hc]
  exact div_nonneg (Finset.sum_nonneg fun σ _ => hx σ) (by positivity)

end Papers.Shared.PermutationStats
