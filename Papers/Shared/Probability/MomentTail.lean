module

public import Papers.Shared.Probability.ConditionalMoments
public import Papers.Shared.Analysis.MomentExponent

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical

section

variable {Ω : Type*} {X : Ω → ℝ} {t : ℝ}

/-- Finite Markov inequality before normalization. -/
theorem markov_sum (C : Finset Ω) (B : Set Ω) (k : ℕ)
    (hx : ∀ σ, 0 ≤ X σ) (ht : 0 < t) (hb : ∀ σ ∈ B, t ≤ X σ) :
    t ^ k * ((C.filter fun σ => σ ∈ B).card : ℝ) ≤ ∑ σ ∈ C, X σ ^ k := by
  let A := C.filter fun σ => σ ∈ B
  calc
    _ = ∑ _σ ∈ A, t ^ k := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ σ ∈ A, X σ ^ k := Finset.sum_le_sum fun σ hσ =>
      pow_le_pow_left₀ ht.le (hb σ (Finset.mem_filter.mp hσ).2) k
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun σ _ _ => pow_nonneg (hx σ) k)

theorem conditional_markov [Fintype Ω] {C : Finset Ω} (hc : C.Nonempty)
    (hx : ∀ σ, 0 ≤ X σ) (ht : 0 < t) (k : ℕ) :
    (given C).real {σ | X σ > t} ≤ mean C (fun σ => X σ ^ k) / t ^ k := by
  rw [given_real hc, mean_eq_sum_div hc, le_div_iff₀ (pow_pos ht k), div_mul_eq_mul_div,
    mul_comm _ (t ^ k)]
  exact div_le_div_of_nonneg_right
    (markov_sum C {σ | X σ > t} k hx ht (fun _ h => le_of_lt h)) (by positivity)

end

variable {P V I : Type*} {h m k : ℕ} {ν : ℝ}
variable {D : I → Finset P} {f : I → (P ≃ V) → ℝ}

variable [Fintype P] [Fintype V] [Fintype I] {η : ℝ}

/-- The size of the ambient permutation does not enter the moment budget. -/
theorem permutation_moment_tail (hf : LocalTerms 2 D f)
    (hη : 0 < η) (hu : η ≤ 1 / 2)
    (hb : MeanBound (3 * momentOrder η) (total f) ν)
    (S : Finset P) (τ : P ≃ V) (hs : S.card ≤ momentOrder η) :
    (given (prescription S τ)).real {σ | total f σ > ν + η * (1 + ν)} ≤
      Real.exp (-1 / (2 * η)) := by
  have hν := hb.nonneg (total_nonneg hf) τ
  have ht := threshold_pos hη hν
  apply (conditional_markov (prescription_nonempty S τ) (total_nonneg hf) ht
    (momentOrder η)).trans
  apply (div_le_div_of_nonneg_right (two_position_moment_bound hf hb S τ hs)
    (pow_nonneg ht.le _)).trans
  rw [← div_pow]
  exact threshold_pow_le_exp hη (hu.trans (by norm_num)) hν

end Papers.Shared.PermutationStats
