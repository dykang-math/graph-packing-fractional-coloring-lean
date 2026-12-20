module

public import Papers.Shared.Probability.ConditionalMarginals
public import Papers.Shared.Probability.MomentTail

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical

open MeasureTheory

theorem flag_nonneg (Q : Prop) : 0 ≤ flag Q := by
  unfold flag
  split <;> simp

theorem flag_le_one (Q : Prop) : flag Q ≤ 1 := by
  unfold flag
  split <;> simp

variable {P V : Type*} {a : P → ℝ} {Z : Finset V}

def linearTerm (a : P → ℝ) (Z : Finset V) (p : P) (σ : P ≃ V) : ℝ :=
  a p * flag (σ p ∈ Z)

def linearStat [Fintype P] (a : P → ℝ) (Z : Finset V) := total (linearTerm a Z)

theorem linear_local (ha : ∀ p, 0 ≤ a p) (Z : Finset V) :
    LocalTerms 1 (fun p => {p}) (linearTerm a Z) := by
  intro p
  exact ⟨fun _ => mul_nonneg (ha p) (flag_nonneg _), by simp,
    dependsOn_one p (fun v => a p * flag (v ∈ Z))⟩

theorem linear_local_two (ha : ∀ p, 0 ≤ a p) (Z : Finset V) :
    LocalTerms 2 (fun p => {p}) (linearTerm a Z) :=
  fun p => ⟨(linear_local ha Z p).1, by simp, (linear_local ha Z p).2.2⟩

variable [Fintype P] [Fintype V]

theorem linear_mean (S : Finset P) (τ : P ≃ V) (a : P → ℝ) (Z : Finset V) :
    mean (prescription S τ) (linearStat a Z) =
      (∑ p ∈ S, linearTerm a Z p τ) +
      (∑ p ∈ Sᶜ, a p) * ((Z \ S.image τ).card : ℝ) / freeSize S := by
  unfold linearStat total
  rw [mean_sum _ _ (linearTerm a Z),
    ← S.sum_add_sum_compl, mul_div_assoc, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    apply mean_const_on (prescription_nonempty _ _)
    intro σ hσ
    rw [linearTerm, linearTerm, mem_prescription.mp hσ p hp]
  · apply Finset.sum_congr rfl
    intro p hp
    unfold linearTerm
    rw [mean_mul, mean_flag (prescription_nonempty _ _), given_set τ (Finset.mem_compl.mp hp)]

theorem linear_mean_le (S : Finset P) (τ : P ≃ V) (ha : ∀ p, 0 ≤ a p) (Z : Finset V) :
    mean (prescription S τ) (linearStat a Z) ≤
      (∑ p ∈ S, a p) + (∑ p ∈ Sᶜ, a p) * Z.card / freeSize S := by
  rw [linear_mean]
  refine add_le_add (Finset.sum_le_sum fun p _ => mul_le_of_le_one_right (ha p) (flag_le_one _)) ?_
  rw [freeSize_cast]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
    (Finset.sum_nonneg fun p _ => ha p)) (by positivity)

theorem linear_mean_univ (τ : P ≃ V) (a : P → ℝ) (Z : Finset V) :
    mean Finset.univ (linearStat a Z) = (∑ p, a p) * Z.card / Fintype.card P := by
  simpa [prescription_empty, freeSize] using linear_mean ∅ τ a Z

end Papers.Shared.PermutationStats
