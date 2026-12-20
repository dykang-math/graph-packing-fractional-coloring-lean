module

public import Papers.Shared.Probability.LocalStatistics
public import Papers.Shared.Probability.FiniteConditioning
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical

variable {P V I : Type*} {h m k : ℕ} {ν : ℝ}
variable {D : I → Finset P} {f : I → (P ≃ V) → ℝ}

variable [Fintype P] [Fintype V] {X : (P ≃ V) → ℝ}

/-- Only first moments are part of the hypothesis. -/
def MeanBound (m : ℕ) (X : (P ≃ V) → ℝ) (ν : ℝ) : Prop :=
  ∀ (S : Finset P) (τ : P ≃ V), S.card ≤ m → mean (prescription S τ) X ≤ ν

theorem MeanBound.sum_le (hb : MeanBound m X ν) (S : Finset P) (τ : P ≃ V)
    (hs : S.card ≤ m) :
    ∑ σ ∈ prescription S τ, X σ ≤ ν * (prescription S τ).card :=
  (mean_le_iff_sum_le (prescription_nonempty S τ)).mp (hb S τ hs)

theorem MeanBound.nonneg (hb : MeanBound m X ν) (hx : ∀ σ, 0 ≤ X σ) (τ : P ≃ V) :
    0 ≤ ν :=
  (mean_nonneg (prescription_nonempty ∅ τ) hx).trans (hb ∅ τ (by simp))

theorem MeanBound.of_le (hx : ∀ σ, X σ ≤ ν) (m : ℕ) : MeanBound m X ν := by
  intro S τ _
  apply (mean_le_iff_sum_le (prescription_nonempty _ _)).mpr
  calc
    _ ≤ ∑ _σ ∈ prescription S τ, ν := Finset.sum_le_sum fun σ _ => hx σ
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Freeze a single local factor on each fiber and apply the previous moment there. -/
theorem weighted_moment_sum_le {g : (P ≃ V) → ℝ} {T S : Finset P} (τ : P ≃ V)
    (hg : ∀ σ, 0 ≤ g σ) (ht : DependsOn g T)
    (ih : ∀ ρ : P ≃ V, ∑ σ ∈ prescription (S ∪ T) ρ, X σ ^ k ≤
      ν ^ k * (prescription (S ∪ T) ρ).card) :
    ∑ σ ∈ prescription S τ, g σ * X σ ^ k ≤ ν ^ k * ∑ σ ∈ prescription S τ, g σ := by
  rw [Finset.mul_sum]
  apply sum_le_by_fibers S T τ
  intro ρ _
  let B := prescription (S ∪ T) ρ
  have he (σ : P ≃ V) (hσ : σ ∈ B) : g σ = g ρ :=
    ht.constant_on Finset.subset_union_right hσ
  calc
    _ = ∑ σ ∈ B, g ρ * X σ ^ k :=
      Finset.sum_congr rfl fun σ hσ => by rw [he σ hσ]
    _ = g ρ * ∑ σ ∈ B, X σ ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ g ρ * (ν ^ k * B.card) := mul_le_mul_of_nonneg_left (ih ρ) (hg ρ)
    _ = ∑ _σ ∈ B, ν ^ k * g ρ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ = _ := Finset.sum_congr rfl fun σ hσ => by rw [he σ hσ]

variable [Fintype I]

omit [Fintype P] [Fintype V] in
theorem sum_pow_succ (C : Finset (P ≃ V)) (f : I → (P ≃ V) → ℝ) (k : ℕ) :
    ∑ σ ∈ C, total f σ ^ (k + 1) = ∑ i, ∑ σ ∈ C, f i σ * total f σ ^ k := by
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [pow_succ', ← Finset.sum_mul]
  rfl

/-- The budget is shared between already exposed positions and remaining factors. -/
theorem conditional_moment_sum_bound (hf : LocalTerms h D f)
    (hb : MeanBound m (total f) ν) (k : ℕ) (S : Finset P) (τ : P ≃ V)
    (hs : S.card + h * k ≤ m) :
    ∑ σ ∈ prescription S τ, total f σ ^ k ≤ ν ^ k * (prescription S τ).card := by
  induction k generalizing S τ with
  | zero => simp
  | succ k ih =>
    have hν := hb.nonneg (total_nonneg hf) τ
    let C := prescription S τ
    calc
      _ = ∑ i, ∑ σ ∈ C, f i σ * total f σ ^ k := sum_pow_succ C f k
      _ ≤ ∑ i, ν ^ k * ∑ σ ∈ C, f i σ := by
        apply Finset.sum_le_sum
        intro i _
        exact weighted_moment_sum_le τ (hf i).1 (hf i).2.2
          (fun ρ => ih (S ∪ D i) ρ (card_union_budget (hf i).2.1 hs))
      _ = ν ^ k * ∑ σ ∈ C, total f σ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        rfl
      _ ≤ ν ^ k * (ν * C.card) :=
        mul_le_mul_of_nonneg_left (hb.sum_le S τ (by omega)) (pow_nonneg hν k)
      _ = _ := by rw [pow_succ, mul_assoc]

theorem conditional_moment_bound (hf : LocalTerms h D f) (hb : MeanBound m (total f) ν)
    (k : ℕ) (S : Finset P) (τ : P ≃ V) (hs : S.card + h * k ≤ m) :
    mean (prescription S τ) (fun σ => total f σ ^ k) ≤ ν ^ k :=
  (mean_le_iff_sum_le (prescription_nonempty S τ)).mpr
    (conditional_moment_sum_bound hf hb k S τ hs)

theorem two_position_moment_bound {ℓ : ℕ} (hf : LocalTerms 2 D f)
    (hb : MeanBound (3 * ℓ) (total f) ν) (S : Finset P) (τ : P ≃ V) (hs : S.card ≤ ℓ) :
    mean (prescription S τ) (fun σ => total f σ ^ ℓ) ≤ ν ^ ℓ :=
  conditional_moment_bound hf hb ℓ S τ (by omega)

end Papers.Shared.PermutationStats
