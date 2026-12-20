module

public import Papers.Shared.Probability.PermutationPrescription

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical

variable {P V I : Type*} {h m k : ℕ} {ν : ℝ}
variable {D : I → Finset P} {f : I → (P ≃ V) → ℝ}

/-- The support is fixed before the bijection is sampled. -/
def DependsOn (g : (P ≃ V) → ℝ) (T : Finset P) : Prop :=
  ∀ σ τ : P ≃ V, (∀ x ∈ T, σ x = τ x) → g σ = g τ

def LocalTerms (h : ℕ) (D : I → Finset P) (f : I → (P ≃ V) → ℝ) : Prop :=
  ∀ i, (∀ σ, 0 ≤ f i σ) ∧ (D i).card ≤ h ∧ DependsOn (f i) (D i)

def total [Fintype I] (f : I → (P ≃ V) → ℝ) (σ : P ≃ V) : ℝ :=
  ∑ i, f i σ

theorem total_nonneg [Fintype I] (hf : LocalTerms h D f) (σ : P ≃ V) : 0 ≤ total f σ :=
  Finset.sum_nonneg fun i _ => (hf i).1 σ

theorem dependsOn_const (T : Finset P) (c : ℝ) :
    DependsOn (fun _ : P ≃ V => c) T := fun _ _ _ => rfl

theorem dependsOn_one (x : P) (g : V → ℝ) :
    DependsOn (fun σ : P ≃ V => g (σ x)) {x} :=
  fun _ _ he => congrArg g (he x (by simp))

theorem dependsOn_two [DecidableEq P] (x y : P) (g : V → V → ℝ) :
    DependsOn (fun σ : P ≃ V => g (σ x) (σ y)) {x, y} := by
  intro σ τ he
  change g (σ x) (σ y) = g (τ x) (τ y)
  rw [he x (by simp), he y (by simp)]

theorem card_union_budget {S T : Finset P} (ht : T.card ≤ h)
    (hs : S.card + h * (k + 1) ≤ m) :
    (S ∪ T).card + h * k ≤ m := by
  rw [Nat.mul_succ] at hs
  have := Finset.card_union_le S T
  omega

variable [Fintype P] [Fintype V]

theorem DependsOn.constant_on {g : (P ≃ V) → ℝ} {S T : Finset P}
    (hg : DependsOn g T) (ht : T ⊆ S) {σ τ : P ≃ V} (hm : σ ∈ prescription S τ) :
    g σ = g τ :=
  hg σ τ (fun x hx => mem_prescription.mp hm x (ht hx))

/-- Sum a comparison over the nonempty fibers of the observation on T. -/
theorem sum_le_by_fibers (S T : Finset P) (τ : P ≃ V) (g u : (P ≃ V) → ℝ)
    (hb : ∀ ρ ∈ prescription S τ, ∑ σ ∈ prescription (S ∪ T) ρ, g σ ≤
        ∑ σ ∈ prescription (S ∪ T) ρ, u σ) :
    ∑ σ ∈ prescription S τ, g σ ≤ ∑ σ ∈ prescription S τ, u σ := by
  let B := (prescription S τ).image (observe T)
  have hmap : ∀ σ ∈ prescription S τ, observe T σ ∈ B :=
    fun σ hσ => Finset.mem_image_of_mem _ hσ
  rw [← Finset.sum_fiberwise_of_maps_to hmap g, ← Finset.sum_fiberwise_of_maps_to hmap u]
  apply Finset.sum_le_sum
  intro y hy
  obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hy
  rw [prescription_fiber hρ]
  exact hb ρ hρ

end Papers.Shared.PermutationStats
