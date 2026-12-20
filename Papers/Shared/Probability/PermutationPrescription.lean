module

public import Papers.Shared.Probability.UniformBijections
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical

variable {P V : Type*} [Fintype P] [Fintype V]
variable {S T : Finset P} {τ ρ σ : P ≃ V}

/-- All bijections that agree with a reference bijection on S. -/
def prescription (S : Finset P) (τ : P ≃ V) : Finset (P ≃ V) :=
  Finset.univ.filter fun σ => ∀ x ∈ S, σ x = τ x

theorem mem_prescription :
    σ ∈ prescription S τ ↔ ∀ x ∈ S, σ x = τ x := by
  simp [prescription]

theorem reference_mem (S : Finset P) (τ : P ≃ V) : τ ∈ prescription S τ :=
  mem_prescription.mpr fun _ _ => rfl

theorem prescription_nonempty (S : Finset P) (τ : P ≃ V) :
    (prescription S τ).Nonempty :=
  ⟨τ, reference_mem S τ⟩

theorem prescription_pos (S : Finset P) (τ : P ≃ V) :
    0 < ((prescription S τ).card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr (prescription_nonempty S τ))

theorem prescription_empty (τ : P ≃ V) : prescription ∅ τ = Finset.univ := by
  simp [prescription]

theorem prescription_univ (τ : P ≃ V) : prescription Finset.univ τ = {τ} := by
  ext σ
  rw [mem_prescription, Finset.mem_singleton]
  exact ⟨fun h => Equiv.ext fun x => h x (Finset.mem_univ _), by rintro rfl _ _; rfl⟩

theorem prescription_antitone (h : S ⊆ T) (τ : P ≃ V) :
    prescription T τ ⊆ prescription S τ :=
  fun _ hs => mem_prescription.mpr fun x hx => mem_prescription.mp hs x (h hx)

theorem prescription_eq (h : ρ ∈ prescription S τ) :
    prescription S ρ = prescription S τ := by
  ext σ
  rw [mem_prescription, mem_prescription]
  exact ⟨fun hs x hx => (hs x hx).trans (mem_prescription.mp h x hx),
    fun hs x hx => (hs x hx).trans (mem_prescription.mp h x hx).symm⟩

theorem prescription_inter {υ : P ≃ V}
    (hS : ρ ∈ prescription S τ) (hT : ρ ∈ prescription T υ) :
    prescription S τ ∩ prescription T υ = prescription (S ∪ T) ρ := by
  rw [← prescription_eq hS, ← prescription_eq hT]
  ext σ
  rw [Finset.mem_inter, mem_prescription, mem_prescription, mem_prescription,
    Finset.forall_mem_union]

/-- Every partial injection has a representing reference when the two sizes agree. -/
theorem represent_partial (hc : Fintype.card P = Fintype.card V)
    (S : Finset P) (g : ↥S → V) (hg : Function.Injective g) :
    ∃ τ : P ≃ V, (∀ x : ↥S, τ x = g x) ∧
      (∀ σ : P ≃ V, σ ∈ prescription S τ ↔ ∀ x : ↥S, σ x = g x) := by
  let e := Fintype.equivOfCardEq hc
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (fun x : ↥S => e x) g
    (e.injective.comp Subtype.val_injective) hg
  refine ⟨e.trans π, hπ, fun σ => ?_⟩
  rw [mem_prescription]
  exact ⟨fun h x => (h x x.property).trans (hπ x),
    fun h x hx => (h ⟨x, hx⟩).trans (hπ ⟨x, hx⟩).symm⟩

/-- Partition key for the additional positions exposed in a moment step. -/
def observe (D : Finset P) (σ : P ≃ V) : ↥D → V := fun x => σ x

theorem prescription_fiber (h : ρ ∈ prescription S τ) (D : Finset P) :
    (prescription S τ).filter (fun σ => observe D σ = observe D ρ) =
      prescription (S ∪ D) ρ := by
  rw [← prescription_inter h (reference_mem D ρ)]
  ext σ
  rw [Finset.mem_filter, Finset.mem_inter, mem_prescription (S := D)]
  exact and_congr_right' ⟨fun he x hx => congrFun he ⟨x, hx⟩,
    fun he => funext fun x => he x x.property⟩

end Papers.Shared.PermutationStats
