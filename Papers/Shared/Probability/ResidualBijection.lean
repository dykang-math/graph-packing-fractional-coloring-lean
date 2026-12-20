module

public import Papers.Shared.Probability.PrescriptionSwap

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical

open MeasureTheory

variable {P V : Type*} [Fintype P] [Fintype V] (S : Finset P) (τ : P ≃ V)

abbrev Remaining (S : Finset P) := {p : P // p ∉ S}

theorem card_remaining : Fintype.card (Remaining S) = Fintype.card P - S.card := by
  simpa only [Fintype.card_coe] using Fintype.card_subtype_compl (fun p => p ∈ S)

theorem card_remaining_values :
    Fintype.card (Remaining (S.image τ)) = Fintype.card P - S.card := by
  rw [card_remaining, Fintype.card_congr τ, Finset.card_image_of_injective _ τ.injective]

abbrev Residual (S : Finset P) (τ : P ≃ V) := Remaining S ≃ Remaining (S.image τ)

def restrictFree (σ : ↥(prescription S τ)) : Residual S τ :=
  σ.val.subtypeEquiv fun p => by
    refine ⟨fun hp => unused_value hp σ.property, fun hv hp => hv ?_⟩
    exact Finset.mem_image.mpr ⟨p, hp, (mem_prescription.mp σ.property p hp).symm⟩

def complete (e : Residual S τ) : P ≃ V :=
  let fixed : ↥S ≃ ↥(S.image τ) := τ.subtypeEquiv fun p => by
    simp [Finset.mem_image, τ.injective.eq_iff]
  ((Equiv.sumCompl (fun p => p ∈ S)).symm.trans (Equiv.sumCongr fixed e)).trans
    (Equiv.sumCompl (fun v => v ∈ S.image τ))

theorem complete_mem (e : Residual S τ) : complete S τ e ∈ prescription S τ := by
  apply mem_prescription.mpr
  intro p hp
  simp only [complete, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hp]
  rfl

omit [Fintype P] [Fintype V] in
theorem complete_free (e : Residual S τ) (p : Remaining S) :
    complete S τ e p = e p := by
  simp only [complete, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg p.property]
  rfl

/-- Prescribed bijections correspond exactly to arbitrary residual bijections. -/
def residualEquiv : ↥(prescription S τ) ≃ Residual S τ where
  toFun := restrictFree S τ
  invFun e := ⟨complete S τ e, complete_mem S τ e⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro p
    by_cases hp : p ∈ S
    · exact (mem_prescription.mp (complete_mem S τ _) p hp).trans
        (mem_prescription.mp σ.property p hp).symm
    · exact complete_free S τ _ ⟨p, hp⟩
  right_inv e := by
    apply Equiv.ext
    intro p
    exact Subtype.ext (complete_free S τ e p)

theorem complete_unique (e : Residual S τ) :
    ∃! σ : ↥(prescription S τ), restrictFree S τ σ = e :=
  (residualEquiv S τ).bijective.existsUnique e

/-- Extend the restriction map off its support for use with Measure.map. -/
def residualMap (σ : P ≃ V) : Residual S τ :=
  if h : σ ∈ prescription S τ then restrictFree S τ ⟨σ,h⟩
  else restrictFree S τ ⟨τ,reference_mem S τ⟩

theorem residualMap_apply (σ : P ≃ V) (h : σ ∈ prescription S τ) (p : Remaining S) :
    (residualMap S τ σ p).val = σ p := by
  rw [residualMap, dite_eq_left h]
  rfl

theorem residual_mean (X : Residual S τ → ℝ) :
    mean (prescription S τ) (X ∘ residualMap S τ) = mean Finset.univ X := by
  have hn : Nonempty (Residual S τ) := ⟨residualMap S τ τ⟩
  rw [mean_eq_sum_div (prescription_nonempty _ _), mean_eq_sum_div Finset.univ_nonempty,
    Finset.card_univ, ← Fintype.card_congr (residualEquiv S τ), Fintype.card_coe]
  congr 1
  rw [← Finset.sum_attach]
  exact Fintype.sum_equiv (residualEquiv S τ) _ X fun σ => by
    rw [Function.comp_apply, residualMap, dite_eq_left σ.property]
    rfl

theorem residual_probability (U : Set (Residual S τ)) :
    (given (prescription S τ)).real (residualMap S τ ⁻¹' U) = (Listed.law _).real U := by
  let : MeasurableSpace (Residual S τ) := ⊤
  have hn : Nonempty (Residual S τ) := ⟨residualMap S τ τ⟩
  have he := given_indicator (A := Finset.univ) Finset.univ_nonempty U
  rw [given, Finset.coe_univ, ProbabilityTheory.cond_univ] at he
  rw [← given_indicator (prescription_nonempty _ _), ← he]
  exact residual_mean S τ (fun x => if x ∈ U then 1 else 0)

theorem residual_uniform :
    @Measure.map (P ≃ V) (Residual S τ) ⊤ ⊤ (residualMap S τ) (given (prescription S τ)) =
      Listed.law _ := by
  let : MeasurableSpace (P ≃ V) := ⊤
  let : MeasurableSpace (Residual S τ) := ⊤
  have : IsProbabilityMeasure (given (prescription S τ)) := given_probability (prescription_nonempty _ _)
  have : Nonempty (Residual S τ) := ⟨residualMap S τ τ⟩
  apply Measure.ext
  intro U hU
  rw [Measure.map_apply measurable_from_top hU]
  have he := congrArg ENNReal.ofReal (residual_probability S τ U)
  rwa [Measure.real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at he

theorem residual_full : ∃! _ : Residual Finset.univ τ, True := by
  have he : IsEmpty (Remaining (Finset.univ : Finset P)) :=
    ⟨fun p => p.property (Finset.mem_univ _)⟩
  exact ⟨residualMap _ τ τ, trivial, fun e _ => Equiv.ext fun p => isEmptyElim p⟩

end Papers.Shared.PermutationStats
