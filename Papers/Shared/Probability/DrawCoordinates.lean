module

public import Papers.Shared.Probability.IndependentResources
public import Papers.Shared.Probability.FiniteFrequency

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open MeasureTheory ProbabilityTheory Hits

variable {I : Type*} {V : I → Type*} [m : ∀ i, MeasurableSpace (V i)]

/-- Information revealed by a single coordinate of a product experiment. -/
abbrev coordinate (V : I → Type*) [m : ∀ i, MeasurableSpace (V i)] (i : I) :
    MeasurableSpace (∀ i, V i) :=
  MeasurableSpace.comap (Function.eval i) (m i)

theorem coord_le (i : I) : coordinate V i ≤ MeasurableSpace.pi :=
  (measurable_pi_apply i (X := V)).comap_le

theorem coord_event (i : I) {U : Set (V i)} (hu : MeasurableSet U) :
    MeasurableSet[coordinate V i] {ω | ω i ∈ U} := ⟨U,hu,rfl⟩

variable [Fintype I] (μ : ∀ i, Measure (V i)) [∀ i, IsProbabilityMeasure (μ i)]

theorem indep_eval : iIndepFun (fun (i : I) (ω : ∀ k, V k) => ω i) (Measure.pi μ) :=
  iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)

theorem indep_coordinates : iIndep (coordinate V) (Measure.pi μ) :=
  (indep_eval μ).iIndep

theorem coord_prob (i : I) {U : Set (V i)} (hu : MeasurableSet U) :
    (Measure.pi μ).real {ω | ω i ∈ U} = (μ i).real U :=
  (measurePreserving_eval μ i).measureReal_preimage hu.nullMeasurableSet

theorem two_coord_prob {i j : I} (hne : i ≠ j) {U : Set (V i)} {W : Set (V j)}
    (hu : MeasurableSet U) (hw : MeasurableSet W) :
    (Measure.pi μ).real ({ω | ω i ∈ U} ∩ {ω | ω j ∈ W}) = (μ i).real U * (μ j).real W := by
  rw [← coord_prob μ i hu, ← coord_prob μ j hw]
  have he := ((indep_eval μ).indepFun hne).measure_inter_preimage_eq_mul U W hu hw
  exact (congrArg ENNReal.toReal he).trans ENNReal.toReal_mul

end Papers.Shared.Draws
