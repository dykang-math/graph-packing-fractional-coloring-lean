module

public import Papers.Paper02.Shared.MeasuredChange

@[expose] public section

noncomputable section
namespace Papers.Paper02.Trials

open scoped Classical
open Papers.Shared.Draws MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]

/-- On a finite range, conditioning before or after observation gives the same law. -/
theorem observation_cond {Y : Ω → B} (hy : Measurable Y) (E : Set B) :
    (cond μ (Y ⁻¹' E)).map Y = cond (μ.map Y) E := by
  have he := (Set.toFinite E).measurableSet
  rw [ProbabilityTheory.cond,ProbabilityTheory.cond,Measure.map_apply hy he,
    Measure.restrict_map hy he,Measure.map_smul]
  exact hy.aemeasurable

theorem observation_real {Y : Ω → B} (hy : Measurable Y) (E : Set B) :
    μ.real (Y ⁻¹' E) = (μ.map Y).real E := by
  rw [Measure.real_def,Measure.real_def,Measure.map_apply hy (Set.toFinite E).measurableSet]

theorem observation_integral {Y : Ω → B} (hy : Measurable Y) (f : B → ℝ) :
    (∫ ω, f (Y ω) ∂μ) = ∫ z, f z ∂μ.map Y :=
  (integral_map hy.aemeasurable (measurable_of_finite f).aestronglyMeasurable).symm

variable [IsProbabilityMeasure μ]

theorem asMeasure_fromMeasure (ν : Measure B) [IsProbabilityMeasure ν] :
    asMeasure (fromMeasure ν) = ν := by
  apply Measure.ext_of_singleton
  intro b
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact asMeasure_real _ _

variable {I : Type*} {A : I → Type*}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  {Z : ∀ i, Ω → A i}

/-- The observed coordinates need not generate the full ambient sigma-algebra. -/
def marginalLaw (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ∀ i, Ω → A i) (i : I) :
    Law (A i) := fromMeasure (μ.map (Z i))

theorem marginalLaw_prob (hz : ∀ i, Measurable (Z i)) (i : I) (E : A i → Prop) :
    (marginalLaw μ Z i).prob E = μ.real {ω | E (Z i ω)} := by
  rw [marginalLaw,fromMeasure_prob,← observation_real (hz i)]
  rfl

variable [Fintype I]

theorem observed_joint (hz : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ) :
    μ.map (fun ω i => Z i ω) = experiment (marginalLaw μ Z) := by
  rw [hi.map_fun_eq_pi_map (fun i => (hz i).aemeasurable)]
  simp only [experiment,marginalLaw,asMeasure_fromMeasure]

theorem observed_mean (hz : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ)
    (f : (∀ i, A i) → ℝ) :
    (joint (marginalLaw μ Z)).avg f = ∫ ω, f (fun i => Z i ω) ∂μ := by
  rw [experiment_integral,← observed_joint hz hi]
  have hz' : Measurable (fun ω i => Z i ω) := Measurable.of_eval hz
  exact (observation_integral hz' f).symm

theorem observed_mass (hz : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ)
    (z : ∀ i, A i) :
    (joint (marginalLaw μ Z)).mass z = μ.real {ω | (fun i => Z i ω) = z} := by
  have hz' : Measurable (fun ω i => Z i ω) := Measurable.of_eval hz
  rw [← experiment_mass,← observed_joint hz hi,← observation_real hz']
  rfl

end Papers.Paper02.Trials
