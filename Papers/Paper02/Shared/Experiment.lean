module

public import Papers.Paper02.Shared.Deviation
public import Papers.Shared.Probability.CoordinateScope
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

noncomputable section
namespace Papers.Paper02.Trials

open scoped Classical
open Papers.Shared Papers.Shared.Draws Papers.Shared.PermutationStats
open MeasureTheory ProbabilityTheory

section Single

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (q : Law Ω)

def asMeasure : Measure Ω := ∑ a, ENNReal.ofReal (q.mass a) • Measure.dirac a

instance asMeasure_probability : IsProbabilityMeasure (asMeasure q) := by
  constructor
  rw [asMeasure,sum_apply]
  simp only [smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => q.nonneg a),q.total,ENNReal.ofReal_one]

theorem asMeasure_real (x : Ω) : (asMeasure q).real {x} = q.mass x := by
  rw [Measure.real,asMeasure,sum_apply,Finset.sum_eq_single x]
  · simp [ENNReal.toReal_ofReal (q.nonneg _)]
  · intro y _ h
    simp [h]
  simp

theorem avg_integral (μ : Measure Ω) [IsProbabilityMeasure μ] (h : ∀ x, μ.real {x} = q.mass x)
    (f : Ω → ℝ) : q.avg f = ∫ x, f x ∂μ := by
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun x _ => by rw [smul_eq_mul,h,mul_comm]

theorem after_integral (F : Ω → Prop) (hF : 0 < q.prob F) (f : Ω → ℝ) :
    (q.after F hF).avg f = ∫ x, f x ∂(cond (asMeasure q) {x | F x}) := by
  have hu : fromMeasure (asMeasure q) = q := by
    cases q
    simp [fromMeasure,asMeasure_real]
  have hh : (asMeasure q).real {x | F x} = q.prob F := by
    rw [← fromMeasure_prob,hu]
  have hz : asMeasure q {x | F x} ≠ 0 := by
    intro hn
    simp [← hh,Measure.real,hn] at hF
  let _ := cond_isProbabilityMeasure hz
  apply avg_integral
  intro x
  rw [cond_real_eq_ratio (Set.toFinite _).measurableSet,hh]
  by_cases h : F x
  · rw [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h),asMeasure_real]
    simp [Law.after,flag,h]
  rw [show ({x} ∩ {x | F x}) = (∅ : Set Ω) by ext y; simp; rintro rfl; exact h]
  simp [Law.after,flag,h]

end Single

variable {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]
  (p : ∀ i, Law (A i)) {S T : Finset I} {i : I}
  {f g : (∀ i, A i) → ℝ}
variable [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

def experiment := Measure.pi fun i => asMeasure (p i)

instance experiment_probability : IsProbabilityMeasure (experiment p) := by
  unfold experiment
  infer_instance

omit [DecidableEq I] [∀ i, MeasurableSingletonClass (A i)] in
theorem independent_trials :
    iIndepFun (fun i (x : ∀ j, A j) => x i) (experiment p) :=
  indep_eval (fun i => asMeasure (p i))

omit [DecidableEq I] in
theorem Reads.measurable {E : (∀ j, A j) → Prop} (hr : Reads S E) :
    Hits.On (coordinate A) S {x | E x} :=
  on_fixed (fun x y he hx => Eq.mp (hr x y he) hx)

theorem experiment_mass (x : ∀ i, A i) :
    (experiment p).real {x} = (joint p).mass x := by
  rw [experiment,Measure.real,Measure.pi_singleton,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ => asMeasure_real _ _

theorem experiment_probability_eq (E : (∀ i, A i) → Prop) :
    (experiment p).real {x | E x} = (joint p).prob E := by
  rw [← fromMeasure_prob]
  unfold Law.prob Law.avg
  exact Finset.sum_congr rfl fun x _ => congrArg (_ * ·) (experiment_mass p x)

theorem experiment_integral (f : (∀ i, A i) → ℝ) :
    (joint p).avg f = ∫ x, f x ∂(experiment p) :=
  avg_integral _ _ (experiment_mass p) f

theorem experiment_eq : experiment p = asMeasure (joint p) := by
  apply Measure.ext_of_singleton
  intro x
  rw [← ofReal_measureReal (μ := experiment p) (s := {x}),
    ← ofReal_measureReal (μ := asMeasure (joint p)) (s := {x}),
    experiment_mass,asMeasure_real]

theorem conditional_integral (F : (∀ i, A i) → Prop) (hF : 0 < (joint p).prob F)
    (f : (∀ i, A i) → ℝ) :
    ((joint p).after F hF).avg f = ∫ x, f x ∂(cond (experiment p) {x | F x}) := by
  rw [experiment_eq]
  exact after_integral _ _ _ _

end Papers.Paper02.Trials
