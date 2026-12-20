module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

namespace Papers.Shared

open MeasureTheory ProbabilityTheory

variable {Ω ι : Type*}

/-- Avoid every event indexed by the finite set S. -/
def avoidEvents (E : ι → Set Ω) (S : Finset ι) : Set Ω :=
  {ω | ∀ j ∈ S, ω ∉ E j}

theorem avoidEvents_empty (E : ι → Set Ω) : avoidEvents E ∅ = Set.univ := by
  ext ω
  simp [avoidEvents]

theorem avoidEvents_insert [DecidableEq ι] (E : ι → Set Ω) (i : ι) (S : Finset ι) :
    avoidEvents E (insert i S) = avoidEvents E S ∩ (E i)ᶜ := by
  ext ω
  simp [avoidEvents, and_comm]

theorem avoidEvents_antitone (E : ι → Set Ω) {T S : Finset ι} (h : T ⊆ S) :
    avoidEvents E S ⊆ avoidEvents E T :=
  fun _ hω j hj => hω j (h hj)

variable [MeasurableSpace Ω] {E : ι → Set Ω} {μ : Measure Ω}

theorem measurableSet_avoidEvents (hE : ∀ i, MeasurableSet (E i)) (S : Finset ι) :
    MeasurableSet (avoidEvents E S) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [avoidEvents_empty]; exact MeasurableSet.univ
  | @insert i S _ ih => rw [avoidEvents_insert]; exact ih.inter (hE i).compl

theorem prob_avoidEvents_empty (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ι → Set Ω) :
    μ.real (avoidEvents E ∅) = 1 := by
  rw [avoidEvents_empty, probReal_univ]

theorem prob_avoidEvents_mem_unit (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ι → Set Ω) (S : Finset ι) :
    μ.real (avoidEvents E S) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

section

variable [IsFiniteMeasure μ]

theorem measureReal_inter_avoidEvents_bounds (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : ι → Set Ω) (i : ι) (S : Finset ι) :
    0 ≤ μ.real (E i ∩ avoidEvents E S) ∧
      μ.real (E i ∩ avoidEvents E S) ≤ μ.real (avoidEvents E S) :=
  ⟨measureReal_nonneg, measureReal_mono Set.inter_subset_right⟩

theorem measureReal_inter_avoidEvents_antitone (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : ι → Set Ω) (i : ι) {T S : Finset ι} (h : T ⊆ S) :
    μ.real (E i ∩ avoidEvents E S) ≤ μ.real (E i ∩ avoidEvents E T) :=
  measureReal_mono fun _ hω => ⟨hω.1, avoidEvents_antitone E h hω.2⟩

theorem measureReal_avoidEvents_split [DecidableEq ι] {i : ι} (hi : MeasurableSet (E i))
    (S : Finset ι) :
    μ.real (avoidEvents E S) =
      μ.real (avoidEvents E (insert i S)) + μ.real (E i ∩ avoidEvents E S) := by
  rw [avoidEvents_insert, ← Set.sdiff_eq, Set.inter_comm (E i),
    measureReal_sdiff_add_inter hi]

/-- An outcome avoiding T either avoids S or witnesses one of the missing events. -/
theorem measureReal_avoidEvents_union_bound [DecidableEq ι] (μ : Measure Ω)
    [IsFiniteMeasure μ] (E : ι → Set Ω) (T S : Finset ι) :
    μ.real (avoidEvents E T) ≤ μ.real (avoidEvents E S) +
      ∑ j ∈ S \ T, μ.real (E j ∩ avoidEvents E T) := by
  have hsub : avoidEvents E T ⊆
      avoidEvents E S ∪ ⋃ j ∈ S \ T, (E j ∩ avoidEvents E T) := by
    intro ω hω
    by_cases hs : ω ∈ avoidEvents E S
    · exact Or.inl hs
    · change ¬ ∀ j ∈ S, ω ∉ E j at hs
      push Not at hs
      obtain ⟨j, hjs, hje⟩ := hs
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_sdiff.mpr
        ⟨hjs, fun hjt => hω j hjt hje⟩, hje, hω⟩)
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add_right (measureReal_biUnion_finset_le _ _) _))

end

/-- Real-valued conditional probability, in the orientation event given A. -/
theorem cond_real_eq_ratio {A B : Set Ω} (hA : MeasurableSet A) (μ : Measure Ω) :
    (cond μ A).real B = μ.real (B ∩ A) / μ.real A := by
  simp only [Measure.real, cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv,
    Set.inter_comm A B, div_eq_mul_inv, mul_comm]

/-- The product bound automatically covers null conditioning events. -/
theorem cond_real_le_iff_inter_le [IsFiniteMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet A) (p : ℝ) :
    (0 < μ.real A → (cond μ A).real B ≤ p) ↔ μ.real (B ∩ A) ≤ p * μ.real A := by
  rw [cond_real_eq_ratio hA]
  rcases measureReal_nonneg (μ := μ) (s := A) |>.eq_or_lt with h | h
  · have hz : μ.real (B ∩ A) ≤ μ.real A := measureReal_mono Set.inter_subset_right
    rw [← h] at hz ⊢
    simp [hz]
  · simp only [h, true_implies, div_le_iff₀ h]

end Papers.Shared
