module

public import Papers.Shared.Probability.ResourceGraph
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace Papers.Shared

open MeasureTheory ProbabilityTheory
open scoped Classical

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : ι → Set Ω} {G : SimpleGraph ι}

/-- Independence from each simultaneous avoidance event suffices. -/
theorem lopsidedCondition_of_indepSet (hE : ∀ i, MeasurableSet (E i))
    (hind : ∀ i (S : Finset ι), i ∉ S → (∀ j ∈ S, ¬ G.Adj i j) →
      IndepSet (E i) (avoidEvents E S) μ) :
    LopsidedCondition μ E G (fun i => μ.real (E i)) := by
  apply (lopsidedCondition_iff_productBound hE).mpr
  intro i S hi hn
  exact le_of_eq (by
    simp only [Measure.real, (hind i S hi hn).measure_inter_eq_mul, ENNReal.toReal_mul])

variable [Fintype ι]

theorem local_lemma_of_indepSet (hE : ∀ i, MeasurableSet (E i))
    (hind : ∀ i (S : Finset ι), i ∉ S → (∀ j ∈ S, ¬ G.Adj i j) →
      IndepSet (E i) (avoidEvents E S) μ)
    (hp : ∀ i, μ.real (E i) ≤ 1 / 4)
    (hsum : ∀ i, ∑ j ∈ G.neighborFinset i, μ.real (E j) ≤ 1 / 4) :
    0 < μ.real (avoidEvents E Finset.univ) :=
  lopsided_local_lemma hE (lopsidedCondition_of_indepSet hE hind) hp hsum

/-- Check the vacuous index type by applying the same theorem. -/
theorem local_lemma_empty [IsEmpty ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ι → Set Ω) (G : SimpleGraph ι) :
    0 < μ.real (avoidEvents E Finset.univ) := by
  apply lopsided_local_lemma (G := G) (p := fun _ => 0)
  · exact fun i => isEmptyElim i
  · exact fun i => isEmptyElim i
  · exact fun i => isEmptyElim i
  · exact fun i => isEmptyElim i

/-- With at most one event, only the empty conditioning set is relevant. -/
theorem local_lemma_subsingleton [Subsingleton ι] (G : SimpleGraph ι)
    (hE : ∀ i, MeasurableSet (E i)) (hp : ∀ i, μ.real (E i) ≤ 1 / 4) :
    0 < μ.real (avoidEvents E Finset.univ) := by
  apply lopsided_local_lemma (G := G) hE _ hp
  · intro i
    have hn : G.neighborFinset i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j
      rw [Subsingleton.elim j i, G.mem_neighborFinset]
      exact G.irrefl
    rw [hn, Finset.sum_empty]
    norm_num
  · apply (lopsidedCondition_iff_productBound hE).mpr
    intro i S hi _
    have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j => by
      rw [Subsingleton.elim j i]
      exact hi
    simp [hS, avoidEvents_empty]

end Papers.Shared
