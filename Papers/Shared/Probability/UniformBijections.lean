module

public import Papers.Shared.Combinatorics.ListedBijection
public import Mathlib.Probability.UniformOn
public import Papers.Shared.Probability.EventAvoidance

@[expose] public section

noncomputable section

namespace Papers.Shared.Listed

open scoped Classical

open MeasureTheory ProbabilityTheory

/-- The discrete uniform law. A nonempty finite type gives a probability measure. -/
abbrev law (Ω : Type*) : @Measure Ω ⊤ := @uniformOn Ω ⊤ Set.univ

theorem law_real {Ω : Type*} [Fintype Ω] (s : Set Ω) :
    (law Ω).real s = (Fintype.card s : ℝ) / Fintype.card Ω := by
  let : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  have hc : (Measure.count : Measure Ω) s = Fintype.card s := by
    simpa using Measure.count_apply_finset s.toFinset
  rw [Measure.real, uniformOn_univ, hc, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

theorem law_finset {Ω : Type*} [Fintype Ω] (s : Finset Ω) :
    (law Ω).real (s : Set Ω) = (s.card : ℝ) / Fintype.card Ω := by
  rw [law_real]
  simp

/-- Every rectangle factors into the uniform probabilities of its sections. -/
theorem law_rectangle {J : Type*} [Fintype J] {X : J → Type*} [∀ a, Fintype (X a)]
    (s : ∀ a, Set (X a)) :
    (law (∀ a, X a)).real {f | ∀ a, f a ∈ s a} = ∏ a, (law (X a)).real (s a) := by
  have he : {f : ∀ a, X a | ∀ a, f a ∈ s a} =
      (Fintype.piFinset fun a => (s a).toFinset : Finset (∀ a, X a)) := by
    ext f
    simp
  rw [he, law_finset, Fintype.card_piFinset, Fintype.card_pi]
  simp only [law_real, Set.toFinset_card, Nat.cast_prod, Finset.prod_div_distrib]

variable {J : Type*} {P V : J → Type*}
variable [∀ a, Fintype (P a)] [∀ a, Fintype (V a)]
variable {L : ∀ a, P a → Finset (V a)}

theorem sample_rectangle [Fintype J] (s : ∀ a, Set (Allowed (L a))) :
    (law (Sample L)).real {σ | ∀ a, σ a ∈ s a} =
      ∏ a, (law (Allowed (L a))).real (s a) :=
  law_rectangle s

end Papers.Shared.Listed
