module

public import Papers.Shared.Probability.DrawCoordinates

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Hits MeasureTheory

variable {I : Type*} {V : I → Type*} [m : ∀ i, MeasurableSpace (V i)]
  [∀ i, MeasurableSingletonClass (V i)] [Fintype I] [∀ i, Fintype (V i)]

/-- A finite event determined by the listed coordinates is measurable
with respect to their joint sigma algebra. -/
theorem on_fixed {E : Set (∀ i, V i)} {S : Finset I}
    (h : ∀ x y, (∀ i ∈ S, x i = y i) → x ∈ E → y ∈ E) :
    On (coordinate V) S E := by
  have he : E = ⋃ x : E, ⋂ i ∈ S, {y | y i = x.val i} := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · exact fun hy => ⟨⟨y,hy⟩,fun _ _ => rfl⟩
    rintro ⟨x,hx⟩
    exact h _ _ (fun i hi => (hx i hi).symm) x.property
  have hf : On (coordinate V) S (⋃ x : E, ⋂ i ∈ S, {y | y i = x.val i}) := by
    apply MeasurableSet.iUnion
    intro x
    exact On.all (m := coordinate V) (U := fun i => {y | y i = x.val i})
      (fun i => coord_event i (V := V) (measurableSet_singleton (x.val i))) S
  exact he.symm ▸ hf

end Papers.Shared.Draws
