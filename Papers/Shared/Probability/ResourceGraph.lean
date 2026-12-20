module

public import Papers.Shared.Probability.LopsidedLocalLemma

@[expose] public section

noncomputable section

namespace Papers.Shared

open MeasureTheory
open scoped Classical

variable {ι ρ P V : Type*}

/-- Distinct indices are adjacent exactly when they use some common resource. -/
def resourceGraph (R : ι → Finset ρ) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j => ∃ a ∈ R i, a ∈ R j

theorem resourceGraph_adj (R : ι → Finset ρ) (i j : ι) :
    (resourceGraph R).Adj i j ↔ i ≠ j ∧ ∃ a ∈ R i, a ∈ R j := by
  rw [resourceGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right' ⟨?_, Or.inl⟩
  rintro (h | ⟨a, hj, hi⟩)
  · exact h
  · exact ⟨a, hi, hj⟩

/-- Use tags to separate positions from values. Each type may include a bijection index. -/
def positionValueGraph (positions : ι → Finset P) (values : ι → Finset V) : SimpleGraph ι :=
  resourceGraph (fun i => (positions i).disjSum (values i))

theorem positionValueGraph_adj (positions : ι → Finset P) (values : ι → Finset V) (i j : ι) :
    (positionValueGraph positions values).Adj i j ↔ i ≠ j ∧
      ((∃ a ∈ positions i, a ∈ positions j) ∨ (∃ b ∈ values i, b ∈ values j)) := by
  rw [positionValueGraph, resourceGraph_adj]
  simp only [Sum.exists, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]

variable [Fintype ι] {R : ι → Finset ρ} {G : SimpleGraph ι} {p : ι → ℝ}

/-- The total event weight charged to a single resource. -/
def resourceWeight (R : ι → Finset ρ) (p : ι → ℝ) (a : ρ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => a ∈ R j), p j

theorem weight_le_resourceWeight (hp : ∀ i, 0 ≤ p i) {i : ι} {a : ρ} (ha : a ∈ R i) :
    p i ≤ resourceWeight R p a :=
  Finset.single_le_sum (fun j _ => hp j) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha⟩)

/-- A neighbor may contribute several times to the right hand side. -/
theorem neighbor_sum_le_resource_sum (hp : ∀ i, 0 ≤ p i)
    (hshare : ∀ i j, G.Adj i j → ∃ a ∈ R i, a ∈ R j) (i : ι) :
    ∑ j ∈ G.neighborFinset i, p j ≤ ∑ a ∈ R i, resourceWeight R p a := by
  unfold resourceWeight
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  have hnn (j : ι) (a : ρ) : 0 ≤ if a ∈ R j then p j else 0 := by
    split
    · exact hp j
    · exact le_rfl
  calc
    _ ≤ ∑ j ∈ G.neighborFinset i, ∑ a ∈ R i, if a ∈ R j then p j else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨a, hai, haj⟩ := hshare i j ((G.mem_neighborFinset i j).mp hj)
      exact (ite_eq_left haj).symm.trans_le (Finset.single_le_sum (fun b _ => hnn j b) hai)
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun j => Finset.sum_nonneg (fun a _ => hnn j a))

theorem neighbor_sum_le_card_mul {r : ℕ} {η : ℝ} (hp : ∀ i, 0 ≤ p i) (hη : 0 ≤ η)
    (hshare : ∀ i j, G.Adj i j → ∃ a ∈ R i, a ∈ R j)
    (hr : ∀ i, (R i).card ≤ r) (hw : ∀ a, resourceWeight R p a ≤ η) (i : ι) :
    ∑ j ∈ G.neighborFinset i, p j ≤ (r : ℝ) * η := by
  refine (neighbor_sum_le_resource_sum hp hshare i).trans ?_
  have hs := Finset.sum_le_card_nsmul (R i) (resourceWeight R p) η (fun a _ => hw a)
  rw [nsmul_eq_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr i)) hη)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : ι → Set Ω}

/-- The conditional hypothesis must be supplied separately from the resource graph. -/
theorem lopsided_local_lemma_of_resource_bounds {r : ℕ} {η : ℝ}
    (hE : ∀ i, MeasurableSet (E i)) (h : LopsidedCondition μ E G p)
    (hp : ∀ i, p i ≤ 1 / 4) (hη : 0 ≤ η) (hsmall : (r : ℝ) * η ≤ 1 / 4)
    (hshare : ∀ i j, G.Adj i j → ∃ a ∈ R i, a ∈ R j)
    (hr : ∀ i, (R i).card ≤ r) (hw : ∀ a, resourceWeight R p a ≤ η) :
    0 < μ.real (avoidEvents E Finset.univ) := by
  have hp0 := ((lopsidedCondition_iff_productBound hE).mp h).nonneg
  exact lopsided_local_lemma hE h hp fun i =>
    (neighbor_sum_le_card_mul hp0 hη hshare hr hw i).trans hsmall

/-- A nonempty support bounds an event by any one of its resource charges. -/
theorem resourceGraph_local_lemma {r : ℕ} {η : ℝ}
    (hE : ∀ i, MeasurableSet (E i)) (h : LopsidedCondition μ E (resourceGraph R) p)
    (hne : ∀ i, (R i).Nonempty) (hη : 0 ≤ η) (hquarter : η ≤ 1 / 4)
    (hsmall : (r : ℝ) * η ≤ 1 / 4)
    (hr : ∀ i, (R i).card ≤ r) (hw : ∀ a, resourceWeight R p a ≤ η) :
    0 < μ.real (avoidEvents E Finset.univ) := by
  have hp0 := ((lopsidedCondition_iff_productBound hE).mp h).nonneg
  have hp (i : ι) : p i ≤ 1 / 4 := by
    obtain ⟨a, ha⟩ := hne i
    exact (weight_le_resourceWeight hp0 ha).trans ((hw a).trans hquarter)
  exact lopsided_local_lemma_of_resource_bounds hE h hp hη hsmall
    (fun i j hij => ((resourceGraph_adj R i j).mp hij).2) hr hw

end Papers.Shared
