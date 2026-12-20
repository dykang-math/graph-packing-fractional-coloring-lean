module

public import Papers.Shared.Probability.ConditionalMeans

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical

variable {Ω A : Type*} [Fintype Ω] [Fintype A]

theorem given_le_iff_indicator (C : Finset Ω) (hc : C.Nonempty) (U : Set Ω) (c : ℝ) :
    (given C).real U ≤ c ↔ ∑ σ ∈ C, flag (σ ∈ U) ≤ ∑ _σ ∈ C, c := by
  have he := mean_flag hc (fun σ => σ ∈ U)
  change mean C _ = (given C).real U at he
  rw [← he, mean_le_iff_sum_le hc, Finset.sum_const, nsmul_eq_mul, mul_comm c]

/-- Average a section-wise probability bound over an independently drawn first component. -/
theorem given_product_le {C : Finset Ω} {D : Finset A} (hc : C.Nonempty)
    (hd : D.Nonempty) (U : Set (Ω × A)) {c : ℝ}
    (h : ∀ ω ∈ C, (given D).real {a | (ω,a) ∈ U} ≤ c) :
    (given (C ×ˢ D)).real U ≤ c := by
  rw [given_le_iff_indicator _ (hc.product hd), Finset.sum_product, Finset.sum_product]
  exact Finset.sum_le_sum fun ω hω =>
    (given_le_iff_indicator _ hd _ c).mp (h ω hω)

variable {P V : Type*} [Fintype P] [Fintype V]

/-- Reveal the observation on T and average, without a union bound over its values. -/
theorem given_reveal (S T : Finset P) (τ : P ≃ V) (U : Set (P ≃ V)) {c : ℝ}
    (h : ∀ ρ ∈ prescription S τ, (given (prescription (S ∪ T) ρ)).real U ≤ c) :
    (given (prescription S τ)).real U ≤ c := by
  rw [given_le_iff_indicator _ (prescription_nonempty _ _)]
  exact sum_le_by_fibers S T τ _ (fun _ => c) fun ρ hρ =>
    (given_le_iff_indicator _ (prescription_nonempty _ _) _ c).mp (h ρ hρ)

/-- The event may depend on the revealed value, but its bound must hold for each value. -/
theorem given_dynamic {S : Finset P} (τ : P ≃ V) (p : P)
    (U : V → Set (P ≃ V)) {c : ℝ} {m : ℕ} (hs : (insert p S).card ≤ m)
    (h : ∀ v (T : Finset P) (ρ : P ≃ V), T.card ≤ m →
      (given (prescription T ρ)).real (U v) ≤ c) :
    (given (prescription S τ)).real {σ | σ ∈ U (σ p)} ≤ c := by
  apply given_reveal S {p}
  intro ρ _
  rw [Finset.union_comm, Finset.singleton_union]
  apply le_trans _ (h (ρ p) (insert p S) ρ hs)
  apply given_mono_on (prescription_nonempty _ _)
  intro σ hσ he
  have hh := mem_prescription.mp hσ p (Finset.mem_insert_self _ _)
  exact hh ▸ (show σ ∈ U (σ p) from he)

open MeasureTheory

/-- A common conditional bound on a finite family gives an explicit union bound. -/
theorem given_union_bound {I : Type*} {C : Finset Ω} (hc : C.Nonempty)
    (U : Set Ω) (s : Finset I) (E : I → Set Ω) {c : ℝ}
    (hs : ∀ σ ∈ U, ∃ i ∈ s, σ ∈ E i)
    (he : ∀ i ∈ s, (given C).real (E i) ≤ c) :
    (given C).real U ≤ s.card * c := by
  let : MeasurableSpace Ω := ⊤
  have : IsProbabilityMeasure (given C) := given_probability hc
  apply le_trans (b := (given C).real (⋃ i ∈ s, E i))
  · apply given_mono_on hc
    intro σ _ h
    obtain ⟨i,hi,hσ⟩ := hs σ h
    exact Set.mem_iUnion₂.mpr ⟨i,hi,hσ⟩
  apply (measureReal_biUnion_finset_le s E).trans
  exact (Finset.sum_le_sum he).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

theorem given_union_two {C : Finset Ω} (hc : C.Nonempty) {U W : Set Ω} {a b : ℝ}
    (hu : (given C).real U ≤ a) (hw : (given C).real W ≤ b) :
    (given C).real (U ∪ W) ≤ a + b := by
  let : MeasurableSpace Ω := ⊤
  have : IsProbabilityMeasure (given C) := given_probability hc
  exact (measureReal_union_le U W).trans (add_le_add hu hw)

end Papers.Shared.PermutationStats
