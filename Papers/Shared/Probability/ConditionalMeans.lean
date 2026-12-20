module

public import Papers.Shared.Probability.PrescriptionSwap

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical

open MeasureTheory

variable {Ω A B : Type*} [Fintype Ω] {C : Finset Ω} {X Y : Ω → ℝ}

theorem mean_add (C : Finset Ω) (X Y : Ω → ℝ) :
    mean C (fun σ => X σ + Y σ) = mean C X + mean C Y := by
  simp only [mean, add_mul, Finset.sum_add_distrib]

theorem mean_mul (C : Finset Ω) (a : ℝ) (X : Ω → ℝ) :
    mean C (fun σ => a * X σ) = a * mean C X := by
  simp only [mean, mul_assoc, Finset.mul_sum]

theorem mean_sum (C : Finset Ω) (s : Finset A) (g : A → Ω → ℝ) :
    mean C (fun σ => ∑ i ∈ s, g i σ) = ∑ i ∈ s, mean C (g i) := by
  simp only [mean, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem mean_sum_sum (C : Finset Ω) (s : Finset A) (t : Finset B) (g : A → B → Ω → ℝ) :
    mean C (fun σ => ∑ i ∈ s, ∑ j ∈ t, g i j σ) = ∑ i ∈ s, ∑ j ∈ t, mean C (g i j) := by
  rw [mean_sum C s (fun i σ => ∑ j ∈ t, g i j σ)]
  exact Finset.sum_congr rfl fun i _ => mean_sum C t (g i)

theorem mean_mono_on (hc : C.Nonempty) (h : ∀ σ ∈ C, X σ ≤ Y σ) :
    mean C X ≤ mean C Y := by
  rw [mean_eq_sum_div hc, mean_eq_sum_div hc]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (by positivity)

theorem mean_const_on (hc : C.Nonempty) {a : ℝ} (hx : ∀ σ ∈ C, X σ = a) :
    mean C X = a := by
  rw [mean_eq_sum_div hc, Finset.sum_congr rfl hx, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (Finset.card_pos.mpr hc)).ne']

theorem mean_le_on (hc : C.Nonempty) {a : ℝ} (h : ∀ σ ∈ C, X σ ≤ a) :
    mean C X ≤ a :=
  (mean_mono_on (Y := fun _ => a) hc h).trans_eq (mean_const_on hc fun _ _ => rfl)

theorem mean_add_nonneg (hc : C.Nonempty) (hx : ∀ σ, 0 ≤ X σ) (hy : ∀ σ, 0 ≤ Y σ) :
    0 ≤ mean C (fun σ => X σ + Y σ) :=
  mean_nonneg hc fun σ => add_nonneg (hx σ) (hy σ)

theorem given_mono_on (hc : C.Nonempty) {U W : Set Ω}
    (h : ∀ σ ∈ C, σ ∈ U → σ ∈ W) : (given C).real U ≤ (given C).real W := by
  rw [given_real hc, given_real hc]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
    (fun σ hσ => by
      obtain ⟨hm, hu⟩ := Finset.mem_filter.mp hσ
      exact Finset.mem_filter.mpr ⟨hm, h σ hm hu⟩))) (by positivity)

theorem given_congr_on (hc : C.Nonempty) {U W : Set Ω}
    (h : ∀ σ ∈ C, σ ∈ U ↔ σ ∈ W) : (given C).real U = (given C).real W :=
  le_antisymm (given_mono_on hc fun σ hm => (h σ hm).mp)
    (given_mono_on hc fun σ hm => (h σ hm).mpr)

theorem given_zero_on (hc : C.Nonempty) {U : Set Ω} (h : ∀ σ ∈ C, σ ∉ U) :
    (given C).real U = 0 := by
  rw [given_real hc, Finset.filter_eq_empty_iff.mpr h]
  simp

def flag (P : Prop) : ℝ := if P then 1 else 0

theorem mean_flag (hc : C.Nonempty) (p : Ω → Prop) :
    mean C (fun σ => flag (p σ)) = (given C).real {σ | p σ} :=
  given_indicator hc {σ | p σ}

/-- Disjoint decomposition by the observed value. -/
theorem given_preimage (hc : C.Nonempty) (f : Ω → A) (Z : Finset A) :
    (given C).real {σ | f σ ∈ Z} = ∑ v ∈ Z, (given C).real {σ | f σ = v} := by
  rw [← mean_flag hc]
  let g := fun (v : A) (σ : Ω) => flag (f σ = v)
  have h : (fun σ => flag (f σ ∈ Z)) = fun σ => ∑ v ∈ Z, g v σ := by
    funext σ
    simp [g, flag]
  rw [h, mean_sum]
  exact Finset.sum_congr rfl fun v _ => mean_flag hc (fun ω => f ω = v)

/-- Independent uniform choices remain uniform in the second coordinate
after conditioning on any nonempty first-coordinate event and a second prescription. -/
theorem given_product_snd [Fintype A] {D : Finset A} (hc : C.Nonempty) (hd : D.Nonempty)
    (U : Set A) : (given (C ×ˢ D)).real {z | z.2 ∈ U} = (given D).real U := by
  have he : (C ×ˢ D).filter (fun z => z ∈ {z : Ω × A | z.2 ∈ U}) =
      C ×ˢ D.filter (fun y => y ∈ U) := by
    ext z
    simp [and_assoc]
  rw [given_real (hc.product hd), given_real hd, he, Finset.card_product, Finset.card_product,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_pos.mpr (Finset.card_pos.mpr hc)).ne']

end Papers.Shared.PermutationStats
