module

public import Papers.Shared.Probability.ConditionalMoments

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical

open MeasureTheory

variable {P V : Type*}

/-- Swap the desired value into position p. -/
def force (p : P) (v : V) (σ : P ≃ V) : P ≃ V :=
  σ.trans (Equiv.swap (σ p) v)

theorem force_apply (p : P) (v : V) (σ : P ≃ V) : force p v σ p = v :=
  Equiv.swap_apply_left _ _

theorem force_other {p x : P} {v : V} {σ : P ≃ V} (hx : x ≠ p) (hv : σ x ≠ v) :
    force p v σ x = σ x :=
  Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hx) hv

theorem force_same (p : P) (σ : P ≃ V) : force p (σ p) σ = σ := by
  unfold force
  rw [Equiv.swap_self]
  rfl

theorem force_undo (p : P) (v : V) (σ : P ≃ V) : force p (σ p) (force p v σ) = σ := by
  ext x
  change Equiv.swap (force p v σ p) (σ p) (Equiv.swap (σ p) v (σ x)) = _
  rw [force_apply, Equiv.swap_comm v, Equiv.swap_apply_self]

variable [Fintype P] [Fintype V] {S : Finset P} {τ σ ρ : P ≃ V} {p : P} {v : V}

theorem unused_value (hp : p ∉ S) (hm : σ ∈ prescription S τ) :
    σ p ∉ S.image τ := by
  intro h
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
  exact hp ((σ.injective ((mem_prescription.mp hm x hx).trans he)) ▸ hx)

theorem force_preserves (hp : p ∉ S) (hv : v ∉ S.image τ) (hm : σ ∈ prescription S τ) :
    force p v σ ∈ prescription S τ := by
  refine mem_prescription.mpr fun x hx => ?_
  have hs := mem_prescription.mp hm x hx
  have hne : σ x ≠ v := fun he => hv (Finset.mem_image.mpr ⟨x, hx, hs.symm.trans he⟩)
  exact (force_other (p := p) (σ := σ) (fun h => hp (h ▸ hx)) hne).trans hs

theorem mem_forced (hp : p ∉ S) (hv : v ∉ S.image τ) :
    ρ ∈ prescription (insert p S) (force p v τ) ↔ ρ ∈ prescription S τ ∧ ρ p = v := by
  have he := mem_prescription.mp (force_preserves hp hv (reference_mem S τ))
  rw [mem_prescription, Finset.forall_mem_insert, force_apply, mem_prescription]
  exact ⟨fun h => ⟨fun x hx => (h.2 x hx).trans (he x hx), h.1⟩,
    fun h => ⟨h.2, fun x hx => (h.1 x hx).trans (he x hx).symm⟩⟩

theorem force_mem (hp : p ∉ S) (hv : v ∉ S.image τ) (hm : σ ∈ prescription S τ) :
    force p v σ ∈ prescription (insert p S) (force p v τ) :=
  (mem_forced hp hv).mpr ⟨force_preserves hp hv hm, force_apply _ _ _⟩

/-- The old value at p identifies the preimage of each prescribed output. -/
theorem force_fiber_card (hp : p ∉ S) (hv : v ∉ S.image τ)
    (hr : ρ ∈ prescription (insert p S) (force p v τ)) :
    ((prescription S τ).filter fun σ => force p v σ = ρ).card = Fintype.card V - S.card := by
  have hcard : (S.image τ)ᶜ.card = Fintype.card V - S.card := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ τ.injective]
  rw [← hcard]
  apply Finset.card_bij (fun σ _ => σ p)
  · exact fun _ h => Finset.mem_compl.mpr (unused_value hp (Finset.mem_filter.mp h).1)
  · intro σ hσ υ hυ he
    have heq := (Finset.mem_filter.mp hσ).2.trans (Finset.mem_filter.mp hυ).2.symm
    calc
      σ = force p (σ p) (force p v σ) := (force_undo _ _ _).symm
      _ = force p (υ p) (force p v υ) := by rw [heq, he]
      _ = υ := force_undo _ _ _
  · intro w hw
    obtain ⟨hρ, he⟩ := (mem_forced hp hv).mp hr
    have hm := force_preserves hp (Finset.mem_compl.mp hw) hρ
    have hi : force p v (force p w ρ) = ρ := by rw [← he]; exact force_undo _ _ _
    exact ⟨force p w ρ, Finset.mem_filter.mpr ⟨hm, hi⟩, force_apply _ _ _⟩

section

variable {Ω : Type*} [Fintype Ω] {A B : Finset Ω} {g : Ω → Ω} {r : ℕ}

/-- Equal-size fibers preserve the conditional mean of every test function. -/
theorem mean_comp_of_fibers [DecidableEq Ω] (ha : A.Nonempty) (hb : B.Nonempty)
    (hg : ∀ x ∈ A, g x ∈ B) (hr : 0 < r)
    (hf : ∀ y ∈ B, (A.filter fun x => g x = y).card = r) (X : Ω → ℝ) :
    mean A (X ∘ g) = mean B X := by
  have hc : A.card = r * B.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := B) hg]
    calc
      _ = ∑ _y ∈ B, r := Finset.sum_congr rfl hf
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have he : ∑ x ∈ A, (X ∘ g) x = (r : ℝ) * ∑ y ∈ B, X y := by
    rw [← Finset.sum_fiberwise_of_maps_to hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    calc
      _ = ∑ _x ∈ A.filter (fun x => g x = y), X y :=
        Finset.sum_congr rfl fun _ hx => congrArg X (Finset.mem_filter.mp hx).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hf y hy]
  rw [mean_eq_sum_div ha, mean_eq_sum_div hb, he, hc, Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_pos.mpr hr).ne']

theorem given_indicator (ha : A.Nonempty) (U : Set Ω) :
    mean A (fun x => if x ∈ U then 1 else 0) = (given A).real U := by
  rw [mean_eq_sum_div ha, Finset.sum_boole, given_real ha]

theorem map_given_of_mean_comp (ha : A.Nonempty) (hb : B.Nonempty)
    (he : ∀ X : Ω → ℝ, mean A (X ∘ g) = mean B X) :
    @Measure.map Ω Ω ⊤ ⊤ g (given A) = given B := by
  let : MeasurableSpace Ω := ⊤
  have : IsProbabilityMeasure (given A) := given_probability ha
  have : IsProbabilityMeasure (given B) := given_probability hb
  apply Measure.ext
  intro U hU
  rw [Measure.map_apply measurable_from_top hU]
  have hr : (given A).real (g ⁻¹' U) = (given B).real U := by
    rw [← given_indicator ha, ← given_indicator hb]
    exact he (fun x => if x ∈ U then 1 else 0)
  have hh := congrArg ENNReal.ofReal hr
  rwa [Measure.real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh

end

theorem mean_force (hp : p ∉ S) (hv : v ∉ S.image τ) (X : (P ≃ V) → ℝ) :
    mean (prescription S τ) (X ∘ force p v) =
      mean (prescription (insert p S) (force p v τ)) X := by
  have hr : 0 < Fintype.card V - S.card := by
    rw [← Fintype.card_congr τ]
    exact Nat.sub_pos_of_lt (Finset.card_lt_univ_of_notMem hp)
  exact mean_comp_of_fibers (prescription_nonempty _ _) (prescription_nonempty _ _)
    (fun _ hm => force_mem hp hv hm) hr (fun _ hm => force_fiber_card hp hv hm) X

theorem force_uniform (hp : p ∉ S) (hv : v ∉ S.image τ) :
    @Measure.map (P ≃ V) (P ≃ V) ⊤ ⊤ (force p v) (given (prescription S τ)) =
      given (prescription (insert p S) (force p v τ)) :=
  map_given_of_mean_comp (prescription_nonempty _ _) (prescription_nonempty _ _)
    (mean_force hp hv)

/-- A deterministic change bound transfers to the conditional mean, one swap at a time. -/
theorem mean_insert_sub_le {X : (P ≃ V) → ℝ} {c : ℝ} (hp : p ∉ S)
    (hs : ∀ σ : P ≃ V, |X (force p (τ p) σ) - X σ| ≤ c) :
    |mean (prescription (insert p S) τ) X - mean (prescription S τ) X| ≤ c := by
  have he := mean_force hp (unused_value hp (reference_mem S τ)) X
  rw [force_same] at he
  rw [← he, mean_eq_sum_div (prescription_nonempty S τ),
    mean_eq_sum_div (prescription_nonempty S τ), ← sub_div, ← Finset.sum_sub_distrib,
    abs_div, abs_of_pos (prescription_pos S τ), div_le_iff₀ (prescription_pos S τ)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _σ ∈ prescription S τ, c := Finset.sum_le_sum fun σ _ => hs σ
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem mean_prescription_sub_le {X : (P ≃ V) → ℝ} {c : ℝ}
    (hs : ∀ p v σ, |X (force p v σ) - X σ| ≤ c) (S : Finset P) (τ : P ≃ V) :
    |mean (prescription S τ) X - mean Finset.univ X| ≤ S.card * c := by
  induction S using Finset.induction_on with
  | empty => simp [prescription_empty]
  | @insert p S hp ih =>
    apply (abs_sub_le _ (mean (prescription S τ) X) _).trans
    apply (add_le_add (mean_insert_sub_le hp (hs p (τ p))) ih).trans
    rw [Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

theorem meanBound_of_force {X : (P ≃ V) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ p v σ, |X (force p v σ) - X σ| ≤ c) (m : ℕ) :
    MeanBound m X (mean Finset.univ X + m * c) := by
  intro S τ hS
  have he := (le_abs_self _).trans (mean_prescription_sub_le hs S τ)
  rw [add_comm]
  exact sub_le_iff_le_add.mp (he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) hc))

end Papers.Shared.PermutationStats
