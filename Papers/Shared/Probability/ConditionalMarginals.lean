module

public import Papers.Shared.Probability.ResidualBijection
public import Papers.Shared.Probability.ConditionalMeans

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical

open MeasureTheory

variable {P V : Type*} [Fintype P] [Fintype V] {S : Finset P} {τ : P ≃ V}
  {p r : P} {u v : V}

/-- Number of as yet unassigned positions, as a real denominator. -/
def freeSize (S : Finset P) : ℝ := (Fintype.card P : ℝ) - S.card

theorem freeSize_cast (S : Finset P) :
    freeSize S = ((Fintype.card P - S.card : ℕ) : ℝ) :=
  (Nat.cast_sub S.card_le_univ).symm

theorem freeSize_pos (hp : p ∉ S) : 0 < freeSize S :=
  sub_pos.mpr (Nat.cast_lt.mpr (Finset.card_lt_univ_of_notMem hp))

theorem freeSize_two (hp : p ∉ S) (hr : r ∉ S) (hne : p ≠ r) :
    2 ≤ freeSize S := by
  have h : r ∉ insert p S := by simp [hr, hne.symm]
  have hc := Finset.card_lt_univ_of_notMem h
  rw [Finset.card_insert_of_notMem hp] at hc
  rw [freeSize_cast]
  exact_mod_cast (show 2 ≤ Fintype.card P - S.card by omega)

theorem card_split (hp : p ∉ S) (hu : u ∉ S.image τ) :
    (prescription S τ).card = (Fintype.card P - S.card) *
      (prescription (insert p S) (force p u τ)).card := by
  have h : Set.MapsTo (force p u) (prescription S τ : Set (P ≃ V))
      (prescription (insert p S) (force p u τ)) := fun _ => force_mem hp hu
  rw [Finset.card_eq_sum_card_fiberwise h]
  rw [Finset.sum_congr rfl (fun _ he => force_fiber_card hp hu he), Finset.sum_const,
    smul_eq_mul, Fintype.card_congr τ, mul_comm]

theorem given_step (hp : p ∉ S) (hu : u ∉ S.image τ) (U : Set (P ≃ V)) :
    (given (prescription S τ)).real {σ | σ p = u ∧ σ ∈ U} =
    (given (prescription (insert p S) (force p u τ))).real U / freeSize S := by
  rw [given_real (prescription_nonempty _ _), given_real (prescription_nonempty _ _),
    card_split hp hu, Nat.cast_mul, freeSize_cast, div_div, mul_comm (↑(Fintype.card P - S.card) : ℝ)]
  congr 3
  ext σ
  simp only [Finset.mem_filter, Set.mem_ofPred_eq, mem_forced hp hu, and_assoc]

theorem given_one (hp : p ∉ S) (hu : u ∉ S.image τ) :
    (given (prescription S τ)).real {σ | σ p = u} = 1 / freeSize S := by
  let : MeasurableSpace (P ≃ V) := ⊤
  have : IsProbabilityMeasure (given (prescription (insert p S) (force p u τ))) :=
    given_probability (prescription_nonempty _ _)
  simpa using given_step hp hu Set.univ

theorem given_used (hp : p ∉ S) (hu : u ∈ S.image τ) :
    (given (prescription S τ)).real {σ | σ p = u} = 0 :=
  given_zero_on (prescription_nonempty _ _)
    fun _ hσ he => unused_value hp hσ ((show _ = u from he).symm ▸ hu)

theorem given_two (hp : p ∉ S) (hr : r ∉ S) (hne : p ≠ r)
    (hu : u ∉ S.image τ) (hv : v ∉ S.image τ) (huv : u ≠ v) :
    (given (prescription S τ)).real {σ | σ p = u ∧ σ r = v} =
      1 / (freeSize S * (freeSize S - 1)) := by
  have hr' : r ∉ insert p S := by simp [hr, hne.symm]
  have hv' : v ∉ (insert p S).image (force p u τ) := by
    intro h
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact huv ((force_apply _ _ _).symm.trans he)
    · exact hv (Finset.mem_image.mpr ⟨x,hx,
        (mem_prescription.mp (force_preserves hp hu (reference_mem S τ)) x hx).symm.trans he⟩)
  have hm : freeSize (insert p S) = freeSize S - 1 := by
    rw [freeSize, freeSize, Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]
  exact (given_step hp hu {σ | σ r = v}).trans (by
    rw [given_one hr' hv', hm, div_div, mul_comm])

theorem given_two_impossible (hp : p ∉ S) (hr : r ∉ S) (hne : p ≠ r)
    (h : u ∈ S.image τ ∨ v ∈ S.image τ ∨ u = v) :
    (given (prescription S τ)).real {σ | σ p = u ∧ σ r = v} = 0 := by
  apply given_zero_on (prescription_nonempty _ _)
  intro σ hσ
  rintro ⟨rfl, rfl⟩
  exact h.elim (unused_value hp hσ) fun ht =>
    ht.elim (unused_value hr hσ) (σ.injective.ne hne)

theorem given_set (τ : P ≃ V) (hp : p ∉ S) (Z : Finset V) :
    (given (prescription S τ)).real {σ | σ p ∈ Z} =
      ((Z \ S.image τ).card : ℝ) / freeSize S := by
  let W := Z \ S.image τ
  have he : (given (prescription S τ)).real {σ | σ p ∈ Z} =
      (given (prescription S τ)).real {σ | σ p ∈ W} := by
    apply given_congr_on (prescription_nonempty _ _)
    intro σ hσ
    simp only [Set.mem_ofPred_eq, W, Finset.mem_sdiff, not_false_eq_true, unused_value hp hσ, and_true]
  rw [he, given_preimage (prescription_nonempty _ _) (fun σ => σ p) W,
    Finset.sum_congr rfl (fun _ h => given_one hp (Finset.mem_sdiff.mp h).2),
    Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

theorem given_set_le (τ : P ≃ V) (hp : p ∉ S) (Z : Finset V) :
    (given (prescription S τ)).real {σ | σ p ∈ Z} ≤ (Z.card : ℝ) / freeSize S := by
  rw [given_set τ hp]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
    (freeSize_pos hp).le

def orderedPairs (R : V → V → Prop) : Finset (V × V) :=
  Finset.univ.filter fun z => R z.1 z.2

def partners (R : V → V → Prop) (u : V) : Finset V := Finset.univ.filter (R u)

theorem given_relation_free (τ : P ≃ V) (hp : p ∉ S) (hr : r ∉ S) (hne : p ≠ r)
    (R : V → V → Prop) :
    (given (prescription S τ)).real {σ | R (σ p) (σ r)} ≤
      ((orderedPairs R).card : ℝ) / (freeSize S * (freeSize S - 1)) := by
  let f := fun σ : P ≃ V => (σ p, σ r)
  have he : {σ : P ≃ V | R (σ p) (σ r)} = {σ | f σ ∈ orderedPairs R} := by
    ext σ
    simp [f, orderedPairs]
  rw [he, given_preimage (prescription_nonempty _ _)]
  have hm := freeSize_two hp hr hne
  have hn : 0 ≤ 1 / (freeSize S * (freeSize S - 1)) :=
    div_nonneg zero_le_one (mul_nonneg (freeSize_pos hp).le (by linarith))
  calc
    _ ≤ ∑ _z ∈ orderedPairs R, 1 / (freeSize S * (freeSize S - 1)) := by
      apply Finset.sum_le_sum
      rintro ⟨u,v⟩ _
      simp only [f, Prod.mk.injEq]
      by_cases h : u ∈ S.image τ ∨ v ∈ S.image τ ∨ u = v
      · exact (given_two_impossible hp hr hne h).trans_le hn
      · push Not at h
        exact (given_two hp hr hne h.1 h.2.1 h.2.2).le
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

theorem given_relation_mixed (τ : P ≃ V) (hp : p ∈ S) (hr : r ∉ S)
    {R : V → V → Prop} {D : ℝ} (hd : ∀ v, ((partners R v).card : ℝ) ≤ D) :
    (given (prescription S τ)).real {σ | R (σ p) (σ r)} ≤ D / freeSize S := by
  apply le_trans _ (div_le_div_of_nonneg_right (hd (τ p)) (freeSize_pos hr).le)
  apply le_trans _ (given_set_le τ hr _)
  apply given_mono_on (prescription_nonempty _ _)
  intro σ hσ h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_prescription.mp hσ p hp) ▸
    (show R (σ p) (σ r) from h)⟩

theorem given_relation_diag (S : Finset P) (τ : P ≃ V) (p : P)
    {R : V → V → Prop} (h : ∀ x, ¬ R x x) :
    (given (prescription S τ)).real {σ | R (σ p) (σ p)} = 0 :=
  given_zero_on (prescription_nonempty _ _) fun σ _ => h (σ p)

end Papers.Shared.PermutationStats
