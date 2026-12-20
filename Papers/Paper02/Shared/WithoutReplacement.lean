module

public import Papers.Shared.Probability.ConditionalMarginals
public import Papers.Shared.Probability.ExposeValue
public import Papers.Shared.Probability.UniformCoordinates
public import Papers.Paper02.Shared.ProductLaw
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Papers.Paper02.Trials

open scoped Classical
open Papers.Shared.Draws Papers.Shared.PermutationStats

variable {I V : Type} [Fintype V] {m : ℕ} {p : ℝ}

/-- Successive draws from a permutation, with position-dependent allowed sets. -/
theorem without_replacement (a : I ↪ V) (Z : I → Finset V) (hp : 0 ≤ p)
    (hZ : ∀ i, ((Z i).card:ℝ) ≤ p*((Fintype.card V:ℝ)-m))
    (T : Finset I) (S : Finset V) (τ : Equiv.Perm V) (hm : S.card+T.card ≤ m)
    (hs : ∀ i ∈ T, a i ∉ S) :
    (given (prescription S τ)).real {σ | ∀ i ∈ T, σ (a i) ∈ Z i} ≤ p^T.card := by
  induction T using Finset.induction_on generalizing S τ with
  | empty =>
    rw [← mean_flag (prescription_nonempty ..)]
    simp [flag,mean_eq_sum_div (prescription_nonempty ..),
      div_self (prescription_pos ..).ne']
  | @insert i T hi ih =>
    have h := hs i (Finset.mem_insert_self ..)
    have ha := freeSize_pos h
    have h' : ((Z i).card:ℝ) ≤ p*freeSize S := (hZ i).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.mpr (by omega : S.card ≤ m)) _) hp)
    let U := {σ : Equiv.Perm V | ∀ j ∈ T, σ (a j) ∈ Z j}
    let E := fun v => {σ : Equiv.Perm V | σ (a i) = v ∧ σ ∈ U}
    have step (v) (_ : v ∈ Z i) : (given (prescription S τ)).real (E v) ≤ p^T.card/freeSize S := by
      by_cases hv : v ∈ S.image τ
      · rw [given_zero_on (prescription_nonempty ..) (fun σ hσ e =>
          unused_value h hσ (e.1.symm ▸ hv))]
        positivity
      rw [show E v = _ from rfl,given_step h hv U]
      apply div_le_div_of_nonneg_right _ ha.le
      apply ih
      · rw [Finset.card_insert_of_notMem h]
        rw [Finset.card_insert_of_notMem hi] at hm
        omega
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp [a.injective.eq_iff,hji,hs j (Finset.mem_insert_of_mem hj)]
    rw [Finset.card_insert_of_notMem hi,pow_succ]
    apply le_trans (given_union_bound (prescription_nonempty S τ) _ _ E ?_ step)
    · rw [← mul_div_assoc,div_le_iff₀ ha,mul_comm _ (p^T.card),mul_assoc]
      exact mul_le_mul_of_nonneg_left h' (pow_nonneg hp _)
    intro σ hσ
    exact ⟨σ (a i),hσ i (Finset.mem_insert_self ..),rfl,
      fun j hj => hσ j (Finset.mem_insert_of_mem hj)⟩

theorem permission_probability [Fintype I] (a : I ↪ V) (Z : I → Finset V) (hp : 0 ≤ p)
    (hZ : ∀ i, ((Z i).card:ℝ) ≤ p*((Fintype.card V:ℝ)-Fintype.card I)) :
    (equip (Equiv.Perm V)).prob (fun σ => ∀ i, σ (a i) ∈ Z i) ≤ p ^ Fintype.card I := by
  have e := without_replacement a Z hp hZ Finset.univ ∅ (Equiv.refl V) (by simp) (by simp)
  rw [← mean_flag (prescription_nonempty ..),mean_eq_sum_div (prescription_nonempty ..),
    prescription_empty] at e
  rw [Law.prob,equip_avg]
  simpa only [Finset.mem_univ,forall_true_left,Finset.card_univ] using e

theorem independent_all {α : Type} [Fintype α] [Fintype I] [DecidableEq I]
    (D : I → Law α) (E : I → α → Prop) :
    (joint D).prob (fun ω => ∀ i, E i (ω i)) = ∏ i, (D i).prob (E i) := by
  simp only [Law.prob]
  rw [← product_mean D (fun i a => flag (E i a))]
  apply Law.avg_congr
  intro ω _
  by_cases h : ∀ i, E i (ω i)
  · rw [Finset.prod_eq_one (fun i _ => by simp [flag,h i])]
    simp [flag,h]
  rw [flag,ite_eq_right h]
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [flag,hi])).symm

theorem avoid_cover {Ω : Type} [Fintype Ω] [Fintype I] (p : Law Ω) (E : I → Ω → Prop)
    {a : ℝ} (he : ∀ i, p.prob (E i) ≤ a) (ha : Fintype.card I*a < 1) :
    ∃ ω, ∀ i, ¬ E i ω := by
  by_contra! h
  have h₁ := p.prob_of_all (E := fun ω => ∃ i ∈ Finset.univ, E i ω)
    (fun ω _ => by simpa using h ω)
  have h₂ := (p.prob_exists Finset.univ E).trans (Finset.sum_le_sum (fun i _ => he i))
  rw [h₁,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at h₂
  exact ha.not_ge h₂

end Papers.Paper02.Trials
