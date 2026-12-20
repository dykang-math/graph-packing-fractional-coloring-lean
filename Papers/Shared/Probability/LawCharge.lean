module

public import Papers.Shared.Probability.LawCondition

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical
open Papers.Shared.PermutationStats

variable {Ω V I : Type*} [Fintype Ω] {p : Law Ω} {E F : Ω → Prop} {f g : Ω → ℝ}

/-- A bounded conditional chance may be used against any nonnegative weight visible
from the same observation. No independence of the weight and the event is assumed. -/
theorem Law.charge [Fintype I] (p : Law Ω) (obs : Ω → I)
    (hf : ∀ ω, 0 ≤ f ω) (hc : ∀ ω ω', obs ω = obs ω' → f ω = f ω')
    {b : ℝ} (he : ∀ i, p.prob (fun ω => E ω ∧ obs ω = i) ≤ b*p.prob (fun ω => obs ω = i)) :
    p.avg (fun ω => f ω * flag (E ω)) ≤ b*p.avg f := by
  unfold avg
  rw [← Finset.sum_fiberwise Finset.univ obs,← Finset.sum_fiberwise Finset.univ obs
    (fun ω => f ω * p.mass ω),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let S := Finset.univ.filter fun ω => obs ω = i
  rcases S.eq_empty_or_nonempty with hs|⟨x,hx⟩
  · simp only [S] at hs
    rw [hs,Finset.sum_empty,Finset.sum_empty,mul_zero]
  have hh (ω) (hw : ω ∈ S) : f ω = f x :=
    hc ω x ((Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hx).2.symm)
  have hl : (∑ ω ∈ S, f ω * flag (E ω) * p.mass ω) =
      f x * p.prob (fun ω => E ω ∧ obs ω = i) := by
    have ht : p.prob (fun ω => E ω ∧ obs ω = i) = ∑ ω ∈ S, if E ω then p.mass ω else 0 := by
      rw [prob_sum,← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext; simp [S,and_comm]
    rw [ht,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω hw
    by_cases ha : E ω <;> simp [flag,ha,hh ω hw]
  have hr : (∑ ω ∈ S, f ω * p.mass ω) = f x * p.prob (fun ω => obs ω = i) := by
    rw [prob_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun ω hw => by rw [hh ω hw])
  rw [hl,hr,mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (he i) (hf x)

theorem Law.count_bound (p : Law Ω) (S : Finset I) (E : I → Ω → Prop) {a b : ℝ}
    (hb : ∀ i ∈ S, p.prob (E i) ≤ b) :
    a * p.prob (fun ω => a < ((S.filter fun i => E i ω).card : ℝ)) ≤ (S.card : ℝ)*b := by
  let f := fun ω => ∑ i ∈ S, flag (E i ω)
  have hf (ω) : f ω = ((S.filter fun i => E i ω).card : ℝ) := by
    unfold f flag
    exact Finset.sum_boole _ _
  apply (p.markov (f := f) (fun ω => Finset.sum_nonneg (fun _ _ => flag_nonneg _))
    (fun ω he => he.le.trans_eq (hf ω).symm)).trans
  rw [show f = fun ω => ∑ i ∈ S, flag (E i ω) from rfl,p.avg_sum S (fun i ω => flag (E i ω))]
  exact (Finset.sum_le_sum hb).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

end Papers.Shared.Draws
