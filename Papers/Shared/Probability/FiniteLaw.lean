module

public import Papers.Shared.Probability.WeightedPermutation

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical
/-- A finite law after any fixed history. Outcomes of mass zero remain available as indices. -/
structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ mass ω
  total : ∑ ω, mass ω = 1

open Papers.Shared.PermutationStats

variable {Ω V I : Type*} [Fintype Ω] {p : Law Ω} {E F : Ω → Prop} {f g : Ω → ℝ}

def Law.avg (p : Law Ω) (f : Ω → ℝ) := ∑ ω, f ω * p.mass ω

def Law.prob (p : Law Ω) (E : Ω → Prop) := p.avg (fun ω => flag (E ω))

def Law.cond (p : Law Ω) (E F : Ω → Prop) := p.prob (fun ω => E ω ∧ F ω) / p.prob F

theorem Law.avg_const (p : Law Ω) (a : ℝ) : p.avg (fun _ => a) = a := by
  rw [avg,← Finset.mul_sum,p.total,mul_one]

theorem Law.avg_mono (p : Law Ω) (h : ∀ ω, 0 < p.mass ω → f ω ≤ g ω) :
    p.avg f ≤ p.avg g := by
  refine Finset.sum_le_sum fun ω _ => ?_
  rcases (p.nonneg ω).eq_or_lt with hh|hh
  · simp [← hh]
  exact mul_le_mul_of_nonneg_right (h ω hh) hh.le

theorem Law.avg_add (p : Law Ω) (f g : Ω → ℝ) :
    p.avg (fun ω => f ω+g ω) = p.avg f + p.avg g := by
  simp only [avg,add_mul,Finset.sum_add_distrib]

theorem Law.avg_mul (p : Law Ω) (a : ℝ) (f : Ω → ℝ) :
    p.avg (fun ω => a*f ω) = a*p.avg f := by
  simp only [avg,mul_assoc,Finset.mul_sum]

theorem Law.avg_sum (p : Law Ω) (S : Finset I) (f : I → Ω → ℝ) :
    p.avg (fun ω => ∑ i ∈ S, f i ω) = ∑ i ∈ S, p.avg (f i) := by
  simp only [avg,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem Law.prob_sum (p : Law Ω) (E : Ω → Prop) :
    p.prob E = ∑ ω with E ω, p.mass ω := by
  simp only [prob,avg,flag,Finset.sum_filter,ite_mul,one_mul,zero_mul]

theorem Law.prob_nonneg (p : Law Ω) (E : Ω → Prop) : 0 ≤ p.prob E := by
  rw [prob_sum]
  exact Finset.sum_nonneg (fun ω _ => p.nonneg ω)

theorem Law.prob_mono (p : Law Ω) (h : ∀ ω, 0 < p.mass ω → E ω → F ω) :
    p.prob E ≤ p.prob F := by
  apply p.avg_mono
  intro ω hw
  by_cases he : E ω
  · simp [flag,he,h ω hw he]
  simpa [flag,he] using flag_nonneg (F ω)

theorem Law.prob_union (p : Law Ω) (E F : Ω → Prop) :
    p.prob (fun ω => E ω ∨ F ω) ≤ p.prob E + p.prob F := by
  rw [prob,prob,prob,← avg_add]
  apply p.avg_mono
  intro ω _
  by_cases he : E ω <;> by_cases hf : F ω <;> simp [flag,he,hf]

theorem Law.prob_exists (p : Law Ω) (S : Finset I) (E : I → Ω → Prop) :
    p.prob (fun ω => ∃ i ∈ S, E i ω) ≤ ∑ i ∈ S, p.prob (E i) := by
  simp only [prob]
  rw [← p.avg_sum S (fun i ω => flag (E i ω))]
  apply p.avg_mono
  intro ω _
  by_cases he : ∃ i ∈ S, E i ω
  · obtain ⟨i,hi,hf⟩ := he
    apply (flag_le_one _).trans
    exact (show (1:ℝ) = flag (E i ω) by simp [flag,hf]).trans_le
      (Finset.single_le_sum (f := fun j => flag (E j ω)) (fun _ _ => flag_nonneg _) hi)
  rw [show flag (∃ i ∈ S, E i ω) = 0 by simp [flag,he]]
  exact Finset.sum_nonneg (fun _ _ => flag_nonneg _)

theorem Law.markov (p : Law Ω) {a : ℝ} (hf : ∀ ω, 0 ≤ f ω)
    (he : ∀ ω, E ω → a ≤ f ω) : a*p.prob E ≤ p.avg f := by
  rw [prob,← avg_mul]
  apply p.avg_mono
  intro ω _
  by_cases hh : E ω
  · simpa [flag,hh] using he ω hh
  simpa [flag,hh] using hf ω

end Papers.Shared.Draws
