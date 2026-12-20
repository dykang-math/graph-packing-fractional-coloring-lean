module

public import Papers.Shared.Probability.CoinLaw

@[expose] public section

noncomputable section

namespace Papers.Shared.Coins

open scoped Classical

open MeasureTheory PermutationStats

variable {I : Type*} [Fintype I] (p : Bias I)
  {f g : (I → Bool) → ℝ}

theorem Bias.avg_add (f g : (I → Bool) → ℝ) :
    p.avg (fun ω => f ω + g ω) = p.avg f + p.avg g := by
  simp only [Bias.avg,add_mul,Finset.sum_add_distrib]

theorem Bias.avg_sub (f g : (I → Bool) → ℝ) :
    p.avg (fun ω => f ω - g ω) = p.avg f - p.avg g := by
  simp only [Bias.avg,sub_mul,Finset.sum_sub_distrib]

theorem Bias.avg_mul (a : ℝ) (f : (I → Bool) → ℝ) :
    p.avg (fun ω => a * f ω) = a * p.avg f := by
  simp only [Bias.avg,mul_assoc,Finset.mul_sum]

theorem Bias.avg_mul_right (a : ℝ) (f : (I → Bool) → ℝ) :
    p.avg (fun ω => f ω * a) = p.avg f * a := by
  simpa only [mul_comm a] using p.avg_mul a f

theorem Bias.avg_sum {J : Type*} (S : Finset J) (u : J → (I → Bool) → ℝ) :
    p.avg (fun ω => ∑ j ∈ S, u j ω) = ∑ j ∈ S, p.avg (u j) := by
  simp only [Bias.avg,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem Bias.avg_const (c : ℝ) : p.avg (fun _ => c) = c := by
  rw [Bias.avg,← Finset.mul_sum, p.total, mul_one]

theorem Bias.avg_mono (h : ∀ ω, f ω ≤ g ω) : p.avg f ≤ p.avg g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_right (h ω) (p.mass_nonneg ω)

theorem Bias.avg_nonneg (h : ∀ ω, 0 ≤ f ω) : 0 ≤ p.avg f :=
  (p.avg_const 0).symm.le.trans (p.avg_mono h)

theorem Bias.abs_avg (f : (I → Bool) → ℝ) :
    |p.avg f| ≤ p.avg (fun ω => |f ω|) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun ω _ => by rw [abs_mul,abs_of_nonneg (p.mass_nonneg ω)]

theorem Bias.abs_avg_sub (f g : (I → Bool) → ℝ) :
    |p.avg f - p.avg g| ≤ p.avg (fun ω => |f ω - g ω|) :=
  (congrArg abs (p.avg_sub f g)).symm.le.trans (p.abs_avg _)

theorem Bias.avg_congr (h : ∀ ω, f ω = g ω) : p.avg f = p.avg g :=
  congrArg p.avg (funext h)

theorem Bias.avg_le_const {c : ℝ} (h : ∀ ω, f ω ≤ c) : p.avg f ≤ c :=
  (p.avg_mono h).trans_eq (p.avg_const c)

/-- Integrating a product of coordinate functions does not require
strictly positive point probabilities. -/
theorem Bias.avg_product (f : I → Bool → ℝ) :
    p.avg (fun ω => ∏ i, f i (ω i)) =
      ∏ i, (f i true * p.prob i + f i false * (1 - p.prob i)) := by
  have he := Fintype.prod_sum (fun i b => f i b * p.bit i b)
  simp only [Fintype.sum_bool,Finset.prod_mul_distrib,Bias.bit,ite_true,Bool.false_eq_true,
    ite_false] at he
  exact he.symm

end Papers.Shared.Coins
