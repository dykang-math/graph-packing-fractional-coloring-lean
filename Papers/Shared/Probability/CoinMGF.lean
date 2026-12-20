module

public import Papers.Shared.Probability.CoinReveal
public import Papers.Shared.Analysis.CoinExponential
public import Mathlib.Data.Finset.Max

@[expose] public section

noncomputable section

namespace Papers.Shared.Coins

open scoped Classical

open MeasureTheory PermutationStats

variable {I : Type*} [Fintype I] {p : Bias I}
  {f : (I → Bool) → ℝ} {ν : I → ℝ} {z : ℝ}

def Bias.mgfAt (p : Bias I) (f : (I → Bool) → ℝ) (z : ℝ) (S : Finset I) :=
  p.avg fun x => Real.exp (z * (p.expose f S x - p.avg f))

/-- Integrate out the next exposed bit, keeping the previously exposed data. -/
theorem mgf_step [DecidableEq I] {i : I} {S : Finset I} (hi : i ∉ S)
    (h : ∀ x, |p.expose f (insert i S) (pin i true x) -
      p.expose f (insert i S) (pin i false x)| ≤ ν i)
    (hz : |z| * ν i ≤ 1) :
    p.mgfAt f z (insert i S) ≤ Real.exp (z^2 * p.prob i * ν i^2) * p.mgfAt f z S := by
  unfold Bias.mgfAt
  rw [p.split_avg i, ← p.avg_mul,← p.avg_mul,← p.avg_add,← p.avg_mul]
  apply p.avg_mono
  intro x
  exact coin_step (p.nonneg i) (p.atMost i) (p.reveal f hi x) (h x) hz (p.avg f)

variable [LinearOrder I]

/-- Only a conditional mean difference is bounded. The raw statistic can
have a much larger sensitivity to changing a single bit. -/
def Differences (p : Bias I) (f : (I → Bool) → ℝ) (ν : I → ℝ) : Prop :=
  ∀ (i : I) (S : Finset I), (∀ k ∈ S, k < i) →
    ∀ x, |p.expose f (insert i S) (pin i true x) -
      p.expose f (insert i S) (pin i false x)| ≤ ν i

theorem Differences.mgfAt (h : Differences p f ν) (hz : ∀ i, |z| * ν i ≤ 1)
    (S : Finset I) :
    p.mgfAt f z S ≤ Real.exp (∑ i ∈ S, z^2 * p.prob i * ν i^2) := by
  induction S using Finset.induction_on_max with
  | empty =>
    simp only [Bias.mgfAt,p.expose_empty,sub_self,mul_zero,Real.exp_zero,p.avg_const,
      Finset.sum_empty,le_refl]
  | insert i S hs ih =>
    have hi : i ∉ S := fun hi => (lt_irrefl i) (hs i hi)
    rw [Finset.sum_insert hi,Real.exp_add]
    exact (mgf_step (p := p) (f := f) (ν := ν) (z := z) hi (h i S hs) (hz i)).trans
      (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)

theorem Differences.mgf (h : Differences p f ν) (hz : ∀ i, |z| * ν i ≤ 1) :
    p.avg (fun x => Real.exp (z * (f x - p.avg f))) ≤
      Real.exp (z^2 * ∑ i, p.prob i * ν i^2) := by
  simpa only [Bias.mgfAt,p.expose_all,Finset.mul_sum,← mul_assoc] using h.mgfAt hz Finset.univ

end Papers.Shared.Coins
