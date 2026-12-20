module

public import Papers.Shared.Probability.DrawCoordinates
public import Papers.Shared.Probability.WeightedPermutation
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Shared.Coins

open scoped Classical

open MeasureTheory PermutationStats

variable {I : Type*}

/-- Parameters are allowed to be zero or one. -/
structure Bias (I : Type*) where
  prob : I → ℝ
  nonneg : ∀ i, 0 ≤ prob i
  atMost : ∀ i, prob i ≤ 1

def Bias.bit (p : Bias I) (i : I) (b : Bool) := if b then p.prob i else 1 - p.prob i

def Bias.coin (p : Bias I) (i : I) : Measure Bool :=
  ENNReal.ofReal (p.prob i) • Measure.dirac true +
  ENNReal.ofReal (1 - p.prob i) • Measure.dirac false

variable (p : Bias I)

theorem Bias.coin_probability (i : I) : IsProbabilityMeasure (p.coin i) := by
  constructor
  simp only [Bias.coin,add_apply,smul_apply,smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one]
  rw [← ENNReal.ofReal_add (p.nonneg i) (sub_nonneg.mpr (p.atMost i))]
  simp

attribute [instance] Bias.coin_probability

theorem Bias.coin_real (i : I) (b : Bool) : (p.coin i).real {b} = p.bit i b := by
  cases b <;> simp [Measure.real,Bias.coin,Bias.bit,
    ENNReal.toReal_ofReal (p.nonneg i),ENNReal.toReal_ofReal (sub_nonneg.mpr (p.atMost i))]

theorem Bias.bit_nonneg (i : I) (b : Bool) : 0 ≤ p.bit i b :=
  (p.coin_real i b) ▸ measureReal_nonneg

variable [Fintype I]

def Bias.mass (p : Bias I) (ω : I → Bool) := ∏ i, p.bit i (ω i)

def Bias.law (p : Bias I) : Measure (I → Bool) := Measure.pi p.coin

theorem Bias.probability : IsProbabilityMeasure p.law := by
  unfold Bias.law
  infer_instance

attribute [instance] Bias.probability

theorem Bias.singleton (ω : I → Bool) : p.law.real {ω} = p.mass ω := by
  rw [Bias.law,Measure.real,Measure.pi_singleton,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl (fun i _ => p.coin_real i (ω i))

theorem Bias.mass_nonneg (ω : I → Bool) : 0 ≤ p.mass ω :=
  Finset.prod_nonneg (fun i _ => p.bit_nonneg i _)

theorem Bias.total : ∑ ω, p.mass ω = 1 := by
  simp only [← p.singleton,sum_measureReal_singleton,Finset.coe_univ,probReal_univ]

def Bias.avg (p : Bias I) (f : (I → Bool) → ℝ) := ∑ ω, f ω * p.mass ω

theorem Bias.avg_flag (E : (I → Bool) → Prop) :
    p.avg (fun ω => flag (E ω)) = p.law.real {ω | E ω} := by
  have he : {ω | E ω} = (↑(Finset.univ.filter E) : Set (I → Bool)) := by
    ext
    simp
  rw [he,← sum_measureReal_singleton,Finset.sum_filter]
  simp only [Bias.avg,flag,ite_mul,one_mul,zero_mul,p.singleton]

theorem Bias.proposal_prob (i : I) :
    p.avg (fun ω => flag (ω i = true)) = p.prob i := by
  rw [p.avg_flag]
  exact (Draws.coord_prob p.coin i (measurableSet_singleton true)).trans (p.coin_real i true)

end Papers.Shared.Coins
