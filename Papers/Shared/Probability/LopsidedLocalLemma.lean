module

public import Papers.Shared.Probability.EventAvoidance
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Papers.Shared

open MeasureTheory ProbabilityTheory
open scoped Classical

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Only positive-probability avoidance of nonneighbors is conditioned on. -/
def LopsidedCondition (μ : Measure Ω) (E : ι → Set Ω) (G : SimpleGraph ι) (p : ι → ℝ) : Prop :=
  ∀ (i : ι) (S : Finset ι), i ∉ S → (∀ j ∈ S, ¬ G.Adj i j) →
    0 < μ.real (avoidEvents E S) → (cond μ (avoidEvents E S)).real (E i) ≤ p i

/-- The denominator-free condition includes null avoidance events. -/
def LopsidedProductBound (μ : Measure Ω) (E : ι → Set Ω) (G : SimpleGraph ι)
    (p : ι → ℝ) : Prop :=
  ∀ (i : ι) (S : Finset ι), i ∉ S → (∀ j ∈ S, ¬ G.Adj i j) →
    μ.real (E i ∩ avoidEvents E S) ≤ p i * μ.real (avoidEvents E S)

variable {μ : Measure Ω} {E : ι → Set Ω} {G : SimpleGraph ι} {p : ι → ℝ}

theorem lopsidedCondition_iff_productBound [IsFiniteMeasure μ]
    (hE : ∀ i, MeasurableSet (E i)) :
    LopsidedCondition μ E G p ↔ LopsidedProductBound μ E G p := by
  unfold LopsidedCondition LopsidedProductBound
  simp only [cond_real_le_iff_inter_le (measurableSet_avoidEvents hE _)]

variable [IsProbabilityMeasure μ]

theorem LopsidedProductBound.prob_le (h : LopsidedProductBound μ E G p) (i : ι) :
    μ.real (E i) ≤ p i := by
  simpa [avoidEvents_empty] using h i ∅ (by simp) (by simp)

theorem LopsidedProductBound.nonneg (h : LopsidedProductBound μ E G p) (i : ι) : 0 ≤ p i :=
  measureReal_nonneg.trans (h.prob_le i)

variable [Fintype ι]

/-- Remove the neighboring indices from S. The lost mass is at most half of the
    probability of avoiding the remaining indices T. -/
theorem avoidance_le_twice_of_intersection_bounds {S T : Finset ι} {i : ι}
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j ∈ G.neighborFinset i, p j ≤ 1 / 4)
    (hu : S \ T ⊆ G.neighborFinset i)
    (hi : ∀ j ∈ S \ T, μ.real (E j ∩ avoidEvents E T) ≤
      2 * p j * μ.real (avoidEvents E T)) :
    μ.real (avoidEvents E T) ≤ 2 * μ.real (avoidEvents E S) := by
  have hs : ∑ j ∈ S \ T, p j ≤ 1 / 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hu (fun j _ _ => hp j)).trans hsum
  have hmass : ∑ j ∈ S \ T, μ.real (E j ∩ avoidEvents E T) ≤
      1 / 2 * μ.real (avoidEvents E T) := by
    calc
      _ ≤ ∑ j ∈ S \ T, 2 * p j * μ.real (avoidEvents E T) := Finset.sum_le_sum hi
      _ = 2 * (∑ j ∈ S \ T, p j) * μ.real (avoidEvents E T) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hs]) measureReal_nonneg
  linarith only [measureReal_avoidEvents_union_bound μ E T S, hmass]

/-- Strong induction on the avoidance set, with the event index generalized. -/
theorem lopsided_avoidance_intersection_bound (h : LopsidedProductBound μ E G p)
    (hsum : ∀ i, ∑ j ∈ G.neighborFinset i, p j ≤ 1 / 4)
    (i : ι) (S : Finset ι) (hi : i ∉ S) :
    μ.real (E i ∩ avoidEvents E S) ≤ 2 * p i * μ.real (avoidEvents E S) := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    let T := S.filter fun j => ¬ G.Adj i j
    have hsub : T ⊆ S := Finset.filter_subset _ _
    have hnon : ∀ j ∈ T, ¬ G.Adj i j := fun _ hj => (Finset.mem_filter.mp hj).2
    have hsmall := h i T (fun hit => hi (hsub hit)) hnon
    have hmass : μ.real (avoidEvents E T) ≤ 2 * μ.real (avoidEvents E S) := by
      by_cases heq : T = S
      · rw [heq]
        exact le_mul_of_one_le_left measureReal_nonneg (by norm_num)
      have ht : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩
      have hu : S \ T ⊆ G.neighborFinset i := by
        intro j hj
        obtain ⟨hjs, hjt⟩ := Finset.mem_sdiff.mp hj
        exact (G.mem_neighborFinset i j).mpr
          (Classical.byContradiction fun hn => hjt (Finset.mem_filter.mpr ⟨hjs, hn⟩))
      exact avoidance_le_twice_of_intersection_bounds h.nonneg (hsum i) hu
        (fun j hj => ih T ht j (Finset.mem_sdiff.mp hj).2)
    calc
      _ ≤ μ.real (E i ∩ avoidEvents E T) :=
        measureReal_inter_avoidEvents_antitone μ E i hsub
      _ ≤ p i * μ.real (avoidEvents E T) := hsmall
      _ ≤ p i * (2 * μ.real (avoidEvents E S)) :=
        mul_le_mul_of_nonneg_left hmass (h.nonneg i)
      _ = _ := by ring

/-- The conditional conclusion of the induction whenever the denominator is positive. -/
theorem lopsided_conditional_bound (hE : ∀ i, MeasurableSet (E i))
    (h : LopsidedCondition μ E G p) (hsum : ∀ i, ∑ j ∈ G.neighborFinset i, p j ≤ 1 / 4)
    (i : ι) (S : Finset ι) (hi : i ∉ S) (hS : 0 < μ.real (avoidEvents E S)) :
    (cond μ (avoidEvents E S)).real (E i) ≤ 2 * p i :=
  (cond_real_le_iff_inter_le (measurableSet_avoidEvents hE S) _).mpr
    (lopsided_avoidance_intersection_bound ((lopsidedCondition_iff_productBound hE).mp h)
      hsum i S hi) hS

theorem lopsided_avoidance_step [DecidableEq ι] (hE : ∀ i, MeasurableSet (E i))
    (h : LopsidedProductBound μ E G p) (hsum : ∀ i, ∑ j ∈ G.neighborFinset i, p j ≤ 1 / 4)
    (i : ι) (S : Finset ι) (hi : i ∉ S) :
    (1 - 2 * p i) * μ.real (avoidEvents E S) ≤ μ.real (avoidEvents E (insert i S)) := by
  have hx := lopsided_avoidance_intersection_bound h hsum i S hi
  linarith only [hx, measureReal_avoidEvents_split (μ := μ) (hE i) S]

theorem lopsided_avoidance_half_step [DecidableEq ι] (hE : ∀ i, MeasurableSet (E i))
    (h : LopsidedProductBound μ E G p) (hp : ∀ i, p i ≤ 1 / 4)
    (hsum : ∀ i, ∑ j ∈ G.neighborFinset i, p j ≤ 1 / 4)
    (i : ι) (S : Finset ι) (hi : i ∉ S) :
    1 / 2 * μ.real (avoidEvents E S) ≤ μ.real (avoidEvents E (insert i S)) :=
  (mul_le_mul_of_nonneg_right (by linarith only [hp i] : (1 : ℝ) / 2 ≤ 1 - 2 * p i)
    measureReal_nonneg).trans (lopsided_avoidance_step hE h hsum i S hi)

/-- Retain each individual factor instead of replacing all of them by one half. -/
theorem lopsided_avoidance_product_bound (hE : ∀ i, MeasurableSet (E i))
    (h : LopsidedProductBound μ E G p) (hp : ∀ i, p i ≤ 1 / 4)
    (hsum : ∀ i, ∑ j ∈ G.neighborFinset i, p j ≤ 1 / 4) (S : Finset ι) :
    ∏ i ∈ S, (1 - 2 * p i) ≤ μ.real (avoidEvents E S) := by
  induction S using Finset.induction_on with
  | empty => simp [avoidEvents_empty]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    exact (mul_le_mul_of_nonneg_left ih (by linarith only [hp i] : 0 ≤ 1 - 2 * p i)).trans
      (lopsided_avoidance_step hE h hsum i S hi)

theorem lopsided_avoidance_lower_bound (hE : ∀ i, MeasurableSet (E i))
    (h : LopsidedProductBound μ E G p) (hp : ∀ i, p i ≤ 1 / 4)
    (hsum : ∀ i, ∑ j ∈ G.neighborFinset i, p j ≤ 1 / 4) (S : Finset ι) :
    (1 / 2 : ℝ) ^ S.card ≤ μ.real (avoidEvents E S) := by
  induction S using Finset.induction_on with
  | empty => simp [avoidEvents_empty]
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
      (lopsided_avoidance_half_step hE h hp hsum i S hi)

theorem lopsided_local_lemma (hE : ∀ i, MeasurableSet (E i))
    (h : LopsidedCondition μ E G p) (hp : ∀ i, p i ≤ 1 / 4)
    (hsum : ∀ i, ∑ j ∈ G.neighborFinset i, p j ≤ 1 / 4) :
    0 < μ.real (avoidEvents E Finset.univ) := by
  have hx := (lopsidedCondition_iff_productBound hE).mp h
  exact lt_of_lt_of_le (by positivity) (lopsided_avoidance_lower_bound hE hx hp hsum Finset.univ)

theorem exists_avoiding_all (hE : ∀ i, MeasurableSet (E i))
    (h : LopsidedCondition μ E G p) (hp : ∀ i, p i ≤ 1 / 4)
    (hsum : ∀ i, ∑ j ∈ G.neighborFinset i, p j ≤ 1 / 4) :
    ∃ ω, ∀ i, ω ∉ E i := by
  have hpos := lopsided_local_lemma hE h hp hsum
  have hn : (avoidEvents E Finset.univ).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he, measureReal_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨ω, hω⟩ := hn
  exact ⟨ω, fun i => hω i (Finset.mem_univ _)⟩

end Papers.Shared
