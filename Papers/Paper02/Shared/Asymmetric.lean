module

public import Papers.Paper02.Shared.Averages
public import Papers.Paper02.Shared.ProductLaw
public import Papers.Shared.Probability.ResourceGraph
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Papers.Paper02.Trials

open scoped Classical
open Papers.Shared Papers.Shared.Draws Papers.Shared.PermutationStats

variable {Ω J : Type*} [Fintype Ω] {q : Law Ω}
  {E : J → Ω → Prop} {μ : J → ℝ} {N : J → Finset J} {j : J} {S T : Finset J}

def avoid (E : J → Ω → Prop) (S : Finset J) (w : Ω) := ∀ j ∈ S, ¬ E j w

/-- No upper bound on the sum of weights of neighboring events is required. -/
structure Criterion (q : Law Ω) (E : J → Ω → Prop) (N : J → Finset J) (μ : J → ℝ) : Prop where
  range : ∀ j, μ j ∈ Set.Ico (0:ℝ) 1
  remote : ∀ j T, j ∉ T → Disjoint (N j) T →
    q.prob (fun w => E j w ∧ avoid E T w) ≤ q.prob (E j)*q.prob (avoid E T)
  bound : ∀ j, q.prob (E j) ≤ μ j * ∏ k ∈ N j, (1-μ k)

variable [DecidableEq J]

theorem avoid_step (h : q.prob (fun w => E j w ∧ avoid E S w) ≤ μ j*q.prob (avoid E S)) :
    (1-μ j)*q.prob (avoid E S) ≤ q.prob (avoid E (insert j S)) := by
  have ht := prob_split q (avoid E S) (E j)
  have hi : avoid E (insert j S) = fun w => avoid E S w ∧ ¬ E j w := by
    ext w
    simp [avoid,and_comm]
  rw [hi]
  rw [show (fun w => E j w ∧ avoid E S w) = fun w => avoid E S w ∧ E j w by
    ext; exact and_comm] at h
  linarith only [ht,h]

theorem avoid_extend (hμ : ∀ j, μ j ∈ Set.Ico (0:ℝ) 1)
    (ih : ∀ T ⊂ S, ∀ j, j ∉ T →
      q.prob (fun w => E j w ∧ avoid E T w) ≤ μ j*q.prob (avoid E T))
    (hT : T ⊆ S) :
    (∏ i ∈ S \ T, (1-μ i))*q.prob (avoid E T) ≤ q.prob (avoid E S) := by
  suffices hu : ∀ U : Finset J, U ⊆ S \ T →
      (∏ i ∈ U, (1-μ i))*q.prob (avoid E T) ≤ q.prob (avoid E (U ∪ T)) by
    simpa only [Finset.sdiff_union_of_subset hT] using hu (S \ T) (Finset.Subset.refl _)
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi h =>
    intro hsub
    have hs : U ⊆ S \ T := (Finset.subset_insert _ _).trans hsub
    obtain ⟨hiS,hiT⟩ := Finset.mem_sdiff.mp (hsub (Finset.mem_insert_self _ _))
    have hnot : i ∉ U ∪ T := by simp [hi,hiT]
    have hproper : U ∪ T ⊂ S := ⟨Finset.union_subset
      (hs.trans Finset.sdiff_subset) hT, fun hn => hnot (hn hiS)⟩
    rw [Finset.prod_insert hi,mul_assoc,Finset.insert_union]
    exact (mul_le_mul_of_nonneg_left (h hs) (sub_nonneg.mpr (hμ i).2.le)).trans
      (avoid_step (ih _ hproper i hnot))

theorem Criterion.inter (hc : Criterion q E N μ) (S : Finset J) (j : J) (hj : j ∉ S) :
    q.prob (fun w => E j w ∧ avoid E S w) ≤ μ j*q.prob (avoid E S) := by
  induction S using Finset.strongInductionOn generalizing j with
  | _ S ih =>
    let T := S \ N j
    have hT : T ⊆ S := Finset.sdiff_subset
    have hsub : S \ T ⊆ N j := by
      intro k hk
      obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hk
      exact Classical.byContradiction fun hn => ht (Finset.mem_sdiff.mpr ⟨hs,hn⟩)
    have hprod : ∏ k ∈ N j, (1-μ k) ≤ ∏ k ∈ S \ T, (1-μ k) :=
      Finset.prod_le_prod_of_subset_of_le_one₀ hsub
        (fun i _ => sub_nonneg.mpr (hc.range i).2.le)
        (fun i _ _ => sub_le_self _ (hc.range i).1)
    have he : (∏ k ∈ S \ T, (1-μ k))*q.prob (avoid E T) ≤ q.prob (avoid E S) :=
      avoid_extend hc.range ih hT
    calc
      _ ≤ q.prob (fun w => E j w ∧ avoid E T w) :=
        q.prob_mono fun _ _ a => ⟨a.1,fun i hi => a.2 i (hT hi)⟩
      _ ≤ q.prob (E j)*q.prob (avoid E T) :=
        hc.remote j T (fun ht => hj (hT ht)) Finset.disjoint_sdiff
      _ ≤ (μ j * ∏ k ∈ S \ T, (1-μ k))*q.prob (avoid E T) :=
        mul_le_mul_of_nonneg_right ((hc.bound j).trans
          (mul_le_mul_of_nonneg_left hprod (hc.range j).1)) (q.prob_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he (hc.range j).1

theorem Criterion.pos (hc : Criterion q E N μ) (S : Finset J) : 0 < q.prob (avoid E S) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [q.prob_of_all (E := avoid E ∅) (by simp [avoid])]
    exact one_pos
  | @insert j S hj ih =>
    exact (mul_pos (sub_pos.mpr (hc.range j).2) ih).trans_le (avoid_step (hc.inter S j hj))

theorem Criterion.cond (hc : Criterion q E N μ) (S : Finset J) (j : J) (hj : j ∉ S) :
    q.cond (E j) (avoid E S) ≤ μ j :=
  Law.joint_iff.mp (hc.inter S j hj) (hc.pos S)

theorem Criterion.local_failure (hc : Criterion q E N μ) (S T : Finset J) :
    q.prob (fun w => avoid E T w ∧ ¬ avoid E S w) ≤
      (∑ j ∈ S \ T, μ j) * q.prob (avoid E T) := by
  apply le_trans _ (le_trans (q.prob_exists (S \ T) (fun j w => E j w ∧ avoid E T w)) ?_)
  · refine q.prob_mono fun w _ hw => ?_
    have h := hw.2
    unfold avoid at h
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    exact ⟨i,Finset.mem_sdiff.mpr ⟨hi,fun ht => hw.1 i ht he⟩,he,hw.1⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => hc.inter T j (Finset.mem_sdiff.mp hj).2

end Papers.Paper02.Trials
