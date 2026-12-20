module

public import Papers.Paper02.Shared.Asymmetric
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Papers.Paper02.Trials

open scoped Classical
open Papers.Shared.Draws Papers.Shared.PermutationStats

variable {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]
  (p : ∀ i, Law (A i)) {S T : Finset I} {i : I}
  {f g : (∀ i, A i) → ℝ}

open Papers.Shared
variable {J : Type*} {R : J → Finset I} {E : J → (∀ i, A i) → Prop} {μ : J → ℝ}

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
theorem Reads.flag {F : (∀ i, A i) → Prop} (hf : Reads S F) :
    Reads S (fun w => PermutationStats.flag (F w)) :=
  fun x y h => congrArg _ (hf x y h)

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem reads_avoid (hr : ∀ j, Reads (R j) (E j)) (U : Finset J) :
    Reads (U.biUnion R) (avoid E U) := by
  intro x y hxy
  unfold avoid
  exact propext <| forall_congr' fun j => forall_congr' fun hj => not_congr (Iff.of_eq
    (hr j x y fun i hi => hxy i (Finset.mem_biUnion.mpr ⟨j,hj,hi⟩)))

theorem avoid_mean (hr : ∀ j, Reads (R j) (E j)) {U : Finset J}
    (h : ∀ j ∈ U, Disjoint S (R j)) (hf : Reads S f) :
    (joint p).avg (fun w => flag (avoid E U w) * f w) =
      (joint p).prob (avoid E U) * (joint p).avg f := by
  apply Reads.independent p (reads_avoid hr U).flag hf
  apply Finset.disjoint_right.mpr
  intro i hi hu
  obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hu
  exact Finset.disjoint_left.mp (h j hj) hi hij

variable [Fintype J]

def near (R : J → Finset I) (S : Finset I) := Finset.univ.filter fun j => ¬Disjoint S (R j)

def loadAt (R : J → Finset I) (μ : J → ℝ) (S : Finset I) := ∑ j ∈ near R S, μ j

def adjacent (R : J → Finset I) (j : J) := (resourceGraph R).neighborFinset j

omit [Fintype I] in
theorem mem_near {j : J} : j ∈ near R S ↔ ¬Disjoint S (R j) := by simp [near]

omit [Fintype I] [DecidableEq I] in
theorem mem_adjacent {j k : J} : k ∈ adjacent R j ↔ j ≠ k ∧ ¬Disjoint (R j) (R k) := by
  rw [adjacent,SimpleGraph.mem_neighborFinset,resourceGraph_adj,Finset.not_disjoint_iff]

omit [Fintype I] in
theorem loadAt_sum (R : J → Finset I) (μ : J → ℝ) (S : Finset I) :
    loadAt R μ S = ∑ j, flag (¬ Disjoint S (R j)) * μ j := by
  simp only [loadAt,near,Finset.sum_filter,flag,ite_mul,one_mul,zero_mul]

omit [Fintype I] in
theorem product_lower (hm : ∀ j, μ j ∈ Set.Icc (0:ℝ) (1/2)) (j : J) :
    Real.exp (-2 * loadAt R μ (R j)) ≤ ∏ k ∈ adjacent R j, (1-μ k) := by
  have h : ∑ k ∈ adjacent R j, μ k ≤ loadAt R μ (R j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun _ hk => mem_near.mpr (mem_adjacent.mp hk).2)
      (fun i _ _ => (hm i).1)
  apply le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by norm_num : (-2:ℝ) ≤ 0)))
  rw [Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun k _ => (Real.exp_pos _).le)
  intro k _
  obtain ⟨h₁,h₂⟩ := hm k
  rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith : 0 ≤ 1-μ k))
  nlinarith only [h₁,h₂]

theorem criterion_of_support (hr : ∀ j, Reads (R j) (E j))
    (hm : ∀ j, μ j ∈ Set.Ico (0:ℝ) 1)
    (hb : ∀ j, (joint p).prob (E j) ≤ μ j * ∏ k ∈ adjacent R j, (1-μ k)) :
    Criterion (joint p) E (adjacent R) μ := by
  refine ⟨hm,fun j U hj hd => ?_,hb⟩
  have hh (k) (hk : k ∈ U) : Disjoint (R j) (R k) := by
    by_contra hn
    exact Finset.disjoint_right.mp hd hk
      (mem_adjacent.mpr ⟨fun he => hj (he.symm ▸ hk),hn⟩)
  rw [show (fun w => E j w ∧ avoid E U w) = fun w => avoid E U w ∧ E j w by
    ext; exact and_comm,prob_and,avoid_mean p hr hh (hr j).flag,mul_comm]
  exact le_rfl

theorem criterion_of_load (hr : ∀ j, Reads (R j) (E j))
    (hm : ∀ j, μ j ∈ Set.Icc (0:ℝ) (1/2))
    (hb : ∀ j, (joint p).prob (E j) ≤ μ j * Real.exp (-2*loadAt R μ (R j))) :
    Criterion (joint p) E (adjacent R) μ :=
  criterion_of_support p hr (fun j => ⟨(hm j).1,(hm j).2.trans_lt (by norm_num)⟩)
    (fun j => (hb j).trans (mul_le_mul_of_nonneg_left (product_lower hm j) (hm j).1))

variable [DecidableEq J]

/-- The local change bound uses the weight of *all* bad events touching the observed
coordinates, independently of the probability of global avoidance. -/
theorem local_change (hr : ∀ j, Reads (R j) (E j))
    (hc : Criterion (joint p) E (adjacent R) μ)
    (hf : Reads S f) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ w, |f w| ≤ B) :
    |((joint p).after (avoid E Finset.univ) (hc.pos _)).avg f - (joint p).avg f| ≤
      2*B*loadAt R μ S := by
  let U := Finset.univ \ near R S
  have hU (j) (hj : j ∈ U) : Disjoint S (R j) :=
    Classical.byContradiction fun h => (Finset.mem_sdiff.mp hj).2 (mem_near.mpr h)
  have hr' : ((joint p).after (avoid E U) (hc.pos U)).avg f = (joint p).avg f := by
    rw [after_avg,avoid_mean p hr hU hf,mul_comm,mul_div_cancel_right₀ _ (hc.pos U).ne']
  have h := conditional_change (joint p) (fun _ a j _ => a j (Finset.mem_univ _))
    (hc.pos Finset.univ) (hc.pos U) hb
  rw [hr'] at h
  apply h.trans
  rw [div_le_iff₀ (hc.pos U),mul_assoc (2*B)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : Finset.univ \ U = near R S := by ext; simp [U]
  have hh := hc.local_failure Finset.univ U
  rw [he] at hh
  exact hh

end Papers.Paper02.Trials
