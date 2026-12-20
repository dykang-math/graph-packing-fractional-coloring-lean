module

public import Papers.Paper02.Notices
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared.Draws Papers.Shared.PermutationStats Trials
variable {V W I : Type} {H : SimpleGraph V} {G : SimpleGraph W}
  {X Y : Finset V} {U : Finset W} {x y : V} {u v : W} {i k : I}
  {M n m d b : ℝ} {j : ℕ}

variable [Fintype I] [Fintype V] [Fintype W] {F : Board V W I} {S T : Finset I}

variable {A : I → Type} [∀ i, Fintype (A i)] {P : Draw A}
  {w : V → W → ℝ} {hat : (∀ i, A i) → V → W → ℝ} {Φ : ℝ → ℝ}


def conflictEvent (F : Board V W I) (P : Draw A) (ik : I × I) : Notice A :=
  if ik.1 ≠ ik.2 ∧ F.Conflict ik.1 ik.2 then
    ⟨{ik.1,ik.2}, fun ω => P.proposes ik.1 ω ∧ P.proposes ik.2 ω,
      2*(theta F.M*F.q ik.1)*(theta F.M*F.q ik.2)⟩
  else quiet A

theorem conflict_ok (hf : F.Valid) (ht : TrialsFor F P) (ik : I × I) :
    Admissible F P (conflictEvent F P ik) := by
  obtain ⟨i,k⟩ := ik
  unfold conflictEvent
  split
  case isFalse => exact quiet_ok hf _
  case isTrue h =>
    have hn : i ≠ k := h.1
    have hp (i : I) : 0 ≤ theta F.M * F.q i := mul_nonneg hf.large.th.le (hf.q0 _)
    have hu (i : I) : theta F.M * F.q i ≤ 1/2 :=
      (mul_le_of_le_one_right hf.large.th.le (hf.one i)).trans hf.large.th_le
    refine ⟨?_,⟨mul_nonneg (mul_nonneg (by norm_num) (hp i)) (hp k),?_⟩,1,le_rfl,
      .inl ⟨{F.row i,F.row k},?_,?_,?_⟩,?_,?_⟩
    · intro ω τ h
      change (P.yes i (ω i) ∧ P.yes k (ω k)) = (P.yes i (τ i) ∧ P.yes k (τ k))
      rw [h i (by simp),h k (by simp)]
    · change 2*(theta F.M*F.q i)*(theta F.M*F.q k) ≤ _
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hu i) (by norm_num : (0:ℝ) ≤ 2))
        (hu k) (hp k) (by norm_num)).trans (by norm_num)
    · exact Finset.insert_subset (hf.rx i) (Finset.singleton_subset_iff.mpr (hf.rx k))
    · have h2 : (({F.row i,F.row k} : Finset V).card:ℝ) ≤ 2 := by
        exact_mod_cast Finset.card_le_two
      linarith only [h2,hf.md,hf.large.one]
    · exact Finset.insert_subset (by simp) (Finset.singleton_subset_iff.mpr (by simp))
    · change F.weight {i,k} ≤ _
      rw [Board.weight,Finset.sum_pair hn]
      linarith only [hf.one i,hf.one k]
    · change P.dist.prob (fun ω => P.proposes i ω ∧ P.proposes k ω) ≤
        2*(theta F.M*F.q i)*(theta F.M*F.q k) * _
      rw [ht.prob_pair hn]
      linarith only [mul_le_mul_of_nonneg_left hf.large.price_floor (mul_nonneg (hp i) (hp k))]

omit [Fintype V] [Fintype W] in
theorem no_conflicts {ω} (h : ∀ ik, ¬ (conflictEvent F P ik).bad ω) :
    F.NoClash (P.chosen ω) := by
  intro i hi k hk hic
  by_contra he
  apply h (i,k)
  simpa only [conflictEvent,ite_eq_left (show i ≠ k ∧ F.Conflict i k from ⟨he,hic⟩)] using
    And.intro (Draw.mem_chosen.mp hi) (Draw.mem_chosen.mp hk)

def conflictCost (F : Board V W I) (S : Finset I) (i k : I) :=
  if i ∈ S then (if F.Conflict i k then F.q i * F.q k else 0) else 0

theorem conflictCost_sum (hf : F.Valid) (S : Finset I) :
    ∑ i, ∑ k, conflictCost F S i k ≤ F.weight S * (6 * F.M^2) := by
  unfold Board.weight
  rw [Finset.sum_mul,← Finset.sum_filter_of_ne (p := fun i => i ∈ S) (s := Finset.univ)]
  · rw [Finset.filter_mem_eq_inter,Finset.univ_inter]
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (hf.conflict_le i) (hf.q0 i)
    rw [Board.weight,Finset.sum_filter,Finset.mul_sum] at h
    simpa only [conflictCost,ite_eq_left hi,mul_ite,mul_zero] using h
  intro i _ hi
  by_contra he
  exact hi (by simp [conflictCost,he])

theorem conflict_cost (hf : F.Valid) (P : Draw A) (S : Finset I) (i k : I) :
    (conflictEvent F P (i,k)).cost S ≤
      2*theta F.M^2 * (conflictCost F S i k + conflictCost F S k i) := by
  have hz (i k) : 0 ≤ conflictCost F S i k := by
    unfold conflictCost; split_ifs <;> simp [mul_nonneg (hf.q0 _) (hf.q0 _)]
  have hp := mul_nonneg (show 0 ≤ 2*theta F.M^2 by positivity)
    (add_nonneg (hz i k) (hz k i))
  unfold conflictEvent
  split
  case isFalse => rw [quiet_cost]; exact hp
  case isTrue h =>
    have hh := h.2
    change F.Conflict i k at hh
    simp only [Notice.cost,flag]
    split
    case isFalse => rw [zero_mul]; exact hp
    case isTrue h' =>
      have h0 : F.q i * F.q k ≤ conflictCost F S i k + conflictCost F S k i := by
        obtain ⟨v,hv,hv'⟩ := Finset.not_disjoint_iff.mp h'
        simp only [Finset.mem_insert,Finset.mem_singleton] at hv'
        rcases hv' with rfl|rfl
        · exact (le_of_eq (by simp [conflictCost,hv,hh] : F.q _ * F.q _ =
            conflictCost F S _ _)).trans (le_add_of_nonneg_right (hz _ _))
        exact (le_of_eq (by simp [conflictCost,hv,hh.symm,mul_comm] : F.q _ * F.q _ =
            conflictCost F S _ _)).trans (le_add_of_nonneg_left (hz _ _))
      linarith only [mul_le_mul_of_nonneg_left h0 (show 0 ≤ 2*theta F.M^2 by positivity)]

theorem conflict_dues (hf : F.Valid) (P : Draw A) (S : Finset I) :
    dues (conflictEvent F P) S ≤ charge F.M (F.weight S) := by
  rw [dues,Fintype.sum_prod_type]
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ =>
    conflict_cost hf P S i k))).trans
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i k => conflictCost F S k i)]
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left (conflictCost_sum hf S) (sq_nonneg (theta F.M))]

end Papers.Paper02
