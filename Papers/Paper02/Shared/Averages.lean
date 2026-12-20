module

public import Papers.Shared.Probability.LawMixture
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Papers.Paper02.Trials

open scoped Classical
open Papers.Shared.Draws Papers.Shared.PermutationStats

variable {Ω : Type*} [Fintype Ω] (p : Law Ω) {f g : Ω → ℝ} {E F : Ω → Prop} {B : ℝ}

theorem mul_right (c : ℝ) (u : Ω → ℝ) :
    p.avg (fun x => u x * c) = p.avg u * c := by
  simp only [Law.avg,Finset.sum_mul,mul_right_comm]

theorem abs_avg (f : Ω → ℝ) : |p.avg f| ≤ p.avg fun x => |f x| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i _ => le_of_eq (by rw [abs_mul,abs_of_nonneg (p.nonneg i)])

theorem abs_diff (f g : Ω → ℝ) :
    |p.avg f - p.avg g| ≤ p.avg (fun i => |f i - g i|) := by
  rw [← p.avg_sub]
  exact abs_avg p _

theorem avg_le (h : ∀ x, 0 < p.mass x → f x ≤ B) : p.avg f ≤ B :=
  (p.avg_mono h).trans_eq (p.avg_const B)

theorem avg_abs_le (h : ∀ x, 0 < p.mass x → |f x| ≤ B) : |p.avg f| ≤ B :=
  (abs_avg p f).trans (avg_le p h)

theorem avg_diff_le (h : ∀ x, 0 < p.mass x → |f x - g x| ≤ B) : |p.avg f - p.avg g| ≤ B :=
  (abs_diff p f g).trans (avg_le p h)

theorem prob_le_one (E : Ω → Prop) : p.prob E ≤ 1 :=
  avg_le p (f := fun x => flag (E x)) (fun _ _ => flag_le_one _)

theorem prob_and (E F : Ω → Prop) :
    p.prob (fun w => E w ∧ F w) = p.avg (fun w => flag (E w) * flag (F w)) := by
  apply p.avg_congr
  intro w _
  by_cases h : E w <;> simp [flag,h]

theorem prob_split (E F : Ω → Prop) :
    p.prob E = p.prob (fun w => E w ∧ F w) + p.prob (fun w => E w ∧ ¬ F w) := by
  rw [Law.prob,Law.prob,Law.prob,← p.avg_add]
  apply p.avg_congr
  intro w _
  by_cases h : F w <;> simp [flag,h]

theorem prob_not (E : Ω → Prop) :
    p.prob (fun w => ¬ E w) = 1 - p.prob E := by
  rw [Law.prob,Law.prob,← p.avg_const 1,← p.avg_sub]
  apply p.avg_congr
  intro w _
  by_cases h : E w <;> simp [flag,h]

theorem after_avg (hf : 0 < p.prob F) (f : Ω → ℝ) :
    (p.after F hf).avg f = p.avg (fun w => flag (F w) * f w) / p.prob F := by
  simp only [Law.avg,Law.after,div_eq_mul_inv,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem after_support {x : Ω} {hf : 0 < p.prob F} (h : 0 < (p.after F hf).mass x) :
    F x ∧ 0 < p.mass x := by
  have hh := (div_pos_iff_of_pos_right hf).mp h
  by_cases hx : F x
  · exact ⟨hx,by simpa [flag,hx] using hh⟩
  simp [flag,hx] at hh

theorem exists_pos : ∃ x, 0 < p.mass x := by
  by_contra! h
  have hz := Finset.sum_nonpos (s := Finset.univ) (fun x _ => h x)
  rw [p.total] at hz
  exact one_pos.not_ge hz

theorem exists_le_avg (f : Ω → ℝ) :
    ∃ x, 0 < p.mass x ∧ f x ≤ p.avg f := by
  by_contra! h
  have hh : p.avg (fun _ => p.avg f) < p.avg f := by
    apply Finset.sum_lt_sum
    · intro x _
      rcases (p.nonneg x).eq_or_lt with he|he
      · simp [← he]
      exact mul_le_mul_of_nonneg_right (h x he).le he.le
    obtain ⟨x,ht⟩ := exists_pos p
    exact ⟨x,Finset.mem_univ _,mul_lt_mul_of_pos_right (h x ht) ht⟩
  exact hh.ne (p.avg_const _)

/-- Conditional mean after restricting a larger event to a smaller one, for signed payoffs. -/
theorem conditional_change (h : ∀ x, E x → F x)
    (he : 0 < p.prob E) (hf : 0 < p.prob F) (hb : ∀ x, |f x| ≤ B) :
    |(p.after E he).avg f - (p.after F hf).avg f| ≤
      2*B*p.prob (fun x => F x ∧ ¬ E x) / p.prob F := by
  let a := (p.after E he).avg f
  have ha : |a| ≤ B := avg_abs_le _ (fun x _ => hb x)
  have hc : p.avg (fun x => flag (E x)*(f x-a)) = 0 := by
    simp only [mul_sub,p.avg_sub,mul_right p a]
    have hz := (div_eq_iff he.ne').mp (after_avg p he f).symm
    rw [hz]
    exact sub_eq_zero.mpr (mul_comm _ _)
  have hid : (p.after F hf).avg f - a =
      p.avg (fun x => flag (F x ∧ ¬ E x)*(f x-a)) / p.prob F := by
    conv_lhs => rw [← (p.after F hf).avg_const a,← Law.avg_sub,after_avg]
    rw [← zero_add
      (p.avg (fun x => flag (F x ∧ ¬ E x)*(f x-a))),← hc,← Law.avg_add]
    congr 1
    apply p.avg_congr
    intro x _
    by_cases hx : E x
    · simp [flag,hx,h x hx]
    simp [flag,hx]
  rw [abs_sub_comm,hid,abs_div,abs_of_pos hf]
  apply div_le_div_of_nonneg_right _ hf.le
  apply (abs_avg _ _).trans
  rw [Law.prob,← p.avg_mul]
  apply p.avg_mono
  intro x _
  by_cases hx : F x ∧ ¬ E x
  · simp only [flag,ite_eq_left hx,one_mul,mul_one]
    exact (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (hb x) ha)
  simp [flag,hx]

end Papers.Paper02.Trials
