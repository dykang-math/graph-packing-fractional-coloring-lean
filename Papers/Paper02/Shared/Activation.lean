module

public import Papers.Paper02.Shared.ProductLaw
public import Papers.Paper02.Shared.Averages
public import Papers.Shared.Analysis.CoinExponential
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Papers.Paper02.Trials

open scoped Classical
open Papers.Shared.Draws Papers.Shared.PermutationStats

variable {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]
  (p : ∀ i, Law (A i)) {S T : Finset I} {i : I}
  {f g : (∀ i, A i) → ℝ}

variable {β z : ℝ}

theorem one_step {Ω : Type*} [Fintype Ω] (q : Law Ω) (u : Ω → ℝ)
    (off : Ω) (hb : ∀ a, |u a-u off| ≤ β) (hz : |z| * β ≤ 1) (c : ℝ) :
    q.avg (fun a => Real.exp (z*(u a-c))) ≤
      Real.exp ((z*β)^2*q.prob (· ≠ off)) * Real.exp (z*(q.avg u-c)) := by
  let X := fun a => z*(u a - u off)
  have hX (a) : |X a| ≤ |z| * β := by
    unfold X
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb a) (abs_nonneg z)
  have hs (a) : X a ^ 2 ≤ (z*β)^2 * flag (a ≠ off) := by
    by_cases ha : a = off
    · simp [X,ha,flag]
    rw [flag,ite_eq_left ha,mul_one]
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hX a) 2
  have hu : q.avg (fun a => Real.exp (X a)) ≤
      Real.exp (z*(q.avg u - u off)+(z*β)^2*q.prob (· ≠ off)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    apply le_trans (q.avg_mono (g := fun a => 1+X a+(z*β)^2*flag (a ≠ off))
      (fun a _ => (Papers.Shared.Coins.exp_quadratic ((hX a).trans hz)).trans
        (add_le_add le_rfl (hs a))))
    rw [q.avg_add,q.avg_add,q.avg_const,q.avg_mul ((z*β)^2)]
    have he : q.avg X = z*(q.avg u-u off) := by
      unfold X
      rw [q.avg_mul,q.avg_sub,q.avg_const]
    rw [he,Law.prob]
    exact le_of_eq (by ring)
  have ht (a) : z*(u a-c) = X a + z*(u off-c) := by unfold X; ring
  have he : (fun a => Real.exp (z*(u a-c))) =
      (fun a => Real.exp (X a) * Real.exp (z*(u off-c))) := by
    funext a
    rw [ht,Real.exp_add]
  rw [he,mul_right]
  apply le_trans (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
  rw [← Real.exp_add,← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

def Sensitive (off : ∀ i, A i) (S : Finset I) (f : (∀ i, A i) → ℝ) (β : ℝ) :=
  ∀ i ∈ S, ∀ x, |f x - f (Function.update x i (off i))| ≤ β

variable {off : ∀ i, A i}

def integrateAt (i : I) (f : (∀ i, A i) → ℝ) (x : ∀ i, A i) :=
  (p i).avg fun a => f (Function.update x i a)

omit [Fintype I] in
theorem Reads.integrate (h : Reads (insert i S) f) : Reads S (integrateAt p i f) := by
  intro x y hxy
  apply Law.avg_congr
  intro a _
  apply h
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|hj
  · simp
  by_cases he : j = i
  · subst j; simp
  simp [he,hxy j hj]

omit [Fintype I] in
theorem Sensitive.integrate (h : Sensitive off (insert i S) f β) (hi : i ∉ S) :
    Sensitive off S (integrateAt p i f) β := by
  intro j hj x
  have hji : j ≠ i := fun he => hi (he ▸ hj)
  apply avg_diff_le
  intro a _
  rw [Function.update_comm hji]
  exact h j (Finset.mem_insert_of_mem hj) _

def active (off : ∀ i, A i) (i : I) := (p i).prob (· ≠ off i)

/-- Eliminate one independent trial at a time, retaining its activation probability. -/
theorem mgf (hr : Reads S f) (hd : Sensitive off S f β) (hz : |z| * β ≤ 1) (c : ℝ) :
    (joint p).avg (fun x => Real.exp (z*(f x - c))) ≤
      Real.exp ((z*β)^2 * ∑ j ∈ S, active p off j) * Real.exp (z*((joint p).avg f-c)) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have he (x) : f x = (joint p).avg f := by
      exact ((joint p).avg_const _).symm.trans ((joint p).avg_congr (fun y _ =>
        hr x y (by simp)))
    conv_lhs => simp only [he,Law.avg_const]
    simp
  | @insert i S hi ih =>
    have hx := ih (hr.integrate p) (hd.integrate p hi)
    rw [show (joint p).avg (integrateAt p i f) = (joint p).avg f from
      (refresh_one p i f).symm] at hx
    rw [Finset.sum_insert hi,mul_add,Real.exp_add,mul_assoc,
      refresh_one p i (fun x => Real.exp (z*(f x-c)))]
    apply le_trans _ (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
    rw [← Law.avg_mul]
    apply Law.avg_mono
    intro x _
    refine one_step (p i) (fun a => f (Function.update x i a)) (off i) ?_ hz c
    intro a
    simpa using hd i (Finset.mem_insert_self _ _) (Function.update x i a)

end Papers.Paper02.Trials
