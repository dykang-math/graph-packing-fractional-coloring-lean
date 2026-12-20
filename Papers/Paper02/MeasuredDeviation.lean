module

public import Papers.Paper02.Deviation
public import Papers.Paper02.Shared.MeasuredChange
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared.Draws Trials MeasureTheory ProbabilityTheory

variable {M b : ℝ} {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  {p : ∀ i, Law (A i)} {off : ∀ i, A i} {S : Finset I} {Q : I → ℝ}
  {f : (∀ i, A i) → ℝ}

/-- The concentration estimate in the original product probability space. -/
theorem measured_deviation (hm : 16 ≤ M) (hb : 0 < b) (hroom : 1 ≤ b*gamma M)
    (ha : ∀ i ∈ S, active p off i ≤ 2*(theta M*Q i))
    (hq : ∑ i ∈ S, Q i ≤ 2*b)
    (hr : Reads S f) (hd : Sensitive off S f (sensitivity M b)) :
    let m := experiment p
    m.real {x | sigma M/M < |f x - ∫ y, f y ∂m|} ≤ Real.exp (-2*b*gamma M) := by
  dsimp only
  rw [← experiment_integral,experiment_probability_eq]
  exact deviation_bound hm hb hroom (active_sum (by linarith only [hm]) ha hq) hr hd

/-- Only the fresh coordinates spend activation budget on a positive fiber. -/
theorem measured_deviation_after (hm : 16 ≤ M) (hb : 0 < b) (hroom : 1 ≤ b*gamma M)
    (T : Finset I) (x : ∀ i, A i) (hx : 0 < (experiment p).real {w | Fixed T x w})
    (ha : ∀ i ∈ S \ T, active p off i ≤ 2*(theta M*Q i))
    (hq : ∑ i ∈ S \ T, Q i ≤ 2*b)
    (hr : Reads S f) (hd : Sensitive off S f (sensitivity M b)) :
    let m := cond (experiment p) {w | Fixed T x w}
    m.real {z | sigma M/M < |f z - ∫ y, f y ∂m|} ≤ Real.exp (-2*b*gamma M) := by
  rw [experiment_probability_eq] at hx
  dsimp only
  rw [← conditional_integral p _ hx,conditional_probability]
  exact deviation_after hm hb hroom T x hx (active_sum (by linarith only [hm]) ha hq) hr hd

end Papers.Paper02
