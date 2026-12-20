module

public import Papers.Paper02.Shared.Activation
public import Papers.Shared.Probability.CoinTail

@[expose] public section

noncomputable section
namespace Papers.Paper02.Trials

open scoped Classical
open Papers.Shared.Draws Papers.Shared.PermutationStats

variable {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]
  (p : ∀ i, Law (A i)) {S T : Finset I} {i : I}
  {f g : (∀ i, A i) → ℝ}

variable {off : ∀ i, A i} {β z : ℝ}

/-- Two-sided estimate without requiring the inactive value to have full support. -/
theorem deviation (hr : Reads S f) (hd : Sensitive off S f β)
    (hz : 0 ≤ z) (hv : z*β ≤ 1) (t : ℝ) :
    (joint p).prob (fun x => t < |f x - (joint p).avg f|) ≤
      2 * Real.exp ((z*β)^2*(∑ i ∈ S, active p off i) - z*t) := by
  have hu := mgf p hr hd (z := z) (by rwa [abs_of_nonneg hz]) ((joint p).avg f)
  have hl := mgf p hr hd (z := -z) (by rwa [abs_neg,abs_of_nonneg hz]) ((joint p).avg f)
  simp only [sub_self,mul_zero,Real.exp_zero,mul_one,neg_mul,neg_sq] at hu hl
  have h := (joint p).avg_mono (f := fun x => flag (t < |f x - (joint p).avg f|) *
    Real.exp (z*t)) (g := fun x => Real.exp (z*(f x-(joint p).avg f)) +
    Real.exp (-(z*(f x-(joint p).avg f)))) (fun x _ => by
      simpa only [neg_mul] using Papers.Shared.Coins.exp_envelope
        (x := f x - (joint p).avg f) (r := t) hz)
  rw [mul_right,Law.avg_add] at h
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _),two_mul]
  exact h.trans (add_le_add hu hl)

theorem conditional_avg (x : ∀ i, A i) (hx : 0 < (joint p).prob (Fixed S x))
    (u : (∀ i, A i) → ℝ) :
    ((joint p).after (Fixed S x) hx).avg u = exposed p S x u := by
  rw [after_avg,condition,mul_comm,mul_div_cancel_right₀ _ hx.ne']

theorem conditional_prob (x : ∀ i, A i) (hx : 0 < (joint p).prob (Fixed S x))
    (E : (∀ i, A i) → Prop) :
    (joint p).cond E (Fixed S x) = (joint p).prob fun y => E (fill S x y) := by
  rw [← Law.after_prob _ _ hx]
  exact conditional_avg p x hx (fun w => flag (E w))

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem Reads.freeze (hr : Reads S f) (T : Finset I) (x : ∀ i, A i) :
    Reads (S \ T) (fun y => f (fill T x y)) := by
  intro y z he
  apply hr
  intro i hi
  by_cases h : i ∈ T
  · simp [fill,h]
  simp [fill,h,he i (Finset.mem_sdiff.mpr ⟨hi,h⟩)]

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem fill_update {j : I} (h : j ∉ S) (x y : ∀ i, A i) (a : A j) :
    fill S x (Function.update y j a) = Function.update (fill S x y) j a := by
  funext i
  by_cases he : i = j
  · subst i; simp [fill,h]
  simp [fill,he]

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem Sensitive.freeze (hd : Sensitive off S f β) (T : Finset I) (x : ∀ i, A i) :
    Sensitive off (S \ T) (fun y => f (fill T x y)) β := by
  intro i hi y
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hi
  simp only [fill_update h₂]
  exact hd i h₁ _

/-- A uniform estimate on the fresh part implies the unconditional deviation estimate
about the mean indexed by the observed coordinates. -/
theorem deviation_of_fibers (S : Finset I) (u : (∀ i, A i) → ℝ) {t B : ℝ}
    (h : ∀ x, (joint p).prob (fun y => t < |u (fill S x y) - exposed p S x u|) ≤ B) :
    (joint p).prob (fun x => t < |u x - exposed p S x u|) ≤ B := by
  rw [Law.prob,← refresh p S]
  apply avg_le
  intro x _
  have he (y) : exposed p S (fill S x y) u = exposed p S x u :=
    exposure_eq p u (fun _ hj => ite_eq_left hj)
  simp only [he]
  exact h x

end Papers.Paper02.Trials
