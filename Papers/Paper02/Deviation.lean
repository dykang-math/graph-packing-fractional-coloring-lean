module

public import Papers.Paper02.Shared.Deviation
public import Papers.Paper02.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared.Draws Trials

def sensitivity (M b : ℝ) := 2*M^3/b

def tilt (M b : ℝ) := 4*b/M^19

variable {M b : ℝ}

theorem tilt_valid (hm : 16 ≤ M) (hb : 0 < b) :
    tilt M b * sensitivity M b ≤ 1 := by
  have hm' : 0 < M := by linarith
  have h : tilt M b * sensitivity M b = 8/M^16 := by
    unfold tilt sensitivity
    field_simp
    ring
  rw [h,div_le_one (by positivity)]
  exact (by norm_num : (8:ℝ) ≤ 16^16).trans (pow_le_pow_left₀ (by norm_num) hm _)

theorem tilt_cost (hm : 16 ≤ M) (hb : 0 < b) (hroom : 1 ≤ b*gamma M) (v : ℝ) (hv : v ≤ 4*theta M*b) :
    2 * Real.exp ((tilt M b * sensitivity M b)^2*v - tilt M b * (sigma M/M)) ≤
      Real.exp (-2*b*gamma M) := by
  have hm' : 0 < M := by linarith
  have hs : 0 ≤ gamma M := by unfold gamma; positivity
  have hc : (tilt M b * sensitivity M b)^2 * (4*theta M*b) =
      (256/M^2) * (b*gamma M) := by
    unfold tilt sensitivity theta gamma
    field_simp
    ring
  have ht : tilt M b * (sigma M/M) = 4*b*gamma M := by
    unfold tilt sigma gamma
    field_simp
  have h₁ : (tilt M b * sensitivity M b)^2*v ≤ b*gamma M := by
    refine (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans ?_
    rw [hc]
    apply mul_le_of_le_one_left (mul_nonneg hb.le hs)
    rw [div_le_one (by positivity)]
    exact (by norm_num : (256:ℝ) ≤ 16^2).trans (pow_le_pow_left₀ (by norm_num) hm _)
  have h₂ : 2 ≤ Real.exp (b*gamma M) :=
    (by linarith only [hroom] : 2 ≤ b*gamma M + 1).trans (Real.add_one_le_exp _)
  apply (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans
  rw [← Real.exp_add,ht]
  exact Real.exp_le_exp.mpr (by linarith only [h₁])

variable {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]
  {p : ∀ i, Law (A i)} {off : ∀ i, A i} {S : Finset I} {Q : I → ℝ}
  {f : (∀ i, A i) → ℝ}

theorem deviation_bound (hm : 16 ≤ M) (hb : 0 < b) (hroom : 1 ≤ b*gamma M)
    (ha : ∑ i ∈ S, active p off i ≤ 4*theta M*b)
    (hr : Reads S f) (hd : Sensitive off S f (sensitivity M b)) :
    (joint p).prob (fun x => sigma M/M < |f x - (joint p).avg f|) ≤
      Real.exp (-2*b*gamma M) := by
  have hm' : 0 < M := by linarith only [hm]
  have hz : 0 ≤ tilt M b := by unfold tilt; positivity
  exact (deviation p hr hd hz (tilt_valid hm hb) _).trans (tilt_cost hm hb hroom _ ha)

omit [Fintype I] [DecidableEq I] in
theorem active_sum (hm : 0 < M) (ha : ∀ i ∈ S, active p off i ≤ 2*(theta M*Q i))
    (hq : (∑ i ∈ S, Q i) ≤ 2*b) : ∑ i ∈ S, active p off i ≤ 4*theta M*b := by
  apply (Finset.sum_le_sum ha).trans
  rw [← Finset.mul_sum,← Finset.mul_sum]
  have ht : 0 ≤ theta M := by unfold theta; positivity
  linarith only [mul_le_mul_of_nonneg_left hq ht]

/-- Manuscript Lemma 5.1. All positive b at least the smaller maximum degree
are allowed, with no restriction on the other finite outcome spaces. -/
def Lemma51 : Prop :=
  ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d ≥ d₀, ∀ b : ℝ, (d:ℝ) ≤ b →
    let M := scale d
    ∀ (I : Type) [Fintype I] [DecidableEq I] (A : I → Type) [∀ i, Fintype (A i)]
      (p : ∀ i, Law (A i)) (off : ∀ i, A i) (Q : I → ℝ) (S : Finset I),
      (∀ i ∈ S, active p off i ≤ 2*(theta M*Q i)) →
      (∑ i ∈ S, Q i) ≤ 2*b →
      ∀ f, Reads S f → Sensitive off S f (sensitivity M b) →
        (joint p).prob (fun x => sigma M/M < |f x - (joint p).avg f|) ≤
          Real.exp (-2*b*gamma M)

theorem lemma51 : Lemma51 := by
  obtain ⟨d₀,h₀,hD⟩ := scale_eventually 16
  refine ⟨d₀,h₀,?_⟩
  intro d hd b hb M I _ _ A _ p off Q S ha hq f hr hs
  have ht : 0 < d := h₀.trans_le hd
  have hb' : 0 < b := (Nat.cast_pos.mpr ht).trans_le hb
  exact deviation_bound (hD d hd) hb' (gamma_room (hD d hd) hb)
    (active_sum (scale_pos ht) ha hq) hr hs

theorem deviation_after (hm : 16 ≤ M) (hb : 0 < b) (hroom : 1 ≤ b*gamma M)
    (T : Finset I) (x : ∀ i, A i) (hx : 0 < (joint p).prob (Fixed T x))
    (ha : ∑ i ∈ S \ T, active p off i ≤ 4*theta M*b)
    (hr : Reads S f) (hd : Sensitive off S f (sensitivity M b)) :
    (joint p).cond (fun y => sigma M/M < |f y - ((joint p).after (Fixed T x) hx).avg f|)
      (Fixed T x) ≤ Real.exp (-2*b*gamma M) := by
  rw [conditional_prob p x hx,conditional_avg p x hx]
  exact deviation_bound hm hb hroom ha (hr.freeze T x) (hd.freeze T x)

end Papers.Paper02
