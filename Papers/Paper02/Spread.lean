module

public import Papers.Paper02.Regime
public import Papers.Paper02.Fourth
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
variable {V W : Type*} {X R : Finset V} {U C : Finset W} {w Q : V → W → ℝ} {M m η : ℝ}

variable {n : ℝ} {j : ℕ}

theorem rect_error (h : Window M n m j) (hx : (X.card:ℝ) = m) (hu : (U.card:ℝ) = m)
    (hb : fourth w X U n ≤ j*gamma M) (hr : R ⊆ X) (hc : C ⊆ U) :
    |rect (center w) R C| ≤ m^2/(16*M^2) := by
  have hm := h.large.pos
  have hp := h.mp
  have hn := h.np
  have hr' : (R.card:ℝ) ≤ m := (Nat.cast_le.mpr (Finset.card_le_card hr)).trans_eq hx
  have hc' : (C.card:ℝ) ≤ m := (Nat.cast_le.mpr (Finset.card_le_card hc)).trans_eq hu
  have hb' : raw4 (center w) X U ≤ 1/M^28 * n^4 :=
    (div_le_iff₀ (by positivity)).mp (hb.trans (h.large.fourth_drift h.stage))
  rw [← pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (show 4 ≠ 0 by decide),
    show |rect (center w) R C|^4 = rect (center w) R C ^ 4 from Even.pow_abs (by decide) _]
  apply (rect_pow_four _ hr hc).trans
  refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hr' 2)
    (pow_le_pow_left₀ (by positivity) hc' 2) (by positivity) (by positivity))
    hb' (raw4_nonneg ..) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hn.le h.nm 4) (by positivity)) (by positivity)).trans ?_
  field_simp
  linarith only [h.large.size,h.large.pow (k := 12) (by decide)]

theorem spread_of_fourth (h : Window M n m j) (hx : (X.card:ℝ) = m) (hu : (U.card:ℝ) = m)
    (hb : fourth w X U n ≤ j*gamma M) : Spread X U w m M := by
  intro R hr C hc hs
  have h0 := (abs_le.mp (rect_error h hx hu hb hr hc)).2
  have he : center w = fun x u => w x u - 1 := rfl
  rw [he,rect_sub_one] at h0
  have hm := h.large.pos
  have h1 := mul_le_mul_of_nonneg_right hs (div_nonneg h.mp.le (show 0 ≤ 8*M by positivity))
  rw [show m/(2*M)*(m/(8*M)) = m^2/(16*M^2) by ring] at h1
  linarith only [h0,h1]

theorem spread_both (h : Window M n m j) (hx : (X.card:ℝ) = m) (hu : (U.card:ℝ) = m)
    (hb : fourth w X U n ≤ j*gamma M) (hq : ∀ x ∈ X, ∀ u ∈ U, Q x u ≤ w x u) :
    Spread X U Q m M ∧ Spread U X (flip Q) m M :=
  ⟨(spread_of_fourth h hx hu hb).mono hq,
    (spread_of_fourth h hu hx ((fourth_transpose w X U n).le.trans hb)).mono
      (fun u hu x hx => hq x hx u hu)⟩

end Papers.Paper02
