module

public import Papers.Paper02.LocalScale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t s : ℕ} {r c : ℝ}


variable {x y z a : ℝ}

/-- The loss of at most a factor of two in the degree monotonicity argument. -/
theorem scaled_log_ratio (hr : 2 ≤ r) (hx : 0 < x) (hxy : x ≤ y) :
    x * L r y ≤ 2*y * L r x := by
  have hy := hx.trans_le hxy
  have hl := log_two_lower.trans (Real.log_le_log (by norm_num) hr)
  have hp : 0 < Real.log r := by linarith only [hl]
  have hL := one_le_L r x
  have h : x * (Real.log (y/x) / Real.log r) ≤ 2*(y-x) := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    have he := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    rw [mul_sub,mul_div_cancel₀ _ hx.ne',mul_one] at he
    linarith only [he,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hxy)]
  have hu : x * L r x ≤ 2*y * L r x :=
    mul_le_mul_of_nonneg_right (by linarith only [hxy,hx]) (zero_le_one.trans hL)
  unfold L at *
  rw [mul_max_of_nonneg _ _ hx.le]
  apply max_le ((mul_le_mul_of_nonneg_left hL hx.le).trans hu)
  rw [Real.log_div hy.ne' hx.ne',sub_div,mul_sub] at h
  have he := mul_le_mul_of_nonneg_left (le_max_right 1 (Real.log x / Real.log r)) hx.le
  linarith only [he,h,mul_le_mul_of_nonneg_left hL (show 0 ≤ 2*y-x by linarith only [hx,hxy]),hx]

theorem L_double (hr : 2 ≤ r) (hy : 0 < y) (hx : 0 < x) (h : x ≤ 2*y) :
    L r x ≤ 2*L r y := by
  apply (L_mono hr hx h).trans
  have hp : 0 < Real.log r := Real.log_pos (by linarith only [hr])
  have ht := (div_le_one hp).mpr (Real.log_le_log (by norm_num) hr)
  have hl := one_le_L r y
  apply max_le (by linarith only [hl])
  rw [Real.log_mul (by norm_num) hy.ne',add_div]
  exact (add_le_add (ht.trans hl) (le_max_right 1 _)).trans_eq (two_mul _).symm

theorem min_scaled_log (hr : 2 ≤ r) (hx : 0 < x) (ha : 0 < a) (hxy : x ≤ y) :
    x*L r (min y a) ≤ 2*y*L r (min x a) := by
  rcases le_total x a with hx'|hx'
  · rw [min_eq_left hx']
    exact (mul_le_mul_of_nonneg_left
      (L_mono hr (lt_min (hx.trans_le hxy) ha) (min_le_left ..)) hx.le).trans
        (scaled_log_ratio hr hx hxy)
  rw [min_eq_right hx',min_eq_right (hx'.trans hxy)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hx,hxy]) (zero_le_one.trans (one_le_L ..))

def thresholdScale (n d : ℕ) (r : ℝ) : ℝ :=
  (n:ℝ)*L r (min (d:ℝ) ((n:ℝ)/d))/d

theorem thresholdScale_range (hr : 2 ≤ r) (hd : 1 ≤ d) (hn : d ≤ n) :
    1 ≤ thresholdScale n d r ∧ thresholdScale n d r ≤ 2*n := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (d:ℝ) ≤ n := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hd'
  have hl := scaled_log_ratio hr zero_lt_one hd'
  rw [L_small hr zero_le_one (by linarith),mul_one,one_mul] at hl
  have hu := (L_mono hr (lt_min hp (div_pos (hp.trans_le hn') hp)) (min_le_left ..)).trans hl
  refine ⟨(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩
  · rw [one_mul]
    exact hn'.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_L ..))
  exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)).trans_eq (by ring)

/-- For the complement degree a, the small case n > 2xa goes directly
to Sauer--Spencer. The remaining case allows comparison at degree y. -/
theorem scale_to_product (hr : 2 ≤ r) (hx : 0 < x) (ha : 0 < a) (hxd : x ≤ d)
    (hn : (n:ℝ) ≤ 2*x*a) (hu : a ≤ thresholdScale n d r/400000) :
    x*a ≤ packingConstant*n*L r (min x a) := by
  have hd := hx.trans_le hxd
  have hn' : (0:ℝ) < n := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg _)
    simp only [thresholdScale,hz,zero_mul,zero_div] at hu
    exact ha.not_ge hu
  have ht : min (d:ℝ) ((n:ℝ)/d) ≤ 2*min (d:ℝ) a := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    refine le_min ((min_le_left ..).trans (by linarith only [hd]))
      ((min_le_right ..).trans ((div_le_iff₀ hd).mpr ?_))
    linarith only [hn,mul_le_mul_of_nonneg_right hxd ha.le]
  have hl := L_double hr (lt_min hd ha) (lt_min hd (div_pos hn' hd)) ht
  have he := (mul_le_mul_of_nonneg_left hl hx.le).trans
    (show x*(2*L r (min (d:ℝ) a)) ≤ 4*d*L r (min x a) by
      linarith only [min_scaled_log hr hx ha hxd])
  rw [thresholdScale,le_div_iff₀ (by norm_num),le_div_iff₀ hd] at hu
  apply le_of_mul_le_mul_right _ hd
  unfold packingConstant
  linarith only [mul_le_mul_of_nonneg_left he hn'.le, mul_le_mul_of_nonneg_left hu hx.le]

end Papers.Paper02
