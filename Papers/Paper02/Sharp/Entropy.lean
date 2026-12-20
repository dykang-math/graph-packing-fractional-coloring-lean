module

public import Papers.Paper02.Sharp.Charge
public import Papers.Paper02.Reductions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02.Sharp

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t q s k N ℓ : ℕ} {r : ℝ}


variable {z κ : ℝ}

/-- Per-position cost b^(-1/5) in the notation of Section 7. -/
def price (t : ℕ) := Real.exp (-Real.log t/5)

theorem price_pos (t : ℕ) : 0 < price t := Real.exp_pos _

theorem price_margin (ht : 2 ≤ t) : (103:ℝ)/100 ≤ root4 t * price t := by
  have ht' : 2 ≤ (t:ℝ) := by exact_mod_cast ht
  have h : 0 < (t:ℝ) := by linarith only [ht']
  have e : price t ^ 5 = (t:ℝ)⁻¹ := by
    rw [price,← Real.exp_nat_mul,show ((5:ℕ):ℝ)*(-Real.log t/5) = -Real.log t by push_cast; ring,
      Real.exp_neg,Real.exp_log h]
  have hp : (root4 t * price t)^20 = t := by
    rw [mul_pow,show (20:ℕ) = 4*5 by decide,pow_mul,root4_power,
      show (4:ℕ)*5 = 5*4 by decide,pow_mul,e]
    field_simp
  apply (pow_le_pow_iff_left₀ (n := 20) (by norm_num)
    (mul_nonneg (Real.sqrt_nonneg _) (price_pos _).le) (by decide)).mp
  apply le_trans _ hp.ge
  exact le_trans (by norm_num : ((103:ℝ)/100)^20 ≤ 2) ht'

theorem price_step {h : ℕ} (ht : 2 ≤ t) (hp : (q:ℝ)*q*h ≤ 101/100*(n:ℝ))
    (hx : (N:ℝ)*k ≤ (n:ℝ)/100) :
    (q:ℝ)*(q*h) ≤ root4 t * (price t*((n:ℝ)-N*k)) := by
  rw [← mul_assoc,← mul_assoc]
  exact hp.trans (le_trans (b := 103/100*((n:ℝ)-N*k))
    (by linarith only [hx,Nat.cast_nonneg (α := ℝ) n])
    (mul_le_mul_of_nonneg_right (price_margin ht)
      (by linarith only [hx,Nat.cast_nonneg (α := ℝ) n])))

theorem palette_log (hr : 2 ≤ r) (hz : 2 ≤ z) (ht : t = ⌊min r z⌋₊) :
    Real.log z ≤ 2*L r z*Real.log t := by
  have hk := one_le_L r z
  have hp : 2 ≤ min r z := le_min hr hz
  have hp' : 2 ≤ (t:ℝ) := by
    exact_mod_cast (show 2 ≤ t by rw [ht]; exact Nat.le_floor (by simpa using hp))
  have he : min r z ≤ (t:ℝ)^2 := by
    have ha : min r z < (t:ℝ)+1 := by rw [ht]; exact Nat.lt_floor_add_one _
    nlinarith only [ha,hp',sq_nonneg ((t:ℝ)-2)]
  have hm := Real.log_le_log (show 0 < min r z by linarith only [hp]) he
  rw [Real.log_pow] at hm
  norm_num at hm
  rw [mul_right_comm,mul_comm (2*Real.log _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by linarith only [hk]))
  rcases le_total r z with h|h
  · rw [min_eq_left h]
    exact (div_le_iff₀ (Real.log_pos (show 1 < r by linarith only [hr]))).mp (le_max_right ..)
  rw [min_eq_right h]
  exact le_mul_of_one_le_left (Real.log_nonneg (by linarith only [hz])) hk

theorem grid_log (hr : 2 ≤ r) (hz : 2 ≤ z) (ht : t = ⌊min r z⌋₊)
    (hc : 2 ≤ t) (hq : 0 < q) (hu : (q:ℝ) ≤ 5*z) :
    Real.log q ≤ 5*L r z*Real.log t := by
  have h₀ := Real.log_le_log (Nat.cast_pos.mpr hq) hu
  rw [Real.log_mul (by norm_num) (by linarith only [hz] : z ≠ 0)] at h₀
  have hp : 5 ≤ (t:ℝ)^3 := by
    exact le_trans (by norm_num : (5:ℝ) ≤ 2^3)
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hc) _)
  have hd := Real.log_le_log (by norm_num) hp
  rw [Real.log_pow] at hd
  norm_num at hd
  linarith only [h₀,hd,palette_log hr hz ht,mul_le_mul_of_nonneg_right
    (one_le_L r z) (Real.log_natCast_nonneg t)]

/-- The entropy of the certificate space is strictly smaller than the exposure loss. -/
theorem union_budget (ht : 2 ≤ t) (hn : 0 < n) (hq : 0 < q) (hk : 1 ≤ κ)
    (he : Real.log q ≤ 5*κ*Real.log t)
    (ha : (n:ℝ)/20000 ≤ q*(N:ℝ)) (hb : 100000*κ ≤ ℓ) :
    (q:ℝ)^(2*n)*(2*(t:ℝ))^(2*q*N*ℓ)*price t^(N*(100*q)*ℓ) < 1 := by
  have ht' : 2 ≤ (t:ℝ) := by exact_mod_cast ht
  have hp : 0 < (t:ℝ) := by linarith only [ht']
  have hl := Real.log_pos (show 1 < (t:ℝ) by linarith only [ht'])
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hs := price_pos t
  have hsum : Real.log (2*(t:ℝ)) ≤ 2*Real.log t := by
    rw [Real.log_mul (by norm_num) hp.ne']
    linarith only [Real.log_le_log (by norm_num) ht']
  have hκ : 0 < κ := by linarith only [hk]
  have hi := mul_le_mul ha hb (by positivity) (by positivity)
  rw [← Real.log_lt_log_iff (by positivity) (by norm_num),Real.log_one,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,price,Real.log_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left he hn'.le,
    mul_le_mul_of_nonneg_left hsum (show 0 ≤ (q:ℝ)*N*ℓ by positivity),
    mul_le_mul_of_nonneg_right hi hl.le, mul_pos (mul_pos hn' hκ) hl]

end Papers.Paper02.Sharp
