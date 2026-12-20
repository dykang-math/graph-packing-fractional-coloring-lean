module

public import Papers.Paper02.Regime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
variable {M n d b m : ℝ} {j : ℕ}

def price (M b : ℝ) := Real.exp (-b*gamma M)
def smallCost (M : ℝ) := 1/M^100
def charge (M a : ℝ) := 24*theta M^2*M^2*a
def budget (M a t : ℝ) := charge M a + 100*t*smallCost M

theorem price_pos (M b : ℝ) : 0 < price M b := Real.exp_pos _

theorem price_anti (h : Large M) (hle : d ≤ b) : price M b ≤ price M d :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hle) h.gam.le)

theorem price_le (hb : 1 ≤ b*gamma M) : price M b ≤ 1/2 := by
  have h : 2 ≤ Real.exp (b*gamma M) :=
    (show 2 ≤ b*gamma M+1 by linarith only [hb]).trans (Real.add_one_le_exp _)
  rw [price,neg_mul,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

theorem Large.price_floor (h : Large M) : 1/2 ≤ price M 1 := by
  have hp := h.pos
  have hg : gamma M ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    ((show 2 ≤ M by linarith only [h.size]).trans (h.pow (by decide)))
  exact (by linarith only [hg] : (1:ℝ)/2 ≤ -1*gamma M+1).trans (Real.add_one_le_exp _)

theorem exp_envelope (a : ℝ) (ha : 0 ≤ a) : (a/20)^20 ≤ Real.exp a := by
  have h : a/20 ≤ Real.exp (a/20) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  apply (pow_le_pow_left₀ (by positivity) h 20).trans_eq
  rw [← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

/-- Uniform in the larger degree, which need not be polynomially bounded. -/
theorem price_tiny (h : Large M) (hb : M^99 ≤ b) :
    b^4 * price M b ≤ smallCost M := by
  have hm := h.pos
  have hp : 0 < b := (by positivity : 0 < M^99).trans_le hb
  rw [price,neg_mul,Real.exp_neg,← div_eq_mul_inv,smallCost,div_le_div_iff₀
    (Real.exp_pos _) (by positivity),one_mul]
  apply le_trans _ (exp_envelope _ (mul_nonneg hp.le h.gam.le))
  have c : 20^20 ≤ M^84 := (show (20:ℝ)^20 ≤ 2^200 by norm_num).trans
    (le_trans h (h.pow (by decide)))
  have p : M^1500 * 20^20 ≤ b^16 := by
    apply (mul_le_mul_of_nonneg_left c (by positivity)).trans
    rw [← pow_add,show (1500+84:ℕ) = 99*16 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hb _
  unfold gamma
  field_simp
  linarith only [p]

theorem price_tiny_lower (h : Large M) (hb : M^99 ≤ b) {k : ℕ} (hk : k ≤ 4) :
    b^k * price M b ≤ smallCost M :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ((one_le_pow₀ h.one).trans hb) hk)
    (price_pos ..).le).trans (price_tiny h hb)

theorem charge_mono (M : ℝ) {a c : ℝ} (h : a ≤ c) : charge M a ≤ charge M c :=
  mul_le_mul_of_nonneg_left h (by positivity)

theorem Large.tiny (h : Large M) : 0 < smallCost M := by
  have := h.pos
  unfold smallCost
  positivity

theorem event_budget (h : Large M) {a t : ℝ} (ht : 1 ≤ t) (ha : a ≤ 2*t) :
    2*budget M a t ≤ t*gamma M := by
  have hm := h.pos
  have hp : 0 < t := by linarith
  apply (mul_le_mul_of_nonneg_left (add_le_add_left (charge_mono M ha) _) (show (0:ℝ) ≤ 2 by norm_num)).trans
  unfold charge theta smallCost gamma
  rw [mul_add]
  have e₁ : 2*(24*(1/M^40)^2*M^2*(2*t)) ≤ t*(1/M^70)/2 := by
    field_simp
    linarith only [h.size,h.pow (k := 8) (by decide)]
  have e₂ : 2*(100*t*(1/M^100)) ≤ t*(1/M^70)/2 := by
    field_simp
    linarith only [h.size,h.pow (k := 30) (by decide)]
  linarith only [e₁,e₂]

theorem cell_budget (h : Large M) {a : ℝ} (ha : a ≤ 16*M^2) :
    2*M^4*budget M a 1 ≤ gamma M/2 := by
  have hm := h.pos
  apply (mul_le_mul_of_nonneg_left (add_le_add_left (charge_mono M ha) _)
    (show 0 ≤ 2*M^4 by positivity)).trans
  unfold charge theta smallCost gamma
  rw [mul_add]
  have e₁ : 2*M^4*(24*(1/M^40)^2*M^2*(16*M^2)) ≤ 1/M^70/4 := by
    field_simp
    linarith only [h.size,h.pow (k := 2) (by decide)]
  have e₂ : 2*M^4*(100*1*(1/M^100)) ≤ 1/M^70/4 := by
    field_simp
    linarith only [h.size,h.pow (k := 26) (by decide)]
  linarith only [e₁,e₂]

end Papers.Paper02
