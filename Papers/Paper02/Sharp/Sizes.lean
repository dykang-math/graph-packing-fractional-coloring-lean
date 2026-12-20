module

public import Papers.Paper02.Sharp.Entropy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02.Sharp

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t q s k N ℓ : ℕ} {r : ℝ}


def constant : ℝ := 10^10

def ratio (n b : ℕ) := (n:ℝ)/b

def palette (r : ℝ) (n b : ℕ) := ⌊min r (ratio n b)⌋₊

def repeats (r : ℝ) (n b : ℕ) := ⌈4*ratio n b/palette r n b⌉₊

structure Input (n d b : ℕ) (r : ℝ) : Prop where
  positive : 0 < n
  colors : 2 ≤ r
  order : d ≤ b
  below : b < n
  density : constant*n*L r (ratio n b) ≤ (d:ℝ)*b

namespace Input
variable (e : Input n d b r)
include e

theorem base : 10^10*(n:ℝ) ≤ (d:ℝ)*b :=
  (le_mul_of_one_le_right (by positivity : 0 ≤ 10^10*(n:ℝ))
    (one_le_L r (ratio n b))).trans e.density

theorem low : (10:ℕ)^10 < d := by
  by_contra! h
  have h₀ : (d:ℝ) ≤ 10^10 := by exact_mod_cast h
  have h₁ : (b:ℝ) < n := Nat.cast_lt.mpr e.below
  exact e.base.not_gt ((mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg b)).trans_lt
    (mul_lt_mul_of_pos_left h₁ (by norm_num)))

theorem bp : 0 < (b:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le
  ((show 0 < (10:ℕ)^10 by decide).trans e.low) e.order)

theorem np : 0 < (n:ℝ) := Nat.cast_pos.mpr e.positive

theorem ratio_two (hb : 2*b < n) : 2 ≤ ratio n b :=
  (le_div_iff₀ e.bp).mpr (by exact_mod_cast hb.le)

theorem sizes (hb : 2*b < n) :
    let t := palette r n b
    let s := repeats r n b
    2 ≤ t ∧ (t:ℝ) ≤ r ∧ 4*ratio n b ≤ (t*s:ℕ) ∧ ((t*s:ℕ):ℝ) < 5*ratio n b := by
  have ht := le_min e.colors (e.ratio_two hb)
  have ha : 2 ≤ palette r n b := Nat.le_floor (by simpa using ht)
  have hp : 0 < (palette r n b:ℝ) := Nat.cast_pos.mpr ((show 0 < 2 by decide).trans_le ha)
  have h₁ : (palette r n b:ℝ) ≤ min r (ratio n b) :=
    Nat.floor_le (by linarith only [ht])
  have h₂ : 0 < ratio n b := by linarith only [e.ratio_two hb]
  have hl := (div_le_iff₀ hp).mp (Nat.le_ceil (4*ratio n b/palette r n b))
  have hu := Nat.ceil_lt_add_one (show 0 ≤ 4*ratio n b/palette r n b by positivity)
  have h₃ := (lt_div_iff₀ hp).mp (sub_lt_iff_lt_add.mpr hu)
  refine ⟨ha,h₁.trans (min_le_left ..),?_,?_⟩
  · rw [Nat.cast_mul,mul_comm (palette r n b:ℝ)]
    exact hl
  rw [Nat.cast_mul]
  unfold repeats
  linarith only [h₁.trans (min_le_right ..),h₃]

theorem scale_bounds (hq : (q:ℝ) < 5*ratio n b) :
    20000*(q:ℝ) ≤ n ∧ (q:ℝ)*q ≤ n/100 := by
  have hb := e.bp
  have hn := e.np
  rw [ratio,← mul_div_assoc,lt_div_iff₀ hb] at hq
  have hb' : (10:ℝ)^10 ≤ b := by exact_mod_cast e.low.le.trans e.order
  constructor
  · linarith only [hq,mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg q),hn]
  have hs := e.base.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr e.order) hb.le)
  have h₁ := mul_le_mul_of_nonneg_left hs (show 0 ≤ (q:ℝ)*q by positivity)
  have h₂ := pow_le_pow_left₀ (by positivity) hq.le 2
  apply le_of_mul_le_mul_right _ hn
  linarith only [h₁,h₂,sq_nonneg (n:ℝ)]

theorem repetition_bound (hp : 0 < q) (hq : (q:ℝ) < 5*ratio n b)
    (hl : ℓ = ⌊(d:ℝ)/(100*q)⌋₊) :
    100000*L r (ratio n b) ≤ ℓ := by
  have hb := e.bp
  have hq' := Nat.cast_pos (α := ℝ) |>.mpr hp
  have hh : (d:ℝ)/(100*q) < (ℓ:ℝ)+1 := by rw [hl]; exact Nat.lt_floor_add_one _
  rw [div_lt_iff₀ (by positivity)] at hh
  rw [ratio,← mul_div_assoc,lt_div_iff₀ hb] at hq
  have h₁ := e.density.trans_lt (mul_lt_mul_of_pos_right hh hb)
  have h₂ := mul_lt_mul_of_pos_left hq (show 0 < ((ℓ:ℝ)+1)*100 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (one_le_L r (ratio n b)) e.np.le
  unfold constant at h₁
  apply le_of_mul_le_mul_right _ e.np
  linarith only [h₁,h₂,h₃,e.np]

end Input

end Papers.Paper02.Sharp
