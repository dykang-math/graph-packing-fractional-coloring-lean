module

public import Papers.Paper02.Sharp.Sizes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02.Sharp

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t q s k N ℓ : ℕ} {r : ℝ}


def capacity (n q : ℕ) := ⌈(n:ℝ)/(q*(q:ℝ))⌉₊

def count (n q : ℕ) := ⌊(n:ℝ)/(10000*q)⌋₊

def rounds (d q : ℕ) := ⌊(d:ℝ)/(100*q)⌋₊

theorem capacity_bounds (hp : 0 < q) (hq : (q:ℝ)*q ≤ n/100) :
    n ≤ q*q*capacity n q ∧ (q:ℝ)*q*capacity n q ≤ 101/100*(n:ℝ) := by
  have h : 0 < (q:ℝ) := Nat.cast_pos.mpr hp
  have ha := (div_le_iff₀' (by positivity : 0 < (q:ℝ)*q)).mp (Nat.le_ceil (n/(q*(q:ℝ))))
  have hb := Nat.ceil_lt_add_one (show 0 ≤ n/(q*(q:ℝ)) by positivity)
  have hc := (lt_div_iff₀ (by positivity)).mp (sub_lt_iff_lt_add.mpr hb)
  unfold capacity
  exact ⟨by exact_mod_cast ha,by linarith only [hc,hq]⟩

theorem count_bounds (hp : 0 < q) (hq : 20000*(q:ℝ) ≤ n) :
    (n:ℝ)/20000 ≤ q*(count n q:ℝ) ∧ (count n q:ℝ)*(100*q:ℕ) ≤ n/100 := by
  have h : 0 < (q:ℝ) := Nat.cast_pos.mpr hp
  have ha := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one ((n:ℝ)/(10000*q)))
  have hb := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (show 0 ≤ (n:ℝ)/(10000*q) by positivity))
  unfold count
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact ⟨by linarith only [ha,hq],by linarith only [hb]⟩

theorem rounds_degree (hp : 0 < q) (hl : 0 < rounds d q) :
    rounds d q*(100*q-1) < d := by
  have h : 0 < (q:ℝ) := Nat.cast_pos.mpr hp
  have he := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (show 0 ≤ (d:ℝ)/(100*q) by positivity))
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (show 100*q-1 < 100*q by omega) hl)
  unfold rounds
  exact_mod_cast he

theorem target_degree {h : ℕ} (hn : 0 < n) (hb : 0 < (b:ℝ))
    (hq : 4*ratio n b ≤ q) (ha : (q:ℝ)*q*h ≤ 101/100*(n:ℝ)) :
    2*(q*h) < b := by
  rw [ratio,← mul_div_assoc,div_le_iff₀ hb] at hq
  have he := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hp : 0 < (q:ℝ) := pos_of_mul_pos_left ((by positivity : 0 < 4*(n:ℝ)).trans_le hq) hb.le
  have ht : 2*((q:ℝ)*h) < b := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [hq,ha,he]
  exact_mod_cast ht

theorem class_bound {h : ℕ} (ht : 2 ≤ t) (hn : 0 < n)
    (ha : ((t*s:ℕ):ℝ)*(t*s:ℕ)*h ≤ 101/100*(n:ℝ)) :
    t*s*(s*h) < n := by
  have hs : t*s*(t*s)*h < 2*n := by
    have he := Nat.cast_pos (α := ℝ) |>.mpr hn
    push_cast at ha
    exact_mod_cast (show (t:ℝ)*s*(t*s)*h < 2*n by linarith only [ha,he])
  have hh : 2*(t*s*(s*h)) ≤ t*s*(t*s)*h := by
    rw [show t*s*(t*s)*h = t*(t*s*(s*h)) by ring]
    exact Nat.mul_le_mul_right _ ht
  omega

end Papers.Paper02.Sharp
