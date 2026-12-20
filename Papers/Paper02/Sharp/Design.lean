module

public import Papers.Paper02.Sharp.Rounding
public import Papers.Paper02.Sharp.Construction
public import Papers.Paper02.Sharp.Dense
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02.Sharp

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t q s k N ℓ : ℕ} {r : ℝ}


theorem Input.design (e : Input n d b r) (hb : 2*b < n) :
    let t := palette r n b
    let s := repeats r n b
    let q := t*s
    Design n d b r t s (capacity n q) (count n q) (100*q) (rounds d q) (price t) := by
  let t := palette r n b
  let s := repeats r n b
  let q := t*s
  obtain ⟨ht,hr,hl,hu⟩ := e.sizes hb
  have hq : 0 < q := Nat.cast_pos (α := ℝ) |>.mp
    ((show 0 < 4*ratio n b by linarith only [e.ratio_two hb]).trans_le hl)
  have ⟨h₁,h₂⟩ := e.scale_bounds hu
  have ⟨hc,hc'⟩ := capacity_bounds hq h₂
  have ⟨hn,hn'⟩ := count_bounds hq h₁
  have hrep := e.repetition_bound hq hu (ℓ := rounds d q) rfl
  have hl₀ : 0 < rounds d q :=
    Nat.cast_pos.mp (show (0:ℝ) < rounds d q by
      linarith only [hrep,one_le_L r (ratio n b)])
  refine ⟨ht,hr,hc,class_bound ht e.positive hc',?_,rounds_degree hq hl₀,
    target_degree e.positive e.bp hl hc',(price_pos _).le,?_,?_⟩
  · exact_mod_cast hn'.trans (show (n:ℝ)/100 ≤ n by linarith only [e.np])
  · simpa only [q,Nat.cast_mul] using price_step ht hc' hn'
  have he := grid_log e.colors (e.ratio_two hb) (t := t) rfl ht hq hu.le
  simpa only [q,Nat.cast_mul] using union_budget ht e.positive hq (one_le_L ..) he hn hrep

theorem Input.example (e : Input n d b r) : Counterexample n d b r := by
  rcases lt_or_ge (2*b) n with hb|hb
  · exact (e.design hb).realize e.positive
      ((Nat.mul_le_mul_left _ e.order).trans hb.le) hb.le
  exact dense_example ((show 2 ≤ 10^10 by decide).trans e.low.le)
    (e.order.trans_lt e.below) e.below hb e.colors

theorem sharp_at_constant : SharpAt constant := by
  intro n hn r hr d b _ hd _ hb hu
  dsimp only at hu
  rcases le_total d b with ho|ho
  · rw [max_eq_right ho] at hu
    exact Input.example ⟨hn,hr,ho,hb,hu⟩
  rw [max_eq_left ho,mul_comm (d:ℝ)] at hu
  exact reverse (Input.example ⟨hn,hr,ho,hd,hu⟩)

end Papers.Paper02.Sharp
