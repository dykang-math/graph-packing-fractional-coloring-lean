module

public import Papers.Paper02.WeightChange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared.Draws Papers.Shared.PermutationStats Trials
variable {V W I : Type} {H : SimpleGraph V} {G : SimpleGraph W}
  {X Y : Finset V} {U : Finset W} {x y : V} {u v : W} {i k : I}
  {M n m d b : ℝ} {j : ℕ}

variable {r a c : ℝ} {k : ℕ} [Fintype I] [Fintype V] [Fintype W] {F : Board V W I}
  (masks : Masks F r) (hf : F.Valid) (hr : 2 ≤ r)


include hf masks

theorem Masks.mean_two_shift (i : I) (hxy : F.H.Adj x y) (huv : F.G.Adj u v) (a c : ℝ) :
    ((masks.draw hf).law i).avg (fun z => shift r x u a z * shift r y v c z) =
      (1-2*(theta F.M*F.q i))*(a*c) := by
  have hz : (masks.law i).avg (fun S =>
      shift r x u a (some (some S)) * shift r y v c (some (some S))) = 0 := by
    refine (Law.avg_congr _ ?_).trans ((masks.law i).avg_const 0)
    intro S hS
    by_cases hx : (x,u) ∈ S
    · simp [shift,masks.exclusive i S hS x y u v hxy huv hx]
    simp [shift,hx]
  simp only [draw,signal_avg,hz,mul_zero,add_zero]
  simp [shift]

include hr

theorem Masks.mean_two (hg : OnGrid r k a) (hg' : OnGrid r k c)
    (i : I) (hxy : F.H.Adj x y) (huv : F.G.Adj u v) :
    ((masks.draw hf).law i).avg (fun z =>
      changeWeight r k x u a (i ∈ F.linked x u) z *
      changeWeight r k y v c (i ∈ F.linked y v) z) ≤ a*c := by
  have h₁ := masks.mean_change hf hr x u i k a
  have h₂ := masks.mean_change hf hr y v i k c
  by_cases h : Movable r k a (i ∈ F.linked x u)
  · by_cases h' : Movable r k c (i ∈ F.linked y v)
    · simp only [changeWeight,ite_eq_left h,ite_eq_left h']
      rw [masks.mean_two_shift hf i hxy huv]
      exact mul_le_of_le_one_left (mul_nonneg (hg.bounds hr).1 (hg'.bounds hr).1)
        (sub_le_self _ (mul_nonneg (by norm_num) (hf.amount i).1))
    have e (z : Signal V W) : changeWeight r k y v c (i ∈ F.linked y v) z = c :=
      ite_eq_right h'
    simp only [e,mul_right,h₁,le_refl]
  have e (z : Signal V W) : changeWeight r k x u a (i ∈ F.linked x u) z = a :=
    ite_eq_right h
  simp only [e,Law.avg_mul,h₂,le_refl]

end Papers.Paper02
