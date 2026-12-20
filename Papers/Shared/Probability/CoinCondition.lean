module

public import Papers.Shared.Probability.CoinAverage
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Shared.Coins

open scoped Classical

open MeasureTheory PermutationStats

variable {I : Type*}
  {i : I} {S : Finset I} {x y z : I → Bool}

/-- Copy x on S and y on the remaining coordinates. -/
def fill (S : Finset I) (x y : I → Bool) : I → Bool := fun i => if i ∈ S then x i else y i

theorem fill_in (h : i ∈ S) (x y : I → Bool) : fill S x y i = x i :=
  ite_eq_left h

theorem fill_out (h : i ∉ S) (x y : I → Bool) : fill S x y i = y i :=
  ite_eq_right h

theorem fill_eq (h : ∀ i ∈ S, x i = y i) (z : I → Bool) : fill S x z = fill S y z := by
  funext i
  by_cases hi : i ∈ S
  · rw [fill_in hi,fill_in hi,h i hi]
  rw [fill_out hi,fill_out hi]

theorem fill_self (S : Finset I) (x : I → Bool) : fill S x x = x := by
  funext i
  simp [fill]

theorem fill_over (S : Finset I) (x y z : I → Bool) :
    fill S x (fill S y z) = fill S x z := by
  funext i
  by_cases hi : i ∈ S <;> simp [fill,hi]

theorem fill_back (S : Finset I) (x y : I → Bool) :
    fill S (fill S x y) (fill S y x) = x := by
  funext i
  by_cases hi : i ∈ S <;> simp [fill,hi]

def exchange (S : Finset I) : Equiv.Perm ((I → Bool) × (I → Bool)) :=
  let f := fun z : (I → Bool) × (I → Bool) => (fill S z.1 z.2,fill S z.2 z.1)
  have h : Function.Involutive f := fun _ => Prod.ext (fill_back S _ _) (fill_back S _ _)
  ⟨f,f,h,h⟩

variable [Fintype I] (p : Bias I)

theorem Bias.fill_mass (S : Finset I) (x y : I → Bool) :
    p.mass (fill S x y) * p.mass (fill S y x) = p.mass x * p.mass y := by
  simp only [Bias.mass, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · rw [fill_in hi,fill_in hi]
  rw [fill_out hi,fill_out hi,mul_comm]

/-- A fresh tail and an independent prefix have the original joint law.
The proof exchanges complementary coordinates in two samples. -/
theorem Bias.refresh (S : Finset I) (f : (I → Bool) → ℝ) :
    p.avg (fun x => p.avg (fun y => f (fill S x y))) = p.avg f := by
  let F := fun z : (I → Bool) × (I → Bool) => f z.1 * (p.mass z.1 * p.mass z.2)
  have he := Equiv.sum_comp (exchange S) F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  change (∑ x, ∑ y, f (fill S x y) * (p.mass (fill S x y) * p.mass (fill S y x))) =
    ∑ x, ∑ y, f x * (p.mass x * p.mass y) at he
  simp only [p.fill_mass, ← Finset.mul_sum, p.total,mul_one] at he
  apply Eq.trans _ he
  unfold Bias.avg
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

def restricts (S : Finset I) (x ω : I → Bool) := ∀ i ∈ S, ω i = x i

def Bias.expose (p : Bias I) (f : (I → Bool) → ℝ) (S : Finset I) (x : I → Bool) :=
  p.avg fun y => f (fill S x y)

theorem Bias.expose_eq (f : (I → Bool) → ℝ) (h : restricts S x y) :
    p.expose f S y = p.expose f S x :=
  p.avg_congr fun z => congrArg f (fill_eq h z)

theorem Bias.condition (S : Finset I) (x : I → Bool) (f : (I → Bool) → ℝ) :
    p.avg (fun ω => flag (restricts S x ω) * f ω) =
      p.avg (fun ω => flag (restricts S x ω)) * p.expose f S x := by
  rw [← p.refresh S (fun ω => flag (restricts S x ω) * f ω),← p.avg_mul_right]
  apply p.avg_congr
  intro y
  rw [show (fun z => flag (restricts S x (fill S y z)) * f (fill S y z)) =
      (fun z => flag (restricts S x y) * f (fill S y z)) from by
        funext z
        have hr : restricts S x (fill S y z) ↔ restricts S x y := by
          unfold restricts
          exact forall_congr' fun i => forall_congr' fun hi => by rw [fill_in hi]
        rw [hr], p.avg_mul]
  by_cases h : restricts S x y
  · rw [← p.expose_eq f h]
    rfl
  simp [flag,h]

end Papers.Shared.Coins
