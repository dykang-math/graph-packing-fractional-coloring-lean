module

public import Papers.Paper02.Balance
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
variable {V W : Type*} {X R : Finset V} {U C : Finset W} {w Q : V → W → ℝ} {M m η : ℝ}

def center (w : V → W → ℝ) (x : V) (u : W) := w x u - 1

def cell4 (w : V → W → ℝ) (x y : V) (u v : W) :=
  w x u * w x v * w y u * w y v

def raw4 (w : V → W → ℝ) (X : Finset V) (U : Finset W) :=
  ∑ x ∈ X, ∑ y ∈ X, (∑ u ∈ U, w x u * w y u)^2

def fourth (w : V → W → ℝ) (X : Finset V) (U : Finset W) (n : ℝ) :=
  raw4 (center w) X U / n^4

theorem raw4_expansion (w : V → W → ℝ) (X : Finset V) (U : Finset W) :
    raw4 w X U = ∑ x ∈ X, ∑ y ∈ X, ∑ u ∈ U, ∑ v ∈ U, cell4 w x y u v := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [sq,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  unfold cell4
  ring

theorem raw4_transpose (w : V → W → ℝ) (X : Finset V) (U : Finset W) :
    raw4 (flip w) U X = raw4 w X U := by
  rw [raw4_expansion,raw4_expansion]
  simp_rw [← Finset.sum_product' X X,← Finset.sum_product' U U]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun xy _ => Finset.sum_congr rfl fun uv _ => ?_
  simp only [cell4,flip]
  ring

theorem fourth_transpose (w : V → W → ℝ) (X : Finset V) (U : Finset W) (n : ℝ) :
    fourth (flip w) U X n = fourth w X U n :=
  congrArg (· / n^4) (raw4_transpose (center w) X U)

theorem raw4_nonneg (w : V → W → ℝ) (X : Finset V) (U : Finset W) :
    0 ≤ raw4 w X U :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem raw4_mono_rows (w : V → W → ℝ) (hr : R ⊆ X) (U : Finset W) :
    raw4 w R U ≤ raw4 w X U := by
  simp only [raw4,← Finset.sum_product']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.product_subset_product hr hr)
    (fun i _ _ => sq_nonneg _)

theorem fourth_delete (w : V → W → ℝ) (hr : R ⊆ X) (hc : C ⊆ U) (n : ℝ) :
    fourth w R C n ≤ fourth w X U n := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (raw4_mono_rows _ hr C).trans
  rw [← raw4_transpose,← raw4_transpose _ X U]
  exact raw4_mono_rows _ hc _

theorem fourth_congr (hw : ∀ x ∈ X, ∀ u ∈ U, w x u = Q x u) (n : ℝ) :
    fourth w X U n = fourth Q X U n := by
  unfold fourth raw4 center
  congr 1
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  congr 1
  exact Finset.sum_congr rfl fun u hu => by rw [hw x hx u hu,hw y hy u hu]

/-- Two applications of Cauchy-Schwarz, with all diagonal pairs retained. -/
theorem rect_pow_four (w : V → W → ℝ) (hr : R ⊆ X) (hc : C ⊆ U) :
    rect w R C ^ 4 ≤ (R.card:ℝ)^2 * C.card^2 * raw4 w X U := by
  let z (x : V) := ∑ u ∈ C, w x u
  have h₁ : rect w R C ^ 2 ≤ (R.card:ℝ)*∑ x ∈ X, z x ^ 2 := by
    refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact Finset.sum_le_sum_of_subset_of_nonneg hr fun _ _ _ => sq_nonneg _
  let g (uv : W × W) := ∑ x ∈ X, w x uv.1 * w x uv.2
  have e : ∑ x ∈ X, z x ^ 2 = ∑ uv ∈ C ×ˢ C, g uv := by
    rw [Finset.sum_comm (s := C ×ˢ C)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [z,sq,Finset.sum_mul_sum,Finset.sum_product]
  have h₂ : (∑ x ∈ X, z x ^ 2)^2 ≤ (C.card:ℝ)^2 * raw4 w X U := by
    rw [e,← raw4_transpose]
    apply sq_sum_le_card_mul_sum_sq.trans
    rw [Finset.card_product,Nat.cast_mul,← sq]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simp only [raw4,← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.product_subset_product hc hc)
      fun _ _ _ => sq_nonneg _
  rw [show 4 = 2*2 by decide,pow_mul,mul_assoc]
  refine (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)

end Papers.Paper02
