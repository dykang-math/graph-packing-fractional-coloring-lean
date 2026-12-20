module

public import Papers.Paper02.Commitments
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

open Papers.Shared
variable {e z : V ≃ W} {B : Arena V W} {φ : V → W → ℝ}


namespace Rotation

def out (a : V → V → ℝ) (X : Finset V) (x : V) := X.filter fun y => 0 < a x y

def incoming (a : V → V → ℝ) (Y : Finset V) (z : V) := Y.filter fun y => 0 < a y z

def reached (a : V → V → ℝ) (X Y : Finset V) (d : ℝ) :=
  X.filter fun z => d+1 < ((incoming a Y z).card:ℝ)

structure Rich (X : Finset V) (a : V → V → ℝ) (M m : ℝ) : Prop where
  bounds : InBox X X a M
  spread : Spread X X a m M
  total : ∀ x ∈ X, 13*m/16 ≤ ∑ y ∈ X, a x y

variable {a : V → V → ℝ} {Z : Finset V}

theorem sum_support_upper (X : Finset V) (f : V → ℝ) (h : ∀ x ∈ X, f x ≤ M) :
    ∑ x ∈ X, f x ≤ (X.filter (fun x => 0 < f x)).card*M := by
  let S := X.filter fun x => 0 < f x
  have h₁ : ∑ x ∈ S, f x ≤ (S.card:ℝ)*M := by
    simpa using Finset.sum_le_sum (s := S) fun x hx => h x (Finset.mem_filter.mp hx).1
  have h₂ : ∑ x ∈ X \ S, f x ≤ 0 := by
    apply Finset.sum_nonpos
    intro x hx
    have g := Finset.mem_sdiff.mp hx
    exact le_of_not_gt fun ht => g.2 (Finset.mem_filter.mpr ⟨g.1,ht⟩)
  rw [← Finset.sum_sdiff (f := f) (show S ⊆ X from Finset.filter_subset _ _)]
  exact (add_le_of_nonpos_left h₂).trans h₁

theorem Rich.out_size (h : Rich X a M m) (hm : 0 < M) (hp : 0 < m) (hx : x ∈ X) :
    m/(2*M) ≤ (out a X x).card := by
  have h₀ : 13*m/16 ≤ (out a X x).card*M :=
    (h.total x hx).trans (sum_support_upper X _ fun y hy => (h.bounds x hx y hy).2)
  rw [div_le_iff₀ (by positivity)]
  linarith only [hp,h₀]

theorem Rich.few_weight (h : Rich X a M m) (hy : Y ⊆ X) (hm : 0 < M) (hd : 0 ≤ d)
    (hc : (X.card:ℝ) = m) :
    rect a Y (X \ reached a X Y d) ≤ m*((d+1)*M) := by
  let Z := reached a X Y d
  have h0 (z) (hz : z ∈ X \ Z) : ∑ y ∈ Y, a y z ≤ (d+1)*M := by
    obtain ⟨hz,he⟩ := Finset.mem_sdiff.mp hz
    have hs : ((incoming a Y z).card:ℝ) ≤ d+1 :=
      le_of_not_gt fun ht => he (Finset.mem_filter.mpr ⟨hz,ht⟩)
    exact (sum_support_upper Y _ (fun y h' => (h.bounds y (hy h') z hz).2)).trans
      (mul_le_mul_of_nonneg_right hs hm.le)
  rw [← rect_transpose]
  apply (Finset.sum_le_sum h0).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
    (Finset.card_le_card Finset.sdiff_subset)).trans_eq hc) (by positivity)

theorem Rich.many (h : Rich X a M m) (hc : (X.card:ℝ) = m)
    (hm : 2 ≤ M) (hp : 0 < m) (hd : 0 ≤ d) (hl : 32*M^2*(d+1) ≤ m)
    (hx : x ∈ X) :
    2*m/3 ≤ (reached a X (out a X x) d).card := by
  let Y := out a X x
  let Z := reached a X Y d
  have hy : Y ⊆ X := Finset.filter_subset _ _
  have hz : Z ⊆ X := Finset.filter_subset _ _
  have hM : 0 < M := by linarith only [hm]
  have hY := h.out_size hM hp hx
  have hypos : 0 < (Y.card:ℝ) := (by positivity : 0 < m/(2*M)).trans_le hY
  have h0 := h.few_weight hy hM hd hc
  have h1 := h.spread Y hy Z hz hY
  have h2 : (Y.card:ℝ)*(13*m/16) ≤ rect a Y X := by
    simpa [rect] using Finset.sum_le_sum (s := Y) (fun y hh => h.total y (hy hh))
  have h3 := rect_sdiff a Y hz
  have h4 : m/(8*M) ≤ m/16 := by
    exact div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith only [hm])
  have h5 : (d+1)*M ≤ Y.card/16 := by
    apply le_of_mul_le_mul_left _ hM
    have hY' : m ≤ (Y.card:ℝ)*(2*M) := (div_le_iff₀ (by positivity)).mp hY
    linarith only [hY',hl]
  apply le_of_mul_le_mul_left _ hypos
  change _ ≤ (Y.card:ℝ)*Z.card
  change rect a Y (X \ Z) ≤ _ at h0
  linarith only [h0,h1,h2,h3,mul_le_mul_of_nonneg_left h4 hypos.le,
    mul_le_mul_of_nonneg_left h5 hp.le,mul_pos hp hypos]

def closed (H : SimpleGraph V) (X : Finset V) (x : V) := insert x (nb H X x)

theorem closed_le (hd : Deg H X d) (hx : x ∈ X) : ((closed H X x).card:ℝ) ≤ d+1 := by
  exact (Nat.cast_le.mpr (Finset.card_insert_le _ _)).trans
    (by rw [Nat.cast_add,Nat.cast_one]; exact add_le_add_left (hd x hx) _)

theorem escape (hy : Y ⊆ X) (hd : Deg H X d) (hx : x ∈ X) (h : d+1 < Y.card) :
    ∃ y ∈ Y, y ≠ x ∧ ¬H.Adj x y := by
  have hc : (closed H X x).card < Y.card := Nat.cast_lt.mp ((closed_le hd hx).trans_lt h)
  obtain ⟨y,hy',he⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨y,hy',fun t => he (Finset.mem_insert.mpr (.inl t)),
    fun a => he (Finset.mem_insert.mpr (.inr (mem_nb.mpr ⟨hy hy',a⟩)))⟩

end Rotation

end Papers.Paper02
