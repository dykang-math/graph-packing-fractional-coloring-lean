module

public import Papers.Paper02.RoundData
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

variable [Fintype I] [Fintype V] [Fintype W] {F : Board V W I} {S T : Finset I}


namespace Board

def meets (F : Board V W I) (x y : V) (u v : W) :=
  (F.linked x u ∪ F.linked x v) ∪ (F.linked y u ∪ F.linked y v)

def multiple (F : Board V W I) (x y : V) (u v : W) (i : I) :=
  ((F.H.Adj (F.row i) x ∨ F.H.Adj (F.row i) y) ∧ F.G.Adj (F.col i) u ∧ F.G.Adj (F.col i) v) ∨
  (F.H.Adj (F.row i) x ∧ F.H.Adj (F.row i) y ∧ (F.G.Adj (F.col i) u ∨ F.G.Adj (F.col i) v))

def overlap (F : Board V W I) (x y : V) (u v : W) :=
  Finset.univ.filter (F.multiple x y u v)

def sources (F : Board V W I) (x y : V) (u v : W) (k : Bool × Bool) :=
  F.linked (if k.1 then x else y) (if k.2 then u else v)

omit [Fintype V] [Fintype W] in
theorem meets_strip (F : Board V W I) (x y : V) (u v : W) :
    F.meets x y u v ⊆ F.strip x y := by
  have hy (u : W) : F.linked y u ⊆ F.strip x y :=
    Finset.inter_subset_left.trans (tracks_mono _ Finset.subset_union_right)
  exact Finset.union_subset
    (Finset.union_subset (F.linked_strip ..) (F.linked_strip ..))
    (Finset.union_subset (hy u) (hy v))

omit [Fintype V] [Fintype W] in
theorem source_sub (F : Board V W I) (x y : V) (u v : W) (k : Bool × Bool) :
    F.sources x y u v k ⊆ F.meets x y u v := by
  rcases k with ⟨_|_,_|_⟩ <;> intro i hi <;>
    simp only [sources,Bool.false_eq_true,ite_false,ite_true] at hi <;>
    simp only [meets,Finset.mem_union] <;> tauto

omit [Fintype V] [Fintype W] in
theorem distinct_sources (F : Board V W I) (x y : V) (u v : W) (j k : Bool × Bool)
    (hne : j ≠ k) :
    Disjoint (F.sources x y u v j \ F.overlap x y u v)
      (F.sources x y u v k \ F.overlap x y u v) := by
  refine Finset.disjoint_left.mpr fun i hi hi' => ?_
  obtain ⟨a,hn⟩ := Finset.mem_sdiff.mp hi
  refine hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
  have b := (Finset.mem_sdiff.mp hi').1
  have c := (mem_linked.mp a).1.2.symm
  have d := (mem_linked.mp a).2.2.symm
  have e := (mem_linked.mp b).1.2.symm
  have f := (mem_linked.mp b).2.2.symm
  clear hi' a b
  unfold multiple
  rcases j with ⟨_|_,_|_⟩ <;> rcases k with ⟨_|_,_|_⟩ <;>
    simp only [Bool.false_eq_true,ite_false,ite_true] at c d e f <;>
    first | exact (hne rfl).elim | tauto

theorem Valid.meets_le (h : F.Valid) (hx : x ∈ F.X) (hy : y ∈ F.X)
    (hu : u ∈ F.U) (hv : v ∈ F.U) : F.weight (F.meets x y u v) ≤ 16*F.M^2 := by
  refine (h.union _ _).trans ((add_le_add (h.union _ _) (h.union _ _)).trans ?_)
  linarith only [h.linked_le hx hu,h.linked_le hx hv,h.linked_le hy hu,h.linked_le hy hv]

omit [Fintype I] [Fintype V] [Fintype W] in
theorem multiple_le (F : Board V W I) (x y : V) (u v : W) (i : I) :
    flag (F.multiple x y u v i) ≤
      (flag (F.H.Adj (F.row i) x) + flag (F.H.Adj (F.row i) y)) *
        (flag (F.G.Adj (F.col i) u) * flag (F.G.Adj (F.col i) v)) +
      (flag (F.H.Adj (F.row i) x) * flag (F.H.Adj (F.row i) y)) *
        (flag (F.G.Adj (F.col i) u) + flag (F.G.Adj (F.col i) v)) := by
  by_cases h₁ : F.H.Adj (F.row i) x <;> by_cases h₂ : F.H.Adj (F.row i) y <;>
    by_cases h₃ : F.G.Adj (F.col i) u <;> by_cases h₄ : F.G.Adj (F.col i) v <;>
    norm_num [multiple,flag,h₁,h₂,h₃,h₄]

end Board

omit [Fintype V] in
theorem double_flag (X : Finset V) (r : V → Prop) :
    ∑ x ∈ X, ∑ y ∈ X, (flag (r x) + flag (r y)) =
      2 * X.card * (∑ x ∈ X, flag (r x)) := by
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  ring

omit [Fintype V] [Fintype W] in
theorem factor_rectangle (X : Finset V) (U : Finset W) (r : V → V → ℝ) (c : W → W → ℝ) :
    (∑ x ∈ X, ∑ y ∈ X, ∑ u ∈ U, ∑ v ∈ U, r x y * c u v) =
      (∑ x ∈ X, ∑ y ∈ X, r x y) * ∑ u ∈ U, ∑ v ∈ U, c u v := by
  simp only [← Finset.mul_sum,← Finset.sum_mul]

omit [Fintype V] in
theorem degree_flag (H : SimpleGraph V) (X : Finset V) (x : V) :
    ∑ y ∈ X, flag (H.Adj x y) = ((nb H X x).card:ℝ) := by
  simp only [flag,nb,Finset.sum_boole]

theorem Board.Valid.multiple_sum (h : F.Valid) (i : I) :
    ∑ x ∈ F.X, ∑ y ∈ F.X, ∑ u ∈ F.U, ∑ v ∈ F.U, flag (F.multiple x y u v i)
      ≤ 2*F.n*F.d*F.b^2 + 2*F.n*F.b*F.d^2 := by
  apply (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun u _ =>
    Finset.sum_le_sum fun v _ => F.multiple_le x y u v i).trans
  simp only [Finset.sum_add_distrib]
  rw [factor_rectangle,factor_rectangle,double_flag,double_flag,
    ← Finset.sum_mul_sum,← Finset.sum_mul_sum,degree_flag,degree_flag,h.xm,h.um]
  have hm := h.mp
  have hn := h.np
  have hd := h.dp
  have hb := h.bp
  rw [mul_comm _ (2*F.m*_ : ℝ),← sq,← sq]
  gcongr <;> first | exact h.mn | exact h.dh _ (h.rx i) | exact h.dg _ (h.cu i)

end Papers.Paper02
