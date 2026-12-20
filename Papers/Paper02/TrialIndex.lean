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

variable {Q : V → W → ℝ}

def positiveEntries (X : Finset V) (U : Finset W) (Q : V → W → ℝ) :=
  (X ×ˢ U).filter fun e => 0 < Q e.1 e.2

abbrev Entry (X : Finset V) (U : Finset W) (Q : V → W → ℝ) := ↥(positiveEntries X U Q)

def matrixBoard (H : SimpleGraph V) (G : SimpleGraph W) (X : Finset V) (U : Finset W)
    (M d b n : ℝ) (Q : V → W → ℝ) : Board V W (Entry X U Q) :=
  ⟨H,G,X,U,M,n,X.card,d,b,fun i => i.val.1,fun i => i.val.2,fun i => Q i.val.1 i.val.2⟩

theorem entry_spec (i : Entry X U Q) : (i.val.1 ∈ X ∧ i.val.2 ∈ U) ∧ 0 < Q i.val.1 i.val.2 :=
  ⟨Finset.mem_product.mp (Finset.mem_filter.mp i.property).1,(Finset.mem_filter.mp i.property).2⟩

theorem entry_sum (hq : Doubly X U Q) (f : V → W → ℝ) :
    (∑ i : Entry X U Q, Q i.val.1 i.val.2 * f i.val.1 i.val.2) =
      ∑ x ∈ X, ∑ u ∈ U, Q x u * f x u := by
  rw [Finset.sum_coe_sort (positiveEntries X U Q) (fun e => Q e.1 e.2 * f e.1 e.2),
    ← Finset.sum_product']
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hn
  have hh := Finset.mem_product.mp hi
  have hz := (hq.1 _ hh.1 _ hh.2).antisymm'
    (le_of_not_gt fun hp => hn (Finset.mem_filter.mpr ⟨hi,hp⟩))
  rw [hz,zero_mul]

theorem matrix_rows (hq : Doubly X U Q) (hx : x ∈ X) :
    (matrixBoard H G X U M d b n Q).weight (tracks (fun i : Entry X U Q => i.val.1) {x}) = 1 := by
  have e := entry_sum hq (fun y _ => flag (y = x))
  rw [Board.weight,tracks,Finset.sum_filter]
  simp only [flag,mul_ite,mul_one,mul_zero,← Finset.ite_sum_zero,
    Finset.sum_ite_eq',hx,ite_true,hq.2.1 x hx] at e
  simpa only [Finset.mem_singleton,matrixBoard] using e

theorem matrix_cols (hq : Doubly X U Q) (hu : u ∈ U) :
    (matrixBoard H G X U M d b n Q).weight (tracks (fun i : Entry X U Q => i.val.2) {u}) = 1 := by
  have e := entry_sum hq (fun _ v => flag (v = u))
  rw [Board.weight,tracks,Finset.sum_filter]
  simp only [flag,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',hu,ite_true,hq.2.2 u hu] at e
  simpa only [Finset.mem_singleton,matrixBoard] using e

variable [Fintype V] [Fintype W]

theorem max_card (H : SimpleGraph V) [DecidableRel H.Adj] : H.maxDegree ≤ Fintype.card V := by
  apply H.maxDegree_le_of_forall_degree_le
  intro x
  rw [← H.card_neighborFinset_eq_degree]
  exact Finset.card_le_univ _

theorem matrix_valid (hn : (Fintype.card V:ℝ) = n) (hn' : (Fintype.card W:ℝ) = n)
    (dh : Deg H X d) (dg : Deg G U b) (hr : Regime M d b n)
    (hj : j ≤ last M) (hs : Shape H G X U M d b n j)
    (hq : Doubly X U Q) (hu : ∀ x ∈ X, ∀ u ∈ U, Q x u ≤ 2*M/X.card) :
    (matrixBoard H G X U M d b n Q).Valid := by
  have hw : Window M n X.card j := ⟨hr.large,hr.np,hj,hs.2.1⟩
  refine ⟨hr.large,hr.low,hr.low.trans hr.db,hr.db.trans hr.bn,hr.bn,hr.product,
    hn,hn',rfl,congrArg Nat.cast hs.1.symm,hw.nm,dh,dg,
    hs.2.2.1.tight hw hr.dp.le,hs.2.2.2.tight hw hr.bp.le,
    fun i => (entry_spec i).1.1,fun i => (entry_spec i).1.2,
    fun i k a c => Subtype.ext (Prod.ext a c),fun i => (entry_spec i).2.le,
    fun i => hu _ (entry_spec i).1.1 _ (entry_spec i).1.2,?_,?_⟩
  · exact fun _ hx => matrix_rows hq hx
  exact fun _ hu => matrix_cols hq hu

end Papers.Paper02
