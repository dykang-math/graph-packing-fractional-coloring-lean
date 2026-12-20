module

public import Papers.Paper02.DiscountDrift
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


variable {w : V → W → ℝ} {k : ℕ}

def Thin (F : Board V W I) (w : V → W → ℝ) :=
  ∀ i, F.q i ≤ (2/F.m)*w (F.row i) (F.col i)

omit [Fintype I] [Fintype V] [Fintype W] in
theorem Thin.rev (h : Thin F w) : Thin F.rev (flip w) := h

omit [Fintype W] in
theorem sum_pairs (G : SimpleGraph W) (U : Finset W) (f : W → W → ℝ) :
    ∑ p ∈ pairs G U, f p.1 p.2 = ∑ u ∈ U, ∑ v ∈ nb G U u, f u v := by
  simp only [pairs,nb,Finset.sum_filter,Finset.sum_product]

theorem Board.Valid.linked_cells (hf : F.Valid) (hw : InBox F.X F.U w F.M)
    (hq : Thin F w) (x : V) (u : W) :
    F.weight (F.linked x u) ≤
      (2/F.m)*∑ y ∈ nb F.H F.X x, ∑ v ∈ nb F.G F.U u, w y v := by
  let a := fun i => (F.row i,F.col i)
  have hi : Function.Injective a :=
    fun i j h => hf.inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hs : (F.linked x u).image a ⊆ nb F.H F.X x ×ˢ nb F.G F.U u := by
    intro p hp
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr (Board.mem_area.mp h)
  apply (Finset.sum_le_sum (s := F.linked x u) (fun i _ => hq i)).trans
  rw [← Finset.mul_sum,← Finset.sum_product']
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) hf.mp.le)
  rw [← Finset.sum_image (f := fun p => w p.1 p.2) hi.injOn]
  apply Finset.sum_le_sum_of_subset_of_nonneg hs
  intro p hp _
  obtain ⟨hy,hv⟩ := Finset.mem_product.mp hp
  exact (hw _ (mem_nb.mp hy).1 _ (mem_nb.mp hv).1).1

omit [Fintype W] [Fintype V] in
theorem group_by_edge (H : SimpleGraph V) (G : SimpleGraph W) (X : Finset V)
    (U : Finset W) (w : V → W → ℝ) (x : V) (hb : 0 < b) (hn : 0 < n) :
    (∑ u ∈ U, w x u * ∑ y ∈ nb H X x, ∑ v ∈ nb G U u, w y v) =
      b*n*∑ y ∈ nb H X x, edge G U w b n x y := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [edge,mul_div_cancel₀ _ (mul_pos hb hn).ne',sum_pairs G U (fun u v => w x u*w y v)]

theorem Board.Valid.paired_cost (hf : F.Valid) (hw : InBox F.X F.U w F.M)
    (hq : Thin F w) (hx : x ∈ F.X) :
    ∑ u ∈ F.U, w x u*F.weight (F.linked x u) ≤
      4*(F.d*F.b)*worst F.H F.G F.X F.U w F.b F.n x := by
  let E := worst F.H F.G F.X F.U w F.b F.n x
  have hm := hf.mp
  have hn := hf.np
  have hb := hf.bp
  have he : 0 ≤ E := worst_nonneg
  have hc : ∑ y ∈ nb F.H F.X x, edge F.G F.U w F.b F.n x y ≤
      (2*F.m*F.d/F.n)*E := by
    apply (Finset.sum_le_sum (s := nb F.H F.X x) (f := fun y => edge F.G F.U w F.b F.n x y)
      (g := fun _ => E) fun _ hy => edge_le_worst (mem_nb.mp hy).1 (mem_nb.mp hy).2).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hf.dh' x hx) he
  calc
    _ ≤ (2/F.m)*∑ u ∈ F.U, w x u * ∑ y ∈ nb F.H F.X x, ∑ v ∈ nb F.G F.U u, w y v := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hf.linked_cells hw hq _ _) (hw x hx u hu).1
    _ ≤ 2/F.m*(F.b*F.n*((2*F.m*F.d/F.n)*E)) := by
      rw [group_by_edge _ _ _ _ _ _ hb hn]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)
    _ = _ := by unfold E; field_simp; ring

end Papers.Paper02
