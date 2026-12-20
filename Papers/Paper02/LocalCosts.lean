module

public import Papers.Paper02.Tests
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

variable {A : I → Type} [∀ i, Fintype (A i)] {P : Draw A}
  {w : V → W → ℝ} {hat : (∀ i, A i) → V → W → ℝ} {Φ : ℝ → ℝ}


namespace Tests

def reaches (H : SimpleGraph V) (X Y : Finset V) := Y.biUnion (nb H X)

def incidentPairs (H : SimpleGraph V) (X Y : Finset V) :=
  (Y.biUnion fun x => {x} ×ˢ nb H X x) ∪ (Y.biUnion fun y => nb H X y ×ˢ {y})

omit [Fintype V] in
theorem reaches_sub (H : SimpleGraph V) (X Y : Finset V) : reaches H X Y ⊆ X := by
  intro x h
  obtain ⟨y,_,he⟩ := Finset.mem_biUnion.mp h
  exact (mem_nb.mp he).1

omit [Fintype V] in
theorem reaches_card (hd : Deg H X d) (hy : Y ⊆ X) :
    ((reaches H X Y).card:ℝ) ≤ Y.card*d := by
  apply (Nat.cast_le.mpr Finset.card_biUnion_le).trans
  rw [Nat.cast_sum]
  simpa using Finset.sum_le_sum (s := Y) (fun y h => hd _ (hy h))

omit [Fintype V] in
theorem incident_card (hd : Deg H X d) (hy : Y ⊆ X) :
    ((incidentPairs H X Y).card:ℝ) ≤ 2*(Y.card*d) := by
  apply (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans
  rw [Nat.cast_add,two_mul]
  apply add_le_add <;> apply (Nat.cast_le.mpr Finset.card_biUnion_le).trans <;>
    simp only [Finset.card_product,Finset.card_singleton,one_mul,mul_one,Nat.cast_sum] <;>
    simpa using Finset.sum_le_sum (s := Y) (fun y h => hd _ (hy h))

omit [Fintype V] in
theorem incident_of {e : V × V} (he : e ∈ pairs H X) (h : e.1 ∈ Y ∨ e.2 ∈ Y) :
    e ∈ incidentPairs H X Y := by
  obtain ⟨⟨a,b⟩,c⟩ := mem_pairs.mp he
  rcases h with h|h
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e.1,h,Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _,mem_nb.mpr ⟨b,c⟩⟩⟩)
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e.2,h,Finset.mem_product.mpr
    ⟨mem_nb.mpr ⟨a,c.symm⟩,Finset.mem_singleton_self _⟩⟩)

variable {J : Type} [Fintype J]

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem dues_sub (a : J → Notice A) (Z : Finset J) (c : ℝ)
    (hc : ∀ j ∈ Z, (a j).cost S ≤ c) (hz : ∀ j, j ∉ Z → (a j).cost S = 0) :
    dues a S ≤ Z.card*c := by
  unfold dues
  rw [← Finset.sum_subset (Finset.subset_univ Z) (fun j _ hn => hz j hn)]
  simpa using Finset.sum_le_sum hc

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem price_cost (S R : Finset I) (E : (∀ i, A i) → Prop) (M b : ℝ) :
    (Notice.mk R E (price M b)).cost S ≤ price M b := by
  unfold Notice.cost flag
  split <;> simp [(price_pos M b).le]

omit [Fintype V] [Fintype W] [∀ i, Fintype (A i)] in
theorem disjoint_vicinity (h : S ⊆ tracks F.row Y)
    (hx : x ∈ F.X) (hy : y ∈ F.X)
    (hx' : x ∉ reaches F.H F.X Y) (hy' : y ∉ reaches F.H F.X Y) :
    Disjoint S (F.strip x y) := by
  refine Finset.disjoint_left.mpr fun i hi hh => ?_
  have hr := mem_tracks.mp (h hi)
  rcases Finset.mem_union.mp (mem_tracks.mp hh) with a|a
  · exact hx' (Finset.mem_biUnion.mpr ⟨_,hr,mem_nb.mpr ⟨hx,(mem_nb.mp a).2.symm⟩⟩)
  exact hy' (Finset.mem_biUnion.mpr ⟨_,hr,mem_nb.mpr ⟨hy,(mem_nb.mp a).2.symm⟩⟩)

theorem side_bound (hf : F.Valid) (P : Draw A) (hat : (∀ i, A i) → V → W → ℝ)
    (Φ : ℝ → ℝ) (hy : Y ⊆ F.X)
    (h : ∀ x ∈ F.X, ∀ y ∈ F.X, x ∉ Y → y ∉ Y → Disjoint S (F.strip x y)) :
    dues (side F P hat Φ) S ≤ 4*Y.card*F.d*price F.M F.d := by
  have h₁ : dues (row F P) S ≤ Y.card*price F.M F.d := by
    apply dues_sub
    · intro x _
      unfold row; split
      · exact price_cost .. 
      rw [quiet_cost]; exact (price_pos ..).le
    intro x hx
    unfold row
    split
    · rename_i hx'
      have hd := h x hx' x hx' hx hx
      simp only [Board.strip,Board.vicinity,Finset.union_idempotent] at hd
      simp [Notice.cost,flag,hd]
    exact quiet_cost _
  have h₂ : dues (lines F P hat Φ inside) S ≤ Y.card*price F.M F.d := by
    apply dues_sub
    · intro x _
      unfold lines; split
      · exact price_cost ..
      rw [quiet_cost]; exact (price_pos ..).le
    intro x hx
    unfold lines
    split
    · rename_i hx'
      simp [inside,Notice.cost,flag,h x hx' x hx' hx hx]
    exact quiet_cost _
  have h₃ : dues (edges F P hat inside) S ≤ (incidentPairs F.H F.X Y).card*price F.M F.d := by
    apply dues_sub
    · intro e _
      unfold edges; split
      · exact price_cost ..
      rw [quiet_cost]; exact (price_pos ..).le
    intro e he
    unfold edges
    split
    · rename_i he'
      have hv := (mem_pairs.mp he').1
      have hd := h _ hv.1 _ hv.2 (fun t => he (incident_of he' (.inl t)))
        (fun t => he (incident_of he' (.inr t)))
      simp [inside,Notice.cost,flag,hd]
    exact quiet_cost _
  rw [side,dues_join,dues_join]
  have hp := (price_pos F.M F.d).le
  have h₄ := mul_le_mul_of_nonneg_right (incident_card hf.dh hy) hp
  have h₅ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hf.large.one.trans hf.md) (Nat.cast_nonneg (α := ℝ) Y.card)) hp
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem side_all (hf : F.Valid) (P : Draw A) (hat : (∀ i, A i) → V → W → ℝ)
    (Φ : ℝ → ℝ) (S : Finset I) :
    dues (side F P hat Φ) S ≤ 4*F.n*F.d*price F.M F.d := by
  have h := side_bound (S := S) hf P hat Φ (Finset.Subset.refl _) (fun _ hx _ _ h => (h hx).elim)
  rw [hf.xm] at h
  apply h.trans
  have := hf.dp
  have := price_pos F.M F.d
  gcongr
  exact hf.mn

theorem side_few (hf : F.Valid) (P : Draw A) (hat : (∀ i, A i) → V → W → ℝ)
    (Φ : ℝ → ℝ) (ha : FewRows F S) :
    dues (side F P hat Φ) S ≤ 8*smallCost F.M := by
  obtain ⟨R,hR,hc,hs⟩ := ha
  have h := side_bound hf P hat Φ (reaches_sub F.H F.X R) (fun _ a _ b c d =>
    disjoint_vicinity hs a b c d)
  have hb := (reaches_card hf.dh hR).trans (mul_le_mul_of_nonneg_right hc hf.dp.le)
  have hp := price_tiny_lower hf.large hf.dl (show 3 ≤ 4 by decide)
  linarith only [h,hp,mul_le_mul_of_nonneg_right hb (mul_nonneg hf.dp.le (price_pos F.M F.d).le)]

end Tests

end Papers.Paper02
