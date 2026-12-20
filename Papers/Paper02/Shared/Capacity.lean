module

public import Papers.Paper02.Shared.Matrix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
variable {V W : Type*} {X R : Finset V} {U C : Finset W} {w Q : V → W → ℝ} {M m η : ℝ}

namespace Capacity

theorem sum_gap (Q : V → W → ℝ) (X : Finset V) (U : Finset W) :
    ∑ x ∈ X, gap U Q x = (X.card:ℝ) - rect Q X U := by simp [gap,rect,Finset.sum_sub_distrib]

theorem card_compl_real {s t : Finset V} (hs : s ⊆ t) :
    ((t \ s).card:ℝ) = t.card - (s.card:ℝ) := by
  rw [Finset.card_sdiff_of_subset hs,Nat.cast_sub (Finset.card_le_card hs)]

theorem gaps_zero (he : X.card = U.card)
    (hr : ∀ x ∈ X, gap U Q x ≤ 0) (hc : ∀ u ∈ U, 0 ≤ gap X (flip Q) u) :
    (∀ x ∈ X, ∑ u ∈ U, Q x u = 1) ∧ (∀ u ∈ U, ∑ x ∈ X, Q x u = 1) := by
  have h1 := Finset.sum_nonpos hr
  have h2 := Finset.sum_nonneg hc
  have h3 : ∑ x ∈ X, gap U Q x = ∑ u ∈ U, gap X (flip Q) u := by
    rw [sum_gap,sum_gap,he,rect_transpose]
  have z1 := (Finset.sum_eq_zero_iff_of_nonpos hr).mp (h1.antisymm (h3.symm ▸ h2))
  have z2 := (Finset.sum_eq_zero_iff_of_nonneg hc).mp ((h3 ▸ h1).antisymm h2)
  exact ⟨fun x hx => (sub_eq_zero.mp (z1 x hx)).symm,fun u hu => (sub_eq_zero.mp (z2 u hu)).symm⟩

/-- An unsatisfied margin determines a violated cut at a least-squares minimum. -/
theorem cut_at_min (he : X.card = U.card)
    (hq : Q ∈ Set.Icc 0 w)
    (hmin : ∀ x ∈ X, ∀ u ∈ U,
      (0 < gap U Q x + gap X (flip Q) u → Q x u = w x u) ∧
      (gap U Q x + gap X (flip Q) u < 0 → Q x u = 0))
    (cut : ∀ R ⊆ X, ∀ C ⊆ U, (R.card:ℝ) + C.card - U.card ≤ rect w R C) :
    Doubly X U Q := by
  let R := X.filter fun x => 0 < gap U Q x
  let D := U.filter fun u => gap X (flip Q) u < 0
  have hr : R ⊆ X := Finset.filter_subset _ _
  have hd : D ⊆ U := Finset.filter_subset _ _
  have heq : rect Q R (U \ D) = rect w R (U \ D) := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨hu,hd'⟩ := Finset.mem_sdiff.mp hu
    have hg : 0 ≤ gap X (flip Q) u :=
      le_of_not_gt fun g => hd' (Finset.mem_filter.mpr ⟨hu,g⟩)
    exact (hmin x (hr hx) u hu).1 (add_pos_of_pos_of_nonneg (Finset.mem_filter.mp hx).2 hg)
  have hzero : rect (flip Q) D (X \ R) = 0 := by
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun x hx => ?_
    obtain ⟨hx,hr'⟩ := Finset.mem_sdiff.mp hx
    have hg : gap U Q x ≤ 0 :=
      le_of_not_gt fun g => hr' (Finset.mem_filter.mpr ⟨hx,g⟩)
    exact (hmin x hx u (hd hu)).2 (add_neg_of_nonpos_of_neg hg (Finset.mem_filter.mp hu).2)
  have hs : ∑ x ∈ R, gap U Q x ≤ ∑ u ∈ D, gap X (flip Q) u := by
    have h := cut R hr (U \ D) Finset.sdiff_subset
    rw [card_compl_real hd,← heq] at h
    have h' := rect_sdiff (flip Q) D hr
    rw [hzero,rect_transpose,rect_transpose] at h'
    rw [sum_gap,sum_gap,rect_transpose]
    linarith only [h,h',rect_sdiff Q R hd]
  have hp (x) (hx : x ∈ R) : 0 < gap U Q x := (Finset.mem_filter.mp hx).2
  have hn (u) (hu : u ∈ D) : gap X (flip Q) u < 0 := (Finset.mem_filter.mp hu).2
  have hz := (Finset.sum_nonneg (fun x hx => (hp x hx).le)).trans hs
  have hz' := hs.trans (Finset.sum_nonpos (fun u hu => (hn u hu).le))
  refine ⟨fun x _ u _ => hq.1 x u,gaps_zero he ?_ ?_⟩
  · intro x hx
    by_contra! h
    exact (Finset.sum_pos hp ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩⟩).not_ge hz'
  intro u hu
  by_contra! h
  exact (Finset.sum_neg hn ⟨u,Finset.mem_filter.mpr ⟨hu,h⟩⟩).not_ge hz

end Capacity

/-- Real capacitated transportation, with unit margins on both sides. -/
theorem doubly_of_cuts [Fintype V] [Fintype W] (he : X.card = U.card)
    (hw : ∀ x ∈ X, ∀ u ∈ U, 0 ≤ w x u)
    (cut : ∀ R ⊆ X, ∀ C ⊆ U, (R.card:ℝ) + C.card - U.card ≤ rect w R C) :
    ∃ Q, Doubly X U Q ∧ ∀ x ∈ X, ∀ u ∈ U, Q x u ≤ w x u := by
  let c (x : V) (u : W) := max (w x u) 0
  obtain ⟨Q,hq,hmin⟩ := Capacity.optimal X U (w := c) fun _ _ => le_max_right _ _
  refine ⟨Q,Capacity.cut_at_min he hq hmin (fun R hr C hc =>
    (cut R hr C hc).trans (rect_mono fun _ _ _ _ => le_max_left _ _)),?_⟩
  exact fun x hx u hu => (hq.2 x u).trans (max_le le_rfl (hw x hx u hu))

end Papers.Paper02
