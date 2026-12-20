module

public import Papers.Paper02.FourCycle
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

variable {a : V → V → ℝ} {P Q : SimpleGraph V} {r c : ℝ}

def Forbidden (H P Q : SimpleGraph V) (X : Finset V) (x y : V) :=
  x = y ∨ H.Adj x y ∨ ∃ z ∈ X, P.Adj x z ∧ Q.Adj y z

def clip (H P Q : SimpleGraph V) (X : Finset V) (a : V → V → ℝ) (x y : V) :=
  if Forbidden H P Q X x y then 0 else a x y

theorem flip_clip (H P Q : SimpleGraph V) (X : Finset V) (a : V → V → ℝ) :
    flip (clip H P Q X a) = clip H Q P X (flip a) := by
  funext x y
  have h : Forbidden H P Q X y x ↔ Forbidden H Q P X x y := by
    unfold Forbidden
    rw [eq_comm (a := y) (b := x),H.adj_comm (u := y) (v := x)]
    exact or_congr Iff.rfl (or_congr Iff.rfl
      (exists_congr fun _ => and_congr Iff.rfl and_comm))
  simp [flip,clip,h]

theorem clip_pos (h : 0 < clip H P Q X a x y) :
    0 < a x y ∧ x ≠ y ∧ ¬ H.Adj x y ∧ ∀ z ∈ X, P.Adj x z → ¬ Q.Adj y z := by
  unfold clip at h
  split at h
  · exact (lt_irrefl _ h).elim
  rename_i hn
  exact ⟨h,fun e => hn (.inl e),fun e => hn (.inr (.inl e)),
    fun z hz t u => hn (.inr (.inr ⟨z,hz,t,u⟩))⟩

theorem clip_arcs (H P Q : SimpleGraph V) (X : Finset V) (a : V → V → ℝ) :
    Arcs H X (clip H P Q X a) :=
  fun _ _ _ _ h => ⟨(clip_pos h).2.1,(clip_pos h).2.2.1⟩

theorem forbidden_card (hd : Deg H X d) (hr : Deg P X r) (hc : Deg Q X c)
    (hp : 0 ≤ c) (hx : x ∈ X) :
    ((X.filter (Forbidden H P Q X x)).card:ℝ) ≤ d+1+r*c := by
  have hs : X.filter (Forbidden H P Q X x) ⊆ closed H X x ∪ (nb P X x).biUnion (nb Q X) := by
    intro y hy
    obtain ⟨hy,h⟩ := Finset.mem_filter.mp hy
    rcases h with h|h|⟨z,hz,a,b⟩
    · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (.inl h.symm))
    · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (.inr (mem_nb.mpr ⟨hy,h⟩)))
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨z,mem_nb.mpr ⟨hz,a⟩,mem_nb.mpr ⟨hy,b.symm⟩⟩)
  apply (Nat.cast_le.mpr ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))).trans
  rw [Nat.cast_add]
  apply add_le_add (closed_le hd hx)
  apply (Nat.cast_le.mpr Finset.card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hr x hx) hp)
  simpa using Finset.sum_le_sum (s := nb P X x) (fun y hy => hc y ((nb_sub ..) hy))

theorem clip_rich (hd : Deg H X d) (hr : Deg P X r) (hc : Deg Q X c)
    (hp : 0 ≤ c) (hm : 0 < M) (hl : M*(d+1+r*c) ≤ m/16)
    (hw : InBox X X a M) (hs : Spread X X a m M)
    (hh : ∀ x ∈ X, 7*m/8 ≤ ∑ y ∈ X, a x y) :
    Rich X (clip H P Q X a) M m := by
  refine ⟨?_,hs.mono ?_,?_⟩
  · intro x hx y hy
    unfold clip
    split
    · exact ⟨le_rfl,hm.le⟩
    exact hw _ hx _ hy
  · intro x hx y hy
    unfold clip
    split
    · exact (hw _ hx _ hy).1
    exact le_rfl
  intro x hx
  have hcost : ∑ y ∈ X, (a x y - clip H P Q X a x y) ≤ m/16 := by
    calc
      _ ≤ ∑ y ∈ X, if Forbidden H P Q X x y then M else 0 := by
        refine Finset.sum_le_sum fun y hy => ?_
        unfold clip
        split <;> simp [(hw _ hx _ hy).2]
      _ = M*((X.filter (Forbidden H P Q X x)).card:ℝ) := by
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (forbidden_card hd hr hc hp hx) hm.le).trans hl
  rw [Finset.sum_sub_distrib] at hcost
  linarith only [hcost,hh x hx]

def pull (φ : V → W → ℝ) (e : V ≃ W) (x y : V) := φ x (e y)

theorem pulled_deg (he : Placed H G X U e) (hd : Deg G U b) :
    Deg (G.comap e) X b := by
  intro x hx
  have hs : (nb (G.comap e) X x).image e ⊆ nb G U (e x) := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hy,ha⟩ := mem_nb.mp hy
    exact mem_nb.mpr ⟨(he.maps y).mp hy,ha⟩
  apply le_trans _ (hd _ ((he.maps x).mp hx))
  rw [← Finset.card_image_of_injective _ e.injective]
  exact Nat.cast_le.mpr (Finset.card_le_card hs)

theorem pulled_bounds (he : Placed H G X U e) (hw : InBox X U φ M) :
    InBox X X (pull φ e) M :=
  fun _ hx y hy => hw _ hx _ ((he.maps y).mp hy)

theorem pulled_spread (he : Placed H G X U e) (hs : Spread X U φ m M)
    (ht : Spread U X (flip φ) m M) :
    Spread X X (pull φ e) m M ∧ Spread X X (flip (pull φ e)) m M := by
  have heq (Y Z : Finset V) : rect (pull φ e) Y Z = rect φ Y (Z.image e) := by
    unfold rect pull
    simp only [Finset.sum_image e.injective.injOn]
  have sub (Y : Finset V) (hy : Y ⊆ X) : Y.image e ⊆ U :=
    he.image ▸ Finset.image_mono e hy
  constructor
  · intro R hr C hc ha
    rw [heq]
    simpa only [Finset.card_image_of_injective _ e.injective] using hs R hr _ (sub C hc) ha
  intro R hr C hc ha
  rw [rect_transpose,heq,← rect_transpose]
  have hh := ht _ (sub R hr) C hc (by rwa [Finset.card_image_of_injective _ e.injective])
  rwa [Finset.card_image_of_injective _ e.injective] at hh

end Rotation

end Papers.Paper02
