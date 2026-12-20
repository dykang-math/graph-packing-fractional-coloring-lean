module

public import Papers.Paper02.LocalScale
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
variable {B : Arena V W} {s s' : Stage V W} {Φ : ℝ → ℝ} {Q : V → W → ℝ} {e : V ≃ W}


/-- Lemma 3.1 with an explicit sufficient range of the absolute constant. -/
def Lemma31 : Prop :=
  ∀ c : ℝ, 0 < c → c ≤ packingConstant → ∀ r : ℝ, 2 ≤ r →
    ∀ {V W : Type} [Fintype V] [Fintype W] (H : SimpleGraph V) (G : SimpleGraph W)
      [DecidableRel H.Adj] [DecidableRel G.Adj],
      Fintype.card V = Fintype.card W → 0 < Fintype.card V →
      H.maxDegree ≤ G.maxDegree → (LocallyFractional H r ∨ LocallyFractional G r) →
      (Fintype.card V:ℝ) ≤ 2*H.maxDegree*G.maxDegree →
      (H.maxDegree:ℝ)*G.maxDegree ≤ c*Fintype.card V*L r H.maxDegree →
      let B := Arena.ofGraphs H G
      ∀ j < last B.M, ∀ s, Good B r s j → ∃ t, Next s t ∧ Good B r t (j+1)

theorem lemma31 : Lemma31 := by
  intro c _ hc r hr V W _ _ H G _ _ he hn ho hcol hl hu B j hj s hs
  have h' := hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) (zero_le_one.trans (one_le_L ..)))
  obtain ⟨hm,ha,hk⟩ := local_scale hr (Nat.cast_pos.mpr hn) hl h'
  exact hs.step (Arena.ofGraphs_valid H G he ho hm hl ha) hj hr hcol hk

theorem packingConstant_pos : 0 < packingConstant := by norm_num [packingConstant]

variable [Fintype V] [Fintype W] {r : ℝ}

theorem ordered_local (H : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hr : 2 ≤ r)
    (he : Fintype.card V = Fintype.card W) (hn : 0 < Fintype.card V)
    (ho : H.maxDegree ≤ G.maxDegree) (hc : LocallyFractional H r ∨ LocallyFractional G r)
    (hu : (H.maxDegree:ℝ)*G.maxDegree ≤ packingConstant*Fintype.card V*L r H.maxDegree) :
    Packs H G := by
  by_cases hd : 2 * H.maxDegree * G.maxDegree < Fintype.card V
  · exact sauer_spencer H G he hd
  have hl : (Fintype.card V:ℝ) ≤ 2*H.maxDegree*G.maxDegree := by
    exact_mod_cast le_of_not_gt hd
  have ⟨hm,ha,_⟩ := local_scale hr (Nat.cast_pos.mpr hn) hl hu
  have hb := Arena.ofGraphs_valid H G he ho hm hl ha
  exact run_rounds hb (Good (Arena.ofGraphs H G) r) (good_initial hb r)
    (lemma31 _ packingConstant_pos le_rfl r hr H G he hn ho hc hl hu)
    (fun _ h => h.finish hb hr)

theorem local_at_constant : LocalAt packingConstant := by
  intro n hn r hr V W _ _ hv hw H G _ _ hc hu
  rcases le_total H.maxDegree G.maxDegree with ho|ho
  · rw [min_eq_left ho,← hv] at hu
    exact ordered_local H G hr (hv.trans hw.symm) (hv.symm ▸ hn) ho (.inl hc) hu
  rw [min_eq_right ho,← hw,mul_comm (H.maxDegree:ℝ)] at hu
  exact (ordered_local G H hr (hw.trans hv.symm) (hw.symm ▸ hn) ho (.inr hc) hu).symm

theorem theorem13 : Theorem13 := ⟨packingConstant,packingConstant_pos,local_at_constant⟩

theorem mainPartI : MainPartI := mainPartI_of_local theorem13

theorem triangle_free_packing (H : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableRel G.Adj]
    (he : Fintype.card V = Fintype.card W) (hn : 0 < Fintype.card V)
    (hc : H.CliqueFree 3)
    (hu : (H.maxDegree:ℝ)*G.maxDegree ≤
      packingConstant*Fintype.card V*L 2 (min H.maxDegree G.maxDegree : ℕ)) :
    Packs H G := local_at_constant.triangleFree H G he hn hc hu

end Papers.Paper02
