module

public import Papers.Paper02.Applications.ColoredThreshold
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t s : ℕ} {r c : ℝ}


variable {ε : ℝ}

theorem power_log_gain (hr : 2 ≤ r) (he : 0 < ε)
    (hd : 1 ≤ d) (hn : d ≤ n) (hp : (d:ℝ) ≤ (n:ℝ)^((1:ℝ)-ε)) :
    min 1 ε * Real.log d / Real.log r ≤ L r (min (d:ℝ) ((n:ℝ)/d)) := by
  have hl : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hle : (d:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := zero_lt_one.trans_le hl
  have h₂ := h₁.trans_le hle
  apply le_trans _ (le_max_right 1 _)
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by linarith only [hr]))
  rcases le_total (d:ℝ) ((n:ℝ)/d) with h|h
  · rw [min_eq_left h]
    exact mul_le_of_le_one_left (Real.log_nonneg hl) (min_le_left ..)
  rw [min_eq_right h,Real.log_div h₂.ne' h₁.ne']
  have hu := Real.log_le_log h₁ hp
  rw [Real.log_rpow h₂] at hu
  apply (mul_le_mul_of_nonneg_right (min_le_right 1 ε) (Real.log_nonneg hl)).trans
  linarith only [hu,mul_le_mul_of_nonneg_left (Real.log_le_log h₁ hle) he.le]

/-- The constant depends only on the power saving and the local color bound. -/
theorem packing_below_power (hr : 2 ≤ r) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V W : Type) [Fintype V] [Fintype W],
      Fintype.card V = Fintype.card W →
      ∀ (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj],
        LocallyFractional H r →
        (H.maxDegree:ℝ) ≤ (Fintype.card V:ℝ)^((1:ℝ)-ε) →
        (H.maxDegree:ℝ)*G.maxDegree ≤ c*Fintype.card V*Real.log H.maxDegree → Packs H G := by
  have hlog : 0 < Real.log r := Real.log_pos (by linarith only [hr])
  refine ⟨min 1 ε/(400000*Real.log r),by positivity,?_⟩
  intro V W _ _ heq H G _ _ hcol hup hprod
  rcases Nat.eq_zero_or_pos H.maxDegree with hz|hd
  · exact (packs_of_maxDegree_zero heq.symm hz).symm
  have hn := max_card H
  apply threshold_pack H G (hd.trans_le hn) rfl heq.symm hr hcol le_rfl
  have h := power_log_gain hr he hd hn hup
  have h₁ : (0:ℝ) < H.maxDegree := Nat.cast_pos.mpr hd
  rw [thresholdScale,le_div_iff₀ (by norm_num),le_div_iff₀ h₁]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Fintype.card V)))
  apply le_trans _ (le_of_eq (show
    (min 1 ε/(400000*Real.log r)*Fintype.card V*Real.log H.maxDegree)*400000 =
      Fintype.card V*(min 1 ε*Real.log H.maxDegree/Real.log r) by field_simp))
  linarith only [hprod]

theorem triangle_free_below_power (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V W : Type) [Fintype V] [Fintype W],
      Fintype.card V = Fintype.card W →
      ∀ (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj],
        H.CliqueFree 3 →
        (H.maxDegree:ℝ) ≤ (Fintype.card V:ℝ)^((1:ℝ)-ε) →
        (H.maxDegree:ℝ)*G.maxDegree ≤ c*Fintype.card V*Real.log H.maxDegree → Packs H G := by
  obtain ⟨a,ha,h⟩ := packing_below_power le_rfl he
  exact ⟨a,ha,fun V W _ _ hcard H G _ _ hf =>
    h V W hcard H G (local_of_triangleFree hf (by norm_num))⟩

/-- A fixed degree on the second graph suffices for all positive c. -/
def obstructionDegree : ℕ := 24*10^10

theorem quarter_obstruction (hn : 8 ≤ n) (hb : obstructionDegree < n) :
    Counterexample n (n/4) obstructionDegree 2 := by
  have hn' : 0 < n := by omega
  have hd : 1 ≤ n/4 := by omega
  apply Sharp.sharp_at_constant n hn' 2 le_rfl _ _ hd (by omega)
    (by norm_num [obstructionDegree]) hb
  have he : (n:ℝ) ≤ (n/4:ℕ)* (8:ℝ) := by
    exact_mod_cast (show n ≤ n/4*8 by omega)
  have hp : 0 < (max (n/4) obstructionDegree : ℕ) := by omega
  have hh : 0 < ((max (n/4) obstructionDegree : ℕ):ℝ) := Nat.cast_pos.mpr hp
  have hu : (n:ℝ)/(max (n/4) obstructionDegree : ℕ) ≤ (2:ℝ)^3 := by
    rw [div_le_iff₀ hh]
    linarith only [he, show ((n/4:ℕ):ℝ) ≤ (max (n/4) obstructionDegree : ℕ) from Nat.cast_le.mpr (le_max_left ..)]
  have hl := L_mono (r := 2) le_rfl (div_pos (Nat.cast_pos.mpr hn') hh) hu
  have ht : L 2 ((2:ℝ)^3) = 3 := by
    have hz : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [L,Real.log_pow,mul_div_cancel_right₀ _ hz.ne']
    norm_num
  refine (mul_le_mul_of_nonneg_left (hl.trans_eq ht)
    (show 0 ≤ Sharp.constant*n by unfold Sharp.constant; positivity)).trans ?_
  norm_num [obstructionDegree,Sharp.constant]
  linarith only [he]

/-- The unrestricted logarithmic improvement fails even for two bipartite graphs. -/
theorem no_uniform_log_improvement (hc : 0 < c) :
    ∃ b : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ∃ H G : SimpleGraph (Fin n), H.maxDegree = n/4 ∧ G.maxDegree = b ∧
        H.Colorable 2 ∧ G.Colorable 2 ∧ ¬ Packs H G ∧
        (H.maxDegree:ℝ)*(G.maxDegree+1) ≤ c*n*Real.log H.maxDegree := by
  let z := ((obstructionDegree:ℝ)+1)/c
  refine ⟨obstructionDegree, max (obstructionDegree+8) (4*⌈Real.exp z⌉₊),?_⟩
  intro n hn
  have hn8 : 8 ≤ n := by omega
  obtain ⟨H,G,hH,hG,hA,hB,h⟩ := quarter_obstruction hn8 (by omega)
  rw [Nat.floor_ofNat] at hA hB
  refine ⟨H,G,hH,hG,hA,hB,h,?_⟩
  rw [hH,hG]
  have hd : (0:ℝ) < (n/4:ℕ) := Nat.cast_pos.mpr (by omega)
  have hl : z ≤ Real.log (n/4:ℕ) :=
    (Real.le_log_iff_exp_le hd).mpr ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr (show ⌈Real.exp z⌉₊ ≤ n/4 by omega)))
  have hz := (div_le_iff₀ hc).mp hl
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_self n 4))
    (by positivity : (0:ℝ) ≤ obstructionDegree+1)).trans
  linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) n)]

end Papers.Paper02
