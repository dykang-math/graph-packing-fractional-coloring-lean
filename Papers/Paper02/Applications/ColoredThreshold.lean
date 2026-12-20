module

public import Papers.Paper02.Applications.Threshold
public import Papers.Paper02.Applications.LogRatio
public import Papers.Paper02.LocalPacking
public import Papers.Paper02.Sharp.Design
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t s : ℕ} {r c : ℝ}


variable {C : Family}

/-- A quantitative sufficient condition for all lower actual maximum degrees. -/
theorem threshold_pack [Fintype V] [Fintype W] (H : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hn : 0 < n)
    (hv : Fintype.card V = n) (hw : Fintype.card W = n) (hr : 2 ≤ r)
    (hl : LocallyFractional H r) (hd : H.maxDegree ≤ d)
    (hu : (G.maxDegree:ℝ) ≤ thresholdScale n d r/400000) : Packs H G := by
  by_cases h : 2*H.maxDegree*G.maxDegree < n
  · exact sauer_spencer H G (hv.trans hw.symm) (h.trans_eq hv.symm)
  have ht := hn.trans_le (le_of_not_gt h)
  have hx : 0 < H.maxDegree := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at ht
  have ha : 0 < G.maxDegree := Nat.pos_of_ne_zero (by intro he; simp [he] at ht)
  apply local_at_constant n hn r hr V W hv hw H G hl
  rw [Nat.cast_min]
  exact scale_to_product hr (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr ha)
    (Nat.cast_le.mpr hd) (by exact_mod_cast le_of_not_gt h) hu

theorem colored_gap_lower (hr : 2 ≤ r) (hd : 1 ≤ d) (hn : 2*d < n)
    (hC : ∀ {V : Type} [Fintype V] (H : SimpleGraph V), C H → LocallyFractional H r) :
    thresholdScale n d r/400000 ≤ gap n d C := by
  have ⟨hl,hu⟩ := thresholdScale_range hr hd (show d ≤ n by omega)
  refine gap_lower (by omega) (by linarith only [hl])
    (by linarith only [hu,Nat.cast_nonneg (α := ℝ) n]) ?_
  intro V W _ _ hv hw H G _ _ hD hc hg
  exact threshold_pack H G (by omega) hv hw hr (hC H hc) hD hg

theorem colored_gap_upper (hr : 2 ≤ r) (hd : 1 ≤ d) (hn : 2*d < n)
    (hC : ∀ H : SimpleGraph (Fin n), H.Colorable ⌊r⌋₊ → C H) :
    gap n d C ≤ 2*Sharp.constant*thresholdScale n d r := by
  let D := thresholdScale n d r
  let b := ⌈Sharp.constant*D⌉₊
  have hl : 1 ≤ D := (thresholdScale_range hr hd (by omega : d ≤ n)).1
  have hc : 1 ≤ Sharp.constant := by norm_num [Sharp.constant]
  have hp : 1 ≤ Sharp.constant * D := one_le_mul_of_one_le_of_one_le hc hl
  have hb : Sharp.constant*D ≤ (b:ℝ) := Nat.le_ceil _
  have hu : (b:ℝ) ≤ 2*Sharp.constant*thresholdScale n d r := by
    change (b:ℝ) ≤ 2*Sharp.constant*D
    exact (Nat.ceil_lt_add_one (zero_le_one.trans hp)).le.trans (by linarith only [hp])
  apply le_trans _ hu
  rcases lt_or_ge b n with hbn|hbn
  · have hbr := hp.trans hb
    have hb' : 1 ≤ b := by exact_mod_cast hbr
    have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
    have hn' : (0:ℝ) < n := hd'.trans (by exact_mod_cast (show d < n by omega))
    have hbc : (n:ℝ)/d ≤ b := by
      apply le_trans _ hb
      refine (le_trans ?_ (le_mul_of_one_le_left (zero_le_one.trans hl) hc))
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right hn'.le (one_le_L ..)) hd'.le
    have hm := hd'.trans_le (Nat.cast_le.mpr (le_max_left d b))
    have hscale : (n:ℝ)/(max d b : ℕ) ≤ min (d:ℝ) ((n:ℝ)/d) := by
      refine le_min ((div_le_iff₀ hm).mpr ?_) (div_le_div_of_nonneg_left hn'.le hd'
        (Nat.cast_le.mpr (le_max_left d b)))
      rw [mul_comm]
      exact (div_le_iff₀ hd').mp (hbc.trans (Nat.cast_le.mpr (le_max_right d b)))
    have he : Sharp.constant*n*L r ((n:ℝ)/(max d b : ℕ)) ≤ (d:ℝ)*b := by
      apply (mul_le_mul_of_nonneg_left (L_mono hr (div_pos hn' hm) hscale)
        (mul_nonneg (zero_le_one.trans hc) hn'.le)).trans
      unfold D thresholdScale at hb
      rw [← mul_div_assoc,div_le_iff₀ hd'] at hb
      linarith only [hb]
    obtain ⟨H,G,hH,hG,χ,_,hnp⟩ := Sharp.sharp_at_constant n (by omega)
      r hr d b hd (by omega) hb' hbn he
    exact (gap_upper (by omega : 0 < n) (Fintype.card_fin n) (Fintype.card_fin n)
      H G hH.le (hC H χ) hnp).trans_eq (by rw [hG])
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hbn)

def ThresholdEstimate (n d : ℕ) (C : Family) (r : ℝ) :=
  IsLeast {k | UniversalAt n d C k} (threshold n d C) ∧
    thresholdScale n d r/400000 ≤ gap n d C ∧
    gap n d C ≤ 2*10^10*thresholdScale n d r

theorem colored_threshold (hr : 2 ≤ r) (hd : 1 ≤ d) (hn : 2*d < n)
    (hL : ∀ {V : Type} [Fintype V] (H : SimpleGraph V), C H → LocallyFractional H r)
    (hU : ∀ H : SimpleGraph (Fin n), H.Colorable ⌊r⌋₊ → C H) :
    ThresholdEstimate n d C r :=
  ⟨threshold_isLeast (by omega) d C, colored_gap_lower hr hd hn hL, colored_gap_upper hr hd hn hU⟩

def fractionalFamily (r : ℝ) : Family := fun H => FractionalLE H r
def ordinaryFamily (r : ℝ) : Family := fun H => H.Colorable ⌊r⌋₊
def triangleFreeFamily : Family := fun H => H.CliqueFree 3

theorem fractional_of_ordinary [Fintype V] (H : SimpleGraph V) (hr : 2 ≤ r)
    (hc : H.Colorable ⌊r⌋₊) : FractionalLE H r :=
  fractional_of_colorable hc (Nat.floor_pos.mpr (by linarith only [hr]))
    (Nat.floor_le (by linarith only [hr]))

theorem fractional_threshold (hr : 2 ≤ r) (hd : 1 ≤ d) (hn : 2*d < n) :
    ThresholdEstimate n d (fractionalFamily r) r :=
  colored_threshold hr hd hn (fun _ h => FractionalLE.local h (by linarith only [hr]))
    (fun H h => fractional_of_ordinary H hr h)

theorem ordinary_threshold (hr : 2 ≤ r) (hd : 1 ≤ d) (hn : 2*d < n) :
    ThresholdEstimate n d (ordinaryFamily r) r :=
  colored_threshold hr hd hn
    (fun H h => (fractional_of_ordinary H hr h).local (by linarith only [hr])) (fun _ h => h)

theorem triangle_free_threshold (hd : 1 ≤ d) (hn : 2*d < n) :
    ThresholdEstimate n d triangleFreeFamily 2 :=
  colored_threshold le_rfl hd hn (fun _ h => local_of_triangleFree h (by norm_num))
    (fun _ h => h.cliqueFree (by norm_num))

end Papers.Paper02
