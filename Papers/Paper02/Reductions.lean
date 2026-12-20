module

public import Papers.Paper02.Statements
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Papers.Paper02

open Papers.Shared
open scoped Classical

variable {r s t c C : ℝ}

theorem one_le_L (r s : ℝ) : 1 ≤ L r s := le_max_left _ _

theorem L_mono (hr : 2 ≤ r) (hs : 0 < s) (hst : s ≤ t) : L r s ≤ L r t :=
  max_le_max le_rfl <| div_le_div_of_nonneg_right (Real.log_le_log hs hst)
    (Real.log_nonneg (by linarith only [hr]))

theorem L_small (hr : 2 ≤ r) (hs : 0 ≤ s) (hsr : s ≤ r) : L r s = 1 := by
  rcases hs.eq_or_lt with rfl|hs
  · simp [L]
  exact max_eq_left ((div_le_one (Real.log_pos (by linarith only [hr] : 1 < r))).mpr
    (Real.log_le_log hs hsr))

theorem LocalAt.global (h : LocalAt c) : GlobalAt c := by
  intro n hn r hr V W _ _ hV hW H G _ _ hf
  exact h n hn r hr V W hV hW H G (hf.local (by linarith only [hr]))

theorem LocalAt.triangleFree (h : LocalAt c)
    {V W : Type} [Fintype V] [Fintype W] (H : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hcard : Fintype.card V = Fintype.card W)
    (hn : 0 < Fintype.card V) (hf : H.CliqueFree 3)
    (hprod : (H.maxDegree:ℝ)*G.maxDegree ≤
      c*Fintype.card V*L 2 (min H.maxDegree G.maxDegree : ℕ)) : Packs H G :=
  h _ hn 2 le_rfl V W rfl hcard.symm H G (local_of_triangleFree hf (by norm_num)) hprod

theorem SharpAt.nonpacking (hC : 1 ≤ C) (h : SharpAt C) : NonpackingAt C := by
  intro n hn r hr d b hd hd' hb hb' hprod
  apply h n hn r hr d b hd hd' hb hb'
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb0 : (0:ℝ) < (max d b : ℕ) := by exact_mod_cast (show 0 < max d b by omega)
  apply le_trans _ hprod
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply L_mono hr (div_pos hn' hb0)
  rw [div_le_iff₀ hb0]
  have hp : (min d b : ℕ) * (max d b : ℕ) = d * b := min_mul_max _ _
  rw [← Nat.cast_mul,hp,Nat.cast_mul]
  exact le_trans ((le_mul_of_one_le_left hn'.le hC).trans
    (le_mul_of_one_le_right (by positivity) (one_le_L r (min d b : ℕ)))) hprod

theorem mainPartI_of_local (h : Theorem13) : MainPartI := by
  obtain ⟨c,hc,ht⟩ := h
  exact ⟨c,hc,ht.global⟩

theorem mainPartII_of_sharp (h : Theorem71) : MainPartII := by
  obtain ⟨C,hC,hs⟩ := h
  exact ⟨C,hC,hs.nonpacking hC⟩

theorem theorem12_of_local_and_sharp (h : Theorem13) (k : Theorem71) : Theorem12 := by
  obtain ⟨c,hc,hg⟩ := mainPartI_of_local h
  obtain ⟨C,hC,he⟩ := mainPartII_of_sharp k
  exact ⟨c,C,hc,hC,hg,he⟩

/-- In particular this handles minimum maximum degree zero or one. -/
theorem packs_small {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hcard : Fintype.card V = Fintype.card W) (hn : 0 < Fintype.card V)
    (hc : c < 1 / 2) (hr : 2 ≤ r) (hd : (min H.maxDegree G.maxDegree : ℕ) ≤ r)
    (hprod : (H.maxDegree:ℝ)*G.maxDegree ≤ c*Fintype.card V*L r (min H.maxDegree G.maxDegree : ℕ)) :
    Packs H G := by
  apply sauer_spencer H G hcard
  rw [L_small hr (by positivity) hd,mul_one] at hprod
  have hn' : (0:ℝ) < Fintype.card V := by exact_mod_cast hn
  have hh := hprod.trans_lt (mul_lt_mul_of_pos_right hc hn')
  exact_mod_cast (show (2:ℝ) * H.maxDegree * G.maxDegree < Fintype.card V by linarith only [hh])

end Papers.Paper02
