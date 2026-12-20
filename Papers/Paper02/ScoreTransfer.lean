module

public import Papers.Paper02.OuterScore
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

variable {K : Type} {s : Score W (∀ i, A i) K}


theorem inner_small (hf : F.Valid) :
    2*F.d*(2*F.M^2/F.n) ≤ sigma F.M/F.M := by
  have hm := hf.large.pos
  have hn := hf.np
  have hd := hf.dp
  have h₁ : 4*F.M^54 ≤ F.M^99 := by
    rw [show (99:ℕ) = 45+54 by decide,pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (by linarith only [hf.large.size] : 4 ≤ F.M).trans (hf.large.pow (by decide))
  unfold sigma
  field_simp
  apply le_of_mul_le_mul_left _ hm
  linarith only [mul_le_mul_of_nonneg_left (h₁.trans hf.bl) hd.le,hf.db]

theorem Large.mean_small (h : Large M) : 6*theta M^2*M^2 ≤ sigma M/M := by
  have := h.pos
  unfold theta sigma
  field_simp
  linarith only [h.size,h.pow (k := 27) (by decide)]

def tolerance (M : ℝ) := 4*(sigma M / M)

theorem tolerance_uniform {ε : ℝ} (he : 0 < ε) (hm : 4/ε ≤ M) :
    tolerance M ≤ ε*sigma M := by
  have hp := (by positivity : 0 < 4/ε).trans_le hm
  have hs : 0 ≤ sigma M := by unfold sigma; positivity
  rw [div_le_iff₀ he] at hm
  rw [tolerance,← mul_div_assoc,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hm hs]

theorem Score.Local.transfer (hl : s.Local F x y) (hf : F.Valid) (ht : TrialsFor F P)
    (hx : x ∈ F.X) (hy : y ∈ F.X) {ω} (h0 : F.NoClash (P.chosen ω))
    (ha : ¬ Miss P F.M s.total ω) (hb : ¬ Score.outerMiss F P s x y ω) :
    |s.post P F.col ∅ ω - (1-theta F.M)^s.arity * P.dist.avg s.total| ≤ tolerance F.M := by
  let a := (1-theta F.M)^s.arity
  have hp : 0 ≤ a := pow_nonneg hf.large.step.le _
  have h1 : a ≤ 1 := pow_le_one₀ hf.large.step.le (sub_le_self _ hf.large.th.le)
  have h₂ := (hl.inner_cost hf hx hy h0).trans (inner_small hf)
  have h₃ := le_of_not_gt hb
  have h₄ := (hl.outer_mean hf ht hx hy ω).trans hf.large.mean_small
  have h₅ : |a*s.total ω - a*P.dist.avg s.total| ≤ sigma F.M / F.M := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (le_of_not_gt ha)
  unfold a at h₅
  rw [abs_le] at h₂ h₃ h₄ h₅ ⊢
  unfold tolerance
  constructor <;> linarith only [h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2]

end Papers.Paper02
